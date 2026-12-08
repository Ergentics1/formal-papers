module

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import PaperLib.Analysis.Matrix.LinearPerturbation

/-!
# Linear Stability Functions, Algebraic $B$-Stability, and Symplectic Integrators
Complex stability functions, Burrage–Butcher nonlinear $B$-stability, symplectic Runge–Kutta maps,
and Poincaré modified-Hamiltonian potentials.

## Main declarations
- `ButcherTableau.stabilityPencil`, `ButcherTableau.stabilityFunction`,
  `ButcherTableau.IsAStable`, `ButcherTableau.IsLStable`, `ButcherTableau.burrageButcherMatrix`,
  `ButcherTableau.IsAlgebraicallyStable`, `ButcherTableau.IsSymplecticTableau`.
- `Matrix.det_add_vecMulVec_of_isUnit`, `ButcherTableau.stabilityFunction_eq_det_div`,
  `ButcherTableau.tendsto_stabilityFunction_cobounded_zero`.
- `ButcherTableau.norm_stageOut_sub_sq`, `Matrix.PosSemidef.sum_inner_nonneg`,
  `ButcherTableau.norm_stageOut_sub_le_of_dissipative`,
  `ButcherTableau.IsAlgebraicallyStable.isAStable`.
- `ButcherTableau.IsSymplecticTableau.bilinear_stageOut_self`,
  `infinitesimally_symplectic_of_hamiltonian`,
  `ButcherTableau.IsSymplecticTableau.omega_fderiv_stageOut`, `canonicalSymplecticForm`,
  `ButcherTableau.IsSymplecticTableau.darboux_fderiv_stageOut`,
  `exists_modifiedHamiltonian_on_convex`, `eqOn_of_fderiv_eq_on_convex`.
-/

@[expose] public section

open scoped Topology Matrix

/-! ### Linear Stability Functions, $A$/$L$-Stability, and Algebraic/Symplectic Tableaus -/

namespace ButcherTableau
section StabilityDefs
variable {s : ℕ}
/-- Canonical complex embedding `A_ℂ` of the Runge–Kutta coefficient matrix `T.matrix`. -/
def complexMatrix (T : ButcherTableau s) : Matrix (Fin s) (Fin s) ℂ := T.matrix.map Complex.ofReal

/-- Definitional unfolding of `complexMatrix`. -/
lemma complexMatrix_def (T : ButcherTableau s) :
    T.complexMatrix = T.matrix.map Complex.ofReal := rfl

/-- Entrywise evaluation of `complexMatrix`. -/
@[simp, grind =] lemma complexMatrix_apply (T : ButcherTableau s) (i j : Fin s) :
    T.complexMatrix i j = (T.matrix i j : ℂ) := rfl

/-- Canonical complex embedding `b_ℂ` of the Runge–Kutta quadrature weights `T.weights`. -/
def complexWeights (T : ButcherTableau s) : Fin s → ℂ := fun i ↦ (T.weights i : ℂ)

/-- Definitional unfolding of `complexWeights`. -/
lemma complexWeights_def (T : ButcherTableau s) :
    T.complexWeights = fun i ↦ (T.weights i : ℂ) := rfl

/-- Componentwise evaluation of `complexWeights`. -/
@[simp, grind =] lemma complexWeights_apply (T : ButcherTableau s) (i : Fin s) :
    T.complexWeights i = (T.weights i : ℂ) := rfl

/-- The complex stage stability pencil `I_s - z • A_ℂ` at `z : ℂ`. -/
def stabilityPencil (T : ButcherTableau s) (z : ℂ) : Matrix (Fin s) (Fin s) ℂ :=
  1 - z • T.complexMatrix

/-- Definitional unfolding of `stabilityPencil`. -/
lemma stabilityPencil_def (T : ButcherTableau s) (z : ℂ) :
    T.stabilityPencil z = 1 - z • T.complexMatrix := rfl

/-- At $z = 0$, the stability pencil equals the identity matrix $I_s$. -/
@[simp, grind =] lemma stabilityPencil_zero (T : ButcherTableau s) :
    T.stabilityPencil 0 = 1 := by simp [stabilityPencil]

/-- Entrywise evaluation of `stabilityPencil`. -/
@[simp, grind =] lemma stabilityPencil_apply (T : ButcherTableau s) (z : ℂ) (i j : Fin s) :
    T.stabilityPencil z i j = (1 : Matrix (Fin s) (Fin s) ℂ) i j - z * T.matrix i j := rfl

/-- The Runge–Kutta linear stability function `R_T(z) = 1 + z b_ℂᵀ (I_s - z A_ℂ)⁻¹ 1` when
`IsUnit (T.stabilityPencil z).det`, extended by `0` when `(T.stabilityPencil z).det = 0`. -/
noncomputable def stabilityFunction (T : ButcherTableau s) (z : ℂ) : ℂ :=
  have := Classical.propDecidable (IsUnit (T.stabilityPencil z).det)
  if IsUnit (T.stabilityPencil z).det then
    1 + z * dotProduct T.complexWeights ((T.stabilityPencil z)⁻¹ *ᵥ 1)
  else 0

/-- Definitional unfolding of `stabilityFunction`. -/
lemma stabilityFunction_def (T : ButcherTableau s) (z : ℂ) :
    T.stabilityFunction z =
      have := Classical.propDecidable (IsUnit (T.stabilityPencil z).det)
      if IsUnit (T.stabilityPencil z).det then
        1 + z * dotProduct T.complexWeights ((T.stabilityPencil z)⁻¹ *ᵥ 1)
      else 0 := rfl

/-- Explicit formula for `stabilityFunction` whenever `IsUnit (T.stabilityPencil z).det`. -/
lemma stabilityFunction_of_isUnit (T : ButcherTableau s) {z : ℂ}
    (hz : IsUnit (T.stabilityPencil z).det) :
    T.stabilityFunction z =
      1 + z * dotProduct T.complexWeights ((T.stabilityPencil z)⁻¹ *ᵥ 1) := by
  classical
  rw [stabilityFunction_def]
  exact ite_eq_left hz

/-- Explicit formula for `stabilityFunction` whenever `(T.stabilityPencil z).det ≠ 0`. -/
@[simp, grind =] lemma stabilityFunction_of_det_ne_zero (T : ButcherTableau s) {z : ℂ}
    (hz : (T.stabilityPencil z).det ≠ 0) :
    T.stabilityFunction z =
      1 + z * dotProduct T.complexWeights ((T.stabilityPencil z)⁻¹ *ᵥ 1) :=
  T.stabilityFunction_of_isUnit (isUnit_iff_ne_zero.mpr hz)

/-- Totalized default value `T.stabilityFunction z = 0` at poles `(T.stabilityPencil z).det = 0`. -/
@[simp, grind =] lemma stabilityFunction_of_det_eq_zero (T : ButcherTableau s) {z : ℂ}
    (hz : (T.stabilityPencil z).det = 0) : T.stabilityFunction z = 0 := by
  classical
  have hnu : ¬ IsUnit (T.stabilityPencil z).det := by simp [hz]
  rw [stabilityFunction_def]
  exact ite_eq_right hnu

/-- At $z = 0$, every Butcher tableau has linear stability value $R_T(0) = 1$. -/
lemma stabilityFunction_zero (T : ButcherTableau s) : T.stabilityFunction 0 = 1 := by simp

/-- A Butcher tableau `T` is $A$-stable if `(T.stabilityPencil z).det ≠ 0` and
`‖T.stabilityFunction z‖ ≤ 1` throughout the closed left half-plane `z.re ≤ 0`. -/
def IsAStable (T : ButcherTableau s) : Prop :=
  ∀ z : ℂ, z.re ≤ 0 → (T.stabilityPencil z).det ≠ 0 ∧ ‖T.stabilityFunction z‖ ≤ 1

/-- Definitional equality unfolding `IsAStable`. -/
lemma isAStable_def (T : ButcherTableau s) :
    T.IsAStable =
      ∀ z : ℂ, z.re ≤ 0 → (T.stabilityPencil z).det ≠ 0 ∧ ‖T.stabilityFunction z‖ ≤ 1 := rfl

/-- Characterization of `IsAStable` on the closed left half-plane $\mathrm{Re}\,z \le 0$. -/
@[simp, grind =] lemma isAStable_iff {T : ButcherTableau s} :
    T.IsAStable ↔
      ∀ z : ℂ, z.re ≤ 0 → (T.stabilityPencil z).det ≠ 0 ∧ ‖T.stabilityFunction z‖ ≤ 1 := Iff.rfl

/-- A Butcher tableau `T` is $L$-stable if it is $A$-stable and `R_T(z) → 0` as `|z| → ∞`. -/
def IsLStable (T : ButcherTableau s) : Prop :=
  T.IsAStable ∧ Filter.Tendsto T.stabilityFunction (Bornology.cobounded ℂ) (𝓝 0)

/-- Definitional equality unfolding `IsLStable`. -/
lemma isLStable_def (T : ButcherTableau s) :
    T.IsLStable =
      (T.IsAStable ∧ Filter.Tendsto T.stabilityFunction (Bornology.cobounded ℂ) (𝓝 0)) := rfl

/-- Characterization of `IsLStable` as $A$-stability together with decay at infinity. -/
@[simp, grind =] lemma isLStable_iff {T : ButcherTableau s} :
    T.IsLStable ↔
      T.IsAStable ∧ Filter.Tendsto T.stabilityFunction (Bornology.cobounded ℂ) (𝓝 0) := Iff.rfl

/-- Every $L$-stable Butcher tableau is $A$-stable. -/
theorem IsLStable.isAStable {T : ButcherTableau s} (h : T.IsLStable) : T.IsAStable := h.1

/-- The symmetric Burrage–Butcher stability matrix
`M_T(i, j) = b_i a_{ij} + b_j a_{ji} - b_i b_j`. -/
def burrageButcherMatrix (T : ButcherTableau s) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j ↦
    T.weights i * T.matrix i j + T.weights j * T.matrix j i - T.weights i * T.weights j

/-- Definitional unfolding of `burrageButcherMatrix`. -/
lemma burrageButcherMatrix_def (T : ButcherTableau s) :
    T.burrageButcherMatrix = Matrix.of fun i j ↦
      T.weights i * T.matrix i j + T.weights j * T.matrix j i - T.weights i * T.weights j := rfl

/-- Entrywise evaluation of `burrageButcherMatrix`. -/
@[simp, grind =] lemma burrageButcherMatrix_apply (T : ButcherTableau s) (i j : Fin s) :
    T.burrageButcherMatrix i j =
      T.weights i * T.matrix i j + T.weights j * T.matrix j i - T.weights i * T.weights j := rfl

/-- Symmetry (`M_Tᵀ = M_T`) of the Burrage–Butcher stability matrix. -/
@[simp, grind =] theorem transpose_burrageButcherMatrix (T : ButcherTableau s) :
    T.burrageButcherMatrixᵀ = T.burrageButcherMatrix := by
  ext i j; simp [burrageButcherMatrix_apply]; ring

/-- The real Burrage–Butcher matrix is Hermitian (symmetric). -/
theorem isHermitian_burrageButcherMatrix (T : ButcherTableau s) :
    T.burrageButcherMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact T.transpose_burrageButcherMatrix

/-- A Butcher tableau `T` is algebraically stable if `b_i ≥ 0` for all `i` and `M_T` is positive
semidefinite (`T.burrageButcherMatrix.PosSemidef`). -/
def IsAlgebraicallyStable (T : ButcherTableau s) : Prop :=
  (∀ i : Fin s, 0 ≤ T.weights i) ∧ T.burrageButcherMatrix.PosSemidef

/-- Definitional equality unfolding `IsAlgebraicallyStable`. -/
lemma isAlgebraicallyStable_def (T : ButcherTableau s) :
    T.IsAlgebraicallyStable =
      ((∀ i : Fin s, 0 ≤ T.weights i) ∧ T.burrageButcherMatrix.PosSemidef) := rfl

/-- Characterization of `IsAlgebraicallyStable` via non-negative weights and positive
semidefiniteness of the Burrage–Butcher matrix. -/
@[simp, grind =] lemma isAlgebraicallyStable_iff {T : ButcherTableau s} :
    T.IsAlgebraicallyStable ↔
      (∀ i : Fin s, 0 ≤ T.weights i) ∧ T.burrageButcherMatrix.PosSemidef := Iff.rfl

/-- A Butcher tableau `T` is a symplectic tableau if `T.burrageButcherMatrix = 0`. -/
def IsSymplecticTableau (T : ButcherTableau s) : Prop := T.burrageButcherMatrix = 0

/-- Definitional equality unfolding `IsSymplecticTableau`. -/
lemma isSymplecticTableau_def (T : ButcherTableau s) :
    T.IsSymplecticTableau = (T.burrageButcherMatrix = 0) := rfl

/-- Characterization of `IsSymplecticTableau` as vanishing of the Burrage–Butcher matrix. -/
@[simp, grind =] lemma isSymplecticTableau_iff {T : ButcherTableau s} :
    T.IsSymplecticTableau ↔ T.burrageButcherMatrix = 0 := Iff.rfl

/-- Entrywise characterization of a symplectic Butcher tableau. -/
theorem isSymplecticTableau_iff_forall {T : ButcherTableau s} :
    T.IsSymplecticTableau ↔ ∀ i j : Fin s,
      T.weights i * T.matrix i j + T.weights j * T.matrix j i - T.weights i * T.weights j = 0 := by
  rw [isSymplecticTableau_iff, ← Matrix.ext_iff]; simp [burrageButcherMatrix_apply]

/-- A symplectic Butcher tableau with non-negative weights is algebraically stable. -/
theorem IsSymplecticTableau.isAlgebraicallyStable {T : ButcherTableau s}
    (hsymp : T.IsSymplecticTableau) (hb : ∀ i : Fin s, 0 ≤ T.weights i) :
    T.IsAlgebraicallyStable := ⟨hb, hsymp.symm ▸ Matrix.PosSemidef.zero⟩
end StabilityDefs
end ButcherTableau

/-! ### Sylvester Rank-One Determinant Identity, Rational Formula, and Stiff Accuracy -/

namespace Matrix
/-- **Invertible Rank-One Determinant Perturbation Formula**: for any commutative ring `K`,
invertible `W : Matrix (Fin s) (Fin s) K` (`IsUnit W.det`), and `u, v : Fin s → K`,
`det(W + u vᵀ) = det(W) * (1 + vᵀ W⁻¹ u)`. -/
theorem det_add_vecMulVec_of_isUnit {s : ℕ} {K : Type*} [CommRing K]
    {W : Matrix (Fin s) (Fin s) K} (hW : IsUnit W.det) (u v : Fin s → K) :
    (W + Matrix.vecMulVec u v).det = W.det * (1 + dotProduct v (W⁻¹ *ᵥ u)) := by
  have hfac : W + Matrix.vecMulVec u v = W * (1 + Matrix.vecMulVec (W⁻¹ *ᵥ u) v) := by
    rw [Matrix.mul_add, Matrix.mul_one]; congr 1
    have hcol : ∀ w : Fin s → K,
        Matrix.vecMulVec w v = Matrix.replicateCol Unit w * Matrix.replicateRow Unit v := fun w ↦ by
      ext i j
      simp [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.replicateCol, Matrix.replicateRow]
    rw [hcol u, hcol (W⁻¹ *ᵥ u), ← Matrix.mul_assoc]; congr 1
    have hmul : W * Matrix.replicateCol Unit (W⁻¹ *ᵥ u) =
        Matrix.replicateCol Unit (W *ᵥ (W⁻¹ *ᵥ u)) := by
      ext i _; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.replicateCol]
    rw [hmul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hW, Matrix.one_mulVec]
  rw [hfac, Matrix.det_mul, Matrix.det_one_add_vecMulVec, dotProduct_comm]

/-- Positive semidefinite real matrices induce non-negative Gram sums
`0 ≤ ∑_i ∑_j M_{ij} ⟪v_i, v_j⟫` on any real inner product space `H`. -/
theorem PosSemidef.sum_inner_nonneg {s : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M : Matrix (Fin s) (Fin s) ℝ} (hM : M.PosSemidef) (v : Fin s → H) :
    0 ≤ ∑ i : Fin s, ∑ j : Fin s, M i j * @inner ℝ H _ (v i) (v j) := by
  let eig : Fin s → ℝ := hM.isHermitian.eigenvalues
  let U : Matrix (Fin s) (Fin s) ℝ := (hM.isHermitian.eigenvectorUnitary : Matrix (Fin s) (Fin s) ℝ)
  have hspec : M = U * Matrix.diagonal eig * Uᵀ := by
    simpa [eig, U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hM.isHermitian.spectral_theorem
  have hentry : ∀ i j : Fin s, M i j = ∑ k : Fin s, eig k * U i k * U j k := fun i j ↦ by
    rw [congr_fun (congr_fun hspec i) j, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal]; simp [Matrix.transpose_apply, mul_comm]
  let w : Fin s → H := fun k ↦ ∑ i : Fin s, U i k • v i
  have hident : (∑ i : Fin s, ∑ j : Fin s, M i j * @inner ℝ H _ (v i) (v j)) =
      ∑ k : Fin s, eig k * ‖w k‖ ^ 2 := by
    simp_rw [hentry, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← real_inner_self_eq_norm_sq]; dsimp only [w]
    rw [sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hident]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hM.eigenvalues_nonneg k) (sq_nonneg ‖w k‖)
end Matrix

namespace ButcherTableau
section RationalAndStiffAccuracy
variable {s : ℕ}
/-- **Rational Determinant Formula for `R_T(z)`**: whenever `(T.stabilityPencil z).det ≠ 0`,
`R_T(z) = det(I_s - z A_ℂ + z 1 b_ℂᵀ) / det(I_s - z A_ℂ)`. -/
theorem stabilityFunction_eq_det_div (T : ButcherTableau s) {z : ℂ}
    (hz : (T.stabilityPencil z).det ≠ 0) :
    T.stabilityFunction z =
      (T.stabilityPencil z + z • Matrix.vecMulVec 1 T.complexWeights).det /
        (T.stabilityPencil z).det := by
  have hu : IsUnit (T.stabilityPencil z).det := isUnit_iff_ne_zero.mpr hz
  have hsmul : z • Matrix.vecMulVec (1 : Fin s → ℂ) T.complexWeights =
      Matrix.vecMulVec (z • (1 : Fin s → ℂ)) T.complexWeights := by
    ext i j; simp [Matrix.vecMulVec_apply]
  rw [T.stabilityFunction_of_isUnit hu, hsmul, Matrix.det_add_vecMulVec_of_isUnit hu,
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_div_cancel_left₀ _ hz]

/-- **Stiff-Accuracy Decay at Infinity**: if `T.matrix` is invertible (`IsUnit T.matrix.det`) and
`T` is stiffly accurate at some stage `r : Fin s` (`∀ j, a_{rj} = b_j`), then
`lim_{|z| → ∞} R_T(z) = 0`. -/
theorem tendsto_stabilityFunction_cobounded_zero (T : ButcherTableau s)
    (hA : IsUnit T.matrix.det) (hr : ∃ r : Fin s, ∀ j : Fin s, T.matrix r j = T.weights j) :
    Filter.Tendsto T.stabilityFunction (Bornology.cobounded ℂ) (𝓝 0) := by
  obtain ⟨r, hrj⟩ := hr
  let A := T.complexMatrix
  let b := T.complexWeights
  have hA_det_ne : A.det ≠ 0 := by
    have hmap : A = Complex.ofRealHom.mapMatrix T.matrix := rfl
    rw [hmap, ← RingHom.map_det]; exact Complex.ofReal_ne_zero.mpr hA.ne_zero
  have hnegA_det : (-A).det ≠ 0 := by
    rw [Matrix.det_neg]; exact mul_ne_zero (neg_one_pow_ne_zero _) hA_det_ne
  let Q : ℂ → Matrix (Fin s) (Fin s) ℂ := fun z ↦ z⁻¹ • (1 : Matrix (Fin s) (Fin s) ℂ) - A
  have hinv0 : Filter.Tendsto (fun z : ℂ ↦ z⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    Filter.tendsto_inv₀_cobounded
  have hQ_tendsto : Filter.Tendsto Q (Bornology.cobounded ℂ) (𝓝 (-A)) := by
    simpa [Q, zero_smul, zero_sub] using
      (hinv0.smul_const (1 : Matrix (Fin s) (Fin s) ℂ)).sub_const A
  have hQ_det_ev : ∀ᶠ z in Bornology.cobounded ℂ, (Q z).det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt.tendsto.comp hQ_tendsto).eventually_ne hnegA_det
  have hz_ne_ev : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ 0 := by
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz h0
    subst h0; norm_num at hz
  have hinv_cont : ContinuousAt Inv.inv (-A) := by
    refine continuousAt_matrix_inv (-A) ?_
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hnegA_det
  have hQinv_tendsto : Filter.Tendsto (fun z ↦ (Q z)⁻¹) (Bornology.cobounded ℂ) (𝓝 (-A)⁻¹) :=
    hinv_cont.tendsto.comp hQ_tendsto
  have hrow : Matrix.vecMul b A⁻¹ = Pi.single r 1 := by
    have hbA : Matrix.vecMul (Pi.single r 1) A = b := by
      ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply, A, b, ← hrj j]
    calc
      Matrix.vecMul b A⁻¹ = Matrix.vecMul (Matrix.vecMul (Pi.single r 1) A) A⁻¹ := by rw [hbA]
      _ = Matrix.vecMul (Pi.single r 1) (A * A⁻¹) := Matrix.vecMul_vecMul _ _ _
      _ = Pi.single r 1 := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA_det_ne), Matrix.vecMul_one]
  have hlim_val : 1 + dotProduct b ((-A)⁻¹ *ᵥ 1) = 0 := by
    have hneg_inv : (-A)⁻¹ = -(A⁻¹) := Matrix.inv_eq_right_inv
      (by rw [neg_mul_neg, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA_det_ne)])
    rw [hneg_inv, Matrix.neg_mulVec, dotProduct_neg, Matrix.dotProduct_mulVec, hrow]
    simp [dotProduct]
  have hfn_tendsto :
      Filter.Tendsto (fun z ↦ 1 + dotProduct b ((Q z)⁻¹ *ᵥ 1)) (Bornology.cobounded ℂ) (𝓝 0) := by
    rw [← hlim_val]
    have hm : Continuous fun M : Matrix (Fin s) (Fin s) ℂ ↦ 1 + dotProduct b (M *ᵥ 1) :=
      continuous_const.add
        (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
    exact hm.continuousAt.tendsto.comp hQinv_tendsto
  refine hfn_tendsto.congr' ?_
  filter_upwards [hQ_det_ev, hz_ne_ev] with z hQz hz
  have hPz : T.stabilityPencil z = z • Q z := by
    dsimp only [stabilityPencil, Q, A]; rw [smul_sub, smul_smul, mul_inv_cancel₀ hz, one_smul]
  have hP_unit : IsUnit (T.stabilityPencil z).det := by
    rw [hPz, Matrix.det_smul, Fintype.card_fin]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero s hz) hQz)
  have hP_inv : (T.stabilityPencil z)⁻¹ = z⁻¹ • (Q z)⁻¹ := by
    rw [hPz]; refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hz, one_smul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQz)]
  rw [T.stabilityFunction_of_isUnit hP_unit, hP_inv, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
end RationalAndStiffAccuracy

/-! ### Burrage–Butcher Polarization Identity and Nonlinear $B$-Stability -/
section BurrageButcher
variable {s : ℕ}
section InnerProduct
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- **Exact Burrage–Butcher Polarization Identity**: for any real inner product space `H`,
`f : H → H`, step size `h : ℝ`, initial states `y₀, y₀' : H`, and stage solutions `Y, Y'`,
`‖y₁ - y₁'‖^2 = ‖y₀ - y₀'‖^2 + 2 h ∑_i b_i ⟪ΔF_i, ΔY_i⟫ - h^2 ∑_{i,j} m_{ij} ⟪ΔF_i, ΔF_j⟫`. -/
theorem norm_stageOut_sub_sq (T : ButcherTableau s) {f : H → H} {h : ℝ} {y₀ y₀' : H}
    {Y Y' : Fin s → H} (hY : T.IsStageSolution f h y₀ Y) (hY' : T.IsStageSolution f h y₀' Y') :
    ‖T.stageOut f h y₀ Y - T.stageOut f h y₀' Y'‖ ^ 2 =
      ‖y₀ - y₀'‖ ^ 2 +
        2 * h * (∑ i : Fin s, T.weights i * @inner ℝ H _ (f (Y i) - f (Y' i)) (Y i - Y' i)) -
        h ^ 2 * ∑ i : Fin s, ∑ j : Fin s,
          T.burrageButcherMatrix i j * @inner ℝ H _ (f (Y i) - f (Y' i)) (f (Y j) - f (Y' j)) := by
  let dy₀ : H := y₀ - y₀'
  let dY : Fin s → H := fun i ↦ Y i - Y' i
  let dF : Fin s → H := fun i ↦ f (Y i) - f (Y' i)
  have hout : T.stageOut f h y₀ Y - T.stageOut f h y₀' Y' =
      dy₀ + h • ∑ i : Fin s, T.weights i • dF i := by
    rw [stageOut_apply, stageOut_apply, add_sub_add_comm, ← smul_sub, ← Finset.sum_sub_distrib]
    simp_rw [← smul_sub]; rfl
  have hstage_diff : ∀ i : Fin s, dy₀ = dY i - h • ∑ j : Fin s, T.matrix i j • dF j := fun i ↦ by
    have hi := isStageSolution_iff_forall.mp hY i
    have hi' := isStageSolution_iff_forall.mp hY' i
    have hsub : Y i - Y' i = (y₀ - y₀') + h • ∑ j : Fin s, T.matrix i j • (f (Y j) - f (Y' j)) := by
      rw [← hi, ← hi', add_sub_add_comm, ← smul_sub, ← Finset.sum_sub_distrib]
      simp_rw [← smul_sub]
    dsimp only [dy₀, dY, dF]; rw [hsub]; abel
  rw [hout, @norm_add_sq_real H, ← real_inner_self_eq_norm_sq (h • ∑ i : Fin s, T.weights i • dF i)]
  have hcross : 2 * @inner ℝ H _ dy₀ (h • ∑ i : Fin s, T.weights i • dF i) =
      2 * h * (∑ i : Fin s, T.weights i * @inner ℝ H _ (dF i) (dY i)) -
        h ^ 2 * ∑ i : Fin s, ∑ j : Fin s,
          (T.weights i * T.matrix i j + T.weights j * T.matrix j i) *
            @inner ℝ H _ (dF i) (dF j) := by
    rw [real_inner_smul_right, inner_sum]
    simp_rw [real_inner_smul_right]
    have hsub_dy0 : (∑ i : Fin s, T.weights i * @inner ℝ H _ dy₀ (dF i)) =
        (∑ i : Fin s, T.weights i * @inner ℝ H _ (dF i) (dY i)) -
          h * ∑ i : Fin s, ∑ j : Fin s,
            T.weights i * T.matrix i j * @inner ℝ H _ (dF i) (dF j) := by
      have hterm : ∀ i : Fin s,
          T.weights i * @inner ℝ H _ dy₀ (dF i) =
            T.weights i * @inner ℝ H _ (dF i) (dY i) -
              h * ∑ j : Fin s, T.weights i * T.matrix i j * @inner ℝ H _ (dF i) (dF j) := fun i ↦ by
        nth_rw 1 [hstage_diff i]
        rw [inner_sub_left, real_inner_comm (dY i) (dF i), real_inner_smul_left, sum_inner]
        simp_rw [real_inner_smul_left, real_inner_comm _ (dF i)]
        rw [mul_sub, ← mul_assoc, mul_comm (T.weights i) h, mul_assoc, Finset.mul_sum]
        congr 2
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsymm : (∑ i : Fin s, ∑ j : Fin s,
          (T.weights i * T.matrix i j + T.weights j * T.matrix j i) *
            @inner ℝ H _ (dF i) (dF j)) =
        2 * ∑ i : Fin s, ∑ j : Fin s,
          T.weights i * T.matrix i j * @inner ℝ H _ (dF i) (dF j) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      have hswap : (∑ i : Fin s, ∑ j : Fin s,
            T.weights j * T.matrix j i * @inner ℝ H _ (dF i) (dF j)) =
          ∑ i : Fin s, ∑ j : Fin s,
            T.weights i * T.matrix i j * @inner ℝ H _ (dF i) (dF j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_comm (dF j) (dF i)]
      rw [hswap]; ring
    rw [hsub_dy0, hsymm]; ring
  have hquad : @inner ℝ H _ (h • ∑ i : Fin s, T.weights i • dF i)
        (h • ∑ i : Fin s, T.weights i • dF i) =
      h ^ 2 * ∑ i : Fin s, ∑ j : Fin s,
        (T.weights i * T.weights j) * @inner ℝ H _ (dF i) (dF j) := by
    rw [real_inner_smul_left, real_inner_smul_right, sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
    rw [← mul_assoc]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcross, hquad]
  simp_rw [burrageButcherMatrix_apply, sub_mul, Finset.sum_sub_distrib]
  ring

/-- **Burrage–Butcher Nonlinear $B$-Stability**: if `T` is algebraically stable, `0 ≤ h`, and `f`
is dissipative (`⟪f u - f v, u - v⟫ ≤ 0`), then `‖y₁ - y₁'‖ ≤ ‖y₀ - y₀'‖` for all stage
solutions. -/
theorem norm_stageOut_sub_le_of_dissipative (T : ButcherTableau s)
    (hT : T.IsAlgebraicallyStable) {f : H → H} {h : ℝ} (hh : 0 ≤ h)
    (hdiss : ∀ u v : H, @inner ℝ H _ (f u - f v) (u - v) ≤ 0)
    {y₀ y₀' : H} {Y Y' : Fin s → H}
    (hY : T.IsStageSolution f h y₀ Y) (hY' : T.IsStageSolution f h y₀' Y') :
    ‖T.stageOut f h y₀ Y - T.stageOut f h y₀' Y'‖ ≤ ‖y₀ - y₀'‖ := by
  have hpol := T.norm_stageOut_sub_sq hY hY'
  have h1 : 2 * h * (∑ i : Fin s, T.weights i * @inner ℝ H _ (f (Y i) - f (Y' i)) (Y i - Y' i)) ≤
      0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (Finset.sum_nonpos fun i _ ↦
        mul_nonpos_of_nonneg_of_nonpos (hT.1 i) (hdiss (Y i) (Y' i)))
  have h2 : 0 ≤ h ^ 2 * ∑ i : Fin s, ∑ j : Fin s,
      T.burrageButcherMatrix i j * @inner ℝ H _ (f (Y i) - f (Y' i)) (f (Y j) - f (Y' j)) :=
    mul_nonneg (sq_nonneg h) (hT.2.sum_inner_nonneg fun i ↦ f (Y i) - f (Y' i))
  have hsq : ‖T.stageOut f h y₀ Y - T.stageOut f h y₀' Y'‖ ^ 2 ≤ ‖y₀ - y₀'‖ ^ 2 := by linarith
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
end InnerProduct
private lemma complex_inner_mul_self (z w : ℂ) : @inner ℝ ℂ _ (z * w) w = z.re * ‖w‖ ^ 2 := by
  simp only [Complex.inner, map_mul]
  rw [show w * (starRingEnd ℂ z * starRingEnd ℂ w) =
    starRingEnd ℂ z * (w * starRingEnd ℂ w) by ring, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.re_mul_ofReal, Complex.conj_re]

/-- An algebraically stable Butcher tableau with strictly positive weights (`∀ i, 0 < b_i`) has
nonsingular stability pencil throughout the open left half-plane `z.re < 0`. -/
theorem det_stabilityPencil_ne_zero_of_re_neg (T : ButcherTableau s)
    (hT : T.IsAlgebraicallyStable) (hb_pos : ∀ i : Fin s, 0 < T.weights i)
    {z : ℂ} (hz : z.re < 0) : (T.stabilityPencil z).det ≠ 0 := by
  intro hdet0
  obtain ⟨u, hu_ne, hu_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let f : ℂ → ℂ := fun w ↦ z * w
  have hu_stage : T.IsStageSolution f 1 0 u := by
    rw [isStageSolution_iff_forall]; intro i
    have hi := congr_fun hu_ker i
    simp only [stabilityPencil, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, sub_eq_zero] at hi
    rw [zero_add, one_smul, hi]
    simp only [f, Matrix.mulVec, dotProduct, complexMatrix_apply, Complex.real_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h0_stage : T.IsStageSolution f 1 0 (0 : Fin s → ℂ) := by
    rw [isStageSolution_iff_forall]; simp [f]
  have hpol := T.norm_stageOut_sub_sq (H := ℂ) hu_stage h0_stage
  have hquad_nonneg : 0 ≤ ∑ i : Fin s, ∑ j : Fin s,
      T.burrageButcherMatrix i j * @inner ℝ ℂ _ (f (u i) - f 0) (f (u j) - f 0) :=
    hT.2.sum_inner_nonneg fun i ↦ f (u i) - f 0
  have hinner : ∀ i : Fin s, @inner ℝ ℂ _ (f (u i) - f 0) (u i - 0) = z.re * ‖u i‖ ^ 2 := fun i ↦ by
    simpa [f] using complex_inner_mul_self z (u i)
  have hsum_ge : 0 ≤ ∑ i : Fin s, T.weights i * (z.re * ‖u i‖ ^ 2) := by
    have hnorm0 : 0 ≤ ‖T.stageOut f 1 0 u - T.stageOut f 1 0 0‖ ^ 2 := sq_nonneg _
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, mul_one, one_pow, one_mul, Pi.zero_apply, hinner] at hpol
    linarith
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin s, u i₀ ≠ 0 := Function.ne_iff.mp hu_ne
  have hsum_neg : ∑ i : Fin s, T.weights i * (z.re * ‖u i‖ ^ 2) < 0 :=
    Finset.sum_neg' (fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hT.1 i)
      (mul_nonpos_of_nonpos_of_nonneg hz.le (sq_nonneg _)))
      ⟨i₀, Finset.mem_univ i₀, mul_neg_of_pos_of_neg (hb_pos i₀)
        (mul_neg_of_neg_of_pos hz (sq_pos_of_pos (norm_pos_iff.mpr hi₀)))⟩
  linarith

/-- **Algebraic Stability Implies $A$-Stability**: if `T` is algebraically stable and
`(T.stabilityPencil z).det ≠ 0` on `z.re ≤ 0`, then `T` is $A$-stable. -/
theorem IsAlgebraicallyStable.isAStable {T : ButcherTableau s} (hT : T.IsAlgebraicallyStable)
    (hdet : ∀ z : ℂ, z.re ≤ 0 → (T.stabilityPencil z).det ≠ 0) : T.IsAStable := by
  intro z hz
  have hz_ne := hdet z hz
  refine ⟨hz_ne, ?_⟩
  have hu : IsUnit (T.stabilityPencil z).det := isUnit_iff_ne_zero.mpr hz_ne
  let f : ℂ → ℂ := fun w ↦ z * w
  let Y : Fin s → ℂ := (T.stabilityPencil z)⁻¹ *ᵥ 1
  have hmul : T.stabilityPencil z *ᵥ Y = 1 := by
    dsimp only [Y]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hY_stage : T.IsStageSolution f 1 1 Y := by
    rw [isStageSolution_iff_forall]; intro i
    have hi := congr_fun hmul i
    simp only [stabilityPencil, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul] at hi
    have hsum : (∑ j : Fin s, T.matrix i j • (z * Y j)) = z * (T.complexMatrix *ᵥ Y) i := by
      simp only [Matrix.mulVec, dotProduct, complexMatrix_apply, Complex.real_smul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp only [f]; rw [one_smul, hsum]; linear_combination -hi
  have h0_stage : T.IsStageSolution f 1 0 (0 : Fin s → ℂ) := by
    rw [isStageSolution_iff_forall]; simp [f]
  have hdiss : ∀ u v : ℂ, @inner ℝ ℂ _ (f u - f v) (u - v) ≤ 0 := fun u v ↦ by
    dsimp only [f]; rw [← mul_sub, complex_inner_mul_self]
    exact mul_nonpos_of_nonpos_of_nonneg hz (sq_nonneg _)
  have hB := T.norm_stageOut_sub_le_of_dissipative hT zero_le_one hdiss hY_stage h0_stage
  have houtY : T.stageOut f 1 1 Y = T.stabilityFunction z := by
    rw [T.stabilityFunction_of_isUnit hu, stageOut_apply, one_smul]
    congr 1
    simp only [f, dotProduct, complexWeights_apply, Complex.real_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hout0 : T.stageOut f 1 0 (0 : Fin s → ℂ) = 0 := by simp [f]
  rw [houtY, hout0, sub_zero, sub_zero, norm_one] at hB
  exact hB
end BurrageButcher
end ButcherTableau

/-! ### Cooper–Lasagni–Sanz-Serna Quadratic Invariants and Symplectic Runge–Kutta Flows -/
section CooperSanzSerna

namespace ButcherTableau
/-- **Conservation of Quadratic Invariants**: if `T` is a symplectic Butcher tableau, `B` is a
symmetric bilinear form on a real module `E`, and `B y (f y) = 0` everywhere, then
`B y₁ y₁ = B y₀ y₀` for every stage solution `Y` at `(h, y₀)` with output `y₁`. -/
theorem IsSymplecticTableau.bilinear_stageOut_self {s : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] {T : ButcherTableau s} (hT : T.IsSymplecticTableau)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB_symm : ∀ u v : E, B u v = B v u)
    {f : E → E} (hfB : ∀ y : E, B y (f y) = 0) {h : ℝ} {y₀ : E} {Y : Fin s → E}
    (hY : T.IsStageSolution f h y₀ Y) :
    B (T.stageOut f h y₀ Y) (T.stageOut f h y₀ Y) = B y₀ y₀ := by
  let F : Fin s → E := fun i ↦ f (Y i)
  have hy0 : ∀ i : Fin s, y₀ = Y i - h • ∑ j : Fin s, T.matrix i j • F j := fun i ↦ by
    have hi := isStageSolution_iff_forall.mp hY i
    dsimp only [F]; rw [← hi]; abel
  have hexp : B (T.stageOut f h y₀ Y) (T.stageOut f h y₀ Y) =
      B y₀ y₀ + 2 * h * (∑ i : Fin s, T.weights i * B y₀ (F i)) +
        h ^ 2 * ∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.weights j) * B (F i) (F j) := by
    rw [stageOut_apply]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_sum,
      LinearMap.sum_apply, smul_eq_mul, F]
    have hsym_y0 : (∑ i : Fin s, T.weights i * B (f (Y i)) y₀) =
        ∑ i : Fin s, T.weights i * B y₀ (f (Y i)) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hB_symm (f (Y i)) y₀]
    have hq : (∑ x : Fin s, T.weights x * ((B y₀) (f (Y x)) +
          h * ∑ x_1 : Fin s, T.weights x_1 * (B (f (Y x_1))) (f (Y x)))) =
        (∑ i : Fin s, T.weights i * B y₀ (f (Y i))) +
          h * ∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.weights j) * B (f (Y i)) (f (Y j)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm (T.weights _) h,
        mul_assoc, ← Finset.mul_sum]
      congr 2; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsym_y0, hq]; ring
  have hcross : 2 * h * (∑ i : Fin s, T.weights i * B y₀ (F i)) =
      -h ^ 2 * ∑ i : Fin s, ∑ j : Fin s,
        (T.weights i * T.matrix i j + T.weights j * T.matrix j i) * B (F i) (F j) := by
    have hterm : ∀ i : Fin s,
        T.weights i * B y₀ (F i) =
          -h * ∑ j : Fin s, T.weights i * T.matrix i j * B (F i) (F j) := fun i ↦ by
      nth_rw 1 [hy0 i]
      simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, map_sum,
        LinearMap.sum_apply, smul_eq_mul, F, hfB (Y i), zero_sub]
      simp_rw [hB_symm _ (f (Y i))]
      rw [mul_neg, neg_eq_iff_eq_neg, neg_mul, neg_neg]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hsymm : (∑ i : Fin s, ∑ j : Fin s,
          (T.weights i * T.matrix i j + T.weights j * T.matrix j i) * B (F i) (F j)) =
        2 * ∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * B (F i) (F j) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      have hswap : (∑ i : Fin s, ∑ j : Fin s, T.weights j * T.matrix j i * B (F i) (F j)) =
          ∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * B (F i) (F j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hB_symm (F j) (F i)]
      rw [hswap]; ring
    rw [hsymm]; ring
  have hm0 := isSymplecticTableau_iff_forall.mp hT
  have hsplit_sum : (∑ i : Fin s, ∑ j : Fin s,
        (T.weights i * T.matrix i j + T.weights j * T.matrix j i) * B (F i) (F j)) -
      (∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.weights j) * B (F i) (F j)) = 0 := by
    have hzero : (∑ i : Fin s, ∑ j : Fin s,
        (T.weights i * T.matrix i j + T.weights j * T.matrix j i - T.weights i * T.weights j) *
          B (F i) (F j)) = 0 := by simp [hm0]
    simpa [sub_mul, Finset.sum_sub_distrib] using hzero
  rw [hexp, hcross]
  linear_combination -h ^ 2 * hsplit_sum
end ButcherTableau

section SymplecticFlows
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Any differentiable Hamiltonian vector field `f` satisfying `ω (f y) v = DH(y) v` for a `C^2`
Hamiltonian `H : E → ℝ` on an open set `U` is infinitesimally `ω`-symplectic on `U`. -/
theorem infinitesimally_symplectic_of_hamiltonian {ω : E →L[ℝ] E →L[ℝ] ℝ}
    (hω : ∀ u v : E, ω u v = -ω v u) {U : Set E} (hU : IsOpen U) {H : E → ℝ}
    (hH : ContDiffOn ℝ 2 H U) {f : E → E} (hf : DifferentiableOn ℝ f U)
    (hham : ∀ y ∈ U, ∀ v : E, ω (f y) v = fderiv ℝ H y v) :
    ∀ y ∈ U, ∀ ξ η : E, ω (fderiv ℝ f y ξ) η + ω ξ (fderiv ℝ f y η) = 0 := by
  intro y hy ξ η
  have hU_nhds : U ∈ 𝓝 y := hU.mem_nhds hy
  have hf_at : HasFDerivAt f (fderiv ℝ f y) y := (hf.differentiableAt hU_nhds).hasFDerivAt
  have hH_cd : ContDiffAt ℝ 2 H y := hH.contDiffAt hU_nhds
  have hsymm : IsSymmSndFDerivAt ℝ H y := hH_cd.isSymmSndFDerivAt (by simp)
  have hωf : HasFDerivAt (fun x ↦ ω (f x)) (ω.comp (fderiv ℝ f y)) y :=
    ω.hasFDerivAt.comp y hf_at
  have hcongr : (fun x ↦ ω (f x)) =ᶠ[𝓝 y] fderiv ℝ H := by
    filter_upwards [hU_nhds] with x hx; ext v; exact hham x hx v
  have hH2 : HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) y) y :=
    ((hH_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have heq : ω.comp (fderiv ℝ f y) = fderiv ℝ (fderiv ℝ H) y :=
    (hωf.congr_of_eventuallyEq hcongr.symm).unique hH2
  have h1 : ω (fderiv ℝ f y ξ) η = fderiv ℝ (fderiv ℝ H) y ξ η :=
    DFunLike.congr_fun (DFunLike.congr_fun heq ξ) η
  have h2 : ω (fderiv ℝ f y η) ξ = fderiv ℝ (fderiv ℝ H) y η ξ :=
    DFunLike.congr_fun (DFunLike.congr_fun heq η) ξ
  rw [hω ξ (fderiv ℝ f y η), h1, h2, hsymm.eq ξ η, add_neg_cancel]

namespace ButcherTableau
/-- Fréchet differentiability of the Runge–Kutta step map `y ↦ T.stageOut f h y (Y y)` at `y₀` when
`f` is differentiable on an open set `U` containing `Y y₀ i` and `Y` is differentiable at `y₀`. -/
theorem hasFDerivAt_stageOut {s : ℕ} (T : ButcherTableau s) {U : Set E} (hU : IsOpen U)
    {f : E → E} (hf : DifferentiableOn ℝ f U) (h : ℝ) {Y : E → Fin s → E} {y₀ : E}
    (hY_diff : DifferentiableAt ℝ Y y₀) (hY_mem : ∀ i : Fin s, Y y₀ i ∈ U) :
    HasFDerivAt (fun y ↦ T.stageOut f h y (Y y))
      (ContinuousLinearMap.id ℝ E +
        h • ∑ i : Fin s, T.weights i •
          (fderiv ℝ f (Y y₀ i)).comp
            ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ Y y₀))) y₀ := by
  have hYi : ∀ i : Fin s,
      HasFDerivAt (fun y ↦ f (Y y i))
        ((fderiv ℝ f (Y y₀ i)).comp
          ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ Y y₀))) y₀ := fun i ↦ by
    have hp : HasFDerivAt (fun y ↦ Y y i)
        ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ Y y₀)) y₀ :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ E) i).hasFDerivAt).comp y₀
        hY_diff.hasFDerivAt
    exact (hf.differentiableAt (hU.mem_nhds (hY_mem i))).hasFDerivAt.comp y₀ hp
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin s, T.weights i • f (Y y i))
      (∑ i : Fin s, T.weights i •
        (fderiv ℝ f (Y y₀ i)).comp
          ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ Y y₀))) y₀ :=
    HasFDerivAt.fun_sum fun i _ ↦ (hYi i).const_smul (T.weights i)
  exact (hasFDerivAt_id y₀).add (hsum.const_smul h)

/-- **Cooper–Lasagni–Sanz-Serna Symplectic Flow Theorem**: if `T` is a symplectic Butcher tableau,
`f` is differentiable and infinitesimally `ω`-symplectic on open `U ⊆ E`, and `Y : E → Fin s → E`
is differentiable at `y₀` with `Y y₀ i ∈ U` and solves the stage equation on a neighborhood of
`y₀`, then `D(Φ_h)(y₀)` preserves `ω`. -/
theorem IsSymplecticTableau.omega_fderiv_stageOut {s : ℕ} {T : ButcherTableau s}
    (hT : T.IsSymplecticTableau) {ω : E →L[ℝ] E →L[ℝ] ℝ}
    {U : Set E} (hU : IsOpen U) {f : E → E} (hf : DifferentiableOn ℝ f U)
    (hsymp : ∀ y ∈ U, ∀ ξ η : E, ω (fderiv ℝ f y ξ) η + ω ξ (fderiv ℝ f y η) = 0)
    {h : ℝ} {Y : E → Fin s → E} {y₀ : E} (hY_diff : DifferentiableAt ℝ Y y₀)
    (hY_mem : ∀ i : Fin s, Y y₀ i ∈ U) (hY_sol : ∀ᶠ y in 𝓝 y₀, T.IsStageSolution f h y (Y y)) :
    ∀ ξ η : E,
      ω (fderiv ℝ (fun y ↦ T.stageOut f h y (Y y)) y₀ ξ)
        (fderiv ℝ (fun y ↦ T.stageOut f h y (Y y)) y₀ η) = ω ξ η := by
  intro ξ η
  let Ψ : Fin s → E →L[ℝ] E := fun i ↦ (ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ Y y₀)
  let K : Fin s → E →L[ℝ] E := fun i ↦ (fderiv ℝ f (Y y₀ i)).comp (Ψ i)
  have hYi_deriv : ∀ i : Fin s, HasFDerivAt (fun y ↦ Y y i) (Ψ i) y₀ := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ E) i).hasFDerivAt).comp y₀
      hY_diff.hasFDerivAt
  have hfYi_deriv : ∀ i : Fin s, HasFDerivAt (fun y ↦ f (Y y i)) (K i) y₀ := fun i ↦
    (hf.differentiableAt (hU.mem_nhds (hY_mem i))).hasFDerivAt.comp y₀ (hYi_deriv i)
  have hΨ_eq : ∀ i : Fin s,
      Ψ i = ContinuousLinearMap.id ℝ E + h • ∑ j : Fin s, T.matrix i j • K j := fun i ↦ by
    have hstage_deriv : HasFDerivAt (fun y ↦ y + h • ∑ j : Fin s, T.matrix i j • f (Y y j))
        (ContinuousLinearMap.id ℝ E + h • ∑ j : Fin s, T.matrix i j • K j) y₀ :=
      (hasFDerivAt_id y₀).add
        ((HasFDerivAt.fun_sum fun j _ ↦ (hfYi_deriv j).const_smul (T.matrix i j)).const_smul h)
    have hev : (fun y ↦ Y y i) =ᶠ[𝓝 y₀] fun y ↦ y + h • ∑ j : Fin s, T.matrix i j • f (Y y j) :=
      hY_sol.mono fun y hy ↦ (isStageSolution_iff_forall.mp hy i).symm
    exact (hYi_deriv i).unique (hstage_deriv.congr_of_eventuallyEq hev)
  have hout_eq : fderiv ℝ (fun y ↦ T.stageOut f h y (Y y)) y₀ =
      ContinuousLinearMap.id ℝ E + h • ∑ i : Fin s, T.weights i • K i :=
    (T.hasFDerivAt_stageOut hU hf h hY_diff hY_mem).fderiv
  have hexp : ω ((ContinuousLinearMap.id ℝ E + h • ∑ i : Fin s, T.weights i • K i) ξ)
        ((ContinuousLinearMap.id ℝ E + h • ∑ i : Fin s, T.weights i • K i) η) =
      ω ξ η + h * (∑ i : Fin s, T.weights i * (ω (K i ξ) η + ω ξ (K i η))) +
        h ^ 2 * ∑ i : Fin s, ∑ j : Fin s,
          (T.weights i * T.weights j) * ω (K i ξ) (K j η) := by
    simp only [add_apply, ContinuousLinearMap.coe_id', id_eq, smul_apply, sum_apply, map_add,
      map_smul, map_sum, smul_eq_mul]
    have h1 : (∑ x : Fin s, T.weights x * ((ω ξ) ((K x) η) +
          h * ∑ x_1 : Fin s, T.weights x_1 * (ω ((K x_1) ξ)) ((K x) η))) =
        (∑ i : Fin s, T.weights i * ω ξ (K i η)) +
          h * ∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.weights j) * ω (K i ξ) (K j η) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm (T.weights _) h,
        mul_assoc, ← Finset.mul_sum]
      congr 2; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : (∑ i : Fin s, T.weights i * ω (K i ξ) η) +
          (∑ i : Fin s, T.weights i * ω ξ (K i η)) =
        ∑ i : Fin s, T.weights i * (ω (K i ξ) η + ω ξ (K i η)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1]; linear_combination h * h2
  have hKΨ : ∀ i : Fin s, ω (K i ξ) (Ψ i η) + ω (Ψ i ξ) (K i η) = 0 := fun i ↦
    hsymp (Y y₀ i) (hY_mem i) (Ψ i ξ) (Ψ i η)
  have hξ_sub : ∀ i : Fin s, ξ = Ψ i ξ - h • ∑ j : Fin s, T.matrix i j • K j ξ := fun i ↦ by
    have hi := DFunLike.congr_fun (hΨ_eq i) ξ
    simp only [add_apply, ContinuousLinearMap.coe_id', id_eq, smul_apply, sum_apply] at hi
    rw [hi]; abel
  have hη_sub : ∀ i : Fin s, η = Ψ i η - h • ∑ j : Fin s, T.matrix i j • K j η := fun i ↦ by
    have hi := DFunLike.congr_fun (hΨ_eq i) η
    simp only [add_apply, ContinuousLinearMap.coe_id', id_eq, smul_apply, sum_apply] at hi
    rw [hi]; abel
  have hlin_term : ∀ i : Fin s,
      ω (K i ξ) η + ω ξ (K i η) =
        -h * ∑ j : Fin s, T.matrix i j * (ω (K i ξ) (K j η) + ω (K j ξ) (K i η)) := fun i ↦ by
    have hterm1 : ω (K i ξ) η =
        ω (K i ξ) (Ψ i η) - h * ∑ j : Fin s, T.matrix i j * ω (K i ξ) (K j η) := by
      conv_lhs => arg 2; rw [hη_sub i]
      simp [map_sub, map_smul, map_sum, smul_eq_mul]
    have hterm2 : ω ξ (K i η) =
        ω (Ψ i ξ) (K i η) - h * ∑ j : Fin s, T.matrix i j * ω (K j ξ) (K i η) := by
      conv_lhs => arg 1; rw [hξ_sub i]
      simp [sub_apply, smul_apply, sum_apply, smul_eq_mul]
    have hsum_add : (∑ j : Fin s, T.matrix i j * ω (K i ξ) (K j η)) +
          (∑ j : Fin s, T.matrix i j * ω (K j ξ) (K i η)) =
        ∑ j : Fin s, T.matrix i j * (ω (K i ξ) (K j η) + ω (K j ξ) (K i η)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hterm1, hterm2]
    linear_combination hKΨ i - h * hsum_add
  have hcross_sum : h * (∑ i : Fin s, T.weights i * (ω (K i ξ) η + ω ξ (K i η))) =
      -h ^ 2 * ∑ i : Fin s, ∑ j : Fin s,
        (T.weights i * T.matrix i j + T.weights j * T.matrix j i) * ω (K i ξ) (K j η) := by
    have hstep1 : (∑ i : Fin s, T.weights i * (ω (K i ξ) η + ω ξ (K i η))) =
        -h * ∑ i : Fin s, ∑ j : Fin s,
          T.weights i * T.matrix i j * (ω (K i ξ) (K j η) + ω (K j ξ) (K i η)) := by
      simp_rw [hlin_term]
      have hpull : ∀ i : Fin s,
          T.weights i * (-h * ∑ j : Fin s, T.matrix i j * (ω (K i ξ) (K j η) + ω (K j ξ) (K i η))) =
            -h * ∑ j : Fin s,
              T.weights i * T.matrix i j * (ω (K i ξ) (K j η) + ω (K j ξ) (K i η)) := fun i ↦ by
        rw [← mul_assoc, mul_comm (T.weights i) (-h), mul_assoc, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hpull, ← Finset.mul_sum]
    have hswap_sum : (∑ i : Fin s, ∑ j : Fin s,
          T.weights i * T.matrix i j * (ω (K i ξ) (K j η) + ω (K j ξ) (K i η))) =
        ∑ i : Fin s, ∑ j : Fin s,
          (T.weights i * T.matrix i j + T.weights j * T.matrix j i) * ω (K i ξ) (K j η) := by
      simp_rw [mul_add, Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib]
      congr 1; rw [Finset.sum_comm]
    rw [hstep1, hswap_sum]; ring
  have hm0 := isSymplecticTableau_iff_forall.mp hT
  have hzero : (∑ i : Fin s, ∑ j : Fin s,
        (T.weights i * T.matrix i j + T.weights j * T.matrix j i) * ω (K i ξ) (K j η)) -
      (∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.weights j) * ω (K i ξ) (K j η)) = 0 := by
    have hz : (∑ i : Fin s, ∑ j : Fin s,
        (T.weights i * T.matrix i j + T.weights j * T.matrix j i - T.weights i * T.weights j) *
          ω (K i ξ) (K j η)) = 0 := by simp [hm0]
    simpa [sub_mul, Finset.sum_sub_distrib] using hz
  rw [hout_eq, hexp, hcross_sum]
  linear_combination -h ^ 2 * hzero
end ButcherTableau

end SymplecticFlows
section DarbouxCoordinates
/-- Canonical continuous skew-symmetric Darboux bilinear form `ω_J(ξ, η) = ξᵀ J η` on
`(Fin d ⊕ Fin d) → ℝ` defined via `Matrix.J (Fin d) ℝ`. -/
noncomputable def canonicalSymplecticForm (d : ℕ) :
    ((Fin d ⊕ Fin d) → ℝ) →L[ℝ] ((Fin d ⊕ Fin d) → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦ LinearMap.toContinuousLinearMap
        { toFun := fun η ↦ dotProduct ξ (Matrix.J (Fin d) ℝ *ᵥ η)
          map_add' := fun _ _ ↦ by rw [Matrix.mulVec_add, dotProduct_add]
          map_smul' := fun _ _ ↦ by rw [Matrix.mulVec_smul, dotProduct_smul]; rfl }
      map_add' := fun _ _ ↦ by ext; simp [add_dotProduct]
      map_smul' := fun _ _ ↦ by ext; simp [smul_dotProduct] }

/-- Definitional unfolding of `canonicalSymplecticForm d ξ`. -/
lemma canonicalSymplecticForm_def (d : ℕ) (ξ : (Fin d ⊕ Fin d) → ℝ) :
    ⇑(canonicalSymplecticForm d ξ) = fun η ↦ dotProduct ξ (Matrix.J (Fin d) ℝ *ᵥ η) := rfl

/-- Evaluation formula $\omega_J(\xi, \eta) = \xi^\top J \eta$ for `canonicalSymplecticForm`. -/
@[simp, grind =] lemma canonicalSymplecticForm_apply (d : ℕ) (ξ η : (Fin d ⊕ Fin d) → ℝ) :
    canonicalSymplecticForm d ξ η = dotProduct ξ (Matrix.J (Fin d) ℝ *ᵥ η) := rfl

/-- Skew-symmetry `ω_J(u, v) = -ω_J(v, u)` of `canonicalSymplecticForm d`. -/
theorem canonicalSymplecticForm_skew (d : ℕ) (u v : (Fin d ⊕ Fin d) → ℝ) :
    canonicalSymplecticForm d u v = -canonicalSymplecticForm d v u := by
  simp only [canonicalSymplecticForm_apply]
  rw [dotProduct_comm u, ← Matrix.vecMul_transpose, Matrix.J_transpose, Matrix.vecMul_neg,
    neg_dotProduct, Matrix.dotProduct_mulVec]

/-- **Darboux Matrix Symplecticity Corollary**: on `(Fin d ⊕ Fin d) → ℝ`, the Jacobian matrix `M`
of a symplectic Runge–Kutta step map satisfies `Mᵀ * J * M = J`. -/
theorem ButcherTableau.IsSymplecticTableau.darboux_fderiv_stageOut {s d : ℕ}
    {T : ButcherTableau s} (hT : T.IsSymplecticTableau)
    {U : Set ((Fin d ⊕ Fin d) → ℝ)} (hU : IsOpen U)
    {f : ((Fin d ⊕ Fin d) → ℝ) → ((Fin d ⊕ Fin d) → ℝ)} (hf : DifferentiableOn ℝ f U)
    (hsymp : ∀ y ∈ U, ∀ ξ η,
      canonicalSymplecticForm d (fderiv ℝ f y ξ) η +
        canonicalSymplecticForm d ξ (fderiv ℝ f y η) = 0)
    {h : ℝ} {Y : ((Fin d ⊕ Fin d) → ℝ) → Fin s → ((Fin d ⊕ Fin d) → ℝ)}
    {y₀ : (Fin d ⊕ Fin d) → ℝ} (hY_diff : DifferentiableAt ℝ Y y₀)
    (hY_mem : ∀ i : Fin s, Y y₀ i ∈ U) (hY_sol : ∀ᶠ y in 𝓝 y₀, T.IsStageSolution f h y (Y y)) :
    let M := LinearMap.toMatrix'
      (fderiv ℝ (fun y ↦ T.stageOut f h y (Y y)) y₀).toLinearMap
    Mᵀ * Matrix.J (Fin d) ℝ * M = Matrix.J (Fin d) ℝ := by
  intro M
  have homega := hT.omega_fderiv_stageOut hU hf hsymp hY_diff hY_mem hY_sol
  ext i j
  have hij := homega (Pi.single i 1) (Pi.single j 1)
  have hM : ∀ v, fderiv ℝ (fun y ↦ T.stageOut f h y (Y y)) y₀ v = M *ᵥ v := fun v ↦ by
    simp [M]
  rw [canonicalSymplecticForm_apply, canonicalSymplecticForm_apply, hM, hM,
    ← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.single_vecMul, one_smul,
    dotProduct_single, mul_one, Matrix.mulVec_single_one, single_dotProduct, one_mul] at hij
  exact hij
end DarbouxCoordinates
end CooperSanzSerna

/-! ### Poincaré Modified-Hamiltonian Potential and Stability Separation Witnesses -/
section PoincareModifiedHamiltonian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- **Poincaré Backward-Error Modified-Hamiltonian Potential**: on an open convex set `U ⊆ E` with
basepoint `y₀`, any differentiable infinitesimally `ω`-symplectic vector field `g : E → E` admits a
differentiable potential `K : E → ℝ` on `U` with `K y₀ = 0` and `DK(y) v = ω (g y) v`. -/
theorem exists_modifiedHamiltonian_on_convex {ω : E →L[ℝ] E →L[ℝ] ℝ}
    (hω : ∀ u v : E, ω u v = -ω v u) {U : Set E} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (y₀ : E) {g : E → E} (hg : DifferentiableOn ℝ g U)
    (hsymp : ∀ y ∈ U, ∀ u v : E, ω (fderiv ℝ g y u) v + ω u (fderiv ℝ g y v) = 0) :
    ∃ K : E → ℝ, DifferentiableOn ℝ K U ∧ K y₀ = 0 ∧
      ∀ y ∈ U, ∀ v : E, fderiv ℝ K y v = ω (g y) v := by
  let α : E → E →L[ℝ] ℝ := fun y ↦ ω (g y)
  have hα_fderiv : ∀ y ∈ U, HasFDerivAt α (ω.comp (fderiv ℝ g y)) y := fun y hy ↦
    ω.hasFDerivAt.comp y (hg.differentiableAt (hU_open.mem_nhds hy)).hasFDerivAt
  have hα_diff : DifferentiableOn ℝ α U :=
    fun y hy ↦ (hα_fderiv y hy).differentiableAt.differentiableWithinAt
  have hα_symm : ∀ y ∈ U, ∀ u v : E, fderiv ℝ α y u v = fderiv ℝ α y v u := fun y hy u v ↦ by
    rw [(hα_fderiv y hy).fderiv]
    dsimp only [ContinuousLinearMap.comp_apply]
    linarith [hsymp y hy u v, hω u (fderiv ℝ g y v)]
  obtain ⟨K₀, hK₀⟩ := hU_conv.exists_forall_hasFDerivAt_of_fderiv_symmetric hU_open hα_diff hα_symm
  refine ⟨fun y ↦ K₀ y - K₀ y₀, fun y hy ↦ ?_, sub_self _, fun y hy v ↦ ?_⟩
  · exact ((hK₀ y hy).sub_const (K₀ y₀)).differentiableAt.differentiableWithinAt
  · rw [((hK₀ y hy).sub_const (K₀ y₀)).fderiv]

/-- **Uniqueness of Normalized Potentials on Open Convex Domains**: any two functions `K₁, K₂`
differentiable on an open convex set `U ⊆ E` with `K₁ y₀ = K₂ y₀` at `y₀ ∈ U` and
`fderiv ℝ K₁ y = fderiv ℝ K₂ y` throughout `U` coincide on `U`. -/
theorem eqOn_of_fderiv_eq_on_convex {U : Set E} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {y₀ : E} (hy₀ : y₀ ∈ U) {K₁ K₂ : E → ℝ}
    (hK₁ : DifferentiableOn ℝ K₁ U) (hK₂ : DifferentiableOn ℝ K₂ U)
    (hbase : K₁ y₀ = K₂ y₀) (hderiv : ∀ y ∈ U, fderiv ℝ K₁ y = fderiv ℝ K₂ y) :
    Set.EqOn K₁ K₂ U := by
  have hdiff : DifferentiableOn ℝ (fun y ↦ K₁ y - K₂ y) U := hK₁.sub hK₂
  have hfderiv0 : ∀ y ∈ U, fderivWithin ℝ (fun x ↦ K₁ x - K₂ x) U y = 0 := fun y hy ↦ by
    have h1 := (hK₁.differentiableAt (hU_open.mem_nhds hy)).hasFDerivAt
    have h2 := (hK₂.differentiableAt (hU_open.mem_nhds hy)).hasFDerivAt
    have hsub : HasFDerivAt (fun x ↦ K₁ x - K₂ x) (fderiv ℝ K₁ y - fderiv ℝ K₂ y) y := h1.sub h2
    rw [fderivWithin_eq_fderiv (hU_open.uniqueDiffOn y hy) hsub.differentiableAt,
      hsub.fderiv, hderiv y hy, sub_self]
  intro y hy
  have hconst : K₁ y - K₂ y = K₁ y₀ - K₂ y₀ :=
    hU_conv.is_const_of_fderivWithin_eq_zero hdiff hfderiv0 hy hy₀
  linarith
end PoincareModifiedHamiltonian
section SeparationWitnesses
/-- The Burrage–Butcher matrix of `implicitMidpointTableau` vanishes identically. -/
@[simp, grind =] theorem implicitMidpointTableau_burrageButcherMatrix :
    implicitMidpointTableau.burrageButcherMatrix = 0 := by ext i j; simp; ring

/-- The 1-stage Implicit Midpoint (Gauss–Legendre) tableau is symplectic. -/
theorem implicitMidpointTableau_isSymplecticTableau :
    implicitMidpointTableau.IsSymplecticTableau := implicitMidpointTableau_burrageButcherMatrix

/-- The 1-stage Implicit Midpoint tableau is algebraically stable. -/
theorem implicitMidpointTableau_isAlgebraicallyStable :
    implicitMidpointTableau.IsAlgebraicallyStable :=
  implicitMidpointTableau_isSymplecticTableau.isAlgebraicallyStable (by simp)

/-- Determinant of the Implicit Midpoint stability pencil: `det(I_1 - z A_ℂ) = 1 - z / 2`. -/
theorem det_implicitMidpointTableau_stabilityPencil (z : ℂ) :
    (implicitMidpointTableau.stabilityPencil z).det = 1 - z / 2 := by
  rw [Matrix.det_unique]; simp; ring

/-- Explicit `(1, 1)`-Padé formula `R(z) = (1 + z / 2) / (1 - z / 2)` for the Implicit Midpoint
stability function at `z ≠ 2`. -/
theorem implicitMidpointTableau_stabilityFunction {z : ℂ} (hz : z ≠ 2) :
    implicitMidpointTableau.stabilityFunction z = (1 + z / 2) / (1 - z / 2) := by
  have hdet_ne : (implicitMidpointTableau.stabilityPencil z).det ≠ 0 := by
    rw [det_implicitMidpointTableau_stabilityPencil]
    intro h0; apply hz; linear_combination -2 * h0
  rw [implicitMidpointTableau.stabilityFunction_eq_det_div hdet_ne,
    det_implicitMidpointTableau_stabilityPencil]
  congr 1; rw [Matrix.det_unique]; simp; ring

/-- On the imaginary axis `z = i y` (`y : ℝ`), `|R(i y)| = 1` for Implicit Midpoint. -/
theorem norm_implicitMidpointTableau_stabilityFunction_imag (y : ℝ) :
    ‖implicitMidpointTableau.stabilityFunction (Complex.I * y)‖ = 1 := by
  have hz : Complex.I * (y : ℂ) ≠ 2 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre
  rw [implicitMidpointTableau_stabilityFunction hz, norm_div]
  have hconj : 1 - Complex.I * (y : ℂ) / 2 = starRingEnd ℂ (1 + Complex.I * (y : ℂ) / 2) := by
    have hy : Complex.I * (y : ℂ) / 2 = (((y / 2 : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    rw [hy, map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
      sub_eq_add_neg]
  have hne : 1 - Complex.I * (y : ℂ) / 2 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre
  have hnorm_eq : ‖1 + Complex.I * (y : ℂ) / 2‖ = ‖1 - Complex.I * (y : ℂ) / 2‖ := by
    rw [hconj, Complex.norm_conj]
  rw [hnorm_eq, div_self (norm_ne_zero_iff.mpr hne)]

/-- The 1-stage Implicit Midpoint tableau is $A$-stable. -/
theorem implicitMidpointTableau_isAStable : implicitMidpointTableau.IsAStable := by
  refine implicitMidpointTableau_isAlgebraicallyStable.isAStable fun z hz ↦ ?_
  rw [det_implicitMidpointTableau_stabilityPencil]
  intro h0; have hre := congrArg Complex.re h0; simp at hre; linarith

/-- The 1-stage Implicit Midpoint tableau is NOT $L$-stable (`|R(i y)| = 1` along `i ℝ`). -/
theorem not_implicitMidpointTableau_isLStable : ¬ implicitMidpointTableau.IsLStable := by
  intro hL
  have hseq : Filter.Tendsto (fun n : ℕ ↦ Complex.I * (n : ℂ)) Filter.atTop
      (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa [norm_mul] using tendsto_natCast_atTop_atTop (R := ℝ)
  have h0 : Filter.Tendsto
      (fun n : ℕ ↦ ‖implicitMidpointTableau.stabilityFunction (Complex.I * (n : ℂ))‖)
      Filter.atTop (𝓝 0) := by
    have hc := continuous_norm.continuousAt.tendsto.comp (hL.2.comp hseq)
    simpa [Function.comp_def] using hc
  have h1 : (fun n : ℕ ↦ ‖implicitMidpointTableau.stabilityFunction (Complex.I * (n : ℂ))‖) =
      fun _ ↦ (1 : ℝ) := funext fun n ↦ norm_implicitMidpointTableau_stabilityFunction_imag n
  rw [h1] at h0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

/-- Entry formula `M_{00} = 1` for Backward Euler's Burrage–Butcher matrix. -/
theorem backwardEulerTableau_burrageButcherMatrix_apply (i j : Fin 1) :
    backwardEulerTableau.burrageButcherMatrix i j = 1 := by simp

/-- Backward Euler is NOT a symplectic tableau (`M = (1) ≠ 0`). -/
theorem not_backwardEulerTableau_isSymplecticTableau :
    ¬ backwardEulerTableau.IsSymplecticTableau := by
  rw [ButcherTableau.isSymplecticTableau_iff_forall]
  intro h; have h00 := h 0 0; simp at h00

/-- Backward Euler is algebraically stable (`b_0 = 1 ≥ 0` and `M = (1) ⪰ 0`). -/
theorem backwardEulerTableau_isAlgebraicallyStable :
    backwardEulerTableau.IsAlgebraicallyStable := by
  refine ⟨by simp, ?_⟩
  have hone : backwardEulerTableau.burrageButcherMatrix = 1 := by
    ext i j; rw [Subsingleton.elim i j]; simp
  rw [hone]
  exact Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_one, fun x ↦ by simp [dotProduct, mul_self_nonneg]⟩

/-- Determinant of Backward Euler's stability pencil: `det(I_1 - z A_ℂ) = 1 - z`. -/
theorem det_backwardEulerTableau_stabilityPencil (z : ℂ) :
    (backwardEulerTableau.stabilityPencil z).det = 1 - z := by
  rw [Matrix.det_unique]; simp

/-- Explicit `(0, 1)`-Padé formula `R(z) = (1 - z)⁻¹` for Backward Euler at `z ≠ 1`. -/
theorem backwardEulerTableau_stabilityFunction {z : ℂ} (hz : z ≠ 1) :
    backwardEulerTableau.stabilityFunction z = (1 - z)⁻¹ := by
  have hdet_ne : (backwardEulerTableau.stabilityPencil z).det ≠ 0 := by
    rw [det_backwardEulerTableau_stabilityPencil]; exact sub_ne_zero.mpr hz.symm
  rw [backwardEulerTableau.stabilityFunction_eq_det_div hdet_ne,
    det_backwardEulerTableau_stabilityPencil]
  have hnum : (backwardEulerTableau.stabilityPencil z +
      z • Matrix.vecMulVec 1 backwardEulerTableau.complexWeights).det = 1 := by
    rw [Matrix.det_unique]; simp
  rw [hnum, one_div]

/-- Backward Euler is $A$-stable. -/
theorem backwardEulerTableau_isAStable : backwardEulerTableau.IsAStable := by
  refine backwardEulerTableau_isAlgebraicallyStable.isAStable fun z hz ↦ ?_
  rw [det_backwardEulerTableau_stabilityPencil]
  intro h0; have hre := congrArg Complex.re h0; simp at hre; linarith

/-- Backward Euler is $L$-stable (`A`-stable and stiffly accurate with `det A = 1`). -/
theorem backwardEulerTableau_isLStable : backwardEulerTableau.IsLStable := by
  refine ⟨backwardEulerTableau_isAStable,
    backwardEulerTableau.tendsto_stabilityFunction_cobounded_zero ?_ ⟨0, fun _ ↦ by simp⟩⟩
  rw [Matrix.det_unique]; simp

/-- Forward Euler is NOT algebraically stable (`M_{00} = -1 < 0`). -/
theorem not_forwardEulerTableau_isAlgebraicallyStable :
    ¬ forwardEulerTableau.IsAlgebraicallyStable := by
  intro h
  have hdet := h.2.det_nonneg
  rw [Matrix.det_unique] at hdet; simp at hdet; linarith

/-- Forward Euler is NOT $A$-stable (`|R(-3)| = |-2| = 2 > 1` on `Re(-3) ≤ 0`). -/
theorem not_forwardEulerTableau_isAStable : ¬ forwardEulerTableau.IsAStable := by
  intro hA
  have h3 := (hA (-3) (by simp)).2
  have hpencil : forwardEulerTableau.stabilityPencil (-3) = 1 := by ext i j; simp
  have hu : IsUnit (forwardEulerTableau.stabilityPencil (-3)).det := by simp [hpencil]
  rw [forwardEulerTableau.stabilityFunction_of_isUnit hu, hpencil, inv_one,
    Matrix.one_mulVec] at h3
  simp only [Fin.sum_univ_one, ButcherTableau.complexWeights_apply,
    forwardEulerTableau_weights_apply, Complex.ofReal_one, Pi.one_apply, dotProduct, mul_one] at h3
  norm_num at h3

/-- Existential separation witnesses on `ButcherTableau 1` for `IsSymplecticTableau`,
`IsAlgebraicallyStable`, `IsAStable`, and `IsLStable`. -/
theorem exists_stability_separation_witnesses :
    (∃ T : ButcherTableau 1, T.IsSymplecticTableau ∧ T.IsAStable ∧ ¬ T.IsLStable) ∧
      (∃ T : ButcherTableau 1, T.IsLStable ∧ T.IsAlgebraicallyStable ∧ ¬ T.IsSymplecticTableau) ∧
      (∃ T : ButcherTableau 1, ¬ T.IsAlgebraicallyStable ∧ ¬ T.IsAStable) :=
  ⟨⟨implicitMidpointTableau, implicitMidpointTableau_isSymplecticTableau,
      implicitMidpointTableau_isAStable, not_implicitMidpointTableau_isLStable⟩,
    ⟨backwardEulerTableau, backwardEulerTableau_isLStable,
      backwardEulerTableau_isAlgebraicallyStable, not_backwardEulerTableau_isSymplecticTableau⟩,
    ⟨forwardEulerTableau, not_forwardEulerTableau_isAlgebraicallyStable,
      not_forwardEulerTableau_isAStable⟩⟩
end SeparationWitnesses
