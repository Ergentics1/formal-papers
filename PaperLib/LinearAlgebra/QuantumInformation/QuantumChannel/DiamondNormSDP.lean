module

public import PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.DiamondNorm

import PaperLib.InformationTheory.QuantumEntropy.Gibbs
import PaperLib.Optimization.Conic.HermitianSemidefinite
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Choi Semidefinite Programming Duality and Density-Matrix Attainment for the Diamond Norm

Theory of the Choi semidefinite program, polar block-state weak duality, Slater strong duality,
and Watrous's bipartite density-matrix characterization of the diamond norm $\|\Phi\|_\diamond$
for Hermitian-preserving superoperators $\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ under standard
Lean axioms:
1. **Choi semidefinite program, polar block-state weak duality, and primal feasibility**:
   `PaperLib.QuantumChannel.diamondSDPVal`, `PaperLib.QuantumChannel.diamondSDPVal_def`,
   `PaperLib.QuantumChannel.diamondNorm_le_of_choi_decomp`, and
   `PaperLib.QuantumChannel.IsHermitianPreserving.exists_choi_posSemidef_decomp`.
2. **Slater strong duality, primal attainment, and Watrous density-matrix characterization**:
   `PaperLib.QuantumChannel.IsHermitianPreserving.diamondNorm_eq_diamondSDPVal`,
   `PaperLib.QuantumChannel.IsHermitianPreserving.exists_diamondSDP_optimal`,
   `PaperLib.QuantumChannel.diamondNorm_le_diamondSDPVal`,
   `PaperLib.QuantumChannel.IsHermitianPreserving.diamondNorm_eq_sSup_isDensityMatrix`, and
   `PaperLib.QuantumChannel.IsHermitianPreserving.exists_densityMatrix_diamondNorm_eq`.
3. **Quantum operations, quantum channels, ancilla stabilization, and `Fin 2` benchmarks**:
   `PaperLib.QuantumChannel.IsCPTN.diamondNorm_le_one`,
   `PaperLib.QuantumChannel.IsCPTP.diamondNorm_eq_one`,
   `PaperLib.QuantumChannel.IsHermitianPreserving.traceNorm_tensorId_le_diamondNorm`,
   `PaperLib.QuantumChannel.diamondNorm_id_fin_two`, and
   `PaperLib.QuantumChannel.diamondNorm_transposeMap_fin_two`.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace PaperLib.QuantumChannel

/-! ### Private Algebraic, Continuity, and Block-Matrix Helpers -/

section PrivateHelpers

private lemma trace_isHermitian_im {n : Type*} [Fintype n] {M : Matrix n n ℂ}
    (hM : M.IsHermitian) : M.trace.im = 0 := by
  have hconj : star M.trace = M.trace := by rw [← Matrix.trace_conjTranspose, hM.eq]
  exact Complex.conj_eq_iff_im.mp hconj

private lemma isHermitian_sum {ι n : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ)
    (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma isHermitian_kronecker {m n : Type*} {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hA.eq, hB.eq]

private lemma real_smul_kronecker {m n : Type*} (r : ℝ)
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) : (r • A) ⊗ₖ B = r • (A ⊗ₖ B) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [Complex.real_smul, mul_assoc]

private lemma sub_kronecker {m n : Type*} (A B : Matrix m m ℂ) (C : Matrix n n ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [sub_mul]

private lemma sum_kronecker_one {ι m n : Type*} (s : Finset ι)
    (f : ι → Matrix m m ℂ) (B : Matrix n n ℂ) :
    (∑ i ∈ s, f i ⊗ₖ B) = (∑ i ∈ s, f i) ⊗ₖ B := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [Matrix.sum_apply, Finset.sum_mul]

private lemma posSemidef_single_self {B : Type*} [DecidableEq B] (b₀ : B) :
    (Matrix.single b₀ b₀ (1 : ℂ)).PosSemidef := by
  have heq : Matrix.single b₀ b₀ (1 : ℂ) =
      Matrix.vecMulVec (Pi.single b₀ (1 : ℂ)) (star (Pi.single b₀ (1 : ℂ))) := by
    ext b₁ b₂
    by_cases h1 : b₁ = b₀ <;> by_cases h2 : b₂ = b₀ <;>
      simp [Matrix.single_apply, Matrix.vecMulVec_apply, h1, h2] <;> tauto
  rw [heq]; exact Matrix.posSemidef_vecMulVec_self_star _

private lemma norm_apply_le_traceNorm {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℂ) (i : m) (j : n) : ‖X i j‖ ≤ X.kyFanTraceNorm := by
  classical
  let u : Unit → EuclideanSpace ℂ m := fun _ ↦ EuclideanSpace.basisFun m ℂ i
  let v : Unit → EuclideanSpace ℂ n := fun _ ↦ EuclideanSpace.basisFun n ℂ j
  have hu : Orthonormal ℂ u :=
    (EuclideanSpace.basisFun m ℂ).orthonormal.comp (fun _ ↦ i)
      (Function.injective_of_subsingleton _)
  have hv : Orthonormal ℂ v :=
    (EuclideanSpace.basisFun n ℂ).orthonormal.comp (fun _ ↦ j)
      (Function.injective_of_subsingleton _)
  have hky := LinearMap.norm_sum_inner_le_kyFanSum (Matrix.toEuclideanLin X) hu hv
  have hinner : inner ℂ (u ()) (Matrix.toEuclideanLin X (v ())) = X i j := by
    simp [u, v, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left]
  have hmono : (Matrix.toEuclideanLin X).kyFanSum 1 ≤
      (Matrix.toEuclideanLin X).kyFanSum (Fintype.card n) := by
    have : Nonempty n := ⟨j⟩
    exact (Matrix.toEuclideanLin X).kyFanSum_mono Fintype.card_pos
  rw [Fintype.sum_unique, hinner, Fintype.card_unit] at hky
  exact hky.trans (hmono.trans_eq (Matrix.traceNorm_def X).symm)

private lemma traceNorm_sum_le {ι m n : Type*} [Fintype m] [Fintype n]
    (s : Finset ι) (f : ι → Matrix m n ℂ) :
    (∑ i ∈ s, f i).kyFanTraceNorm ≤ ∑ i ∈ s, (f i).kyFanTraceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Matrix.kyFanTraceNorm_add_le _ _).trans (add_le_add_right ih _)

private lemma matrix_eq_sum_single {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) : M = ∑ p : m, ∑ q : m, M p q • Matrix.single p q (1 : ℂ) := by
  ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i _ (fun h ↦ False.elim (h (Finset.mem_univ i)))]
  · rw [Finset.sum_eq_single j _ (fun h ↦ False.elim (h (Finset.mem_univ j)))]
    · simp
    · intro q _ hq; rw [Matrix.single_apply_of_col_ne _ _ hq, mul_zero]
  · intro p _ hp
    exact Finset.sum_eq_zero fun q _ ↦ by rw [Matrix.single_apply_of_row_ne hp, mul_zero]

private lemma continuous_traceNorm {m : Type*} [Fintype m] :
    Continuous (Matrix.kyFanTraceNorm : Matrix m m ℂ → ℝ) := by
  classical
  rw [continuous_iff_continuousAt]
  intro A
  change Filter.Tendsto Matrix.kyFanTraceNorm (nhds A) (nhds A.kyFanTraceNorm)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound (B : Matrix m m ℂ) :
      ‖B.kyFanTraceNorm - A.kyFanTraceNorm‖ ≤
        ∑ p : m, ∑ q : m, ‖B p q - A p q‖ * (Matrix.single p q (1 : ℂ)).kyFanTraceNorm := by
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    have hsub : (B - A).kyFanTraceNorm ≤
        ∑ p : m, ∑ q : m, ‖B p q - A p q‖ * (Matrix.single p q (1 : ℂ)).kyFanTraceNorm := by
      conv_lhs => rw [matrix_eq_sum_single (B - A)]
      refine (traceNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      refine (traceNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
      rw [Matrix.sub_apply, Matrix.kyFanTraceNorm_smul]
    have h1 : B.kyFanTraceNorm - A.kyFanTraceNorm ≤ (B - A).kyFanTraceNorm := by
      have htri := Matrix.kyFanTraceNorm_add_le (B - A) A; rw [sub_add_cancel] at htri; linarith
    have h2 : A.kyFanTraceNorm - B.kyFanTraceNorm ≤ (B - A).kyFanTraceNorm := by
      have htri := Matrix.kyFanTraceNorm_add_le (A - B) B
      rw [sub_add_cancel, ← neg_sub B A, Matrix.kyFanTraceNorm_neg] at htri; linarith
    exact ⟨h1.trans hsub, h2.trans hsub⟩
  have hcont_bound : Continuous (fun B : Matrix m m ℂ ↦
      ∑ p : m, ∑ q : m, ‖B p q - A p q‖ * (Matrix.single p q (1 : ℂ)).kyFanTraceNorm) := by fun_prop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ ↦ norm_nonneg _) hbound
  simpa using (hcont_bound.continuousAt (x := A)).tendsto

private lemma isCompact_setOf_isDensityMatrix {m : Type*} [Fintype m] :
    IsCompact {ρ : Matrix m m ℂ | ρ.IsDensityMatrix} := by
  have hsub : {ρ : Matrix m m ℂ | ρ.IsDensityMatrix} ⊆
      Set.univ.pi (fun _ : m ↦ Set.univ.pi fun _ : m ↦ Metric.closedBall (0 : ℂ) 1) := by
    intro ρ hρ p _ q _
    have htn : ρ.kyFanTraceNorm = 1 := by simp [hρ.posSemidef.traceNorm_eq_re_trace, hρ.trace]
    simpa [Metric.mem_closedBall, dist_zero_right] using
      (norm_apply_le_traceNorm ρ p q).trans_eq htn
  have hcomp : IsCompact
      (Set.univ.pi (fun _ : m ↦ Set.univ.pi fun _ : m ↦ Metric.closedBall (0 : ℂ) 1)) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1
  have hclosed : IsClosed {ρ : Matrix m m ℂ | ρ.IsDensityMatrix} := by
    have h1 : IsClosed {ρ : Matrix m m ℂ | ρ.PosSemidef} := isClosed_setOfPred_posSemidef
    have h2 : IsClosed {ρ : Matrix m m ℂ | ρ.trace = 1} :=
      isClosed_singleton.preimage (LinearMap.continuous_of_finiteDimensional
        (Matrix.traceLinearMap m ℂ ℂ))
    simpa [Matrix.isDensityMatrix_def, Set.ofPred_and] using h1.inter h2
  exact hcomp.of_isClosed_subset hclosed hsub

/-- Off-diagonal block extraction trace-norm contraction: for any block matrix
$Z \in M_{(\mathrm{Bool} \times m) \times (\mathrm{Bool} \times m)}(\mathbb{C})$, the off-diagonal
blocks satisfy
$\|Z_{\mathrm{false}, \mathrm{true}}\|_1 + \|Z_{\mathrm{true}, \mathrm{false}}\|_1 \le \|Z\|_1$. -/
private lemma traceNorm_offDiag_blocks_le {m : Type*} [Fintype m]
    (Z : Matrix (Bool × m) (Bool × m) ℂ) :
    (Z.submatrix (false, ·) (true, ·)).kyFanTraceNorm +
      (Z.submatrix (true, ·) (false, ·)).kyFanTraceNorm ≤ Z.kyFanTraceNorm := by
  classical
  let A₀ : Matrix m m ℂ := Z.submatrix (false, ·) (true, ·)
  let B₀ : Matrix m m ℂ := Z.submatrix (true, ·) (false, ·)
  obtain ⟨U₀, hU₀_mem, hUA_psd⟩ := Matrix.exists_unitary_mul_posSemidef A₀
  obtain ⟨V₀, hV₀_mem, hVB_psd⟩ := Matrix.exists_unitary_mul_posSemidef B₀
  let P : Matrix (Bool × m) (Bool × m) ℂ :=
    Matrix.of fun p q ↦
      match p.1, q.1 with
      | false, true => V₀ p.2 q.2
      | true, false => U₀ p.2 q.2
      | _, _ => 0
  have hU₀_unit : U₀ * U₀ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU₀_mem
  have hV₀_unit : V₀ * V₀ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hV₀_mem
  have hP_mem : P ∈ Matrix.unitaryGroup (Bool × m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨b₁, i⟩ ⟨b₂, j⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, P, Matrix.of_apply]
    cases b₁ <;> cases b₂
    · simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hV₀_unit i) j
    · simp
    · simp
    · simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hU₀_unit i) j
  have hPZ_tr : (P * Z).trace = (U₀ * A₀).trace + (V₀ * B₀).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      Matrix.mul_apply, P, Matrix.of_apply, A₀, B₀, Matrix.submatrix_apply]
    simp
  calc A₀.kyFanTraceNorm + B₀.kyFanTraceNorm
      = (U₀ * A₀).kyFanTraceNorm + (V₀ * B₀).kyFanTraceNorm := by
          rw [Matrix.traceNorm_unitary_mul ⟨U₀, hU₀_mem⟩ A₀,
            Matrix.traceNorm_unitary_mul ⟨V₀, hV₀_mem⟩ B₀]
    _ = RCLike.re (U₀ * A₀).trace + RCLike.re (V₀ * B₀).trace := by
          rw [hUA_psd.traceNorm_eq_re_trace, hVB_psd.traceNorm_eq_re_trace]
    _ = RCLike.re (P * Z).trace := by rw [hPZ_tr, map_add]
    _ ≤ Z.kyFanTraceNorm := Matrix.re_trace_unitary_mul_le_traceNorm Z hP_mem

/-- Polar block-matrix positive-semidefinite dilation: for every square matrix
$X \in M_m(\mathbb{C})$ with $\|X\|_1 > 0$, there exists a density matrix
$\rho \in \mathcal{D}(\mathrm{Bool} \times m)$ whose upper-right off-diagonal block equals
$\frac{1}{2 \|X\|_1} X$ and whose lower-left off-diagonal block equals
$\frac{1}{2 \|X\|_1} X^*$. -/
private lemma exists_polar_block_isDensityMatrix {m : Type*} [Fintype m]
    {X : Matrix m m ℂ} (hpos : 0 < X.kyFanTraceNorm) :
    ∃ ρ : Matrix (Bool × m) (Bool × m) ℂ,
      ρ.IsDensityMatrix ∧
      ρ.submatrix (false, ·) (true, ·) = ((1 / (2 * X.kyFanTraceNorm) : ℝ) : ℂ) • X ∧
      ρ.submatrix (true, ·) (false, ·) = ((1 / (2 * X.kyFanTraceNorm) : ℝ) : ℂ) • Xᴴ := by
  classical
  obtain ⟨U, hU_mem, hUX_psd⟩ := Matrix.exists_unitary_mul_posSemidef X
  let P : Matrix m m ℂ := U * X
  have hP_tn : P.kyFanTraceNorm = X.kyFanTraceNorm := Matrix.traceNorm_unitary_mul ⟨U, hU_mem⟩ X
  have hP_tr : P.trace = (X.kyFanTraceNorm : ℂ) := by
    have hre : P.trace.re = X.kyFanTraceNorm := by
      have h1 : P.kyFanTraceNorm = P.trace.re := hUX_psd.traceNorm_eq_re_trace
      exact h1.symm.trans hP_tn
    exact Complex.ext hre (trace_isHermitian_im hUX_psd.isHermitian)
  have hUU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU_mem
  have hU_mul : Uᴴ * P = X := by
    calc Uᴴ * P = (Uᴴ * U) * X := by simp only [P, Matrix.mul_assoc]
      _ = X := by rw [hUU, Matrix.one_mul]
  have hPU : P * U = Xᴴ := by
    calc P * U = (Uᴴ * P)ᴴ := by
          rw [Matrix.conjTranspose_mul, hUX_psd.isHermitian.eq, Matrix.conjTranspose_conjTranspose]
      _ = Xᴴ := by rw [hU_mul]
  let c : ℝ := 1 / (2 * X.kyFanTraceNorm)
  have hc_pos : 0 < c := div_pos one_pos (by linarith)
  let e : (m ⊕ m) ≃ (Bool × m) :=
    { toFun := Sum.elim (false, ·) (true, ·)
      invFun := fun p ↦ cond p.1 (Sum.inr p.2) (Sum.inl p.2)
      left_inv := by rintro (i | i) <;> rfl
      right_inv := by rintro ⟨b, i⟩; cases b <;> rfl }
  let Q₀ : Matrix (m ⊕ m) (m ⊕ m) ℂ := Matrix.fromBlocks Uᴴ 0 1 0
  let D₀ : Matrix (m ⊕ m) (m ⊕ m) ℂ := Matrix.fromBlocks P 0 0 0
  have hD₀_psd : D₀.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.IsHermitian.fromBlocks hUX_psd.isHermitian (by simp) Matrix.isHermitian_zero)
      fun z ↦ ?_
    have hquad : star z ⬝ᵥ D₀ *ᵥ z =
        star (z ∘ Sum.inl) ⬝ᵥ P *ᵥ (z ∘ Sum.inl) := by
      simp [D₀, dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    rw [hquad]
    exact hUX_psd.dotProduct_mulVec_nonneg _
  let M₀ : Matrix (m ⊕ m) (m ⊕ m) ℂ := Q₀ * D₀ * Q₀ᴴ
  have hM₀_psd : M₀.PosSemidef := hD₀_psd.mul_mul_conjTranspose_same Q₀
  have hM₀_eq : M₀ = Matrix.fromBlocks (Uᴴ * P * U) X Xᴴ P := by
    dsimp only [M₀, Q₀, D₀]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [hU_mul, hPU]
  have hM₀_tr : M₀.trace = (2 * X.kyFanTraceNorm : ℂ) := by
    have htr1 : (Uᴴ * P * U).trace = P.trace := by
      calc (Uᴴ * P * U).trace
          = (U * (Uᴴ * P)).trace := Matrix.trace_mul_comm (Uᴴ * P) U
        _ = ((U * Uᴴ) * P).trace := by simp only [Matrix.mul_assoc]
        _ = P.trace := by
            rw [show U * Uᴴ = 1 from by
              simpa only [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU_mem,
              Matrix.one_mul]
    rw [hM₀_eq]
    have hsum : (Matrix.fromBlocks (Uᴴ * P * U) X Xᴴ P).trace = (Uᴴ * P * U).trace + P.trace := by
      simp [Matrix.trace, Fintype.sum_sum_type]
    rw [hsum, htr1, hP_tr]; ring
  let ρ : Matrix (Bool × m) (Bool × m) ℂ := c • M₀.submatrix e.symm e.symm
  have hρ_dm : ρ.IsDensityMatrix := by
    refine Matrix.isDensityMatrix_iff.mpr ⟨(hM₀_psd.submatrix e.symm).smul hc_pos.le, ?_⟩
    have htr_sub : (M₀.submatrix e.symm e.symm).trace = M₀.trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp e.symm fun p ↦ M₀ p p
    simp only [ρ, c, Matrix.trace_smul, htr_sub, hM₀_tr, Complex.real_smul]
    have hne : (X.kyFanTraceNorm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    push_cast; field_simp [hne]
  refine ⟨ρ, hρ_dm, ?_, ?_⟩
  · ext i j
    simp [ρ, c, e, hM₀_eq, Complex.real_smul]
  · ext i j
    simp [ρ, c, e, hM₀_eq, Complex.real_smul]

end PrivateHelpers

/-! ### Section 1: Choi Semidefinite Program, Polar Weak Duality, and Primal Feasibility -/

section ChoiSDPBasic

/-- The semidefinite programming value for the diamond norm of a superoperator
$\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$, defined as the infimum of $\alpha \in \mathbb{R}$
over positive-semidefinite decompositions $C_\Phi = M_+ - M_-$ with
$\mathrm{tr}_B(M_+ + M_-) = \alpha I_A$. -/
noncomputable def diamondSDPVal {A B : Type*} [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : ℝ :=
  let := Classical.decEq A
  sInf {α : ℝ | ∃ Mplus Mminus : Matrix (A × B) (A × B) ℂ,
    Mplus.PosSemidef ∧ Mminus.PosSemidef ∧ choiMatrix Φ = Mplus - Mminus ∧
      Matrix.partialTraceRight (Mplus + Mminus) = α • (1 : Matrix A A ℂ)}

/-- Explicit infimum characterization of `PaperLib.QuantumChannel.diamondSDPVal`. -/
theorem diamondSDPVal_def {A B : Type*} [Fintype B] [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    diamondSDPVal Φ = sInf {α : ℝ | ∃ Mplus Mminus : Matrix (A × B) (A × B) ℂ,
      Mplus.PosSemidef ∧ Mminus.PosSemidef ∧ choiMatrix Φ = Mplus - Mminus ∧
        Matrix.partialTraceRight (Mplus + Mminus) = α • (1 : Matrix A A ℂ)} := by
  dsimp only [diamondSDPVal]; rw [Subsingleton.elim (Classical.decEq A) ‹DecidableEq A›]

private lemma traceNorm_tensorId_le_of_choi_decomp_density {C A B : Type*}
    [Fintype C] [Fintype A] [Fintype B] [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    {Mplus Mminus : Matrix (A × B) (A × B) ℂ} {α : ℝ}
    (hMp : Mplus.PosSemidef) (hMm : Mminus.PosSemidef)
    (hJ : choiMatrix Φ = Mplus - Mminus)
    (hpt : Matrix.partialTraceRight (Mplus + Mminus) = α • (1 : Matrix A A ℂ))
    {ρ : Matrix (C × A) (C × A) ℂ} (hρ : ρ.IsDensityMatrix) :
    (tensorId C Φ ρ).kyFanTraceNorm ≤ α := by
  let Φplus : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ := choiEquiv.symm Mplus
  let Φminus : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ := choiEquiv.symm Mminus
  have hΦeq : Φ = Φplus - Φminus := by
    apply choiEquiv.injective
    rw [map_sub, choiEquiv.apply_symm_apply, choiEquiv.apply_symm_apply, choiEquiv_apply, hJ]
  have hcp_plus : IsCompletelyPositive Φplus :=
    (isCompletelyPositive_iff_choiMatrix_posSemidef Φplus).mpr
      ((choiEquiv_apply Φplus).symm ▸ (choiEquiv.apply_symm_apply Mplus).symm ▸ hMp)
  have hcp_minus : IsCompletelyPositive Φminus :=
    (isCompletelyPositive_iff_choiMatrix_posSemidef Φminus).mpr
      ((choiEquiv_apply Φminus).symm ▸ (choiEquiv.apply_symm_apply Mminus).symm ▸ hMm)
  have hW_plus := (hcp_plus.tensorId C).posSemidef hρ.posSemidef
  have hW_minus := (hcp_minus.tensorId C).posSemidef hρ.posSemidef
  have htri : (tensorId C Φ ρ).kyFanTraceNorm ≤
      (tensorId C Φplus ρ).kyFanTraceNorm + (tensorId C Φminus ρ).kyFanTraceNorm := by
    rw [hΦeq, tensorId_sub, LinearMap.sub_apply, sub_eq_add_neg]
    simpa only [Matrix.kyFanTraceNorm_neg] using
      Matrix.kyFanTraceNorm_add_le (tensorId C Φplus ρ) (-tensorId C Φminus ρ)
  have htr_sum : (tensorId C Φplus ρ).kyFanTraceNorm + (tensorId C Φminus ρ).kyFanTraceNorm =
      ((Φplus + Φminus) (Matrix.partialTraceLeft ρ)).trace.re := by
    rw [hW_plus.traceNorm_eq_re_trace, hW_minus.traceNorm_eq_re_trace,
      trace_tensorId, trace_tensorId]
    change (Φplus (Matrix.partialTraceLeft ρ)).trace.re +
        (Φminus (Matrix.partialTraceLeft ρ)).trace.re =
      ((Φplus + Φminus) (Matrix.partialTraceLeft ρ)).trace.re
    rw [← Complex.add_re, ← Matrix.trace_add, ← LinearMap.add_apply]
  have htr_pt : ∀ X : Matrix A A ℂ, ((Φplus + Φminus) X).trace = (α : ℂ) * X.trace := by
    intro X
    calc ((Φplus + Φminus) X).trace
        = (Φplus X).trace + (Φminus X).trace := by rw [LinearMap.add_apply, Matrix.trace_add]
      _ = ∑ b : B, ∑ a₁ : A, ∑ a₂ : A,
            X a₁ a₂ * (Mplus (a₁, b) (a₂, b) + Mminus (a₁, b) (a₂, b)) := by
          simp only [Matrix.trace, Matrix.diag_apply, choiEquiv_symm_apply, Matrix.of_apply,
            Φplus, Φminus]
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a₂ _ ↦ by ring
      _ = ∑ a₁ : A, ∑ a₂ : A, X a₁ a₂ * Matrix.partialTraceRight (Mplus + Mminus) a₁ a₂ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
          simp only [Matrix.partialTraceRight_apply, Matrix.add_apply, Finset.mul_sum]
      _ = (α : ℂ) * X.trace := by
          rw [hpt]
          simp [Matrix.trace, Matrix.one_apply, Complex.real_smul, Finset.mul_sum, mul_comm]
  refine htri.trans_eq ?_
  rw [htr_sum, htr_pt (Matrix.partialTraceLeft ρ), Matrix.trace_partialTraceLeft, hρ.trace, mul_one,
    Complex.ofReal_re]

/-- Polar-dilation bound for arbitrary matrices: if $C_\Phi = M_+ - M_-$ with $M_+, M_- \succeq 0$
and $\mathrm{tr}_B(M_+ + M_-) = \alpha I_A$ ($A$ nonempty), then for every finite ancilla $C$ and
every $X \in M_{C \times A}(\mathbb{C})$,
$\|(\mathrm{id}_C \otimes \Phi)(X)\|_1 \le \alpha \|X\|_1$. -/
private lemma traceNorm_tensorId_le_of_choi_decomp_mul {C A B : Type*}
    [Fintype C] [Fintype A] [Fintype B] [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    {Mplus Mminus : Matrix (A × B) (A × B) ℂ} {α : ℝ}
    (hMp : Mplus.PosSemidef) (hMm : Mminus.PosSemidef)
    (hJ : choiMatrix Φ = Mplus - Mminus)
    (hpt : Matrix.partialTraceRight (Mplus + Mminus) = α • (1 : Matrix A A ℂ))
    (X : Matrix (C × A) (C × A) ℂ) :
    (tensorId C Φ X).kyFanTraceNorm ≤ α * X.kyFanTraceNorm := by
  have hΦ_hp : IsHermitianPreserving Φ := by
    rw [isHermitianPreserving_iff_isHermitian_choiMatrix, hJ]
    exact hMp.isHermitian.sub hMm.isHermitian
  rcases eq_or_lt_of_le X.kyFanTraceNorm_nonneg with h0 | hpos
  · have hX0 : X = 0 := Matrix.kyFanTraceNorm_eq_zero_iff.mp h0.symm
    simp [hX0]
  · obtain ⟨ρ, hρ, hρ_ft, hρ_tf⟩ := exists_polar_block_isDensityMatrix hpos
    let e_in : ((Bool × C) × A) ≃ (Bool × (C × A)) := Equiv.prodAssoc Bool C A
    let e_out : ((Bool × C) × B) ≃ (Bool × (C × B)) := Equiv.prodAssoc Bool C B
    let σ : Matrix ((Bool × C) × A) ((Bool × C) × A) ℂ := ρ.submatrix e_in e_in
    have hσ_dm : σ.IsDensityMatrix := by
      refine Matrix.isDensityMatrix_iff.mpr ⟨hρ.posSemidef.submatrix e_in, ?_⟩
      have htr : σ.trace = ρ.trace := by
        simp only [σ, Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
        exact Equiv.sum_comp e_in fun p ↦ ρ p p
      rw [htr, hρ.trace]
    have hσ_bound : (tensorId (Bool × C) Φ σ).kyFanTraceNorm ≤ α :=
      traceNorm_tensorId_le_of_choi_decomp_density hMp hMm hJ hpt hσ_dm
    let Z : Matrix (Bool × (C × B)) (Bool × (C × B)) ℂ :=
      (tensorId (Bool × C) Φ σ).submatrix e_out.symm e_out.symm
    have hZ_tn : Z.kyFanTraceNorm = (tensorId (Bool × C) Φ σ).kyFanTraceNorm :=
      Matrix.traceNorm_submatrix_equiv e_out.symm e_out.symm _
    have hZ_ft : Z.submatrix (false, ·) (true, ·) =
        ((1 / (2 * X.kyFanTraceNorm) : ℝ) : ℂ) • tensorId C Φ X := by
      ext ⟨c₁, b₁⟩ ⟨c₂, b₂⟩
      have hblk : (Matrix.of fun a₁ a₂ : A ↦ σ ((false, c₁), a₁) ((true, c₂), a₂)) =
          ((1 / (2 * X.kyFanTraceNorm) : ℝ) : ℂ) •
            (Matrix.of fun a₁ a₂ : A ↦ X (c₁, a₁) (c₂, a₂)) := by
        ext a₁ a₂
        simpa [σ, e_in, Matrix.submatrix_apply] using
          congrFun (congrFun hρ_ft (c₁, a₁)) (c₂, a₂)
      simp only [Z, e_out, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, tensorId_apply,
        hblk, map_smul, Matrix.smul_apply]
    have hZ_tf : Z.submatrix (true, ·) (false, ·) =
        ((1 / (2 * X.kyFanTraceNorm) : ℝ) : ℂ) • (tensorId C Φ X)ᴴ := by
      have hX_star : tensorId C Φ Xᴴ = (tensorId C Φ X)ᴴ := (hΦ_hp.tensorId C).map_conjTranspose X
      rw [← hX_star]
      ext ⟨c₁, b₁⟩ ⟨c₂, b₂⟩
      have hblk : (Matrix.of fun a₁ a₂ : A ↦ σ ((true, c₁), a₁) ((false, c₂), a₂)) =
          ((1 / (2 * X.kyFanTraceNorm) : ℝ) : ℂ) •
            (Matrix.of fun a₁ a₂ : A ↦ Xᴴ (c₁, a₁) (c₂, a₂)) := by
        ext a₁ a₂
        simpa [σ, e_in, Matrix.submatrix_apply] using
          congrFun (congrFun hρ_tf (c₁, a₁)) (c₂, a₂)
      simp only [Z, e_out, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, tensorId_apply,
        hblk, map_smul, Matrix.smul_apply]
    have hoff := traceNorm_offDiag_blocks_le Z
    rw [hZ_ft, hZ_tf, hZ_tn, Matrix.kyFanTraceNorm_smul, Matrix.kyFanTraceNorm_smul,
      Matrix.kyFanTraceNorm_conjTranspose] at hoff
    have hnorm : ‖((1 / (2 * X.kyFanTraceNorm) : ℝ) : ℂ)‖ = 1 / (2 * X.kyFanTraceNorm) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos one_pos (by linarith))]
    rw [hnorm] at hoff
    have hsum_eq : 1 / (2 * X.kyFanTraceNorm) * (tensorId C Φ X).kyFanTraceNorm +
        1 / (2 * X.kyFanTraceNorm) * (tensorId C Φ X).kyFanTraceNorm =
        (X.kyFanTraceNorm)⁻¹ * (tensorId C Φ X).kyFanTraceNorm := by
      field_simp [hpos.ne']; ring
    rw [hsum_eq] at hoff
    exact ((inv_mul_le_iff₀ hpos).mp (hoff.trans hσ_bound)).trans_eq (mul_comm _ _)

/-- **Weak duality for the diamond-norm SDP**: if $C_\Phi = M_+ - M_-$ with $M_+, M_- \succeq 0$
and $\mathrm{tr}_B(M_+ + M_-) = \alpha I_A$ ($A$ nonempty), then $\|\Phi\|_\diamond \le \alpha$. -/
theorem diamondNorm_le_of_choi_decomp {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [Nonempty A] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    {Mplus Mminus : Matrix (A × B) (A × B) ℂ} {α : ℝ}
    (hMp : Mplus.PosSemidef) (hMm : Mminus.PosSemidef)
    (hJ : choiMatrix Φ = Mplus - Mminus)
    (hpt : Matrix.partialTraceRight (Mplus + Mminus) = α • (1 : Matrix A A ℂ)) :
    diamondNorm Φ ≤ α := by
  have hα : 0 ≤ α := (Matrix.kyFanTraceNorm_nonneg _).trans
    (traceNorm_tensorId_le_of_choi_decomp_density hMp hMm hJ hpt
      (Matrix.isDensityMatrix_inv_card_smul_one (m := A × A)))
  rw [diamondNorm_def]
  refine Real.sSup_le ?_ hα
  rintro r ⟨X, hX, rfl⟩
  exact (traceNorm_tensorId_le_of_choi_decomp_mul hMp hMm hJ hpt X).trans
    (mul_le_of_le_one_right hα hX)

private lemma posSemidef_re_trace_smul_one_sub {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} (hH : H.PosSemidef) :
    (H.trace.re • (1 : Matrix m m ℂ) - H).PosSemidef := by
  let V : Matrix m m ℂ := hH.isHermitian.eigenvectorUnitary
  let D : Matrix m m ℂ := Matrix.diagonal fun i : m ↦ ((hH.isHermitian.eigenvalues i : ℝ) : ℂ)
  have hspec : H = V * D * Vᴴ := hH.isHermitian.spectral_theorem
  have hVV : V * Vᴴ = 1 := Unitary.coe_mul_star_self hH.isHermitian.eigenvectorUnitary
  have htr : H.trace.re = ∑ i : m, hH.isHermitian.eigenvalues i := by
    rw [hH.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]; simp
  let D' : Matrix m m ℂ :=
    Matrix.diagonal fun i : m ↦ ((H.trace.re - hH.isHermitian.eigenvalues i : ℝ) : ℂ)
  have hdiag : D'.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by
    have : 0 ≤ H.trace.re - hH.isHermitian.eigenvalues i :=
      sub_nonneg.mpr (htr ▸ Finset.single_le_sum (fun j _ ↦ hH.eigenvalues_nonneg j)
        (Finset.mem_univ i))
    positivity
  have heq : H.trace.re • (1 : Matrix m m ℂ) - H = V * D' * Vᴴ := by
    have hd : H.trace.re • (1 : Matrix m m ℂ) - D = D' := by
      ext i j; by_cases hij : i = j <;> simp [D, D', hij, Complex.real_smul]
    calc H.trace.re • (1 : Matrix m m ℂ) - H
        = H.trace.re • (V * Vᴴ) - V * D * Vᴴ := by rw [hVV, ← hspec]
      _ = V * (H.trace.re • (1 : Matrix m m ℂ) - D) * Vᴴ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one]
      _ = V * D' * Vᴴ := by rw [hd]
  rw [heq]; exact hdiag.mul_mul_conjTranspose_same V

/-- **Primal feasibility of the diamond-norm SDP**: for any Hermitian-preserving linear map
$\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ with $B$ nonempty, there exist $\alpha \ge 0$ and
$M_+, M_- \succeq 0$ such that $C_\Phi = M_+ - M_-$ and
$\mathrm{tr}_B(M_+ + M_-) = \alpha I_A$. -/
theorem IsHermitianPreserving.exists_choi_posSemidef_decomp {A B : Type*}
    [Finite A] [Fintype B] [DecidableEq A] [Nonempty B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHermitianPreserving Φ) :
    ∃ (α : ℝ) (Mplus Mminus : Matrix (A × B) (A × B) ℂ),
      0 ≤ α ∧ Mplus.PosSemidef ∧ Mminus.PosSemidef ∧
        choiMatrix Φ = Mplus - Mminus ∧
        Matrix.partialTraceRight (Mplus + Mminus) = α • (1 : Matrix A A ℂ) := by
  classical
  have := Fintype.ofFinite A
  let J : Matrix (A × B) (A × B) ℂ := choiMatrix Φ
  have hJ : J.IsHermitian := (isHermitianPreserving_iff_isHermitian_choiMatrix Φ).mp hΦ
  let U : Matrix (A × B) (A × B) ℂ := hJ.eigenvectorUnitary
  let Jplus : Matrix (A × B) (A × B) ℂ :=
    U * Matrix.diagonal (fun i ↦ ((max (hJ.eigenvalues i) 0 : ℝ) : ℂ)) * Uᴴ
  let Jminus : Matrix (A × B) (A × B) ℂ :=
    U * Matrix.diagonal (fun i ↦ ((max (-hJ.eigenvalues i) 0 : ℝ) : ℂ)) * Uᴴ
  have hJplus : Jplus.PosSemidef :=
    (Matrix.PosSemidef.diagonal fun i ↦ by
      have : 0 ≤ max (hJ.eigenvalues i) 0 := le_max_right _ _
      positivity).mul_mul_conjTranspose_same U
  have hJminus : Jminus.PosSemidef :=
    (Matrix.PosSemidef.diagonal fun i ↦ by
      have : 0 ≤ max (-hJ.eigenvalues i) 0 := le_max_right _ _
      positivity).mul_mul_conjTranspose_same U
  have hJ_eq : J = Jplus - Jminus := by
    have hd : Matrix.diagonal (fun i ↦ ((hJ.eigenvalues i : ℝ) : ℂ)) =
        Matrix.diagonal (fun i ↦ ((max (hJ.eigenvalues i) 0 : ℝ) : ℂ)) -
          Matrix.diagonal (fun i ↦ ((max (-hJ.eigenvalues i) 0 : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply, ← Complex.ofReal_sub]
        congr 1; rcases le_total (hJ.eigenvalues i) 0 with h | h
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
      · simp [hij]
    conv_lhs => rw [hJ.spectral_theorem]
    change U * Matrix.diagonal (fun i ↦ ((hJ.eigenvalues i : ℝ) : ℂ)) * Uᴴ = Jplus - Jminus
    rw [hd, Matrix.mul_sub, Matrix.sub_mul]
  let H : Matrix A A ℂ := Matrix.partialTraceRight (Jplus + Jminus)
  have hH : H.PosSemidef := (hJplus.add hJminus).partialTraceRight
  let α : ℝ := H.trace.re
  let Δ : Matrix A A ℂ := α • (1 : Matrix A A ℂ) - H
  obtain ⟨b₀⟩ := ‹Nonempty B›
  let E₀ : Matrix B B ℂ := Matrix.single b₀ b₀ (1 : ℂ)
  let R : Matrix (A × B) (A × B) ℂ := (1 / 2 : ℝ) • (Δ ⊗ₖ E₀)
  have hR : R.PosSemidef :=
    ((posSemidef_re_trace_smul_one_sub hH).kronecker (posSemidef_single_self b₀)).smul (by norm_num)
  refine ⟨α, Jplus + R, Jminus + R, (Complex.nonneg_iff.mp hH.trace_nonneg).1,
    hJplus.add hR, hJminus.add hR, ?_, ?_⟩
  · rw [add_sub_add_right_eq_sub, ← hJ_eq]
  · have hsum : (Jplus + R) + (Jminus + R) = (Jplus + Jminus) + (Δ ⊗ₖ E₀) := by
      ext p q; simp [R, Complex.real_smul]; ring
    rw [hsum, Matrix.partialTraceRight_add, Matrix.partialTraceRight_kronecker,
      show E₀.trace = 1 by simp [E₀], one_smul]
    simp [H, Δ]

end ChoiSDPBasic

/-! ### Section 2: Slater Strong Duality, Primal Attainment, and Watrous Density-Matrix Theorem -/

section SlaterStrongDuality

section SDPEncoding

private def hermBasis (I : Type*) [DecidableEq I] : Bool × (I × I) → Matrix I I ℂ
  | (false, i, j) => (1 / 2 : ℂ) • (Matrix.single i j (1 : ℂ) + Matrix.single j i (1 : ℂ))
  | (true, i, j) =>
      (Complex.I / 2 : ℂ) • (Matrix.single i j (1 : ℂ) - Matrix.single j i (1 : ℂ))

private lemma conjTranspose_single_one {I : Type*} [DecidableEq I] (a b : I) :
    (Matrix.single a b (1 : ℂ))ᴴ = Matrix.single b a (1 : ℂ) := by
  ext r s; by_cases h1 : a = s <;> by_cases h2 : b = r <;> simp [h1, h2]

private lemma isHermitian_hermBasis {I : Type*} [DecidableEq I] (k : Bool × (I × I)) :
    (hermBasis I k).IsHermitian := by
  rcases k with ⟨b, i, j⟩; cases b
  · rw [Matrix.IsHermitian, hermBasis, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      conjTranspose_single_one, conjTranspose_single_one, add_comm]; norm_num
  · rw [Matrix.IsHermitian, hermBasis, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      conjTranspose_single_one, conjTranspose_single_one, ← neg_sub, smul_neg, ← neg_smul]
    congr 1; simp [star_div₀, Complex.conj_I, neg_div]

private lemma trace_single_mul {I : Type*} [Fintype I] [DecidableEq I]
    (i j : I) (M : Matrix I I ℂ) : (Matrix.single i j (1 : ℂ) * M).trace = M j i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single i _ (fun h ↦ False.elim (h (Finset.mem_univ i)))]
  · rw [Finset.sum_eq_single j _ (fun h ↦ False.elim (h (Finset.mem_univ j)))]
    · simp
    · intro k _ hk; simp [hk.symm]
  · intro r _ hr; exact Finset.sum_eq_zero fun k _ ↦ by simp [hr.symm]

private lemma hermTraceInner_hermBasis_false {I : Type*} [Fintype I] [DecidableEq I]
    (i j : I) (M : Matrix I I ℂ) :
    Matrix.hermTraceInner (hermBasis I (false, i, j)) M =
      (1 / 2 : ℝ) * ((M j i).re + (M i j).re) := by
  rw [Matrix.hermTraceInner_def, hermBasis, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul,
    Matrix.trace_add, trace_single_mul, trace_single_mul, smul_eq_mul]
  simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im,
    Complex.one_im, zero_div, zero_mul, sub_zero, Complex.add_re]

private lemma hermTraceInner_hermBasis_true {I : Type*} [Fintype I] [DecidableEq I]
    (i j : I) (M : Matrix I I ℂ) :
    Matrix.hermTraceInner (hermBasis I (true, i, j)) M =
      (1 / 2 : ℝ) * ((M i j).im - (M j i).im) := by
  rw [Matrix.hermTraceInner_def, hermBasis, Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_smul,
    Matrix.trace_sub, trace_single_mul, trace_single_mul, smul_eq_mul]
  simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.I_re, zero_div, zero_mul,
    Complex.div_ofNat_im, Complex.I_im, Complex.sub_re, Complex.sub_im, zero_sub]
  ring

private lemma eq_zero_of_forall_hermTraceInner_hermBasis {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℂ} (hM : M.IsHermitian)
    (h : ∀ k : Bool × (I × I), Matrix.hermTraceInner (hermBasis I k) M = 0) :
    M = 0 := by
  ext i j; simp only [Matrix.zero_apply]
  have hconj : star (M i j) = M j i := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.eq j) i
  have hre_sym : (M j i).re = (M i j).re := by rw [← hconj]; exact Complex.conj_re (M i j)
  have him_sym : (M j i).im = -(M i j).im := by rw [← hconj]; exact Complex.conj_im (M i j)
  have hf := h (false, i, j); have ht := h (true, i, j)
  rw [hermTraceInner_hermBasis_false, hre_sym] at hf
  rw [hermTraceInner_hermBasis_true, him_sym] at ht
  exact Complex.ext (by simp; linarith) (by simp; linarith)

private def blockDiag2 {I : Type*} (M F : Matrix I I ℂ) : Matrix (Bool × I) (Bool × I) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then cond p.1 (F p.2 q.2) (M p.2 q.2) else 0

@[simp] private lemma blockDiag2_submatrix_false {I : Type*} (M F : Matrix I I ℂ) :
    (blockDiag2 M F).submatrix (false, ·) (false, ·) = M := by ext i j; simp [blockDiag2]

@[simp] private lemma blockDiag2_submatrix_true {I : Type*} (M F : Matrix I I ℂ) :
    (blockDiag2 M F).submatrix (true, ·) (true, ·) = F := by ext i j; simp [blockDiag2]

private lemma blockDiag2_add {I : Type*} (M₁ F₁ M₂ F₂ : Matrix I I ℂ) :
    blockDiag2 M₁ F₁ + blockDiag2 M₂ F₂ = blockDiag2 (M₁ + M₂) (F₁ + F₂) := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩; cases b₁ <;> cases b₂ <;> simp [blockDiag2]

private lemma blockDiag2_sub {I : Type*} (M₁ F₁ M₂ F₂ : Matrix I I ℂ) :
    blockDiag2 M₁ F₁ - blockDiag2 M₂ F₂ = blockDiag2 (M₁ - M₂) (F₁ - F₂) := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩; cases b₁ <;> cases b₂ <;> simp [blockDiag2]

private lemma blockDiag2_real_smul {I : Type*} (r : ℝ) (M F : Matrix I I ℂ) :
    r • blockDiag2 M F = blockDiag2 (r • M) (r • F) := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩; cases b₁ <;> cases b₂ <;> simp [blockDiag2, Complex.real_smul]

private lemma blockDiag2_one {I : Type*} [DecidableEq I] :
    blockDiag2 (1 : Matrix I I ℂ) (1 : Matrix I I ℂ) = 1 := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> by_cases hij : i = j <;> simp [blockDiag2, Matrix.one_apply, hij]

private lemma blockDiag2_sum {ι I : Type*} (s : Finset ι) (f g : ι → Matrix I I ℂ) :
    (∑ i ∈ s, blockDiag2 (f i) (g i)) = blockDiag2 (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext ⟨b₁, i⟩ ⟨b₂, j⟩; cases b₁ <;> cases b₂ <;> simp [blockDiag2]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, ih, blockDiag2_add]

private lemma isHermitian_blockDiag2 {I : Type*} {M F : Matrix I I ℂ}
    (hM : M.IsHermitian) (hF : F.IsHermitian) : (blockDiag2 M F).IsHermitian := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> simp [blockDiag2]
  · simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.eq i) j
  · simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hF.eq i) j

private lemma posSemidef_blockDiag2 {I : Type*} [Finite I] {M F : Matrix I I ℂ}
    (hM : M.PosSemidef) (hF : F.PosSemidef) : (blockDiag2 M F).PosSemidef := by
  have := Fintype.ofFinite I
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_blockDiag2 hM.isHermitian hF.isHermitian) fun z ↦ ?_
  have hquad : star z ⬝ᵥ (blockDiag2 M F) *ᵥ z =
      (star (fun i ↦ z (false, i)) ⬝ᵥ M *ᵥ (fun i ↦ z (false, i))) +
        (star (fun i ↦ z (true, i)) ⬝ᵥ F *ᵥ (fun i ↦ z (true, i))) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_bool,
      blockDiag2, Matrix.of_apply, Pi.star_apply, Bool.cond_false, Bool.cond_true, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false]
    simp [add_comm]
  rw [hquad]; exact add_nonneg (hM.dotProduct_mulVec_nonneg _) (hF.dotProduct_mulVec_nonneg _)

private lemma hermTraceInner_blockDiag2_left {I : Type*} [Fintype I]
    (K₁ K₂ : Matrix I I ℂ) (X : Matrix (Bool × I) (Bool × I) ℂ) :
    Matrix.hermTraceInner (blockDiag2 K₁ K₂) X =
      Matrix.hermTraceInner K₁ (X.submatrix (false, ·) (false, ·)) +
        Matrix.hermTraceInner K₂ (X.submatrix (true, ·) (true, ·)) := by
  rw [Matrix.hermTraceInner_def, Matrix.hermTraceInner_def, Matrix.hermTraceInner_def,
    ← Complex.add_re]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fintype.sum_bool, blockDiag2, Matrix.of_apply, Matrix.submatrix_apply, Bool.cond_false,
    Bool.cond_true, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  simp [add_comm]

private lemma hermTraceInner_kronecker_one_left {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B] (H : Matrix A A ℂ) (M : Matrix (A × B) (A × B) ℂ) :
    Matrix.hermTraceInner (H ⊗ₖ (1 : Matrix B B ℂ)) M =
      Matrix.hermTraceInner H (Matrix.partialTraceRight M) := by
  rw [Matrix.hermTraceInner_def, Matrix.hermTraceInner_def]; congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker_apply,
    Matrix.partialTraceRight_apply, Fintype.sum_prod_type]
  calc ∑ a₁ : A, ∑ b₁ : B, ∑ a₂ : A, ∑ b₂ : B,
          (H a₁ a₂ * (1 : Matrix B B ℂ) b₁ b₂) * M (a₂, b₂) (a₁, b₁)
      = ∑ a₁ : A, ∑ b₁ : B, ∑ a₂ : A, H a₁ a₂ * M (a₂, b₁) (a₁, b₁) := by
        refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦
          Finset.sum_congr rfl fun a₂ _ ↦ ?_
        rw [Finset.sum_eq_single b₁ _ (fun h ↦ False.elim (h (Finset.mem_univ b₁)))]
        · simp
        · intro b₂ _ hb₂; simp [hb₂.symm]
    _ = ∑ a₁ : A, ∑ a₂ : A, H a₁ a₂ * (∑ b₁ : B, M (a₂, b₁) (a₁, b₁)) := by
        refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a₂ _ ↦ (Finset.mul_sum _ _ _).symm

private abbrev DiamondSDPL (A B : Type*) : Type _ :=
  (Bool × ((A × B) × (A × B))) ⊕ (Bool × (A × A))

private def diamondSDP {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    HermitianSDP (DiamondSDPL A B) (Bool × (A × B)) where
  cost := (Fintype.card A : ℝ)⁻¹ • (1 : Matrix (Bool × (A × B)) (Bool × (A × B)) ℂ)
  constraint := Sum.elim
    (fun k ↦ blockDiag2 (hermBasis (A × B) k) (-hermBasis (A × B) k))
    (fun k ↦
      let B₂ : Matrix (A × B) (A × B) ℂ :=
        hermBasis A k ⊗ₖ (1 : Matrix B B ℂ) -
          ((Fintype.card A : ℝ)⁻¹ * (hermBasis A k).trace.re) •
            (1 : Matrix (A × B) (A × B) ℂ)
      blockDiag2 B₂ B₂)
  rhs := Sum.elim
    (fun k ↦ Matrix.hermTraceInner (hermBasis (A × B) k) (choiMatrix Φ))
    (fun _ ↦ 0)

private lemma diamondSDP_isHermitian {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    (diamondSDP Φ).IsHermitian := by
  refine ⟨Matrix.isHermitian_one.smul (IsSelfAdjoint.all _), fun l ↦ ?_⟩
  rcases l with k | k
  · exact isHermitian_blockDiag2 (isHermitian_hermBasis k) (isHermitian_hermBasis k).neg
  · have hB₂ : (hermBasis A k ⊗ₖ (1 : Matrix B B ℂ) -
        ((Fintype.card A : ℝ)⁻¹ * (hermBasis A k).trace.re) •
          (1 : Matrix (A × B) (A × B) ℂ)).IsHermitian :=
      (isHermitian_kronecker (isHermitian_hermBasis k) Matrix.isHermitian_one).sub
        (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))
    exact isHermitian_blockDiag2 hB₂ hB₂

private lemma diamondSDP_primalObjective_eq {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (X : Matrix (Bool × (A × B)) (Bool × (A × B)) ℂ) :
    (diamondSDP Φ).primalObjective X =
      (Fintype.card A : ℝ)⁻¹ *
        ((X.submatrix (false, ·) (false, ·) +
          X.submatrix (true, ·) (true, ·)).trace).re := by
  rw [HermitianSDP.primalObjective_def]; dsimp only [diamondSDP]
  rw [show (Fintype.card A : ℝ)⁻¹ • (1 : Matrix (Bool × (A × B)) (Bool × (A × B)) ℂ) =
      blockDiag2 ((Fintype.card A : ℝ)⁻¹ • (1 : Matrix (A × B) (A × B) ℂ))
        ((Fintype.card A : ℝ)⁻¹ • (1 : Matrix (A × B) (A × B) ℂ)) by
      rw [← blockDiag2_real_smul, blockDiag2_one],
    hermTraceInner_blockDiag2_left]
  simp [Matrix.hermTraceInner_def, mul_add]

private lemma diamondSDP_isPrimalFeasible_decomp {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHermitianPreserving Φ)
    {X : Matrix (Bool × (A × B)) (Bool × (A × B)) ℂ}
    (hX : (diamondSDP Φ).IsPrimalFeasible X) :
    let Mplus := X.submatrix (false, ·) (false, ·)
    let Mminus := X.submatrix (true, ·) (true, ·)
    Mplus.PosSemidef ∧ Mminus.PosSemidef ∧ choiMatrix Φ = Mplus - Mminus ∧
      Matrix.partialTraceRight (Mplus + Mminus) =
        (diamondSDP Φ).primalObjective X • (1 : Matrix A A ℂ) := by
  intro Mplus Mminus
  have hMp : Mplus.PosSemidef := hX.1.submatrix _
  have hMm : Mminus.PosSemidef := hX.1.submatrix _
  have hJ : choiMatrix Φ = Mplus - Mminus := by
    have hdiff_herm : ((Mplus - Mminus) - choiMatrix Φ).IsHermitian :=
      (hMp.isHermitian.sub hMm.isHermitian).sub
        ((isHermitianPreserving_iff_isHermitian_choiMatrix Φ).mp hΦ)
    refine (sub_eq_zero.mp (eq_zero_of_forall_hermTraceInner_hermBasis hdiff_herm fun k ↦ ?_)).symm
    have hk := hX.2 (Sum.inl k); dsimp only [diamondSDP, Sum.elim_inl] at hk
    rw [hermTraceInner_blockDiag2_left, Matrix.hermTraceInner_neg_left, ← sub_eq_add_neg,
      ← Matrix.hermTraceInner_sub_right] at hk
    rw [Matrix.hermTraceInner_sub_right, hk, sub_self]
  have hpt : Matrix.partialTraceRight (Mplus + Mminus) =
      (diamondSDP Φ).primalObjective X • (1 : Matrix A A ℂ) := by
    rw [diamondSDP_primalObjective_eq]
    let α : ℝ := (Fintype.card A : ℝ)⁻¹ * ((Mplus + Mminus).trace).re
    have hpt_herm : (Matrix.partialTraceRight (Mplus + Mminus) -
        α • (1 : Matrix A A ℂ)).IsHermitian :=
      (hMp.add hMm).partialTraceRight.isHermitian.sub
        (Matrix.isHermitian_one.smul (IsSelfAdjoint.all α))
    refine sub_eq_zero.mp (eq_zero_of_forall_hermTraceInner_hermBasis hpt_herm fun k ↦ ?_)
    have hk := hX.2 (Sum.inr k); dsimp only [diamondSDP, Sum.elim_inr] at hk
    rw [hermTraceInner_blockDiag2_left, ← Matrix.hermTraceInner_add_right,
      Matrix.hermTraceInner_sub_left, Matrix.hermTraceInner_smul_left,
      hermTraceInner_kronecker_one_left,
      show Matrix.hermTraceInner (1 : Matrix (A × B) (A × B) ℂ) (Mplus + Mminus) =
        (Mplus + Mminus).trace.re by simp [Matrix.hermTraceInner_def]] at hk
    rw [Matrix.hermTraceInner_sub_right, Matrix.hermTraceInner_smul_right,
      show Matrix.hermTraceInner (hermBasis A k) (1 : Matrix A A ℂ) =
        (hermBasis A k).trace.re by simp [Matrix.hermTraceInner_def]]
    linarith
  exact ⟨hMp, hMm, hJ, hpt⟩

private lemma diamondSDP_isPrimalFeasible_blockDiag2 {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Nonempty A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    {Mplus Mminus : Matrix (A × B) (A × B) ℂ} {α : ℝ}
    (hMp : Mplus.PosSemidef) (hMm : Mminus.PosSemidef)
    (hJ : choiMatrix Φ = Mplus - Mminus)
    (hpt : Matrix.partialTraceRight (Mplus + Mminus) = α • (1 : Matrix A A ℂ)) :
    (diamondSDP Φ).IsPrimalFeasible (blockDiag2 Mplus Mminus) ∧
      (diamondSDP Φ).primalObjective (blockDiag2 Mplus Mminus) = α := by
  have htr_eq : (Fintype.card A : ℝ)⁻¹ * (Mplus + Mminus).trace.re = α := by
    have htr : (Mplus + Mminus).trace = (α : ℂ) * (Fintype.card A : ℂ) := by
      rw [← Matrix.trace_partialTraceRight (Mplus + Mminus), hpt, Matrix.trace_smul,
        Matrix.trace_one, Complex.real_smul]
    have hre : (Mplus + Mminus).trace.re = α * (Fintype.card A : ℝ) := by
      simpa using congrArg Complex.re htr
    have hcard : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [hre, mul_comm α _, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  refine ⟨⟨posSemidef_blockDiag2 hMp hMm, fun l ↦ ?_⟩, ?_⟩
  · rcases l with k | k
    · dsimp only [diamondSDP, Sum.elim_inl]
      rw [hermTraceInner_blockDiag2_left, blockDiag2_submatrix_false, blockDiag2_submatrix_true,
        Matrix.hermTraceInner_neg_left, ← sub_eq_add_neg, ← Matrix.hermTraceInner_sub_right, ← hJ]
    · dsimp only [diamondSDP, Sum.elim_inr]
      rw [hermTraceInner_blockDiag2_left, blockDiag2_submatrix_false, blockDiag2_submatrix_true,
        ← Matrix.hermTraceInner_add_right, Matrix.hermTraceInner_sub_left,
        Matrix.hermTraceInner_smul_left, hermTraceInner_kronecker_one_left, hpt,
        Matrix.hermTraceInner_smul_right,
        show Matrix.hermTraceInner (1 : Matrix (A × B) (A × B) ℂ) (Mplus + Mminus) =
          (Mplus + Mminus).trace.re by simp [Matrix.hermTraceInner_def],
        show Matrix.hermTraceInner (hermBasis A k) (1 : Matrix A A ℂ) =
          (hermBasis A k).trace.re by simp [Matrix.hermTraceInner_def]]
      calc α * (hermBasis A k).trace.re -
            (Fintype.card A : ℝ)⁻¹ * (hermBasis A k).trace.re * (Mplus + Mminus).trace.re
          = (α - (Fintype.card A : ℝ)⁻¹ * (Mplus + Mminus).trace.re) *
              (hermBasis A k).trace.re := by ring
        _ = 0 := by rw [htr_eq, sub_self, zero_mul]
  · rw [diamondSDP_primalObjective_eq, blockDiag2_submatrix_false, blockDiag2_submatrix_true,
      htr_eq]

private lemma diamondSDP_dualSlack_eq {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (y : DiamondSDPL A B → ℝ) :
    let Y₁ : Matrix (A × B) (A × B) ℂ :=
      ∑ k : Bool × ((A × B) × (A × B)), y (Sum.inl k) • hermBasis (A × B) k
    let W : Matrix A A ℂ := ∑ k : Bool × (A × A), y (Sum.inr k) • hermBasis A k
    let σ : Matrix A A ℂ :=
      ((Fintype.card A : ℝ)⁻¹ + (Fintype.card A : ℝ)⁻¹ * W.trace.re) •
        (1 : Matrix A A ℂ) - W
    (diamondSDP Φ).dualSlack y =
      blockDiag2 (σ ⊗ₖ (1 : Matrix B B ℂ) - Y₁) (σ ⊗ₖ (1 : Matrix B B ℂ) + Y₁) := by
  intro Y₁ W σ
  rw [HermitianSDP.dualSlack_def]; dsimp only [diamondSDP]
  rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
  have hcost : (Fintype.card A : ℝ)⁻¹ •
      (1 : Matrix (Bool × (A × B)) (Bool × (A × B)) ℂ) =
      blockDiag2 ((Fintype.card A : ℝ)⁻¹ • (1 : Matrix (A × B) (A × B) ℂ))
        ((Fintype.card A : ℝ)⁻¹ • (1 : Matrix (A × B) (A × B) ℂ)) := by
    rw [← blockDiag2_real_smul, blockDiag2_one]
  have hinl : (∑ k : Bool × ((A × B) × (A × B)),
      y (Sum.inl k) • blockDiag2 (hermBasis (A × B) k) (-hermBasis (A × B) k)) =
      blockDiag2 Y₁ (-Y₁) := by
    simp_rw [blockDiag2_real_smul]; rw [blockDiag2_sum]
    congr 1; simp only [Y₁, smul_neg, Finset.sum_neg_distrib]
  let B₂ : Bool × (A × A) → Matrix (A × B) (A × B) ℂ := fun k ↦
    hermBasis A k ⊗ₖ (1 : Matrix B B ℂ) -
      ((Fintype.card A : ℝ)⁻¹ * (hermBasis A k).trace.re) •
        (1 : Matrix (A × B) (A × B) ℂ)
  have hB₂_sum : (∑ k : Bool × (A × A), y (Sum.inr k) • B₂ k) =
      W ⊗ₖ (1 : Matrix B B ℂ) -
        ((Fintype.card A : ℝ)⁻¹ * W.trace.re) • (1 : Matrix (A × B) (A × B) ℂ) := by
    have htrW : W.trace.re = ∑ k : Bool × (A × A), y (Sum.inr k) * (hermBasis A k).trace.re := by
      simp only [W, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, Complex.real_smul]; simp
    simp only [B₂, smul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [← sum_kronecker_one]
      exact Finset.sum_congr rfl fun k _ ↦ (real_smul_kronecker _ _ _).symm
    · rw [htrW, Finset.mul_sum, Finset.sum_smul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]; congr 1; ring
  have hinr : (∑ k : Bool × (A × A), y (Sum.inr k) • blockDiag2 (B₂ k) (B₂ k)) =
      blockDiag2 (W ⊗ₖ (1 : Matrix B B ℂ) -
          ((Fintype.card A : ℝ)⁻¹ * W.trace.re) • (1 : Matrix (A × B) (A × B) ℂ))
        (W ⊗ₖ (1 : Matrix B B ℂ) -
          ((Fintype.card A : ℝ)⁻¹ * W.trace.re) • (1 : Matrix (A × B) (A × B) ℂ)) := by
    simp_rw [blockDiag2_real_smul]; rw [blockDiag2_sum]
    exact congrArg (fun M ↦ blockDiag2 M M) hB₂_sum
  have hσ_eq : (Fintype.card A : ℝ)⁻¹ • (1 : Matrix (A × B) (A × B) ℂ) -
      (W ⊗ₖ (1 : Matrix B B ℂ) -
        ((Fintype.card A : ℝ)⁻¹ * W.trace.re) • (1 : Matrix (A × B) (A × B) ℂ)) =
      σ ⊗ₖ (1 : Matrix B B ℂ) := by
    dsimp only [σ]
    rw [sub_kronecker, real_smul_kronecker, Matrix.one_kronecker_one, add_smul]
    abel
  rw [hcost, hinl, hinr, blockDiag2_add, blockDiag2_sub]
  congr 1 <;> rw [← hσ_eq] <;> abel

private lemma diamondSDP_isStrictlyDualFeasible_zero {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Nonempty A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    (diamondSDP Φ).IsStrictlyDualFeasible 0 := by
  rw [HermitianSDP.isStrictlyDualFeasible_iff, HermitianSDP.dualSlack_def]
  dsimp only [diamondSDP]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
  exact Matrix.PosDef.one.smul (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))

private lemma diamondSDP_dualFeasible_decomp {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Nonempty A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    {y : DiamondSDPL A B → ℝ} (hy : (diamondSDP Φ).IsDualFeasible y) :
    ∃ (Y₁ : Matrix (A × B) (A × B) ℂ) (σ : Matrix A A ℂ),
      Y₁.IsHermitian ∧ σ.IsHermitian ∧ σ.trace = 1 ∧
        (σ ⊗ₖ (1 : Matrix B B ℂ) - Y₁).PosSemidef ∧
        (σ ⊗ₖ (1 : Matrix B B ℂ) + Y₁).PosSemidef ∧
        (diamondSDP Φ).dualObjective y = Matrix.hermTraceInner Y₁ (choiMatrix Φ) := by
  let Y₁ : Matrix (A × B) (A × B) ℂ :=
    ∑ k : Bool × ((A × B) × (A × B)), y (Sum.inl k) • hermBasis (A × B) k
  let W : Matrix A A ℂ := ∑ k : Bool × (A × A), y (Sum.inr k) • hermBasis A k
  let σ : Matrix A A ℂ :=
    ((Fintype.card A : ℝ)⁻¹ + (Fintype.card A : ℝ)⁻¹ * W.trace.re) •
      (1 : Matrix A A ℂ) - W
  have hY₁ : Y₁.IsHermitian :=
    isHermitian_sum Finset.univ _ fun k _ ↦ (isHermitian_hermBasis k).smul (IsSelfAdjoint.all _)
  have hW : W.IsHermitian :=
    isHermitian_sum Finset.univ _ fun k _ ↦ (isHermitian_hermBasis k).smul (IsSelfAdjoint.all _)
  have hσ : σ.IsHermitian := (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).sub hW
  have hσ_tr : σ.trace = 1 := by
    have hcard : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hW_tr : (W.trace.re : ℂ) = W.trace := Complex.ext rfl (trace_isHermitian_im hW).symm
    simp only [σ, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Complex.real_smul,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, hW_tr]
    field_simp [hcard]; ring
  have hpsd : ((diamondSDP Φ).dualSlack y).PosSemidef := hy
  rw [diamondSDP_dualSlack_eq Φ y] at hpsd
  have hsub : (σ ⊗ₖ (1 : Matrix B B ℂ) - Y₁).PosSemidef := by
    simpa only [blockDiag2_submatrix_false] using hpsd.submatrix (false, ·)
  have hadd : (σ ⊗ₖ (1 : Matrix B B ℂ) + Y₁).PosSemidef := by
    simpa only [blockDiag2_submatrix_true] using hpsd.submatrix (true, ·)
  have hdobj : (diamondSDP Φ).dualObjective y = Matrix.hermTraceInner Y₁ (choiMatrix Φ) := by
    rw [HermitianSDP.dualObjective_def]; dsimp only [diamondSDP]; rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero,
      Y₁, Matrix.hermTraceInner_sum_left, Matrix.hermTraceInner_smul_left]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  exact ⟨Y₁, σ, hY₁, hσ, hσ_tr, hsub, hadd, hdobj⟩

private lemma hermTraceInner_choiMatrix_le_sSup_isDensityMatrix_of_posDef {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHermitianPreserving Φ)
    {Y : Matrix (A × B) (A × B) ℂ} {σ : Matrix A A ℂ}
    (hY : Y.IsHermitian) (hσ_pd : σ.PosDef) (hσ_tr : σ.trace = 1)
    (hsub : (σ ⊗ₖ (1 : Matrix B B ℂ) - Y).PosSemidef)
    (hadd : (σ ⊗ₖ (1 : Matrix B B ℂ) + Y).PosSemidef) :
    Matrix.hermTraceInner Y (choiMatrix Φ) ≤
      sSup {r : ℝ | ∃ ρ : Matrix (A × A) (A × A) ℂ,
        ρ.IsDensityMatrix ∧ r = (tensorId A Φ ρ).kyFanTraceNorm} := by
  have hσ_dm : σ.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr ⟨hσ_pd.posSemidef, hσ_tr⟩
  let R : Matrix A A ℂ := CFC.sqrt σ
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg σ)
  have hR_sq : R * R = σ := CFC.sqrt_mul_sqrt_self σ hσ_pd.posSemidef.nonneg
  have hR_det : IsUnit R.det := by
    have hdet : R.det * R.det = σ.det := by rw [← Matrix.det_mul, hR_sq]
    exact isUnit_iff_ne_zero.mpr fun h0 ↦
      hσ_pd.det_pos.ne (by rw [h0, zero_mul] at hdet; exact hdet)
  let S : Matrix A A ℂ := R⁻¹
  have hRS : R * S = 1 := Matrix.mul_nonsing_inv R hR_det
  have hSR : S * R = 1 := Matrix.nonsing_inv_mul R hR_det
  have hS_herm : S.IsHermitian :=
    (hR_psd.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det R).mpr hR_det)).inv.isHermitian
  let Q : Matrix (A × B) (A × B) ℂ := S ⊗ₖ (1 : Matrix B B ℂ)
  let P : Matrix (A × B) (A × B) ℂ := R ⊗ₖ (1 : Matrix B B ℂ)
  have hQ_herm : Q.IsHermitian := isHermitian_kronecker hS_herm Matrix.isHermitian_one
  have hQP : Q * P = 1 := by
    rw [← Matrix.mul_kronecker_mul, hSR, Matrix.mul_one, Matrix.one_kronecker_one]
  have hPQ : P * Q = 1 := by
    rw [← Matrix.mul_kronecker_mul, hRS, Matrix.mul_one, Matrix.one_kronecker_one]
  have hQQ_σ : Q * (σ ⊗ₖ (1 : Matrix B B ℂ)) * Qᴴ = 1 := by
    rw [show σ ⊗ₖ (1 : Matrix B B ℂ) = P * P by
      rw [← Matrix.mul_kronecker_mul, hR_sq, Matrix.mul_one], hQ_herm.eq]
    calc Q * (P * P) * Q = (Q * P) * (P * Q) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQP, hPQ, Matrix.mul_one]
  let H : Matrix (A × B) (A × B) ℂ := Q * Y * Q
  have hH_herm : H.IsHermitian := by
    simp only [H, Matrix.IsHermitian, Matrix.conjTranspose_mul, hQ_herm.eq, hY.eq, Matrix.mul_assoc]
  have h1_sub : (1 - H).PosSemidef := by
    have hc := hsub.mul_mul_conjTranspose_same Q
    rwa [show Q * (σ ⊗ₖ (1 : Matrix B B ℂ) - Y) * Qᴴ = 1 - H by
      rw [Matrix.mul_sub, Matrix.sub_mul, hQQ_σ, hQ_herm.eq]] at hc
  have h1_add : (1 + H).PosSemidef := by
    have hc := hadd.mul_mul_conjTranspose_same Q
    rwa [show Q * (σ ⊗ₖ (1 : Matrix B B ℂ) + Y) * Qᴴ = 1 + H by
      rw [Matrix.mul_add, Matrix.add_mul, hQQ_σ, hQ_herm.eq]] at hc
  let W : Matrix (A × B) (A × B) ℂ := P * choiMatrix Φ * P
  have hW_herm : W.IsHermitian := by
    have hJ : (choiMatrix Φ).IsHermitian :=
      (isHermitianPreserving_iff_isHermitian_choiMatrix Φ).mp hΦ
    have hP_herm : P.IsHermitian := isHermitian_kronecker hR_psd.isHermitian Matrix.isHermitian_one
    simp only [W, Matrix.IsHermitian, Matrix.conjTranspose_mul, hP_herm.eq, hJ.eq, Matrix.mul_assoc]
  have hinner : Matrix.hermTraceInner H W = Matrix.hermTraceInner Y (choiMatrix Φ) := by
    rw [Matrix.hermTraceInner_def, Matrix.hermTraceInner_def]; congr 1
    calc (H * W).trace
        = (Q * Y * (Q * P) * choiMatrix Φ * P).trace := by simp only [H, W, Matrix.mul_assoc]
      _ = (Q * Y * choiMatrix Φ * P).trace := by rw [hQP, Matrix.mul_one]
      _ = (P * (Q * Y) * choiMatrix Φ).trace :=
          Matrix.trace_mul_cycle (Q * Y) (choiMatrix Φ) P
      _ = ((P * Q) * Y * choiMatrix Φ).trace := by simp only [Matrix.mul_assoc]
      _ = (Y * choiMatrix Φ).trace := by rw [hPQ, Matrix.one_mul]
  let ρ_pure : Matrix (A × A) (A × A) ℂ :=
    Matrix.vecMulVec (fun p : A × A ↦ R p.1 p.2) (star fun p : A × A ↦ R p.1 p.2)
  have hρ_pure_dm : ρ_pure.IsDensityMatrix := by
    refine Matrix.isDensityMatrix_iff.mpr ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
    have htr : ρ_pure.trace = (R * R).trace := by
      simp only [ρ_pure, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, Fintype.sum_prod_type, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
      rw [show star (R a₁ a₂) = R a₂ a₁ from
        (by
          simpa [Matrix.conjTranspose_apply] using
            congrFun (congrFun hR_psd.isHermitian.eq a₂) a₁)]
    rw [htr, hR_sq, hσ_dm.trace]
  have hW_eq : tensorId A Φ ρ_pure = W := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    rw [tensorId_apply, apply_eq_sum_choiMatrix_apply]
    simp only [W, P, Matrix.mul_apply, Matrix.kronecker_apply, Matrix.one_apply, Matrix.of_apply,
      ρ_pure, Matrix.vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type, mul_ite,
      mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hconj : star (R a₂ j) = R j a₂ := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hR_psd.isHermitian.eq j) a₂
    rw [hconj]; ring
  have hbdd_dm : BddAbove {r : ℝ | ∃ ρ : Matrix (A × A) (A × A) ℂ,
      ρ.IsDensityMatrix ∧ r = (tensorId A Φ ρ).kyFanTraceNorm} :=
    ⟨diamondNorm Φ, by rintro r ⟨ρ, hρ, rfl⟩; exact traceNorm_tensorId_le_diamondNorm Φ hρ⟩
  calc Matrix.hermTraceInner Y (choiMatrix Φ)
      = Matrix.hermTraceInner H W := hinner.symm
    _ ≤ W.kyFanTraceNorm := IsHermitian.hermTraceInner_le_traceNorm hH_herm hW_herm h1_sub h1_add
    _ = (tensorId A Φ ρ_pure).kyFanTraceNorm := by rw [hW_eq]
    _ ≤ sSup {r : ℝ | ∃ ρ : Matrix (A × A) (A × A) ℂ,
          ρ.IsDensityMatrix ∧ r = (tensorId A Φ ρ).kyFanTraceNorm} :=
        le_csSup hbdd_dm ⟨ρ_pure, hρ_pure_dm, rfl⟩

private lemma diamondSDP_dualObjective_le_sSup_isDensityMatrix {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHermitianPreserving Φ)
    {y : DiamondSDPL A B → ℝ} (hy : (diamondSDP Φ).IsDualFeasible y) :
    (diamondSDP Φ).dualObjective y ≤
      sSup {r : ℝ | ∃ ρ : Matrix (A × A) (A × A) ℂ,
        ρ.IsDensityMatrix ∧ r = (tensorId A Φ ρ).kyFanTraceNorm} := by
  let S_dm : ℝ := sSup {r : ℝ | ∃ ρ : Matrix (A × A) (A × A) ℂ,
    ρ.IsDensityMatrix ∧ r = (tensorId A Φ ρ).kyFanTraceNorm}
  have hS_nn : 0 ≤ S_dm :=
    Real.sSup_nonneg fun r ⟨_, _, hr⟩ ↦ hr ▸ Matrix.kyFanTraceNorm_nonneg _
  obtain ⟨Y₁, σ, hY₁, _, hσ_tr, hsub, hadd, hdobj⟩ := diamondSDP_dualFeasible_decomp Φ hy
  have hσ_psd : σ.PosSemidef := by
    have h2 : ((2 : ℝ) • (σ ⊗ₖ (1 : Matrix B B ℂ))).PosSemidef := by
      have heq : (σ ⊗ₖ (1 : Matrix B B ℂ) - Y₁) + (σ ⊗ₖ (1 : Matrix B B ℂ) + Y₁) =
          (2 : ℝ) • (σ ⊗ₖ (1 : Matrix B B ℂ)) := by rw [two_smul]; abel
      exact heq ▸ hsub.add hadd
    have hk : (σ ⊗ₖ (1 : Matrix B B ℂ)).PosSemidef := by
      simpa [smul_smul] using h2.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hpt := hk.partialTraceRight
    rw [Matrix.partialTraceRight_kronecker, Matrix.trace_one] at hpt
    have hneB : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have heq : (Fintype.card B : ℝ)⁻¹ • ((Fintype.card B : ℂ) • σ) = σ := by
      ext i j; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      push_cast; rw [← mul_assoc, inv_mul_cancel₀ hneB, one_mul]
    exact heq ▸ hpt.smul (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hbound (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
      (1 - ε) * (diamondSDP Φ).dualObjective y ≤ S_dm := by
    let D_ε : Matrix A A ℂ := ε • ((Fintype.card A : ℝ)⁻¹ • (1 : Matrix A A ℂ))
    let σ_ε : Matrix A A ℂ := (1 - ε) • σ + D_ε
    have hD_ε : D_ε.PosDef := Matrix.posDef_inv_card_smul_one.smul hε0
    have hσ_ε_pd : σ_ε.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        ((hσ_psd.smul (sub_pos.mpr hε1).le).isHermitian.add hD_ε.isHermitian) fun x hx ↦ ?_
      rw [show σ_ε = (1 - ε) • σ + D_ε from rfl, Matrix.add_mulVec, dotProduct_add]
      exact add_pos_of_nonneg_of_pos
        ((hσ_psd.smul (sub_pos.mpr hε1).le).dotProduct_mulVec_nonneg x)
        (hD_ε.dotProduct_mulVec_pos hx)
    have hσ_ε_tr : σ_ε.trace = 1 := by
      have hcardA : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [σ_ε, D_ε, Matrix.trace_add, Matrix.trace_smul, hσ_tr, Matrix.trace_one,
        Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv,
        Complex.ofReal_natCast]
      field_simp [hcardA]; ring
    have hsub_ε : (σ_ε ⊗ₖ (1 : Matrix B B ℂ) - (1 - ε) • Y₁).PosSemidef := by
      have heq : σ_ε ⊗ₖ (1 : Matrix B B ℂ) - (1 - ε) • Y₁ =
          (1 - ε) • (σ ⊗ₖ (1 : Matrix B B ℂ) - Y₁) + D_ε ⊗ₖ (1 : Matrix B B ℂ) := by
        dsimp only [σ_ε]; rw [Matrix.add_kronecker, real_smul_kronecker, smul_sub]; abel
      exact heq ▸ (hsub.smul (sub_pos.mpr hε1).le).add
        (hD_ε.posSemidef.kronecker Matrix.PosDef.one.posSemidef)
    have hadd_ε : (σ_ε ⊗ₖ (1 : Matrix B B ℂ) + (1 - ε) • Y₁).PosSemidef := by
      have heq : σ_ε ⊗ₖ (1 : Matrix B B ℂ) + (1 - ε) • Y₁ =
          (1 - ε) • (σ ⊗ₖ (1 : Matrix B B ℂ) + Y₁) + D_ε ⊗ₖ (1 : Matrix B B ℂ) := by
        dsimp only [σ_ε]; rw [Matrix.add_kronecker, real_smul_kronecker, smul_add]; abel
      exact heq ▸ (hadd.smul (sub_pos.mpr hε1).le).add
        (hD_ε.posSemidef.kronecker Matrix.PosDef.one.posSemidef)
    have hle := hermTraceInner_choiMatrix_le_sSup_isDensityMatrix_of_posDef hΦ
      (hY₁.smul (IsSelfAdjoint.all (1 - ε))) hσ_ε_pd hσ_ε_tr hsub_ε hadd_ε
    rwa [Matrix.hermTraceInner_smul_left, ← hdobj] at hle
  by_contra! hlt
  have hd_pos : 0 < (diamondSDP Φ).dualObjective y := hS_nn.trans_lt hlt
  let ε : ℝ := min (1 / 2) (((diamondSDP Φ).dualObjective y - S_dm) /
    (2 * (diamondSDP Φ).dualObjective y))
  have h1 : (1 - ε) * (diamondSDP Φ).dualObjective y ≤ S_dm :=
    hbound ε (lt_min (by norm_num) (div_pos (sub_pos.mpr hlt) (by linarith)))
      ((min_le_left _ _).trans_lt (by norm_num))
  have h2 : ε * (diamondSDP Φ).dualObjective y ≤
      ((diamondSDP Φ).dualObjective y - S_dm) / 2 := by
    calc ε * (diamondSDP Φ).dualObjective y
        ≤ (((diamondSDP Φ).dualObjective y - S_dm) /
            (2 * (diamondSDP Φ).dualObjective y)) * (diamondSDP Φ).dualObjective y :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hd_pos.le
      _ = ((diamondSDP Φ).dualObjective y - S_dm) / 2 := by field_simp [hd_pos.ne']
  linarith

private lemma diamondSDP_strong_duality_aux {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [Nonempty A] [Nonempty B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHermitianPreserving Φ) :
    diamondNorm Φ = diamondSDPVal Φ ∧
    diamondNorm Φ = sSup {r : ℝ | ∃ ρ : Matrix (A × A) (A × A) ℂ,
      ρ.IsDensityMatrix ∧ r = (tensorId A Φ ρ).kyFanTraceNorm} ∧
      ∃ Mplus Mminus : Matrix (A × B) (A × B) ℂ,
        Mplus.PosSemidef ∧ Mminus.PosSemidef ∧ choiMatrix Φ = Mplus - Mminus ∧
          Matrix.partialTraceRight (Mplus + Mminus) =
            diamondNorm Φ • (1 : Matrix A A ℂ) := by
  classical
  let S_dm : ℝ := sSup {r : ℝ | ∃ ρ : Matrix (A × A) (A × A) ℂ,
    ρ.IsDensityMatrix ∧ r = (tensorId A Φ ρ).kyFanTraceNorm}
  obtain ⟨α₀, Mplus₀, Mminus₀, _, hMp₀, hMm₀, hJ₀, hpt₀⟩ :=
    hΦ.exists_choi_posSemidef_decomp
  obtain ⟨hX₀, _⟩ := diamondSDP_isPrimalFeasible_blockDiag2 Φ hMp₀ hMm₀ hJ₀ hpt₀
  obtain ⟨hSlater, X_opt, hX_opt_feas, hX_opt_eq⟩ :=
    (diamondSDP Φ).dualValue_eq_primalValue_of_slater (diamondSDP_isHermitian Φ) hX₀
      (diamondSDP_isStrictlyDualFeasible_zero Φ)
  have hpVal_eq : (diamondSDP Φ).primalValue = diamondSDPVal Φ := by
    rw [HermitianSDP.primalValue_def, diamondSDPVal_def]; congr 1; ext α; constructor
    · rintro ⟨X, hX, rfl⟩
      obtain ⟨hMp, hMm, hJ, hpt⟩ := diamondSDP_isPrimalFeasible_decomp hΦ hX
      exact ⟨_, _, hMp, hMm, hJ, hpt⟩
    · rintro ⟨Mplus, Mminus, hMp, hMm, hJ, hpt⟩
      obtain ⟨hX, hobj⟩ := diamondSDP_isPrimalFeasible_blockDiag2 Φ hMp hMm hJ hpt
      exact ⟨blockDiag2 Mplus Mminus, hX, hobj⟩
  have hd_le_dm : (diamondSDP Φ).dualValue ≤ S_dm := by
    rw [HermitianSDP.dualValue_def]
    refine csSup_le ⟨(diamondSDP Φ).dualObjective 0, 0,
      (diamondSDP_isStrictlyDualFeasible_zero Φ).posSemidef, rfl⟩ ?_
    rintro r ⟨y, hy, rfl⟩; exact diamondSDP_dualObjective_le_sSup_isDensityMatrix hΦ hy
  have hdm_le_norm : S_dm ≤ diamondNorm Φ := by
    refine Real.sSup_le ?_ (diamondNorm_nonneg Φ)
    rintro r ⟨ρ, hρ, rfl⟩
    exact traceNorm_tensorId_le_diamondNorm Φ hρ
  have hnorm_le_sdp : diamondNorm Φ ≤ diamondSDPVal Φ := by
    rw [diamondSDPVal_def]
    refine le_csInf ⟨α₀, Mplus₀, Mminus₀, hMp₀, hMm₀, hJ₀, hpt₀⟩ ?_
    rintro α ⟨Mplus, Mminus, hMp, hMm, hJ, hpt⟩
    exact diamondNorm_le_of_choi_decomp Φ hMp hMm hJ hpt
  have hsdp_le_dm : diamondSDPVal Φ ≤ S_dm := by
    rw [← hpVal_eq, ← hSlater]; exact hd_le_dm
  have heq_sdp : diamondNorm Φ = diamondSDPVal Φ :=
    le_antisymm hnorm_le_sdp (hsdp_le_dm.trans hdm_le_norm)
  have heq_dm : diamondNorm Φ = S_dm :=
    le_antisymm (hnorm_le_sdp.trans hsdp_le_dm) hdm_le_norm
  obtain ⟨hMp, hMm, hJ, hpt⟩ := diamondSDP_isPrimalFeasible_decomp hΦ hX_opt_feas
  have hobj_eq : (diamondSDP Φ).primalObjective X_opt = diamondNorm Φ := by
    refine le_antisymm ?_ (diamondNorm_le_of_choi_decomp Φ hMp hMm hJ hpt)
    rw [hX_opt_eq, hpVal_eq, ← heq_sdp]
  rw [hobj_eq] at hpt; exact ⟨heq_sdp, heq_dm, _, _, hMp, hMm, hJ, hpt⟩

end SDPEncoding

/-- **Strong duality for the diamond-norm SDP**: for any Hermitian-preserving linear map
$\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ with $A$ and $B$ nonempty,
$\|\Phi\|_\diamond = \mathrm{diamondSDPVal}(\Phi)$. -/
theorem IsHermitianPreserving.diamondNorm_eq_diamondSDPVal {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHermitianPreserving Φ) :
    diamondNorm Φ = diamondSDPVal Φ := by
  classical
  exact (diamondSDP_strong_duality_aux hΦ).1

/-- **Primal attainment for the diamond-norm SDP**: for any Hermitian-preserving linear map
$\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ with $A$ and $B$ nonempty, there exist
$M_+, M_- \succeq 0$ such that $C_\Phi = M_+ - M_-$ and
$\mathrm{tr}_B(M_+ + M_-) = \|\Phi\|_\diamond I_A$. -/
theorem IsHermitianPreserving.exists_diamondSDP_optimal {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [Nonempty A] [Nonempty B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHermitianPreserving Φ) :
    ∃ Mplus Mminus : Matrix (A × B) (A × B) ℂ,
      Mplus.PosSemidef ∧ Mminus.PosSemidef ∧ choiMatrix Φ = Mplus - Mminus ∧
        Matrix.partialTraceRight (Mplus + Mminus) =
          diamondNorm Φ • (1 : Matrix A A ℂ) :=
  (diamondSDP_strong_duality_aux hΦ).2.2

/-- **Watrous's bipartite density-matrix theorem**: for any Hermitian-preserving linear map
$\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$, the diamond norm equals the supremum of
$\|(\mathrm{id}_A \otimes \Phi)(\rho)\|_1$ over bipartite density matrices
$\rho \in \mathcal{D}(A \times A)$. -/
theorem IsHermitianPreserving.diamondNorm_eq_sSup_isDensityMatrix {A B : Type*}
    [Fintype A] [Fintype B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHermitianPreserving Φ) :
    diamondNorm Φ = sSup {r : ℝ | ∃ ρ : Matrix (A × A) (A × A) ℂ,
      ρ.IsDensityMatrix ∧ r = (PaperLib.QuantumChannel.tensorId A Φ ρ).kyFanTraceNorm} := by
  classical
  by_cases hA : IsEmpty A
  · have h1 : diamondNorm Φ = 0 := by
      refine le_antisymm ?_ (diamondNorm_nonneg Φ)
      rw [diamondNorm_def]
      exact Real.sSup_le (fun r ⟨_, _, hr⟩ ↦ by simp [hr]) le_rfl
    have h2 : sSup {r : ℝ | ∃ ρ : Matrix (A × A) (A × A) ℂ,
        ρ.IsDensityMatrix ∧ r = (PaperLib.QuantumChannel.tensorId A Φ ρ).kyFanTraceNorm} = 0 := by
      refine le_antisymm
        (Real.sSup_le (fun r ⟨ρ, hρ, _⟩ ↦ isEmptyElim hρ.nonempty.some.1) le_rfl)
        (Real.sSup_nonneg fun r ⟨ρ, hρ, _⟩ ↦ isEmptyElim hρ.nonempty.some.1)
    rw [h1, h2]
  · rw [not_isEmpty_iff] at hA
    by_cases hB : IsEmpty B
    · have h1 : diamondNorm Φ = 0 := by
        refine le_antisymm ?_ (diamondNorm_nonneg Φ)
        rw [diamondNorm_def]
        exact Real.sSup_le (fun r ⟨_, _, hr⟩ ↦ by simp [hr]) le_rfl
      have h2 : sSup {r : ℝ | ∃ ρ : Matrix (A × A) (A × A) ℂ,
          ρ.IsDensityMatrix ∧ r = (PaperLib.QuantumChannel.tensorId A Φ ρ).kyFanTraceNorm} = 0 := by
        refine le_antisymm
          (Real.sSup_le (fun r ⟨_, _, hr⟩ ↦ by simp [hr]) le_rfl)
          (Real.sSup_nonneg fun r ⟨_, _, hr⟩ ↦ hr ▸ Matrix.kyFanTraceNorm_nonneg _)
      rw [h1, h2]
    · rw [not_isEmpty_iff] at hB
      exact (diamondSDP_strong_duality_aux hΦ).2.1

/-- **Density-matrix attainment for Hermitian-preserving superoperators**: when $A$ is nonempty
and $\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ is Hermitian-preserving, there exists a bipartite
density matrix $\rho \in \mathcal{D}(A \times A)$ such that
$\|(\mathrm{id}_A \otimes \Phi)(\rho)\|_1 = \|\Phi\|_\diamond$. -/
theorem IsHermitianPreserving.exists_densityMatrix_diamondNorm_eq {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHermitianPreserving Φ) :
    ∃ ρ : Matrix (A × A) (A × A) ℂ,
      ρ.IsDensityMatrix ∧
        (PaperLib.QuantumChannel.tensorId A Φ ρ).kyFanTraceNorm = diamondNorm Φ := by
  classical
  let D : Set (Matrix (A × A) (A × A) ℂ) := {ρ | ρ.IsDensityMatrix}
  let ρ₀ : Matrix (A × A) (A × A) ℂ := (Fintype.card (A × A) : ℝ)⁻¹ • 1
  have hne : D.Nonempty := ⟨ρ₀, Matrix.isDensityMatrix_inv_card_smul_one⟩
  have hcont : Continuous
      (fun ρ : Matrix (A × A) (A × A) ℂ ↦
        (PaperLib.QuantumChannel.tensorId A Φ ρ).kyFanTraceNorm) :=
    continuous_traceNorm.comp (LinearMap.continuous_of_finiteDimensional
      ((PaperLib.QuantumChannel.tensorId A Φ).restrictScalars ℝ))
  obtain ⟨ρ, hρ, hmax⟩ := isCompact_setOf_isDensityMatrix.exists_isMaxOn hne hcont.continuousOn
  refine ⟨ρ, hρ, le_antisymm (traceNorm_tensorId_le_diamondNorm Φ hρ) ?_⟩
  rw [hΦ.diamondNorm_eq_sSup_isDensityMatrix]
  exact csSup_le ⟨_, ρ₀, Matrix.isDensityMatrix_inv_card_smul_one, rfl⟩
    (fun r ⟨σ, hσ, hr⟩ ↦ hr ▸ hmax hσ)

/-- For any Hermitian-preserving linear map $\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ with
$A$ nonempty, $\|\Phi\|_\diamond \le \mathrm{diamondSDPVal}(\Phi)$. -/
theorem diamondNorm_le_diamondSDPVal {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHermitianPreserving Φ) :
    diamondNorm Φ ≤ diamondSDPVal Φ := by
  classical
  by_cases hB : IsEmpty B
  · have hnorm0 : diamondNorm Φ = 0 := by
      refine le_antisymm ?_ (diamondNorm_nonneg Φ)
      rw [diamondNorm_def]
      exact Real.sSup_le (fun r ⟨_, _, hr⟩ ↦ by simp [hr]) le_rfl
    have hsdp0 : diamondSDPVal Φ = 0 := by
      rw [diamondSDPVal_def]
      have hset : {α : ℝ | ∃ Mplus Mminus : Matrix (A × B) (A × B) ℂ,
          Mplus.PosSemidef ∧ Mminus.PosSemidef ∧ choiMatrix Φ = Mplus - Mminus ∧
            Matrix.partialTraceRight (Mplus + Mminus) = α • (1 : Matrix A A ℂ)} = {0} := by
        ext α; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor
        · rintro ⟨Mplus, Mminus, _, _, _, hpt⟩
          have h0 : Matrix.partialTraceRight (Mplus + Mminus) = 0 := by
            ext a₁ a₂; simp [Matrix.partialTraceRight_apply]
          rw [h0] at hpt
          obtain ⟨a₀⟩ := ‹Nonempty A›
          exact Complex.ofReal_eq_zero.mp (by
            simpa [Complex.real_smul] using (congrFun (congrFun hpt a₀) a₀).symm)
        · rintro rfl
          refine ⟨0, 0, Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, ?_, ?_⟩
          · ext ⟨_, b⟩; exact isEmptyElim b
          · ext a₁ a₂; simp [Matrix.partialTraceRight_apply]
      rw [hset, csInf_singleton]
    rw [hnorm0, hsdp0]
  · rw [not_isEmpty_iff] at hB
    exact hΦ.diamondNorm_eq_diamondSDPVal.le

end SlaterStrongDuality

/-! ### Section 3: Quantum Operations, Quantum Channels, and Ancilla Stabilization -/

section CPTNAndCPTP

/-- Every quantum operation (`IsCPTN`) has diamond norm at most $1$: $\|\Phi\|_\diamond \le 1$. -/
theorem IsCPTN.diamondNorm_le_one {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCPTN Φ) :
    diamondNorm Φ ≤ 1 := by
  classical
  by_cases hB : IsEmpty B
  · refine le_trans ?_ zero_le_one
    rw [diamondNorm_def]
    exact Real.sSup_le (fun r ⟨_, _, hr⟩ ↦ by simp [hr]) le_rfl
  · rw [not_isEmpty_iff] at hB
    obtain ⟨hC, htr⟩ := (isCPTN_iff_choiMatrix Φ).mp hΦ
    obtain ⟨b₀⟩ := ‹Nonempty B›
    let E₀ : Matrix B B ℂ := Matrix.single b₀ b₀ (1 : ℂ)
    have hE₀ : E₀.PosSemidef := posSemidef_single_self b₀
    let R : Matrix (A × B) (A × B) ℂ :=
      (1 / 2 : ℝ) • ((1 - Matrix.partialTraceRight (choiMatrix Φ)) ⊗ₖ E₀)
    have hR : R.PosSemidef := (htr.kronecker hE₀).smul (by norm_num)
    have hpt : Matrix.partialTraceRight ((choiMatrix Φ + R) + R) =
        (1 : ℝ) • (1 : Matrix A A ℂ) := by
      have hsum : (choiMatrix Φ + R) + R =
          choiMatrix Φ + ((1 - Matrix.partialTraceRight (choiMatrix Φ)) ⊗ₖ E₀) := by
        calc (choiMatrix Φ + R) + R
            = choiMatrix Φ + ((1 / 2 : ℝ) + (1 / 2 : ℝ)) •
                ((1 - Matrix.partialTraceRight (choiMatrix Φ)) ⊗ₖ E₀) := by
              rw [add_smul]; simp only [R]; abel
          _ = choiMatrix Φ + ((1 - Matrix.partialTraceRight (choiMatrix Φ)) ⊗ₖ E₀) := by norm_num
      rw [hsum, Matrix.partialTraceRight_add, Matrix.partialTraceRight_kronecker,
        show E₀.trace = 1 by simp [E₀], one_smul, one_smul, add_sub_cancel]
    exact diamondNorm_le_of_choi_decomp Φ (hC.add hR) hR (add_sub_cancel_right _ _).symm hpt

/-- Every quantum channel (`IsCPTP`) has diamond norm equal to $1$: $\|\Phi\|_\diamond = 1$. -/
theorem IsCPTP.diamondNorm_eq_one {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCPTP Φ) :
    diamondNorm Φ = 1 := by
  classical
  refine le_antisymm hΦ.isCPTN.diamondNorm_le_one ?_
  let ρ₀ : Matrix (A × A) (A × A) ℂ := (Fintype.card (A × A) : ℝ)⁻¹ • 1
  have hρ₀ : ρ₀.IsDensityMatrix := Matrix.isDensityMatrix_inv_card_smul_one
  have hout : (PaperLib.QuantumChannel.tensorId A Φ ρ₀).IsDensityMatrix :=
    (hΦ.tensorId A).map_isDensityMatrix hρ₀
  have htn : (PaperLib.QuantumChannel.tensorId A Φ ρ₀).kyFanTraceNorm = 1 := by
    simp [hout.posSemidef.traceNorm_eq_re_trace, hout.trace]
  exact htn ▸ traceNorm_tensorId_le_diamondNorm Φ hρ₀

/-- **Ancilla stabilization of the diamond norm**: for any Hermitian-preserving map
$\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ ($A, B$ nonempty), any finite ancilla system $C$,
and any matrix $X \in M_{C \times A}(\mathbb{C})$,
$\|(\mathrm{id}_C \otimes \Phi)(X)\|_1 \le \|\Phi\|_\diamond \|X\|_1$; in particular,
$\|(\mathrm{id}_C \otimes \Phi)(\rho)\|_1 \le \|\Phi\|_\diamond$ for every
$\rho \in \mathcal{D}(C \times A)$. -/
theorem IsHermitianPreserving.traceNorm_tensorId_le_diamondNorm {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {C : Type*} [Fintype C]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHermitianPreserving Φ)
    {ρ : Matrix (C × A) (C × A) ℂ} (hρ : ρ.IsDensityMatrix) :
    (PaperLib.QuantumChannel.tensorId C Φ ρ).kyFanTraceNorm ≤ diamondNorm Φ := by
  classical
  obtain ⟨Mplus, Mminus, hMp, hMm, hJ, hpt⟩ := hΦ.exists_diamondSDP_optimal
  exact traceNorm_tensorId_le_of_choi_decomp_density hMp hMm hJ hpt hρ

end CPTNAndCPTP

/-! ### Section 4: Concrete Intended-Domain Witnesses on `Fin 2` -/

section FinTwoWitnesses

/-- Qubit identity witness: $\|\mathrm{id}_{M_2(\mathbb{C})}\|_\diamond = 1$. -/
theorem diamondNorm_id_fin_two :
    diamondNorm (LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
  isCPTP_id.diamondNorm_eq_one

/-- Qubit transposition witness: $\|T_{M_2(\mathbb{C})}\|_\diamond = 2$, strictly exceeding $1$. -/
theorem diamondNorm_transposeMap_fin_two :
    diamondNorm (transposeMap (Fin 2)) = 2 := by
  let S : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := choiMatrix (transposeMap (Fin 2))
  have hS_apply (p q : Fin 2 × Fin 2) :
      S p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := by
    simp only [S, choiMatrix_apply, transposeMap_apply, Matrix.transpose_apply,
      Matrix.single_apply]
    rcases p with ⟨a₁, b₁⟩; rcases q with ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp
  have hS_sq : S * S = 1 := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.mul_apply, hS_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.one_apply, Prod.mk.injEq]
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> norm_num
  have hS_herm : S.IsHermitian :=
    (isHermitianPreserving_iff_isHermitian_choiMatrix (transposeMap (Fin 2))).mp
      (fun X hX ↦ hX.transpose)
  have hpm_psd (s : ℝ) (hs : s = 1 ∨ s = -1) :
      ((1 / 2 : ℝ) • (1 + s • S)).PosSemidef := by
    have hsq : (1 + s • S)ᴴ * (1 + s • S) = (2 : ℝ) • (1 + s • S) := by
      ext p q
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
        star_trivial, hS_herm.eq, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, hS_sq, Matrix.add_apply, Matrix.smul_apply,
        Complex.real_smul]
      rcases hs with rfl | rfl <;> norm_num <;> ring
    rw [show (1 / 2 : ℝ) • (1 + s • S) = (1 / 4 : ℝ) • ((1 + s • S)ᴴ * (1 + s • S)) by
      rw [hsq, smul_smul]; norm_num]
    exact (Matrix.posSemidef_conjTranspose_mul_self (1 + s • S)).smul (by norm_num)
  let Mplus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (1 / 2 : ℝ) • (1 + S)
  let Mminus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (1 / 2 : ℝ) • (1 - S)
  have hMp : Mplus.PosSemidef := by simpa only [Mplus, one_smul] using hpm_psd 1 (Or.inl rfl)
  have hMm : Mminus.PosSemidef := by
    simpa only [Mminus, neg_one_smul, ← sub_eq_add_neg] using hpm_psd (-1) (Or.inr rfl)
  have hJ : choiMatrix (transposeMap (Fin 2)) = Mplus - Mminus := by
    ext p q; simp [Mplus, Mminus, S, Complex.real_smul]; ring
  have hpt : Matrix.partialTraceRight (Mplus + Mminus) =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [show Mplus + Mminus = (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) by
      ext p q; simp [Mplus, Mminus, Complex.real_smul]; ring,
      Matrix.partialTraceRight_one, Fintype.card_fin]
    ext a₁ a₂; simp [Complex.real_smul]
  have hupper : diamondNorm (transposeMap (Fin 2)) ≤ 2 :=
    diamondNorm_le_of_choi_decomp (transposeMap (Fin 2)) hMp hMm hJ hpt
  let ψ : Fin 2 × Fin 2 → ℂ := fun p ↦ if p.1 = p.2 then 1 else 0
  let ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    (1 / 2 : ℝ) • Matrix.vecMulVec ψ (star ψ)
  have hρ : ρ.IsDensityMatrix := by
    refine Matrix.isDensityMatrix_iff.mpr
      ⟨(Matrix.posSemidef_vecMulVec_self_star ψ).smul (by norm_num), ?_⟩
    simp [ρ, ψ, Matrix.trace, Matrix.vecMulVec_apply, Fintype.sum_prod_type, Complex.real_smul]
  have hout : tensorId (Fin 2) (transposeMap (Fin 2)) ρ = (1 / 2 : ℝ) • S := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [tensorId_apply, transposeMap_apply, Matrix.transpose_apply, Matrix.of_apply,
      ρ, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, ψ, hS_apply,
      Complex.real_smul]
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> norm_num
  have htr_id : Matrix.hermTraceInner S (tensorId (Fin 2) (transposeMap (Fin 2)) ρ) = 2 := by
    rw [hout, Matrix.hermTraceInner_smul_right, Matrix.hermTraceInner_def, hS_sq]
    simp [Matrix.trace]; norm_num
  refine le_antisymm hupper ?_
  calc (2 : ℝ) = Matrix.hermTraceInner S (tensorId (Fin 2) (transposeMap (Fin 2)) ρ) := htr_id.symm
    _ ≤ (tensorId (Fin 2) (transposeMap (Fin 2)) ρ).kyFanTraceNorm :=
        IsHermitian.hermTraceInner_le_traceNorm hS_herm
          (hout ▸ hS_herm.smul (IsSelfAdjoint.all _))
          (by simpa [Mminus, smul_smul] using hMm.smul (by norm_num : (0 : ℝ) ≤ 2))
          (by simpa [Mplus, smul_smul] using hMp.smul (by norm_num : (0 : ℝ) ≤ 2))
    _ ≤ diamondNorm (transposeMap (Fin 2)) :=
        traceNorm_tensorId_le_diamondNorm (transposeMap (Fin 2)) hρ

end FinTwoWitnesses
end PaperLib.QuantumChannel
