module

public import PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.Defs
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import PaperLib.Optimization.Conic.HermitianSemidefinite

import PaperLib.InformationTheory.QuantumEntropy.Gibbs
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# The Diamond Norm for Finite-Dimensional Quantum Superoperators

Theory of the Kitaev–Watrous diamond norm (completely bounded trace norm) $\|\Phi\|_\diamond$ for
finite-dimensional complex linear superoperators $\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$
under standard Lean axioms:
1. **Diamond norm over the trace-norm unit ball and norm axioms**:
   `PaperLib.QuantumChannel.diamondNorm`, `PaperLib.QuantumChannel.diamondNorm_def`,
   `PaperLib.QuantumChannel.bddAbove_diamondNorm_set`,
   `PaperLib.QuantumChannel.diamondNorm_nonneg`, `PaperLib.QuantumChannel.diamondNorm_zero`,
   `PaperLib.QuantumChannel.diamondNorm_neg`, `PaperLib.QuantumChannel.diamondNorm_smul`,
   `PaperLib.QuantumChannel.diamondNorm_real_smul`, `PaperLib.QuantumChannel.diamondNorm_add_le`,
   `PaperLib.QuantumChannel.traceNorm_tensorId_le_diamondNorm_of_traceNorm_le_one`,
   `PaperLib.QuantumChannel.traceNorm_tensorId_le_diamondNorm_mul`,
   `PaperLib.QuantumChannel.traceNorm_tensorId_le_diamondNorm`,
   `PaperLib.QuantumChannel.traceNorm_apply_le_diamondNorm_mul`,
   `PaperLib.QuantumChannel.diamondNorm_eq_zero_iff`,
   `PaperLib.QuantumChannel.diamondNorm_comp_le`, and
   `PaperLib.QuantumChannel.exists_traceNorm_le_one_diamondNorm_eq`.
2. **Variational trace norm and pure-state Choi compression**:
   `PaperLib.QuantumChannel.IsHermitian.hermTraceInner_le_traceNorm`,
   `PaperLib.QuantumChannel.IsHermitian.exists_hermTraceInner_eq_traceNorm`, and
   `PaperLib.QuantumChannel.traceNorm_sqrt_kronecker_choiMatrix_le_diamondNorm`.
3. **Concrete `Fin 2` separation witness for non-Hermitian-preserving maps**:
   `exists_not_isHermitianPreserving_sSup_isDensityMatrix_lt_diamondNorm_fin_two`.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace PaperLib.QuantumChannel

/-! ### Private Entrywise Bound, Continuity, and Compactness Helpers -/

section PrivateHelpers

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

private lemma isCompact_setOf_traceNorm_le_one {m : Type*} [Fintype m] :
    IsCompact {X : Matrix m m ℂ | X.kyFanTraceNorm ≤ 1} := by
  have hsub : {X : Matrix m m ℂ | X.kyFanTraceNorm ≤ 1} ⊆
      Set.univ.pi (fun _ : m ↦ Set.univ.pi fun _ : m ↦ Metric.closedBall (0 : ℂ) 1) := by
    intro X hX p _ q _
    simpa [Metric.mem_closedBall, dist_zero_right] using
      (norm_apply_le_traceNorm X p q).trans hX
  have hcomp : IsCompact
      (Set.univ.pi (fun _ : m ↦ Set.univ.pi fun _ : m ↦ Metric.closedBall (0 : ℂ) 1)) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1
  have hclosed : IsClosed {X : Matrix m m ℂ | X.kyFanTraceNorm ≤ 1} :=
    isClosed_le continuous_traceNorm continuous_const
  exact hcomp.of_isClosed_subset hclosed hsub

private lemma mul_sSup_of_nonneg {r : ℝ} (hr : 0 ≤ r) {s : Set ℝ}
    (hne : s.Nonempty) (hbdd : BddAbove s) : r * sSup s = sSup ((fun x : ℝ ↦ r * x) '' s) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have himg : (fun x : ℝ ↦ (0 : ℝ) * x) '' s = {0} := by
      ext y; simp only [Set.mem_image, zero_mul, exists_and_right, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hy ↦ ⟨hne, hy.symm⟩⟩
    rw [himg, csSup_singleton, zero_mul]
  · refine le_antisymm ?_ ?_
    · refine (le_div_iff₀' hr_pos).mp (csSup_le hne fun x hx ↦ (le_div_iff₀' hr_pos).mpr ?_)
      obtain ⟨M, hM⟩ := hbdd
      exact le_csSup ⟨r * M, by rintro _ ⟨y, hy, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hy) hr⟩
        ⟨x, hx, rfl⟩
    · refine csSup_le (hne.image _) fun _ ⟨x, hx, h⟩ ↦
        h ▸ mul_le_mul_of_nonneg_left (le_csSup hbdd hx) hr

private lemma posSemidef_single_self {m : Type*} [DecidableEq m] (a₀ : m) :
    (Matrix.single a₀ a₀ (1 : ℂ)).PosSemidef := by
  have heq : Matrix.single a₀ a₀ (1 : ℂ) =
      Matrix.vecMulVec (Pi.single a₀ (1 : ℂ)) (star (Pi.single a₀ (1 : ℂ))) := by
    ext a₁ a₂
    by_cases h1 : a₁ = a₀ <;> by_cases h2 : a₂ = a₀ <;>
      simp [Matrix.single_apply, Matrix.vecMulVec_apply, h1, h2] <;> tauto
  rw [heq]; exact Matrix.posSemidef_vecMulVec_self_star _

private lemma traceNorm_fromBlocks_zero {m k : Type*} [Fintype m] [Fintype k]
    (M : Matrix m m ℂ) :
    (Matrix.fromBlocks M (0 : Matrix m k ℂ) (0 : Matrix k m ℂ)
      (0 : Matrix k k ℂ)).kyFanTraceNorm = M.kyFanTraceNorm := by
  classical
  obtain ⟨U, hU_mem, hUM_psd⟩ := Matrix.exists_unitary_mul_posSemidef M
  let P : Matrix (m ⊕ k) (m ⊕ k) ℂ :=
    Matrix.fromBlocks M (0 : Matrix m k ℂ) (0 : Matrix k m ℂ) (0 : Matrix k k ℂ)
  let V : Matrix (m ⊕ k) (m ⊕ k) ℂ :=
    Matrix.fromBlocks U (0 : Matrix m k ℂ) (0 : Matrix k m ℂ) (1 : Matrix k k ℂ)
  have hU_unit : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU_mem
  have hV_mem : V ∈ Matrix.unitaryGroup (m ⊕ k) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    dsimp only [V]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp [hU_unit, Matrix.fromBlocks_one]
  have hVP : V * P = Matrix.fromBlocks (U * M) 0 0 0 := by
    dsimp only [V, P]
    rw [Matrix.fromBlocks_multiply]
    simp
  have hQ_psd : (Matrix.fromBlocks (U * M) (0 : Matrix m k ℂ) (0 : Matrix k m ℂ)
      (0 : Matrix k k ℂ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.IsHermitian.fromBlocks hUM_psd.isHermitian (by simp) Matrix.isHermitian_zero)
      fun z ↦ ?_
    have hquad : star z ⬝ᵥ
        (Matrix.fromBlocks (U * M) (0 : Matrix m k ℂ) (0 : Matrix k m ℂ)
          (0 : Matrix k k ℂ)) *ᵥ z =
        star (z ∘ Sum.inl) ⬝ᵥ (U * M) *ᵥ (z ∘ Sum.inl) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    rw [hquad]
    exact hUM_psd.dotProduct_mulVec_nonneg _
  have htr : (Matrix.fromBlocks (U * M) (0 : Matrix m k ℂ) (0 : Matrix k m ℂ)
      (0 : Matrix k k ℂ)).trace = (U * M).trace := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  calc P.kyFanTraceNorm
      = (V * P).kyFanTraceNorm := (Matrix.traceNorm_unitary_mul ⟨V, hV_mem⟩ P).symm
    _ = (Matrix.fromBlocks (U * M) (0 : Matrix m k ℂ) (0 : Matrix k m ℂ)
          (0 : Matrix k k ℂ)).kyFanTraceNorm := by rw [hVP]
    _ = RCLike.re (Matrix.fromBlocks (U * M) (0 : Matrix m k ℂ) (0 : Matrix k m ℂ)
          (0 : Matrix k k ℂ)).trace := hQ_psd.traceNorm_eq_re_trace
    _ = RCLike.re (U * M).trace := by rw [htr]
    _ = (U * M).kyFanTraceNorm := hUM_psd.traceNorm_eq_re_trace.symm
    _ = M.kyFanTraceNorm := Matrix.traceNorm_unitary_mul ⟨U, hU_mem⟩ M

private lemma traceNorm_single_kronecker {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] (a₀ : A) (M : Matrix B B ℂ) :
    (Matrix.single a₀ a₀ (1 : ℂ) ⊗ₖ M).kyFanTraceNorm = M.kyFanTraceNorm := by
  let Rest : Type _ := {a : A // a ≠ a₀} × B
  let e : B ⊕ Rest ≃ A × B :=
    { toFun := Sum.elim (fun b ↦ (a₀, b)) (fun p ↦ (p.1.1, p.2))
      invFun := fun q ↦ if h : q.1 = a₀ then Sum.inl q.2 else Sum.inr (⟨q.1, h⟩, q.2)
      left_inv := by
        rintro (b | ⟨⟨a, ha⟩, b⟩)
        · simp
        · simp [ha]
      right_inv := by
        rintro ⟨a, b⟩
        by_cases ha : a = a₀
        · subst ha; simp
        · simp [ha] }
  have hsub : (Matrix.single a₀ a₀ (1 : ℂ) ⊗ₖ M).submatrix e e =
      Matrix.fromBlocks M (0 : Matrix B Rest ℂ) (0 : Matrix Rest B ℂ)
        (0 : Matrix Rest Rest ℂ) := by
    ext (b₁ | ⟨⟨a₁, ha₁⟩, b₁⟩) (b₂ | ⟨⟨a₂, ha₂⟩, b₂⟩)
    · simp [e]
    · simp [e, Ne.symm ha₂]
    · simp [e, Ne.symm ha₁]
    · simp [e, Ne.symm ha₁]
  rw [← Matrix.traceNorm_submatrix_equiv e e, hsub, traceNorm_fromBlocks_zero]

end PrivateHelpers

/-! ### Section 1: Kitaev–Watrous Diamond Norm and Norm Axioms -/

section DiamondNormBasic

/-- The **diamond norm** (completely bounded trace norm) $\|\Phi\|_\diamond$ of a
$\mathbb{C}$-linear superoperator $\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$, defined as the
supremum of $\|(\mathrm{id}_A \otimes \Phi)(X)\|_1$ over the trace-norm unit ball
$\{X \in M_{A \times A}(\mathbb{C}) \mid \|X\|_1 \le 1\}$. -/
@[expose] noncomputable def diamondNorm {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : ℝ :=
  sSup {r : ℝ | ∃ X : Matrix (A × A) (A × A) ℂ,
    X.kyFanTraceNorm ≤ 1 ∧ r = (tensorId A Φ X).kyFanTraceNorm}

/-- Explicit supremum characterization of `PaperLib.QuantumChannel.diamondNorm` over the trace-norm
unit ball. -/
theorem diamondNorm_def {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    diamondNorm Φ = sSup {r : ℝ | ∃ X : Matrix (A × A) (A × A) ℂ,
      X.kyFanTraceNorm ≤ 1 ∧ r = (tensorId A Φ X).kyFanTraceNorm} := by
  rfl

/-- The set of amplified trace norms over the trace-norm unit ball is bounded above. -/
theorem bddAbove_diamondNorm_set {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    BddAbove {r : ℝ | ∃ X : Matrix (A × A) (A × A) ℂ,
      X.kyFanTraceNorm ≤ 1 ∧ r = (tensorId A Φ X).kyFanTraceNorm} := by
  classical
  refine ⟨∑ p : A × A, ∑ q : A × A,
    (tensorId A Φ (Matrix.single p q (1 : ℂ))).kyFanTraceNorm, ?_⟩
  rintro r ⟨X, hX, rfl⟩
  have hdecomp : tensorId A Φ X =
      ∑ p : A × A, ∑ q : A × A, X p q • tensorId A Φ (Matrix.single p q (1 : ℂ)) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    simp_rw [map_sum, map_smul]
  rw [hdecomp]
  refine (traceNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  refine (traceNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  rw [Matrix.kyFanTraceNorm_smul]
  exact mul_le_of_le_one_left (Matrix.kyFanTraceNorm_nonneg _)
    ((norm_apply_le_traceNorm X p q).trans hX)

private lemma nonempty_diamondNorm_set {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    {r : ℝ | ∃ X : Matrix (A × A) (A × A) ℂ,
      X.kyFanTraceNorm ≤ 1 ∧ r = (tensorId A Φ X).kyFanTraceNorm}.Nonempty :=
  ⟨0, 0, by simp, by simp⟩

/-- Nonnegativity of the diamond norm: $0 \le \|\Phi\|_\diamond$. -/
theorem diamondNorm_nonneg {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : 0 ≤ diamondNorm Φ := by
  rw [diamondNorm_def]
  exact Real.sSup_nonneg fun r ⟨_, _, hr⟩ ↦ hr ▸ Matrix.kyFanTraceNorm_nonneg _

/-- The diamond norm of the zero superoperator is zero. -/
@[simp, grind =]
theorem diamondNorm_zero {A B : Type*} [Fintype A] [Fintype B] :
    diamondNorm (0 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) = 0 := by
  refine le_antisymm ?_ (diamondNorm_nonneg 0)
  rw [diamondNorm_def]
  exact csSup_le (nonempty_diamondNorm_set 0) fun r ⟨_, _, hr⟩ ↦ by simp [hr]

/-- Negation invariance of the diamond norm: $\|-\Phi\|_\diamond = \|\Phi\|_\diamond$. -/
@[simp, grind =]
theorem diamondNorm_neg {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : diamondNorm (-Φ) = diamondNorm Φ := by
  rw [diamondNorm_def, diamondNorm_def]
  congr 1; ext r
  simp only [Set.mem_ofPred_eq, tensorId_neg, LinearMap.neg_apply, Matrix.kyFanTraceNorm_neg]

/-- Absolute homogeneity of the diamond norm:
$\|c \cdot \Phi\|_\diamond = \|c\| \|\Phi\|_\diamond$. -/
@[simp, grind =]
theorem diamondNorm_smul {A B : Type*} [Fintype A] [Fintype B]
    (c : ℂ) (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    diamondNorm (c • Φ) = ‖c‖ * diamondNorm Φ := by
  classical
  rw [diamondNorm_def, diamondNorm_def]
  have hset : {r : ℝ | ∃ X : Matrix (A × A) (A × A) ℂ,
      X.kyFanTraceNorm ≤ 1 ∧ r = (tensorId A (c • Φ) X).kyFanTraceNorm} =
      (fun x : ℝ ↦ ‖c‖ * x) '' {r : ℝ | ∃ X : Matrix (A × A) (A × A) ℂ,
        X.kyFanTraceNorm ≤ 1 ∧ r = (tensorId A Φ X).kyFanTraceNorm} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_image, tensorId_smul, LinearMap.smul_apply,
      Matrix.kyFanTraceNorm_smul]
    exact ⟨fun ⟨X, hX, hr⟩ ↦ ⟨_, ⟨X, hX, rfl⟩, hr.symm⟩,
      fun ⟨_, ⟨X, hX, rfl⟩, hr⟩ ↦ ⟨X, hX, hr.symm⟩⟩
  rw [hset]
  exact (mul_sSup_of_nonneg (norm_nonneg c) (nonempty_diamondNorm_set Φ)
    (bddAbove_diamondNorm_set Φ)).symm

/-- Real scalar homogeneity of the diamond norm:
$\|r \cdot \Phi\|_\diamond = |r| \|\Phi\|_\diamond$. -/
theorem diamondNorm_real_smul {A B : Type*} [Fintype A] [Fintype B]
    (r : ℝ) (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    diamondNorm (r • Φ) = |r| * diamondNorm Φ := by
  have hr : (r • Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) = (r : ℂ) • Φ := by
    ext M b₁ b₂; simp [Complex.real_smul]
  rw [hr, diamondNorm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- **Triangle inequality** for the diamond norm:
$\|\Phi + \Psi\|_\diamond \le \|\Phi\|_\diamond + \|\Psi\|_\diamond$. -/
theorem diamondNorm_add_le {A B : Type*} [Fintype A] [Fintype B]
    (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    diamondNorm (Φ + Ψ) ≤ diamondNorm Φ + diamondNorm Ψ := by
  classical
  rw [diamondNorm_def]
  refine csSup_le (nonempty_diamondNorm_set (Φ + Ψ)) ?_
  rintro r ⟨X, hX, rfl⟩
  rw [tensorId_add, LinearMap.add_apply]
  exact (Matrix.kyFanTraceNorm_add_le _ _).trans
    (add_le_add (le_csSup (bddAbove_diamondNorm_set Φ) ⟨X, hX, rfl⟩)
      (le_csSup (bddAbove_diamondNorm_set Ψ) ⟨X, hX, rfl⟩))

/-- For any matrix $X \in M_{A \times A}(\mathbb{C})$ with $\|X\|_1 \le 1$,
$\|(\mathrm{id}_A \otimes \Phi)(X)\|_1 \le \|\Phi\|_\diamond$. -/
theorem traceNorm_tensorId_le_diamondNorm_of_traceNorm_le_one {A B : Type*}
    [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    {X : Matrix (A × A) (A × A) ℂ} (hX : X.kyFanTraceNorm ≤ 1) :
    (tensorId A Φ X).kyFanTraceNorm ≤ diamondNorm Φ := by
  rw [diamondNorm_def]; exact le_csSup (bddAbove_diamondNorm_set Φ) ⟨X, hX, rfl⟩

/-- Multiplicative trace-norm bound for amplified superoperators: for every
$X \in M_{A \times A}(\mathbb{C})$,
$\|(\mathrm{id}_A \otimes \Phi)(X)\|_1 \le \|\Phi\|_\diamond \|X\|_1$. -/
theorem traceNorm_tensorId_le_diamondNorm_mul {A B : Type*}
    [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (X : Matrix (A × A) (A × A) ℂ) :
    (tensorId A Φ X).kyFanTraceNorm ≤ diamondNorm Φ * X.kyFanTraceNorm := by
  rcases eq_or_lt_of_le X.kyFanTraceNorm_nonneg with h0 | hpos
  · have hX0 : X = 0 := Matrix.kyFanTraceNorm_eq_zero_iff.mp h0.symm
    simp [hX0]
  · let Y : Matrix (A × A) (A × A) ℂ := ((X.kyFanTraceNorm : ℝ)⁻¹ : ℂ) • X
    have hnorm : ‖((X.kyFanTraceNorm : ℝ)⁻¹ : ℂ)‖ = (X.kyFanTraceNorm)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    have hY_tn : Y.kyFanTraceNorm ≤ 1 := by
      rw [Matrix.kyFanTraceNorm_smul, hnorm, inv_mul_cancel₀ hpos.ne']
    have hle := traceNorm_tensorId_le_diamondNorm_of_traceNorm_le_one Φ hY_tn
    rw [map_smul, Matrix.kyFanTraceNorm_smul, hnorm] at hle
    exact ((inv_mul_le_iff₀ hpos).mp hle).trans_eq (mul_comm _ _)

/-- For any bipartite density matrix $\rho \in \mathcal{D}(A \times A)$,
$\|(\mathrm{id}_A \otimes \Phi)(\rho)\|_1 \le \|\Phi\|_\diamond$. -/
theorem traceNorm_tensorId_le_diamondNorm {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    {ρ : Matrix (A × A) (A × A) ℂ} (hρ : ρ.IsDensityMatrix) :
    (tensorId A Φ ρ).kyFanTraceNorm ≤ diamondNorm Φ := by
  have htn : ρ.kyFanTraceNorm ≤ 1 := by simp [hρ.posSemidef.traceNorm_eq_re_trace, hρ.trace]
  exact traceNorm_tensorId_le_diamondNorm_of_traceNorm_le_one Φ htn

/-- Operator-norm dominance on unamplified inputs: for every $X \in M_A(\mathbb{C})$,
$\|\Phi(X)\|_1 \le \|\Phi\|_\diamond \|X\|_1$. -/
theorem traceNorm_apply_le_diamondNorm_mul {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (X : Matrix A A ℂ) :
    (Φ X).kyFanTraceNorm ≤ diamondNorm Φ * X.kyFanTraceNorm := by
  classical
  by_cases hA : IsEmpty A
  · have hX0 : X = 0 := Subsingleton.elim X 0
    simp [hX0]
  · rw [not_isEmpty_iff] at hA
    obtain ⟨a₀⟩ := hA
    have hin : (Matrix.single a₀ a₀ (1 : ℂ) ⊗ₖ X).kyFanTraceNorm = X.kyFanTraceNorm :=
      traceNorm_single_kronecker a₀ X
    have hout :
        (tensorId A Φ (Matrix.single a₀ a₀ (1 : ℂ) ⊗ₖ X)).kyFanTraceNorm =
          (Φ X).kyFanTraceNorm := by
      rw [tensorId_kronecker, traceNorm_single_kronecker]
    calc (Φ X).kyFanTraceNorm
        = (tensorId A Φ (Matrix.single a₀ a₀ (1 : ℂ) ⊗ₖ X)).kyFanTraceNorm := hout.symm
      _ ≤ diamondNorm Φ * (Matrix.single a₀ a₀ (1 : ℂ) ⊗ₖ X).kyFanTraceNorm :=
          traceNorm_tensorId_le_diamondNorm_mul Φ _
      _ = diamondNorm Φ * X.kyFanTraceNorm := by rw [hin]

/-- Faithfulness (definiteness) of the diamond norm: $\|\Phi\|_\diamond = 0$ if and only if
$\Phi = 0$. -/
@[simp, grind =]
theorem diamondNorm_eq_zero_iff {A B : Type*} [Fintype A] [Fintype B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} :
    diamondNorm Φ = 0 ↔ Φ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ diamondNorm_zero⟩
  ext X b₁ b₂
  have hle := traceNorm_apply_le_diamondNorm_mul Φ X
  rw [h0, zero_mul] at hle
  have hΦX : Φ X = 0 := Matrix.kyFanTraceNorm_eq_zero_iff.mp
    (le_antisymm hle (Matrix.kyFanTraceNorm_nonneg _))
  simp [hΦX]

/-- Attainment of the diamond norm on the compact trace-norm unit ball: there exists
$X \in M_{A \times A}(\mathbb{C})$ with $\|X\|_1 \le 1$ such that
$\|(\mathrm{id}_A \otimes \Phi)(X)\|_1 = \|\Phi\|_\diamond$. -/
theorem exists_traceNorm_le_one_diamondNorm_eq {A B : Type*}
    [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    ∃ X : Matrix (A × A) (A × A) ℂ,
      X.kyFanTraceNorm ≤ 1 ∧ (tensorId A Φ X).kyFanTraceNorm = diamondNorm Φ := by
  let S : Set (Matrix (A × A) (A × A) ℂ) := {X | X.kyFanTraceNorm ≤ 1}
  have hne : S.Nonempty := ⟨0, by simp [S]⟩
  have hcont : Continuous (fun X : Matrix (A × A) (A × A) ℂ ↦ (tensorId A Φ X).kyFanTraceNorm) :=
    continuous_traceNorm.comp (LinearMap.continuous_of_finiteDimensional
      ((tensorId A Φ).restrictScalars ℝ))
  obtain ⟨X, hX, hmax⟩ := isCompact_setOf_traceNorm_le_one.exists_isMaxOn hne hcont.continuousOn
  refine ⟨X, hX, le_antisymm (traceNorm_tensorId_le_diamondNorm_of_traceNorm_le_one Φ hX) ?_⟩
  rw [diamondNorm_def]
  exact csSup_le (nonempty_diamondNorm_set Φ) (fun r ⟨Y, hY, hr⟩ ↦ hr ▸ hmax hY)

/-- **Submultiplicativity of the diamond norm** on endomorphism-compatible composable pairs:
for any $\Phi : M_A(\mathbb{C}) \to M_A(\mathbb{C})$ and
$\Psi : M_A(\mathbb{C}) \to M_C(\mathbb{C})$,
$\|\Psi \circ \Phi\|_\diamond \le \|\Psi\|_\diamond \|\Phi\|_\diamond$. -/
theorem diamondNorm_comp_le {A C : Type*} [Fintype A] [Fintype C]
    (Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ) (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) :
    diamondNorm (Ψ.comp Φ) ≤ diamondNorm Ψ * diamondNorm Φ := by
  classical
  rw [diamondNorm_def]
  refine csSup_le (nonempty_diamondNorm_set (Ψ.comp Φ)) ?_
  rintro r ⟨X, hX, rfl⟩
  rw [tensorId_comp, LinearMap.comp_apply]
  calc (tensorId A Ψ (tensorId A Φ X)).kyFanTraceNorm
      ≤ diamondNorm Ψ * (tensorId A Φ X).kyFanTraceNorm := traceNorm_tensorId_le_diamondNorm_mul Ψ _
    _ ≤ diamondNorm Ψ * diamondNorm Φ :=
        mul_le_mul_of_nonneg_left
          (traceNorm_tensorId_le_diamondNorm_of_traceNorm_le_one Φ hX) (diamondNorm_nonneg Ψ)

end DiamondNormBasic

/-! ### Section 2: Variational Trace-Norm Formula and Pure-State Choi Compression -/

section VariationalAndPureState

/-- Upper variational trace-norm bound for Hermitian matrices: if $H, W \in \mathrm{Herm}(n)$
satisfy $-I_n \preceq H \preceq I_n$ (i.e. $I_n - H \succeq 0$ and $I_n + H \succeq 0$), then
$\mathrm{Re}\,\mathrm{tr}(H W) \le \|W\|_1$. -/
theorem IsHermitian.hermTraceInner_le_traceNorm {n : Type*} [Fintype n] [DecidableEq n]
    {H W : Matrix n n ℂ} (_hH : H.IsHermitian) (hW : W.IsHermitian)
    (h1 : (1 - H).PosSemidef) (h2 : (1 + H).PosSemidef) :
    Matrix.hermTraceInner H W ≤ W.kyFanTraceNorm := by
  let U : Matrix n n ℂ := hW.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal fun i : n ↦ ((hW.eigenvalues i : ℝ) : ℂ)
  let H' : Matrix n n ℂ := Uᴴ * H * U
  have hspec : W = U * D * Uᴴ := hW.spectral_theorem
  have htr : (H * W).trace = (H' * D).trace := by
    rw [hspec, ← Matrix.mul_assoc, Matrix.trace_mul_cycle H (U * D) Uᴴ]
    simp only [H', Matrix.mul_assoc]
  have hdiag_le (i : n) : |(H' i i).re| ≤ 1 := by
    have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hW.eigenvectorUnitary
    have h1' : (1 - H').PosSemidef := by
      have hc := h1.conjTranspose_mul_mul_same U
      rwa [show Uᴴ * (1 - H) * U = 1 - H' by
        simp only [H', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU]] at hc
    have h2' : (1 + H').PosSemidef := by
      have hc := h2.conjTranspose_mul_mul_same U
      rwa [show Uᴴ * (1 + H) * U = 1 + H' by
        simp only [H', Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUU]] at hc
    have hd1 : 0 ≤ ((1 - H') i i).re := (Complex.nonneg_iff.mp (h1'.diag_nonneg (i := i))).1
    have hd2 : 0 ≤ ((1 + H') i i).re := (Complex.nonneg_iff.mp (h2'.diag_nonneg (i := i))).1
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq, Complex.sub_re,
      Complex.add_re, Complex.one_re] at hd1 hd2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hinner : Matrix.hermTraceInner H W = ∑ i : n, (H' i i).re * hW.eigenvalues i := by
    rw [Matrix.hermTraceInner_def, htr]
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [D, Matrix.mul_diagonal]
  rw [hinner, hW.kyFanTraceNorm_eq_sum_abs_eigenvalues]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc (H' i i).re * hW.eigenvalues i
      ≤ |(H' i i).re| * |hW.eigenvalues i| := (le_abs_self _).trans_eq (abs_mul _ _)
    _ ≤ 1 * |hW.eigenvalues i| := mul_le_mul_of_nonneg_right (hdiag_le i) (abs_nonneg _)
    _ = |hW.eigenvalues i| := one_mul _

/-- Variational trace-norm attainment for Hermitian matrices: for every $W \in \mathrm{Herm}(n)$,
there exists $H \in \mathrm{Herm}(n)$ with $I_n - H \succeq 0$, $I_n + H \succeq 0$, and
$\mathrm{Re}\,\mathrm{tr}(H W) = \|W\|_1$. -/
theorem IsHermitian.exists_hermTraceInner_eq_traceNorm {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.IsHermitian) :
    ∃ H : Matrix n n ℂ, H.IsHermitian ∧ (1 - H).PosSemidef ∧ (1 + H).PosSemidef ∧
      Matrix.hermTraceInner H W = W.kyFanTraceNorm := by
  let U : Matrix n n ℂ := hW.eigenvectorUnitary
  let s : n → ℝ := fun i ↦ if 0 ≤ hW.eigenvalues i then 1 else -1
  let S : Matrix n n ℂ := Matrix.diagonal fun i : n ↦ ((s i : ℝ) : ℂ)
  let H : Matrix n n ℂ := U * S * Uᴴ
  have hs_herm : S.IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ Complex.conj_ofReal (s i))
  have hH : H.IsHermitian := by
    simp only [H, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hs_herm.eq, Matrix.mul_assoc]
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hW.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := Unitary.coe_star_mul_self hW.eigenvectorUnitary
  have hpm_psd (c : ℝ) (hc : ∀ i, 0 ≤ 1 + c * s i) : (1 + c • H).PosSemidef := by
    have hdiag : (Matrix.diagonal fun i : n ↦ ((1 + c * s i : ℝ) : ℂ)).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i ↦ by have := hc i; positivity
    have heq : 1 + c • H = U * (Matrix.diagonal fun i : n ↦ ((1 + c * s i : ℝ) : ℂ)) * Uᴴ := by
      have hd : (1 : Matrix n n ℂ) + c • S =
          Matrix.diagonal fun i : n ↦ ((1 + c * s i : ℝ) : ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [S, hij, Complex.real_smul]
      rw [← hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hUU]
    rw [heq]; exact hdiag.mul_mul_conjTranspose_same U
  have h1 : (1 - H).PosSemidef := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ H]
    exact hpm_psd (-1) fun i ↦ by dsimp only [s]; split_ifs <;> norm_num
  have h2 : (1 + H).PosSemidef := by
    rw [← one_smul ℝ H]; exact hpm_psd 1 fun i ↦ by dsimp only [s]; split_ifs <;> norm_num
  have htr : Matrix.hermTraceInner H W = W.kyFanTraceNorm := by
    let D : Matrix n n ℂ := Matrix.diagonal fun i : n ↦ ((hW.eigenvalues i : ℝ) : ℂ)
    have hspec : W = U * D * Uᴴ := hW.spectral_theorem
    have hprod : H * W = U * (S * D) * Uᴴ := by
      calc H * W = (U * S * Uᴴ) * (U * D * Uᴴ) := by rw [hspec]
        _ = U * S * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (S * D) * Uᴴ := by rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have htrace : (H * W).trace = (S * D).trace := by
      rw [hprod, Matrix.trace_mul_cycle, hU'U, Matrix.one_mul]
    rw [Matrix.hermTraceInner_def, htrace]
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum,
      hW.kyFanTraceNorm_eq_sum_abs_eigenvalues]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [S, D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, ← Complex.ofReal_mul,
      Complex.ofReal_re, s]
    split_ifs with hi
    · rw [one_mul, abs_of_nonneg hi]
    · push Not at hi; rw [neg_one_mul, abs_of_neg hi]
  exact ⟨H, hH, h1, h2, htr⟩

private def pureStateOfMatrix {A : Type*} (R : Matrix A A ℂ) : Matrix (A × A) (A × A) ℂ :=
  Matrix.vecMulVec (fun p : A × A ↦ R p.1 p.2) (star fun p : A × A ↦ R p.1 p.2)

private lemma pureStateOfMatrix_posSemidef {A : Type*} (R : Matrix A A ℂ) :
    (pureStateOfMatrix R).PosSemidef := Matrix.posSemidef_vecMulVec_self_star _

private lemma pureStateOfMatrix_trace {A : Type*} [Fintype A]
    {R : Matrix A A ℂ} (hR : R.IsHermitian) :
    (pureStateOfMatrix R).trace = (R * R).trace := by
  simp only [pureStateOfMatrix, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, Fintype.sum_prod_type, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
  rw [show star (R a₁ a₂) = R a₂ a₁ from
    (by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hR.eq a₂) a₁)]

private lemma tensorId_pureStateOfMatrix {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) {R : Matrix A A ℂ} (hR : R.IsHermitian) :
    tensorId A Φ (pureStateOfMatrix R) =
      (R ⊗ₖ (1 : Matrix B B ℂ)) * choiMatrix Φ * (R ⊗ₖ (1 : Matrix B B ℂ)) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [tensorId_apply, apply_eq_sum_choiMatrix_apply]
  simp only [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.one_apply, Matrix.of_apply,
    pureStateOfMatrix, Matrix.vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconj : star (R a₂ j) = R j a₂ := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hR.eq j) a₂
  rw [hconj]; ring

/-- Pure-state Choi compression bound: for every density matrix $\sigma \in \mathcal{D}(A)$,
$\|(\sigma^{1/2} \otimes I_B) C_\Phi (\sigma^{1/2} \otimes I_B)\|_1 \le \|\Phi\|_\diamond$. -/
theorem traceNorm_sqrt_kronecker_choiMatrix_le_diamondNorm {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    {σ : Matrix A A ℂ} (hσ : σ.IsDensityMatrix) :
    ((CFC.sqrt σ ⊗ₖ (1 : Matrix B B ℂ)) * choiMatrix Φ *
      (CFC.sqrt σ ⊗ₖ (1 : Matrix B B ℂ))).kyFanTraceNorm ≤ diamondNorm Φ := by
  have : Nonempty A := ⟨(hσ.nonempty).some⟩
  let R : Matrix A A ℂ := CFC.sqrt σ
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg σ)
  have hR_sq : R * R = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  have hρ : (pureStateOfMatrix R).IsDensityMatrix :=
    Matrix.isDensityMatrix_iff.mpr ⟨pureStateOfMatrix_posSemidef R,
      (pureStateOfMatrix_trace hR_psd.isHermitian).trans (hR_sq ▸ hσ.trace)⟩
  rw [← tensorId_pureStateOfMatrix Φ hR_psd.isHermitian]
  exact traceNorm_tensorId_le_diamondNorm Φ hρ

end VariationalAndPureState

/-! ### Section 3: Non-Hermitian-Preserving Separation Witness on `Fin 2` -/

section NonHPSeparationWitness

/-- Concrete separation witness on $M_2(\mathbb{C})$: for the non-Hermitian-preserving map
$\Phi(Z) = Z_{0,1} E_{0,0}$, the supremum over bipartite density matrices is at most $1/2$, whereas
the Kitaev–Watrous diamond norm is $\|\Phi\|_\diamond = 1$ (showing that restricting to density
matrices strictly underestimates $\|\Phi\|_\diamond$ when $\Phi$ is not Hermitian-preserving). -/
theorem exists_not_isHermitianPreserving_sSup_isDensityMatrix_lt_diamondNorm_fin_two :
    ∃ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      ¬ IsHermitianPreserving Φ ∧
      sSup {r : ℝ | ∃ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        ρ.IsDensityMatrix ∧ r = (tensorId (Fin 2) Φ ρ).kyFanTraceNorm} ≤ 1 / 2 ∧
      diamondNorm Φ = 1 := by
  let E₀₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 (1 : ℂ)
  let Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun Z ↦ Z 0 1 • E₀₀
      map_add' := fun X Y ↦ by simp [add_smul]
      map_smul' := fun c X ↦ by simp [mul_smul] }
  have hnot_hp : ¬ IsHermitianPreserving Φ := by
    intro hhp
    let H : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.single 0 1 Complex.I + Matrix.single 1 0 (-Complex.I)
    have hH : H.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H]
    have h00 := congrArg Complex.im (congrFun (congrFun (hhp H hH).eq 0) 0)
    simp [Φ, E₀₀, H] at h00
    linarith
  have hout_eq (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
      tensorId (Fin 2) Φ X =
        (Matrix.of fun a₁ a₂ : Fin 2 ↦ X (a₁, 0) (a₂, 1)) ⊗ₖ E₀₀ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [Φ, E₀₀, tensorId_apply, Matrix.single_apply]
  have hswap : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, (M ⊗ₖ E₀₀).kyFanTraceNorm = M.kyFanTraceNorm := by
    intro M
    let σ : Fin 2 × Fin 2 ≃ Fin 2 × Fin 2 := Equiv.prodComm (Fin 2) (Fin 2)
    have hsub : (M ⊗ₖ E₀₀).submatrix σ σ = E₀₀ ⊗ₖ M := by
      ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
      simp [σ, mul_comm]
    rw [← Matrix.traceNorm_submatrix_equiv σ σ, hsub]
    exact traceNorm_single_kronecker (0 : Fin 2) M
  have hblock_tn (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
      (Matrix.of fun a₁ a₂ : Fin 2 ↦ X (a₁, 0) (a₂, 1)).kyFanTraceNorm ≤ X.kyFanTraceNorm := by
    let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a₁ a₂ ↦ X (a₁, 0) (a₂, 1)
    obtain ⟨W, hW_mem, hWM_psd⟩ := Matrix.exists_unitary_mul_posSemidef M
    let u : Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 2) := fun i ↦
      WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ if p.2 = 0 then star (W i p.1) else 0
    let v : Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 2) := fun i ↦
      WithLp.toLp 2 (Pi.single (i, 1) 1)
    have hWW : W * Wᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hW_mem
    have hu : Orthonormal ℂ u := by
      rw [orthonormal_iff_ite]
      intro i j
      have hij := congrFun (congrFun hWW i) j
      simp only [u, PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.isValue, ↓reduceIte]
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, mul_comm] using hij
    have hv : Orthonormal ℂ v := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;> simp [v, PiLp.inner_apply]
    have hky := LinearMap.norm_sum_inner_le_kyFanSum (Matrix.toEuclideanLin X) hu hv
    have hsum : (∑ i : Fin 2, inner ℂ (u i) (Matrix.toEuclideanLin X (v i))) = (W * M).trace := by
      simp only [u, v, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
        Matrix.mulVec, dotProduct, Pi.single_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, Prod.mk.injEq, and_true, and_false,
        mul_one, mul_zero, add_zero, zero_add, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        M, Matrix.of_apply, ← RCLike.star_def, star_zero, star_star]
      ring
    have hcard_le : (Matrix.toEuclideanLin X).kyFanSum (Fintype.card (Fin 2)) ≤
        (Matrix.toEuclideanLin X).kyFanSum (Fintype.card (Fin 2 × Fin 2)) :=
      (Matrix.toEuclideanLin X).kyFanSum_mono (by decide)
    calc M.kyFanTraceNorm
        = (W * M).kyFanTraceNorm := (Matrix.traceNorm_unitary_mul ⟨W, hW_mem⟩ M).symm
      _ = RCLike.re (W * M).trace := hWM_psd.traceNorm_eq_re_trace
      _ ≤ ‖(W * M).trace‖ := RCLike.re_le_norm _
      _ = ‖∑ i : Fin 2, inner ℂ (u i) (Matrix.toEuclideanLin X (v i))‖ := by rw [hsum]
      _ ≤ (Matrix.toEuclideanLin X).kyFanSum (Fintype.card (Fin 2)) := hky
      _ ≤ (Matrix.toEuclideanLin X).kyFanSum (Fintype.card (Fin 2 × Fin 2)) := hcard_le
      _ = X.kyFanTraceNorm := (Matrix.traceNorm_def X).symm
  have hdm_bound : ∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      ρ.IsDensityMatrix → (tensorId (Fin 2) Φ ρ).kyFanTraceNorm ≤ 1 / 2 := by
    intro ρ hρ
    let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a₁ a₂ ↦ ρ (a₁, 0) (a₂, 1)
    obtain ⟨W, hW_mem, hWM_psd⟩ := Matrix.exists_unitary_mul_posSemidef M
    have hWW : W * Wᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hW_mem
    have hre_le : RCLike.re (W * M).trace ≤ 1 / 2 := by
      let z : Fin 2 → Fin 2 × Fin 2 → ℂ := fun i p ↦
        if p.2 = 0 then if p.1 = i then 1 else 0 else -W p.1 i
      have hquad (i : Fin 2) : 0 ≤ (star (z i) ⬝ᵥ ρ *ᵥ z i).re :=
        (Complex.nonneg_iff.mp (hρ.posSemidef.dotProduct_mulVec_nonneg (z i))).1
      have hsum_quad := add_nonneg (hquad 0) (hquad 1)
      have hρ_herm := hρ.isHermitian
      have h01 (a b : Fin 2) : ρ (b, 1) (a, 0) = star (ρ (a, 0) (b, 1)) := by
        simpa [Matrix.conjTranspose_apply] using
          (congrFun (congrFun hρ_herm.eq (b, 1)) (a, 0)).symm
      have hW_row (a b : Fin 2) :
          W a 0 * star (W b 0) + W a 1 * star (W b 1) = if a = b then 1 else 0 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using
          congrFun (congrFun hWW a) b
      have htr_one : (ρ (0, 0) (0, 0)).re + (ρ (0, 1) (0, 1)).re +
          (ρ (1, 0) (1, 0)).re + (ρ (1, 1) (1, 1)).re = 1 := by
        have htr := congrArg Complex.re hρ.trace
        simpa [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc] using htr
      have hexpand : (star (z 0) ⬝ᵥ ρ *ᵥ z 0).re + (star (z 1) ⬝ᵥ ρ *ᵥ z 1).re =
          1 - 2 * RCLike.re (W * M).trace := by
        have h1 : star (z 0) ⬝ᵥ ρ *ᵥ z 0 + star (z 1) ⬝ᵥ ρ *ᵥ z 1 =
            (ρ (0, 0) (0, 0) + ρ (0, 1) (0, 1) + ρ (1, 0) (1, 0) + ρ (1, 1) (1, 1)) -
              ((W * M).trace + star (W * M).trace) := by
          simp only [z, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
            Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, Pi.star_apply, star_neg,
            apply_ite star, star_one, star_zero, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
            M, Matrix.of_apply, h01, star_add, star_mul']
          have hr00 := hW_row 0 0
          have hr01 := hW_row 0 1
          have hr10 := hW_row 1 0
          have hr11 := hW_row 1 1
          simp only [↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero] at hr00 hr01 hr10 hr11
          linear_combination
            ρ (0, 1) (0, 1) * hr00 + ρ (0, 1) (1, 1) * hr10 +
              ρ (1, 1) (0, 1) * hr01 + ρ (1, 1) (1, 1) * hr11
        have hre := congrArg Complex.re h1
        have hstar_re : (star (W * M).trace).re = (W * M).trace.re :=
          Complex.conj_re (W * M).trace
        simp only [Complex.add_re, Complex.sub_re] at hre
        rw [RCLike.re_to_complex]
        linarith
      linarith
    rw [hout_eq, hswap]
    calc M.kyFanTraceNorm
        = (W * M).kyFanTraceNorm := (Matrix.traceNorm_unitary_mul ⟨W, hW_mem⟩ M).symm
      _ = RCLike.re (W * M).trace := hWM_psd.traceNorm_eq_re_trace
      _ ≤ 1 / 2 := hre_le
  have hsSup_le : sSup {r : ℝ | ∃ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ r = (tensorId (Fin 2) Φ ρ).kyFanTraceNorm} ≤ 1 / 2 := by
    refine Real.sSup_le ?_ (by norm_num)
    rintro r ⟨ρ, hρ, rfl⟩
    exact hdm_bound ρ hρ
  have hdnorm : diamondNorm Φ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [diamondNorm_def]
      refine csSup_le (nonempty_diamondNorm_set Φ) ?_
      rintro r ⟨X, hX, rfl⟩
      rw [hout_eq, hswap]
      exact (hblock_tn X).trans hX
    · let E₀₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 (1 : ℂ)
      let E₁₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 (1 : ℂ)
      have hE₀₁_tn : E₀₁.kyFanTraceNorm ≤ 1 := by
        let U_swap : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
        have hU_mem : U_swap ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
          rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [U_swap, Matrix.mul_apply, Fin.sum_univ_two]
        have hUE : U_swap * E₀₁ = E₁₁ := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [U_swap, E₀₁, E₁₁, Matrix.mul_apply, Fin.sum_univ_two]
        have h11_psd : E₁₁.PosSemidef := posSemidef_single_self 1
        calc E₀₁.kyFanTraceNorm
            = (U_swap * E₀₁).kyFanTraceNorm :=
              (Matrix.traceNorm_unitary_mul ⟨U_swap, hU_mem⟩ E₀₁).symm
          _ = E₁₁.kyFanTraceNorm := by rw [hUE]
          _ = RCLike.re E₁₁.trace := h11_psd.traceNorm_eq_re_trace
          _ ≤ 1 := by simp [E₁₁]
      have hΦE : Φ E₀₁ = E₀₀ := by simp [Φ, E₀₁]
      have h00_tn : E₀₀.kyFanTraceNorm = 1 := by
        rw [(posSemidef_single_self (0 : Fin 2)).traceNorm_eq_re_trace]; simp
      have hle := traceNorm_apply_le_diamondNorm_mul Φ E₀₁
      rw [hΦE, h00_tn] at hle
      have hle1 : diamondNorm Φ * E₀₁.kyFanTraceNorm ≤ diamondNorm Φ * 1 :=
        mul_le_mul_of_nonneg_left hE₀₁_tn (diamondNorm_nonneg Φ)
      linarith
  exact ⟨Φ, hnot_hp, hsSup_le, hdnorm⟩

end NonHPSeparationWitness
end PaperLib.QuantumChannel
