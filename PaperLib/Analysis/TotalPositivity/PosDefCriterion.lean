module

public import PaperLib.LinearAlgebra.Matrix.PrincipalMinorPower
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Positive-Definiteness Criteria, Hadamard Powers, and Strict Infinite Divisibility

Entrywise Hadamard powers (`Matrix.hadamardPow`), entrywise logarithms (`Matrix.entrywiseLog`),
logarithmic cores (`Matrix.logCore`), Sylvester's leading-minor criterion, the all-principal-minors
PSD criterion, adjugate PSD closure (re-exporting `Matrix.PosSemidef.trace_mul_nonneg` from
`CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace`), Schur's strict Hadamard
product theorem, the FitzGerald–Horn theorem (PSD and strict PD forms), conditionally PSD matrices,
and the strict infinite divisibility TFAE, with `Fin 2` witnesses.

## Main declarations

* `Matrix.hadamardPow`, `Matrix.hadamardPow_def`, `Matrix.hadamardPow_apply`,
  `Matrix.hadamardPow_one`, `Matrix.hadamardPow_transpose`, `Matrix.hadamardPow_submatrix`,
  `Matrix.hadamardPow_hadamardPow`, `Matrix.hadamardPow_diagonal_mul_mul_diagonal`,
  `Matrix.hadamardPow_isHermitian`
* `Matrix.entrywiseLog`, `Matrix.entrywiseLog_def`, `Matrix.entrywiseLog_apply`,
  `Matrix.entrywiseLog_transpose`, `Matrix.entrywiseLog_isHermitian`
* `Matrix.logCore`, `Matrix.logCore_def`, `Matrix.logCore_apply`, `Matrix.logCore_eq_add_sub_sub`,
  `Matrix.logCore_transpose`, `Matrix.logCore_isHermitian`,
  `Matrix.logCore_diagonal_mul_mul_diagonal`
* `Matrix.IsHermitian.posDef_iff_leadingPrincipalMinor_pos`,
  `Matrix.det_add_diagonal_eq_sum_principalMinor`,
  `Matrix.IsHermitian.posSemidef_iff_principalMinor_nonneg`
* `Matrix.PosSemidef.adjugate`
* `Matrix.PosSemidef.hadamard_posDef_of_diag_pos`, `Matrix.PosSemidef.hadamardPow`,
  `Matrix.PosDef.hadamardPow`
* `Matrix.IsCondPosSemidef`, `Matrix.isCondPosSemidef_def`,
  `Matrix.PosSemidef.isCondPosSemidef`,
  `Matrix.isCondPosSemidef_entrywiseLog_iff_posSemidef_logCore`,
  `Matrix.isCondPosSemidef_entrywiseLog_tfae`
* `Matrix.exists_isCondPosSemidef_and_not_posSemidef_finTwo`,
  `Matrix.exists_not_isCondPosSemidef_finTwo`,
  `Matrix.exists_posDef_entrywiseLog_isCondPosSemidef_finTwo`,
  `Matrix.exists_isHermitian_not_posSemidef_finTwo`
-/

@[expose] public section

open scoped Matrix BigOperators Topology

namespace Matrix

/-! ### 1. Entrywise Hadamard powers, entrywise logarithm, and logarithmic core -/

section EntrywiseOps

variable {ι κ : Type*}

/-- Entrywise real Hadamard power `A^{\circ t}` with `(i, j)`-entry `(A i j) ^ t`. -/
noncomputable def hadamardPow (A : Matrix ι κ ℝ) (t : ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ (A i j) ^ t

theorem hadamardPow_def (A : Matrix ι κ ℝ) (t : ℝ) :
    A.hadamardPow t = Matrix.of fun i j ↦ (A i j) ^ t := rfl

@[simp, grind =]
theorem hadamardPow_apply (A : Matrix ι κ ℝ) (t : ℝ) (i : ι) (j : κ) :
    A.hadamardPow t i j = (A i j) ^ t := rfl

@[simp]
theorem hadamardPow_one (A : Matrix ι κ ℝ) : A.hadamardPow 1 = A := by
  ext i j; simp [hadamardPow_apply, Real.rpow_one]

@[simp]
theorem hadamardPow_transpose (A : Matrix ι κ ℝ) (t : ℝ) :
    Aᵀ.hadamardPow t = (A.hadamardPow t)ᵀ := rfl

theorem hadamardPow_submatrix {ι' κ' : Type*} (A : Matrix ι κ ℝ) (f : ι' → ι) (g : κ' → κ)
    (t : ℝ) : (A.submatrix f g).hadamardPow t = (A.hadamardPow t).submatrix f g := rfl

/-- Composition law for entrywise Hadamard powers of an entrywise nonnegative real matrix. -/
theorem hadamardPow_hadamardPow {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) (s t : ℝ) :
    (A.hadamardPow s).hadamardPow t = A.hadamardPow (s * t) := by
  ext i j; simp only [hadamardPow_apply, Real.rpow_mul (hA i j)]

/-- Compatibility of entrywise Hadamard powers with positive two-sided diagonal scaling. -/
theorem hadamardPow_diagonal_mul_mul_diagonal [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {A : Matrix ι κ ℝ} {d₁ : ι → ℝ} {d₂ : κ → ℝ}
    (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) (hA : ∀ i j, 0 ≤ A i j) (t : ℝ) :
    (diagonal d₁ * A * diagonal d₂).hadamardPow t =
      diagonal (fun i ↦ d₁ i ^ t) * A.hadamardPow t * diagonal (fun j ↦ d₂ j ^ t) := by
  ext i j; simp only [hadamardPow_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [Real.mul_rpow (mul_nonneg (hd₁ i).le (hA i j)) (hd₂ j).le,
    Real.mul_rpow (hd₁ i).le (hA i j)]

/-- The entrywise Hadamard power of a real symmetric (Hermitian) matrix is Hermitian. -/
theorem hadamardPow_isHermitian {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (t : ℝ) :
    (A.hadamardPow t).IsHermitian := by
  ext i j; simp only [conjTranspose_apply, star_trivial, hadamardPow_apply]
  rw [show A j i = A i j by simpa using congrFun (congrFun hA i) j]

/-- Entrywise real logarithm of a real matrix with `(i, j)`-entry `Real.log (A i j)`. -/
noncomputable def entrywiseLog (A : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ Real.log (A i j)

theorem entrywiseLog_def (A : Matrix ι κ ℝ) :
    A.entrywiseLog = Matrix.of fun i j ↦ Real.log (A i j) := rfl

@[simp, grind =]
theorem entrywiseLog_apply (A : Matrix ι κ ℝ) (i : ι) (j : κ) :
    A.entrywiseLog i j = Real.log (A i j) := rfl

@[simp]
theorem entrywiseLog_transpose (A : Matrix ι κ ℝ) : Aᵀ.entrywiseLog = A.entrywiseLogᵀ := rfl

/-- The entrywise logarithm of a real symmetric (Hermitian) matrix is Hermitian. -/
theorem entrywiseLog_isHermitian {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    A.entrywiseLog.IsHermitian := by
  ext i j; simp only [conjTranspose_apply, star_trivial, entrywiseLog_apply]
  rw [show A j i = A i j by simpa using congrFun (congrFun hA i) j]

/-- Logarithmic core of `B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ`, with `(i, j)`-entry
`Real.log (B 0 0 * B i.succ j.succ / (B i.succ 0 * B 0 j.succ))`. -/
noncomputable def logCore {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.log (B 0 0 * B i.succ j.succ / (B i.succ 0 * B 0 j.succ))

theorem logCore_def {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    B.logCore =
      Matrix.of fun i j ↦ Real.log (B 0 0 * B i.succ j.succ / (B i.succ 0 * B 0 j.succ)) := rfl

@[simp, grind =]
theorem logCore_apply {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i j : Fin n) :
    B.logCore i j = Real.log (B 0 0 * B i.succ j.succ / (B i.succ 0 * B 0 j.succ)) := rfl

/-- Additive expansion of the logarithmic core for an entrywise positive matrix. -/
theorem logCore_eq_add_sub_sub {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hB : ∀ i j, 0 < B i j) (i j : Fin n) :
    B.logCore i j = Real.log (B 0 0) + Real.log (B i.succ j.succ) -
      Real.log (B i.succ 0) - Real.log (B 0 j.succ) := by
  rw [logCore_apply, Real.log_div (mul_pos (hB 0 0) (hB i.succ j.succ)).ne'
      (mul_pos (hB i.succ 0) (hB 0 j.succ)).ne',
    Real.log_mul (hB 0 0).ne' (hB i.succ j.succ).ne',
    Real.log_mul (hB i.succ 0).ne' (hB 0 j.succ).ne']; ring

@[simp]
theorem logCore_transpose {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Bᵀ.logCore = B.logCoreᵀ := by
  ext i j; simp only [logCore_apply, transpose_apply]; ring_nf

/-- The logarithmic core of a real symmetric (Hermitian) matrix is Hermitian. -/
theorem logCore_isHermitian {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hB : B.IsHermitian) : B.logCore.IsHermitian := by
  ext i j; simp only [conjTranspose_apply, star_trivial, logCore_apply]
  have h1 : B j.succ i.succ = B i.succ j.succ := by
    simpa using congrFun (congrFun hB i.succ) j.succ
  have h2 : B j.succ 0 = B 0 j.succ := by simpa using congrFun (congrFun hB 0) j.succ
  have h3 : B 0 i.succ = B i.succ 0 := by simpa using congrFun (congrFun hB i.succ) 0
  rw [h1, h2, h3, mul_comm (B 0 j.succ)]

/-- Invariance of the logarithmic core under two-sided positive diagonal scaling. -/
theorem logCore_diagonal_mul_mul_diagonal {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    {d₁ d₂ : Fin (n + 1) → ℝ} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    (diagonal d₁ * B * diagonal d₂).logCore = B.logCore := by
  ext i j; simp only [logCore_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]; congr 1
  have := (hd₁ 0).ne'; have := (hd₁ i.succ).ne'
  have := (hd₂ 0).ne'; have := (hd₂ j.succ).ne'; field_simp

end EntrywiseOps

/-! ### 2. Sylvester's criterion for positive definite matrices -/

section Sylvester

/-- **Sylvester's criterion**: a real symmetric `n × n` matrix is positive definite if and only if
all of its leading principal minors are strictly positive. -/
theorem IsHermitian.posDef_iff_leadingPrincipalMinor_pos {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    A.PosDef ↔ ∀ (p : ℕ) (hp : p ≤ n), 0 < A.leadingPrincipalMinor hp := by
  refine ⟨fun h _ hp ↦ h.leadingPrincipalMinor_pos hp, fun hmin ↦ ?_⟩
  induction n with
  | zero =>
    refine posDef_iff_dotProduct_mulVec.mpr
      ⟨hA, fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩
  | succ k ih =>
    let A₁₁ := A.leadingPrincipalSubmatrix (Nat.le_succ k)
    have hA₁₁_herm : A₁₁.IsHermitian := by
      ext i j; simpa [A₁₁, leadingPrincipalSubmatrix_apply] using
        congrFun (congrFun hA (Fin.castLE (Nat.le_succ k) i)) (Fin.castLE (Nat.le_succ k) j)
    have hA₁₁ : A₁₁.PosDef := ih hA₁₁_herm fun p hp ↦ by
      have heq : A₁₁.leadingPrincipalMinor hp =
          A.leadingPrincipalMinor (hp.trans (Nat.le_succ k)) := by
        simp only [leadingPrincipalMinor_def, leadingPrincipalSubmatrix_def, A₁₁,
          submatrix_submatrix]; congr 2
      exact heq ▸ hmin p (hp.trans (Nat.le_succ k))
    let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
    let B := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
    let D := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
    have hM_eq : A.submatrix e e = Matrix.fromBlocks A₁₁ B Bᴴ D := by
      ext (i | i) (j | j)
      · rfl
      · rfl
      · simpa [B] using congrFun (congrFun hA (e (Sum.inl j))) (e (Sum.inr i))
      · rfl
    let : Invertible A₁₁ := hA₁₁.isUnit.invertible
    have hdetA_pos : 0 < A.det := by simpa [leadingPrincipalMinor_self] using hmin (k + 1) le_rfl
    have hdetM : (A.submatrix e e).det = A₁₁.det * (D - Bᴴ * A₁₁⁻¹ * B).det := by
      rw [hM_eq, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
    rw [det_submatrix_equiv_self] at hdetM
    have hS_pos : 0 < (D - Bᴴ * A₁₁⁻¹ * B).det :=
      pos_of_mul_pos_right (hdetM ▸ hdetA_pos) hA₁₁.det_pos.le
    have hS_psd : (D - Bᴴ * A₁₁⁻¹ * B).PosSemidef := posSemidef_iff_dotProduct_mulVec.mpr
      ⟨by ext i j; fin_cases i; fin_cases j; simp, fun x ↦ by
        rw [show star x ⬝ᵥ (D - Bᴴ * A₁₁⁻¹ * B) *ᵥ x = (D - Bᴴ * A₁₁⁻¹ * B).det * (x 0) ^ 2 by
          rw [det_fin_one]; simp [dotProduct, mulVec, sq]; ring]
        exact mul_nonneg hS_pos.le (sq_nonneg _)⟩
    have hM_psd : (A.submatrix e e).PosSemidef := by
      rw [hM_eq, PosDef.fromBlocks₁₁ B D hA₁₁]; exact hS_psd
    have hA_psd : A.PosSemidef := by
      simpa [submatrix_submatrix] using hM_psd.submatrix (e.symm : Fin (k + 1) → Fin k ⊕ Fin 1)
    exact hA_psd.posDef_iff_det_ne_zero.mpr hdetA_pos.ne'

end Sylvester

/-! ### 3. Principal-minor criterion for positive semidefinite matrices -/

section PrincipalMinorPSD

/-- **Diagonal perturbation determinant expansion**: over any commutative ring `R`,
`det (A + diagonal d) = ∑ s : Finset ι, (∏ i ∈ sᶜ, d i) * A.principalMinor s`. -/
theorem det_add_diagonal_eq_sum_principalMinor {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (A : Matrix ι ι R) (d : ι → R) :
    (A + diagonal d).det = ∑ s : Finset ι, (∏ i ∈ sᶜ, d i) * A.principalMinor s := by
  rw [Matrix.det_apply']
  have hprod (σ : Equiv.Perm ι) : (∏ i : ι, (A + diagonal d) (σ i) i) =
      ∑ s : Finset ι, (∏ i ∈ s, A (σ i) i) * ∏ i ∈ sᶜ, diagonal d (σ i) i := by
    change (∏ i ∈ Finset.univ, (A (σ i) i + diagonal d (σ i) i)) = _
    rw [Finset.prod_add, Finset.powerset_univ]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [Finset.sdiff_eq_inter_compl, Finset.univ_inter]
  simp_rw [hprod, Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hfilter : (∑ σ : Equiv.Perm ι,
        (Equiv.Perm.sign σ : R) * ((∏ i ∈ s, A (σ i) i) * ∏ i ∈ sᶜ, diagonal d (σ i) i)) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι ↦ ∀ i ∈ sᶜ, σ i = i),
        (Equiv.Perm.sign σ : R) * ((∏ i ∈ s, A (σ i) i) * ∏ i ∈ sᶜ, d i) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    split_ifs with hfix
    · congr 2; exact Finset.prod_congr rfl fun i hi ↦ by rw [hfix i hi, diagonal_apply_eq]
    · push Not at hfix; obtain ⟨i, hi, hne⟩ := hfix
      have h0 : (∏ j ∈ sᶜ, diagonal d (σ j) j) = 0 :=
        Finset.prod_eq_zero hi (diagonal_apply_ne d hne)
      rw [h0, mul_zero, mul_zero]
  rw [hfilter, principalMinor_def, Matrix.det_apply', Finset.mul_sum]; symm
  refine Finset.sum_bij (fun (τ : Equiv.Perm s) _ ↦ Equiv.Perm.ofSubtype τ)
    (fun τ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦
      Equiv.Perm.ofSubtype_apply_of_not_mem τ (Finset.mem_compl.mp hi)⟩)
    (fun _ _ _ _ h ↦ Equiv.Perm.ofSubtype_injective h) (fun σ hσ ↦ ?_) (fun τ _ ↦ ?_)
  · have hfix := (Finset.mem_filter.mp hσ).2
    have hmem (i : ι) : σ i ∈ s ↔ i ∈ s :=
      ⟨fun hσi ↦ by by_contra h; exact h (hfix i (Finset.mem_compl.mpr h) ▸ hσi),
       fun hi ↦ by by_contra h; exact h ((σ.injective (hfix (σ i) (Finset.mem_compl.mpr h))).symm
         ▸ hi)⟩
    refine ⟨σ.subtypePerm hmem, Finset.mem_univ _, ?_⟩
    ext i; by_cases hi : i ∈ s
    · simp [Equiv.Perm.ofSubtype_apply_of_mem, hi]
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hi, hfix i (Finset.mem_compl.mpr hi)]
  · rw [Equiv.Perm.sign_ofSubtype, show (∏ i ∈ s, A (Equiv.Perm.ofSubtype τ i) i) =
      ∏ i : s, (A.submatrix (Subtype.val : s → ι) Subtype.val) (τ i) i by
      rw [← Finset.prod_coe_sort s]; exact Finset.prod_congr rfl fun i _ ↦ by
        simp [Equiv.Perm.ofSubtype_apply_of_mem, submatrix_apply]]; ring

/-- **Principal-minor criterion**: a real symmetric `n × n` matrix is positive semidefinite if and
only if every principal minor is nonnegative. -/
theorem IsHermitian.posSemidef_iff_principalMinor_nonneg {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    A.PosSemidef ↔ ∀ s : Finset (Fin n), 0 ≤ A.principalMinor s := by
  refine ⟨fun h s ↦ by rw [principalMinor_def]; exact (h.submatrix Subtype.val).det_nonneg,
    fun hmin ↦ ?_⟩
  have hpert (ε : ℝ) (hε : 0 < ε) : (A + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
    rw [(hA.add (PosDef.one.smul hε).isHermitian).posDef_iff_leadingPrincipalMinor_pos]; intro p hp
    let e : Fin p ↪ Fin n := ⟨Fin.castLE hp, Fin.castLE_injective hp⟩
    have hsub : (A + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).leadingPrincipalSubmatrix hp =
        A.leadingPrincipalSubmatrix hp + diagonal (fun _ : Fin p ↦ ε) := by
      ext i j; simp only [leadingPrincipalSubmatrix_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, (Fin.castLE_injective hp).eq_iff]
      split_ifs <;> ring
    rw [leadingPrincipalMinor_def, hsub, det_add_diagonal_eq_sum_principalMinor]
    have h0 : 0 < (∏ _ ∈ (∅ : Finset (Fin p))ᶜ, ε) *
        (A.leadingPrincipalSubmatrix hp).principalMinor ∅ := by
      rw [principalMinor_empty, mul_one, Finset.compl_empty]; exact Finset.prod_pos fun _ _ ↦ hε
    refine lt_of_lt_of_le h0 (Finset.single_le_sum (fun s _ ↦
      mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hε.le) (by
        rw [leadingPrincipalSubmatrix_def]; change 0 ≤ (A.submatrix e e).principalMinor s
        rw [principalMinor_submatrix A e s]; exact hmin (s.map e))) (Finset.mem_univ ∅))
  rw [posSemidef_iff_dotProduct_mulVec]; refine ⟨hA, fun x ↦ ?_⟩
  let f (ε : ℝ) := star x ⬝ᵥ (A + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x
  have hcont : Continuous f := by
    simp only [f, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact continuous_const.add (continuous_id.mul continuous_const)
  have htend : Filter.Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa [f] using ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦
    (hpert ε hε).posSemidef.dotProduct_mulVec_nonneg x)

end PrincipalMinorPSD

/-! ### 4. Adjugate of a PSD matrix and trace inner product nonnegativity -/

section AdjugateAndTrace

/-- The adjugate of a real positive-semidefinite matrix is positive semidefinite. -/
theorem PosSemidef.adjugate {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) : A.adjugate.PosSemidef := by
  have hadj_herm : A.adjugate.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, adjugate_transpose,
      ← conjTranspose_eq_transpose_of_trivial, hA.isHermitian.eq]
  rw [posSemidef_iff_dotProduct_mulVec]; refine ⟨hadj_herm, fun x ↦ ?_⟩
  let f (ε : ℝ) := star x ⬝ᵥ (A + ε • (1 : Matrix ι ι ℝ)).adjugate *ᵥ x
  have hcont_entry (i j : ι) :
      Continuous fun ε : ℝ ↦ (A + ε • (1 : Matrix ι ι ℝ)).adjugate i j := by
    have hmat : Continuous fun ε : ℝ ↦ (A + ε • (1 : Matrix ι ι ℝ)).updateRow j (Pi.single i 1) :=
      continuous_pi fun r ↦ continuous_pi fun c ↦ by
        by_cases hr : r = j
        · subst hr; simp only [updateRow_self]; exact continuous_const
        · simp only [updateRow_ne hr, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          exact continuous_const.add (continuous_id.mul continuous_const)
    simpa only [adjugate_apply] using hmat.matrix_det
  have hcont : Continuous f := continuous_finsetSum _ fun i _ ↦ continuous_const.mul
    (continuous_finsetSum _ fun j _ ↦ (hcont_entry i j).mul continuous_const)
  have htend : Filter.Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa [f] using ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ by
    have hAε : (A + ε • (1 : Matrix ι ι ℝ)).PosDef := (PosDef.one.smul hε).posSemidef_add hA
    have hadj_eq : (A + ε • (1 : Matrix ι ι ℝ)).adjugate =
        (A + ε • (1 : Matrix ι ι ℝ)).det • (A + ε • (1 : Matrix ι ι ℝ))⁻¹ := by
      rw [inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hAε.det_pos.ne', one_smul]
    exact (hadj_eq ▸ hAε.inv.smul hAε.det_pos).posSemidef.dotProduct_mulVec_nonneg x)

end AdjugateAndTrace

/-! ### 5. Schur strict Hadamard product and FitzGerald–Horn theorem -/

section FitzGeraldHorn

/-- **Schur's strict Hadamard product theorem**: the Hadamard product of a real
positive-semidefinite matrix with strictly positive diagonal entries and a real positive-definite
matrix is positive definite. -/
theorem PosSemidef.hadamard_posDef_of_diag_pos {ι : Type*} [Finite ι] {P Q : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (hdiag : ∀ i, 0 < P i i) (hQ : Q.PosDef) : (P ⊙ Q).PosDef := by
  classical
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with _ | _
  · refine posDef_iff_dotProduct_mulVec.mpr
      ⟨hP.isHermitian.hadamard hQ.isHermitian, fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩
  · let ε := Finset.univ.inf' Finset.univ_nonempty hQ.isHermitian.eigenvalues
    have hε : 0 < ε := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hQ.eigenvalues_pos i
    have hQsub : (Q - ε • (1 : Matrix ι ι ℝ)).PosSemidef := by
      let U := hQ.isHermitian.eigenvectorUnitary
      have hU_mul : (U : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ)ᴴ = 1 := by
        rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self U
      have hQ_spec : Q = (U : Matrix ι ι ℝ) * diagonal hQ.isHermitian.eigenvalues *
          (U : Matrix ι ι ℝ)ᴴ := by
        rw [← Matrix.star_eq_conjTranspose]
        simpa [U, Unitary.conjStarAlgAut_apply] using hQ.isHermitian.spectral_theorem
      rw [show Q - ε • (1 : Matrix ι ι ℝ) = (U : Matrix ι ι ℝ) *
          diagonal (fun i ↦ hQ.isHermitian.eigenvalues i - ε) * (U : Matrix ι ι ℝ)ᴴ by
        rw [show diagonal (fun i ↦ hQ.isHermitian.eigenvalues i - ε) =
            diagonal hQ.isHermitian.eigenvalues - ε • (1 : Matrix ι ι ℝ) by
            ext i j; by_cases hij : i = j <;> simp [hij],
          Matrix.mul_sub, Matrix.sub_mul, ← hQ_spec, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hU_mul]]
      exact (PosSemidef.diagonal fun i ↦
        sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i))).mul_mul_conjTranspose_same _
    rw [show P ⊙ Q = P ⊙ (Q - ε • (1 : Matrix ι ι ℝ)) + diagonal (fun i ↦ ε * P i i) by
      ext i j; by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]]
    exact (PosDef.diagonal fun i ↦ mul_pos hε (hdiag i)).posSemidef_add (hP.hadamard hQsub)

private lemma hadamardPow_rescale {ι κ : Type*} {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {c : ℝ} (hc : 0 < c) (t : ℝ) : A.hadamardPow t = c ^ t • (c⁻¹ • A).hadamardPow t := by
  ext i j; simp only [hadamardPow_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Real.mul_rpow (inv_nonneg.mpr hc.le) (hA i j), Real.inv_rpow hc.le, ← mul_assoc,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hc t).ne', one_mul]

private lemma rpow_sub_rpow_eq_integral {a b t : ℝ} (ht : 1 < t) :
    a ^ t - b ^ t = t * ∫ s in (0 : ℝ)..1, (s * a + (1 - s) * b) ^ (t - 1) * (a - b) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s ↦ (s * a + (1 - s) * b) ^ t)
      (t * (s * a + (1 - s) * b) ^ (t - 1) * (a - b)) s := fun s _ ↦ by
    have ha' := (hasDerivAt_id s).mul_const a
    have hb' := (HasDerivAt.sub (hasDerivAt_const s (1 : ℝ)) (hasDerivAt_id s)).mul_const b
    have h1 : HasDerivAt (fun s : ℝ ↦ s * a + (1 - s) * b) (a - b) s :=
      (HasDerivAt.add ha' hb').congr_deriv (by ring)
    exact (h1.rpow_const (Or.inr ht.le)).congr_deriv (by ring)
  have hlin : Continuous fun s : ℝ ↦ s * a + (1 - s) * b :=
    (continuous_id.mul continuous_const).add
      ((continuous_const.sub continuous_id).mul continuous_const)
  have hcont : Continuous fun s : ℝ ↦ t * (s * a + (1 - s) * b) ^ (t - 1) * (a - b) :=
    (continuous_const.mul (hlin.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr ht.le))).mul
      continuous_const
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  rw [show ((1 : ℝ) * a + (1 - 1) * b) ^ t - ((0 : ℝ) * a + (1 - 0) * b) ^ t =
    a ^ t - b ^ t by simp] at hint
  rw [← hint]; simp only [mul_assoc, intervalIntegral.integral_const_mul]

private lemma fromBlocks_sub_rankOne {k : ℕ} {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hB : B.IsHermitian) (hlast : B (Fin.last k) (Fin.last k) = 1) :
    let u : Fin k → ℝ := fun i ↦ B i.castSucc (Fin.last k)
    B.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (B.submatrix Fin.castSucc Fin.castSucc)
        (replicateCol (Fin 1) u) (replicateCol (Fin 1) u)ᴴ 1 := by
  intro u; ext (i | i) (j | j)
  · rfl
  · fin_cases j; rfl
  · fin_cases i; change B (Fin.last k) j.castSucc = u j
    simpa [u] using congrFun (congrFun hB j.castSucc) (Fin.last k)
  · fin_cases i; fin_cases j; exact hlast

private lemma posSemidef_sub_rankOne {k : ℕ} {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hB : B.PosSemidef) (hlast : B (Fin.last k) (Fin.last k) = 1) :
    let u : Fin k → ℝ := fun i ↦ B i.castSucc (Fin.last k)
    (B.submatrix Fin.castSucc Fin.castSucc - vecMulVec u u).PosSemidef := by
  intro u; let : Invertible (1 : Matrix (Fin 1) (Fin 1) ℝ) := invertibleOne
  have hsub := hB.submatrix (finSumFinEquiv (m := k) (n := 1))
  rw [fromBlocks_sub_rankOne hB.isHermitian hlast, PosDef.fromBlocks₂₂ _ _ PosDef.one, inv_one,
    Matrix.mul_one, conjTranspose_replicateCol, star_trivial] at hsub
  rwa [vecMulVec_eq (Fin 1)]

private lemma posDef_sub_rankOne {k : ℕ} {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hB : B.PosDef) (hlast : B (Fin.last k) (Fin.last k) = 1) :
    let u : Fin k → ℝ := fun i ↦ B i.castSucc (Fin.last k)
    (B.submatrix Fin.castSucc Fin.castSucc - vecMulVec u u).PosDef := by
  intro u; let : Invertible (1 : Matrix (Fin 1) (Fin 1) ℝ) := invertibleOne
  have hdet : (B.submatrix (finSumFinEquiv (m := k) (n := 1)) finSumFinEquiv).det =
      (B.submatrix Fin.castSucc Fin.castSucc - vecMulVec u u).det := by
    rw [fromBlocks_sub_rankOne hB.isHermitian hlast, det_fromBlocks₂₂, invOf_one, Matrix.mul_one,
      det_one, one_mul, conjTranspose_replicateCol, star_trivial, vecMulVec_eq (Fin 1)]; rfl
  rw [det_submatrix_equiv_self] at hdet
  exact (posSemidef_sub_rankOne hB.posSemidef hlast).posDef_iff_det_ne_zero.mpr
    (hdet ▸ hB.det_pos.ne')

private lemma quadForm_hadamardPow_split {k : ℕ} {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hB : B.IsHermitian) (hnonneg : ∀ i j, 0 ≤ B i j) (hlast : B (Fin.last k) (Fin.last k) = 1)
    {t : ℝ} (ht : 1 < t) (x : Fin (k + 1) → ℝ) :
    let u := fun i ↦ B i (Fin.last k)
    let B₁₁ := B.submatrix Fin.castSucc Fin.castSucc
    let R₁₁ := vecMulVec (fun i : Fin k ↦ u i.castSucc) (fun i : Fin k ↦ u i.castSucc)
    let x₁ : Fin k → ℝ := fun i ↦ x i.castSucc
    star x ⬝ᵥ (B.hadamardPow t) *ᵥ x = (∑ i : Fin (k + 1), x i * u i ^ t) ^ 2 +
      t * ∫ s in (0 : ℝ)..1,
        star x₁ ⬝ᵥ (((s • B₁₁ + (1 - s) • R₁₁).hadamardPow (t - 1)) ⊙ (B₁₁ - R₁₁)) *ᵥ x₁ := by
  intro u B₁₁ R₁₁ x₁
  have hsymm (i) : B (Fin.last k) i = u i := by
    simpa [u] using congrFun (congrFun hB i) (Fin.last k)
  have hrank : (∑ i : Fin (k + 1), x i * u i ^ t) ^ 2 =
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x i * ((u i * u j) ^ t * x j) := by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.mul_rpow (hnonneg i _) (hnonneg j _)]; ring
  have hdiff : star x ⬝ᵥ (B.hadamardPow t) *ᵥ x - (∑ i : Fin (k + 1), x i * u i ^ t) ^ 2 =
      ∑ i : Fin k, ∑ j : Fin k, x₁ i * ((B₁₁ i j ^ t - R₁₁ i j ^ t) * x₁ j) := by
    rw [hrank]; simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, hadamardPow_apply]
    simp_rw [Finset.mul_sum]; rw [← Finset.sum_sub_distrib]; simp_rw [← Finset.sum_sub_distrib]
    rw [Fin.sum_univ_castSucc]
    have hrow : (∑ j : Fin (k + 1), (x (Fin.last k) * (B (Fin.last k) j ^ t * x j) -
        x (Fin.last k) * ((u (Fin.last k) * u j) ^ t * x j))) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [hsymm j, show u (Fin.last k) = 1 from hlast, one_mul, sub_self]
    rw [hrow, add_zero]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_castSucc, show x i.castSucc * (B i.castSucc (Fin.last k) ^ t * x (Fin.last k))
      - x i.castSucc * ((u i.castSucc * u (Fin.last k)) ^ t * x (Fin.last k)) = 0 by
      rw [show u (Fin.last k) = 1 from hlast, mul_one]; dsimp only [u]; ring, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [B₁₁, R₁₁, x₁, submatrix_apply, vecMulVec_apply]; ring
  have hcont_ij (i j : Fin k) : Continuous fun s : ℝ ↦
      x₁ i * ((s * B₁₁ i j + (1 - s) * R₁₁ i j) ^ (t - 1) * (B₁₁ i j - R₁₁ i j) * x₁ j) := by
    have hlin : Continuous fun s : ℝ ↦ s * B₁₁ i j + (1 - s) * R₁₁ i j :=
      (continuous_id.mul continuous_const).add
        ((continuous_const.sub continuous_id).mul continuous_const)
    exact continuous_const.mul
      (((hlin.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr ht.le)).mul continuous_const).mul
        continuous_const)
  have hstep (i j : Fin k) : x₁ i * ((B₁₁ i j ^ t - R₁₁ i j ^ t) * x₁ j) =
      t * ∫ s in (0 : ℝ)..1,
        x₁ i * ((s * B₁₁ i j + (1 - s) * R₁₁ i j) ^ (t - 1) * (B₁₁ i j - R₁₁ i j) * x₁ j) := by
    rw [rpow_sub_rpow_eq_integral (a := B₁₁ i j) (b := R₁₁ i j) ht]
    have hpull : (∫ s in (0 : ℝ)..1, x₁ i * ((s * B₁₁ i j + (1 - s) * R₁₁ i j) ^ (t - 1) *
        (B₁₁ i j - R₁₁ i j) * x₁ j)) = x₁ i * x₁ j * ∫ s in (0 : ℝ)..1,
        (s * B₁₁ i j + (1 - s) * R₁₁ i j) ^ (t - 1) * (B₁₁ i j - R₁₁ i j) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hpull]; ring
  have hint_eq : (∑ i : Fin k, ∑ j : Fin k, x₁ i * ((B₁₁ i j ^ t - R₁₁ i j ^ t) * x₁ j)) =
      t * ∫ s in (0 : ℝ)..1,
        star x₁ ⬝ᵥ (((s • B₁₁ + (1 - s) • R₁₁).hadamardPow (t - 1)) ⊙ (B₁₁ - R₁₁)) *ᵥ x₁ := by
    simp_rw [hstep, ← Finset.mul_sum]; congr 1
    simp_rw [← intervalIntegral.integral_finsetSum fun j _ ↦
      (hcont_ij _ j).intervalIntegrable 0 1]
    rw [← intervalIntegral.integral_finsetSum fun i _ ↦
      (continuous_finsetSum _ fun j _ ↦ hcont_ij i j).intervalIntegrable 0 1]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, hadamard_apply, hadamardPow_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  linarith

private lemma hadamardPow_finTwo_det_eq {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsHermitian)
    (hnn : ∀ i j, 0 ≤ A i j) (t : ℝ) :
    (A.hadamardPow t).det = (A 0 0 * A 1 1) ^ t - (A 0 1 ^ 2) ^ t := by
  have hsymm : A 1 0 = A 0 1 := by simpa using congrFun (congrFun hA 0) 1
  rw [det_fin_two]; simp only [hadamardPow_apply, hsymm]
  rw [Real.mul_rpow (hnn 0 0) (hnn 1 1), sq, Real.mul_rpow (hnn 0 1) (hnn 0 1)]

/-- **FitzGerald–Horn theorem (positive-semidefinite form, 1977)**: if `A` is an `n × n` real
positive-semidefinite matrix with nonnegative entries and `t ≥ max(0, n - 2)`, then the entrywise
Hadamard power `A.hadamardPow t` is positive semidefinite. -/
theorem PosSemidef.hadamardPow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hnonneg : ∀ i j, 0 ≤ A i j) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : (n : ℝ) - 2 ≤ t) : (A.hadamardPow t).PosSemidef := by
  induction n generalizing t with
  | zero =>
    refine posSemidef_iff_dotProduct_mulVec.mpr
      ⟨hadamardPow_isHermitian hA.isHermitian t, fun x ↦ by simp [Subsingleton.elim x 0]⟩
  | succ k ih =>
    match k with
    | 0 =>
      refine posSemidef_iff_dotProduct_mulVec.mpr
        ⟨hadamardPow_isHermitian hA.isHermitian t, fun x ↦ ?_⟩
      rw [show star x ⬝ᵥ (A.hadamardPow t) *ᵥ x = A 0 0 ^ t * (x 0) ^ 2 by
        simp [dotProduct, mulVec, hadamardPow_apply]; ring]
      exact mul_nonneg (Real.rpow_nonneg (hnonneg 0 0) t) (sq_nonneg _)
    | 1 =>
      rw [(hadamardPow_isHermitian hA.isHermitian t).posSemidef_iff_principalMinor_nonneg]; intro s
      by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
      · rw [show s = Finset.univ by ext i; fin_cases i <;> simp [h0, h1]]
        let eqv : ↥(Finset.univ : Finset (Fin 2)) ≃ Fin 2 :=
          ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [principalMinor_def]; change 0 ≤ ((A.hadamardPow t).submatrix eqv eqv).det
        rw [det_submatrix_equiv_self eqv, hadamardPow_finTwo_det_eq hA.isHermitian hnonneg t]
        have hsymm : A 1 0 = A 0 1 := by simpa using congrFun (congrFun hA.isHermitian 0) 1
        have hdetA : 0 ≤ A 0 0 * A 1 1 - A 0 1 * A 0 1 := by
          simpa [det_fin_two, hsymm] using hA.det_nonneg
        linarith [Real.rpow_le_rpow (sq_nonneg (A 0 1)) (by nlinarith : A 0 1 ^ 2 ≤ A 0 0 * A 1 1)
          ht0]
      · rw [show s = {0} by ext i; fin_cases i <;> simp [h0, h1], principalMinor_def, det_unique]
        exact Real.rpow_nonneg (hnonneg 0 0) t
      · rw [show s = {1} by ext i; fin_cases i <;> simp [h0, h1], principalMinor_def, det_unique]
        exact Real.rpow_nonneg (hnonneg 1 1) t
      · rw [show s = ∅ by ext i; fin_cases i <;> simp [h0, h1]]; simp [principalMinor_empty]
    | r + 2 =>
      have ht1 : 1 ≤ t := by push_cast at ht; linarith
      rcases eq_or_lt_of_le ht1 with rfl | ht_gt
      · simpa [hadamardPow_one] using hA
      · rcases eq_or_lt_of_le (hnonneg (Fin.last (r + 2)) (Fin.last (r + 2))) with h0 | hc
        · have hnull : A *ᵥ Pi.single (Fin.last (r + 2)) 1 = 0 :=
            hA.dotProduct_mulVec_zero_iff.mp (by simpa [mulVec_single] using h0.symm)
          have hcol (i) : A i (Fin.last (r + 2)) = 0 := by
            simpa [mulVec_single] using congrFun hnull i
          have hrow (j) : A (Fin.last (r + 2)) j = 0 := by
            rw [show A (Fin.last (r + 2)) j = A j (Fin.last (r + 2)) by
              simpa using (congrFun (congrFun hA.isHermitian (Fin.last (r + 2))) j).symm, hcol]
          have hIH := ih (hA.submatrix Fin.castSucc) (fun _ _ ↦ hnonneg _ _) ht0
            (by push_cast at ht ⊢; linarith)
          refine posSemidef_iff_dotProduct_mulVec.mpr
            ⟨hadamardPow_isHermitian hA.isHermitian t, fun x ↦ ?_⟩
          rw [show star x ⬝ᵥ (A.hadamardPow t) *ᵥ x = star (fun i ↦ x i.castSucc) ⬝ᵥ
              ((A.submatrix Fin.castSucc Fin.castSucc).hadamardPow t) *ᵥ (fun i ↦ x i.castSucc) by
            simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, hadamardPow_apply,
              submatrix_apply]; rw [Fin.sum_univ_castSucc (n := r + 2)]
            have h0r : (∑ j : Fin (r + 3), A (Fin.last (r + 2)) j ^ t * x j) = 0 :=
              Finset.sum_eq_zero fun j _ ↦ by
                rw [hrow j, Real.zero_rpow (by linarith), zero_mul]
            rw [h0r, mul_zero, add_zero]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Fin.sum_univ_castSucc (n := r + 2), hcol i.castSucc, Real.zero_rpow (by linarith),
              zero_mul, add_zero]]
          exact hIH.dotProduct_mulVec_nonneg _
        · rw [hadamardPow_rescale hnonneg hc t]
          refine PosSemidef.smul ?_ (Real.rpow_nonneg hc.le t)
          let B := (A (Fin.last (r + 2)) (Fin.last (r + 2)))⁻¹ • A
          have hB : B.PosSemidef := hA.smul (inv_nonneg.mpr hc.le)
          have hB_nn (i j) : 0 ≤ B i j := mul_nonneg (inv_nonneg.mpr hc.le) (hnonneg i j)
          have hB_last : B (Fin.last (r + 2)) (Fin.last (r + 2)) = 1 := inv_mul_cancel₀ hc.ne'
          let u₁ : Fin (r + 2) → ℝ := fun i ↦ B i.castSucc (Fin.last (r + 2))
          have hC₁₁ := posSemidef_sub_rankOne hB hB_last
          refine posSemidef_iff_dotProduct_mulVec.mpr
            ⟨hadamardPow_isHermitian hB.isHermitian t, fun x ↦ ?_⟩
          rw [quadForm_hadamardPow_split hB.isHermitian hB_nn hB_last ht_gt x]
          refine add_nonneg (sq_nonneg _) (mul_nonneg ht0
            (intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ ?_))
          have hMs := ((hB.submatrix Fin.castSucc).smul hs.1).add
            ((posSemidef_vecMulVec_self_star u₁).smul (sub_nonneg.mpr hs.2))
          have hMs_nn (i j) : 0 ≤ (s • B.submatrix Fin.castSucc Fin.castSucc +
              (1 - s) • vecMulVec u₁ u₁) i j :=
            add_nonneg (mul_nonneg hs.1 (hB_nn _ _))
              (mul_nonneg (sub_nonneg.mpr hs.2) (mul_nonneg (hB_nn _ _) (hB_nn _ _)))
          exact ((ih hMs hMs_nn (sub_nonneg.mpr ht1)
            (by push_cast at ht ⊢; linarith)).hadamard hC₁₁).dotProduct_mulVec_nonneg _

/-- **FitzGerald–Horn theorem (strict positive-definite form, 1977)**: if `A` is an `n × n` real
positive-definite matrix with strictly positive entries and `t > 0` satisfies `t ≥ n - 2`, then
the entrywise Hadamard power `A.hadamardPow t` is positive definite. -/
theorem PosDef.hadamardPow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hpos : ∀ i j, 0 < A i j) {t : ℝ}
    (ht0 : 0 < t) (ht : (n : ℝ) - 2 ≤ t) : (A.hadamardPow t).PosDef := by
  match n with
  | 0 =>
    refine posDef_iff_dotProduct_mulVec.mpr
      ⟨hadamardPow_isHermitian hA.isHermitian t, fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩
  | 1 =>
    refine posDef_iff_dotProduct_mulVec.mpr
      ⟨hadamardPow_isHermitian hA.isHermitian t, fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i; exact h)
    rw [show star x ⬝ᵥ (A.hadamardPow t) *ᵥ x = A 0 0 ^ t * (x 0) ^ 2 by
      simp [dotProduct, mulVec, hadamardPow_apply]; ring]
    exact mul_pos (Real.rpow_pos_of_pos (hpos 0 0) t) (sq_pos_of_ne_zero hx0)
  | 2 =>
    rw [(hadamardPow_isHermitian hA.isHermitian t).posDef_iff_leadingPrincipalMinor_pos]
    intro p hp; interval_cases p
    · simp [leadingPrincipalMinor_zero]
    · rw [leadingPrincipalMinor_def, det_fin_one]; exact Real.rpow_pos_of_pos (hpos 0 0) t
    · rw [leadingPrincipalMinor_self, hadamardPow_finTwo_det_eq hA.isHermitian
        (fun i j ↦ (hpos i j).le) t]
      have hsymm : A 1 0 = A 0 1 := by simpa using congrFun (congrFun hA.isHermitian 0) 1
      have hdetA : 0 < A 0 0 * A 1 1 - A 0 1 * A 0 1 := by
        simpa [det_fin_two, hsymm] using hA.det_pos
      linarith [Real.rpow_lt_rpow (sq_nonneg (A 0 1)) (by nlinarith : A 0 1 ^ 2 < A 0 0 * A 1 1)
        ht0]
  | r + 3 =>
    have ht1 : 1 ≤ t := by push_cast at ht; linarith
    rcases eq_or_lt_of_le ht1 with rfl | ht_gt
    · simpa [hadamardPow_one] using hA
    · have hc : 0 < A (Fin.last (r + 2)) (Fin.last (r + 2)) := hpos _ _
      rw [hadamardPow_rescale (fun i j ↦ (hpos i j).le) hc t]
      refine PosDef.smul ?_ (Real.rpow_pos_of_pos hc t)
      let B := (A (Fin.last (r + 2)) (Fin.last (r + 2)))⁻¹ • A
      have hB : B.PosDef := hA.smul (inv_pos.mpr hc)
      have hB_pos (i j) : 0 < B i j := mul_pos (inv_pos.mpr hc) (hpos i j)
      have hB_last : B (Fin.last (r + 2)) (Fin.last (r + 2)) = 1 := inv_mul_cancel₀ hc.ne'
      let u₁ : Fin (r + 2) → ℝ := fun i ↦ B i.castSucc (Fin.last (r + 2))
      let B₁₁ := B.submatrix Fin.castSucc Fin.castSucc
      let R₁₁ := vecMulVec u₁ u₁
      have hC₁₁ : (B₁₁ - R₁₁).PosDef := posDef_sub_rankOne hB hB_last
      refine posDef_iff_dotProduct_mulVec.mpr
        ⟨hadamardPow_isHermitian hB.isHermitian t, fun x hx ↦ ?_⟩
      let x₁ : Fin (r + 2) → ℝ := fun i ↦ x i.castSucc
      have hsplit := quadForm_hadamardPow_split hB.isHermitian
        (fun i j ↦ (hB_pos i j).le) hB_last ht_gt x
      change star x ⬝ᵥ B.hadamardPow t *ᵥ x = (∑ i, x i * B i (Fin.last (r + 2)) ^ t) ^ 2 +
        t * ∫ s in (0 : ℝ)..1,
          star x₁ ⬝ᵥ (((s • B₁₁ + (1 - s) • R₁₁).hadamardPow (t - 1)) ⊙ (B₁₁ - R₁₁)) *ᵥ x₁
        at hsplit
      rw [hsplit]
      by_cases hx₁ : x₁ = 0
      · have hlast_ne : x (Fin.last (r + 2)) ≠ 0 := fun h0 ↦ hx (by
          ext i; exact Fin.lastCases h0 (congrFun hx₁) i)
        rw [Fin.sum_univ_castSucc (n := r + 2), Finset.sum_eq_zero fun i _ ↦ by
            rw [show x i.castSucc = 0 from congrFun hx₁ i, zero_mul],
          zero_add, hB_last, Real.one_rpow, mul_one, hx₁]
        simp only [mulVec_zero, dotProduct_zero, intervalIntegral.integral_zero, mul_zero, add_zero]
        exact sq_pos_of_ne_zero hlast_ne
      · have hpd (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
            (((s • B₁₁ + (1 - s) • R₁₁).hadamardPow (t - 1)) ⊙ (B₁₁ - R₁₁)).PosDef := by
          have hMs := ((hB.posSemidef.submatrix Fin.castSucc).smul hs.1).add
            ((posSemidef_vecMulVec_self_star u₁).smul (sub_nonneg.mpr hs.2))
          have hMs_pos (i j : Fin (r + 2)) : 0 < (s • B₁₁ + (1 - s) • R₁₁) i j := by
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, B₁₁, R₁₁, submatrix_apply,
              vecMulVec_apply]
            have h1 := hB_pos i.castSucc j.castSucc
            have h2 := mul_pos (hB_pos i.castSucc (Fin.last (r + 2)))
              (hB_pos j.castSucc (Fin.last (r + 2)))
            rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
            · linarith
            · linarith [mul_pos hs_pos h1, mul_nonneg (sub_nonneg.mpr hs.2) h2.le]
          exact (PosSemidef.hadamardPow hMs (fun i j ↦ (hMs_pos i j).le)
            (sub_nonneg.mpr ht1) (by push_cast at ht ⊢; linarith)).hadamard_posDef_of_diag_pos
            (fun i ↦ Real.rpow_pos_of_pos (hMs_pos i i) (t - 1)) hC₁₁
        have hcont : Continuous fun s : ℝ ↦
            star x₁ ⬝ᵥ (((s • B₁₁ + (1 - s) • R₁₁).hadamardPow (t - 1)) ⊙
              (B₁₁ - R₁₁)) *ᵥ x₁ := by
          simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, hadamard_apply,
            hadamardPow_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          refine continuous_finsetSum _ fun i _ ↦ continuous_const.mul
            (continuous_finsetSum _ fun j _ ↦ ?_)
          have hlin : Continuous fun s : ℝ ↦ s * B₁₁ i j + (1 - s) * R₁₁ i j :=
            (continuous_id.mul continuous_const).add
              ((continuous_const.sub continuous_id).mul continuous_const)
          exact ((hlin.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr ht1)).mul
            continuous_const).mul continuous_const
        have hint_pos := intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
          (fun s hs ↦ ((hpd s ⟨hs.1.le, hs.2⟩).dotProduct_mulVec_pos hx₁).le)
          ⟨0, ⟨le_rfl, zero_le_one⟩, (hpd 0 ⟨le_rfl, zero_le_one⟩).dotProduct_mulVec_pos hx₁⟩
        linarith [sq_nonneg (∑ i : Fin (r + 3), x i * B i (Fin.last (r + 2)) ^ t),
          mul_pos ht0 hint_pos]

end FitzGeraldHorn

/-! ### 6. Conditionally positive semidefinite matrices & strict infinite divisibility -/

section CondPosSemidef

/-- A real square matrix `M` is **conditionally positive semidefinite** if it is symmetric
(Hermitian) and satisfies `v ⬝ᵥ M *ᵥ v ≥ 0` on the zero-sum hyperplane `∑ i, v i = 0`. -/
def IsCondPosSemidef {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : Prop :=
  M.IsHermitian ∧ ∀ v : ι → ℝ, ∑ i, v i = 0 → 0 ≤ v ⬝ᵥ (M *ᵥ v)

theorem isCondPosSemidef_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    M.IsCondPosSemidef ↔ M.IsHermitian ∧ ∀ v : ι → ℝ, ∑ i, v i = 0 → 0 ≤ v ⬝ᵥ (M *ᵥ v) :=
  Iff.rfl

/-- Every positive-semidefinite real matrix is conditionally positive semidefinite. -/
theorem PosSemidef.isCondPosSemidef {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) : M.IsCondPosSemidef :=
  ⟨hM.isHermitian, fun v _ ↦ by simpa using hM.dotProduct_mulVec_nonneg v⟩

/-- For an entrywise positive real symmetric matrix `A`, its entrywise logarithm is conditionally
positive semidefinite if and only if its logarithmic core `A.logCore` is positive semidefinite. -/
theorem isCondPosSemidef_entrywiseLog_iff_posSemidef_logCore {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsHermitian) (hpos : ∀ i j, 0 < A i j) :
    A.entrywiseLog.IsCondPosSemidef ↔ A.logCore.PosSemidef := by
  have hquad (u : Fin n → ℝ) :
      Fin.cons (-∑ i, u i) u ⬝ᵥ (A.entrywiseLog *ᵥ Fin.cons (-∑ i, u i) u) =
        star u ⬝ᵥ (A.logCore *ᵥ u) := by
    let v : Fin (n + 1) → ℝ := Fin.cons (-∑ i, u i) u
    have hv : ∑ i, v i = 0 := by simp [v, Fin.sum_univ_succ]
    have hrow (f : Fin (n + 1) → ℝ) : (∑ i, ∑ j, v i * f i * v j) = 0 := by
      simp_rw [← Finset.mul_sum, hv, mul_zero, Finset.sum_const_zero]
    have hcol : (∑ i, ∑ j, v i * Real.log (A 0 j) * v j) = 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j _ ↦ by
        rw [show (∑ i, v i * Real.log (A 0 j) * v j) = (∑ i, v i) * (Real.log (A 0 j) * v j) by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hv, zero_mul]
    have heq : v ⬝ᵥ (A.entrywiseLog *ᵥ v) = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        v i * (Real.log (A 0 0) + Real.log (A i j) - Real.log (A i 0) - Real.log (A 0 j)) *
          v j := by
      rw [show (∑ i, ∑ j, v i * (Real.log (A 0 0) + Real.log (A i j) - Real.log (A i 0) -
              Real.log (A 0 j)) * v j) =
          (∑ i, ∑ j, v i * Real.log (A 0 0) * v j) + (∑ i, ∑ j, v i * Real.log (A i j) * v j) -
            (∑ i, ∑ j, v i * Real.log (A i 0) * v j) - (∑ i, ∑ j, v i * Real.log (A 0 j) * v j) by
        simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
        hrow (fun _ ↦ Real.log (A 0 0)), hrow (fun i ↦ Real.log (A i 0)), hcol]
      simp only [dotProduct, mulVec, entrywiseLog_apply, Finset.mul_sum, zero_add, sub_zero]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    change v ⬝ᵥ (A.entrywiseLog *ᵥ v) = star u ⬝ᵥ (A.logCore *ᵥ u)
    rw [heq, Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ ↦ by ring, zero_add]
    simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_succ]; simp only [v, Fin.cons_zero, Fin.cons_succ]
    rw [show u i * (Real.log (A 0 0) + Real.log (A i.succ 0) - Real.log (A i.succ 0) -
        Real.log (A 0 0)) * (-∑ i, u i) = 0 by ring, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [logCore_eq_add_sub_sub hpos]; ring
  rw [isCondPosSemidef_def, posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hcond⟩ ↦ ⟨logCore_isHermitian hA, fun u ↦ hquad u ▸
      hcond (Fin.cons (-∑ i, u i) u) (by simp [Fin.sum_univ_succ])⟩,
    fun ⟨_, hpsd⟩ ↦ ⟨entrywiseLog_isHermitian hA, fun v hv ↦ ?_⟩⟩
  rw [show v = Fin.cons (-∑ i : Fin n, v i.succ) (fun i ↦ v i.succ) by
    ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i
    rw [Fin.sum_univ_succ] at hv; simp only [Fin.cons_zero]; linarith, hquad]
  exact hpsd _

private lemma exp_gram_posDef {n : ℕ} {p : Fin (n + 1) → Fin n → ℝ}
    (hp : Function.Injective p) {t : ℝ} (ht : 0 < t) :
    (Matrix.of fun i j : Fin (n + 1) ↦ Real.exp (t * (p i ⬝ᵥ p j))).PosDef := by
  let K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j ↦ Real.exp (t * (p i ⬝ᵥ p j))
  refine posDef_iff_dotProduct_mulVec.mpr ⟨by ext i j; simp [dotProduct_comm], fun z hz ↦ ?_⟩
  have hhasSum_all : HasSum (fun m : ℕ ↦ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        z i * ((t * (p i ⬝ᵥ p j)) ^ m / (m.factorial : ℝ)) * z j) (star z ⬝ᵥ K *ᵥ z) := by
    rw [show star z ⬝ᵥ K *ᵥ z = ∑ i, ∑ j, z i * K i j * z j by
      simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ ?_
    have hexp : HasSum (fun m : ℕ ↦ (t * (p i ⬝ᵥ p j)) ^ m / (m.factorial : ℝ)) (K i j) := by
      simpa [K, Real.exp_eq_exp_ℝ] using
        NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (t * (p i ⬝ᵥ p j))
    exact (hexp.mul_left (z i)).mul_right (z j)
  let c (m : ℕ) := (t ^ m / (m.factorial : ℝ)) *
    ∑ f : Fin m → Fin n, (∑ i : Fin (n + 1), z i * ∏ r : Fin m, p i (f r)) ^ 2
  have hc_eq (m : ℕ) : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      z i * ((t * (p i ⬝ᵥ p j)) ^ m / (m.factorial : ℝ)) * z j) = c m := by
    have hpow (i j : Fin (n + 1)) : (p i ⬝ᵥ p j) ^ m = ∑ f : Fin m → Fin n,
        (∏ r : Fin m, p i (f r)) * ∏ r : Fin m, p j (f r) := by
      rw [show (p i ⬝ᵥ p j) ^ m = ∏ _r : Fin m, ∑ k : Fin n, p i k * p j k by
        simp [dotProduct, Finset.prod_const, Fintype.card_fin], Fintype.prod_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib
    have hinner : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), z i * (p i ⬝ᵥ p j) ^ m * z j) =
        ∑ f : Fin m → Fin n, (∑ i : Fin (n + 1), z i * ∏ r : Fin m, p i (f r)) ^ 2 := by
      simp_rw [hpow, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp only [c]; rw [← hinner, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
  have hhasSum_c : HasSum c (star z ⬝ᵥ K *ᵥ z) := by simpa only [hc_eq] using hhasSum_all
  have hc_nn (m : ℕ) : 0 ≤ c m := mul_nonneg
    (div_nonneg (pow_nonneg ht.le m) (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rcases eq_or_lt_of_le (hhasSum_c.nonneg hc_nn) with hq0 | hq_pos
  · exfalso
    have hzero (m : ℕ) (f : Fin m → Fin n) :
        (∑ i : Fin (n + 1), z i * ∏ r : Fin m, p i (f r)) = 0 := by
      have hcm0 : c m = 0 :=
        le_antisymm ((le_hasSum hhasSum_c m fun k _ ↦ hc_nn k).trans_eq hq0.symm) (hc_nn m)
      have hsum0 := (mul_eq_zero.mp hcm0).resolve_left
        (div_pos (pow_pos ht m) (Nat.cast_pos.mpr (Nat.factorial_pos m))).ne'
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        hsum0 f (Finset.mem_univ f))
    let Ann (g : (Fin n → ℝ) → ℝ) : Prop :=
      ∀ (m : ℕ) (f : Fin m → Fin n), ∑ i : Fin (n + 1), z i * g (p i) * ∏ r : Fin m, p i (f r) = 0
    have hAnn_lin {g : (Fin n → ℝ) → ℝ} (hg : Ann g) (a j : Fin (n + 1)) :
        Ann (fun x ↦ g x * ∑ k : Fin n, (x k - p a k) * (p j k - p a k)) := fun m f ↦ by
      rw [show (∑ i : Fin (n + 1), z i * (g (p i) * ∑ k : Fin n, (p i k - p a k) *
              (p j k - p a k)) * ∏ r : Fin m, p i (f r)) =
          ∑ k : Fin n, ((p j k - p a k) * (∑ i : Fin (n + 1), z i * g (p i) *
              ∏ r : Fin (m + 1), p i (Fin.cons (α := fun _ ↦ Fin n) k f r)) -
            (p a k * (p j k - p a k)) * (∑ i : Fin (n + 1), z i * g (p i) *
              ∏ r : Fin m, p i (f r))) by
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [hg (m + 1) (Fin.cons (α := fun _ ↦ Fin n) k f), hg m f]; ring
    apply hz; ext j
    have hAnn_prod (s : Finset (Fin (n + 1))) :
        Ann (fun x ↦ ∏ a ∈ s, ∑ k : Fin n, (x k - p a k) * (p j k - p a k)) := by
      induction s using Finset.induction_on with
      | empty => intro m f; simpa using hzero m f
      | insert a t hat iht =>
        rw [show (fun x : Fin n → ℝ ↦
              ∏ b ∈ insert a t, ∑ k : Fin n, (x k - p b k) * (p j k - p b k)) =
            fun x ↦ (∏ b ∈ t, ∑ k : Fin n, (x k - p b k) * (p j k - p b k)) *
              ∑ k : Fin n, (x k - p a k) * (p j k - p a k) by
          ext x; rw [Finset.prod_insert hat, mul_comm]]
        exact hAnn_lin (g := fun x ↦ ∏ b ∈ t, ∑ k : Fin n, (x k - p b k) * (p j k - p b k)) iht a j
    have hQj0 := hAnn_prod (Finset.univ.erase j) 0 Fin.elim0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hQj0
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by
          rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
            (Finset.sum_eq_zero fun _ _ ↦ by ring), mul_zero])
        (fun hnot ↦ (hnot (Finset.mem_univ j)).elim)] at hQj0
    have hprod_pos : 0 < ∏ a ∈ Finset.univ.erase j, ∑ k : Fin n, (p j k - p a k) *
        (p j k - p a k) := Finset.prod_pos fun a ha ↦ by
      obtain ⟨k₀, hk₀⟩ : ∃ k : Fin n, p j k ≠ p a k := by
        by_contra hall; push Not at hall; exact (Finset.mem_erase.mp ha).1 (hp (funext hall).symm)
      exact lt_of_lt_of_le (mul_self_pos.mpr (sub_ne_zero.mpr hk₀))
        (Finset.single_le_sum (f := fun k : Fin n ↦ (p j k - p a k) * (p j k - p a k))
          (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ k₀))
    exact (mul_eq_zero.mp hQj0).resolve_right hprod_pos.ne'
  · exact hq_pos

/-- **Strict infinite divisibility criterion**: for a real symmetric `(n + 1) × (n + 1)` matrix
`A` with strictly positive entries and strict `2 × 2` principal minors
`A i j ^ 2 < A i i * A j j` (`i ≠ j`), the following are equivalent:
1. `A.entrywiseLog` is conditionally positive semidefinite;
2. the logarithmic core `A.logCore` is positive semidefinite;
3. every positive Hadamard power `A.hadamardPow t` (`t > 0`) is positive definite. -/
theorem isCondPosSemidef_entrywiseLog_tfae {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsHermitian) (hpos : ∀ i j, 0 < A i j)
    (h2 : ∀ i j, i ≠ j → A i j ^ 2 < A i i * A j j) :
    List.TFAE
      [A.entrywiseLog.IsCondPosSemidef,
       A.logCore.PosSemidef,
       ∀ t : ℝ, 0 < t → (A.hadamardPow t).PosDef] := by
  tfae_have 1 ↔ 2 := isCondPosSemidef_entrywiseLog_iff_posSemidef_logCore hA hpos
  tfae_have 2 → 3 := by
    intro hcore t ht
    obtain ⟨S, hS⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hcore
    let p : Fin (n + 1) → Fin n → ℝ := Fin.cases 0 (fun i k ↦ S k i)
    let d (i : Fin (n + 1)) := A i 0 / Real.sqrt (A 0 0)
    have hd_pos (i) : 0 < d i := div_pos (hpos i 0) (Real.sqrt_pos.mpr (hpos 0 0))
    have hA_symm (i j) : A j i = A i j := by simpa using congrFun (congrFun hA i) j
    have hsq0 : Real.sqrt (A 0 0) * Real.sqrt (A 0 0) = A 0 0 := Real.mul_self_sqrt (hpos 0 0).le
    have hfactor (i j : Fin (n + 1)) : A i j = d i * d j * Real.exp (p i ⬝ᵥ p j) := by
      cases i using Fin.cases with
      | zero =>
        simp only [p, Fin.cases_zero, zero_dotProduct, Real.exp_zero, mul_one, d]
        rw [div_mul_div_comm, hsq0, mul_div_cancel_left₀ _ (hpos 0 0).ne', hA_symm]
      | succ i => cases j using Fin.cases with
        | zero =>
          simp only [p, Fin.cases_zero, dotProduct_zero, Real.exp_zero, mul_one, d]
          rw [div_mul_div_comm, hsq0, mul_div_cancel_right₀ _ (hpos 0 0).ne']
        | succ j =>
          have hdot : p i.succ ⬝ᵥ p j.succ = A.logCore i j := by
            simpa [p, dotProduct, Matrix.mul_apply, conjTranspose_apply, star_trivial] using
              (congrFun (congrFun hS i) j).symm
          rw [hdot, logCore_apply, Real.exp_log (div_pos (mul_pos (hpos 0 0) (hpos i.succ j.succ))
              (mul_pos (hpos i.succ 0) (hpos 0 j.succ)))]
          dsimp only [d]; rw [div_mul_div_comm, hsq0, hA_symm 0 j.succ]
          have := (hpos 0 0).ne'; have := (hpos i.succ 0).ne'
          have := (hpos 0 j.succ).ne'; field_simp
    have hp_inj : Function.Injective p := by
      intro i j hij; by_contra hne
      have hexp_eq : Real.exp ((p i - p j) ⬝ᵥ (p i - p j)) = A i i * A j j / A i j ^ 2 := by
        rw [show (p i - p j) ⬝ᵥ (p i - p j) = p i ⬝ᵥ p i + p j ⬝ᵥ p j - 2 * (p i ⬝ᵥ p j) by
            simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (p j) (p i)]; ring,
          Real.exp_sub, Real.exp_add, show 2 * (p i ⬝ᵥ p j) = p i ⬝ᵥ p j + p i ⬝ᵥ p j by ring,
          Real.exp_add, hfactor i i, hfactor j j, hfactor i j]
        have := (hd_pos i).ne'; have := (hd_pos j).ne'
        have := (Real.exp_pos (p i ⬝ᵥ p j)).ne'; field_simp
      rw [hij, sub_self, dotProduct_zero, Real.exp_zero] at hexp_eq
      linarith [(one_lt_div (sq_pos_of_pos (hpos i j))).mpr (h2 i j hne)]
    let K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun i j ↦ Real.exp (t * (p i ⬝ᵥ p j))
    let D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := diagonal fun i ↦ d i ^ t
    rw [show A.hadamardPow t = Dᴴ * K * D by
      ext i j; simp only [hadamardPow_apply, D, K, diagonal_conjTranspose, star_trivial,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
      rw [hfactor i j, Real.mul_rpow (mul_pos (hd_pos i) (hd_pos j)).le (Real.exp_pos _).le,
        Real.mul_rpow (hd_pos i).le (hd_pos j).le, ← Real.exp_mul, mul_comm (p i ⬝ᵥ p j) t]; ring]
    exact (exp_gram_posDef hp_inj ht).conjTranspose_mul_mul_same fun _ _ hxy ↦ by
      ext i; exact mul_left_cancel₀ (Real.rpow_pos_of_pos (hd_pos i) t).ne'
        (by simpa [D, mulVec_diagonal] using congrFun hxy i)
  tfae_have 3 → 1 := by
    intro hpd; refine ⟨entrywiseLog_isHermitian hA, fun v hv ↦ ?_⟩
    have htend_entry (i j : Fin (n + 1)) :
        Filter.Tendsto (fun t : ℝ ↦ ((A i j) ^ t - 1) / t) (𝓝[>] (0 : ℝ))
          (𝓝 (Real.log (A i j))) := by
      have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp (t * Real.log (A i j)))
          (Real.log (A i j)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Real.log (A i j))).exp
      refine ((hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
        (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun t _ ↦ ?_)
      simp only [smul_eq_mul, zero_add, zero_mul, Real.exp_zero, Real.rpow_def_of_pos (hpos i j),
        mul_comm t (Real.log (A i j)), inv_mul_eq_div]
    have htend : Filter.Tendsto (fun t : ℝ ↦ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          v i * (((A i j) ^ t - 1) / t) * v j)
        (𝓝[>] (0 : ℝ)) (𝓝 (v ⬝ᵥ A.entrywiseLog *ᵥ v)) := by
      rw [show v ⬝ᵥ A.entrywiseLog *ᵥ v = ∑ i, ∑ j, v i * Real.log (A i j) * v j by
        simp only [dotProduct, mulVec, entrywiseLog_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
        (tendsto_const_nhds.mul (htend_entry i j)).mul tendsto_const_nhds
    refine ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
    have h1 : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), v i * v j) = 0 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hv, mul_zero]
    rw [show (∑ i, ∑ j, v i * (((A i j) ^ t - 1) / t) * v j) =
        (star v ⬝ᵥ (A.hadamardPow t) *ᵥ v) / t by
      rw [show star v ⬝ᵥ (A.hadamardPow t) *ᵥ v = ∑ i, ∑ j, v i * (A i j ^ t * v j) by
          simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, hadamardPow_apply,
            Finset.mul_sum],
        ← sub_zero (∑ i, ∑ j, v i * (A i j ^ t * v j)), ← h1, ← Finset.sum_sub_distrib,
        Finset.sum_div]; simp_rw [← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact div_nonneg ((hpd t ht).posSemidef.dotProduct_mulVec_nonneg v) ht.le
  tfae_finish

end CondPosSemidef

/-! ### 7. Non-vacuity and separation witnesses on `Fin 2` -/

section Witnesses

/-- Separation witness on `Fin 2`: a conditionally PSD real symmetric matrix that is not PSD. -/
theorem exists_isCondPosSemidef_and_not_posSemidef_finTwo :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, M.IsCondPosSemidef ∧ ¬ M.PosSemidef := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else -1
  refine ⟨M, ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [M], fun v hv ↦ ?_⟩, fun hpsd ↦ ?_⟩
  · rw [Fin.sum_univ_two] at hv; have hv1 : v 1 = -v 0 := by linarith
    rw [show v ⬝ᵥ M *ᵥ v = 2 * (v 0) ^ 2 by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, M, Matrix.of_apply, hv1]; norm_num; ring]
    positivity
  · have h := hpsd.dotProduct_mulVec_nonneg (fun _ : Fin 2 ↦ (1 : ℝ))
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial, M,
      Matrix.of_apply] at h; norm_num at h

/-- Negative witness on `Fin 2`: a real symmetric matrix that is not conditionally PSD. -/
theorem exists_not_isCondPosSemidef_finTwo :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, M.IsHermitian ∧ ¬ M.IsCondPosSemidef := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  refine ⟨M, by ext i j; fin_cases i <;> fin_cases j <;> simp [M], fun hcond ↦ ?_⟩
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have h := hcond.2 v (by simp [v, Fin.sum_univ_two])
  simp only [dotProduct, mulVec, Fin.sum_univ_two, M, v, Matrix.of_apply] at h; norm_num at h

/-- Active positive witness on `Fin 2`: `[[2, 1], [1, 2]]` is positive definite, satisfies
`A i j ^ 2 < A i i * A j j` (`i ≠ j`), and has conditionally PSD entrywise log and PSD log core. -/
theorem exists_posDef_entrywiseLog_isCondPosSemidef_finTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.PosDef ∧ (∀ i j, 0 < A i j) ∧ (∀ i j, i ≠ j → A i j ^ 2 < A i i * A j j) ∧
        A.entrywiseLog.IsCondPosSemidef ∧ A.logCore.PosSemidef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  have hAh : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hpos (i j) : 0 < A i j := by fin_cases i <;> fin_cases j <;> norm_num [A]
  have h2 (i j) (hij : i ≠ j) : A i j ^ 2 < A i i * A j j := by
    fin_cases i <;> fin_cases j <;> simp_all [A] <;> norm_num
  have hpd : A.PosDef := (hAh.posDef_iff_leadingPrincipalMinor_pos).mpr fun p hp ↦ by
    interval_cases p
    · simp [leadingPrincipalMinor_zero]
    · rw [leadingPrincipalMinor_def, det_fin_one]; norm_num [A]
    · rw [leadingPrincipalMinor_self, det_fin_two]; norm_num [A]
  have hcore : A.logCore.PosSemidef := posSemidef_iff_dotProduct_mulVec.mpr
    ⟨logCore_isHermitian hAh, fun x ↦ by
      have hval : A.logCore 0 0 = Real.log 4 := by
        simp only [logCore_apply, Fin.succ_zero_eq_one, A, Matrix.of_apply]; norm_num
      rw [show star x ⬝ᵥ A.logCore *ᵥ x = Real.log 4 * (x 0) ^ 2 by
        simp only [dotProduct, mulVec, Fin.sum_univ_one, Pi.star_apply, star_trivial, hval]; ring]
      exact mul_nonneg (Real.log_nonneg (by norm_num)) (sq_nonneg _)⟩
  exact ⟨A, hpd, hpos, h2,
    (isCondPosSemidef_entrywiseLog_iff_posSemidef_logCore hAh hpos).mpr hcore, hcore⟩

/-- Negative witness on `Fin 2`: an entrywise positive real symmetric matrix that is not PSD. -/
theorem exists_isHermitian_not_posSemidef_finTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsHermitian ∧ (∀ i j, 0 < A i j) ∧ ¬ A.PosSemidef ∧ ¬ A.PosDef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 2
  have hAh : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hnot_psd : ¬ A.PosSemidef := fun hpsd ↦ by
    have hdet := hpsd.det_nonneg
    rw [det_fin_two] at hdet; simp only [A, Matrix.of_apply] at hdet; norm_num at hdet
  exact ⟨A, hAh, fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A], hnot_psd,
    fun hpd ↦ hnot_psd hpd.posSemidef⟩

end Witnesses

end Matrix
