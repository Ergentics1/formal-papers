module

public import PaperLib.Analysis.Matrix.PosSemidefProjection
public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.Geometry.Riemannian.WeightedStiefel

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Unstructured and Banded-Toeplitz Distances to Positive Semidefiniteness

This module connects Higham's Frobenius projection onto the symmetric positive semidefinite (PSD)
cone (`PaperLib.Analysis.Matrix.PosSemidefProjection`) to real banded Toeplitz matrices:

- **Symmetric and skew-symmetric splitting & spectral Frobenius identity**: using `Matrix.symPart`
  and `Matrix.skewPart` from `PaperLib.Geometry.Riemannian.WeightedStiefel`, the spectral Frobenius
  norm identity `‖M‖_F² = ∑ k, (hM.eigenvalues₀ k)² = ∑ i, (hM.eigenvalues i)²` for real Hermitian
  `M`, and the eigenvalue-negation law `hB.neg.eigenvalues₀ k = -hB.eigenvalues₀ (Fin.rev k)`.
- **Higham's nearest PSD matrix theorem (`Matrix.psdDist`)**: For any real square matrix `A` with
  symmetric part `B = Matrix.symPart A` and skew-symmetric part `C = Matrix.skewPart A`, the
  spectral positive part `B_+` is the unique closest PSD matrix to `A`, and
  `δ_F^+(A)² = ∑_{λ_i(B) < 0} λ_i(B)² + ‖C‖_F²`.
  For `T_{(k)} = (n; k; σ, δ, τ)` with `k ≤ n`, this yields
  `δ_F^+(T_{(k)})² = ∑_{λ_i(T_{1,(k)}^*) < 0} λ_i² + ∑ j, ((n - (j + 1)) / 2)(σ_j - τ_j)²`.
- **Structured banded Toeplitz PSD cone (`Matrix.bandedToeplitzPsdSet`)**: The cone of symmetric
  PSD `(2k + 1)`-banded Toeplitz matrices is nonempty, closed, and convex in the Frobenius inner
  product space, yielding a unique closest structured PSD approximation
  `Matrix.bandedToeplitzPsdProj n k A` for every `A`, the lower bound
  `δ_F^+(A) ≤ Δ_F^+(A)`, the splitting bound
  `Δ_F^+(T_{(k)})² ≤ ‖T_{1,(k)}^* - X‖_F² + ‖T_{2,(k)}^* - δ I‖_F²`, and exact collapse
  `δ_F^+(T_{(k)}) = Δ_F^+(T_{(k)}) = ‖T_{(k)}‖_F` when all eigenvalues of `T_{1,(k)}^*` are
  nonpositive.

## Main declarations

- `Matrix.psdDist`, `Matrix.bandedToeplitzPsdSet`, `Matrix.bandedToeplitzPsdDist`,
  `Matrix.bandedToeplitzPsdProj`.
- `Matrix.frobenius_norm_sq_eq_sum_sq_eigenvalues₀`,
  `Matrix.frobenius_norm_sq_eq_sum_sq_eigenvalues`,
  `Matrix.frobenius_norm_sq_sub_posSemidefPart`.
- `Matrix.frobenius_norm_sub_posSemidefPart_symPart_le`,
  `Matrix.frobenius_norm_sub_posSemidefPart_symPart_eq_iff`,
  `Matrix.psdDist_sq_eq`, `Matrix.psdDist_bandedToeplitz_sq`.
- `Matrix.isClosed_bandedToeplitzPsdSet`, `Matrix.convex_bandedToeplitzPsdSet`,
  `Matrix.exists_unique_closest_bandedToeplitzPsd`,
  `Matrix.frobenius_norm_sub_bandedToeplitzPsdProj_le`,
  `Matrix.frobenius_norm_sub_bandedToeplitzPsdProj_eq_iff`,
  `Matrix.psdDist_le_bandedToeplitzPsdDist`,
  `Matrix.bandedToeplitzPsdDist_sq_le_symPart_add_skewPart`,
  `Matrix.psdDist_eq_bandedToeplitzPsdDist_eq_norm_of_eigenvalues_nonpos`.
-/

@[expose] public section

noncomputable section

namespace Matrix

open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Symmetric/Skew-Symmetric Decomposition and Spectral Frobenius Identities -/

section SpectralEnergy

@[simp] theorem symPart_bandedToeplitz {n k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) (τ : Fin k → ℝ) :
    symPart (bandedToeplitz n k σ δ τ) = bandedToeplitzSymPart n k σ δ τ := by
  rw [symPart_def, ← one_div]
  exact (bandedToeplitzSymPart_eq_half_add_transpose σ δ τ).symm

@[simp] theorem skewPart_bandedToeplitz {n k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) (τ : Fin k → ℝ) :
    skewPart (bandedToeplitz n k σ δ τ) =
      bandedToeplitzSkewPart n k σ δ τ - δ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [skewPart_def, ← one_div]
  exact (bandedToeplitzSkewPart_sub_smul_one_eq_half_sub_transpose σ δ τ).symm

/-- Real Hermitian certificate for the symmetric part `T_{1,(k)}^*` of a banded Toeplitz matrix. -/
theorem isHermitian_bandedToeplitzSymPart {n k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) (τ : Fin k → ℝ) :
    (bandedToeplitzSymPart n k σ δ τ).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, (isSymm_bandedToeplitzSymPart σ δ τ).eq]

private lemma IsHermitian.eigenvalues_congr {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A = B) :
    hA.eigenvalues = hB.eigenvalues := by
  subst hAB; rfl

/-- Squared Frobenius norm of a real Hermitian matrix equals the sum of its squared eigenvalues:
`‖M‖_F² = ∑ i, (hM.eigenvalues i)²`. -/
theorem frobenius_norm_sq_eq_sum_sq_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    ‖M‖ ^ 2 = ∑ i : n, hM.eigenvalues i ^ 2 := by
  have hnorm : ‖M‖ ^ 2 = (M * M).trace := by
    rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial]
    have hMt : Mᵀ = M := by simpa [conjTranspose_eq_transpose_of_trivial] using hM.eq
    rw [hMt]
  let U : Matrix n n ℝ := hM.eigenvectorUnitary
  have hspec : M = U * diagonal hM.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_def] using
      hM.spectral_theorem
  have hUstar : star U * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hMM : M * M = U * diagonal (fun i ↦ hM.eigenvalues i ^ 2) * star U := by
    calc M * M = (U * diagonal hM.eigenvalues * star U) * (U * diagonal hM.eigenvalues * star U) :=
          by conv_lhs => rw [hspec]
      _ = U * diagonal hM.eigenvalues * (star U * U) * diagonal hM.eigenvalues * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal hM.eigenvalues * diagonal hM.eigenvalues) * star U := by
          rw [hUstar, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i ↦ hM.eigenvalues i ^ 2) * star U := by
          rw [diagonal_mul_diagonal]
          rw [show (fun i ↦ hM.eigenvalues i * hM.eigenvalues i) =
            fun i ↦ hM.eigenvalues i ^ 2 from funext fun i ↦ (sq _).symm]
  rw [hnorm, hMM, trace_mul_cycle, hUstar, Matrix.one_mul, trace_diagonal]

/-- Squared Frobenius norm of a real Hermitian matrix equals the sum of its sorted squared
eigenvalues: `‖M‖_F² = ∑ k, (hM.eigenvalues₀ k)²`. -/
theorem frobenius_norm_sq_eq_sum_sq_eigenvalues₀ {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    ‖M‖ ^ 2 = ∑ k : Fin (Fintype.card n), hM.eigenvalues₀ k ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq_eigenvalues hM]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  exact Fintype.sum_equiv e.symm (fun i ↦ hM.eigenvalues i ^ 2)
    (fun k ↦ hM.eigenvalues₀ k ^ 2) fun i ↦ by simp [IsHermitian.eigenvalues, e]

/-- Reversing the decreasingly ordered eigenvalues of `-B` recovers
`-hB.eigenvalues₀ (Fin.rev k)`. -/
private lemma IsHermitian.eigenvalues₀_neg {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.IsHermitian) (k : Fin (Fintype.card n)) :
    hB.neg.eigenvalues₀ k = -hB.eigenvalues₀ (Fin.rev k) := by
  let U : Matrix n n ℝ := hB.eigenvectorUnitary
  have hUstar : star U * U = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hspec : -B = U * diagonal (fun i ↦ -hB.eigenvalues i) * star U := by
    have h : B = U * diagonal hB.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_def] using
        hB.spectral_theorem
    calc -B = -(U * diagonal hB.eigenvalues * star U) := congrArg Neg.neg h
      _ = U * (-diagonal hB.eigenvalues) * star U := by rw [← Matrix.neg_mul, ← Matrix.mul_neg]
      _ = U * diagonal (fun i ↦ -hB.eigenvalues i) * star U := by rw [diagonal_neg]
  have hchar : (-B).charpoly = ∏ i : n, (Polynomial.X - Polynomial.C (-hB.eigenvalues i)) := by
    rw [hspec, charpoly_mul_comm, ← Matrix.mul_assoc, hUstar, Matrix.one_mul, charpoly_diagonal]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hroots : (-B).charpoly.roots =
      Multiset.map (fun j : Fin (Fintype.card n) ↦ -hB.eigenvalues₀ (Fin.rev j))
        Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    have hfun1 : (fun a : n ↦ -hB.eigenvalues a) =
        (fun j : Fin (Fintype.card n) ↦ -hB.eigenvalues₀ j) ∘ e.symm := by
      funext a; simp [IsHermitian.eigenvalues, e]
    have hmap1 : Multiset.map e.symm (Finset.univ : Finset n).val =
        (Finset.univ.map e.symm.toEmbedding).val := rfl
    have hfun2 : (fun j : Fin (Fintype.card n) ↦ -hB.eigenvalues₀ j) =
        (fun j : Fin (Fintype.card n) ↦ -hB.eigenvalues₀ (Fin.rev j)) ∘ Fin.revPerm := by
      funext j; simp
    have hmap2 : Multiset.map Fin.revPerm (Finset.univ : Finset (Fin (Fintype.card n))).val =
        (Finset.univ.map Fin.revPerm.toEmbedding).val := rfl
    rw [hfun1, ← Multiset.map_map, hmap1, Finset.map_univ_equiv, hfun2, ← Multiset.map_map,
      hmap2, Finset.map_univ_equiv]
  have hanti : Antitone (fun j : Fin (Fintype.card n) ↦ -hB.eigenvalues₀ (Fin.rev j)) := by
    intro a b hab
    exact neg_le_neg (hB.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hab))
  have hlist : List.ofFn hB.neg.eigenvalues₀ =
      List.ofFn (fun j : Fin (Fintype.card n) ↦ -hB.eigenvalues₀ (Fin.rev j)) := by
    have hsort := hB.neg.sort_roots_charpoly_eq_eigenvalues₀
    rw [hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Multiset.coe_sort] at hsort
    simp only [Function.comp_def, RCLike.re_to_real] at hsort
    rw [← hsort]
    apply List.mergeSort_of_pairwise
    simp only [decide_eq_true_eq]
    exact List.sortedGE_iff_pairwise.mp hanti.sortedGE_ofFn
  exact congrFun (List.ofFn_injective hlist) k

/-- Exact squared Frobenius energy of the negative spectral part:
`‖B - B_+‖_F² = ∑_{λ_i(B) < 0} λ_i(B)²`. -/
theorem frobenius_norm_sq_sub_posSemidefPart {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    ‖B - hB.posSemidefPart‖ ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : n ↦ hB.eigenvalues i < 0),
        hB.eigenvalues i ^ 2 := by
  have hsub : B - hB.posSemidefPart = -hB.neg.posSemidefPart := by
    rw [← neg_sub hB.posSemidefPart B, hB.posSemidefPart_sub_self]
  rw [hsub, norm_neg, frobenius_norm_sq_eq_sum_sq_eigenvalues₀ hB.neg.isHermitian_posSemidefPart]
  simp_rw [hB.neg.eigenvalues₀_posSemidefPart, hB.eigenvalues₀_neg]
  have hrev : (∑ k : Fin (Fintype.card n), max (-hB.eigenvalues₀ (Fin.rev k)) 0 ^ 2) =
      ∑ k : Fin (Fintype.card n), max (-hB.eigenvalues₀ k) 0 ^ 2 :=
    Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hidx : (∑ k : Fin (Fintype.card n), max (-hB.eigenvalues₀ k) 0 ^ 2) =
      ∑ i : n, max (-hB.eigenvalues i) 0 ^ 2 :=
    Fintype.sum_equiv e (fun k ↦ max (-hB.eigenvalues₀ k) 0 ^ 2)
      (fun i ↦ max (-hB.eigenvalues i) 0 ^ 2) fun k ↦ by
        simp [e, hB.eigenvalues_apply_equivOfCardEq]
  rw [hrev, hidx, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun i : n ↦ hB.eigenvalues i < 0)]
  have hpos0 : ∑ i ∈ Finset.univ.filter (fun i : n ↦ ¬hB.eigenvalues i < 0),
      max (-hB.eigenvalues i) 0 ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hnn : 0 ≤ hB.eigenvalues i := not_lt.mp (Finset.mem_filter.mp hi).2
    rw [max_eq_right (neg_nonpos.mpr hnn), zero_pow two_ne_zero]
  rw [hpos0, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hlt : hB.eigenvalues i < 0 := (Finset.mem_filter.mp hi).2
  rw [max_eq_left (neg_nonneg.mpr hlt.le), neg_sq]

end SpectralEnergy

/-! ### 2. Higham's Nearest Positive Semidefinite Matrix Theorem (`Matrix.psdDist`) -/

section HighamGeneral

/-- Unstructured Frobenius distance `δ_F^+(A)` from `A : Matrix n n ℝ` to the symmetric positive
semidefinite cone. -/
def psdDist {n : Type*} [Fintype n] (A : Matrix n n ℝ) : ℝ :=
  sInf ((fun X ↦ ‖A - X‖) '' {X : Matrix n n ℝ | X.PosSemidef})

theorem psdDist_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    psdDist A = sInf ((fun X ↦ ‖A - X‖) '' {X : Matrix n n ℝ | X.PosSemidef}) := rfl

theorem psdDist_nonneg {n : Type*} [Fintype n] (A : Matrix n n ℝ) : 0 ≤ psdDist A := by
  rw [psdDist_def]
  refine le_csInf ⟨‖A - 0‖, 0, PosSemidef.zero, rfl⟩ ?_
  rintro _ ⟨X, _, rfl⟩
  exact norm_nonneg _

/-- Upper bound `Matrix.psdDist A ≤ ‖A - X‖` for any positive semidefinite `X`. -/
theorem psdDist_le_of_posSemidef {n : Type*} [Fintype n] {A X : Matrix n n ℝ}
    (hX : X.PosSemidef) : psdDist A ≤ ‖A - X‖ := by
  rw [psdDist_def]
  refine csInf_le ⟨0, ?_⟩ ⟨X, hX, rfl⟩
  rintro _ ⟨Y, _, rfl⟩
  exact norm_nonneg _

private lemma frobenius_norm_sq_sub_of_posSemidef {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    ‖A - X‖ ^ 2 = ‖symPart A - X‖ ^ 2 + ‖skewPart A‖ ^ 2 := by
  have hsplit : A - X = (symPart A - X) + skewPart A := by
    calc A - X = (symPart A + skewPart A) - X := by rw [symPart_add_skewPart]
      _ = (symPart A - X) + skewPart A := by abel
  have hsym : (symPart A - X)ᵀ = symPart A - X := by
    rw [transpose_sub, transpose_symPart]
    have hXt : Xᵀ = X := by simpa [conjTranspose_eq_transpose_of_trivial] using hX.isHermitian.eq
    rw [hXt]
  rw [hsplit]
  exact frobenius_norm_sq_add_eq_of_isSymm_of_skew hsym (transpose_skewPart A)

/-- **Higham's best PSD approximation for general matrices**: `(symPart A)_+` minimizes the
Frobenius distance to `A` over all positive semidefinite matrices `X`. -/
theorem frobenius_norm_sub_posSemidefPart_symPart_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    ‖A - (isHermitian_symPart A).posSemidefPart‖ ≤ ‖A - X‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [frobenius_norm_sq_sub_of_posSemidef A (isHermitian_symPart A).posSemidef_posSemidefPart,
    frobenius_norm_sq_sub_of_posSemidef A hX]
  have hle := (isHermitian_symPart A).frobenius_norm_sub_posSemidefPart_le hX
  have hsq : ‖symPart A - (isHermitian_symPart A).posSemidefPart‖ ^ 2 ≤ ‖symPart A - X‖ ^ 2 := by
    nlinarith [norm_nonneg (symPart A - (isHermitian_symPart A).posSemidefPart)]
  linarith

/-- **Uniqueness of Higham's nearest PSD matrix**: `‖A - X‖_F = ‖A - (symPart A)_+‖_F` iff
`X = (symPart A)_+` for positive semidefinite `X`. -/
theorem frobenius_norm_sub_posSemidefPart_symPart_eq_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    ‖A - X‖ = ‖A - (isHermitian_symPart A).posSemidefPart‖ ↔
      X = (isHermitian_symPart A).posSemidefPart := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hsq : ‖A - X‖ ^ 2 = ‖A - (isHermitian_symPart A).posSemidefPart‖ ^ 2 := by rw [heq]
  rw [frobenius_norm_sq_sub_of_posSemidef A (isHermitian_symPart A).posSemidef_posSemidefPart,
    frobenius_norm_sq_sub_of_posSemidef A hX] at hsq
  have hnorm_eq : ‖symPart A - X‖ = ‖symPart A - (isHermitian_symPart A).posSemidefPart‖ :=
    le_antisymm
      (le_of_sq_le_sq (by linarith) (norm_nonneg _))
      (le_of_sq_le_sq (by linarith) (norm_nonneg _))
  exact ((isHermitian_symPart A).frobenius_norm_sub_posSemidefPart_eq_iff hX).mp hnorm_eq

/-- Exact squared unstructured distance to the symmetric positive semidefinite cone:
`δ_F^+(A)² = ∑_{λ_i(B) < 0} λ_i(B)² + ‖C‖_F²`. -/
theorem psdDist_sq_eq {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    psdDist A ^ 2 =
      (∑ i ∈ Finset.univ.filter (fun i : n ↦ (isHermitian_symPart A).eigenvalues i < 0),
          (isHermitian_symPart A).eigenvalues i ^ 2) +
        ‖skewPart A‖ ^ 2 := by
  have hdist : psdDist A = ‖A - (isHermitian_symPart A).posSemidefPart‖ := by
    refine le_antisymm
      (psdDist_le_of_posSemidef (isHermitian_symPart A).posSemidef_posSemidefPart) ?_
    rw [psdDist_def]
    refine le_csInf ⟨‖A - 0‖, 0, PosSemidef.zero, rfl⟩ ?_
    rintro _ ⟨X, hX, rfl⟩
    exact frobenius_norm_sub_posSemidefPart_symPart_le A hX
  rw [hdist, frobenius_norm_sq_sub_of_posSemidef A
      (isHermitian_symPart A).posSemidef_posSemidefPart,
    frobenius_norm_sq_sub_posSemidefPart (isHermitian_symPart A)]

/-- Exact squared unstructured PSD distance for a `(2k + 1)`-banded Toeplitz matrix
`T_{(k)} = (n; k; σ, δ, τ)` when `k ≤ n`:
`δ_F^+(T_{(k)})² = ∑_{λ_j(T_{1,(k)}^*) < 0} λ_j² + ∑ j, ((n - (j + 1)) / 2)(σ_j - τ_j)²`. -/
theorem psdDist_bandedToeplitz_sq {n k : ℕ} (hk : k ≤ n) (σ : Fin k → ℝ) (δ : ℝ)
    (τ : Fin k → ℝ) :
    psdDist (bandedToeplitz n k σ δ τ) ^ 2 =
      (∑ j ∈ Finset.univ.filter
          (fun j : Fin n ↦
            (isHermitian_bandedToeplitzSymPart σ δ τ).eigenvalues j < 0),
          (isHermitian_bandedToeplitzSymPart σ δ τ).eigenvalues j ^ 2) +
        ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) / 2 * (σ j - τ j) ^ 2 := by
  have hsym : symPart (bandedToeplitz n k σ δ τ) = bandedToeplitzSymPart n k σ δ τ :=
    symPart_bandedToeplitz σ δ τ
  have hskew : ‖skewPart (bandedToeplitz n k σ δ τ)‖ ^ 2 =
      ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) / 2 * (σ j - τ j) ^ 2 := by
    rw [skewPart_bandedToeplitz, bandedToeplitzSkewPart_def, bandedToeplitz_sub_smul_one, sub_self,
      frobenius_norm_sq_bandedToeplitz hk, zero_pow two_ne_zero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [psdDist_sq_eq, hskew]
  congr 1
  have heig : (isHermitian_symPart (bandedToeplitz n k σ δ τ)).eigenvalues =
      (isHermitian_bandedToeplitzSymPart σ δ τ).eigenvalues :=
    IsHermitian.eigenvalues_congr _ _ hsym
  simp only [heig]

end HighamGeneral

/-! ### 3. Banded Toeplitz Positive Semidefinite Cone and Structured Projection -/

section BandedToeplitzPSD

/-- The set `𝒫_{n, k}` of symmetric positive semidefinite `(2k + 1)`-banded Toeplitz matrices of
order `n`. -/
def bandedToeplitzPsdSet (n k : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | X.IsToeplitz ∧ X.IsSymmBanded k ∧ X.PosSemidef}

@[grind =] theorem mem_bandedToeplitzPsdSet_iff {n k : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ bandedToeplitzPsdSet n k ↔ X.IsToeplitz ∧ X.IsSymmBanded k ∧ X.PosSemidef :=
  Iff.rfl

@[simp] theorem zero_mem_bandedToeplitzPsdSet (n k : ℕ) :
    (0 : Matrix (Fin n) (Fin n) ℝ) ∈ bandedToeplitzPsdSet n k :=
  ⟨isToeplitz_zero, isSymmBanded_zero k, PosSemidef.zero⟩

/-- The cone `{X : Matrix (Fin n) (Fin n) ℝ | X.PosSemidef}` is closed. -/
theorem isClosed_setOf_posSemidef (n : ℕ) :
    IsClosed {X : Matrix (Fin n) (Fin n) ℝ | X.PosSemidef} := by
  have heq : {X : Matrix (Fin n) (Fin n) ℝ | X.PosSemidef} =
      (⋂ (i : Fin n) (j : Fin n), {X : Matrix (Fin n) (Fin n) ℝ | X j i = X i j}) ∩
        ⋂ (x : Fin n → ℝ), {X : Matrix (Fin n) (Fin n) ℝ | 0 ≤ star x ⬝ᵥ (X *ᵥ x)} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      posSemidef_iff_dotProduct_mulVec, IsHermitian, conjTranspose_eq_transpose_of_trivial]
    constructor
    · rintro ⟨hsym, hquad⟩
      exact ⟨fun i j ↦ (congr_fun (congr_fun hsym j) i).symm, hquad⟩
    · rintro ⟨hsym, hquad⟩
      exact ⟨ext fun j i ↦ (hsym i j).symm, hquad⟩
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_)
      (isClosed_iInter fun x ↦ ?_)
  · exact isClosed_eq ((continuous_apply i).comp (continuous_apply j))
      ((continuous_apply j).comp (continuous_apply i))
  · refine isClosed_le continuous_const ?_
    simp only [dotProduct, mulVec, star_trivial]
    fun_prop

/-- The structured cone `Matrix.bandedToeplitzPsdSet n k` is closed. -/
theorem isClosed_bandedToeplitzPsdSet (n k : ℕ) :
    IsClosed (bandedToeplitzPsdSet n k) := by
  change IsClosed ({X : Matrix (Fin n) (Fin n) ℝ | X.IsToeplitz} ∩
    ({X : Matrix (Fin n) (Fin n) ℝ | X.IsSymmBanded k} ∩
      {X : Matrix (Fin n) (Fin n) ℝ | X.PosSemidef}))
  exact (isClosed_setOf_isToeplitz n).inter
    ((isClosed_setOf_isSymmBanded n k).inter (isClosed_setOf_posSemidef n))

/-- The structured cone `Matrix.bandedToeplitzPsdSet n k` is convex. -/
theorem convex_bandedToeplitzPsdSet (n k : ℕ) :
    Convex ℝ (bandedToeplitzPsdSet n k) := by
  intro X hX Y hY a b ha hb _
  exact ⟨(hX.1.smul a).add (hY.1.smul b), (hX.2.1.smul a).add (hY.2.1.smul b),
    (hX.2.2.smul ha).add (hY.2.2.smul hb)⟩

/-- Structured Frobenius distance `Δ_F^+(A)` to `Matrix.bandedToeplitzPsdSet n k`. -/
def bandedToeplitzPsdDist (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf ((fun X ↦ ‖A - X‖) '' bandedToeplitzPsdSet n k)

theorem bandedToeplitzPsdDist_def (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    bandedToeplitzPsdDist n k A = sInf ((fun X ↦ ‖A - X‖) '' bandedToeplitzPsdSet n k) := rfl

theorem bandedToeplitzPsdDist_nonneg (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ bandedToeplitzPsdDist n k A := by
  rw [bandedToeplitzPsdDist_def]
  refine le_csInf ⟨‖A - 0‖, 0, zero_mem_bandedToeplitzPsdSet n k, rfl⟩ ?_
  rintro _ ⟨X, _, rfl⟩
  exact norm_nonneg _

/-- Upper bound `Matrix.bandedToeplitzPsdDist n k A ≤ ‖A - X‖` for any
`X ∈ bandedToeplitzPsdSet n k`. -/
theorem bandedToeplitzPsdDist_le_of_mem {n k : ℕ} {A X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ bandedToeplitzPsdSet n k) : bandedToeplitzPsdDist n k A ≤ ‖A - X‖ := by
  rw [bandedToeplitzPsdDist_def]
  refine csInf_le ⟨0, ?_⟩ ⟨X, hX, rfl⟩
  rintro _ ⟨Y, _, rfl⟩
  exact norm_nonneg _

/-- **Existence and uniqueness of the closest PSD `(2k + 1)`-banded Toeplitz matrix**. -/
theorem exists_unique_closest_bandedToeplitzPsd (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃! X : Matrix (Fin n) (Fin n) ℝ,
      X ∈ bandedToeplitzPsdSet n k ∧ ‖A - X‖ = bandedToeplitzPsdDist n k A := by
  let R : ℝ := 2 * ‖A‖
  let B₀ : Set (Fin n → Fin n → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-R) R
  let B : Set (Matrix (Fin n) (Fin n) ℝ) := {X | ∀ i j : Fin n, X i j ∈ Set.Icc (-R) R}
  have hB_eq : B = Matrix.of '' B₀ := by
    ext X
    refine ⟨fun h ↦ ⟨fun i j ↦ X i j, fun _ _ _ _ ↦ h _ _, rfl⟩, ?_⟩
    rintro ⟨f, hf, rfl⟩ i j
    exact hf i (Set.mem_univ _) j (Set.mem_univ _)
  have hof_cont : Continuous (Matrix.of : (Fin n → Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) := by
    change Continuous fun (f : Fin n → Fin n → ℝ) i j ↦ f i j
    exact continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply i)
  have hB_comp : IsCompact B := by
    rw [hB_eq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).image hof_cont
  let S : Set (Matrix (Fin n) (Fin n) ℝ) := bandedToeplitzPsdSet n k ∩ B
  have hS_comp : IsCompact S := hB_comp.of_isClosed_subset
    ((isClosed_bandedToeplitzPsdSet n k).inter hB_comp.isClosed) Set.inter_subset_right
  have h0B : (0 : Matrix (Fin n) (Fin n) ℝ) ∈ B := fun _ _ ↦ by
    have hR : 0 ≤ R := by dsimp [R]; positivity
    simp [Matrix.zero_apply, hR]
  have h0S : (0 : Matrix (Fin n) (Fin n) ℝ) ∈ S := ⟨zero_mem_bandedToeplitzPsdSet n k, h0B⟩
  have hcont : Continuous fun X : Matrix (Fin n) (Fin n) ℝ ↦ ‖A - X‖ := by
    have hnorm_eq : ∀ X : Matrix (Fin n) (Fin n) ℝ,
        ‖A - X‖ = √(∑ i : Fin n, ∑ j : Fin n, (A i j - X i j) ^ 2) := fun X ↦ by
      rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
      refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
      simp [Matrix.sub_apply, Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm_eq]
    fun_prop
  obtain ⟨X, hXS, hmin⟩ := hS_comp.exists_isMinOn ⟨0, h0S⟩ hcont.continuousOn
  have hXle : ∀ Y ∈ bandedToeplitzPsdSet n k, ‖A - X‖ ≤ ‖A - Y‖ := by
    intro Y hY
    by_cases hYB : Y ∈ B
    · exact hmin ⟨hY, hYB⟩
    · have hX0 : ‖A - X‖ ≤ ‖A‖ := by
        have hle : ‖A - X‖ ≤ ‖A - 0‖ := hmin h0S
        rwa [sub_zero] at hle
      have hgt : R < ‖Y‖ := by
        simp only [B, Set.mem_ofPred_eq, not_forall, Set.mem_Icc, not_and_or, not_le] at hYB
        obtain ⟨i, j, hij⟩ := hYB
        have hent : R < |Y i j| := by
          rcases hij with hlt | hgt'
          · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
          · exact lt_of_lt_of_le hgt' (le_abs_self _)
        have hnorm_ij : |Y i j| ≤ ‖Y‖ := by
          simpa only [Real.norm_eq_abs] using norm_apply_le_frobenius_norm Y i j
        linarith
      have htri : ‖Y‖ - ‖A‖ ≤ ‖A - Y‖ := by
        have h := norm_sub_norm_le Y A
        rw [norm_sub_rev] at h
        exact h
      dsimp [R] at hgt
      linarith
  have hXdist : ‖A - X‖ = bandedToeplitzPsdDist n k A := by
    refine le_antisymm ?_ (bandedToeplitzPsdDist_le_of_mem hXS.1)
    rw [bandedToeplitzPsdDist_def]
    refine le_csInf ⟨‖A - 0‖, 0, zero_mem_bandedToeplitzPsdSet n k, rfl⟩ ?_
    rintro _ ⟨Y, hY, rfl⟩
    exact hXle Y hY
  refine ⟨X, ⟨hXS.1, hXdist⟩, ?_⟩
  rintro Y ⟨hY, hYdist⟩
  let M : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y
  have hM : M ∈ bandedToeplitzPsdSet n k :=
    convex_bandedToeplitzPsdSet n k hXS.1 hY (by norm_num) (by norm_num) (by norm_num)
  have hXM : ‖A - X‖ ≤ ‖A - M‖ := hXle M hM
  have hXYeq : ‖A - X‖ = ‖A - Y‖ := hXdist.trans hYdist.symm
  have hAM : (2 : ℝ) • (A - M) = (A - X) + (A - Y) := by
    ext i j
    simp only [M, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hpar := parallelogram_law_with_norm ℝ (A - X) (A - Y)
  have h4M : ‖(A - X) + (A - Y)‖ ^ 2 = 4 * ‖A - M‖ ^ 2 := by
    rw [← hAM, norm_smul, Real.norm_ofNat]
    ring
  have hsub_eq : (A - X) - (A - Y) = Y - X := by abel
  have h4le : 4 * ‖A - X‖ ^ 2 ≤ 4 * ‖A - M‖ ^ 2 := by
    have : ‖A - X‖ ^ 2 ≤ ‖A - M‖ ^ 2 := by nlinarith [norm_nonneg (A - X)]
    linarith
  have hnorm0 : ‖Y - X‖ ^ 2 = 0 := by
    rw [← hsub_eq]
    have hsq_eq : ‖A - X‖ ^ 2 = ‖A - Y‖ ^ 2 := by rw [hXYeq]
    nlinarith [sq_nonneg ‖(A - X) - (A - Y)‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

/-- Unique closest symmetric PSD `(2k + 1)`-banded Toeplitz matrix `A^+` to `A`. -/
def bandedToeplitzPsdProj (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Classical.choose (exists_unique_closest_bandedToeplitzPsd n k A)

/-- `Matrix.bandedToeplitzPsdProj n k A` belongs to `Matrix.bandedToeplitzPsdSet n k`. -/
theorem bandedToeplitzPsdProj_mem (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    bandedToeplitzPsdProj n k A ∈ bandedToeplitzPsdSet n k :=
  (Classical.choose_spec (exists_unique_closest_bandedToeplitzPsd n k A)).1.1

theorem frobenius_norm_sub_bandedToeplitzPsdProj_eq (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A - bandedToeplitzPsdProj n k A‖ = bandedToeplitzPsdDist n k A :=
  (Classical.choose_spec (exists_unique_closest_bandedToeplitzPsd n k A)).1.2

/-- `Matrix.bandedToeplitzPsdProj n k A` minimizes the Frobenius distance to `A` over
`Matrix.bandedToeplitzPsdSet n k`. -/
theorem frobenius_norm_sub_bandedToeplitzPsdProj_le {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ bandedToeplitzPsdSet n k) :
    ‖A - bandedToeplitzPsdProj n k A‖ ≤ ‖A - X‖ := by
  rw [frobenius_norm_sub_bandedToeplitzPsdProj_eq]
  exact bandedToeplitzPsdDist_le_of_mem hX

/-- Uniqueness characterization of `Matrix.bandedToeplitzPsdProj n k A`. -/
theorem frobenius_norm_sub_bandedToeplitzPsdProj_eq_iff {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ bandedToeplitzPsdSet n k) :
    ‖A - X‖ = ‖A - bandedToeplitzPsdProj n k A‖ ↔ X = bandedToeplitzPsdProj n k A := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  rw [frobenius_norm_sub_bandedToeplitzPsdProj_eq] at heq
  exact (Classical.choose_spec (exists_unique_closest_bandedToeplitzPsd n k A)).2 X ⟨hX, heq⟩

@[simp] theorem bandedToeplitzPsdProj_eq_self_of_mem {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ bandedToeplitzPsdSet n k) : bandedToeplitzPsdProj n k A = A := by
  symm
  refine (frobenius_norm_sub_bandedToeplitzPsdProj_eq_iff A hA).mp ?_
  have hle : ‖A - bandedToeplitzPsdProj n k A‖ ≤ ‖A - A‖ :=
    frobenius_norm_sub_bandedToeplitzPsdProj_le A hA
  rw [sub_self, norm_zero] at hle ⊢
  exact (le_antisymm hle (norm_nonneg _)).symm

/-- Lower bound: the unstructured PSD distance never exceeds the banded Toeplitz PSD distance. -/
theorem psdDist_le_bandedToeplitzPsdDist (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    psdDist A ≤ bandedToeplitzPsdDist n k A := by
  rw [bandedToeplitzPsdDist_def]
  refine le_csInf ⟨‖A - 0‖, 0, zero_mem_bandedToeplitzPsdSet n k, rfl⟩ ?_
  rintro _ ⟨X, hX, rfl⟩
  exact psdDist_le_of_posSemidef hX.2.2

/-- Squared structured PSD distance bound for `T_{(k)} = (n; k; σ, δ, τ)` against any test matrix
`X ∈ bandedToeplitzPsdSet n k`:
`Δ_F^+(T_{(k)})² ≤ ‖T_{1,(k)}^* - X‖_F² + ‖T_{2,(k)}^* - δ I‖_F²`. -/
theorem bandedToeplitzPsdDist_sq_le_symPart_add_skewPart {n k : ℕ} (σ : Fin k → ℝ) (δ : ℝ)
    (τ : Fin k → ℝ) {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ bandedToeplitzPsdSet n k) :
    bandedToeplitzPsdDist n k (bandedToeplitz n k σ δ τ) ^ 2 ≤
      ‖bandedToeplitzSymPart n k σ δ τ - X‖ ^ 2 +
        ‖bandedToeplitzSkewPart n k σ δ τ - δ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 := by
  have hle : bandedToeplitzPsdDist n k (bandedToeplitz n k σ δ τ) ≤
      ‖bandedToeplitz n k σ δ τ - X‖ :=
    bandedToeplitzPsdDist_le_of_mem hX
  have hsq : bandedToeplitzPsdDist n k (bandedToeplitz n k σ δ τ) ^ 2 ≤
      ‖bandedToeplitz n k σ δ τ - X‖ ^ 2 := by
    nlinarith [bandedToeplitzPsdDist_nonneg n k (bandedToeplitz n k σ δ τ)]
  have hXsym : X.IsSymm := by
    rw [IsSymm]
    simpa [conjTranspose_eq_transpose_of_trivial] using hX.2.2.isHermitian.eq
  rwa [frobenius_norm_sq_bandedToeplitz_sub_isSymm σ δ τ hXsym] at hsq

/-- When `1 ≤ n` and all eigenvalues of `T_{1,(k)}^*` are nonpositive, `δ ≤ 0`, `0` minimizes
both unstructured and banded-Toeplitz PSD distances, and
`δ_F^+(T_{(k)}) = Δ_F^+(T_{(k)}) = ‖T_{(k)}‖_F`. -/
theorem psdDist_eq_bandedToeplitzPsdDist_eq_norm_of_eigenvalues_nonpos {n k : ℕ} (hn : 1 ≤ n)
    (σ : Fin k → ℝ) (δ : ℝ) (τ : Fin k → ℝ)
    (heig : ∀ j : Fin n, (isHermitian_bandedToeplitzSymPart σ δ τ).eigenvalues j ≤ 0) :
    δ ≤ 0 ∧
      (isHermitian_symPart (bandedToeplitz n k σ δ τ)).posSemidefPart = 0 ∧
      bandedToeplitzPsdProj n k (bandedToeplitz n k σ δ τ) = 0 ∧
      psdDist (bandedToeplitz n k σ δ τ) = bandedToeplitzPsdDist n k (bandedToeplitz n k σ δ τ) ∧
      bandedToeplitzPsdDist n k (bandedToeplitz n k σ δ τ) = ‖bandedToeplitz n k σ δ τ‖ := by
  set T := bandedToeplitz n k σ δ τ
  set T₁ := bandedToeplitzSymPart n k σ δ τ
  have hT1 : T₁.IsHermitian := isHermitian_bandedToeplitzSymPart σ δ τ
  have htr : T₁.trace = (n : ℝ) * δ := by
    simp [trace, T₁, bandedToeplitzSymPart_def]
  have htr_eig : T₁.trace = ∑ j : Fin n, hT1.eigenvalues j := hT1.trace_eq_sum_eigenvalues
  have hnd : (n : ℝ) * δ ≤ 0 := by
    rw [← htr, htr_eig]
    exact Finset.sum_nonpos fun j _ ↦ heig j
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hδ : δ ≤ 0 := nonpos_of_mul_nonpos_right hnd hn_pos
  have hsym : symPart T = T₁ := symPart_bandedToeplitz σ δ τ
  have hBpos0 : (isHermitian_symPart T).posSemidefPart = 0 := by
    have hpos_eig0 : (isHermitian_symPart T).isHermitian_posSemidefPart.eigenvalues = 0 := by
      ext i
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
      have hev := (isHermitian_symPart T).eigenvalues₀_posSemidefPart (e.symm i)
      have hcon : (isHermitian_symPart T).eigenvalues = hT1.eigenvalues :=
        IsHermitian.eigenvalues_congr _ _ hsym
      have heig' : (isHermitian_symPart T).eigenvalues₀ (e.symm i) ≤ 0 := by
        change (isHermitian_symPart T).eigenvalues i ≤ 0
        rw [hcon]
        exact heig i
      have hLHS : (isHermitian_symPart T).isHermitian_posSemidefPart.eigenvalues i =
          (isHermitian_symPart T).isHermitian_posSemidefPart.eigenvalues₀ (e.symm i) := rfl
      rw [hLHS, hev, max_eq_right heig']
      rfl
    exact (isHermitian_symPart T).isHermitian_posSemidefPart.eigenvalues_eq_zero_iff.mp hpos_eig0
  have hpsd_norm : psdDist T = ‖T‖ := by
    refine le_antisymm ?_ ?_
    · simpa only [sub_zero] using psdDist_le_of_posSemidef
        (PosSemidef.zero : (0 : Matrix (Fin n) (Fin n) ℝ).PosSemidef)
    · rw [psdDist_def]
      refine le_csInf ⟨‖T - 0‖, 0, PosSemidef.zero, rfl⟩ ?_
      rintro _ ⟨X, hX, rfl⟩
      calc ‖T‖ = ‖T - (isHermitian_symPart T).posSemidefPart‖ := by rw [hBpos0, sub_zero]
        _ ≤ ‖T - X‖ := frobenius_norm_sub_posSemidefPart_symPart_le T hX
  have hstr_norm : bandedToeplitzPsdDist n k T = ‖T‖ := by
    refine le_antisymm ?_ ?_
    · simpa only [sub_zero] using
        bandedToeplitzPsdDist_le_of_mem (zero_mem_bandedToeplitzPsdSet n k)
    · exact hpsd_norm ▸ psdDist_le_bandedToeplitzPsdDist n k T
  have hproj0 : bandedToeplitzPsdProj n k T = 0 := by
    symm
    refine (frobenius_norm_sub_bandedToeplitzPsdProj_eq_iff T
      (zero_mem_bandedToeplitzPsdSet n k)).mp ?_
    rw [frobenius_norm_sub_bandedToeplitzPsdProj_eq, hstr_norm, sub_zero]
  exact ⟨hδ, hBpos0, hproj0, hpsd_norm.trans hstr_norm.symm, hstr_norm⟩

end BandedToeplitzPSD

end Matrix
