module

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Analysis.Matrix.LogMajorization
public import PaperLib.Analysis.Matrix.MultiplicativeMinimax
public import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Eigenvalues of PSD Matrix Products, Fiedler's Inequality, and Lidskiĭ–Wang–Zhang Bounds

For positive semidefinite matrices over `[RCLike 𝕜]`, this module defines the nonincreasing
eigenvalue tuple `Matrix.PosSemidef.mulEigenvalues₀` of a product `A * B` via its positive
semidefinite Hermitian realization `CFC.sqrt A * B * CFC.sqrt A`, establishes its characteristic
polynomial identity, nonnegativity, antitonicity, commutativity, determinant and trace identities,
inversion reversal for positive definite factors, and continuity, proves Fiedler's trailing
eigenvalue product inequality `Matrix.PosSemidef.fiedler_prod_rev_eigenvalues₀_add`, proves the
Lidskiĭ–Wang–Zhang subsequence product eigenvalue bounds `Matrix.PosSemidef.prod_mulEigenvalues₀_le`
and `Matrix.PosSemidef.le_prod_mulEigenvalues₀`, and provides concrete `Fin 2` witnesses.

## Main declarations

- `Matrix.PosSemidef.mulEigenvalues₀`, `Matrix.PosSemidef.mulEigenvalues₀_def`,
  `Matrix.PosSemidef.mulEigenvalues₀_apply`, `Matrix.PosSemidef.mulEigenvalues₀_nonneg`,
  `Matrix.PosSemidef.mulEigenvalues₀_antitone`, `Matrix.PosSemidef.mulEigenvalues₀_congr`:
  nonincreasing eigenvalues of `A * B` for positive semidefinite `A, B`.
- `Matrix.PosSemidef.charpoly_mul_eq_sqrt_mul_mul_sqrt`,
  `Matrix.PosSemidef.charpoly_mul_comm_eq_sqrt_mul_mul_sqrt`,
  `Matrix.PosSemidef.mulEigenvalues₀_comm`,
  `Matrix.PosSemidef.mulEigenvalues₀_eq_eigenvalues₀_of_isHermitian`,
  `Matrix.PosSemidef.re_det_mul_eq_prod_mulEigenvalues₀`,
  `Matrix.PosSemidef.re_trace_mul_eq_sum_mulEigenvalues₀`,
  `Matrix.PosSemidef.mulEigenvalues₀_one_right`, `Matrix.PosSemidef.mulEigenvalues₀_one_left`,
  `Matrix.PosSemidef.mulEigenvalues₀_zero_right`, `Matrix.PosSemidef.mulEigenvalues₀_zero_left`:
  characteristic polynomial invariance, commutativity, determinant/trace formulas, and boundary
  identities.
- `Matrix.PosDef.mulEigenvalues₀_inv`: inversion reverses and inverts `mulEigenvalues₀` for
  positive definite matrices.
- `Matrix.PosSemidef.continuous_mulEigenvalues₀_hermitian`,
  `Matrix.PosSemidef.continuous_mulEigenvalues₀_right`,
  `Matrix.PosSemidef.continuous_mulEigenvalues₀_left`: continuity of `mulEigenvalues₀` in each
  argument.
- `Matrix.PosSemidef.fiedler_prod_rev_eigenvalues₀_add`,
  `Matrix.PosSemidef.prod_eigenvalues₀_add_le_re_det`,
  `Matrix.PosSemidef.fiedler_prod_rev_eigenvalues₀_add_of_fintype`: Fiedler's trailing eigenvalue
  product inequality and determinant bound for sums of positive semidefinite matrices.
- `Matrix.PosDef.prod_mulEigenvalues₀_le`, `Matrix.PosDef.le_prod_mulEigenvalues₀`,
  `Matrix.PosSemidef.prod_mulEigenvalues₀_le`, `Matrix.PosSemidef.le_prod_mulEigenvalues₀`:
  Lidskiĭ–Wang–Zhang subsequence product eigenvalue inequalities for positive definite and
  positive semidefinite matrix products.
- `Matrix.exists_mulEigenvalues₀_witness_fin_two`,
  `Matrix.exists_strict_fiedler_witness_fin_two`,
  `Matrix.exists_fiedler_equality_witness_fin_two`,
  `Matrix.exists_lidskii_wang_zhang_witness_fin_two`: explicit `Fin 2` witnesses.
-/

public section

noncomputable section

open Finset Set Filter
open scoped BigOperators MatrixOrder ComplexOrder Topology

namespace Matrix

/-! ### Private Helpers -/

section Helpers

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma eigenvalues₀_eq_of_charpoly_prod {M : Matrix n n 𝕜} (hM : M.IsHermitian)
    {μ : Fin (Fintype.card n) → ℝ} (hanti : Antitone μ)
    (hchar : M.charpoly = ∏ i : Fin (Fintype.card n), (Polynomial.X - Polynomial.C (μ i : 𝕜))) :
    hM.eigenvalues₀ = μ := by
  have hroots : (M.charpoly.roots.map RCLike.re) = Multiset.map μ Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp [Function.comp_def]
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  apply List.ofFn_injective
  rw [← hM.sort_roots_charpoly_eq_eigenvalues₀]
  simp only [hroots, Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hanti.sortedGE_ofFn

private lemma re_det_eq_prod_eigenvalues₀ {M : Matrix n n 𝕜} (hM : M.IsHermitian) :
    RCLike.re M.det = ∏ j : Fin (Fintype.card n), hM.eigenvalues₀ j := by
  rw [hM.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re]
  exact (Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) _ _
    fun i ↦ (hM.eigenvalues_apply_equivOfCardEq i).symm).symm

private lemma re_trace_eq_sum_eigenvalues₀ {M : Matrix n n 𝕜} (hM : M.IsHermitian) :
    RCLike.re M.trace = ∑ j : Fin (Fintype.card n), hM.eigenvalues₀ j := by
  rw [hM.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum, RCLike.ofReal_re]
  exact (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) _ _
    fun i ↦ (hM.eigenvalues_apply_equivOfCardEq i).symm).symm

private lemma eigenvalues₀_diagonal_antitone {m : ℕ} {d : Fin m → ℝ} (hd : Antitone d)
    (hD : (diagonal fun r : Fin m ↦ (d r : 𝕜)).IsHermitian) (j : Fin (Fintype.card (Fin m))) :
    hD.eigenvalues₀ j = d (Fin.cast (Fintype.card_fin m) j) := by
  have heq := eigenvalues₀_eq_of_charpoly_prod hD
    (fun _ _ hij ↦ hd hij)
    (by
      rw [charpoly_diagonal]
      exact (Fintype.prod_equiv (finCongr (Fintype.card_fin m)) _ _ fun _ ↦ rfl).symm)
  exact congrFun heq j

private lemma sum_fin_mul_sub_eq {m : ℕ} (v : Fin (m + 1) → ℝ) (S : ℕ → ℝ) (hS0 : S 0 = 0) :
    (∑ i : Fin (m + 1), v i * (S (i.1 + 1) - S i.1)) =
      v (Fin.last m) * S (m + 1) -
        ∑ k : Fin m, (v k.succ - v k.castSucc) * S (k.1 + 1) := by
  induction m with
  | zero =>
    simp [hS0, Fin.last]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep := ih (fun i ↦ v i.castSucc)
    simp only [Fin.val_castSucc] at hstep ⊢
    rw [hstep]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.castSucc_succ, Fin.val_last]
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [hlast]
    ring

private lemma prod_le_prod_of_prefix_prod_le_of_sum_eq {m : ℕ} {u v : Fin (m + 1) → ℝ}
    (hu_nonneg : ∀ t, 0 ≤ u t) (hv_mono : Monotone v)
    (hpref : ∀ k (hk : k ≤ m),
      (∏ t : Fin k, u (Fin.castLE (Nat.le_succ_of_le hk) t)) ≤
        ∏ t : Fin k, v (Fin.castLE (Nat.le_succ_of_le hk) t))
    (hsum : ∑ t : Fin (m + 1), u t = ∑ t : Fin (m + 1), v t) :
    (∏ t : Fin (m + 1), u t) ≤ ∏ t : Fin (m + 1), v t := by
  by_cases huz : ∃ t : Fin (m + 1), u t = 0
  · obtain ⟨t₀, ht₀⟩ := huz
    have hprod_u : ∏ t : Fin (m + 1), u t = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t₀) ht₀
    rw [hprod_u]
    rcases m with _ | m
    · rw [Fin.prod_univ_one]
      have h0 : u 0 = v 0 := by simpa [Fin.sum_univ_one] using hsum
      have ht0 : t₀ = 0 := Fin.ext (by omega)
      rw [← h0, ← ht0, ht₀]
    · have hv0 : 0 ≤ v 0 := (hu_nonneg 0).trans (by
        simpa [Fin.prod_univ_one] using hpref 1 (Nat.succ_pos m))
      exact Finset.prod_nonneg fun t _ ↦ hv0.trans (hv_mono (Fin.zero_le t))
  push Not at huz
  have hu_pos : ∀ t : Fin (m + 1), 0 < u t := fun t ↦ lt_of_le_of_ne (hu_nonneg t) (Ne.symm (huz t))
  rcases m with _ | m
  · have h0 : u 0 = v 0 := by simpa [Fin.sum_univ_one] using hsum
    simp [h0]
  have hv0_pos : 0 < v 0 := (hu_pos 0).trans_le (by
    simpa [Fin.prod_univ_one] using hpref 1 (Nat.succ_pos m))
  have hv_pos : ∀ t : Fin (m + 2), 0 < v t := fun t ↦ hv0_pos.trans_le (hv_mono (Fin.zero_le t))
  let x : Fin (m + 2) → ℝ := fun t ↦ Real.log (u t)
  let y : Fin (m + 2) → ℝ := fun t ↦ Real.log (v t)
  let S : ℕ → ℝ := fun k ↦
    ∑ t ∈ Finset.univ.filter (fun t : Fin (m + 2) ↦ t.1 < k), (y t - x t)
  have hS0 : S 0 = 0 := by simp [S]
  have hS_pref : ∀ k (hk : k ≤ m + 1), 0 ≤ S k := by
    intro k hk
    have hk' : k ≤ m + 2 := Nat.le_succ_of_le hk
    have hfilt : ∀ w : Fin (m + 2) → ℝ,
        (∑ t ∈ Finset.univ.filter (fun t : Fin (m + 2) ↦ t.1 < k), w t) =
          ∑ t : Fin k, w (Fin.castLE hk' t) := by
      intro w
      refine (Finset.sum_bij (fun t _ ↦ Fin.castLE hk' t)
        (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.castLE_injective hk' h)
        (fun t ht ↦ ⟨⟨t.1, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)).symm
    have hexp_eq : Real.exp (S k) =
        (∏ t : Fin k, v (Fin.castLE hk' t)) / ∏ t : Fin k, u (Fin.castLE hk' t) := by
      simp only [S, hfilt, Finset.sum_sub_distrib, Real.exp_sub, Real.exp_sum, x, y]
      congr 1 <;> refine Finset.prod_congr rfl fun t _ ↦ Real.exp_log ?_
      · exact hv_pos _
      · exact hu_pos _
    rw [← Real.one_le_exp_iff, hexp_eq,
      one_le_div (Finset.prod_pos fun t _ ↦ hu_pos _)]
    exact hpref k hk
  have hS_step : ∀ i : Fin (m + 2), S (i.1 + 1) - S i.1 = y i - x i := by
    intro i
    have hsplit : Finset.univ.filter (fun t : Fin (m + 2) ↦ t.1 < i.1 + 1) =
        insert i (Finset.univ.filter (fun t : Fin (m + 2) ↦ t.1 < i.1)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : i ∉ Finset.univ.filter (fun t : Fin (m + 2) ↦ t.1 < i.1) := by simp
    simp only [S, hsplit, Finset.sum_insert hnotmem]
    ring
  have htan : ∑ t : Fin (m + 2), v t * (x t - y t) ≤ 0 := by
    calc (∑ t : Fin (m + 2), v t * (x t - y t))
        ≤ ∑ t : Fin (m + 2), (u t - v t) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have h1 : 1 + (x t - y t) ≤ u t / v t := by
            have h2 := Real.add_one_le_exp (x t - y t)
            rwa [add_comm, Real.exp_sub, Real.exp_log (hu_pos t), Real.exp_log (hv_pos t)] at h2
          have h3 := mul_le_mul_of_nonneg_left h1 (hv_pos t).le
          rw [mul_div_cancel₀ _ (hv_pos t).ne'] at h3
          linarith
      _ = 0 := by rw [Finset.sum_sub_distrib, hsum, sub_self]
  have hsum_fin : 0 ≤ ∑ i : Fin (m + 2), v i * (S (i.1 + 1) - S i.1) := by
    have heq : (∑ i : Fin (m + 2), v i * (S (i.1 + 1) - S i.1)) =
        - ∑ t : Fin (m + 2), v t * (x t - y t) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hS_step t]
      ring
    linarith
  rw [sum_fin_mul_sub_eq v S hS0] at hsum_fin
  have hdiff_nonneg : 0 ≤ ∑ k : Fin (m + 1), (v k.succ - v k.castSucc) * S (k.1 + 1) :=
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg (sub_nonneg.mpr (hv_mono (Fin.castSucc_le_succ k)))
        (hS_pref (k.1 + 1) (Nat.succ_le_of_lt k.isLt))
  have hlast_nonneg : 0 ≤ v (Fin.last (m + 1)) * S (m + 2) := by linarith
  have hSm2 : 0 ≤ S (m + 2) := nonneg_of_mul_nonneg_right hlast_nonneg (hv_pos _)
  have hfull : Real.exp (S (m + 2)) =
      (∏ t : Fin (m + 2), v t) / ∏ t : Fin (m + 2), u t := by
    have hall : Finset.univ.filter (fun t : Fin (m + 2) ↦ t.1 < m + 2) = Finset.univ :=
      Finset.filter_true_of_mem fun t _ ↦ t.isLt
    simp only [S, hall, Finset.sum_sub_distrib, Real.exp_sub, Real.exp_sum, x, y]
    congr 1 <;> refine Finset.prod_congr rfl fun t _ ↦ Real.exp_log ?_
    · exact hv_pos _
    · exact hu_pos _
  rw [← Real.one_le_exp_iff, hfull,
    one_le_div (Finset.prod_pos fun t _ ↦ hu_pos _)] at hSm2
  exact hSm2

end Helpers

/-! ### Eigenvalues of Positive Semidefinite Matrix Products -/

section MulEigenvalues

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The nonincreasing eigenvalue tuple of a product `A * B` of positive semidefinite matrices,
defined as `eigenvalues₀` of the positive semidefinite Hermitian matrix
`CFC.sqrt A * B * CFC.sqrt A`. -/
@[expose] def PosSemidef.mulEigenvalues₀ {A B : Matrix n n 𝕜} (_hA : A.PosSemidef)
    (hB : B.PosSemidef) : Fin (Fintype.card n) → ℝ :=
  (isHermitian_sqrt_mul_mul_sqrt A hB.isHermitian).eigenvalues₀

/-- Definitional equality for `Matrix.PosSemidef.mulEigenvalues₀`. -/
theorem PosSemidef.mulEigenvalues₀_def {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    hA.mulEigenvalues₀ hB = (isHermitian_sqrt_mul_mul_sqrt A hB.isHermitian).eigenvalues₀ := rfl

/-- Entrywise evaluation of `Matrix.PosSemidef.mulEigenvalues₀`. -/
@[simp, grind =]
theorem PosSemidef.mulEigenvalues₀_apply {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (j : Fin (Fintype.card n)) :
    hA.mulEigenvalues₀ hB j = (isHermitian_sqrt_mul_mul_sqrt A hB.isHermitian).eigenvalues₀ j := rfl

/-- Every eigenvalue of a product of two positive semidefinite matrices is nonnegative. -/
theorem PosSemidef.mulEigenvalues₀_nonneg {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (j : Fin (Fintype.card n)) :
    0 ≤ hA.mulEigenvalues₀ hB j := by
  have hS : (CFC.sqrt A).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hpsd : (CFC.sqrt A * B * CFC.sqrt A).PosSemidef := by
    simpa only [hS.eq] using hB.mul_mul_conjTranspose_same (CFC.sqrt A)
  exact hpsd.eigenvalues₀_nonneg j

/-- The product eigenvalue tuple `Matrix.PosSemidef.mulEigenvalues₀` is antitone
(nonincreasing). -/
theorem PosSemidef.mulEigenvalues₀_antitone {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    Antitone (hA.mulEigenvalues₀ hB) :=
  (isHermitian_sqrt_mul_mul_sqrt A hB.isHermitian).eigenvalues₀_antitone

/-- Congruence of `Matrix.PosSemidef.mulEigenvalues₀` under matrix equalities. -/
theorem PosSemidef.mulEigenvalues₀_congr {A₁ A₂ B₁ B₂ : Matrix n n 𝕜}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hA₁ : A₁.PosSemidef) (hB₁ : B₁.PosSemidef)
    (hA₂ : A₂.PosSemidef) (hB₂ : B₂.PosSemidef) :
    hA₁.mulEigenvalues₀ hB₁ = hA₂.mulEigenvalues₀ hB₂ := by
  subst hA; subst hB; rfl

/-- For positive semidefinite `A`, `A * B` and `CFC.sqrt A * B * CFC.sqrt A` have the same
characteristic polynomial. -/
theorem PosSemidef.charpoly_mul_eq_sqrt_mul_mul_sqrt {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    (B : Matrix n n 𝕜) :
    (A * B).charpoly = (CFC.sqrt A * B * CFC.sqrt A).charpoly := by
  calc (A * B).charpoly
      = (CFC.sqrt A * CFC.sqrt A * B).charpoly := by rw [CFC.sqrt_mul_sqrt_self A hA.nonneg]
    _ = (CFC.sqrt A * (CFC.sqrt A * B)).charpoly := by rw [Matrix.mul_assoc]
    _ = (CFC.sqrt A * B * CFC.sqrt A).charpoly :=
        Matrix.charpoly_mul_comm (CFC.sqrt A) (CFC.sqrt A * B)

/-- For positive semidefinite `A`, `B * A` and `CFC.sqrt A * B * CFC.sqrt A` have the same
characteristic polynomial. -/
theorem PosSemidef.charpoly_mul_comm_eq_sqrt_mul_mul_sqrt {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    (B : Matrix n n 𝕜) :
    (B * A).charpoly = (CFC.sqrt A * B * CFC.sqrt A).charpoly := by
  rw [Matrix.charpoly_mul_comm B A, hA.charpoly_mul_eq_sqrt_mul_mul_sqrt B]

/-- **Commutativity of product eigenvalues**: for positive semidefinite `A` and `B`, `A * B` and
`B * A` have identical nonincreasing eigenvalue tuples. -/
theorem PosSemidef.mulEigenvalues₀_comm {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    hA.mulEigenvalues₀ hB = hB.mulEigenvalues₀ hA :=
  hA.eigenvalues₀_sqrt_mul_mul_sqrt_comm hB

/-- When `A * B` is itself Hermitian (for instance when `A` and `B` commute),
`hA.mulEigenvalues₀ hB` agrees with `(A * B).eigenvalues₀`. -/
theorem PosSemidef.mulEigenvalues₀_eq_eigenvalues₀_of_isHermitian {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : (A * B).IsHermitian) :
    hA.mulEigenvalues₀ hB = hAB.eigenvalues₀ :=
  (isHermitian_sqrt_mul_mul_sqrt A hB.isHermitian).eigenvalues₀_eq_of_charpoly_eq
    hAB (hA.charpoly_mul_eq_sqrt_mul_mul_sqrt B).symm

/-- The real part of `det (A * B)` equals the product of `hA.mulEigenvalues₀ hB`. -/
theorem PosSemidef.re_det_mul_eq_prod_mulEigenvalues₀ {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    RCLike.re (A * B).det = ∏ j : Fin (Fintype.card n), hA.mulEigenvalues₀ hB j := by
  have hdet : (A * B).det = (CFC.sqrt A * B * CFC.sqrt A).det := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff,
      hA.charpoly_mul_eq_sqrt_mul_mul_sqrt B]
  rw [hdet]
  exact re_det_eq_prod_eigenvalues₀ (isHermitian_sqrt_mul_mul_sqrt A hB.isHermitian)

/-- The real part of `trace (A * B)` equals the sum of `hA.mulEigenvalues₀ hB`. -/
theorem PosSemidef.re_trace_mul_eq_sum_mulEigenvalues₀ {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    RCLike.re (A * B).trace = ∑ j : Fin (Fintype.card n), hA.mulEigenvalues₀ hB j := by
  have htr : (A * B).trace = (CFC.sqrt A * B * CFC.sqrt A).trace := by
    calc (A * B).trace
        = (CFC.sqrt A * CFC.sqrt A * B).trace := by rw [CFC.sqrt_mul_sqrt_self A hA.nonneg]
      _ = (CFC.sqrt A * (CFC.sqrt A * B)).trace := by rw [Matrix.mul_assoc]
      _ = (CFC.sqrt A * B * CFC.sqrt A).trace :=
          Matrix.trace_mul_comm (CFC.sqrt A) (CFC.sqrt A * B)
  rw [htr]
  exact re_trace_eq_sum_eigenvalues₀ (isHermitian_sqrt_mul_mul_sqrt A hB.isHermitian)

/-- Multiplying by `1` on the right recovers `hA.isHermitian.eigenvalues₀`. -/
@[simp]
theorem PosSemidef.mulEigenvalues₀_one_right {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    hA.mulEigenvalues₀ PosSemidef.one = hA.isHermitian.eigenvalues₀ := by
  have h1 : (A * (1 : Matrix n n 𝕜)).IsHermitian := by
    convert hA.isHermitian using 1; exact Matrix.mul_one A
  rw [hA.mulEigenvalues₀_eq_eigenvalues₀_of_isHermitian PosSemidef.one h1]
  congr 1; exact Matrix.mul_one A

/-- Multiplying by `1` on the left recovers `hB.isHermitian.eigenvalues₀`. -/
@[simp]
theorem PosSemidef.mulEigenvalues₀_one_left {B : Matrix n n 𝕜} (hB : B.PosSemidef) :
    PosSemidef.one.mulEigenvalues₀ hB = hB.isHermitian.eigenvalues₀ := by
  rw [(PosSemidef.one (n := n) (R := 𝕜)).mulEigenvalues₀_comm hB, hB.mulEigenvalues₀_one_right]

/-- Multiplying by `0` on the right yields the zero eigenvalue tuple. -/
@[simp]
theorem PosSemidef.mulEigenvalues₀_zero_right {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    hA.mulEigenvalues₀ PosSemidef.zero = 0 := by
  have hsum := hA.re_trace_mul_eq_sum_mulEigenvalues₀ (PosSemidef.zero (n := n) (R := 𝕜))
  simp only [Matrix.mul_zero, Matrix.trace_zero, map_zero] at hsum
  have hall : ∀ j ∈ Finset.univ, hA.mulEigenvalues₀ (PosSemidef.zero (n := n) (R := 𝕜)) j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      hA.mulEigenvalues₀_nonneg PosSemidef.zero j).mp hsum.symm
  ext j
  exact hall j (Finset.mem_univ j)

/-- Multiplying by `0` on the left yields the zero eigenvalue tuple. -/
@[simp]
theorem PosSemidef.mulEigenvalues₀_zero_left {B : Matrix n n 𝕜} (hB : B.PosSemidef) :
    PosSemidef.zero.mulEigenvalues₀ hB = 0 := by
  rw [(PosSemidef.zero (n := n) (R := 𝕜)).mulEigenvalues₀_comm hB, hB.mulEigenvalues₀_zero_right]

/-- **Inversion of product eigenvalues**: for positive definite matrices `A` and `B`,
`λ_j(A⁻¹ * B⁻¹) = (λ_{m - 1 - j}(A * B))⁻¹`. -/
theorem PosDef.mulEigenvalues₀_inv {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (j : Fin (Fintype.card n)) :
    (hA.inv.posSemidef.mulEigenvalues₀ hB.inv.posSemidef) j =
      ((hA.posSemidef.mulEigenvalues₀ hB.posSemidef) j.rev)⁻¹ := by
  have hS_psd : (CFC.sqrt A).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hS_unit : IsUnit (CFC.sqrt A) := by
    rw [CFC.sqrt_eq_rpow]
    refine ⟨⟨A ^ ((1 : ℝ) / 2), A ^ (-((1 : ℝ) / 2)), ?_, ?_⟩, rfl⟩
    · rw [← CFC.rpow_add hA.isUnit, add_neg_cancel, CFC.rpow_zero A hA.posSemidef.nonneg]
    · rw [← CFC.rpow_add hA.isUnit, neg_add_cancel, CFC.rpow_zero A hA.posSemidef.nonneg]
  have hS_pd : (CFC.sqrt A).PosDef := hS_psd.posDef_iff_isUnit.mpr hS_unit
  set M := CFC.sqrt A * B * CFC.sqrt A
  have hM : M.PosDef := by
    have heq : M = (CFC.sqrt A)ᴴ * B * CFC.sqrt A := by simp [M, hS_pd.isHermitian.eq]
    rw [heq]
    exact hB.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hS_unit)
  have hsqrt_inv : CFC.sqrt A⁻¹ = (CFC.sqrt A)⁻¹ := hA.posSemidef.inv_sqrt.symm
  have hMinv : M⁻¹ = CFC.sqrt A⁻¹ * B⁻¹ * CFC.sqrt A⁻¹ := by
    rw [hsqrt_inv, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have hcongr : (isHermitian_sqrt_mul_mul_sqrt A⁻¹ hB.inv.isHermitian).eigenvalues₀ =
      hM.inv.isHermitian.eigenvalues₀ := by
    congr 1; exact hMinv.symm
  rw [PosSemidef.mulEigenvalues₀_apply, hcongr, hM.eigenvalues₀_inv_eq,
    PosSemidef.mulEigenvalues₀_apply]

/-- Continuity of `B ↦ (CFC.sqrt A * B * CFC.sqrt A).eigenvalues₀` on Hermitian matrices for
fixed positive semidefinite `A`. -/
theorem PosSemidef.continuous_mulEigenvalues₀_hermitian {A : Matrix n n 𝕜} (_hA : A.PosSemidef) :
    Continuous fun B : {B : Matrix n n 𝕜 // B.IsHermitian} ↦
      (isHermitian_sqrt_mul_mul_sqrt A B.2).eigenvalues₀ := by
  let φ : {B : Matrix n n 𝕜 // B.IsHermitian} → {M : Matrix n n 𝕜 // M.IsHermitian} :=
    fun B ↦ ⟨CFC.sqrt A * B.1 * CFC.sqrt A, isHermitian_sqrt_mul_mul_sqrt A B.2⟩
  have hφ : Continuous φ :=
    Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  exact Matrix.continuous_eigenvalues₀.comp hφ

/-- Continuity of `B ↦ hA.mulEigenvalues₀ B` on positive semidefinite matrices for fixed
positive semidefinite `A`. -/
theorem PosSemidef.continuous_mulEigenvalues₀_right {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    Continuous fun B : {B : Matrix n n 𝕜 // B.PosSemidef} ↦ hA.mulEigenvalues₀ B.2 := by
  let φ : {B : Matrix n n 𝕜 // B.PosSemidef} → {M : Matrix n n 𝕜 // M.IsHermitian} :=
    fun B ↦ ⟨CFC.sqrt A * B.1 * CFC.sqrt A, isHermitian_sqrt_mul_mul_sqrt A B.2.isHermitian⟩
  have hφ : Continuous φ :=
    Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  exact Matrix.continuous_eigenvalues₀.comp hφ

private def mulEigenvalues₀Left {B : Matrix n n 𝕜} (hB : B.PosSemidef)
    (A : {A : Matrix n n 𝕜 // A.PosSemidef}) : Fin (Fintype.card n) → ℝ :=
  A.2.mulEigenvalues₀ hB

private lemma continuous_mulEigenvalues₀Left {B : Matrix n n 𝕜} (hB : B.PosSemidef) :
    Continuous (mulEigenvalues₀Left hB) := by
  have heq : mulEigenvalues₀Left hB = fun A ↦ hB.mulEigenvalues₀ A.2 :=
    funext fun A ↦ A.2.mulEigenvalues₀_comm hB
  rw [heq]
  exact hB.continuous_mulEigenvalues₀_right

/-- Continuity of `A ↦ A.mulEigenvalues₀ hB` on positive semidefinite matrices for fixed
positive semidefinite `B`. -/
theorem PosSemidef.continuous_mulEigenvalues₀_left {B : Matrix n n 𝕜} (hB : B.PosSemidef) :
    Continuous fun A : {A : Matrix n n 𝕜 // A.PosSemidef} ↦ A.2.mulEigenvalues₀ hB :=
  continuous_mulEigenvalues₀Left hB

end MulEigenvalues

/-! ### Fiedler's Trailing Eigenvalue Product Inequality -/

section Fiedler

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma fiedler_step_of_lt {m k : ℕ} (hk : k ≤ m)
    (hk' : k ≤ Fintype.card (Fin (m + 1)) := by
      simpa only [Fintype.card_fin] using Nat.le_succ_of_le hk)
    (ih : ∀ {X Y : Matrix (Fin m) (Fin m) 𝕜} (hX : X.PosSemidef) (hY : Y.PosSemidef),
      (∏ t : Fin k, (hX.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t)) +
          hY.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t)))) ≤
        ∏ t : Fin k,
          (hX.add hY).isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t)))
    {A B : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (∏ t : Fin k, (hA.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE hk' t)) +
        hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE hk' t)))) ≤
      ∏ t : Fin k,
        (hA.add hB).isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE hk' t)) := by
  let hAB := hA.add hB
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
    (hAB.isHermitian.eigenvectorUnitary : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜)
  have hUU : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hAB.isHermitian.eigenvectorUnitary
  let e : Fin (Fintype.card (Fin (m + 1))) ≃ Fin (m + 1) :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
  let σ : Fin m → Fin (m + 1) := fun r ↦
    e (Fin.cast (Fintype.card_fin (m + 1)).symm r.succ)
  have hσ_inj : Function.Injective σ :=
    e.injective.comp ((Fin.cast_injective _).comp (Fin.succ_injective m))
  let U' : Matrix (Fin (m + 1)) (Fin m) 𝕜 := U.submatrix id σ
  have hU' : U'ᴴ * U' = 1 := by
    ext r s
    have hmul : (U'ᴴ * U') r s = (Uᴴ * U) (σ r) (σ s) := by
      simp [U', Matrix.mul_apply, conjTranspose_apply]
    rw [hmul, hUU, Matrix.one_apply, Matrix.one_apply]
    simp [hσ_inj.eq_iff]
  let A' : Matrix (Fin m) (Fin m) 𝕜 := U'ᴴ * A * U'
  let B' : Matrix (Fin m) (Fin m) 𝕜 := U'ᴴ * B * U'
  have hA' : A'.PosSemidef := hA.conjTranspose_mul_mul_same U'
  have hB' : B'.PosSemidef := hB.conjTranspose_mul_mul_same U'
  have hA'B'_eq : A' + B' = U'ᴴ * (A + B) * U' := by
    simp only [A', B', Matrix.mul_add, Matrix.add_mul]
  have hspec : A + B = U * diagonal (fun i ↦ (hAB.isHermitian.eigenvalues i : 𝕜)) * Uᴴ := by
    have h0 := hAB.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h0
    exact h0
  let d : Fin m → ℝ := fun r ↦
    hAB.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin (m + 1)).symm r.succ)
  have hdiag : U'ᴴ * (A + B) * U' = diagonal (fun r : Fin m ↦ (d r : 𝕜)) := by
    have hleft : U'ᴴ * U = Matrix.of fun (r : Fin m) (j : Fin (m + 1)) ↦
        if σ r = j then (1 : 𝕜) else 0 := by
      ext r j
      have hmul : (U'ᴴ * U) r j = (Uᴴ * U) (σ r) j := by
        simp [U', Matrix.mul_apply, conjTranspose_apply]
      rw [hmul, hUU, Matrix.one_apply]; rfl
    have hright : Uᴴ * U' = Matrix.of fun (j : Fin (m + 1)) (s : Fin m) ↦
        if j = σ s then (1 : 𝕜) else 0 := by
      ext j s
      have hmul : (Uᴴ * U') j s = (Uᴴ * U) j (σ s) := by
        simp [U', Matrix.mul_apply, conjTranspose_apply]
      rw [hmul, hUU, Matrix.one_apply]; rfl
    calc U'ᴴ * (A + B) * U'
        = U'ᴴ * (U * diagonal (fun i ↦ (hAB.isHermitian.eigenvalues i : 𝕜)) * Uᴴ) * U' := by
            conv_lhs => rw [hspec]
      _ = (U'ᴴ * U) * diagonal (fun i ↦ (hAB.isHermitian.eigenvalues i : 𝕜)) * (Uᴴ * U') := by
            simp only [Matrix.mul_assoc]
      _ = diagonal (fun r : Fin m ↦ (d r : 𝕜)) := by
            ext r s
            rw [hleft, hright, Matrix.mul_apply]
            simp only [Matrix.mul_apply, Matrix.of_apply, diagonal_apply, ite_mul, zero_mul,
              mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
            by_cases hrs : r = s
            · subst hrs
              simp only [↓reduceIte, d, σ, one_mul, e,
                hAB.isHermitian.eigenvalues_apply_equivOfCardEq]
            · have hne : σ r ≠ σ s := fun h ↦ hrs (hσ_inj h)
              simp [hrs, hne]
  have hd_anti : Antitone d := fun r₁ r₂ hr ↦
    hAB.isHermitian.eigenvalues₀_antitone (by
      simp only [Fin.le_def, Fin.val_cast, Fin.val_succ]
      exact Nat.add_le_add_right hr 1)
  have hinterA : ∀ t : Fin k,
      hA.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE hk' t)) ≤
        hA'.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t)) := by
    intro t
    have hint := Interlaces.conjTranspose_mul_mul hA.isHermitian hU'
    let i : Fin (Fintype.card (Fin m)) :=
      (Fin.castLE (by simpa using hk) t).cast (Fintype.card_fin m).symm
    have hle := hint.le_eigenvaluesInc i
    rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvaluesInc_def] at hle
    have hidxA : (Fin.castLE hint.card_le i).rev = Fin.rev (Fin.castLE hk' t) := by
      ext
      simp [i, Fintype.card_fin]
    have hidxA' : i.rev = Fin.rev (Fin.castLE (by simpa using hk) t) := by
      ext
      simp [i, Fintype.card_fin]
    rw [hidxA, hidxA'] at hle
    exact hle
  have hinterB : ∀ t : Fin k,
      hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE hk' t)) ≤
        hB'.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t)) := by
    intro t
    have hint := Interlaces.conjTranspose_mul_mul hB.isHermitian hU'
    let i : Fin (Fintype.card (Fin m)) :=
      (Fin.castLE (by simpa using hk) t).cast (Fintype.card_fin m).symm
    have hle := hint.le_eigenvaluesInc i
    rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvaluesInc_def] at hle
    have hidxB : (Fin.castLE hint.card_le i).rev = Fin.rev (Fin.castLE hk' t) := by
      ext
      simp [i, Fintype.card_fin]
    have hidxB' : i.rev = Fin.rev (Fin.castLE (by simpa using hk) t) := by
      ext
      simp [i, Fintype.card_fin]
    rw [hidxB, hidxB'] at hle
    exact hle
  have heig_sum : ∀ t : Fin k,
      (hA'.add hB').isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t)) =
        hAB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE hk' t)) := by
    intro t
    have hD_herm : (diagonal fun r : Fin m ↦ (d r : 𝕜)).IsHermitian :=
      Eq.mp (congrArg IsHermitian (hA'B'_eq.trans hdiag)) (hA'.add hB').isHermitian
    have hcongr : (hA'.add hB').isHermitian.eigenvalues₀ = hD_herm.eigenvalues₀ := by
      congr 1; exact hA'B'_eq.trans hdiag
    rw [hcongr, eigenvalues₀_diagonal_antitone hd_anti hD_herm]
    dsimp only [d]
    congr 1; ext
    simp [Fintype.card_fin]
    have := t.2; omega
  calc (∏ t : Fin k, (hA.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE hk' t)) +
          hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE hk' t))))
      ≤ ∏ t : Fin k, (hA'.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t)) +
          hB'.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t))) := by
        refine Finset.induction_on Finset.univ (by simp) fun a s ha ihs ↦ ?_
        simp only [Finset.prod_insert ha]
        exact mul_le_mul (add_le_add (hinterA a) (hinterB a)) ihs
          (Finset.prod_nonneg fun t _ ↦
            add_nonneg (hA.eigenvalues₀_nonneg _) (hB.eigenvalues₀_nonneg _))
          (add_nonneg (hA'.eigenvalues₀_nonneg _) (hB'.eigenvalues₀_nonneg _))
    _ ≤ ∏ t : Fin k,
          (hA'.add hB').isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t)) :=
        ih hA' hB'
    _ = ∏ t : Fin k, hAB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE hk' t)) := by
        refine Finset.prod_congr rfl fun t _ ↦ heig_sum t

/-- **Fiedler's trailing eigenvalue product inequality**: for positive semidefinite matrices
`A, B : Matrix (Fin n) (Fin n) 𝕜` and `k ≤ n`, the product of the `k` smallest sums
`λ_{n - 1 - t}(A) + λ_{n - 1 - t}(B)` is at most the product of the `k` smallest eigenvalues
`λ_{n - 1 - t}(A + B)`. -/
theorem PosSemidef.fiedler_prod_rev_eigenvalues₀_add {n k : ℕ} (hk : k ≤ n)
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (∏ t : Fin k, (hA.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t)) +
        hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t)))) ≤
      ∏ t : Fin k,
        (hA.add hB).isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t)) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simp
  | succ m ih =>
    rcases lt_or_eq_of_le hk with hlt | rfl
    · exact fiedler_step_of_lt (Nat.lt_succ_iff.mp hlt) (by simpa using hk)
        (fun hX hY ↦ ih (Nat.lt_succ_iff.mp hlt) hX hY) hA hB
    · let e : Fin (Fintype.card (Fin (m + 1))) ≃ Fin (m + 1) :=
        finCongr (Fintype.card_fin (m + 1))
      let u : Fin (m + 1) → ℝ := fun t ↦
        hA.isHermitian.eigenvalues₀ (e.symm (Fin.rev t)) +
          hB.isHermitian.eigenvalues₀ (e.symm (Fin.rev t))
      let v : Fin (m + 1) → ℝ := fun t ↦
        (hA.add hB).isHermitian.eigenvalues₀ (e.symm (Fin.rev t))
      have hu_nonneg : ∀ t, 0 ≤ u t := fun t ↦
        add_nonneg (hA.eigenvalues₀_nonneg _) (hB.eigenvalues₀_nonneg _)
      have hv_mono : Monotone v := fun t₁ t₂ ht ↦
        (hA.add hB).isHermitian.eigenvalues₀_antitone (by
          change (e.symm t₂.rev).1 ≤ (e.symm t₁.rev).1
          simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_rev]
          omega)
      have hpref : ∀ j (hj : j ≤ m),
          (∏ t : Fin j, u (Fin.castLE (Nat.le_succ_of_le hj) t)) ≤
            ∏ t : Fin j, v (Fin.castLE (Nat.le_succ_of_le hj) t) := by
        intro j hj
        have hstep := fiedler_step_of_lt hj (by simpa using Nat.le_succ_of_le hj)
          (fun hX hY ↦ ih hj hX hY) hA hB
        have hidx : ∀ t : Fin j,
            Fin.rev (Fin.castLE (by simpa using Nat.le_succ_of_le hj) t) =
              e.symm (Fin.rev (Fin.castLE (Nat.le_succ_of_le hj) t)) := fun t ↦
          (e.symm_apply_eq.mpr (Fin.ext (by simp [e]))).symm
        simpa only [u, v, hidx] using hstep
      have hsum : ∑ t : Fin (m + 1), u t = ∑ t : Fin (m + 1), v t := by
        have hsumA : (∑ t : Fin (m + 1), hA.isHermitian.eigenvalues₀ (e.symm (Fin.rev t))) =
            RCLike.re A.trace := by
          rw [re_trace_eq_sum_eigenvalues₀ hA.isHermitian]
          exact Fintype.sum_equiv (Fin.revPerm.trans e.symm) _ _ fun _ ↦ rfl
        have hsumB : (∑ t : Fin (m + 1), hB.isHermitian.eigenvalues₀ (e.symm (Fin.rev t))) =
            RCLike.re B.trace := by
          rw [re_trace_eq_sum_eigenvalues₀ hB.isHermitian]
          exact Fintype.sum_equiv (Fin.revPerm.trans e.symm) _ _ fun _ ↦ rfl
        have hsumAB : (∑ t : Fin (m + 1),
              (hA.add hB).isHermitian.eigenvalues₀ (e.symm (Fin.rev t))) =
            RCLike.re (A + B).trace := by
          rw [re_trace_eq_sum_eigenvalues₀ (hA.add hB).isHermitian]
          exact Fintype.sum_equiv (Fin.revPerm.trans e.symm) _ _ fun _ ↦ rfl
        simp only [u, v, Finset.sum_add_distrib, hsumA, hsumB, hsumAB, Matrix.trace_add, map_add]
      have hfull := prod_le_prod_of_prefix_prod_le_of_sum_eq hu_nonneg hv_mono hpref hsum
      have hidx_rev : ∀ t : Fin (m + 1),
          Fin.rev (Fin.castLE (by simp) t) = e.symm (Fin.rev t) := fun t ↦
        (e.symm_apply_eq.mpr (Fin.ext (by simp [e]))).symm
      have heqL : (∏ t : Fin (m + 1),
            (hA.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simp) t)) +
              hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simp) t)))) =
          ∏ t : Fin (m + 1), u t := by
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        simp only [u, hidx_rev]
      have heqR : (∏ t : Fin (m + 1),
            (hA.add hB).isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simp) t))) =
          ∏ t : Fin (m + 1), v t := by
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        simp only [v, hidx_rev]
      rw [heqL, heqR]
      exact hfull

/-- **Fiedler's determinant inequality**: for positive semidefinite matrices
`A, B : Matrix (Fin n) (Fin n) 𝕜`, `∏ t, (λ_t(A) + λ_t(B)) ≤ RCLike.re (A + B).det`. -/
theorem PosSemidef.prod_eigenvalues₀_add_le_re_det {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (∏ t : Fin (Fintype.card (Fin n)),
        (hA.isHermitian.eigenvalues₀ t + hB.isHermitian.eigenvalues₀ t)) ≤
      RCLike.re (A + B).det := by
  have h := PosSemidef.fiedler_prod_rev_eigenvalues₀_add (le_refl n) hA hB
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    Fin.revPerm.trans (finCongr (Fintype.card_fin n).symm)
  have heqL : (∏ t : Fin n,
        (hA.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simp) t)) +
          hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simp) t)))) =
      ∏ t : Fin (Fintype.card (Fin n)),
        (hA.isHermitian.eigenvalues₀ t + hB.isHermitian.eigenvalues₀ t) :=
    Fintype.prod_equiv e _ _ fun t ↦ by
      dsimp only [e, Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply]
      congr 2 <;> exact Fin.ext (by simp)
  have heqR : (∏ t : Fin n,
        (hA.add hB).isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simp) t))) =
      ∏ t : Fin (Fintype.card (Fin n)), (hA.add hB).isHermitian.eigenvalues₀ t :=
    Fintype.prod_equiv e _ _ fun t ↦ by
      dsimp only [e, Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply]
      congr 1; exact Fin.ext (by simp)
  rw [heqL, heqR, ← re_det_eq_prod_eigenvalues₀ (hA.add hB).isHermitian] at h
  exact h

/-- Fiedler's trailing eigenvalue product inequality on an arbitrary finite index type `ι`. -/
theorem PosSemidef.fiedler_prod_rev_eigenvalues₀_add_of_fintype {ι : Type*} [Fintype ι]
    [DecidableEq ι] {k : ℕ} (hk : k ≤ Fintype.card ι) {A B : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (∏ t : Fin k, (hA.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE hk t)) +
        hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE hk t)))) ≤
      ∏ t : Fin k, (hA.add hB).isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE hk t)) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let A' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) 𝕜 := A.submatrix e e
  let B' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) 𝕜 := B.submatrix e e
  have hA' : A'.PosSemidef := hA.submatrix e
  have hB' : B'.PosSemidef := hB.submatrix e
  have heig : ∀ {M : Matrix ι ι 𝕜} (hM : M.IsHermitian)
      (hM' : (M.submatrix e e).IsHermitian) (i : Fin (Fintype.card ι)),
      hM'.eigenvalues₀ (i.cast (Fintype.card_fin (Fintype.card ι)).symm) =
        hM.eigenvalues₀ i := by
    intro M hM hM' i
    have hint := Interlaces.submatrix hM e.toEmbedding
    let j : Fin (Fintype.card (Fin (Fintype.card ι))) :=
      i.cast (Fintype.card_fin (Fintype.card ι)).symm
    have h1 := hint.le_eigenvaluesInc j.rev
    have h2 := hint.eigenvaluesInc_le j.rev
    rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvaluesInc_def, Fin.rev_rev] at h1 h2
    have hidx : (Fin.castLE hint.card_le j.rev).rev = i := by
      ext; simp [j, Fintype.card_fin]; have := i.2; omega
    have hidx2 : (⟨j.rev.1 + (Fintype.card ι - Fintype.card (Fin (Fintype.card ι))),
        by simp; have := i.2; omega⟩ : Fin (Fintype.card ι)).rev = i := by
      ext; simp [j, Fintype.card_fin]; have := i.2; omega
    rw [hidx] at h1
    rw [hidx2] at h2
    exact le_antisymm h2 h1
  have hstep := PosSemidef.fiedler_prod_rev_eigenvalues₀_add hk hA' hB'
  have heigAB : ∀ t : Fin k,
      (hA'.add hB').isHermitian.eigenvalues₀
          ((Fin.rev (Fin.castLE hk t)).cast (Fintype.card_fin (Fintype.card ι)).symm) =
        (hA.add hB).isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE hk t)) := by
    intro t
    have hcongr : (hA'.add hB').isHermitian.eigenvalues₀ =
        ((hA.add hB).isHermitian.submatrix e.toEmbedding).eigenvalues₀ := by
      congr 1
    rw [hcongr, heig (hA.add hB).isHermitian ((hA.add hB).isHermitian.submatrix e.toEmbedding)]
  refine (le_trans ?_ hstep).trans ?_
  · refine le_of_eq (Finset.prod_congr rfl fun t _ ↦ ?_)
    rw [← heig hA.isHermitian hA'.isHermitian, ← heig hB.isHermitian hB'.isHermitian]
    congr 2 <;> exact Fin.ext (by simp)
  · refine le_of_eq (Finset.prod_congr rfl fun t _ ↦ ?_)
    rw [← heigAB t]
    congr 1; exact Fin.ext (by simp)

end Fiedler

/-! ### Concrete `Fin 2` Witnesses -/

section WitnessesFinTwo

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma posDef_diagonal_fin_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (diagonal ![(a : 𝕜), (b : 𝕜)]).PosDef :=
  PosDef.diagonal fun i ↦ RCLike.pos_iff.mpr
    ⟨by fin_cases i <;> simpa using ‹_›, by fin_cases i <;> simp⟩

private lemma eigenvalues₀_diagonal_fin_two {a b : ℝ} (hab : b ≤ a)
    (hD : (diagonal ![(a : 𝕜), (b : 𝕜)]).IsHermitian) :
    hD.eigenvalues₀ ⟨0, by simp⟩ = a ∧ hD.eigenvalues₀ ⟨1, by simp⟩ = b := by
  have hanti : Antitone (![a, b] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have heq_diag : diagonal ![(a : 𝕜), (b : 𝕜)] =
      diagonal (fun r : Fin 2 ↦ (![a, b] r : 𝕜)) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hD' : (diagonal (fun r : Fin 2 ↦ (![a, b] r : 𝕜))).IsHermitian := heq_diag ▸ hD
  have hcongr : hD.eigenvalues₀ = hD'.eigenvalues₀ := by congr 1
  rw [hcongr]
  refine ⟨?_, ?_⟩
  · simpa using eigenvalues₀_diagonal_antitone hanti hD' ⟨0, by simp⟩
  · simpa using eigenvalues₀_diagonal_antitone hanti hD' ⟨1, by simp⟩

/-- Concrete non-commuting `Fin 2` witness for `Matrix.PosSemidef.mulEigenvalues₀`:
for `A = diag(1, 4)` and `B = !![16, 12; 12, 13]`, `A * B ≠ B * A`, yet
`hA.mulEigenvalues₀ hB = hB.mulEigenvalues₀ hA = ![64, 4]`. -/
theorem exists_mulEigenvalues₀_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![((1 : ℝ) : 𝕜), ((4 : ℝ) : 𝕜)]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 :=
      Matrix.of ![![((16 : ℝ) : 𝕜), ((12 : ℝ) : 𝕜)], ![((12 : ℝ) : 𝕜), ((13 : ℝ) : 𝕜)]]
    ∃ (hA : A.PosDef) (hB : B.PosDef),
      A * B ≠ B * A ∧
      hA.posSemidef.mulEigenvalues₀ hB.posSemidef = hB.posSemidef.mulEigenvalues₀ hA.posSemidef ∧
      hA.posSemidef.mulEigenvalues₀ hB.posSemidef ⟨0, by simp⟩ = 64 ∧
      hA.posSemidef.mulEigenvalues₀ hB.posSemidef ⟨1, by simp⟩ = 4 := by
  intro A B
  have hA : A.PosDef := posDef_diagonal_fin_two (by norm_num) (by norm_num)
  have hB : B.PosDef := by
    let L : Matrix (Fin 2) (Fin 2) 𝕜 :=
      Matrix.of ![![((4 : ℝ) : 𝕜), ((0 : ℝ) : 𝕜)], ![((3 : ℝ) : 𝕜), ((2 : ℝ) : 𝕜)]]
    have hL_det : L.det ≠ 0 := by
      simp only [L, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      intro h
      have hre := congrArg RCLike.re h
      simp at hre
    have hL_inj : Function.Injective fun v ↦ v ᵥ* L :=
      Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det L).mpr (Ne.isUnit hL_det))
    have hB_eq : B = L * Lᴴ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [B, L, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]; norm_cast)
    have hB' : (L * Lᴴ).PosDef := by
      simpa only [Matrix.mul_one] using
        (PosDef.one (n := Fin 2) (R := 𝕜)).mul_mul_conjTranspose_same hL_inj
    exact hB_eq ▸ hB'
  have hnoncomm : A * B ≠ B * A := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝕜 ↦ RCLike.re (M 0 1)) h
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
  let μ : Fin (Fintype.card (Fin 2)) → ℝ := fun i ↦ if i.1 = 0 then 64 else 4
  have hchar : (CFC.sqrt A * B * CFC.sqrt A).charpoly =
      ∏ i : Fin (Fintype.card (Fin 2)), (Polynomial.X - Polynomial.C (μ i : 𝕜)) := by
    rw [← hA.posSemidef.charpoly_mul_eq_sqrt_mul_mul_sqrt B]
    refine Eq.trans ?_ (Fintype.prod_equiv (finCongr (Fintype.card_fin 2)) _ _ fun _ ↦ rfl).symm
    rw [Fin.prod_univ_two]
    simp only [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two,
      Matrix.sub_apply, Matrix.scalar_apply, diagonal_apply,
      zero_ne_one, one_ne_zero, ↓reduceIte, A, B, μ, RCLike.ofReal_ofNat]
    ring_nf
    ext d
    rcases d with _ | _ | _ | d <;>
      simp [Polynomial.coeff_X_pow, RCLike.ofReal_ofNat]
    all_goals norm_num
  have hanti : Antitone μ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · dsimp [μ]; norm_num
    · exact absurd hij (by decide)
    · exact le_rfl
  have heig := eigenvalues₀_eq_of_charpoly_prod
    (isHermitian_sqrt_mul_mul_sqrt A hB.posSemidef.isHermitian) hanti hchar
  refine ⟨hA, hB, hnoncomm, hA.posSemidef.mulEigenvalues₀_comm hB.posSemidef, ?_, ?_⟩
  · simpa [PosSemidef.mulEigenvalues₀_apply, μ] using congrFun heig ⟨0, by simp⟩
  · simpa [PosSemidef.mulEigenvalues₀_apply, μ] using congrFun heig ⟨1, by simp⟩

/-- Concrete `Fin 2` strict-inequality witness for Fiedler's theorem: for `A = diag(4, 1)` and
`B = diag(1, 4)`, both `k = 1` (`2 < 5`) and `k = 2` (`16 < 25`) are strict. -/
theorem exists_strict_fiedler_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![((4 : ℝ) : 𝕜), ((1 : ℝ) : 𝕜)]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![((1 : ℝ) : 𝕜), ((4 : ℝ) : 𝕜)]
    ∃ (hA : A.PosDef) (hB : B.PosDef),
      (∏ t : Fin 1, (hA.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simp) t)) +
          hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simp) t)))) <
        (∏ t : Fin 1, (hA.posSemidef.add hB.posSemidef).isHermitian.eigenvalues₀
          (Fin.rev (Fin.castLE (by simp) t))) ∧
      (∏ t : Fin 2, (hA.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simp) t)) +
          hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simp) t)))) <
        (∏ t : Fin 2, (hA.posSemidef.add hB.posSemidef).isHermitian.eigenvalues₀
          (Fin.rev (Fin.castLE (by simp) t))) := by
  intro A B
  have hA : A.PosDef := posDef_diagonal_fin_two (by norm_num) (by norm_num)
  have hB : B.PosDef := posDef_diagonal_fin_two (by norm_num) (by norm_num)
  have hAB_eq : A + B = diagonal ![((5 : ℝ) : 𝕜), ((5 : ℝ) : 𝕜)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B] <;> norm_cast
  have hAB_herm : (diagonal ![((5 : ℝ) : 𝕜), ((5 : ℝ) : 𝕜)]).IsHermitian :=
    hAB_eq ▸ (hA.posSemidef.add hB.posSemidef).isHermitian
  have hA01 := eigenvalues₀_diagonal_fin_two (by norm_num) hA.isHermitian
  have hAB01 := eigenvalues₀_diagonal_fin_two (by norm_num) hAB_herm
  let μB : Fin (Fintype.card (Fin 2)) → ℝ := fun i ↦ if i.1 = 0 then 4 else 1
  have hB_char : B.charpoly =
      ∏ i : Fin (Fintype.card (Fin 2)), (Polynomial.X - Polynomial.C (μB i : 𝕜)) := by
    refine Eq.trans ?_ (Fintype.prod_equiv (finCongr (Fintype.card_fin 2)) _ _ fun _ ↦ rfl).symm
    rw [Fin.prod_univ_two]
    simp only [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two,
      Matrix.sub_apply, Matrix.scalar_apply, diagonal_apply,
      zero_ne_one, one_ne_zero, ↓reduceIte, B, μB, RCLike.ofReal_ofNat]
    ring_nf
    ext d
    rcases d with _ | _ | _ | d <;>
      simp [Polynomial.coeff_X_pow, RCLike.ofReal_ofNat]
    norm_num
  have hB_anti : Antitone μB := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · dsimp [μB]; norm_num
    · exact absurd hij (by decide)
    · exact le_rfl
  have hB_eig := eigenvalues₀_eq_of_charpoly_prod hB.isHermitian hB_anti hB_char
  have hB0 : hB.isHermitian.eigenvalues₀ ⟨0, by simp⟩ = 4 := by
    simpa [μB] using congrFun hB_eig ⟨0, by simp⟩
  have hB1 : hB.isHermitian.eigenvalues₀ ⟨1, by simp⟩ = 1 := by
    simpa [μB] using congrFun hB_eig ⟨1, by simp⟩
  have hAB_congr : (hA.posSemidef.add hB.posSemidef).isHermitian.eigenvalues₀ =
      hAB_herm.eigenvalues₀ := by
    congr 1
  refine ⟨hA, hB, ?_, ?_⟩
  · simp only [Fin.prod_univ_one, hAB_congr]
    have hr : (Fin.rev (Fin.castLE (by simp : 1 ≤ Fintype.card (Fin 2)) (0 : Fin 1))) =
        ⟨1, by simp⟩ := Fin.ext (by simp)
    rw [hr, hA01.2, hB1, hAB01.2]
    norm_num
  · simp only [Fin.prod_univ_two, hAB_congr]
    have hr0 : (Fin.rev (Fin.castLE (by simp : 2 ≤ Fintype.card (Fin 2)) (0 : Fin 2))) =
        ⟨1, by simp⟩ := Fin.ext (by simp)
    have hr1 : (Fin.rev (Fin.castLE (by simp : 2 ≤ Fintype.card (Fin 2)) (1 : Fin 2))) =
        ⟨0, by simp⟩ := Fin.ext (by simp)
    rw [hr0, hr1, hA01.1, hA01.2, hB0, hB1, hAB01.1, hAB01.2]
    norm_num

/-- Concrete `Fin 2` equality witness for Fiedler's theorem: for `A = diag(4, 1)` and
`B = diag(3, 2)`, equality holds for both `k = 1` (`1 + 2 = 3`) and `k = 2`
(`(4 + 3) * (1 + 2) = 21`). -/
theorem exists_fiedler_equality_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![((4 : ℝ) : 𝕜), ((1 : ℝ) : 𝕜)]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![((3 : ℝ) : 𝕜), ((2 : ℝ) : 𝕜)]
    ∃ (hA : A.PosDef) (hB : B.PosDef),
      (∏ t : Fin 1, (hA.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simp) t)) +
          hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simp) t)))) =
        (∏ t : Fin 1, (hA.posSemidef.add hB.posSemidef).isHermitian.eigenvalues₀
          (Fin.rev (Fin.castLE (by simp) t))) ∧
      (∏ t : Fin 2, (hA.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simp) t)) +
          hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simp) t)))) =
        (∏ t : Fin 2, (hA.posSemidef.add hB.posSemidef).isHermitian.eigenvalues₀
          (Fin.rev (Fin.castLE (by simp) t))) := by
  intro A B
  have hA : A.PosDef := posDef_diagonal_fin_two (by norm_num) (by norm_num)
  have hB : B.PosDef := posDef_diagonal_fin_two (by norm_num) (by norm_num)
  have hAB_eq : A + B = diagonal ![((7 : ℝ) : 𝕜), ((3 : ℝ) : 𝕜)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B] <;> norm_cast
  have hAB_herm : (diagonal ![((7 : ℝ) : 𝕜), ((3 : ℝ) : 𝕜)]).IsHermitian :=
    hAB_eq ▸ (hA.posSemidef.add hB.posSemidef).isHermitian
  have hA01 := eigenvalues₀_diagonal_fin_two (by norm_num) hA.isHermitian
  have hB01 := eigenvalues₀_diagonal_fin_two (by norm_num) hB.isHermitian
  have hAB01 := eigenvalues₀_diagonal_fin_two (by norm_num) hAB_herm
  have hAB_congr : (hA.posSemidef.add hB.posSemidef).isHermitian.eigenvalues₀ =
      hAB_herm.eigenvalues₀ := by
    congr 1
  refine ⟨hA, hB, ?_, ?_⟩
  · simp only [Fin.prod_univ_one, hAB_congr]
    have hr : (Fin.rev (Fin.castLE (by simp : 1 ≤ Fintype.card (Fin 2)) (0 : Fin 1))) =
        ⟨1, by simp⟩ := Fin.ext (by simp)
    rw [hr, hA01.2, hB01.2, hAB01.2]
    norm_num
  · simp only [Fin.prod_univ_two, hAB_congr]
    have hr0 : (Fin.rev (Fin.castLE (by simp : 2 ≤ Fintype.card (Fin 2)) (0 : Fin 2))) =
        ⟨1, by simp⟩ := Fin.ext (by simp)
    have hr1 : (Fin.rev (Fin.castLE (by simp : 2 ≤ Fintype.card (Fin 2)) (1 : Fin 2))) =
        ⟨0, by simp⟩ := Fin.ext (by simp)
    rw [hr0, hr1, hA01.1, hA01.2, hB01.1, hB01.2, hAB01.1, hAB01.2]
    norm_num

end WitnessesFinTwo

/-! ### Lidskiĭ–Wang–Zhang Subsequence Product Eigenvalue Inequalities -/

section LidskiiWangZhang

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma re_det_conjTranspose_mul_mul_le_prod_eigenvalues₀ {n k : ℕ} (hk : k ≤ n)
    {B : Matrix (Fin n) (Fin n) 𝕜} (hB : B.PosSemidef)
    {Q : Matrix (Fin n) (Fin k) 𝕜} (hQ : Qᴴ * Q = 1) :
    RCLike.re (Qᴴ * B * Q).det ≤
      ∏ t : Fin k, hB.isHermitian.eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm (Fin.castLE hk t)) := by
  have hint := Interlaces.conjTranspose_mul_mul hB.isHermitian hQ
  let hC := isHermitian_conjTranspose_mul_mul Q hB.isHermitian
  have hterm : ∀ j : Fin (Fintype.card (Fin k)),
      hC.eigenvalues₀ j ≤
        hB.isHermitian.eigenvalues₀ (Fin.castLE hint.card_le j) := by
    intro j
    have h1 := hint.eigenvaluesInc_le j.rev
    rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvaluesInc_def, Fin.rev_rev] at h1
    refine h1.trans (le_of_eq (congrArg hB.isHermitian.eigenvalues₀ (Fin.ext ?_)))
    simp only [Fin.val_rev, Fin.val_castLE, Fintype.card_fin]
    have hj := j.2
    simp only [Fintype.card_fin] at hj
    omega
  rw [re_det_eq_prod_eigenvalues₀ hC]
  let e : Fin k ≃ Fin (Fintype.card (Fin k)) := (finCongr (Fintype.card_fin k)).symm
  rw [← Fintype.prod_equiv e _ _ fun _ ↦ rfl]
  refine Finset.induction_on Finset.univ (by simp) fun a s ha ihs ↦ ?_
  simp only [Finset.prod_insert ha]
  exact mul_le_mul
    ((hterm (e a)).trans (le_of_eq (congrArg hB.isHermitian.eigenvalues₀ (Fin.ext (by simp [e])))))
    ihs
    (Finset.prod_nonneg fun t _ ↦ (hB.conjTranspose_mul_mul_same Q).eigenvalues₀_nonneg _)
    (hB.eigenvalues₀_nonneg _)

private lemma polar_det_factorization {n k : ℕ} {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosDef) {U : Matrix (Fin n) (Fin k) 𝕜} (hU : Uᴴ * U = 1) :
    ∃ Q : Matrix (Fin n) (Fin k) 𝕜,
      Qᴴ * Q = 1 ∧
      RCLike.re (Uᴴ * (CFC.sqrt A * B * CFC.sqrt A) * U).det =
        RCLike.re (Uᴴ * A * U).det * RCLike.re (Qᴴ * B * Q).det := by
  have hS_psd : (CFC.sqrt A).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hS_herm : (CFC.sqrt A)ᴴ = CFC.sqrt A := hS_psd.isHermitian.eq
  have hS_unit : IsUnit (CFC.sqrt A) := by
    rw [CFC.sqrt_eq_rpow]
    refine ⟨⟨A ^ ((1 : ℝ) / 2), A ^ (-((1 : ℝ) / 2)), ?_, ?_⟩, rfl⟩
    · rw [← CFC.rpow_add hA.isUnit, add_neg_cancel, CFC.rpow_zero A hA.posSemidef.nonneg]
    · rw [← CFC.rpow_add hA.isUnit, neg_add_cancel, CFC.rpow_zero A hA.posSemidef.nonneg]
  let W : Matrix (Fin n) (Fin k) 𝕜 := CFC.sqrt A * U
  have hWW : Wᴴ * W = Uᴴ * A * U := by
    calc Wᴴ * W = Uᴴ * ((CFC.sqrt A)ᴴ * CFC.sqrt A) * U := by
          simp only [W, conjTranspose_mul, Matrix.mul_assoc]
      _ = Uᴴ * (CFC.sqrt A * CFC.sqrt A) * U := by rw [hS_herm]
      _ = Uᴴ * A * U := by rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  have hWBW : Wᴴ * B * W = Uᴴ * (CFC.sqrt A * B * CFC.sqrt A) * U := by
    calc Wᴴ * B * W = Uᴴ * ((CFC.sqrt A)ᴴ * B * CFC.sqrt A) * U := by
          simp only [W, conjTranspose_mul, Matrix.mul_assoc]
      _ = Uᴴ * (CFC.sqrt A * B * CFC.sqrt A) * U := by rw [hS_herm]
  let G : Matrix (Fin k) (Fin k) 𝕜 := Wᴴ * W
  have hW_inj : Function.Injective W.mulVec := by
    intro v₁ v₂ h
    have hU_inj : Function.Injective U.mulVec := by
      intro u₁ u₂ hu
      have h1 : (Uᴴ * U) *ᵥ u₁ = (Uᴴ * U) *ᵥ u₂ := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu]
      simpa only [hU, Matrix.one_mulVec] using h1
    apply hU_inj
    apply Matrix.mulVec_injective_of_isUnit hS_unit
    simpa only [W, Matrix.mulVec_mulVec] using h
  have hG : G.PosDef := by
    simpa only [G, Matrix.mul_one] using
      (PosDef.one (n := Fin n) (R := 𝕜)).conjTranspose_mul_mul_same hW_inj
  let R : Matrix (Fin k) (Fin k) 𝕜 := CFC.sqrt G
  have hR_psd : R.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  have hR_herm : Rᴴ = R := hR_psd.isHermitian.eq
  have hRR : R * R = G := CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  have hR_unit : IsUnit R := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : R.det * R.det = G.det := by rw [← Matrix.det_mul, hRR]
    have hG_det : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
    rw [← hdet] at hG_det
    exact isUnit_of_mul_isUnit_left hG_det
  let Q : Matrix (Fin n) (Fin k) 𝕜 := W * R⁻¹
  have hR_inv_herm : (R⁻¹)ᴴ = R⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hR_herm]
  have hR1 : R * R⁻¹ = 1 :=
    Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hR_unit)
  have hR2 : R⁻¹ * R = 1 :=
    Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hR_unit)
  have hQQ : Qᴴ * Q = 1 := by
    calc Qᴴ * Q = (R⁻¹)ᴴ * (Wᴴ * W) * R⁻¹ := by
          simp only [Q, conjTranspose_mul, Matrix.mul_assoc]
      _ = R⁻¹ * (R * R) * R⁻¹ := by rw [hR_inv_herm, show Wᴴ * W = G from rfl, ← hRR]
      _ = (R⁻¹ * R) * (R * R⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hR2, hR1, Matrix.mul_one]
  have hconj : R * (Qᴴ * B * Q) * R = Uᴴ * (CFC.sqrt A * B * CFC.sqrt A) * U := by
    calc R * (Qᴴ * B * Q) * R
        = (R * (R⁻¹)ᴴ) * (Wᴴ * B * W) * (R⁻¹ * R) := by
            simp only [Q, conjTranspose_mul, Matrix.mul_assoc]
      _ = (R * R⁻¹) * (Wᴴ * B * W) * (R⁻¹ * R) := by rw [hR_inv_herm]
      _ = Uᴴ * (CFC.sqrt A * B * CFC.sqrt A) * U := by
            rw [hR1, hR2, Matrix.one_mul, Matrix.mul_one, hWBW]
  refine ⟨Q, hQQ, ?_⟩
  have hdet1 : (Uᴴ * (CFC.sqrt A * B * CFC.sqrt A) * U).det =
      (Uᴴ * A * U).det * (Qᴴ * B * Q).det := by
    rw [← hconj, Matrix.det_mul, Matrix.det_mul, mul_comm (R.det * _), ← mul_assoc,
      ← Matrix.det_mul, hRR]
    dsimp only [G]
    rw [hWW]
  have hG_im : RCLike.im (Uᴴ * A * U).det = 0 := by
    rw [(hA.posSemidef.conjTranspose_mul_mul_same U).isHermitian.det_eq_prod_eigenvalues,
      ← RCLike.ofReal_prod, RCLike.ofReal_im]
  rw [hdet1, RCLike.mul_re, hG_im, zero_mul, sub_zero]

/-- **Lidskiĭ–Wang–Zhang upper product inequality (positive definite case)**: for positive
definite matrices `A, B : Matrix (Fin n) (Fin n) 𝕜` and any strictly increasing index map
`I : Fin k ↪o Fin n`, the product of the selected eigenvalues of `A * B` at indices `I t` is at
most `(∏ t, λ_{I t}(A)) * (∏ t, λ_t(B))`. -/
theorem PosDef.prod_mulEigenvalues₀_le {n k : ℕ} {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) (I : Fin k ↪o Fin n) :
    (∏ t : Fin k, (hA.posSemidef.mulEigenvalues₀ hB.posSemidef)
        (Fin.cast (Fintype.card_fin n).symm (I t))) ≤
      (∏ t : Fin k, hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t))) *
        ∏ t : Fin k, hB.isHermitian.eigenvalues₀
          (Fin.cast (Fintype.card_fin n).symm
            (Fin.castLE (by simpa using Fintype.card_le_of_injective I I.injective) t)) := by
  have hk : k ≤ n := by simpa using Fintype.card_le_of_injective I I.injective
  have hS : (CFC.sqrt A).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  let M : Matrix (Fin n) (Fin n) 𝕜 := CFC.sqrt A * B * CFC.sqrt A
  have hM : M.PosSemidef := by
    simpa only [M, hS.eq] using hB.posSemidef.mul_mul_conjTranspose_same (CFC.sqrt A)
  have hcongr : (hA.posSemidef.mulEigenvalues₀ hB.posSemidef) = hM.isHermitian.eigenvalues₀ := rfl
  rw [hcongr, hM.prod_eigenvalues₀_eq_sSup_sInf_det I]
  let innerSet (S : Fin k → Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))) : Set ℝ :=
    {r : ℝ | ∃ x : Fin k → EuclideanSpace 𝕜 (Fin n),
      Orthonormal 𝕜 x ∧ (∀ t : Fin k, x t ∈ S t) ∧
      RCLike.re ((orthonormalFrameMatrix x)ᴴ * M * orthonormalFrameMatrix x).det = r}
  let outerSet : Set ℝ :=
    {v : ℝ | ∃ S : Fin k → Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)),
      Monotone S ∧ (∀ t : Fin k, Module.finrank 𝕜 (S t) = (I t).1 + 1) ∧ sInf (innerSet S) = v}
  have houter_ne : outerSet.Nonempty := by
    obtain ⟨S₀, _, hS₀_mono, hS₀_dim, _, _, _⟩ :=
      hM.exists_spectralFlag_eq_prod_eigenvalues₀ I
    exact ⟨sInf (innerSet S₀), S₀, hS₀_mono, hS₀_dim, rfl⟩
  refine csSup_le houter_ne ?_
  rintro _ ⟨S, hSmono, hSdim, rfl⟩
  obtain ⟨x, hx, hxS, hxdet⟩ :=
    hA.posSemidef.exists_orthonormal_det_le_prod_eigenvalues₀ I S hSmono hSdim
  let U : Matrix (Fin n) (Fin k) 𝕜 := orthonormalFrameMatrix x
  have hU : Uᴴ * U = 1 :=
    (orthonormal_iff_conjTranspose_orthonormalFrameMatrix_mul_self x).mp hx
  obtain ⟨Q, hQ, hdet_fac⟩ := polar_det_factorization (B := B) hA hU
  have hB_det : RCLike.re (Qᴴ * B * Q).det ≤
      ∏ t : Fin k, hB.isHermitian.eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm (Fin.castLE hk t)) :=
    re_det_conjTranspose_mul_mul_le_prod_eigenvalues₀ hk hB.posSemidef hQ
  have hbdd : BddBelow (innerSet S) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, _, _, rfl⟩
    have hP := hM.conjTranspose_mul_mul_same (orthonormalFrameMatrix y)
    rw [re_det_eq_prod_eigenvalues₀ hP.isHermitian]
    exact Finset.prod_nonneg fun _ _ ↦ hP.eigenvalues₀_nonneg _
  refine (csInf_le hbdd ⟨x, hx, hxS, rfl⟩).trans ?_
  change RCLike.re (Uᴴ * M * U).det ≤ _
  rw [hdet_fac]
  have hQBQ_nonneg : 0 ≤ RCLike.re (Qᴴ * B * Q).det := by
    have hP := hB.posSemidef.conjTranspose_mul_mul_same Q
    rw [re_det_eq_prod_eigenvalues₀ hP.isHermitian]
    exact Finset.prod_nonneg fun _ _ ↦ hP.eigenvalues₀_nonneg _
  exact mul_le_mul hxdet hB_det hQBQ_nonneg
    (Finset.prod_nonneg fun t _ ↦ hA.posSemidef.eigenvalues₀_nonneg _)

/-- **Lidskiĭ–Wang–Zhang lower product inequality (positive definite case)**: for positive
definite matrices `A, B : Matrix (Fin n) (Fin n) 𝕜` and any strictly increasing index map
`I : Fin k ↪o Fin n`, `(∏ t, λ_{I t}(A)) * (∏ t, λ_{n - 1 - t}(B))` is at most the product of
the selected eigenvalues of `A * B` at indices `I t`. -/
theorem PosDef.le_prod_mulEigenvalues₀ {n k : ℕ} {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) (I : Fin k ↪o Fin n) :
    (∏ t : Fin k, hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t))) *
        (∏ t : Fin k, hB.isHermitian.eigenvalues₀
          (Fin.rev (Fin.castLE (by simpa using Fintype.card_le_of_injective I I.injective) t))) ≤
      ∏ t : Fin k, (hA.posSemidef.mulEigenvalues₀ hB.posSemidef)
        (Fin.cast (Fintype.card_fin n).symm (I t)) := by
  have hk : k ≤ n := by simpa using Fintype.card_le_of_injective I I.injective
  let I' : Fin k ↪o Fin n :=
    OrderEmbedding.ofStrictMono (fun t ↦ (I t.rev).rev) fun s t hst ↦
      Fin.rev_lt_rev.mpr (I.strictMono (Fin.rev_lt_rev.mpr hst))
  have hup := PosDef.prod_mulEigenvalues₀_le hA.inv hB.inv I'
  have hS_psd : (CFC.sqrt A).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hS_unit : IsUnit (CFC.sqrt A) := by
    rw [CFC.sqrt_eq_rpow]
    refine ⟨⟨A ^ ((1 : ℝ) / 2), A ^ (-((1 : ℝ) / 2)), ?_, ?_⟩, rfl⟩
    · rw [← CFC.rpow_add hA.isUnit, add_neg_cancel, CFC.rpow_zero A hA.posSemidef.nonneg]
    · rw [← CFC.rpow_add hA.isUnit, neg_add_cancel, CFC.rpow_zero A hA.posSemidef.nonneg]
  have hM_pd : (CFC.sqrt A * B * CFC.sqrt A).PosDef := by
    have heq : CFC.sqrt A * B * CFC.sqrt A = (CFC.sqrt A)ᴴ * B * CFC.sqrt A := by
      simp [hS_psd.isHermitian.eq]
    rw [heq]
    exact hB.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hS_unit)
  have hrev_idx : ∀ t : Fin k,
      (Fin.cast (Fintype.card_fin n).symm (I' t)).rev =
        Fin.cast (Fintype.card_fin n).symm (I t.rev) := fun t ↦ by
    have h1 : I' t = (I t.rev).rev := rfl
    rw [h1, ← Fin.cast_rev, Fin.rev_rev]
  have hrev_idxB : ∀ t : Fin k,
      (Fin.cast (Fintype.card_fin n).symm
          (Fin.castLE (by simpa using Fintype.card_le_of_injective I' I'.injective) t)).rev =
        Fin.rev (Fin.castLE (by simpa using hk) t) := fun t ↦
    Fin.ext (by simp [Fintype.card_fin])
  have hL_eq : (∏ t : Fin k, (hA.inv.posSemidef.mulEigenvalues₀ hB.inv.posSemidef)
        (Fin.cast (Fintype.card_fin n).symm (I' t))) =
      (∏ t : Fin k, (hA.posSemidef.mulEigenvalues₀ hB.posSemidef)
        (Fin.cast (Fintype.card_fin n).symm (I t)))⁻¹ := by
    simp_rw [PosDef.mulEigenvalues₀_inv hA hB, hrev_idx, Finset.prod_inv_distrib]
    congr 1
    exact Fintype.prod_equiv Fin.revPerm _ _ fun _ ↦ rfl
  have hR1_eq : (∏ t : Fin k, hA.inv.isHermitian.eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm (I' t))) =
      (∏ t : Fin k, hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t)))⁻¹ := by
    simp_rw [hA.eigenvalues₀_inv_eq, hrev_idx, Finset.prod_inv_distrib]
    congr 1
    exact Fintype.prod_equiv Fin.revPerm _ _ fun _ ↦ rfl
  have hR2_eq : (∏ t : Fin k, hB.inv.isHermitian.eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm
          (Fin.castLE (by simpa using Fintype.card_le_of_injective I' I'.injective) t))) =
      (∏ t : Fin k,
        hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t)))⁻¹ := by
    simp_rw [hB.eigenvalues₀_inv_eq, hrev_idxB, Finset.prod_inv_distrib]
  rw [hL_eq, hR1_eq, hR2_eq, ← mul_inv] at hup
  have hpos_L : 0 < (∏ t : Fin k, hA.isHermitian.eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm (I t))) *
      (∏ t : Fin k, hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t))) :=
    mul_pos
      (Finset.prod_pos fun t _ ↦ by
        rw [← hA.isHermitian.eigenvalues_apply_equivOfCardEq]
        exact hA.eigenvalues_pos _)
      (Finset.prod_pos fun t _ ↦ by
        rw [← hB.isHermitian.eigenvalues_apply_equivOfCardEq]
        exact hB.eigenvalues_pos _)
  have hpos_R : 0 < ∏ t : Fin k, (hA.posSemidef.mulEigenvalues₀ hB.posSemidef)
      (Fin.cast (Fintype.card_fin n).symm (I t)) :=
    Finset.prod_pos fun t _ ↦ by
      rw [PosSemidef.mulEigenvalues₀_apply, ← hM_pd.isHermitian.eigenvalues_apply_equivOfCardEq]
      exact hM_pd.eigenvalues_pos _
  exact (inv_le_inv₀ hpos_R hpos_L).mp hup

private lemma posDef_add_inv_nat_smul_one {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) (m : ℕ) :
    (A + (((m + 1 : ℝ))⁻¹ : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)).PosDef := by
  have hε : 0 < ((m + 1 : ℝ))⁻¹ := by positivity
  have hE : (diagonal fun _ : Fin n ↦ (((m + 1 : ℝ))⁻¹ : 𝕜)).PosDef :=
    PosDef.diagonal fun _ ↦
      RCLike.pos_iff.mpr ⟨by rw [← RCLike.ofReal_inv, RCLike.ofReal_re]; exact hε,
        by rw [← RCLike.ofReal_inv]; exact RCLike.ofReal_im _⟩
  have heq : diagonal (fun _ : Fin n ↦ (((m + 1 : ℝ))⁻¹ : 𝕜)) =
      (((m + 1 : ℝ))⁻¹ : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [add_comm]
  exact (heq ▸ hE).add_posSemidef hA

private lemma tendsto_add_inv_nat_smul_one_raw {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) :
    Tendsto
      (fun m : ℕ ↦ A + (((m + 1 : ℝ))⁻¹ : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜))
      atTop (𝓝 A) := by
  have h0 : Tendsto (fun m : ℕ ↦ ((1 : ℝ) / ((m : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun m : ℕ ↦ (((m + 1 : ℝ))⁻¹ : 𝕜)) atTop (𝓝 (0 : 𝕜)) := by
    simpa [Function.comp_def, one_div] using
      ((RCLike.continuous_ofReal (K := 𝕜)).tendsto 0).comp h0
  simpa using (tendsto_const_nhds (x := A)).add
    (h1.smul (tendsto_const_nhds (x := (1 : Matrix (Fin n) (Fin n) 𝕜))))

private lemma tendsto_add_inv_nat_smul_one_psd {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) :
    Tendsto
      (fun m : ℕ ↦ (⟨A + (((m + 1 : ℝ))⁻¹ : 𝕜) • 1,
        (posDef_add_inv_nat_smul_one hA m).posSemidef⟩ :
          {M : Matrix (Fin n) (Fin n) 𝕜 // M.PosSemidef}))
      atTop (𝓝 ⟨A, hA⟩) :=
  tendsto_subtype_rng.mpr (tendsto_add_inv_nat_smul_one_raw A)

private lemma tendsto_add_inv_nat_smul_one_herm {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) :
    Tendsto
      (fun m : ℕ ↦ (⟨A + (((m + 1 : ℝ))⁻¹ : 𝕜) • 1,
        (posDef_add_inv_nat_smul_one hA m).isHermitian⟩ :
          {M : Matrix (Fin n) (Fin n) 𝕜 // M.IsHermitian}))
      atTop (𝓝 ⟨A, hA.isHermitian⟩) :=
  tendsto_subtype_rng.mpr (tendsto_add_inv_nat_smul_one_raw A)

private lemma tendsto_prod_mulEigenvalues₀_right {n k : ℕ} {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (J : Fin k → Fin (Fintype.card (Fin n))) :
    Tendsto
      (fun q : ℕ ↦ ∏ t : Fin k, (hA.mulEigenvalues₀
        (posDef_add_inv_nat_smul_one hB q).posSemidef) (J t))
      atTop (𝓝 (∏ t : Fin k, (hA.mulEigenvalues₀ hB) (J t))) := by
  refine Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ ?_
  simp only [Finset.prod_insert ha]
  exact (((continuous_apply (J a)).comp hA.continuous_mulEigenvalues₀_right |>.tendsto _).comp
    (tendsto_add_inv_nat_smul_one_psd hB)).mul ih

private lemma tendsto_prod_mulEigenvalues₀_left {n k : ℕ} {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (J : Fin k → Fin (Fintype.card (Fin n))) :
    Tendsto
      (fun p : ℕ ↦ ∏ t : Fin k, ((posDef_add_inv_nat_smul_one hA p).posSemidef.mulEigenvalues₀
        hB) (J t))
      atTop (𝓝 (∏ t : Fin k, (hA.mulEigenvalues₀ hB) (J t))) := by
  refine Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ ?_
  simp only [Finset.prod_insert ha]
  exact (((continuous_apply (J a)).comp hB.continuous_mulEigenvalues₀_left |>.tendsto _).comp
    (tendsto_add_inv_nat_smul_one_psd hA)).mul ih

private lemma tendsto_prod_eigenvalues₀ {n k : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) (J : Fin k → Fin (Fintype.card (Fin n))) :
    Tendsto
      (fun m : ℕ ↦ ∏ t : Fin k, (posDef_add_inv_nat_smul_one hA m).isHermitian.eigenvalues₀
        (J t))
      atTop (𝓝 (∏ t : Fin k, hA.isHermitian.eigenvalues₀ (J t))) := by
  refine Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ ?_
  simp only [Finset.prod_insert ha]
  exact (((continuous_apply (J a)).comp Matrix.continuous_eigenvalues₀ |>.tendsto _).comp
    (tendsto_add_inv_nat_smul_one_herm hA)).mul ih

/-- **Lidskiĭ–Wang–Zhang upper product inequality (positive semidefinite case)**: for positive
semidefinite matrices `A, B : Matrix (Fin n) (Fin n) 𝕜` and any strictly increasing index map
`I : Fin k ↪o Fin n`, `(∏ t, λ_{I t}(A · B)) ≤ (∏ t, λ_{I t}(A)) * (∏ t, λ_t(B))`. -/
theorem PosSemidef.prod_mulEigenvalues₀_le {n k : ℕ} {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (I : Fin k ↪o Fin n) :
    (∏ t : Fin k, (hA.mulEigenvalues₀ hB) (Fin.cast (Fintype.card_fin n).symm (I t))) ≤
      (∏ t : Fin k, hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t))) *
        ∏ t : Fin k, hB.isHermitian.eigenvalues₀
          (Fin.cast (Fintype.card_fin n).symm
            (Fin.castLE (by simpa using Fintype.card_le_of_injective I I.injective) t)) := by
  let JA : Fin k → Fin (Fintype.card (Fin n)) :=
    fun t ↦ Fin.cast (Fintype.card_fin n).symm (I t)
  let JB : Fin k → Fin (Fintype.card (Fin n)) :=
    fun t ↦ Fin.cast (Fintype.card_fin n).symm
      (Fin.castLE (by simpa using Fintype.card_le_of_injective I I.injective) t)
  have hstep1 (p : ℕ) :
      (∏ t : Fin k, ((posDef_add_inv_nat_smul_one hA p).posSemidef.mulEigenvalues₀ hB) (JA t)) ≤
        (∏ t : Fin k, (posDef_add_inv_nat_smul_one hA p).isHermitian.eigenvalues₀ (JA t)) *
          ∏ t : Fin k, hB.isHermitian.eigenvalues₀ (JB t) :=
    le_of_tendsto_of_tendsto'
      (tendsto_prod_mulEigenvalues₀_right (posDef_add_inv_nat_smul_one hA p).posSemidef hB JA)
      ((tendsto_const_nhds (x := ∏ t : Fin k,
        (posDef_add_inv_nat_smul_one hA p).isHermitian.eigenvalues₀ (JA t))).mul
        (tendsto_prod_eigenvalues₀ hB JB))
      fun q ↦ PosDef.prod_mulEigenvalues₀_le
        (posDef_add_inv_nat_smul_one hA p) (posDef_add_inv_nat_smul_one hB q) I
  exact le_of_tendsto_of_tendsto' (tendsto_prod_mulEigenvalues₀_left hA hB JA)
    ((tendsto_prod_eigenvalues₀ hA JA).mul
      (tendsto_const_nhds (x := ∏ t : Fin k, hB.isHermitian.eigenvalues₀ (JB t)))) hstep1

/-- **Lidskiĭ–Wang–Zhang lower product inequality (positive semidefinite case)**: for positive
semidefinite matrices `A, B : Matrix (Fin n) (Fin n) 𝕜` and any strictly increasing index map
`I : Fin k ↪o Fin n`, `(∏ t, λ_{I t}(A)) * (∏ t, λ_{n - 1 - t}(B)) ≤ (∏ t, λ_{I t}(A · B))`. -/
theorem PosSemidef.le_prod_mulEigenvalues₀ {n k : ℕ} {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (I : Fin k ↪o Fin n) :
    (∏ t : Fin k, hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t))) *
        (∏ t : Fin k, hB.isHermitian.eigenvalues₀
          (Fin.rev (Fin.castLE (by simpa using Fintype.card_le_of_injective I I.injective) t))) ≤
      ∏ t : Fin k, (hA.mulEigenvalues₀ hB) (Fin.cast (Fintype.card_fin n).symm (I t)) := by
  let JA : Fin k → Fin (Fintype.card (Fin n)) :=
    fun t ↦ Fin.cast (Fintype.card_fin n).symm (I t)
  let JB : Fin k → Fin (Fintype.card (Fin n)) :=
    fun t ↦ Fin.rev
      (Fin.castLE (by simpa using Fintype.card_le_of_injective I I.injective) t)
  have hstep1 (p : ℕ) :
      (∏ t : Fin k, (posDef_add_inv_nat_smul_one hA p).isHermitian.eigenvalues₀ (JA t)) *
          (∏ t : Fin k, hB.isHermitian.eigenvalues₀ (JB t)) ≤
        ∏ t : Fin k, ((posDef_add_inv_nat_smul_one hA p).posSemidef.mulEigenvalues₀ hB) (JA t) :=
    le_of_tendsto_of_tendsto'
      ((tendsto_const_nhds (x := ∏ t : Fin k,
        (posDef_add_inv_nat_smul_one hA p).isHermitian.eigenvalues₀ (JA t))).mul
        (tendsto_prod_eigenvalues₀ hB JB))
      (tendsto_prod_mulEigenvalues₀_right (posDef_add_inv_nat_smul_one hA p).posSemidef hB JA)
      fun q ↦ PosDef.le_prod_mulEigenvalues₀
        (posDef_add_inv_nat_smul_one hA p) (posDef_add_inv_nat_smul_one hB q) I
  exact le_of_tendsto_of_tendsto'
    ((tendsto_prod_eigenvalues₀ hA JA).mul
      (tendsto_const_nhds (x := ∏ t : Fin k, hB.isHermitian.eigenvalues₀ (JB t))))
    (tendsto_prod_mulEigenvalues₀_left hA hB JA) hstep1

private lemma eigenvalues₀_fin_two_of_charpoly {M : Matrix (Fin 2) (Fin 2) 𝕜}
    (hM : M.IsHermitian) {a b : ℝ} (hab : b ≤ a)
    (hchar : M.charpoly =
      (Polynomial.X - Polynomial.C (a : 𝕜)) * (Polynomial.X - Polynomial.C (b : 𝕜))) :
    hM.eigenvalues₀ ⟨0, by simp⟩ = a ∧ hM.eigenvalues₀ ⟨1, by simp⟩ = b := by
  let μ : Fin (Fintype.card (Fin 2)) → ℝ := fun i ↦ if i.1 = 0 then a else b
  have hanti : Antitone μ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · dsimp [μ]; exact hab
    · exact absurd hij (by decide)
    · exact le_rfl
  have hchar' : M.charpoly =
      ∏ i : Fin (Fintype.card (Fin 2)), (Polynomial.X - Polynomial.C (μ i : 𝕜)) := by
    rw [hchar]
    refine Eq.trans ?_ (Fintype.prod_equiv (finCongr (Fintype.card_fin 2)) _ _ fun _ ↦ rfl).symm
    rw [Fin.prod_univ_two]
    dsimp [μ]
  have heig := eigenvalues₀_eq_of_charpoly_prod hM hanti hchar'
  exact ⟨by dsimp [μ] at heig; simpa using congrFun heig ⟨0, by simp⟩,
    by dsimp [μ] at heig; simpa using congrFun heig ⟨1, by simp⟩⟩

/-- Concrete `Fin 2` separation witness for the Lidskiĭ–Wang–Zhang inequalities: for
`A = diag(1, 4)` (`λ = (4, 1)`) and `B = !![20, 12; 12, 10]` (`λ = (28, 2)`), one has
`λ(A · B) = (56, 4)`, giving strict separation `4 * 2 = 8 < 56 < 112 = 4 * 28` at index `0` and
`1 * 2 = 2 < 4 < 28 = 1 * 28` at index `1`. -/
theorem exists_lidskii_wang_zhang_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![((1 : ℝ) : 𝕜), ((4 : ℝ) : 𝕜)]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 :=
      Matrix.of ![![((20 : ℝ) : 𝕜), ((12 : ℝ) : 𝕜)], ![((12 : ℝ) : 𝕜), ((10 : ℝ) : 𝕜)]]
    ∃ (hA : A.PosDef) (hB : B.PosDef),
      hA.isHermitian.eigenvalues₀ ⟨0, by simp⟩ * hB.isHermitian.eigenvalues₀ ⟨1, by simp⟩ <
        (hA.posSemidef.mulEigenvalues₀ hB.posSemidef) ⟨0, by simp⟩ ∧
      (hA.posSemidef.mulEigenvalues₀ hB.posSemidef) ⟨0, by simp⟩ <
        hA.isHermitian.eigenvalues₀ ⟨0, by simp⟩ * hB.isHermitian.eigenvalues₀ ⟨0, by simp⟩ ∧
      hA.isHermitian.eigenvalues₀ ⟨1, by simp⟩ * hB.isHermitian.eigenvalues₀ ⟨1, by simp⟩ <
        (hA.posSemidef.mulEigenvalues₀ hB.posSemidef) ⟨1, by simp⟩ ∧
      (hA.posSemidef.mulEigenvalues₀ hB.posSemidef) ⟨1, by simp⟩ <
        hA.isHermitian.eigenvalues₀ ⟨1, by simp⟩ * hB.isHermitian.eigenvalues₀ ⟨0, by simp⟩ := by
  intro A B
  have hA : A.PosDef := posDef_diagonal_fin_two (by norm_num) (by norm_num)
  have hB : B.PosDef := by
    let v : Matrix (Fin 2) (Fin 1) 𝕜 := Matrix.of ![![((4 : ℝ) : 𝕜)], ![((3 : ℝ) : 𝕜)]]
    let D : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![((4 : ℝ) : 𝕜), ((1 : ℝ) : 𝕜)]
    have hv_psd : (v * vᴴ).PosSemidef := by
      simpa only [Matrix.mul_one] using
        (PosSemidef.one (n := Fin 1) (R := 𝕜)).mul_mul_conjTranspose_same v
    have hD_pd : D.PosDef := posDef_diagonal_fin_two (by norm_num) (by norm_num)
    have hB_eq : B = D + v * vᴴ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one]
         simp [B, v, D]
         norm_cast)
    exact hB_eq ▸ hD_pd.add_posSemidef hv_psd
  have hA01 := eigenvalues₀_fin_two_of_charpoly hA.isHermitian (by norm_num : (1 : ℝ) ≤ 4) (by
    simp only [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two,
      Matrix.sub_apply, Matrix.scalar_apply, diagonal_apply,
      zero_ne_one, one_ne_zero, ↓reduceIte, A, RCLike.ofReal_ofNat]
    ring_nf; ext d
    rcases d with _ | _ | _ | d <;>
      simp [Polynomial.coeff_X_pow];
      norm_num)
  have hB01 := eigenvalues₀_fin_two_of_charpoly hB.isHermitian (by norm_num : (2 : ℝ) ≤ 28) (by
    simp only [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two,
      Matrix.sub_apply, Matrix.scalar_apply, diagonal_apply,
      zero_ne_one, one_ne_zero, ↓reduceIte, B, RCLike.ofReal_ofNat]
    ring_nf; ext d
    rcases d with _ | _ | _ | d <;>
      simp [Polynomial.coeff_X_pow] <;>
      norm_num)
  have hAB01 := eigenvalues₀_fin_two_of_charpoly
    (isHermitian_sqrt_mul_mul_sqrt A hB.posSemidef.isHermitian) (by norm_num : (4 : ℝ) ≤ 56) (by
    rw [← hA.posSemidef.charpoly_mul_eq_sqrt_mul_mul_sqrt B]
    simp only [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two,
      Matrix.sub_apply, Matrix.scalar_apply, diagonal_apply,
      zero_ne_one, one_ne_zero, ↓reduceIte, A, B, RCLike.ofReal_ofNat]
    ring_nf; ext d
    rcases d with _ | _ | _ | d <;>
      simp [Polynomial.coeff_X_pow] <;>
      norm_num)
  refine ⟨hA, hB, ?_, ?_, ?_, ?_⟩
  · simp only [PosSemidef.mulEigenvalues₀_apply]; rw [hA01.1, hB01.2, hAB01.1]; norm_num
  · simp only [PosSemidef.mulEigenvalues₀_apply]; rw [hA01.1, hB01.1, hAB01.1]; norm_num
  · simp only [PosSemidef.mulEigenvalues₀_apply]; rw [hA01.2, hB01.2, hAB01.2]; norm_num
  · simp only [PosSemidef.mulEigenvalues₀_apply]; rw [hA01.2, hB01.1, hAB01.2]; norm_num

end LidskiiWangZhang

end Matrix
