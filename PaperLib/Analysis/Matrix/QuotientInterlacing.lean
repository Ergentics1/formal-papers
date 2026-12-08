/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Split Tight Eigenvalue Interlacing and Quotient-Matrix Equitability

This module develops the quotient-matrix interlacing theory for Hermitian and real symmetric
matrices partitioned into nonempty cells (`π : n → k`), together with the split tight interlacing
criterion characterizing when a compressed matrix `B = Uᴴ * A * U` satisfies `A * U = U * B` and
forces a partition to be equitable with constant block row and column sums:

1. **Split tight interlacing (`Matrix.SplitTightlyInterlaces`)**: `|m| ≤ |n|` and a split index
   `k ≤ |m|` such that the bottom `k` ascending eigenvalues of `B` match the bottom `k` ascending
   eigenvalues of `A`, and the top `|m| - k` ascending eigenvalues of `B` match the top `|m| - k`
   ascending eigenvalues of `A` (so `TightlyInterlaces hB hA ↔`
   `∃ k, SplitTightlyInterlaces hB hA k`). Pointwise endpoint matching
   (`∀ i, λᵢ(B) ∈ {λᵢ(A), λ_{i+n-m}(A)}`) does not suffice for `A * U = U * B` (as shown on
   `Fin 3` by `diag ![0, 1, 2]` with compression `I₂`), whereas `SplitTightlyInterlaces` /
   `TightlyInterlaces` is sharp (`eq_mul_of_splitTightlyInterlaces`,
   `eq_mul_of_tightlyInterlaces`).
2. **Quotient matrix and partition isometry (`Matrix.quotientMatrix`, `Matrix.partitionIsometry`)**:
   block-average row-sum matrix of `A` under `π` and the cell-indicator isometry `U` with
   `Uᵀ * U = 1` and `Uᵀ * A * U = symmetrizedEquitableQuotient π (quotientMatrix π A)`.
3. **Quotient interlacing and equitability**: when `π` is surjective, `quotientMatrix π A`
   has real eigenvalues interlacing `A`, and tight / split tight interlacing forces
   `IsEquitablePartition π (quotientMatrix π A) A` as well as constant column sums in every block.
   Specializations to two-part partitions (`k = Fin 2`) yield Haemers's two-block interlacing
   theorem (`λ₁ ≥ μ₁ ≥ λ_{n-1}`, `λ₂ ≥ μ₂ ≥ λₙ`) and equitability under
   `(μ₁, μ₂) ∈ {(λ₁, λ₂), (λ₁, λₙ), (λ_{n-1}, λₙ)}`.
4. **Non-vacuity and sharpness witnesses**: an equitable `C_4` bipartition realizing
   `SplitTightlyInterlaces`, and a `Fin 3` witness showing pointwise endpoint matching does not
   imply `TightlyInterlaces` or force `A * U = U * B`.

## Main declarations

- `Matrix.SplitTightlyInterlaces`, `Matrix.splitTightlyInterlaces_iff`,
  `Matrix.SplitTightlyInterlaces.tightlyInterlaces`,
  `Matrix.tightlyInterlaces_iff_exists_splitTightlyInterlaces`,
  `Matrix.SplitTightlyInterlaces.interlaces`, `Matrix.SplitTightlyInterlaces.neg`,
  `Matrix.mul_subspace_invariant_of_sum_eigenvaluesInc_eq`,
  `Matrix.eq_mul_of_splitTightlyInterlaces`, `Matrix.eq_mul_of_tightlyInterlaces`.
- `Matrix.quotientMatrix`, `Matrix.quotientMatrix_def`, `Matrix.quotientMatrix_apply`,
  `Matrix.partitionIsometry`, `Matrix.partitionIsometry_def`, `Matrix.partitionIsometry_apply`,
  `Matrix.partitionIsometry_transpose_mul_self`,
  `Matrix.partitionIsometry_transpose_mul_mul`,
  `Matrix.isSymm_symmetrizedEquitableQuotient_quotientMatrix`,
  `Matrix.isHermitian_symmetrizedEquitableQuotient_quotientMatrix`,
  `Matrix.charpoly_symmetrizedEquitableQuotient_quotientMatrix`,
  `Matrix.interlaces_symmetrizedEquitableQuotient`,
  `Matrix.isEquitablePartition_of_mul_partitionIsometry`,
  `Matrix.isEquitablePartition_of_splitTightlyInterlaces`,
  `Matrix.isEquitablePartition_of_tightlyInterlaces`,
  `Matrix.block_col_sum_eq_of_isEquitablePartition`.
- `Matrix.interlaces_two_quotientMatrix`,
  `Matrix.isEquitablePartition_fin_two_of_eigenvalues₀_eq`.
- `Matrix.exists_splitTightlyInterlaces_equitable_witness`,
  `Matrix.exists_pointwiseEndpoint_not_eq_mul_witness`.
-/

public section

open scoped Finset InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Split Tight Eigenvalue Interlacing and Invariant Subspaces -/

section SplitTightInterlacing

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Split tight eigenvalue interlacing** at split index `k`: `|m| ≤ |n|`, `k ≤ |m|`, the bottom
`k` ascending eigenvalues of `B` equal those of `A`, and the remaining `|m| - k` ascending
eigenvalues of `B` equal the top `|m| - k` ascending eigenvalues of `A`. -/
@[expose]
def SplitTightlyInterlaces {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    (hB : B.IsHermitian) (hA : A.IsHermitian) (k : ℕ) : Prop :=
  ∃ hcard : Fintype.card m ≤ Fintype.card n,
    k ≤ Fintype.card m ∧
    (∀ i : Fin (Fintype.card m), i.1 < k →
      hB.eigenvaluesInc i = hA.eigenvaluesInc (Fin.castLE hcard i)) ∧
    (∀ i : Fin (Fintype.card m), k ≤ i.1 →
      hB.eigenvaluesInc i =
        hA.eigenvaluesInc ⟨i.1 + (Fintype.card n - Fintype.card m), by omega⟩)

theorem splitTightlyInterlaces_iff {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    (hB : B.IsHermitian) (hA : A.IsHermitian) (k : ℕ) :
    SplitTightlyInterlaces hB hA k ↔
      ∃ hcard : Fintype.card m ≤ Fintype.card n,
        k ≤ Fintype.card m ∧
        (∀ i : Fin (Fintype.card m), i.1 < k →
          hB.eigenvaluesInc i = hA.eigenvaluesInc (Fin.castLE hcard i)) ∧
        (∀ i : Fin (Fintype.card m), k ≤ i.1 →
          hB.eigenvaluesInc i =
            hA.eigenvaluesInc ⟨i.1 + (Fintype.card n - Fintype.card m), by omega⟩) :=
  Iff.rfl

/-- Split tight interlacing at index `k` implies tight interlacing. -/
theorem SplitTightlyInterlaces.tightlyInterlaces {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    {hB : B.IsHermitian} {hA : A.IsHermitian} {k : ℕ}
    (h : SplitTightlyInterlaces hB hA k) : TightlyInterlaces hB hA :=
  let ⟨hcard, hk, hbot, htop⟩ := h
  ⟨hcard, k, hk, hbot, htop⟩

/-- Tight interlacing is equivalent to split tight interlacing at some split index `k`. -/
theorem tightlyInterlaces_iff_exists_splitTightlyInterlaces {B : Matrix m m 𝕜}
    {A : Matrix n n 𝕜} (hB : B.IsHermitian) (hA : A.IsHermitian) :
    TightlyInterlaces hB hA ↔ ∃ k, SplitTightlyInterlaces hB hA k :=
  ⟨fun ⟨hcard, k, hk, hbot, htop⟩ ↦ ⟨k, hcard, hk, hbot, htop⟩,
    fun ⟨_, h⟩ ↦ h.tightlyInterlaces⟩

/-- Split tight interlacing implies eigenvalue interlacing. -/
theorem SplitTightlyInterlaces.interlaces {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    {hB : B.IsHermitian} {hA : A.IsHermitian} {k : ℕ}
    (h : SplitTightlyInterlaces hB hA k) : Interlaces hB hA :=
  h.tightlyInterlaces.interlaces

/-- Negating both matrices reverses the split index of split tight interlacing from `k` to
`|m| - k`. -/
theorem SplitTightlyInterlaces.neg {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    {hB : B.IsHermitian} {hA : A.IsHermitian} {k : ℕ}
    (h : SplitTightlyInterlaces hB hA k) :
    SplitTightlyInterlaces hB.neg hA.neg (Fintype.card m - k) := by
  rcases h with ⟨hcard, hk, hbot, htop⟩
  refine ⟨hcard, Nat.sub_le _ _, fun i hik ↦ ?_, fun i hki ↦ ?_⟩
  · have hrev : k ≤ i.rev.1 := by simp only [Fin.val_rev]; have := i.2; omega
    rw [hB.eigenvaluesInc_neg, hA.eigenvaluesInc_neg, htop i.rev hrev]
    congr 2; ext; simp only [Fin.val_rev, Fin.val_castLE]; have := i.2; omega
  · have hrev : i.rev.1 < k := by simp only [Fin.val_rev]; have := i.2; omega
    rw [hB.eigenvaluesInc_neg, hA.eigenvaluesInc_neg, hbot i.rev hrev]
    congr 2; ext; simp only [Fin.val_rev, Fin.val_castLE]; have := i.2; omega

private lemma proj_orth_eq_zero_and_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {r : ℕ} {w : Fin r → E} (hw : Orthonormal 𝕜 w) (x : E) :
    let p : E := ∑ i : Fin r, ⟪w i, x⟫_𝕜 • w i
    (∀ i : Fin r, ⟪w i, x - p⟫_𝕜 = 0) ∧
      ‖p‖ ^ 2 = ∑ i : Fin r, ‖⟪w i, x⟫_𝕜‖ ^ 2 ∧
      ‖x‖ ^ 2 = ‖p‖ ^ 2 + ‖x - p‖ ^ 2 := by
  intro p
  have hwi : ∀ i j : Fin r, ⟪w i, w j⟫_𝕜 = if i = j then 1 else 0 := orthonormal_iff_ite.mp hw
  have horth : ∀ i : Fin r, ⟪w i, x - p⟫_𝕜 = 0 := fun i ↦ by
    rw [inner_sub_right, inner_sum]
    have hsum : ∑ j : Fin r, ⟪w i, ⟪w j, x⟫_𝕜 • w j⟫_𝕜 = ⟪w i, x⟫_𝕜 := by
      simp only [inner_smul_right, hwi i, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    rw [hsum, sub_self]
  have hp_orth : ⟪p, x - p⟫_𝕜 = 0 := by
    rw [sum_inner]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [inner_smul_left, horth i, mul_zero]
  have hp_norm : ‖p‖ ^ 2 = ∑ i : Fin r, ‖⟪w i, x⟫_𝕜‖ ^ 2 := by
    have hwp : ∀ i : Fin r, ⟪w i, p⟫_𝕜 = ⟪w i, x⟫_𝕜 := fun i ↦ by
      rw [inner_sum]
      simp only [inner_smul_right, hwi i, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    have hp_re : ((‖p‖ ^ 2 : ℝ) : 𝕜) = ((∑ i : Fin r, ‖⟪w i, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
      push_cast
      rw [← inner_self_eq_norm_sq_to_K]
      conv_lhs => rw [show p = ∑ i : Fin r, ⟪w i, x⟫_𝕜 • w i from rfl, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_left, hwp i, RCLike.conj_mul]
    exact RCLike.ofReal_injective hp_re
  have hpyth : ‖x‖ ^ 2 = ‖p‖ ^ 2 + ‖x - p‖ ^ 2 := by
    have hsum := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p (x - p) hp_orth
    rw [add_sub_cancel] at hsum
    simpa only [sq] using hsum
  exact ⟨horth, hp_norm, hpyth⟩

private lemma bessel_and_span_of_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {r : ℕ} {w : Fin r → E} (hw : Orthonormal 𝕜 w) (x : E) :
    (∑ i : Fin r, ‖⟪w i, x⟫_𝕜‖ ^ 2 ≤ ‖x‖ ^ 2) ∧
      (∑ i : Fin r, ‖⟪w i, x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2 → x ∈ Submodule.span 𝕜 (Set.range w)) := by
  obtain ⟨_, hp_norm, hpyth⟩ := proj_orth_eq_zero_and_norm_sq hw x
  refine ⟨by rw [← hp_norm, hpyth]; linarith [sq_nonneg ‖x - ∑ i : Fin r, ⟪w i, x⟫_𝕜 • w i‖],
    fun heq ↦ ?_⟩
  have hxp : ‖x - ∑ i : Fin r, ⟪w i, x⟫_𝕜 • w i‖ ^ 2 = 0 := by linarith
  have hx_eq : x = ∑ i : Fin r, ⟪w i, x⟫_𝕜 • w i :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hxp))
  rw [hx_eq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Sum-extremal invariant subspace lemma**: if `w : Fin r → EuclideanSpace 𝕜 n` is orthonormal
and saturates the sum of the bottom `r` ascending eigenvalues of a Hermitian matrix `A`, i.e.,
`∑ i, Re ⟪A (w i), w i⟫ = ∑ i, λᵢ↑(A)`, then `span (range w)` is `A`-invariant. -/
theorem mul_subspace_invariant_of_sum_eigenvaluesInc_eq {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {r : ℕ} (hr : r ≤ Fintype.card n) {w : Fin r → EuclideanSpace 𝕜 n} (hw : Orthonormal 𝕜 w)
    (hsum : ∑ i : Fin r, RCLike.re ⟪A.toEuclideanLin (w i), w i⟫_𝕜 =
      ∑ i : Fin r, hA.eigenvaluesInc ⟨i.1, lt_of_lt_of_le i.2 hr⟩) :
    ∀ u ∈ Submodule.span 𝕜 (Set.range w),
      A.toEuclideanLin u ∈ Submodule.span 𝕜 (Set.range w) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · intro u hu
    have hbot : Submodule.span 𝕜 (Set.range w) = ⊥ := by
      simp [Set.range_eq_empty]
    rw [hbot] at hu ⊢
    rw [Submodule.mem_bot] at hu
    rw [hu, map_zero]
    exact Submodule.zero_mem _
  · set W := Submodule.span 𝕜 (Set.range w)
    have hT := isSymmetric_toEuclideanLin_iff.mpr hA
    set b := (hT.eigenvectorBasis finrank_euclideanSpace).reindex Fin.revPerm
    set lam : Fin (Fintype.card n) → ℝ := hA.eigenvaluesInc
    have hlam_mono : Monotone lam := hA.eigenvaluesInc_mono
    have hAb : ∀ j, A.toEuclideanLin (b j) = (lam j : 𝕜) • b j := fun j ↦ by
      simp only [b, OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
        hT.apply_eigenvectorBasis finrank_euclideanSpace j.rev, lam, IsHermitian.eigenvaluesInc_def,
        IsHermitian.eigenvalues₀]
    set p : Fin (Fintype.card n) → ℝ := fun j ↦ ∑ i : Fin r, ‖⟪w i, b j⟫_𝕜‖ ^ 2
    have hp_nonneg : ∀ j, 0 ≤ p j := fun j ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hp_le_one : ∀ j, p j ≤ 1 := fun j ↦ by
      have hb := (bessel_and_span_of_orthonormal hw (b j)).1
      rwa [b.orthonormal.norm_eq_one, one_pow] at hb
    have hp_sum : ∑ j : Fin (Fintype.card n), p j = (r : ℝ) := by
      have hswap : ∑ j : Fin (Fintype.card n), p j =
          ∑ i : Fin r, ∑ j : Fin (Fintype.card n), ‖⟪b j, w i⟫_𝕜‖ ^ 2 := by
        simp only [p]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_inner_symm]
      rw [hswap]
      have hnorm : ∀ i : Fin r, ∑ j : Fin (Fintype.card n), ‖⟪b j, w i⟫_𝕜‖ ^ 2 = 1 := fun i ↦ by
        rw [b.sum_sq_norm_inner_right (w i), hw.norm_eq_one i, one_pow]
      simp [hnorm]
    have hspec : ∑ i : Fin r, RCLike.re ⟪A.toEuclideanLin (w i), w i⟫_𝕜 =
        ∑ j : Fin (Fintype.card n), lam j * p j := by
      have hterm : ∀ i : Fin r, RCLike.re ⟪A.toEuclideanLin (w i), w i⟫_𝕜 =
          ∑ j : Fin (Fintype.card n), lam j * ‖⟪b j, w i⟫_𝕜‖ ^ 2 := fun i ↦ by
        have hre := hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace (w i)
        rw [hre]
        refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
        simp only [Fin.revPerm_apply, Fin.rev_rev, lam, IsHermitian.eigenvaluesInc_def,
          IsHermitian.eigenvalues₀, b, OrthonormalBasis.reindex_apply, Fin.revPerm_symm,
          OrthonormalBasis.repr_apply_apply]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [p, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [norm_inner_symm]
    set θ : ℝ := lam ⟨r - 1, by omega⟩
    have hbot_eq : ∑ i : Fin r, lam ⟨i.1, lt_of_lt_of_le i.2 hr⟩ =
        ∑ j : Fin (Fintype.card n), if j.1 < r then lam j else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij (fun i : Fin r ↦ ⟨i.1, lt_of_lt_of_le i.2 hr⟩)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
          rfl⟩)
        (fun _ _ ↦ rfl)
    have hcard_eq : (r : ℝ) = ∑ j : Fin (Fintype.card n), if j.1 < r then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      have hbij : Finset.filter (fun j : Fin (Fintype.card n) ↦ j.1 < r) Finset.univ =
          Finset.map ⟨fun i : Fin r ↦ ⟨i.1, lt_of_lt_of_le i.2 hr⟩,
            fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ by rw [← hi]; exact i.2⟩
      rw [hbij, Finset.card_map, Finset.card_fin]
    have hdiff_zero : ∑ j : Fin (Fintype.card n),
        (if j.1 < r then (θ - lam j) * (1 - p j) else (lam j - θ) * p j) = 0 := by
      have hterm : ∀ j : Fin (Fintype.card n),
          (if j.1 < r then (θ - lam j) * (1 - p j) else (lam j - θ) * p j) =
            (lam j * p j - (if j.1 < r then lam j else 0)) -
              (θ * p j - θ * (if j.1 < r then (1 : ℝ) else 0)) := fun j ↦ by
        by_cases hj : j.1 < r <;> simp only [hj, ↓reduceIte] <;> ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hp_sum, ← hcard_eq, sub_self, ← hspec, hsum,
        hbot_eq, sub_self, sub_zero]
    have hterm_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin (Fintype.card n))),
        0 ≤ (if j.1 < r then (θ - lam j) * (1 - p j) else (lam j - θ) * p j) := fun j _ ↦ by
      by_cases hj : j.1 < r
      · simp only [hj, ↓reduceIte]
        have hle : lam j ≤ θ := hlam_mono (by simp only [Fin.le_def]; omega)
        exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (hp_le_one j))
      · simp only [hj, ↓reduceIte]
        have hle : θ ≤ lam j := hlam_mono (by simp only [Fin.le_def]; omega)
        exact mul_nonneg (sub_nonneg.mpr hle) (hp_nonneg j)
    have hterm_zero : ∀ j : Fin (Fintype.card n),
        (if j.1 < r then (θ - lam j) * (1 - p j) else (lam j - θ) * p j) = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hdiff_zero j (Finset.mem_univ j)
    have hmem_of_lt : ∀ j : Fin (Fintype.card n), lam j < θ → b j ∈ W := fun j hlt ↦ by
      have hjr : j.1 < r := by
        by_contra hge
        have hle : θ ≤ lam j := hlam_mono (by simp only [Fin.le_def]; omega)
        exact hlt.not_ge hle
      have hjz := hterm_zero j
      simp only [hjr, ↓reduceIte, _root_.mul_eq_zero] at hjz
      have hp1 : p j = 1 := by
        rcases hjz with hθ | h1p
        · exact absurd (sub_eq_zero.mp hθ) hlt.ne'
        · linarith
      exact (bessel_and_span_of_orthonormal hw (b j)).2
        (by rw [show ∑ i : Fin r, ‖⟪w i, b j⟫_𝕜‖ ^ 2 = p j from rfl, hp1,
          b.orthonormal.norm_eq_one j, one_pow])
    have horth_of_gt : ∀ j : Fin (Fintype.card n), θ < lam j →
        ∀ u ∈ W, ⟪b j, u⟫_𝕜 = 0 := fun j hgt ↦ by
      have hge : r ≤ j.1 := by
        by_contra hlt
        have hle : lam j ≤ θ := hlam_mono (by simp only [Fin.le_def]; omega)
        exact hgt.not_ge hle
      have hjz := hterm_zero j
      simp only [not_lt.mpr hge, ↓reduceIte, _root_.mul_eq_zero] at hjz
      have hp0 : p j = 0 := hjz.resolve_left (sub_ne_zero.mpr hgt.ne')
      have hwi0 : ∀ i : Fin r, ⟪w i, b j⟫_𝕜 = 0 := fun i ↦ by
        have hsq0 : ‖⟪w i, b j⟫_𝕜‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hp0 i (Finset.mem_univ i)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      intro u hu
      have hu0 : ⟪u, b j⟫_𝕜 = 0 := Submodule.span_induction (fun y hy ↦ by
        rcases hy with ⟨i, rfl⟩
        exact hwi0 i) (inner_zero_left _)
        (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
      rw [← inner_conj_symm, hu0, map_zero]
    intro u hu
    have hu_exp : u = ∑ j : Fin (Fintype.card n), ⟪b j, u⟫_𝕜 • b j :=
      (b.sum_repr' u).symm
    have hAu_sub : A.toEuclideanLin u - (θ : 𝕜) • u =
        ∑ j : Fin (Fintype.card n), (((lam j - θ : ℝ) : 𝕜) * ⟪b j, u⟫_𝕜) • b j := by
      conv_lhs => rw [hu_exp]
      simp only [map_sum, map_smul, hAb, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, smul_smul, ← sub_smul]
      congr 1
      push_cast
      ring
    have hsub_mem : A.toEuclideanLin u - (θ : 𝕜) • u ∈ W := by
      rw [hAu_sub]
      refine Submodule.sum_mem W fun j _ ↦ ?_
      rcases lt_trichotomy (lam j) θ with hlt | heq | hgt
      · exact Submodule.smul_mem W _ (hmem_of_lt j hlt)
      · simp [heq]
      · simp [horth_of_gt j hgt u hu]
    have hadd := W.add_mem hsub_mem (W.smul_mem (θ : 𝕜) hu)
    simpa only [sub_add_cancel] using hadd

omit [DecidableEq n] in
private lemma orthonormal_toEuclideanLin_of_conjTranspose_mul_self
    {U : Matrix n m 𝕜} (hU : Uᴴ * U = 1) :
    ∀ x y : EuclideanSpace 𝕜 m, ⟪U.toEuclideanLin x, U.toEuclideanLin y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  intro x y
  classical
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
  change ⟪x, (toEuclideanLin Uᴴ ∘ₗ toEuclideanLin U) y⟫_𝕜 = ⟪x, y⟫_𝕜
  rw [toEuclideanLin, toEuclideanLin, ← toLpLin_mul_same, hU, toLpLin_one, LinearMap.id_apply]

private lemma toEuclideanLin_inj {p q : Type*} [Fintype q] [DecidableEq q] {M N : Matrix p q 𝕜}
    (h : M.toEuclideanLin = N.toEuclideanLin) : M = N := by
  ext i j
  have hij := congrFun (congrArg (fun f ↦ (f (WithLp.toLp 2 (Pi.single j (1 : 𝕜)))).ofLp) h) i
  simpa [toLpLin_apply, Matrix.mulVec_single_one] using hij

/-- **Split tight interlacing implies `A * U = U * B`**: for a Hermitian matrix `A : Matrix n n 𝕜`,
an isometric matrix `U : Matrix n m 𝕜` (`Uᴴ * U = 1`), and `B = Uᴴ * A * U`, if `B` split-tightly
interlaces `A` at some index `k`, then `A * U = U * B`. -/
theorem eq_mul_of_splitTightlyInterlaces {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {U : Matrix n m 𝕜} (hU : Uᴴ * U = 1) {k : ℕ}
    (hsplit : SplitTightlyInterlaces (isHermitian_conjTranspose_mul_mul U hA) hA k) :
    A * U = U * (Uᴴ * A * U) := by
  set B := Uᴴ * A * U
  have hB : B.IsHermitian := isHermitian_conjTranspose_mul_mul U hA
  have hTB := isSymmetric_toEuclideanLin_iff.mpr hB
  set v := (hTB.eigenvectorBasis finrank_euclideanSpace).reindex Fin.revPerm
  set w : Fin (Fintype.card m) → EuclideanSpace 𝕜 n := fun j ↦ U.toEuclideanLin (v j)
  have hw_orth : Orthonormal 𝕜 w := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [w, orthonormal_toEuclideanLin_of_conjTranspose_mul_self hU]
    exact (orthonormal_iff_ite.mp v.orthonormal) i j
  have hBv : ∀ j, B.toEuclideanLin (v j) = (hB.eigenvaluesInc j : 𝕜) • v j := fun j ↦ by
    simp only [v, OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
      hTB.apply_eigenvectorBasis finrank_euclideanSpace j.rev, IsHermitian.eigenvaluesInc_def,
      IsHermitian.eigenvalues₀]
  have hAw : ∀ j, ⟪A.toEuclideanLin (w j), w j⟫_𝕜 = (hB.eigenvaluesInc j : 𝕜) := fun j ↦ by
    have hinner : ⟪A.toEuclideanLin (U.toEuclideanLin (v j)), U.toEuclideanLin (v j)⟫_𝕜 =
        ⟪B.toEuclideanLin (v j), v j⟫_𝕜 := by
      rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint]
      change ⟪(Uᴴ.toEuclideanLin ∘ₗ A.toEuclideanLin ∘ₗ U.toEuclideanLin) (v j), v j⟫_𝕜 =
        ⟪(Uᴴ * A * U).toEuclideanLin (v j), v j⟫_𝕜
      rw [toEuclideanLin, toEuclideanLin, toEuclideanLin, ← toLpLin_mul_same, ← toLpLin_mul_same,
        ← Matrix.mul_assoc]
    rw [show w j = U.toEuclideanLin (v j) from rfl, hinner, hBv j, inner_smul_left,
      RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K, v.orthonormal.norm_eq_one j]
    simp
  rcases hsplit with ⟨hcard, hk, hbot, htop⟩
  have hsplit_neg := SplitTightlyInterlaces.neg ⟨hcard, hk, hbot, htop⟩
  rcases hsplit_neg with ⟨_, hkm, hbot_neg, _⟩
  let w₁ : Fin k → EuclideanSpace 𝕜 n := fun i ↦ w ⟨i.1, lt_of_lt_of_le i.2 hk⟩
  have hw₁_orth : Orthonormal 𝕜 w₁ := by
    rw [orthonormal_iff_ite]
    intro i j
    simpa only [Fin.ext_iff, w₁] using (orthonormal_iff_ite.mp hw_orth)
      (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin (Fintype.card m))
      (⟨j.1, lt_of_lt_of_le j.2 hk⟩ : Fin (Fintype.card m))
  have hsum₁ : ∑ i : Fin k, RCLike.re ⟪A.toEuclideanLin (w₁ i), w₁ i⟫_𝕜 =
      ∑ i : Fin k, hA.eigenvaluesInc ⟨i.1, lt_of_lt_of_le i.2 (hk.trans hcard)⟩ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [w₁, hAw, RCLike.ofReal_re]
    exact hbot ⟨i.1, lt_of_lt_of_le i.2 hk⟩ i.2
  have hinv₁ := mul_subspace_invariant_of_sum_eigenvaluesInc_eq hA (hk.trans hcard) hw₁_orth hsum₁
  let w₂ : Fin (Fintype.card m - k) → EuclideanSpace 𝕜 n :=
    fun i ↦ w (⟨i.1, lt_of_lt_of_le i.2 hkm⟩ : Fin (Fintype.card m)).rev
  have hw₂_orth : Orthonormal 𝕜 w₂ := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : (⟨i.1, lt_of_lt_of_le i.2 hkm⟩ : Fin (Fintype.card m)).rev =
        (⟨j.1, lt_of_lt_of_le j.2 hkm⟩ : Fin (Fintype.card m)).rev ↔ i = j := by
      rw [Fin.rev_inj]; simp [Fin.ext_iff]
    simpa only [hij, w₂] using (orthonormal_iff_ite.mp hw_orth)
      (⟨i.1, lt_of_lt_of_le i.2 hkm⟩ : Fin (Fintype.card m)).rev
      (⟨j.1, lt_of_lt_of_le j.2 hkm⟩ : Fin (Fintype.card m)).rev
  have hsum₂ : ∑ i : Fin (Fintype.card m - k),
      RCLike.re ⟪(-A).toEuclideanLin (w₂ i), w₂ i⟫_𝕜 =
      ∑ i : Fin (Fintype.card m - k),
        hA.neg.eigenvaluesInc ⟨i.1, lt_of_lt_of_le i.2 (hkm.trans hcard)⟩ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hneg_lin : (-A).toEuclideanLin (w₂ i) = -(A.toEuclideanLin (w₂ i)) := by
      rw [map_neg, LinearMap.neg_apply]
    rw [hneg_lin, inner_neg_left, map_neg]
    simp only [w₂, hAw, RCLike.ofReal_re]
    rw [← hB.eigenvaluesInc_neg ⟨i.1, lt_of_lt_of_le i.2 hkm⟩]
    exact hbot_neg ⟨i.1, lt_of_lt_of_le i.2 hkm⟩ i.2
  have hinv₂ := mul_subspace_invariant_of_sum_eigenvaluesInc_eq hA.neg (hkm.trans hcard)
    hw₂_orth hsum₂
  have hrange_w₁ : Submodule.span 𝕜 (Set.range w₁) ≤ LinearMap.range U.toEuclideanLin :=
    Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ ⟨_, rfl⟩
  have hrange_w₂ : Submodule.span 𝕜 (Set.range w₂) ≤ LinearMap.range U.toEuclideanLin :=
    Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ ⟨_, rfl⟩
  have hAw_mem : ∀ j : Fin (Fintype.card m),
      A.toEuclideanLin (w j) ∈ LinearMap.range U.toEuclideanLin := fun j ↦ by
    by_cases hj : j.1 < k
    · have hjmem : w j ∈ Submodule.span 𝕜 (Set.range w₁) :=
        Submodule.subset_span ⟨⟨j.1, hj⟩, rfl⟩
      exact hrange_w₁ (hinv₁ (w j) hjmem)
    · have hrev_lt : j.rev.1 < Fintype.card m - k := by
        simp only [Fin.val_rev]; have := j.2; omega
      have hjmem : w j ∈ Submodule.span 𝕜 (Set.range w₂) :=
        Submodule.subset_span ⟨⟨j.rev.1, hrev_lt⟩, by
          simp only [w₂]
          congr 1
          ext
          simp only [Fin.val_rev]
          have := j.2
          omega⟩
      have hneg_mem := hinv₂ (w j) hjmem
      have hneg_eq : (-A).toEuclideanLin (w j) = -(A.toEuclideanLin (w j)) := by
        rw [map_neg, LinearMap.neg_apply]
      rw [hneg_eq, Submodule.neg_mem_iff] at hneg_mem
      exact hrange_w₂ hneg_mem
  have hrange_inv : ∀ x : EuclideanSpace 𝕜 m,
      A.toEuclideanLin (U.toEuclideanLin x) ∈ LinearMap.range U.toEuclideanLin := fun x ↦ by
    rw [← v.sum_repr' x, map_sum, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [map_smul, map_smul]
    exact Submodule.smul_mem _ _ (hAw_mem j)
  have hlin : (A * U).toEuclideanLin = (U * B).toEuclideanLin := by
    ext1 x
    obtain ⟨y, hy⟩ := hrange_inv x
    have hy_eq : y = B.toEuclideanLin x := by
      have hleft := congrArg Uᴴ.toEuclideanLin hy
      have hUU : Uᴴ.toEuclideanLin (U.toEuclideanLin y) = y := by
        change (Uᴴ.toEuclideanLin ∘ₗ U.toEuclideanLin) y = y
        rw [toEuclideanLin, toEuclideanLin, ← toLpLin_mul_same, hU, toLpLin_one,
          LinearMap.id_apply]
      rw [hUU] at hleft
      have hcomp :
          Uᴴ.toEuclideanLin (A.toEuclideanLin (U.toEuclideanLin x)) = B.toEuclideanLin x := by
        change (Uᴴ.toEuclideanLin ∘ₗ A.toEuclideanLin ∘ₗ U.toEuclideanLin) x = B.toEuclideanLin x
        rw [toEuclideanLin, toEuclideanLin, toEuclideanLin, ← toLpLin_mul_same, ← toLpLin_mul_same,
          ← Matrix.mul_assoc]
      exact hleft.trans hcomp
    have hL : (A * U).toEuclideanLin x = A.toEuclideanLin (U.toEuclideanLin x) := by
      change (A * U).toEuclideanLin x = (A.toEuclideanLin ∘ₗ U.toEuclideanLin) x
      rw [toEuclideanLin, toEuclideanLin, toLpLin_mul_same]
    have hR : (U * B).toEuclideanLin x = U.toEuclideanLin (B.toEuclideanLin x) := by
      change (U * B).toEuclideanLin x = (U.toEuclideanLin ∘ₗ B.toEuclideanLin) x
      rw [toEuclideanLin, toEuclideanLin, toLpLin_mul_same]
    rw [hL, hR, ← hy, hy_eq]
  exact toEuclideanLin_inj hlin

/-- **Tight interlacing implies `A * U = U * B`**: for a Hermitian matrix `A : Matrix n n 𝕜`,
an isometric matrix `U : Matrix n m 𝕜` (`Uᴴ * U = 1`), and `B = Uᴴ * A * U`, if `B` tightly
interlaces `A`, then `A * U = U * B`. -/
theorem eq_mul_of_tightlyInterlaces {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {U : Matrix n m 𝕜} (hU : Uᴴ * U = 1)
    (htight : TightlyInterlaces (isHermitian_conjTranspose_mul_mul U hA) hA) :
    A * U = U * (Uᴴ * A * U) :=
  let ⟨_, hsplit⟩ := (tightlyInterlaces_iff_exists_splitTightlyInterlaces _ _).mp htight
  eq_mul_of_splitTightlyInterlaces hA hU hsplit

end SplitTightInterlacing

/-! ### 2. Quotient Matrices, Partition Isometries, and Equitability -/

section QuotientMatrix

variable {n k : Type*} [Fintype n] [DecidableEq k]

/-- The **quotient matrix** of `A : Matrix n n ℝ` with respect to a partition `π : n → k`:
`(quotientMatrix π A) a b` is the average row sum `(∑_{π i = a} ∑_{π j = b} A i j) / |π⁻¹(a)|`.
By totalized real division, empty fibers evaluate to `0`. -/
@[expose]
noncomputable def quotientMatrix (π : n → k) (A : Matrix n n ℝ) : Matrix k k ℝ :=
  Matrix.of fun a b ↦
    (∑ i ∈ Finset.univ.filter (fun i ↦ π i = a),
      ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), A i j) /
      ((Finset.univ.filter (fun i ↦ π i = a)).card : ℝ)

/-- Definitional unfolding of `Matrix.quotientMatrix`. -/
theorem quotientMatrix_def (π : n → k) (A : Matrix n n ℝ) :
    quotientMatrix π A = Matrix.of fun a b ↦
      (∑ i ∈ Finset.univ.filter (fun i ↦ π i = a),
        ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), A i j) /
        ((Finset.univ.filter (fun i ↦ π i = a)).card : ℝ) :=
  rfl

@[simp, grind =]
theorem quotientMatrix_apply (π : n → k) (A : Matrix n n ℝ) (a b : k) :
    quotientMatrix π A a b =
      (∑ i ∈ Finset.univ.filter (fun i ↦ π i = a),
        ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), A i j) /
        ((Finset.univ.filter (fun i ↦ π i = a)).card : ℝ) :=
  rfl

/-- The normalized cell-indicator matrix `partitionIsometry π : Matrix n k ℝ` sending column `a`
to `1 / √|π⁻¹(a)|` on `{i | π i = a}` and `0` elsewhere. -/
@[expose]
noncomputable def partitionIsometry (π : n → k) : Matrix n k ℝ :=
  Matrix.of fun i a ↦
    if π i = a then 1 / Real.sqrt ((Finset.univ.filter (fun j ↦ π j = a)).card : ℝ) else 0

/-- Definitional unfolding of `Matrix.partitionIsometry`. -/
theorem partitionIsometry_def (π : n → k) :
    partitionIsometry π = Matrix.of fun i a ↦
      if π i = a then 1 / Real.sqrt ((Finset.univ.filter (fun j ↦ π j = a)).card : ℝ) else 0 :=
  rfl

@[simp, grind =]
theorem partitionIsometry_apply (π : n → k) (i : n) (a : k) :
    partitionIsometry π i a =
      if π i = a then 1 / Real.sqrt ((Finset.univ.filter (fun j ↦ π j = a)).card : ℝ) else 0 :=
  rfl

private lemma fiber_card_pos_of_surjective {π : n → k} (hπ : Function.Surjective π) (a : k) :
    0 < (Finset.univ.filter (fun j : n ↦ π j = a)).card :=
  let ⟨i, hi⟩ := hπ a
  Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- For any surjective partition `π : n → k`, the normalized cell-indicator matrix is an isometry:
`(partitionIsometry π)ᵀ * partitionIsometry π = 1`. -/
theorem partitionIsometry_transpose_mul_self {π : n → k} (hπ : Function.Surjective π) :
    (partitionIsometry π)ᵀ * partitionIsometry π = 1 := by
  ext a b
  rw [Matrix.mul_apply]
  by_cases hab : a = b
  · subst hab
    simp only [transpose_apply, partitionIsometry_apply, one_apply_eq]
    have hpos : (0 : ℝ) < (Finset.univ.filter (fun j : n ↦ π j = a)).card :=
      Nat.cast_pos.mpr (fiber_card_pos_of_surjective hπ a)
    have hterm : ∀ i : n,
        (if π i = a then 1 / Real.sqrt ((Finset.univ.filter (fun j : n ↦ π j = a)).card : ℝ)
          else 0) *
        (if π i = a then 1 / Real.sqrt ((Finset.univ.filter (fun j : n ↦ π j = a)).card : ℝ)
          else 0) =
        if π i = a then 1 / ((Finset.univ.filter (fun j : n ↦ π j = a)).card : ℝ) else 0 :=
      fun i ↦ by
        by_cases hia : π i = a
        · simp only [hia, ↓reduceIte, one_div]
          rw [← mul_inv, Real.mul_self_sqrt hpos.le]
        · simp [hia]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    field_simp [hpos.ne']
  · simp only [transpose_apply, partitionIsometry_apply, Matrix.one_apply_ne hab]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hia : π i = a
    · simp only [hia, hab, ↓reduceIte, mul_zero]
    · simp only [hia, ↓reduceIte, zero_mul]

/-- For any surjective partition `π : n → k`, the compression
`(partitionIsometry π)ᵀ * A * partitionIsometry π` equals
`symmetrizedEquitableQuotient π (quotientMatrix π A)`. -/
theorem partitionIsometry_transpose_mul_mul {π : n → k} (hπ : Function.Surjective π)
    (A : Matrix n n ℝ) :
    (partitionIsometry π)ᵀ * A * partitionIsometry π =
      symmetrizedEquitableQuotient π (quotientMatrix π A) := by
  ext a b
  set ca : ℝ := ((Finset.univ.filter (fun j : n ↦ π j = a)).card : ℝ)
  set cb : ℝ := ((Finset.univ.filter (fun j : n ↦ π j = b)).card : ℝ)
  have hca : 0 < ca := Nat.cast_pos.mpr (fiber_card_pos_of_surjective hπ a)
  have hcb : 0 < cb := Nat.cast_pos.mpr (fiber_card_pos_of_surjective hπ b)
  have hsa : 0 < Real.sqrt ca := Real.sqrt_pos.mpr hca
  have hsb : 0 < Real.sqrt cb := Real.sqrt_pos.mpr hcb
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, transpose_apply, partitionIsometry_apply,
    symmetrizedEquitableQuotient_apply, quotientMatrix_apply]
  change (∑ j : n, (∑ i : n, (if π i = a then 1 / Real.sqrt ca else 0) * A i j) *
      (if π j = b then 1 / Real.sqrt cb else 0)) =
    Real.sqrt ca * ((∑ i ∈ Finset.univ.filter (fun i ↦ π i = a),
      ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), A i j) / ca) / Real.sqrt cb
  have hinner : ∀ j : n,
      (∑ i : n, (if π i = a then 1 / Real.sqrt ca else 0) * A i j) *
        (if π j = b then 1 / Real.sqrt cb else 0) =
      if π j = b then
        (∑ i ∈ Finset.univ.filter (fun i ↦ π i = a), A i j) / (Real.sqrt ca * Real.sqrt cb)
      else 0 := fun j ↦ by
    have hsumi : ∑ i : n, (if π i = a then 1 / Real.sqrt ca else 0) * A i j =
        (∑ i ∈ Finset.univ.filter (fun i ↦ π i = a), A i j) / Real.sqrt ca := by
      have hterm : ∀ i : n, (if π i = a then 1 / Real.sqrt ca else 0) * A i j =
          if π i = a then A i j / Real.sqrt ca else 0 := fun i ↦ by
        split_ifs <;> simp [div_eq_mul_inv, mul_comm]
      simp_rw [hterm, ← Finset.sum_filter, ← Finset.sum_div]
    rw [hsumi]
    split_ifs <;> ring
  simp_rw [hinner, ← Finset.sum_filter, ← Finset.sum_div]
  rw [Finset.sum_comm (f := fun j i ↦ A i j)]
  have hsq : Real.sqrt ca * Real.sqrt ca = ca := Real.mul_self_sqrt hca.le
  set S : ℝ := ∑ i ∈ Finset.univ.filter (fun i ↦ π i = a),
    ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), A i j
  calc S / (Real.sqrt ca * Real.sqrt cb)
      = (Real.sqrt ca * S) / (ca * Real.sqrt cb) := by
        rw [div_eq_div_iff (mul_ne_zero hsa.ne' hsb.ne') (mul_ne_zero hca.ne' hsb.ne')]
        calc S * (ca * Real.sqrt cb) = S * ((Real.sqrt ca * Real.sqrt ca) * Real.sqrt cb) := by
                rw [hsq]
          _ = Real.sqrt ca * S * (Real.sqrt ca * Real.sqrt cb) := by ring
    _ = Real.sqrt ca * (S / ca) / Real.sqrt cb := by ring

/-- For any real symmetric matrix `A`, `symmetrizedEquitableQuotient π (quotientMatrix π A)` is
symmetric (for arbitrary `π : n → k`). -/
theorem isSymm_symmetrizedEquitableQuotient_quotientMatrix (π : n → k) {A : Matrix n n ℝ}
    (hA : A.IsSymm) :
    (symmetrizedEquitableQuotient π (quotientMatrix π A)).IsSymm := by
  ext a b
  simp only [transpose_apply, symmetrizedEquitableQuotient_apply, quotientMatrix_apply]
  set ca : ℝ := ((Finset.univ.filter (fun j : n ↦ π j = a)).card : ℝ)
  set cb : ℝ := ((Finset.univ.filter (fun j : n ↦ π j = b)).card : ℝ)
  set Sab : ℝ := ∑ i ∈ Finset.univ.filter (fun i ↦ π i = a),
    ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), A i j
  set Sba : ℝ := ∑ i ∈ Finset.univ.filter (fun i ↦ π i = b),
    ∑ j ∈ Finset.univ.filter (fun j ↦ π j = a), A i j
  have hsum : Sab = Sba := by
    dsimp [Sab, Sba]
    rw [Finset.sum_comm (f := fun i j ↦ A i j)]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ hA.apply j i
  change Real.sqrt cb * (Sba / cb) / Real.sqrt ca = Real.sqrt ca * (Sab / ca) / Real.sqrt cb
  by_cases ha0 : ca = 0
  · simp [ha0]
  · by_cases hb0 : cb = 0
    · simp [hb0]
    · have hsa : Real.sqrt ca ≠ 0 :=
        (Real.sqrt_pos.mpr (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm ha0))).ne'
      have hsb : Real.sqrt cb ≠ 0 :=
        (Real.sqrt_pos.mpr (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hb0))).ne'
      have hsqa : Real.sqrt ca * Real.sqrt ca = ca := Real.mul_self_sqrt (Nat.cast_nonneg _)
      have hsqb : Real.sqrt cb * Real.sqrt cb = cb := Real.mul_self_sqrt (Nat.cast_nonneg _)
      have hL : Real.sqrt cb * (Sba / cb) / Real.sqrt ca = Sba / (Real.sqrt ca * Real.sqrt cb) := by
        rw [div_eq_div_iff hsa (mul_ne_zero hsa hsb)]
        calc Real.sqrt cb * (Sba / cb) * (Real.sqrt ca * Real.sqrt cb)
            = Sba / cb * (Real.sqrt cb * Real.sqrt cb) * Real.sqrt ca := by ring
          _ = Sba / cb * cb * Real.sqrt ca := by rw [hsqb]
          _ = Sba * Real.sqrt ca := by rw [div_mul_cancel₀ Sba hb0]
      have hR : Real.sqrt ca * (Sab / ca) / Real.sqrt cb = Sab / (Real.sqrt ca * Real.sqrt cb) := by
        rw [div_eq_div_iff hsb (mul_ne_zero hsa hsb)]
        calc Real.sqrt ca * (Sab / ca) * (Real.sqrt ca * Real.sqrt cb)
            = Sab / ca * (Real.sqrt ca * Real.sqrt ca) * Real.sqrt cb := by ring
          _ = Sab / ca * ca * Real.sqrt cb := by rw [hsqa]
          _ = Sab * Real.sqrt cb := by rw [div_mul_cancel₀ Sab ha0]
      rw [hL, hR, hsum]

/-- For any real symmetric matrix `A`, `symmetrizedEquitableQuotient π (quotientMatrix π A)` is
Hermitian. -/
theorem isHermitian_symmetrizedEquitableQuotient_quotientMatrix (π : n → k) {A : Matrix n n ℝ}
    (hA : A.IsHermitian) :
    (symmetrizedEquitableQuotient π (quotientMatrix π A)).IsHermitian :=
  isHermitian_iff_isSymm.mpr
    (isSymm_symmetrizedEquitableQuotient_quotientMatrix π hA.isSymm)

/-- When `π : n → k` is surjective, `symmetrizedEquitableQuotient π (quotientMatrix π A)` has
the same characteristic polynomial as `quotientMatrix π A`. -/
theorem charpoly_symmetrizedEquitableQuotient_quotientMatrix [Fintype k] {π : n → k}
    (hπ : Function.Surjective π) (A : Matrix n n ℝ) :
    (symmetrizedEquitableQuotient π (quotientMatrix π A)).charpoly =
      (quotientMatrix π A).charpoly :=
  charpoly_symmetrizedEquitableQuotient hπ (quotientMatrix π A)

/-- **General quotient-matrix interlacing**: for any real symmetric matrix `A` and surjective
partition `π : n → k`, the symmetrized quotient matrix interlaces `A`. -/
theorem interlaces_symmetrizedEquitableQuotient [DecidableEq n] [Fintype k]
    {π : n → k} (hπ : Function.Surjective π) {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    Interlaces (isHermitian_symmetrizedEquitableQuotient_quotientMatrix π hA) hA := by
  have hinter := Interlaces.conjTranspose_mul_mul hA (partitionIsometry_transpose_mul_self hπ)
  have heq : (partitionIsometry π)ᴴ * A * partitionIsometry π =
      symmetrizedEquitableQuotient π (quotientMatrix π A) := by
    simpa [conjTranspose_eq_transpose_of_trivial] using partitionIsometry_transpose_mul_mul hπ A
  rcases hinter with ⟨hcard, hi⟩
  refine ⟨hcard, fun i ↦ ?_⟩
  have hcongr := IsHermitian.eigenvaluesInc_congr heq
    (isHermitian_conjTranspose_mul_mul (partitionIsometry π) hA)
    (isHermitian_symmetrizedEquitableQuotient_quotientMatrix π hA)
  exact ⟨(hi i).1.trans_eq (congrFun hcongr i), (congrFun hcongr i).symm.trans_le (hi i).2⟩

/-- If `π : n → k` is surjective and `A * U = U * symmetrizedEquitableQuotient π M` for
`U = partitionIsometry π`, then `π` is an equitable partition of `A` with quotient matrix `M`. -/
theorem isEquitablePartition_of_mul_partitionIsometry [Fintype k] {π : n → k}
    (hπ : Function.Surjective π) (M : Matrix k k ℝ) (A : Matrix n n ℝ)
    (hmul : A * partitionIsometry π = partitionIsometry π * symmetrizedEquitableQuotient π M) :
    IsEquitablePartition π M A := by
  intro i b
  have hib := congrFun (congrFun hmul i) b
  simp only [Matrix.mul_apply, partitionIsometry_apply, symmetrizedEquitableQuotient_apply] at hib
  have hca : (0 : ℝ) < (Finset.univ.filter (fun j : n ↦ π j = π i)).card :=
    Nat.cast_pos.mpr (fiber_card_pos_of_surjective hπ (π i))
  have hcb : (0 : ℝ) < (Finset.univ.filter (fun j : n ↦ π j = b)).card :=
    Nat.cast_pos.mpr (fiber_card_pos_of_surjective hπ b)
  have hsa : 0 < Real.sqrt ((Finset.univ.filter (fun j : n ↦ π j = π i)).card : ℝ) :=
    Real.sqrt_pos.mpr hca
  have hsb : 0 < Real.sqrt ((Finset.univ.filter (fun j : n ↦ π j = b)).card : ℝ) :=
    Real.sqrt_pos.mpr hcb
  have hlhs : ∑ j : n, A i j * (if π j = b then
        1 / Real.sqrt ((Finset.univ.filter (fun x : n ↦ π x = b)).card : ℝ) else 0) =
      (∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), A i j) /
        Real.sqrt ((Finset.univ.filter (fun x : n ↦ π x = b)).card : ℝ) := by
    have hterm : ∀ j : n, A i j * (if π j = b then
          1 / Real.sqrt ((Finset.univ.filter (fun x : n ↦ π x = b)).card : ℝ) else 0) =
        if π j = b then
          A i j / Real.sqrt ((Finset.univ.filter (fun x : n ↦ π x = b)).card : ℝ) else 0 :=
      fun j ↦ by split_ifs <;> simp [div_eq_mul_inv]
    simp_rw [hterm, ← Finset.sum_filter, ← Finset.sum_div]
  have hrhs : ∑ a : k, (if π i = a then
          1 / Real.sqrt ((Finset.univ.filter (fun x : n ↦ π x = a)).card : ℝ) else 0) *
        (Real.sqrt ((Finset.univ.filter (fun x : n ↦ π x = a)).card : ℝ) * M a b /
          Real.sqrt ((Finset.univ.filter (fun x : n ↦ π x = b)).card : ℝ)) =
      M (π i) b / Real.sqrt ((Finset.univ.filter (fun x : n ↦ π x = b)).card : ℝ) := by
    rw [Finset.sum_eq_single (π i)]
    · simp only [↓reduceIte]; field_simp [hsa.ne', hsb.ne']
    · intro a _ hai; simp [Ne.symm hai]
    · intro hi; exact absurd (Finset.mem_univ (π i)) hi
  rw [hlhs, hrhs] at hib
  exact div_left_inj₀ hsb.ne' |>.mp hib

/-- For a real symmetric matrix `A`, an equitable partition `π` with quotient `M` also has
constant column sums in every block `(a, b)`: `∑_{π i = a} A i j = M (π j) a` for `π j = b`. -/
theorem block_col_sum_eq_of_isEquitablePartition {π : n → k} {M : Matrix k k ℝ}
    {A : Matrix n n ℝ} (h : IsEquitablePartition π M A) (hA : A.IsSymm) (a : k) (j : n) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ π i = a), A i j = M (π j) a := by
  calc ∑ i ∈ Finset.univ.filter (fun i ↦ π i = a), A i j
      = ∑ i ∈ Finset.univ.filter (fun i ↦ π i = a), A j i :=
        Finset.sum_congr rfl fun i _ ↦ hA.apply j i
    _ = M (π j) a := h j a

/-- **Split tight quotient interlacing forces equitability**: if `A` is real symmetric, `π : n → k`
is surjective, and `symmetrizedEquitableQuotient π (quotientMatrix π A)` split-tightly
interlaces `A`, then `π` is an equitable partition of `A` with quotient `quotientMatrix π A`
(with constant row and column sums in every block). -/
theorem isEquitablePartition_of_splitTightlyInterlaces [DecidableEq n] [Fintype k]
    {π : n → k} (hπ : Function.Surjective π) {A : Matrix n n ℝ} (hA : A.IsHermitian) {r : ℕ}
    (hsplit : SplitTightlyInterlaces
      (isHermitian_symmetrizedEquitableQuotient_quotientMatrix π hA) hA r) :
    IsEquitablePartition π (quotientMatrix π A) A := by
  have heq : (partitionIsometry π)ᴴ * A * partitionIsometry π =
      symmetrizedEquitableQuotient π (quotientMatrix π A) := by
    simpa [conjTranspose_eq_transpose_of_trivial] using partitionIsometry_transpose_mul_mul hπ A
  have hsplit' : SplitTightlyInterlaces
      (isHermitian_conjTranspose_mul_mul (partitionIsometry π) hA) hA r := by
    rcases hsplit with ⟨hcard, hr, hbot, htop⟩
    have hcongr := IsHermitian.eigenvaluesInc_congr heq
      (isHermitian_conjTranspose_mul_mul (partitionIsometry π) hA)
      (isHermitian_symmetrizedEquitableQuotient_quotientMatrix π hA)
    refine ⟨hcard, hr, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · exact (congrFun hcongr i).trans (hbot i hi)
    · exact (congrFun hcongr i).trans (htop i hi)
  have hmul := eq_mul_of_splitTightlyInterlaces hA (partitionIsometry_transpose_mul_self hπ) hsplit'
  change A * partitionIsometry π =
      partitionIsometry π * ((partitionIsometry π)ᴴ * A * partitionIsometry π) at hmul
  rw [heq] at hmul
  exact isEquitablePartition_of_mul_partitionIsometry hπ (quotientMatrix π A) A hmul

/-- **Tight quotient interlacing forces equitability**: if `A` is real symmetric, `π : n → k`
is surjective, and `symmetrizedEquitableQuotient π (quotientMatrix π A)` tightly interlaces
`A`, then `π` is an equitable partition of `A` with quotient `quotientMatrix π A`. -/
theorem isEquitablePartition_of_tightlyInterlaces [DecidableEq n] [Fintype k]
    {π : n → k} (hπ : Function.Surjective π) {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (htight : TightlyInterlaces
      (isHermitian_symmetrizedEquitableQuotient_quotientMatrix π hA) hA) :
    IsEquitablePartition π (quotientMatrix π A) A :=
  let ⟨_, hsplit⟩ := (tightlyInterlaces_iff_exists_splitTightlyInterlaces _ _).mp htight
  isEquitablePartition_of_splitTightlyInterlaces hπ hA hsplit

end QuotientMatrix

/-! ### 3. Two-Part Quotient Interlacing (Haemers's Theorem) -/

section TwoPartQuotient

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Two-block quotient interlacing (descending eigenvalues)**: for any real symmetric matrix `A`
of order `|n| ≥ 2` and any surjective two-part partition `π : n → Fin 2`, the eigenvalues
`μ₀ ≥ μ₁` of `symmetrizedEquitableQuotient π (quotientMatrix π A)` satisfy
`λ₀ ≥ μ₀ ≥ λ_{n-2}` and `λ₁ ≥ μ₁ ≥ λ_{n-1}`. -/
theorem interlaces_two_quotientMatrix {π : n → Fin 2} (hπ : Function.Surjective π)
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (hn : 2 ≤ Fintype.card n) :
    let hQ := isHermitian_symmetrizedEquitableQuotient_quotientMatrix π hA
    hA.eigenvalues₀ ⟨Fintype.card n - 2, by omega⟩ ≤ hQ.eigenvalues₀ ⟨0, by simp⟩ ∧
      hQ.eigenvalues₀ ⟨0, by simp⟩ ≤ hA.eigenvalues₀ ⟨0, by omega⟩ ∧
      hA.eigenvalues₀ ⟨Fintype.card n - 1, by omega⟩ ≤ hQ.eigenvalues₀ ⟨1, by simp⟩ ∧
      hQ.eigenvalues₀ ⟨1, by simp⟩ ≤ hA.eigenvalues₀ ⟨1, by omega⟩ := by
  intro hQ
  have hinter := interlaces_symmetrizedEquitableQuotient hπ hA
  have h0_lo := hinter.le_eigenvaluesInc ⟨1, by simp⟩
  have h0_hi := hinter.eigenvaluesInc_le ⟨1, by simp⟩
  have h1_lo := hinter.le_eigenvaluesInc ⟨0, by simp⟩
  have h1_hi := hinter.eigenvaluesInc_le ⟨0, by simp⟩
  have hQ0 : hQ.eigenvaluesInc ⟨1, by simp⟩ = hQ.eigenvalues₀ ⟨0, by simp⟩ := by
    rw [IsHermitian.eigenvaluesInc_def]; congr 1
  have hQ1 : hQ.eigenvaluesInc ⟨0, by simp⟩ = hQ.eigenvalues₀ ⟨1, by simp⟩ := by
    rw [IsHermitian.eigenvaluesInc_def]; congr 1
  change hA.eigenvaluesInc (Fin.castLE hinter.card_le ⟨1, by simp⟩) ≤
      hQ.eigenvaluesInc ⟨1, by simp⟩ at h0_lo
  change hQ.eigenvaluesInc ⟨1, by simp⟩ ≤ hA.eigenvaluesInc _ at h0_hi
  change hA.eigenvaluesInc (Fin.castLE hinter.card_le ⟨0, by simp⟩) ≤
      hQ.eigenvaluesInc ⟨0, by simp⟩ at h1_lo
  change hQ.eigenvaluesInc ⟨0, by simp⟩ ≤ hA.eigenvaluesInc _ at h1_hi
  rw [hQ0, IsHermitian.eigenvaluesInc_def] at h0_lo h0_hi
  rw [hQ1, IsHermitian.eigenvaluesInc_def] at h1_lo h1_hi
  have hA0 : (Fin.castLE hinter.card_le ⟨1, by simp⟩ : Fin (Fintype.card n)).rev =
      ⟨Fintype.card n - 2, by omega⟩ := by ext; simp [Fin.val_rev]
  have hA1 : (⟨1 + (Fintype.card n - Fintype.card (Fin 2)), by
      have := hinter.card_le; simp only [Fintype.card_fin] at this ⊢; omega⟩ :
      Fin (Fintype.card n)).rev = ⟨0, by omega⟩ := by
    ext; simp [Fin.val_rev, Fintype.card_fin]; omega
  have hA2 : (Fin.castLE hinter.card_le ⟨0, by simp⟩ : Fin (Fintype.card n)).rev =
      ⟨Fintype.card n - 1, by omega⟩ := by ext; simp [Fin.val_rev]
  have hA3 : (⟨0 + (Fintype.card n - Fintype.card (Fin 2)), by
      have := hinter.card_le; simp only [Fintype.card_fin] at this ⊢; omega⟩ :
      Fin (Fintype.card n)).rev = ⟨1, by omega⟩ := by
    ext; simp [Fin.val_rev, Fintype.card_fin]; omega
  rw [hA0] at h0_lo
  rw [hA1] at h0_hi
  rw [hA2] at h1_lo
  rw [hA3] at h1_hi
  exact ⟨h0_lo, h0_hi, h1_lo, h1_hi⟩

/-- **Haemers two-block tight interlacing criterion**: if the descending eigenvalues `(μ₀, μ₁)` of
the `2 × 2` quotient matrix of `A` under a surjective partition `π : n → Fin 2` equal
`(λ₀, λ₁)`, `(λ₀, λ_{n-1})`, or `(λ_{n-2}, λ_{n-1})`, then `π` is an equitable partition of `A`
with quotient `quotientMatrix π A`. -/
theorem isEquitablePartition_fin_two_of_eigenvalues₀_eq {π : n → Fin 2}
    (hπ : Function.Surjective π) {A : Matrix n n ℝ} (hA : A.IsHermitian) (hn : 2 ≤ Fintype.card n)
    (hcases :
      let hQ := isHermitian_symmetrizedEquitableQuotient_quotientMatrix π hA
      (hQ.eigenvalues₀ ⟨0, by simp⟩ = hA.eigenvalues₀ ⟨0, by omega⟩ ∧
        hQ.eigenvalues₀ ⟨1, by simp⟩ = hA.eigenvalues₀ ⟨1, by omega⟩) ∨
      (hQ.eigenvalues₀ ⟨0, by simp⟩ = hA.eigenvalues₀ ⟨0, by omega⟩ ∧
        hQ.eigenvalues₀ ⟨1, by simp⟩ = hA.eigenvalues₀ ⟨Fintype.card n - 1, by omega⟩) ∨
      (hQ.eigenvalues₀ ⟨0, by simp⟩ = hA.eigenvalues₀ ⟨Fintype.card n - 2, by omega⟩ ∧
        hQ.eigenvalues₀ ⟨1, by simp⟩ = hA.eigenvalues₀ ⟨Fintype.card n - 1, by omega⟩)) :
    IsEquitablePartition π (quotientMatrix π A) A := by
  have hcard : Fintype.card (Fin 2) ≤ Fintype.card n := by simpa only [Fintype.card_fin] using hn
  have hQinc0 : ∀ i : Fin (Fintype.card (Fin 2)),
      (isHermitian_symmetrizedEquitableQuotient_quotientMatrix π hA).eigenvaluesInc i =
      (isHermitian_symmetrizedEquitableQuotient_quotientMatrix π hA).eigenvalues₀ i.rev :=
    fun _ ↦ rfl
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine isEquitablePartition_of_splitTightlyInterlaces hπ hA (r := 0)
      ⟨hcard, by simp, fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun i _ ↦ ?_⟩
    rw [hQinc0, IsHermitian.eigenvaluesInc_def]
    fin_cases i
    · rw [show (⟨0, by simp⟩ : Fin (Fintype.card (Fin 2))).rev = ⟨1, by simp⟩ from
        Fin.ext (by simp), h1]
      congr 1; ext; simp [Fin.val_rev, Fintype.card_fin]; omega
    · rw [show (⟨1, by simp⟩ : Fin (Fintype.card (Fin 2))).rev = ⟨0, by simp⟩ from
        Fin.ext (by simp), h0]
      congr 1; ext; simp [Fin.val_rev, Fintype.card_fin]; omega
  · refine isEquitablePartition_of_splitTightlyInterlaces hπ hA (r := 1)
      ⟨hcard, by simp, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hQinc0, IsHermitian.eigenvaluesInc_def]
      have hi0 : i = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp hi)
      subst hi0
      rw [show (⟨0, by simp⟩ : Fin (Fintype.card (Fin 2))).rev = ⟨1, by simp⟩ from
        Fin.ext (by simp), h1]
      congr 1
    · rw [hQinc0, IsHermitian.eigenvaluesInc_def]
      have hi_lt : i.1 < 2 := by simpa only [Fintype.card_fin] using i.2
      have hi1 : i = ⟨1, by simp⟩ := Fin.ext (by change i.1 = 1; omega)
      subst hi1
      rw [show (⟨1, by simp⟩ : Fin (Fintype.card (Fin 2))).rev = ⟨0, by simp⟩ from
        Fin.ext (by simp), h0]
      congr 1; ext; simp [Fin.val_rev, Fintype.card_fin]; omega
  · refine isEquitablePartition_of_splitTightlyInterlaces hπ hA (r := 2)
      ⟨hcard, by simp, fun i _ ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hQinc0, IsHermitian.eigenvaluesInc_def]
      fin_cases i
      · rw [show (⟨0, by simp⟩ : Fin (Fintype.card (Fin 2))).rev = ⟨1, by simp⟩ from
          Fin.ext (by simp), h1]
        congr 1
      · rw [show (⟨1, by simp⟩ : Fin (Fintype.card (Fin 2))).rev = ⟨0, by simp⟩ from
          Fin.ext (by simp), h0]
        congr 1
    · exfalso; have := i.2; simp only [Fintype.card_fin] at this; omega

end TwoPartQuotient

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def cycleFourAdjMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if (i.1 + 1) % 4 = j.1 ∨ (j.1 + 1) % 4 = i.1 then 1 else 0

private lemma isSymm_cycleFourAdjMatrix : cycleFourAdjMatrix.IsSymm := by
  ext i j; simp only [transpose_apply, cycleFourAdjMatrix, of_apply, or_comm]

private def parityMap : Fin 4 → Fin 2 := fun i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩

private lemma parityMap_surjective : Function.Surjective parityMap := fun b ↦ by
  fin_cases b
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- Non-vacuity witness on `Fin 4`: the parity bipartition of `C_4` is surjective and equitable
for `cycleFourAdjMatrix` (`2 × 2` quotient `[[0, 2], [2, 0]]`) and its quotient matrix tightly
interlaces `cycleFourAdjMatrix` at split index `r = 1`. -/
theorem exists_splitTightlyInterlaces_equitable_witness :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.IsHermitian) (π : Fin 4 → Fin 2),
      Function.Surjective π ∧
      SplitTightlyInterlaces (isHermitian_symmetrizedEquitableQuotient_quotientMatrix π hA) hA 1 ∧
      IsEquitablePartition π (quotientMatrix π A) A := by
  have hA : cycleFourAdjMatrix.IsHermitian := isHermitian_iff_isSymm.mpr isSymm_cycleFourAdjMatrix
  let Q := symmetrizedEquitableQuotient parityMap (quotientMatrix parityMap cycleFourAdjMatrix)
  have hQ : Q.IsHermitian := isHermitian_symmetrizedEquitableQuotient_quotientMatrix parityMap hA
  have hQ_eq : Q = Matrix.of fun a b : Fin 2 ↦ if a = b then (0 : ℝ) else 2 := by
    have hfilt0 : Finset.univ.filter (fun j : Fin 4 ↦ parityMap j = 0) = {0, 2} := by
      ext x; fin_cases x <;> simp [parityMap]
    have hfilt1 : Finset.univ.filter (fun j : Fin 4 ↦ parityMap j = 1) = {1, 3} := by
      ext x; fin_cases x <;> simp [parityMap]
    have hcard0 : (Finset.univ.filter fun j : Fin 4 ↦ parityMap j = 0).card = 2 := by
      rw [hfilt0, Finset.card_pair (by decide)]
    have hcard1 : (Finset.univ.filter fun j : Fin 4 ↦ parityMap j = 1).card = 2 := by
      rw [hfilt1, Finset.card_pair (by decide)]
    have hsum_pair : ∀ (a b : Fin 2) (s t : Finset (Fin 4)),
        Finset.univ.filter (fun j : Fin 4 ↦ parityMap j = a) = s →
        Finset.univ.filter (fun j : Fin 4 ↦ parityMap j = b) = t →
        ∑ i ∈ Finset.univ.filter (fun j : Fin 4 ↦ parityMap j = a),
          ∑ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ parityMap j = b),
            cycleFourAdjMatrix i j =
          ∑ i ∈ s, ∑ j ∈ t, cycleFourAdjMatrix i j := by
      intro a b s t hs ht; rw [hs, ht]
    have hs00 : ∑ i ∈ Finset.univ.filter (fun j : Fin 4 ↦ parityMap j = 0),
        ∑ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ parityMap j = 0),
          cycleFourAdjMatrix i j = 0 := by
      rw [hsum_pair 0 0 {0, 2} {0, 2} hfilt0 hfilt0]
      simp only [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2), cycleFourAdjMatrix, of_apply]
      norm_num
    have hs01 : ∑ i ∈ Finset.univ.filter (fun j : Fin 4 ↦ parityMap j = 0),
        ∑ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ parityMap j = 1),
          cycleFourAdjMatrix i j = 4 := by
      rw [hsum_pair 0 1 {0, 2} {1, 3} hfilt0 hfilt1]
      simp only [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2),
        Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3), cycleFourAdjMatrix, of_apply]
      norm_num
    have hs10 : ∑ i ∈ Finset.univ.filter (fun j : Fin 4 ↦ parityMap j = 1),
        ∑ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ parityMap j = 0),
          cycleFourAdjMatrix i j = 4 := by
      rw [hsum_pair 1 0 {1, 3} {0, 2} hfilt1 hfilt0]
      simp only [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2),
        Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3), cycleFourAdjMatrix, of_apply]
      norm_num
    have hs11 : ∑ i ∈ Finset.univ.filter (fun j : Fin 4 ↦ parityMap j = 1),
        ∑ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ parityMap j = 1),
          cycleFourAdjMatrix i j = 0 := by
      rw [hsum_pair 1 1 {1, 3} {1, 3} hfilt1 hfilt1]
      simp only [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3), cycleFourAdjMatrix, of_apply]
      norm_num
    ext a b
    fin_cases a <;> fin_cases b
    · change Real.sqrt ((Finset.univ.filter fun j : Fin 4 ↦ parityMap j = 0).card : ℝ) *
        ((∑ i ∈ Finset.univ.filter (fun j : Fin 4 ↦ parityMap j = 0),
          ∑ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ parityMap j = 0),
            cycleFourAdjMatrix i j) /
          ((Finset.univ.filter fun j : Fin 4 ↦ parityMap j = 0).card : ℝ)) /
        Real.sqrt ((Finset.univ.filter fun j : Fin 4 ↦ parityMap j = 0).card : ℝ) = 0
      rw [hs00]; simp
    · change Real.sqrt ((Finset.univ.filter fun j : Fin 4 ↦ parityMap j = 0).card : ℝ) *
        ((∑ i ∈ Finset.univ.filter (fun j : Fin 4 ↦ parityMap j = 0),
          ∑ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ parityMap j = 1),
            cycleFourAdjMatrix i j) /
          ((Finset.univ.filter fun j : Fin 4 ↦ parityMap j = 0).card : ℝ)) /
        Real.sqrt ((Finset.univ.filter fun j : Fin 4 ↦ parityMap j = 1).card : ℝ) = 2
      rw [hcard0, hcard1, hs01]; norm_num
    · change Real.sqrt ((Finset.univ.filter fun j : Fin 4 ↦ parityMap j = 1).card : ℝ) *
        ((∑ i ∈ Finset.univ.filter (fun j : Fin 4 ↦ parityMap j = 1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ parityMap j = 0),
            cycleFourAdjMatrix i j) /
          ((Finset.univ.filter fun j : Fin 4 ↦ parityMap j = 1).card : ℝ)) /
        Real.sqrt ((Finset.univ.filter fun j : Fin 4 ↦ parityMap j = 0).card : ℝ) = 2
      rw [hcard0, hcard1, hs10]; norm_num
    · change Real.sqrt ((Finset.univ.filter fun j : Fin 4 ↦ parityMap j = 1).card : ℝ) *
        ((∑ i ∈ Finset.univ.filter (fun j : Fin 4 ↦ parityMap j = 1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ parityMap j = 1),
            cycleFourAdjMatrix i j) /
          ((Finset.univ.filter fun j : Fin 4 ↦ parityMap j = 1).card : ℝ)) /
        Real.sqrt ((Finset.univ.filter fun j : Fin 4 ↦ parityMap j = 1).card : ℝ) = 0
      rw [hs11]; simp
  have hsqrt2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [one_div, ← mul_inv, Real.mul_self_sqrt zero_le_two, one_div]
  have hQ_eig : ∀ i : Fin (Fintype.card (Fin 2)),
      hQ.eigenvaluesInc i = if i.1 = 0 then -2 else 2 := by
    let u₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun a : Fin 2 ↦ if a.1 = 0 then 1 / Real.sqrt 2 else -(1 / Real.sqrt 2)
    let u₁ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun _ : Fin 2 ↦ 1 / Real.sqrt 2
    have hT := isSymmetric_toEuclideanLin_iff.mpr hQ
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![u₁, u₀]
    have hf_orth : Orthonormal ℝ f := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;> rw [PiLp.inner_apply] <;>
        simp [f, u₀, u₁, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    let B : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      OrthonormalBasis.mk hf_orth
        (hf_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
    let μQ : Fin 2 → ℝ := ![2, -2]
    have hBeig : ∀ j : Fin 2, Q.toEuclideanLin (B j) = μQ j • B j := fun j ↦ by
      rw [OrthonormalBasis.coe_mk]
      fin_cases j
      · ext a; fin_cases a <;>
          simp [f, u₁, μQ, toLpLin_apply, mulVec, dotProduct, hQ_eq, Fin.sum_univ_two]
      · ext a; fin_cases a <;>
          simp [f, u₀, μQ, toLpLin_apply, mulVec, dotProduct, hQ_eq, Fin.sum_univ_two]
    have hμQ_anti : Antitone μQ := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [μQ]
    have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis hT finrank_euclideanSpace B
      hμQ_anti hBeig
    intro i
    change hT.eigenvalues finrank_euclideanSpace i.rev = _
    rw [heq]
    fin_cases i
    · rw [show (⟨0, by simp⟩ : Fin (Fintype.card (Fin 2))).rev = 1 from Fin.ext (by simp)]
      simp [μQ]
    · rw [show (⟨1, by simp⟩ : Fin (Fintype.card (Fin 2))).rev = 0 from Fin.ext (by simp)]
      simp [μQ]
  have hA_eig : hA.eigenvaluesInc ⟨0, by simp⟩ = -2 ∧
      hA.eigenvaluesInc ⟨3, by simp⟩ = 2 := by
    let v₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun _ : Fin 4 ↦ 1 / 2
    let v₁ : EuclideanSpace ℝ (Fin 4) :=
      WithLp.toLp 2 fun a : Fin 4 ↦ if a.1 % 2 = 0 then 0 else if a.1 = 1 then 1 / Real.sqrt 2
        else -(1 / Real.sqrt 2)
    let v₂ : EuclideanSpace ℝ (Fin 4) :=
      WithLp.toLp 2 fun a : Fin 4 ↦ if a.1 % 2 = 1 then 0 else if a.1 = 0 then 1 / Real.sqrt 2
        else -(1 / Real.sqrt 2)
    let v₃ : EuclideanSpace ℝ (Fin 4) :=
      WithLp.toLp 2 fun a : Fin 4 ↦ if a.1 % 2 = 0 then 1 / 2 else -(1 / 2)
    have hTA := isSymmetric_toEuclideanLin_iff.mpr hA
    let g : Fin 4 → EuclideanSpace ℝ (Fin 4) := ![v₀, v₁, v₂, v₃]
    have hg_orth : Orthonormal ℝ g := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;> rw [PiLp.inner_apply] <;>
        simp [g, v₀, v₁, v₂, v₃, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial] <;>
        norm_num [hsqrt2]
    let BA : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
      OrthonormalBasis.mk hg_orth
        (hg_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
    let μ : Fin 4 → ℝ := ![2, 0, 0, -2]
    have hBAeig : ∀ j : Fin 4, cycleFourAdjMatrix.toEuclideanLin (BA j) = μ j • BA j := fun j ↦ by
      rw [OrthonormalBasis.coe_mk]
      fin_cases j
      · ext a; fin_cases a <;>
          simp [g, v₀, μ, toLpLin_apply, mulVec, dotProduct, cycleFourAdjMatrix,
            Fin.sum_univ_four] <;> ring
      · ext a; fin_cases a <;>
          simp [g, v₁, μ, toLpLin_apply, mulVec, dotProduct, cycleFourAdjMatrix,
            Fin.sum_univ_four]
      · ext a; fin_cases a <;>
          simp [g, v₂, μ, toLpLin_apply, mulVec, dotProduct, cycleFourAdjMatrix,
            Fin.sum_univ_four]
      · ext a; fin_cases a <;>
          simp [g, v₃, μ, toLpLin_apply, mulVec, dotProduct, cycleFourAdjMatrix,
            Fin.sum_univ_four] <;> ring
    have hμ_anti : Antitone μ := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [μ]
    have heqA := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis hTA finrank_euclideanSpace BA
      hμ_anti hBAeig
    constructor
    · change hTA.eigenvalues finrank_euclideanSpace
          (⟨0, by simp⟩ : Fin (Fintype.card (Fin 4))).rev = -2
      rw [heqA, show (⟨0, by simp⟩ : Fin (Fintype.card (Fin 4))).rev = 3 from Fin.ext (by simp)]
      simp [μ]
    · change hTA.eigenvalues finrank_euclideanSpace
          (⟨3, by simp⟩ : Fin (Fintype.card (Fin 4))).rev = 2
      rw [heqA, show (⟨3, by simp⟩ : Fin (Fintype.card (Fin 4))).rev = 0 from Fin.ext (by simp)]
      simp [μ]
  have hsplit : SplitTightlyInterlaces hQ hA 1 := by
    refine ⟨by simp, by simp, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hi0 : i = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp hi)
      subst hi0
      rw [hQ_eig ⟨0, by simp⟩]
      simp only [↓reduceIte]
      have hidx : (Fin.castLE (by simp : Fintype.card (Fin 2) ≤ Fintype.card (Fin 4))
          ⟨0, by simp⟩ : Fin (Fintype.card (Fin 4))) = ⟨0, by simp⟩ := Fin.ext rfl
      rw [hidx, hA_eig.1]
    · have hi_lt : i.1 < 2 := by simpa only [Fintype.card_fin] using i.2
      have hi1 : i = ⟨1, by simp⟩ := Fin.ext (by change i.1 = 1; omega)
      subst hi1
      rw [hQ_eig ⟨1, by simp⟩]
      simp only [Nat.one_ne_zero, ↓reduceIte]
      have hidx : (⟨1 + (Fintype.card (Fin 4) - Fintype.card (Fin 2)), by
          simp only [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin 4))) =
          ⟨3, by simp⟩ := Fin.ext (by simp)
      rw [hidx, hA_eig.2]
  exact ⟨cycleFourAdjMatrix, hA, parityMap, parityMap_surjective, hsplit,
    isEquitablePartition_of_splitTightlyInterlaces parityMap_surjective hA hsplit⟩

/-- Sharpness witness on `Fin 3`: `A = diagonal ![0, 1, 2]` and `U` with orthonormal columns
`(1 / √2, 0, 1 / √2)` and `(0, 1, 0)` satisfy `Uᵀ * U = 1`, `Uᵀ * A * U = 1`, and pointwise
endpoint matching (`∀ i, λᵢ(B) = λᵢ(A) ∨ λᵢ(B) = λ_{i + n - m}(A)`), yet `¬ TightlyInterlaces`
and `A * U ≠ U * (Uᵀ * A * U)` (showing Haemers's threshold condition in `TightlyInterlaces` /
`SplitTightlyInterlaces` cannot be weakened to pointwise endpoint matching). -/
theorem exists_pointwiseEndpoint_not_eq_mul_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian) (U : Matrix (Fin 3) (Fin 2) ℝ),
      Uᵀ * U = 1 ∧
      (∀ i : Fin (Fintype.card (Fin 2)),
        hA.eigenvaluesInc (Fin.castLE (by simp) i) =
          (isHermitian_conjTranspose_mul_mul U hA).eigenvaluesInc i ∨
        (isHermitian_conjTranspose_mul_mul U hA).eigenvaluesInc i =
          hA.eigenvaluesInc ⟨i.1 + (Fintype.card (Fin 3) - Fintype.card (Fin 2)),
            by have := i.2; simp only [Fintype.card_fin] at this ⊢; omega⟩) ∧
      ¬ TightlyInterlaces (isHermitian_conjTranspose_mul_mul U hA) hA ∧
      A * U ≠ U * (Uᴴ * A * U) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![0, 1, 2]
  have hA : A.IsHermitian := isHermitian_diagonal _
  let U : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if j = 0 then (if i = 1 then 0 else 1 / Real.sqrt 2)
    else (if i = 1 then 1 else 0)
  have hU : Uᵀ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]
    ring_nf; norm_num
  have hB_eq : Uᴴ * A * U = 1 := by
    ext i j
    have hUt : Uᴴ = Uᵀ := rfl
    rw [hUt]
    fin_cases i <;> fin_cases j <;>
      simp [A, U, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]
    ring_nf; norm_num
  have hB : (Uᴴ * A * U).IsHermitian := isHermitian_conjTranspose_mul_mul U hA
  have hpw : ∀ i : Fin (Fintype.card (Fin 2)),
      hA.eigenvaluesInc (Fin.castLE (by simp) i) = hB.eigenvaluesInc i ∨
      hB.eigenvaluesInc i =
        hA.eigenvaluesInc ⟨i.1 + (Fintype.card (Fin 3) - Fintype.card (Fin 2)),
          by have := i.2; simp only [Fintype.card_fin] at this ⊢; omega⟩ := fun i ↦ by
    have hBeig : hB.eigenvaluesInc i = 1 := by
      rw [congrFun (IsHermitian.eigenvaluesInc_congr (hB_eq.trans Matrix.diagonal_one.symm)
        hB (isHermitian_diagonal _)) i]
      exact IsHermitian.eigenvaluesInc_diagonal monotone_const _ _
    have hA1 : hA.eigenvaluesInc ⟨1, by simp⟩ = 1 := by
      have hmono : Monotone (![0, 1, 2] : Fin 3 → ℝ) := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp_all
      exact IsHermitian.eigenvaluesInc_diagonal hmono hA ⟨1, by simp⟩
    fin_cases i
    · refine Or.inr ?_
      rw [hBeig]
      simpa using hA1.symm
    · refine Or.inl ?_
      rw [hBeig]
      exact hA1
  have hne : A * U ≠ U * (Uᴴ * A * U) := by
    intro heq
    rw [hB_eq, Matrix.mul_one] at heq
    have h00 := congrFun (congrFun heq 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_three, A, U, diagonal_apply, of_apply] at h00
    norm_num at h00
    exact Real.sqrt_ne_zero'.mpr zero_lt_two h00.symm
  have hnot_tight : ¬ TightlyInterlaces hB hA := fun ht ↦
    hne (eq_mul_of_tightlyInterlaces hA hU ht)
  exact ⟨A, hA, U, hU, hpw, hnot_tight, hne⟩

end Witnesses

end Matrix
