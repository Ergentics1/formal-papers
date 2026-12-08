/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.EigenvalueMajorization.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.BasisSpan
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Simultaneous Aligned Unitary Diagonalization and Trace-of-Inverse Bounds

All results are stated for arbitrary dimension `n : ℕ` (including the vacuous `n = 0` case) and
live in `namespace Matrix` to provide dot-notation API on `Matrix.IsHermitian`, `Matrix.PosDef`,
and `Matrix.PosSemidef`.

1. Unitary diagonalization in decreasing `eigenvalues₀` order and inverse eigenvalue reversal
   `λ_i^↓(C⁻¹) = λ_{n - 1 - i}^↓(C)⁻¹`.
2. Ruhe's trace inequality `Re tr(A * B) ≥ ∑ i, λ_i^↓(A) λ_i^↑(B)`, equality rigidity, and
   simultaneous unitary diagonalization from additive spectrum equality.
3. Trace-of-inverse-sum lower bound `∑ i, (λ_i^↓(A) + λ_i^↓(C)⁻¹)⁻¹ ≤ Re tr((A + C⁻¹)⁻¹)`,
   equality characterization, and uniqueness under simple spectrum of `C`.

## Main declarations

* `Matrix.PosDef.eigenvalues₀_inv_cast`
* `Matrix.IsHermitian.re_trace_mul_ge`
* `Matrix.IsHermitian.re_trace_mul_eq_iff`
* `Matrix.IsHermitian.exists_common_eigenvectorUnitary_of_incSort_add_eq`
* `Matrix.PosSemidef.trace_add_inv_ge_sum_eigenvalues₀`
* `Matrix.PosSemidef.trace_add_inv_eq_iff`
* `Matrix.PosSemidef.eq_conj_diagonal_of_trace_add_inv_eq_of_strictAnti`
-/

public section

namespace Matrix

open scoped InnerProductSpace Matrix ComplexOrder

/-! ### 1. Unitary diagonalization and inverse eigenvalue reversal -/

private lemma conj_diagonal_iff {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (A D : Matrix (Fin n) (Fin n) ℂ) :
    star (U : Matrix (Fin n) (Fin n) ℂ) * A * (U : Matrix (Fin n) (Fin n) ℂ) = D ↔
      A = (U : Matrix (Fin n) (Fin n) ℂ) * D * star (U : Matrix (Fin n) (Fin n) ℂ) := by
  have h1 : star (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  have h2 : (U : Matrix (Fin n) (Fin n) ℂ) * star (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Unitary.coe_mul_star_self U
  exact ⟨fun h ↦ by rw [← h, ← mul_assoc, ← mul_assoc, h2, one_mul, mul_assoc, h2, mul_one],
    fun h ↦ by rw [h, ← mul_assoc, ← mul_assoc, h1, one_mul, mul_assoc, h1, mul_one]⟩

private lemma conj_diagonal_mul_conj_diagonal {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (d₁ d₂ : Fin n → ℂ) :
    ((U : Matrix (Fin n) (Fin n) ℂ) * diagonal d₁ * star (U : Matrix (Fin n) (Fin n) ℂ)) *
        ((U : Matrix (Fin n) (Fin n) ℂ) * diagonal d₂ * star (U : Matrix (Fin n) (Fin n) ℂ)) =
      (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ d₁ i * d₂ i) *
        star (U : Matrix (Fin n) (Fin n) ℂ) := by
  have h1 : star (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  simp only [mul_assoc]; rw [← mul_assoc (star (U : Matrix (Fin n) (Fin n) ℂ)), h1, one_mul,
    ← mul_assoc (diagonal d₁), diagonal_mul_diagonal]

private lemma conj_diagonal_inv {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (d : Fin n → ℝ) (hd : ∀ i : Fin n, d i ≠ 0) :
    ((U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (d i : ℂ)) *
        star (U : Matrix (Fin n) (Fin n) ℂ))⁻¹ =
      (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ ((d i)⁻¹ : ℂ)) *
        star (U : Matrix (Fin n) (Fin n) ℂ) := by
  refine Matrix.inv_eq_right_inv ?_; rw [conj_diagonal_mul_conj_diagonal]
  rw [show (fun i : Fin n ↦ (d i : ℂ) * ((d i)⁻¹ : ℂ)) = fun _ ↦ 1 from
    funext fun i ↦ mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hd i)), diagonal_one, mul_one]
  exact Unitary.coe_mul_star_self U

private lemma trace_conj_diagonal {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (d : Fin n → ℂ) :
    ((U : Matrix (Fin n) (Fin n) ℂ) * diagonal d * star (U : Matrix (Fin n) (Fin n) ℂ)).trace =
      ∑ i : Fin n, d i := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]

private lemma eigenvalues₀_eq_of_eq_conj_diagonal {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) (μ : Fin (Fintype.card (Fin n)) → ℝ) (hμ : Antitone μ)
    (U : Matrix.unitaryGroup (Fin n) ℂ)
    (hU : M = (U : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun i : Fin n ↦ (μ (i.cast (Fintype.card_fin n).symm) : ℂ)) *
      star (U : Matrix (Fin n) (Fin n) ℂ)) : hM.eigenvalues₀ = μ := by
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv
  have hcp : M.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (μ (e i) : ℂ)) := by
    change M.charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (μ (i.cast (Fintype.card_fin n).symm) : ℂ))
    rw [hU, Matrix.charpoly_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul,
      Matrix.charpoly_diagonal]
  have hroots : M.charpoly.roots = Multiset.map (Complex.ofReal ∘ (μ ∘ e)) Finset.univ.val := by
    rw [hcp, Polynomial.roots_prod] <;> simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hroots' : M.charpoly.roots = Multiset.map (Complex.ofReal ∘ μ) Finset.univ.val := by
    have huniv : (Finset.univ : Finset (Fin n)).val.map e =
        (Finset.univ : Finset (Fin (Fintype.card (Fin n)))).val := by simp
    rw [hroots, ← huniv, Multiset.map_map]; rfl
  have hsort1 : (M.charpoly.roots.map Complex.re).sort (· ≥ ·) = List.ofFn μ := by
    simp_rw [hroots', Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      Complex.ofReal_re, Multiset.coe_sort]
    exact List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hμ.sortedGE_ofFn)
  have hsort2 : (M.charpoly.roots.map Complex.re).sort (· ≥ ·) = List.ofFn hM.eigenvalues₀ := by
    simpa using hM.sort_roots_charpoly_eq_eigenvalues₀
  exact List.ofFn_inj.mp (hsort2.symm.trans hsort1)

private noncomputable def unitaryOfOrthonormalBasis {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) :
    Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨(EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix b.toBasis,
    (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩

private lemma eq_conj_diagonal_of_orthonormalBasis {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (d : Fin n → ℝ)
    (hb : ∀ j : Fin n, A *ᵥ ⇑(b j) = (d j : ℂ) • ⇑(b j)) :
    A = (unitaryOfOrthonormalBasis b : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun j ↦ (d j : ℂ)) *
        star (unitaryOfOrthonormalBasis b : Matrix (Fin n) (Fin n) ℂ) := by
  let U := unitaryOfOrthonormalBasis b; refine (conj_diagonal_iff U A _).mp ?_
  have hU_mul : ∀ j : Fin n, (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single j 1 = ⇑(b j) :=
    fun j ↦ by ext i; rw [mulVec_single_one]; rfl
  have hU_star : ∀ j : Fin n, star (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ ⇑(b j) = Pi.single j 1 :=
    fun j ↦ by rw [← hU_mul j, mulVec_mulVec, Unitary.coe_star_mul_self, one_mulVec]
  apply Matrix.toEuclideanLin.injective <|
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.ext fun j ↦ ?_
  simp only [toLpLin_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    PiLp.ofLp_single, ← mulVec_mulVec, hU_mul, hb, Matrix.diagonal_mulVec_single, mulVec_smul,
    hU_star, WithLp.toLp_smul, PiLp.toLp_single]
  apply PiLp.ext fun i ↦ ?_
  simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

private lemma exists_orthonormalBasis_eigenvalues₀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    ∃ b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
      ∀ i : Fin n,
        A *ᵥ ⇑(b i) = (hA.eigenvalues₀ (i.cast (Fintype.card_fin n).symm) : ℂ) • ⇑(b i) := by
  let σ : Fin n ≃ Fin n := (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
  refine ⟨hA.eigenvectorBasis.reindex σ.symm, fun i ↦ ?_⟩; dsimp only [σ]
  rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm, Equiv.trans_apply, RelIso.coe_fn_toEquiv,
    Fin.castOrderIso_apply, hA.mulVec_eigenvectorBasis, hA.eigenvalues_apply_equivOfCardEq]; rfl

private lemma exists_eigenvectorUnitary_eigenvalues₀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ,
      A = (U : Matrix (Fin n) (Fin n) ℂ) *
          diagonal (fun i ↦ (hA.eigenvalues₀ (i.cast (Fintype.card_fin n).symm) : ℂ)) *
          star (U : Matrix (Fin n) (Fin n) ℂ) := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_eigenvalues₀ hA
  exact ⟨unitaryOfOrthonormalBasis b, eq_conj_diagonal_of_orthonormalBasis b _ hb⟩

private lemma posDef_eigenvalues₀_pos {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ}
    (hC : C.PosDef) (k : Fin (Fintype.card (Fin n))) : 0 < hC.1.eigenvalues₀ k := by
  simpa using hC.eigenvalues_pos (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) k)

private lemma eigenvalues₀_inv_apply {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.PosDef)
    (i : Fin (Fintype.card (Fin n))) : hC.inv.1.eigenvalues₀ i = (hC.1.eigenvalues₀ i.rev)⁻¹ := by
  obtain ⟨U, hUC⟩ := exists_eigenvectorUnitary_eigenvalues₀ hC.1
  let d : Fin n → ℝ := fun j ↦ hC.1.eigenvalues₀ (j.cast (Fintype.card_fin n).symm)
  have hd_pos : ∀ j : Fin n, 0 < d j := fun j ↦ posDef_eigenvalues₀_pos hC _
  have hCinv : C⁻¹ = (U : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun j ↦ ((d j)⁻¹ : ℂ)) * star (U : Matrix (Fin n) (Fin n) ℂ) := by
    conv_lhs => rw [hUC]; exact conj_diagonal_inv U d (fun j ↦ (hd_pos j).ne')
  let V : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨(U : Matrix (Fin n) (Fin n) ℂ).submatrix id Fin.rev, by
      rw [Matrix.mem_unitaryGroup_iff']; ext a b
      simpa [Matrix.mul_apply, Matrix.one_apply, Fin.rev_injective.eq_iff] using
        congr_fun (congr_fun (Unitary.coe_star_mul_self U) a.rev) b.rev⟩
  have hVCinv : C⁻¹ = (V : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun j ↦ ((d j.rev)⁻¹ : ℂ)) * star (V : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hCinv]; ext a b
    simp only [V, Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, star_apply, submatrix_apply, id_eq]
    exact (Equiv.sum_comp Fin.revPerm (fun k : Fin n ↦
      (U : Matrix (Fin n) (Fin n) ℂ) a k * ((d k)⁻¹ : ℂ) *
        star ((U : Matrix (Fin n) (Fin n) ℂ) b k))).symm
  let μ : Fin (Fintype.card (Fin n)) → ℝ := fun k ↦ (hC.1.eigenvalues₀ k.rev)⁻¹
  have hμ_anti : Antitone μ := fun k₁ k₂ hk ↦
    (inv_le_inv₀ (posDef_eigenvalues₀_pos hC k₂.rev) (posDef_eigenvalues₀_pos hC k₁.rev)).mpr
      (hC.1.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hk))
  have hVCinv' : C⁻¹ = (V : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun j : Fin n ↦ (μ (j.cast (Fintype.card_fin n).symm) : ℂ)) *
      star (V : Matrix (Fin n) (Fin n) ℂ) := by
    refine hVCinv.trans ?_; congr 3; ext j
    simp only [μ, d, show (j.cast (Fintype.card_fin n).symm).rev =
      j.rev.cast (Fintype.card_fin n).symm from Fin.ext (by simp), Complex.ofReal_inv]
  exact congr_fun (eigenvalues₀_eq_of_eq_conj_diagonal hC.inv.1 μ hμ_anti V hVCinv') i

/-- Reversal of decreasingly sorted eigenvalues under inversion of a positive definite matrix:
for `C > 0` of size `n : ℕ`, `λ_i^↓(C⁻¹) = (λ_{n - 1 - i}^↓(C))⁻¹` for every `i : Fin n`. -/
theorem PosDef.eigenvalues₀_inv_cast {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.PosDef)
    (i : Fin n) :
    hC.inv.1.eigenvalues₀ (i.cast (Fintype.card_fin n).symm) =
      (hC.1.eigenvalues₀ (i.rev.cast (Fintype.card_fin n).symm))⁻¹ := by
  rw [eigenvalues₀_inv_apply hC]; congr 2; exact Fin.ext (by simp)

/-! ### 2. Ruhe's trace inequality and simultaneous aligned diagonalization -/

private lemma sum_cast_card {n : ℕ} (f : Fin (Fintype.card (Fin n)) → ℝ) :
    (∑ i : Fin (Fintype.card (Fin n)), f i) =
      ∑ i : Fin n, f (i.cast (Fintype.card_fin n).symm) :=
  (Finset.sum_bij (fun (i : Fin n) _ ↦ i.cast (Fintype.card_fin n).symm)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i _ ↦ ⟨i.cast (Fintype.card_fin n), Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma sum_sub_last_eq_sum_steps {m : ℕ} (f : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    f i - f (Fin.last m) =
      ∑ p : Fin m, if (i : ℕ) ≤ (p : ℕ) then f p.castSucc - f p.succ else 0 := by
  induction i using Fin.reverseInduction with
  | last => rw [sub_self]; exact (Finset.sum_eq_zero fun p _ ↦ by
      split_ifs with h <;> [exact absurd h (not_le.mpr p.isLt); rfl]).symm
  | cast k ih =>
    have hcong : (∑ p ∈ Finset.univ.erase k,
          if (k.castSucc : ℕ) ≤ (p : ℕ) then f p.castSucc - f p.succ else 0) =
        ∑ p ∈ Finset.univ.erase k,
          if (k.succ : ℕ) ≤ (p : ℕ) then f p.castSucc - f p.succ else 0 :=
      Finset.sum_congr rfl fun p hp ↦ by
        have hne : (p : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne (Finset.mem_erase.mp hp).1
        simp only [show (k.castSucc : ℕ) ≤ (p : ℕ) ↔ (k.succ : ℕ) ≤ (p : ℕ) by
          simp only [Fin.val_castSucc, Fin.val_succ]; omega]
    have h1 : (k.castSucc : ℕ) ≤ (k : ℕ) := le_rfl
    have h2 : ¬ ((k.succ : ℕ) ≤ (k : ℕ)) := Nat.not_succ_le_self k
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), hcong]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)] at ih
    simp only [h1, h2, ↓reduceIte, zero_add] at ih ⊢; linarith

open Finset in
private lemma sum_ite_val_le {m : ℕ} (k : ℕ) (hk : k ≤ m) :
    (∑ i : Fin (m + 1), if (i : ℕ) ≤ k then (1 : ℝ) else 0) = (k : ℝ) + 1 := by
  have hcard : #{i : Fin (m + 1) | (i : ℕ) ≤ k} = k + 1 := by
    have hbij : #{i : Fin (m + 1) | (i : ℕ) ≤ k} =
        (Finset.univ : Finset (Fin (k + 1))).card :=
      Finset.card_bij (fun i hi ↦ ⟨i.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j _ ↦ ⟨⟨j.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ j.isLt⟩, Fin.ext rfl⟩)
    simpa using hbij
  have hcast : ((#{i : Fin (m + 1) | (i : ℕ) ≤ k} : ℕ) : ℝ) = (k : ℝ) + 1 := by
    rw [hcard]; push_cast; rfl
  simpa [Finset.sum_boole] using hcast

private lemma doubly_stochastic_block_le {m : ℕ} (W : Fin (m + 1) → Fin (m + 1) → ℝ)
    (hW0 : ∀ i j, 0 ≤ W i j) (hWr : ∀ i, ∑ j, W i j = 1) (p q : Fin m) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      if (i : ℕ) ≤ (p : ℕ) ∧ (j : ℕ) ≤ (q : ℕ) then W i j else 0) ≤ (p : ℕ) + 1 ∧
    ((∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      if (i : ℕ) ≤ (p : ℕ) ∧ (j : ℕ) ≤ (q : ℕ) then W i j else 0) = (p : ℕ) + 1 →
      ∀ i j : Fin (m + 1), (i : ℕ) ≤ (p : ℕ) → (q : ℕ) < (j : ℕ) → W i j = 0) := by
  let B₁ := ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    if (i : ℕ) ≤ (p : ℕ) ∧ (j : ℕ) ≤ (q : ℕ) then W i j else 0
  let B₂ := ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    if (i : ℕ) ≤ (p : ℕ) ∧ (q : ℕ) < (j : ℕ) then W i j else 0
  have hrow : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      if (i : ℕ) ≤ (p : ℕ) then W i j else 0) = (p : ℕ) + 1 := by
    calc (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if (i : ℕ) ≤ (p : ℕ) then W i j else 0)
        = ∑ i : Fin (m + 1), if (i : ℕ) ≤ (p : ℕ) then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by split_ifs with hi <;> simp [hWr i]
      _ = (p : ℕ) + 1 := sum_ite_val_le p p.isLt.le
  have hpart : B₁ + B₂ = (p : ℕ) + 1 := by
    rw [← hrow, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hip : (i : ℕ) ≤ (p : ℕ) <;> by_cases hjq : (j : ℕ) ≤ (q : ℕ) <;>
      simp [hip, hjq, not_lt.mpr, not_le.mp]
  have hB2_nn : ∀ i j : Fin (m + 1),
      0 ≤ if (i : ℕ) ≤ (p : ℕ) ∧ (q : ℕ) < (j : ℕ) then W i j else 0 :=
    fun i j ↦ by split_ifs <;> [exact hW0 i j; exact le_rfl]
  have hB2_sum : 0 ≤ B₂ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hB2_nn i j
  refine ⟨by linarith, fun hB1 i j hip hqj ↦ ?_⟩
  have hB2_zero : B₂ = 0 := by linarith
  have hi_z := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
    Finset.sum_nonneg fun j' _ ↦ hB2_nn i' j').mp hB2_zero i (Finset.mem_univ i)
  simpa [hip, hqj] using
    (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hB2_nn i j').mp hi_z j (Finset.mem_univ j)

private lemma abel_sum_doubly_stochastic {m : ℕ} {α β : Fin (m + 1) → ℝ}
    (hα : Antitone α) (hβ : Monotone β) {W : Fin (m + 1) → Fin (m + 1) → ℝ}
    (hW0 : ∀ i j, 0 ≤ W i j) (hWr : ∀ i, ∑ j, W i j = 1) (hWc : ∀ j, ∑ i, W i j = 1) :
    (∑ i, α i * β i ≤ ∑ i, ∑ j, α i * β j * W i j) ∧
      ((∑ i, ∑ j, α i * β j * W i j = ∑ i, α i * β i) →
        ∀ p q : Fin m, α p.succ < α p.castSucc → β q.castSucc < β q.succ →
          ((p : ℕ) ≤ (q : ℕ) →
            ∀ i j : Fin (m + 1), (i : ℕ) ≤ (p : ℕ) → (q : ℕ) < (j : ℕ) → W i j = 0) ∧
          ((q : ℕ) ≤ (p : ℕ) →
            ∀ i j : Fin (m + 1), (p : ℕ) < (i : ℕ) → (j : ℕ) ≤ (q : ℕ) → W i j = 0)) := by
  let M : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j ↦ W i j - if i = j then 1 else 0
  have hMr : ∀ i, ∑ j, M i j = 0 := fun i ↦ by simp [M, Finset.sum_sub_distrib, hWr i]
  have hMc : ∀ j, ∑ i, M i j = 0 := fun j ↦ by simp [M, Finset.sum_sub_distrib, hWc j]
  let S : Fin m → Fin m → ℝ := fun p q ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    if (i : ℕ) ≤ (p : ℕ) ∧ (j : ℕ) ≤ (q : ℕ) then M i j else 0
  have hdiff : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), α i * β j * W i j) -
      (∑ i : Fin (m + 1), α i * β i) = ∑ p : Fin m, ∑ q : Fin m,
        (α p.castSucc - α p.succ) * (β q.succ - β q.castSucc) * (- S p q) := by
    have hterm : ∀ p q : Fin m, (α p.castSucc - α p.succ) * (β q.succ - β q.castSucc) * (- S p q) =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          ((if (i : ℕ) ≤ (p : ℕ) then α p.castSucc - α p.succ else 0) *
            (if (j : ℕ) ≤ (q : ℕ) then β q.castSucc - β q.succ else 0)) * M i j := by
      intro p q; dsimp only [S]
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hip : (i : ℕ) ≤ (p : ℕ) <;> by_cases hjq : (j : ℕ) ≤ (q : ℕ) <;>
        simp [hip, hjq]; ring
    have hR : (∑ p : Fin m, ∑ q : Fin m,
        (α p.castSucc - α p.succ) * (β q.succ - β q.castSucc) * (- S p q)) =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (α i - α (Fin.last m)) * (β j - β (Fin.last m)) * M i j := by
      rw [Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ hterm p q,
        Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm, Finset.sum_comm,
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm,
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [← Finset.sum_mul]
      rw [← Finset.sum_mul_sum, ← sum_sub_last_eq_sum_steps α i, ← sum_sub_last_eq_sum_steps β j]
    have hL : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (α i - α (Fin.last m)) * (β j - β (Fin.last m)) * M i j) =
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), α i * β j * W i j) -
          (∑ i : Fin (m + 1), α i * β i) := by
      have hexp : ∀ i j : Fin (m + 1),
          (α i - α (Fin.last m)) * (β j - β (Fin.last m)) * M i j =
            α i * β j * W i j - (if i = j then α i * β i else 0) -
              α i * β (Fin.last m) * M i j - α (Fin.last m) * β j * M i j +
              α (Fin.last m) * β (Fin.last m) * M i j :=
        fun i j ↦ by by_cases hij : i = j <;> simp [M, hij] <;> ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hz1 : (∑ i, ∑ j, α i * β (Fin.last m) * M i j) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp_rw [mul_assoc, ← Finset.mul_sum, hMr i, mul_zero]
      have hz2 : (∑ i, ∑ j, α (Fin.last m) * β j * M i j) = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun j _ ↦ by simp_rw [mul_assoc, ← Finset.mul_sum, hMc j, mul_zero]
      have hz3 : (∑ i, ∑ j, α (Fin.last m) * β (Fin.last m) * M i j) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp_rw [mul_assoc, ← Finset.mul_sum, hMr i, mul_zero]
      rw [hz1, hz2, hz3, Finset.sum_congr rfl fun i _ ↦
        (by simp : (∑ j, if i = j then α i * β i else 0) = α i * β i)]
      ring
    exact (hR.trans hL).symm
  have hS_formula : ∀ p q : Fin m,
      S p q = (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if (i : ℕ) ≤ (p : ℕ) ∧ (j : ℕ) ≤ (q : ℕ) then W i j else 0) -
        (((min (p : ℕ) (q : ℕ) : ℕ) : ℝ) + 1) := by
    intro p q
    simp only [S]
    simp_rw [fun i j : Fin (m + 1) ↦ (by by_cases h1 : (i : ℕ) ≤ (p : ℕ) ∧ (j : ℕ) ≤ (q : ℕ) <;>
      simp [M, h1] : (if (i : ℕ) ≤ (p : ℕ) ∧ (j : ℕ) ≤ (q : ℕ) then M i j else 0) =
      (if (i : ℕ) ≤ (p : ℕ) ∧ (j : ℕ) ≤ (q : ℕ) then W i j else 0) -
      (if (i : ℕ) ≤ (p : ℕ) ∧ (j : ℕ) ≤ (q : ℕ) then (if i = j then (1 : ℝ) else 0) else 0)),
      Finset.sum_sub_distrib]
    congr 1
    simp_rw [fun i j : Fin (m + 1) ↦ (by by_cases hij : i = j <;> simp [hij, le_min_iff] :
      (if (i : ℕ) ≤ (p : ℕ) ∧ (j : ℕ) ≤ (q : ℕ) then (if i = j then (1 : ℝ) else 0) else 0) =
      if i = j then (if (i : ℕ) ≤ min (p : ℕ) (q : ℕ) then (1 : ℝ) else 0) else 0)]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact sum_ite_val_le (min (p : ℕ) (q : ℕ)) (le_trans (min_le_left _ _) p.isLt.le)
  have hb1 := fun p q ↦ doubly_stochastic_block_le W hW0 hWr p q
  have hb2 := fun p q ↦ doubly_stochastic_block_le (fun j i ↦ W i j) (fun j i ↦ hW0 i j) hWc q p
  have hS_le : ∀ p q : Fin m, S p q ≤ 0 := fun p q ↦ by
    rw [hS_formula p q, sub_nonpos]
    rcases le_total (p : ℕ) (q : ℕ) with hpq | hqp
    · rw [min_eq_left hpq]; exact (hb1 p q).1
    · rw [min_eq_right hqp, Finset.sum_comm]; have h2 := (hb2 p q).1; simpa [and_comm] using h2
  have hterm_nn : ∀ p q : Fin m,
      0 ≤ (α p.castSucc - α p.succ) * (β q.succ - β q.castSucc) * (- S p q) :=
    fun p q ↦ mul_nonneg (mul_nonneg (sub_nonneg.mpr (hα (Fin.castSucc_le_succ p)))
      (sub_nonneg.mpr (hβ (Fin.castSucc_le_succ q)))) (neg_nonneg.mpr (hS_le p q))
  refine ⟨by rw [← sub_nonneg, hdiff]; exact Finset.sum_nonneg fun p _ ↦
    Finset.sum_nonneg fun q _ ↦ hterm_nn p q, fun heq p q hp_lt hq_lt ↦ ?_⟩
  have hpq_z := (Finset.sum_eq_zero_iff_of_nonneg fun q' _ ↦ hterm_nn p q').mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun p' _ ↦
      Finset.sum_nonneg fun q' _ ↦ hterm_nn p' q').mp (by rw [← hdiff, heq, sub_self])
      p (Finset.mem_univ p)) q (Finset.mem_univ q)
  have hSpq : S p q = 0 := by
    rcases mul_eq_zero.mp hpq_z with hab | hs
    · linarith [mul_pos (sub_pos.mpr hp_lt) (sub_pos.mpr hq_lt)]
    · linarith
  rw [hS_formula p q, sub_eq_zero] at hSpq
  refine ⟨fun hpq ↦ (hb1 p q).2 (by rwa [min_eq_left hpq] at hSpq), fun hqp ↦ ?_⟩
  rw [min_eq_right hqp, Finset.sum_comm] at hSpq
  exact fun i j hpi hjq ↦ (hb2 p q).2 (by simpa [and_comm] using hSpq) j i hjq hpi

private lemma exists_step_ne_of_ne {m : ℕ} (f : Fin (m + 1) → ℝ) {j i : Fin (m + 1)}
    (hji : (j : ℕ) < (i : ℕ)) (hne : f j ≠ f i) :
    ∃ p : Fin m, (j : ℕ) ≤ (p : ℕ) ∧ (p : ℕ) < (i : ℕ) ∧ f p.castSucc ≠ f p.succ := by
  by_contra! hall
  have hconst : ∀ d : ℕ, ∀ hd : (j : ℕ) + d ≤ (i : ℕ),
      f ⟨(j : ℕ) + d, Nat.lt_of_le_of_lt hd i.isLt⟩ = f j := by
    intro d; induction d with
    | zero => intro _; exact congrArg f (Fin.ext rfl)
    | succ d ih =>
      intro hd
      let p : Fin m := ⟨(j : ℕ) + d, Nat.lt_of_lt_of_le hd (Nat.lt_succ_iff.mp i.isLt)⟩
      have hp_eq : f p.castSucc = f p.succ := hall p (Nat.le_add_right _ _) (by simp [p]; omega)
      have h1 : (⟨(j : ℕ) + (d + 1), Nat.lt_of_le_of_lt hd i.isLt⟩ : Fin (m + 1)) = p.succ :=
        Fin.ext (by simp [p, add_assoc])
      have h2 : p.castSucc =
          (⟨(j : ℕ) + d, Nat.lt_of_le_of_lt (Nat.le_of_succ_le hd) i.isLt⟩ : Fin (m + 1)) :=
        Fin.ext (by simp [p])
      rw [h1, ← hp_eq, h2, ih (Nat.le_of_succ_le hd)]
  have hi_eq : (⟨(j : ℕ) + ((i : ℕ) - (j : ℕ)),
      Nat.lt_of_le_of_lt (Nat.add_sub_of_le hji.le).le i.isLt⟩ : Fin (m + 1)) = i :=
    Fin.ext (Nat.add_sub_of_le hji.le)
  have hfi := hconst ((i : ℕ) - (j : ℕ)) (Nat.add_sub_of_le hji.le).le
  rw [hi_eq] at hfi; exact hne hfi.symm

private lemma finrank_inf_orthogonal_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {U V : Submodule ℂ E} (hUV : U ≤ V) :
    Module.finrank ℂ ↥(V ⊓ Uᗮ) = Module.finrank ℂ ↥V - Module.finrank ℂ ↥U := by
  have hsup : U ⊔ (V ⊓ Uᗮ) = V := by
    refine le_antisymm (sup_le hUV inf_le_left) fun x hx ↦ ?_
    have hu : U.starProjection x ∈ U := by
      rw [Submodule.starProjection_apply]; exact Submodule.coe_mem _
    rw [← add_sub_cancel (U.starProjection x) x]
    exact Submodule.add_mem_sup hu
      ⟨V.sub_mem hx (hUV hu), Submodule.sub_starProjection_mem_orthogonal x⟩
  have hinf : U ⊓ (V ⊓ Uᗮ) = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨hxU, _, hxUorth⟩
    rw [Submodule.mem_bot, ← inner_self_eq_zero (𝕜 := ℂ)]
    exact (Submodule.mem_orthogonal U x).mp hxUorth x hxU
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U (V ⊓ Uᗮ)
  rw [hsup, hinf, finrank_bot, add_zero] at hdim; omega

private lemma finrank_spanIndices_val_lt {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℂ (EuclideanSpace ℂ (Fin (m + 1))))
    (k : ℕ) (hk : k ≤ m + 1) :
    Module.finrank ℂ
      ↥(b.spanIndices ↑(Finset.univ.filter fun i : Fin (m + 1) ↦ (i : ℕ) < k)) = k := by
  rw [b.finrank_spanIndices, Fin.card_filter_val_lt]; exact min_eq_right hk

private lemma spanIndices_lt_le_of_step_ortho {m : ℕ}
    (u v : OrthonormalBasis (Fin (m + 1)) ℂ (EuclideanSpace ℂ (Fin (m + 1))))
    {P₁ P₂ : Fin m → Prop}
    (horth : ∀ p q : Fin m, P₁ p → P₂ q → (p : ℕ) ≤ (q : ℕ) →
      ∀ i j : Fin (m + 1), (i : ℕ) ≤ (p : ℕ) → (q : ℕ) < (j : ℕ) → ⟪u i, v j⟫_ℂ = 0)
    {JA JB : Finset ℕ}
    (hJA : ∀ k ∈ JA, k = 0 ∨ k = m + 1 ∨ ∃ p : Fin m, k = (p : ℕ) + 1 ∧ P₁ p)
    (hJB : ∀ k ∈ JB, k = 0 ∨ k = m + 1 ∨ ∃ q : Fin m, k = (q : ℕ) + 1 ∧ P₂ q)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ JA) (hk₂ : k₂ ∈ JB) (hk12 : k₁ ≤ k₂) :
    u.spanIndices ↑(Finset.univ.filter fun i : Fin (m + 1) ↦ (i : ℕ) < k₁) ≤
      v.spanIndices ↑(Finset.univ.filter fun j : Fin (m + 1) ↦ (j : ℕ) < k₂) := by
  have hJB_le : ∀ k ∈ JB, k ≤ m + 1 := fun k hk ↦ by
    rcases hJB k hk with rfl | rfl | ⟨q, rfl, _⟩ <;>
      [exact Nat.zero_le _; exact le_rfl; exact Nat.lt_succ_of_lt q.isLt]
  have hQtop : v.spanIndices ↑(Finset.univ.filter fun j : Fin (m + 1) ↦ (j : ℕ) < m + 1) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((finrank_spanIndices_val_lt v (m + 1) le_rfl).trans finrank_euclideanSpace_fin.symm)
  rcases hJA k₁ hk₁ with rfl | rfl | ⟨p, rfl, hp⟩
  · have h0 : u.spanIndices ↑(Finset.univ.filter fun i : Fin (m + 1) ↦ (i : ℕ) < 0) = ⊥ :=
      Submodule.finrank_eq_zero.mp (finrank_spanIndices_val_lt u 0 (Nat.zero_le _))
    rw [h0]; exact bot_le
  · rw [le_antisymm (hJB_le k₂ hk₂) hk12, hQtop]; exact le_top
  · rcases hJB k₂ hk₂ with rfl | rfl | ⟨q, rfl, hq⟩
    · omega
    · rw [hQtop]; exact le_top
    · rw [u.spanIndices_eq_span, Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, v.mem_spanIndices_iff]; intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      rw [v.repr_apply_apply, ← inner_conj_symm,
        horth p q hp hq (by omega) i j (by omega) (by omega), map_zero]

private lemma eigenvector_of_block_mem {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (u : OrthonormalBasis (Fin (m + 1)) ℂ (EuclideanSpace ℂ (Fin (m + 1))))
    {α : Fin (m + 1) → ℝ} (hu : ∀ j, A *ᵥ ⇑(u j) = (α j : ℂ) • ⇑(u j))
    {R : ℕ → Submodule ℂ (EuclideanSpace ℂ (Fin (m + 1)))}
    {J JA : Finset ℕ} (hJA_sub : JA ⊆ J) (h0 : 0 ∈ JA) (hm1 : m + 1 ∈ JA)
    (hstep : ∀ p : Fin m, α p.castSucc ≠ α p.succ → (p : ℕ) + 1 ∈ JA)
    (hR_mono : ∀ k₁ ∈ J, ∀ k₂ ∈ J, k₁ ≤ k₂ → R k₁ ≤ R k₂)
    (hR_eq : ∀ k ∈ JA,
      R k = u.spanIndices ↑(Finset.univ.filter fun j : Fin (m + 1) ↦ (j : ℕ) < k))
    {a b : ℕ} (ha : a ∈ J) (hb : b ∈ J) (hb_le : b ≤ m + 1) (hgap : ∀ k ∈ J, ¬ (a < k ∧ k < b))
    {i : Fin (m + 1)} (hai : a ≤ (i : ℕ)) (hib : (i : ℕ) < b)
    {x : EuclideanSpace ℂ (Fin (m + 1))} (hx : x ∈ R b ⊓ (R a)ᗮ) :
    A *ᵥ ⇑x = (α i : ℂ) • ⇑x := by
  let pLo : ℕ := (JA.filter (· ≤ a)).max' ⟨0, Finset.mem_filter.mpr ⟨h0, Nat.zero_le _⟩⟩
  let pHi : ℕ := (JA.filter (b ≤ ·)).min' ⟨m + 1, Finset.mem_filter.mpr ⟨hm1, hb_le⟩⟩
  have hpLo := Finset.mem_filter.mp
    (Finset.max'_mem (JA.filter (· ≤ a)) ⟨0, Finset.mem_filter.mpr ⟨h0, Nat.zero_le _⟩⟩)
  have hpHi := Finset.mem_filter.mp
    (Finset.min'_mem (JA.filter (b ≤ ·)) ⟨m + 1, Finset.mem_filter.mpr ⟨hm1, hb_le⟩⟩)
  have hx_hi : x ∈ u.spanIndices ↑(Finset.univ.filter fun j : Fin (m + 1) ↦ (j : ℕ) < pHi) := by
    rw [← hR_eq pHi hpHi.1]; exact hR_mono b hb pHi (hJA_sub hpHi.1) hpHi.2 hx.1
  have hx_lo : x ∈ (u.spanIndices ↑(Finset.univ.filter fun j : Fin (m + 1) ↦ (j : ℕ) < pLo))ᗮ := by
    rw [← hR_eq pLo hpLo.1]
    exact Submodule.orthogonal_le (hR_mono pLo (hJA_sub hpLo.1) a ha hpLo.2) hx.2
  have hα_const : ∀ j : Fin (m + 1), u.repr x j ≠ 0 → α j = α i := by
    intro j hj_ne
    have hj_lt : (j : ℕ) < pHi := by
      by_contra! hge; exact hj_ne ((u.mem_spanIndices_iff.mp hx_hi) j (by simpa using hge))
    have hj_ge : pLo ≤ (j : ℕ) := by
      have hmem := u.mem_spanIndices_le_of_mem_orthogonal hx_lo
      by_contra! hlt; exact hj_ne ((u.mem_spanIndices_iff.mp hmem) j (by simpa using hlt))
    by_contra hne
    rcases lt_trichotomy (j : ℕ) (i : ℕ) with hji | hij_eq | hij
    · obtain ⟨p, hjp, hpi, hp_ne⟩ := exists_step_ne_of_ne α hji hne
      have hp1_JA : (p : ℕ) + 1 ∈ JA := hstep p hp_ne
      rcases le_or_gt ((p : ℕ) + 1) a with hle_lo | hgt_lo
      · exact absurd (Finset.le_max' (JA.filter (· ≤ a)) ((p : ℕ) + 1)
          (Finset.mem_filter.mpr ⟨hp1_JA, hle_lo⟩)) (by omega)
      · exact hgap ((p : ℕ) + 1) (hJA_sub hp1_JA) ⟨hgt_lo, by omega⟩
    · exact hne (congrArg α (Fin.ext hij_eq))
    · obtain ⟨p, hip, hpj, hp_ne⟩ := exists_step_ne_of_ne α hij (Ne.symm hne)
      have hp1_JA : (p : ℕ) + 1 ∈ JA := hstep p hp_ne
      rcases lt_or_ge ((p : ℕ) + 1) b with hlt_hi | hge_hi
      · exact hgap ((p : ℕ) + 1) (hJA_sub hp1_JA) ⟨by omega, hlt_hi⟩
      · exact absurd (Finset.min'_le (JA.filter (b ≤ ·)) ((p : ℕ) + 1)
          (Finset.mem_filter.mpr ⟨hp1_JA, hge_hi⟩)) (by omega)
  have hlin : A.toEuclideanLin x = (α i : ℂ) • x := by
    calc A.toEuclideanLin x
        = A.toEuclideanLin (∑ j : Fin (m + 1), u.repr x j • u j) := by rw [u.sum_repr x]
      _ = ∑ j : Fin (m + 1), u.repr x j • A.toEuclideanLin (u j) := by simp only [map_sum, map_smul]
      _ = ∑ j : Fin (m + 1), u.repr x j • ((α j : ℂ) • u j) :=
          Finset.sum_congr rfl fun j _ ↦ by congr 1; ext r; exact congr_fun (hu j) r
      _ = ∑ j : Fin (m + 1), u.repr x j • ((α i : ℂ) • u j) :=
          Finset.sum_congr rfl fun j _ ↦ by
            by_cases hj : u.repr x j = 0 <;> [simp [hj]; rw [hα_const j hj]]
      _ = (α i : ℂ) • ∑ j : Fin (m + 1), u.repr x j • u j := by
          simp_rw [smul_comm (u.repr x _) (α i : ℂ), ← Finset.smul_sum]
      _ = (α i : ℂ) • x := by rw [u.sum_repr x]
  ext r; exact congr_fun (congrArg WithLp.ofLp hlin) r

private lemma trace_mul_eq_sum_orthonormalBasis {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (u v : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) {α β : Fin n → ℝ}
    (hu : ∀ i, A *ᵥ ⇑(u i) = (α i : ℂ) • ⇑(u i))
    (hv : ∀ j, B *ᵥ ⇑(v j) = (β j : ℂ) • ⇑(v j)) :
    Complex.re ((A * B).trace) = ∑ i : Fin n, ∑ j : Fin n, α i * β j * ‖⟪u i, v j⟫_ℂ‖ ^ 2 := by
  let U := unitaryOfOrthonormalBasis u; let V := unitaryOfOrthonormalBasis v
  let Q : Matrix (Fin n) (Fin n) ℂ :=
    star (U : Matrix (Fin n) (Fin n) ℂ) * (V : Matrix (Fin n) (Fin n) ℂ)
  have hQ_entry : ∀ i j : Fin n, Q i j = ⟪u i, v j⟫_ℂ := fun i j ↦ by
    have hu_ent : ∀ r s, (U : Matrix (Fin n) (Fin n) ℂ) r s = (u s) r := fun _ _ ↦ rfl
    have hv_ent : ∀ r s, (V : Matrix (Fin n) (Fin n) ℂ) r s = (v s) r := fun _ _ ↦ rfl
    simp only [Q, Matrix.mul_apply, star_apply, hu_ent, hv_ent, PiLp.inner_apply,
      RCLike.inner_apply]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hassoc :
      ((U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (α i : ℂ)) *
          star (U : Matrix (Fin n) (Fin n) ℂ)) *
        ((V : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun j ↦ (β j : ℂ)) *
          star (V : Matrix (Fin n) (Fin n) ℂ)) =
        (U : Matrix (Fin n) (Fin n) ℂ) *
          (diagonal (fun i ↦ (α i : ℂ)) * Q * diagonal (fun j ↦ (β j : ℂ)) * star Q) *
          star (U : Matrix (Fin n) (Fin n) ℂ) := by
    have hU2 : (U : Matrix (Fin n) (Fin n) ℂ) * star (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
      Unitary.coe_mul_star_self U
    simp only [Q, star_mul, star_star, mul_assoc]; rw [hU2, mul_one]
  have htr_eq : (A * B).trace =
      ∑ i : Fin n, ∑ j : Fin n, ((α i * β j : ℝ) : ℂ) * (Q i j * star (Q i j)) := by
    conv_lhs => rw [eq_conj_diagonal_of_orthonormalBasis u α hu,
      eq_conj_diagonal_of_orthonormalBasis v β hv, hassoc]
    rw [Matrix.trace_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, diagonal_apply,
      ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, star_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; ring
  rw [htr_eq, Complex.re_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.re_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hQ_entry i j]
  have hmul : ⟪u i, v j⟫_ℂ * star ⟪u i, v j⟫_ℂ = ((‖⟪u i, v j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.ofReal_pow] using Complex.mul_conj' ⟪u i, v j⟫_ℂ
  rw [hmul, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma ruhe_trace_and_rigidity {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (∑ i : Fin (Fintype.card (Fin n)), hA.eigenvalues₀ i * hB.eigenvalues₀ i.rev ≤
        Complex.re ((A * B).trace)) ∧
      ((Complex.re ((A * B).trace) =
          ∑ i : Fin (Fintype.card (Fin n)), hA.eigenvalues₀ i * hB.eigenvalues₀ i.rev) →
        ∃ U : Matrix.unitaryGroup (Fin n) ℂ,
          A = (U : Matrix (Fin n) (Fin n) ℂ) *
              diagonal (fun i ↦ (hA.eigenvalues₀ (i.cast (Fintype.card_fin n).symm) : ℂ)) *
              star (U : Matrix (Fin n) (Fin n) ℂ) ∧
          B = (U : Matrix (Fin n) (Fin n) ℂ) *
              diagonal (fun i ↦ (hB.eigenvalues₀ (i.rev.cast (Fintype.card_fin n).symm) : ℂ)) *
              star (U : Matrix (Fin n) (Fin n) ℂ)) := by
  cases n with
  | zero => refine ⟨by simp, fun _ ↦ ⟨1, by ext i; exact i.elim0, by ext i; exact i.elim0⟩⟩
  | succ m =>
    obtain ⟨u, hu⟩ := exists_orthonormalBasis_eigenvalues₀ hA
    obtain ⟨v0, hv0⟩ := exists_orthonormalBasis_eigenvalues₀ hB
    let v := v0.reindex Fin.revPerm
    let α : Fin (m + 1) → ℝ := fun i ↦ hA.eigenvalues₀ (i.cast (Fintype.card_fin (m + 1)).symm)
    let β : Fin (m + 1) → ℝ := fun j ↦ hB.eigenvalues₀ (j.rev.cast (Fintype.card_fin (m + 1)).symm)
    have hv : ∀ j : Fin (m + 1), B *ᵥ ⇑(v j) = (β j : ℂ) • ⇑(v j) := fun j ↦ by
      dsimp only [v, β]; rw [OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply]
      exact hv0 j.rev
    have hα_anti : Antitone α := fun _ _ h ↦ hA.eigenvalues₀_antitone h
    have hβ_mono : Monotone β := fun _ _ h ↦ hB.eigenvalues₀_antitone (Fin.rev_le_rev.mpr h)
    let W : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j ↦ ‖⟪u i, v j⟫_ℂ‖ ^ 2
    have hWr : ∀ i, ∑ j, W i j = 1 := fun i ↦ by
      have h := v.sum_sq_norm_inner_right (u i)
      simp_rw [W, norm_inner_symm (u i)]; rw [u.orthonormal.1 i, one_pow] at h; exact h
    have hWc : ∀ j, ∑ i, W i j = 1 := fun j ↦ by
      have h := u.sum_sq_norm_inner_right (v j); rw [v.orthonormal.1 j, one_pow] at h; exact h
    have htr_W := trace_mul_eq_sum_orthonormalBasis u v hu hv
    have hsum_eig :
        (∑ i : Fin (Fintype.card (Fin (m + 1))), hA.eigenvalues₀ i * hB.eigenvalues₀ i.rev) =
          ∑ i : Fin (m + 1), α i * β i := by
      rw [sum_cast_card]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h2 : (i.cast (Fintype.card_fin (m + 1)).symm).rev =
          i.rev.cast (Fintype.card_fin (m + 1)).symm := Fin.ext (by simp)
      simp only [α, β, h2]
    obtain ⟨hineq, hrig⟩ :=
      abel_sum_doubly_stochastic hα_anti hβ_mono (fun _ _ ↦ sq_nonneg _) hWr hWc
    refine ⟨by rw [htr_W, hsum_eig]; exact hineq, fun heq ↦ ?_⟩
    have hW_zero := hrig (by rw [← htr_W, ← hsum_eig, heq])
    let E := EuclideanSpace ℂ (Fin (m + 1))
    let P : ℕ → Submodule ℂ E := fun k ↦
      u.spanIndices ↑(Finset.univ.filter fun i : Fin (m + 1) ↦ (i : ℕ) < k)
    let Q : ℕ → Submodule ℂ E := fun k ↦
      v.spanIndices ↑(Finset.univ.filter fun j : Fin (m + 1) ↦ (j : ℕ) < k)
    let JA : Finset ℕ := insert 0 (insert (m + 1)
      (((Finset.univ : Finset (Fin m)).filter fun p ↦ α p.succ < α p.castSucc).image
        (fun p : Fin m ↦ (p : ℕ) + 1)))
    let JB : Finset ℕ := insert 0 (insert (m + 1)
      (((Finset.univ : Finset (Fin m)).filter fun q ↦ β q.castSucc < β q.succ).image
        (fun q : Fin m ↦ (q : ℕ) + 1)))
    let J : Finset ℕ := JA ∪ JB
    let R : ℕ → Submodule ℂ E := fun k ↦ if k ∈ JA then P k else Q k
    have hR_A : ∀ k ∈ JA, R k = P k := fun k hk ↦ by dsimp only [R]; split_ifs; rfl
    have hR_nA : ∀ k ∉ JA, R k = Q k := fun k hk ↦ by dsimp only [R]; split_ifs; rfl
    have hJA_mem : ∀ k ∈ JA,
        k = 0 ∨ k = m + 1 ∨ ∃ p : Fin m, k = (p : ℕ) + 1 ∧ α p.succ < α p.castSucc :=
      fun k hk ↦ by simpa [JA, eq_comm, and_comm] using hk
    have hJB_mem : ∀ k ∈ JB,
        k = 0 ∨ k = m + 1 ∨ ∃ q : Fin m, k = (q : ℕ) + 1 ∧ β q.castSucc < β q.succ :=
      fun k hk ↦ by simpa [JB, eq_comm, and_comm] using hk
    have hJA_le : ∀ k ∈ JA, k ≤ m + 1 := fun k hk ↦ by
      rcases hJA_mem k hk with rfl | rfl | ⟨p, rfl, _⟩ <;>
        [exact Nat.zero_le _; exact le_rfl; exact Nat.lt_succ_of_lt p.isLt]
    have hJB_le : ∀ k ∈ JB, k ≤ m + 1 := fun k hk ↦ by
      rcases hJB_mem k hk with rfl | rfl | ⟨q, rfl, _⟩ <;>
        [exact Nat.zero_le _; exact le_rfl; exact Nat.lt_succ_of_lt q.isLt]
    have hJ_le : ∀ k ∈ J, k ≤ m + 1 := fun k hk ↦
      (Finset.mem_union.mp hk).elim (hJA_le k) (hJB_le k)
    have hPQ_le : ∀ k₁ ∈ JA, ∀ k₂ ∈ JB, k₁ ≤ k₂ → P k₁ ≤ Q k₂ := fun k₁ hk₁ k₂ hk₂ ↦
      spanIndices_lt_le_of_step_ortho u v (fun p q hp hq hpq i j hip hqj ↦
        norm_eq_zero.mp (sq_eq_zero_iff.mp ((hW_zero p q hp hq).1 hpq i j hip hqj)))
        hJA_mem hJB_mem hk₁ hk₂
    have hQP_le : ∀ k₁ ∈ JB, ∀ k₂ ∈ JA, k₁ ≤ k₂ → Q k₁ ≤ P k₂ := fun k₁ hk₁ k₂ hk₂ ↦
      spanIndices_lt_le_of_step_ortho v u (fun q p hq hp hqp j i hjq hpi ↦ by
        rw [← inner_conj_symm,
          norm_eq_zero.mp (sq_eq_zero_iff.mp ((hW_zero p q hp hq).2 hqp i j hpi hjq)), map_zero])
        hJB_mem hJA_mem hk₁ hk₂
    have hR_finrank : ∀ k ∈ J, Module.finrank ℂ (R k) = k := fun k hk ↦ by
      by_cases hkA : k ∈ JA
      · rw [hR_A k hkA]; exact finrank_spanIndices_val_lt u k (hJA_le k hkA)
      · rw [hR_nA k hkA]; exact finrank_spanIndices_val_lt v k (hJ_le k hk)
    have hR_mono : ∀ k₁ ∈ J, ∀ k₂ ∈ J, k₁ ≤ k₂ → R k₁ ≤ R k₂ := by
      intro k₁ hk₁ k₂ hk₂ hk12
      by_cases h1 : k₁ ∈ JA <;> by_cases h2 : k₂ ∈ JA
      · rw [hR_A k₁ h1, hR_A k₂ h2]
        exact u.spanIndices_mono fun i hi ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
      · rw [hR_A k₁ h1, hR_nA k₂ h2]
        exact hPQ_le k₁ h1 k₂ ((Finset.mem_union.mp hk₂).resolve_left h2) hk12
      · rw [hR_nA k₁ h1, hR_A k₂ h2]
        exact hQP_le k₁ ((Finset.mem_union.mp hk₁).resolve_left h1) k₂ h2 hk12
      · rw [hR_nA k₁ h1, hR_nA k₂ h2]
        exact v.spanIndices_mono fun j hj ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
    have hR_eq_Q : ∀ k ∈ JB, R k = Q k := fun k hkB ↦ by
      by_cases hkA : k ∈ JA
      · rw [hR_A k hkA]; exact le_antisymm (hPQ_le k hkA k hkB le_rfl) (hQP_le k hkB k hkA le_rfl)
      · exact hR_nA k hkA
    let blockSub : ℕ → ℕ → Submodule ℂ E := fun a b ↦ R b ⊓ (R a)ᗮ
    have h0J : 0 ∈ J := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    have hm1J : m + 1 ∈ J :=
      Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    let kLo : Fin (m + 1) → ℕ := fun i ↦
      (J.filter (· ≤ (i : ℕ))).max' ⟨0, Finset.mem_filter.mpr ⟨h0J, Nat.zero_le _⟩⟩
    let kHi : Fin (m + 1) → ℕ := fun i ↦
      (J.filter ((i : ℕ) < ·)).min' ⟨m + 1, Finset.mem_filter.mpr ⟨hm1J, i.isLt⟩⟩
    have hkLo_mem : ∀ i : Fin (m + 1), kLo i ∈ J :=
      fun i ↦ (Finset.mem_filter.mp (Finset.max'_mem _ _)).1
    have hkLo_le : ∀ i : Fin (m + 1), kLo i ≤ (i : ℕ) := fun i ↦
      (Finset.mem_filter.mp (Finset.max'_mem (J.filter (· ≤ (i : ℕ)))
        ⟨0, Finset.mem_filter.mpr ⟨h0J, Nat.zero_le _⟩⟩)).2
    have hkHi_mem : ∀ i : Fin (m + 1), kHi i ∈ J :=
      fun i ↦ (Finset.mem_filter.mp (Finset.min'_mem _ _)).1
    have hkHi_gt : ∀ i : Fin (m + 1), (i : ℕ) < kHi i := fun i ↦
      (Finset.mem_filter.mp (Finset.min'_mem (J.filter ((i : ℕ) < ·))
        ⟨m + 1, Finset.mem_filter.mpr ⟨hm1J, i.isLt⟩⟩)).2
    have hk_gap : ∀ i : Fin (m + 1), ∀ k ∈ J, ¬ (kLo i < k ∧ k < kHi i) := by
      intro i k hk ⟨h1, h2⟩; rcases le_or_gt k (i : ℕ) with hki | hik
      · have := Finset.le_max' (J.filter (· ≤ (i : ℕ))) k (Finset.mem_filter.mpr ⟨hk, hki⟩)
        dsimp only [kLo] at h1; omega
      · have := Finset.min'_le (J.filter ((i : ℕ) < ·)) k (Finset.mem_filter.mpr ⟨hk, hik⟩)
        dsimp only [kHi] at h2; omega
    have hk_trich : ∀ i₁ i₂ : Fin (m + 1),
        (kLo i₁ = kLo i₂ ∧ kHi i₁ = kHi i₂) ∨ kHi i₁ ≤ kLo i₂ ∨ kHi i₂ ≤ kLo i₁ := by
      intro i₁ i₂
      by_cases h12 : kHi i₁ ≤ kLo i₂; · exact Or.inr (Or.inl h12)
      by_cases h21 : kHi i₂ ≤ kLo i₁; · exact Or.inr (Or.inr h21)
      refine Or.inl ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
      · by_contra! hlt; exact hk_gap i₂ (kLo i₁) (hkLo_mem i₁) ⟨hlt, by omega⟩
      · by_contra! hlt; exact hk_gap i₁ (kLo i₂) (hkLo_mem i₂) ⟨hlt, by omega⟩
      · by_contra! hlt; exact hk_gap i₁ (kHi i₂) (hkHi_mem i₂) ⟨by omega, hlt⟩
      · by_contra! hlt; exact hk_gap i₂ (kHi i₁) (hkHi_mem i₁) ⟨by omega, hlt⟩
    have hblock_finrank : ∀ i, Module.finrank ℂ (blockSub (kLo i) (kHi i)) = kHi i - kLo i := by
      intro i
      have hle := hR_mono _ (hkLo_mem i) _ (hkHi_mem i)
        (by have := hkLo_le i; have := hkHi_gt i; omega)
      rw [finrank_inf_orthogonal_of_le hle, hR_finrank _ (hkHi_mem i), hR_finrank _ (hkLo_mem i)]
    let bBlock := fun a b ↦ stdOrthonormalBasis ℂ (blockSub a b)
    have hr : ∀ i : Fin (m + 1),
        (i : ℕ) - kLo i < Module.finrank ℂ (blockSub (kLo i) (kHi i)) := fun i ↦ by
      rw [hblock_finrank i]; have := hkLo_le i; have := hkHi_gt i; omega
    let w : Fin (m + 1) → E := fun i ↦
      ((bBlock (kLo i) (kHi i) ⟨(i : ℕ) - kLo i, hr i⟩ : blockSub (kLo i) (kHi i)) : E)
    have hw_mem : ∀ i, w i ∈ blockSub (kLo i) (kHi i) := fun i ↦ (bBlock _ _ _).2
    have hblock_inner : ∀ {a₁ b₁ a₂ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (r₁ : Fin (Module.finrank ℂ (blockSub a₁ b₁)))
        (r₂ : Fin (Module.finrank ℂ (blockSub a₂ b₂))),
        ⟪((bBlock a₁ b₁ r₁ : blockSub a₁ b₁) : E),
          ((bBlock a₂ b₂ r₂ : blockSub a₂ b₂) : E)⟫_ℂ =
          if (r₁ : ℕ) = (r₂ : ℕ) then 1 else 0 := by
      rintro a b _ _ rfl rfl r₁ r₂
      rw [← Submodule.coe_inner, (orthonormal_iff_ite.mp (bBlock a b).orthonormal) r₁ r₂]
      simp only [Fin.ext_iff]
    have hw_orth : Orthonormal ℂ w := by
      rw [orthonormal_iff_ite]; intro i₁ i₂
      rcases hk_trich i₁ i₂ with ⟨ha, hb⟩ | h12 | h21
      · dsimp only [w]
        rw [hblock_inner ha hb ⟨(i₁ : ℕ) - kLo i₁, hr i₁⟩ ⟨(i₂ : ℕ) - kLo i₂, hr i₂⟩]
        have hle1 := hkLo_le i₁; have hle2 := hkLo_le i₂
        have hiff : ((i₁ : ℕ) - kLo i₁ = (i₂ : ℕ) - kLo i₂) ↔ i₁ = i₂ := by
          rw [Fin.ext_iff]; omega
        simp only [hiff]
      · have hne : i₁ ≠ i₂ := by
          have := hkHi_gt i₁; have := hkLo_le i₂; intro h; subst h; omega
        simp only [hne, ↓reduceIte]
        exact (Submodule.mem_orthogonal _ _).mp (hw_mem i₂).2 (w i₁)
          (hR_mono _ (hkHi_mem i₁) _ (hkLo_mem i₂) h12 (hw_mem i₁).1)
      · have hne : i₁ ≠ i₂ := by
          have := hkLo_le i₁; have := hkHi_gt i₂; intro h; subst h; omega
        simp only [hne, ↓reduceIte]
        have h0 : ⟪w i₂, w i₁⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp (hw_mem i₁).2 (w i₂)
          (hR_mono _ (hkHi_mem i₂) _ (hkLo_mem i₁) h21 (hw_mem i₂).1)
        rw [← inner_conj_symm, h0, map_zero]
    have hspan_top : ⊤ ≤ Submodule.span ℂ (Set.range w) := by
      refine le_of_eq (Submodule.eq_top_of_finrank_eq ?_).symm
      rw [finrank_span_eq_card hw_orth.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin]
    let bSim := OrthonormalBasis.mk hw_orth hspan_top
    have hbSim_apply : ∀ i, bSim i = w i :=
      fun i ↦ congr_fun (OrthonormalBasis.coe_mk hw_orth hspan_top) i
    have hwA : ∀ i : Fin (m + 1), A *ᵥ ⇑(bSim i) = (α i : ℂ) • ⇑(bSim i) := fun i ↦ by
      rw [hbSim_apply]
      exact eigenvector_of_block_mem u hu Finset.subset_union_left (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (fun p hp ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨p, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, lt_of_le_of_ne (hα_anti (Fin.castSucc_le_succ p)) hp.symm⟩, rfl⟩)))
        hR_mono hR_A (hkLo_mem i) (hkHi_mem i) (hJ_le _ (hkHi_mem i)) (hk_gap i)
        (hkLo_le i) (hkHi_gt i) (hw_mem i)
    have hwB : ∀ i : Fin (m + 1), B *ᵥ ⇑(bSim i) = (β i : ℂ) • ⇑(bSim i) := fun i ↦ by
      rw [hbSim_apply]
      exact eigenvector_of_block_mem v hv Finset.subset_union_right (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (fun q hq ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨q, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, lt_of_le_of_ne (hβ_mono (Fin.castSucc_le_succ q)) hq⟩, rfl⟩)))
        hR_mono hR_eq_Q (hkLo_mem i) (hkHi_mem i) (hJ_le _ (hkHi_mem i)) (hk_gap i)
        (hkLo_le i) (hkHi_gt i) (hw_mem i)
    exact ⟨unitaryOfOrthonormalBasis bSim,
      eq_conj_diagonal_of_orthonormalBasis bSim α hwA,
      eq_conj_diagonal_of_orthonormalBasis bSim β hwB⟩

/-- **Ruhe's trace inequality:** `Re tr(A * B) ≥ ∑ i, λ_i^↓(A) * λ_i^↑(B)` for Hermitian `A, B`
of arbitrary dimension `n : ℕ`. -/
theorem IsHermitian.re_trace_mul_ge {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∑ i : Fin (Fintype.card (Fin n)), hA.eigenvalues₀ i * hB.eigenvalues₀ i.rev ≤
      Complex.re ((A * B).trace) :=
  (ruhe_trace_and_rigidity hA hB).1

/-- **Ruhe's trace equality characterization** for complex Hermitian `n × n` matrices:
equality holds iff `A` and `B` are simultaneously unitarily diagonalizable with decreasing
eigenvalues of `A` aligned with increasing eigenvalues of `B`. -/
theorem IsHermitian.re_trace_mul_eq_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Complex.re ((A * B).trace) =
        ∑ i : Fin (Fintype.card (Fin n)), hA.eigenvalues₀ i * hB.eigenvalues₀ i.rev) ↔
      ∃ U : Matrix.unitaryGroup (Fin n) ℂ,
        A = (U : Matrix (Fin n) (Fin n) ℂ) *
            diagonal (fun i ↦ (hA.eigenvalues₀ (i.cast (Fintype.card_fin n).symm) : ℂ)) *
            star (U : Matrix (Fin n) (Fin n) ℂ) ∧
        B = (U : Matrix (Fin n) (Fin n) ℂ) *
            diagonal (fun i ↦ (hB.eigenvalues₀ (i.rev.cast (Fintype.card_fin n).symm) : ℂ)) *
            star (U : Matrix (Fin n) (Fin n) ℂ) := by
  refine ⟨(ruhe_trace_and_rigidity hA hB).2, fun ⟨U, hUA, hUB⟩ ↦ ?_⟩
  have hAB : (A * B).trace = ∑ i : Fin n,
      ((hA.eigenvalues₀ (i.cast (Fintype.card_fin n).symm) *
        hB.eigenvalues₀ (i.rev.cast (Fintype.card_fin n).symm) : ℝ) : ℂ) := by
    conv_lhs => rw [hUA, hUB]
    rw [conj_diagonal_mul_conj_diagonal, trace_conj_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast; rfl
  rw [hAB, Complex.re_sum, sum_cast_card]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrev : (i.cast (Fintype.card_fin n).symm).rev = i.rev.cast (Fintype.card_fin n).symm :=
    Fin.ext (by simp)
  rw [Complex.ofReal_re, hrev]

private lemma re_trace_sq_eq_sum_sq_eigenvalues₀ {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) :
    Complex.re ((M * M).trace) = ∑ i : Fin (Fintype.card (Fin n)), hM.eigenvalues₀ i ^ 2 := by
  obtain ⟨U, hUM⟩ := exists_eigenvectorUnitary_eigenvalues₀ hM
  have htr : (M * M).trace = ∑ i : Fin n,
      ((hM.eigenvalues₀ (i.cast (Fintype.card_fin n).symm) ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [hUM]; rw [conj_diagonal_mul_conj_diagonal, trace_conj_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast; ring
  rw [htr, Complex.re_sum, sum_cast_card]; simp only [Complex.ofReal_re]

/-- **Simultaneous aligned unitary diagonalization** from additive sorted-spectrum equality. -/
theorem IsHermitian.exists_common_eigenvectorUnitary_of_incSort_add_eq {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsort : TauCeti.incSort (hA.add hB).eigenvalues₀ =
      TauCeti.incSort (fun i ↦ hA.eigenvalues₀ i + hB.eigenvalues₀ i.rev)) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ,
      A = (U : Matrix (Fin n) (Fin n) ℂ) *
          diagonal (fun i ↦ (hA.eigenvalues₀ (i.cast (Fintype.card_fin n).symm) : ℂ)) *
          star (U : Matrix (Fin n) (Fin n) ℂ) ∧
      B = (U : Matrix (Fin n) (Fin n) ℂ) *
          diagonal (fun i ↦ (hB.eigenvalues₀ (i.rev.cast (Fintype.card_fin n).symm) : ℂ)) *
          star (U : Matrix (Fin n) (Fin n) ℂ) := by
  obtain ⟨σ, hσ⟩ := TauCeti.incSort_eq_iff_exists_perm.mp hsort
  have hsq_sum :
      (∑ i : Fin (Fintype.card (Fin n)), (hA.add hB).eigenvalues₀ i ^ 2) =
        ∑ i : Fin (Fintype.card (Fin n)), (hA.eigenvalues₀ i + hB.eigenvalues₀ i.rev) ^ 2 := by
    rw [hσ]; exact Equiv.sum_comp σ (fun i ↦ (hA.eigenvalues₀ i + hB.eigenvalues₀ i.rev) ^ 2)
  have hrevB :
      (∑ i : Fin (Fintype.card (Fin n)), hB.eigenvalues₀ i.rev ^ 2) =
        ∑ i : Fin (Fintype.card (Fin n)), hB.eigenvalues₀ i ^ 2 :=
    Equiv.sum_comp Fin.revPerm (fun i ↦ hB.eigenvalues₀ i ^ 2)
  have htr_expand :
      Complex.re (((A + B) * (A + B)).trace) =
        Complex.re ((A * A).trace) + 2 * Complex.re ((A * B).trace) +
          Complex.re ((B * B).trace) := by
    have hmat : (A + B) * (A + B) = A * A + A * B + B * A + B * B := by
      simp only [Matrix.add_mul, Matrix.mul_add]; abel
    rw [hmat, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_comm B A]
    simp only [Complex.add_re]; ring
  have htr_AB :
      Complex.re ((A * B).trace) =
        ∑ i : Fin (Fintype.card (Fin n)), hA.eigenvalues₀ i * hB.eigenvalues₀ i.rev := by
    have h1 := re_trace_sq_eq_sum_sq_eigenvalues₀ (hA.add hB)
    have h2 := re_trace_sq_eq_sum_sq_eigenvalues₀ hA
    have h3 := re_trace_sq_eq_sum_sq_eigenvalues₀ hB
    have hexp :
        (∑ i : Fin (Fintype.card (Fin n)), (hA.eigenvalues₀ i + hB.eigenvalues₀ i.rev) ^ 2) =
          (∑ i : Fin (Fintype.card (Fin n)), hA.eigenvalues₀ i ^ 2) +
            2 * (∑ i : Fin (Fintype.card (Fin n)), hA.eigenvalues₀ i * hB.eigenvalues₀ i.rev) +
            (∑ i : Fin (Fintype.card (Fin n)), hB.eigenvalues₀ i.rev ^ 2) := by
      have hterm : ∀ i : Fin (Fintype.card (Fin n)),
          (hA.eigenvalues₀ i + hB.eigenvalues₀ i.rev) ^ 2 =
            hA.eigenvalues₀ i ^ 2 + 2 * (hA.eigenvalues₀ i * hB.eigenvalues₀ i.rev) +
              hB.eigenvalues₀ i.rev ^ 2 := fun i ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  exact (hA.re_trace_mul_eq_iff hB).mp htr_AB

/-! ### 3. Trace-of-inverse-sum lower bound, equality characterization, and uniqueness -/

private lemma sum_eigenvalues₀_eq_re_trace' {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) :
    ∑ i : Fin (Fintype.card (Fin n)), hM.eigenvalues₀ i = Complex.re M.trace := by
  have htr : Complex.re M.trace = ∑ i, hM.eigenvalues i := by
    simpa [Matrix.trace] using congrArg Complex.re hM.trace_eq_sum_eigenvalues
  rw [htr]; let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  refine Finset.sum_bij (fun i _ ↦ e i) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun j _ ↦ ⟨e.symm j, Finset.mem_univ _, e.apply_symm_apply j⟩)
    (fun i _ ↦ (hM.eigenvalues_apply_equivOfCardEq i).symm)

private lemma add_inv_majorizedBy_and_trace {n : ℕ} {A C : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hC : C.PosDef) :
    let hAC : (A + C⁻¹).PosDef := hC.inv.posSemidef_add hA
    TauCeti.MajorizedBy
        (fun i ↦ hA.1.eigenvalues₀ i + (hC.1.eigenvalues₀ i)⁻¹) hAC.1.eigenvalues₀ ∧
      Complex.re ((A + C⁻¹)⁻¹.trace) =
        ∑ i : Fin (Fintype.card (Fin n)), (hAC.1.eigenvalues₀ i)⁻¹ := by
  intro hAC; refine ⟨?_, ?_⟩
  · have h0 := hA.1.eigenvalues₀_add_majorizes hC.inv.1
    have hfun : (fun i ↦ hA.1.eigenvalues₀ i + hC.inv.1.eigenvalues₀ i.rev) =
        fun i ↦ hA.1.eigenvalues₀ i + (hC.1.eigenvalues₀ i)⁻¹ := by
      ext i; rw [eigenvalues₀_inv_apply hC i.rev, Fin.rev_rev]
    rwa [hfun] at h0
  · rw [← sum_eigenvalues₀_eq_re_trace' hAC.inv.1]
    simp_rw [eigenvalues₀_inv_apply hAC]
    exact Equiv.sum_comp Fin.revPerm (fun i ↦ (hAC.1.eigenvalues₀ i)⁻¹)

/-- **Trace-of-inverse-sum lower bound:** for `A ≥ 0` and `C > 0`,
`∑ i, (λ_i^↓(A) + λ_i^↓(C)⁻¹)⁻¹ ≤ Re tr((A + C⁻¹)⁻¹)`. -/
theorem PosSemidef.trace_add_inv_ge_sum_eigenvalues₀ {n : ℕ} {A C : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hC : C.PosDef) :
    ∑ i : Fin n,
        (hA.1.eigenvalues₀ (i.cast (Fintype.card_fin n).symm) +
          (hC.1.eigenvalues₀ (i.cast (Fintype.card_fin n).symm))⁻¹)⁻¹ ≤
      Complex.re ((A + C⁻¹)⁻¹.trace) := by
  have hAC : (A + C⁻¹).PosDef := hC.inv.posSemidef_add hA
  obtain ⟨hmaj, htr⟩ := add_inv_majorizedBy_and_trace hA hC
  have hkar := hmaj.sum_inv_ge (fun i ↦ posDef_eigenvalues₀_pos hAC i)
  rw [htr, ← sum_cast_card (fun i ↦ (hA.1.eigenvalues₀ i + (hC.1.eigenvalues₀ i)⁻¹)⁻¹)]
  exact hkar

/-- **Trace-of-inverse-sum equality characterization** for `A ≥ 0` and `C > 0`: equality holds
iff `A` and `C` are simultaneously unitarily diagonalizable in the same decreasing eigenvalue
order. -/
theorem PosSemidef.trace_add_inv_eq_iff {n : ℕ} {A C : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hC : C.PosDef) :
    (Complex.re ((A + C⁻¹)⁻¹.trace) =
      ∑ i : Fin n,
        (hA.1.eigenvalues₀ (i.cast (Fintype.card_fin n).symm) +
          (hC.1.eigenvalues₀ (i.cast (Fintype.card_fin n).symm))⁻¹)⁻¹) ↔
      ∃ U : Matrix.unitaryGroup (Fin n) ℂ,
        A = (U : Matrix (Fin n) (Fin n) ℂ) *
            diagonal (fun i ↦ (hA.1.eigenvalues₀ (i.cast (Fintype.card_fin n).symm) : ℂ)) *
            star (U : Matrix (Fin n) (Fin n) ℂ) ∧
        C = (U : Matrix (Fin n) (Fin n) ℂ) *
            diagonal (fun i ↦ (hC.1.eigenvalues₀ (i.cast (Fintype.card_fin n).symm) : ℂ)) *
            star (U : Matrix (Fin n) (Fin n) ℂ) := by
  have hAC : (A + C⁻¹).PosDef := hC.inv.posSemidef_add hA
  obtain ⟨hmaj, htr⟩ := add_inv_majorizedBy_and_trace hA hC
  refine ⟨fun heq ↦ ?_, fun ⟨U, hUA, hUC⟩ ↦ ?_⟩
  · have hsum_eq :
        (∑ i, (hA.1.eigenvalues₀ i + (hC.1.eigenvalues₀ i)⁻¹)⁻¹) =
          ∑ i, (hAC.1.eigenvalues₀ i)⁻¹ := by
      rw [sum_cast_card (fun i ↦ (hA.1.eigenvalues₀ i + (hC.1.eigenvalues₀ i)⁻¹)⁻¹), ← htr, heq]
    have hsort : TauCeti.incSort (hA.1.add hC.inv.1).eigenvalues₀ =
        TauCeti.incSort (fun i ↦ hA.1.eigenvalues₀ i + hC.inv.1.eigenvalues₀ i.rev) := by
      have hkar_eq := (hmaj.sum_inv_eq_iff (fun i ↦ posDef_eigenvalues₀_pos hAC i)).mp hsum_eq
      have hfun : (fun i ↦ hA.1.eigenvalues₀ i + hC.inv.1.eigenvalues₀ i.rev) =
          fun i ↦ hA.1.eigenvalues₀ i + (hC.1.eigenvalues₀ i)⁻¹ := by
        ext i; rw [eigenvalues₀_inv_apply hC i.rev, Fin.rev_rev]
      rw [hfun]; exact hkar_eq.symm
    obtain ⟨U, hUA, hUCinv⟩ :=
      hA.1.exists_common_eigenvectorUnitary_of_incSort_add_eq hC.inv.1 hsort
    refine ⟨U, hUA, ?_⟩
    let dC : Fin n → ℝ := fun i ↦ hC.1.eigenvalues₀ (i.cast (Fintype.card_fin n).symm)
    have hdC_pos : ∀ i : Fin n, 0 < dC i := fun i ↦ posDef_eigenvalues₀_pos hC _
    have hUCinv' : C⁻¹ = (U : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun i ↦ ((dC i)⁻¹ : ℂ)) * star (U : Matrix (Fin n) (Fin n) ℂ) := by
      refine hUCinv.trans ?_; congr 3; ext i
      have hrev : (i.rev.cast (Fintype.card_fin n).symm).rev = i.cast (Fintype.card_fin n).symm :=
        Fin.ext (by simp only [Fin.val_rev, Fin.val_cast, Fintype.card_fin]; omega)
      rw [eigenvalues₀_inv_apply hC, hrev]; dsimp only [dC]; rw [Complex.ofReal_inv]
    have hCinv_inv := conj_diagonal_inv U (fun i ↦ (dC i)⁻¹) (fun i ↦ inv_ne_zero (hdC_pos i).ne')
    simp only [Complex.ofReal_inv, inv_inv] at hCinv_inv
    have hC_eq : C = (C⁻¹)⁻¹ :=
      (Matrix.inv_eq_right_inv
        (Matrix.nonsing_inv_mul C ((Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit))).symm
    calc C = (C⁻¹)⁻¹ := hC_eq
      _ = ((U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ ((dC i)⁻¹ : ℂ)) *
            star (U : Matrix (Fin n) (Fin n) ℂ))⁻¹ := by rw [hUCinv']
      _ = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (dC i : ℂ)) *
            star (U : Matrix (Fin n) (Fin n) ℂ) := hCinv_inv
  · let dA : Fin n → ℝ := fun i ↦ hA.1.eigenvalues₀ (i.cast (Fintype.card_fin n).symm)
    let dC : Fin n → ℝ := fun i ↦ hC.1.eigenvalues₀ (i.cast (Fintype.card_fin n).symm)
    have hdA_nonneg : ∀ i : Fin n, 0 ≤ dA i := fun i ↦ hA.eigenvalues₀_nonneg _
    have hdC_pos : ∀ i : Fin n, 0 < dC i := fun i ↦ posDef_eigenvalues₀_pos hC _
    have hUCinv : C⁻¹ = (U : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun i ↦ ((dC i)⁻¹ : ℂ)) * star (U : Matrix (Fin n) (Fin n) ℂ) := by
      conv_lhs => rw [hUC]; exact conj_diagonal_inv U dC (fun i ↦ (hdC_pos i).ne')
    have hUAC : A + C⁻¹ = (U : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun i ↦ ((dA i + (dC i)⁻¹ : ℝ) : ℂ)) *
        star (U : Matrix (Fin n) (Fin n) ℂ) := by
      conv_lhs => rw [hUA, hUCinv]; simp only [← Matrix.mul_add, ← Matrix.add_mul]
      have hdiag : (diagonal fun i : Fin n ↦ (dA i : ℂ)) +
          diagonal (fun i : Fin n ↦ ((dC i)⁻¹ : ℂ)) =
          diagonal fun i : Fin n ↦ ((dA i + (dC i)⁻¹ : ℝ) : ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij, dA, dC]
      rw [hdiag]
    have hUACinv : (A + C⁻¹)⁻¹ = (U : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun i ↦ (((dA i + (dC i)⁻¹)⁻¹ : ℝ) : ℂ)) *
        star (U : Matrix (Fin n) (Fin n) ℂ) := by
      have h := conj_diagonal_inv U (fun i ↦ dA i + (dC i)⁻¹)
        (fun i ↦ (add_pos_of_nonneg_of_pos (hdA_nonneg i) (inv_pos.mpr (hdC_pos i))).ne')
      simp only [Complex.ofReal_inv] at h ⊢; rw [← hUAC] at h; exact h
    rw [hUACinv, trace_conj_diagonal, Complex.re_sum]; simp only [Complex.ofReal_re]; rfl

/-- **Uniqueness of aligned diagonalization under simple spectrum** of `C`. -/
theorem PosSemidef.eq_conj_diagonal_of_trace_add_inv_eq_of_strictAnti {n : ℕ}
    {A C : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hC : C.PosDef)
    (hstrict : StrictAnti hC.1.eigenvalues₀)
    (heq : Complex.re ((A + C⁻¹)⁻¹.trace) =
      ∑ i : Fin n,
        (hA.1.eigenvalues₀ (i.cast (Fintype.card_fin n).symm) +
          (hC.1.eigenvalues₀ (i.cast (Fintype.card_fin n).symm))⁻¹)⁻¹)
    (U : Matrix.unitaryGroup (Fin n) ℂ)
    (hU : C = (U : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun i ↦ (hC.1.eigenvalues₀ (i.cast (Fintype.card_fin n).symm) : ℂ)) *
        star (U : Matrix (Fin n) (Fin n) ℂ)) :
    A = (U : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun i ↦ (hA.1.eigenvalues₀ (i.cast (Fintype.card_fin n).symm) : ℂ)) *
        star (U : Matrix (Fin n) (Fin n) ℂ) := by
  obtain ⟨V, hVA, hVC⟩ := (hA.trace_add_inv_eq_iff hC).mp heq
  let U₀ : Matrix (Fin n) (Fin n) ℂ := U; let V₀ : Matrix (Fin n) (Fin n) ℂ := V
  have hU1 : star U₀ * U₀ = 1 := Unitary.coe_star_mul_self U
  have hU2 : U₀ * star U₀ = 1 := Unitary.coe_mul_star_self U
  have hV1 : star V₀ * V₀ = 1 := Unitary.coe_star_mul_self V
  have hV2 : V₀ * star V₀ = 1 := Unitary.coe_mul_star_self V
  let dA : Fin n → ℂ := fun i ↦ (hA.1.eigenvalues₀ (i.cast (Fintype.card_fin n).symm) : ℂ)
  let dC : Fin n → ℂ := fun i ↦ (hC.1.eigenvalues₀ (i.cast (Fintype.card_fin n).symm) : ℂ)
  let W : Matrix (Fin n) (Fin n) ℂ := star U₀ * V₀
  have hW_mul_star : W * star W = 1 := by
    calc W * star W
        = star U₀ * (V₀ * star V₀) * U₀ := by simp only [W, star_mul, star_star, mul_assoc]
      _ = star U₀ * U₀ := by rw [hV2, mul_one]
      _ = 1 := hU1
  have hcomm : diagonal dC * W = W * diagonal dC := by
    calc diagonal dC * W = (star U₀ * U₀) * diagonal dC * (star U₀ * V₀) := by rw [hU1, one_mul]
      _ = star U₀ * (U₀ * diagonal dC * star U₀) * V₀ := by simp only [mul_assoc]
      _ = star U₀ * (V₀ * diagonal dC * star V₀) * V₀ := by rw [← hU, ← hVC]
      _ = (star U₀ * V₀) * diagonal dC * (star V₀ * V₀) := by simp only [mul_assoc]
      _ = W * diagonal dC := by rw [hV1, mul_one]
  have hW_off : ∀ i j : Fin n, i ≠ j → W i j = 0 := fun i j hij ↦ by
    have hent := congr_fun (congr_fun hcomm i) j
    simp only [diagonal_mul, mul_diagonal] at hent
    have hd_ne : dC i ≠ dC j := fun heq_d ↦ hij (Fin.ext (Fin.mk.inj
      (hstrict.injective (Complex.ofReal_injective heq_d))))
    exact (mul_eq_zero.mp (by linear_combination hent : (dC i - dC j) * W i j = 0)).resolve_left
      (sub_ne_zero.mpr hd_ne)
  have hW_diag : W = diagonal (fun i ↦ W i i) := by
    ext i j; rw [diagonal_apply]; split_ifs with hij
    · subst hij; rfl
    · exact hW_off i j hij
  have hW_diagA : W * diagonal dA * star W = diagonal dA := by
    have hW_star : star W = diagonal (fun i ↦ star (W i i)) := by
      ext i j; simp only [star_apply, diagonal_apply]; split_ifs with hij
      · subst hij; rfl
      · rw [hW_off j i (Ne.symm hij), star_zero]
    have hW1 : diagonal (fun i ↦ W i i * star (W i i)) = 1 := by
      calc diagonal (fun i ↦ W i i * star (W i i))
          = diagonal (fun i ↦ W i i) * diagonal (fun i ↦ star (W i i)) :=
              (diagonal_mul_diagonal _ _).symm
        _ = W * star W := by rw [← hW_diag, ← hW_star]
        _ = 1 := hW_mul_star
    have hmul : (fun i ↦ W i i * dA i * star (W i i)) =
        fun i ↦ (W i i * star (W i i)) * dA i := funext fun i ↦ by ring
    have h1 : W * diagonal dA = diagonal (fun i ↦ W i i * dA i) := by
      rw [hW_diag, diagonal_mul_diagonal]; simp
    rw [h1, hW_star, diagonal_mul_diagonal, hmul, ← diagonal_mul_diagonal, hW1, one_mul]
  calc A = (U₀ * star U₀) * (V₀ * diagonal dA * star V₀) * (U₀ * star U₀) := by
          rw [hU2, one_mul, mul_one, hVA]
    _ = U₀ * (W * diagonal dA * star W) * star U₀ := by
          simp only [W, star_mul, star_star, mul_assoc]
    _ = U₀ * diagonal dA * star U₀ := by rw [hW_diagA]

end Matrix
