/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ComplexHessian.GardingCone
public import PaperLib.Geometry.ComplexGeometricAnalysis.KHessianCone

import PaperLib.Analysis.NonlinearPotentialPDE.HessianConeDuality
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Gårding Concavity, Diagonal Pinching, and Mixed-Wedge Inequalities for Complex $k$-Hessians

Pointwise algebraic and differential-geometric inequalities for complex $k$-Hessian operators on a
Kähler manifold $(M, \sigma)$ of complex dimension $n$:

1. **Hermitian diagonal pinching majorization**
   (`Complex.hermitianElemSymm_le_elemSymmMatrix_diag`):
   for every Hermitian matrix $H \in \overline{\Gamma}_k(\mathbb{C}^n)$, its real diagonal
   pinching $D = \mathrm{diag}(\mathrm{Re}\, H_{11}, \dots, \mathrm{Re}\, H_{nn})$ belongs to
   $\overline{\Gamma}_k(\mathbb{R}^n)$ and satisfies $S_k(H) \le S_k(D)$.
2. **Semipositive monotonicity**:
   `TauCeti.mixedWedgeRatio_nonneg_of_isNonneg`, `TauCeti.isKPositive_add_of_isNonneg`, and
   `TauCeti.wedgePowerRatio_le_add_of_isNonneg`.
3. **Linearized Gårding mixed-wedge inequality and $1/k$-concavity**:
   - `TauCeti.mixedWedgeRatio_ge_rpow`:
     $F_k(\alpha)^{(k-1)/k} F_k(\beta)^{1/k} \le F_k(\beta, \alpha)$ for $k$-positive
     $\alpha, \beta$.
   - `TauCeti.isKPositive_and_rpow_convexCombo`, `TauCeti.isKPositive_convexCombo`, and
     `TauCeti.wedgePowerRatio_rpow_convexCombo_ge`: convexity of $k$-positivity and
     $1/k$-concavity of $F_k^{1/k}$.
4. **Maclaurin and Monge–Ampère mixed-wedge bounds**:
   `TauCeti.wedgePowerRatio_ge_maRatio_rpow` and `TauCeti.mixedWedgeRatio_ge_maRatio` when $\beta$
   is Kähler.
5. **Non-vacuity and strictness witness**:
   `Complex.hermitianElemSymm_two_witness` on $\mathbb{C}^{2 \times 2}$.

## Main declarations

* `Complex.hermitianElemSymm_le_elemSymmMatrix_diag`
* `TauCeti.mixedWedgeRatio_nonneg_of_isNonneg`, `TauCeti.isKPositive_add_of_isNonneg`,
  `TauCeti.wedgePowerRatio_le_add_of_isNonneg`
* `TauCeti.mixedWedgeRatio_ge_rpow`, `TauCeti.isKPositive_and_rpow_convexCombo`,
  `TauCeti.isKPositive_convexCombo`, `TauCeti.wedgePowerRatio_rpow_convexCombo_ge`
* `TauCeti.wedgePowerRatio_ge_maRatio_rpow`, `TauCeti.mixedWedgeRatio_ge_maRatio`
* `Complex.hermitianElemSymm_two_witness`
-/

@[expose] public section
noncomputable section

open Bundle ComplexConjugate Filter Finset MeasureTheory Metric Set TauCeti
open scoped ComplexOrder ContDiff ENNReal Manifold Topology TauCeti.ComplexManifold

/-! ### Part 1: Hermitian Diagonal Pinching Majorization -/

namespace Complex

section HermitianDiagonalPinching

variable {n : ℕ}

private def axisReflect (m : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i ↦ if i = m then (-1 : ℂ) else 1

private def axisReflectReal (m : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ if i = m then (-1 : ℝ) else 1

private lemma axisReflect_mem_unitaryGroup (m : Fin n) :
    axisReflect m ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [axisReflect, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul, Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, RCLike.star_def]
  by_cases hij : i = j
  · subst hij; by_cases him : i = m <;> simp [him]
  · simp [hij]

private lemma axisReflect_map_ofReal (m : Fin n) :
    (axisReflectReal m).map Complex.ofReal = axisReflect m := by
  ext i j
  simp only [axisReflectReal, axisReflect, Matrix.map_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; by_cases him : i = m <;> simp [him]
  · simp [hij]

private def blockLiftU (k : Fin n)
    (V : Matrix {i : Fin n // i ≠ k} {i : Fin n // i ≠ k} ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if hi : i = k then if j = k then 1 else 0
    else if hj : j = k then 0
    else V ⟨i, hi⟩ ⟨j, hj⟩

private lemma blockLiftU_star (k : Fin n)
    (V : Matrix {i : Fin n // i ≠ k} {i : Fin n // i ≠ k} ℂ) :
    star (blockLiftU k V) = blockLiftU k (star V) := by
  ext i j
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, blockLiftU, Matrix.of_apply]
  by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]

private lemma sum_ne_k (k : Fin n) (f : Fin n → ℂ) (hf : f k = 0) :
    (∑ l : Fin n, f l) = ∑ x : {l : Fin n // l ≠ k}, f x.1 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne f k, hf, zero_add]

private lemma blockLiftU_mul (k : Fin n)
    (V W : Matrix {i : Fin n // i ≠ k} {i : Fin n // i ≠ k} ℂ) :
    blockLiftU k V * blockLiftU k W = blockLiftU k (V * W) := by
  ext i j
  simp only [Matrix.mul_apply, blockLiftU, Matrix.of_apply]
  by_cases hi : i = k <;> by_cases hj : j = k
  · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk]) (by simp)]
    simp
  · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
    exact Finset.sum_eq_zero fun l _ ↦ by by_cases hlk : l = k <;> simp [hlk]
  · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
    exact Finset.sum_eq_zero fun l _ ↦ by by_cases hlk : l = k <;> simp [hlk]
  · simp only [hi, hj, ↓reduceDIte]
    rw [sum_ne_k k _ (by simp)]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [x.2]

private lemma blockLiftU_one (k : Fin n) :
    blockLiftU k (1 : Matrix {i : Fin n // i ≠ k} {i : Fin n // i ≠ k} ℂ) = 1 := by
  ext i j
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    simp [blockLiftU, hi, hj, Matrix.one_apply, Ne.symm]

private lemma blockLiftU_comm_axisReflect (k : Fin n)
    (V : Matrix {i : Fin n // i ≠ k} {i : Fin n // i ≠ k} ℂ) :
    blockLiftU k V * axisReflect k = axisReflect k * blockLiftU k V := by
  ext i j
  simp only [Matrix.mul_apply, blockLiftU, axisReflect, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hi : i = k <;> by_cases hj : j = k
  · rw [hi, hj]
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk]) (by simp),
      Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk]) (by simp)]
    simp
  · rw [hi]
    rw [Finset.sum_eq_zero fun l _ ↦ by
          by_cases hlk : l = k
          · simp [hlk, Ne.symm hj]
          · simp [hlk],
        Finset.sum_eq_zero fun l _ ↦ by
          by_cases hlk : l = k
          · simp [hlk, hj]
          · simp [hlk, Ne.symm hlk]]
  · rw [hj]
    rw [Finset.sum_eq_zero fun l _ ↦ by
          by_cases hlk : l = k
          · simp [hlk, hi]
          · simp [hlk]
        ,
        Finset.sum_eq_zero fun l _ ↦ by
          by_cases hlk : l = k
          · simp [hlk, hi]
          · simp [hlk]]
  · rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj]) (by simp),
      Finset.sum_eq_single i (fun l _ hli ↦ by simp [Ne.symm hli]) (by simp)]
    simp [hi, hj]

private lemma exists_unitary_conj_ofReal_comm_axisReflect {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (k : Fin n) :
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin n) (Fin n) ℝ),
      U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      U * H * star U = R.map Complex.ofReal ∧
      R.IsHermitian ∧
      U * axisReflect k = axisReflect k * U := by
  let S : Matrix {i : Fin n // i ≠ k} {i : Fin n // i ≠ k} ℂ := H.submatrix Subtype.val Subtype.val
  have hS : S.IsHermitian := hH.submatrix Subtype.val
  let V : Matrix {i : Fin n // i ≠ k} {i : Fin n // i ≠ k} ℂ := hS.eigenvectorUnitary
  let W : Matrix (Fin n) (Fin n) ℂ := blockLiftU k V
  have hW_mem : W ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, blockLiftU_star, blockLiftU_mul,
      Matrix.mem_unitaryGroup_iff.mp hS.eigenvectorUnitary.2, blockLiftU_one]
  let H₁ : Matrix (Fin n) (Fin n) ℂ := star W * H * W
  have hH₁_sub : H₁.submatrix Subtype.val Subtype.val =
      Matrix.diagonal (RCLike.ofReal ∘ hS.eigenvalues) := by
    rw [← hS.conjStarAlgAut_star_eigenvectorUnitary, Unitary.conjStarAlgAut_star_apply]
    ext a b
    simp only [Matrix.submatrix_apply, H₁, W, Matrix.mul_apply, S]
    rw [sum_ne_k k _ (by simp [blockLiftU, b.2])]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hbx : blockLiftU k V x.1 b.1 = V x b := by simp [blockLiftU, x.2, b.2]
    rw [hbx]; congr 1
    rw [sum_ne_k k _ (by rw [blockLiftU_star]; simp [blockLiftU, a.2])]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hay : (star (blockLiftU k V)) a.1 y.1 = (star V) a y := by
      rw [blockLiftU_star]; simp [blockLiftU, a.2, y.2]
    rw [hay]
  let d : Fin n → ℂ := fun i ↦
    if i = k then 1 else if H₁ k i = 0 then 1 else H₁ k i / (‖H₁ k i‖ : ℂ)
  have hd_unit : ∀ i : Fin n, d i * conj (d i) = 1 := fun i ↦ by
    simp only [d]
    split_ifs with hik h0
    · simp
    · simp
    · have hnorm : (‖H₁ k i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      rw [map_div₀, Complex.conj_ofReal]
      have hmul : H₁ k i * conj (H₁ k i) = (‖H₁ k i‖ : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      field_simp [hnorm]; exact hmul
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal d
  have hD_mem : D ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [D, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
      Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, RCLike.star_def]
    by_cases hij : i = j <;> simp [hij, hd_unit]
  let U : Matrix (Fin n) (Fin n) ℂ := D * star W
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin n) ℂ := mul_mem hD_mem (Unitary.star_mem hW_mem)
  have hU_eq : U * H * star U = D * H₁ * star D := by
    simp only [H₁, U, star_mul, star_star, mul_assoc]
  have hU_herm : (U * H * star U).IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
    simp only [star_mul, star_star, hH.isSelfAdjoint.star_eq, mul_assoc]
  have hU_im : ∀ i j : Fin n, ((U * H * star U) i j).im = 0 := by
    have hdiag_im : ∀ i : Fin n, ((U * H * star U) i i).im = 0 := fun i ↦ by
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i i) hU_herm.eq
      simp only [Matrix.conjTranspose_apply, RCLike.star_def] at h
      have him := congrArg Complex.im h
      simp only [Complex.conj_im] at him; linarith
    have hent : ∀ i j : Fin n, (U * H * star U) i j = d i * H₁ i j * conj (d j) := fun i j ↦ by
      rw [hU_eq, Matrix.star_eq_conjTranspose]
      simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Pi.star_apply, RCLike.star_def]
    have hrow : ∀ j : Fin n, ((U * H * star U) k j).im = 0 := fun j ↦ by
      by_cases hjk : j = k
      · rw [hjk]; exact hdiag_im k
      · rw [hent k j]
        have hdk : d k = 1 := by simp [d]
        rw [hdk, one_mul]
        by_cases h0 : H₁ k j = 0
        · simp [h0]
        · have hdj : d j = H₁ k j / (‖H₁ k j‖ : ℂ) := by simp [d, hjk, h0]
          rw [hdj, map_div₀, Complex.conj_ofReal, mul_div_assoc', Complex.mul_conj,
            Complex.normSq_eq_norm_sq, sq]
          have hnorm : (‖H₁ k j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
          have hsimp : ((‖H₁ k j‖ * ‖H₁ k j‖ : ℝ) : ℂ) / (‖H₁ k j‖ : ℂ) = (‖H₁ k j‖ : ℂ) := by
            push_cast; field_simp [hnorm]
          rw [hsimp, Complex.ofReal_im]
    intro i j
    by_cases hij : i = j
    · rw [hij]; exact hdiag_im j
    · by_cases hik : i = k
      · rw [hik]; exact hrow j
      · by_cases hjk : j = k
        · rw [hjk]
          have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i k) hU_herm.eq
          simp only [Matrix.conjTranspose_apply, RCLike.star_def] at h
          rw [← h, Complex.conj_im, hrow i, neg_zero]
        · have hzero : H₁ i j = 0 := by
            have he := congrArg (fun M ↦ M ⟨i, hik⟩ ⟨j, hjk⟩) hH₁_sub
            have hne : (⟨i, hik⟩ : {l : Fin n // l ≠ k}) ≠ ⟨j, hjk⟩ :=
              fun h ↦ hij (congrArg Subtype.val h)
            simpa [Matrix.diagonal_apply, hne] using he
          rw [hent i j, hzero, mul_zero, zero_mul, Complex.zero_im]
  let R : Matrix (Fin n) (Fin n) ℝ := (U * H * star U).map Complex.re
  refine ⟨U, R, hU_mem, ?_, ?_, ?_⟩
  · ext i j; apply Complex.ext
    · simp [R]
    · simp [hU_im i j]
  · ext i j
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (M i j).re) hU_herm.eq
    simpa [R, Matrix.conjTranspose_apply, RCLike.star_def] using h
  · have hW_comm : star W * axisReflect k = axisReflect k * star W := by
      rw [blockLiftU_star]; exact blockLiftU_comm_axisReflect k (star V)
    have hD_comm : D * axisReflect k = axisReflect k * D := by
      ext i j; by_cases hij : i = j <;> simp [D, axisReflect, hij, mul_comm]
    calc U * axisReflect k = D * (star W * axisReflect k) := by simp [U, mul_assoc]
      _ = D * (axisReflect k * star W) := by rw [hW_comm]
      _ = (D * axisReflect k) * star W := by rw [mul_assoc]
      _ = (axisReflect k * D) * star W := by rw [hD_comm]
      _ = axisReflect k * U := by simp [U, mul_assoc]

private def pinchStep (k : Fin n) (H : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ((2⁻¹ : ℝ) : ℂ) • (H + axisReflect k * H * star (axisReflect k))

private lemma pinchStep_isHermitian (k : Fin n) {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) : (pinchStep k H).IsHermitian := by
  have hconj : (axisReflect k * H * star (axisReflect k)).IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
    simp only [star_mul, star_star, hH.isSelfAdjoint.star_eq, mul_assoc]
  have hsum : (H + axisReflect k * H * star (axisReflect k)).IsHermitian := hH.add hconj
  ext i j
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) hsum.eq
  simp only [pinchStep, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    RCLike.star_def, map_mul, Complex.conj_ofReal] at h ⊢
  rw [h]

private lemma pinchStep_isHermitianGarding_and_le {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (k : Fin n) {H : Matrix (Fin n) (Fin n) ℂ} (hH : IsHermitianGarding m H) :
    IsHermitianGarding m (pinchStep k H) ∧
      hermitianElemSymm m H ≤ hermitianElemSymm m (pinchStep k H) := by
  obtain ⟨U, R, hU_mem, hUR, hR_herm, hU_comm⟩ :=
    exists_unitary_conj_ofReal_comm_axisReflect hH.1 k
  have hR_adm : TauCeti.PDE.IsKAdmissibleMatrix m R := by
    refine (TauCeti.PDE.isKAdmissibleMatrix_iff m R).mpr ⟨hR_herm, fun j hj1 hjm ↦ ?_⟩
    rw [← hermitianElemSymm_map_ofReal, ← hUR, hermitianElemSymm_conj_unitary j hU_mem]
    exact hH.2 j hj1 hjm
  let R₂ : Matrix (Fin n) (Fin n) ℝ :=
    axisReflectReal k * R * (axisReflectReal k).transpose
  have hR₂_map :
      U * (axisReflect k * H * star (axisReflect k)) * star U = R₂.map Complex.ofReal := by
    have hstar_comm : star (axisReflect k) * star U = star U * star (axisReflect k) := by
      have h1 := congrArg star hU_comm
      simpa only [star_mul] using h1
    have hconj_eq : U * (axisReflect k * H * star (axisReflect k)) * star U =
        axisReflect k * (U * H * star U) * star (axisReflect k) := by
      calc U * (axisReflect k * H * star (axisReflect k)) * star U
          = (U * axisReflect k) * H * (star (axisReflect k) * star U) := by simp only [mul_assoc]
        _ = (axisReflect k * U) * H * (star U * star (axisReflect k)) := by
            rw [hU_comm, hstar_comm]
        _ = axisReflect k * (U * H * star U) * star (axisReflect k) := by simp only [mul_assoc]
    rw [hconj_eq, hUR, ← axisReflect_map_ofReal k]
    ext i j
    simp only [R₂, Matrix.map_apply, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.transpose_apply, RCLike.star_def, Complex.conj_ofReal]
    push_cast; rfl
  have hR₂_adm : TauCeti.PDE.IsKAdmissibleMatrix m R₂ := by
    have hR₂_herm : R₂.IsHermitian := by
      have hconj_herm' : (R₂.map Complex.ofReal).IsHermitian := by
        rw [← hR₂_map, Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
        simp only [star_mul, star_star, hH.1.isSelfAdjoint.star_eq, mul_assoc]
      ext i j
      have h' := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (M i j).re) hconj_herm'.eq
      simpa [R₂, Matrix.conjTranspose_apply, RCLike.star_def] using h'
    refine (TauCeti.PDE.isKAdmissibleMatrix_iff m R₂).mpr ⟨hR₂_herm, fun j hj1 hjm ↦ ?_⟩
    rw [← hermitianElemSymm_map_ofReal, ← hR₂_map, hermitianElemSymm_conj_unitary j hU_mem,
      hermitianElemSymm_conj_unitary j (axisReflect_mem_unitaryGroup k)]
    exact hH.2 j hj1 hjm
  have hR₂_symm : TauCeti.PDE.elemSymmMatrix m R₂ = TauCeti.PDE.elemSymmMatrix m R := by
    rw [← hermitianElemSymm_map_ofReal, ← hR₂_map, hermitianElemSymm_conj_unitary m hU_mem,
      hermitianElemSymm_conj_unitary m (axisReflect_mem_unitaryGroup k),
      ← hermitianElemSymm_conj_unitary m hU_mem, hUR, hermitianElemSymm_map_ofReal]
  let Ravg : Matrix (Fin n) (Fin n) ℝ := (2⁻¹ : ℝ) • (R + R₂)
  have hU_pinch : U * pinchStep k H * star U = Ravg.map Complex.ofReal := by
    have hlin : U * pinchStep k H * star U =
        ((2⁻¹ : ℝ) : ℂ) • (U * H * star U + U * (axisReflect k * H * star (axisReflect k)) *
          star U) := by
      simp only [pinchStep, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add]
    rw [hlin, hUR, hR₂_map]
    ext i j
    simp only [Ravg, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    push_cast; ring
  have hRavg_adm : TauCeti.PDE.IsKAdmissibleMatrix m Ravg := by
    have heq : Ravg = (2⁻¹ : ℝ) • R + (2⁻¹ : ℝ) • R₂ := by simp only [Ravg, smul_add]
    rw [heq]
    exact TauCeti.PDE.convex_isKAdmissibleMatrix hmn hR_adm hR₂_adm
      (by norm_num) (by norm_num) (by norm_num)
  have hG_pinch : IsHermitianGarding m (pinchStep k H) := by
    refine ⟨pinchStep_isHermitian k hH.1, fun j hj1 hjm ↦ ?_⟩
    rw [← hermitianElemSymm_conj_unitary j hU_mem, hU_pinch, hermitianElemSymm_map_ofReal]
    exact ((TauCeti.PDE.isKAdmissibleMatrix_iff m Ravg).mp hRavg_adm).2 j hj1 hjm
  refine ⟨hG_pinch, ?_⟩
  rw [← hermitianElemSymm_conj_unitary m hU_mem, hUR, hermitianElemSymm_map_ofReal,
    ← hermitianElemSymm_conj_unitary m hU_mem, hU_pinch, hermitianElemSymm_map_ofReal]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hSR_nn : 0 ≤ TauCeti.PDE.elemSymmMatrix m R :=
    ((TauCeti.PDE.isKAdmissibleMatrix_iff m R).mp hR_adm).2 m hm1 le_rfl
  have hSRavg_nn : 0 ≤ TauCeti.PDE.elemSymmMatrix m Ravg :=
    ((TauCeti.PDE.isKAdmissibleMatrix_iff m Ravg).mp hRavg_adm).2 m hm1 le_rfl
  have hR12_adm : TauCeti.PDE.IsKAdmissibleMatrix m (R + R₂) := by
    have heq : R + R₂ = (2 : ℝ) • Ravg := by simp only [Ravg, smul_smul]; norm_num
    rw [heq]
    exact hRavg_adm.smulPV (by norm_num : (0 : ℝ) ≤ 2)
  have hSR12_nn : 0 ≤ TauCeti.PDE.elemSymmMatrix m (R + R₂) :=
    ((TauCeti.PDE.isKAdmissibleMatrix_iff m (R + R₂)).mp hR12_adm).2 m hm1 le_rfl
  have hconc := TauCeti.PDE.elemSymmMatrix_rpow_add_ge_of_isKAdmissible hm1 hmn hR_adm hR₂_adm
  rw [hR₂_symm] at hconc
  have hhalf : (TauCeti.PDE.elemSymmMatrix m R) ^ ((1 : ℝ) / m) ≤
      (TauCeti.PDE.elemSymmMatrix m Ravg) ^ ((1 : ℝ) / m) := by
    dsimp only [Ravg]
    rw [TauCeti.PDE.pvElemSymm_smul, Real.mul_rpow (by positivity) hSR12_nn,
      ← Real.rpow_natCast (2⁻¹ : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
      mul_one_div_cancel hm_pos.ne', Real.rpow_one]
    linarith
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hSR_nn _) hhalf (Nat.cast_nonneg m)
  rwa [← Real.rpow_mul hSR_nn, one_div_mul_cancel hm_pos.ne', Real.rpow_one,
    ← Real.rpow_mul hSRavg_nn, one_div_mul_cancel hm_pos.ne', Real.rpow_one] at hpow

private lemma pinchStep_apply (k i j : Fin n) (H : Matrix (Fin n) (Fin n) ℂ) :
    pinchStep k H i j = if (i = k ↔ j = k) then H i j else 0 := by
  simp only [pinchStep, Matrix.smul_apply, Matrix.add_apply, axisReflect,
    Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Pi.star_apply, RCLike.star_def, smul_eq_mul]
  by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj] <;> ring

private def diagPinch (H : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (List.finRange n).foldl (fun M k ↦ pinchStep k M) H

private lemma diagPinch_eq_diagonal {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) :
    diagPinch H = Matrix.diagonal (fun i ↦ ((H i i).re : ℂ)) := by
  have hfold : ∀ (l : List (Fin n)) (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n),
      l.foldl (fun A k ↦ pinchStep k A) M i j =
        if ∀ k ∈ l, (i = k ↔ j = k) then M i j else 0 := by
    intro l
    induction l with
    | nil => intro M i j; simp
    | cons a l ih =>
      intro M i j
      simp only [List.foldl_cons, ih, pinchStep_apply, List.mem_cons, forall_eq_or_imp]
      split_ifs <;> simp_all
  ext i j
  rw [diagPinch, hfold]
  by_cases hij : i = j
  · subst hij
    have him : (H i i).im = 0 := by
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i i) hH.eq
      simp only [Matrix.conjTranspose_apply, RCLike.star_def] at h
      have h2 := congrArg Complex.im h; simp only [Complex.conj_im] at h2; linarith
    simp only [implies_true, ↓reduceIte, Matrix.diagonal_apply_eq]
    apply Complex.ext <;> simp [him]
  · have hnot : ¬ ∀ k ∈ List.finRange n, (i = k ↔ j = k) := by
      intro hall
      have h1 := (hall i (List.mem_finRange i)).mp rfl
      exact hij h1.symm
    simp [hij]

/-- **Hermitian diagonal pinching majorization**
(`thm:cga-k-hessian-mixed-wedge-concavity(i)`): for every Hermitian matrix
$H \in \overline{\Gamma}_k(\mathbb{C}^n)$ ($1 \le k \le n$), its real diagonal pinching
$D = \mathrm{diag}(\mathrm{Re}\, H_{11}, \dots, \mathrm{Re}\, H_{nn})$ belongs to
$\overline{\Gamma}_k(\mathbb{R}^n)$ and satisfies $S_k(H) \le S_k(D)$. -/
theorem hermitianElemSymm_le_elemSymmMatrix_diag {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : IsHermitianGarding k H) :
    TauCeti.PDE.IsKAdmissibleMatrix k (Matrix.diagonal fun i ↦ (H i i).re) ∧
      hermitianElemSymm k H ≤
        TauCeti.PDE.elemSymmMatrix k (Matrix.diagonal fun i ↦ (H i i).re) := by
  have hfold : ∀ (l : List (Fin n)) (M : Matrix (Fin n) (Fin n) ℂ),
      IsHermitianGarding k M →
      IsHermitianGarding k (l.foldl (fun A r ↦ pinchStep r A) M) ∧
        hermitianElemSymm k M ≤ hermitianElemSymm k (l.foldl (fun A r ↦ pinchStep r A) M) := by
    intro l
    induction l with
    | nil => intro M hM; exact ⟨hM, le_rfl⟩
    | cons a l ih =>
      intro M hM
      obtain ⟨hM1, hle1⟩ := pinchStep_isHermitianGarding_and_le hk1 hkn a hM
      obtain ⟨hM2, hle2⟩ := ih (pinchStep a M) hM1
      exact ⟨hM2, hle1.trans hle2⟩
  obtain ⟨hD_G, hD_le⟩ := hfold (List.finRange n) H hH
  change IsHermitianGarding k (diagPinch H) at hD_G
  change hermitianElemSymm k H ≤ hermitianElemSymm k (diagPinch H) at hD_le
  rw [diagPinch_eq_diagonal hH.1] at hD_G hD_le
  have hmap : (Matrix.diagonal fun i : Fin n ↦ ((H i i).re : ℂ)) =
      (Matrix.diagonal fun i : Fin n ↦ (H i i).re).map Complex.ofReal := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hmap, hermitianElemSymm_map_ofReal] at hD_le
  refine ⟨(TauCeti.PDE.isKAdmissibleMatrix_iff k _).mpr
    ⟨Matrix.isHermitian_diagonal_of_self_adjoint _ rfl, fun j hj1 hjk ↦ ?_⟩, hD_le⟩
  have h2 := hD_G.2 j hj1 hjk
  rwa [hmap, hermitianElemSymm_map_ofReal] at h2

/-- **Hermitian diagonal pinching strictness witness on `ℂ^{2×2}`**
(`prop:cga-k-hessian-mixed-wedge-witness`): the Hermitian matrix `[[2, 1], [1, 2]]` lies in
`Complex.IsHermitianGarding 2` with `Complex.hermitianElemSymm 2 H = 3 < 4 =
TauCeti.PDE.elemSymmMatrix 2 (Matrix.diagonal ![2, 2])`. -/
theorem hermitianElemSymm_two_witness :
    let H : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else 1
    Complex.IsHermitianGarding 2 H ∧
      Complex.hermitianElemSymm 2 H = 3 ∧
      TauCeti.PDE.elemSymmMatrix 2 (Matrix.diagonal fun i : Fin 2 ↦ (H i i).re) = 4 := by
  let H : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else 1
  have hH_herm : H.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hS1 : Complex.hermitianElemSymm 1 H = 4 := by
    rw [Complex.hermitianElemSymm_one (by norm_num : 1 ≤ 2), Matrix.trace_fin_two]
    simp [H]; norm_num
  have hS2 : Complex.hermitianElemSymm 2 H = 3 := by
    rw [Complex.hermitianElemSymm_self, Matrix.det_fin_two]
    simp [H]; norm_num
  have hG : Complex.IsHermitianGarding 2 H := by
    refine ⟨hH_herm, fun j hj1 hj2 ↦ ?_⟩
    have hj_cases : j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl
    · linarith [hS1]
    · linarith [hS2]
  have hD : TauCeti.PDE.elemSymmMatrix 2 (Matrix.diagonal fun i : Fin 2 ↦ (H i i).re) = 4 := by
    rw [TauCeti.PDE.elemSymmMatrix_self, Matrix.det_fin_two]
    simp [H]; norm_num
  exact ⟨hG, hS2, hD⟩

end HermitianDiagonalPinching

end Complex

/-! ### Part 2: Pointwise Mixed-Wedge Inequalities and $1/k$-Concavity -/

namespace TauCeti

section PointwiseMixedWedge

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

private def unitaryFormMatrix {n : ℕ} {x : M}
    (b : Fin n × Fin 2 → TangentSpace 𝓘(ℝ, E) x)
    (η : SmoothTwoForm 𝓘(ℝ, E) M) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    (η.eval₂ x (b (i, 0)) (b (j, 1)) : ℂ) + Complex.I * (η.eval₂ x (b (i, 1)) (b (j, 1)) : ℂ)

omit [FiniteDimensional ℂ E] in
private lemma unitaryFormMatrix_isHermitian {n : ℕ} {x : M}
    {b : Fin n × Fin 2 → TangentSpace 𝓘(ℝ, E) x}
    (hbJ : ∀ i, b (i, 1) = SmoothAlmostComplexStructure.ofComplexManifold E M x (b (i, 0)))
    {η : SmoothTwoForm 𝓘(ℝ, E) M}
    (hη : η.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) :
    (unitaryFormMatrix b η).IsHermitian := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  ext i j
  simp only [unitaryFormMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def,
    map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have h1 : η.eval₂ x (b (j, 0)) (b (i, 1)) = η.eval₂ x (b (i, 0)) (b (j, 1)) := by
    rw [hbJ i, hbJ j]
    have hinv := SmoothTwoForm.invariant_iff.mp hη x (b (j, 0)) (J x (b (i, 0)))
    rw [J.apply_apply, SmoothBundleForm.eval₂_neg_right, SmoothBundleForm.eval₂_swap η x _ _]
      at hinv
    linarith
  have h2 : η.eval₂ x (b (j, 1)) (b (i, 1)) = -η.eval₂ x (b (i, 1)) (b (j, 1)) := by
    rw [hbJ i, hbJ j, SmoothTwoForm.invariant_iff.mp hη x (b (j, 0)) (b (i, 0)),
      SmoothTwoForm.invariant_iff.mp hη x (b (i, 0)) (b (j, 0)), SmoothBundleForm.eval₂_swap]
  rw [h1, h2]
  push_cast; ring

omit [FiniteDimensional ℂ E] in
private lemma unitaryFormMatrix_diag_re {n : ℕ} {x : M}
    (b : Fin n × Fin 2 → TangentSpace 𝓘(ℝ, E) x)
    (η : SmoothTwoForm 𝓘(ℝ, E) M) (i : Fin n) :
    (unitaryFormMatrix b η i i).re = η.eval₂ x (b (i, 0)) (b (i, 1)) := by
  simp [unitaryFormMatrix]

omit [FiniteDimensional ℂ E] in
private lemma unitaryFormMatrix_add {n : ℕ} {x : M}
    (b : Fin n × Fin 2 → TangentSpace 𝓘(ℝ, E) x)
    (α β : SmoothTwoForm 𝓘(ℝ, E) M) :
    unitaryFormMatrix b (α + β) = unitaryFormMatrix b α + unitaryFormMatrix b β := by
  ext i j
  simp only [unitaryFormMatrix, Matrix.of_apply, Matrix.add_apply, SmoothBundleForm.eval₂_apply,
    Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply]
  push_cast; ring

omit [FiniteDimensional ℂ E] in
private lemma unitaryFormMatrix_posSemidef_of_isNonneg {n : ℕ} {x : M}
    {b : Fin n × Fin 2 → TangentSpace 𝓘(ℝ, E) x}
    (hbJ : ∀ i, b (i, 1) = SmoothAlmostComplexStructure.ofComplexManifold E M x (b (i, 0)))
    {η : SmoothTwoForm 𝓘(ℝ, E) M}
    (hη_inv : η.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hη_nn : ∀ y v, 0 ≤ η.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v)) :
    (unitaryFormMatrix b η).PosSemidef := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨unitaryFormMatrix_isHermitian hbJ hη_inv, fun z ↦ ?_⟩
  let u : TangentSpace 𝓘(ℝ, E) x :=
    ∑ i : Fin n, ((z i).re • b (i, 0) + (z i).im • b (i, 1))
  have hJu : J x u = ∑ i : Fin n, (-(z i).im • b (i, 0) + (z i).re • b (i, 1)) := by
    change J.toEndomorphism x u = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_add, map_smul, map_smul]
    change (z i).re • J x (b (i, 0)) + (z i).im • J x (b (i, 1)) = _
    rw [← hbJ i, hbJ i, J.apply_apply, smul_neg, neg_smul, add_comm]
  have hnn : 0 ≤ η.eval₂ x u (J x u) := hη_nn x u
  have hquad :
      (star z ⬝ᵥ (unitaryFormMatrix b η).mulVec z).re = η.eval₂ x u (J x u) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, unitaryFormMatrix,
      Matrix.of_apply]
    have hlhs :
        (∑ i : Fin n, (conj (z i) * ∑ j : Fin n,
          ((η.eval₂ x (b (i, 0)) (b (j, 1)) : ℂ) +
            Complex.I * (η.eval₂ x (b (i, 1)) (b (j, 1)) : ℂ)) * z j)).re =
        ∑ i : Fin n, ∑ j : Fin n,
          (((z i).re * (z j).re + (z i).im * (z j).im) * η.eval₂ x (b (i, 0)) (b (j, 1)) +
            ((z i).im * (z j).re - (z i).re * (z j).im) * η.eval₂ x (b (i, 1)) (b (j, 1))) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      ring
    have hrhs : η.eval₂ x u (J x u) =
        ∑ i : Fin n, ∑ j : Fin n,
          (((z i).re * (z j).re + (z i).im * (z j).im) * η.eval₂ x (b (i, 0)) (b (j, 1)) +
            ((z i).im * (z j).re - (z i).re * (z j).im) * η.eval₂ x (b (i, 1)) (b (j, 1))) := by
      let B : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ :=
        { toFun := fun v₁ ↦
            { toFun := fun v₂ ↦ η.eval₂ x v₁ v₂
              map_add' := fun _ _ ↦ SmoothBundleForm.eval₂_add_right _ _ _ _ _
              map_smul' := fun _ _ ↦ SmoothBundleForm.eval₂_smul_right _ _ _ _ _ }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ SmoothBundleForm.eval₂_add_left _ _ _ _ _
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ SmoothBundleForm.eval₂_smul_left _ _ _ _ _ }
      change B u (J x u) = _
      rw [hJu]
      change B (∑ i : Fin n, ((z i).re • b (i, 0) + (z i).im • b (i, 1)))
        (∑ j : Fin n, (-(z j).im • b (j, 0) + (z j).re • b (j, 1))) = _
      rw [map_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h00 : η.eval₂ x (b (i, 0)) (b (j, 0)) = η.eval₂ x (b (i, 1)) (b (j, 1)) := by
        rw [hbJ i, hbJ j, SmoothTwoForm.invariant_iff.mp hη_inv x (b (i, 0)) (b (j, 0))]
      have h10 : η.eval₂ x (b (i, 1)) (b (j, 0)) = -η.eval₂ x (b (i, 0)) (b (j, 1)) := by
        rw [hbJ i, hbJ j]
        change η.eval₂ x (J x (b (i, 0))) (b (j, 0)) = -η.eval₂ x (b (i, 0)) (J x (b (j, 0)))
        have hinv := SmoothTwoForm.invariant_iff.mp hη_inv x (b (i, 0)) (J x (b (j, 0)))
        change η.eval₂ x (J x (b (i, 0))) (J x (J x (b (j, 0)))) =
          η.eval₂ x (b (i, 0)) (J x (b (j, 0))) at hinv
        rw [J.apply_apply, SmoothBundleForm.eval₂_neg_right] at hinv
        linarith
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      change -(z j).im * ((z i).re * η.eval₂ x (b (i, 0)) (b (j, 0)) +
          (z i).im * η.eval₂ x (b (i, 1)) (b (j, 0))) +
        (z j).re * ((z i).re * η.eval₂ x (b (i, 0)) (b (j, 1)) +
          (z i).im * η.eval₂ x (b (i, 1)) (b (j, 1))) = _
      rw [h00, h10]; ring
    rw [hlhs, hrhs]
  have him : (star z ⬝ᵥ (unitaryFormMatrix b η).mulVec z).im = 0 := by
    have h : (unitaryFormMatrix b η).conjTranspose = unitaryFormMatrix b η :=
      (unitaryFormMatrix_isHermitian hbJ hη_inv).eq
    have hconj : star (star z ⬝ᵥ (unitaryFormMatrix b η).mulVec z) =
        star z ⬝ᵥ (unitaryFormMatrix b η).mulVec z := by
      have h0 : star (star z ⬝ᵥ (unitaryFormMatrix b η).mulVec z) =
          Matrix.vecMul (star z) (unitaryFormMatrix b η) ⬝ᵥ z := by
        rw [Matrix.star_dotProduct, Matrix.star_mulVec, star_star, h]
      exact h0.trans (Matrix.dotProduct_mulVec (star z) (unitaryFormMatrix b η) z).symm
    rw [RCLike.star_def] at hconj
    exact Complex.conj_eq_iff_im.mp hconj
  rw [Complex.le_def]
  exact ⟨hquad ▸ hnn, him.symm⟩

private lemma hermitianElemSymm_unitaryFormMatrix (hσ : σ.IsKahlerForm E) {n j : ℕ}
    (hn : Module.finrank ℂ E = n) (hjn : j ≤ n) {x : M}
    {b : Module.Basis (Fin n × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x)}
    (hbJ : ∀ i, b (i, 1) = SmoothAlmostComplexStructure.ofComplexManifold E M x (b (i, 0)))
    (hσd : IsDiagTwoForm b (σ.1 x) (fun _ ↦ 1))
    {η : SmoothTwoForm 𝓘(ℝ, E) M}
    (hη : η.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) :
    Complex.hermitianElemSymm j (unitaryFormMatrix b η) =
      (Nat.choose n j : ℝ) * wedgePowerRatio hσ hn η j x := by
  by_cases hn0 : n = 0
  · subst hn0
    have hj0 : j = 0 := by omega
    subst hj0
    simp [Complex.hermitianElemSymm_zero, wedgePowerRatio_zero]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have : Nonempty (Fin n × Fin 2) := ⟨(⟨0, hn_pos⟩, 0)⟩
  let _ := kahlerRiemannianBundle hσ
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let H := unitaryFormMatrix b η
  have hH : H.IsHermitian := unitaryFormMatrix_isHermitian hbJ hη
  let U : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin n) ℂ := hH.eigenvectorUnitary.2
  have hU_mul : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hU_diag : star U * H * U = Matrix.diagonal fun i ↦ (hH.eigenvalues i : ℂ) := by
    simpa [U, Unitary.conjStarAlgAut_star_apply, Function.comp_def] using
      hH.conjStarAlgAut_star_eigenvectorUnitary
  let Ufn : Fin n → Fin n → ℂ := U
  let UHU : Fin n → Fin n → ℂ := star U * H * U
  let b'fun : Fin n × Fin 2 → TangentSpace 𝓘(ℝ, E) x := fun p ↦
    match p.2 with
    | 0 => ∑ r : Fin n, ((Ufn r p.1).re • b (r, 0) + (Ufn r p.1).im • b (r, 1))
    | 1 => J x (∑ r : Fin n, ((Ufn r p.1).re • b (r, 0) + (Ufn r p.1).im • b (r, 1)))
  have hσ_inner (u v : TangentSpace 𝓘(ℝ, E) x) :
      inner ℝ u v = σ.eval₂ x u (J x v) := by
    change hσ.toContMDiffRiemannianMetric.inner x u v = σ.eval₂ x u (J x v)
    rw [hσ.toContMDiffRiemannianMetric_inner]
  have horth : ∀ p q : Fin n × Fin 2, inner ℝ (b p) (b q) = if p = q then 1 else 0 := by
    rintro ⟨i, a⟩ ⟨l, c⟩
    fin_cases a <;> fin_cases c
    · change inner ℝ (b (i, 0)) (b (l, 0)) = if (i, (0 : Fin 2)) = (l, 0) then 1 else 0
      rw [hσ_inner]
      change σ.eval₂ x (b (i, 0)) (SmoothAlmostComplexStructure.ofComplexManifold E M x (b (l, 0)))
        = _
      rw [← hbJ l]; simpa [SmoothBundleForm.eval₂_apply] using hσd.2.2 i l
    · change inner ℝ (b (i, 0)) (b (l, 1)) = if (i, (0 : Fin 2)) = (l, 1) then 1 else 0
      rw [hσ_inner]
      change σ.eval₂ x (b (i, 0)) (J x (b (l, 1))) = _
      rw [hbJ l]
      change σ.eval₂ x (b (i, 0)) (J x (J x (b (l, 0)))) = _
      rw [J.apply_apply, SmoothBundleForm.eval₂_neg_right]
      have h0 := hσd.1 i l; simp only [SmoothBundleForm.eval₂_apply]; rw [h0]; simp
    · change inner ℝ (b (i, 1)) (b (l, 0)) = if (i, (1 : Fin 2)) = (l, 0) then 1 else 0
      rw [hσ_inner]
      change SmoothBundleForm.eval₂ σ x (b (i, 1))
        ((fun x ↦ ⇑((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x)) x
          (b (l, 0))) = _
      rw [← hbJ l, SmoothBundleForm.eval₂_apply, hσd.2.1 i l]; simp
    · change inner ℝ (b (i, 1)) (b (l, 1)) = if (i, (1 : Fin 2)) = (l, 1) then 1 else 0
      rw [hσ_inner]
      change σ.eval₂ x (b (i, 1)) (J x (b (l, 1))) = _
      rw [hbJ l]
      change σ.eval₂ x (b (i, 1)) (J x (J x (b (l, 0)))) = _
      rw [J.apply_apply, SmoothBundleForm.eval₂_neg_right, SmoothBundleForm.eval₂_swap,
        SmoothBundleForm.eval₂_apply]
      have h0 := hσd.2.2 l i
      rw [h0]
      by_cases hil : i = l <;> simp [hil, eq_comm]
  have hb'_ortho : Orthonormal ℝ b'fun := by
    rw [orthonormal_iff_ite]
    intro p q
    have hinner00 (i l : Fin n) :
        inner ℝ (b'fun (i, 0)) (b'fun (l, 0)) = if i = l then 1 else 0 := by
      have hexp :
          inner ℝ (b'fun (i, 0)) (b'fun (l, 0)) =
            ∑ r : Fin n, ((Ufn r i).re * (Ufn r l).re + (Ufn r i).im * (Ufn r l).im) := by
        dsimp only [b'fun]
        simp only [sum_inner, inner_sum, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, horth]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_eq_single r (fun s _ hsr ↦ by simp [hsr]) (by simp)]
        simp; ring
      rw [hexp]
      have hu := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (M i l).re) hU_mul
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply, RCLike.star_def, Complex.re_sum, Complex.mul_re, Complex.conj_re,
        Complex.conj_im] at hu
      by_cases hil : i = l <;> simp [Ufn, hil, mul_comm] at hu ⊢ <;> linarith
    have hinner01 (i l : Fin n) : inner ℝ (b'fun (i, 0)) (b'fun (l, 1)) = 0 := by
      have hJ_pair (r s : Fin n) (a c : Fin 2) :
          inner ℝ (b (r, a)) (J x (b (s, c))) =
            if r = s then
              (if a = 0 ∧ c = 1 then -1 else if a = 1 ∧ c = 0 then 1 else 0)
            else 0 := by
        fin_cases a <;> fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one]
        · change inner ℝ (b (r, 0)) (J x (b (s, 0))) = _
          rw [← hbJ s, horth (r, 0) (s, 1)]; simp
        · change inner ℝ (b (r, 0)) (J x (b (s, 1))) = _
          rw [hbJ s]
          change inner ℝ (b (r, 0)) (J x (J x (b (s, 0)))) = _
          rw [J.apply_apply, inner_neg_right, horth (r, 0) (s, 0)]
          by_cases hrs : r = s <;> simp [hrs]
        · change inner ℝ (b (r, 1)) (J x (b (s, 0))) = _
          rw [← hbJ s, horth (r, 1) (s, 1)]; simp
        · change inner ℝ (b (r, 1)) (J x (b (s, 1))) = _
          rw [hbJ s]
          change inner ℝ (b (r, 1)) (J x (J x (b (s, 0)))) = _
          rw [J.apply_apply, inner_neg_right, horth (r, 1) (s, 0)]; simp
      have hexp :
          inner ℝ (b'fun (i, 0)) (b'fun (l, 1)) =
            ∑ r : Fin n, ((Ufn r i).im * (Ufn r l).re - (Ufn r i).re * (Ufn r l).im) := by
        dsimp only [b'fun]
        simp only [sum_inner, inner_sum, map_sum, map_add, map_smul, inner_add_left,
          inner_add_right, real_inner_smul_left, real_inner_smul_right, hJ_pair]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_eq_single r (fun s _ hsr ↦ by simp [hsr]) (by simp)]
        simp; ring
      rw [hexp]
      have hu := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (M i l).im) hU_mul
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply, RCLike.star_def, Complex.im_sum, Complex.mul_im, Complex.conj_re,
        Complex.conj_im] at hu
      by_cases hil : i = l
      · subst hil
        simp only [Ufn, Finset.sum_sub_distrib, sub_eq_zero]
        refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
      · simp only [hil, ↓reduceIte, Complex.zero_im] at hu
        have hneg :
            (∑ r : Fin n, ((Ufn r i).im * (Ufn r l).re - (Ufn r i).re * (Ufn r l).im)) =
              -(∑ r : Fin n, ((U r i).re * (U r l).im + -(U r i).im * (U r l).re)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          dsimp only [Ufn]; ring
        rw [hneg, hu, neg_zero]
    have hJ_orth (u v : TangentSpace 𝓘(ℝ, E) x) : inner ℝ (J x u) (J x v) = inner ℝ u v := by
      have hinv1 := SmoothTwoForm.invariant_iff.mp hσ.invariant x v (J x u)
      change σ.eval₂ x (J x v) (J x (J x u)) = σ.eval₂ x v (J x u) at hinv1
      rw [J.apply_apply, SmoothBundleForm.eval₂_neg_right,
        SmoothBundleForm.eval₂_swap σ x (J x v) u, neg_neg] at hinv1
      rw [hσ_inner, hσ_inner, J.apply_apply, SmoothBundleForm.eval₂_neg_right,
        SmoothBundleForm.eval₂_swap σ x (J x u) v, neg_neg, hinv1]
    rcases p with ⟨i, a⟩; rcases q with ⟨l, c⟩
    fin_cases a <;> fin_cases c
    · simpa using hinner00 i l
    · simpa using hinner01 i l
    · rw [real_inner_comm]; simpa using hinner01 l i
    · change inner ℝ (J x (b'fun (i, 0))) (J x (b'fun (l, 0))) = _
      rw [hJ_orth]; simpa using hinner00 i l
  have hcard : Fintype.card (Fin n × Fin 2) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    (Module.finrank_eq_card_basis b).symm
  let b' : Module.Basis (Fin n × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    basisOfOrthonormalOfCardEqFinrank hb'_ortho hcard
  have hb'_coe : ∀ p, b' p = b'fun p := fun p ↦ by
    simp [b']
  have hb'J : ∀ i, b' (i, 1) = J x (b' (i, 0)) := fun i ↦ by
    rw [hb'_coe, hb'_coe]
  have hσd' : IsDiagTwoForm b' (σ.1 x) (fun _ ↦ 1) := by
    have horth' : ∀ p q : Fin n × Fin 2, inner ℝ (b' p) (b' q) = if p = q then 1 else 0 := by
      intro p q; rw [hb'_coe, hb'_coe]; exact orthonormal_iff_ite.mp hb'_ortho p q
    have hpair (u v : TangentSpace 𝓘(ℝ, E) x) : σ.1 x ![u, v] = -inner ℝ u (J x v) := by
      rw [hσ_inner, J.apply_apply, SmoothBundleForm.eval₂_neg_right,
        SmoothBundleForm.eval₂_apply, neg_neg]
    refine ⟨fun i l ↦ ?_, fun i l ↦ ?_, fun i l ↦ ?_⟩
    · rw [hpair, ← hb'J l]; simpa using horth' (i, 0) (l, 1)
    · rw [hpair, hb'J i, hb'J l, J.apply_apply, inner_neg_right]
      simpa [hb'J i] using horth' (i, 1) (l, 0)
    · rw [hpair, hb'J l, J.apply_apply, inner_neg_right, neg_neg]; simpa using horth' (i, 0) (l, 0)
  have h00_inv (r s : Fin n) :
      η.eval₂ x (b (r, 0)) (b (s, 0)) = η.eval₂ x (b (r, 1)) (b (s, 1)) := by
    rw [hbJ r, hbJ s, SmoothTwoForm.invariant_iff.mp hη x (b (r, 0)) (b (s, 0))]
  have h10_inv (r s : Fin n) :
      η.eval₂ x (b (r, 1)) (b (s, 0)) = -η.eval₂ x (b (r, 0)) (b (s, 1)) := by
    rw [hbJ r, hbJ s]
    change η.eval₂ x (J x (b (r, 0))) (b (s, 0)) = -η.eval₂ x (b (r, 0)) (J x (b (s, 0)))
    have hinv := SmoothTwoForm.invariant_iff.mp hη x (b (r, 0)) (J x (b (s, 0)))
    change η.eval₂ x (J x (b (r, 0))) (J x (J x (b (s, 0)))) =
      η.eval₂ x (b (r, 0)) (J x (b (s, 0))) at hinv
    rw [J.apply_apply, SmoothBundleForm.eval₂_neg_right] at hinv
    linarith
  have hη_b'01 (i l : Fin n) :
      η.eval₂ x (b' (i, 0)) (b' (l, 1)) = (UHU i l).re := by
    rw [hb'_coe (i, 0), hb'_coe (l, 1)]
    let B : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ :=
      { toFun := fun v₁ ↦
          { toFun := fun v₂ ↦ η.eval₂ x v₁ v₂
            map_add' := fun _ _ ↦ SmoothBundleForm.eval₂_add_right _ _ _ _ _
            map_smul' := fun _ _ ↦ SmoothBundleForm.eval₂_smul_right _ _ _ _ _ }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ SmoothBundleForm.eval₂_add_left _ _ _ _ _
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ SmoothBundleForm.eval₂_smul_left _ _ _ _ _ }
    change B (b'fun (i, 0)) (b'fun (l, 1)) = _
    have hu0 : b'fun (i, 0) = ∑ r : Fin n, ((Ufn r i).re • b (r, 0) + (Ufn r i).im • b (r, 1)) :=
      rfl
    have hu1 : b'fun (l, 1) =
        ∑ s : Fin n, (-(Ufn s l).im • b (s, 0) + (Ufn s l).re • b (s, 1)) := by
      dsimp only [b'fun]
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_add, map_smul, map_smul]
      change (Ufn s l).re • J x (b (s, 0)) + (Ufn s l).im • J x (b (s, 1)) = _
      rw [← hbJ s, hbJ s, J.apply_apply, smul_neg, neg_smul, add_comm]
    rw [hu0, hu1, map_sum]
    simp_rw [map_sum, LinearMap.sum_apply]
    simp only [UHU, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, RCLike.star_def, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    change -(Ufn s l).im * ((Ufn r i).re * η.eval₂ x (b (r, 0)) (b (s, 0)) +
        (Ufn r i).im * η.eval₂ x (b (r, 1)) (b (s, 0))) +
      (Ufn s l).re * ((Ufn r i).re * η.eval₂ x (b (r, 0)) (b (s, 1)) +
        (Ufn r i).im * η.eval₂ x (b (r, 1)) (b (s, 1))) = _
    rw [h00_inv, h10_inv]
    simp only [Ufn, H, unitaryFormMatrix, Matrix.of_apply, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hη_b'00 (i l : Fin n) : η.eval₂ x (b' (i, 0)) (b' (l, 0)) = 0 := by
    have him : η.eval₂ x (b' (i, 0)) (b' (l, 0)) = (UHU i l).im := by
      rw [hb'_coe (i, 0), hb'_coe (l, 0)]
      let B : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ :=
        { toFun := fun v₁ ↦
            { toFun := fun v₂ ↦ η.eval₂ x v₁ v₂
              map_add' := fun _ _ ↦ SmoothBundleForm.eval₂_add_right _ _ _ _ _
              map_smul' := fun _ _ ↦ SmoothBundleForm.eval₂_smul_right _ _ _ _ _ }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ SmoothBundleForm.eval₂_add_left _ _ _ _ _
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ SmoothBundleForm.eval₂_smul_left _ _ _ _ _ }
      change B (b'fun (i, 0)) (b'fun (l, 0)) = _
      dsimp only [b'fun]
      rw [map_sum]
      simp_rw [map_sum, LinearMap.sum_apply]
      simp only [UHU, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, RCLike.star_def, Finset.sum_mul, Complex.im_sum]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      change (Ufn s l).re * ((Ufn r i).re * η.eval₂ x (b (r, 0)) (b (s, 0)) +
          (Ufn r i).im * η.eval₂ x (b (r, 1)) (b (s, 0))) +
        (Ufn s l).im * ((Ufn r i).re * η.eval₂ x (b (r, 0)) (b (s, 1)) +
          (Ufn r i).im * η.eval₂ x (b (r, 1)) (b (s, 1))) = _
      rw [h00_inv, h10_inv]
      simp only [Ufn, H, unitaryFormMatrix, Matrix.of_apply, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [him]
    have hd := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (M i l).im) hU_diag
    change (UHU i l).im = _ at hd
    rw [hd]
    by_cases hil : i = l <;> simp [hil]
  have hηd' : IsDiagTwoForm b' (η.1 x) hH.eigenvalues := by
    refine ⟨fun i l ↦ by simpa [SmoothBundleForm.eval₂_apply] using hη_b'00 i l,
      fun i l ↦ ?_,
      fun i l ↦ ?_⟩
    · rw [← SmoothBundleForm.eval₂_apply]; simp only [hb'J i, hb'J l]
      rw [SmoothTwoForm.invariant_iff.mp hη x (b' (i, 0)) (b' (l, 0))]
      simpa [SmoothBundleForm.eval₂_apply] using hη_b'00 i l
    · rw [← SmoothBundleForm.eval₂_apply]
      have hd := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (M i l).re) hU_diag
      change (UHU i l).re = _ at hd
      rw [hη_b'01 i l, hd]
      by_cases hil : i = l <;> simp [hil]
  have hdiag_eq :
      (Matrix.diagonal fun i : Fin n ↦ (hH.eigenvalues i : ℂ)) =
        (Matrix.diagonal hH.eigenvalues).map Complex.ofReal := by
    ext i l; by_cases hil : i = l <;> simp [hil]
  rw [← Complex.hermitianElemSymm_conj_star_unitary j hU_mem H, hU_diag, hdiag_eq,
    Complex.hermitianElemSymm_map_ofReal,
    ← esymm_eq_elemSymmMatrix_diagonal j hH.eigenvalues,
    wedgePowerRatio_eq_esymm_div_choose hσ hn hjn η x b' hσd' hηd',
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hjn).ne')]

private lemma unitaryFormMatrix_isStrictHermitianGarding (hσ : σ.IsKahlerForm E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hkn : k ≤ n) {x : M}
    {b : Module.Basis (Fin n × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x)}
    (hbJ : ∀ i, b (i, 1) = SmoothAlmostComplexStructure.ofComplexManifold E M x (b (i, 0)))
    (hσd : IsDiagTwoForm b (σ.1 x) (fun _ ↦ 1))
    {α : SmoothTwoForm 𝓘(ℝ, E) M} (hα : IsKPositive hσ hn k α) :
    Complex.IsStrictHermitianGarding k (unitaryFormMatrix b α) := by
  refine ⟨unitaryFormMatrix_isHermitian hbJ hα.1, fun j hj1 hjk ↦ ?_⟩
  have hjn : j ≤ n := hjk.trans hkn
  rw [hermitianElemSymm_unitaryFormMatrix hσ hn hjn hbJ hσd hα.1]
  exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hjn))
    (hα.2 x j (Finset.mem_Icc.mpr ⟨hj1, hjk⟩))

/-- **Semipositive monotonicity (mixed ratio)**: if `α` is `k`-positive with respect to `σ`
(`1 ≤ k ≤ n`) and `β` is `J_M`-invariant and nonnegative, then `0 ≤ mixedWedgeRatio hσ hn β α k x`.
-/
theorem mixedWedgeRatio_nonneg_of_isNonneg (hσ : σ.IsKahlerForm E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α β : SmoothTwoForm 𝓘(ℝ, E) M} (hα : IsKPositive hσ hn k α)
    (hβ_nn : ∀ y v, 0 ≤ β.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v))
    (x : M) :
    0 ≤ mixedWedgeRatio hσ hn β α k x := by
  let _ := kahlerRiemannianBundle hσ
  obtain ⟨b, lam, hbJ, hσd, hαd, _⟩ := exists_unitaryBasis_isDiag hσ hn hα.1 x
  rw [mixedWedgeRatio_eq_sum_esymmDel hσ hn hk1 hkn β α x b.toBasis hσd hαd]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (esymmDel_pos_of_isKPositive hσ hn hk1 hkn hα x b.toBasis hσd hαd i).le ?_)
  simp only [OrthonormalBasis.coe_toBasis, hbJ i]
  exact hβ_nn x (b (i, 0))

/-- **Semipositive monotonicity (`k`-positivity preservation)**: if `IsKPositive hσ hn k α`
(`k ≤ n`) and `β` is `J_M`-invariant and nonnegative, then `IsKPositive hσ hn k (α + β)`. -/
theorem isKPositive_add_of_isNonneg (hσ : σ.IsKahlerForm E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hkn : k ≤ n)
    {α β : SmoothTwoForm 𝓘(ℝ, E) M} (hα : IsKPositive hσ hn k α)
    (hβ_inv : β.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hβ_nn : ∀ y v, 0 ≤ β.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v)) :
    IsKPositive hσ hn k (α + β) := by
  let _ := kahlerRiemannianBundle hσ
  refine ⟨hα.1.add hβ_inv, fun x j hj ↦ ?_⟩
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
  have hjn : j ≤ n := hjk.trans hkn
  obtain ⟨b, _, hbJ, hσd, _, _⟩ := exists_unitaryBasis_isDiag hσ hn hσ.invariant x
  have hbJ' : ∀ i, b.toBasis (i, 1) =
      SmoothAlmostComplexStructure.ofComplexManifold E M x (b.toBasis (i, 0)) := fun i ↦ hbJ i
  have hHA := (unitaryFormMatrix_isStrictHermitianGarding hσ hn hkn hbJ' hσd hα).isHermitianGarding
  have hHB := unitaryFormMatrix_posSemidef_of_isNonneg (n := n) (b := b.toBasis) hbJ' hβ_inv hβ_nn
  have hle := Complex.hermitianElemSymm_le_add_posSemidef hj1 hjk hkn hHA hHB
  rw [← unitaryFormMatrix_add,
    hermitianElemSymm_unitaryFormMatrix hσ hn hjn hbJ' hσd hα.1,
    hermitianElemSymm_unitaryFormMatrix hσ hn hjn hbJ' hσd (hα.1.add hβ_inv)] at hle
  have hpos : 0 < (Nat.choose n j : ℝ) * wedgePowerRatio hσ hn α j x :=
    mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hjn)) (hα.2 x j hj)
  exact (mul_pos_iff_of_pos_left (Nat.cast_pos.mpr (Nat.choose_pos hjn))).mp
    (lt_of_lt_of_le hpos hle)

/-- **Semipositive monotonicity (wedge-power ratio)**: if `IsKPositive hσ hn k α` (`1 ≤ k ≤ n`) and
`β` is `J_M`-invariant and nonnegative, then
`wedgePowerRatio hσ hn α k x ≤ wedgePowerRatio hσ hn (α + β) k x`. -/
theorem wedgePowerRatio_le_add_of_isNonneg (hσ : σ.IsKahlerForm E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α β : SmoothTwoForm 𝓘(ℝ, E) M} (hα : IsKPositive hσ hn k α)
    (hβ_inv : β.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hβ_nn : ∀ y v, 0 ≤ β.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v))
    (x : M) :
    wedgePowerRatio hσ hn α k x ≤ wedgePowerRatio hσ hn (α + β) k x := by
  let _ := kahlerRiemannianBundle hσ
  obtain ⟨b, _, hbJ, hσd, _, _⟩ := exists_unitaryBasis_isDiag hσ hn hσ.invariant x
  have hbJ' : ∀ i, b.toBasis (i, 1) =
      SmoothAlmostComplexStructure.ofComplexManifold E M x (b.toBasis (i, 0)) := fun i ↦ hbJ i
  have hHA := (unitaryFormMatrix_isStrictHermitianGarding hσ hn hkn hbJ' hσd hα).isHermitianGarding
  have hHB := unitaryFormMatrix_posSemidef_of_isNonneg (n := n) (b := b.toBasis) hbJ' hβ_inv hβ_nn
  have hle := Complex.hermitianElemSymm_le_add_posSemidef hk1 le_rfl hkn hHA hHB
  rw [← unitaryFormMatrix_add,
    hermitianElemSymm_unitaryFormMatrix hσ hn hkn hbJ' hσd hα.1,
    hermitianElemSymm_unitaryFormMatrix hσ hn hkn hbJ' hσd (hα.1.add hβ_inv)] at hle
  exact (mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr (Nat.choose_pos hkn))).mp hle

/-- **Linearized Gårding mixed-wedge inequality** (`thm:cga-k-hessian-mixed-wedge-concavity(iii)`):
if `α` and `β` are both `k`-positive with respect to `σ` (`1 ≤ k ≤ n`), then pointwise on `M`,
`F_k(α)^((k - 1)/k) * F_k(β)^(1/k) ≤ F_k(β, α)`. -/
theorem mixedWedgeRatio_ge_rpow (hσ : σ.IsKahlerForm E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α β : SmoothTwoForm 𝓘(ℝ, E) M}
    (hα : IsKPositive hσ hn k α) (hβ : IsKPositive hσ hn k β) (x : M) :
    wedgePowerRatio hσ hn α k x ^ (((k : ℝ) - 1) / (k : ℝ)) *
        wedgePowerRatio hσ hn β k x ^ ((1 : ℝ) / (k : ℝ)) ≤
      mixedWedgeRatio hσ hn β α k x := by
  let _ := kahlerRiemannianBundle hσ
  obtain ⟨b, lam, hbJ, hσd, hαd, _⟩ := exists_unitaryBasis_isDiag hσ hn hα.1 x
  have hbJ' : ∀ i, b.toBasis (i, 1) =
      SmoothAlmostComplexStructure.ofComplexManifold E M x (b.toBasis (i, 0)) := fun i ↦ hbJ i
  let d : Fin n → ℝ := fun i ↦ β.eval₂ x (b (i, 0)) (b (i, 1))
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
  have hHB := (unitaryFormMatrix_isStrictHermitianGarding hσ hn hkn hbJ' hσd hβ).isHermitianGarding
  obtain ⟨hD_adm, hD_le⟩ := Complex.hermitianElemSymm_le_elemSymmMatrix_diag hk1 hkn hHB
  have hD_eq : Matrix.diagonal (fun i : Fin n ↦ (unitaryFormMatrix b.toBasis β i i).re) = D := by
    ext i j; simp [D, d, unitaryFormMatrix_diag_re]
  rw [hD_eq, hermitianElemSymm_unitaryFormMatrix hσ hn hkn hbJ' hσd hβ.1] at hD_le
  have hlam_strict : TauCeti.PDE.IsStrictKAdmPV k (Matrix.diagonal lam) :=
    mem_gardingCone_iff_isStrictKAdmPV.mp
      (((isKPositive_iff_eigenvalues_mem_gardingCone hσ hn hkn α).mp hα).2 x b.toBasis lam hσd hαd)
  have hgard := TauCeti.PDE.trace_newtonTensor_mul_ge_rpow hk1 hkn hlam_strict hD_adm
  have htr : (TauCeti.PDE.newtonTensor (k - 1) (Matrix.diagonal lam) * D).trace =
      ∑ i : Fin n, esymmDel (k - 1) lam i * d i := by
    rw [TauCeti.PDE.newtonTensor_diagonal]
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag_apply,
      Matrix.diagonal_apply_eq]
    rfl
  have hSA : TauCeti.PDE.elemSymmMatrix k (Matrix.diagonal lam) =
      (Nat.choose n k : ℝ) * wedgePowerRatio hσ hn α k x := by
    rw [← esymm_eq_elemSymmMatrix_diagonal k lam,
      wedgePowerRatio_eq_esymm_div_choose hσ hn hkn α x b.toBasis hσd hαd,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne')]
  rw [hD_eq, htr, hSA] at hgard
  have hc_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hFA_nn : 0 ≤ wedgePowerRatio hσ hn α k x :=
    (hα.2 x k (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩)).le
  have hFB_nn : 0 ≤ wedgePowerRatio hσ hn β k x :=
    (hβ.2 x k (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩)).le
  have hSB_pow : ((Nat.choose n k : ℝ) * wedgePowerRatio hσ hn β k x) ^ ((1 : ℝ) / k) ≤
      (TauCeti.PDE.elemSymmMatrix k D) ^ ((1 : ℝ) / k) :=
    Real.rpow_le_rpow (mul_nonneg hc_pos.le hFB_nn) hD_le (by positivity)
  have hprod :
      (k : ℝ) * ((Nat.choose n k : ℝ) * wedgePowerRatio hσ hn α k x) ^ (((k : ℝ) - 1) / k) *
        ((Nat.choose n k : ℝ) * wedgePowerRatio hσ hn β k x) ^ ((1 : ℝ) / k) ≤
      ∑ i : Fin n, esymmDel (k - 1) lam i * d i := by
    calc (k : ℝ) * ((Nat.choose n k : ℝ) * wedgePowerRatio hσ hn α k x) ^ (((k : ℝ) - 1) / k) *
          ((Nat.choose n k : ℝ) * wedgePowerRatio hσ hn β k x) ^ ((1 : ℝ) / k)
        ≤ (k : ℝ) * ((Nat.choose n k : ℝ) * wedgePowerRatio hσ hn α k x) ^ (((k : ℝ) - 1) / k) *
            (TauCeti.PDE.elemSymmMatrix k D) ^ ((1 : ℝ) / k) :=
          mul_le_mul_of_nonneg_left hSB_pow (by positivity)
      _ ≤ ∑ i : Fin n, esymmDel (k - 1) lam i * d i := hgard
  rw [Real.mul_rpow hc_pos.le hFA_nn, Real.mul_rpow hc_pos.le hFB_nn] at hprod
  have hchoose_pow :
      (Nat.choose n k : ℝ) ^ (((k : ℝ) - 1) / k) * (Nat.choose n k : ℝ) ^ ((1 : ℝ) / k) =
        (Nat.choose n k : ℝ) := by
    rw [← Real.rpow_add hc_pos]
    have hexp : ((k : ℝ) - 1) / k + (1 : ℝ) / k = 1 := by field_simp [hk_pos.ne']; ring
    rw [hexp, Real.rpow_one]
  have hprod' :
      ((k : ℝ) * (Nat.choose n k : ℝ)) *
        (wedgePowerRatio hσ hn α k x ^ (((k : ℝ) - 1) / k) *
          wedgePowerRatio hσ hn β k x ^ ((1 : ℝ) / k)) ≤
      ∑ i : Fin n, esymmDel (k - 1) lam i * d i := by
    calc ((k : ℝ) * (Nat.choose n k : ℝ)) *
          (wedgePowerRatio hσ hn α k x ^ (((k : ℝ) - 1) / k) *
            wedgePowerRatio hσ hn β k x ^ ((1 : ℝ) / k))
        = (k : ℝ) *
            ((Nat.choose n k : ℝ) ^ (((k : ℝ) - 1) / k) * (Nat.choose n k : ℝ) ^ ((1 : ℝ) / k)) *
            (wedgePowerRatio hσ hn α k x ^ (((k : ℝ) - 1) / k) *
              wedgePowerRatio hσ hn β k x ^ ((1 : ℝ) / k)) := by rw [hchoose_pow]
      _ = (k : ℝ) * ((Nat.choose n k : ℝ) ^ (((k : ℝ) - 1) / k) *
              wedgePowerRatio hσ hn α k x ^ (((k : ℝ) - 1) / k)) *
            ((Nat.choose n k : ℝ) ^ ((1 : ℝ) / k) *
              wedgePowerRatio hσ hn β k x ^ ((1 : ℝ) / k)) := by ring
      _ ≤ ∑ i : Fin n, esymmDel (k - 1) lam i * d i := hprod
  rw [mixedWedgeRatio_eq_sum_esymmDel hσ hn hk1 hkn β α x b.toBasis hσd hαd,
    one_div_mul_eq_div, le_div_iff₀' (mul_pos hk_pos hc_pos)]
  exact hprod'

omit [FiniteDimensional ℂ E] in
private lemma wedgePow_smul (c : ℝ) (η : SmoothTwoForm 𝓘(ℝ, E) M) (j : ℕ) :
    (c • η).wedgePow j = (c ^ j) • η.wedgePow j := by
  induction j with
  | zero => ext y v; simp
  | succ j ih =>
    rw [SmoothForm.wedgePow_succ, SmoothForm.wedgePow_succ, ih, map_smul, map_smul,
      LinearMap.smul_apply, smul_smul, pow_succ]
    congr 1; ring

private lemma continuous_range_sum (m : ℕ) (f : ℕ → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun t : ℝ ↦ ∑ i ∈ Finset.range m, f i t) := by
  induction m with
  | zero => simpa using continuous_const
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hf m)

/-- **Convexity of $k$-positivity and $1/k$-concavity**
(`thm:cga-k-hessian-mixed-wedge-concavity(iv)`): if `α` and `β` are `k`-positive with respect to
`σ` (`1 ≤ k ≤ n`) and `r ∈ Set.Icc 0 1`, then `(1 - r) • α + r • β` is `k`-positive and
`(1 - r) * F_k(α)^(1/k) + r * F_k(β)^(1/k) ≤ F_k((1 - r) • α + r • β)^(1/k)`. -/
theorem isKPositive_and_rpow_convexCombo [CompactSpace M] (hσ : σ.IsKahlerForm E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α β : SmoothTwoForm 𝓘(ℝ, E) M}
    (hα : IsKPositive hσ hn k α) (hβ : IsKPositive hσ hn k β)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    IsKPositive hσ hn k ((1 - r) • α + r • β) ∧
      ∀ x : M,
        (1 - r) * wedgePowerRatio hσ hn α k x ^ ((1 : ℝ) / (k : ℝ)) +
          r * wedgePowerRatio hσ hn β k x ^ ((1 : ℝ) / (k : ℝ)) ≤
        wedgePowerRatio hσ hn ((1 - r) • α + r • β) k x ^ ((1 : ℝ) / (k : ℝ)) := by
  let γ : ℝ → SmoothTwoForm 𝓘(ℝ, E) M := fun s ↦ (1 - s) • α + s • β
  have hγ_inv (s : ℝ) :
      (γ s).Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) :=
    (hα.1.smul (1 - s)).add (hβ.1.smul s)
  have hγ_step (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : M) {j : ℕ}
      (hj1 : 1 ≤ j) (hjk : j ≤ k) (hγj : IsKPositive hσ hn j (γ s)) :
      (1 - s) * wedgePowerRatio hσ hn α j x ^ ((1 : ℝ) / (j : ℝ)) +
        s * wedgePowerRatio hσ hn β j x ^ ((1 : ℝ) / (j : ℝ)) ≤
      wedgePowerRatio hσ hn (γ s) j x ^ ((1 : ℝ) / (j : ℝ)) := by
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    have hαj : IsKPositive hσ hn j α := isKPositive_mono hσ hn hjk hα
    have hβj : IsKPositive hσ hn j β := isKPositive_mono hσ hn hjk hβ
    have hFγ_pos : 0 < wedgePowerRatio hσ hn (γ s) j x :=
      hγj.2 x j (Finset.mem_Icc.mpr ⟨hj1, le_rfl⟩)
    have hlin : wedgePowerRatio hσ hn (γ s) j x =
        (1 - s) * mixedWedgeRatio hσ hn α (γ s) j x +
          s * mixedWedgeRatio hσ hn β (γ s) j x := by
      have hscale :
          HasDerivAt (fun t : ℝ ↦ wedgePowerRatio hσ hn (γ s + t • γ s) j x)
            ((j : ℝ) * wedgePowerRatio hσ hn (γ s) j x) 0 := by
        have hjn : j ≤ n := hjk.trans hkn
        have hfun : (fun t : ℝ ↦ wedgePowerRatio hσ hn (γ s + t • γ s) j x) =
            fun t : ℝ ↦ (1 + t) ^ j * wedgePowerRatio hσ hn (γ s) j x := by
          funext t
          have hγ : γ s + t • γ s = (1 + t) • γ s := by rw [add_smul, one_smul]
          rw [hγ, wedgePowerRatio_of_le hσ hn hjn, wedgePowerRatio_of_le hσ hn hjn,
            wedgePowerTopForm_def, wedgePow_smul]
          have hcast :
              (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
                (by omega : 2 * j + 2 * (n - j) = 2 * n)
                (SmoothForm.wedge (((1 + t) ^ j) • (γ s).wedgePow j) (σ.wedgePow (n - j)))).1 x
                (SmoothTwoForm.IsKahler.stdTangentBasisAt hn x) =
              (1 + t) ^ j * (wedgePowerTopForm σ (γ s) hjn).1 x
                (SmoothTwoForm.IsKahler.stdTangentBasisAt hn x) := by
            rw [map_smul, LinearMap.smul_apply, map_smul, SmoothForm.smul_toRoughForm,
              Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]; rfl
          let bstd := SmoothTwoForm.IsKahler.stdTangentBasisAt hn x
          rw [kahlerFormRatio_eq_div_of_basis hσ hn _ x bstd,
            kahlerFormRatio_eq_div_of_basis hσ hn _ x bstd,
            hcast, mul_div_assoc]
        rw [hfun]
        simpa using (((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).pow j).mul_const
          (wedgePowerRatio hσ hn (γ s) j x)
      have hself : mixedWedgeRatio hσ hn (γ s) (γ s) j x = wedgePowerRatio hσ hn (γ s) j x :=
        (mul_left_cancel₀ hj_pos.ne'
          (hscale.unique (hasDerivAt_wedgePowerRatio_add_smul hσ hn hj1 (hjk.trans hkn)
            (γ s) (γ s) x))).symm
      rw [← hself, mixedWedgeRatio_of_mem hσ hn hj1 (hjk.trans hkn),
        mixedWedgeRatio_of_mem hσ hn hj1 (hjk.trans hkn),
        mixedWedgeRatio_of_mem hσ hn hj1 (hjk.trans hkn)]
      have htop : mixedWedgeTopForm σ (γ s) (γ s) hj1 (hjk.trans hkn) =
          (1 - s) • mixedWedgeTopForm σ α (γ s) hj1 (hjk.trans hkn) +
            s • mixedWedgeTopForm σ β (γ s) hj1 (hjk.trans hkn) := by
        ext y w
        simp only [γ, mixedWedgeTopForm_def, SmoothForm.cast_apply, Submodule.coe_add,
          SmoothForm.smul_toRoughForm, Pi.add_apply, Pi.smul_apply,
          ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
          map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      rw [htop, kahlerFormRatio_add, kahlerFormRatio_smul, kahlerFormRatio_smul]
    have hg1 := mixedWedgeRatio_ge_rpow hσ hn hj1 (hjk.trans hkn) hγj hαj x
    have hg2 := mixedWedgeRatio_ge_rpow hσ hn hj1 (hjk.trans hkn) hγj hβj x
    have hcomb :
        wedgePowerRatio hσ hn (γ s) j x ^ (((j : ℝ) - 1) / j) *
          ((1 - s) * wedgePowerRatio hσ hn α j x ^ ((1 : ℝ) / j) +
            s * wedgePowerRatio hσ hn β j x ^ ((1 : ℝ) / j)) ≤
        wedgePowerRatio hσ hn (γ s) j x := by
      have h1 : (1 - s) * (wedgePowerRatio hσ hn (γ s) j x ^ (((j : ℝ) - 1) / j) *
            wedgePowerRatio hσ hn α j x ^ ((1 : ℝ) / j)) ≤
          (1 - s) * mixedWedgeRatio hσ hn α (γ s) j x :=
        mul_le_mul_of_nonneg_left hg1 (sub_nonneg.mpr hs.2)
      have h2 : s * (wedgePowerRatio hσ hn (γ s) j x ^ (((j : ℝ) - 1) / j) *
            wedgePowerRatio hσ hn β j x ^ ((1 : ℝ) / j)) ≤
          s * mixedWedgeRatio hσ hn β (γ s) j x :=
        mul_le_mul_of_nonneg_left hg2 hs.1
      calc wedgePowerRatio hσ hn (γ s) j x ^ (((j : ℝ) - 1) / j) *
            ((1 - s) * wedgePowerRatio hσ hn α j x ^ ((1 : ℝ) / j) +
              s * wedgePowerRatio hσ hn β j x ^ ((1 : ℝ) / j))
          = (1 - s) * (wedgePowerRatio hσ hn (γ s) j x ^ (((j : ℝ) - 1) / j) *
              wedgePowerRatio hσ hn α j x ^ ((1 : ℝ) / j)) +
            s * (wedgePowerRatio hσ hn (γ s) j x ^ (((j : ℝ) - 1) / j) *
              wedgePowerRatio hσ hn β j x ^ ((1 : ℝ) / j)) := by ring
        _ ≤ (1 - s) * mixedWedgeRatio hσ hn α (γ s) j x +
            s * mixedWedgeRatio hσ hn β (γ s) j x := add_le_add h1 h2
        _ = wedgePowerRatio hσ hn (γ s) j x := hlin.symm
    have hsplit : wedgePowerRatio hσ hn (γ s) j x =
        wedgePowerRatio hσ hn (γ s) j x ^ (((j : ℝ) - 1) / j) *
          wedgePowerRatio hσ hn (γ s) j x ^ ((1 : ℝ) / j) := by
      rw [← Real.rpow_add hFγ_pos]
      have hexp : ((j : ℝ) - 1) / j + (1 : ℝ) / j = 1 := by field_simp [hj_pos.ne']; ring
      rw [hexp, Real.rpow_one]
    have hcomb' :
        wedgePowerRatio hσ hn (γ s) j x ^ (((j : ℝ) - 1) / j) *
          ((1 - s) * wedgePowerRatio hσ hn α j x ^ ((1 : ℝ) / j) +
            s * wedgePowerRatio hσ hn β j x ^ ((1 : ℝ) / j)) ≤
        wedgePowerRatio hσ hn (γ s) j x ^ (((j : ℝ) - 1) / j) *
          wedgePowerRatio hσ hn (γ s) j x ^ ((1 : ℝ) / j) :=
      hcomb.trans_eq hsplit
    exact le_of_mul_le_mul_left hcomb' (Real.rpow_pos_of_pos hFγ_pos _)
  have hall_kpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsKPositive hσ hn k (γ s) := by
    let O : Set ℝ := {s : ℝ | IsKPositive hσ hn k (γ s)}
    let U : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ O
    have hdiff_inv : (β - α).Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) := by
      have hsub_eq : β - α = β + (-1 : ℝ) • α := by rw [neg_one_smul, ← sub_eq_add_neg]
      rw [hsub_eq]; exact hβ.1.add (hα.1.smul (-1))
    have hO_open : IsOpen O := by
      rw [isOpen_iff_eventually]
      intro s hs
      obtain ⟨δ, hδ, hok⟩ :=
        isKPositive_add_smul_eventually (M := M) hσ hn hkn hs hdiff_inv
      filter_upwards [Metric.ball_mem_nhds s hδ] with t ht
      have hdiff : γ t = γ s + (t - s) • (β - α) := by
        dsimp only [γ]; module
      change IsKPositive hσ hn k (γ t)
      rw [hdiff]
      exact hok (t - s) (by simpa [Real.dist_eq] using ht)
    have hU_closed : IsClosed U := by
      rw [← closure_subset_iff_isClosed]
      intro s hs
      have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := by
        have := closure_mono (fun t (ht : t ∈ U) ↦ ht.1) hs
        rwa [isClosed_Icc.closure_eq] at this
      refine ⟨hs_mem, hγ_inv s, fun x j hj ↦ ?_⟩
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
      have hjn : j ≤ n := hjk.trans hkn
      have hcont_j : Continuous (fun t : ℝ ↦ wedgePowerRatio hσ hn (γ t) j x) := by
        have heq : ∀ t : ℝ, γ t = α + t • (β - α) := fun t ↦ by
          dsimp only [γ]; module
        simp_rw [heq, wedgePowerRatio_add_smul_eq_sum hσ hn hjn α (β - α)]
        exact continuous_range_sum (j + 1) _ fun m ↦
          (continuous_const.mul (continuous_pow m)).mul continuous_const
      set m₀ : ℝ :=
        min (wedgePowerRatio hσ hn α j x ^ ((1 : ℝ) / j))
          (wedgePowerRatio hσ hn β j x ^ ((1 : ℝ) / j))
      have hm₀_pos : 0 < m₀ := lt_min
        (Real.rpow_pos_of_pos (hα.2 x j hj) _) (Real.rpow_pos_of_pos (hβ.2 x j hj) _)
      have hge_U : ∀ t ∈ U, m₀ ^ j ≤ wedgePowerRatio hσ hn (γ t) j x := by
        intro t ht
        have hst := hγ_step t ht.1 x hj1 hjk (isKPositive_mono hσ hn hjk ht.2)
        have hcomb_m₀ : m₀ ≤ (1 - t) * wedgePowerRatio hσ hn α j x ^ ((1 : ℝ) / j) +
            t * wedgePowerRatio hσ hn β j x ^ ((1 : ℝ) / j) := by
          have h1 : (1 - t) * m₀ ≤ (1 - t) * wedgePowerRatio hσ hn α j x ^ ((1 : ℝ) / j) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr ht.1.2)
          have h2 : t * m₀ ≤ t * wedgePowerRatio hσ hn β j x ^ ((1 : ℝ) / j) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) ht.1.1
          linarith
        have hFγ_nn : 0 ≤ wedgePowerRatio hσ hn (γ t) j x := (ht.2.2 x j hj).le
        have hpow := Real.rpow_le_rpow hm₀_pos.le (hcomb_m₀.trans hst) (Nat.cast_nonneg j)
        rw [Real.rpow_natCast, ← Real.rpow_mul hFγ_nn, one_div_mul_cancel hj_pos.ne',
          Real.rpow_one] at hpow
        exact hpow
      have hge_s : m₀ ^ j ≤ wedgePowerRatio hσ hn (γ s) j x := by
        have hcl : s ∈ closure {t : ℝ | m₀ ^ j ≤ wedgePowerRatio hσ hn (γ t) j x} :=
          closure_mono (fun t ht ↦ hge_U t ht) hs
        rwa [(isClosed_le continuous_const hcont_j).closure_eq] at hcl
      exact lt_of_lt_of_le (pow_pos hm₀_pos j) hge_s
    have h0O : (0 : ℝ) ∈ O := by
      change IsKPositive hσ hn k (γ 0)
      have h0 : γ 0 = α := by simp [γ]
      rwa [h0]
    intro s hs
    by_contra hsO
    have hcov : Set.Icc (0 : ℝ) 1 ⊆ O ∪ Uᶜ := fun t _ ↦ by
      by_cases ht : t ∈ O
      · exact Or.inl ht
      · exact Or.inr fun htU ↦ ht htU.2
    obtain ⟨t, htIcc, htO, htUc⟩ :=
      (isConnected_Icc (zero_le_one (α := ℝ))).isPreconnected O Uᶜ hO_open hU_closed.isOpen_compl
        hcov ⟨0, Set.left_mem_Icc.mpr zero_le_one, h0O⟩ ⟨s, hs, fun htU ↦ hsO htU.2⟩
    exact htUc ⟨htIcc, htO⟩
  have hr_kpos : IsKPositive hσ hn k (γ r) := hall_kpos r hr
  exact ⟨hr_kpos, fun x ↦ hγ_step r hr x hk1 le_rfl hr_kpos⟩

/-- **Convexity of $k$-positivity**: convex combinations of `k`-positive forms are `k`-positive. -/
theorem isKPositive_convexCombo [CompactSpace M] (hσ : σ.IsKahlerForm E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α β : SmoothTwoForm 𝓘(ℝ, E) M}
    (hα : IsKPositive hσ hn k α) (hβ : IsKPositive hσ hn k β)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    IsKPositive hσ hn k ((1 - r) • α + r • β) :=
  (isKPositive_and_rpow_convexCombo hσ hn hk1 hkn hα hβ hr).1

/-- **$1/k$-concavity of `wedgePowerRatio`**: for `k`-positive `α, β` (`1 ≤ k ≤ n`) and
`r ∈ Set.Icc 0 1`, `(1 - r) * F_k(α)^(1/k) + r * F_k(β)^(1/k) ≤ F_k((1 - r) • α + r • β)^(1/k)`. -/
theorem wedgePowerRatio_rpow_convexCombo_ge [CompactSpace M] (hσ : σ.IsKahlerForm E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α β : SmoothTwoForm 𝓘(ℝ, E) M}
    (hα : IsKPositive hσ hn k α) (hβ : IsKPositive hσ hn k β)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (x : M) :
    (1 - r) * wedgePowerRatio hσ hn α k x ^ ((1 : ℝ) / (k : ℝ)) +
        r * wedgePowerRatio hσ hn β k x ^ ((1 : ℝ) / (k : ℝ)) ≤
      wedgePowerRatio hσ hn ((1 - r) • α + r • β) k x ^ ((1 : ℝ) / (k : ℝ)) :=
  (isKPositive_and_rpow_convexCombo hσ hn hk1 hkn hα hβ hr).2 x

/-- **Maclaurin power bound for Kähler forms** (`thm:cga-k-hessian-mixed-wedge-concavity(v)`, first
part): if `β` is Kähler and `1 ≤ k ≤ n`, then `(β^n / σ^n)^(k/n) ≤ F_k(β)`. -/
theorem wedgePowerRatio_ge_maRatio_rpow (hσ : σ.IsKahlerForm E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {β : SmoothTwoForm 𝓘(ℝ, E) M} (hβ : β.IsKahlerForm E) (x : M) :
    hσ.maRatio β hn x ^ ((k : ℝ) / (n : ℝ)) ≤ wedgePowerRatio hσ hn β k x := by
  let _ := kahlerRiemannianBundle hσ
  have hn0 : 0 < n := Nat.lt_of_lt_of_le hk1 hkn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  obtain ⟨b, lam, _, hσd, hβd, _⟩ := exists_unitaryBasis_isDiag hσ hn hβ.invariant x
  have hβ_kpos : IsKPositive hσ hn n β :=
    (isKPositive_n_iff_isKahler hσ hn hβ.isClosed).mpr hβ
  have hlam_strict : TauCeti.PDE.IsStrictKAdmPV n (Matrix.diagonal lam) :=
    mem_gardingCone_iff_isStrictKAdmPV.mp
      (((isKPositive_iff_eigenvalues_mem_gardingCone hσ hn le_rfl β).mp hβ_kpos).2
        x b.toBasis lam hσd hβd)
  have hmac := TauCeti.PDE.maclaurin_ineq_strict hk1 hkn le_rfl hlam_strict
  rw [← esymm_eq_elemSymmMatrix_diagonal n lam, ← esymm_eq_elemSymmMatrix_diagonal k lam] at hmac
  have hfn_eq : esymm n lam = hσ.maRatio β hn x := by
    have h1 := wedgePowerRatio_eq_esymm_div_choose hσ hn le_rfl β x b.toBasis hσd hβd
    rw [Nat.choose_self, Nat.cast_one, div_one, wedgePowerRatio_n_eq_maRatio] at h1
    exact h1.symm
  have hfk_eq : esymm k lam / (Nat.choose n k : ℝ) = wedgePowerRatio hσ hn β k x :=
    (wedgePowerRatio_eq_esymm_div_choose hσ hn hkn β x b.toBasis hσd hβd).symm
  rw [hfn_eq, hfk_eq, Nat.choose_self, Nat.cast_one, div_one] at hmac
  have hma_nn : 0 ≤ hσ.maRatio β hn x := (hσ.maRatio_pos hβ hn x).le
  have hFk_nn : 0 ≤ wedgePowerRatio hσ hn β k x :=
    ((isKPositive_mono hσ hn hkn hβ_kpos).2 x k (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩)).le
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hma_nn _) hmac hk_pos.le
  rw [← Real.rpow_mul hma_nn, ← Real.rpow_mul hFk_nn, one_div_mul_cancel hk_pos.ne',
    Real.rpow_one, one_div_mul_eq_div] at hpow
  exact hpow

/-- **Monge–Ampère mixed-wedge bound** (`thm:cga-k-hessian-mixed-wedge-concavity(v)`, second
part): if `β` is Kähler and `α` is `k`-positive (`1 ≤ k ≤ n`), then
`F_k(α)^((k - 1)/k) * (β^n / σ^n)^(1/n) ≤ F_k(β, α)`. -/
theorem mixedWedgeRatio_ge_maRatio (hσ : σ.IsKahlerForm E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α β : SmoothTwoForm 𝓘(ℝ, E) M}
    (hα : IsKPositive hσ hn k α) (hβ : β.IsKahlerForm E) (x : M) :
    wedgePowerRatio hσ hn α k x ^ (((k : ℝ) - 1) / (k : ℝ)) *
        hσ.maRatio β hn x ^ ((1 : ℝ) / (n : ℝ)) ≤
      mixedWedgeRatio hσ hn β α k x := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le hk1 hkn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hβ_kpos : IsKPositive hσ hn k β :=
    isKPositive_mono hσ hn hkn ((isKPositive_n_iff_isKahler hσ hn hβ.isClosed).mpr hβ)
  have hma_nn : 0 ≤ hσ.maRatio β hn x := (hσ.maRatio_pos hβ hn x).le
  have hmac := wedgePowerRatio_ge_maRatio_rpow hσ hn hk1 hkn hβ x
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hma_nn _) hmac (by positivity : (0 : ℝ) ≤ 1 / k)
  rw [← Real.rpow_mul hma_nn,
    show ((k : ℝ) / (n : ℝ)) * ((1 : ℝ) / (k : ℝ)) = 1 / (n : ℝ) from by
      field_simp [hk_pos.ne', hn_pos.ne']] at hrpow
  have hFA_nn : 0 ≤ wedgePowerRatio hσ hn α k x :=
    (hα.2 x k (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩)).le
  exact (mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hFA_nn _)).trans
    (mixedWedgeRatio_ge_rpow hσ hn hk1 hkn hα hβ_kpos x)

end PointwiseMixedWedge

end TauCeti
