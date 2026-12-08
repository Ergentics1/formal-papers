module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic

/-!
# SVD Top Singular Vector Rayleigh Quotients and Unit-Modulus Phase Extraction

Establishes complex matrix analysis results for singular value decompositions (SVDs) of
Hermitian positive-semidefinite matrices, entrywise unit-modulus phase extraction, and rank-one
Hermitian outer-product indefiniteness:

1. **Unitary column normalization**: every column of `U ∈ Matrix.unitaryGroup (Fin M) ℂ` has
   unit Euclidean norm (`Matrix.sum_norm_sq_unitary_col`).
2. **SVD eigenvector and Rayleigh quotient upper bound**: for any Hermitian positive-semidefinite
   matrix `A : Matrix (Fin M) (Fin M) ℂ` (`0 < M`) and any SVD `A = U * diagonal d * V` with
   `0 ≤ d`, the first column `u₁` of `U` is an eigenvector of `A` with eigenvalue `d 0`
   (`Matrix.posSemidef_svd_first_col_eigenvector`). Moreover, for any matrix `A` with an SVD
   having `0 ≤ d` antitone, `(star w ⬝ᵥ (A *ᵥ w)).re ≤ d 0 * ∑ m, ‖w m‖ ^ 2` for every
   `w : Fin M → ℂ` (`Matrix.posSemidef_quadForm_le_singularValue_zero`).
3. **Orthogonal-projection lower bound and phase extraction**: proves the orthogonal-projection
   lower bound `d₀ * ‖star u₁ ⬝ᵥ w‖ ^ 2 ≤ (star w ⬝ᵥ (A *ᵥ w)).re` for any unit eigenvector `u₁`
   (`Matrix.posSemidef_quadForm_ge_of_unit_eigenvector`), defines entrywise unit-modulus phase
   extraction `Matrix.phaseExtract` (`u i / ‖u i‖` for `u i ≠ 0`, `1` otherwise), and proves
   `d 0 ≤ d 0 * ‖u₁‖₁ ^ 2 ≤ (star (phaseExtract u₁) ⬝ᵥ (A *ᵥ phaseExtract u₁)).re` for the first
   left singular vector `u₁` (`Matrix.posSemidef_svd_phaseExtract_quadForm_ge`).
4. **Rank-one Hermitian outer-product indefiniteness**: for any two unit-modulus vectors
   `u, v : Fin M → ℂ` with `‖star v ⬝ᵥ u‖ < M`, the trace-zero Hermitian difference
   `vecMulVec v (star v) - vecMulVec u (star u)` is never positive semidefinite
   (`Matrix.not_posSemidef_vecMulVec_sub_of_unit_modulus`).
-/

public section

namespace Matrix

open scoped ComplexConjugate ComplexOrder

/-- Every column of a complex unitary matrix has unit Euclidean norm. -/
theorem sum_norm_sq_unitary_col {M : ℕ} (U : Matrix.unitaryGroup (Fin M) ℂ) (j : Fin M) :
    ∑ m : Fin M, ‖(U : Matrix (Fin M) (Fin M) ℂ) m j‖ ^ 2 = 1 := by
  have hU : (U : Matrix (Fin M) (Fin M) ℂ)ᴴ * (U : Matrix (Fin M) (Fin M) ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.property
  have h00 := congrArg (fun X : Matrix (Fin M) (Fin M) ℂ ↦ X j j) hU
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h00
  have hre := congrArg Complex.re h00
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re, Complex.one_re] at hre
  exact hre

/-- For any Hermitian positive-semidefinite matrix `A` and any singular value decomposition
`A = U * diagonal d * V` with `U, V` unitary and `0 ≤ d`, the first column of `U` is an
eigenvector of `A` with eigenvalue `d 0`. -/
theorem posSemidef_svd_first_col_eigenvector {M : ℕ} (hM : 0 < M)
    {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosSemidef)
    (U V : Matrix.unitaryGroup (Fin M) ℂ) (d : Fin M → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hSVD : A = (U : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal (fun i ↦ (d i : ℂ)) * (V : Matrix (Fin M) (Fin M) ℂ)) :
    let u₁ : Fin M → ℂ := fun m ↦ (U : Matrix (Fin M) (Fin M) ℂ) m ⟨0, hM⟩
    A *ᵥ u₁ = (d ⟨0, hM⟩ : ℂ) • u₁ := by
  intro u₁
  let i0 : Fin M := ⟨0, hM⟩
  let e0 : Fin M → ℂ := Pi.single i0 1
  let D : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal (fun i ↦ (d i : ℂ))
  let v₁ : Fin M → ℂ := ((V : Matrix (Fin M) (Fin M) ℂ)ᴴ) *ᵥ e0
  have hu₁_eq : u₁ = (U : Matrix (Fin M) (Fin M) ℂ) *ᵥ e0 := by
    ext m
    simp [u₁, Matrix.mulVec, dotProduct, e0, Pi.single_apply, i0]
  have hVV : (V : Matrix (Fin M) (Fin M) ℂ) * (V : Matrix (Fin M) (Fin M) ℂ)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp V.property
  have hUU : (U : Matrix (Fin M) (Fin M) ℂ)ᴴ * (U : Matrix (Fin M) (Fin M) ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.property
  have hDe : D *ᵥ e0 = (d i0 : ℂ) • e0 := by
    ext m
    by_cases hm : m = i0
    · subst hm; simp [D, e0]
    · simp [D, e0, hm]
  have hAv₁ : A *ᵥ v₁ = (d i0 : ℂ) • u₁ := by
    rw [hSVD, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hVv : (V : Matrix (Fin M) (Fin M) ℂ) *ᵥ v₁ = e0 := by
      rw [Matrix.mulVec_mulVec, hVV, Matrix.one_mulVec]
    rw [hVv, hDe, Matrix.mulVec_smul, ← hu₁_eq]
  have hAH : Aᴴ = (V : Matrix (Fin M) (Fin M) ℂ)ᴴ * D * (U : Matrix (Fin M) (Fin M) ℂ)ᴴ := by
    rw [hSVD, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    have hDH : Dᴴ = D := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [D]
      · simp [D, hij, Ne.symm hij]
    rw [hDH, Matrix.mul_assoc]
  have hAu₁ : A *ᵥ u₁ = (d i0 : ℂ) • v₁ := by
    rw [← hA.isHermitian.eq, hAH, hu₁_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    have hUe : (U : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ
        ((U : Matrix (Fin M) (Fin M) ℂ) *ᵥ e0) = e0 := by
      rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
    rw [hUe, hDe, Matrix.mulVec_smul]
  by_cases hd0 : d i0 = 0
  · rw [hAu₁, hd0]; simp
  · have hd0_pos : 0 < d i0 := lt_of_le_of_ne (hd i0) (Ne.symm hd0)
    have hdiff : A *ᵥ (u₁ - v₁) = -((d i0 : ℂ) • (u₁ - v₁)) := by
      rw [Matrix.mulVec_sub, hAu₁, hAv₁]
      module
    have hpsd := hA.dotProduct_mulVec_nonneg (u₁ - v₁)
    rw [hdiff, dotProduct_neg, dotProduct_smul, smul_eq_mul] at hpsd
    have hdot_norm : star (u₁ - v₁) ⬝ᵥ (u₁ - v₁) =
        ((∑ m : Fin M, ‖u₁ m - v₁ m‖ ^ 2 : ℝ) : ℂ) := by
      rw [dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Pi.star_apply, Pi.sub_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hdot_norm, ← Complex.ofReal_mul, ← Complex.ofReal_neg] at hpsd
    have hle : 0 ≤ -(d i0 * ∑ m : Fin M, ‖u₁ m - v₁ m‖ ^ 2) :=
      (RCLike.le_iff_re_im.mp hpsd).1
    have hsum_nonneg : 0 ≤ ∑ m : Fin M, ‖u₁ m - v₁ m‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_zero : ∑ m : Fin M, ‖u₁ m - v₁ m‖ ^ 2 = 0 := by nlinarith
    have hall : ∀ m ∈ (Finset.univ : Finset (Fin M)), ‖u₁ m - v₁ m‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_zero
    have huv : u₁ = v₁ := by
      ext m
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hall m (Finset.mem_univ m))))
    rw [hAu₁, ← huv]

/-- Rayleigh quotient upper bound from any SVD `A = U * diagonal d * V` with `0 ≤ d` antitone:
`(star w ⬝ᵥ (A *ᵥ w)).re ≤ d 0 * ∑ m, ‖w m‖ ^ 2` for every `w : Fin M → ℂ`. -/
theorem posSemidef_quadForm_le_singularValue_zero {M : ℕ} (hM : 0 < M)
    {A : Matrix (Fin M) (Fin M) ℂ}
    (U V : Matrix.unitaryGroup (Fin M) ℂ) (d : Fin M → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hanti : Antitone d)
    (hSVD : A = (U : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal (fun i ↦ (d i : ℂ)) * (V : Matrix (Fin M) (Fin M) ℂ))
    (w : Fin M → ℂ) :
    (star w ⬝ᵥ (A *ᵥ w)).re ≤ d ⟨0, hM⟩ * ∑ m : Fin M, ‖w m‖ ^ 2 := by
  let D : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal (fun i ↦ (d i : ℂ))
  let x : Fin M → ℂ := (U : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ w
  let z : Fin M → ℂ := (V : Matrix (Fin M) (Fin M) ℂ) *ᵥ w
  have hquad : star w ⬝ᵥ (A *ᵥ w) = ∑ i : Fin M, (d i : ℂ) * (star (x i) * z i) := by
    rw [hSVD, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hadj : star w ⬝ᵥ ((U : Matrix (Fin M) (Fin M) ℂ) *ᵥ (D *ᵥ z)) =
        star x ⬝ᵥ (D *ᵥ z) := by
      dsimp [x]
      rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [hadj, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [D, Matrix.mulVec_diagonal]
    rw [mul_left_comm, Pi.star_apply]
  have hUU : (U : Matrix (Fin M) (Fin M) ℂ) * (U : Matrix (Fin M) (Fin M) ℂ)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp U.property
  have hVV : (V : Matrix (Fin M) (Fin M) ℂ)ᴴ * (V : Matrix (Fin M) (Fin M) ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp V.property
  have hx_norm : ∑ i : Fin M, ‖x i‖ ^ 2 = ∑ m : Fin M, ‖w m‖ ^ 2 := by
    have hdot : star x ⬝ᵥ x = star w ⬝ᵥ w := by
      dsimp [x]
      rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
        Matrix.vecMul_vecMul, hUU, Matrix.vecMul_one]
    have hre := congrArg Complex.re hdot
    simpa [dotProduct, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.re_sum, Complex.ofReal_re] using hre
  have hz_norm : ∑ i : Fin M, ‖z i‖ ^ 2 = ∑ m : Fin M, ‖w m‖ ^ 2 := by
    have hdot : star z ⬝ᵥ z = star w ⬝ᵥ w := by
      dsimp [z]
      rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.vecMul_vecMul, hVV,
        Matrix.vecMul_one]
    have hre := congrArg Complex.re hdot
    simpa [dotProduct, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.re_sum, Complex.ofReal_re] using hre
  calc
    (star w ⬝ᵥ (A *ᵥ w)).re
      ≤ ‖star w ⬝ᵥ (A *ᵥ w)‖ := Complex.re_le_norm _
    _ = ‖∑ i : Fin M, (d i : ℂ) * (star (x i) * z i)‖ := by rw [hquad]
    _ ≤ ∑ i : Fin M, ‖(d i : ℂ) * (star (x i) * z i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin M, d i * (‖x i‖ * ‖z i‖) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd i), norm_star]
    _ ≤ ∑ i : Fin M, d ⟨0, hM⟩ * ((‖x i‖ ^ 2 + ‖z i‖ ^ 2) / 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hdi : d i ≤ d ⟨0, hM⟩ := hanti (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
        have hamgm : ‖x i‖ * ‖z i‖ ≤ (‖x i‖ ^ 2 + ‖z i‖ ^ 2) / 2 := by
          linarith [two_mul_le_add_sq ‖x i‖ ‖z i‖]
        exact mul_le_mul hdi hamgm (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hd ⟨0, hM⟩)
    _ = d ⟨0, hM⟩ * ((∑ i : Fin M, ‖x i‖ ^ 2 + ∑ i : Fin M, ‖z i‖ ^ 2) / 2) := by
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
    _ = d ⟨0, hM⟩ * ∑ m : Fin M, ‖w m‖ ^ 2 := by
        rw [hx_norm, hz_norm]
        ring

/-- Orthogonal-projection lower bound for any Hermitian positive-semidefinite matrix `A` and any
unit eigenvector `u₁` (`A *ᵥ u₁ = d₀ • u₁`):
`d₀ * ‖star u₁ ⬝ᵥ w‖ ^ 2 ≤ (star w ⬝ᵥ (A *ᵥ w)).re`. -/
theorem posSemidef_quadForm_ge_of_unit_eigenvector {M : ℕ}
    {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosSemidef)
    {u₁ : Fin M → ℂ} (hu₁ : ∑ m : Fin M, ‖u₁ m‖ ^ 2 = 1)
    {d₀ : ℝ} (heig : A *ᵥ u₁ = (d₀ : ℂ) • u₁) (w : Fin M → ℂ) :
    d₀ * ‖star u₁ ⬝ᵥ w‖ ^ 2 ≤ (star w ⬝ᵥ (A *ᵥ w)).re := by
  let c : ℂ := star u₁ ⬝ᵥ w
  let wperp : Fin M → ℂ := w - c • u₁
  have hu₁_dot : star u₁ ⬝ᵥ u₁ = 1 := by
    have hre : (star u₁ ⬝ᵥ u₁).re = 1 := by
      simpa [dotProduct, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.re_sum, Complex.ofReal_re] using hu₁
    have him : (star u₁ ⬝ᵥ u₁).im = 0 := by
      simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow, Complex.im_sum]
    exact Complex.ext hre him
  have hu₁_perp : star u₁ ⬝ᵥ wperp = 0 := by
    dsimp [wperp, c]
    rw [dotProduct_sub, dotProduct_smul, hu₁_dot, smul_eq_mul, mul_one, sub_self]
  have hperp_u₁ : star wperp ⬝ᵥ u₁ = 0 := by
    have hconj : star wperp ⬝ᵥ u₁ = star (star u₁ ⬝ᵥ wperp) := by
      simp [dotProduct, star_sum, mul_comm]
    rw [hconj, hu₁_perp, star_zero]
  have hu₁_Aperp : star u₁ ⬝ᵥ (A *ᵥ wperp) = 0 := by
    have hadj : star u₁ ⬝ᵥ (A *ᵥ wperp) = star (Aᴴ *ᵥ u₁) ⬝ᵥ wperp := by
      rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [hadj, hA.isHermitian.eq, heig, star_smul, smul_dotProduct, hu₁_perp, smul_zero]
  have hw_eq : w = c • u₁ + wperp := by
    dsimp [wperp]
    abel
  have hsplit : star w ⬝ᵥ (A *ᵥ w) =
      ((d₀ * ‖c‖ ^ 2 : ℝ) : ℂ) + star wperp ⬝ᵥ (A *ᵥ wperp) := by
    rw [hw_eq, Matrix.mulVec_add, Matrix.mulVec_smul, heig, smul_smul, star_add, add_dotProduct,
      dotProduct_add, dotProduct_add, star_smul, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, hu₁_dot, hu₁_Aperp, hperp_u₁, smul_eq_mul, smul_eq_mul,
      mul_one, smul_zero]
    have hc_sq : star c * (c * (d₀ : ℂ)) = ((d₀ * ‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [← mul_assoc, Complex.star_def, Complex.conj_mul', mul_comm]
      push_cast
      rfl
    rw [hc_sq]
    ring
  have hre := congrArg Complex.re hsplit
  rw [Complex.add_re, Complex.ofReal_re] at hre
  have hpsd_re : 0 ≤ (star wperp ⬝ᵥ (A *ᵥ wperp)).re :=
    (RCLike.le_iff_re_im.mp (hA.dotProduct_mulVec_nonneg wperp)).1
  linarith

/-- Entrywise unit-modulus phase extraction on a complex vector `u : ι → ℂ`, sending nonzero
entries `u i` to `u i / ‖u i‖` and zero entries to `1`. -/
@[expose] noncomputable def phaseExtract {ι : Type*} (u : ι → ℂ) (i : ι) : ℂ :=
  if u i = 0 then 1 else u i / (‖u i‖ : ℂ)

theorem phaseExtract_def {ι : Type*} (u : ι → ℂ) :
    phaseExtract u = fun i ↦ if u i = 0 then 1 else u i / (‖u i‖ : ℂ) :=
  rfl

theorem phaseExtract_apply {ι : Type*} (u : ι → ℂ) (i : ι) :
    phaseExtract u i = if u i = 0 then 1 else u i / (‖u i‖ : ℂ) :=
  rfl

/-- Every coordinate of `Matrix.phaseExtract u` has modulus `1`. -/
@[simp]
theorem norm_phaseExtract {ι : Type*} (u : ι → ℂ) (i : ι) :
    ‖phaseExtract u i‖ = 1 := by
  rw [phaseExtract_apply]
  split_ifs with hi
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hi)]

/-- Phase-alignment identity: `star (u i) * phaseExtract u i = ‖u i‖` for every `i`. -/
theorem star_mul_phaseExtract {ι : Type*} (u : ι → ℂ) (i : ι) :
    star (u i) * phaseExtract u i = ((‖u i‖ : ℝ) : ℂ) := by
  rw [phaseExtract_apply]
  split_ifs with hi
  · simp [hi]
  · rw [mul_div_assoc', Complex.star_def, Complex.conj_mul', sq]
    have hnorm : (‖u i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hi)
    exact mul_div_cancel_right₀ _ hnorm

/-- Entrywise phase extraction from the first left singular vector `u₁` of an SVD of a Hermitian
positive-semidefinite matrix `A` attains a quadratic form value at least `d 0 * ‖u₁‖₁ ^ 2 ≥ d 0`.
-/
theorem posSemidef_svd_phaseExtract_quadForm_ge {M : ℕ} (hM : 0 < M)
    {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosSemidef)
    (U V : Matrix.unitaryGroup (Fin M) ℂ) (d : Fin M → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hSVD : A = (U : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal (fun i ↦ (d i : ℂ)) * (V : Matrix (Fin M) (Fin M) ℂ)) :
    let u₁ : Fin M → ℂ := fun m ↦ (U : Matrix (Fin M) (Fin M) ℂ) m ⟨0, hM⟩
    let w : Fin M → ℂ := phaseExtract u₁
    d ⟨0, hM⟩ ≤ d ⟨0, hM⟩ * (∑ m : Fin M, ‖u₁ m‖) ^ 2 ∧
      d ⟨0, hM⟩ * (∑ m : Fin M, ‖u₁ m‖) ^ 2 ≤ (star w ⬝ᵥ (A *ᵥ w)).re := by
  intro u₁ w
  have hu₁_norm : ∑ m : Fin M, ‖u₁ m‖ ^ 2 = 1 := sum_norm_sq_unitary_col U ⟨0, hM⟩
  have hl1_ge_one : 1 ≤ (∑ m : Fin M, ‖u₁ m‖) ^ 2 := by
    have hsq : ∑ m : Fin M, ‖u₁ m‖ ^ 2 ≤ (∑ m : Fin M, ‖u₁ m‖) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun m _ ↦ norm_nonneg (u₁ m)
    linarith
  have hd0 : 0 ≤ d ⟨0, hM⟩ := hd ⟨0, hM⟩
  refine ⟨le_mul_of_one_le_right hd0 hl1_ge_one, ?_⟩
  have heig : A *ᵥ u₁ = (d ⟨0, hM⟩ : ℂ) • u₁ :=
    posSemidef_svd_first_col_eigenvector hM hA U V d hd hSVD
  have hbound := posSemidef_quadForm_ge_of_unit_eigenvector hA hu₁_norm heig w
  have hinner : star u₁ ⬝ᵥ w = ((∑ m : Fin M, ‖u₁ m‖ : ℝ) : ℂ) := by
    rw [dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    exact star_mul_phaseExtract u₁ m
  rw [hinner, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun m _ ↦ norm_nonneg _)]
    at hbound
  exact hbound

/-- Rank-one Hermitian outer-product trace indefiniteness: for any two unit-modulus vectors
`u, v : Fin M → ℂ` that are not collinear (`‖star v ⬝ᵥ u‖ < M`), the trace-zero Hermitian
difference `vecMulVec v (star v) - vecMulVec u (star u)` is never positive semidefinite. -/
theorem not_posSemidef_vecMulVec_sub_of_unit_modulus {M : ℕ}
    {u v : Fin M → ℂ} (hu : ∀ m : Fin M, ‖u m‖ = 1) (hv : ∀ m : Fin M, ‖v m‖ = 1)
    (hnoncol : ‖star v ⬝ᵥ u‖ < M) :
    ¬ (Matrix.vecMulVec v (star v) - Matrix.vecMulVec u (star u)).PosSemidef := by
  intro hpsd
  let s : ℂ := star v ⬝ᵥ u
  let w : Fin M → ℂ := (M : ℂ) • u - s • v
  have hvv : star v ⬝ᵥ v = (M : ℂ) := by
    rw [dotProduct]
    have hterm : ∀ m : Fin M, (starRingEnd ℂ) (v m) * v m = 1 := fun m ↦ by
      rw [Complex.conj_mul', hv m]
      norm_num
    simp [hterm]
  have huu : star u ⬝ᵥ u = (M : ℂ) := by
    rw [dotProduct]
    have hterm : ∀ m : Fin M, (starRingEnd ℂ) (u m) * u m = 1 := fun m ↦ by
      rw [Complex.conj_mul', hu m]
      norm_num
    simp [hterm]
  have huv : star u ⬝ᵥ v = star s := by
    simp [s, dotProduct, star_sum, mul_comm]
  have hvw : star v ⬝ᵥ w = 0 := by
    dsimp [w]
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, hvv]
    change (M : ℂ) • s - s • (M : ℂ) = 0
    ring
  have huw : star u ⬝ᵥ w = (((M : ℝ) ^ 2 - ‖s‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [w]
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, huu, huv, smul_eq_mul, smul_eq_mul]
    have hss : s * star s = ((‖s‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hss]
    push_cast
    ring
  have hmul_vecMulVec : ∀ (a b x : Fin M → ℂ),
      Matrix.vecMulVec a b *ᵥ x = (b ⬝ᵥ x) • a := by
    intro a b x
    ext i
    simp [Matrix.mulVec, Matrix.vecMulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
  have hquad : star w ⬝ᵥ ((Matrix.vecMulVec v (star v) - Matrix.vecMulVec u (star u)) *ᵥ w) =
      -(((M : ℝ) ^ 2 - ‖s‖ ^ 2) ^ 2 : ℝ) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, hmul_vecMulVec, hmul_vecMulVec,
      dotProduct_smul, dotProduct_smul, hvw, zero_smul, zero_sub]
    have hwu : star w ⬝ᵥ u = star (star u ⬝ᵥ w) := by
      simp [dotProduct, star_sum, mul_comm]
    rw [hwu, huw, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
    push_cast
    ring
  have hnonneg := (RCLike.le_iff_re_im.mp (hpsd.dotProduct_mulVec_nonneg w)).1
  rw [hquad] at hnonneg
  simp only [RCLike.re_to_complex, Complex.zero_re, Complex.neg_re, Complex.ofReal_re] at hnonneg
  have hM_nonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hs_nonneg : 0 ≤ ‖s‖ := norm_nonneg s
  have hdiff_pos : 0 < (M : ℝ) ^ 2 - ‖s‖ ^ 2 := by nlinarith
  have hsq_pos : 0 < ((M : ℝ) ^ 2 - ‖s‖ ^ 2) ^ 2 := sq_pos_of_pos hdiff_pos
  linarith

end Matrix
