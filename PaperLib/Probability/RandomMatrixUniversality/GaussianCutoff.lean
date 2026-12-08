module

public import PaperLib.Probability.RandomMatrixUniversality.GaussianOpNorm
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Probability.Distributions.Semicircle.LocationScale

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Analysis.Matrix.Resolvent.Derivative
import TauCeti.Probability.Distributions.Semicircle.ResolventTransform

/-!
# Smooth Spectral Cutoff and Cutoff-Poincaré Variance Bound

This file builds the `C¹` trace-moment spectral cutoff `specCutoff` for generalized complex
Hermitian Gaussian matrices `gaussianProfileMatrix a g`, proves its diagonal sign-flip invariance
`specCutoff_signFlip` and squared-gradient bound `sum_sq_deriv_specCutoff_le`, establishes
differentiability and derivative formulas for the resolvent (including
`profileComplexDeriv_resolvent_apply`), and proves the master cutoff-Poincaré variance bound
`variance_specCutoff_mul_le` for `C¹` functionals on `{‖A(g)‖ < R₃}` multiplied by `specCutoff`.
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ComplexConjugate
open Filter MeasureTheory Metric Set

namespace ProbabilityTheory

section ExteriorResolventCutoff

/-- Real normed-algebra structure on complex matrices via the L2 operator norm. -/
local instance matrixComplexNormedAlgebraReal (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

theorem abs_eigenvalues_le_l2_opNorm {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (j : Fin N) : |hH.eigenvalues j| ≤ ‖H‖ := by
  rw [hH.l2_opNorm_eq_norm_eigenvalues]
  simpa [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues j

theorem notMem_spectrum_of_forall_Icc {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) {R δ : ℝ} (hδ : 0 < δ) (hR : ‖H‖ ≤ R) {z : ℂ}
    (hz : ∀ x ∈ Icc (-R) R, δ ≤ ‖(x : ℂ) - z‖) :
    z ∉ spectrum ℂ H := by
  rw [hH.spectrum_eq_image_range]
  rintro ⟨_, ⟨j, rfl⟩, hjeq⟩
  have hjle : |hH.eigenvalues j| ≤ R := (abs_eigenvalues_le_l2_opNorm hH j).trans hR
  have hmem : hH.eigenvalues j ∈ Icc (-R) R := abs_le.mp hjle
  have h0 := hz (hH.eigenvalues j) hmem
  have hsub : ((hH.eigenvalues j : ℂ) - z) = 0 := sub_eq_zero.mpr hjeq
  rw [hsub, norm_zero] at h0
  linarith

theorem isUnit_sub_smul_one_of_forall_Icc {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) {R δ : ℝ} (hδ : 0 < δ) (hR : ‖H‖ ≤ R) {z : ℂ}
    (hz : ∀ x ∈ Icc (-R) R, δ ≤ ‖(x : ℂ) - z‖) :
    IsUnit (H - z • 1) := by
  simpa [Algebra.algebraMap_eq_smul_one] using
    (spectrum.notMem_iff.mp (notMem_spectrum_of_forall_Icc hH hδ hR hz)).neg

theorem l2_opNorm_inv_sub_smul_one_le_of_forall_Icc {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) {R δ : ℝ} (hδ : 0 < δ) (hR : ‖H‖ ≤ R) {z : ℂ}
    (hz : ∀ x ∈ Icc (-R) R, δ ≤ ‖(x : ℂ) - z‖) :
    ‖(H - z • 1)⁻¹‖ ≤ δ⁻¹ := by
  rw [hH.l2_opNorm_inv_sub_smul_one (notMem_spectrum_of_forall_Icc hH hδ hR hz)]
  refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hδ.le)).mpr fun j ↦ ?_
  rw [norm_inv]
  exact inv_anti₀ hδ (hz (hH.eigenvalues j)
    (abs_le.mp ((abs_eigenvalues_le_l2_opNorm hH j).trans hR)))

theorem sum_normSq_col_le_opNorm_sq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (j : Fin N) :
    ∑ i : Fin N, ‖M i j‖ ^ 2 ≤ ‖M‖ ^ 2 := by
  let e : EuclideanSpace ℂ (Fin N) := EuclideanSpace.single j (1 : ℂ)
  have he : ‖e‖ = 1 := by simp [e]
  have hmul := M.l2_opNorm_mulVec e
  have hcol : ‖WithLp.toLp 2 (M *ᵥ e.ofLp)‖ ^ 2 = ∑ i : Fin N, ‖M i j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [e, Matrix.mulVec, dotProduct]
  have hle : ‖WithLp.toLp 2 (M *ᵥ e.ofLp)‖ ≤ ‖M‖ := by simpa [he] using hmul
  calc ∑ i : Fin N, ‖M i j‖ ^ 2 = ‖WithLp.toLp 2 (M *ᵥ e.ofLp)‖ ^ 2 := hcol.symm
    _ ≤ ‖M‖ ^ 2 := by gcongr

theorem sum_normSq_row_le_opNorm_sq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) :
    ∑ j : Fin N, ‖M i j‖ ^ 2 ≤ ‖M‖ ^ 2 := by
  have h := sum_normSq_col_le_opNorm_sq Mᴴ i
  simpa [Matrix.conjTranspose_apply, norm_star, Matrix.l2_opNorm_conjTranspose] using h

theorem sum_normSq_le_card_mul_opNorm_sq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    ∑ i : Fin N, ∑ j : Fin N, ‖M i j‖ ^ 2 ≤ (N : ℝ) * ‖M‖ ^ 2 := by
  calc ∑ i : Fin N, ∑ j : Fin N, ‖M i j‖ ^ 2
      ≤ ∑ _i : Fin N, ‖M‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ sum_normSq_row_le_opNorm_sq M i
    _ = (N : ℝ) * ‖M‖ ^ 2 := by simp

private lemma profileBasis_eq_single {N : ℕ} (a : Fin N → Fin N → ℝ) (p : Fin N × Fin N) :
    profileBasis a p = gaussianProfileMatrix a (Pi.single p 1) := by
  have h0 : gaussianProfileMatrix a 0 = 0 := by
    ext i j; simp [gaussianProfileMatrix_def]
  have hupd := gaussianProfileMatrix_update a 0 p 1
  have hsing : Function.update (0 : Fin N × Fin N → ℝ) p 1 = Pi.single p 1 := by
    ext q; by_cases hq : q = p <;> simp [hq]
  simpa [h0, hsing] using hupd.symm

theorem sum_normSq_trace_mul_profileBasis_le {N : ℕ} {a : Fin N → Fin N → ℝ} {c₂ : ℝ}
    (hsym : ∀ u v, a u v = a v u) (hnn : ∀ u v, 0 ≤ a u v)
    (hmax : ∀ i j, a i j ≤ c₂ / (N : ℝ)) (M : Matrix (Fin N) (Fin N) ℂ) :
    ∑ p : Fin N × Fin N, ‖(profileBasis a p * M).trace‖ ^ 2 ≤
      (2 * c₂ / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, ‖M i j‖ ^ 2 := by
  have hterm (p : Fin N × Fin N) :
      ‖(profileBasis a p * M).trace‖ ^ 2 ≤
        (c₂ / (N : ℝ)) * (‖M p.1 p.2‖ ^ 2 + ‖M p.2 p.1‖ ^ 2) := by
    rcases p with ⟨i, j⟩
    have htr : (profileBasis a (i, j) * M).trace =
        ∑ u : Fin N, ∑ v : Fin N, profileBasis a (i, j) u v * M v u := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [htr, profileBasis_eq_single]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hval : (∑ u : Fin N, ∑ v : Fin N,
          gaussianProfileMatrix a (Pi.single (i, j) 1) u v * M v u) =
          ((Real.sqrt (a i j / 2) : ℝ) : ℂ) * (M j i + M i j) := by
        have hent (u v : Fin N) : gaussianProfileMatrix a (Pi.single (i, j) 1) u v =
            if u = i ∧ v = j then ((Real.sqrt (a i j / 2) : ℝ) : ℂ)
            else if u = j ∧ v = i then ((Real.sqrt (a i j / 2) : ℝ) : ℂ) else 0 := by
          rw [gaussianProfileMatrix_def]; simp only [Matrix.of_apply]
          rcases lt_trichotomy u v with huv | rfl | hvu
          · by_cases h1 : u = i ∧ v = j
            · rcases h1 with ⟨rfl, rfl⟩; simp [huv.ne, huv]
            · simp [huv.ne, huv, h1, show ¬(u = j ∧ v = i) from fun h ↦
                absurd (h.1 ▸ h.2 ▸ huv) hij.not_gt,
                show ¬(v = i ∧ u = j) from fun h ↦ absurd (h.1 ▸ h.2 ▸ huv) hij.not_gt]
          · simp [show ¬(u = i ∧ u = j) from fun h ↦ hij.ne (h.1.symm.trans h.2),
              show ¬(u = j ∧ u = i) from fun h ↦ hij.ne' (h.1.symm.trans h.2)]
          · by_cases h2 : u = j ∧ v = i
            · rcases h2 with ⟨rfl, rfl⟩; simp [hvu.ne', hvu.not_gt]
            · simp [hvu.ne', hvu.not_gt, h2, show ¬(u = i ∧ v = j) from fun h ↦
                absurd (h.1 ▸ h.2 ▸ hvu) hij.not_gt,
                show ¬(v = i ∧ u = j) from fun h ↦ h2 ⟨h.2, h.1⟩]
        simp_rw [hent]
        have h1 (u : Fin N) :
            (∑ v : Fin N, (if u = i ∧ v = j then ((Real.sqrt (a i j / 2) : ℝ) : ℂ)
              else if u = j ∧ v = i then ((Real.sqrt (a i j / 2) : ℝ) : ℂ) else 0) * M v u) =
            (if u = i then ((Real.sqrt (a i j / 2) : ℝ) : ℂ) * M j i
              else if u = j then ((Real.sqrt (a i j / 2) : ℝ) : ℂ) * M i j else 0) := by
          by_cases hui : u = i
          · subst hui
            rw [Finset.sum_eq_single j]
            · simp
            · intro v _ hvj; simp [hvj, hij.ne]
            · simp
          · by_cases huj : u = j
            · subst huj
              rw [Finset.sum_eq_single i]
              · simp [hij.ne']
              · intro v _ hvi; simp [hvi, hij.ne']
              · simp
            · simp only [hui, huj, ↓reduceIte]
              refine Finset.sum_eq_zero fun v _ ↦ ?_
              split_ifs with h1 h2
              · exact h1.1.elim
              · exact h2.1.elim
              · exact zero_mul _
        simp_rw [h1]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have h3 : (∑ x ∈ Finset.univ.erase i,
            if x = i then ((Real.sqrt (a i j / 2) : ℝ) : ℂ) * M j i
            else if x = j then ((Real.sqrt (a i j / 2) : ℝ) : ℂ) * M i j else 0) =
            ((Real.sqrt (a i j / 2) : ℝ) : ℂ) * M i j := by
          rw [Finset.sum_eq_single j]
          · simp [hij.ne']
          · intro x hx hxj; simp [(Finset.mem_erase.mp hx).1, hxj]
          · intro hj; exact (hj (Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ j⟩)).elim
        simp only [↓reduceIte, h3]; ring
      rw [hval, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg (hnn i j) zero_le_two)]
      have hsq : ‖M j i + M i j‖ ^ 2 ≤ 2 * (‖M i j‖ ^ 2 + ‖M j i‖ ^ 2) := by
        have h1 : ‖M j i + M i j‖ ≤ ‖M j i‖ + ‖M i j‖ := norm_add_le _ _
        have h2 : ‖M j i + M i j‖ ^ 2 ≤ (‖M j i‖ + ‖M i j‖) ^ 2 := by gcongr
        nlinarith [sq_nonneg (‖M i j‖ - ‖M j i‖)]
      calc (a i j / 2) * ‖M j i + M i j‖ ^ 2
          ≤ (a i j / 2) * (2 * (‖M i j‖ ^ 2 + ‖M j i‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq (div_nonneg (hnn i j) zero_le_two)
        _ = a i j * (‖M i j‖ ^ 2 + ‖M j i‖ ^ 2) := by ring
        _ ≤ (c₂ / (N : ℝ)) * (‖M i j‖ ^ 2 + ‖M j i‖ ^ 2) := by gcongr; exact hmax i j
    · have hval : (∑ u : Fin N, ∑ v : Fin N,
          gaussianProfileMatrix a (Pi.single (i, i) 1) u v * M v u) =
          ((Real.sqrt (a i i) : ℝ) : ℂ) * M i i := by
        have hent (u v : Fin N) : gaussianProfileMatrix a (Pi.single (i, i) 1) u v =
            if u = i ∧ v = i then ((Real.sqrt (a i i) : ℝ) : ℂ) else 0 := by
          rw [gaussianProfileMatrix_def]; simp only [Matrix.of_apply]
          rcases lt_trichotomy u v with huv | rfl | hvu
          · simp [huv.ne, huv, show ¬(u = i ∧ v = i) from fun h ↦ huv.ne (h.1.trans h.2.symm),
              show ¬(v = i ∧ u = i) from fun h ↦ huv.ne' (h.1.trans h.2.symm)]
          · by_cases hui : u = i
            · subst hui; simp
            · simp [hui]
          · simp [hvu.ne', hvu.not_gt,
              show ¬(u = i ∧ v = i) from fun h ↦ hvu.ne' (h.1.trans h.2.symm),
              show ¬(v = i ∧ u = i) from fun h ↦ hvu.ne (h.1.trans h.2.symm)]
        simp_rw [hent]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · simp
          · intro v _ hvi; simp [hvi]
          · simp
        · intro u _ hui; exact Finset.sum_eq_zero fun v _ ↦ by simp [hui]
        · simp
      rw [hval, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hnn i i)]
      have hc : 0 ≤ c₂ / (N : ℝ) := (hnn i i).trans (hmax i i)
      nlinarith [hmax i i, sq_nonneg ‖M i i‖]
    · have hval : (∑ u : Fin N, ∑ v : Fin N,
          gaussianProfileMatrix a (Pi.single (i, j) 1) u v * M v u) =
          ((Real.sqrt (a j i / 2) : ℝ) : ℂ) * Complex.I * (M i j - M j i) := by
        have hent (u v : Fin N) : gaussianProfileMatrix a (Pi.single (i, j) 1) u v =
            if u = j ∧ v = i then ((Real.sqrt (a j i / 2) : ℝ) : ℂ) * Complex.I
            else if u = i ∧ v = j then -(((Real.sqrt (a j i / 2) : ℝ) : ℂ) * Complex.I)
            else 0 := by
          rw [gaussianProfileMatrix_def]; simp only [Matrix.of_apply]
          rcases lt_trichotomy u v with huv | rfl | hvu
          · by_cases h1 : u = j ∧ v = i
            · rcases h1 with ⟨rfl, rfl⟩; simp [huv.ne, huv]
            · simp [huv.ne, huv, h1, show ¬(u = i ∧ v = j) from fun h ↦
                absurd (h.1 ▸ h.2 ▸ huv) hji.not_gt,
                show ¬(v = i ∧ u = j) from fun h ↦ h1 ⟨h.2, h.1⟩]
          · simp [show ¬(u = j ∧ u = i) from fun h ↦ hji.ne (h.1.symm.trans h.2),
              show ¬(u = i ∧ u = j) from fun h ↦ hji.ne' (h.1.symm.trans h.2)]
          · by_cases h2 : u = i ∧ v = j
            · rcases h2 with ⟨rfl, rfl⟩; simp [hvu.ne', hvu.not_gt]
            · simp [hvu.ne', hvu.not_gt, h2, show ¬(u = j ∧ v = i) from fun h ↦
                absurd (h.1 ▸ h.2 ▸ hvu) hji.not_gt,
                show ¬(v = i ∧ u = j) from fun h ↦ absurd (h.1 ▸ h.2 ▸ hvu) hji.not_gt]
        simp_rw [hent]
        have h1 (u : Fin N) :
            (∑ v : Fin N, (if u = j ∧ v = i then ((Real.sqrt (a j i / 2) : ℝ) : ℂ) * Complex.I
              else if u = i ∧ v = j then -(((Real.sqrt (a j i / 2) : ℝ) : ℂ) * Complex.I)
              else 0) * M v u) =
            (if u = j then ((Real.sqrt (a j i / 2) : ℝ) : ℂ) * Complex.I * M i j
              else if u = i then -(((Real.sqrt (a j i / 2) : ℝ) : ℂ) * Complex.I) * M j i
              else 0) := by
          by_cases huj : u = j
          · subst huj
            rw [Finset.sum_eq_single i]
            · simp
            · intro v _ hvi; simp [hvi, hji.ne]
            · simp
          · by_cases hui : u = i
            · subst hui
              rw [Finset.sum_eq_single j]
              · simp [hji.ne']
              · intro v _ hvj; simp [hvj, hji.ne']
              · simp
            · simp only [huj, hui, ↓reduceIte]
              refine Finset.sum_eq_zero fun v _ ↦ ?_
              split_ifs with h1 h2
              · exact h1.1.elim
              · exact h2.1.elim
              · exact zero_mul _
        simp_rw [h1]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have h3 : (∑ x ∈ Finset.univ.erase j,
            if x = j then ((Real.sqrt (a j i / 2) : ℝ) : ℂ) * Complex.I * M i j
            else if x = i then -(((Real.sqrt (a j i / 2) : ℝ) : ℂ) * Complex.I) * M j i else 0) =
            -(((Real.sqrt (a j i / 2) : ℝ) : ℂ) * Complex.I) * M j i := by
          rw [Finset.sum_eq_single i]
          · simp [hji.ne']
          · intro x hx hxi; simp [(Finset.mem_erase.mp hx).1, hxi]
          · intro hi; exact (hi (Finset.mem_erase.mpr ⟨hji.ne', Finset.mem_univ i⟩)).elim
        simp only [↓reduceIte, h3]; ring
      rw [hval, norm_mul, norm_mul, Complex.norm_I, mul_one, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (div_nonneg (hnn j i) zero_le_two)]
      have hsq : ‖M i j - M j i‖ ^ 2 ≤ 2 * (‖M i j‖ ^ 2 + ‖M j i‖ ^ 2) := by
        have h1 : ‖M i j - M j i‖ ≤ ‖M i j‖ + ‖M j i‖ := norm_sub_le _ _
        have h2 : ‖M i j - M j i‖ ^ 2 ≤ (‖M i j‖ + ‖M j i‖) ^ 2 := by gcongr
        nlinarith [sq_nonneg (‖M i j‖ - ‖M j i‖)]
      calc (a j i / 2) * ‖M i j - M j i‖ ^ 2
          ≤ (a j i / 2) * (2 * (‖M i j‖ ^ 2 + ‖M j i‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq (div_nonneg (hnn j i) zero_le_two)
        _ = a i j * (‖M i j‖ ^ 2 + ‖M j i‖ ^ 2) := by rw [hsym j i]; ring
        _ ≤ (c₂ / (N : ℝ)) * (‖M i j‖ ^ 2 + ‖M j i‖ ^ 2) := by gcongr; exact hmax i j
  calc ∑ p : Fin N × Fin N, ‖(profileBasis a p * M).trace‖ ^ 2
      ≤ ∑ p : Fin N × Fin N, (c₂ / (N : ℝ)) * (‖M p.1 p.2‖ ^ 2 + ‖M p.2 p.1‖ ^ 2) :=
        Finset.sum_le_sum fun p _ ↦ hterm p
    _ = (c₂ / (N : ℝ)) * ((∑ i : Fin N, ∑ j : Fin N, ‖M i j‖ ^ 2) +
          (∑ i : Fin N, ∑ j : Fin N, ‖M j i‖ ^ 2)) := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
        congr 1; simp_rw [Finset.sum_add_distrib]
    _ = (2 * c₂ / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, ‖M i j‖ ^ 2 := by
        rw [Finset.sum_comm (f := fun i j ↦ ‖M j i‖ ^ 2)]; ring

theorem gaussianProfileMatrix_linear {N : ℕ} (a : Fin N → Fin N → ℝ) :
    ∃ L : (Fin N × Fin N → ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ,
      ∀ g, L g = gaussianProfileMatrix a g := by
  let Llin : (Fin N × Fin N → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    { toFun := gaussianProfileMatrix a
      map_add' := fun g h ↦ by
        ext i j; simp only [gaussianProfileMatrix_def, Matrix.add_apply, Matrix.of_apply,
          Pi.add_apply]
        split_ifs <;> push_cast <;> ring
      map_smul' := fun r g ↦ by
        ext i j; simp only [gaussianProfileMatrix_def, Matrix.smul_apply, Matrix.of_apply,
          RingHom.id_apply, Complex.real_smul, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> push_cast <;> ring }
  exact ⟨Llin.toContinuousLinearMap, fun _ ↦ rfl⟩

theorem contDiff_gaussianProfileMatrix {N : ℕ} (a : Fin N → Fin N → ℝ) :
    ContDiff ℝ 1 (gaussianProfileMatrix a) := by
  obtain ⟨L, hL⟩ := gaussianProfileMatrix_linear a
  have : gaussianProfileMatrix a = L := funext fun g ↦ (hL g).symm
  rw [this]; exact L.contDiff

theorem contDiffAt_resolvent_gaussianProfileMatrix {N : ℕ} (a : Fin N → Fin N → ℝ)
    (B : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) {g : Fin N × Fin N → ℝ}
    (hu : IsUnit (gaussianProfileMatrix a g + B - z • 1)) :
    ContDiffAt ℝ 1 (fun h ↦ (gaussianProfileMatrix a h + B - z • 1)⁻¹) g := by
  obtain ⟨u, hux⟩ := hu
  have haff : ContDiffAt ℝ 1 (fun h ↦ gaussianProfileMatrix a h + B - z • 1) g :=
    (((contDiff_gaussianProfileMatrix a).contDiffAt).add contDiffAt_const).sub contDiffAt_const
  have hinv : ContDiffAt ℝ 1 Ring.inverse (gaussianProfileMatrix a g + B - z • 1) := by
    rw [← hux]; exact contDiffAt_ringInverse ℝ u
  simpa only [Function.comp_def, Matrix.nonsing_inv_eq_ringInverse] using hinv.comp g haff

theorem hasDerivAt_resolvent_gaussianProfileMatrix_update {N : ℕ} (a : Fin N → Fin N → ℝ)
    (B : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) {g : Fin N × Fin N → ℝ}
    (hu : IsUnit (gaussianProfileMatrix a g + B - z • 1)) (p : Fin N × Fin N) :
    HasDerivAt (fun s : ℝ ↦ (gaussianProfileMatrix a (Function.update g p s) + B - z • 1)⁻¹)
      (-((gaussianProfileMatrix a g + B - z • 1)⁻¹ * profileBasis a p *
        (gaussianProfileMatrix a g + B - z • 1)⁻¹)) (g p) := by
  obtain ⟨u, hux⟩ := hu
  have h1 : HasDerivAt (fun s : ℝ ↦ gaussianProfileMatrix a (Function.update g p s) + B - z • 1)
      (profileBasis a p) (g p) :=
    ((hasDerivAt_gaussianProfileMatrix_update a g p).add_const B).sub_const (z • 1)
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq (g p) h1 (by
    simpa [Function.update_eq_self] using hux)
  simpa [Matrix.nonsing_inv_eq_ringInverse, Function.update_eq_self, hux,
    ContinuousLinearMap.mulLeftRight_apply] using! hi

theorem profileComplexDeriv_resolvent_apply {N : ℕ} {a : Fin N → Fin N → ℝ}
    (hsym : ∀ u v, a u v = a v u) (hnn : ∀ u v, 0 ≤ a u v)
    (B : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) {g : Fin N × Fin N → ℝ}
    (hu : IsUnit (gaussianProfileMatrix a g + B - z • 1)) (i j u v : Fin N) :
    profileComplexDeriv a (fun h ↦ (gaussianProfileMatrix a h + B - z • 1)⁻¹ u v) g i j =
      -(a i j : ℂ) * (gaussianProfileMatrix a g + B - z • 1)⁻¹ u j *
        (gaussianProfileMatrix a g + B - z • 1)⁻¹ i v := by
  set R := (gaussianProfileMatrix a g + B - z • 1)⁻¹
  have hdp (p : Fin N × Fin N) :
      deriv (fun s : ℝ ↦ (gaussianProfileMatrix a (Function.update g p s) + B - z • 1)⁻¹ u v)
        (g p) = -(∑ r : Fin N, ∑ q : Fin N, R u r * profileBasis a p r q * R q v) := by
    have hd := (Matrix.entryLinearMap ℝ ℂ u v).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      (g p) (hasDerivAt_resolvent_gaussianProfileMatrix_update a B z hu p)
    have hval : deriv (fun s : ℝ ↦
        (gaussianProfileMatrix a (Function.update g p s) + B - z • 1)⁻¹ u v) (g p) =
        -(R * profileBasis a p * R) u v := by
      simpa [Function.comp_def, R] using hd.deriv
    rw [hval]; congr 1
    simp only [R, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [profileComplexDeriv_def]
  simp_rw [hdp]
  have hcomb :
      (if i = j then
          ((Real.sqrt (a i i) : ℝ) : ℂ) *
            -(∑ r : Fin N, ∑ q : Fin N, R u r * profileBasis a (i, i) r q * R q v)
        else if i < j then
          ((Real.sqrt (a i j / 2) : ℝ) : ℂ) *
            (-(∑ r : Fin N, ∑ q : Fin N, R u r * profileBasis a (i, j) r q * R q v) +
              Complex.I * -(∑ r : Fin N, ∑ q : Fin N, R u r * profileBasis a (j, i) r q * R q v))
        else
          ((Real.sqrt (a j i / 2) : ℝ) : ℂ) *
            (-(∑ r : Fin N, ∑ q : Fin N, R u r * profileBasis a (j, i) r q * R q v) -
              Complex.I * -(∑ r : Fin N, ∑ q : Fin N,
                R u r * profileBasis a (i, j) r q * R q v))) =
      -(∑ r : Fin N, ∑ q : Fin N, R u r *
        (if i = j then ((Real.sqrt (a i i) : ℝ) : ℂ) * profileBasis a (i, i) r q
          else if i < j then
            ((Real.sqrt (a i j / 2) : ℝ) : ℂ) *
              (profileBasis a (i, j) r q + Complex.I * profileBasis a (j, i) r q)
          else
            ((Real.sqrt (a j i / 2) : ℝ) : ℂ) *
              (profileBasis a (j, i) r q - Complex.I * profileBasis a (i, j) r q)) * R q v) := by
    split_ifs <;>
      simp only [mul_neg, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_neg_distrib] <;>
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hcomb]
  simp_rw [profileBasis_apply_combo hsym hnn i j]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp [mul_assoc, mul_left_comm]
    · intro q _ hqi; simp [hqi]
    · simp
  · intro r _ hrj; exact Finset.sum_eq_zero fun q _ ↦ by simp [hrj]
  · simp

/-- Explicit `C¹` Hermite transition bump equal to `1` on `(-∞, 0]` and `0` on `[1, ∞)`. -/
def bump01 (u : ℝ) : ℝ :=
  if u ≤ 0 then 1 else if u < 1 then (1 - u) ^ 2 * (1 + 2 * u) else 0

private lemma bump01_nonneg (u : ℝ) : 0 ≤ bump01 u := by
  unfold bump01; split_ifs with h1 h2
  · norm_num
  · have : 0 < u := not_le.mp h1; positivity
  · exact le_rfl

private lemma bump01_le_one (u : ℝ) : bump01 u ≤ 1 := by
  unfold bump01; split_ifs with h1 h2
  · exact le_rfl
  · have hu : 0 < u := not_le.mp h1
    nlinarith [sq_nonneg u, mul_pos hu (sub_pos.mpr h2)]
  · norm_num

private lemma hasDerivAt_bump01 (u : ℝ) :
    HasDerivAt bump01 (if 0 < u ∧ u < 1 then -6 * u * (1 - u) else 0) u := by
  have hpoly (x : ℝ) : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2 * (1 + 2 * t)) (-6 * x * (1 - x)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (2 * (1 - x) ^ 1 * (-1)) x := by
      simpa using ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).fun_pow 2
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t) 2 x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id x).const_mul 2)
    convert h1.fun_mul h2 using 1; ring
  have hlim : Tendsto (fun t : ℝ ↦ 3 * |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hc : Tendsto (fun t : ℝ ↦ 3 * |t|) (𝓝 (0 : ℝ)) (𝓝 (3 * |(0 : ℝ)|)) :=
      (continuous_const.mul continuous_abs).tendsto 0
    simpa using hc.mono_left nhdsWithin_le_nhds
  rcases lt_trichotomy u 0 with hu0 | rfl | hu0
  · simp only [hu0.not_gt, false_and, ↓reduceIte]
    exact (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hu0) fun t ht ↦ by unfold bump01; simp [le_of_lt ht])
  · simp only [lt_self_iff_false, false_and, ↓reduceIte]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hbd : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        ‖t⁻¹ • (bump01 (0 + t) - bump01 0)‖ ≤ 3 * |t| := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with t ht hball
      have ht1 : |t| < 1 := by simpa [Real.dist_eq] using hball
      simp only [zero_add, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      have h0 : bump01 0 = 1 := by unfold bump01; simp
      rw [h0]
      by_cases hle : t ≤ 0
      · unfold bump01; simp [hle]
      · have hlt1 : t < 1 := (abs_lt.mp ht1).2
        unfold bump01; simp only [hle, hlt1, ↓reduceIte]
        have hfact : (1 - t) ^ 2 * (1 + 2 * t) - 1 = t ^ 2 * (2 * t - 3) := by ring
        rw [hfact, abs_mul, abs_pow, show |t|⁻¹ * (|t| ^ 2 * |2 * t - 3|) = |t| * |2 * t - 3| by
          have : |t| ≠ 0 := abs_ne_zero.mpr ht
          field_simp]
        have h3 : |2 * t - 3| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith [abs_nonneg t]
    exact squeeze_zero_norm' hbd hlim
  · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · simp only [hu0, hu1, and_self, ↓reduceIte]
      exact (hpoly u).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hu0 hu1) fun t ⟨ht0, ht1⟩ ↦ by
          unfold bump01; simp [not_le.mpr ht0, ht1])
    · simp only [lt_self_iff_false, and_false, ↓reduceIte]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hbd : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
          ‖t⁻¹ • (bump01 (1 + t) - bump01 1)‖ ≤ 3 * |t| := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with t ht hball
        have ht1 : |t| < 1 := by simpa [Real.dist_eq] using hball
        simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
        have h1 : bump01 1 = 0 := by unfold bump01; simp
        rw [h1, sub_zero]
        by_cases hge : 0 ≤ t
        · unfold bump01; simp [show ¬(1 + t ≤ 0) by linarith, show ¬(1 + t < 1) by linarith]
        · have hneg : t < 0 := not_le.mp hge
          have hgt0 : 0 < 1 + t := by linarith [(abs_lt.mp ht1).1]
          have hlt1 : 1 + t < 1 := by linarith
          unfold bump01; simp only [not_le.mpr hgt0, hlt1, ↓reduceIte]
          have hfact : (1 - (1 + t)) ^ 2 * (1 + 2 * (1 + t)) = t ^ 2 * (3 + 2 * t) := by ring
          rw [hfact, abs_mul, abs_pow, show |t|⁻¹ * (|t| ^ 2 * |3 + 2 * t|) = |t| * |3 + 2 * t| by
            have : |t| ≠ 0 := abs_ne_zero.mpr ht
            field_simp]
          have h3 : |3 + 2 * t| ≤ 3 := abs_le.mpr ⟨by linarith [(abs_lt.mp ht1).1], by linarith⟩
          nlinarith [abs_nonneg t]
      exact squeeze_zero_norm' hbd hlim
    · simp only [hu1.not_gt, and_false, ↓reduceIte]
      exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hu1) fun t ht ↦ by
          have ht1 : 1 < t := ht
          unfold bump01; simp [show ¬(t ≤ 0) by linarith, show ¬(t < 1) by linarith])

private lemma contDiff_bump01 : ContDiff ℝ 1 bump01 := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_bump01 u).differentiableAt, ?_⟩
  have hdeq : deriv bump01 = fun u ↦ if 0 < u ∧ u < 1 then -6 * u * (1 - u) else 0 :=
    funext fun u ↦ (hasDerivAt_bump01 u).deriv
  rw [hdeq]
  have hrewrite : (fun u : ℝ ↦ if 0 < u ∧ u < 1 then -6 * u * (1 - u) else 0) =
      fun u : ℝ ↦ -6 * max 0 (min u 1) * (1 - max 0 (min u 1)) := by
    ext u; by_cases h1 : u ≤ 0
    · simp [not_lt.mpr h1, min_eq_left (h1.trans zero_le_one), max_eq_left h1]
    · by_cases h2 : u < 1
      · have hp : 0 < u := not_le.mp h1
        simp [hp, h2, min_eq_left h2.le, max_eq_right hp.le]
      · have hge : 1 ≤ u := not_lt.mp h2
        simp [h2, min_eq_right hge]
  rw [hrewrite]; fun_prop

private lemma abs_deriv_bump01_le (u : ℝ) : |deriv bump01 u| ≤ 3 / 2 := by
  rw [(hasDerivAt_bump01 u).deriv]; split_ifs with h
  · rw [abs_of_nonpos (by nlinarith [h.1, h.2])]
    nlinarith [sq_nonneg (u - 1 / 2)]
  · norm_num

/-- Smooth trace-moment spectral cutoff `χ(g) = bump01((Re Tr(A(g)^{2k}) - L/2) / (L/2))`. -/
def specCutoff {N : ℕ} (a : Fin N → Fin N → ℝ) (k : ℕ) (L : ℝ) (g : Fin N × Fin N → ℝ) : ℝ :=
  bump01 ((((gaussianProfileMatrix a g ^ (2 * k)).trace).re - L / 2) / (L / 2))

theorem specCutoff_nonneg {N : ℕ} (a : Fin N → Fin N → ℝ) (k : ℕ) (L : ℝ)
    (g : Fin N × Fin N → ℝ) : 0 ≤ specCutoff a k L g :=
  bump01_nonneg _

theorem specCutoff_le_one {N : ℕ} (a : Fin N → Fin N → ℝ) (k : ℕ) (L : ℝ)
    (g : Fin N × Fin N → ℝ) : specCutoff a k L g ≤ 1 :=
  bump01_le_one _

theorem specCutoff_eq_one {N : ℕ} {a : Fin N → Fin N → ℝ}
    {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : 0 < L) {g : Fin N × Fin N → ℝ}
    (hbd : (N : ℝ) * ‖gaussianProfileMatrix a g‖ ^ (2 * k) ≤ L / 2) :
    specCutoff a k L g = 1 := by
  unfold specCutoff bump01
  have htr : ((gaussianProfileMatrix a g ^ (2 * k)).trace).re ≤ L / 2 :=
    (re_trace_pow_two_mul_le_card_mul_opNorm (isHermitian_gaussianProfileMatrix a g) hk).trans hbd
  have hle : (((gaussianProfileMatrix a g ^ (2 * k)).trace).re - L / 2) / (L / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htr) (by positivity)
  simp [hle]

theorem specCutoff_eq_zero_of_le {N : ℕ} (a : Fin N → Fin N → ℝ) (k : ℕ) {L : ℝ}
    (hL : 0 < L) {g : Fin N × Fin N → ℝ}
    (hge : L ≤ ((gaussianProfileMatrix a g ^ (2 * k)).trace).re) :
    specCutoff a k L g = 0 := by
  unfold specCutoff bump01
  have h1 : 1 ≤ (((gaussianProfileMatrix a g ^ (2 * k)).trace).re - L / 2) / (L / 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  simp [show ¬((((gaussianProfileMatrix a g ^ (2 * k)).trace).re - L / 2) / (L / 2) ≤ 0) by
    linarith, show ¬((((gaussianProfileMatrix a g ^ (2 * k)).trace).re - L / 2) / (L / 2) < 1) by
    linarith]

theorem specCutoff_signFlip {N : ℕ} (a : Fin N → Fin N → ℝ) (k : ℕ) (L : ℝ)
    (s : Fin N → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) (g : Fin N × Fin N → ℝ) :
    specCutoff a k L (fun p ↦ s p.1 * s p.2 * g p) = specCutoff a k L g := by
  unfold specCutoff
  set D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun i ↦ (s i : ℂ))
  have hD2 : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; rcases hs i with h1 | h1 <;> simp [h1]
    · rfl
  have hmat : gaussianProfileMatrix a (fun p ↦ s p.1 * s p.2 * g p) =
      D * gaussianProfileMatrix a g * D := gaussianProfileMatrix_signFlip a s g
  have hpow (m : ℕ) (hm : 0 < m) : (D * gaussianProfileMatrix a g * D) ^ m =
      D * gaussianProfileMatrix a g ^ m * D := by
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ m =>
        rw [pow_succ, ih (Nat.succ_pos m)]
        have hassoc :
            (D * gaussianProfileMatrix a g ^ (m + 1) * D) * (D * gaussianProfileMatrix a g * D) =
              D * (gaussianProfileMatrix a g ^ (m + 1) * (D * D) *
                gaussianProfileMatrix a g) * D := by
          simp only [Matrix.mul_assoc]
        rw [hassoc, hD2, Matrix.mul_one, ← pow_succ]
  cases k with
  | zero => simp [hmat]
  | succ k =>
    rw [hmat, hpow (2 * (k + 1)) (by omega), Matrix.trace_mul_cycle, hD2, Matrix.one_mul]

theorem contDiff_re_trace_pow {N : ℕ} (a : Fin N → Fin N → ℝ) (m : ℕ) :
    ContDiff ℝ 1 (fun g ↦ ((gaussianProfileMatrix a g ^ m).trace).re) := by
  have hpow : ContDiff ℝ 1 (fun g ↦ gaussianProfileMatrix a g ^ m) :=
    (contDiff_gaussianProfileMatrix a).pow m
  have htr : ContDiff ℝ 1 (fun g ↦ (gaussianProfileMatrix a g ^ m).trace) :=
    (Matrix.traceLinearMap (Fin N) ℝ ℂ).toContinuousLinearMap.contDiff.comp hpow
  exact Complex.reCLM.contDiff.comp htr

theorem contDiff_specCutoff {N : ℕ} (a : Fin N → Fin N → ℝ) (k : ℕ) (L : ℝ) :
    ContDiff ℝ 1 (specCutoff a k L) :=
  contDiff_bump01.comp (((contDiff_re_trace_pow a (2 * k)).sub contDiff_const).div_const (L / 2))

theorem hasDerivAt_update_self {N : ℕ} (g : Fin N × Fin N → ℝ) (p : Fin N × Fin N) :
    HasDerivAt (fun s : ℝ ↦ Function.update g p s) (Pi.single p (1 : ℝ)) (g p) := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hslope : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      t⁻¹ • (Function.update g p (g p + t) - Function.update g p (g p)) = Pi.single p 1 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    ext q; by_cases hq : q = p
    · subst hq; simp [ht]
    · simp [hq]
  exact tendsto_const_nhds.congr' (hslope.mono fun _ h ↦ h.symm)

private lemma hasDerivAt_re_trace_pow_update {N : ℕ} (a : Fin N → Fin N → ℝ)
    (m : ℕ) (hm : 0 < m) (g : Fin N × Fin N → ℝ) (p : Fin N × Fin N) :
    HasDerivAt (fun s : ℝ ↦ ((gaussianProfileMatrix a (Function.update g p s) ^ m).trace).re)
      ((m : ℝ) * ((profileBasis a p * gaussianProfileMatrix a g ^ (m - 1)).trace).re) (g p) := by
  have hpow_d : ∀ r : ℕ,
      HasDerivAt (fun s : ℝ ↦ gaussianProfileMatrix a (Function.update g p s) ^ r)
        (∑ j : Fin r, gaussianProfileMatrix a g ^ j.val * profileBasis a p *
          gaussianProfileMatrix a g ^ (r - 1 - j.val)) (g p) := by
    intro r
    induction r with
    | zero => simpa using hasDerivAt_const (g p) (1 : Matrix (Fin N) (Fin N) ℂ)
    | succ r ih =>
      have hd1 := hasDerivAt_gaussianProfileMatrix_update a g p
      have hmul := ih.fun_mul hd1
      simp only [Function.update_eq_self] at hmul
      convert hmul using 1
      · funext s; exact pow_succ (gaussianProfileMatrix a (Function.update g p s)) r
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
          Matrix.mul_one, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hle : 1 ≤ r - j.val := by omega
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← pow_succ,
          show r - 1 - j.val + 1 = r - j.val by omega, Matrix.mul_assoc]
  have htr_d :=
    (Matrix.traceLinearMap (Fin N) ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      (g p) (hpow_d m)
  have hre_d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (g p) htr_d
  have hterm (j : Fin m) :
      ((gaussianProfileMatrix a g ^ j.val * profileBasis a p *
          gaussianProfileMatrix a g ^ (m - 1 - j.val)).trace).re =
      ((profileBasis a p * gaussianProfileMatrix a g ^ (m - 1)).trace).re := by
    rw [Matrix.trace_mul_cycle, ← pow_add,
      show m - 1 - j.val + j.val = m - 1 by omega, Matrix.trace_mul_comm]
  have hval : Complex.reCLM ((Matrix.traceLinearMap (Fin N) ℝ ℂ).toContinuousLinearMap
      (∑ j : Fin m, gaussianProfileMatrix a g ^ j.val * profileBasis a p *
        gaussianProfileMatrix a g ^ (m - 1 - j.val))) =
      (m : ℝ) * ((profileBasis a p * gaussianProfileMatrix a g ^ (m - 1)).trace).re := by
    simp only [map_sum, Complex.reCLM_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.traceLinearMap_apply, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [← hval]
  exact hre_d

theorem sum_sq_deriv_specCutoff_le {N : ℕ} {a : Fin N → Fin N → ℝ} {c₂ : ℝ}
    (hsym : ∀ u v, a u v = a v u) (hnn : ∀ u v, 0 ≤ a u v)
    (hmax : ∀ i j, a i j ≤ c₂ / (N : ℝ)) (hc₂ : 0 ≤ c₂)
    {k : ℕ} (hk : 0 < k) {R₀ R₂ : ℝ} (hR₂ : 0 < R₂)
    (hNR₀ : (N : ℝ) * R₀ ^ (2 * k) ≤ R₂ ^ (2 * k) / 2) (g : Fin N × Fin N → ℝ) :
    ∑ p : Fin N × Fin N,
        (deriv (fun s ↦ specCutoff a k (R₂ ^ (2 * k)) (Function.update g p s)) (g p)) ^ 2 ≤
      (72 * (k : ℝ) ^ 2 * c₂ / R₂ ^ 2) *
        (if R₀ < ‖gaussianProfileMatrix a g‖ then (1 : ℝ) else 0) := by
  set L : ℝ := R₂ ^ (2 * k)
  have hL : 0 < L := pow_pos hR₂ (2 * k)
  set T : ℝ := ((gaussianProfileMatrix a g ^ (2 * k)).trace).re
  set u : ℝ := (T - L / 2) / (L / 2)
  have hderiv (p : Fin N × Fin N) :
      deriv (fun s ↦ specCutoff a k L (Function.update g p s)) (g p) =
        deriv bump01 u * ((((2 * k : ℕ) : ℝ) *
          ((profileBasis a p * gaussianProfileMatrix a g ^ (2 * k - 1)).trace).re) / (L / 2)) := by
    have h1 := hasDerivAt_re_trace_pow_update a (2 * k) (by omega) g p
    have h2 : HasDerivAt (fun s ↦
        ((((gaussianProfileMatrix a (Function.update g p s) ^ (2 * k)).trace).re - L / 2) /
          (L / 2)))
        ((((2 * k : ℕ) : ℝ) *
          ((profileBasis a p * gaussianProfileMatrix a g ^ (2 * k - 1)).trace).re) / (L / 2))
        (g p) := (h1.sub_const (L / 2)).div_const (L / 2)
    have h3 : HasDerivAt (fun s ↦ specCutoff a k L (Function.update g p s))
        (deriv bump01 u * ((((2 * k : ℕ) : ℝ) *
          ((profileBasis a p * gaussianProfileMatrix a g ^ (2 * k - 1)).trace).re) / (L / 2)))
        (g p) := by
      have hb : HasDerivAt bump01 (deriv bump01 u) u :=
        (hasDerivAt_bump01 u).deriv ▸ hasDerivAt_bump01 u
      have hu_eq : u =
          (((gaussianProfileMatrix a (Function.update g p (g p)) ^ (2 * k)).trace).re - L / 2) /
            (L / 2) := by simp [Function.update_eq_self, u, T]
      have hc := hb.comp_of_eq (g p) h2 hu_eq
      simpa only [Function.comp_def, specCutoff] using hc
    exact h3.deriv
  simp_rw [hderiv]
  by_cases hu : 0 < u ∧ u < 1
  · have hT_gt : L / 2 < T := by
      have : 0 < (T - L / 2) / (L / 2) := hu.1
      rw [lt_div_iff₀ (by positivity)] at this; linarith
    have hT_lt : T < L := by
      have : (T - L / 2) / (L / 2) < 1 := hu.2
      rw [div_lt_iff₀ (by positivity)] at this; linarith
    have hA_gt : R₀ < ‖gaussianProfileMatrix a g‖ := by
      by_contra hle
      have hA_le : ‖gaussianProfileMatrix a g‖ ≤ R₀ := not_lt.mp hle
      have hT_le : T ≤ (N : ℝ) * R₀ ^ (2 * k) :=
        (re_trace_pow_two_mul_le_card_mul_opNorm (isHermitian_gaussianProfileMatrix a g) hk).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hA_le _) (Nat.cast_nonneg N))
      linarith
    have hA_lt : ‖gaussianProfileMatrix a g‖ ≤ R₂ := by
      have hp : ‖gaussianProfileMatrix a g‖ ^ (2 * k) ≤ R₂ ^ (2 * k) :=
        (opNorm_pow_two_mul_le_re_trace (isHermitian_gaussianProfileMatrix a g) hk).trans hT_lt.le
      exact le_of_pow_le_pow_left₀ (by omega) hR₂.le hp
    simp only [hA_gt, ↓reduceIte, mul_one]
    have hfac : ∀ p : Fin N × Fin N,
        (deriv bump01 u * ((((2 * k : ℕ) : ℝ) *
          ((profileBasis a p * gaussianProfileMatrix a g ^ (2 * k - 1)).trace).re) / (L / 2))) ^ 2 ≤
        (36 * (k : ℝ) ^ 2 / L ^ 2) *
          ‖(profileBasis a p * gaussianProfileMatrix a g ^ (2 * k - 1)).trace‖ ^ 2 := by
      intro p
      have hdb : (deriv bump01 u) ^ 2 ≤ 9 / 4 := by
        have := abs_deriv_bump01_le u
        rw [← sq_abs]; nlinarith [abs_nonneg (deriv bump01 u)]
      have hre : (((profileBasis a p * gaussianProfileMatrix a g ^ (2 * k - 1)).trace).re) ^ 2 ≤
          ‖(profileBasis a p * gaussianProfileMatrix a g ^ (2 * k - 1)).trace‖ ^ 2 := by
        have := Complex.abs_re_le_norm
          (profileBasis a p * gaussianProfileMatrix a g ^ (2 * k - 1)).trace
        rw [← sq_abs]; gcongr
      have hcast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
      have heq : (deriv bump01 u * ((((2 * k : ℕ) : ℝ) *
          ((profileBasis a p * gaussianProfileMatrix a g ^ (2 * k - 1)).trace).re) / (L / 2))) ^ 2 =
          (deriv bump01 u) ^ 2 * (16 * (k : ℝ) ^ 2 / L ^ 2) *
            (((profileBasis a p * gaussianProfileMatrix a g ^ (2 * k - 1)).trace).re) ^ 2 := by
        rw [hcast]; field_simp [hL.ne']; ring
      rw [heq]
      calc (deriv bump01 u) ^ 2 * (16 * (k : ℝ) ^ 2 / L ^ 2) *
              (((profileBasis a p * gaussianProfileMatrix a g ^ (2 * k - 1)).trace).re) ^ 2
          ≤ (9 / 4) * (16 * (k : ℝ) ^ 2 / L ^ 2) *
              ‖(profileBasis a p * gaussianProfileMatrix a g ^ (2 * k - 1)).trace‖ ^ 2 := by
            gcongr
        _ = (36 * (k : ℝ) ^ 2 / L ^ 2) *
              ‖(profileBasis a p * gaussianProfileMatrix a g ^ (2 * k - 1)).trace‖ ^ 2 := by ring
    calc ∑ p : Fin N × Fin N,
            (deriv bump01 u * ((((2 * k : ℕ) : ℝ) *
              ((profileBasis a p * gaussianProfileMatrix a g ^ (2 * k - 1)).trace).re) /
              (L / 2))) ^ 2
        ≤ ∑ p : Fin N × Fin N, (36 * (k : ℝ) ^ 2 / L ^ 2) *
            ‖(profileBasis a p * gaussianProfileMatrix a g ^ (2 * k - 1)).trace‖ ^ 2 :=
          Finset.sum_le_sum fun p _ ↦ hfac p
      _ = (36 * (k : ℝ) ^ 2 / L ^ 2) *
            ∑ p : Fin N × Fin N,
              ‖(profileBasis a p * gaussianProfileMatrix a g ^ (2 * k - 1)).trace‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (36 * (k : ℝ) ^ 2 / L ^ 2) * ((2 * c₂ / (N : ℝ)) *
            ∑ i : Fin N, ∑ j : Fin N, ‖(gaussianProfileMatrix a g ^ (2 * k - 1)) i j‖ ^ 2) := by
          gcongr; exact sum_normSq_trace_mul_profileBasis_le hsym hnn hmax _
      _ ≤ (36 * (k : ℝ) ^ 2 / L ^ 2) * ((2 * c₂ / (N : ℝ)) *
            ((N : ℝ) * ‖gaussianProfileMatrix a g ^ (2 * k - 1)‖ ^ 2)) := by
          gcongr; exact sum_normSq_le_card_mul_opNorm_sq _
      _ ≤ (36 * (k : ℝ) ^ 2 / L ^ 2) * (2 * c₂ * (R₂ ^ (2 * k - 1)) ^ 2) := by
          have hpow_le : ‖gaussianProfileMatrix a g ^ (2 * k - 1)‖ ^ 2 ≤
              (R₂ ^ (2 * k - 1)) ^ 2 := by
            have h1 : ‖gaussianProfileMatrix a g ^ (2 * k - 1)‖ ≤ R₂ ^ (2 * k - 1) :=
              (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hA_lt _)
            gcongr
          have hNmul :
              (2 * c₂ / (N : ℝ)) * ((N : ℝ) * ‖gaussianProfileMatrix a g ^ (2 * k - 1)‖ ^ 2) ≤
                2 * c₂ * (R₂ ^ (2 * k - 1)) ^ 2 := by
            by_cases hN0 : N = 0
            · subst hN0
              simp only [CharP.cast_eq_zero, div_zero, zero_mul, mul_zero]; positivity
            · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
              rw [show (2 * c₂ / (N : ℝ)) * ((N : ℝ) *
                ‖gaussianProfileMatrix a g ^ (2 * k - 1)‖ ^ 2) =
                2 * c₂ * ‖gaussianProfileMatrix a g ^ (2 * k - 1)‖ ^ 2 by field_simp [hNne]]
              gcongr
          gcongr
      _ = 72 * (k : ℝ) ^ 2 * c₂ / R₂ ^ 2 := by
          have hL2 : L ^ 2 = (R₂ ^ (2 * k - 1)) ^ 2 * R₂ ^ 2 := by
            dsimp only [L]; rw [← pow_mul, ← pow_mul, ← pow_add]
            congr 1; omega
          have hRne : R₂ ^ (2 * k - 1) ≠ 0 := pow_ne_zero _ hR₂.ne'
          rw [hL2]; field_simp [hR₂.ne', hRne]; ring
  · have hd0 : deriv bump01 u = 0 := by
      rw [(hasDerivAt_bump01 u).deriv, ite_eq_right_iff.mpr fun h ↦ (hu h).elim]
    simp only [hd0, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
    split_ifs <;> positivity

/-- **Master cutoff-Poincaré variance bound** for any `C¹` functional on `{‖A(g)‖ < R₃}`
multiplied by `specCutoff a k (R₂ ^ (2 * k))` with `R₂ < R₃`. -/
theorem variance_specCutoff_mul_le {N : ℕ} {a : Fin N → Fin N → ℝ} {c₂ : ℝ}
    (hsym : ∀ u v, a u v = a v u) (hnn : ∀ u v, 0 ≤ a u v)
    (hmax : ∀ i j, a i j ≤ c₂ / (N : ℝ)) (hc₂ : 0 ≤ c₂)
    {k : ℕ} (hk : 0 < k) {R₀ R₂ R₃ M_F G_F : ℝ}
    (hR₂ : 0 < R₂) (hR₂₃ : R₂ < R₃) (hMF : 0 ≤ M_F) (hGF : 0 ≤ G_F)
    (hNR₀ : (N : ℝ) * R₀ ^ (2 * k) ≤ R₂ ^ (2 * k) / 2)
    {F : (Fin N × Fin N → ℝ) → ℂ}
    (hF_cd : ∀ g, ‖gaussianProfileMatrix a g‖ < R₃ → ContDiffAt ℝ 1 F g)
    (hF_bd : ∀ g, ‖gaussianProfileMatrix a g‖ < R₃ → ‖F g‖ ≤ M_F)
    (hF_grad : ∀ g, ‖gaussianProfileMatrix a g‖ < R₃ →
      ∑ p : Fin N × Fin N, ‖deriv (fun s ↦ F (Function.update g p s)) (g p)‖ ^ 2 ≤ G_F) :
    let χ := specCutoff a k (R₂ ^ (2 * k))
    ContDiff ℝ 1 (fun g ↦ (χ g : ℂ) * F g) ∧
    (∀ g, ‖(χ g : ℂ) * F g‖ ≤ M_F) ∧
    (∫ g, ‖(χ g : ℂ) * F g - ∫ h, (χ h : ℂ) * F h ∂gaussianMatrixMeasure N‖ ^ 2
        ∂gaussianMatrixMeasure N ≤
      2 * G_F + (144 * (k : ℝ) ^ 2 * c₂ * M_F ^ 2 / R₂ ^ 2) *
        (gaussianMatrixMeasure N {g | R₀ < ‖gaussianProfileMatrix a g‖}).toReal) := by
  intro χ
  set L : ℝ := R₂ ^ (2 * k)
  have hL : 0 < L := pow_pos hR₂ (2 * k)
  have hA_cont : Continuous (gaussianProfileMatrix a) :=
    (contDiff_gaussianProfileMatrix a).continuous
  have hT_cont : Continuous (fun g ↦ ((gaussianProfileMatrix a g ^ (2 * k)).trace).re) :=
    (contDiff_re_trace_pow a (2 * k)).continuous
  have hcd : ContDiff ℝ 1 (fun g ↦ (χ g : ℂ) * F g) := by
    rw [contDiff_iff_contDiffAt]
    intro g
    by_cases hgt : L < ((gaussianProfileMatrix a g ^ (2 * k)).trace).re
    · have hopen : IsOpen {h | L < ((gaussianProfileMatrix a h ^ (2 * k)).trace).re} :=
        isOpen_lt continuous_const hT_cont
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hgt) fun h hh ↦ by
          have hz : χ h = 0 := specCutoff_eq_zero_of_le a k hL hh.le
          simp [hz])
    · have hle : ((gaussianProfileMatrix a g ^ (2 * k)).trace).re ≤ L := not_lt.mp hgt
      have hAlt : ‖gaussianProfileMatrix a g‖ < R₃ :=
        (le_of_pow_le_pow_left₀ (by omega) hR₂.le
          ((opNorm_pow_two_mul_le_re_trace (isHermitian_gaussianProfileMatrix a g) hk).trans
            hle)).trans_lt hR₂₃
      exact (Complex.ofRealCLM.contDiff.comp (contDiff_specCutoff a k L)).contDiffAt.mul
        (hF_cd g hAlt)
  have hbd : ∀ g, ‖(χ g : ℂ) * F g‖ ≤ M_F := by
    intro g
    by_cases hgt : L ≤ ((gaussianProfileMatrix a g ^ (2 * k)).trace).re
    · have hz : χ g = 0 := specCutoff_eq_zero_of_le a k hL hgt
      simp [hz, hMF]
    · have hAlt : ‖gaussianProfileMatrix a g‖ < R₃ :=
        (le_of_pow_le_pow_left₀ (by omega) hR₂.le
          ((opNorm_pow_two_mul_le_re_trace (isHermitian_gaussianProfileMatrix a g) hk).trans
            (le_of_not_ge hgt))).trans_lt hR₂₃
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (specCutoff_nonneg _ _ _ _)]
      calc χ g * ‖F g‖ ≤ 1 * M_F :=
            mul_le_mul (specCutoff_le_one _ _ _ _) (hF_bd g hAlt) (norm_nonneg _) zero_le_one
        _ = M_F := one_mul M_F
  have hgrad_pt (g : Fin N × Fin N → ℝ) :
      ∑ p : Fin N × Fin N,
          ‖deriv (fun s ↦ (χ (Function.update g p s) : ℂ) * F (Function.update g p s)) (g p)‖ ^ 2 ≤
        2 * G_F + (144 * (k : ℝ) ^ 2 * c₂ * M_F ^ 2 / R₂ ^ 2) *
          (if R₀ < ‖gaussianProfileMatrix a g‖ then (1 : ℝ) else 0) := by
    by_cases hgt : L < ((gaussianProfileMatrix a g ^ (2 * k)).trace).re
    · have hopen : IsOpen {h | L < ((gaussianProfileMatrix a h ^ (2 * k)).trace).re} :=
        isOpen_lt continuous_const hT_cont
      have hd0 (p : Fin N × Fin N) :
          deriv (fun s ↦ (χ (Function.update g p s) : ℂ) * F (Function.update g p s))
            (g p) = 0 := by
        have hcont_upd : Continuous (fun s ↦ Function.update g p s) :=
          continuous_pi fun q ↦ by
            by_cases hq : q = p
            · subst hq; simpa using continuous_id'
            · simpa [hq] using continuous_const
        have hev :
            (fun s ↦ (χ (Function.update g p s) : ℂ) * F (Function.update g p s)) =ᶠ[𝓝 (g p)]
              fun _ ↦ (0 : ℂ) := by
          have hmem : (fun s ↦ Function.update g p s) ⁻¹'
              {h | L < ((gaussianProfileMatrix a h ^ (2 * k)).trace).re} ∈ 𝓝 (g p) :=
            (hopen.preimage hcont_upd).mem_nhds (by simpa [Function.update_eq_self] using hgt)
          filter_upwards [hmem] with s hs
          have hz : χ (Function.update g p s) = 0 := specCutoff_eq_zero_of_le a k hL hs.le
          simp [hz]
        exact (hev.deriv_eq).trans (deriv_const (g p) (0 : ℂ))
      simp_rw [hd0, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero]
      split_ifs <;> positivity
    · have hle : ((gaussianProfileMatrix a g ^ (2 * k)).trace).re ≤ L := not_lt.mp hgt
      have hAlt : ‖gaussianProfileMatrix a g‖ < R₃ :=
        (le_of_pow_le_pow_left₀ (by omega) hR₂.le
          ((opNorm_pow_two_mul_le_re_trace (isHermitian_gaussianProfileMatrix a g) hk).trans
            hle)).trans_lt hR₂₃
      have hdp (p : Fin N × Fin N) :
          ‖deriv (fun s ↦ (χ (Function.update g p s) : ℂ) * F (Function.update g p s)) (g p)‖ ^ 2 ≤
            2 * ‖deriv (fun s ↦ F (Function.update g p s)) (g p)‖ ^ 2 +
              2 * M_F ^ 2 * (deriv (fun s ↦ χ (Function.update g p s)) (g p)) ^ 2 := by
        have hupd : HasDerivAt (fun s ↦ Function.update g p s) (Pi.single p 1) (g p) :=
          hasDerivAt_update_self g p
        have hχd : DifferentiableAt ℝ (fun s ↦ χ (Function.update g p s)) (g p) :=
          ((contDiff_specCutoff a k L).differentiable one_ne_zero _).comp
            (g p) hupd.differentiableAt
        have hFd : DifferentiableAt ℝ (fun s ↦ F (Function.update g p s)) (g p) :=
          (((hF_cd g hAlt).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq (g p)
            hupd (Function.update_eq_self p g).symm).differentiableAt
        have hmul :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (g p) hχd.hasDerivAt).fun_mul
            hFd.hasDerivAt
        have heq : deriv (fun s ↦ (χ (Function.update g p s) : ℂ) * F (Function.update g p s))
            (g p) = Complex.ofReal (deriv (fun s ↦ χ (Function.update g p s)) (g p)) * F g +
              Complex.ofReal (χ g) * deriv (fun s ↦ F (Function.update g p s)) (g p) := by
          have hd := hmul.deriv
          simp only [Function.comp_def, Complex.ofRealCLM_apply, Function.update_eq_self] at hd
          exact hd
        rw [heq]
        have htri : ‖Complex.ofReal (deriv (fun s ↦ χ (Function.update g p s)) (g p)) * F g +
            Complex.ofReal (χ g) * deriv (fun s ↦ F (Function.update g p s)) (g p)‖ ≤
            M_F * |deriv (fun s ↦ χ (Function.update g p s)) (g p)| +
              ‖deriv (fun s ↦ F (Function.update g p s)) (g p)‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
            exact mul_le_mul_of_nonneg_right (hF_bd g hAlt) (abs_nonneg _)
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (specCutoff_nonneg _ _ _ _)]
            exact mul_le_of_le_one_left (norm_nonneg _) (specCutoff_le_one _ _ _ _)
        have hsq : ‖Complex.ofReal (deriv (fun s ↦ χ (Function.update g p s)) (g p)) * F g +
            Complex.ofReal (χ g) * deriv (fun s ↦ F (Function.update g p s)) (g p)‖ ^ 2 ≤
            (M_F * |deriv (fun s ↦ χ (Function.update g p s)) (g p)| +
              ‖deriv (fun s ↦ F (Function.update g p s)) (g p)‖) ^ 2 := by gcongr
        nlinarith [sq_nonneg (M_F * |deriv (fun s ↦ χ (Function.update g p s)) (g p)| -
          ‖deriv (fun s ↦ F (Function.update g p s)) (g p)‖),
          sq_abs (deriv (fun s ↦ χ (Function.update g p s)) (g p))]
      calc ∑ p : Fin N × Fin N,
              ‖deriv (fun s ↦ (χ (Function.update g p s) : ℂ) *
                F (Function.update g p s)) (g p)‖ ^ 2
          ≤ ∑ p : Fin N × Fin N, (2 * ‖deriv (fun s ↦ F (Function.update g p s)) (g p)‖ ^ 2 +
              2 * M_F ^ 2 * (deriv (fun s ↦ χ (Function.update g p s)) (g p)) ^ 2) :=
            Finset.sum_le_sum fun p _ ↦ hdp p
        _ = 2 * (∑ p : Fin N × Fin N, ‖deriv (fun s ↦ F (Function.update g p s)) (g p)‖ ^ 2) +
              2 * M_F ^ 2 *
                (∑ p : Fin N × Fin N, (deriv (fun s ↦ χ (Function.update g p s)) (g p)) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * G_F + 2 * M_F ^ 2 * ((72 * (k : ℝ) ^ 2 * c₂ / R₂ ^ 2) *
              (if R₀ < ‖gaussianProfileMatrix a g‖ then (1 : ℝ) else 0)) := by
            gcongr
            · exact hF_grad g hAlt
            · exact sum_sq_deriv_specCutoff_le hsym hnn hmax hc₂ hk hR₂ hNR₀ g
        _ = 2 * G_F + (144 * (k : ℝ) ^ 2 * c₂ * M_F ^ 2 / R₂ ^ 2) *
              (if R₀ < ‖gaussianProfileMatrix a g‖ then (1 : ℝ) else 0) := by ring
  refine ⟨hcd, hbd, ?_⟩
  have hdb : ∃ B, ∀ g p,
      ‖deriv (fun s ↦ (χ (Function.update g p s) : ℂ) * F (Function.update g p s)) (g p)‖ ≤ B := by
    refine ⟨Real.sqrt (2 * G_F + 144 * (k : ℝ) ^ 2 * c₂ * M_F ^ 2 / R₂ ^ 2), fun g p ↦ ?_⟩
    have hsq : ‖deriv (fun s ↦ (χ (Function.update g p s) : ℂ) *
        F (Function.update g p s)) (g p)‖ ^ 2 ≤
        2 * G_F + 144 * (k : ℝ) ^ 2 * c₂ * M_F ^ 2 / R₂ ^ 2 := by
      calc ‖deriv (fun s ↦ (χ (Function.update g p s) : ℂ) *
              F (Function.update g p s)) (g p)‖ ^ 2
          ≤ ∑ q : Fin N × Fin N, ‖deriv (fun s ↦ (χ (Function.update g q s) : ℂ) *
              F (Function.update g q s)) (g q)‖ ^ 2 :=
            Finset.single_le_sum
              (f := fun q ↦ ‖deriv (fun s ↦ (χ (Function.update g q s) : ℂ) *
                F (Function.update g q s)) (g q)‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)
        _ ≤ 2 * G_F + (144 * (k : ℝ) ^ 2 * c₂ * M_F ^ 2 / R₂ ^ 2) *
              (if R₀ < ‖gaussianProfileMatrix a g‖ then (1 : ℝ) else 0) := hgrad_pt g
        _ ≤ 2 * G_F + 144 * (k : ℝ) ^ 2 * c₂ * M_F ^ 2 / R₂ ^ 2 := by
            have hnn_c : 0 ≤ 144 * (k : ℝ) ^ 2 * c₂ * M_F ^ 2 / R₂ ^ 2 := by positivity
            split_ifs <;> linarith
    exact Real.le_sqrt_of_sq_le hsq
  have hpoinc := integral_norm_sub_integral_sq_le_sum_deriv_sq_gaussianMatrixMeasure hcd hdb
  have hint_p (p : Fin N × Fin N) : Integrable (fun g ↦
      ‖deriv (fun s ↦ (χ (Function.update g p s) : ℂ) * F (Function.update g p s)) (g p)‖ ^ 2)
      (gaussianMatrixMeasure N) := by
    obtain ⟨B, hB⟩ := hdb
    have hc_p : Continuous (fun g ↦
        deriv (fun s ↦ (χ (Function.update g p s) : ℂ) * F (Function.update g p s)) (g p)) := by
      have hfd : Continuous (fderiv ℝ (fun g ↦ (χ g : ℂ) * F g)) :=
        hcd.continuous_fderiv one_ne_zero
      have heq : (fun g ↦ deriv (fun s ↦ (χ (Function.update g p s) : ℂ) *
          F (Function.update g p s)) (g p)) =
          fun g ↦ fderiv ℝ (fun h ↦ (χ h : ℂ) * F h) g (Pi.single p 1) := by
        ext g
        have hcomp := (hcd.differentiable one_ne_zero g).hasFDerivAt.comp_hasDerivAt_of_eq (g p)
          (hasDerivAt_update_self g p) (Function.update_eq_self p g).symm
        exact hcomp.deriv
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single p 1)).continuous.comp hfd
    exact Integrable.of_bound (hc_p.norm.pow 2).aestronglyMeasurable (B ^ 2)
      (Eventually.of_forall fun g ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hB g p) 2)
  have hmeas_E : MeasurableSet {g | R₀ < ‖gaussianProfileMatrix a g‖} :=
    (isOpen_lt continuous_const hA_cont.norm).measurableSet
  have h1 : (fun g ↦ (144 * (k : ℝ) ^ 2 * c₂ * M_F ^ 2 / R₂ ^ 2) *
        (if R₀ < ‖gaussianProfileMatrix a g‖ then (1 : ℝ) else 0)) =
      fun g ↦ (144 * (k : ℝ) ^ 2 * c₂ * M_F ^ 2 / R₂ ^ 2) *
        Set.indicator {g | R₀ < ‖gaussianProfileMatrix a g‖} (fun _ ↦ (1 : ℝ)) g := by
    ext g; by_cases hg : R₀ < ‖gaussianProfileMatrix a g‖ <;> simp [Set.indicator, hg]
  have hint_ind : Integrable (fun g ↦ (144 * (k : ℝ) ^ 2 * c₂ * M_F ^ 2 / R₂ ^ 2) *
      (if R₀ < ‖gaussianProfileMatrix a g‖ then (1 : ℝ) else 0)) (gaussianMatrixMeasure N) := by
    rw [h1]; exact ((integrable_const (1 : ℝ)).indicator hmeas_E).const_mul _
  calc ∫ g, ‖(χ g : ℂ) * F g - ∫ h, (χ h : ℂ) * F h ∂gaussianMatrixMeasure N‖ ^ 2
          ∂gaussianMatrixMeasure N
      ≤ ∑ p : Fin N × Fin N, ∫ g,
          ‖deriv (fun s ↦ (χ (Function.update g p s) : ℂ) * F (Function.update g p s)) (g p)‖ ^ 2
          ∂gaussianMatrixMeasure N := hpoinc
    _ = ∫ g, ∑ p : Fin N × Fin N,
          ‖deriv (fun s ↦ (χ (Function.update g p s) : ℂ) * F (Function.update g p s)) (g p)‖ ^ 2
          ∂gaussianMatrixMeasure N := (integral_finsetSum Finset.univ fun p _ ↦ hint_p p).symm
    _ ≤ ∫ g, (2 * G_F + (144 * (k : ℝ) ^ 2 * c₂ * M_F ^ 2 / R₂ ^ 2) *
          (if R₀ < ‖gaussianProfileMatrix a g‖ then (1 : ℝ) else 0)) ∂gaussianMatrixMeasure N :=
        integral_mono (integrable_finsetSum Finset.univ fun p _ ↦ hint_p p)
          ((integrable_const _).add hint_ind) hgrad_pt
    _ = 2 * G_F + (144 * (k : ℝ) ^ 2 * c₂ * M_F ^ 2 / R₂ ^ 2) *
          (gaussianMatrixMeasure N {g | R₀ < ‖gaussianProfileMatrix a g‖}).toReal := by
        rw [integral_add (integrable_const _) hint_ind, integral_const, probReal_univ, one_smul,
          h1, integral_const_mul, integral_indicator hmeas_E, setIntegral_const, smul_eq_mul,
          mul_one, Measure.real_def]

end ExteriorResolventCutoff

end ProbabilityTheory
