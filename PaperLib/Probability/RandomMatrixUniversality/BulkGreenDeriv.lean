module

public import PaperLib.Probability.RandomMatrixUniversality.DivisibleWigner

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Hermitian Real-Coordinate Calculus, Independence, and Gaussian Integration by Parts

Provides the exact derivative, independence, and Gaussian integration-by-parts infrastructure for
short-time bulk Green function comparison along `interpWigner H P u`:

* **Real-coordinate basis** `hermBasis`, `hermCoord`, `hermMat`, `gueScale`, `interpRest`,
  `PaperLib.Probability.RandomMatrixUniversality.restCoords`: puts the `N²` real coordinates of a
  complex Hermitian matrix in bijection with `Fin N × Fin N`, matching the i.i.d. coordinates of
  `gaussianMatrixMeasure N` one-to-one.
* **Product-resolvent derivative** `prodImStieltjes`, `hasDerivAt_prodImStieltjes_interpWigner`,
  `hasDerivAt_integral_prodImStieltjes_interpWigner`: exact `u`-differentiation under the integral.
* **Three-way coordinate independence** `indepFun_hermCoord_rest`, `indepFun_coord_fst_rest_snd`,
  `indepFun_gauss_snd_rest_fst`.
* **Exact Gaussian IBP** `integral_gaussian_coord_term_eq`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix NNReal Matrix.Norms.L2Operator

/-- Local real normed-algebra instance on complex matrices via the L2 operator norm. -/
local instance instNormedAlgebraRealMatrixComplexGreenDeriv (n : Type*)
    [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

namespace ProbabilityTheory

/-! ### Section 1: Real-coordinate basis on Hermitian matrices -/

section RealCoordinates

variable {N : ℕ}

/-- Real-coordinate Hermitian basis indexed by `Fin N × Fin N`: `symmElementary i j` for `i ≤ j`
and `skewHermitianElementary j i` for `j < i`. -/
def hermBasis (p : Fin N × Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  if p.1 ≤ p.2 then Matrix.symmElementary p.1 p.2 else Matrix.skewHermitianElementary p.2 p.1

/-- Definitional expansion of `ProbabilityTheory.hermBasis`. -/
theorem hermBasis_def (p : Fin N × Fin N) :
    hermBasis p =
      if p.1 ≤ p.2 then Matrix.symmElementary p.1 p.2
      else Matrix.skewHermitianElementary p.2 p.1 := (rfl)

/-- Every `hermBasis p` is Hermitian. -/
theorem isHermitian_hermBasis (p : Fin N × Fin N) : (hermBasis p).IsHermitian := by
  rw [hermBasis_def]
  split_ifs
  · exact Matrix.isHermitian_symmElementary p.1 p.2
  · exact Matrix.isHermitian_skewHermitianElementary p.2 p.1

/-- Operator-norm bound `‖hermBasis p‖ ≤ 1`. -/
theorem l2_opNorm_hermBasis_le_one (p : Fin N × Fin N) : ‖hermBasis p‖ ≤ 1 := by
  rw [hermBasis_def]
  split_ifs
  · exact Matrix.l2_opNorm_symmElementary_le_one p.1 p.2
  · exact Matrix.l2_opNorm_skewHermitianElementary_le_one p.2 p.1

/-- Entrywise `ℓ¹` norm bound `∑ a, ∑ b, ‖hermBasis p a b‖ ≤ 2`. -/
theorem sum_sum_norm_hermBasis_le_two (p : Fin N × Fin N) :
    ∑ a : Fin N, ∑ b : Fin N, ‖hermBasis p a b‖ ≤ 2 := by
  rw [hermBasis_def]
  split_ifs
  · exact Matrix.sum_sum_norm_symmElementary_le_two p.1 p.2
  · exact Matrix.sum_sum_norm_skewHermitianElementary_le_two p.2 p.1

/-- Real coordinate of a matrix indexed by `Fin N × Fin N`: `(A i j).re` for `i ≤ j` and
`(A j i).im` for `j < i`. -/
def hermCoord (A : Matrix (Fin N) (Fin N) ℂ) (p : Fin N × Fin N) : ℝ :=
  if p.1 ≤ p.2 then (A p.1 p.2).re else (A p.2 p.1).im

/-- Definitional expansion of `ProbabilityTheory.hermCoord`. -/
theorem hermCoord_def (A : Matrix (Fin N) (Fin N) ℂ) (p : Fin N × Fin N) :
    hermCoord A p = if p.1 ≤ p.2 then (A p.1 p.2).re else (A p.2 p.1).im := (rfl)

/-- Zero matrix has zero real coordinates. -/
@[simp]
theorem hermCoord_zero (p : Fin N × Fin N) : hermCoord (0 : Matrix (Fin N) (Fin N) ℂ) p = 0 := by
  rw [hermCoord_def]; split_ifs <;> simp

/-- Reconstruct a Hermitian matrix from its `Fin N × Fin N` real coordinate vector. -/
def hermMat (c : Fin N × Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ p : Fin N × Fin N, c p • hermBasis p

/-- Definitional expansion of `ProbabilityTheory.hermMat`. -/
theorem hermMat_def (c : Fin N × Fin N → ℝ) :
    hermMat c = ∑ p : Fin N × Fin N, c p • hermBasis p := (rfl)

/-- Zero coordinate vector reconstructs the zero matrix. -/
@[simp]
theorem hermMat_zero : hermMat (0 : Fin N × Fin N → ℝ) = 0 := by
  simp [hermMat_def]

/-- Every `hermMat c` is Hermitian. -/
theorem isHermitian_hermMat (c : Fin N × Fin N → ℝ) : (hermMat c).IsHermitian := by
  rw [hermMat_def, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun p _ ↦
    ((isHermitian_hermBasis p).smul (by simp [IsSelfAdjoint])).eq

/-- Continuity of `c ↦ hermMat c`. -/
theorem continuous_hermMat : Continuous (hermMat (N := N)) := by
  have hdef : hermMat (N := N) = fun c ↦ ∑ p : Fin N × Fin N, c p • hermBasis p :=
    funext hermMat_def
  rw [hdef]
  exact continuous_finsetSum _ fun p _ ↦ (continuous_apply p).smul continuous_const

/-- Exact reconstruction `hermMat (hermCoord A) = A` for any Hermitian matrix `A`. -/
theorem hermMat_hermCoord {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    hermMat (hermCoord A) = A := by
  ext a b
  rw [hermMat_def, Matrix.sum_apply]
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hpair : ∑ p : Fin N × Fin N, (hermCoord A p • hermBasis p) a b =
        (hermCoord A (a, b) • hermBasis (a, b)) a b +
          (hermCoord A (b, a) • hermBasis (b, a)) a b := by
      rw [← Finset.sum_subset (s₁ := {(a, b), (b, a)}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair (by intro h; exact hab.ne (Prod.mk.inj h).1)]
      · intro p _ hp
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        rw [Matrix.smul_apply, hermBasis_def]
        split_ifs with hle
        · by_cases heq : p.1 = p.2
          · rw [heq, Matrix.symmElementary_self, Matrix.single_apply]
            have hne : ¬ (p.2 = a ∧ p.2 = b) := fun ⟨h1, h2⟩ ↦ hab.ne (h1.symm.trans h2)
            simp [hne]
          · simp only [Matrix.symmElementary_of_ne heq, Matrix.add_apply, Matrix.single_apply]
            have h1 : ¬ (p.1 = a ∧ p.2 = b) := fun ⟨h1, h2⟩ ↦ hp.1 (Prod.ext h1 h2)
            have h2 : ¬ (p.2 = a ∧ p.1 = b) := fun ⟨h1, h2⟩ ↦ hp.2 (Prod.ext h2 h1)
            simp [h1, h2]
        · have hne : p.2 ≠ p.1 := fun h ↦ hle h.symm.le
          simp only [Matrix.skewHermitianElementary_of_ne hne, Matrix.smul_apply, Matrix.sub_apply,
            Matrix.single_apply]
          have h1 : ¬ (p.2 = a ∧ p.1 = b) := fun ⟨h1, h2⟩ ↦ hp.2 (Prod.ext h2 h1)
          have h2 : ¬ (p.1 = a ∧ p.2 = b) := fun ⟨h1, h2⟩ ↦ hp.1 (Prod.ext h1 h2)
          simp [h1, h2]
    rw [hpair]
    simp only [hermCoord_def, hermBasis_def, hab.le, not_le.mpr hab, ↓reduceIte,
      Matrix.symmElementary_of_ne hab.ne, Matrix.skewHermitianElementary_of_ne hab.ne,
      Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply,
      hab.ne, hab.ne', and_self, add_zero, sub_zero, Complex.real_smul, smul_eq_mul, mul_one]
    exact Complex.re_add_im (A a b)
  · have hdiag : ∑ p : Fin N × Fin N, (hermCoord A p • hermBasis p) a a =
        (hermCoord A (a, a) • hermBasis (a, a)) a a := by
      refine Finset.sum_eq_single (a, a) (fun p _ hp ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)
      rw [Matrix.smul_apply, hermBasis_def]
      split_ifs with hle
      · by_cases heq : p.1 = p.2
        · rw [heq, Matrix.symmElementary_self, Matrix.single_apply]
          have hne : p.2 ≠ a := fun h ↦ hp (Prod.ext (heq.trans h) h)
          simp [hne]
        · have h1 : ¬ (p.1 = a ∧ p.2 = a) := fun ⟨h1, h2⟩ ↦ heq (h1.trans h2.symm)
          have h2 : ¬ (p.2 = a ∧ p.1 = a) := fun ⟨h1, h2⟩ ↦ heq (h2.trans h1.symm)
          simp [Matrix.symmElementary_of_ne heq, h1, h2]
      · have hne : p.2 ≠ p.1 := fun h ↦ hle h.symm.le
        have h1 : ¬ (p.2 = a ∧ p.1 = a) := fun ⟨h1, h2⟩ ↦ hne (h1.trans h2.symm)
        have h2 : ¬ (p.1 = a ∧ p.2 = a) := fun ⟨h1, h2⟩ ↦ hne (h2.trans h1.symm)
        simp [Matrix.skewHermitianElementary_of_ne hne, h1, h2]
    rw [hdiag]
    simp only [hermCoord_def, hermBasis_def, le_rfl, ↓reduceIte, Matrix.symmElementary_self,
      Matrix.smul_apply, Matrix.single_apply, and_self, Complex.real_smul, mul_one]
    have him0 : (A a a).im = 0 := by
      have hconj := congr_arg Complex.im
        (by simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA a) a)
      simp only [Complex.conj_im] at hconj
      linarith
    exact Complex.ext (by simp) (by simp [him0])
  · have hpair : ∑ p : Fin N × Fin N, (hermCoord A p • hermBasis p) a b =
        (hermCoord A (b, a) • hermBasis (b, a)) a b +
          (hermCoord A (a, b) • hermBasis (a, b)) a b := by
      rw [← Finset.sum_subset (s₁ := {(b, a), (a, b)}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair (by intro h; exact hba.ne (Prod.mk.inj h).1)]
      · intro p _ hp
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        rw [Matrix.smul_apply, hermBasis_def]
        split_ifs with hle
        · by_cases heq : p.1 = p.2
          · rw [heq, Matrix.symmElementary_self, Matrix.single_apply]
            have hne : ¬ (p.2 = a ∧ p.2 = b) := fun ⟨h1, h2⟩ ↦ hba.ne' (h1.symm.trans h2)
            simp [hne]
          · simp only [Matrix.symmElementary_of_ne heq, Matrix.add_apply, Matrix.single_apply]
            have h1 : ¬ (p.1 = a ∧ p.2 = b) := fun ⟨h1, h2⟩ ↦ hp.2 (Prod.ext h1 h2)
            have h2 : ¬ (p.2 = a ∧ p.1 = b) := fun ⟨h1, h2⟩ ↦ hp.1 (Prod.ext h2 h1)
            simp [h1, h2]
        · have hne : p.2 ≠ p.1 := fun h ↦ hle h.symm.le
          simp only [Matrix.skewHermitianElementary_of_ne hne, Matrix.smul_apply, Matrix.sub_apply,
            Matrix.single_apply]
          have h1 : ¬ (p.2 = a ∧ p.1 = b) := fun ⟨h1, h2⟩ ↦ hp.1 (Prod.ext h2 h1)
          have h2 : ¬ (p.1 = a ∧ p.2 = b) := fun ⟨h1, h2⟩ ↦ hp.2 (Prod.ext h1 h2)
          simp [h1, h2]
    rw [hpair]
    simp only [hermCoord_def, hermBasis_def, hba.le, not_le.mpr hba, ↓reduceIte,
      Matrix.symmElementary_of_ne hba.ne, Matrix.skewHermitianElementary_of_ne hba.ne,
      Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply,
      hba.ne, hba.ne', and_self, zero_add, zero_sub, Complex.real_smul, smul_eq_mul, mul_neg,
      mul_one]
    have hconj : (starRingEnd ℂ) (A b a) = A a b := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA a) b
    rw [← hconj]
    apply Complex.ext <;> simp

/-- Scaling factor `σ_p` linking `hermCoord (gaussianEnsemble 2 N g) p` to `g p`:
`N⁻¹/²` on the diagonal and `(2 N)⁻¹/²` off the diagonal. -/
def gueScale (N : ℕ) (p : Fin N × Fin N) : ℝ :=
  if p.1 = p.2 then (Real.sqrt N)⁻¹ else (Real.sqrt (2 * (N : ℝ)))⁻¹

/-- Definitional expansion of `ProbabilityTheory.gueScale`. -/
theorem gueScale_def (N : ℕ) (p : Fin N × Fin N) :
    gueScale N p =
      if p.1 = p.2 then (Real.sqrt N)⁻¹ else (Real.sqrt (2 * (N : ℝ)))⁻¹ := (rfl)

/-- Square of `gueScale N p`: `1 / N` on the diagonal and `1 / (2 N)` off the diagonal. -/
theorem gueScale_sq (N : ℕ) (p : Fin N × Fin N) :
    gueScale N p ^ 2 = if p.1 = p.2 then 1 / (N : ℝ) else 1 / (2 * (N : ℝ)) := by
  rw [gueScale_def]
  split_ifs
  · rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg N), one_div]
  · rw [inv_pow, Real.sq_sqrt (by positivity), one_div]

/-- Exact one-to-one identification `hermCoord (gaussianEnsemble 2 N g) p = gueScale N p * g p`. -/
theorem hermCoord_gaussianEnsemble_two (N : ℕ) (g : Fin N × Fin N → ℝ) (p : Fin N × Fin N) :
    hermCoord (gaussianEnsemble 2 N g) p = gueScale N p * g p := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos p.1)
  have hsq_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  rw [hermCoord_def, gueScale_def]
  rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
  · rw [ite_eq_left hlt.le, ite_eq_right hlt.ne,
      gaussianEnsemble_apply_of_lt_of_ne_one g (by decide) hlt,
      Real.sqrt_mul zero_le_two, mul_inv]
    simp only [Complex.mul_re, Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.div_ofReal_im, Complex.add_im,
      Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.normSq_ofReal]
    field_simp [hsq_ne]
    ring
  · rw [ite_eq_left heq.le, ite_eq_left heq]
    have hp : (p.1, p.1) = p := Prod.ext rfl heq
    rw [heq.symm, gaussianEnsemble_apply_self_of_ne_one g (by decide) p.1, hp,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rw [ite_eq_right (not_le.mpr hgt), ite_eq_right hgt.ne',
      gaussianEnsemble_apply_of_lt_of_ne_one g (by decide) hgt,
      Real.sqrt_mul zero_le_two, mul_inv]
    simp only [Complex.mul_im, Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.div_ofReal_im, Complex.add_im,
      Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.normSq_ofReal]
    field_simp [hsq_ne]
    ring

/-- Real-coordinate formula for `interpWigner H P u`. -/
theorem hermCoord_interpWigner {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ ω, (H ω).IsHermitian)
    (P : Measure Ω) (u : ℝ) (ωg : Ω × (Fin N × Fin N → ℝ)) (p : Fin N × Fin N) :
    hermCoord (interpWigner H P u ωg) p =
      interpCoeff H P u p.1 p.2 * hermCoord (H ωg.1) p + u * gueScale N p * ωg.2 p := by
  have hG := hermCoord_gaussianEnsemble_two N ωg.2 p
  rw [hermCoord_def] at hG
  rw [hermCoord_def, hermCoord_def]
  split_ifs with hle
  · rw [ite_eq_left hle] at hG
    rw [interpWigner_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hG]
    ring
  · rw [ite_eq_right hle] at hG
    rw [interpWigner_apply, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      interpCoeff_symm hH P u p.2 p.1, hG]
    ring

/-- Measurability of `hermCoord (H ·) p`. -/
theorem measurable_hermCoord {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH_meas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j) (p : Fin N × Fin N) :
    Measurable fun ω ↦ hermCoord (H ω) p := by
  simp only [hermCoord_def]
  split_ifs
  · exact Complex.measurable_re.comp (hH_meas p.1 p.2)
  · exact Complex.measurable_im.comp (hH_meas p.2 p.1)

end RealCoordinates

end ProbabilityTheory

namespace PaperLib.Probability.RandomMatrixUniversality

section RestCoords

variable {N : ℕ}

/-- Coordinates of `interpWigner H P u` with coordinate `p` zeroed out. -/
def restCoords {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (u : ℝ) (p : Fin N × Fin N)
    (ωg : Ω × (Fin N × Fin N → ℝ)) : Fin N × Fin N → ℝ :=
  fun q ↦ if q = p then 0
    else interpCoeff H P u q.1 q.2 * hermCoord (H ωg.1) q + u * gueScale N q * ωg.2 q

/-- Definitional expansion of `PaperLib.Probability.RandomMatrixUniversality.restCoords`. -/
theorem restCoords_def {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (u : ℝ) (p : Fin N × Fin N)
    (ωg : Ω × (Fin N × Fin N → ℝ)) (q : Fin N × Fin N) :
    restCoords H P u p ωg q =
      if q = p then 0
      else interpCoeff H P u q.1 q.2 * hermCoord (H ωg.1) q + u * gueScale N q * ωg.2 q := (rfl)

/-- Measurability of `PaperLib.Probability.RandomMatrixUniversality.restCoords`. -/
theorem measurable_restCoords {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH_meas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (P : Measure Ω) (u : ℝ) (p : Fin N × Fin N) :
    Measurable (restCoords H P u p) := by
  rw [measurable_pi_iff]
  intro q
  simp only [restCoords_def]
  split_ifs
  · exact measurable_const
  · exact (measurable_const.mul ((measurable_hermCoord hH_meas q).comp measurable_fst)).add
      (measurable_const.mul ((measurable_pi_apply q).comp measurable_snd))

end RestCoords

end PaperLib.Probability.RandomMatrixUniversality

open PaperLib.Probability.RandomMatrixUniversality

namespace ProbabilityTheory

section RealCoordinates

variable {N : ℕ}

/-- The `p`-th coordinate of `restCoords H P u p` is always zero. -/
@[simp]
theorem restCoords_apply_self {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (u : ℝ) (p : Fin N × Fin N)
    (ωg : Ω × (Fin N × Fin N → ℝ)) :
    restCoords H P u p ωg p = 0 := by
  simp [restCoords_def]

/-- `interpWigner H P u` decomposes as `hermMat (restCoords H P u p ωg) + s_p • hermBasis p`. -/
theorem interpWigner_eq_hermMat_restCoords_add {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ ω, (H ω).IsHermitian)
    (P : Measure Ω) (u : ℝ) (p : Fin N × Fin N) (ωg : Ω × (Fin N × Fin N → ℝ)) :
    interpWigner H P u ωg =
      hermMat (restCoords H P u p ωg) +
        (interpCoeff H P u p.1 p.2 * hermCoord (H ωg.1) p + u * gueScale N p * ωg.2 p) •
          hermBasis p := by
  have hfull := (hermMat_hermCoord (isHermitian_interpWigner hH P u ωg)).symm
  rw [hfull, hermMat_def, hermMat_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  rw [restCoords_def, ite_eq_left rfl, zero_smul, zero_add, add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun q hq ↦ by
      rw [hermCoord_interpWigner hH P u ωg q, restCoords_def,
        ite_eq_right (Finset.ne_of_mem_erase hq)]
  · rw [hermCoord_interpWigner hH P u ωg p]

end RealCoordinates

/-! ### Section 2: Product-resolvent functional and exact `u`-derivative -/

section ProductResolventDeriv

variable {N k : ℕ}

/-- Product of imaginary parts of the normalized resolvent trace at `z : Fin k → ℂ`:
`∏ r : Fin k, Im (N⁻¹ * tr (A - z r • 1)⁻¹)`. -/
def prodImStieltjes (z : Fin k → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∏ r : Fin k, ((N : ℂ)⁻¹ * (A - z r • 1)⁻¹.trace).im

/-- Definitional expansion of `ProbabilityTheory.prodImStieltjes`. -/
theorem prodImStieltjes_def (z : Fin k → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    prodImStieltjes z A = ∏ r : Fin k, ((N : ℂ)⁻¹ * (A - z r • 1)⁻¹.trace).im := (rfl)

/-- For Hermitian `A` and `z r` in the upper half-plane, `prodImStieltjes z A` equals the product
of `Im (resolventTransform (A.spectralMeasure hA) (z r))`. -/
theorem prodImStieltjes_eq_resolventTransform [NeZero N] {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z : Fin k → ℂ} (hz : ∀ r, (z r).im ≠ 0) :
    prodImStieltjes z A =
      ∏ r : Fin k, (resolventTransform (A.spectralMeasure hA : Measure ℝ) (z r)).im := by
  rw [prodImStieltjes_def]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Matrix.resolventTransform_spectralMeasure A hA (hA.notMem_spectrum_of_im_ne_zero (hz r)),
    Fintype.card_fin]

/-- Along a 1D perturbation `s ↦ A + s • B`, `prodImStieltjes` matches `perturbedResolventTrace`.
-/
theorem prodImStieltjes_add_smul (A B : Matrix (Fin N) (Fin N) ℂ) (z : Fin k → ℂ) (s : ℝ) :
    prodImStieltjes z (A + s • B) =
      ∏ r : Fin k, (Matrix.perturbedResolventTrace A B (z r) s).im := by
  simp only [prodImStieltjes_def, Matrix.perturbedResolventTrace_def, Matrix.perturbedResolvent_def,
    Fintype.card_fin]

/-- Helper: `iteratedDeriv m` commutes with left translation `t ↦ g (b + t)`. -/
theorem iteratedDeriv_comp_add_left (g : ℝ → ℝ) (b : ℝ) :
    ∀ m : ℕ, ∀ t : ℝ, iteratedDeriv m (fun s ↦ g (b + s)) t = iteratedDeriv m g (b + t) := by
  intro m
  induction m with
  | zero => intro t; simp
  | succ m ih =>
    intro t
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun s ↦ g (b + s)) = fun s ↦ iteratedDeriv m g (b + s) :=
      funext ih
    rw [hfun, deriv_comp_const_add]

/-- Continuity of `x ↦ (f x - z • 1)⁻¹` for any continuous Hermitian-valued map `f`. -/
theorem continuous_inv_sub_smul_one_of_isHermitian {α : Type*} [TopologicalSpace α]
    {f : α → Matrix (Fin N) (Fin N) ℂ} (hf_cont : Continuous f) (hf_herm : ∀ x, (f x).IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) :
    Continuous (fun x : α ↦ (f x - z • 1)⁻¹) := by
  have hsub : Continuous (fun x : α ↦ f x - z • (1 : Matrix (Fin N) (Fin N) ℂ)) :=
    hf_cont.sub continuous_const
  have hdet_ne : ∀ x : α, (f x - z • (1 : Matrix (Fin N) (Fin N) ℂ)).det ≠ 0 := fun x ↦
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      ((hf_herm x).isUnit_sub_smul_one_of_im_ne_zero hz))
  have hinv_eq : (fun x : α ↦ (f x - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) =
      fun x ↦ ((f x - z • 1).det)⁻¹ • (f x - z • 1).adjugate := by
    ext x a b
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact (hsub.matrix_det.inv₀ hdet_ne).smul hsub.matrix_adjugate

/-- Continuity in `(c, t)` of `iteratedDeriv m (fun s ↦ prodImStieltjes z (hermMat c + s • B)) t`
for every `m : ℕ` and Hermitian `B`. -/
theorem continuous_iteratedDeriv_prodImStieltjes {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B.IsHermitian) {z : Fin k → ℂ} (hz : ∀ r, (z r).im ≠ 0) (m : ℕ) :
    Continuous (fun p : (Fin N × Fin N → ℝ) × ℝ ↦
      iteratedDeriv m (fun s ↦ prodImStieltjes z (hermMat p.1 + s • B)) p.2) := by
  have hcont_mat : Continuous (fun p : (Fin N × Fin N → ℝ) × ℝ ↦ hermMat p.1 + p.2 • B) :=
    (continuous_hermMat.comp continuous_fst).add (continuous_snd.smul continuous_const)
  have hcont_res : ∀ r : Fin k,
      Continuous (fun p : (Fin N × Fin N → ℝ) × ℝ ↦ (hermMat p.1 + p.2 • B - z r • 1)⁻¹) :=
    fun r ↦ continuous_inv_sub_smul_one_of_isHermitian hcont_mat
      (fun p ↦ (isHermitian_hermMat p.1).add (hB.smul (by simp [IsSelfAdjoint]))) (hz r)
  have hcont_single : ∀ (r : Fin k) (j : ℕ),
      Continuous (fun p : (Fin N × Fin N → ℝ) × ℝ ↦
        iteratedDeriv j (fun s ↦ (Matrix.perturbedResolventTrace (hermMat p.1) B (z r) s).im)
          p.2) := by
    intro r j
    have hfun : (fun p : (Fin N × Fin N → ℝ) × ℝ ↦
        iteratedDeriv j (fun s ↦ (Matrix.perturbedResolventTrace (hermMat p.1) B (z r) s).im)
          p.2) = fun p ↦
        (((-1 : ℂ) ^ j * (j.factorial : ℂ)) * (((N : ℂ)⁻¹ *
          ((hermMat p.1 + p.2 • B - z r • 1)⁻¹ *
            (B * (hermMat p.1 + p.2 • B - z r • 1)⁻¹) ^ j).trace))).im := by
      ext p
      have hc := Complex.imCLM.iteratedDeriv_comp_left
        ((Matrix.contDiff_perturbedResolventTrace (isHermitian_hermMat p.1) hB (hz r)).contDiffAt
          (x := p.2)) (i := j) (by exact_mod_cast le_top)
      have him : iteratedDeriv j
          (fun s ↦ (Matrix.perturbedResolventTrace (hermMat p.1) B (z r) s).im) p.2 =
          (iteratedDeriv j (Matrix.perturbedResolventTrace (hermMat p.1) B (z r)) p.2).im := by
        simpa [Function.comp_def] using hc
      rw [him, Matrix.iteratedDeriv_perturbedResolventTrace (isHermitian_hermMat p.1) hB (hz r) j
        p.2, Matrix.perturbedResolvent_def, Fintype.card_fin]
    rw [hfun]
    have hR := hcont_res r
    have hpow : Continuous (fun p : (Fin N × Fin N → ℝ) × ℝ ↦
        (B * (hermMat p.1 + p.2 • B - z r • 1)⁻¹) ^ j) :=
      (continuous_const.mul hR).pow j
    have htr : Continuous (fun p : (Fin N × Fin N → ℝ) × ℝ ↦
        ((hermMat p.1 + p.2 • B - z r • 1)⁻¹ *
          (B * (hermMat p.1 + p.2 • B - z r • 1)⁻¹) ^ j).trace) :=
      continuous_finsetSum _ fun i _ ↦
        (continuous_apply i).comp ((continuous_apply i).comp (hR.mul hpow))
    exact Complex.continuous_im.comp (continuous_const.mul (continuous_const.mul htr))
  have hcont_finset : ∀ (s : Finset (Fin k)) (n : ℕ),
      Continuous (fun p : (Fin N × Fin N → ℝ) × ℝ ↦
        iteratedDeriv n
          (fun t ↦ ∏ r ∈ s, (Matrix.perturbedResolventTrace (hermMat p.1) B (z r) t).im) p.2) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro n
      simp only [Finset.prod_empty]
      cases n with
      | zero => simpa using continuous_const
      | succ n =>
        have h0 : ∀ p : (Fin N × Fin N → ℝ) × ℝ,
            iteratedDeriv (n + 1) (fun _ : ℝ ↦ (1 : ℝ)) p.2 = 0 := fun p ↦ by
          rw [iteratedDeriv_succ', show deriv (fun _ : ℝ ↦ (1 : ℝ)) = 0 from
            funext fun _ ↦ deriv_const _ _, iteratedDeriv_const_zero]
        simp_rw [h0]
        exact continuous_const
    | @insert a s' ha ih =>
      intro n
      have hcd_s' : ∀ p : (Fin N × Fin N → ℝ) × ℝ,
          ContDiff ℝ n
            (fun t ↦ ∏ r ∈ s', (Matrix.perturbedResolventTrace (hermMat p.1) B (z r) t).im) := by
        intro p
        clear ha ih
        induction s' using Finset.induction_on with
        | empty => simpa using contDiff_const
        | @insert b t' hb iht =>
          have hfun : (fun t ↦ ∏ r ∈ insert b t',
              (Matrix.perturbedResolventTrace (hermMat p.1) B (z r) t).im) =
              fun t ↦ (Matrix.perturbedResolventTrace (hermMat p.1) B (z b) t).im *
                ∏ r ∈ t', (Matrix.perturbedResolventTrace (hermMat p.1) B (z r) t).im := by
            ext t; exact Finset.prod_insert hb
          rw [hfun]
          exact ((Matrix.contDiff_perturbedResolventTrace_im (isHermitian_hermMat p.1) hB
            (hz b)).of_le (WithTop.coe_le_coe.mpr le_top)).mul iht
      have hfun : (fun p : (Fin N × Fin N → ℝ) × ℝ ↦
          iteratedDeriv n
            (fun t ↦ ∏ r ∈ insert a s',
              (Matrix.perturbedResolventTrace (hermMat p.1) B (z r) t).im) p.2) =
          fun p ↦ ∑ i ∈ Finset.range (n + 1),
            (n.choose i : ℝ) *
              iteratedDeriv i
                (fun t ↦ (Matrix.perturbedResolventTrace (hermMat p.1) B (z a) t).im) p.2 *
              iteratedDeriv (n - i)
                (fun t ↦ ∏ r ∈ s',
                  (Matrix.perturbedResolventTrace (hermMat p.1) B (z r) t).im) p.2 := by
        ext p
        have hprod : (fun t ↦ ∏ r ∈ insert a s',
            (Matrix.perturbedResolventTrace (hermMat p.1) B (z r) t).im) =
            (fun t ↦ (Matrix.perturbedResolventTrace (hermMat p.1) B (z a) t).im) *
            (fun t ↦ ∏ r ∈ s',
              (Matrix.perturbedResolventTrace (hermMat p.1) B (z r) t).im) := by
          ext t; exact Finset.prod_insert ha
        rw [hprod, iteratedDeriv_mul
          (((Matrix.contDiff_perturbedResolventTrace_im (isHermitian_hermMat p.1) hB (hz a)).of_le
            (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
          (hcd_s' p).contDiffAt]
      rw [hfun]
      exact continuous_finsetSum _ fun i _ ↦
        (continuous_const.mul (hcont_single a i)).mul (ih (n - i))
  simpa only [prodImStieltjes_add_smul] using hcont_finset Finset.univ m

/-- Directional derivative of `prodImStieltjes z` along any entrywise differentiable curve of
Hermitian matrices. -/
theorem hasDerivAt_prodImStieltjes_curve {M : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {M' : Matrix (Fin N) (Fin N) ℂ} {u : ℝ} (hM : ∀ s, (M s).IsHermitian)
    (hMd : ∀ i j : Fin N, HasDerivAt (fun s ↦ M s i j) (M' i j) u)
    {z : Fin k → ℂ} (hz : ∀ r, (z r).im ≠ 0) :
    HasDerivAt (fun s ↦ prodImStieltjes z (M s))
      (∑ r : Fin k,
        (∏ q ∈ Finset.univ.erase r, ((N : ℂ)⁻¹ * (M u - z q • 1)⁻¹.trace).im) *
          ((N : ℂ)⁻¹ * (-((M u - z r • 1)⁻¹ * M' * (M u - z r • 1)⁻¹)).trace).im) u := by
  have hM_contAt : ContinuousAt M u := by
    change ContinuousAt (fun s (i j : Fin N) ↦ M s i j) u
    rw [continuousAt_pi]
    intro i
    rw [continuousAt_pi]
    intro j
    exact (hMd i j).continuousAt
  have hfactor : ∀ r : Fin k,
      HasDerivAt (fun s ↦ ((N : ℂ)⁻¹ * (M s - z r • 1)⁻¹.trace).im)
        (((N : ℂ)⁻¹ * (-((M u - z r • 1)⁻¹ * M' * (M u - z r • 1)⁻¹)).trace).im) u := by
    intro r
    set R : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s ↦ (M s - z r • 1)⁻¹
    have hR_contAt : ContinuousAt R u := by
      have hsub : ContinuousAt (fun s ↦ M s - z r • (1 : Matrix (Fin N) (Fin N) ℂ)) u :=
        hM_contAt.sub continuousAt_const
      have hdet_ne : (M u - z r • (1 : Matrix (Fin N) (Fin N) ℂ)).det ≠ 0 :=
        isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
          ((hM u).isUnit_sub_smul_one_of_im_ne_zero (hz r)))
      have hdet_cont : ContinuousAt (fun s ↦ (M s - z r • (1 : Matrix (Fin N) (Fin N) ℂ)).det) u :=
        (continuous_id.matrix_det.continuousAt).comp hsub
      have hadj_cont : ContinuousAt
          (fun s ↦ (M s - z r • (1 : Matrix (Fin N) (Fin N) ℂ)).adjugate) u :=
        (continuous_id.matrix_adjugate.continuousAt).comp hsub
      have hR_eq : R = fun s ↦ ((M s - z r • 1).det)⁻¹ • (M s - z r • 1).adjugate := by
        ext s a b; simp [R, Matrix.inv_def, Ring.inverse_eq_inv']
      rw [hR_eq]
      exact (hdet_cont.inv₀ hdet_ne).smul hadj_cont
    have hR_entry_deriv : ∀ i j : Fin N,
        HasDerivAt (fun s ↦ R s i j) ((-(R u * M' * R u)) i j) u := by
      intro i j
      rw [hasDerivAt_iff_tendsto_slope]
      have hres : ∀ s : ℝ, R s - R u = -(R u * (M s - M u) * R s) := fun s ↦ by
        have hus := (Matrix.isUnit_iff_isUnit_det _).mp
          ((hM s).isUnit_sub_smul_one_of_im_ne_zero (z := z r) (hz r))
        have huu := (Matrix.isUnit_iff_isUnit_det _).mp
          ((hM u).isUnit_sub_smul_one_of_im_ne_zero (z := z r) (hz r))
        have hdiff : (M s - z r • 1) - (M u - z r • 1) = M s - M u := by abel
        have hmul : R u * ((M s - z r • 1) - (M u - z r • 1)) * R s = R u - R s := by
          dsimp only [R]
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
            Matrix.mul_nonsing_inv _ hus, Matrix.mul_one,
            Matrix.nonsing_inv_mul _ huu, Matrix.one_mul]
        rw [hdiff] at hmul
        rw [hmul, neg_sub]
      have hslope_eq : ∀ s : ℝ, slope (fun t ↦ R t i j) u s =
          -∑ a : Fin N, ∑ b : Fin N,
            R u i a * slope (fun t ↦ M t a b) u s * R s b j := fun s ↦ by
        simp only [slope_def_module]
        have hent : (R s - R u) i j =
            -∑ a : Fin N, ∑ b : Fin N, R u i a * (M s a b - M u a b) * R s b j := by
          rw [hres s, Matrix.neg_apply, Matrix.mul_apply]
          congr 1
          simp_rw [Matrix.mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
            simp [Matrix.sub_apply]
        rw [show R s i j - R u i j = (R s - R u) i j from rfl, hent, smul_neg, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [Complex.real_smul]
        ring
      have hlim_eq : (-(R u * M' * R u)) i j =
          -∑ a : Fin N, ∑ b : Fin N, R u i a * M' a b * R u b j := by
        rw [Matrix.neg_apply, Matrix.mul_apply]
        congr 1
        simp_rw [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      have hfun : slope (fun t ↦ R t i j) u =
          fun s ↦ -∑ a : Fin N, ∑ b : Fin N,
            R u i a * slope (fun t ↦ M t a b) u s * R s b j := funext hslope_eq
      rw [hlim_eq, hfun]
      refine Filter.Tendsto.neg (tendsto_finsetSum _ fun a _ ↦ tendsto_finsetSum _ fun b _ ↦ ?_)
      have hM_sl : Tendsto (slope (fun t ↦ M t a b) u) (nhdsWithin u {u}ᶜ) (nhds (M' a b)) :=
        hasDerivAt_iff_tendsto_slope.mp (hMd a b)
      have hR_contAt' : ContinuousAt (fun s (i j : Fin N) ↦ R s i j) u := hR_contAt
      have hR_bj : Tendsto (fun s ↦ R s b j) (nhdsWithin u {u}ᶜ) (nhds (R u b j)) :=
        (continuousAt_pi.mp (continuousAt_pi.mp hR_contAt' b) j).mono_left nhdsWithin_le_nhds
      exact (tendsto_const_nhds.mul hM_sl).mul hR_bj
    have htr : HasDerivAt (fun s ↦ (M s - z r • 1)⁻¹.trace)
        ((-((M u - z r • 1)⁻¹ * M' * (M u - z r • 1)⁻¹)).trace) u := by
      simpa only [Matrix.trace, Matrix.diag] using
        HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) ↦ hR_entry_deriv i i
    have hscal := htr.const_mul ((N : ℂ)⁻¹)
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hscal
  simpa only [prodImStieltjes_def, smul_eq_mul] using
    HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin k))) (fun r _ ↦ hfactor r)

/-- Explicit derivative formula for `s ↦ prodImStieltjes z (A + s • B)`. -/
theorem deriv_prodImStieltjes_add_smul {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {z : Fin k → ℂ} (hz : ∀ r, (z r).im ≠ 0) (t : ℝ) :
    deriv (fun s ↦ prodImStieltjes z (A + s • B)) t =
      ∑ r : Fin k,
        (∏ q ∈ Finset.univ.erase r, ((N : ℂ)⁻¹ * (A + t • B - z q • 1)⁻¹.trace).im) *
          ((N : ℂ)⁻¹ * (-((A + t • B - z r • 1)⁻¹ * B * (A + t • B - z r • 1)⁻¹)).trace).im := by
  have hMd : ∀ i j : Fin N, HasDerivAt (fun s : ℝ ↦ (A + s • B) i j) (B i j) t := fun i j ↦ by
    simpa [Matrix.add_apply, Matrix.smul_apply] using
      ((hasDerivAt_id t).smul_const (B i j)).const_add (A i j)
  exact (hasDerivAt_prodImStieltjes_curve
    (fun s ↦ hA.add (hB.smul (by simp [IsSelfAdjoint]))) hMd hz).deriv

/-- Coordinatewise chain-rule derivative of `s ↦ prodImStieltjes z (interpWigner H P s ωg)` at
any `u` with `u² ≤ c₁ / 2`. -/
theorem hasDerivAt_prodImStieltjes_interpWigner {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ : ℝ} (hN : 0 < N)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) {u : ℝ} (hu : u ^ 2 ≤ c₁ / 2)
    {z : Fin k → ℂ} (hz : ∀ r, (z r).im ≠ 0) (ωg : Ω × (Fin N × Fin N → ℝ)) :
    HasDerivAt (fun s ↦ prodImStieltjes z (interpWigner H P s ωg))
      (∑ p : Fin N × Fin N,
        ((if p.1 = p.2 then 0 else deriv (fun s ↦ interpCoeff H P s p.1 p.2) u) *
            hermCoord (H ωg.1) p + gueScale N p * ωg.2 p) *
          deriv (fun s ↦ prodImStieltjes z (hermMat (restCoords H P u p ωg) + s • hermBasis p))
            (interpCoeff H P u p.1 p.2 * hermCoord (H ωg.1) p +
              u * gueScale N p * ωg.2 p)) u := by
  have hH := hW.isHermitian
  have hcoord_deriv : ∀ p : Fin N × Fin N,
      HasDerivAt (fun s : ℝ ↦ interpCoeff H P s p.1 p.2 * hermCoord (H ωg.1) p +
          s * gueScale N p * ωg.2 p)
        ((if p.1 = p.2 then 0 else deriv (fun s ↦ interpCoeff H P s p.1 p.2) u) *
            hermCoord (H ωg.1) p + gueScale N p * ωg.2 p) u := by
    intro p
    have hα : HasDerivAt (fun s : ℝ ↦ interpCoeff H P s p.1 p.2)
        (if p.1 = p.2 then 0 else deriv (fun s ↦ interpCoeff H P s p.1 p.2) u) u := by
      by_cases hp : p.1 = p.2
      · rw [ite_eq_left hp, hp]
        simpa only [interpCoeff_self] using hasDerivAt_const u (1 : ℝ)
      · rw [ite_eq_right hp]
        have hd := hasDerivAt_interpCoeff hN hW hu hp
        rwa [hd.deriv]
    have h1 := hα.mul_const (hermCoord (H ωg.1) p)
    have h2 : HasDerivAt (fun s : ℝ ↦ s * gueScale N p * ωg.2 p) (gueScale N p * ωg.2 p) u := by
      have := ((hasDerivAt_id u).mul_const (gueScale N p)).mul_const (ωg.2 p)
      simpa using this
    exact h1.add h2
  let c' : Fin N × Fin N → ℝ := fun p ↦
    (if p.1 = p.2 then 0 else deriv (fun s ↦ interpCoeff H P s p.1 p.2) u) *
      hermCoord (H ωg.1) p + gueScale N p * ωg.2 p
  have hM_eq : ∀ s : ℝ, interpWigner H P s ωg =
      ∑ p : Fin N × Fin N,
        (interpCoeff H P s p.1 p.2 * hermCoord (H ωg.1) p + s * gueScale N p * ωg.2 p) •
          hermBasis p := fun s ↦ by
    rw [← hermMat_hermCoord (isHermitian_interpWigner hH P s ωg), hermMat_def]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hermCoord_interpWigner hH P s ωg p]
  have hMd : ∀ i j : Fin N,
      HasDerivAt (fun s ↦ interpWigner H P s ωg i j)
        ((∑ p : Fin N × Fin N, c' p • hermBasis p) i j) u := fun i j ↦ by
    have hent : (fun s ↦ interpWigner H P s ωg i j) =
        fun s ↦ ∑ p : Fin N × Fin N,
          (interpCoeff H P s p.1 p.2 * hermCoord (H ωg.1) p + s * gueScale N p * ωg.2 p) •
            hermBasis p i j := by
      ext s; rw [hM_eq s, Matrix.sum_apply]; rfl
    rw [hent, Matrix.sum_apply]
    exact HasDerivAt.fun_sum fun p _ ↦ (hcoord_deriv p).smul_const (hermBasis p i j)
  have hcurve := hasDerivAt_prodImStieltjes_curve (isHermitian_interpWigner hH P · ωg) hMd hz
  refine hcurve.congr_deriv ?_
  have hlin : ∀ r : Fin k,
      ((N : ℂ)⁻¹ * (-((interpWigner H P u ωg - z r • 1)⁻¹ *
          (∑ p : Fin N × Fin N, c' p • hermBasis p) *
          (interpWigner H P u ωg - z r • 1)⁻¹)).trace).im =
        ∑ p : Fin N × Fin N, c' p *
          ((N : ℂ)⁻¹ * (-((interpWigner H P u ωg - z r • 1)⁻¹ * hermBasis p *
            (interpWigner H P u ωg - z r • 1)⁻¹)).trace).im := by
    intro r
    set R := (interpWigner H P u ωg - z r • 1)⁻¹
    have hmul : R * (∑ p : Fin N × Fin N, c' p • hermBasis p) * R =
        ∑ p : Fin N × Fin N, c' p • (R * hermBasis p * R) := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hmul, ← Finset.sum_neg_distrib, Matrix.trace_sum, Finset.mul_sum, Complex.im_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← smul_neg, Matrix.trace_smul, Complex.real_smul]
    have h1 : (N : ℂ)⁻¹ * ((c' p : ℂ) * (-(R * hermBasis p * R)).trace) =
        (c' p : ℂ) * ((N : ℂ)⁻¹ * (-(R * hermBasis p * R)).trace) := by ring
    rw [h1, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  simp_rw [hlin, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hpull : ∑ x : Fin k,
      (∏ q ∈ Finset.univ.erase x, ((N : ℂ)⁻¹ * (interpWigner H P u ωg - z q • 1)⁻¹.trace).im) *
        (c' p * ((N : ℂ)⁻¹ *
          (-((interpWigner H P u ωg - z x • 1)⁻¹ * hermBasis p *
            (interpWigner H P u ωg - z x • 1)⁻¹)).trace).im) =
      c' p * ∑ x : Fin k,
        (∏ q ∈ Finset.univ.erase x, ((N : ℂ)⁻¹ * (interpWigner H P u ωg - z q • 1)⁻¹.trace).im) *
          ((N : ℂ)⁻¹ * (-((interpWigner H P u ωg - z x • 1)⁻¹ * hermBasis p *
            (interpWigner H P u ωg - z x • 1)⁻¹)).trace).im := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hpull]
  congr 1
  rw [deriv_prodImStieltjes_add_smul (isHermitian_hermMat _) (isHermitian_hermBasis p) hz]
  have hadd := (interpWigner_eq_hermMat_restCoords_add hH P u p ωg).symm
  simp_rw [hadd]

/-- Differentiation under the integral sign for
`u ↦ ∫ ωg, prodImStieltjes z (interpWigner H P u ωg)` whenever `u² < c₁ / 2`. -/
theorem hasDerivAt_integral_prodImStieltjes_interpWigner {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ : ℝ} (hN : 0 < N) (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    {u : ℝ} (hu : u ^ 2 < c₁ / 2) {z : Fin k → ℂ} (hz : ∀ r, 0 < (z r).im) :
    HasDerivAt (fun s ↦ ∫ ωg, prodImStieltjes z (interpWigner H P s ωg)
        ∂(P.prod (gaussianMatrixMeasure N)))
      (∑ p : Fin N × Fin N, ∫ ωg,
        ((if p.1 = p.2 then 0 else deriv (fun s ↦ interpCoeff H P s p.1 p.2) u) *
            hermCoord (H ωg.1) p + gueScale N p * ωg.2 p) *
          deriv (fun s ↦ prodImStieltjes z (hermMat (restCoords H P u p ωg) + s • hermBasis p))
            (interpCoeff H P u p.1 p.2 * hermCoord (H ωg.1) p +
              u * gueScale N p * ωg.2 p) ∂(P.prod (gaussianMatrixMeasure N))) u := by
  obtain ⟨hc₁, _, _, hH, hmeasH, _, hmemH, _, _, _, _⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  set μ := P.prod (gaussianMatrixMeasure N)
  have hμ_prob : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure P _
  set C_inv : ℝ := max 1 (∑ r : Fin k, ((z r).im)⁻¹)
  have hC_inv : 1 ≤ C_inv := le_max_left _ _
  have hinv : ∀ r : Fin k, ((z r).im)⁻¹ ≤ C_inv := fun r ↦
    (Finset.single_le_sum (fun q _ ↦ inv_nonneg.mpr (hz q).le) (Finset.mem_univ r)).trans
      (le_max_right _ _)
  set G₀ : ℝ := (6 * C_inv ^ 4) ^ k
  set G₁ : ℝ := (k : ℝ) * (6 * C_inv ^ 4) ^ k
  have hG₀_nn : 0 ≤ G₀ := by positivity
  have hG₁_nn : 0 ≤ G₁ := by positivity
  have hF_bd : ∀ s ωg, |prodImStieltjes z (interpWigner H P s ωg)| ≤ G₀ := fun s ωg ↦ by
    have h0 := abs_iteratedDeriv_prod_perturbedResolventTrace_im_global_le
      (isHermitian_interpWigner hH P s ωg) Matrix.isHermitian_zero
      (by simp) hz hC_inv hinv (m := 0) (by norm_num) 0
    rw [iteratedDeriv_zero, pow_zero, one_mul] at h0
    have heq : (∏ r : Fin k,
        (Matrix.perturbedResolventTrace (interpWigner H P s ωg) 0 (z r) 0).im) =
        prodImStieltjes z (interpWigner H P s ωg) := by
      simp [prodImStieltjes_def, Matrix.perturbedResolventTrace_def, Matrix.perturbedResolvent_def]
    rwa [heq] at h0
  have hderiv_bd : ∀ s p ωg,
      |deriv (fun t ↦ prodImStieltjes z (hermMat (restCoords H P s p ωg) + t • hermBasis p))
        (interpCoeff H P s p.1 p.2 * hermCoord (H ωg.1) p + s * gueScale N p * ωg.2 p)| ≤ G₁ :=
    fun s p ωg ↦ by
      have h1 := abs_iteratedDeriv_prod_perturbedResolventTrace_im_global_le
        (isHermitian_hermMat (restCoords H P s p ωg)) (isHermitian_hermBasis p)
        (l2_opNorm_hermBasis_le_one p) hz hC_inv hinv (m := 1) (by norm_num)
        (interpCoeff H P s p.1 p.2 * hermCoord (H ωg.1) p + s * gueScale N p * ωg.2 p)
      rw [iteratedDeriv_one, pow_one] at h1
      have hfun : (fun t ↦ ∏ r : Fin k,
          (Matrix.perturbedResolventTrace (hermMat (restCoords H P s p ωg))
            (hermBasis p) (z r) t).im) =
          fun t ↦ prodImStieltjes z (hermMat (restCoords H P s p ωg) + t • hermBasis p) :=
        funext fun t ↦ (prodImStieltjes_add_smul _ _ _ _).symm
      rwa [hfun] at h1
  let s_nbhd : Set ℝ := {s : ℝ | s ^ 2 < c₁ / 2}
  have hs_open : IsOpen s_nbhd := isOpen_lt (continuous_pow 2) continuous_const
  have hs_mem : s_nbhd ∈ nhds u := hs_open.mem_nhds hu
  have hF_meas : ∀ s : ℝ, Measurable (fun ωg ↦ prodImStieltjes z (interpWigner H P s ωg)) := by
    intro s
    have hcoord_meas : Measurable (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        hermCoord (interpWigner H P s ωg)) :=
      measurable_pi_iff.mpr fun p ↦ by
        simp_rw [hermCoord_interpWigner hH P s _ p]
        exact (measurable_const.mul ((measurable_hermCoord hmeasH p).comp measurable_fst)).add
          (measurable_const.mul ((measurable_pi_apply p).comp measurable_snd))
    have hcont : Continuous (fun c : Fin N × Fin N → ℝ ↦ prodImStieltjes z (hermMat c)) := by
      have hc := continuous_iteratedDeriv_prodImStieltjes (N := N) (B := 0) Matrix.isHermitian_zero
        (fun r ↦ (hz r).ne') 0
      have hc0 := hc.comp (continuous_id.prodMk continuous_const :
        Continuous (fun c : Fin N × Fin N → ℝ ↦ (c, (0 : ℝ))))
      simpa [Function.comp_def] using hc0
    have hcomp : (fun ωg ↦ prodImStieltjes z (interpWigner H P s ωg)) =
        (fun c ↦ prodImStieltjes z (hermMat c)) ∘ (fun ωg ↦ hermCoord (interpWigner H P s ωg)) :=
      funext fun ωg ↦ by simp [hermMat_hermCoord (isHermitian_interpWigner hH P s ωg)]
    rw [hcomp]
    exact hcont.measurable.comp hcoord_meas
  let F' : ℝ → Ω × (Fin N × Fin N → ℝ) → ℝ := fun s ωg ↦
    ∑ p : Fin N × Fin N,
      ((if p.1 = p.2 then 0 else deriv (fun t ↦ interpCoeff H P t p.1 p.2) s) *
          hermCoord (H ωg.1) p + gueScale N p * ωg.2 p) *
        deriv (fun t ↦ prodImStieltjes z (hermMat (restCoords H P s p ωg) + t • hermBasis p))
          (interpCoeff H P s p.1 p.2 * hermCoord (H ωg.1) p + s * gueScale N p * ωg.2 p)
  have hterm_meas : ∀ s p, Measurable (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
      ((if p.1 = p.2 then 0 else deriv (fun t ↦ interpCoeff H P t p.1 p.2) s) *
          hermCoord (H ωg.1) p + gueScale N p * ωg.2 p) *
        deriv (fun t ↦ prodImStieltjes z (hermMat (restCoords H P s p ωg) + t • hermBasis p))
          (interpCoeff H P s p.1 p.2 * hermCoord (H ωg.1) p + s * gueScale N p * ωg.2 p)) := by
    intro s p
    have h1 : Measurable (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        (if p.1 = p.2 then 0 else deriv (fun t ↦ interpCoeff H P t p.1 p.2) s) *
          hermCoord (H ωg.1) p + gueScale N p * ωg.2 p) :=
      (measurable_const.mul ((measurable_hermCoord hmeasH p).comp measurable_fst)).add
        (measurable_const.mul ((measurable_pi_apply p).comp measurable_snd))
    have hcont1 := continuous_iteratedDeriv_prodImStieltjes (isHermitian_hermBasis p)
      (fun r ↦ (hz r).ne') 1
    have harg : Measurable (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        (restCoords H P s p ωg,
          interpCoeff H P s p.1 p.2 * hermCoord (H ωg.1) p + s * gueScale N p * ωg.2 p)) :=
      (measurable_restCoords hmeasH P s p).prodMk
        ((measurable_const.mul ((measurable_hermCoord hmeasH p).comp measurable_fst)).add
          (measurable_const.mul ((measurable_pi_apply p).comp measurable_snd)))
    have h2 : Measurable (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        deriv (fun t ↦ prodImStieltjes z (hermMat (restCoords H P s p ωg) + t • hermBasis p))
          (interpCoeff H P s p.1 p.2 * hermCoord (H ωg.1) p + s * gueScale N p * ωg.2 p)) := by
      simpa only [iteratedDeriv_one, Function.comp_def] using hcont1.measurable.comp harg
    exact h1.mul h2
  set M_α : ℝ := (2 / c₁) * Real.sqrt (c₁ / 2)
  have hM_α_nn : 0 ≤ M_α := by positivity
  let bound : Ω × (Fin N × Fin N → ℝ) → ℝ := fun ωg ↦
    ∑ p : Fin N × Fin N,
      (M_α * |hermCoord (H ωg.1) p| + |gueScale N p| * |ωg.2 p|) * G₁
  have hX1 : ∀ p : Fin N × Fin N, Integrable (fun ω ↦ |hermCoord (H ω) p|) P := fun p ↦ by
    have hnorm : Integrable (fun ω ↦ ‖H ω p.1 p.2‖) P :=
      ((hmemH p.1 p.2).integrable one_le_two).norm
    have hnorm' : Integrable (fun ω ↦ ‖H ω p.2 p.1‖) P :=
      ((hmemH p.2 p.1).integrable one_le_two).norm
    simp only [hermCoord_def]
    split_ifs
    · exact hnorm.mono' (Complex.measurable_re.comp (hmeasH p.1 p.2)).norm.aestronglyMeasurable
        (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (H ω p.1 p.2))
    · exact hnorm'.mono' (Complex.measurable_im.comp (hmeasH p.2 p.1)).norm.aestronglyMeasurable
        (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm (H ω p.2 p.1))
  have hG1_int : ∀ p : Fin N × Fin N,
      Integrable (fun g : Fin N × Fin N → ℝ ↦ |g p|) (gaussianMatrixMeasure N) := fun p ↦ by
    have hint : Integrable (fun x : ℝ ↦ |x|)
        ((gaussianMatrixMeasure N).map (fun g : Fin N × Fin N → ℝ ↦ g p)) := by
      rw [(hasLaw_eval_gaussianMatrixMeasure N p).map_eq]
      exact integrable_abs_gaussianReal 0 1
    simpa [Function.comp_def] using
      (integrable_map_measure hint.aestronglyMeasurable (measurable_pi_apply p).aemeasurable).mp
        hint
  have hdom_p : ∀ p : Fin N × Fin N, Integrable (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
      (M_α * |hermCoord (H ωg.1) p| + |gueScale N p| * |ωg.2 p|) * G₁) μ := fun p ↦
    ((((hX1 p).comp_fst (gaussianMatrixMeasure N)).const_mul M_α).add
      (((hG1_int p).comp_snd P).const_mul |gueScale N p|)).mul_const G₁
  have hbound_int : Integrable bound μ := integrable_finsetSum _ fun p _ ↦ hdom_p p
  have hterm_int : ∀ p : Fin N × Fin N,
      Integrable (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        ((if p.1 = p.2 then 0 else deriv (fun t ↦ interpCoeff H P t p.1 p.2) u) *
            hermCoord (H ωg.1) p + gueScale N p * ωg.2 p) *
          deriv (fun t ↦ prodImStieltjes z (hermMat (restCoords H P u p ωg) + t • hermBasis p))
            (interpCoeff H P u p.1 p.2 * hermCoord (H ωg.1) p + u * gueScale N p * ωg.2 p)) μ := by
    intro p
    refine (hdom_p p).mono' (hterm_meas u p).aestronglyMeasurable (ae_of_all μ fun ωg ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hα_bd : |if p.1 = p.2 then 0 else deriv (fun t ↦ interpCoeff H P t p.1 p.2) u| ≤ M_α := by
      by_cases hp : p.1 = p.2
      · rw [ite_eq_left hp, abs_zero]; exact hM_α_nn
      · rw [ite_eq_right hp]
        refine (abs_deriv_interpCoeff_le hN hW hu.le hp).trans ?_
        have hu_abs : |u| ≤ Real.sqrt (c₁ / 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt hu.le
        exact mul_le_mul_of_nonneg_left hu_abs (by positivity)
    have h1 : |(if p.1 = p.2 then 0 else deriv (fun t ↦ interpCoeff H P t p.1 p.2) u) *
        hermCoord (H ωg.1) p + gueScale N p * ωg.2 p| ≤
        M_α * |hermCoord (H ωg.1) p| + |gueScale N p| * |ωg.2 p| := by
      calc _ ≤ |(if p.1 = p.2 then 0 else deriv (fun t ↦ interpCoeff H P t p.1 p.2) u) *
              hermCoord (H ωg.1) p| + |gueScale N p * ωg.2 p| := abs_add_le _ _
        _ = |if p.1 = p.2 then 0 else deriv (fun t ↦ interpCoeff H P t p.1 p.2) u| *
              |hermCoord (H ωg.1) p| + |gueScale N p| * |ωg.2 p| := by rw [abs_mul, abs_mul]
        _ ≤ M_α * |hermCoord (H ωg.1) p| + |gueScale N p| * |ωg.2 p| := by gcongr
    exact mul_le_mul h1 (hderiv_bd u p ωg) (abs_nonneg _) (by positivity)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s ωg ↦
      prodImStieltjes z (interpWigner H P s ωg)) (F' := F') (bound := bound) hs_mem
    (.of_forall fun s ↦ (hF_meas s).aestronglyMeasurable)
    ((integrable_const G₀).mono' (hF_meas u).aestronglyMeasurable
      (ae_of_all μ fun ωg ↦ by simpa [Real.norm_eq_abs] using hF_bd u ωg))
    (Finset.measurable_sum _ fun p _ ↦ hterm_meas u p).aestronglyMeasurable
    (ae_of_all μ fun ωg s hs ↦ by
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      rw [abs_mul]
      have hα_bd :
          |if p.1 = p.2 then 0 else deriv (fun t ↦ interpCoeff H P t p.1 p.2) s| ≤ M_α := by
        by_cases hp : p.1 = p.2
        · rw [ite_eq_left hp, abs_zero]; exact hM_α_nn
        · rw [ite_eq_right hp]
          refine (abs_deriv_interpCoeff_le hN hW hs.le hp).trans ?_
          have hs_abs : |s| ≤ Real.sqrt (c₁ / 2) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt hs.le
          exact mul_le_mul_of_nonneg_left hs_abs (by positivity)
      have h1 : |(if p.1 = p.2 then 0 else deriv (fun t ↦ interpCoeff H P t p.1 p.2) s) *
          hermCoord (H ωg.1) p + gueScale N p * ωg.2 p| ≤
          M_α * |hermCoord (H ωg.1) p| + |gueScale N p| * |ωg.2 p| := by
        calc _ ≤ |(if p.1 = p.2 then 0 else deriv (fun t ↦ interpCoeff H P t p.1 p.2) s) *
                hermCoord (H ωg.1) p| + |gueScale N p * ωg.2 p| := abs_add_le _ _
          _ = |if p.1 = p.2 then 0 else deriv (fun t ↦ interpCoeff H P t p.1 p.2) s| *
                |hermCoord (H ωg.1) p| + |gueScale N p| * |ωg.2 p| := by rw [abs_mul, abs_mul]
          _ ≤ M_α * |hermCoord (H ωg.1) p| + |gueScale N p| * |ωg.2 p| := by gcongr
      exact mul_le_mul h1 (hderiv_bd s p ωg) (abs_nonneg _) (by positivity))
    hbound_int
    (ae_of_all μ fun ωg s hs ↦
      hasDerivAt_prodImStieltjes_interpWigner hN hW hs.le (fun r ↦ (hz r).ne') ωg)
  refine hmain.2.congr_deriv ?_
  exact integral_finsetSum _ fun p _ ↦ hterm_int p

end ProductResolventDeriv

/-! ### Section 3: Coordinate independence and exact Gaussian integration by parts -/

section IndependenceAndGaussianIBP

variable {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}

/-- In a complex Hermitian asymptotic Wigner ensemble, every real coordinate `hermCoord (H ·) p`
is independent of all other real coordinates `{q | q ≠ p}`. -/
theorem indepFun_hermCoord_rest {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    {P : Measure Ω} [IsProbabilityMeasure P] {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hC : IsComplexHermitianEnsemble H P)
    (p : Fin N × Fin N) :
    IndepFun (fun ω ↦ hermCoord (H ω) p)
      (fun ω (q : {q : Fin N × Fin N // q ≠ p}) ↦ hermCoord (H ω) q.1) P := by
  obtain ⟨_, _, _, _, hmeas, hind, _, _, _, _, _⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  let toUpper : Fin N × Fin N → {ij : Fin N × Fin N // ij.1 ≤ ij.2} := fun q ↦
    if h : q.1 ≤ q.2 then ⟨q, h⟩ else ⟨(q.2, q.1), (not_le.mp h).le⟩
  have hmeas_upper : ∀ u : {ij : Fin N × Fin N // ij.1 ≤ ij.2},
      Measurable (fun ω ↦ H ω u.1.1 u.1.2) := fun u ↦ hmeas u.1.1 u.1.2
  have hcoord_of_upper : ∀ q : Fin N × Fin N, ∀ ω,
      hermCoord (H ω) q =
        if q.1 ≤ q.2 then (H ω (toUpper q).1.1 (toUpper q).1.2).re
        else (H ω (toUpper q).1.1 (toUpper q).1.2).im := fun q ω ↦ by
    rw [hermCoord_def]
    by_cases h : q.1 ≤ q.2
    · simp [toUpper, h]
    · simp [toUpper, h]
  let u₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} := toUpper p
  have hind_u₀ : IndepFun (fun ω ↦ H ω u₀.1.1 u₀.1.2)
      (fun ω (u : {u : {ij : Fin N × Fin N // ij.1 ≤ ij.2} // u ≠ u₀}) ↦ H ω u.1.1.1 u.1.1.2)
      P := by
    have hdisj : Disjoint ({u₀} : Finset {ij : Fin N × Fin N // ij.1 ≤ ij.2})
        (Finset.univ.erase u₀) := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase u₀ _)
    have h1 := hind.indepFun_finset ({u₀}) (Finset.univ.erase u₀) hdisj hmeas_upper
    have h1' : IndepFun (fun ω ↦ H ω u₀.1.1 u₀.1.2)
        (fun ω (u : Finset.univ.erase u₀) ↦ H ω u.1.1.1 u.1.1.2) P := by
      have hc := h1.comp (measurable_pi_apply ⟨u₀, Finset.mem_singleton_self u₀⟩) measurable_id
      simpa [Function.comp_def] using hc
    let φ : ((Finset.univ.erase u₀) → ℂ) →
        ({u : {ij : Fin N × Fin N // ij.1 ≤ ij.2} // u ≠ u₀} → ℂ) :=
      fun x u ↦ x ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩⟩
    have hφ : Measurable φ := measurable_pi_iff.mpr fun u ↦ measurable_pi_apply _
    simpa [Function.comp_def, φ] using h1'.comp measurable_id hφ
  rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
  · have hu₀_eq : u₀ = ⟨p, hlt.le⟩ := by simp [u₀, toUpper, hlt.le]
    have hre_im : IndepFun (fun ω ↦ (H ω p.1 p.2).re) (fun ω ↦ (H ω p.1 p.2).im) P :=
      ((isComplexHermitianEnsemble_def H P).mp hC p.1 p.2 hlt).1
    have hpair_Z : IndepFun (fun ω ↦ ((H ω p.1 p.2).re, (H ω p.1 p.2).im))
        (fun ω (u : {u : {ij : Fin N × Fin N // ij.1 ≤ ij.2} // u ≠ u₀}) ↦ H ω u.1.1.1 u.1.1.2)
        P := by
      have hψ : Measurable (fun z : ℂ ↦ (z.re, z.im)) :=
        Complex.measurable_re.prodMk Complex.measurable_im
      simpa [Function.comp_def, hu₀_eq] using hind_u₀.comp hψ measurable_id
    have hre_rest := IndepFun.indepFun_prod_right hpair_Z hre_im
      (Complex.measurable_re.comp (hmeas p.1 p.2))
      (Complex.measurable_im.comp (hmeas p.1 p.2))
      (measurable_pi_iff.mpr fun u ↦ hmeas u.1.1.1 u.1.1.2)
    let ψ : ℝ × ({u : {ij : Fin N × Fin N // ij.1 ≤ ij.2} // u ≠ u₀} → ℂ) →
        ({q : Fin N × Fin N // q ≠ p} → ℝ) := fun x q ↦
      if h : toUpper q.1 = u₀ then x.1
      else if q.1.1 ≤ q.1.2 then (x.2 ⟨toUpper q.1, h⟩).re else (x.2 ⟨toUpper q.1, h⟩).im
    have hψ : Measurable ψ := by
      rw [measurable_pi_iff]
      intro q
      simp only [ψ]
      split_ifs
      · exact measurable_fst
      · exact Complex.measurable_re.comp ((measurable_pi_apply _).comp measurable_snd)
      · exact Complex.measurable_im.comp ((measurable_pi_apply _).comp measurable_snd)
    have hcomp := hre_rest.comp measurable_id hψ
    refine hcomp.congr (.of_forall fun ω ↦ by simp [hermCoord_def, hlt.le]) (.of_forall fun ω ↦ ?_)
    ext ⟨q, hqp⟩
    simp only [Function.comp_def, ψ]
    split_ifs with hu hle
    · have hq_swap : q = (p.2, p.1) := by
        by_cases hql : q.1 ≤ q.2
        · have h1 : q = p := by
            have := congr_arg Subtype.val hu
            simpa [toUpper, hql, hu₀_eq] using this
          exact (hqp h1).elim
        · have h1 : (q.2, q.1) = p := by
            have := congr_arg Subtype.val hu
            simpa [toUpper, hql, hu₀_eq] using this
          exact Prod.ext (congr_arg Prod.snd h1) (congr_arg Prod.fst h1)
      subst hq_swap
      simp [hermCoord_def, not_le.mpr hlt]
    · rw [hcoord_of_upper q ω, ite_eq_left hle]
    · rw [hcoord_of_upper q ω, ite_eq_right hle]
  · have hu₀_eq : u₀ = ⟨p, heq.le⟩ := by simp [u₀, toUpper, heq.le]
    let ψ : ({u : {ij : Fin N × Fin N // ij.1 ≤ ij.2} // u ≠ u₀} → ℂ) →
        ({q : Fin N × Fin N // q ≠ p} → ℝ) := fun x q ↦
      if h : toUpper q.1 = u₀ then 0
      else if q.1.1 ≤ q.1.2 then (x ⟨toUpper q.1, h⟩).re else (x ⟨toUpper q.1, h⟩).im
    have hψ : Measurable ψ := by
      rw [measurable_pi_iff]
      intro q
      simp only [ψ]
      split_ifs
      · exact measurable_const
      · exact Complex.measurable_re.comp (measurable_pi_apply _)
      · exact Complex.measurable_im.comp (measurable_pi_apply _)
    have hcomp := hind_u₀.comp Complex.measurable_re hψ
    refine hcomp.congr (.of_forall fun ω ↦ by simp [hermCoord_def, hu₀_eq, heq.le])
      (.of_forall fun ω ↦ ?_)
    ext ⟨q, hqp⟩
    simp only [Function.comp_def, ψ]
    have hne_u₀ : toUpper q ≠ u₀ := by
      intro hu
      have hval := congr_arg Subtype.val hu
      by_cases hql : q.1 ≤ q.2
      · simp only [toUpper, hql, ↓reduceDIte, hu₀_eq] at hval
        exact hqp hval
      · simp only [toUpper, hql, ↓reduceDIte, hu₀_eq] at hval
        have h1 : q.2 = p.1 := congr_arg Prod.fst hval
        have h2 : q.1 = p.2 := congr_arg Prod.snd hval
        exact hqp (Prod.ext (h2.trans heq.symm) (h1.trans heq))
    simp only [hne_u₀, ↓reduceDIte, hcoord_of_upper q ω]
  · have hu₀_eq : u₀ = ⟨(p.2, p.1), hgt.le⟩ := by simp [u₀, toUpper, not_le.mpr hgt]
    have him_re : IndepFun (fun ω ↦ (H ω p.2 p.1).im) (fun ω ↦ (H ω p.2 p.1).re) P :=
      ((isComplexHermitianEnsemble_def H P).mp hC p.2 p.1 hgt).1.symm
    have hpair_Z : IndepFun (fun ω ↦ ((H ω p.2 p.1).im, (H ω p.2 p.1).re))
        (fun ω (u : {u : {ij : Fin N × Fin N // ij.1 ≤ ij.2} // u ≠ u₀}) ↦ H ω u.1.1.1 u.1.1.2)
        P := by
      have hψ : Measurable (fun z : ℂ ↦ (z.im, z.re)) :=
        Complex.measurable_im.prodMk Complex.measurable_re
      simpa [Function.comp_def, hu₀_eq] using hind_u₀.comp hψ measurable_id
    have him_rest := IndepFun.indepFun_prod_right hpair_Z him_re
      (Complex.measurable_im.comp (hmeas p.2 p.1))
      (Complex.measurable_re.comp (hmeas p.2 p.1))
      (measurable_pi_iff.mpr fun u ↦ hmeas u.1.1.1 u.1.1.2)
    let ψ : ℝ × ({u : {ij : Fin N × Fin N // ij.1 ≤ ij.2} // u ≠ u₀} → ℂ) →
        ({q : Fin N × Fin N // q ≠ p} → ℝ) := fun x q ↦
      if h : toUpper q.1 = u₀ then x.1
      else if q.1.1 ≤ q.1.2 then (x.2 ⟨toUpper q.1, h⟩).re else (x.2 ⟨toUpper q.1, h⟩).im
    have hψ : Measurable ψ := by
      rw [measurable_pi_iff]
      intro q
      simp only [ψ]
      split_ifs
      · exact measurable_fst
      · exact Complex.measurable_re.comp ((measurable_pi_apply _).comp measurable_snd)
      · exact Complex.measurable_im.comp ((measurable_pi_apply _).comp measurable_snd)
    have hcomp := him_rest.comp measurable_id hψ
    refine hcomp.congr (.of_forall fun ω ↦ by simp [hermCoord_def, not_le.mpr hgt])
      (.of_forall fun ω ↦ ?_)
    ext ⟨q, hqp⟩
    simp only [Function.comp_def, ψ]
    split_ifs with hu hle
    · have hq_swap : q = (p.2, p.1) := by
        by_cases hql : q.1 ≤ q.2
        · have := congr_arg Subtype.val hu
          simpa [toUpper, hql, hu₀_eq] using this
        · have h1 : (q.2, q.1) = (p.2, p.1) := by
            have := congr_arg Subtype.val hu
            simpa [toUpper, hql, hu₀_eq] using this
          exact (hqp (Prod.ext (congr_arg Prod.snd h1) (congr_arg Prod.fst h1))).elim
      subst hq_swap
      simp [hermCoord_def, hgt.le]
    · rw [hcoord_of_upper q ω, ite_eq_left hle]
    · rw [hcoord_of_upper q ω, ite_eq_right hle]

/-- Helper: product-space independence `IndepFun (X ∘ fst) (fun ωg ↦ (restCoords, g p))`. -/
theorem indepFun_coord_fst_rest_snd {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    {P : Measure Ω} [IsProbabilityMeasure P] {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hC : IsComplexHermitianEnsemble H P)
    (u : ℝ) (p : Fin N × Fin N) :
    IndepFun (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ hermCoord (H ωg.1) p)
      (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ (restCoords H P u p ωg, ωg.2 p))
      (P.prod (gaussianMatrixMeasure N)) := by
  obtain ⟨_, _, _, _, hmeas, _, _, _, _, _, _⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have hindH := indepFun_hermCoord_rest hW hC p
  have hpair : IndepFun (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ hermCoord (H ωg.1) p)
      (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        ((fun q : {q : Fin N × Fin N // q ≠ p} ↦ hermCoord (H ωg.1) q.1), ωg.2))
      (P.prod (gaussianMatrixMeasure N)) := by
    have hX_meas : Measurable (fun ω ↦ hermCoord (H ω) p) := measurable_hermCoord hmeas p
    have hR_meas : Measurable (fun ω (q : {q : Fin N × Fin N // q ≠ p}) ↦ hermCoord (H ω) q.1) :=
      measurable_pi_iff.mpr fun q ↦ measurable_hermCoord hmeas q.1
    have hX_fst : Measurable (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ hermCoord (H ωg.1) p) :=
      hX_meas.comp measurable_fst
    have hR_snd : Measurable (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        ((fun q : {q : Fin N × Fin N // q ≠ p} ↦ hermCoord (H ωg.1) q.1), ωg.2)) :=
      (hR_meas.comp measurable_fst).prodMk measurable_snd
    rw [indepFun_iff_map_prod_eq_prod_map_map hX_fst.aemeasurable hR_snd.aemeasurable]
    have hmap1 : (P.prod (gaussianMatrixMeasure N)).map
        (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ hermCoord (H ωg.1) p) =
        P.map (fun ω ↦ hermCoord (H ω) p) := by
      change (P.prod (gaussianMatrixMeasure N)).map
          ((fun ω ↦ hermCoord (H ω) p) ∘ Prod.fst) = _
      rw [← Measure.map_map hX_meas measurable_fst, Measure.map_fst_prod]
      simp
    have hmap2 : (P.prod (gaussianMatrixMeasure N)).map
        (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
          ((fun q : {q : Fin N × Fin N // q ≠ p} ↦ hermCoord (H ωg.1) q.1), ωg.2)) =
        (P.map (fun ω (q : {q : Fin N × Fin N // q ≠ p}) ↦ hermCoord (H ω) q.1)).prod
          (gaussianMatrixMeasure N) := by
      have h1 := (Measure.map_prod_map P (gaussianMatrixMeasure N) hR_meas measurable_id).symm
      rw [Measure.map_id] at h1
      exact h1
    have hmap3 : (P.prod (gaussianMatrixMeasure N)).map
        (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
          (hermCoord (H ωg.1) p,
            ((fun q : {q : Fin N × Fin N // q ≠ p} ↦ hermCoord (H ωg.1) q.1), ωg.2))) =
        ((P.map (fun ω ↦ (hermCoord (H ω) p,
          fun q : {q : Fin N × Fin N // q ≠ p} ↦ hermCoord (H ω) q.1))).prod
            (gaussianMatrixMeasure N)).map MeasurableEquiv.prodAssoc := by
      have hprod := Measure.map_prod_map P (gaussianMatrixMeasure N)
        (hX_meas.prodMk hR_meas) measurable_id
      rw [Measure.map_id] at hprod
      rw [hprod, Measure.map_map MeasurableEquiv.prodAssoc.measurable
        ((hX_meas.prodMk hR_meas).prodMap measurable_id)]
      rfl
    rw [hmap1, hmap2, hmap3,
      hindH.map_prod_eq_prod_map_map hX_meas.aemeasurable hR_meas.aemeasurable,
      Measure.prodAssoc_prod]
  let ψ : ({q : Fin N × Fin N // q ≠ p} → ℝ) × (Fin N × Fin N → ℝ) →
      (Fin N × Fin N → ℝ) × ℝ := fun rg ↦
    (fun q ↦ if h : q = p then 0
      else interpCoeff H P u q.1 q.2 * rg.1 ⟨q, h⟩ + u * gueScale N q * rg.2 q,
     rg.2 p)
  have hψ : Measurable ψ := by
    refine (measurable_pi_iff.mpr fun q ↦ ?_).prodMk ((measurable_pi_apply p).comp measurable_snd)
    split_ifs with h
    · exact measurable_const
    · exact (measurable_const.mul
        ((measurable_pi_apply (⟨q, h⟩ : {q : Fin N × Fin N // q ≠ p})).comp measurable_fst)).add
        (measurable_const.mul ((measurable_pi_apply q).comp measurable_snd))
  refine (hpair.comp measurable_id hψ).congr (.of_forall fun _ ↦ rfl) (.of_forall fun ωg ↦ ?_)
  refine Prod.ext (funext fun q ↦ ?_) rfl
  simp only [Function.comp_def, ψ, restCoords_def]
  split_ifs <;> rfl

/-- Product-space independence `IndepFun (g p ∘ snd) (fun ωg ↦ (restCoords, X_p))`. -/
theorem indepFun_gauss_snd_rest_fst {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    {P : Measure Ω} [IsProbabilityMeasure P] {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (u : ℝ) (p : Fin N × Fin N) :
    IndepFun (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ ωg.2 p)
      (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ (restCoords H P u p ωg, hermCoord (H ωg.1) p))
      (P.prod (gaussianMatrixMeasure N)) := by
  obtain ⟨_, _, _, _, hmeas, _, _, _, _, _, _⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have hindG : IndepFun (fun g : Fin N × Fin N → ℝ ↦ g p)
      (fun g (q : {q : Fin N × Fin N // q ≠ p}) ↦ g q.1) (gaussianMatrixMeasure N) := by
    have hdisj : Disjoint ({p} : Finset (Fin N × Fin N)) (Finset.univ.erase p) :=
      Finset.disjoint_singleton_left.mpr (Finset.notMem_erase p _)
    have h1 := (iIndepFun_eval_gaussianMatrixMeasure N).indepFun_finset ({p})
      (Finset.univ.erase p) hdisj (fun q ↦ measurable_pi_apply q)
    have h1' : IndepFun (fun g : Fin N × Fin N → ℝ ↦ g p)
        (fun g (q : Finset.univ.erase p) ↦ g q.1) (gaussianMatrixMeasure N) := by
      have hc := h1.comp (measurable_pi_apply ⟨p, Finset.mem_singleton_self p⟩) measurable_id
      simpa [Function.comp_def] using hc
    let φ : ((Finset.univ.erase p) → ℝ) → ({q : Fin N × Fin N // q ≠ p} → ℝ) :=
      fun x q ↦ x ⟨q.1, Finset.mem_erase.mpr ⟨q.2, Finset.mem_univ _⟩⟩
    have hφ : Measurable φ := measurable_pi_iff.mpr fun q ↦ measurable_pi_apply _
    simpa [Function.comp_def, φ] using h1'.comp measurable_id hφ
  have hgp_meas : Measurable (fun g : Fin N × Fin N → ℝ ↦ g p) := measurable_pi_apply p
  have hgR_meas : Measurable (fun g : Fin N × Fin N → ℝ ↦
      fun q : {q : Fin N × Fin N // q ≠ p} ↦ g q.1) :=
    measurable_pi_iff.mpr fun q ↦ measurable_pi_apply q.1
  have hH_meas : Measurable (fun ω ↦ hermCoord (H ω)) :=
    measurable_pi_iff.mpr fun q ↦ measurable_hermCoord hmeas q
  have hpair : IndepFun (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ ωg.2 p)
      (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        (hermCoord (H ωg.1), fun q : {q : Fin N × Fin N // q ≠ p} ↦ ωg.2 q.1))
      (P.prod (gaussianMatrixMeasure N)) := by
    have hgp_snd : Measurable (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ ωg.2 p) :=
      hgp_meas.comp measurable_snd
    have hHR_meas : Measurable (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        (hermCoord (H ωg.1), fun q : {q : Fin N × Fin N // q ≠ p} ↦ ωg.2 q.1)) :=
      (hH_meas.comp measurable_fst).prodMk (hgR_meas.comp measurable_snd)
    rw [indepFun_iff_map_prod_eq_prod_map_map hgp_snd.aemeasurable hHR_meas.aemeasurable]
    have hmap1 : (P.prod (gaussianMatrixMeasure N)).map
        (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ ωg.2 p) =
        (gaussianMatrixMeasure N).map (fun g ↦ g p) := by
      change (P.prod (gaussianMatrixMeasure N)).map ((fun g : Fin N × Fin N → ℝ ↦ g p) ∘ Prod.snd) =
        _
      rw [← Measure.map_map hgp_meas measurable_snd, Measure.map_snd_prod]
      simp
    have hmap2 : (P.prod (gaussianMatrixMeasure N)).map
        (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
          (hermCoord (H ωg.1), fun q : {q : Fin N × Fin N // q ≠ p} ↦ ωg.2 q.1)) =
        (P.map (fun ω ↦ hermCoord (H ω))).prod
          ((gaussianMatrixMeasure N).map (fun g (q : {q : Fin N × Fin N // q ≠ p}) ↦ g q.1)) := by
      exact (Measure.map_prod_map P (gaussianMatrixMeasure N) hH_meas hgR_meas).symm
    let e : (Fin N × Fin N → ℝ) × (ℝ × ({q : Fin N × Fin N // q ≠ p} → ℝ)) ≃ᵐ
        ℝ × ((Fin N × Fin N → ℝ) × ({q : Fin N × Fin N // q ≠ p} → ℝ)) :=
      (MeasurableEquiv.prodAssoc.symm.trans
        (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _))).trans
        MeasurableEquiv.prodAssoc
    have hmap3 : (P.prod (gaussianMatrixMeasure N)).map
        (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
          (ωg.2 p, (hermCoord (H ωg.1), fun q : {q : Fin N × Fin N // q ≠ p} ↦ ωg.2 q.1))) =
        ((P.map (fun ω ↦ hermCoord (H ω))).prod
          ((gaussianMatrixMeasure N).map
            (fun g ↦ (g p, fun q : {q : Fin N × Fin N // q ≠ p} ↦ g q.1)))).map e := by
      have hprod := Measure.map_prod_map P (gaussianMatrixMeasure N) hH_meas
        (hgp_meas.prodMk hgR_meas)
      rw [hprod, Measure.map_map e.measurable (hH_meas.prodMap (hgp_meas.prodMk hgR_meas))]
      rfl
    rw [hmap1, hmap2, hmap3,
      hindG.map_prod_eq_prod_map_map hgp_meas.aemeasurable hgR_meas.aemeasurable]
    set μ₁ := P.map (fun ω ↦ hermCoord (H ω))
    set μ₂ := (gaussianMatrixMeasure N).map (fun g : Fin N × Fin N → ℝ ↦ g p)
    set μ₃ := (gaussianMatrixMeasure N).map (fun g (q : {q : Fin N × Fin N // q ≠ p}) ↦ g q.1)
    have hμ₁ : IsProbabilityMeasure μ₁ :=
      (Measure.isProbabilityMeasure_map_iff hH_meas.aemeasurable).mpr inferInstance
    have hμ₂ : IsProbabilityMeasure μ₂ :=
      (Measure.isProbabilityMeasure_map_iff hgp_meas.aemeasurable).mpr inferInstance
    have hμ₃ : IsProbabilityMeasure μ₃ :=
      (Measure.isProbabilityMeasure_map_iff hgR_meas.aemeasurable).mpr inferInstance
    have hassoc_symm : (μ₁.prod (μ₂.prod μ₃)).map MeasurableEquiv.prodAssoc.symm =
        (μ₁.prod μ₂).prod μ₃ := by
      rw [← Measure.prodAssoc_prod,
        Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
          MeasurableEquiv.prodAssoc.measurable]
      simp
    have he_eq : (e : _ → _) =
        (MeasurableEquiv.prodAssoc : _ → _) ∘
          (Prod.map (MeasurableEquiv.prodComm : _ → _) id ∘
            (MeasurableEquiv.prodAssoc.symm : _ → _)) := rfl
    rw [he_eq, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable
        ((MeasurableEquiv.prodComm.measurable.prodMap measurable_id).comp
          MeasurableEquiv.prodAssoc.symm.measurable),
      ← Measure.map_map (MeasurableEquiv.prodComm.measurable.prodMap measurable_id)
        MeasurableEquiv.prodAssoc.symm.measurable,
      hassoc_symm, ← Measure.map_prod_map (μ₁.prod μ₂) μ₃ MeasurableEquiv.prodComm.measurable
        measurable_id]
    change (((μ₁.prod μ₂).map Prod.swap).prod (μ₃.map id)).map MeasurableEquiv.prodAssoc =
      μ₂.prod (μ₁.prod μ₃)
    rw [Measure.prod_swap, Measure.map_id, Measure.prodAssoc_prod]
  let ψ : (Fin N × Fin N → ℝ) × ({q : Fin N × Fin N // q ≠ p} → ℝ) →
      (Fin N × Fin N → ℝ) × ℝ := fun hr ↦
    (fun q ↦ if h : q = p then 0
      else interpCoeff H P u q.1 q.2 * hr.1 q + u * gueScale N q * hr.2 ⟨q, h⟩,
     hr.1 p)
  have hψ : Measurable ψ := by
    refine (measurable_pi_iff.mpr fun q ↦ ?_).prodMk ((measurable_pi_apply p).comp measurable_fst)
    split_ifs with h
    · exact measurable_const
    · exact (measurable_const.mul ((measurable_pi_apply q).comp measurable_fst)).add
        (measurable_const.mul
          ((measurable_pi_apply (⟨q, h⟩ : {q : Fin N × Fin N // q ≠ p})).comp measurable_snd))
  refine (hpair.comp measurable_id hψ).congr (.of_forall fun _ ↦ rfl) (.of_forall fun ωg ↦ ?_)
  refine Prod.ext (funext fun q ↦ ?_) rfl
  simp only [Function.comp_def, ψ, restCoords_def]
  split_ifs <;> rfl

/-- **Exact Gaussian integration by parts** for coordinate `p`:
`E[(σ_p g_p) * f'(α_p X_p + u σ_p g_p)] = (u σ_p²) * E[f''(α_p X_p + u σ_p g_p)]`. -/
theorem integral_gaussian_coord_term_eq {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    {P : Measure Ω} [IsProbabilityMeasure P] {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (u : ℝ) (p : Fin N × Fin N)
    {z : Fin k → ℂ} (hz : ∀ r, 0 < (z r).im) :
    ∫ ωg, (gueScale N p * ωg.2 p) *
        deriv (fun s ↦ prodImStieltjes z (hermMat (restCoords H P u p ωg) + s • hermBasis p))
          (interpCoeff H P u p.1 p.2 * hermCoord (H ωg.1) p + u * gueScale N p * ωg.2 p)
        ∂(P.prod (gaussianMatrixMeasure N)) =
      (u * gueScale N p ^ 2) *
        ∫ ωg, iteratedDeriv 2
          (fun s ↦ prodImStieltjes z (hermMat (restCoords H P u p ωg) + s • hermBasis p))
          (interpCoeff H P u p.1 p.2 * hermCoord (H ωg.1) p + u * gueScale N p * ωg.2 p)
        ∂(P.prod (gaussianMatrixMeasure N)) := by
  obtain ⟨_, _, _, _, hmeas, _, _, _, _, _, _⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  set μ := P.prod (gaussianMatrixMeasure N)
  have hμ_prob : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure P _
  let Y : Ω × (Fin N × Fin N → ℝ) → ℝ := fun ωg ↦ ωg.2 p
  let Z : Ω × (Fin N × Fin N → ℝ) → (Fin N × Fin N → ℝ) × ℝ := fun ωg ↦
    (restCoords H P u p ωg, hermCoord (H ωg.1) p)
  have hY_meas : Measurable Y := (measurable_pi_apply p).comp measurable_snd
  have hZ_meas : Measurable Z :=
    (measurable_restCoords hmeas P u p).prodMk ((measurable_hermCoord hmeas p).comp measurable_fst)
  have hind : IndepFun Y Z μ := indepFun_gauss_snd_rest_fst hW u p
  have hY_law : μ.map Y = gaussianReal 0 1 := by
    have h1 : μ.map Y = (gaussianMatrixMeasure N).map (fun g : Fin N × Fin N → ℝ ↦ g p) := by
      change (P.prod (gaussianMatrixMeasure N)).map ((fun g : Fin N × Fin N → ℝ ↦ g p) ∘ Prod.snd) =
        _
      rw [← Measure.map_map (measurable_pi_apply p) measurable_snd, Measure.map_snd_prod]
      simp
    rw [h1, (hasLaw_eval_gaussianMatrixMeasure N p).map_eq]
  have hmap_pair : μ.map (fun ωg ↦ (Z ωg, Y ωg)) = (μ.map Z).prod (gaussianReal 0 1) := by
    rw [hind.symm.map_prod_eq_prod_map_map hZ_meas.aemeasurable hY_meas.aemeasurable, hY_law]
  have hZ_prob : IsProbabilityMeasure (μ.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ_meas.aemeasurable).mpr inferInstance
  set C_inv : ℝ := max 1 (∑ r : Fin k, ((z r).im)⁻¹)
  have hC_inv : 1 ≤ C_inv := le_max_left _ _
  have hinv : ∀ r : Fin k, ((z r).im)⁻¹ ≤ C_inv := fun r ↦
    (Finset.single_le_sum (fun q _ ↦ inv_nonneg.mpr (hz q).le) (Finset.mem_univ r)).trans
      (le_max_right _ _)
  set G₁ : ℝ := (k : ℝ) * (6 * C_inv ^ 4) ^ k
  set G₂ : ℝ := (k : ℝ) ^ 2 * (6 * C_inv ^ 4) ^ k
  have hbd1 : ∀ c t,
      |deriv (fun s ↦ prodImStieltjes z (hermMat c + s • hermBasis p)) t| ≤ G₁ := fun c t ↦ by
    have h1 := abs_iteratedDeriv_prod_perturbedResolventTrace_im_global_le
      (isHermitian_hermMat c) (isHermitian_hermBasis p) (l2_opNorm_hermBasis_le_one p)
      hz hC_inv hinv (m := 1) (by norm_num) t
    simpa [prodImStieltjes_add_smul, iteratedDeriv_one, G₁] using h1
  have hbd2 : ∀ c t,
      |iteratedDeriv 2 (fun s ↦ prodImStieltjes z (hermMat c + s • hermBasis p)) t| ≤ G₂ :=
    fun c t ↦ by
      have h2 := abs_iteratedDeriv_prod_perturbedResolventTrace_im_global_le
        (isHermitian_hermMat c) (isHermitian_hermBasis p) (l2_opNorm_hermBasis_le_one p)
        hz hC_inv hinv (m := 2) (by norm_num) t
      simpa [prodImStieltjes_add_smul, G₂] using h2
  let Ψ₁ : ((Fin N × Fin N → ℝ) × ℝ) × ℝ → ℝ := fun q ↦
    q.2 * deriv (fun s ↦ prodImStieltjes z (hermMat q.1.1 + s • hermBasis p))
      (interpCoeff H P u p.1 p.2 * q.1.2 + (u * gueScale N p) * q.2)
  let Ψ₂ : ((Fin N × Fin N → ℝ) × ℝ) × ℝ → ℝ := fun q ↦
    iteratedDeriv 2 (fun s ↦ prodImStieltjes z (hermMat q.1.1 + s • hermBasis p))
      (interpCoeff H P u p.1 p.2 * q.1.2 + (u * gueScale N p) * q.2)
  have hΨ₁_cont : Continuous Ψ₁ := by
    have hc1 : Continuous (fun q : (Fin N × Fin N → ℝ) × ℝ ↦
        deriv (fun s ↦ prodImStieltjes z (hermMat q.1 + s • hermBasis p)) q.2) := by
      simpa only [iteratedDeriv_one] using
        continuous_iteratedDeriv_prodImStieltjes (isHermitian_hermBasis p) (fun r ↦ (hz r).ne') 1
    have harg : Continuous (fun q : ((Fin N × Fin N → ℝ) × ℝ) × ℝ ↦
        (q.1.1, interpCoeff H P u p.1 p.2 * q.1.2 + (u * gueScale N p) * q.2)) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_const.mul (continuous_snd.comp continuous_fst)).add
          (continuous_const.mul continuous_snd))
    exact continuous_snd.mul (hc1.comp harg)
  have hΨ₂_cont : Continuous Ψ₂ := by
    have hc2 := continuous_iteratedDeriv_prodImStieltjes (isHermitian_hermBasis p)
      (fun r ↦ (hz r).ne') 2
    have harg : Continuous (fun q : ((Fin N × Fin N → ℝ) × ℝ) × ℝ ↦
        (q.1.1, interpCoeff H P u p.1 p.2 * q.1.2 + (u * gueScale N p) * q.2)) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_const.mul (continuous_snd.comp continuous_fst)).add
          (continuous_const.mul continuous_snd))
    exact hc2.comp harg
  have hΨ₁_int : Integrable Ψ₁ ((μ.map Z).prod (gaussianReal 0 1)) := by
    refine (((integrable_abs_gaussianReal 0 1).const_mul G₁).comp_snd (μ.map Z)).mono'
      hΨ₁_cont.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hbd1 _ _) (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hΨ₂_int : Integrable Ψ₂ ((μ.map Z).prod (gaussianReal 0 1)) := by
    refine (integrable_const G₂).mono' hΨ₂_cont.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    simpa [Real.norm_eq_abs] using hbd2 _ _
  have hLHS : ∫ ωg, (gueScale N p * ωg.2 p) *
        deriv (fun s ↦ prodImStieltjes z (hermMat (restCoords H P u p ωg) + s • hermBasis p))
          (interpCoeff H P u p.1 p.2 * hermCoord (H ωg.1) p + u * gueScale N p * ωg.2 p) ∂μ =
      gueScale N p * ∫ q, Ψ₁ q ∂((μ.map Z).prod (gaussianReal 0 1)) := by
    have hpull : ∫ q, Ψ₁ q ∂((μ.map Z).prod (gaussianReal 0 1)) =
        ∫ ωg, Ψ₁ (Z ωg, Y ωg) ∂μ := by
      rw [← hmap_pair, integral_map (hZ_meas.prodMk hY_meas).aemeasurable
        (by rw [hmap_pair]; exact hΨ₁_cont.aestronglyMeasurable)]
    rw [hpull, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ωg ↦ ?_)
    dsimp only [Ψ₁, Z, Y]; ring
  have hRHS : ∫ ωg, iteratedDeriv 2
        (fun s ↦ prodImStieltjes z (hermMat (restCoords H P u p ωg) + s • hermBasis p))
        (interpCoeff H P u p.1 p.2 * hermCoord (H ωg.1) p + u * gueScale N p * ωg.2 p) ∂μ =
      ∫ q, Ψ₂ q ∂((μ.map Z).prod (gaussianReal 0 1)) := by
    rw [← hmap_pair, integral_map (hZ_meas.prodMk hY_meas).aemeasurable
      (by rw [hmap_pair]; exact hΨ₂_cont.aestronglyMeasurable)]
  rw [hLHS, hRHS, integral_prod Ψ₁ hΨ₁_int, integral_prod Ψ₂ hΨ₂_int]
  have hinner : ∀ w : (Fin N × Fin N → ℝ) × ℝ,
      ∫ y, Ψ₁ (w, y) ∂(gaussianReal 0 1) =
        (u * gueScale N p) * ∫ y, Ψ₂ (w, y) ∂(gaussianReal 0 1) := by
    intro ⟨c, x⟩
    let f : ℝ → ℝ := fun t ↦ deriv (fun s ↦ prodImStieltjes z (hermMat c + s • hermBasis p)) t
    have hf_cd : ContDiff ℝ 1 f := by
      have hcd2_finset : ∀ s : Finset (Fin k),
          ContDiff ℝ 2 (fun t ↦ ∏ r ∈ s,
            (Matrix.perturbedResolventTrace (hermMat c) (hermBasis p) (z r) t).im) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using contDiff_const
        | @insert a s' ha ih =>
          have hfun : (fun s ↦ ∏ r ∈ insert a s',
              (Matrix.perturbedResolventTrace (hermMat c) (hermBasis p) (z r) s).im) =
              fun s ↦ (Matrix.perturbedResolventTrace (hermMat c) (hermBasis p) (z a) s).im *
                ∏ r ∈ s', (Matrix.perturbedResolventTrace (hermMat c) (hermBasis p) (z r) s).im :=
            funext fun s ↦ Finset.prod_insert ha
          rw [hfun]
          exact ((Matrix.contDiff_perturbedResolventTrace_im (isHermitian_hermMat c)
            (isHermitian_hermBasis p) (hz a).ne').of_le (WithTop.coe_le_coe.mpr le_top)).mul ih
      have hcd2 : ContDiff ℝ 2 (fun s : ℝ ↦ prodImStieltjes z (hermMat c + s • hermBasis p)) := by
        simpa only [prodImStieltjes_add_smul] using hcd2_finset Finset.univ
      exact ((contDiff_succ_iff_deriv (n := 1)).mp hcd2).2.2
    have hderiv_f : ∀ t, deriv f t =
        iteratedDeriv 2 (fun s ↦ prodImStieltjes z (hermMat c + s • hermBasis p)) t := fun t ↦ by
      simp [f, iteratedDeriv_succ, iteratedDeriv_zero]
    have hibp := TauCeti.Probability.integral_mul_comp_affine_gaussianReal (f := f) (A := G₁)
      (B := G₂) hf_cd (hbd1 c) (fun t ↦ by rw [hderiv_f]; exact hbd2 c t)
      (interpCoeff H P u p.1 p.2 * x) (u * gueScale N p)
    simpa only [Ψ₁, Ψ₂, f, hderiv_f] using hibp
  simp_rw [hinner, integral_const_mul]
  ring

end IndependenceAndGaussianIBP

end ProbabilityTheory

end
