module

public import PaperLib.Analysis.Fourier.NazarovJaming.LatticeOverlap
public import PaperLib.Analysis.Fourier.NazarovJaming.TuranMultiD
public import TauCeti.Analysis.Fourier.LpSpace

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Higher-Dimensional Measure-Product Nazarov–Jaming Uncertainty Principle

This module combines the multidimensional Turán `L²` inequality (`TuranMultiD`) and the
lattice-overlap shearing lemma (`LatticeOverlap`) via the periodized Zak transform to prove the
measure-product branch of the higher-dimensional Nazarov–Jaming uncertainty principle (Nazarov 1993;
Jaming 2007) under standard Lean axioms, together with its one-dimensional specialization on `ℝ`.

## Main declarations

* `PaperLib.nazarov_jaming_one_sided_euclidean`: one-sided measure-product Nazarov–Jaming bound
  on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) for functions with `𝓕 f` supported almost everywhere
  in `B`.
* `PaperLib.nazarov_jaming_measure_product`: two-sided measure-product Nazarov–Jaming bound on
  `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`).

* `\label{thm:nazarov-jaming-one-sided-euclidean}`: `PaperLib.nazarov_jaming_one_sided_euclidean`.
* `\label{thm:nazarov-jaming-measure-product}`: `PaperLib.nazarov_jaming_measure_product`.

## References

* F. L. Nazarov, *Local estimates for exponential polynomials and their applications to inequalities
  of the uncertainty principle type*, Algebra i Analiz **5** (1993), no. 4, 3–66; English transl.
  in St. Petersburg Math. J. **5** (1994), no. 4, 663–717.
* P. Jaming, *Nazarov's uncertainty principles in higher dimension*, J. Approx. Theory **149**
  (2007), no. 1, 30–41, DOI `10.1016/j.jat.2007.04.005`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal FourierTransform InnerProductSpace Matrix Topology

namespace PaperLib

open NazarovJaming

/-! ### Section 1: Explicit coordinate inverse Fourier transform -/

section CoordinateFourier

/-- Coordinate-space inverse Fourier integral on `Fin d → ℝ`. -/
private def fourierInvPi {d : ℕ} (h : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∫ ξ : Fin d → ℝ,
    Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) * h ξ

/-- Equivalence between `fourierInvPi` and `𝓕⁻` on `EuclideanSpace ℝ (Fin d)`. -/
private lemma fourierInvPi_eq_fourierInv_euclidean {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (𝓕⁻ h) x = fourierInvPi (fun ξ ↦ h (WithLp.toLp 2 ξ)) (WithLp.ofLp x) := by
  rw [Real.fourierInv_eq']
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      volume volume := PiLp.volume_preserving_toLp (Fin d)
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv.symm.toHomeomorph
      |>.measurableEmbedding
  rw [← hmp.integral_comp hemb]
  unfold fourierInvPi
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 2
  have hinner : ⟪WithLp.toLp 2 ξ, x⟫_ℝ = ∑ i : Fin d, (WithLp.ofLp x) i * ξ i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [RCLike.inner_apply]
  rw [hinner]
  push_cast
  ring

/-- `L²` Plancherel identity for `fourierInvPi` on `L¹ ∩ L²`. -/
private lemma integral_norm_sq_fourierInvPi {d : ℕ} {h : (Fin d → ℝ) → ℂ}
    (hh₁ : Integrable h) (hh₂ : MemLp h 2) :
    ∫ x : Fin d → ℝ, ‖fourierInvPi h x‖ ^ 2 = ∫ ξ : Fin d → ℝ, ‖h ξ‖ ^ 2 := by
  let e := WithLp.toLp 2 (V := Fin d → ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin d)
  have hemb : MeasurableEmbedding e :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv.symm.toHomeomorph
      |>.measurableEmbedding
  let hE : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦ h (WithLp.ofLp ξ)
  have hmp_symm : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
      volume volume := PiLp.volume_preserving_ofLp (Fin d)
  have hhE₁ : Integrable hE := hmp_symm.integrable_comp_of_integrable hh₁
  have hhE₂ : MemLp hE 2 := hh₂.comp_measurePreserving hmp_symm
  have hinv_ae := coeFn_fourierInv_toLp hhE₁ hhE₂
  have hnorm_eq :
      ‖(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm (hhE₂.toLp hE)‖ ^ 2 =
        ‖hhE₂.toLp hE‖ ^ 2 := by
    rw [LinearIsometryEquiv.norm_map]
  rw [norm_sq_Lp_eq_integral, norm_sq_Lp_eq_integral] at hnorm_eq
  have hlhs : ∫ x : EuclideanSpace ℝ (Fin d),
        ‖((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm (hhE₂.toLp hE)) x‖ ^ 2 =
      ∫ x : Fin d → ℝ, ‖fourierInvPi h x‖ ^ 2 := by
    have h1 : ∫ x : EuclideanSpace ℝ (Fin d),
          ‖((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm (hhE₂.toLp hE)) x‖ ^ 2 =
        ∫ x : EuclideanSpace ℝ (Fin d), ‖(𝓕⁻ hE) x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hinv_ae] with x hx
      rw [hx]
    rw [h1, ← hmp.integral_comp hemb]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [fourierInvPi_eq_fourierInv_euclidean]
  have hrhs : ∫ ξ : EuclideanSpace ℝ (Fin d), ‖(hhE₂.toLp hE) ξ‖ ^ 2 =
      ∫ ξ : Fin d → ℝ, ‖h ξ‖ ^ 2 := by
    have h1 : ∫ ξ : EuclideanSpace ℝ (Fin d), ‖(hhE₂.toLp hE) ξ‖ ^ 2 =
        ∫ ξ : EuclideanSpace ℝ (Fin d), ‖hE ξ‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hhE₂.coeFn_toLp] with ξ hξ
      rw [hξ]
    rw [h1, ← hmp.integral_comp hemb]
  rwa [hlhs, hrhs] at hnorm_eq

end CoordinateFourier

/-! ### Section 2: Zak-transform + multidimensional Turán core (normalized `volume A ≤ 1/4`) -/

section CorePi

/-- Elementary 5-line Jensen inequality via `Real.add_one_le_exp`: if `∫ t * w ≤ a * ∫ w`,
then `Real.exp (-a) * ∫ w ≤ ∫ Real.exp (-t) * w`. -/
private lemma exp_neg_mul_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w t : α → ℝ} (a : ℝ)
    (hw_nn : ∀ x, 0 ≤ w x) (hw_int : Integrable w μ)
    (htw_int : Integrable (fun x ↦ t x * w x) μ)
    (hexp_int : Integrable (fun x ↦ Real.exp (-t x) * w x) μ)
    (havg : ∫ x, t x * w x ∂μ ≤ a * ∫ x, w x ∂μ) :
    Real.exp (-a) * ∫ x, w x ∂μ ≤ ∫ x, Real.exp (-t x) * w x ∂μ := by
  have hpt : ∀ x, Real.exp (-a) * ((1 + a) * w x - t x * w x) ≤ Real.exp (-t x) * w x := by
    intro x
    have h1 : (a - t x) + 1 ≤ Real.exp (a - t x) := Real.add_one_le_exp (a - t x)
    have h2 : Real.exp (-a) * ((1 + a) - t x) ≤ Real.exp (-t x) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-a)).le
      have hexp : Real.exp (-a) * Real.exp (a - t x) = Real.exp (-t x) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (hw_nn x)
    linarith
  have hlin_int : Integrable (fun x ↦ Real.exp (-a) * ((1 + a) * w x - t x * w x)) μ :=
    ((hw_int.const_mul (1 + a)).sub htw_int).const_mul (Real.exp (-a))
  have hint := integral_mono hlin_int hexp_int hpt
  rw [integral_const_mul, integral_sub (hw_int.const_mul (1 + a)) htw_int, integral_const_mul]
    at hint
  have hge : ∫ x, w x ∂μ ≤ (1 + a) * ∫ x, w x ∂μ - ∫ x, t x * w x ∂μ := by linarith
  exact (mul_le_mul_of_nonneg_left hge (Real.exp_pos (-a)).le).trans hint

/-- Core normalized Nazarov–Jaming inequality on `Fin d → ℝ` when `volume A ≤ 1 / 4` and `B`
is bounded: proves `∫ ‖fourierInvPi h‖ ^ 2 ≤ exp (16 log 2 * (1 + δ⁻ᵈ m(B))) * ∫_{Aᶜ} ...`. -/
private lemma nazarov_jaming_core_pi {d : ℕ} (hd : 0 < d)
    {A B : Set (Fin d → ℝ)} (hA_meas : MeasurableSet A) (hB_meas : MeasurableSet B)
    (hA_vol : volume A ≤ 1 / 4)
    (hB_bdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ ξ ∈ B, ∀ i : Fin d, |ξ i| ≤ R)
    {h : (Fin d → ℝ) → ℂ} (hh_meas : Measurable h) (hh₁ : Integrable h) (hh₂ : MemLp h 2)
    (hsupp : ∀ ξ, ξ ∉ B → h ξ = 0) :
    ∫ x : Fin d → ℝ, ‖fourierInvPi h x‖ ^ 2 ≤
      Real.exp (16 * Real.log 2 * (1 + (shearDelta d)⁻¹ ^ d * (volume B).toReal)) *
        ∫ x in Aᶜ, ‖fourierInvPi h x‖ ^ 2 := by
  classical
  have hB_fin : volume B ≠ ⊤ := by
    obtain ⟨R, hR0, hBR⟩ := hB_bdd
    have hsub : B ⊆ Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-R) R := by
      intro ξ hξ i _
      exact abs_le.mp (hBR ξ hξ i)
    have hbox_lt : volume (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-R) R) < ⊤ := by
      rw [MeasureTheory.volume_pi, Measure.pi_pi]
      simp [Real.volume_Icc]
    exact ne_of_lt ((measure_mono hsub).trans_lt hbox_lt)
  -- Plancherel identity
  have hplanch : ∫ x : Fin d → ℝ, ‖fourierInvPi h x‖ ^ 2 = ∫ ξ : Fin d → ℝ, ‖h ξ‖ ^ 2 :=
    integral_norm_sq_fourierInvPi hh₁ hh₂
  have hw_meas : Measurable (fun ζ : Fin d → ℝ ↦ ‖h ζ‖ₑ ^ 2) :=
    (hh_meas.eNorm).pow_const 2
  have hw_fin : ∫⁻ ζ : Fin d → ℝ, ‖h ζ‖ₑ ^ 2 ≠ ⊤ := by
    have hlt := hh₂.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hh₂.aestronglyMeasurable, ENNReal.toReal_ofNat] at hlt
    have hlt2 : ∫⁻ ζ : Fin d → ℝ, ‖h ζ‖ₑ ^ (2 : ℝ) < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
      exact lt_irrefl ⊤ hlt
    have heq : (fun ζ : Fin d → ℝ ↦ ‖h ζ‖ₑ ^ 2) = fun ζ ↦ ‖h ζ‖ₑ ^ (2 : ℝ) := by
      ext ζ; exact (ENNReal.rpow_natCast _ 2).symm
    rw [heq]
    exact hlt2.ne
  -- Choose good shear matrix M ∈ shearBox d
  obtain ⟨M, hM_box, hM_avg⟩ := exists_good_shear_matrix hd hB_meas hB_fin hw_meas hw_fin
  let Mmat : Matrix (Fin d) (Fin d) ℝ := Matrix.of M
  have hdet_bds := det_bounds_of_mem_shearBox hd (M := Mmat) hM_box
  have hdet_pos : 0 < Matrix.det Mmat := by linarith [hdet_bds.1]
  have hdet_ne : Matrix.det Mmat ≠ 0 := hdet_pos.ne'
  -- Build invertible linear equivalences eA = toLin' Mᵀ and eAT = toLin' M
  have hdetT_ne : Matrix.det Mmatᵀ ≠ 0 := by
    rwa [Matrix.det_transpose]
  let eAT : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' Mmat) (Matrix.toLin' Mmat⁻¹)
      (by rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne),
            Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne),
            Matrix.toLin'_one])
  let eA : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' Mmatᵀ) (Matrix.toLin' Mmatᵀ⁻¹)
      (by rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetT_ne),
            Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetT_ne),
            Matrix.toLin'_one])
  have heA_apply : ∀ ξ : Fin d → ℝ, eA ξ = ∑ j : Fin d, (ξ j) • M j := by
    intro ξ
    ext i
    change ((Matrix.toLin' Mmatᵀ) ξ) i = _
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Mmat, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have heA_det : LinearMap.det (eA : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = Matrix.det Mmat := by
    change LinearMap.det (Matrix.toLin' Mmatᵀ) = _
    rw [LinearMap.det_toLin', Matrix.det_transpose]
  have heAT_det : LinearMap.det (eAT : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = Matrix.det Mmat := by
    change LinearMap.det (Matrix.toLin' Mmat) = _
    rw [LinearMap.det_toLin']
  have heAT_symm_det : LinearMap.det (eAT.symm : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
      (Matrix.det Mmat)⁻¹ := by
    have hmul : LinearMap.det (eAT.symm : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) *
        LinearMap.det (eAT : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = 1 := by
      have hcomp : (eAT.symm : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)).comp
          (eAT : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = LinearMap.id := by
        ext x; simp
      rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
    rw [heAT_det] at hmul
    exact eq_inv_of_mul_eq_one_left hmul
  have hinner_adj : ∀ x ξ : Fin d → ℝ,
      ∑ i : Fin d, (x i : ℂ) * ((eA ξ) i : ℂ) = ∑ j : Fin d, ((eAT x) j : ℂ) * (ξ j : ℂ) := by
    intro x ξ
    have hreal : ∑ i : Fin d, x i * (eA ξ) i = ∑ j : Fin d, (eAT x) j * ξ j := by
      change ∑ i : Fin d, x i * ((Matrix.toLin' Mmatᵀ) ξ) i =
        ∑ j : Fin d, ((Matrix.toLin' Mmat) x) j * ξ j
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    exact_mod_cast hreal
  -- Sheared sets and functions
  let Bt : Set (Fin d → ℝ) := eA ⁻¹' B
  let At : Set (Fin d → ℝ) := eAT.symm ⁻¹' A
  let ht : (Fin d → ℝ) → ℂ := fun ξ ↦ h (eA ξ)
  let gt : (Fin d → ℝ) → ℂ := fourierInvPi ht
  have heA_cont : Continuous (eA : (Fin d → ℝ) → (Fin d → ℝ)) :=
    eA.toLinearMap.continuous_of_finiteDimensional
  have heAT_symm_cont : Continuous (eAT.symm : (Fin d → ℝ) → (Fin d → ℝ)) :=
    eAT.symm.toLinearMap.continuous_of_finiteDimensional
  have hBt_meas : MeasurableSet Bt := hB_meas.preimage heA_cont.measurable
  have hAt_meas : MeasurableSet At := hA_meas.preimage heAT_symm_cont.measurable
  have hht_meas : Measurable ht := hh_meas.comp heA_cont.measurable
  -- Volume of At ≤ 1/2
  have hAt_vol : volume At ≤ 1 / 2 := by
    have h1 := lintegral_comp_linearEquiv_volume eAT.symm (g := A.indicator (fun _ ↦ (1 : ℝ≥0∞)))
      (measurable_const.indicator hA_meas)
    have hlhs : ∫⁻ x, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (eAT.symm x) = volume At := by
      have hind : (fun x ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (eAT.symm x)) =
          At.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext x
        by_cases hx : x ∈ At
        · have hx' : eAT.symm x ∈ A := hx
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
        · have hx' : eAT.symm x ∉ A := hx
          rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
      rw [hind, lintegral_indicator hAt_meas, setLIntegral_const, one_mul]
    rw [hlhs, lintegral_indicator hA_meas, setLIntegral_const, one_mul, heAT_symm_det, inv_inv,
      abs_of_pos hdet_pos] at h1
    rw [h1]
    calc
      ENNReal.ofReal (Matrix.det Mmat) * volume A
        ≤ ENNReal.ofReal 2 * (1 / 4 : ℝ≥0∞) := by
          gcongr
          exact hdet_bds.2
      _ = 1 / 2 := by
          rw [ENNReal.ofReal_ofNat]
          have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
          rw [one_div, h4, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
            ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul, one_div]
  -- ht is L¹ and L² and supported on Bt
  have hht_supp : ∀ ξ, ξ ∉ Bt → ht ξ = 0 := fun ξ hξ ↦ hsupp (eA ξ) hξ
  have hht_int : Integrable ht := by
    refine ⟨hht_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have h1 := lintegral_comp_linearEquiv_volume eA (g := fun ζ ↦ ‖h ζ‖ₑ) hh_meas.eNorm
    rw [h1]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh₁.2
  have hht_memLp : MemLp ht 2 := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hht_meas.aestronglyMeasurable, ENNReal.toReal_ofNat]
    have h1 := lintegral_comp_linearEquiv_volume eA (g := fun ζ ↦ ‖h ζ‖ₑ ^ (2 : ℝ))
      (hh_meas.eNorm.pow_const 2)
    rw [h1]
    have hlt : ∫⁻ ζ : Fin d → ℝ, ‖h ζ‖ₑ ^ (2 : ℝ) < ⊤ := by
      have heq : (fun ζ : Fin d → ℝ ↦ ‖h ζ‖ₑ ^ (2 : ℝ)) = fun ζ ↦ ‖h ζ‖ₑ ^ 2 := by
        ext ζ; exact ENNReal.rpow_natCast _ 2
      rw [heq]; exact lt_top_iff_ne_top.mpr hw_fin
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlt.ne)
  -- Formula for gt in terms of g = fourierInvPi h
  have hgt_eq : ∀ x : Fin d → ℝ,
      gt x = (Matrix.det Mmat)⁻¹ • fourierInvPi h (eAT.symm x) := by
    intro x
    unfold gt fourierInvPi
    have hrew : ∀ ξ : Fin d → ℝ,
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) * h (eA ξ) =
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, ((eAT.symm x) i : ℂ) * ((eA ξ) i : ℂ)) * h (eA ξ) := by
      intro ξ
      rw [hinner_adj (eAT.symm x) ξ, eAT.apply_symm_apply]
    simp_rw [ht, hrew]
    have hcov := integral_comp_linearEquiv_volume eA
      (fun ζ : Fin d → ℝ ↦ Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, ((eAT.symm x) i : ℂ) * (ζ i : ℂ)) * h ζ)
    rw [hcov, heA_det, abs_inv, abs_of_pos hdet_pos]
  -- Integral of ‖ht‖² and ∫_{Atᶜ} ‖gt‖² scale by det⁻¹
  have hht_sq_eq : ∫ ξ : Fin d → ℝ, ‖ht ξ‖ ^ 2 =
      (Matrix.det Mmat)⁻¹ * ∫ ζ : Fin d → ℝ, ‖h ζ‖ ^ 2 := by
    have hcov := integral_comp_linearEquiv_volume eA (fun ζ : Fin d → ℝ ↦ ‖h ζ‖ ^ 2)
    simpa [ht, heA_det, abs_inv, abs_of_pos hdet_pos] using hcov
  have hgt_Ac_eq : ∫ x in Atᶜ, ‖gt x‖ ^ 2 =
      (Matrix.det Mmat)⁻¹ * ∫ y in Aᶜ, ‖fourierInvPi h y‖ ^ 2 := by
    rw [← integral_indicator hAt_meas.compl, ← integral_indicator hA_meas.compl]
    have hrew : ∀ x : Fin d → ℝ,
        (Atᶜ).indicator (fun x ↦ ‖gt x‖ ^ 2) x =
          ((Matrix.det Mmat)⁻¹ ^ 2) *
            (Aᶜ).indicator (fun y ↦ ‖fourierInvPi h y‖ ^ 2) (eAT.symm x) := by
      intro x
      by_cases hx : x ∈ Atᶜ
      · have hy : eAT.symm x ∈ Aᶜ := hx
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, hgt_eq x, norm_smul,
          Real.norm_eq_abs, abs_inv, abs_of_pos hdet_pos, mul_pow]
      · have hy : eAT.symm x ∉ Aᶜ := hx
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy, mul_zero]
    simp_rw [hrew]
    rw [integral_const_mul]
    have hcov := integral_comp_linearEquiv_volume eAT.symm
      ((Aᶜ).indicator fun y : Fin d → ℝ ↦ ‖fourierInvPi h y‖ ^ 2)
    rw [hcov, heAT_symm_det, inv_inv, abs_of_pos hdet_pos, smul_eq_mul]
    field_simp
  -- Boundedness of Bt yields a finite box K₀ ⊆ ℤ^d covering all translates hitting Bt
  have hBt_bdd : ∃ L : ℕ, ∀ ξ ∈ Bt, ∀ i : Fin d, |ξ i| ≤ (L : ℝ) := by
    obtain ⟨R, _, hBR⟩ := hB_bdd
    have hcont : Continuous (eA.symm : (Fin d → ℝ) → (Fin d → ℝ)) :=
      eA.symm.toLinearMap.continuous_of_finiteDimensional
    let Kbox : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-R) R
    have hK_cpt : IsCompact Kbox := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have himg_bdd : Bornology.IsBounded ((eA.symm : (Fin d → ℝ) → (Fin d → ℝ)) '' Kbox) :=
      (hK_cpt.image hcont).isBounded
    obtain ⟨C, hC⟩ := himg_bdd.subset_closedBall (0 : Fin d → ℝ)
    obtain ⟨L, hL⟩ := exists_nat_ge (max C 0)
    refine ⟨L, fun ξ hξ i ↦ ?_⟩
    have heAξ : eA ξ ∈ Kbox := fun j _ ↦ abs_le.mp (hBR (eA ξ) hξ j)
    have hmem : ξ ∈ (eA.symm : (Fin d → ℝ) → (Fin d → ℝ)) '' Kbox :=
      ⟨eA ξ, heAξ, eA.symm_apply_apply ξ⟩
    have hnorm : ‖ξ‖ ≤ C := by
      have hball := hC hmem
      rwa [Metric.mem_closedBall, dist_zero_right] at hball
    have hcoord : |ξ i| ≤ ‖ξ‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm ξ i
    exact hcoord.trans (hnorm.trans ((le_max_left C 0).trans hL))
  obtain ⟨L, hBt_L⟩ := hBt_bdd
  let K₀ : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(L + 1 : ℤ)) (L : ℤ)
  have hK₀_cover : ∀ η ∈ unitCube d, ∀ k : Fin d → ℤ,
      (η + fun i ↦ (k i : ℝ)) ∈ Bt → k ∈ K₀ := by
    intro η hη k hk
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have habs := abs_le.mp (hBt_L _ hk i)
    dsimp only [Pi.add_apply] at habs
    have hηi := mem_unitCube.mp hη i
    have hlo : (-(L + 1 : ℤ) : ℝ) < (k i : ℝ) := by
      push_cast; linarith [habs.1, hηi.2]
    have hhi : (k i : ℝ) ≤ (L : ℝ) := by linarith [habs.2, hηi.1]
    exact ⟨le_of_lt (by exact_mod_cast hlo), by exact_mod_cast hhi⟩
  -- Periodized complement E ⊆ unitCube d with volume E ≥ 1/2
  let E : Set (Fin d → ℝ) :=
    unitCube d \ ⋃ n : Fin d → ℤ, (fun x : Fin d → ℝ ↦ x + fun i ↦ (n i : ℝ)) ⁻¹' At
  have hE_meas : MeasurableSet E :=
    (measurableSet_unitCube d).diff
      (MeasurableSet.iUnion fun _ ↦ hAt_meas.preimage (measurable_id.add measurable_const))
  have hE_sub : E ⊆ unitCube d := Set.sdiff_subset
  have hE_vol : (1 / 2 : ℝ≥0∞) ≤ volume E := by
    have hdiff_le : volume (unitCube d \ E) ≤ 1 / 2 := by
      have hsub : unitCube d \ E ⊆
          ⋃ n : Fin d → ℤ, unitCube d ∩ (fun x : Fin d → ℝ ↦ x + fun i ↦ (n i : ℝ)) ⁻¹' At := by
        intro x ⟨hx1, hx2⟩
        have hxU : x ∈ ⋃ n : Fin d → ℤ, (fun x : Fin d → ℝ ↦ x + fun i ↦ (n i : ℝ)) ⁻¹' At := by
          by_contra hnot; exact hx2 ⟨hx1, hnot⟩
        rcases Set.mem_iUnion.mp hxU with ⟨n, hn⟩
        exact Set.mem_iUnion.mpr ⟨n, hx1, hn⟩
      calc
        volume (unitCube d \ E)
          ≤ volume (⋃ n : Fin d → ℤ,
              unitCube d ∩ (fun x : Fin d → ℝ ↦ x + fun i ↦ (n i : ℝ)) ⁻¹' At) :=
            measure_mono hsub
        _ ≤ ∑' n : Fin d → ℤ,
              volume (unitCube d ∩ (fun x : Fin d → ℝ ↦ x + fun i ↦ (n i : ℝ)) ⁻¹' At) :=
            measure_iUnion_le _
        _ = volume At := by
            have htile := lintegral_unitCube_tsum_translate
              (f := At.indicator (fun _ ↦ (1 : ℝ≥0∞))) (measurable_const.indicator hAt_meas)
            rw [lintegral_indicator hAt_meas, setLIntegral_const, one_mul] at htile
            have htsum_eq :
                ∫⁻ η in unitCube d, ∑' k : Fin d → ℤ,
                  At.indicator (fun _ ↦ (1 : ℝ≥0∞)) (η + fun i ↦ (k i : ℝ)) =
                ∑' k : Fin d → ℤ, ∫⁻ η in unitCube d,
                  At.indicator (fun _ ↦ (1 : ℝ≥0∞)) (η + fun i ↦ (k i : ℝ)) :=
              lintegral_tsum fun n ↦ ((measurable_const.indicator hAt_meas).comp
                (measurable_id.add measurable_const)).aemeasurable
            rw [htile, htsum_eq]
            refine tsum_congr fun n ↦ ?_
            have hmeas_pre : MeasurableSet
                ((fun x : Fin d → ℝ ↦ x + fun i ↦ (n i : ℝ)) ⁻¹' At) :=
              hAt_meas.preimage (measurable_id.add measurable_const)
            have hind : (fun η : Fin d → ℝ ↦ At.indicator (fun _ ↦ (1 : ℝ≥0∞))
                (η + fun i ↦ (n i : ℝ))) =
                ((fun x : Fin d → ℝ ↦ x + fun i ↦ (n i : ℝ)) ⁻¹' At).indicator
                  (fun _ ↦ (1 : ℝ≥0∞)) := by
              ext η; by_cases hη : η + (fun i ↦ (n i : ℝ)) ∈ At <;> simp [hη]
            rw [hind, lintegral_indicator hmeas_pre, Measure.restrict_restrict hmeas_pre,
              setLIntegral_const, one_mul, Set.inter_comm]
        _ ≤ 1 / 2 := hAt_vol
    have hadd : volume E + volume (unitCube d \ E) = 1 := by
      rw [← measure_union disjoint_sdiff_self_right ((measurableSet_unitCube d).diff hE_meas),
        Set.union_sdiff_cancel hE_sub, volume_unitCube]
    have h1 : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
      rw [← two_mul, one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
    by_contra hlt
    rw [not_le] at hlt
    have hdiff_ne : volume (unitCube d \ E) ≠ ⊤ :=
      (hdiff_le.trans_lt (by rw [one_div]; exact ENNReal.inv_lt_top.mpr (by norm_num))).ne
    have hsum_lt : volume E + volume (unitCube d \ E) < 1 / 2 + 1 / 2 :=
      ENNReal.add_lt_add_of_lt_of_le hdiff_ne hlt hdiff_le
    rw [hadd, h1] at hsum_lt
    exact lt_irrefl 1 hsum_lt
  -- Define periodized weight W(η), count N(η), and Zak polynomial P(η, x)
  let W : (Fin d → ℝ) → ℝ := fun η ↦ ∑ k ∈ K₀, ‖ht (η + fun i ↦ (k i : ℝ))‖ ^ 2
  let N : (Fin d → ℝ) → ℕ := fun η ↦ (K₀.filter fun k ↦ (η + fun i ↦ (k i : ℝ)) ∈ Bt).card
  let P : (Fin d → ℝ) → (Fin d → ℝ) → ℂ := fun η x ↦
    ∑ k ∈ K₀, ht (η + fun i ↦ (k i : ℝ)) *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (x i : ℂ))
  -- Measurability & integrability of W, N * W
  have hW_meas : Measurable W :=
    Finset.measurable_sum K₀ fun k _ ↦
      ((hht_meas.comp (measurable_id.add measurable_const)).norm).pow_const 2
  have hW_nn : ∀ η, 0 ≤ W η := fun η ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hW_int : Integrable W (volume.restrict (unitCube d)) := by
    refine integrable_finsetSum K₀ fun k _ ↦ ?_
    have hsq : Integrable (fun ξ : Fin d → ℝ ↦ ‖ht ξ‖ ^ 2) := hht_memLp.norm.integrable_sq
    exact (hsq.comp_add_right (fun i ↦ (k i : ℝ))).integrableOn
  have hN_meas : Measurable (fun η : Fin d → ℝ ↦ (N η : ℝ)) := by
    have heq : (fun η : Fin d → ℝ ↦ (N η : ℝ)) =
        fun η ↦ ∑ k ∈ K₀, Bt.indicator (fun _ ↦ (1 : ℝ)) (η + fun i ↦ (k i : ℝ)) := by
      ext η
      dsimp only [N]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : (η + fun i ↦ (k i : ℝ)) ∈ Bt <;> simp [hk]
    rw [heq]
    exact Finset.measurable_sum K₀ fun k _ ↦
      (measurable_const.indicator hBt_meas).comp (measurable_id.add measurable_const)
  have hN_le : ∀ η, (N η : ℝ) ≤ (K₀.card : ℝ) := by
    intro η
    exact_mod_cast Finset.card_filter_le K₀ _
  have hNW_int : Integrable (fun η ↦ (N η : ℝ) * W η) (volume.restrict (unitCube d)) := by
    refine (hW_int.const_mul (K₀.card : ℝ)).mono'
      (hN_meas.mul hW_meas).aestronglyMeasurable (Eventually.of_forall fun η ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hW_nn η))]
    exact mul_le_mul_of_nonneg_right (hN_le η) (hW_nn η)
  -- Integral of W over unitCube d equals ∫ ‖ht‖²
  have hint_W : ∫ η in unitCube d, W η = ∫ ξ : Fin d → ℝ, ‖ht ξ‖ ^ 2 := by
    symm
    refine integral_eq_unitCube_sum (K₀ := K₀) hht_memLp.norm.integrable_sq fun ξ hξ ↦ ?_
    by_cases hmem : ξ ∈ Bt
    · let k : Fin d → ℤ := fun i ↦ ⌊ξ i⌋
      let η : Fin d → ℝ := ξ - fun i ↦ (k i : ℝ)
      have hη_cube : η ∈ unitCube d := mem_unitCube.mpr fun i ↦
        ⟨sub_nonneg.mpr (Int.floor_le (ξ i)),
          sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (ξ i))⟩
      have hsum : (η + fun i ↦ (k i : ℝ)) = ξ := by dsimp [η]; abel
      have hk_mem : k ∈ K₀ := hK₀_cover η hη_cube k (by rwa [hsum])
      exact (hξ k hk_mem hη_cube).elim
    · rw [hht_supp ξ hmem]; simp
  -- Average multiplicity bound on unitCube d from hM_avg
  have hNW_avg :
      ∫ η in unitCube d, (N η : ℝ) * W η ≤
        (1 + (shearDelta d)⁻¹ ^ d * (volume B).toReal) * ∫ η in unitCube d, W η := by
    let multB : (Fin d → ℝ) → ℝ≥0∞ := fun ζ ↦
      ∑' k : Fin d → ℤ, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ζ + ∑ j : Fin d, (k j : ℝ) • M j)
    let multBt : (Fin d → ℝ) → ℝ≥0∞ := fun ξ ↦
      ∑' k : Fin d → ℤ, Bt.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ξ + fun i ↦ (k i : ℝ))
    have hmult_comp : ∀ ξ : Fin d → ℝ, multBt ξ = multB (eA ξ) := by
      intro ξ
      refine tsum_congr fun k ↦ ?_
      have heq : eA (ξ + fun i ↦ (k i : ℝ)) = eA ξ + ∑ j : Fin d, (k j : ℝ) • M j := by
        rw [map_add, heA_apply (fun i ↦ (k i : ℝ))]
      by_cases h1 : (ξ + fun i ↦ (k i : ℝ)) ∈ Bt
      · have h2 : eA ξ + ∑ j : Fin d, (k j : ℝ) • M j ∈ B := by
          have h1' : eA (ξ + fun i ↦ (k i : ℝ)) ∈ B := h1
          rwa [heq] at h1'
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h2 : eA ξ + ∑ j : Fin d, (k j : ℝ) • M j ∉ B := fun hm ↦
          h1 (show eA (ξ + fun i ↦ (k i : ℝ)) ∈ B by rwa [heq])
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    have hmultB_meas : Measurable multB :=
      Measurable.tsum fun k ↦ (measurable_const.indicator hB_meas).comp
        (measurable_id.add measurable_const)
    have hcov_lhs := lintegral_comp_linearEquiv_volume eA
      (g := fun ζ ↦ ‖h ζ‖ₑ ^ 2 * multB ζ) (hw_meas.mul hmultB_meas)
    have hcov_rhs := lintegral_comp_linearEquiv_volume eA (g := fun ζ ↦ ‖h ζ‖ₑ ^ 2) hw_meas
    have hshear_lint :
        ∫⁻ ξ : Fin d → ℝ, ‖ht ξ‖ₑ ^ 2 * multBt ξ ≤
          (1 + ENNReal.ofReal ((shearDelta d)⁻¹ ^ d) * volume B) *
            ∫⁻ ξ : Fin d → ℝ, ‖ht ξ‖ₑ ^ 2 := by
      simp_rw [hmult_comp]
      change ∫⁻ ξ, ‖h (eA ξ)‖ₑ ^ 2 * multB (eA ξ) ≤ _
      rw [hcov_lhs]
      change _ ≤ (1 + ENNReal.ofReal ((shearDelta d)⁻¹ ^ d) * volume B) *
        ∫⁻ ξ, ‖h (eA ξ)‖ₑ ^ 2
      rw [hcov_rhs]
      calc
        ENNReal.ofReal |(LinearMap.det (eA : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))⁻¹| *
            ∫⁻ ζ, ‖h ζ‖ₑ ^ 2 * multB ζ
          ≤ ENNReal.ofReal |(LinearMap.det (eA : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))⁻¹| *
              ((1 + ENNReal.ofReal ((shearDelta d)⁻¹ ^ d) * volume B) *
                ∫⁻ ζ, ‖h ζ‖ₑ ^ 2) := by
            gcongr
        _ = (1 + ENNReal.ofReal ((shearDelta d)⁻¹ ^ d) * volume B) *
              (ENNReal.ofReal |(LinearMap.det (eA : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))⁻¹| *
                ∫⁻ ζ, ‖h ζ‖ₑ ^ 2) := by ring
    -- Tile LHS via lintegral_unitCube_tsum_translate
    have hmultBt_meas : Measurable multBt :=
      Measurable.tsum fun k ↦ (measurable_const.indicator hBt_meas).comp
        (measurable_id.add measurable_const)
    have htile_lhs := lintegral_unitCube_tsum_translate
      (f := fun ξ ↦ ‖ht ξ‖ₑ ^ 2 * multBt ξ) ((hht_meas.eNorm.pow_const 2).mul hmultBt_meas)
    have hmultBt_per : ∀ (η : Fin d → ℝ) (m : Fin d → ℤ),
        multBt (η + fun i ↦ (m i : ℝ)) = multBt η := by
      intro η m
      unfold multBt
      let eadd : (Fin d → ℤ) ≃ (Fin d → ℤ) := Equiv.addLeft (-m)
      rw [← eadd.tsum_eq]
      refine tsum_congr fun k ↦ ?_
      have hpt : (η + fun i ↦ (m i : ℝ)) + (fun i ↦ ((eadd k) i : ℝ)) =
          η + fun i ↦ (k i : ℝ) := by
        ext i; simp [eadd, Pi.add_apply]
      rw [hpt]
    have hmultBt_eq_N : ∀ η ∈ unitCube d, multBt η = (N η : ℝ≥0∞) := by
      intro η hη
      unfold multBt
      rw [tsum_eq_sum (s := K₀) fun k hk ↦ ?_]
      · dsimp only [N]
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hmem : (η + fun i ↦ (k i : ℝ)) ∈ Bt <;> simp [hmem]
      · exact Set.indicator_of_notMem (fun hmem ↦ hk (hK₀_cover η hη k hmem)) _
    have hsum_ht_eq_W : ∀ η ∈ unitCube d,
        (∑' m : Fin d → ℤ, ‖ht (η + fun i ↦ (m i : ℝ))‖ₑ ^ 2) = ENNReal.ofReal (W η) := by
      intro η hη
      rw [tsum_eq_sum (s := K₀) fun m hm ↦ ?_]
      · dsimp only [W]
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      · have hnot : (η + fun i ↦ (m i : ℝ)) ∉ Bt := fun hmem ↦ hm (hK₀_cover η hη m hmem)
        rw [hht_supp _ hnot]; simp
    have hlhs_eq : ∫⁻ ξ : Fin d → ℝ, ‖ht ξ‖ₑ ^ 2 * multBt ξ =
        ∫⁻ η in unitCube d, ENNReal.ofReal ((N η : ℝ) * W η) := by
      rw [htile_lhs]
      refine setLIntegral_congr_fun (measurableSet_unitCube d) fun η hη ↦ ?_
      simp_rw [hmultBt_per η, ENNReal.tsum_mul_right, hsum_ht_eq_W η hη, hmultBt_eq_N η hη,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_comm]
    have hrhs_eq : ∫⁻ ξ : Fin d → ℝ, ‖ht ξ‖ₑ ^ 2 =
        ∫⁻ η in unitCube d, ENNReal.ofReal (W η) := by
      rw [lintegral_unitCube_tsum_translate (hht_meas.eNorm.pow_const 2)]
      exact setLIntegral_congr_fun (measurableSet_unitCube d) fun η hη ↦ hsum_ht_eq_W η hη
    rw [hlhs_eq, hrhs_eq] at hshear_lint
    rw [← ofReal_integral_eq_lintegral_ofReal hNW_int
          (Eventually.of_forall fun η ↦ mul_nonneg (Nat.cast_nonneg _) (hW_nn η)),
        ← ofReal_integral_eq_lintegral_ofReal hW_int (Eventually.of_forall hW_nn)]
      at hshear_lint
    have hsd_nn : 0 ≤ (shearDelta d)⁻¹ ^ d := pow_nonneg (inv_nonneg.mpr (shearDelta_pos hd).le) d
    have hB_nn : 0 ≤ (volume B).toReal := ENNReal.toReal_nonneg
    have hcoeff_nn : 0 ≤ 1 + (shearDelta d)⁻¹ ^ d * (volume B).toReal := by positivity
    have hcoeff_eq :
        1 + ENNReal.ofReal ((shearDelta d)⁻¹ ^ d) * volume B =
          ENNReal.ofReal (1 + (shearDelta d)⁻¹ ^ d * (volume B).toReal) := by
      rw [ENNReal.ofReal_add zero_le_one (mul_nonneg hsd_nn hB_nn), ENNReal.ofReal_one,
        ENNReal.ofReal_mul hsd_nn, ENNReal.ofReal_toReal hB_fin]
    rw [hcoeff_eq, ← ENNReal.ofReal_mul hcoeff_nn] at hshear_lint
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hcoeff_nn (integral_nonneg hW_nn))).mp hshear_lint
  -- Pointwise Turán inequality on unitCube d: exp(-16 log 2 * N η) * W η ≤ ∫_{E} ‖P η x‖² dx
  have hturan_pt : ∀ η ∈ unitCube d,
      Real.exp (-(16 * Real.log 2 * (N η : ℝ))) * W η ≤ ∫ x in E, ‖P η x‖ ^ 2 := by
    intro η _
    let S : Finset (Fin d → ℤ) := K₀.filter fun k ↦ (η + fun i ↦ (k i : ℝ)) ∈ Bt
    have hP_eq : ∀ x : Fin d → ℝ,
        P η x = ∑ k ∈ S, ht (η + fun i ↦ (k i : ℝ)) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (x i : ℂ)) := by
      intro x
      dsimp only [P]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ K₀) fun k hk hnot ↦ ?_
      have hnotBt : (η + fun i ↦ (k i : ℝ)) ∉ Bt := fun hmem ↦
        hnot (Finset.mem_filter.mpr ⟨hk, hmem⟩)
      rw [hht_supp _ hnotBt, zero_mul]
    have hW_eq : W η = ∑ k ∈ S, ‖ht (η + fun i ↦ (k i : ℝ))‖ ^ 2 := by
      dsimp only [W]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ K₀) fun k hk hnot ↦ ?_
      have hnotBt : (η + fun i ↦ (k i : ℝ)) ∉ Bt := fun hmem ↦
        hnot (Finset.mem_filter.mpr ⟨hk, hmem⟩)
      rw [hht_supp _ hnotBt]; simp
    have hpars := integral_unitCube_trigPoly_sq S (fun k ↦ ht (η + fun i ↦ (k i : ℝ)))
    have hturan := turan_l2_multi_dim_of_half_le (S := S) (fun k ↦ ht (η + fun i ↦ (k i : ℝ)))
      hE_meas hE_sub hE_vol
    simp_rw [hP_eq]
    rw [hW_eq, ← hpars]
    have hpow_eq : (2 : ℝ) ^ (16 * S.card) = Real.exp (16 * Real.log 2 * (N η : ℝ)) := by
      have hcard : S.card = N η := rfl
      rw [hcard, ← Real.rpow_natCast (2 : ℝ), Real.rpow_def_of_pos zero_lt_two]
      congr 1; push_cast; ring
    rw [hpow_eq] at hturan
    have hmul :=
      mul_le_mul_of_nonneg_left hturan (Real.exp_pos (-(16 * Real.log 2 * (N η : ℝ)))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul
  -- Parseval + Tonelli: ∫_{η ∈ unitCube d} ∫_{x ∈ E} ‖P η x‖² ≤ ∫_{y ∈ Atᶜ} ‖gt y‖²
  have hP_meas : Measurable (Function.uncurry P) := by
    refine Finset.measurable_sum K₀ fun k _ ↦ ?_
    have h1 : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ ht (p.1 + fun i ↦ (k i : ℝ))) :=
      hht_meas.comp (measurable_fst.add measurable_const)
    have h2 : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (p.2 i : ℂ))) := by
      refine Complex.continuous_exp.measurable.comp (measurable_const.mul ?_)
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          ((measurable_pi_apply i).comp measurable_snd))
    exact h1.mul h2
  have hzak_lint :
      ∫⁻ η in unitCube d, (∫⁻ x in E, ‖P η x‖ₑ ^ 2) ≤ ∫⁻ y in Atᶜ, ‖gt y‖ₑ ^ 2 := by
    rw [lintegral_lintegral_swap (hP_meas.eNorm.pow_const 2).aemeasurable]
    -- For each x ∈ E, Parseval on unitCube d gives ∫⁻_{unitCube} ‖P η x‖ₑ² = ∑' n, ‖gt (x + n)‖ₑ²
    have hslice : ∀ x : Fin d → ℝ,
        ∫⁻ η in unitCube d, ‖P η x‖ₑ ^ 2 = ∑' n : Fin d → ℤ, ‖gt (x + fun i ↦ (n i : ℝ))‖ₑ ^ 2 := by
      intro x
      let Fx : (Fin d → ℝ) → ℂ := fun η ↦
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (η i : ℂ)) * P η x
      have hFx_norm : ∀ η, ‖Fx η‖ = ‖P η x‖ := by
        intro η
        dsimp only [Fx]
        rw [norm_mul]
        have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (x i : ℂ) * (η i : ℂ))‖ = 1 := by
          have harg : 2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (η i : ℂ) =
              ((2 * Real.pi * ∑ i : Fin d, x i * η i : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        rw [hexp1, one_mul]
      have hFx_memLp : MemLp Fx 2 (volume.restrict (unitCube d)) := by
        have hP_memLp : MemLp (fun η ↦ P η x) 2 (volume.restrict (unitCube d)) := by
          refine memLp_finsetSum K₀ fun k _ ↦ ?_
          have hht_shift : MemLp (fun η : Fin d → ℝ ↦ ht (η + fun i ↦ (k i : ℝ))) 2
              (volume.restrict (unitCube d)) :=
            (hht_memLp.comp_measurePreserving (measurePreserving_add_right volume _)).restrict
              (unitCube d)
          exact hht_shift.mul_const _
        refine hP_memLp.norm.mono' ?_ (Eventually.of_forall fun η ↦ le_of_eq (hFx_norm η))
        have hmeas_exp : Measurable (fun η : Fin d → ℝ ↦
            Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (η i : ℂ))) := by
          refine Complex.continuous_exp.measurable.comp (measurable_const.mul ?_)
          exact Finset.measurable_sum Finset.univ fun i _ ↦
            measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i))
        exact (hmeas_exp.mul
          (hP_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      have hpars := hasSum_sq_fourierCoeff_unitCube hFx_memLp
      -- Compute the (-n)-th Fourier coefficient of Fx: it equals gt (x + n)
      have hcoeff : ∀ n : Fin d → ℤ,
          (∫ η in unitCube d,
            Fx η * Complex.exp (-2 * Real.pi * Complex.I *
              ∑ i : Fin d, (((-n) i : ℤ) : ℂ) * (η i : ℂ))) = gt (x + fun i ↦ (n i : ℝ)) := by
        intro n
        symm
        unfold gt fourierInvPi
        let fn : (Fin d → ℝ) → ℂ := fun ξ ↦
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, ((x i + (n i : ℝ) : ℝ) : ℂ) * (ξ i : ℂ)) * ht ξ
        have hfn_int : Integrable fn := by
          refine hht_int.norm.mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
          · have hme : Measurable (fun ξ : Fin d → ℝ ↦
                Complex.exp (2 * Real.pi * Complex.I *
                  ∑ i : Fin d, ((x i + (n i : ℝ) : ℝ) : ℂ) * (ξ i : ℂ))) := by
              refine Complex.continuous_exp.measurable.comp (measurable_const.mul ?_)
              refine Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul ?_
              exact Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i)
            exact (hme.mul hht_meas).aestronglyMeasurable
          · dsimp only [fn]
            rw [norm_mul]
            have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I *
                ∑ i : Fin d, ((x i + (n i : ℝ) : ℝ) : ℂ) * (ξ i : ℂ))‖ = 1 := by
              have harg : 2 * Real.pi * Complex.I *
                  ∑ i : Fin d, ((x i + (n i : ℝ) : ℝ) : ℂ) * (ξ i : ℂ) =
                  ((2 * Real.pi * ∑ i : Fin d, (x i + (n i : ℝ)) * ξ i : ℝ) : ℂ) * Complex.I := by
                push_cast; ring
              rw [harg, Complex.norm_exp_ofReal_mul_I]
            rw [hexp1, one_mul]
        have hsum_eq := integral_eq_unitCube_sum (K₀ := K₀) hfn_int fun ξ hξ ↦ ?_
        · change ∫ ξ, fn ξ = _
          rw [hsum_eq]
          refine setIntegral_congr_fun (measurableSet_unitCube d) fun η _ ↦ ?_
          dsimp only [Fx, P, fn]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hint_one : Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, (n i : ℂ) * (k i : ℂ)) = 1 := by
            have hsum_int : (∑ i : Fin d, (n i : ℂ) * (k i : ℂ)) =
                ((∑ i : Fin d, n i * k i : ℤ) : ℂ) := by push_cast; rfl
            rw [hsum_int]
            have harg : 2 * Real.pi * Complex.I * ((∑ i : Fin d, n i * k i : ℤ) : ℂ) =
                ((∑ i : Fin d, n i * k i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by ring
            rw [harg]
            exact Complex.exp_int_mul_two_pi_mul_I _
          have hexp_eq :
              Complex.exp (2 * Real.pi * Complex.I *
                ∑ i : Fin d, ((x i + (n i : ℝ) : ℝ) : ℂ) * ((η i + (k i : ℝ) : ℝ) : ℂ)) =
              Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (η i : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (x i : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I *
                ∑ i : Fin d, (((-n) i : ℤ) : ℂ) * (η i : ℂ)) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            have hsplit :
                2 * Real.pi * Complex.I *
                  ∑ i : Fin d, ((x i + (n i : ℝ) : ℝ) : ℂ) * ((η i + (k i : ℝ) : ℝ) : ℂ) =
                (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (η i : ℂ) +
                  2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (x i : ℂ) +
                  -2 * Real.pi * Complex.I * ∑ i : Fin d, (((-n) i : ℤ) : ℂ) * (η i : ℂ)) +
                2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (k i : ℂ) := by
              simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
                Complex.ofReal_add, Complex.ofReal_intCast]
              have hsum_id :
                  ∑ i : Fin d, ((x i : ℂ) + (n i : ℂ)) * ((η i : ℂ) + (k i : ℂ)) =
                  (∑ i : Fin d, (x i : ℂ) * (η i : ℂ)) +
                  (∑ i : Fin d, (k i : ℂ) * (x i : ℂ)) +
                  (∑ i : Fin d, (n i : ℂ) * (η i : ℂ)) +
                  (∑ i : Fin d, (n i : ℂ) * (k i : ℂ)) := by
                simp_rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ ↦ by ring
              rw [hsum_id]; ring
            rw [hsplit, Complex.exp_add, hint_one, mul_one]
          rw [show (η + fun i ↦ (k i : ℝ)) = fun i ↦ η i + (k i : ℝ) from rfl, hexp_eq]
          ring
        · by_cases hmem : ξ ∈ Bt
          · let k : Fin d → ℤ := fun i ↦ ⌊ξ i⌋
            let η : Fin d → ℝ := ξ - fun i ↦ (k i : ℝ)
            have hη_cube : η ∈ unitCube d := mem_unitCube.mpr fun i ↦
              ⟨sub_nonneg.mpr (Int.floor_le (ξ i)),
                sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (ξ i))⟩
            have hsum : (η + fun i ↦ (k i : ℝ)) = ξ := by dsimp [η]; abel
            have hk_mem : k ∈ K₀ := hK₀_cover η hη_cube k (by rwa [hsum])
            exact (hξ k hk_mem hη_cube).elim
          · dsimp only [fn]; rw [hht_supp ξ hmem, mul_zero]
      -- Reindex hpars by n ↦ -n and convert to ℝ≥0∞
      have hpars_neg : HasSum (fun n : Fin d → ℤ ↦ ‖gt (x + fun i ↦ (n i : ℝ))‖ ^ 2)
          (∫ η in unitCube d, ‖P η x‖ ^ 2) := by
        have h1 := (Equiv.neg (Fin d → ℤ)).hasSum_iff.mpr hpars
        have h2 : (fun n : Fin d → ℤ ↦
            ‖∫ η in unitCube d, Fx η * Complex.exp (-2 * Real.pi * Complex.I *
              ∑ i : Fin d, (((-n) i : ℤ) : ℂ) * (η i : ℂ))‖ ^ 2) =
            fun n ↦ ‖gt (x + fun i ↦ (n i : ℝ))‖ ^ 2 := by
          ext n; rw [hcoeff n]
        have h3 : ∫ η in unitCube d, ‖Fx η‖ ^ 2 = ∫ η in unitCube d, ‖P η x‖ ^ 2 := by
          refine setIntegral_congr_fun (measurableSet_unitCube d) fun η _ ↦ by rw [hFx_norm η]
        rwa [← h2, ← h3]
      have hP_int_x : Integrable (fun η ↦ ‖P η x‖ ^ 2) (volume.restrict (unitCube d)) :=
        hFx_memLp.norm.integrable_sq.congr
          (Eventually.of_forall fun η ↦ by dsimp only; rw [hFx_norm η])
      have hlhs_ofReal :
          ∫⁻ η in unitCube d, ‖P η x‖ₑ ^ 2 = ∫⁻ η in unitCube d, ENNReal.ofReal (‖P η x‖ ^ 2) :=
        lintegral_congr fun η ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [hlhs_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal hP_int_x (Eventually.of_forall fun _ ↦ sq_nonneg _),
        ← hpars_neg.tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hpars_neg.summable]
      refine tsum_congr fun n ↦ ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp_rw [hslice]
    have hle_cube :
        ∫⁻ x in E, ∑' n : Fin d → ℤ, ‖gt (x + fun i ↦ (n i : ℝ))‖ₑ ^ 2 ≤
        ∫⁻ x in unitCube d, ∑' n : Fin d → ℤ,
          (Atᶜ).indicator (fun y ↦ ‖gt y‖ₑ ^ 2) (x + fun i ↦ (n i : ℝ)) := by
      rw [← lintegral_indicator hE_meas, ← lintegral_indicator (measurableSet_unitCube d)]
      refine lintegral_mono fun x ↦ ?_
      by_cases hxE : x ∈ E
      · rw [Set.indicator_of_mem hxE, Set.indicator_of_mem (hE_sub hxE)]
        refine tsum_le_tsum fun n ↦ ?_
        have hnotAt : (x + fun i ↦ (n i : ℝ)) ∈ Atᶜ := by
          intro hmem
          exact hxE.2 (Set.mem_iUnion.mpr ⟨n, hmem⟩)
        rw [Set.indicator_of_mem hnotAt]
      · rw [Set.indicator_of_notMem hxE]; exact zero_le
    refine hle_cube.trans_eq ?_
    have hgt_cont : Continuous gt := by
      have hgt_eq' : gt = fun x ↦ (Matrix.det Mmat)⁻¹ •
          fourierInvPi h (eAT.symm x) := funext hgt_eq
      rw [hgt_eq']
      have hcont_g : Continuous (fourierInvPi h) := by
        let hE : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦ h (WithLp.ofLp ξ)
        have hmp_symm : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
            volume volume := PiLp.volume_preserving_ofLp (Fin d)
        have hhE₁ : Integrable hE := hmp_symm.integrable_comp_of_integrable hh₁
        have heq_f : fourierInvPi h = fun x ↦ (𝓕⁻ hE) (WithLp.toLp 2 x) := by
          ext x
          rw [fourierInvPi_eq_fourierInv_euclidean]
        rw [heq_f]
        exact hhE₁.continuous_fourierInv.comp (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ)
      exact (continuous_const_smul (Matrix.det Mmat)⁻¹).comp (hcont_g.comp heAT_symm_cont)
    rw [← lintegral_unitCube_tsum_translate
      ((hgt_cont.measurable.eNorm.pow_const 2).indicator hAt_meas.compl),
      lintegral_indicator hAt_meas.compl]
  -- Convert hzak_lint to Bochner integrals and apply exp_neg_mul_integral_le
  have hgt_sq_int : Integrable (fun y : Fin d → ℝ ↦ ‖gt y‖ ^ 2) := by
    let htE : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦ ht (WithLp.ofLp ξ)
    have hmp_symm : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
        volume volume := PiLp.volume_preserving_ofLp (Fin d)
    have hhtE₁ : Integrable htE := hmp_symm.integrable_comp_of_integrable hht_int
    have hhtE₂ : MemLp htE 2 := hht_memLp.comp_measurePreserving hmp_symm
    have hinv_ae := coeFn_fourierInv_toLp hhtE₁ hhtE₂
    have hF_sq : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖(𝓕⁻ htE) y‖ ^ 2) := by
      have h1 := (Lp.memLp ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm
        (hhtE₂.toLp htE))).norm.integrable_sq
      exact h1.congr (by filter_upwards [hinv_ae] with y hy; rw [hy])
    have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
        volume volume := PiLp.volume_preserving_toLp (Fin d)
    exact (hmp.integrable_comp_of_integrable hF_sq).congr
      (Eventually.of_forall fun y ↦ by simp [gt, fourierInvPi_eq_fourierInv_euclidean, htE])
  let a : ℝ := 16 * Real.log 2 * (1 + (shearDelta d)⁻¹ ^ d * (volume B).toReal)
  let t : (Fin d → ℝ) → ℝ := fun η ↦ 16 * Real.log 2 * (N η : ℝ)
  have hlog2_nn : 0 ≤ 16 * Real.log 2 := by positivity
  have htw_int : Integrable (fun η ↦ t η * W η) (volume.restrict (unitCube d)) := by
    have heq : (fun η ↦ t η * W η) = fun η ↦ (16 * Real.log 2) * ((N η : ℝ) * W η) := by
      ext η; dsimp only [t]; ring
    rw [heq]
    exact hNW_int.const_mul _
  have hexp_int : Integrable (fun η ↦ Real.exp (-t η) * W η) (volume.restrict (unitCube d)) := by
    refine hW_int.mono' ?_ (Eventually.of_forall fun η ↦ ?_)
    · have ht_meas : Measurable t := measurable_const.mul hN_meas
      exact ((Real.continuous_exp.measurable.comp ht_meas.neg).mul hW_meas).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hW_nn η))]
      have hle1 : Real.exp (-t η) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlog2_nn (Nat.cast_nonneg _)))
      nlinarith [hW_nn η]
  have havg_t : ∫ η in unitCube d, t η * W η ≤ a * ∫ η in unitCube d, W η := by
    have heq : (fun η ↦ t η * W η) = fun η ↦ (16 * Real.log 2) * ((N η : ℝ) * W η) := by
      ext η; dsimp only [t]; ring
    rw [heq, integral_const_mul]
    have hmul := mul_le_mul_of_nonneg_left hNW_avg hlog2_nn
    simpa only [a, mul_assoc] using hmul
  have hjensen := exp_neg_mul_integral_le a hW_nn hW_int htw_int hexp_int havg_t
  have hexp_le_Atc : ∫ η in unitCube d, Real.exp (-t η) * W η ≤ ∫ y in Atᶜ, ‖gt y‖ ^ 2 := by
    have h1 : ENNReal.ofReal (∫ η in unitCube d, Real.exp (-t η) * W η) ≤
        ENNReal.ofReal (∫ y in Atᶜ, ‖gt y‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hexp_int
            (Eventually.of_forall fun η ↦ mul_nonneg (Real.exp_pos _).le (hW_nn η)),
          ofReal_integral_eq_lintegral_ofReal hgt_sq_int.integrableOn
            (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      have hstep :
          ∫⁻ η in unitCube d, ENNReal.ofReal (Real.exp (-t η) * W η) ≤
          ∫⁻ η in unitCube d, ∫⁻ x in E, ‖P η x‖ₑ ^ 2 := by
        refine setLIntegral_mono' (measurableSet_unitCube d) fun η hη ↦ ?_
        have hP_cont_x : Continuous (fun x : Fin d → ℝ ↦ ‖P η x‖ ^ 2) := by
          dsimp only [P]; fun_prop
        have hP_int_E : Integrable (fun x : Fin d → ℝ ↦ ‖P η x‖ ^ 2) (volume.restrict E) := by
          have hfinE : volume E < ⊤ :=
            (measure_mono hE_sub).trans_lt (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
          let _ : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hfinE⟩
          have hbdd : ∃ C : ℝ, ∀ x : Fin d → ℝ, ‖‖P η x‖ ^ 2‖ ≤ C := by
            refine ⟨(∑ k ∈ K₀, ‖ht (η + fun i ↦ (k i : ℝ))‖) ^ 2, fun x ↦ ?_⟩
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have hle : ‖P η x‖ ≤ ∑ k ∈ K₀, ‖ht (η + fun i ↦ (k i : ℝ))‖ := by
              refine (norm_sum_le K₀ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
              rw [norm_mul]
              have h1 : ‖Complex.exp (2 * Real.pi * Complex.I *
                  ∑ i : Fin d, (k i : ℂ) * (x i : ℂ))‖ = 1 := by
                have harg : 2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (x i : ℂ) =
                    ((2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * x i : ℝ) : ℂ) * Complex.I := by
                  push_cast; ring
                rw [harg, Complex.norm_exp_ofReal_mul_I]
              rw [h1, mul_one]
            exact pow_le_pow_left₀ (norm_nonneg _) hle 2
          obtain ⟨C, hC⟩ := hbdd
          exact Integrable.of_bound hP_cont_x.aestronglyMeasurable C
            (Eventually.of_forall fun x ↦ hC x)
        calc
          ENNReal.ofReal (Real.exp (-t η) * W η)
            ≤ ENNReal.ofReal (∫ x in E, ‖P η x‖ ^ 2) := ENNReal.ofReal_le_ofReal (hturan_pt η hη)
          _ = ∫⁻ x in E, ENNReal.ofReal (‖P η x‖ ^ 2) :=
            ofReal_integral_eq_lintegral_ofReal hP_int_E (Eventually.of_forall fun _ ↦ sq_nonneg _)
          _ = ∫⁻ x in E, ‖P η x‖ₑ ^ 2 :=
              lintegral_congr fun x ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      refine hstep.trans (hzak_lint.trans_eq ?_)
      exact lintegral_congr fun y ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp h1
  have hmain : Real.exp (-a) * ∫ ξ : Fin d → ℝ, ‖ht ξ‖ ^ 2 ≤ ∫ y in Atᶜ, ‖gt y‖ ^ 2 := by
    rw [← hint_W]; exact hjensen.trans hexp_le_Atc
  rw [hht_sq_eq, hgt_Ac_eq] at hmain
  have hcancel :
      Real.exp (-a) * ∫ ζ : Fin d → ℝ, ‖h ζ‖ ^ 2 ≤ ∫ y in Aᶜ, ‖fourierInvPi h y‖ ^ 2 := by
    have hdet_inv_pos : 0 < (Matrix.det Mmat)⁻¹ := inv_pos.mpr hdet_pos
    nlinarith
  have hfinal := mul_le_mul_of_nonneg_left hcancel (Real.exp_pos a).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, ← hplanch] at hfinal
  exact hfinal

end CorePi

/-! ### Section 3: Scaling, unbounded-set approximation, and two-sided reduction -/

section MeasureProductTheorems

/-- Constant for the one-sided measure-product Nazarov–Jaming inequality in dimension `d ≥ 1`. -/
private def mpOneSidedConst (d : ℕ) : ℝ :=
  max (Real.exp (16 * Real.log 2)) (64 * Real.log 2 * (shearDelta d)⁻¹ ^ d)

private lemma one_le_mpOneSidedConst (d : ℕ) : 1 ≤ mpOneSidedConst d := by
  unfold mpOneSidedConst
  exact le_trans (Real.one_le_exp (by positivity)) (le_max_left _ _)

/-- Scaling reduction from `nazarov_jaming_core_pi` to arbitrary finite-measure `A` and
bounded `B` on `Fin d → ℝ`. -/
private lemma nazarov_jaming_bounded_pi {d : ℕ} (hd : 0 < d)
    {A B : Set (Fin d → ℝ)} (hA_meas : MeasurableSet A) (hB_meas : MeasurableSet B)
    (hA_fin : volume A ≠ ⊤)
    (hB_bdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ ξ ∈ B, ∀ i : Fin d, |ξ i| ≤ R)
    {h : (Fin d → ℝ) → ℂ} (hh_meas : Measurable h) (hh₁ : Integrable h) (hh₂ : MemLp h 2)
    (hsupp : ∀ ξ, ξ ∉ B → h ξ = 0) :
    ∫ x : Fin d → ℝ, ‖fourierInvPi h x‖ ^ 2 ≤
      mpOneSidedConst d * Real.exp (mpOneSidedConst d * (volume A * volume B).toReal) *
        ∫ x in Aᶜ, ‖fourierInvPi h x‖ ^ 2 := by
  by_cases hA0 : volume A = 0
  · have hrest : volume.restrict Aᶜ = volume :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by simpa using hA0))
    rw [hrest]
    have hC1 : 1 ≤ mpOneSidedConst d := one_le_mpOneSidedConst d
    have hexp1 : 1 ≤ Real.exp (mpOneSidedConst d * (volume A * volume B).toReal) :=
      Real.one_le_exp (mul_nonneg (by linarith) ENNReal.toReal_nonneg)
    have hnn : 0 ≤ ∫ x : Fin d → ℝ, ‖fourierInvPi h x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hmul1 :
        1 ≤ mpOneSidedConst d * Real.exp (mpOneSidedConst d * (volume A * volume B).toReal) := by
      nlinarith
    nlinarith
  have hA_pos : 0 < (volume A).toReal := ENNReal.toReal_pos hA0 hA_fin
  let s : ℝ := (4 * (volume A).toReal) ^ (-(1 / (d : ℝ)))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (by linarith) _
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_pow_d : s ^ d = (4 * (volume A).toReal)⁻¹ := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hexp : -(1 / (d : ℝ)) * (d : ℝ) = -1 := by field_simp
    rw [hexp, Real.rpow_neg_one]
  let es : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.ofLinearMap (s • LinearMap.id) (s⁻¹ • LinearMap.id)
      (by ext x i; simp [hs_ne]) (by ext x i; simp [hs_ne])
  let esInv : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := es.symm
  have hes_apply : ∀ ξ : Fin d → ℝ, es ξ = s • ξ := fun _ ↦ rfl
  have hesInv_apply : ∀ x : Fin d → ℝ, esInv x = s⁻¹ • x := fun _ ↦ rfl
  have hes_det : LinearMap.det (es : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = s ^ d := by
    have hlm : (es : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
        s • (LinearMap.id : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) := rfl
    rw [hlm, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]
  have hesInv_det : LinearMap.det (esInv : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = (s ^ d)⁻¹ := by
    have hlm : (esInv : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
        s⁻¹ • (LinearMap.id : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) := rfl
    rw [hlm, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun, inv_pow]
  let A' : Set (Fin d → ℝ) := esInv ⁻¹' A
  let B' : Set (Fin d → ℝ) := es ⁻¹' B
  let h' : (Fin d → ℝ) → ℂ := fun ξ ↦ h (es ξ)
  have hA'_meas : MeasurableSet A' := hA_meas.preimage (measurable_id.const_smul s⁻¹)
  have hB'_meas : MeasurableSet B' := hB_meas.preimage (measurable_id.const_smul s)
  have hA'_vol : volume A' ≤ 1 / 4 := by
    have h1 := lintegral_comp_linearEquiv_volume esInv (g := A.indicator (fun _ ↦ (1 : ℝ≥0∞)))
      (measurable_const.indicator hA_meas)
    have hlhs : ∫⁻ x, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (esInv x) = volume A' := by
      have hind : (fun x ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (esInv x)) =
          A'.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext x
        by_cases hx : x ∈ A'
        · have hx' : esInv x ∈ A := hx
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
        · have hx' : esInv x ∉ A := hx
          rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
      rw [hind, lintegral_indicator hA'_meas, setLIntegral_const, one_mul]
    rw [hlhs, lintegral_indicator hA_meas, setLIntegral_const, one_mul, hesInv_det, inv_inv,
      abs_of_pos (pow_pos hs_pos d), hs_pow_d] at h1
    rw [h1]
    nth_rw 2 [← ENNReal.ofReal_toReal hA_fin]
    rw [← ENNReal.ofReal_mul (by positivity)]
    have heq : (4 * (volume A).toReal)⁻¹ * (volume A).toReal = 1 / 4 := by
      field_simp
    rw [heq]
    have h14 : ENNReal.ofReal (1 / 4 : ℝ) = (1 / 4 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [h14]
  have hB'_vol_toReal : (volume B').toReal = 4 * (volume A * volume B).toReal := by
    have h1 := lintegral_comp_linearEquiv_volume es (g := B.indicator (fun _ ↦ (1 : ℝ≥0∞)))
      (measurable_const.indicator hB_meas)
    have hlhs : ∫⁻ ξ, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (es ξ) = volume B' := by
      have hind : (fun ξ ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (es ξ)) =
          B'.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext ξ
        by_cases hξ : ξ ∈ B'
        · have hξ' : es ξ ∈ B := hξ
          rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ']
        · have hξ' : es ξ ∉ B := hξ
          rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ']
      rw [hind, lintegral_indicator hB'_meas, setLIntegral_const, one_mul]
    rw [hlhs, lintegral_indicator hB_meas, setLIntegral_const, one_mul, hes_det, abs_inv,
      abs_of_pos (pow_pos hs_pos d), hs_pow_d, inv_inv] at h1
    rw [h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul]
    ring
  have hB'_bdd : ∃ R' : ℝ, 0 ≤ R' ∧ ∀ ξ ∈ B', ∀ i : Fin d, |ξ i| ≤ R' := by
    obtain ⟨R, hR0, hBR⟩ := hB_bdd
    refine ⟨s⁻¹ * R, by positivity, fun ξ hξ i ↦ ?_⟩
    have h1 := hBR (es ξ) hξ i
    rw [hes_apply, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs_pos] at h1
    calc
      |ξ i| = s⁻¹ * (s * |ξ i|) := by field_simp
      _ ≤ s⁻¹ * R := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hs_pos.le)
  have hh'_meas : Measurable h' := hh_meas.comp (measurable_id.const_smul s)
  have hh'_supp : ∀ ξ, ξ ∉ B' → h' ξ = 0 := fun ξ hξ ↦ hsupp (es ξ) hξ
  have hh'_int : Integrable h' := by
    refine ⟨hh'_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_comp_linearEquiv_volume es hh_meas.eNorm]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh₁.2
  have hh'_memLp : MemLp h' 2 := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hh'_meas.aestronglyMeasurable, ENNReal.toReal_ofNat]
    have h1 := lintegral_comp_linearEquiv_volume es (g := fun ζ ↦ ‖h ζ‖ₑ ^ (2 : ℝ))
      (hh_meas.eNorm.pow_const 2)
    rw [h1]
    have hlt : ∫⁻ ζ : Fin d → ℝ, ‖h ζ‖ₑ ^ (2 : ℝ) < ⊤ := by
      have h0 := hh₂.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hh₂.aestronglyMeasurable, ENNReal.toReal_ofNat] at h0
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h0
      exact lt_irrefl ⊤ h0
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlt.ne)
  have hg'_eq : ∀ x : Fin d → ℝ, fourierInvPi h' x = (s ^ d)⁻¹ • fourierInvPi h (esInv x) := by
    intro x
    unfold fourierInvPi
    have hrew : ∀ ξ : Fin d → ℝ,
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) * h (es ξ) =
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, ((esInv x) i : ℂ) * ((es ξ) i : ℂ)) * h (es ξ) := by
      intro ξ
      congr 3
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hes_apply, hesInv_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]
      have hcs : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
      field_simp [hcs]
    simp_rw [h', hrew]
    have hcov := integral_comp_linearEquiv_volume es
      (fun ζ : Fin d → ℝ ↦ Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, ((esInv x) i : ℂ) * (ζ i : ℂ)) * h ζ)
    rw [hcov, hes_det, abs_inv, abs_of_pos (pow_pos hs_pos d)]
  have hcore := nazarov_jaming_core_pi hd hA'_meas hB'_meas hA'_vol hB'_bdd
    hh'_meas hh'_int hh'_memLp hh'_supp
  have hlhs_scale : ∫ x : Fin d → ℝ, ‖fourierInvPi h' x‖ ^ 2 =
      (s ^ d)⁻¹ * ∫ y : Fin d → ℝ, ‖fourierInvPi h y‖ ^ 2 := by
    rw [integral_norm_sq_fourierInvPi hh'_int hh'_memLp, integral_norm_sq_fourierInvPi hh₁ hh₂]
    have hcov := integral_comp_linearEquiv_volume es (fun ζ : Fin d → ℝ ↦ ‖h ζ‖ ^ 2)
    simpa [h', hes_det, abs_inv, abs_of_pos (pow_pos hs_pos d)] using hcov
  have hrhs_scale : ∫ x in A'ᶜ, ‖fourierInvPi h' x‖ ^ 2 =
      (s ^ d)⁻¹ * ∫ y in Aᶜ, ‖fourierInvPi h y‖ ^ 2 := by
    rw [← integral_indicator hA'_meas.compl, ← integral_indicator hA_meas.compl]
    have hrew : ∀ x : Fin d → ℝ,
        (A'ᶜ).indicator (fun x ↦ ‖fourierInvPi h' x‖ ^ 2) x =
          ((s ^ d)⁻¹ ^ 2) * (Aᶜ).indicator (fun y ↦ ‖fourierInvPi h y‖ ^ 2) (esInv x) := by
      intro x
      by_cases hx : x ∈ A'ᶜ
      · have hy : esInv x ∈ Aᶜ := hx
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, hg'_eq x, norm_smul,
          Real.norm_eq_abs, abs_inv, abs_of_pos (pow_pos hs_pos d), mul_pow]
      · have hy : esInv x ∉ Aᶜ := hx
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy, mul_zero]
    simp_rw [hrew]
    rw [integral_const_mul, integral_comp_linearEquiv_volume esInv, hesInv_det, inv_inv,
      abs_of_pos (pow_pos hs_pos d), smul_eq_mul]
    have hsd_ne : s ^ d ≠ 0 := (pow_pos hs_pos d).ne'
    field_simp
  rw [hlhs_scale, hrhs_scale, hB'_vol_toReal] at hcore
  have hsd_inv_pos : 0 < (s ^ d)⁻¹ := inv_pos.mpr (pow_pos hs_pos d)
  have hcancel : ∫ y : Fin d → ℝ, ‖fourierInvPi h y‖ ^ 2 ≤
      Real.exp (16 * Real.log 2 * (1 + (shearDelta d)⁻¹ ^ d * (4 * (volume A * volume B).toReal))) *
        ∫ y in Aᶜ, ‖fourierInvPi h y‖ ^ 2 := by
    nlinarith
  refine hcancel.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ sq_nonneg _))
  have hsplit :
      Real.exp (16 * Real.log 2 * (1 + (shearDelta d)⁻¹ ^ d * (4 * (volume A * volume B).toReal))) =
      Real.exp (16 * Real.log 2) *
        Real.exp ((64 * Real.log 2 * (shearDelta d)⁻¹ ^ d) * (volume A * volume B).toReal) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    (le_trans (Real.exp_pos _).le (le_max_left _ _))
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg

/-- **One-sided measure-product Nazarov–Jaming inequality on `EuclideanSpace ℝ (Fin d)`** (`d ≥ 1`):
if `𝓕 f` vanishes almost everywhere outside a measurable finite-measure set `B`, then
`∫ ‖f‖ ^ 2 ≤ C * exp (C * m(A) m(B)) * ∫_{Aᶜ} ‖f‖ ^ 2`. -/
theorem nazarov_jaming_one_sided_euclidean {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {A B : Set (EuclideanSpace ℝ (Fin d))},
        MeasurableSet A → MeasurableSet B → volume A ≠ ⊤ → volume B ≠ ⊤ →
        ∀ f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume,
          (∀ᵐ ξ ∂volume, ξ ∉ B → (Lp.fourierTransformₗᵢ _ ℂ f) ξ = 0) →
          ∫ x, ‖f x‖ ^ 2 ≤
            C * Real.exp (C * (volume A * volume B).toReal) *
              ∫ x in Aᶜ, ‖f x‖ ^ 2 := by
  refine ⟨mpOneSidedConst d, one_le_mpOneSidedConst d,
    fun {A B} hA_meas hB_meas hA_fin hB_fin f hB_supp ↦ ?_⟩
  let F : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume := Lp.fourierTransformₗᵢ _ ℂ f
  let Fraw : EuclideanSpace ℝ (Fin d) → ℂ := (Lp.aestronglyMeasurable F).mk F
  have hFraw_meas : Measurable Fraw := (Lp.aestronglyMeasurable F).stronglyMeasurable_mk.measurable
  have hFraw_ae : (F : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] Fraw :=
    (Lp.aestronglyMeasurable F).ae_eq_mk
  let e := WithLp.toLp 2 (V := Fin d → ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin d)
  have hemb : MeasurableEmbedding e :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv.symm.toHomeomorph
      |>.measurableEmbedding
  let Api : Set (Fin d → ℝ) := e ⁻¹' A
  have hApi_meas : MeasurableSet Api := hA_meas.preimage hemb.measurable
  have hApi_vol : volume Api = volume A := by
    simpa [Api] using hmp.measure_preimage hA_meas.nullMeasurableSet
  -- Truncate B to bounded subsets B_n = B ∩ e '' [-n, n]^d
  let box : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦
    e '' (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-(n : ℝ)) (n : ℝ))
  let Bn : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ B ∩ box n
  have hbox_meas : ∀ n, MeasurableSet (box n) := fun n ↦
    hemb.measurableSet_image.mpr (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
  have hBn_meas : ∀ n, MeasurableSet (Bn n) := fun n ↦ hB_meas.inter (hbox_meas n)
  let hn : ℕ → EuclideanSpace ℝ (Fin d) → ℂ := fun n ↦ (Bn n).indicator Fraw
  have hhn_meas : ∀ n, Measurable (hn n) := fun n ↦ hFraw_meas.indicator (hBn_meas n)
  have hhn_memLp : ∀ n, MemLp (hn n) 2 volume := by
    intro n
    have hFraw_memLp : MemLp Fraw 2 volume := (Lp.memLp F).ae_eq hFraw_ae
    exact hFraw_memLp.indicator (hBn_meas n).nullMeasurableSet
  have hhn_int : ∀ n, Integrable (hn n) volume := by
    intro n
    have hBn_fin : volume (Bn n) ≠ ⊤ :=
      ne_of_lt ((measure_mono Set.inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hB_fin))
    have h1 : eLpNorm (hn n) 1 volume ≤
        volume (Bn n) ^ (1 / (2 : ℝ)) * eLpNorm (hn n) 2 volume := by
      rw [eLpNorm_one_eq_lintegral_eNorm (hhn_memLp n).aestronglyMeasurable]
      have hsupp_n : ∫⁻ ξ, ‖hn n ξ‖ₑ =
          ∫⁻ ξ, (Bn n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ξ * ‖hn n ξ‖ₑ := by
        refine lintegral_congr fun ξ ↦ ?_
        by_cases hξ : ξ ∈ Bn n <;> simp [hn, hξ]
      rw [hsupp_n]
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
        (f := (Bn n).indicator fun _ ↦ (1 : ℝ≥0∞)) (g := fun ξ ↦ ‖hn n ξ‖ₑ)
        (measurable_const.indicator (hBn_meas n)).aemeasurable
        (hhn_memLp n).aestronglyMeasurable.eNorm
      refine hcs.trans ?_
      gcongr
      · have hind : (fun ξ ↦ (Bn n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ξ ^ (2 : ℝ)) =
            (Bn n).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          ext ξ; by_cases hξ : ξ ∈ Bn n <;> simp [hξ]
        rw [hind, lintegral_indicator (hBn_meas n), setLIntegral_const, one_mul]
      · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (hhn_memLp n).aestronglyMeasurable, ENNReal.toReal_ofNat, one_div]
    refine ⟨(hhn_memLp n).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, ← eLpNorm_one_eq_lintegral_eNorm (hhn_memLp n).aestronglyMeasurable]
    exact lt_of_le_of_lt h1 (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hBn_fin) (hhn_memLp n).eLpNorm_lt_top)
  let fn : ℕ → Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume := fun n ↦
    (Lp.fourierTransformₗᵢ _ ℂ).symm ((hhn_memLp n).toLp (hn n))
  let K : ℝ := mpOneSidedConst d * Real.exp (mpOneSidedConst d * (volume A * volume B).toReal)
  -- For each n, apply nazarov_jaming_bounded_pi
  have hbound_n : ∀ n : ℕ, ∫ x, ‖fn n x‖ ^ 2 ≤ K * ∫ x in Aᶜ, ‖fn n x‖ ^ 2 := by
    intro n
    let Bn_pi : Set (Fin d → ℝ) := e ⁻¹' Bn n
    let hn_pi : (Fin d → ℝ) → ℂ := fun ξ ↦ hn n (e ξ)
    have hBn_pi_meas : MeasurableSet Bn_pi := (hBn_meas n).preimage hemb.measurable
    have hBn_pi_vol : volume Bn_pi ≤ volume B := by
      have heq : volume Bn_pi = volume (Bn n) := by
        simpa [Bn_pi] using hmp.measure_preimage (hBn_meas n).nullMeasurableSet
      rw [heq]; exact measure_mono Set.inter_subset_left
    have hBn_pi_bdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ ξ ∈ Bn_pi, ∀ i : Fin d, |ξ i| ≤ R := by
      refine ⟨(n : ℝ), Nat.cast_nonneg n, fun ξ hξ i ↦ ?_⟩
      rcases hξ.2 with ⟨ξ', hξ', hEq⟩
      have hEq' : ξ' = ξ := by
        have := congrArg WithLp.ofLp hEq
        simpa [e] using this
      rw [← hEq']
      exact abs_le.mpr (hξ' i trivial)
    have hhn_pi_meas : Measurable hn_pi := (hhn_meas n).comp hemb.measurable
    have hhn_pi_int : Integrable hn_pi := hmp.integrable_comp_of_integrable (hhn_int n)
    have hhn_pi_memLp : MemLp hn_pi 2 := (hhn_memLp n).comp_measurePreserving hmp
    have hhn_pi_supp : ∀ ξ, ξ ∉ Bn_pi → hn_pi ξ = 0 := fun ξ hξ ↦
      Set.indicator_of_notMem (by simpa [Bn_pi] using hξ) _
    have hpi := nazarov_jaming_bounded_pi hd hApi_meas hBn_pi_meas (hApi_vol ▸ hA_fin)
      hBn_pi_bdd hhn_pi_meas hhn_pi_int hhn_pi_memLp hhn_pi_supp
    have hfn_ae : (fn n : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] 𝓕⁻ (hn n) :=
      coeFn_fourierInv_toLp (hhn_int n) (hhn_memLp n)
    have hlhs : ∫ x, ‖fn n x‖ ^ 2 = ∫ x : Fin d → ℝ, ‖fourierInvPi hn_pi x‖ ^ 2 := by
      have h1 : ∫ x, ‖fn n x‖ ^ 2 = ∫ x, ‖(𝓕⁻ (hn n)) x‖ ^ 2 :=
        integral_congr_ae (by filter_upwards [hfn_ae] with x hx; rw [hx])
      rw [h1, ← hmp.integral_comp hemb]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [fourierInvPi_eq_fourierInv_euclidean]
    have hrhs : ∫ x in Aᶜ, ‖fn n x‖ ^ 2 = ∫ x in Apiᶜ, ‖fourierInvPi hn_pi x‖ ^ 2 := by
      have h1 : ∫ x in Aᶜ, ‖fn n x‖ ^ 2 = ∫ x in Aᶜ, ‖(𝓕⁻ (hn n)) x‖ ^ 2 :=
        setIntegral_congr_ae hA_meas.compl (by filter_upwards [hfn_ae] with x hx _; rw [hx])
      rw [h1, ← integral_indicator hA_meas.compl, ← integral_indicator hApi_meas.compl,
        ← hmp.integral_comp hemb]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ Apiᶜ
      · have hx' : e x ∈ Aᶜ := hx
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', fourierInvPi_eq_fourierInv_euclidean]
      · have hx' : e x ∉ Aᶜ := hx
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
    rw [hlhs, hrhs]
    refine hpi.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ sq_nonneg _))
    dsimp only [K]
    have hprod_le : (volume Api * volume Bn_pi).toReal ≤ (volume A * volume B).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top hA_fin hB_fin)
        (by rw [hApi_vol]; exact mul_le_mul_right hBn_pi_vol (volume A))
    have hC_nn : 0 ≤ mpOneSidedConst d := by linarith [one_le_mpOneSidedConst d]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hprod_le hC_nn)) hC_nn
  -- Show ‖fn n - f‖ → 0 as n → ∞ via dominated convergence on ‖hn n - Fraw‖²
  have htend_norm : Tendsto (fun n ↦ ‖fn n - f‖) atTop (𝓝 0) := by
    have hnorm_sq_eq : ∀ n, ‖fn n - f‖ ^ 2 = ∫ ξ, ‖hn n ξ - Fraw ξ‖ ^ 2 := by
      intro n
      have h1 : ‖fn n - f‖ = ‖(hhn_memLp n).toLp (hn n) - F‖ := by
        have hsub : fn n - f = (Lp.fourierTransformₗᵢ _ ℂ).symm
            ((hhn_memLp n).toLp (hn n) - F) := by
          simp [fn, F, map_sub]
        rw [hsub, LinearIsometryEquiv.norm_map]
      rw [h1, norm_sq_Lp_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hhn_memLp n).toLp (hn n)) F,
        (hhn_memLp n).coeFn_toLp, hFraw_ae] with ξ hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    have htend_sq : Tendsto (fun n ↦ ∫ ξ, ‖hn n ξ - Fraw ξ‖ ^ 2) atTop (𝓝 0) := by
      have hzero : ∫ _ξ : EuclideanSpace ℝ (Fin d), (0 : ℝ) = 0 := integral_zero _ _
      rw [← hzero]
      refine tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖Fraw ξ‖ ^ 2)
        (fun n ↦ ((hhn_meas n).sub hFraw_meas).norm.pow_const 2 |>.aestronglyMeasurable)
        ((Lp.memLp F).ae_eq hFraw_ae).norm.integrable_sq
        (fun n ↦ Eventually.of_forall fun ξ ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        by_cases hξ : ξ ∈ Bn n
        · simp [hn, hξ]
        · simp [hn, hξ]
      · filter_upwards [hB_supp, hFraw_ae] with ξ hξB hξeq
        by_cases hmem : ξ ∈ B
        · obtain ⟨N, hN⟩ := exists_nat_ge ‖WithLp.ofLp ξ‖
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hnN ↦ ?_
          have hbox : ξ ∈ box n := by
            refine ⟨WithLp.ofLp ξ, fun i _ ↦ ?_, rfl⟩
            have hi : |(WithLp.ofLp ξ) i| ≤ ‖WithLp.ofLp ξ‖ := by
              rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (WithLp.ofLp ξ) i
            exact abs_le.mp (hi.trans (hN.trans (by exact_mod_cast hnN)))
          simp [hn, Bn, hmem, hbox]
        · have hF0 : Fraw ξ = 0 := hξeq.symm.trans (hξB hmem)
          refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
          simp [hn, Bn, hmem, hF0]
    have htend_sq' : Tendsto (fun n ↦ ‖fn n - f‖ ^ 2) atTop (𝓝 0) := by
      simpa [hnorm_sq_eq] using htend_sq
    have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖fn n - f‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp htend_sq'
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  -- Deduce limits of LHS and RHS in hbound_n
  have htend_lhs : Tendsto (fun n ↦ ∫ x, ‖fn n x‖ ^ 2) atTop (𝓝 (∫ x, ‖f x‖ ^ 2)) := by
    simp_rw [← norm_sq_Lp_eq_integral]
    have hnorm_lim : Tendsto (fun n ↦ ‖fn n‖) atTop (𝓝 ‖f‖) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) htend_norm
      exact abs_norm_sub_norm_le (fn n) f
    exact hnorm_lim.pow 2
  have htend_rhs : Tendsto (fun n ↦ ∫ x in Aᶜ, ‖fn n x‖ ^ 2) atTop (𝓝 (∫ x in Aᶜ, ‖f x‖ ^ 2)) := by
    have hdiff_le : ∀ n, |(∫ x in Aᶜ, ‖fn n x‖ ^ 2) - ∫ x in Aᶜ, ‖f x‖ ^ 2| ≤
        ‖fn n - f‖ * (‖fn n‖ + ‖f‖) := by
      intro n
      rw [← integral_sub (Lp.memLp (fn n)).norm.integrable_sq.integrableOn
        (Lp.memLp f).norm.integrable_sq.integrableOn]
      have h1 : |∫ x in Aᶜ, (‖fn n x‖ ^ 2 - ‖f x‖ ^ 2)| ≤
          ∫ x in Aᶜ, |‖fn n x‖ ^ 2 - ‖f x‖ ^ 2| :=
        abs_integral_le_integral_abs
      refine h1.trans ?_
      have hpt : ∀ᵐ x ∂volume, |‖fn n x‖ ^ 2 - ‖f x‖ ^ 2| ≤
          ‖(fn n - f) x‖ * (‖fn n x‖ + ‖f x‖) := by
        filter_upwards [Lp.coeFn_sub (fn n) f] with x hx
        have hfac : |‖fn n x‖ ^ 2 - ‖f x‖ ^ 2| = |‖fn n x‖ - ‖f x‖| * (‖fn n x‖ + ‖f x‖) := by
          rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
            mul_comm]
        rw [hfac, hx, Pi.sub_apply]
        exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _)
          (add_nonneg (norm_nonneg _) (norm_nonneg _))
      have hint_prod : Integrable (fun x ↦ ‖(fn n - f) x‖ * (‖fn n x‖ + ‖f x‖)) volume := by
        have hsum_memLp : MemLp (fun x ↦ ‖fn n x‖ + ‖f x‖) 2 volume :=
          (Lp.memLp (fn n)).norm.add (Lp.memLp f).norm
        exact ((Lp.memLp (fn n - f)).norm).integrable_mul hsum_memLp
      have h2 : ∫ x in Aᶜ, |‖fn n x‖ ^ 2 - ‖f x‖ ^ 2| ≤
          ∫ x, ‖(fn n - f) x‖ * (‖fn n x‖ + ‖f x‖) := by
        calc
          ∫ x in Aᶜ, |‖fn n x‖ ^ 2 - ‖f x‖ ^ 2|
            ≤ ∫ x in Aᶜ, ‖(fn n - f) x‖ * (‖fn n x‖ + ‖f x‖) := by
              refine integral_mono_ae
                (((Lp.memLp (fn n)).norm.integrable_sq.sub
                  (Lp.memLp f).norm.integrable_sq).norm.integrableOn)
                hint_prod.integrableOn (ae_restrict_of_ae hpt)
          _ ≤ ∫ x, ‖(fn n - f) x‖ * (‖fn n x‖ + ‖f x‖) :=
              setIntegral_le_integral hint_prod
                (Eventually.of_forall fun x ↦ mul_nonneg (norm_nonneg _)
                  (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      refine h2.trans ?_
      -- Cauchy-Schwarz in L²
      have hcs : ∫ x, ‖(fn n - f) x‖ * (‖fn n x‖ + ‖f x‖) ≤
          (∫ x, ‖(fn n - f) x‖ ^ 2) ^ (1 / 2 : ℝ) *
            (∫ x, (‖fn n x‖ + ‖f x‖) ^ 2) ^ (1 / 2 : ℝ) := by
        have hm1 : MemLp (fun x ↦ ‖(fn n - f) x‖) (ENNReal.ofReal 2) volume := by
          simpa using (Lp.memLp (fn n - f)).norm
        have hm2 : MemLp (fun x ↦ ‖fn n x‖ + ‖f x‖) (ENNReal.ofReal 2) volume := by
          have hadd := (Lp.memLp (fn n)).norm.add (Lp.memLp f).norm
          simpa [Pi.add_def] using hadd
        have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
          (Eventually.of_forall fun x ↦ norm_nonneg ((fn n - f) x))
          (Eventually.of_forall fun x ↦ add_nonneg (norm_nonneg (fn n x)) (norm_nonneg (f x)))
          hm1 hm2
        simpa [Real.rpow_two] using hholder
      refine hcs.trans ?_
      have hfac1 : (∫ x, ‖(fn n - f) x‖ ^ 2) ^ (1 / 2 : ℝ) = ‖fn n - f‖ := by
        rw [← norm_sq_Lp_eq_integral, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
      have hfac2 : (∫ x, (‖fn n x‖ + ‖f x‖) ^ 2) ^ (1 / 2 : ℝ) ≤ ‖fn n‖ + ‖f‖ := by
        have hmink : eLpNorm (fun x ↦ ‖fn n x‖ + ‖f x‖) 2 volume ≤
            eLpNorm (fun x ↦ ‖fn n x‖) 2 volume + eLpNorm (fun x ↦ ‖f x‖) 2 volume :=
          eLpNorm_add_le (f := fun x ↦ ‖fn n x‖) (g := fun x ↦ ‖f x‖)
            (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        have htoR := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨(Lp.memLp (fn n)).norm.eLpNorm_lt_top.ne,
            (Lp.memLp f).norm.eLpNorm_lt_top.ne⟩) hmink
        rw [ENNReal.toReal_add (Lp.memLp (fn n)).norm.eLpNorm_lt_top.ne
          (Lp.memLp f).norm.eLpNorm_lt_top.ne] at htoR
        have hnorm_sum : (∫ x, (‖fn n x‖ + ‖f x‖) ^ 2) ^ (1 / 2 : ℝ) =
            (eLpNorm (fun x ↦ ‖fn n x‖ + ‖f x‖) 2 volume).toReal := by
          have hmem : MemLp (fun x ↦ ‖fn n x‖ + ‖f x‖) 2 volume :=
            (Lp.memLp (fn n)).norm.add (Lp.memLp f).norm
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
            hmem.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow]
          congr 1
          have hlint : ∫⁻ x, ‖‖fn n x‖ + ‖f x‖‖ₑ ^ (2 : ℝ) =
              ∫⁻ x, ENNReal.ofReal ((‖fn n x‖ + ‖f x‖) ^ 2) :=
            lintegral_congr fun x ↦ by
              rw [ENNReal.rpow_two, ENNReal.ofReal_pow (add_nonneg (norm_nonneg _) (norm_nonneg _)),
                Real.eNorm_eq_ofReal (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq
            (Eventually.of_forall fun _ ↦ sq_nonneg _),
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
        have hnorm1 : (eLpNorm (fun x ↦ ‖fn n x‖) 2 volume).toReal = ‖fn n‖ := by
          rw [Lp.norm_def, eLpNorm_norm]; exact Lp.aestronglyMeasurable _
        have hnorm2 : (eLpNorm (fun x ↦ ‖f x‖) 2 volume).toReal = ‖f‖ := by
          rw [Lp.norm_def, eLpNorm_norm]; exact Lp.aestronglyMeasurable _
        rw [hnorm_sum, ← hnorm1, ← hnorm2]
        exact htoR
      rw [hfac1]
      exact mul_le_mul_of_nonneg_left hfac2 (norm_nonneg _)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hdiff_le ?_)
    have hnorm_lim : Tendsto (fun n ↦ ‖fn n‖) atTop (𝓝 ‖f‖) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ abs_norm_sub_norm_le (fn n) f) htend_norm)
    simpa using htend_norm.mul (hnorm_lim.add tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto htend_lhs (htend_rhs.const_mul K) (Eventually.of_forall hbound_n)

/-- **Two-sided measure-product Nazarov–Jaming inequality on `EuclideanSpace ℝ (Fin d)`**
(`d ≥ 1`). -/
theorem nazarov_jaming_measure_product {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {A B : Set (EuclideanSpace ℝ (Fin d))},
        MeasurableSet A → MeasurableSet B → volume A ≠ ⊤ → volume B ≠ ⊤ →
        ∀ f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume,
          ∫ x, ‖f x‖ ^ 2 ≤
            C * Real.exp (C * (volume A * volume B).toReal) *
              ((∫ x in Aᶜ, ‖f x‖ ^ 2) +
                ∫ ξ in Bᶜ, ‖(Lp.fourierTransformₗᵢ _ ℂ f) ξ‖ ^ 2) := by
  obtain ⟨C₁, hC₁, hone⟩ := nazarov_jaming_one_sided_euclidean hd
  refine ⟨6 * C₁, by linarith, fun {A B} hA_meas hB_meas hA_fin hB_fin f ↦ ?_⟩
  let F : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume := Lp.fourierTransformₗᵢ _ ℂ f
  have hFB_memLp : MemLp (B.indicator (F : EuclideanSpace ℝ (Fin d) → ℂ)) 2 volume :=
    (Lp.memLp F).indicator hB_meas.nullMeasurableSet
  let FB : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume := hFB_memLp.toLp _
  let FBc : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume := F - FB
  let f1 : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume := (Lp.fourierTransformₗᵢ _ ℂ).symm FB
  let f2 : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume := (Lp.fourierTransformₗᵢ _ ℂ).symm FBc
  have hf_split : f = f1 + f2 := by
    have hF_eq : F = FB + FBc := by dsimp only [FBc]; abel
    simpa [F, f1, f2, map_add] using
      congrArg (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm hF_eq
  have hf1_supp : ∀ᵐ ξ ∂volume, ξ ∉ B → (Lp.fourierTransformₗᵢ _ ℂ f1) ξ = 0 := by
    rw [show Lp.fourierTransformₗᵢ _ ℂ f1 = FB from (Lp.fourierTransformₗᵢ _ ℂ).apply_symm_apply FB]
    filter_upwards [hFB_memLp.coeFn_toLp] with ξ hξ hnot
    rw [hξ, Set.indicator_of_notMem hnot]
  have hf2_norm_sq : ‖f2‖ ^ 2 = ∫ ξ in Bᶜ, ‖F ξ‖ ^ 2 := by
    rw [show ‖f2‖ = ‖FBc‖ from LinearIsometryEquiv.norm_map _ _,
      norm_sq_Lp_eq_integral, ← integral_indicator hB_meas.compl]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub F FB, hFB_memLp.coeFn_toLp] with ξ hsub hFB
    rw [hsub, Pi.sub_apply, hFB]
    by_cases hξ : ξ ∈ B
    · rw [Set.indicator_of_mem hξ, sub_self, norm_zero, Set.indicator_of_notMem (by simpa using hξ)]
      norm_num
    · rw [Set.indicator_of_notMem hξ, sub_zero, Set.indicator_of_mem hξ]
  have h1 := hone hA_meas hB_meas hA_fin hB_fin f1 hf1_supp
  let K₁ : ℝ := C₁ * Real.exp (C₁ * (volume A * volume B).toReal)
  have hK₁_ge : 1 ≤ K₁ := by
    have hexp : 1 ≤ Real.exp (C₁ * (volume A * volume B).toReal) :=
      Real.one_le_exp (mul_nonneg (by linarith) ENNReal.toReal_nonneg)
    dsimp only [K₁]; nlinarith
  have hAc_split : ∫ x in Aᶜ, ‖f1 x‖ ^ 2 ≤
      2 * (∫ x in Aᶜ, ‖f x‖ ^ 2) + 2 * ∫ ξ in Bᶜ, ‖F ξ‖ ^ 2 := by
    have hpt : ∀ᵐ x ∂volume, ‖f1 x‖ ^ 2 ≤ 2 * ‖f x‖ ^ 2 + 2 * ‖f2 x‖ ^ 2 := by
      have hf1_eq : f1 = f - f2 := by rw [hf_split]; abel
      filter_upwards [hf1_eq ▸ Lp.coeFn_sub f f2] with x hx
      rw [hx, Pi.sub_apply]
      have htri : ‖f x - f2 x‖ ≤ ‖f x‖ + ‖f2 x‖ := norm_sub_le _ _
      nlinarith [sq_nonneg (‖f x‖ - ‖f2 x‖), norm_nonneg (f x - f2 x),
        norm_nonneg (f x), norm_nonneg (f2 x)]
    have hle1 : ∫ x in Aᶜ, ‖f1 x‖ ^ 2 ≤ ∫ x in Aᶜ, (2 * ‖f x‖ ^ 2 + 2 * ‖f2 x‖ ^ 2) :=
      integral_mono_ae (Lp.memLp f1).norm.integrable_sq.integrableOn
        (((Lp.memLp f).norm.integrable_sq.const_mul 2).add
          ((Lp.memLp f2).norm.integrable_sq.const_mul 2)).integrableOn
        (ae_restrict_of_ae hpt)
    rw [integral_add ((Lp.memLp f).norm.integrable_sq.const_mul 2).integrableOn
      ((Lp.memLp f2).norm.integrable_sq.const_mul 2).integrableOn,
      integral_const_mul, integral_const_mul] at hle1
    have hf2_Ac : ∫ x in Aᶜ, ‖f2 x‖ ^ 2 ≤ ‖f2‖ ^ 2 := by
      rw [norm_sq_Lp_eq_integral]
      exact setIntegral_le_integral (Lp.memLp f2).norm.integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
    linarith [hf2_norm_sq]
  have hf_norm_le : ∫ x, ‖f x‖ ^ 2 ≤ 2 * (∫ x, ‖f1 x‖ ^ 2) + 2 * ∫ ξ in Bᶜ, ‖F ξ‖ ^ 2 := by
    rw [← norm_sq_Lp_eq_integral, ← norm_sq_Lp_eq_integral, ← hf2_norm_sq, hf_split]
    have htri : ‖f1 + f2‖ ≤ ‖f1‖ + ‖f2‖ := norm_add_le f1 f2
    nlinarith [sq_nonneg (‖f1‖ - ‖f2‖), norm_nonneg (f1 + f2), norm_nonneg f1, norm_nonneg f2]
  have hK_le : 6 * K₁ ≤ 6 * C₁ * Real.exp (6 * C₁ * (volume A * volume B).toReal) := by
    have hexp : Real.exp (C₁ * (volume A * volume B).toReal) ≤
        Real.exp (6 * C₁ * (volume A * volume B).toReal) := by
      refine Real.exp_le_exp.mpr ?_
      have hnn := ENNReal.toReal_nonneg (a := volume A * volume B)
      nlinarith
    dsimp only [K₁]; nlinarith [Real.exp_pos (C₁ * (volume A * volume B).toReal)]
  have hAc_nn : 0 ≤ ∫ x in Aᶜ, ‖f x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hBc_nn : 0 ≤ ∫ ξ in Bᶜ, ‖F ξ‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hcomb : ∫ x, ‖f x‖ ^ 2 ≤ 6 * K₁ * ((∫ x in Aᶜ, ‖f x‖ ^ 2) + ∫ ξ in Bᶜ, ‖F ξ‖ ^ 2) := by
    nlinarith
  exact hcomb.trans (mul_le_mul_of_nonneg_right hK_le (add_nonneg hAc_nn hBc_nn))

end MeasureProductTheorems

end PaperLib
