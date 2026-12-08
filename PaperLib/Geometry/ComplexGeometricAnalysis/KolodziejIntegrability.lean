/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.KahlerPotential
public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic
public import TauCeti.Analysis.Complex.LeviForm
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejHarmonic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Complex.QuadraticLeviForm
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric

/-!
# Uniform $L^Q$ Integrability for Smooth Kähler Potentials (Kołodziej–Tian–Zeriahi)

Pure-proof under standard Lean axioms of the uniform $L^Q$ integrability estimate for normalized
smooth $\sigma$-PSH
potentials on compact connected Kähler manifolds, using complex-line slicing over the 2D disc
estimate from `KolodziejHarmonic`, local quadratic PSH barriers, and finite-cover connectedness
oscillation propagation (without distribution theory).

## Main declarations

- `TauCeti.inChartAt_realIDelDelBar_apply_I_smul`: coordinate expression of
  `realIDelDelBar E φ` in a holomorphic chart in terms of `TauCeti.leviForm`.
- `TauCeti.SmoothTwoForm.IsKahler.exists_integral_neg_rpow_le_of_mem_kahlerPotentials`:
  uniform $L^Q$ bound ($Q \ge 1$) on $\int_M (-\varphi)^Q \, dV_\sigma$ for all smooth Kähler
  potentials $\varphi \in \mathcal{H}(M, \sigma)$ satisfying $\varphi \le 0$ and attaining `0`.
- `TauCeti.SmoothTwoForm.IsKahler.exists_integral_neg_rpow_le_of_mem_kahlerPotentials_sSup`:
  corollary stated with the supremum normalization `sSup (Set.range φ) = 0`.
-/

@[expose] public section
noncomputable section

open Bundle Complex Filter MeasureTheory Metric Set TauCeti.KolodziejHarmonic
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: Complex-line slicing and $L^Q$ / oscillation propagation on normed balls -/

section ComplexLineSlicing

/-- Complex scalar rotation `z ↦ e^{iθ} • z` preserves every additive Haar measure on a
finite-dimensional complex normed space. -/
private lemma rot_measurePreserving {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (θ : ℝ) :
    MeasurePreserving (fun z : E ↦ unitVec θ • z) μ μ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let L : E ≃ₗ[ℝ] E :=
    { toFun := fun z ↦ unitVec θ • z
      invFun := fun z ↦ unitVec (-θ) • z
      left_inv := fun z ↦ by dsimp only; rw [smul_smul, unitVec_neg_mul_unitVec, one_smul]
      right_inv := fun z ↦ by
        dsimp only; rw [smul_smul, mul_comm, unitVec_neg_mul_unitVec, one_smul]
      map_add' := fun x y ↦ smul_add _ x y
      map_smul' := fun r x ↦ by
        change unitVec θ • (r • x) = r • (unitVec θ • x)
        rw [smul_comm] }
  have hball : L ⁻¹' ball (0 : E) 1 = ball (0 : E) 1 := by
    ext z; simp [L, norm_smul, unitVec_norm]
  have hscale : ENNReal.ofReal |(L.symm : E →ₗ[ℝ] E).det| = 1 := by
    have h1 := μ.addHaar_preimage_linearEquiv L (ball (0 : E) 1)
    rw [hball] at h1
    have hpos : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 zero_lt_one).ne'
    have htop : μ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
    exact (ENNReal.mul_left_inj hpos htop).mp (by simpa using h1.symm)
  have hm : Measurable (fun z : E ↦ unitVec θ • z) :=
    (continuous_const.smul continuous_id).measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  have h2 := μ.addHaar_preimage_linearEquiv L s
  rw [hscale, one_mul] at h2
  exact h2

/-- Constant for the ball $L^Q$ PSH bound on a complex normed space `E`. -/
private def ballPSHConst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MeasurableSpace E] (μ : Measure E) (R Q : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * R ^ (Module.finrank ℝ E - 2) * disc2DConst R Q * (μ.toSphere univ).toReal

/-- Complex-line slicing $L^Q$ bound on `ball (0 : E) R` for smooth nonpositive PSH functions on
`ball (0 : E) (2 * R)` with `-a ≤ u 0` (`a ≥ 0`). -/
private theorem lintegral_neg_rpow_ball_le_of_psh {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {R Q a : ℝ} (hR : 0 < R) (hQ : 1 ≤ Q) (ha : 0 ≤ a)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u (ball (0 : E) (2 * R)))
    (hu_nonpos : ∀ z ∈ ball (0 : E) (2 * R), u z ≤ 0)
    (hu_psh : ∀ z ∈ ball (0 : E) (2 * R), ∀ v : E, 0 ≤ (leviForm u z v v).re)
    (hu0 : -a ≤ u 0) :
    (∫⁻ z in ball (0 : E) R, ENNReal.ofReal ((-u z) ^ Q) ∂μ) ≤
      ENNReal.ofReal (ballPSHConst μ R Q * a ^ Q) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hd2 : 2 ≤ Module.finrank ℝ E := by
    have hc : 0 < Module.finrank ℂ E := Module.finrank_pos
    have hr : Module.finrank ℝ E = 2 * Module.finrank ℂ E := by
      simpa [Complex.finrank_real_complex] using (Module.finrank_mul_finrank ℝ ℂ E).symm
    omega
  have hQ0 : 0 < Q := by linarith
  -- Step 1: Rotation-average over `θ ∈ (-π, π)` via Tonelli.
  have hu_rot_cont : ContinuousOn (fun p : ℝ × E ↦ ENNReal.ofReal ((-u (unitVec p.1 • p.2)) ^ Q))
      (Ioo (-Real.pi) Real.pi ×ˢ ball (0 : E) R) := by
    refine ENNReal.continuous_ofReal.comp_continuousOn
      ((hu.continuousOn.neg.comp ((continuous_unitVec.comp continuous_fst).smul
        continuous_snd).continuousOn
        fun p hp ↦ ?_).rpow_const fun p hp ↦ Or.inr hQ0.le)
    rw [mem_ball_zero_iff]
    change ‖unitVec p.1 • p.2‖ < 2 * R
    rw [norm_smul, unitVec_norm, one_mul]
    linarith [mem_ball_zero_iff.mp hp.2]
  have hjoint : AEMeasurable (fun p : ℝ × E ↦ ENNReal.ofReal ((-u (unitVec p.1 • p.2)) ^ Q))
      ((volume.restrict (Ioo (-Real.pi) Real.pi)).prod (μ.restrict (ball (0 : E) R))) := by
    rw [Measure.prod_restrict]
    exact hu_rot_cont.aemeasurable (measurableSet_Ioo.prod measurableSet_ball)
  let f : E → ℝ≥0∞ := fun z ↦
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal ((-u (unitVec θ • z)) ^ Q)
  have hrot_avg : ENNReal.ofReal (2 * Real.pi) *
      (∫⁻ z in ball (0 : E) R, ENNReal.ofReal ((-u z) ^ Q) ∂μ) = ∫⁻ z in ball (0 : E) R, f z ∂μ :=
        by
    have hconst : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
        (∫⁻ z in ball (0 : E) R, ENNReal.ofReal ((-u (unitVec θ • z)) ^ Q) ∂μ) =
          ∫⁻ z in ball (0 : E) R, ENNReal.ofReal ((-u z) ^ Q) ∂μ := fun θ _ ↦ by
      have hmp := rot_measurePreserving μ θ
      have hpre : (fun z : E ↦ unitVec θ • z) ⁻¹' ball (0 : E) R = ball (0 : E) R := by
        ext z; simp [norm_smul, unitVec_norm]
      have hme : MeasurableEmbedding (fun z : E ↦ unitVec θ • z) :=
        { injective := fun x y h ↦ by
            have := congrArg (unitVec (-θ) • ·) h
            simpa only [smul_smul, unitVec_neg_mul_unitVec, one_smul] using this
          measurable := (continuous_const.smul continuous_id).measurable
          measurableSet_image' := fun s hs ↦ by
            have heq : (fun z : E ↦ unitVec θ • z) '' s = (fun z : E ↦ unitVec (-θ) • z) ⁻¹' s := by
              ext z; constructor
              · rintro ⟨x, hx, rfl⟩; simpa only [mem_preimage, smul_smul, unitVec_neg_mul_unitVec,
                one_smul] using hx
              · intro hz; refine ⟨unitVec (-θ) • z, hz, ?_⟩
                dsimp only; rw [smul_smul, mul_comm, unitVec_neg_mul_unitVec, one_smul]
            rw [heq]; exact (continuous_const.smul continuous_id).measurable hs }
      have h1 := hmp.setLIntegral_comp_preimage_emb hme (fun z ↦
        ENNReal.ofReal ((-u z) ^ Q)) (ball (0 : E) R)
      rwa [hpre] at h1
    calc ENNReal.ofReal (2 * Real.pi) * (∫⁻ z in ball (0 : E) R, ENNReal.ofReal ((-u z) ^ Q) ∂μ)
        = ∫⁻ _ in Ioo (-Real.pi) Real.pi,
            (∫⁻ z in ball (0 : E) R, ENNReal.ofReal ((-u z) ^ Q) ∂μ) := by
          rw [setLIntegral_const, Real.volume_Ioo, show Real.pi - -Real.pi = 2 * Real.pi by ring,
            mul_comm]
      _ = ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ∫⁻ z in ball (0 : E) R, ENNReal.ofReal ((-u (unitVec θ • z)) ^ Q) ∂μ :=
          (setLIntegral_congr_fun measurableSet_Ioo hconst).symm
      _ = ∫⁻ z in ball (0 : E) R, f z ∂μ := lintegral_lintegral_swap hjoint
  -- Step 2: Polar disintegration on `E \ {0}` via `measurePreserving_homeomorphUnitSphereProd`.
  have hf_meas : AEMeasurable f (μ.restrict (ball (0 : E) R)) := hjoint.lintegral_prod_left'
  have hind_meas : AEMeasurable ((ball (0 : E) R).indicator f) μ :=
    (aemeasurable_indicator_iff measurableSet_ball).mpr hf_meas
  have hpolar_E : (∫⁻ z in ball (0 : E) R, f z ∂μ) =
      ∫⁻ ξ : sphere (0 : E) 1,
        (∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f (r • ξ.1))
      ∂μ.toSphere := by
    have h0 : (∫⁻ z in ball (0 : E) R, f z ∂μ) =
        ∫⁻ z : ({(0 : E)}ᶜ : Set E), (ball (0 : E) R).indicator f z.1 ∂(μ.comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton (0 : E)).compl
        ((ball (0 : E) R).indicator f),
        restrict_compl_singleton (μ := μ) (0 : E),
        lintegral_indicator measurableSet_ball]
    rw [h0]
    have hmp := μ.measurePreserving_homeomorphUnitSphereProd
    have hcomp := hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
      (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦
        (ball (0 : E) R).indicator f (p.2.1 • p.1.1))
    have hcongr : (fun z : ({(0 : E)}ᶜ : Set E) ↦
        (ball (0 : E) R).indicator f ((homeomorphUnitSphereProd E z).2.1 • (homeomorphUnitSphereProd
          E z).1.1)) =
        fun z : ({(0 : E)}ᶜ : Set E) ↦ (ball (0 : E) R).indicator f z.1 := by
      funext z; congr 1
      simp only [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe]
      exact smul_inv_smul₀ (norm_ne_zero_iff.mpr z.2) z.1
    rw [hcongr] at hcomp; rw [hcomp]
    have hprod_meas : AEMeasurable (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦
        (ball (0 : E) R).indicator f (p.2.1 • p.1.1))
        (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
      have hm1_r : AEMeasurable ((ball (0 : E) R).indicator f) (μ.restrict ({(0 : E)}ᶜ : Set E)) :=
        hind_meas.restrict
      have hm1 : AEMeasurable (fun z : ({(0 : E)}ᶜ : Set E) ↦ (ball (0 : E) R).indicator f z.1)
          (μ.comap Subtype.val) :=
        hm1_r.comp_quasiMeasurePreserving
          (measurePreserving_subtype_coe (measurableSet_singleton (0 :
            E)).compl).quasiMeasurePreserving
      rw [← hmp.map_eq]
      exact (MeasurableEmbedding.aemeasurable_map_iff (Homeomorph.measurableEmbedding _)).mpr
        (by simpa only [Function.comp_def, hcongr] using hm1)
    rw [lintegral_prod _ hprod_meas]
    refine lintegral_congr fun ξ ↦ ?_
    have hξ : ‖ξ.1‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    have hm_pow : Measurable (fun r : Ioi (0 : ℝ) ↦
      ENNReal.ofReal (r.1 ^ (Module.finrank ℝ E - 1))) :=
      ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const _)
    rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm_pow
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    dsimp only [Pi.mul_apply]
    rw [lintegral_subtype_comap measurableSet_Ioi
      (fun r : ℝ ↦
        ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * (ball (0 : E) R).indicator f (r • ξ.1)),
      ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r ↦ ?_
    by_cases hr0 : 0 < r
    · by_cases hrR : r < R
      · have hmem : r • ξ.1 ∈ ball (0 : E) R := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le, hξ, mul_one]; exact hrR
        rw [indicator_of_mem hr0, indicator_of_mem hmem,
          indicator_of_mem (show r ∈ Ioo 0 R from ⟨hr0, hrR⟩)]
      · have hnmem : r • ξ.1 ∉ ball (0 : E) R := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le, hξ, mul_one]; exact hrR
        rw [indicator_of_mem hr0, indicator_of_notMem hnmem, mul_zero,
          indicator_of_notMem (fun h : r ∈ Ioo 0 R ↦ hrR h.2)]
    · rw [indicator_of_notMem hr0, indicator_of_notMem (fun h : r ∈ Ioo 0 R ↦ hr0 h.1)]
  -- Step 3: Slice along each complex line `t ↦ t • ξ.1` and apply Part 1.
  have hslice : ∀ ξ : sphere (0 : E) 1,
      (∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f (r • ξ.1)) ≤
        ENNReal.ofReal (R ^ (Module.finrank ℝ E - 2) * disc2DConst R Q * a ^ Q) := by
    intro ξ
    have hξ : ‖ξ.1‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    let w : ℂ → ℝ := fun t ↦ u (t • ξ.1)
    have hmap : MapsTo (fun t : ℂ ↦ t • ξ.1) (ball (0 : ℂ) (2 * R)) (ball (0 : E) (2 * R)) :=
      fun t ht ↦ by
      rw [mem_ball_zero_iff] at ht ⊢; rw [norm_smul, hξ, mul_one]; exact ht
    have hw_c2 : ContDiffOn ℝ 2 w (ball (0 : ℂ) (2 * R)) :=
      hu.comp ((contDiff_id.smul contDiff_const).contDiffOn) hmap
    have hw_sub : ∀ t ∈ ball (0 : ℂ) (2 * R), 0 ≤ lap2D w t := fun t ht ↦ by
      have hlin : (fun s : ℂ ↦ s • ξ.1) = ((ContinuousLinearMap.id ℂ ℂ).smulRight ξ.1) := rfl
      have hlevi := leviForm_comp_apply (f := u) (g := ((ContinuousLinearMap.id ℂ ℂ).smulRight ξ.1))
        (hu.contDiffAt (isOpen_ball.mem_nhds (hmap ht)))
        ((ContinuousLinearMap.id ℂ ℂ).smulRight ξ.1).contDiff.contDiffAt (1 : ℂ) (1 : ℂ)
      rw [ContinuousLinearMap.fderiv] at hlevi
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        one_smul] at hlevi
      change 0 ≤ 4 * (leviForm (u ∘ ((ContinuousLinearMap.id ℂ ℂ).smulRight ξ.1)) t 1 1).re
      rw [hlevi]
      exact mul_nonneg (by norm_num) (hu_psh _ (hmap ht) ξ.1)
    have hw_disc := lintegral_neg_rpow_disc_le hR hQ ha hw_c2
      (fun t ht ↦ hu_nonpos _ (hmap ht)) hw_sub (by simpa [w] using hu0)
    have hmeas_w : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal ((-w (p.1 • unitVec p.2)) ^ Q))
        ((volume.restrict (Ioo (0 : ℝ) R)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict]
      exact (ENNReal.continuous_ofReal.comp_continuousOn
        ((hw_c2.continuousOn.neg.comp continuous_polar_prod.continuousOn fun p hp ↦ by
          rw [mem_ball_zero_iff, norm_smul_unitVec hp.1.1.le]; linarith [hp.1.2]).rpow_const
          fun _ _ ↦ Or.inr hQ0.le)).aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
    calc (∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f (r • ξ.1))
        ≤ ∫⁻ r in Ioo (0 : ℝ) R,
            ENNReal.ofReal (R ^ (Module.finrank ℝ E - 2)) *
              (∫⁻ θ in Ioo (-Real.pi) Real.pi,
                ENNReal.ofReal r * ENNReal.ofReal ((-w (r • unitVec θ)) ^ Q)) := by
          refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_mono' measurableSet_Ioo fun θ _ ↦ ?_
          have hsmul : unitVec θ • (r • ξ.1) = (r • unitVec θ) • ξ.1 := by
            rw [smul_comm, smul_assoc]
          rw [show w (r • unitVec θ) = u (unitVec θ • (r • ξ.1)) by simp [w, hsmul],
            ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hR.le _)]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have hexp : Module.finrank ℝ E - 1 = (Module.finrank ℝ E - 2) + 1 := by omega
          rw [hexp, pow_succ]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1.le hr.2.le _) hr.1.le
      _ = ENNReal.ofReal (R ^ (Module.finrank ℝ E - 2)) *
            ∫⁻ t in ball (0 : ℂ) R, ENNReal.ofReal ((-w t) ^ Q) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_ball_eq_polar hmeas_w]
      _ ≤ ENNReal.ofReal (R ^ (Module.finrank ℝ E - 2)) * ENNReal.ofReal (disc2DConst R Q *
        a ^ Q) := by
          gcongr
      _ = ENNReal.ofReal (R ^ (Module.finrank ℝ E - 2) * disc2DConst R Q * a ^ Q) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg hR.le _)]; congr 1; ring
  -- Step 4: Combine sphere integral and divide by `2π`.
  have hsph_lt_top : μ.toSphere univ ≠ ⊤ := measure_ne_top _ _
  have hmul : ENNReal.ofReal (2 * Real.pi) *
      (∫⁻ z in ball (0 : E) R, ENNReal.ofReal ((-u z) ^ Q) ∂μ) ≤
      ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (ballPSHConst μ R Q * a ^ Q) := by
    rw [hrot_avg, hpolar_E]
    calc (∫⁻ ξ : sphere (0 : E) 1,
            (∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f (r • ξ.1))
          ∂μ.toSphere)
        ≤ ∫⁻ _ : sphere (0 : E) 1,
            ENNReal.ofReal (R ^ (Module.finrank ℝ E - 2) * disc2DConst R Q * a ^ Q) ∂μ.toSphere :=
          lintegral_mono hslice
      _ = ENNReal.ofReal (R ^ (Module.finrank ℝ E - 2) * disc2DConst R Q * a ^ Q) *
        μ.toSphere univ := by
          rw [lintegral_const]
      _ = ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (ballPSHConst μ R Q * a ^ Q) := by
          rw [← ENNReal.ofReal_toReal hsph_lt_top, ← ENNReal.ofReal_mul (by
            have := (disc2DConst_pos (Q := Q) hR).le; positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          unfold ballPSHConst; congr 1; field_simp
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top).mp hmul

/-- Oscillation propagation on any nonempty open subset `U ⊆ ball (0 : E) R`: if a smooth
nonpositive PSH function `u` on `ball (0 : E) (2 * R)` satisfies `-a ≤ u 0`, then `u` attains
a value `≥ -(ballPSHConst μ R 1 / (μ U).toReal + 1) * a` at some point of `U`. -/
private lemma exists_point_neg_le_of_psh {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {R a : ℝ} (hR : 0 < R) (ha : 0 ≤ a)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u (ball (0 : E) (2 * R)))
    (hu_nonpos : ∀ z ∈ ball (0 : E) (2 * R), u z ≤ 0)
    (hu_psh : ∀ z ∈ ball (0 : E) (2 * R), ∀ v : E, 0 ≤ (leviForm u z v v).re)
    (hu0 : -a ≤ u 0) {U : Set E} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_sub : U ⊆ ball (0 : E) R) :
    ∃ x ∈ U, -u x ≤ (ballPSHConst μ R 1 / (μ U).toReal + 1) * a := by
  have hμU_pos : 0 < μ U := hU_open.measure_pos μ hU_ne
  have hμU_top : μ U ≠ ⊤ := ((measure_mono hU_sub).trans_lt measure_ball_lt_top).ne
  have hμU_real_pos : 0 < (μ U).toReal := ENNReal.toReal_pos hμU_pos.ne' hμU_top
  have hL1 : (∫⁻ z in U, ENNReal.ofReal (-u z) ∂μ) ≤ ENNReal.ofReal (ballPSHConst μ R 1 * a) := by
    have h1 := lintegral_neg_rpow_ball_le_of_psh μ hR le_rfl ha hu hu_nonpos hu_psh hu0
    simp only [Real.rpow_one] at h1
    exact (lintegral_mono_set hU_sub).trans h1
  rcases ha.eq_or_lt with rfl | ha_pos
  · obtain ⟨x₀, hx₀⟩ := hU_ne
    refine ⟨x₀, hx₀, ?_⟩
    rw [mul_zero]
    by_contra hgt; push Not at hgt
    have hcont : ContinuousAt (fun z ↦ -u z) x₀ :=
      hu.continuousOn.neg.continuousAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) (hU_sub
        hx₀)))
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont ((-u x₀) / 2) (by linarith)
    obtain ⟨ε, hεpos, hεU⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀
    have hball_sub : ball x₀ (min δ ε) ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hεU
    have hpos_int : 0 < ∫⁻ z in U, ENNReal.ofReal (-u z) ∂μ := by
      calc (0 : ℝ≥0∞)
          < ENNReal.ofReal ((-u x₀) / 2) * μ (ball x₀ (min δ ε)) :=
            ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
              (measure_ball_pos μ x₀ (lt_min hδpos hεpos)).ne'
        _ = ∫⁻ _ in ball x₀ (min δ ε), ENNReal.ofReal ((-u x₀) / 2) ∂μ :=
          (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ z in ball x₀ (min δ ε), ENNReal.ofReal (-u z) ∂μ :=
            setLIntegral_mono' measurableSet_ball fun z hz ↦ ENNReal.ofReal_le_ofReal (by
              have hd := hδ (lt_of_lt_of_le (mem_ball.mp hz) (min_le_left _ _))
              rw [Real.dist_eq, abs_lt] at hd; linarith)
        _ ≤ ∫⁻ z in U, ENNReal.ofReal (-u z) ∂μ := lintegral_mono_set hball_sub
    rw [mul_zero, ENNReal.ofReal_zero] at hL1
    exact absurd (lt_of_lt_of_le hpos_int hL1) (lt_irrefl _)
  · by_contra hno; push Not at hno
    set M := (ballPSHConst μ R 1 / (μ U).toReal + 1) * a
    have hC_nn : 0 ≤ ballPSHConst μ R 1 := by
      unfold ballPSHConst
      have := (disc2DConst_pos (Q := 1) hR).le
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hR.le _)) this)
        ENNReal.toReal_nonneg
    have hM_nn : 0 ≤ M := mul_nonneg (by positivity) ha_pos.le
    have hge : ENNReal.ofReal M * μ U ≤ ENNReal.ofReal (ballPSHConst μ R 1 * a) := by
      calc ENNReal.ofReal M * μ U
          = ∫⁻ _ in U, ENNReal.ofReal M ∂μ := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ z in U, ENNReal.ofReal (-u z) ∂μ :=
            setLIntegral_mono' hU_open.measurableSet fun x hx ↦
              ENNReal.ofReal_le_ofReal (hno x hx).le
        _ ≤ ENNReal.ofReal (ballPSHConst μ R 1 * a) := hL1
    rw [← ENNReal.ofReal_toReal hμU_top, ← ENNReal.ofReal_mul hM_nn,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_nn ha_pos.le)] at hge
    have hmul_eq : M * (μ U).toReal = ballPSHConst μ R 1 * a + a * (μ U).toReal := by
      dsimp only [M]; field_simp
    nlinarith [mul_pos ha_pos hμU_real_pos]

end ComplexLineSlicing

/-! ### Part 3: Chart `i∂∂̄`–Levi identity and local quadratic PSH barrier -/

section ChartLevi

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private lemma inChartAt_realHalfDC_apply (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x₀ : M)
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (v : E) :
    RoughForm.inChartAt (realHalfDC E φ).1 x₀ z ![v] =
      -(2⁻¹ : ℝ) * fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) z (Complex.I • v) := by
  rw [RoughForm.inChartAt_apply]
  have hv : (fun i : Fin 1 ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
      (range 𝓘(ℝ, E)) z (![v] i)) =
      ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z v] := by
    ext i; fin_cases i; rfl
  rw [hv, realHalfDC_apply]; congr 1
  have hJ : SmoothAlmostComplexStructure.ofComplexManifold E M ((extChartAt 𝓘(ℝ, E) x₀).symm z)
        (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z v) =
      mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ,
        E)) z (Complex.I • v) :=
    (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) _ _).trans
      (mfderivWithin_extChartAt_symm_smul (x := x₀) ℝ (𝕜' := ℂ) hz Complex.I v).symm
  rw [hJ]
  have hsymm_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm z :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀ z hz).mdifferentiableWithinAt
      (by simp)).mdifferentiableAt ((isOpen_extChartAt_target x₀).mem_nhds hz)
  have hcomp := mfderiv_comp z (φ.contMDiff.mdifferentiable (by simp) _) hsymm_mdiff
  have hmf : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm z := by
    rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
  rw [hmf]
  have hcomp_v := congrArg (fun L : TangentSpace 𝓘(ℝ, E) z →L[ℝ]
      TangentSpace 𝓘(ℝ, ℝ) (φ ((extChartAt 𝓘(ℝ, E) x₀).symm z)) ↦ L (Complex.I • v)) hcomp
  rw [mfderiv_eq_fderiv] at hcomp_v
  exact hcomp_v.symm

/-- In any holomorphic preferred chart at `x₀`, the coordinate expression of `realIDelDelBar E φ`
evaluated on `(v,
  I • v)` equals twice the real part of the Levi form of `φ ∘ (extChartAt x₀).symm`. -/
theorem inChartAt_realIDelDelBar_apply_I_smul (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x₀ : M)
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℂ, E) x₀).target) (v : E) :
    RoughForm.inChartAt (realIDelDelBar E φ).1 x₀ z ![v, Complex.I • v] =
      2 * (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z v v).re := by
  have _ : IsManifold 𝓘(ℝ, E) ((∞ : WithTop ℕ∞) + 1) M := by
    rw [show (∞ : WithTop ℕ∞) + 1 = (∞ : WithTop ℕ∞) by simp]; infer_instance
  have hzR : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target := hz
  have hopen : IsOpen (extChartAt 𝓘(ℝ, E) x₀).target := isOpen_extChartAt_target x₀
  have hΘ_diff : DifferentiableAt ℝ (RoughForm.inChartAt (realHalfDC E φ).1 x₀) z := by
    have hΘ_sm : ContDiffOn ℝ ∞ (RoughForm.inChartAt (realHalfDC E φ).1 x₀)
        (extChartAt 𝓘(ℝ, E) x₀).target := by
      simpa only [hopen.interior_eq] using
        (realHalfDC E φ).isSmoothForm.contDiffOn_inChartAt_interior_target x₀
    exact ((hΘ_sm z hzR).contDiffAt (hopen.mem_nhds hzR)).differentiableAt (by simp)
  rw [coe_realIDelDelBar,
    ((realHalfDC E φ).isSmoothForm.of_le (by simp)).inChartAt_mextDeriv_eq_extDeriv x₀
      (by rwa [hopen.interior_eq]),
    extDeriv_apply_pair_of_differentiableAt hΘ_diff v (Complex.I • v)]
  have hφ_c2 : ContDiffAt ℝ 2 (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) z := by
    have hφ_sm : ContDiffOn ℝ ∞ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)
        (extChartAt 𝓘(ℝ, E) x₀).target :=
      contMDiffOn_iff_contDiffOn.mp (φ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
    exact ((hφ_sm z hzR).contDiffAt (hopen.mem_nhds hzR)).of_le (by simp)
  have hder (u a : E) :
      fderiv ℝ (fun y ↦ RoughForm.inChartAt (realHalfDC E φ).1 x₀ y (fun _ ↦ u)) z a =
        -(2⁻¹ : ℝ) * fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)) z a (Complex.I • u) :=
          by
    have heval : (fun y ↦ RoughForm.inChartAt (realHalfDC E φ).1 x₀ y (fun _ ↦ u)) =ᶠ[𝓝 z]
        fun y ↦ -(2⁻¹ : ℝ) * fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) y (Complex.I • u) := by
      filter_upwards [hopen.mem_nhds hzR] with y hy
      rw [show (fun _ : Fin 1 ↦ u) = ![u] by ext i; fin_cases i; rfl,
        inChartAt_realHalfDC_apply φ x₀ hy u]
    rw [heval.fderiv_eq]
    have hd : DifferentiableAt ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)) z :=
      (hφ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hd1 : HasFDerivAt
        (fun y ↦ -(2⁻¹ : ℝ) * fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) y (Complex.I • u))
        (-(2⁻¹ : ℝ) • ((ContinuousLinearMap.apply ℝ ℝ (Complex.I • u)).comp
          (fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)) z))) z :=
      ((ContinuousLinearMap.apply ℝ ℝ (Complex.I • u)).hasFDerivAt.comp z hd.hasFDerivAt).const_mul
        _
    rw [hd1.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      smul_eq_mul]
  rw [hder (Complex.I • v) v, hder v (Complex.I • v), smul_smul, Complex.I_mul_I, neg_one_smul,
    map_neg, re_leviForm_apply]
  change -(2⁻¹ : ℝ) * -(fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)) z v v) -
      -(2⁻¹ : ℝ) * fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℂ,
        E) x₀).symm)) z (Complex.I • v) (Complex.I • v) = _
  ring

end ChartLevi

/-- Strictly plurisubharmonic smooth quadratic barrier on a finite-dimensional complex normed space.
-/
private lemma exists_psh_quad_barrier (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] :
    ∃ (ψ : E → ℝ) (c : ℝ), 0 < c ∧ ContDiff ℝ 2 ψ ∧ (∀ z, 0 ≤ ψ z) ∧
      ∀ z v : E, c * ‖v‖ ^ 2 ≤ (leviForm ψ z v v).re := by
  let e : E ≃L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin (Module.finrank ℂ E)) ℂ).symm.toContinuousLinearEquiv
  let eL : E →L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) := e.toContinuousLinearMap
  let C := max ‖(e.symm : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) →L[ℂ] E)‖ 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨fun z ↦ ‖eL z‖ ^ 2, C⁻¹ ^ 2, by positivity, ?_, fun z ↦ sq_nonneg _, fun z v ↦ ?_⟩
  · exact ((contDiff_norm_sq ℝ).comp (eL.contDiff.restrict_scalars ℝ)).of_le (by exact_mod_cast
    le_top)
  · have hlevi := leviForm_comp_apply (f := fun w : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) ↦
    ‖w‖ ^ 2)
      (g := eL) (b := z) ((contDiff_norm_sq ℝ).of_le (by exact_mod_cast le_top)).contDiffAt
      eL.contDiff.contDiffAt v v
    rw [ContinuousLinearMap.fderiv, leviForm_norm_sq] at hlevi
    change C⁻¹ ^ 2 * ‖v‖ ^ 2 ≤ (leviForm ((fun w ↦ ‖w‖ ^ 2) ∘ eL) z v v).re
    rw [hlevi]
    simp only [innerₛₗ_apply_apply, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap,
      ← Complex.ofReal_pow, Complex.ofReal_re]
    have hv_le : ‖v‖ ≤ C * ‖eL v‖ := by
      calc ‖v‖ = ‖(e.symm : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) →L[ℂ] E) (eL v)‖ := by
            simp [eL]
        _ ≤ ‖(e.symm : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) →L[ℂ] E)‖ * ‖eL v‖ :=
            (e.symm : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) →L[ℂ] E).le_opNorm (eL v)
        _ ≤ C * ‖eL v‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have hsq := sq_le_sq' (by nlinarith [norm_nonneg v, norm_nonneg (eL v)]) hv_le
    rw [mul_pow] at hsq
    calc C⁻¹ ^ 2 * ‖v‖ ^ 2 ≤ C⁻¹ ^ 2 * (C ^ 2 * ‖eL v‖ ^ 2) := by gcongr
      _ = ‖eL v‖ ^ 2 := by field_simp

/-! ### Part 4: Compact connected cover propagation and global $L^Q$ integrability -/

namespace SmoothTwoForm.IsKahler

/-- Graph propagation across a finite open cover of a connected topological space. -/
private lemma finset_connected_step_cover {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    {m : ℕ} {V : Fin m → Set M} (hV_open : ∀ i, IsOpen (V i)) (hV_ne : ∀ i, (V i).Nonempty)
    (hcover : (⋃ i, V i) = univ) {P : ℕ → Fin m → Prop}
    (hP0 : ∃ i₀, P 0 i₀) (hPmono : ∀ k i, P k i → P (k + 1) i)
    (hPstep : ∀ k i j, P k i → (V i ∩ V j).Nonempty → P (k + 1) j) :
    ∀ i : Fin m, P m i := by
  classical
  let S : ℕ → Finset (Fin m) := fun k ↦ Finset.univ.filter (P k)
  have hcard : ∀ k : ℕ, S k = Finset.univ ∨ k + 1 ≤ (S k).card := by
    intro k; induction k with
    | zero =>
      right; obtain ⟨i₀, hi₀⟩ := hP0
      exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    | succ k ih =>
      have hsub : S k ⊆ S (k + 1) := fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPmono k i (Finset.mem_filter.mp hi).2⟩
      rcases ih with hfull | hge
      · left; exact Finset.eq_univ_iff_forall.mpr fun i ↦ hsub (hfull ▸ Finset.mem_univ i)
      · by_cases hfull : S k = Finset.univ
        · left; exact Finset.eq_univ_iff_forall.mpr fun i ↦ hsub (hfull ▸ Finset.mem_univ i)
        · right
          have hne_c : ∃ j, j ∉ S k := by
            by_contra hall; push Not at hall
            exact hfull (Finset.eq_univ_iff_forall.mpr hall)
          obtain ⟨j₀, hj₀⟩ := hne_c
          obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Nat.succ_pos k) hge)
          let U₁ : Set M := ⋃ i ∈ S k, V i
          let U₂ : Set M := ⋃ j ∉ S k, V j
          have hU₁_open : IsOpen U₁ := isOpen_biUnion fun i _ ↦ hV_open i
          have hU₂_open : IsOpen U₂ := isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hV_open j
          have hU₁₂ : univ ⊆ U₁ ∪ U₂ := fun x _ ↦ by
            have hx : x ∈ ⋃ i, V i := hcover ▸ mem_univ x
            obtain ⟨i, hi⟩ := mem_iUnion.mp hx
            by_cases hmem : i ∈ S k
            · exact Or.inl (mem_biUnion hmem hi)
            · exact Or.inr (mem_iUnion₂.mpr ⟨i, hmem, hi⟩)
          have hU₁_ne : (univ ∩ U₁).Nonempty := by
            obtain ⟨x, hx⟩ := hV_ne i₀; exact ⟨x, mem_univ _, mem_biUnion hi₀ hx⟩
          have hU₂_ne : (univ ∩ U₂).Nonempty := by
            obtain ⟨x, hx⟩ := hV_ne j₀; exact ⟨x, mem_univ _, mem_iUnion₂.mpr ⟨j₀, hj₀, hx⟩⟩
          obtain ⟨x, _, hx₁, hx₂⟩ := isPreconnected_univ U₁ U₂ hU₁_open hU₂_open hU₁₂ hU₁_ne hU₂_ne
          obtain ⟨i, hiS, hxi⟩ := mem_iUnion₂.mp hx₁
          obtain ⟨j, hjS, hxj⟩ := mem_iUnion₂.mp hx₂
          have hj_next : j ∈ S (k + 1) := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hPstep k i j (Finset.mem_filter.mp hiS).2 ⟨x, hxi, hxj⟩⟩
          have hlt : (S k).card < (S (k + 1)).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦
              hjS (heq ▸ hj_next)⟩)
          omega
  intro i
  rcases hcard m with hfull | hge
  · exact (Finset.mem_filter.mp (hfull ▸ Finset.mem_univ i)).2
  · have hle : (S m).card ≤ m := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (S m)
    omega

/-- **Uniform $L^Q$ integrability for normalized smooth Kähler potentials
(Kołodziej–Tian–Zeriahi)**:
on a compact connected complex manifold `(M, σ)` with Kähler form `σ`, for every `Q ≥ 1` there is a
constant `C ≥ 0` depending only on `(M, σ, Q)` such that every smooth Kähler potential
`φ ∈ σ.kahlerPotentials` satisfying `φ ≤ 0` and attaining `0` at some point obeys
`∫_M (-φ)^Q dV_σ ≤ C`. -/
theorem exists_integral_neg_rpow_le_of_mem_kahlerPotentials
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {Q : ℝ} (hQ : 1 ≤ Q) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ φ ∈ σ.kahlerPotentials, (∀ x, φ x ≤ 0) → (∃ x₀, φ x₀ = 0) →
        ∫ x, (-φ x) ^ Q ∂(Measure.map WithMetric.ofWithMetric
          (riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric))) ≤ C := by
  dsimp only
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hσ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContinuousRiemannianBundle
      hσ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric
  have hmeas_eq : Measure.map WithMetric.ofWithMetric
      (riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric)) =
      riemannianVolume 𝓘(ℝ, E) M :=
    (WithMetric.measurePreserving_ofWithMetric hσ.toContMDiffRiemannianMetric).map_eq
  rw [hmeas_eq]
  have hQ0 : 0 < Q := by linarith
  -- Zero-dimensional edge case (`Subsingleton E`): connected `M` is a singleton, so `φ = 0`.
  by_cases hnt : Nontrivial E
  swap
  · have hsubE : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    refine ⟨0, le_rfl, fun φ _ _ ⟨x₀, hx₀⟩ ↦ ?_⟩
    have hopen_pt : IsOpen ({x₀} : Set M) := by
      have hsrc : (chartAt E x₀).source = {x₀} := by
        ext x; constructor
        · intro hx
          have heq : chartAt E x₀ x = chartAt E x₀ x₀ := Subsingleton.elim _ _
          exact (chartAt E x₀).injOn hx (mem_chart_source E x₀) heq
        · rintro rfl; exact mem_chart_source E _
      rw [← hsrc]; exact (chartAt E x₀).open_source
    have hall : ∀ x : M, x = x₀ := fun x ↦ by
      have hcl : IsClosed ({x₀} : Set M) := by
        rw [← isOpen_compl_iff]
        refine isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_
        have hsrcy : (chartAt E y).source = {y} := by
          ext z; constructor
          · intro hz
            exact (chartAt E y).injOn hz (mem_chart_source E y) (Subsingleton.elim _ _)
          · rintro rfl; exact mem_chart_source E _
        have hsub : {y} ⊆ ({x₀}ᶜ : Set M) := singleton_subset_iff.mpr hy
        exact Filter.mem_of_superset (hsrcy ▸ (chartAt E y).open_source.mem_nhds (mem_chart_source E
          y)) hsub
      have huniv : ({x₀} : Set M) = univ :=
        IsClopen.eq_univ ⟨hcl, hopen_pt⟩ (singleton_nonempty x₀)
      exact mem_singleton_iff.mp (huniv.symm ▸ mem_univ x)
    have hzero : ∀ x : M, (-φ x) ^ Q = 0 := fun x ↦ by
      rw [hall x, hx₀, neg_zero, Real.zero_rpow hQ0.ne']
    simp [hzero]
  -- Positive-dimensional case (`Nontrivial E`).
  let _ : Nontrivial E := hnt
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let μE : Measure E := (Module.finBasis ℝ E).addHaar
  obtain ⟨ψ, cψ, hcψ, hψ_c2, hψ_nn, hψ_levi⟩ := exists_psh_quad_barrier E
  -- Step 1: For every `p : M`, pick a holomorphic chart ball with `closedBall (e p) (3 r) ⊆
  -- target`.
  have hrad : ∀ p : M, ∃ r : ℝ, 0 < r ∧
      closedBall (extChartAt 𝓘(ℂ, E) p p) (3 * r) ⊆ (extChartAt 𝓘(ℂ, E) p).target := fun p ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target (I := 𝓘(ℂ, E)) p)
      (extChartAt 𝓘(ℂ, E) p p) (mem_extChartAt_target p)
    exact ⟨ε / 4, by positivity, (closedBall_subset_ball (by linarith)).trans hball⟩
  let r₀ : M → ℝ := fun p ↦ (hrad p).choose
  have hr₀_pos : ∀ p : M, 0 < r₀ p := fun p ↦ (hrad p).choose_spec.1
  have hr₀_sub : ∀ p : M, closedBall (extChartAt 𝓘(ℂ, E) p p) (3 * r₀ p) ⊆
      (extChartAt 𝓘(ℂ, E) p).target := fun p ↦ (hrad p).choose_spec.2
  let V₀ : M → Set M := fun p ↦
    (extChartAt 𝓘(ℂ, E) p).source ∩ extChartAt 𝓘(ℂ, E) p ⁻¹' ball (extChartAt 𝓘(ℂ,
      E) p p) (r₀ p / 2)
  have hV₀_open : ∀ p : M, IsOpen (V₀ p) := fun p ↦
    isOpen_extChartAt_preimage' (I := 𝓘(ℂ, E)) p isOpen_ball
  have hV₀_mem : ∀ p : M, p ∈ V₀ p := fun p ↦
    ⟨mem_extChartAt_source p, by simpa using half_pos (hr₀_pos p)⟩
  obtain ⟨t, ht_cover⟩ := isCompact_univ.elim_finite_subcover V₀ hV₀_open
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hV₀_mem x⟩)
  let m := t.card
  let eFin : Fin m ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let p : Fin m → M := fun i ↦ (eFin i).1
  let r : Fin m → ℝ := fun i ↦ r₀ (p i)
  let V : Fin m → Set M := fun i ↦ V₀ (p i)
  have hcover : (⋃ i : Fin m, V i) = univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨q, hqt, hxq⟩ := mem_iUnion₂.mp (ht_cover (mem_univ x))
    exact ⟨eFin.symm ⟨q, hqt⟩, by simpa [V, p] using hxq⟩
  -- Step 2: Uniform chart data (`M_i`, `B_i`, `D_i`) independent of `φ`.
  have hchart_data : ∀ i : Fin m, ∃ (A B D : ℝ), 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ D ∧
      (∀ z ∈ closedBall (extChartAt 𝓘(ℂ, E) (p i) (p i)) (3 * r i),
        A * ψ z ≤ B ∧
        ∀ v : E, RoughForm.inChartAt σ.1 (p i) z ![v,
          Complex.I • v] ≤ 2 * (A * (leviForm ψ z v v).re)) ∧
      (∀ y ∈ ball (extChartAt 𝓘(ℂ, E) (p i) (p i)) (r i / 2),
        chartVolumeDensity (I := 𝓘(ℝ, E)) (p i) ((extChartAt 𝓘(ℝ, E) (p i)).symm y) ≤ D) := by
    intro i
    have _ : IsManifold 𝓘(ℝ, E) ((∞ : WithTop ℕ∞) + 1) M := by
      rw [show (∞ : WithTop ℕ∞) + 1 = (∞ : WithTop ℕ∞) by simp]; infer_instance
    have hopenR : IsOpen (extChartAt 𝓘(ℝ, E) (p i)).target := isOpen_extChartAt_target (p i)
    have hcb3 : closedBall (extChartAt 𝓘(ℂ, E) (p i) (p i)) (3 * r i) ⊆
        (extChartAt 𝓘(ℝ, E) (p i)).target := hr₀_sub (p i)
    have hσ_cont : ContinuousOn (RoughForm.inChartAt σ.1 (p i))
        (closedBall (extChartAt 𝓘(ℂ, E) (p i) (p i)) (3 * r i)) := by
      have hsm := σ.isSmoothForm.contDiffOn_inChartAt_interior_target (p i)
      rw [hopenR.interior_eq] at hsm
      exact hsm.continuousOn.mono hcb3
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hσ_cont
    let M₁ := max M₀ 0
    have hM₁ : 0 ≤ M₁ := le_max_right _ _
    let A := M₁ / (2 * cψ)
    have hA : 0 ≤ A := by positivity
    obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (continuous_const.mul hψ_c2.continuous).continuousOn
    let B := max B₀ 0
    have hB : 0 ≤ B := le_max_right _ _
    have hcb_half : closedBall (extChartAt 𝓘(ℂ, E) (p i) (p i)) (r i / 2) ⊆
        (extChartAt 𝓘(ℝ, E) (p i)).target :=
      (closedBall_subset_closedBall (by linarith [hr₀_pos (p i)])).trans hcb3
    have hdens_cont : ContinuousOn
        (fun y ↦ chartVolumeDensity (I := 𝓘(ℝ, E)) (p i) ((extChartAt 𝓘(ℝ, E) (p i)).symm y))
        (closedBall (extChartAt 𝓘(ℂ, E) (p i) (p i)) (r i / 2)) := by
      let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
        Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
      have hcd : ContinuousOn (chartVolumeDensity (I := 𝓘(ℝ, E)) (p i)) (chartAt E (p i)).source :=
        (contMDiffOn_chartVolumeDensity (I := 𝓘(ℝ, E)) (n := (∞ : ℕ∞ω)) (p i)).continuousOn
      refine hcd.comp ((continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) (p i)).mono hcb_half)
        fun y hy ↦ ?_
      rw [← extChartAt_source (I := 𝓘(ℝ, E))]
      exact (extChartAt 𝓘(ℝ, E) (p i)).map_target (hcb_half hy)
    obtain ⟨D₀, hD₀⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hdens_cont
    refine ⟨A, B, max D₀ 0, hA, hB, le_max_right _ _, fun z hz ↦ ⟨?_, fun v ↦ ?_⟩, fun y hy ↦ ?_⟩
    · exact (le_abs_self _).trans ((hB₀ z hz).trans (le_max_left _ _))
    · have hnorm_le : RoughForm.inChartAt σ.1 (p i) z ![v, Complex.I • v] ≤ M₁ * ‖v‖ ^ 2 := by
        calc RoughForm.inChartAt σ.1 (p i) z ![v, Complex.I • v]
            ≤ ‖RoughForm.inChartAt σ.1 (p i) z ![v, Complex.I • v]‖ := le_abs_self _
          _ ≤ ‖RoughForm.inChartAt σ.1 (p i) z‖ * ∏ k : Fin 2, ‖(![v,
            Complex.I • v] : Fin 2 → E) k‖ :=
              ContinuousAlternatingMap.le_opNorm _ _
          _ ≤ M₁ * (‖v‖ * ‖Complex.I • v‖) := by
              rw [Fin.prod_univ_two]; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
              exact mul_le_mul_of_nonneg_right ((hM₀ z hz).trans (le_max_left _ _)) (by positivity)
          _ = M₁ * ‖v‖ ^ 2 := by rw [norm_smul, Complex.norm_I, one_mul, sq]
      calc RoughForm.inChartAt σ.1 (p i) z ![v, Complex.I • v]
          ≤ M₁ * ‖v‖ ^ 2 := hnorm_le
        _ = 2 * A * (cψ * ‖v‖ ^ 2) := by dsimp only [A]; field_simp
        _ ≤ 2 * A * (leviForm ψ z v v).re := mul_le_mul_of_nonneg_left (hψ_levi z v) (by positivity)
        _ = 2 * (A * (leviForm ψ z v v).re) := by ring
    · exact (le_abs_self _).trans ((hD₀ y (ball_subset_closedBall hy)).trans (le_max_left _ _))
  let A_c : Fin m → ℝ := fun i ↦ (hchart_data i).choose
  let B_c : Fin m → ℝ := fun i ↦ (hchart_data i).choose_spec.choose
  let D_c : Fin m → ℝ := fun i ↦ (hchart_data i).choose_spec.choose_spec.choose
  have hA_nn : ∀ i, 0 ≤ A_c i := fun i ↦ (hchart_data i).choose_spec.choose_spec.choose_spec.1
  have hB_nn : ∀ i, 0 ≤ B_c i := fun i ↦ (hchart_data i).choose_spec.choose_spec.choose_spec.2.1
  have hD_nn : ∀ i, 0 ≤ D_c i := fun i ↦ (hchart_data i).choose_spec.choose_spec.choose_spec.2.2.1
  have hAB : ∀ i, ∀ z ∈ closedBall (extChartAt 𝓘(ℂ, E) (p i) (p i)) (3 * r i),
      A_c i * ψ z ≤ B_c i ∧
      ∀ v : E, RoughForm.inChartAt σ.1 (p i) z ![v,
        Complex.I • v] ≤ 2 * (A_c i * (leviForm ψ z v v).re) :=
    fun i ↦ (hchart_data i).choose_spec.choose_spec.choose_spec.2.2.2.1
  have hD : ∀ i, ∀ y ∈ ball (extChartAt 𝓘(ℂ, E) (p i) (p i)) (r i / 2),
      chartVolumeDensity (I := 𝓘(ℝ, E)) (p i) ((extChartAt 𝓘(ℝ, E) (p i)).symm y) ≤ D_c i :=
    fun i ↦ (hchart_data i).choose_spec.choose_spec.choose_spec.2.2.2.2
  -- Step 3: Local PSH construction centered at ANY `x ∈ V i`.
  have hlocal_psh : ∀ (i : Fin m) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
      φ ∈ σ.kahlerPotentials → (∀ y, φ y ≤ 0) → ∀ x ∈ V i,
      let z₀ := extChartAt 𝓘(ℂ, E) (p i) x
      let u : E → ℝ := fun y ↦ φ ((extChartAt 𝓘(ℂ,
        E) (p i)).symm (z₀ + y)) + A_c i * ψ (z₀ + y) - B_c i
      ContDiffOn ℝ 2 u (ball (0 : E) (2 * r i)) ∧
      (∀ y ∈ ball (0 : E) (2 * r i), u y ≤ 0) ∧
      (∀ y ∈ ball (0 : E) (2 * r i), ∀ v : E, 0 ≤ (leviForm u y v v).re) ∧
      -((-φ x) + B_c i) ≤ u 0 ∧
      (∀ y ∈ ball (extChartAt 𝓘(ℂ, E) (p i) (p i)) (r i / 2),
        y - z₀ ∈ ball (0 : E) (r i) ∧ -φ ((extChartAt 𝓘(ℂ, E) (p i)).symm y) ≤ -u (y - z₀)) := by
    intro i φ hφ hφ_le x hx
    dsimp only
    set z₀ := extChartAt 𝓘(ℂ, E) (p i) x
    set u : E → ℝ := fun y ↦ φ ((extChartAt 𝓘(ℂ,
      E) (p i)).symm (z₀ + y)) + A_c i * ψ (z₀ + y) - B_c i
    have hshift : MapsTo (fun y : E ↦ z₀ + y) (ball (0 : E) (2 * r i))
        (closedBall (extChartAt 𝓘(ℂ, E) (p i) (p i)) (3 * r i)) := fun y hy ↦ by
      rw [mem_closedBall, dist_eq_norm]; rw [mem_ball_zero_iff] at hy
      have hx_ball : ‖z₀ - extChartAt 𝓘(ℂ, E) (p i) (p i)‖ < r i / 2 := by
        simpa [z₀, mem_ball, dist_eq_norm] using hx.2
      calc ‖z₀ + y - extChartAt 𝓘(ℂ, E) (p i) (p i)‖
          = ‖(z₀ - extChartAt 𝓘(ℂ, E) (p i) (p i)) + y‖ := by abel_nf
        _ ≤ ‖z₀ - extChartAt 𝓘(ℂ, E) (p i) (p i)‖ + ‖y‖ := norm_add_le _ _
        _ ≤ 3 * r i := by linarith [hr₀_pos (p i)]
    have hφ_c2_tgt : ContDiffOn ℝ 2 (φ ∘ (extChartAt 𝓘(ℂ, E) (p i)).symm)
        (extChartAt 𝓘(ℂ, E) (p i)).target :=
      (contMDiffOn_iff_contDiffOn.mp
        (φ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ,
          E)) (p i)))).of_le (by simp)
    have hφ_shift_c2 : ContDiffOn ℝ 2 (fun y ↦ φ ((extChartAt 𝓘(ℂ, E) (p i)).symm (z₀ + y)))
        (ball (0 : E) (2 * r i)) :=
      hφ_c2_tgt.comp (contDiff_const.add contDiff_id).contDiffOn (hshift.mono_right (hr₀_sub (p i)))
    have hq_c2 : ContDiffOn ℝ 2 (fun y ↦ A_c i * ψ (z₀ + y)) (ball (0 : E) (2 * r i)) :=
      contDiffOn_const.mul (hψ_c2.contDiffOn.comp (contDiff_const.add contDiff_id).contDiffOn
        (mapsTo_univ _ _))
    refine ⟨(hφ_shift_c2.add hq_c2).sub contDiffOn_const, fun y hy ↦ ?_, fun y hy v ↦ ?_, ?_,
      fun y hy ↦ ?_⟩
    · linarith [hφ_le ((extChartAt 𝓘(ℂ, E) (p i)).symm (z₀ + y)), (hAB i (z₀ + y) (hshift hy)).1]
    · have hy_cb := hshift hy
      have hy_tgt : z₀ + y ∈ (extChartAt 𝓘(ℂ, E) (p i)).target := hr₀_sub (p i) hy_cb
      have hφ_at := hφ_shift_c2.contDiffAt (isOpen_ball.mem_nhds hy)
      have hq_at := hq_c2.contDiffAt (isOpen_ball.mem_nhds hy)
      have hu_add : leviForm u y =
          leviForm (fun w ↦ φ ((extChartAt 𝓘(ℂ, E) (p i)).symm (z₀ + w))) y +
            leviForm (fun w ↦ A_c i * ψ (z₀ + w)) y := by
        let f₁ : E → ℝ := fun w ↦ φ ((extChartAt 𝓘(ℂ, E) (p i)).symm (z₀ + w))
        let f₂ : E → ℝ := fun w ↦ A_c i * ψ (z₀ + w)
        have h1 : u = (f₁ + f₂) + fun _ ↦ -B_c i := by funext w; simp [u, f₁, f₂, sub_eq_add_neg]
        have hf₁₂ : ContDiffAt ℝ 2 (f₁ + f₂) y := hφ_at.add hq_at
        rw [h1, leviForm_add hf₁₂ contDiffAt_const, leviForm_add hφ_at hq_at]
        have hconst0 : leviForm (fun _ : E ↦ -B_c i) y = 0 := by
          ext a b
          apply Complex.ext
          · rw [re_leviForm_apply]; simp
          · rw [im_leviForm_apply]; simp
        rw [hconst0, add_zero]
      rw [hu_add, LinearMap.add_apply, LinearMap.add_apply, Complex.add_re]
      have hlevi_φ : leviForm (fun w ↦ φ ((extChartAt 𝓘(ℂ, E) (p i)).symm (z₀ + w))) y v v =
          leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) (p i)).symm) (z₀ + y) v v := by
        have h := leviForm_comp_apply (f := φ ∘ (extChartAt 𝓘(ℂ, E) (p i)).symm) (g := fun w : E ↦
          z₀ + w)
          (hφ_c2_tgt.contDiffAt ((isOpen_extChartAt_target (I := 𝓘(ℂ, E)) (p i)).mem_nhds hy_tgt))
          (contDiff_const.add contDiff_id).contDiffAt v v
        rw [fderiv_const_add, fderiv_fun_id, ContinuousLinearMap.id_apply] at h; exact h
      have hlevi_q : leviForm (fun w ↦ A_c i * ψ (z₀ + w)) y v v =
          (A_c i : ℂ) * leviForm ψ (z₀ + y) v v := by
        have hsm : (fun w ↦ A_c i * ψ (z₀ + w)) = A_c i • (fun w ↦ ψ (z₀ + w)) := rfl
        rw [hsm, leviForm_smul]
        have h := leviForm_comp_apply (f := ψ) (g := fun w : E ↦ z₀ + w) (b := y) hψ_c2.contDiffAt
          (contDiff_const.add contDiff_id).contDiffAt v v
        rw [fderiv_const_add, fderiv_fun_id, ContinuousLinearMap.id_apply] at h
        simp only [LinearMap.smul_apply, smul_eq_mul]
        exact congrArg ((A_c i : ℂ) * ·) h
      rw [hlevi_φ, hlevi_q, Complex.re_ofReal_mul]
      have hpert_tames : 0 ≤ RoughForm.inChartAt (σ.perturbedForm φ).1 (p i) (z₀ + y) ![v,
        Complex.I • v] := by
        rw [RoughForm.inChartAt_apply]
        let w := mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (p i)).symm (range 𝓘(ℝ,
          E)) (z₀ + y) v
        have hpair : (fun k : Fin 2 ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (p i)).symm
            (range 𝓘(ℝ, E)) (z₀ + y) ((![v, Complex.I • v] : Fin 2 → E) k)) =
            ![w, SmoothAlmostComplexStructure.ofComplexManifold E M ((extChartAt 𝓘(ℝ,
              E) (p i)).symm (z₀ + y)) w] := by
          ext k; fin_cases k
          · rfl
          · exact ((SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) _ _).trans
              (mfderivWithin_extChartAt_symm_smul (x := p i) ℝ (𝕜' :=
                ℂ) hy_tgt Complex.I v).symm).symm
        rw [hpair, ← SmoothBundleForm.eval₂_apply]
        by_cases hw0 : w = 0
        · rw [hw0, SmoothBundleForm.eval₂_zero_left]
        · exact (SmoothTwoForm.tames_iff.mp (σ.mem_kahlerPotentials_iff.mp hφ) _ w hw0).le
      have hsplit_form : RoughForm.inChartAt (σ.perturbedForm φ).1 (p i) (z₀ + y) ![v,
        Complex.I • v] =
          RoughForm.inChartAt σ.1 (p i) (z₀ + y) ![v, Complex.I • v] +
            RoughForm.inChartAt (realIDelDelBar E φ).1 (p i) (z₀ + y) ![v, Complex.I • v] := by
        simp [SmoothTwoForm.perturbedForm_def, RoughForm.inChartAt_apply]
      rw [hsplit_form, inChartAt_realIDelDelBar_apply_I_smul φ (p i) hy_tgt v] at hpert_tames
      linarith [(hAB i (z₀ + y) hy_cb).2 v]
    · simp only [add_zero]
      rw [(extChartAt 𝓘(ℂ, E) (p i)).left_inv hx.1]
      linarith [mul_nonneg (hA_nn i) (hψ_nn z₀)]
    · refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff]
        have hx_ball : ‖z₀ - extChartAt 𝓘(ℂ, E) (p i) (p i)‖ < r i / 2 := by
          simpa [z₀, mem_ball, dist_eq_norm] using hx.2
        have hy_ball : ‖y - extChartAt 𝓘(ℂ, E) (p i) (p i)‖ < r i / 2 := by
          simpa [mem_ball, dist_eq_norm] using hy
        calc ‖y - z₀‖ = ‖(y - extChartAt 𝓘(ℂ, E) (p i) (p i)) - (z₀ - extChartAt 𝓘(ℂ,
          E) (p i) (p i))‖ := by
              abel_nf
          _ ≤ ‖y - extChartAt 𝓘(ℂ, E) (p i) (p i)‖ + ‖z₀ - extChartAt 𝓘(ℂ, E) (p i) (p i)‖ :=
            norm_sub_le _ _
          _ < r i := by linarith
      · simp only [add_sub_cancel]
        have hy_cb : y ∈ closedBall (extChartAt 𝓘(ℂ, E) (p i) (p i)) (3 * r i) :=
          (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hr₀_pos (p
            i)]))) hy
        linarith [(hAB i y hy_cb).1]
  -- Step 4: Uniform overlap propagation constants `K_max`, `B_max`, and iterated bound `a_m`.
  let K_pair : Fin m × Fin m → ℝ := fun ij ↦
    ballPSHConst μE (r ij.1) 1 / (μE (extChartAt 𝓘(ℂ, E) (p ij.1) '' (V ij.1 ∩ V ij.2))).toReal + 1
  let B_max : ℝ := Finset.univ.fold max 0 B_c
  let K_max : ℝ := Finset.univ.fold max 1 K_pair
  have hB_le : ∀ i, B_c i ≤ B_max := fun i ↦
    (Finset.le_fold_max (b := (0 : ℝ)) (s := Finset.univ) (f := B_c) (c := B_c i)).mpr
      (Or.inr ⟨i, Finset.mem_univ _, le_rfl⟩)
  have hB_max_nn : 0 ≤ B_max :=
    (Finset.le_fold_max (b := (0 : ℝ)) (s := Finset.univ) (f := B_c) (c := 0)).mpr (Or.inl le_rfl)
  have hK_le : ∀ i j, K_pair (i, j) ≤ K_max := fun i j ↦
    (Finset.le_fold_max (b := (1 : ℝ)) (s := Finset.univ) (f := K_pair) (c := K_pair (i, j))).mpr
      (Or.inr ⟨(i, j), Finset.mem_univ _, le_rfl⟩)
  have hK_max_ge1 : 1 ≤ K_max :=
    (Finset.le_fold_max (b := (1 : ℝ)) (s := Finset.univ) (f := K_pair) (c :=
      1)).mpr (Or.inl le_rfl)
  let a : ℕ → ℝ := Nat.rec 0 (fun _ prev ↦ K_max * (prev + B_max))
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact mul_nonneg (by linarith) (add_nonneg ih hB_max_nn)
  have ha_mono : ∀ k, a k ≤ a (k + 1) := fun k ↦ by
    change a k ≤ K_max * (a k + B_max)
    nlinarith [ha_nn k, hK_max_ge1, hB_max_nn]
  -- Step 5: Assemble the uniform global constant `C`.
  let C : ℝ := ∑ i : Fin m, D_c i * (ballPSHConst μE (r i) Q * (a m + B_c i) ^ Q)
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ by
    have hball_nn : 0 ≤ ballPSHConst μE (r i) Q := by
      unfold ballPSHConst
      have := (disc2DConst_pos (Q := Q) (hr₀_pos (p i))).le
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (hr₀_pos (p i)).le _))
        this)
        ENNReal.toReal_nonneg
    exact mul_nonneg (hD_nn i) (mul_nonneg hball_nn (Real.rpow_nonneg (add_nonneg (ha_nn m) (hB_nn
      i)) _))
  refine ⟨C, hC_nn, fun φ hφ hφ_le ⟨x₀, hx₀⟩ ↦ ?_⟩
  -- Propagate `-φ ≤ a m` to every chart `V i` via connectedness.
  have hall_chart : ∀ i : Fin m, ∃ x ∈ V i, -φ x ≤ a m := by
    refine finset_connected_step_cover (fun i ↦ hV₀_open (p i)) (fun i ↦ ⟨p i,
      hV₀_mem (p i)⟩) hcover
      (P := fun k i ↦ ∃ x ∈ V i, -φ x ≤ a k) ?_ (fun k i ⟨x, hx, hle⟩ ↦ ⟨x, hx,
        hle.trans (ha_mono k)⟩) ?_
    · obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hcover ▸ mem_univ x₀)
      exact ⟨i₀, x₀, hi₀, by simp [a, hx₀]⟩
    · intro k i j ⟨x, hx, hle⟩ hne
      obtain ⟨hu_c2, hu_np, hu_psh, hu0, hu_cmp⟩ := hlocal_psh i φ hφ hφ_le x hx
      set z₀ := extChartAt 𝓘(ℂ, E) (p i) x
      let W : Set E := extChartAt 𝓘(ℂ, E) (p i) '' (V i ∩ V j)
      have hW_open : IsOpen W := by
        have hsub : V i ∩ V j ⊆ (extChartAt 𝓘(ℂ, E) (p i)).source :=
          inter_subset_left.trans inter_subset_left
        have hopen_int : IsOpen (V i ∩ V j) := (hV₀_open (p i)).inter (hV₀_open (p j))
        have heq : W = (extChartAt 𝓘(ℂ, E) (p i)).target ∩ (extChartAt 𝓘(ℂ,
          E) (p i)).symm ⁻¹' (V i ∩ V j) := by
          ext y; constructor
          · rintro ⟨w, hw, rfl⟩
            exact ⟨(extChartAt 𝓘(ℂ, E) (p i)).map_source (hsub hw), by
              rwa [mem_preimage, (extChartAt 𝓘(ℂ, E) (p i)).left_inv (hsub hw)]⟩
          · rintro ⟨hy, hmem⟩
            exact ⟨(extChartAt 𝓘(ℂ, E) (p i)).symm y, hmem, (extChartAt 𝓘(ℂ, E) (p i)).right_inv hy⟩
        rw [heq]; exact (continuousOn_extChartAt_symm (I := 𝓘(ℂ, E)) (p i)).isOpen_inter_preimage
          (isOpen_extChartAt_target (I := 𝓘(ℂ, E)) (p i)) hopen_int
      have hW_sub : W ⊆ ball (extChartAt 𝓘(ℂ, E) (p i) (p i)) (r i / 2) := by
        rintro _ ⟨w, hw, rfl⟩; exact hw.1.2
      let U : Set E := (fun y ↦ y - z₀) '' W
      have hU_open : IsOpen U := (Homeomorph.subRight z₀).isOpenMap _ hW_open
      have hU_ne : U.Nonempty := (hne.image _).image _
      have hU_sub : U ⊆ ball (0 : E) (r i) := by
        rintro _ ⟨y, hy, rfl⟩; exact (hu_cmp y (hW_sub hy)).1
      have hμU : μE U = μE W := by
        have heq : U = (fun y ↦ y + z₀) ⁻¹' W := by
          ext v; simp only [U, mem_image, mem_preimage]
          exact ⟨fun ⟨x, hx, h⟩ ↦ by rwa [← h, sub_add_cancel], fun h ↦ ⟨v + z₀, h,
            add_sub_cancel_right v z₀⟩⟩
        rw [heq, MeasureTheory.measure_preimage_add_right]
      have hu0' : -(a k + B_c i) ≤
          φ ((extChartAt 𝓘(ℂ, E) (p i)).symm (z₀ + 0)) + A_c i * ψ (z₀ + 0) - B_c i := by
        linarith
      obtain ⟨v, hvU, hv_le⟩ := exists_point_neg_le_of_psh μE (hr₀_pos (p i))
        (add_nonneg (ha_nn k) (hB_nn i)) hu_c2 hu_np hu_psh hu0' hU_open hU_ne hU_sub
      obtain ⟨y, hyW, rfl⟩ := hvU
      obtain ⟨w, hw, rfl⟩ := hyW
      refine ⟨w, hw.2, ?_⟩
      have h1 := (hu_cmp _ (hW_sub ⟨w, hw, rfl⟩)).2
      rw [(extChartAt 𝓘(ℂ, E) (p i)).left_inv hw.1.1] at h1
      rw [hμU] at hv_le
      calc -φ w ≤ -(φ ((extChartAt 𝓘(ℂ, E) (p i)).symm (z₀ + (extChartAt 𝓘(ℂ, E) (p i) w - z₀))) +
              A_c i * ψ (z₀ + (extChartAt 𝓘(ℂ, E) (p i) w - z₀)) - B_c i) := h1
        _ ≤ K_pair (i, j) * (a k + B_c i) := hv_le
        _ ≤ K_max * (a k + B_max) :=
            mul_le_mul (hK_le i j) (by linarith [hB_le i]) (add_nonneg (ha_nn k) (hB_nn i))
              (by linarith)
  -- Step 6: Sum the `L^Q` chart bounds over `i : Fin m` and convert `∫⁻` to `∫`.
  have hφ_int : Integrable (fun x : M ↦ (-φ x) ^ Q) (riemannianVolume 𝓘(ℝ, E) M) :=
    (φ.contMDiff.continuous.neg.rpow_const fun _ ↦ Or.inr hQ0.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlint : (∫⁻ x, ENNReal.ofReal ((-φ x) ^ Q) ∂riemannianVolume 𝓘(ℝ, E) M) ≤ ENNReal.ofReal C :=
    by
    calc (∫⁻ x, ENNReal.ofReal ((-φ x) ^ Q) ∂riemannianVolume 𝓘(ℝ, E) M)
        = ∫⁻ x in ⋃ i : Fin m, V i, ENNReal.ofReal ((-φ x) ^ Q) ∂riemannianVolume 𝓘(ℝ, E) M := by
          rw [hcover, Measure.restrict_univ]
      _ ≤ ∑ i : Fin m, ∫⁻ x in V i, ENNReal.ofReal ((-φ x) ^ Q) ∂riemannianVolume 𝓘(ℝ, E) M :=
          (lintegral_iUnion_le _ _).trans (by rw [tsum_fintype])
      _ ≤ ∑ i : Fin m, ENNReal.ofReal (D_c i * (ballPSHConst μE (r i) Q * (a m + B_c i) ^ Q)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          obtain ⟨x, hx, hle⟩ := hall_chart i
          obtain ⟨hu_c2, hu_np, hu_psh, hu0, hu_cmp⟩ := hlocal_psh i φ hφ hφ_le x hx
          set z₀ := extChartAt 𝓘(ℂ, E) (p i) x
          change (∫⁻ x in (extChartAt 𝓘(ℝ, E) (p i)).source ∩
              extChartAt 𝓘(ℝ, E) (p i) ⁻¹' ball (extChartAt 𝓘(ℂ, E) (p i) (p i)) (r i / 2),
              ENNReal.ofReal ((-φ x) ^ Q) ∂riemannianVolume 𝓘(ℝ, E) M) ≤ _
          rw [setLIntegral_riemannianVolume_inter_preimage (I := 𝓘(ℝ, E)) (p i) isOpen_ball
            ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hr₀_pos (p
              i)]))).trans
              (hr₀_sub (p i)))]
          calc (∫⁻ y in ball (extChartAt 𝓘(ℂ, E) (p i) (p i)) (r i / 2),
                ENNReal.ofReal (chartVolumeDensity (I := 𝓘(ℝ, E)) (p i)
                  ((extChartAt 𝓘(ℝ, E) (p i)).symm y)) *
                ENNReal.ofReal ((-φ ((extChartAt 𝓘(ℝ, E) (p i)).symm y)) ^ Q) ∂μE)
              ≤ ENNReal.ofReal (D_c i) *
                  ∫⁻ y in ball (extChartAt 𝓘(ℂ, E) (p i) (p i)) (r i / 2),
                    ENNReal.ofReal ((-φ ((extChartAt 𝓘(ℂ, E) (p i)).symm y)) ^ Q) ∂μE := by
                rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                exact setLIntegral_mono' measurableSet_ball fun y hy ↦
                  mul_le_mul_left (ENNReal.ofReal_le_ofReal (hD i y hy)) _
            _ ≤ ENNReal.ofReal (D_c i) *
                  ∫⁻ v in ball (0 : E) (r i),
                    ENNReal.ofReal ((-(φ ((extChartAt 𝓘(ℂ, E) (p i)).symm (z₀ + v)) +
                      A_c i * ψ (z₀ + v) - B_c i)) ^ Q) ∂μE := by
                refine mul_le_mul_right ?_ _
                have hball_sub : ball (extChartAt 𝓘(ℂ, E) (p i) (p i)) (r i / 2) ⊆ ball z₀ (r i) :=
                  fun y hy ↦ by
                    rw [mem_ball, dist_eq_norm]; exact mem_ball_zero_iff.mp (hu_cmp y hy).1
                have htr : (∫⁻ y in ball z₀ (r i),
                    ENNReal.ofReal ((-(φ ((extChartAt 𝓘(ℂ,
                      E) (p i)).symm y) + A_c i * ψ y - B_c i)) ^ Q) ∂μE) =
                    ∫⁻ v in ball (0 : E) (r i),
                      ENNReal.ofReal ((-(φ ((extChartAt 𝓘(ℂ, E) (p i)).symm (z₀ + v)) +
                        A_c i * ψ (z₀ + v) - B_c i)) ^ Q) ∂μE := by
                  rw [← lintegral_indicator measurableSet_ball,
                    ← lintegral_indicator measurableSet_ball,
                    ← lintegral_add_left_eq_self (μ := μE) _ z₀]
                  refine lintegral_congr fun v ↦ ?_
                  by_cases hv : v ∈ ball (0 : E) (r i)
                  · rw [indicator_of_mem hv, indicator_of_mem (by simpa [mem_ball,
                    dist_eq_norm] using hv)]
                  · rw [indicator_of_notMem hv, indicator_of_notMem (by simpa [mem_ball,
                    dist_eq_norm] using hv)]
                rw [← htr]
                refine (setLIntegral_mono' measurableSet_ball fun y hy ↦
                  ?_).trans (lintegral_mono_set hball_sub)
                refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (neg_nonneg.mpr (hφ_le _)) ?_
                  hQ0.le)
                have hcmp := (hu_cmp y hy).2
                simpa only [add_sub_cancel] using hcmp
            _ ≤ ENNReal.ofReal (D_c i) * ENNReal.ofReal (ballPSHConst μE (r i) Q * (a m +
              B_c i) ^ Q) := by
                gcongr
                exact lintegral_neg_rpow_ball_le_of_psh μE (hr₀_pos (p i)) hQ
                  (add_nonneg (ha_nn m) (hB_nn i)) hu_c2 hu_np hu_psh (by linarith)
            _ = ENNReal.ofReal (D_c i * (ballPSHConst μE (r i) Q * (a m + B_c i) ^ Q)) :=
                (ENNReal.ofReal_mul (hD_nn i)).symm
      _ = ENNReal.ofReal C := by
          dsimp only [C]
          rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by
            have hball_nn : 0 ≤ ballPSHConst μE (r i) Q := by
              unfold ballPSHConst
              have := (disc2DConst_pos (Q := Q) (hr₀_pos (p i))).le
              exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (hr₀_pos (p
                i)).le _)) this)
                ENNReal.toReal_nonneg
            exact mul_nonneg (hD_nn i) (mul_nonneg hball_nn (Real.rpow_nonneg (add_nonneg (ha_nn m)
              (hB_nn i)) _))]
  rw [← ENNReal.ofReal_le_ofReal_iff hC_nn,
    ofReal_integral_eq_lintegral_ofReal hφ_int (ae_of_all _ fun x ↦
      Real.rpow_nonneg (neg_nonneg.mpr (hφ_le x)) _)]
  exact hlint

/-- Corollary of `exists_integral_neg_rpow_le_of_mem_kahlerPotentials` stated with the standard
supremum normalization `sSup (Set.range φ) = 0`. -/
theorem exists_integral_neg_rpow_le_of_mem_kahlerPotentials_sSup
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {Q : ℝ} (hQ : 1 ≤ Q) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ φ ∈ σ.kahlerPotentials, sSup (Set.range φ) = 0 →
        ∫ x, (-φ x) ^ Q ∂(Measure.map WithMetric.ofWithMetric
          (riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric))) ≤ C := by
  dsimp only
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  obtain ⟨C, hC, hbound⟩ := hσ.exists_integral_neg_rpow_le_of_mem_kahlerPotentials hQ
  refine ⟨C, hC, fun φ hφ hsup ↦ ?_⟩
  have hbdd : BddAbove (Set.range φ) := by
    rw [← Set.image_univ]; exact (isCompact_univ.image φ.contMDiff.continuous).bddAbove
  have hle : ∀ x, φ x ≤ 0 := fun x ↦ hsup ▸ le_csSup hbdd ⟨x, rfl⟩
  obtain ⟨x₀, _, hmax⟩ :=
    isCompact_univ.exists_isMaxOn univ_nonempty φ.contMDiff.continuous.continuousOn
  have hx₀ : φ x₀ = 0 := le_antisymm (hle x₀)
    (hsup ▸ csSup_le (range_nonempty φ) (by rintro _ ⟨y, rfl⟩; exact hmax (mem_univ y)))
  exact hbound φ hφ hle ⟨x₀, hx₀⟩

end SmoothTwoForm.IsKahler

end TauCeti
