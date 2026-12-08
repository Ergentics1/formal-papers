/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SharpSobolev.Sphere
public import TauCeti.Analysis.Sobolev.D1p0.Basic
public import TauCeti.Geometry.Manifold.Instances.Sphere

import PaperLib.Analysis.Sobolev.SharpSobolev.ManifoldH1Nonlinear
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.Yamabe.Bubble.Homogeneous
import TauCeti.Analysis.PDE.Yamabe.Bubble.SobolevQuotient
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Stereographic Pullback Equivalence Between `H¹(Sᵈ)` and `D^{1,2}_0(ℝᵈ)`

For dimension `d ≥ 3` and a pole `v ∈ Sᵈ = Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1`
carrying the unit round metric, this module constructs the exact stereographic conformal
equivalence between the spherical Sobolev space `TauCeti.Manifold.SobolevH1 (𝓡 d) Sᵈ` and the
homogeneous Euclidean Sobolev space
`TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2`
sending `F ↦ U_{1,0} · (F ∘ equatorialStereoInv v)`.

## Main declarations

* `TauCeti.Yamabe.inv_ofReal_criticalExponent_add_inv_finrank_eq`,
  `TauCeti.Yamabe.one_le_ofReal_criticalExponent`: Sobolev conjugacy of `criticalExponent d`
  and `2` on `EuclideanSpace ℝ (Fin d)`.
* `TauCeti.Yamabe.sharpSobolevConst`, `TauCeti.Yamabe.sharpSobolevConst_def`,
  `TauCeti.Yamabe.sharpSobolevConst_pos`, `TauCeti.Yamabe.sharpSobolevConst_eq_div`:
  the sharp Euclidean Sobolev constant `(d (d - 2) / 4) |Sᵈ| ^ (2 / d)`.
* `TauCeti.Yamabe.bubbleD1p0`, `TauCeti.Yamabe.sobolevEmbeddingL_bubbleD1p0_ae`,
  `TauCeti.Yamabe.coe_bubbleD1p0_ae`, `TauCeti.Yamabe.norm_bubbleD1p0_sq`,
  `TauCeti.Yamabe.integral_bubbleD1p0_rpow`, `TauCeti.Yamabe.inner_bubbleD1p0_eq`,
  `TauCeti.Yamabe.inner_normalizedBubbleD1p0_eq`:
  Aubin–Talenti bubbles as elements of `D1p0`, their energy, critical mass, and weak PDE identity.
* `TauCeti.Yamabe.ae_comp_equatorialStereoInv_iff`, `TauCeti.Yamabe.stereoToD1p0`,
  `TauCeti.Yamabe.norm_stereoToD1p0_sq`, `TauCeti.Yamabe.inner_stereoToD1p0`,
  `TauCeti.Yamabe.continuous_stereoToD1p0`, `TauCeti.Yamabe.continuous_stereoToD1p0_symm`,
  `TauCeti.Yamabe.sobolevEmbeddingL_stereoToD1p0_ae`,
  `TauCeti.Yamabe.integral_abs_rpow_sobolevEmbeddingL_stereoToD1p0`,
  `TauCeti.Yamabe.eLpNorm_sobolevEmbeddingL_stereoToD1p0`,
  `TauCeti.Yamabe.stereoToD1p0_ofSmooth_const_one`,
  `TauCeti.Yamabe.nonneg_sobolevEmbeddingL_stereoToD1p0_iff`:
  the conformal stereographic equivalence `H¹(Sᵈ) ≃ₗ[ℝ] D^{1,2}_0(ℝᵈ)`.
* `TauCeti.Yamabe.sharpSobolev_d1p0`: the sharp Euclidean Sobolev inequality on all of `D1p0`.
* `TauCeti.Yamabe.posPartD1p0`, `TauCeti.Yamabe.negPartD1p0`,
  `TauCeti.Yamabe.posPartD1p0_sub_negPartD1p0`, `TauCeti.Yamabe.posPartD1p0_zero`,
  `TauCeti.Yamabe.negPartD1p0_zero`, `TauCeti.Yamabe.sobolevEmbeddingL_posPartD1p0_ae`,
  `TauCeti.Yamabe.sobolevEmbeddingL_negPartD1p0_ae`,
  `TauCeti.Yamabe.norm_posPartD1p0_sq_add_norm_negPartD1p0_sq_le`:
  positive and negative parts in `D1p0` with Dirichlet energy splitting.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold NNReal

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

namespace TauCeti.Yamabe

open TauCeti.Manifold

/-! ### 1. Sharp Euclidean Sobolev constant and conjugate exponent -/

/-- The critical exponent `criticalExponent d` is Sobolev conjugate to `2` on
`EuclideanSpace ℝ (Fin d)` for `d > 2`. -/
theorem inv_ofReal_criticalExponent_add_inv_finrank_eq {d : ℕ} (hd : 2 < d) :
    (ENNReal.ofReal (criticalExponent d))⁻¹ +
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  rw [finrank_euclideanSpace_fin]
  exact inv_ofReal_criticalExponent_add_inv_eq_inv hd

/-- For `d > 2`, `1 ≤ ENNReal.ofReal (criticalExponent d)`. -/
theorem one_le_ofReal_criticalExponent {d : ℕ} (hd : 2 < d) :
    1 ≤ ENNReal.ofReal (criticalExponent d) := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith [two_lt_criticalExponent hd])

/-- The **sharp Euclidean Sobolev constant** `(d (d - 2) / 4) * |Sᵈ| ^ (2 / d)` in dimension `d`. -/
def sharpSobolevConst (d : ℕ) : ℝ :=
  ((d : ℝ) * (d - 2) / 4) * roundSphereVolume d ^ (2 / (d : ℝ))

/-- Unfolding lemma for `TauCeti.Yamabe.sharpSobolevConst`. -/
theorem sharpSobolevConst_def (d : ℕ) :
    sharpSobolevConst d = ((d : ℝ) * (d - 2) / 4) * roundSphereVolume d ^ (2 / (d : ℝ)) :=
  (rfl)

/-- The sharp Euclidean Sobolev constant is strictly positive for `d > 2`. -/
theorem sharpSobolevConst_pos {d : ℕ} (hd : 2 < d) : 0 < sharpSobolevConst d := by
  have hd' : (2 : ℝ) < d := by exact_mod_cast hd
  rw [sharpSobolevConst_def]
  have hvol : 0 < roundSphereVolume d := roundSphereVolume_pos d
  have hsub : 0 < (d : ℝ) - 2 := by linarith
  positivity

/-- The sharp Euclidean Sobolev constant equals `Y(Sᵈ) / a_d` for `d > 2`. -/
theorem sharpSobolevConst_eq_div {d : ℕ} (hd : 2 < d) :
    sharpSobolevConst d = sphereYamabeConstant d / conformalCoefficient d := by
  have hd' : (2 : ℝ) < d := by exact_mod_cast hd
  have h1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (d : ℝ) - 2 ≠ 0 := by linarith
  rw [sharpSobolevConst_def, sphereYamabeConstant_def, conformalCoefficient_def]
  field_simp

/-! ### 2. Aubin–Talenti bubbles in `D1p0` -/

/-- Transport `sobolevEmbeddingL` along an equality of target exponents `pstar₁ = pstar₂`. -/
private theorem sobolevEmbeddingL_congr_pstar_ae {d : ℕ} {pstar₁ pstar₂ : ℝ≥0∞}
    (hp : pstar₁ = pstar₂)
    (h₁ : pstar₁⁻¹ + (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    (h₂ : pstar₂⁻¹ + (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2) :
    (D1p0.sobolevEmbeddingL h₁ u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      D1p0.sobolevEmbeddingL h₂ u := by
  subst hp
  rfl

/-- Helper: `volume.restrict ↑(⊤ : Opens _) = volume`. -/
private theorem volume_restrict_top_eq (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) =
      volume := by
  rw [Opens.coe_top, Measure.restrict_univ]

/-- The **Aubin–Talenti bubble** `U_{t, b}` as an element of the homogeneous Sobolev space
`D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2` for `d > 2` and `t > 0`. -/
def bubbleD1p0 (d : ℕ) (hd : 2 < d) (t : ℝ) (ht : 0 < t)
    (b : EuclideanSpace ℝ (Fin d)) :
    D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2 :=
  (exists_sobolevEmbeddingL_ae_eq_bubble (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (by rwa [finrank_euclideanSpace_fin]) ht b).choose

/-- The Sobolev embedding of `bubbleD1p0 d hd t ht b` agrees a.e. with `bubble t b`. -/
theorem sobolevEmbeddingL_bubbleD1p0_ae {d : ℕ} (hd : 2 < d) {t : ℝ} (ht : 0 < t)
    (b : EuclideanSpace ℝ (Fin d)) :
    (D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
        (bubbleD1p0 d hd t ht b) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      bubble t b := by
  have hspec := (exists_sobolevEmbeddingL_ae_eq_bubble
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (by rwa [finrank_euclideanSpace_fin]) ht b).choose_spec.1
  have hcongr := sobolevEmbeddingL_congr_pstar_ae
    (congrArg (fun k ↦ ENNReal.ofReal (criticalExponent k))
      (finrank_euclideanSpace_fin (n := d)).symm)
    (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
    (inv_ofReal_criticalExponent_add_inv_eq_inv
      (by rwa [finrank_euclideanSpace_fin] : 2 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d))))
    (bubbleD1p0 d hd t ht b)
  exact hcongr.trans hspec

/-- The recorded gradient of `bubbleD1p0 d hd t ht b` agrees a.e. with `∇ (bubble t b)`. -/
theorem coe_bubbleD1p0_ae {d : ℕ} (hd : 2 < d) {t : ℝ} (ht : 0 < t)
    (b : EuclideanSpace ℝ (Fin d)) :
    ((bubbleD1p0 d hd t ht b : Lp (EuclideanSpace ℝ (Fin d)) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))))) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume]
      ∇ (bubble t b) :=
  (exists_sobolevEmbeddingL_ae_eq_bubble (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (by rwa [finrank_euclideanSpace_fin]) ht b).choose_spec.2

/-- The squared `D^{1,2}_0` norm of every Aubin–Talenti bubble is `(d (d - 2) / 4) |Sᵈ|`. -/
theorem norm_bubbleD1p0_sq {d : ℕ} (hd : 2 < d) {t : ℝ} (ht : 0 < t)
    (b : EuclideanSpace ℝ (Fin d)) :
    ‖bubbleD1p0 d hd t ht b‖ ^ 2 = ((d : ℝ) * (d - 2) / 4) * roundSphereVolume d := by
  rw [← real_inner_self_eq_norm_sq, D1p0.inner_def]
  have hint :
      ∫ x in ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))),
          ⟪((bubbleD1p0 d hd t ht b : Lp (EuclideanSpace ℝ (Fin d)) 2
              ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
                ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _))) :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x,
            ((bubbleD1p0 d hd t ht b : Lp (EuclideanSpace ℝ (Fin d)) 2
              ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
                ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _))) :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x⟫_ℝ =
        ∫ x in ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))),
          ‖fderiv ℝ (bubble t b) x‖ ^ 2 := by
    refine setIntegral_congr_ae (⊤ : Opens _).isOpen.measurableSet ?_
    filter_upwards [coe_bubbleD1p0_ae hd ht b] with x hx _
    rw [hx, real_inner_self_eq_norm_sq, norm_gradient_eq_norm_fderiv]
  rw [hint, Opens.coe_top, setIntegral_univ]
  have hE := conformalCoefficient_mul_integral_norm_fderiv_bubble_sq_eq_roundSphereVolume
    (E := EuclideanSpace ℝ (Fin d)) (by rwa [finrank_euclideanSpace_fin]) ht b
  rw [finrank_euclideanSpace_fin] at hE
  have hd' : (2 : ℝ) < d := by exact_mod_cast hd
  have ha : conformalCoefficient d ≠ 0 := (conformalCoefficient_pos hd).ne'
  have h1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (d : ℝ) - 2 ≠ 0 := by linarith
  apply mul_left_cancel₀ ha
  rw [hE, conformalCoefficient_def]
  field_simp

/-- The critical `L^{p_d}` mass of every Aubin–Talenti bubble in `D1p0` is `|Sᵈ|`. -/
theorem integral_bubbleD1p0_rpow {d : ℕ} (hd : 2 < d) {t : ℝ} (ht : 0 < t)
    (b : EuclideanSpace ℝ (Fin d)) :
    ∫ x, |D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
        (bubbleD1p0 d hd t ht b) x| ^ criticalExponent d =
      roundSphereVolume d := by
  have hcongr : ∫ x, |D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
        (bubbleD1p0 d hd t ht b) x| ^ criticalExponent d =
      ∫ x, bubble t b x ^ criticalExponent d := by
    refine integral_congr_ae ?_
    filter_upwards [sobolevEmbeddingL_bubbleD1p0_ae hd ht b] with x hx
    rw [hx, abs_of_pos (bubble_pos ht b x)]
  rw [hcongr]
  have h := integral_bubble_rpow_criticalExponent_eq_roundSphereVolume
    (E := EuclideanSpace ℝ (Fin d)) (by rw [finrank_euclideanSpace_fin]; omega)
    (by rw [finrank_euclideanSpace_fin]; omega) ht b
  rwa [finrank_euclideanSpace_fin] at h

/-- Helper: transport `∀ᵐ x ∂(volume.restrict ↑⊤), P x` to `∀ᵐ x ∂volume, P x`. -/
private theorem ae_of_ae_restrict_top {d : ℕ} {P : EuclideanSpace ℝ (Fin d) → Prop}
    (h : ∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))), P x) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), P x := by
  rwa [volume_restrict_top_eq] at h

/-- **Weak PDE identity for Aubin–Talenti bubbles on `D1p0`**: for every `f ∈ D^{1,2}_0(ℝᵈ)`,
`⟪f, U_{t,b}⟫ = (d (d - 2) / 4) ∫ f · U_{t,b}^{p_d - 1}`. -/
theorem inner_bubbleD1p0_eq {d : ℕ} (hd : 2 < d) {t : ℝ} (ht : 0 < t)
    (b : EuclideanSpace ℝ (Fin d))
    (f : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2) :
    ⟪f, bubbleD1p0 d hd t ht b⟫_ℝ =
      ((d : ℝ) * (d - 2) / 4) *
        ∫ x, D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd) f x *
          bubble t b x ^ (criticalExponent d - 1) := by
  set p := criticalExponent d
  set q := p / (p - 1)
  set pstar : ℝ≥0∞ := ENNReal.ofReal p
  set qstar : ℝ≥0∞ := ENNReal.ofReal q
  have hp_gt2 : 2 < p := two_lt_criticalExponent hd
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := div_pos hp_pos (by linarith)
  have hq_real : qstar.toReal = q := ENNReal.toReal_ofReal hq_pos.le
  have hq_ne_zero : qstar ≠ 0 := (ENNReal.ofReal_pos.2 hq_pos).ne'
  have hq_ne_top : qstar ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hmem_pow : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ bubble t b x ^ (p - 1)) qstar
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [volume_restrict_top_eq]
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ bubble t b x ^ (p - 1)) :=
      (contDiff_bubble (m := 0) t b).continuous.rpow_const fun x ↦
        Or.inl (bubble_pos ht b x).ne'
    rw [← integrable_norm_rpow_iff hcont.aestronglyMeasurable hq_ne_zero hq_ne_top, hq_real]
    have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ bubble t b x ^ p) := by
      have h := integrable_bubble_rpow_criticalExponent
        (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (by rw [finrank_euclideanSpace_fin]; omega)
        (by rw [finrank_euclideanSpace_fin]; omega) ht b
      rwa [finrank_euclideanSpace_fin] at h
    refine hint.congr (.of_forall fun x ↦ ?_)
    dsimp only
    have hpos := bubble_pos ht b x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le,
      mul_div_cancel₀ _ (by linarith : p - 1 ≠ 0)]
  have htriple : qstar.HolderConjugate pstar := by
    refine ⟨?_⟩
    have hp1' : p - 1 ≠ 0 := by linarith
    rw [inv_one, ← ENNReal.ofReal_inv_of_pos hq_pos, ← ENNReal.ofReal_inv_of_pos hp_pos,
      ← ENNReal.ofReal_add (inv_nonneg.2 hq_pos.le) (inv_nonneg.2 hp_pos.le),
      show q⁻¹ + p⁻¹ = 1 by dsimp only [q]; field_simp [hp_pos.ne', hp1']; ring,
      ENNReal.ofReal_one]
  have hp_ge1 : Fact (1 ≤ pstar) := ⟨one_le_ofReal_criticalExponent hd⟩
  have hq_ge1 : Fact (1 ≤ qstar) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by
      rw [show q = p / (p - 1) from rfl, le_div_iff₀ (by linarith)]
      linarith)⟩
  let Φ : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2 →L[ℝ] ℝ :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))))
      qstar pstar (hmem_pow.toLp _)).comp
      (D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd))
  have hΦ_apply (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2) :
      Φ u = ∫ x, D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd) u x *
        bubble t b x ^ (p - 1) := by
    simp only [Φ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral,
      volume_restrict_top_eq]
    refine integral_congr_ae ?_
    filter_upwards [ae_of_ae_restrict_top hmem_pow.coeFn_toLp] with x hx
    rw [ContinuousLinearMap.mul_apply', hx, mul_comm]
  have hcont_rhs : Continuous (fun u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (⊤ : Opens _) 2 ↦
      ((d : ℝ) * (d - 2) / 4) *
        ∫ x, D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd) u x *
          bubble t b x ^ (p - 1)) := by
    have hc : Continuous (fun u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d)))
          (⊤ : Opens _) 2 ↦ ((d : ℝ) * (d - 2) / 4) * Φ u) :=
      continuous_const.mul Φ.continuous
    simpa only [hΦ_apply] using hc
  have hcont_lhs : Continuous (fun u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (⊤ : Opens _) 2 ↦ ⟪u, bubbleD1p0 d hd t ht b⟫_ℝ) :=
    continuous_id.inner continuous_const
  refine (D1p0.denseRange_ofTestFunctionₗ
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (Omega := ⊤) (p := 2)).induction_on f
    (isClosed_eq hcont_lhs hcont_rhs) fun φ ↦ ?_
  rw [D1p0.inner_def]
  have hlhs :
      ∫ x in ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))),
          ⟪((D1p0.ofTestFunctionₗ (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2 φ :
              Lp (EuclideanSpace ℝ (Fin d)) 2
                ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
                  ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _))) :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x,
            ((bubbleD1p0 d hd t ht b : Lp (EuclideanSpace ℝ (Fin d)) 2
              ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
                ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _))) :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x⟫_ℝ =
        ∫ x in ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))),
          ⟪∇ (bubble t b) x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ := by
    refine setIntegral_congr_ae (⊤ : Opens _).isOpen.measurableSet ?_
    have hφ_ae := ae_of_ae_restrict_top (gradientTestFunctionLp_apply_ae
      (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (Omega := ⊤) 2 φ)
    filter_upwards [hφ_ae, coe_bubbleD1p0_ae hd ht b] with x hφx hbx _
    rw [D1p0.coe_ofTestFunctionₗ, hφx, hbx, real_inner_comm]
  rw [hlhs]
  conv_lhs => rw [Opens.coe_top, setIntegral_univ]
  rw [integral_inner_gradient_eq_neg_integral_mul_laplacian
    (contDiff_bubble t b) (φ.contDiff.of_le (by simp)) φ.hasCompactSupport, ← integral_neg]
  have hlap : ∫ x, -((φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
        Laplacian.laplacian (bubble t b) x) =
      ((d : ℝ) * (d - 2) / 4) *
        ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * bubble t b x ^ (p - 1) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hl := laplacian_bubble (E := EuclideanSpace ℝ (Fin d)) ht b x
    rw [finrank_euclideanSpace_fin] at hl
    rw [hl]; ring
  rw [hlap]
  congr 1
  refine integral_congr_ae ?_
  have hφ_emb := ae_of_ae_restrict_top (testFunctionLp_apply_ae
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (Omega := ⊤) pstar φ)
  filter_upwards [hφ_emb] with x hx
  rw [D1p0.sobolevEmbeddingL_ofTestFunctionₗ ENNReal.ofReal_ne_top
    (inv_ofReal_criticalExponent_add_inv_finrank_eq hd), hx]

/-- **Normalized weak PDE identity for unit-`L^{p_d}` Aubin–Talenti bubbles**:
for `c = |Sᵈ| ^ (-(d - 2) / (2 d))` (so `‖c • U_{t,b}‖_{L^{p_d}} = 1`),
`⟪f, c • U_{t,b}⟫ = S_d * ∫ f · (c U_{t,b})^{p_d - 1}`. -/
theorem inner_normalizedBubbleD1p0_eq {d : ℕ} (hd : 2 < d) {t : ℝ} (ht : 0 < t)
    (b : EuclideanSpace ℝ (Fin d))
    (f : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2) :
    let c : ℝ := roundSphereVolume d ^ (-(((d : ℝ) - 2) / (2 * d)))
    ⟪f, c • bubbleD1p0 d hd t ht b⟫_ℝ =
      sharpSobolevConst d *
        ∫ x, D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd) f x *
          (c * bubble t b x) ^ (criticalExponent d - 1) := by
  intro c
  have hvol : 0 < roundSphereVolume d := roundSphereVolume_pos d
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hvol _
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hd2_ne : (d : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hcpow : c ^ (criticalExponent d - 1) =
      roundSphereVolume d ^ (-(((d : ℝ) + 2) / (2 * d))) := by
    dsimp only [c]
    rw [← Real.rpow_mul hvol.le, criticalExponent_def]
    congr 1
    field_simp [hd_ne, hd2_ne]
    ring
  have hsc : sharpSobolevConst d * c ^ (criticalExponent d - 1) =
      ((d : ℝ) * (d - 2) / 4) * c := by
    rw [sharpSobolevConst_def, hcpow, mul_assoc, ← Real.rpow_add hvol]
    dsimp only [c]
    congr 2
    field_simp [hd_ne]
    ring
  rw [inner_smul_right, inner_bubbleD1p0_eq hd ht b f]
  have hint :
      ∫ x, D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd) f x *
          (c * bubble t b x) ^ (criticalExponent d - 1) =
        c ^ (criticalExponent d - 1) *
          ∫ x, D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd) f x *
            bubble t b x ^ (criticalExponent d - 1) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.mul_rpow hc_pos.le (bubble_pos ht b x).le]
    ring
  rw [hint, ← mul_assoc (sharpSobolevConst d), hsc]
  ring

/-! ### 3. Conformal stereographic equivalence `H¹(Sᵈ) ≃ₗ[ℝ] D^{1,2}_0(ℝᵈ)` -/

section ConformalEquivalence

/-- Pullback of a `riemannianVolume`-a.e. property along `equatorialStereoInv v` is `volume`-a.e.,
and conversely. -/
theorem ae_comp_equatorialStereoInv_iff {d : ℕ} (hd : 0 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    {P : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → Prop} :
    (∀ᵐ y : EuclideanSpace ℝ (Fin d), P (equatorialStereoInv d v y)) ↔
      ∀ᵐ x ∂riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1), P x := by
  set w : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun y ↦ ENNReal.ofReal ((2 / (1 + ‖y‖ ^ 2)) ^ d)
  have hw_meas : Measurable w :=
    ENNReal.continuous_ofReal.measurable.comp
      ((continuous_const.div (continuous_const.add (continuous_norm.pow 2))
        fun y ↦ ne_of_gt (by positivity : 0 < 1 + ‖y‖ ^ 2)).pow d).measurable
  have hw_pos : ∀ y, w y ≠ 0 := fun y ↦ (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [← map_withDensity_equatorialStereoInv d hd v,
    (measurableEmbedding_equatorialStereoInv d v).ae_map_iff,
    ae_withDensity_iff hw_meas]
  exact ⟨fun h ↦ h.mono fun y hy _ ↦ hy, fun h ↦ h.mono fun y hy ↦ hy (hw_pos y)⟩

/-- Uniform gradient domination for `χ (R⁻¹ • ·)` multiplied by `bubble 1 0`, for `R ≥ 1`. -/
private theorem exists_bound_fderiv_cutoff_mul_bubble' {d : ℕ} (hd : 2 < d)
    (χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ y : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (fun z ↦ χ (R⁻¹ • z)) y‖ * bubble 1 0 y ≤
        K * ‖fderiv ℝ (bubble 1 0) y‖ := by
  have hd' : 0 < (d : ℝ) - 2 := sub_pos.2 (by exact_mod_cast hd)
  obtain ⟨C, hC⟩ := (continuous_norm.mul
    ((χ.contDiff : ContDiff ℝ ∞ χ).continuous_fderiv
      (by simp)).norm).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ).norm.mul_left
  have hC0 : 0 ≤ C := by simpa using hC 0
  let A : ℝ := (1 + χ.rIn ^ 2) / (χ.rIn ^ 2 * ((d : ℝ) - 2))
  have hA : 0 ≤ A := by have := χ.rIn_pos; positivity
  refine ⟨C * A, mul_nonneg hC0 hA, fun {R} hR y ↦ ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  by_cases hy : χ.rIn ≤ ‖y‖
  · have hfd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ χ (R⁻¹ • z)) y =
        R⁻¹ • fderiv ℝ (χ : EuclideanSpace ℝ (Fin d) → ℝ) (R⁻¹ • y) := by
      have hc := fderiv_comp y ((χ.contDiff : ContDiff ℝ ∞ χ).differentiable (by simp) _)
        (differentiable_id.const_smul R⁻¹).differentiableAt
      rw [fderiv_const_smul (differentiable_id y), fderiv_id] at hc
      simpa only [Function.comp_def, Pi.smul_apply, id_eq,
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] using hc
    have hs : ‖fderiv ℝ (fun z ↦ χ (R⁻¹ • z)) y‖ * ‖y‖ ≤ C := by
      rw [hfd, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR0.le)]
      have h1 := (Real.le_norm_self _).trans (hC (R⁻¹ • y))
      simp only [Pi.mul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR0.le)] at h1
      linarith
    have hbub : bubble 1 0 y ≤ A * ‖y‖ * ‖fderiv ℝ (bubble 1 0) y‖ := by
      have hnorm := norm_fderiv_bubble (E := EuclideanSpace ℝ (Fin d)) one_pos 0 y
      rw [finrank_euclideanSpace_fin, sub_zero, one_pow, abs_of_pos hd'] at hnorm
      have h1 : 1 + ‖y‖ ^ 2 ≤ ((1 + χ.rIn ^ 2) / χ.rIn ^ 2) * ‖y‖ ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos χ.rIn_pos)]
        nlinarith [(sq_le_sq₀ χ.rIn_pos.le (norm_nonneg y)).2 hy]
      have hr2 : χ.rIn ^ 2 ≠ 0 := (sq_pos_of_pos χ.rIn_pos).ne'
      rw [hnorm, show A * ‖y‖ * (((d : ℝ) - 2) * bubble 1 0 y * ‖y‖ / (1 + ‖y‖ ^ 2)) =
          bubble 1 0 y * (((1 + χ.rIn ^ 2) / χ.rIn ^ 2) * ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2) by
            dsimp only [A]; field_simp,
        le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left h1 (bubble_pos one_pos 0 y).le
    calc ‖fderiv ℝ (fun z ↦ χ (R⁻¹ • z)) y‖ * bubble 1 0 y
        ≤ ‖fderiv ℝ (fun z ↦ χ (R⁻¹ • z)) y‖ * (A * ‖y‖ * ‖fderiv ℝ (bubble 1 0) y‖) :=
          mul_le_mul_of_nonneg_left hbub (norm_nonneg _)
      _ = (‖fderiv ℝ (fun z ↦ χ (R⁻¹ • z)) y‖ * ‖y‖) * A * ‖fderiv ℝ (bubble 1 0) y‖ := by ring
      _ ≤ C * A * ‖fderiv ℝ (bubble 1 0) y‖ := by gcongr
  · have hball : R⁻¹ • y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) χ.rIn := by
      simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR0.le)]
      exact (mul_le_of_le_one_left (norm_nonneg y) (inv_le_one_of_one_le₀ hR)).trans_lt
        (lt_of_not_ge hy)
    have hev : (fun z : EuclideanSpace ℝ (Fin d) ↦ χ (R⁻¹ • z)) =ᶠ[𝓝 y] 1 :=
      (continuous_const_smul R⁻¹).continuousAt.eventually (χ.eventuallyEq_one_of_mem_ball hball)
    rw [show fderiv ℝ (fun z ↦ χ (R⁻¹ • z)) y = 0 by simpa using hev.fderiv_eq (𝕜 := ℝ),
      norm_zero, zero_mul]
    exact mul_nonneg (mul_nonneg hC0 hA) (norm_nonneg _)

/-- For any smooth function `u` on `Sᵈ`, `y ↦ U_{1,0}(y) * u(Φ y)` is represented by an element of
`D1p0 volume ⊤ 2` whose recorded gradient is its classical gradient. -/
private theorem exists_d1p0_bubble_mul_comp_stereo {d : ℕ} (hd : 2 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (u : C^∞⟮𝓡 d, sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1; ℝ⟯) :
    ∃ f : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2,
      (D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd) f :
          EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        (fun y ↦ bubble 1 0 y * u (equatorialStereoInv d v y)) ∧
      ((f : Lp (EuclideanSpace ℝ (Fin d)) 2
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
            ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))))) :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume]
        ∇ (fun y ↦ bubble 1 0 y * u (equatorialStereoInv d v y)) := by
  let U : EuclideanSpace ℝ (Fin d) → ℝ := bubble 1 0
  let Φ := equatorialStereoInv d v
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ U y * u (Φ y)
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, one_pos, one_lt_two⟩
  have hU_inf : ContDiff ℝ ∞ U := contDiff_bubble 1 0
  have huΦ_inf : ContDiff ℝ ∞ (u ∘ Φ) :=
    (u.contMDiff.comp ((contMDiff_equatorialStereoInv d v).of_le le_top)).contDiff
  have hw_inf : ContDiff ℝ ∞ w := hU_inf.mul huΦ_inf
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (map_continuous u).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM v (mem_univ v))
  have hU_mem : MemLp U (ENNReal.ofReal (criticalExponent d)) volume := by
    have h := memLp_bubble (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (by rwa [finrank_euclideanSpace_fin]) one_pos (0 : EuclideanSpace ℝ (Fin d))
    rwa [finrank_euclideanSpace_fin] at h
  have hdU_mem : MemLp (fderiv ℝ U) 2 volume :=
    memLp_fderiv_bubble (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (by rwa [finrank_euclideanSpace_fin]) one_pos 0
  have hw_mem : MemLp w (ENNReal.ofReal (criticalExponent d)) volume := by
    refine (hU_mem.const_mul M).mono' hw_inf.continuous.aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (bubble_pos one_pos 0 y), mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hM (Φ y) (mem_univ _))
      (bubble_pos one_pos 0 y).le
  have hdw_int : Integrable (fun y ↦ ‖fderiv ℝ w y‖ ^ 2) volume := by
    have hsq_int : Integrable (fun y ↦ U y ^ 2 * ‖fderiv ℝ (u ∘ Φ) y‖ ^ 2) volume := by
      have hs : Integrable (fun x ↦ ‖mgradient (𝓡 d) u x‖ ^ 2)
          (riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :=
        (continuous_norm_sq_mgradient
          (u.contMDiff.of_le (by simp))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← map_withDensity_equatorialStereoInv d (by omega) v] at hs
      have hmeas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
            ENNReal.ofReal ((2 / (1 + ‖y‖ ^ 2)) ^ d)) :=
        ENNReal.continuous_ofReal.measurable.comp
          ((continuous_const.div (continuous_const.add (continuous_norm.pow 2))
            fun y ↦ ne_of_gt (by positivity : 0 < 1 + ‖y‖ ^ 2)).pow d).measurable
      refine ((integrable_withDensity_iff hmeas
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).1
          ((measurableEmbedding_equatorialStereoInv d v).integrable_map_iff.1 hs)).congr
        (.of_forall fun y ↦ ?_)
      dsimp only [Function.comp_apply, Φ]
      have hlam : 0 < 2 / (1 + ‖y‖ ^ 2) := by positivity
      have hU2 : U y ^ 2 = (2 / (1 + ‖y‖ ^ 2)) ^ (d - 2) := by
        have h := bubble_sq (E := EuclideanSpace ℝ (Fin d))
          (by rw [finrank_euclideanSpace_fin]; omega) zero_le_one 0 y
        simpa [finrank_euclideanSpace_fin, U] using h
      rw [ENNReal.toReal_ofReal (by positivity),
        norm_mgradient_equatorialStereoInv_sq v
          ((u.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero _),
        hU2, zpow_neg, zpow_two, ← sq,
        show (2 / (1 + ‖y‖ ^ 2)) ^ d =
            (2 / (1 + ‖y‖ ^ 2)) ^ (d - 2) * (2 / (1 + ‖y‖ ^ 2)) ^ 2 by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]]
      field_simp [hlam.ne']
    have hdU_int : Integrable (fun y ↦ ‖fderiv ℝ U y‖ ^ 2) volume :=
      integrable_norm_fderiv_bubble_sq (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (by rwa [finrank_euclideanSpace_fin]) one_pos 0
    refine ((hsq_int.const_mul 2).add ((hdU_int.const_mul (M ^ 2)).const_mul 2)).mono'
      ((hw_inf.continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hfd : fderiv ℝ w y = U y • fderiv ℝ (u ∘ Φ) y + u (Φ y) • fderiv ℝ U y :=
      fderiv_mul (hU_inf.differentiable (by simp) y) (huΦ_inf.differentiable (by simp) y)
    have htri : ‖fderiv ℝ w y‖ ≤ U y * ‖fderiv ℝ (u ∘ Φ) y‖ + M * ‖fderiv ℝ U y‖ := by
      rw [hfd]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (bubble_pos one_pos 0 y).le]
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hM (Φ y) (mem_univ _))
          (norm_nonneg _)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (U y * ‖fderiv ℝ (u ∘ Φ) y‖ - M * ‖fderiv ℝ U y‖)]
  have hgrad_mem : MemLp (∇ w) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm
      ((hw_inf.gradient_right (m := 0) (by simp)).continuous.aestronglyMeasurable)).2 ?_
    exact hdw_int.congr (.of_forall fun y ↦ by dsimp only; rw [norm_gradient_eq_norm_fderiv])
  let φ_fn (k : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ χ ((((k : ℝ) + 1)⁻¹) • y) * w y
  have hφ_sm (k : ℕ) : ContDiff ℝ ∞ (φ_fn k) :=
    (χ.contDiff.comp (contDiff_const_smul _)).mul hw_inf
  have hφ_cs (k : ℕ) : HasCompactSupport (φ_fn k) :=
    (χ.hasCompactSupport.comp_smul (by positivity : ((k : ℝ) + 1)⁻¹ ≠ 0)).mul_right
  let φ (k : ℕ) : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
    ⟨φ_fn k, hφ_sm k, hφ_cs k, subset_univ _⟩
  have hφ_ev (y : EuclideanSpace ℝ (Fin d)) : ∀ᶠ k : ℕ in atTop, φ_fn k =ᶠ[𝓝 y] w := by
    have hlim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • y) atTop (𝓝 0) := by
      simpa only [one_div, zero_smul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const y
    filter_upwards [hlim.eventually (ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) χ.rIn_pos)] with
      k hk
    filter_upwards [(continuous_const_smul ((k : ℝ) + 1)⁻¹).continuousAt.eventually
      (χ.eventuallyEq_one_of_mem_ball hk)] with z hz
    simp only [φ_fn, Pi.one_apply] at hz ⊢
    rw [hz, one_mul]
  have hfun : Tendsto (fun k ↦ eLpNorm ((φ k : EuclideanSpace ℝ (Fin d) → ℝ) - w)
        (ENNReal.ofReal (criticalExponent d)) volume) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) ENNReal.ofReal_ne_top
      (.of_forall fun k ↦ (hφ_sm k).continuous.aestronglyMeasurable) (hU_mem.norm.const_smul M)
      (.of_forall fun k ↦ .of_forall fun y ↦ ?_)
      (.of_forall fun y ↦ tendsto_const_nhds.congr'
        ((hφ_ev y).mono fun k hk ↦ (hk.self_of_nhds).symm))
    simp only [ENNReal.coe_one, one_mul, Pi.smul_apply, smul_eq_mul,
      Real.eNorm_of_nonneg (mul_nonneg hM0 (norm_nonneg _)), ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    change |χ (((k : ℝ) + 1)⁻¹ • y) * w y - w y| ≤ M * ‖U y‖
    rw [show χ (((k : ℝ) + 1)⁻¹ • y) * w y - w y = (χ (((k : ℝ) + 1)⁻¹ • y) - 1) * w y by ring,
      abs_mul, abs_mul, Real.norm_of_nonneg (bubble_pos one_pos 0 y).le,
      abs_of_pos (bubble_pos one_pos 0 y)]
    have hχ1 : |χ (((k : ℝ) + 1)⁻¹ • y) - 1| ≤ 1 :=
      abs_le.2 ⟨by linarith [χ.nonneg (x := ((k : ℝ) + 1)⁻¹ • y)],
        by linarith [χ.le_one (x := ((k : ℝ) + 1)⁻¹ • y)]⟩
    have huM : |u (Φ y)| ≤ M := by simpa [Real.norm_eq_abs] using hM (Φ y) (mem_univ _)
    exact (mul_le_mul hχ1 (mul_le_mul_of_nonneg_left huM (bubble_pos one_pos 0 y).le)
      (mul_nonneg (bubble_pos one_pos 0 y).le (abs_nonneg _)) zero_le_one).trans_eq (by ring)
  obtain ⟨K, hK0, hK⟩ := exists_bound_fderiv_cutoff_mul_bubble' hd χ
  have hgrad : Tendsto (fun k ↦ eLpNorm (∇ (φ k : EuclideanSpace ℝ (Fin d) → ℝ) - ∇ w) 2 volume)
      atTop (𝓝 0) := by
    have hdom : MemLp (fun y ↦ ‖∇ w y‖ + M * K * ‖fderiv ℝ U y‖) 2 volume :=
      hgrad_mem.norm.add (hdU_mem.norm.const_mul (M * K))
    refine tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) (by norm_num)
      (.of_forall fun k ↦
        ((hφ_sm k).gradient_right (m := 0) (by simp)).continuous.aestronglyMeasurable)
      hdom (.of_forall fun k ↦ .of_forall fun y ↦ ?_)
      (.of_forall fun y ↦ tendsto_const_nhds.congr' ((hφ_ev y).mono fun k hk ↦ by
        change ∇ w y = ∇ (φ_fn k) y
        rw [gradient, gradient, hk.fderiv_eq]))
    simp only [ENNReal.coe_one, one_mul, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.norm_of_nonneg (by positivity)]
    change ‖∇ (φ_fn k) y - ∇ w y‖ ≤ ‖∇ w y‖ + M * K * ‖fderiv ℝ U y‖
    rw [norm_gradient_sub_gradient_eq_norm_fderiv_sub]
    have hχk : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin d) ↦ χ (((k : ℝ) + 1)⁻¹ • z)) :=
      ((χ.contDiff : ContDiff ℝ ∞ χ).of_le (by simp)).comp (contDiff_const_smul _)
    have hfd : fderiv ℝ (φ_fn k) y =
        χ (((k : ℝ) + 1)⁻¹ • y) • fderiv ℝ w y +
          w y • fderiv ℝ (fun z ↦ χ (((k : ℝ) + 1)⁻¹ • z)) y :=
      fderiv_mul (hχk.differentiable one_ne_zero y) (hw_inf.differentiable (by simp) y)
    rw [hfd, add_sub_right_comm, show χ (((k : ℝ) + 1)⁻¹ • y) • fderiv ℝ w y - fderiv ℝ w y =
        (χ (((k : ℝ) + 1)⁻¹ • y) - 1) • fderiv ℝ w y by rw [sub_smul, one_smul]]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, norm_gradient_eq_norm_fderiv]
      have hχ1 : |χ (((k : ℝ) + 1)⁻¹ • y) - 1| ≤ 1 :=
        abs_le.2 ⟨by linarith [χ.nonneg (x := ((k : ℝ) + 1)⁻¹ • y)],
          by linarith [χ.le_one (x := ((k : ℝ) + 1)⁻¹ • y)]⟩
      exact mul_le_of_le_one_left (norm_nonneg _) hχ1
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (bubble_pos one_pos 0 y)]
      have hRk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h1 := mul_le_mul (by simpa [Real.norm_eq_abs] using hM (Φ y) (mem_univ _))
        (hK hRk y) (mul_nonneg (norm_nonneg _) (bubble_pos one_pos 0 y).le) hM0
      linarith
  simpa only [volume_restrict_top_eq] using
    (D1p0.exists_sobolevEmbeddingL_ae_eq_of_tendsto
      (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (Omega := ⊤)
      ENNReal.ofReal_ne_top (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
      (by simpa only [volume_restrict_top_eq] using hw_mem)
      (by simpa only [volume_restrict_top_eq] using hgrad_mem) φ
      (by simpa only [volume_restrict_top_eq] using hfun)
      (by simpa only [volume_restrict_top_eq] using hgrad))

/-- Stereographic pullback on smooth functions `C^∞(Sᵈ) → D^{1,2}_0(ℝᵈ)`. -/
private def stereoToD1p0Smooth (d : ℕ) (hd : 2 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (u : C^∞⟮𝓡 d, sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1; ℝ⟯) :
    D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2 :=
  (exists_d1p0_bubble_mul_comp_stereo hd v u).choose

private theorem sobolevEmbeddingL_stereoToD1p0Smooth_ae {d : ℕ} (hd : 2 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (u : C^∞⟮𝓡 d, sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1; ℝ⟯) :
    (D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
        (stereoToD1p0Smooth d hd v u) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      (fun y ↦ bubble 1 0 y * u (equatorialStereoInv d v y)) :=
  (exists_d1p0_bubble_mul_comp_stereo hd v u).choose_spec.1

private theorem coe_stereoToD1p0Smooth_ae {d : ℕ} (hd : 2 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (u : C^∞⟮𝓡 d, sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1; ℝ⟯) :
    ((stereoToD1p0Smooth d hd v u : Lp (EuclideanSpace ℝ (Fin d)) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))))) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume]
      ∇ (fun y ↦ bubble 1 0 y * u (equatorialStereoInv d v y)) :=
  (exists_d1p0_bubble_mul_comp_stereo hd v u).choose_spec.2

private abbrev sphereType (d : ℕ) :=
  sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

private theorem norm_toLp_sq_eq_integral {d : ℕ}
    (G : SobolevH1 (𝓡 d) (sphereType d)) :
    ‖SobolevH1.toLp G‖ ^ 2 =
      ∫ x, (SobolevH1.toLp G x) ^ 2 ∂riemannianVolume (𝓡 d) (sphereType d) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, sq])

private theorem norm_stereoToD1p0Smooth_sq {d : ℕ} (hd : 2 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (u : C^∞⟮𝓡 d, sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1; ℝ⟯) :
    ‖stereoToD1p0Smooth d hd v u‖ ^ 2 =
      SobolevH1.dirichletForm (SobolevH1.ofSmooth u) (SobolevH1.ofSmooth u) +
        ((d : ℝ) * (d - 2) / 4) * ‖SobolevH1.toLp (SobolevH1.ofSmooth u)‖ ^ 2 := by
  have h1 : ‖stereoToD1p0Smooth d hd v u‖ ^ 2 =
      ∫ y, ‖fderiv ℝ (fun z ↦ bubble 1 0 z * u (equatorialStereoInv (n := d) v z)) y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, D1p0.inner_def]
    have hset :
        ∫ y in ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))),
            ⟪((stereoToD1p0Smooth d hd v u : Lp (EuclideanSpace ℝ (Fin d)) 2
                ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
                  ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _))) :
                EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) y,
              ((stereoToD1p0Smooth d hd v u : Lp (EuclideanSpace ℝ (Fin d)) 2
                ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
                  ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _))) :
                EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) y⟫_ℝ =
          ∫ y in ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))),
            ‖fderiv ℝ (fun z ↦ bubble 1 0 z * u (equatorialStereoInv (n := d) v z)) y‖ ^ 2 := by
      refine setIntegral_congr_ae (⊤ : Opens _).isOpen.measurableSet ?_
      filter_upwards [coe_stereoToD1p0Smooth_ae hd v u] with y hy _
      rw [hy, real_inner_self_eq_norm_sq, norm_gradient_eq_norm_fderiv]
    rw [hset, Opens.coe_top, setIntegral_univ]
  have hu1 : ContMDiff (𝓡 d) 𝓘(ℝ) 1 u := u.contMDiff.of_le (by simp)
  have hint1 : Integrable (fun x ↦ ‖mgradient (𝓡 d) u x‖ ^ 2)
      (riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :=
    (continuous_norm_sq_mgradient hu1).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun x ↦ ((d : ℝ) * (d - 2) / 4) * u x ^ 2)
      (riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :=
    (continuous_const.mul ((map_continuous u).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hD : ∫ x, ‖mgradient (𝓡 d) u x‖ ^ 2
      ∂riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) =
      SobolevH1.dirichletForm (SobolevH1.ofSmooth u) (SobolevH1.ofSmooth u) := by
    rw [SobolevH1.dirichletForm_ofSmooth]
    exact integral_congr_ae (.of_forall fun x ↦ (real_inner_self_eq_norm_sq _).symm)
  have hL : ∫ x, u x ^ 2 ∂riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) =
      ‖SobolevH1.toLp (SobolevH1.ofSmooth u)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, SobolevH1.inner_toLp_ofSmooth]
    exact integral_congr_ae (.of_forall fun x ↦ sq (u x))
  rw [h1, integral_norm_fderiv_bubble_mul_sq_eq hd v hu1, integral_add hint1 hint2,
    integral_const_mul, hD, hL]

private theorem stereoToD1p0Smooth_add {d : ℕ} (hd : 2 < d)
    (v : sphereType d) (u₁ u₂ : C^∞⟮𝓡 d, sphereType d; ℝ⟯) :
    stereoToD1p0Smooth d hd v (u₁ + u₂) =
      stereoToD1p0Smooth d hd v u₁ + stereoToD1p0Smooth d hd v u₂ := by
  let hconj := inv_ofReal_criticalExponent_add_inv_finrank_eq hd
  apply D1p0.sobolevEmbeddingL_injective ENNReal.ofReal_ne_top hconj
  rw [map_add]
  apply Lp.ext
  have hadd := Lp.coeFn_add (D1p0.sobolevEmbeddingL hconj (stereoToD1p0Smooth d hd v u₁))
    (D1p0.sobolevEmbeddingL hconj (stereoToD1p0Smooth d hd v u₂))
  filter_upwards [ae_restrict_of_ae (sobolevEmbeddingL_stereoToD1p0Smooth_ae hd v (u₁ + u₂)),
    hadd, ae_restrict_of_ae (sobolevEmbeddingL_stereoToD1p0Smooth_ae hd v u₁),
    ae_restrict_of_ae (sobolevEmbeddingL_stereoToD1p0Smooth_ae hd v u₂)] with y h12 ha h1 h2
  rw [h12, ha, Pi.add_apply, h1, h2, ContMDiffMap.coe_add, Pi.add_apply, mul_add]

private theorem stereoToD1p0Smooth_smul {d : ℕ} (hd : 2 < d)
    (v : sphereType d) (c : ℝ) (u : C^∞⟮𝓡 d, sphereType d; ℝ⟯) :
    stereoToD1p0Smooth d hd v (c • u) = c • stereoToD1p0Smooth d hd v u := by
  let hconj := inv_ofReal_criticalExponent_add_inv_finrank_eq hd
  apply D1p0.sobolevEmbeddingL_injective ENNReal.ofReal_ne_top hconj
  rw [map_smul]
  apply Lp.ext
  have hsm := Lp.coeFn_smul c (D1p0.sobolevEmbeddingL hconj (stereoToD1p0Smooth d hd v u))
  filter_upwards [ae_restrict_of_ae (sobolevEmbeddingL_stereoToD1p0Smooth_ae hd v (c • u)),
    hsm, ae_restrict_of_ae (sobolevEmbeddingL_stereoToD1p0Smooth_ae hd v u)] with y hcu hs hu
  rw [hcu, hs, Pi.smul_apply, hu, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

private def preStereoToD1p0Linear (d : ℕ) (hd : 2 < d) (v : sphereType d) :
    PreSobolevH1 (𝓡 d) (sphereType d) →ₗ[ℝ]
      D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2 where
  toFun u := stereoToD1p0Smooth d hd v (PreSobolevH1.ofPreSobolevH1 u)
  map_add' u₁ u₂ := by rw [map_add, stereoToD1p0Smooth_add]
  map_smul' c u := by rw [map_smul, stereoToD1p0Smooth_smul, RingHom.id_apply]

private theorem norm_preStereoToD1p0Linear_le {d : ℕ} (hd : 2 < d) (v : sphereType d)
    (u : PreSobolevH1 (𝓡 d) (sphereType d)) :
    ‖preStereoToD1p0Linear d hd v u‖ ≤
      Real.sqrt (max 1 ((d : ℝ) * (d - 2) / 4)) * ‖u‖ := by
  let u₀ : C^∞⟮𝓡 d, sphereType d; ℝ⟯ := PreSobolevH1.ofPreSobolevH1 u
  have hu₀ : PreSobolevH1.toPreSobolevH1 u₀ = u := PreSobolevH1.toPreSobolevH1_ofPreSobolevH1 u
  have happ : preStereoToD1p0Linear d hd v u = stereoToD1p0Smooth d hd v u₀ := rfl
  have hmax : (0 : ℝ) ≤ max 1 ((d : ℝ) * (d - 2) / 4) := le_trans zero_le_one (le_max_left _ _)
  rw [happ, ← hu₀, ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    mul_pow, Real.sq_sqrt hmax, norm_stereoToD1p0Smooth_sq hd v u₀]
  have hnorm : ‖PreSobolevH1.toPreSobolevH1 u₀‖ ^ 2 = ‖SobolevH1.ofSmooth u₀‖ ^ 2 := by
    rw [SobolevH1.ofSmooth_apply, UniformSpace.Completion.norm_coe]
  rw [hnorm, SobolevH1.norm_sq_eq_dirichletForm_add, mul_add]
  exact add_le_add
    (le_mul_of_one_le_left (SobolevH1.dirichletForm_self_nonneg _) (le_max_left _ _))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- Bounded linear map on `PreSobolevH1` extending `stereoToD1p0Smooth`. -/
private def preStereoToD1p0 (d : ℕ) (hd : 2 < d) (v : sphereType d) :
    PreSobolevH1 (𝓡 d) (sphereType d) →L[ℝ]
      D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2 :=
  (preStereoToD1p0Linear d hd v).mkContinuous
    (Real.sqrt (max 1 ((d : ℝ) * (d - 2) / 4)))
    (norm_preStereoToD1p0Linear_le hd v)

/-- Continuous linear extension of `stereoToD1p0Smooth` to all of `SobolevH1 (𝓡 d) Sᵈ`. -/
private def stereoToD1p0CLM (d : ℕ) (hd : 2 < d) (v : sphereType d) :
    SobolevH1 (𝓡 d) (sphereType d) →L[ℝ]
      D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2 :=
  (preStereoToD1p0 d hd v).fromCompletion

private theorem stereoToD1p0CLM_ofSmooth {d : ℕ} (hd : 2 < d)
    (v : sphereType d) (u : C^∞⟮𝓡 d, sphereType d; ℝ⟯) :
    stereoToD1p0CLM d hd v (SobolevH1.ofSmooth u) = stereoToD1p0Smooth d hd v u := by
  rw [stereoToD1p0CLM, SobolevH1.ofSmooth_apply, ContinuousLinearMap.fromCompletion_apply_coe]
  change stereoToD1p0Smooth d hd v (PreSobolevH1.ofPreSobolevH1 (PreSobolevH1.toPreSobolevH1 u)) = _
  rw [PreSobolevH1.ofPreSobolevH1_toPreSobolevH1]

private theorem norm_stereoToD1p0CLM_sq {d : ℕ} (hd : 2 < d)
    (v : sphereType d) (F : SobolevH1 (𝓡 d) (sphereType d)) :
    ‖stereoToD1p0CLM d hd v F‖ ^ 2 =
      SobolevH1.dirichletForm F F + ((d : ℝ) * (d - 2) / 4) * ‖SobolevH1.toLp F‖ ^ 2 := by
  refine SobolevH1.induction_on F
    (isClosed_eq ((stereoToD1p0CLM d hd v).continuous.norm.pow 2)
      ((SobolevH1.dirichletForm.continuous₂.comp (continuous_id.prodMk continuous_id)).add
        (continuous_const.mul (SobolevH1.toLp.continuous.norm.pow 2)))) fun u ↦ ?_
  rw [stereoToD1p0CLM_ofSmooth, norm_stereoToD1p0Smooth_sq]

private def smoothPullbackTestFn {d : ℕ} (v : sphereType d)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    C^∞⟮𝓡 d, sphereType d; ℝ⟯ :=
  ⟨stereoPullbackDivBubble v ψ,
    contMDiff_stereoPullbackDivBubble v ψ.contDiff ψ.hasCompactSupport⟩

private theorem stereoToD1p0CLM_ofSmooth_pullback {d : ℕ} (hd : 2 < d)
    (v : sphereType d) (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    stereoToD1p0CLM d hd v (SobolevH1.ofSmooth (smoothPullbackTestFn v ψ)) =
      D1p0.ofTestFunctionₗ (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2 ψ := by
  let hconj := inv_ofReal_criticalExponent_add_inv_finrank_eq hd
  apply D1p0.sobolevEmbeddingL_injective ENNReal.ofReal_ne_top hconj
  rw [stereoToD1p0CLM_ofSmooth, D1p0.sobolevEmbeddingL_ofTestFunctionₗ ENNReal.ofReal_ne_top hconj]
  apply Lp.ext
  have hψ_ae := testFunctionLp_apply_ae
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (Omega := ⊤)
    (ENNReal.ofReal (criticalExponent d)) ψ
  filter_upwards [ae_restrict_of_ae
      (sobolevEmbeddingL_stereoToD1p0Smooth_ae hd v (smoothPullbackTestFn v ψ)),
    hψ_ae] with y h1 h2
  rw [h1, h2]
  change bubble 1 0 y * stereoPullbackDivBubble v ψ (equatorialStereoInv d v y) = ψ y
  rw [stereoPullbackDivBubble_equatorialStereoInv,
    mul_div_cancel₀ _ (bubble_pos one_pos 0 y).ne']

private theorem stereoToD1p0CLM_bijective {d : ℕ} (hd : 2 < d) (v : sphereType d) :
    Function.Bijective (stereoToD1p0CLM d hd v) := by
  set c : ℝ := min 1 ((d : ℝ) * (d - 2) / 4)
  have hd' : (2 : ℝ) < d := by exact_mod_cast hd
  have hc : 0 < c := lt_min one_pos (by positivity)
  have hlow (F : SobolevH1 (𝓡 d) (sphereType d)) :
      Real.sqrt c * ‖F‖ ≤ ‖stereoToD1p0CLM d hd v F‖ := by
    rw [← sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _),
      mul_pow, Real.sq_sqrt hc.le, norm_stereoToD1p0CLM_sq,
      SobolevH1.norm_sq_eq_dirichletForm_add, mul_add]
    exact add_le_add
      (mul_le_of_le_one_left (SobolevH1.dirichletForm_self_nonneg _) (min_le_left _ _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  have hinj : Function.Injective (stereoToD1p0CLM d hd v) := by
    rw [injective_iff_map_eq_zero]
    intro F hF
    have h0 := hlow F
    rw [hF, norm_zero] at h0
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h0 (Real.sqrt_pos.2 hc))
  have hclosed : IsClosed (range (stereoToD1p0CLM d hd v)) := by
    rw [← isSeqClosed_iff_isClosed]
    intro y g hy hlim
    choose F hF using hy
    have hF_cauchy : CauchySeq F := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq (Real.sqrt c * ε)
        (mul_pos (Real.sqrt_pos.2 hc) hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have h1 := hlow (F m - F n)
      rw [map_sub, hF m, hF n] at h1
      have h2 := hN m hm n hn
      rw [dist_eq_norm] at h2
      exact (mul_lt_mul_iff_right₀ (Real.sqrt_pos.2 hc)).1 (h1.trans_lt h2)
    obtain ⟨F₀, hF₀⟩ := cauchySeq_tendsto_of_complete hF_cauchy
    have hlim' : Tendsto y atTop (𝓝 (stereoToD1p0CLM d hd v F₀)) := by
      have hcomp : Tendsto (fun n ↦ stereoToD1p0CLM d hd v (F n)) atTop
          (𝓝 (stereoToD1p0CLM d hd v F₀)) :=
        ((stereoToD1p0CLM d hd v).continuous.tendsto F₀).comp hF₀
      simpa only [hF] using hcomp
    exact ⟨F₀, tendsto_nhds_unique hlim' hlim⟩
  have hdense : range (D1p0.ofTestFunctionₗ (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (⊤ : Opens _) 2) ⊆ range (stereoToD1p0CLM d hd v) := by
    rintro _ ⟨ψ, rfl⟩
    exact ⟨SobolevH1.ofSmooth (smoothPullbackTestFn v ψ), stereoToD1p0CLM_ofSmooth_pullback hd v ψ⟩
  have hsurj : Function.Surjective (stereoToD1p0CLM d hd v) := by
    have hcl := (D1p0.denseRange_ofTestFunctionₗ
      (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (Omega := ⊤) (p := 2)).closure_eq
    have huniv : (univ : Set (D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2))
        ⊆ range (stereoToD1p0CLM d hd v) := by
      rw [← hcl, ← hclosed.closure_eq]
      exact closure_mono hdense
    exact fun x ↦ huniv (mem_univ x)
  exact ⟨hinj, hsurj⟩

/-- **The conformal stereographic equivalence `H¹(Sᵈ) ≃ₗ[ℝ] D^{1,2}_0(ℝᵈ)`** for `d > 2` and a pole
`v ∈ Sᵈ`, extending `u ↦ U_{1,0} · (u ∘ equatorialStereoInv d v)` from smooth functions. -/
def stereoToD1p0 (d : ℕ) (hd : 2 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    SobolevH1 (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ≃ₗ[ℝ]
      D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2 :=
  LinearEquiv.ofBijective (stereoToD1p0CLM d hd v).toLinearMap (stereoToD1p0CLM_bijective hd v)

/-- `stereoToD1p0` agrees with its continuous linear map extension. -/
private theorem stereoToD1p0_eq_clm {d : ℕ} (hd : 2 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (F : SobolevH1 (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :
    stereoToD1p0 d hd v F = stereoToD1p0CLM d hd v F :=
  (rfl)

/-- On smooth functions `u ∈ C^∞(Sᵈ)`, `sobolevEmbeddingL (stereoToD1p0 d hd v (ofSmooth u))`
agrees a.e. with `y ↦ bubble 1 0 y * u (equatorialStereoInv d v y)`. -/
theorem sobolevEmbeddingL_stereoToD1p0_ofSmooth_ae {d : ℕ} (hd : 2 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (u : C^∞⟮𝓡 d, sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1; ℝ⟯) :
    (D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
        (stereoToD1p0 d hd v (SobolevH1.ofSmooth u)) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun y ↦ bubble 1 0 y * u (equatorialStereoInv d v y) := by
  rw [stereoToD1p0_eq_clm, stereoToD1p0CLM_ofSmooth]
  exact sobolevEmbeddingL_stereoToD1p0Smooth_ae hd v u

/-- **Conformal energy identity on `H¹(Sᵈ)`**:
`‖stereoToD1p0 d hd v F‖² = dirichletForm F F + (d (d - 2) / 4) ‖toLp F‖²`. -/
theorem norm_stereoToD1p0_sq {d : ℕ} (hd : 2 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (F : SobolevH1 (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :
    ‖stereoToD1p0 d hd v F‖ ^ 2 =
      SobolevH1.dirichletForm F F + ((d : ℝ) * (d - 2) / 4) * ‖SobolevH1.toLp F‖ ^ 2 :=
  norm_stereoToD1p0CLM_sq hd v F

/-- Helper polarization identity in any real `NormedAddCommGroup` with `InnerProductSpace ℝ`. -/
private theorem norm_add_sq_sub_norm_sub_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (x y : V) :
    ‖x + y‖ ^ 2 - ‖x - y‖ ^ 2 = 4 * ⟪x, y⟫_ℝ := by
  rw [norm_add_sq_real, norm_sub_sq_real]; ring

private theorem bilinear_pol {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (B : W →L[ℝ] W →L[ℝ] ℝ) (x y : W) (hsymm : B y x = B x y) :
    B (x + y) (x + y) - B (x - y) (x - y) = 4 * B x y := by
  simp only [map_add, map_sub, _root_.add_apply, _root_.sub_apply, hsymm]
  ring

/-- **Conformal inner-product identity on `H¹(Sᵈ)`**:
`⟪stereoToD1p0 d hd v F, stereoToD1p0 d hd v G⟫ =`
`dirichletForm F G + (d (d - 2) / 4) ⟪toLp F, toLp G⟫`. -/
theorem inner_stereoToD1p0 {d : ℕ} (hd : 2 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (F G : SobolevH1 (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :
    ⟪stereoToD1p0 d hd v F, stereoToD1p0 d hd v G⟫_ℝ =
      SobolevH1.dirichletForm F G +
        ((d : ℝ) * (d - 2) / 4) * ⟪SobolevH1.toLp F, SobolevH1.toLp G⟫_ℝ := by
  have halg : ∀ a₁ a₂ d₁ d₂ l₁ l₂ c i D L : ℝ,
      a₁ = d₁ + c * l₁ → a₂ = d₂ + c * l₂ →
      a₁ - a₂ = 4 * i → d₁ - d₂ = 4 * D → l₁ - l₂ = 4 * L →
      i = D + c * L := by
    intro a₁ a₂ d₁ d₂ l₁ l₂ c i D L h1 h2 h3 h4 h5
    have h4mul : 4 * i = 4 * (D + c * L) := by
      calc 4 * i = a₁ - a₂ := h3.symm
        _ = (d₁ - d₂) + c * (l₁ - l₂) := by rw [h1, h2]; ring
        _ = 4 * (D + c * L) := by rw [h4, h5]; ring
    linarith
  have hadd := norm_stereoToD1p0_sq hd v (F + G)
  have hsub := norm_stereoToD1p0_sq hd v (F - G)
  rw [map_add] at hadd
  rw [map_sub] at hsub
  have hL_pol : ‖SobolevH1.toLp (F + G)‖ ^ 2 - ‖SobolevH1.toLp (F - G)‖ ^ 2 =
      4 * ⟪SobolevH1.toLp F, SobolevH1.toLp G⟫_ℝ := by
    have hL_add : ‖SobolevH1.toLp (F + G)‖ ^ 2 = ‖SobolevH1.toLp F + SobolevH1.toLp G‖ ^ 2 :=
      congr_arg (· ^ 2) (congr_arg norm (ContinuousLinearMap.map_add SobolevH1.toLp F G))
    have hL_sub : ‖SobolevH1.toLp (F - G)‖ ^ 2 = ‖SobolevH1.toLp F - SobolevH1.toLp G‖ ^ 2 :=
      congr_arg (· ^ 2) (congr_arg norm (ContinuousLinearMap.map_sub SobolevH1.toLp F G))
    exact (congr_arg₂ Sub.sub hL_add hL_sub).trans
      (norm_add_sq_sub_norm_sub_sq (SobolevH1.toLp F) (SobolevH1.toLp G))
  exact halg _ _ _ _ _ _ _ _ _ _ hadd hsub
    (norm_add_sq_sub_norm_sub_sq (stereoToD1p0 d hd v F) (stereoToD1p0 d hd v G))
    (bilinear_pol SobolevH1.dirichletForm F G (SobolevH1.dirichletForm_comm G F)) hL_pol

/-- Continuity of `stereoToD1p0 d hd v`. -/
theorem continuous_stereoToD1p0 {d : ℕ} (hd : 2 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    Continuous (stereoToD1p0 d hd v) :=
  (stereoToD1p0CLM d hd v).continuous

/-- Continuity of `(stereoToD1p0 d hd v).symm`. -/
theorem continuous_stereoToD1p0_symm {d : ℕ} (hd : 2 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    Continuous (stereoToD1p0 d hd v).symm := by
  set c : ℝ := min 1 ((d : ℝ) * (d - 2) / 4)
  have hd' : (2 : ℝ) < d := by exact_mod_cast hd
  have hc : 0 < c := lt_min one_pos (by positivity)
  have hbdd : ∀ f, ‖(stereoToD1p0 d hd v).symm f‖ ≤ (Real.sqrt c)⁻¹ * ‖f‖ := fun f ↦ by
    set F := (stereoToD1p0 d hd v).symm f
    have hF : stereoToD1p0 d hd v F = f := (stereoToD1p0 d hd v).apply_symm_apply f
    have hlow : Real.sqrt c * ‖F‖ ≤ ‖f‖ := by
      rw [← hF, ← sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _),
        mul_pow, Real.sq_sqrt hc.le, norm_stereoToD1p0_sq,
        SobolevH1.norm_sq_eq_dirichletForm_add, mul_add]
      exact add_le_add
        (mul_le_of_le_one_left (SobolevH1.dirichletForm_self_nonneg _) (min_le_left _ _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    rw [inv_mul_eq_div, le_div_iff₀' (Real.sqrt_pos.2 hc)]
    exact hlow
  exact ((stereoToD1p0 d hd v).symm.toLinearMap.mkContinuous _ hbdd).continuous

/-- **Pointwise a.e. formula for `stereoToD1p0`**:
`sobolevEmbeddingL (stereoToD1p0 d hd v F) =ᵐ`
`fun y ↦ bubble 1 0 y * toLp F (equatorialStereoInv v y)`. -/
theorem sobolevEmbeddingL_stereoToD1p0_ae {d : ℕ} (hd : 2 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (F : SobolevH1 (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :
    (D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
        (stereoToD1p0 d hd v F) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun y ↦ bubble 1 0 y * SobolevH1.toLp F (equatorialStereoInv d v y) := by
  have hp_ge1 : Fact (1 ≤ ENNReal.ofReal (criticalExponent d)) :=
    ⟨one_le_ofReal_criticalExponent hd⟩
  have hmem : F ∈ closure (range (SobolevH1.ofSmooth (I := 𝓡 d) (M := sphereType d))) := by
    rw [SobolevH1.denseRange_ofSmooth.closure_eq]; exact mem_univ F
  obtain ⟨g, hg, hlim⟩ := mem_closure_iff_seq_limit.1 hmem
  choose s hs using hg
  have hs_lim : Tendsto (fun k ↦ SobolevH1.ofSmooth (s k)) atTop (𝓝 F) := by
    simpa only [hs] using hlim
  have hEmb_lim : Tendsto (fun k ↦
      D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
        (stereoToD1p0 d hd v (SobolevH1.ofSmooth (s k)))) atTop
      (𝓝 (D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
        (stereoToD1p0 d hd v F))) :=
    (((D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)).continuous.comp
      (continuous_stereoToD1p0 hd v)).tendsto F).comp hs_lim
  obtain ⟨φ₁, hφ₁, hae₁_raw⟩ := (tendstoInMeasure_of_tendsto_Lp hEmb_lim).exists_seq_tendsto_ae
  have hae₁ := ae_of_ae_restrict_top hae₁_raw
  have hL2_lim : Tendsto (fun k ↦ SobolevH1.toLp (SobolevH1.ofSmooth (s (φ₁ k)))) atTop
      (𝓝 (SobolevH1.toLp F)) :=
    (SobolevH1.toLp.continuous.tendsto F).comp (hs_lim.comp hφ₁.tendsto_atTop)
  obtain ⟨φ₂, hφ₂, hae₂⟩ := (tendstoInMeasure_of_tendsto_Lp hL2_lim).exists_seq_tendsto_ae
  have hall_s : ∀ᵐ x ∂riemannianVolume (𝓡 d) (sphereType d),
      ∀ k, SobolevH1.toLp (SobolevH1.ofSmooth (s (φ₁ (φ₂ k)))) x = s (φ₁ (φ₂ k)) x :=
    ae_all_iff.2 fun k ↦ SobolevH1.toLp_ofSmooth_ae_eq (s (φ₁ (φ₂ k)))
  have hae₂_euclid : ∀ᵐ y : EuclideanSpace ℝ (Fin d),
      Tendsto (fun k ↦ s (φ₁ (φ₂ k)) (equatorialStereoInv d v y)) atTop
        (𝓝 (SobolevH1.toLp F (equatorialStereoInv d v y))) := by
    refine (ae_comp_equatorialStereoInv_iff (by omega) v
      (P := fun x ↦ Tendsto (fun k ↦ s (φ₁ (φ₂ k)) x) atTop
        (𝓝 (SobolevH1.toLp F x)))).2 ?_
    filter_upwards [hae₂, hall_s] with x hx hk
    exact hx.congr hk
  have hall_emb : ∀ᵐ y : EuclideanSpace ℝ (Fin d), ∀ k,
      D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
        (stereoToD1p0 d hd v (SobolevH1.ofSmooth (s (φ₁ (φ₂ k))))) y =
      bubble 1 0 y * s (φ₁ (φ₂ k)) (equatorialStereoInv d v y) :=
    ae_all_iff.2 fun k ↦ sobolevEmbeddingL_stereoToD1p0_ofSmooth_ae hd v (s (φ₁ (φ₂ k)))
  filter_upwards [hae₁, hae₂_euclid, hall_emb] with y h1 h2 hk
  have hl1 : Tendsto (fun k ↦ bubble 1 0 y * s (φ₁ (φ₂ k)) (equatorialStereoInv d v y)) atTop
      (𝓝 (D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
        (stereoToD1p0 d hd v F) y)) :=
    (h1.comp hφ₂.tendsto_atTop).congr hk
  have hl2 : Tendsto (fun k ↦ bubble 1 0 y * s (φ₁ (φ₂ k)) (equatorialStereoInv d v y)) atTop
      (𝓝 (bubble 1 0 y * SobolevH1.toLp F (equatorialStereoInv d v y))) :=
    h2.const_mul _
  exact tendsto_nhds_unique hl1 hl2

/-- **Conformal invariance of the critical `L^{p_d}` integral**:
`∫ |sobolevEmbeddingL (stereoToD1p0 d hd v F)| ^ p_d = ∫ |toLp F| ^ p_d dV_{Sᵈ}`. -/
theorem integral_abs_rpow_sobolevEmbeddingL_stereoToD1p0 {d : ℕ} (hd : 2 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (F : SobolevH1 (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :
    ∫ y, |D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
        (stereoToD1p0 d hd v F) y| ^ criticalExponent d =
      ∫ x, |SobolevH1.toLp F x| ^ criticalExponent d
        ∂riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  rw [integral_comp_equatorialStereoInv (by omega) v]
  refine integral_congr_ae ?_
  filter_upwards [sobolevEmbeddingL_stereoToD1p0_ae hd v F] with y hy
  have hUpos := bubble_pos (E := EuclideanSpace ℝ (Fin d)) one_pos 0 y
  have hpow : bubble (E := EuclideanSpace ℝ (Fin d)) 1 0 y ^ criticalExponent d =
      (2 / (1 + ‖y‖ ^ 2)) ^ d := by
    simpa [finrank_euclideanSpace_fin] using
      bubble_rpow_criticalExponent (E := EuclideanSpace ℝ (Fin d))
        (by rw [finrank_euclideanSpace_fin]; omega) one_pos (0 : EuclideanSpace ℝ (Fin d)) y
  rw [hy, abs_mul, abs_of_pos hUpos, Real.mul_rpow hUpos.le (abs_nonneg _), hpow]

/-- `AEStronglyMeasurable` transfer along `g ↦ U_{1,0} · (g ∘ equatorialStereoInv d v)`. -/
theorem aestronglyMeasurable_bubble_mul_comp_stereo {d : ℕ} (hd : 0 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    {g : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hg : AEStronglyMeasurable g
      (riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))) :
    AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ bubble 1 0 y * g (equatorialStereoInv d v y)) volume := by
  obtain ⟨g', hg'm, hgg'⟩ := hg
  have hcomp : StronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ bubble 1 0 y * g' (equatorialStereoInv d v y)) :=
    (contDiff_bubble (m := 0) 1 0).continuous.stronglyMeasurable.mul
      (hg'm.comp_measurable (continuous_equatorialStereoInv d v).measurable)
  refine hcomp.aestronglyMeasurable.congr ?_
  have hae := (ae_comp_equatorialStereoInv_iff hd v).2 hgg'.symm
  filter_upwards [hae] with y hy
  rw [hy]

/-- Stereographic pullback `g ↦ U_{1,0} · (g ∘ equatorialStereoInv d v)` preserves `eLpNorm` at the
critical exponent `criticalExponent d`. -/
theorem eLpNorm_bubble_mul_comp_stereo {d : ℕ} (hd : 2 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    {g : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hg : AEStronglyMeasurable g
      (riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))) :
    eLpNorm (fun y : EuclideanSpace ℝ (Fin d) ↦ bubble 1 0 y * g (equatorialStereoInv d v y))
        (ENNReal.ofReal (criticalExponent d)) volume =
      eLpNorm g (ENNReal.ofReal (criticalExponent d))
        (riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) := by
  set p := criticalExponent d
  have hp : 0 < p := criticalExponent_pos hd
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hptop : ENNReal.ofReal p ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hmeas_lhs := aestronglyMeasurable_bubble_mul_comp_stereo (by omega) v hg
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas_lhs,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hg,
    ENNReal.toReal_ofReal hp.le, lintegral_comp_equatorialStereoInv (by omega) v]
  congr 1
  refine lintegral_congr fun y ↦ ?_
  have hUpos := bubble_pos (E := EuclideanSpace ℝ (Fin d)) one_pos 0 y
  have hpow : bubble (E := EuclideanSpace ℝ (Fin d)) 1 0 y ^ p = (2 / (1 + ‖y‖ ^ 2)) ^ d := by
    simpa [finrank_euclideanSpace_fin] using
      bubble_rpow_criticalExponent (E := EuclideanSpace ℝ (Fin d))
        (by rw [finrank_euclideanSpace_fin]; omega) one_pos (0 : EuclideanSpace ℝ (Fin d)) y
  rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le, Real.eNorm_of_nonneg hUpos.le,
    ENNReal.ofReal_rpow_of_pos hUpos, hpow]

/-- **Conformal invariance of the critical `eLpNorm`**:
`eLpNorm (sobolevEmbeddingL (stereoToD1p0 d hd v F)) p_d volume = eLpNorm (toLp F) p_d dV_{Sᵈ}`. -/
theorem eLpNorm_sobolevEmbeddingL_stereoToD1p0 {d : ℕ} (hd : 2 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (F : SobolevH1 (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :
    eLpNorm (D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
        (stereoToD1p0 d hd v F)) (ENNReal.ofReal (criticalExponent d)) volume =
      eLpNorm (SobolevH1.toLp F) (ENNReal.ofReal (criticalExponent d))
        (riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) := by
  rw [eLpNorm_congr_ae (sobolevEmbeddingL_stereoToD1p0_ae hd v F),
    eLpNorm_bubble_mul_comp_stereo hd v (Lp.aestronglyMeasurable (SobolevH1.toLp F))]

/-- `stereoToD1p0` sends the constant smooth function `1` to the standard bubble `U_{1, 0}`. -/
theorem stereoToD1p0_ofSmooth_const_one {d : ℕ} (hd : 2 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    stereoToD1p0 d hd v (SobolevH1.ofSmooth (1 : C^∞⟮𝓡 d,
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1; ℝ⟯)) =
      bubbleD1p0 d hd 1 one_pos 0 := by
  apply D1p0.sobolevEmbeddingL_injective ENNReal.ofReal_ne_top
    (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
  apply Lp.ext
  filter_upwards [ae_restrict_of_ae (sobolevEmbeddingL_stereoToD1p0_ofSmooth_ae hd v 1),
    ae_restrict_of_ae (sobolevEmbeddingL_bubbleD1p0_ae hd one_pos 0)] with y h1 h2
  rw [h1, h2, ContMDiffMap.coe_one, Pi.one_apply, mul_one]

/-- `stereoToD1p0` preserves a.e. nonnegativity. -/
theorem nonneg_sobolevEmbeddingL_stereoToD1p0_iff {d : ℕ} (hd : 2 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (F : SobolevH1 (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
          (stereoToD1p0 d hd v F) ↔
      (0 : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ)
        ≤ᵐ[riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)]
        SobolevH1.toLp F := by
  change (∀ᵐ y : EuclideanSpace ℝ (Fin d),
      (0 : ℝ) ≤ D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
        (stereoToD1p0 d hd v F) y) ↔
    ∀ᵐ x ∂riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1),
      (0 : ℝ) ≤ SobolevH1.toLp F x
  rw [← ae_comp_equatorialStereoInv_iff (by omega) v]
  constructor
  · intro h
    filter_upwards [h, sobolevEmbeddingL_stereoToD1p0_ae hd v F] with y hy hval
    rw [hval] at hy
    exact nonneg_of_mul_nonneg_right hy (bubble_pos one_pos 0 y)
  · intro h
    filter_upwards [h, sobolevEmbeddingL_stereoToD1p0_ae hd v F] with y hy hval
    rw [hval]
    exact mul_nonneg (bubble_pos one_pos 0 y).le hy

end ConformalEquivalence

/-! ### 4. Sharp Euclidean Sobolev inequality on all of `D1p0` -/

/-- **Sharp Euclidean Sobolev inequality on `D^{1,2}_0(ℝᵈ)`**: for every `d > 2` and every
`f ∈ D1p0 volume ⊤ 2`,
`sharpSobolevConst d * (∫ |sobolevEmbeddingL f| ^ p_d) ^ (2 / p_d) ≤ ‖f‖²`. -/
theorem sharpSobolev_d1p0 {d : ℕ} (hd : 2 < d)
    (f : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2) :
    sharpSobolevConst d *
        (∫ y, |D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd) f y| ^
          criticalExponent d) ^ (2 / criticalExponent d) ≤
      ‖f‖ ^ 2 := by
  obtain ⟨v⟩ := nonempty_unitSphere d (EuclideanSpace ℝ (Fin (d + 1)))
  set F := (stereoToD1p0 d hd v).symm f
  have hF : stereoToD1p0 d hd v F = f := (stereoToD1p0 d hd v).apply_symm_apply f
  rw [← hF, integral_abs_rpow_sobolevEmbeddingL_stereoToD1p0 hd v F,
    norm_stereoToD1p0_sq hd v F, sharpSobolevConst_def, norm_toLp_sq_eq_integral F]
  exact sharpSobolev_sphere_H1_volume hd F

/-! ### 5. Positive and negative parts in `D1p0` -/

section LatticeD1p0

/-- Canonical north pole `e₀ ∈ Sᵈ ⊆ ℝᵈ⁺¹`. -/
def canonicalPole (d : ℕ) : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
  ⟨EuclideanSpace.single (0 : Fin (d + 1)) 1, by simp⟩

/-- Underlying vector of `TauCeti.Yamabe.canonicalPole`. -/
@[simp]
theorem coe_canonicalPole (d : ℕ) :
    (canonicalPole d : EuclideanSpace ℝ (Fin (d + 1))) =
      EuclideanSpace.single (0 : Fin (d + 1)) 1 :=
  (rfl)

/-- The **positive part** `f₊ ∈ D^{1,2}_0(ℝᵈ)` of `f ∈ D^{1,2}_0(ℝᵈ)`. -/
def posPartD1p0 (d : ℕ) (hd : 2 < d)
    (f : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2) :
    D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2 :=
  stereoToD1p0 d hd (canonicalPole d)
    (SobolevH1.posPartH1 ((stereoToD1p0 d hd (canonicalPole d)).symm f))

/-- The **negative part** `f₋ ∈ D^{1,2}_0(ℝᵈ)` of `f ∈ D^{1,2}_0(ℝᵈ)`. -/
def negPartD1p0 (d : ℕ) (hd : 2 < d)
    (f : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2) :
    D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2 :=
  stereoToD1p0 d hd (canonicalPole d)
    (SobolevH1.negPartH1 ((stereoToD1p0 d hd (canonicalPole d)).symm f))

/-- `posPartD1p0 d hd f - negPartD1p0 d hd f = f`. -/
@[simp]
theorem posPartD1p0_sub_negPartD1p0 {d : ℕ} (hd : 2 < d)
    (f : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2) :
    posPartD1p0 d hd f - negPartD1p0 d hd f = f := by
  rw [posPartD1p0, negPartD1p0, ← map_sub, SobolevH1.posPartH1_sub_negPartH1,
    LinearEquiv.apply_symm_apply]

/-- `posPartD1p0 d hd 0 = 0`. -/
@[simp]
theorem posPartD1p0_zero {d : ℕ} (hd : 2 < d) :
    posPartD1p0 d hd 0 = 0 := by
  rw [posPartD1p0, map_zero, SobolevH1.posPartH1_zero, map_zero]

/-- `negPartD1p0 d hd 0 = 0`. -/
@[simp]
theorem negPartD1p0_zero {d : ℕ} (hd : 2 < d) :
    negPartD1p0 d hd 0 = 0 := by
  rw [negPartD1p0, map_zero, SobolevH1.negPartH1_zero, map_zero]

/-- The Sobolev embedding of `posPartD1p0 d hd f` agrees a.e. with `max (sobolevEmbeddingL f) 0`. -/
theorem sobolevEmbeddingL_posPartD1p0_ae {d : ℕ} (hd : 2 < d)
    (f : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2) :
    (D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
        (posPartD1p0 d hd f) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun y ↦
        max (D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd) f y) 0 := by
  set v := canonicalPole d
  set F := (stereoToD1p0 d hd v).symm f
  have hF : stereoToD1p0 d hd v F = f := (stereoToD1p0 d hd v).apply_symm_apply f
  have hpos : ∀ᵐ y : EuclideanSpace ℝ (Fin d),
      SobolevH1.toLp (SobolevH1.posPartH1 F) (equatorialStereoInv d v y) =
        max (SobolevH1.toLp F (equatorialStereoInv d v y)) 0 :=
    (ae_comp_equatorialStereoInv_iff (by omega) v).2 (SobolevH1.toLp_posPartH1_ae F)
  have hf_ae := sobolevEmbeddingL_stereoToD1p0_ae hd v F
  rw [hF] at hf_ae
  filter_upwards [sobolevEmbeddingL_stereoToD1p0_ae hd v (SobolevH1.posPartH1 F),
    hpos, hf_ae] with y h1 h2 h3
  change D1p0.sobolevEmbeddingL _ (stereoToD1p0 d hd v (SobolevH1.posPartH1 F)) y = _
  rw [h1, h2, h3, mul_max_of_nonneg _ _ (bubble_pos one_pos 0 y).le, mul_zero]

/-- The Sobolev embedding of `negPartD1p0 d hd f` agrees a.e. with
`max (-sobolevEmbeddingL f) 0`. -/
theorem sobolevEmbeddingL_negPartD1p0_ae {d : ℕ} (hd : 2 < d)
    (f : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2) :
    (D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
        (negPartD1p0 d hd f) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun y ↦ max
        (-D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd) f y) 0 := by
  set v := canonicalPole d
  set F := (stereoToD1p0 d hd v).symm f
  have hF : stereoToD1p0 d hd v F = f := (stereoToD1p0 d hd v).apply_symm_apply f
  have hneg : ∀ᵐ y : EuclideanSpace ℝ (Fin d),
      SobolevH1.toLp (SobolevH1.negPartH1 F) (equatorialStereoInv d v y) =
        max (-SobolevH1.toLp F (equatorialStereoInv d v y)) 0 :=
    (ae_comp_equatorialStereoInv_iff (by omega) v).2 (SobolevH1.toLp_negPartH1_ae F)
  have hf_ae := sobolevEmbeddingL_stereoToD1p0_ae hd v F
  rw [hF] at hf_ae
  filter_upwards [sobolevEmbeddingL_stereoToD1p0_ae hd v (SobolevH1.negPartH1 F),
    hneg, hf_ae] with y h1 h2 h3
  change D1p0.sobolevEmbeddingL _ (stereoToD1p0 d hd v (SobolevH1.negPartH1 F)) y = _
  rw [h1, h2, h3, mul_max_of_nonneg _ _ (bubble_pos one_pos 0 y).le, mul_zero, mul_neg]

private theorem max_pos_sq_add_max_neg_sq (t : ℝ) :
    max t 0 ^ 2 + max (-t) 0 ^ 2 = t ^ 2 := by
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring

private theorem norm_toLp_posPartH1_sq_add_negPartH1_sq {d : ℕ}
    (F : SobolevH1 (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :
    ‖SobolevH1.toLp (SobolevH1.posPartH1 F)‖ ^ 2 +
      ‖SobolevH1.toLp (SobolevH1.negPartH1 F)‖ ^ 2 = ‖SobolevH1.toLp F‖ ^ 2 := by
  set μ := riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
  let gp := SobolevH1.toLp (SobolevH1.posPartH1 F)
  let gn := SobolevH1.toLp (SobolevH1.negPartH1 F)
  let g := SobolevH1.toLp F
  have hp_int : Integrable (fun x ↦ gp x ^ 2) μ := (Lp.memLp gp).integrable_sq
  have hn_int : Integrable (fun x ↦ gn x ^ 2) μ := (Lp.memLp gn).integrable_sq
  have h1 := norm_toLp_sq_eq_integral (SobolevH1.posPartH1 F)
  have h2 := norm_toLp_sq_eq_integral (SobolevH1.negPartH1 F)
  have h3 := norm_toLp_sq_eq_integral F
  have hsum : (∫ x, gp x ^ 2 ∂μ) + (∫ x, gn x ^ 2 ∂μ) = ∫ x, g x ^ 2 ∂μ := by
    rw [← integral_add hp_int hn_int]
    refine integral_congr_ae ?_
    filter_upwards [SobolevH1.toLp_posPartH1_ae F, SobolevH1.toLp_negPartH1_ae F] with x hp hn
    exact (congr_arg₂ (fun a b : ℝ ↦ a ^ 2 + b ^ 2) hp hn).trans (max_pos_sq_add_max_neg_sq (g x))
  exact (congr_arg₂ HAdd.hAdd h1 h2).trans (hsum.trans h3.symm)

/-- **Dirichlet energy splitting in `D^{1,2}_0(ℝᵈ)`**:
`‖posPartD1p0 d hd f‖² + ‖negPartD1p0 d hd f‖² ≤ ‖f‖²`. -/
theorem norm_posPartD1p0_sq_add_norm_negPartD1p0_sq_le {d : ℕ} (hd : 2 < d)
    (f : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2) :
    ‖posPartD1p0 d hd f‖ ^ 2 + ‖negPartD1p0 d hd f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have halg : ∀ a b e d₁ d₂ d₀ l₁ l₂ l₀ c : ℝ,
      a = d₁ + c * l₁ → b = d₂ + c * l₂ → e = d₀ + c * l₀ →
      0 ≤ c → d₁ + d₂ ≤ d₀ → l₁ + l₂ = l₀ →
      a + b ≤ e := by
    intros; nlinarith
  let v := canonicalPole d
  let F := (stereoToD1p0 d hd v).symm f
  have hF : stereoToD1p0 d hd v F = f := (stereoToD1p0 d hd v).apply_symm_apply f
  have hp : ‖posPartD1p0 d hd f‖ ^ 2 =
      SobolevH1.dirichletForm (SobolevH1.posPartH1 F) (SobolevH1.posPartH1 F) +
        ((d : ℝ) * (d - 2) / 4) * ‖SobolevH1.toLp (SobolevH1.posPartH1 F)‖ ^ 2 :=
    norm_stereoToD1p0_sq hd v (SobolevH1.posPartH1 F)
  have hn : ‖negPartD1p0 d hd f‖ ^ 2 =
      SobolevH1.dirichletForm (SobolevH1.negPartH1 F) (SobolevH1.negPartH1 F) +
        ((d : ℝ) * (d - 2) / 4) * ‖SobolevH1.toLp (SobolevH1.negPartH1 F)‖ ^ 2 :=
    norm_stereoToD1p0_sq hd v (SobolevH1.negPartH1 F)
  have hf_eq : ‖f‖ ^ 2 =
      SobolevH1.dirichletForm F F + ((d : ℝ) * (d - 2) / 4) * ‖SobolevH1.toLp F‖ ^ 2 :=
    (congr_arg (fun w ↦ ‖w‖ ^ 2) hF.symm).trans (norm_stereoToD1p0_sq hd v F)
  have hd' : (2 : ℝ) < d := by exact_mod_cast hd
  exact halg _ _ _ _ _ _ _ _ _ _ hp hn hf_eq (by positivity)
    (SobolevH1.dirichletForm_posPartH1_add_negPartH1_le F)
    (norm_toLp_posPartH1_sq_add_negPartH1_sq F)

end LatticeD1p0

end TauCeti.Yamabe
