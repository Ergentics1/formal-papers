module

public import PaperLib.Analysis.HarmonicMapping.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Schwarz

/-!
# Quasiconformal Planar Harmonic Mappings and Holomorphic Dilatation Bounds

This module develops the theory of the holomorphic (second complex) dilatation and sense-preserving
$K$-quasiconformal planar harmonic mappings `f : ℂ → ℂ` on top of
`PaperLib.Analysis.HarmonicMapping.Basic` and `Mathlib`'s complex Schwarz lemma.

## Main declarations

* `Complex.harmonicDilatation`: the holomorphic (second complex) dilatation
  $\omega_f(z) = \overline{\partial_{\bar z} f(z)} / \partial_z f(z)$, satisfying
  `‖harmonicDilatation f z‖ = ‖beltramiCoeff f z‖` and evaluating to `deriv g z / deriv h z` on
  canonical decompositions `h + conj g`.
* `Complex.analyticOnNhd_harmonicDilatation`, `Complex.differentiableOn_harmonicDilatation`:
  holomorphicity and complex analyticity of `harmonicDilatation f` on any open set where `f` is
  harmonic and sense-preserving.
* `Complex.IsKQuasiconformalHarmonicOn`: sense-preserving $K$-quasiconformal harmonic mappings on
  `U : Set ℂ` (harmonic on neighborhoods of `U`, sense-preserving on `U`, a topological embedding
  on `U`—equivalently injective and automatically an open embedding / homeomorphism onto an open
  image when `U` is open—with `1 ≤ K` and dilatation bounded by `beltramiEccentricity K`), together
  with open-image and homeomorphism extractions, monotonicity in the domain and dilatation
  parameter, open-set congruence, equivalence with the holomorphic-dilatation bound
  `‖harmonicDilatation f z‖ ≤ beltramiEccentricity K` and with the directional stretch bound
  `maxDirectionalStretch f z ≤ K * minDirectionalStretch f z`, and canonical decomposition on open
  balls.
* `Complex.norm_harmonicDilatation_le_mul_norm_of_bar_zero`,
  `Complex.IsKQuasiconformalHarmonicOn.norm_harmonicDilatation_le_mul_norm`,
  `Complex.IsKQuasiconformalHarmonicOn.norm_bar_le_mul_norm`,
  `Complex.IsSensePreservingOn.norm_harmonicDilatation_le_norm`,
  `Complex.IsSensePreservingOn.norm_bar_le_norm`: Schwarz-type dilatation bounds on the unit disc
  `Metric.ball (0 : ℂ) 1` when `∂_{\bar z} f(0) = 0`, covering all eccentricity bounds including
  both $K$-quasiconformal (`k = beltramiEccentricity K < 1`) and general sense-preserving (`k = 1`)
  harmonic mappings, together with decomposed derivative forms and nonlinear sharpness/separation
  witnesses.
-/

@[expose] public section

namespace Complex

open Filter InnerProductSpace Metric Real Set
open scoped ComplexConjugate Topology

/-! ### Holomorphic dilatation of a planar harmonic mapping -/

section HarmonicDilatation

/-- The holomorphic (second complex) dilatation
$\omega_f(z) = \overline{\partial_{\bar z} f(z)} / \partial_z f(z)$ of a planar mapping
`f : ℂ → ℂ` at `z`, evaluating to `0` when `∂_z f(z) = 0`. -/
noncomputable def harmonicDilatation (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  conj (planarWirtingerDerivBar f z) / planarWirtingerDeriv f z

/-- Function-level unfolding of `Complex.harmonicDilatation`. -/
lemma harmonicDilatation_def (f : ℂ → ℂ) :
    harmonicDilatation f =
      fun z ↦ conj (planarWirtingerDerivBar f z) / planarWirtingerDeriv f z := rfl

/-- Pointwise evaluation of `Complex.harmonicDilatation`. -/
@[simp, grind =]
lemma harmonicDilatation_apply (f : ℂ → ℂ) (z : ℂ) :
    harmonicDilatation f z =
      conj (planarWirtingerDerivBar f z) / planarWirtingerDeriv f z := rfl

/-- Modulus formula `‖harmonicDilatation f z‖ = ‖∂_{\bar z} f(z)‖ / ‖∂_z f(z)‖`. -/
theorem norm_harmonicDilatation (f : ℂ → ℂ) (z : ℂ) :
    ‖harmonicDilatation f z‖ =
      ‖planarWirtingerDerivBar f z‖ / ‖planarWirtingerDeriv f z‖ := by
  rw [harmonicDilatation_apply, norm_div, norm_conj]

/-- The holomorphic dilatation and the Beltrami coefficient have equal modulus everywhere. -/
theorem norm_harmonicDilatation_eq (f : ℂ → ℂ) (z : ℂ) :
    ‖harmonicDilatation f z‖ = ‖beltramiCoeff f z‖ := by
  rw [norm_harmonicDilatation, beltramiCoeff_apply, norm_div]

/-- At a complex-differentiable point, the holomorphic dilatation vanishes. -/
theorem harmonicDilatation_of_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    harmonicDilatation f z = 0 := by
  rw [harmonicDilatation_apply, planarWirtingerDerivBar_of_differentiableAt hf, map_zero, zero_div]

/-- Holomorphic dilatation of `h + conj g` at a point where `h` and `g` are complex-differentiable:
`ω_{h + conj g}(z) = deriv g z / deriv h z`. -/
theorem harmonicDilatation_add_conj {h g : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z) :
    harmonicDilatation (fun w ↦ h w + conj (g w)) z = deriv g z / deriv h z := by
  rw [harmonicDilatation_apply, planarWirtingerDeriv_add_conj hh hg,
    planarWirtingerDerivBar_add_conj hh hg, conj_conj]

/-- Germ invariance of `Complex.harmonicDilatation`. -/
theorem _root_.Filter.EventuallyEq.harmonicDilatation {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h : f₁ =ᶠ[𝓝 z] f₂) :
    harmonicDilatation f₁ z = harmonicDilatation f₂ z := by
  rw [harmonicDilatation_apply, harmonicDilatation_apply, h.planarWirtingerDerivBar,
    h.planarWirtingerDeriv]

/-- At any point `z ∈ U` of a sense-preserving map on `U`, `0 < ‖∂_z f(z)‖`. -/
theorem IsSensePreservingOn.norm_planarWirtingerDeriv_pos {f : ℂ → ℂ} {U : Set ℂ}
    (hsp : IsSensePreservingOn f U) {z : ℂ} (hz : z ∈ U) :
    0 < ‖planarWirtingerDeriv f z‖ :=
  (norm_nonneg _).trans_lt (isSensePreservingOn_iff.mp hsp z hz)

/-- At any point `z ∈ U` of a sense-preserving map on `U`, `∂_z f(z) ≠ 0`. -/
theorem IsSensePreservingOn.planarWirtingerDeriv_ne_zero {f : ℂ → ℂ} {U : Set ℂ}
    (hsp : IsSensePreservingOn f U) {z : ℂ} (hz : z ∈ U) :
    planarWirtingerDeriv f z ≠ 0 :=
  norm_pos_iff.mp (hsp.norm_planarWirtingerDeriv_pos hz)

/-- If `f` is sense-preserving on `U`, then `‖harmonicDilatation f z‖ < 1` for every `z ∈ U`. -/
theorem IsSensePreservingOn.norm_harmonicDilatation_lt_one {f : ℂ → ℂ} {U : Set ℂ}
    (hsp : IsSensePreservingOn f U) {z : ℂ} (hz : z ∈ U) :
    ‖harmonicDilatation f z‖ < 1 := by
  rw [norm_harmonicDilatation, div_lt_one (hsp.norm_planarWirtingerDeriv_pos hz)]
  exact isSensePreservingOn_iff.mp hsp z hz

/-- For a sense-preserving map `f` on `U` and `z ∈ U`, bounding `‖harmonicDilatation f z‖ ≤ k` is
equivalent to `‖∂_{\bar z} f(z)‖ ≤ k * ‖∂_z f(z)‖`. -/
theorem IsSensePreservingOn.norm_harmonicDilatation_le_iff {f : ℂ → ℂ} {U : Set ℂ}
    (hsp : IsSensePreservingOn f U) {z : ℂ} (hz : z ∈ U) {k : ℝ} :
    ‖harmonicDilatation f z‖ ≤ k ↔
      ‖planarWirtingerDerivBar f z‖ ≤ k * ‖planarWirtingerDeriv f z‖ := by
  rw [norm_harmonicDilatation, div_le_iff₀ (hsp.norm_planarWirtingerDeriv_pos hz)]

/-- On an open set `U` where `f` agrees with `h + conj g` for complex-analytic `h, g`, the
holomorphic dilatation equals `deriv g z / deriv h z`. -/
theorem harmonicDilatation_eq_div_of_eqOn_add_conj {f h g : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hh : AnalyticOnNhd ℂ h U) (hg : AnalyticOnNhd ℂ g U)
    (hfg : EqOn f (fun w ↦ h w + conj (g w)) U) {z : ℂ} (hz : z ∈ U) :
    harmonicDilatation f z = deriv g z / deriv h z := by
  have hev : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) := hfg.eventuallyEq_of_mem (hU.mem_nhds hz)
  rw [hev.harmonicDilatation,
    harmonicDilatation_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt]

/-- On an open set `U` where a sense-preserving map `f` agrees with `h + conj g` for
complex-analytic `h, g`, bounding `‖harmonicDilatation f z‖ ≤ k` at `z ∈ U` is equivalent to
`‖deriv g z‖ ≤ k * ‖deriv h z‖`. -/
theorem norm_harmonicDilatation_le_iff_of_eqOn_add_conj {f h g : ℂ → ℂ} {U : Set ℂ} {k : ℝ}
    (hU : IsOpen U) (hh : AnalyticOnNhd ℂ h U) (hg : AnalyticOnNhd ℂ g U)
    (hfg : EqOn f (fun w ↦ h w + conj (g w)) U) (hsp : IsSensePreservingOn f U)
    {z : ℂ} (hz : z ∈ U) :
    ‖harmonicDilatation f z‖ ≤ k ↔ ‖deriv g z‖ ≤ k * ‖deriv h z‖ := by
  have hev : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) := hfg.eventuallyEq_of_mem (hU.mem_nhds hz)
  rw [hsp.norm_harmonicDilatation_le_iff hz, hev.planarWirtingerDerivBar, hev.planarWirtingerDeriv,
    planarWirtingerDerivBar_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt,
    planarWirtingerDeriv_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt, norm_conj]

/-- If `U` is open and `f` is harmonic on neighborhoods of `U` and sense-preserving on `U`, then
`harmonicDilatation f` is complex-analytic on neighborhoods of `U`. -/
theorem analyticOnNhd_harmonicDilatation {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : HarmonicOnNhd f U) (hsp : IsSensePreservingOn f U) :
    AnalyticOnNhd ℂ (harmonicDilatation f) U := by
  intro z₀ hz₀
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  obtain ⟨h, g, hh, hg, _, hfg⟩ :=
    exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball (hf.mono hball)
  have hz₀_ball : z₀ ∈ ball z₀ R := mem_ball_self hR
  have heq : EqOn (harmonicDilatation f) (fun z ↦ deriv g z / deriv h z) (ball z₀ R) :=
    fun z hz ↦ harmonicDilatation_eq_div_of_eqOn_add_conj isOpen_ball hh hg hfg hz
  have hev_f : f =ᶠ[𝓝 z₀] fun w ↦ h w + conj (g w) :=
    Filter.eventuallyEq_of_mem (ball_mem_nhds z₀ hR) hfg
  have hdh_ne : deriv h z₀ ≠ 0 := by
    rw [← planarWirtingerDeriv_add_conj (hh z₀ hz₀_ball).differentiableAt
      (hg z₀ hz₀_ball).differentiableAt, ← hev_f.planarWirtingerDeriv]
    exact hsp.planarWirtingerDeriv_ne_zero hz₀
  have han_div : AnalyticAt ℂ (fun z ↦ deriv g z / deriv h z) z₀ :=
    (hg z₀ hz₀_ball).deriv.div (hh z₀ hz₀_ball).deriv hdh_ne
  exact (analyticAt_congr (Filter.eventuallyEq_of_mem (ball_mem_nhds z₀ hR) heq)).mpr han_div

/-- If `U` is open and `f` is harmonic on neighborhoods of `U` and sense-preserving on `U`, then
`harmonicDilatation f` is complex-differentiable on `U`. -/
theorem differentiableOn_harmonicDilatation {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : HarmonicOnNhd f U) (hsp : IsSensePreservingOn f U) :
    DifferentiableOn ℂ (harmonicDilatation f) U :=
  (analyticOnNhd_harmonicDilatation hU hf hsp).differentiableOn

end HarmonicDilatation

/-! ### Sense-preserving $K$-quasiconformal harmonic mappings -/

section QuasiconformalHarmonic

/-- A planar mapping `f : ℂ → ℂ` is a sense-preserving `K`-quasiconformal harmonic mapping on
`U : Set ℂ` if `f` is harmonic on neighborhoods of `U`, sense-preserving on `U`, a topological
embedding on `U` (hence a homeomorphism from `U` onto `f '' U`, and automatically an open
embedding onto an open set when `U` is open), `1 ≤ K`, and
`‖∂_{\bar z} f(z)‖ ≤ beltramiEccentricity K * ‖∂_z f(z)‖` for every `z ∈ U`. -/
def IsKQuasiconformalHarmonicOn (K : ℝ) (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  HarmonicOnNhd f U ∧ IsSensePreservingOn f U ∧ Topology.IsEmbedding (U.domRestrict f) ∧ 1 ≤ K ∧
    ∀ z ∈ U, ‖planarWirtingerDerivBar f z‖ ≤ beltramiEccentricity K * ‖planarWirtingerDeriv f z‖

/-- Predicate-level unfolding of `Complex.IsKQuasiconformalHarmonicOn`. -/
lemma isKQuasiconformalHarmonicOn_def (K : ℝ) (f : ℂ → ℂ) (U : Set ℂ) :
    IsKQuasiconformalHarmonicOn K f U =
      (HarmonicOnNhd f U ∧ IsSensePreservingOn f U ∧ Topology.IsEmbedding (U.domRestrict f) ∧
        1 ≤ K ∧ ∀ z ∈ U, ‖planarWirtingerDerivBar f z‖ ≤
          beltramiEccentricity K * ‖planarWirtingerDeriv f z‖) := rfl

/-- Definitional characterization of `Complex.IsKQuasiconformalHarmonicOn`. -/
@[simp, grind =]
lemma isKQuasiconformalHarmonicOn_iff {K : ℝ} {f : ℂ → ℂ} {U : Set ℂ} :
    IsKQuasiconformalHarmonicOn K f U ↔
      HarmonicOnNhd f U ∧ IsSensePreservingOn f U ∧ Topology.IsEmbedding (U.domRestrict f) ∧
        1 ≤ K ∧ ∀ z ∈ U, ‖planarWirtingerDerivBar f z‖ ≤
          beltramiEccentricity K * ‖planarWirtingerDeriv f z‖ := Iff.rfl

/-- Harmonicity projection from `IsKQuasiconformalHarmonicOn`. -/
theorem IsKQuasiconformalHarmonicOn.harmonicOnNhd {K : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (h : IsKQuasiconformalHarmonicOn K f U) : HarmonicOnNhd f U := h.1

/-- Sense-preservation projection from `IsKQuasiconformalHarmonicOn`. -/
theorem IsKQuasiconformalHarmonicOn.isSensePreservingOn {K : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (h : IsKQuasiconformalHarmonicOn K f U) : IsSensePreservingOn f U := h.2.1

/-- Topological embedding projection from `IsKQuasiconformalHarmonicOn`. -/
theorem IsKQuasiconformalHarmonicOn.isEmbedding_domRestrict {K : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (h : IsKQuasiconformalHarmonicOn K f U) : Topology.IsEmbedding (U.domRestrict f) := h.2.2.1

/-- Global injectivity (univalence) on `U` from `IsKQuasiconformalHarmonicOn`. -/
theorem IsKQuasiconformalHarmonicOn.injOn {K : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (h : IsKQuasiconformalHarmonicOn K f U) : Set.InjOn f U :=
  Set.injOn_iff_injective.mpr h.isEmbedding_domRestrict.injective

/-- Homeomorphism from `U` onto its image `f '' U` induced by `IsKQuasiconformalHarmonicOn`. -/
noncomputable def IsKQuasiconformalHarmonicOn.toHomeomorph {K : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (h : IsKQuasiconformalHarmonicOn K f U) : U ≃ₜ (f '' U) :=
  h.isEmbedding_domRestrict.toHomeomorph.trans (Homeomorph.setCongr (Set.range_domRestrict f U))

/-- Pointwise evaluation of `IsKQuasiconformalHarmonicOn.toHomeomorph`. -/
@[simp]
lemma IsKQuasiconformalHarmonicOn.toHomeomorph_apply {K : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (h : IsKQuasiconformalHarmonicOn K f U) (z : U) :
    (h.toHomeomorph z : ℂ) = f z := rfl

/-- Dilatation threshold `1 ≤ K` from `IsKQuasiconformalHarmonicOn`. -/
theorem IsKQuasiconformalHarmonicOn.one_le {K : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (h : IsKQuasiconformalHarmonicOn K f U) : 1 ≤ K := h.2.2.2.1

/-- Pointwise antiholomorphic Wirtinger bound from `IsKQuasiconformalHarmonicOn`. -/
theorem IsKQuasiconformalHarmonicOn.norm_bar_le {K : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (h : IsKQuasiconformalHarmonicOn K f U) {z : ℂ} (hz : z ∈ U) :
    ‖planarWirtingerDerivBar f z‖ ≤ beltramiEccentricity K * ‖planarWirtingerDeriv f z‖ :=
  h.2.2.2.2 z hz

/-- Pointwise holomorphic-dilatation bound `‖harmonicDilatation f z‖ ≤ beltramiEccentricity K` from
`IsKQuasiconformalHarmonicOn`. -/
theorem IsKQuasiconformalHarmonicOn.norm_harmonicDilatation_le {K : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (h : IsKQuasiconformalHarmonicOn K f U) {z : ℂ} (hz : z ∈ U) :
    ‖harmonicDilatation f z‖ ≤ beltramiEccentricity K :=
  (h.isSensePreservingOn.norm_harmonicDilatation_le_iff hz).mpr (h.norm_bar_le hz)

private noncomputable def mulLeftRealCLE (c : ℂ) (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ where
  toFun v := c * v
  map_add' _ _ := mul_add c _ _
  map_smul' r v := by simp only [Complex.real_smul, RingHom.id_apply]; ring
  invFun v := c⁻¹ * v
  left_inv v := inv_mul_cancel_left₀ hc v
  right_inv v := mul_inv_cancel_left₀ hc v
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

private noncomputable def sensePreservingLinearEquiv (a b : ℂ) (hlt : ‖b‖ < ‖a‖) :
    ℂ ≃L[ℝ] ℂ := by
  have ha0 : a ≠ 0 := norm_pos_iff.mp ((norm_nonneg b).trans_lt hlt)
  have hns : normSq (b / a) ≠ 1 := by
    rw [normSq_eq_norm_sq, norm_div]
    have hlt1 : ‖b‖ / ‖a‖ < 1 := (div_lt_one (norm_pos_iff.mpr ha0)).mpr hlt
    intro h1
    nlinarith [div_nonneg (norm_nonneg b) (norm_nonneg a)]
  exact (TauCeti.Beltrami.linearEquiv (b / a) hns).trans (mulLeftRealCLE a ha0)

private lemma sensePreservingLinearEquiv_apply (a b : ℂ) (hlt : ‖b‖ < ‖a‖) (v : ℂ) :
    sensePreservingLinearEquiv a b hlt v = a * v + b * conj v := by
  have ha0 : a ≠ 0 := norm_pos_iff.mp ((norm_nonneg b).trans_lt hlt)
  simp only [sensePreservingLinearEquiv, ContinuousLinearEquiv.trans_apply,
    TauCeti.Beltrami.linearEquiv_apply, mulLeftRealCLE, ContinuousLinearEquiv.coe_mk,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  field_simp [ha0]

private lemma isOpen_image_of_harmonicOnNhd_isSensePreservingOn {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : HarmonicOnNhd f U) (hsp : IsSensePreservingOn f U) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  let e : ℂ ≃L[ℝ] ℂ :=
    sensePreservingLinearEquiv (planarWirtingerDeriv f z) (planarWirtingerDerivBar f z)
      (isSensePreservingOn_iff.mp hsp z hz)
  have hfderiv : fderiv ℝ f z = (e : ℂ →L[ℝ] ℂ) := by
    ext v
    rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar,
      ContinuousLinearEquiv.coe_coe, sensePreservingLinearEquiv_apply]
  have hstrict : HasStrictFDerivAt f (e : ℂ →L[ℝ] ℂ) z := by
    rw [← hfderiv]
    exact (hf z hz).1.hasStrictFDerivAt_fderiv two_ne_zero
  rw [← hstrict.map_nhds_eq_of_equiv]
  exact image_mem_map (hU.mem_nhds hz)

/-- Automatic open-embedding upgrade on open sets: an injective sense-preserving harmonic mapping
on an open set `U` restricts to an open embedding `U.domRestrict f` (in particular a homeomorphism
onto the open image `f '' U`). -/
theorem isOpenEmbedding_domRestrict_of_harmonicOnNhd_isSensePreservingOn_injOn
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : HarmonicOnNhd f U)
    (hsp : IsSensePreservingOn f U) (hinj : Set.InjOn f U) :
    Topology.IsOpenEmbedding (U.domRestrict f) := by
  have hcont : Continuous (U.domRestrict f) :=
    continuousOn_iff_continuous_domRestrict.mp fun z hz ↦
      ((hf z hz).1.continuousAt).continuousWithinAt
  have hopen : IsOpenMap (U.domRestrict f) := by
    intro V hV
    have hW_open : IsOpen ((↑) '' V : Set ℂ) := hU.isOpenMap_subtype_val V hV
    have hW_sub : ((↑) '' V : Set ℂ) ⊆ U := Subtype.coe_image_subset U V
    have himg : U.domRestrict f '' V = f '' ((↑) '' V) := by
      ext w
      simp [Set.domRestrict]
    rw [himg]
    exact isOpen_image_of_harmonicOnNhd_isSensePreservingOn hW_open (hf.mono hW_sub)
      (isSensePreservingOn_iff.mpr fun z hz ↦ isSensePreservingOn_iff.mp hsp z (hW_sub hz))
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont
    (Set.injOn_iff_injective.mp hinj) hopen

/-- Open-image theorem: a sense-preserving `K`-quasiconformal harmonic mapping sends any open
domain `U` onto an open set `f '' U`. -/
theorem IsKQuasiconformalHarmonicOn.isOpen_image {K : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (h : IsKQuasiconformalHarmonicOn K f U) (hU : IsOpen U) : IsOpen (f '' U) :=
  isOpen_image_of_harmonicOnNhd_isSensePreservingOn hU h.harmonicOnNhd h.isSensePreservingOn

/-- On an open set `U`, a sense-preserving `K`-quasiconformal harmonic mapping restricts to an open
embedding `U.domRestrict f : U → ℂ`. -/
theorem IsKQuasiconformalHarmonicOn.isOpenEmbedding_domRestrict {K : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (h : IsKQuasiconformalHarmonicOn K f U) (hU : IsOpen U) :
    Topology.IsOpenEmbedding (U.domRestrict f) :=
  isOpenEmbedding_domRestrict_of_harmonicOnNhd_isSensePreservingOn_injOn hU h.harmonicOnNhd
    h.isSensePreservingOn h.injOn

/-- On an open set `U`, `IsKQuasiconformalHarmonicOn K f U` is equivalent to harmonicity,
sense-preservation, global injectivity `Set.InjOn f U`, `1 ≤ K`, and the pointwise Wirtinger
dilatation bound. -/
theorem isKQuasiconformalHarmonicOn_iff_injOn {K : ℝ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) :
    IsKQuasiconformalHarmonicOn K f U ↔
      HarmonicOnNhd f U ∧ IsSensePreservingOn f U ∧ Set.InjOn f U ∧ 1 ≤ K ∧
        ∀ z ∈ U, ‖planarWirtingerDerivBar f z‖ ≤
          beltramiEccentricity K * ‖planarWirtingerDeriv f z‖ := by
  refine ⟨fun h ↦ ⟨h.harmonicOnNhd, h.isSensePreservingOn, h.injOn, h.one_le,
    fun _ hz ↦ h.norm_bar_le hz⟩, ?_⟩
  rintro ⟨hf, hsp, hinj, hK, hbar⟩
  exact ⟨hf, hsp,
    (isOpenEmbedding_domRestrict_of_harmonicOnNhd_isSensePreservingOn_injOn hU hf hsp
      hinj).isEmbedding,
    hK, hbar⟩

/-- Domain monotonicity of `IsKQuasiconformalHarmonicOn`. -/
theorem IsKQuasiconformalHarmonicOn.mono {K : ℝ} {f : ℂ → ℂ} {U U' : Set ℂ}
    (h : IsKQuasiconformalHarmonicOn K f U) (hsub : U' ⊆ U) :
    IsKQuasiconformalHarmonicOn K f U' :=
  ⟨h.harmonicOnNhd.mono hsub,
    isSensePreservingOn_iff.mpr fun z hz ↦
      isSensePreservingOn_iff.mp h.isSensePreservingOn z (hsub hz),
    h.isEmbedding_domRestrict.comp (Topology.IsEmbedding.inclusion hsub),
    h.one_le,
    fun _ hz ↦ h.norm_bar_le (hsub hz)⟩

/-- Monotonicity of `IsKQuasiconformalHarmonicOn` in the dilatation parameter `K ≤ K'`. -/
theorem IsKQuasiconformalHarmonicOn.mono_K {K K' : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (h : IsKQuasiconformalHarmonicOn K f U) (hK : K ≤ K') :
    IsKQuasiconformalHarmonicOn K' f U := by
  have hk_mono : beltramiEccentricity K ≤ beltramiEccentricity K' :=
    beltramiEccentricity_mono (by linarith [h.one_le]) hK
  exact ⟨h.harmonicOnNhd, h.isSensePreservingOn, h.isEmbedding_domRestrict, h.one_le.trans hK,
    fun z hz ↦ (h.norm_bar_le hz).trans (mul_le_mul_of_nonneg_right hk_mono (norm_nonneg _))⟩

/-- Congruence of `IsKQuasiconformalHarmonicOn` on an open set `U`. -/
theorem IsKQuasiconformalHarmonicOn.congr {K : ℝ} {f₁ f₂ : ℂ → ℂ} {U : Set ℂ}
    (h : IsKQuasiconformalHarmonicOn K f₁ U) (hU : IsOpen U) (heq : EqOn f₁ f₂ U) :
    IsKQuasiconformalHarmonicOn K f₂ U := by
  have hrest : U.domRestrict f₁ = U.domRestrict f₂ := funext fun z ↦ heq z.2
  refine ⟨fun z hz ↦ ?_, isSensePreservingOn_iff.mpr fun z hz ↦ ?_,
    hrest ▸ h.isEmbedding_domRestrict, h.one_le, fun z hz ↦ ?_⟩
  · exact (harmonicAt_congr_nhds (heq.eventuallyEq_of_mem (hU.mem_nhds hz))).mp
      (h.harmonicOnNhd z hz)
  · have hev := heq.eventuallyEq_of_mem (hU.mem_nhds hz)
    rw [← hev.planarWirtingerDerivBar, ← hev.planarWirtingerDeriv]
    exact isSensePreservingOn_iff.mp h.isSensePreservingOn z hz
  · have hev := heq.eventuallyEq_of_mem (hU.mem_nhds hz)
    rw [← hev.planarWirtingerDerivBar, ← hev.planarWirtingerDeriv]
    exact h.norm_bar_le hz

/-- Characterization of `IsKQuasiconformalHarmonicOn` via the holomorphic dilatation bound
`‖harmonicDilatation f z‖ ≤ beltramiEccentricity K`. -/
theorem isKQuasiconformalHarmonicOn_iff_norm_harmonicDilatation_le
    {K : ℝ} {f : ℂ → ℂ} {U : Set ℂ} :
    IsKQuasiconformalHarmonicOn K f U ↔
      HarmonicOnNhd f U ∧ IsSensePreservingOn f U ∧ Topology.IsEmbedding (U.domRestrict f) ∧
        1 ≤ K ∧ ∀ z ∈ U, ‖harmonicDilatation f z‖ ≤ beltramiEccentricity K := by
  refine ⟨fun h ↦ ⟨h.harmonicOnNhd, h.isSensePreservingOn, h.isEmbedding_domRestrict, h.one_le,
    fun z hz ↦ h.norm_harmonicDilatation_le hz⟩, ?_⟩
  rintro ⟨hf, hsp, hemb, hK, hdil⟩
  exact ⟨hf, hsp, hemb, hK, fun z hz ↦ (hsp.norm_harmonicDilatation_le_iff hz).mp (hdil z hz)⟩

/-- Characterization of `IsKQuasiconformalHarmonicOn` via the directional stretch bound
`maxDirectionalStretch f z ≤ K * minDirectionalStretch f z`. -/
theorem isKQuasiconformalHarmonicOn_iff_stretch {K : ℝ} {f : ℂ → ℂ} {U : Set ℂ} :
    IsKQuasiconformalHarmonicOn K f U ↔
      HarmonicOnNhd f U ∧ IsSensePreservingOn f U ∧ Topology.IsEmbedding (U.domRestrict f) ∧
        1 ≤ K ∧ ∀ z ∈ U, maxDirectionalStretch f z ≤ K * minDirectionalStretch f z := by
  rw [isKQuasiconformalHarmonicOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hsp ↦ and_congr_right fun _ ↦
    and_congr_right fun hK ↦ forall₂_congr fun z hz ↦ ?_
  have hlt := isSensePreservingOn_iff.mp hsp z hz
  have hpos : 0 < K + 1 := by linarith
  rw [maxDirectionalStretch_apply, minDirectionalStretch_apply,
    abs_of_nonneg (sub_nonneg.mpr hlt.le), beltramiEccentricity_def, div_mul_eq_mul_div,
    le_div_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- Pointwise directional stretch inequality `Λ_f(z) ≤ K * λ_f(z)` for a sense-preserving
`K`-quasiconformal harmonic mapping. -/
theorem IsKQuasiconformalHarmonicOn.maxDirectionalStretch_le
    {K : ℝ} {f : ℂ → ℂ} {U : Set ℂ} (h : IsKQuasiconformalHarmonicOn K f U)
    {z : ℂ} (hz : z ∈ U) :
    maxDirectionalStretch f z ≤ K * minDirectionalStretch f z :=
  (isKQuasiconformalHarmonicOn_iff_stretch.mp h).2.2.2.2 z hz

/-- Decomposed characterization of `IsKQuasiconformalHarmonicOn` for `f = h + conj g` with
`h, g` complex-analytic on neighborhoods of `U`. -/
theorem isKQuasiconformalHarmonicOn_add_conj_iff {K : ℝ} {h g : ℂ → ℂ} {U : Set ℂ}
    (hh : AnalyticOnNhd ℂ h U) (hg : AnalyticOnNhd ℂ g U) :
    IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) U ↔
      Topology.IsEmbedding (U.domRestrict fun z ↦ h z + conj (g z)) ∧ 1 ≤ K ∧
        (∀ z ∈ U, ‖deriv g z‖ < ‖deriv h z‖) ∧
        (∀ z ∈ U, ‖deriv g z‖ ≤ beltramiEccentricity K * ‖deriv h z‖) := by
  rw [isKQuasiconformalHarmonicOn_iff,
    isSensePreservingOn_add_conj_iff (fun z hz ↦ (hh z hz).differentiableAt)
      (fun z hz ↦ (hg z hz).differentiableAt)]
  have hharm : HarmonicOnNhd (fun z ↦ h z + conj (g z)) U :=
    harmonicOnNhd_add_conj_of_analyticOnNhd hh hg
  have hbar : (∀ z ∈ U, ‖planarWirtingerDerivBar (fun w ↦ h w + conj (g w)) z‖ ≤
      beltramiEccentricity K * ‖planarWirtingerDeriv (fun w ↦ h w + conj (g w)) z‖) ↔
      (∀ z ∈ U, ‖deriv g z‖ ≤ beltramiEccentricity K * ‖deriv h z‖) := by
    refine forall₂_congr fun z hz ↦ ?_
    rw [planarWirtingerDerivBar_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt,
      planarWirtingerDeriv_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt,
      norm_conj]
  rw [hbar]
  exact ⟨fun ⟨_, hsp, hemb, hK, hle⟩ ↦ ⟨hemb, hK, hsp, hle⟩,
    fun ⟨hemb, hK, hsp, hle⟩ ↦ ⟨hharm, hsp, hemb, hK, hle⟩⟩

/-- Constructing `IsKQuasiconformalHarmonicOn` for `h + conj g` on an open set `U` from
injectivity of `h + conj g` on `U`, `1 ≤ K`, nonvanishing of `deriv h` on `U`, and
`‖deriv g z‖ ≤ beltramiEccentricity K * ‖deriv h z‖` on `U`. -/
theorem isKQuasiconformalHarmonicOn_add_conj_of_deriv_ne_zero {K : ℝ} {h g : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hh : AnalyticOnNhd ℂ h U) (hg : AnalyticOnNhd ℂ g U)
    (hinj : Set.InjOn (fun z ↦ h z + conj (g z)) U) (hK : 1 ≤ K)
    (hdh : ∀ z ∈ U, deriv h z ≠ 0)
    (hle : ∀ z ∈ U, ‖deriv g z‖ ≤ beltramiEccentricity K * ‖deriv h z‖) :
    IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) U := by
  have hk_lt : beltramiEccentricity K < 1 := (isBeltramiCoeff_beltramiEccentricity hK).lt_one
  have hsp_deriv : ∀ z ∈ U, ‖deriv g z‖ < ‖deriv h z‖ := fun z hz ↦ by
    have hpos : 0 < ‖deriv h z‖ := norm_pos_iff.mpr (hdh z hz)
    exact (hle z hz).trans_lt (by simpa [one_mul] using mul_lt_mul_of_pos_right hk_lt hpos)
  have hharm : HarmonicOnNhd (fun z ↦ h z + conj (g z)) U :=
    harmonicOnNhd_add_conj_of_analyticOnNhd hh hg
  have hsp : IsSensePreservingOn (fun z ↦ h z + conj (g z)) U :=
    (isSensePreservingOn_add_conj_iff (fun z hz ↦ (hh z hz).differentiableAt)
      (fun z hz ↦ (hg z hz).differentiableAt)).mpr hsp_deriv
  have hemb : Topology.IsEmbedding (U.domRestrict fun z ↦ h z + conj (g z)) :=
    (isOpenEmbedding_domRestrict_of_harmonicOnNhd_isSensePreservingOn_injOn hU hharm hsp
      hinj).isEmbedding
  exact (isKQuasiconformalHarmonicOn_add_conj_iff hh hg).mpr ⟨hemb, hK, hsp_deriv, hle⟩

/-- Canonical decomposition of a sense-preserving `K`-quasiconformal harmonic mapping on an open
ball `Metric.ball c R` into complex-analytic components `h, g` with `g c = 0`,
`‖deriv g z‖ < ‖deriv h z‖`, and `‖deriv g z‖ ≤ beltramiEccentricity K * ‖deriv h z‖`. -/
theorem exists_analyticOnNhd_add_conj_of_isKQuasiconformalHarmonicOn_ball
    {K : ℝ} {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hqc : IsKQuasiconformalHarmonicOn K f (ball c R)) :
    ∃ h g : ℂ → ℂ, AnalyticOnNhd ℂ h (ball c R) ∧ AnalyticOnNhd ℂ g (ball c R) ∧
      g c = 0 ∧ (∀ z ∈ ball c R, f z = h z + conj (g z)) ∧
      (∀ z ∈ ball c R, ‖deriv g z‖ < ‖deriv h z‖) ∧
      (∀ z ∈ ball c R, ‖deriv g z‖ ≤ beltramiEccentricity K * ‖deriv h z‖) := by
  obtain ⟨h, g, hh, hg, hgc, hfg⟩ :=
    exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hqc.harmonicOnNhd
  have hqc_sum : IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball c R) :=
    hqc.congr isOpen_ball hfg
  obtain ⟨_, _, hlt, hle⟩ := (isKQuasiconformalHarmonicOn_add_conj_iff hh hg).mp hqc_sum
  exact ⟨h, g, hh, hg, hgc, hfg, hlt, hle⟩

end QuasiconformalHarmonic

/-! ### Schwarz-type dilatation bounds on the unit disc -/

section SchwarzDilatationBound

/-- Schwarz-type dilatation bound on the unit disc: if `f` is harmonic on neighborhoods of
`Metric.ball (0 : ℂ) 1` and sense-preserving on `Metric.ball (0 : ℂ) 1` with `∂_{\bar z} f(0) = 0`
and `‖∂_{\bar z} f(w)‖ ≤ k * ‖∂_z f(w)‖` on `Metric.ball (0 : ℂ) 1`, then
`‖harmonicDilatation f z‖ ≤ k * ‖z‖` for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_harmonicDilatation_le_mul_norm_of_bar_zero {f : ℂ → ℂ} {k : ℝ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hsp : IsSensePreservingOn f (ball (0 : ℂ) 1))
    (hbar0 : planarWirtingerDerivBar f 0 = 0)
    (hbound : ∀ w ∈ ball (0 : ℂ) 1,
      ‖planarWirtingerDerivBar f w‖ ≤ k * ‖planarWirtingerDeriv f w‖)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖harmonicDilatation f z‖ ≤ k * ‖z‖ := by
  have hd : DifferentiableOn ℂ (harmonicDilatation f) (ball (0 : ℂ) 1) :=
    differentiableOn_harmonicDilatation isOpen_ball hf hsp
  have h0 : harmonicDilatation f 0 = 0 := by
    rw [harmonicDilatation_apply, hbar0, map_zero, zero_div]
  have hmaps : MapsTo (harmonicDilatation f) (ball (0 : ℂ) 1)
      (closedBall (harmonicDilatation f 0) k) := by
    intro w hw
    rw [h0, mem_closedBall_zero_iff]
    exact (hsp.norm_harmonicDilatation_le_iff hw).mpr (hbound w hw)
  have hschwarz := dist_le_div_mul_dist_of_mapsTo_ball hd hmaps hz
  simpa only [h0, dist_zero_right, div_one] using hschwarz

/-- Schwarz-type antiholomorphic Wirtinger bound on the unit disc: under the hypotheses of
`norm_harmonicDilatation_le_mul_norm_of_bar_zero`,
`‖∂_{\bar z} f(z)‖ ≤ k * ‖z‖ * ‖∂_z f(z)‖` for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_planarWirtingerDerivBar_le_mul_norm_of_bar_zero {f : ℂ → ℂ} {k : ℝ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hsp : IsSensePreservingOn f (ball (0 : ℂ) 1))
    (hbar0 : planarWirtingerDerivBar f 0 = 0)
    (hbound : ∀ w ∈ ball (0 : ℂ) 1,
      ‖planarWirtingerDerivBar f w‖ ≤ k * ‖planarWirtingerDeriv f w‖)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖planarWirtingerDerivBar f z‖ ≤ k * ‖z‖ * ‖planarWirtingerDeriv f z‖ :=
  (hsp.norm_harmonicDilatation_le_iff hz).mp
    (norm_harmonicDilatation_le_mul_norm_of_bar_zero hf hsp hbar0 hbound hz)

/-- For a sense-preserving `K`-quasiconformal harmonic mapping on `Metric.ball (0 : ℂ) 1` with
`∂_{\bar z} f(0) = 0`, `‖harmonicDilatation f z‖ ≤ beltramiEccentricity K * ‖z‖` on the unit
disc. -/
theorem IsKQuasiconformalHarmonicOn.norm_harmonicDilatation_le_mul_norm {K : ℝ} {f : ℂ → ℂ}
    (h : IsKQuasiconformalHarmonicOn K f (ball (0 : ℂ) 1))
    (hbar0 : planarWirtingerDerivBar f 0 = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖harmonicDilatation f z‖ ≤ beltramiEccentricity K * ‖z‖ :=
  norm_harmonicDilatation_le_mul_norm_of_bar_zero h.harmonicOnNhd h.isSensePreservingOn hbar0
    (fun _ hw ↦ h.norm_bar_le hw) hz

/-- For a sense-preserving `K`-quasiconformal harmonic mapping on `Metric.ball (0 : ℂ) 1` with
`∂_{\bar z} f(0) = 0`, `‖∂_{\bar z} f(z)‖ ≤ beltramiEccentricity K * ‖z‖ * ‖∂_z f(z)‖` on the unit
disc. -/
theorem IsKQuasiconformalHarmonicOn.norm_bar_le_mul_norm {K : ℝ} {f : ℂ → ℂ}
    (h : IsKQuasiconformalHarmonicOn K f (ball (0 : ℂ) 1))
    (hbar0 : planarWirtingerDerivBar f 0 = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖planarWirtingerDerivBar f z‖ ≤ beltramiEccentricity K * ‖z‖ * ‖planarWirtingerDeriv f z‖ :=
  norm_planarWirtingerDerivBar_le_mul_norm_of_bar_zero h.harmonicOnNhd h.isSensePreservingOn hbar0
    (fun _ hw ↦ h.norm_bar_le hw) hz

/-- Limiting `k = 1` Schwarz dilatation bound: for any sense-preserving harmonic mapping on
`Metric.ball (0 : ℂ) 1` with `∂_{\bar z} f(0) = 0`, `‖harmonicDilatation f z‖ ≤ ‖z‖` on the unit
disc. -/
theorem IsSensePreservingOn.norm_harmonicDilatation_le_norm {f : ℂ → ℂ}
    (hsp : IsSensePreservingOn f (ball (0 : ℂ) 1)) (hf : HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hbar0 : planarWirtingerDerivBar f 0 = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖harmonicDilatation f z‖ ≤ ‖z‖ := by
  have h1 := norm_harmonicDilatation_le_mul_norm_of_bar_zero (k := 1) hf hsp hbar0
    (fun w hw ↦ by simpa only [one_mul] using (isSensePreservingOn_iff.mp hsp w hw).le) hz
  simpa only [one_mul] using h1

/-- Limiting `k = 1` Schwarz Wirtinger bound: for any sense-preserving harmonic mapping on
`Metric.ball (0 : ℂ) 1` with `∂_{\bar z} f(0) = 0`, `‖∂_{\bar z} f(z)‖ ≤ ‖z‖ * ‖∂_z f(z)‖` on the
unit disc. -/
theorem IsSensePreservingOn.norm_bar_le_norm {f : ℂ → ℂ}
    (hsp : IsSensePreservingOn f (ball (0 : ℂ) 1)) (hf : HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hbar0 : planarWirtingerDerivBar f 0 = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖planarWirtingerDerivBar f z‖ ≤ ‖z‖ * ‖planarWirtingerDeriv f z‖ :=
  (hsp.norm_harmonicDilatation_le_iff hz).mp (hsp.norm_harmonicDilatation_le_norm hf hbar0 hz)

/-- Decomposed Schwarz derivative bound for a `K`-quasiconformal harmonic mapping `h + conj g` on
`Metric.ball (0 : ℂ) 1` normalized by `deriv g 0 = 0`:
`‖deriv g z‖ ≤ beltramiEccentricity K * ‖z‖ * ‖deriv h z‖`. -/
theorem norm_deriv_le_mul_norm_of_isKQuasiconformalHarmonicOn_add_conj {K : ℝ} {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1))
    (hg0 : deriv g 0 = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv g z‖ ≤ beltramiEccentricity K * ‖z‖ * ‖deriv h z‖ := by
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hbar0 : planarWirtingerDerivBar (fun w ↦ h w + conj (g w)) 0 = 0 := by
    rw [planarWirtingerDerivBar_add_conj (hh 0 h0_mem).differentiableAt
      (hg 0 h0_mem).differentiableAt, hg0, map_zero]
  have hle := hqc.norm_bar_le_mul_norm hbar0 hz
  rwa [planarWirtingerDerivBar_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt,
    planarWirtingerDeriv_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt,
    norm_conj] at hle

/-- Decomposed Schwarz derivative bound for a sense-preserving harmonic mapping `h + conj g` on
`Metric.ball (0 : ℂ) 1` normalized by `deriv g 0 = 0`:
`‖deriv g z‖ ≤ ‖z‖ * ‖deriv h z‖`. -/
theorem norm_deriv_le_norm_of_isSensePreservingOn_add_conj {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hsp : IsSensePreservingOn (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1))
    (hg0 : deriv g 0 = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv g z‖ ≤ ‖z‖ * ‖deriv h z‖ := by
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hbar0 : planarWirtingerDerivBar (fun w ↦ h w + conj (g w)) 0 = 0 := by
    rw [planarWirtingerDerivBar_add_conj (hh 0 h0_mem).differentiableAt
      (hg 0 h0_mem).differentiableAt, hg0, map_zero]
  have hle := hsp.norm_bar_le_norm (harmonicOnNhd_add_conj_of_analyticOnNhd hh hg) hbar0 hz
  rwa [planarWirtingerDerivBar_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt,
    planarWirtingerDeriv_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt,
    norm_conj] at hle

end SchwarzDilatationBound

/-! ### Positive, nonlinear sharpness, and negative benchmark witnesses -/

section Witnesses

/-- Positive conformal witness: for every `K ≥ 1`, the identity map on `ℂ` is a sense-preserving
`K`-quasiconformal harmonic mapping on any set `U`. -/
theorem isKQuasiconformalHarmonicOn_id {K : ℝ} (hK : 1 ≤ K) (U : Set ℂ) :
    IsKQuasiconformalHarmonicOn K id U := by
  have hharm : HarmonicOnNhd id U := by
    have hid : (id : ℂ → ℂ) = fun z ↦ z + conj ((fun _ : ℂ ↦ (0 : ℂ)) z) := by
      ext z
      simp
    rw [hid]
    exact harmonicOnNhd_add_conj_of_analyticOnNhd analyticOnNhd_id analyticOnNhd_const
  refine ⟨hharm, isSensePreservingOn_id U, Topology.IsEmbedding.subtypeVal, hK, fun z _ ↦ ?_⟩
  rw [planarWirtingerDerivBar_id', planarWirtingerDeriv_id', norm_zero, norm_one, mul_one]
  exact (isBeltramiCoeff_beltramiEccentricity hK).nonneg

/-- Every normalized affine Beltrami map `affineBeltramiMap c` is harmonic on neighborhoods of any
subset `U ⊆ ℂ`. -/
theorem harmonicOnNhd_affineBeltramiMap (c : ℂ) (U : Set ℂ) :
    HarmonicOnNhd (affineBeltramiMap c) U := by
  have hdecomp : affineBeltramiMap c =
      fun z ↦ (1 + c)⁻¹ * z + conj (conj (c / (1 + c)) * z) := by
    ext z
    rw [affineBeltramiMap_apply, map_mul, conj_conj, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [hdecomp]
  exact harmonicOnNhd_add_conj_of_analyticOnNhd
    (analyticOnNhd_const.mul analyticOnNhd_id)
    (analyticOnNhd_const.mul analyticOnNhd_id)

/-- Positive affine witness: for `K ≥ 1` and `‖c‖ ≤ beltramiEccentricity K`, the normalized affine
Beltrami map `affineBeltramiMap c` is a sense-preserving `K`-quasiconformal harmonic mapping on any
set `U`. -/
theorem isKQuasiconformalHarmonicOn_affineBeltramiMap {K : ℝ} {c : ℂ}
    (hK : 1 ≤ K) (hc : ‖c‖ ≤ beltramiEccentricity K) (U : Set ℂ) :
    IsKQuasiconformalHarmonicOn K (affineBeltramiMap c) U := by
  have hc_lt : ‖c‖ < 1 := hc.trans_lt (isBeltramiCoeff_beltramiEccentricity hK).lt_one
  have hemb : Topology.IsEmbedding (U.domRestrict (affineBeltramiMap c)) := by
    have hrest : U.domRestrict (affineBeltramiMap c) =
        (affineBeltramiHomeomorph c hc_lt) ∘ (Subtype.val : U → ℂ) := by
      ext z
      simp [Set.domRestrict]
    rw [hrest]
    exact (affineBeltramiHomeomorph c hc_lt).isEmbedding.comp Topology.IsEmbedding.subtypeVal
  refine ⟨harmonicOnNhd_affineBeltramiMap c U,
    isSensePreservingOn_iff_complexJacobian_pos.mpr
      (fun z _ ↦ complexJacobian_affineBeltramiMap_pos hc_lt z),
    hemb, hK, fun z _ ↦ ?_⟩
  rw [planarWirtingerDerivBar_affineBeltramiMap_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

private lemma eq_add_conj_quadratic (a : ℝ) :
    (fun z : ℂ ↦ z + ((a / 2 : ℝ) : ℂ) * conj (z ^ 2)) =
      (fun z : ℂ ↦ z + conj (((a / 2 : ℝ) : ℂ) * z ^ 2)) := by
  ext z
  rw [map_mul, conj_ofReal, map_pow]

private lemma hasDerivAt_const_mul_sq (c z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ c * w ^ 2) (c * ((2 : ℂ) * z)) z := by
  simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using
    (hasDerivAt_pow 2 z).const_mul c

/-- Positive nonlinear witness: for every `K ≥ 1`, the quadratic harmonic polynomial
`z ↦ z + (beltramiEccentricity K / 2) * conj (z ^ 2)` is a sense-preserving `K`-quasiconformal
harmonic mapping on the unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem isKQuasiconformalHarmonicOn_add_half_beltramiEccentricity_mul_conj_sq
    {K : ℝ} (hK : 1 ≤ K) :
    IsKQuasiconformalHarmonicOn K
      (fun z : ℂ ↦ z + ((beltramiEccentricity K / 2 : ℝ) : ℂ) * conj (z ^ 2))
      (ball (0 : ℂ) 1) := by
  rw [eq_add_conj_quadratic]
  have hk := isBeltramiCoeff_beltramiEccentricity hK
  have hinj : Set.InjOn (fun z : ℂ ↦ z + conj (((beltramiEccentricity K / 2 : ℝ) : ℂ) * z ^ 2))
      (ball (0 : ℂ) 1) := by
    intro z hz w hw hzw
    by_contra hne
    have hdiff : z - w =
        -(((beltramiEccentricity K / 2 : ℝ) : ℂ) * conj ((z - w) * (z + w))) := by
      have hfac : ((beltramiEccentricity K / 2 : ℝ) : ℂ) * z ^ 2 -
          ((beltramiEccentricity K / 2 : ℝ) : ℂ) * w ^ 2 =
          ((beltramiEccentricity K / 2 : ℝ) : ℂ) * ((z - w) * (z + w)) := by ring
      calc
        z - w = -(conj (((beltramiEccentricity K / 2 : ℝ) : ℂ) * z ^ 2) -
            conj (((beltramiEccentricity K / 2 : ℝ) : ℂ) * w ^ 2)) := by
              linear_combination hzw
        _ = -conj (((beltramiEccentricity K / 2 : ℝ) : ℂ) * z ^ 2 -
            ((beltramiEccentricity K / 2 : ℝ) : ℂ) * w ^ 2) := by rw [map_sub]
        _ = -conj (((beltramiEccentricity K / 2 : ℝ) : ℂ) * ((z - w) * (z + w))) := by rw [hfac]
        _ = -(((beltramiEccentricity K / 2 : ℝ) : ℂ) * conj ((z - w) * (z + w))) := by
              rw [map_mul, conj_ofReal]
    have hnorm := congrArg norm hdiff
    rw [norm_neg, norm_mul, norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hk.nonneg])] at hnorm
    have hpos : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hsum : ‖z + w‖ < 2 :=
      (norm_add_le z w).trans_lt (by linarith [mem_ball_zero_iff.mp hz, mem_ball_zero_iff.mp hw])
    have hlt : beltramiEccentricity K / 2 * (‖z - w‖ * ‖z + w‖) < ‖z - w‖ := by
      have hcoef : beltramiEccentricity K / 2 * ‖z + w‖ < 1 := by
        have hle : beltramiEccentricity K / 2 * ‖z + w‖ ≤ beltramiEccentricity K / 2 * 2 :=
          mul_le_mul_of_nonneg_left hsum.le (by linarith [hk.nonneg])
        linarith [hk.lt_one]
      nlinarith
    linarith
  refine isKQuasiconformalHarmonicOn_add_conj_of_deriv_ne_zero isOpen_ball analyticOnNhd_id
    (analyticOnNhd_const.mul (analyticOnNhd_id.pow 2)) hinj hK (fun z _ ↦ ?_) (fun z hz ↦ ?_)
  · rw [(hasDerivAt_id' z).deriv]
    exact one_ne_zero
  · have hd : deriv (fun w : ℂ ↦ ((beltramiEccentricity K / 2 : ℝ) : ℂ) * w ^ 2) z =
        (beltramiEccentricity K : ℂ) * z := by
      rw [(hasDerivAt_const_mul_sq _ z).deriv]
      push_cast
      ring
    rw [hd, (hasDerivAt_id' z).deriv, norm_one, mul_one, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hk.nonneg]
    exact mul_le_of_le_one_right hk.nonneg (mem_ball_zero_iff.mp hz).le

/-- The nonlinear quadratic harmonic witness
`z ↦ z + (beltramiEccentricity K / 2) * conj (z ^ 2)` has vanishing antiholomorphic Wirtinger
derivative at the origin. -/
theorem planarWirtingerDerivBar_add_half_beltramiEccentricity_mul_conj_sq_zero (K : ℝ) :
    planarWirtingerDerivBar
      (fun z : ℂ ↦ z + ((beltramiEccentricity K / 2 : ℝ) : ℂ) * conj (z ^ 2)) 0 = 0 := by
  rw [eq_add_conj_quadratic, planarWirtingerDerivBar_add_conj (hasDerivAt_id' 0).differentiableAt
    (hasDerivAt_const_mul_sq _ 0).differentiableAt,
    (hasDerivAt_const_mul_sq _ 0).deriv, mul_zero, mul_zero, map_zero]

/-- Exact holomorphic dilatation `ω(z) = beltramiEccentricity K * z` of the nonlinear quadratic
harmonic witness `z ↦ z + (beltramiEccentricity K / 2) * conj (z ^ 2)`. -/
theorem harmonicDilatation_add_half_beltramiEccentricity_mul_conj_sq (K : ℝ) (z : ℂ) :
    harmonicDilatation
      (fun w : ℂ ↦ w + ((beltramiEccentricity K / 2 : ℝ) : ℂ) * conj (w ^ 2)) z =
      (beltramiEccentricity K : ℂ) * z := by
  rw [eq_add_conj_quadratic, harmonicDilatation_add_conj (hasDerivAt_id' z).differentiableAt
    (hasDerivAt_const_mul_sq _ z).differentiableAt,
    (hasDerivAt_const_mul_sq _ z).deriv, (hasDerivAt_id' z).deriv, div_one]
  push_cast
  ring

/-- Sharpness of the Schwarz dilatation bound: for `K ≥ 1`, the nonlinear quadratic harmonic witness
attains `‖harmonicDilatation _ z‖ = beltramiEccentricity K * ‖z‖` at every `z ∈ ℂ`. -/
theorem norm_harmonicDilatation_add_half_beltramiEccentricity_mul_conj_sq
    {K : ℝ} (hK : 1 ≤ K) (z : ℂ) :
    ‖harmonicDilatation
      (fun w : ℂ ↦ w + ((beltramiEccentricity K / 2 : ℝ) : ℂ) * conj (w ^ 2)) z‖ =
      beltramiEccentricity K * ‖z‖ := by
  rw [harmonicDilatation_add_half_beltramiEccentricity_mul_conj_sq, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (isBeltramiCoeff_beltramiEccentricity hK).nonneg]

/-- Limiting nonlinear witness: `z ↦ z + 2⁻¹ * conj (z ^ 2)` is sense-preserving on the unit disc
`Metric.ball (0 : ℂ) 1`. -/
theorem isSensePreservingOn_add_inv_two_mul_conj_sq :
    IsSensePreservingOn (fun z : ℂ ↦ z + (2 : ℂ)⁻¹ * conj (z ^ 2)) (ball (0 : ℂ) 1) := by
  have heq : (fun z : ℂ ↦ z + (2 : ℂ)⁻¹ * conj (z ^ 2)) =
      (fun z : ℂ ↦ z + conj ((2 : ℂ)⁻¹ * z ^ 2)) := by
    ext z
    rw [map_mul, map_inv₀, map_ofNat, map_pow]
  rw [heq, isSensePreservingOn_add_conj_iff (fun z _ ↦ (hasDerivAt_id' z).differentiableAt)
    (fun z _ ↦ (hasDerivAt_const_mul_sq _ z).differentiableAt)]
  intro z hz
  have hd : deriv (fun w : ℂ ↦ (2 : ℂ)⁻¹ * w ^ 2) z = z := by
    rw [(hasDerivAt_const_mul_sq _ z).deriv]
    ring
  rw [hd, (hasDerivAt_id' z).deriv, norm_one]
  exact mem_ball_zero_iff.mp hz

/-- Separation witness: although `z ↦ z + 2⁻¹ * conj (z ^ 2)` is harmonic and sense-preserving on
`Metric.ball (0 : ℂ) 1`, it is not `K`-quasiconformal harmonic on `Metric.ball (0 : ℂ) 1` for any
`K : ℝ`. -/
theorem not_isKQuasiconformalHarmonicOn_add_inv_two_mul_conj_sq (K : ℝ) :
    ¬ IsKQuasiconformalHarmonicOn K (fun z : ℂ ↦ z + (2 : ℂ)⁻¹ * conj (z ^ 2))
      (ball (0 : ℂ) 1) := by
  intro hqc
  have hk := isBeltramiCoeff_beltramiEccentricity hqc.one_le
  set r : ℝ := (1 + beltramiEccentricity K) / 2 with hr_def
  have hr_pos : 0 < r := by linarith [hk.nonneg, hr_def]
  have hr_lt : r < 1 := by linarith [hk.lt_one, hr_def]
  have hr_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    exact hr_lt
  have heq : (fun z : ℂ ↦ z + (2 : ℂ)⁻¹ * conj (z ^ 2)) =
      (fun z : ℂ ↦ z + conj ((2 : ℂ)⁻¹ * z ^ 2)) := by
    ext z
    rw [map_mul, map_inv₀, map_ofNat, map_pow]
  have hdil : harmonicDilatation (fun z : ℂ ↦ z + (2 : ℂ)⁻¹ * conj (z ^ 2)) (r : ℂ) = (r : ℂ) := by
    rw [heq, harmonicDilatation_add_conj (hasDerivAt_id' (r : ℂ)).differentiableAt
      (hasDerivAt_const_mul_sq _ (r : ℂ)).differentiableAt,
      (hasDerivAt_const_mul_sq _ (r : ℂ)).deriv, (hasDerivAt_id' (r : ℂ)).deriv, div_one]
    ring
  have hle := hqc.norm_harmonicDilatation_le hr_mem
  rw [hdil, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos] at hle
  linarith [hk.lt_one, hr_def]

/-- Negative witness: complex conjugation is not a sense-preserving `K`-quasiconformal harmonic
mapping on any nonempty set `U`. -/
theorem not_isKQuasiconformalHarmonicOn_conj {K : ℝ} {U : Set ℂ} (hU : U.Nonempty) :
    ¬ IsKQuasiconformalHarmonicOn K conj U :=
  fun h ↦ not_isSensePreservingOn_conj hU h.isSensePreservingOn

/-- Negative witness: no planar mapping is `K`-quasiconformal harmonic when `K < 1`. -/
theorem not_isKQuasiconformalHarmonicOn_of_lt_one {K : ℝ} (hK : K < 1)
    (f : ℂ → ℂ) (U : Set ℂ) :
    ¬ IsKQuasiconformalHarmonicOn K f U :=
  fun h ↦ not_le_of_gt hK h.one_le

/-- Negative witness: when `beltramiEccentricity K < ‖c‖` and `U` is nonempty, the normalized
affine Beltrami map `affineBeltramiMap c` is not `K`-quasiconformal harmonic on `U`. -/
theorem not_isKQuasiconformalHarmonicOn_affineBeltramiMap_of_lt_norm {K : ℝ} {c : ℂ} {U : Set ℂ}
    (hc : beltramiEccentricity K < ‖c‖) (hU : U.Nonempty) :
    ¬ IsKQuasiconformalHarmonicOn K (affineBeltramiMap c) U := by
  intro h
  obtain ⟨z, hz⟩ := hU
  have hpos := h.isSensePreservingOn.norm_planarWirtingerDeriv_pos hz
  have hbar := h.norm_bar_le hz
  rw [planarWirtingerDerivBar_affineBeltramiMap_eq_mul, norm_mul] at hbar
  exact not_le_of_gt hc (le_of_mul_le_mul_right hbar hpos)

/-- Negative non-injectivity witness: although `z ↦ z ^ 2` is locally conformal on `{0}ᶜ`, it is
not injective on `{0}ᶜ` and hence not `K`-quasiconformal harmonic on `{0}ᶜ` for any `K : ℝ`. -/
theorem not_isKQuasiconformalHarmonicOn_sq_compl_zero (K : ℝ) :
    ¬ IsKQuasiconformalHarmonicOn K (fun z : ℂ ↦ z ^ 2) ({0}ᶜ) := by
  intro h
  have h1 : (1 : ℂ) ∈ ({0}ᶜ : Set ℂ) := one_ne_zero
  have hm1 : (-1 : ℂ) ∈ ({0}ᶜ : Set ℂ) := neg_ne_zero.mpr one_ne_zero
  have heq : (1 : ℂ) = -1 := h.injOn h1 hm1 (by norm_num)
  norm_num at heq

/-- Negative non-injectivity witness: although `z ↦ Complex.exp (10 * z)` is locally conformal on
`Metric.ball (0 : ℂ) 1`, it is not injective on `Metric.ball (0 : ℂ) 1` and hence not
`K`-quasiconformal harmonic there for any `K : ℝ`. -/
theorem not_isKQuasiconformalHarmonicOn_exp_ten_mul_ball (K : ℝ) :
    ¬ IsKQuasiconformalHarmonicOn K (fun z : ℂ ↦ Complex.exp (10 * z)) (ball (0 : ℂ) 1) := by
  intro h
  let z₂ : ℂ := ((2 * π / 10 : ℝ) : ℂ) * I
  have hz₁ : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hz₂ : z₂ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one,
      abs_of_pos (by positivity)]
    linarith [Real.pi_le_four]
  have hval : Complex.exp (10 * (0 : ℂ)) = Complex.exp (10 * z₂) := by
    have hmul : (10 : ℂ) * z₂ = 2 * π * I := by
      simp only [z₂]
      push_cast
      ring
    rw [mul_zero, Complex.exp_zero, hmul, Complex.exp_two_pi_mul_I]
  have heq : (0 : ℂ) = z₂ := h.injOn hz₁ hz₂ hval
  have him := congrArg Complex.im heq
  simp only [z₂, zero_im, mul_I_im, ofReal_re] at him
  linarith [Real.pi_pos]

end Witnesses

end Complex
