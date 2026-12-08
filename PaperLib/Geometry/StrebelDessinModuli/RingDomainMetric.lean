module

public import PaperLib.Geometry.StrebelDessinModuli.ConeSphericalWitnesses
public import PaperLib.Geometry.StrebelDessinModuli.FourPoleModuli

import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Strebel Ring-Domain Rigidity and Spherical Density Identities

Uniqueness of unit-circumference Jenkins--Strebel ring domains on `OnePoint ℂ` (for at least `3`
poles), non-extendability of ring-domain charts past the unit circle, and the local coordinate
ODE, primitive-chart, and `cosh²` spherical-density identities used downstream in
`PaperLib.Geometry.StrebelDessinModuli.StrebelConeMetric` to establish the local half-disk
spherical-pullback representation and construct the canonical Möbius-equivariant
`(3π, 3π, 3π, 3π)` cone spherical metric `strebelConeMetric`.

## Main declarations

* `TauCeti.RiemannSurface.RingAtlas`, `TauCeti.RiemannSurface.RingAtlas.ofIsStrebelOn`: packaged
  Strebel ring-domain charts `(U, φ, ψ)` on `OnePoint ℂ` with unit circumferences.
* `TauCeti.RiemannSurface.RingAtlas.roundSphereDensity_pullback_eq`,
  `TauCeti.RiemannSurface.RingAtlas.four_mul_exp_div_eq_inv_cosh_sq`: pulled-back round spherical
  density and `cosh²` identities on ring domains.
* `TauCeti.RiemannSurface.exists_local_primitive_chart`: local biholomorphic primitive chart for
  `-4π² q_aff` around any finite regular point where `q` is holomorphic and nonvanishing.
* `TauCeti.RiemannSurface.ringDomain_unique`: uniqueness of `(U, |ψ|)` (up to a unit-modulus
  rotation of `ψ`) for `3 ≤ P.card`.
* `TauCeti.RiemannSurface.not_holomorphic_extension_past_unitDisk`: a unit-circumference ring
  domain chart (for `3 ≤ P.card`) cannot extend injectively across the unit circle while pulling
  back `q` to `-1/(4π²) dw²/w²`.
-/

@[expose] public noncomputable section

open Complex Filter Function IsManifold Metric OnePoint Set Topology
open scoped Manifold MatrixGroups

namespace TauCeti.RiemannSurface

/-! ### 1. Ring-domain data and coordinate differential identities -/

/-- Packaged unit-circumference Jenkins--Strebel ring-domain charts `(U, φ, ψ)` for a quadratic
differential `q` on `OnePoint ℂ` with pole finset `P`. -/
structure RingAtlas (q : QuadraticDifferential (OnePoint ℂ)) (P : Finset (OnePoint ℂ)) where
  /-- Pairwise disjoint open ring domains around each pole. -/
  U : P → Set (OnePoint ℂ)
  /-- Biholomorphisms from the open unit disk onto each ring domain. -/
  φ : P → ℂ → OnePoint ℂ
  /-- Inverse biholomorphisms from each ring domain onto the open unit disk. -/
  ψ : P → OnePoint ℂ → ℂ
  /-- Each ring domain is open and contains its pole. -/
  isOpen_mem : ∀ p, IsOpen (U p) ∧ p.1 ∈ U p
  /-- Ring domains are pairwise disjoint. -/
  pairwise_disjoint : Pairwise fun p₁ p₂ ↦ Disjoint (U p₁) (U p₂)
  /-- The union of the ring domains is dense in `OnePoint ℂ`. -/
  dense_iUnion : Dense (⋃ p : P, U p)
  /-- `φ p` maps `ball 0 1` into `U p`. -/
  mapsTo_φ : ∀ p, MapsTo (φ p) (ball 0 1) (U p)
  /-- `ψ p` maps `U p` into `ball 0 1`. -/
  mapsTo_ψ : ∀ p, MapsTo (ψ p) (U p) (ball 0 1)
  /-- `ψ p` is a left inverse of `φ p` on `ball 0 1`. -/
  leftInvOn : ∀ p, LeftInvOn (ψ p) (φ p) (ball 0 1)
  /-- `ψ p` is a right inverse of `φ p` on `U p`. -/
  rightInvOn : ∀ p, RightInvOn (ψ p) (φ p) (U p)
  /-- `φ p` sends `0` to the pole `p`. -/
  φ_zero : ∀ p, φ p 0 = p.1
  /-- `φ p` is holomorphic on `ball 0 1`. -/
  mdiff_φ : ∀ p, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (φ p) (ball 0 1)
  /-- `ψ p` is holomorphic on `U p`. -/
  mdiff_ψ : ∀ p, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (ψ p) (U p)
  /-- Pullback of `q` along `φ p` is `-((1 / (2π))²) / w² dw²` on `ball 0 1 \ {0}`. -/
  pullback_coeff : ∀ p, ∀ w ∈ ball (0 : ℂ) 1 \ {0},
    (q.pullback (φ p)).coeff (OpenPartialHomeomorph.refl ℂ) w =
      -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / w ^ 2

/-- Extract `RingAtlas` from `q.IsStrebelOn P (fun _ ↦ 1)`. -/
def RingAtlas.ofIsStrebelOn {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    (hq : q.IsStrebelOn P (fun _ ↦ 1)) : RingAtlas q P :=
  let h := hq.2.2.2.2
  let U := Classical.choose h
  let h1 := Classical.choose_spec h
  let φ := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let ψ := Classical.choose h2
  let h3 := Classical.choose_spec h2
  { U := U
    φ := φ
    ψ := ψ
    isOpen_mem := h3.1
    pairwise_disjoint := h3.2.1
    dense_iUnion := h3.2.2.1
    mapsTo_φ := fun p ↦ (h3.2.2.2 p).1
    mapsTo_ψ := fun p ↦ (h3.2.2.2 p).2.1
    leftInvOn := fun p ↦ (h3.2.2.2 p).2.2.1
    rightInvOn := fun p ↦ (h3.2.2.2 p).2.2.2.1
    φ_zero := fun p ↦ (h3.2.2.2 p).2.2.2.2.1
    mdiff_φ := fun p ↦ (h3.2.2.2 p).2.2.2.2.2.1
    mdiff_ψ := fun p ↦ (h3.2.2.2 p).2.2.2.2.2.2.1
    pullback_coeff := fun p w hw ↦ by
      simpa using (h3.2.2.2 p).2.2.2.2.2.2.2 w hw }

private lemma pi_ne_zero_C : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

private lemma four_pi_sq_ne_zero : (4 * (Real.pi : ℂ) ^ 2) ≠ 0 :=
  mul_ne_zero (by norm_num) (pow_ne_zero 2 pi_ne_zero_C)

namespace RingAtlas

variable {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
  (D : RingAtlas q P)

lemma ψ_pole (p : P) : D.ψ p p.1 = 0 := by
  rw [← D.φ_zero p, D.leftInvOn p (mem_ball_self one_pos)]

lemma φ_injOn (p : P) : InjOn (D.φ p) (ball 0 1) :=
  (D.leftInvOn p).injOn

lemma ψ_injOn (p : P) : InjOn (D.ψ p) (D.U p) :=
  (D.rightInvOn p).injOn

lemma φ_eq_pole_iff (p : P) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : D.φ p w = p.1 ↔ w = 0 := by
  constructor
  · intro h; exact D.φ_injOn p hw (mem_ball_self one_pos) (h.trans (D.φ_zero p).symm)
  · rintro rfl; exact D.φ_zero p

lemma ψ_eq_zero_iff (p : P) {x : OnePoint ℂ} (hx : x ∈ D.U p) : D.ψ p x = 0 ↔ x = p.1 := by
  constructor
  · intro h
    have := congrArg (D.φ p) h
    rw [D.rightInvOn p hx, D.φ_zero p] at this
    exact this
  · rintro rfl; exact D.ψ_pole p

lemma image_φ (p : P) : D.φ p '' ball 0 1 = D.U p :=
  Subset.antisymm (D.mapsTo_φ p).image_subset fun x hx ↦
    ⟨D.ψ p x, D.mapsTo_ψ p hx, D.rightInvOn p hx⟩

lemma continuousOn_φ (p : P) : ContinuousOn (D.φ p) (ball 0 1) :=
  (D.mdiff_φ p).continuousOn

lemma continuousOn_ψ (p : P) : ContinuousOn (D.ψ p) (D.U p) :=
  (D.mdiff_ψ p).continuousOn

lemma mdiffAt_φ (p : P) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D.φ p) w :=
  (D.mdiff_φ p).mdifferentiableAt (isOpen_ball.mem_nhds hw)

lemma mdiffAt_ψ (p : P) {x : OnePoint ℂ} (hx : x ∈ D.U p) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D.ψ p) x :=
  (D.mdiff_ψ p).mdifferentiableAt ((D.isOpen_mem p).1.mem_nhds hx)

/-- The affine coordinate representative `z ↦ ψ p (z : OnePoint ℂ)` is complex-differentiable at
every finite point `z` in `U p`. -/
lemma differentiableAt_ψ_coe (p : P) {z : ℂ} (hz : (z : OnePoint ℂ) ∈ D.U p) :
    DifferentiableAt ℂ (fun u : ℂ ↦ D.ψ p (u : OnePoint ℂ)) z := by
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D.ψ p ∘ ((↑) : ℂ → OnePoint ℂ)) z :=
    (D.mdiffAt_ψ p hz).comp z ((OnePoint.contMDiff_coe (𝕜 := ℂ) z).mdifferentiableAt (by simp))
  exact mdifferentiableAt_iff_differentiableAt.mp h1

/-- The affine coordinate representative of `ψ p` is complex-differentiable on `{z | ↑z ∈ U p}`. -/
lemma differentiableOn_ψ_coe (p : P) :
    DifferentiableOn ℂ (fun u : ℂ ↦ D.ψ p (u : OnePoint ℂ)) {z : ℂ | (z : OnePoint ℂ) ∈ D.U p} :=
  fun _ hz ↦ (D.differentiableAt_ψ_coe p hz).differentiableWithinAt

/-- At any finite point `z ∈ U p` with `φ p w = z`, `φ p` is complex-differentiable as a map into
`ℂ` (via `affineChart`) near `w`, and its derivative is the reciprocal of `deriv (ψ p ∘ coe) z`. -/
lemma differentiableAt_affine_comp_φ (p : P) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    {z : ℂ} (hφw : D.φ p w = (z : OnePoint ℂ)) :
    DifferentiableAt ℂ (affineChart ∘ D.φ p) w ∧
      deriv (fun u : ℂ ↦ D.ψ p (u : OnePoint ℂ)) z * deriv (affineChart ∘ D.φ p) w = 1 := by
  have hz_src : (z : OnePoint ℂ) ∈ (affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
    rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty z
  have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (affineChart ∘ D.φ p) w := by
    have haff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) affineChart (D.φ p w) :=
      mdifferentiableAt_of_mem_maximalAtlas affineChart_mem_maxAtlas (hφw ▸ hz_src)
    exact haff.comp w (D.mdiffAt_φ p hw)
  have hdiff : DifferentiableAt ℂ (affineChart ∘ D.φ p) w :=
    mdifferentiableAt_iff_differentiableAt.mp hmd
  refine ⟨hdiff, ?_⟩
  have hU_nhds : D.φ p ⁻¹' (D.U p ∩ affineChart.source) ∈ 𝓝 w := by
    have hopen : IsOpen (D.U p ∩ affineChart.source) :=
      (D.isOpen_mem p).1.inter affineChart.open_source
    have hcont : ContinuousAt (D.φ p) w := (D.mdiffAt_φ p hw).continuousAt
    exact hcont.preimage_mem_nhds (hopen.mem_nhds ⟨D.mapsTo_φ p hw, hφw ▸ hz_src⟩)
  have hev : ((fun u : ℂ ↦ D.ψ p (u : OnePoint ℂ)) ∘ (affineChart ∘ D.φ p)) =ᶠ[𝓝 w] id := by
    filter_upwards [isOpen_ball.mem_nhds hw, hU_nhds] with t ht htU
    simp only [Function.comp_apply, id_eq]
    have hcoe : ((affineChart (D.φ p t) : ℂ) : OnePoint ℂ) = D.φ p t := by
      simpa [OnePoint.affineChart_symm_apply] using affineChart.left_inv htU.2
    rw [hcoe, D.leftInvOn p ht]
  have hder : deriv ((fun u : ℂ ↦ D.ψ p (u : OnePoint ℂ)) ∘ (affineChart ∘ D.φ p)) w = 1 := by
    rw [hev.deriv_eq]; exact deriv_id w
  have hchain : deriv ((fun u : ℂ ↦ D.ψ p (u : OnePoint ℂ)) ∘ (affineChart ∘ D.φ p)) w =
      deriv (fun u : ℂ ↦ D.ψ p (u : OnePoint ℂ)) (affineChart (D.φ p w)) *
        deriv (affineChart ∘ D.φ p) w :=
    deriv_comp w (D.differentiableAt_ψ_coe p (by
      change ((affineChart (D.φ p w) : ℂ) : OnePoint ℂ) ∈ D.U p
      rw [hφw, OnePoint.affineChart_coe]; exact hφw ▸ D.mapsTo_φ p hw)) hdiff
  rw [hφw, OnePoint.affineChart_coe] at hchain
  exact hchain.symm.trans hder

lemma deriv_ψ_coe_ne_zero (p : P) {z : ℂ} (hz : (z : OnePoint ℂ) ∈ D.U p) :
    deriv (fun u : ℂ ↦ D.ψ p (u : OnePoint ℂ)) z ≠ 0 := by
  have hmul := (D.differentiableAt_affine_comp_φ p (D.mapsTo_ψ p hz) (D.rightInvOn p hz)).2
  exact left_ne_zero_of_mul (hmul.symm ▸ one_ne_zero)

/-- Core ODE on `U p`: at every finite point `z ∈ U p \ {p}`,
`(deriv (ψ p ∘ coe) z) ^ 2 = -4π² * q_aff(z) * (ψ p z) ^ 2`. -/
lemma deriv_ψ_coe_sq (p : P) {z : ℂ} (hz : (z : OnePoint ℂ) ∈ D.U p)
    (hzp : (z : OnePoint ℂ) ≠ p.1) :
    (deriv (fun u : ℂ ↦ D.ψ p (u : OnePoint ℂ)) z) ^ 2 =
      -(4 * (Real.pi : ℂ) ^ 2) * q.coeff affineChart z * (D.ψ p (z : OnePoint ℂ)) ^ 2 := by
  set w := D.ψ p (z : OnePoint ℂ)
  have hw : w ∈ ball (0 : ℂ) 1 := D.mapsTo_ψ p hz
  have hw0 : w ≠ 0 := mt (D.ψ_eq_zero_iff p hz).mp hzp
  have hφw : D.φ p w = (z : OnePoint ℂ) := D.rightInvOn p hz
  have hz_src : (z : OnePoint ℂ) ∈ (affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
    rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty z
  have hpb := q.coeff_pullback (φ := D.φ p) (x := w)
    (e := chartAt ℂ w) (d := affineChart)
    (chart_mem_maximalAtlas w) affineChart_mem_maxAtlas (mem_chart_source ℂ w)
    (hφw ▸ hz_src) (D.mdiffAt_φ p hw)
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm,
    id_eq, comp_id] at hpb
  rw [hφw, OnePoint.affineChart_coe, D.pullback_coeff p w ⟨hw, hw0⟩] at hpb
  have hmul := (D.differentiableAt_affine_comp_φ p hw hφw).2
  have hd_ne : deriv (affineChart ∘ D.φ p) w ≠ 0 :=
    right_ne_zero_of_mul (hmul.symm ▸ one_ne_zero)
  have hinv : deriv (fun u : ℂ ↦ D.ψ p (u : OnePoint ℂ)) z = (deriv (affineChart ∘ D.φ p) w)⁻¹ :=
    eq_inv_of_mul_eq_one_left hmul
  rw [hinv, inv_pow]
  have hpi : (2 * (Real.pi : ℂ)) ^ 2 = 4 * (Real.pi : ℂ) ^ 2 := by ring
  have h1 : q.coeff affineChart z =
      (-((1 : ℂ) / (2 * Real.pi)) ^ 2 / w ^ 2) / (deriv (affineChart ∘ D.φ p) w) ^ 2 :=
    eq_div_of_mul_eq (pow_ne_zero 2 hd_ne) hpb.symm
  rw [h1, one_div, inv_pow, hpi]
  field_simp [four_pi_sq_ne_zero, hw0, hd_ne]

/-- On `U p \ {p}`, the affine coefficient of `q` is nonzero. -/
lemma coeff_affineChart_ne_zero (p : P) {z : ℂ} (hz : (z : OnePoint ℂ) ∈ D.U p)
    (hzp : (z : OnePoint ℂ) ≠ p.1) : q.coeff affineChart z ≠ 0 := by
  intro h0
  have hsq := D.deriv_ψ_coe_sq p hz hzp
  rw [h0, mul_zero, zero_mul] at hsq
  exact D.deriv_ψ_coe_ne_zero p hz (sq_eq_zero_iff.mp hsq)

/-- Exact identity expressing the pulled-back round spherical density on `U p \ {p}` in terms of
`4π² ‖q_aff z‖` and `‖ψ p z‖`. -/
lemma roundSphereDensity_pullback_eq (p : P) {z : ℂ} (hz : (z : OnePoint ℂ) ∈ D.U p)
    (hzp : (z : OnePoint ℂ) ≠ p.1) :
    roundSphereDensity (D.ψ p (z : OnePoint ℂ)) *
        ‖deriv (fun u : ℂ ↦ D.ψ p (u : OnePoint ℂ)) z‖ ^ 2 =
      4 * Real.pi ^ 2 * ‖q.coeff affineChart z‖ *
        (4 * ‖D.ψ p (z : OnePoint ℂ)‖ ^ 2 / (1 + ‖D.ψ p (z : OnePoint ℂ)‖ ^ 2) ^ 2) := by
  have hsq := congrArg norm (D.deriv_ψ_coe_sq p hz hzp)
  simp only [norm_pow, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le] at hsq
  rw [roundSphereDensity_def, hsq]
  ring

/-- Universal real inequality `4 t² / (1 + t²)² ≤ 1`. -/
lemma four_mul_sq_div_one_add_sq_le_one (t : ℝ) :
    4 * t ^ 2 / (1 + t ^ 2) ^ 2 ≤ 1 := by
  have hpos : 0 < (1 + t ^ 2) ^ 2 := by positivity
  rw [div_le_one hpos]
  nlinarith [sq_nonneg (1 - t ^ 2)]

/-- `4 * exp(2 s) / (1 + exp(2 s))² = 1 / (Real.cosh s)²`. -/
lemma four_mul_exp_div_eq_inv_cosh_sq (s : ℝ) :
    4 * (Real.exp s) ^ 2 / (1 + (Real.exp s) ^ 2) ^ 2 = (Real.cosh s)⁻¹ ^ 2 := by
  rw [Real.cosh_eq, inv_pow, ← inv_div]
  have he : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
  have h1 : Real.exp (-s) = (Real.exp s)⁻¹ := Real.exp_neg s
  have hden : 1 + Real.exp s ^ 2 ≠ 0 := by positivity
  rw [h1]
  field_simp [he, hden]
  ring

/-- Every zero of `q` (in fact every point with `q.order x > 0`) lies outside every ring domain. -/
lemma notMem_U_of_order_pos (hq : q.IsStrebelOn P (fun _ ↦ 1)) {x : OnePoint ℂ}
    (hx : (0 : WithTop ℤ) < q.order x) (p : P) : x ∉ D.U p := by
  intro hxU
  have hxp : x ≠ p.1 := by
    rintro rfl
    have hp := (hq.isStrebelRingPole p.2).2.2.1
    rw [hp] at hx
    exact absurd hx (by decide)
  set w := D.ψ p x
  have hw : w ∈ ball (0 : ℂ) 1 := D.mapsTo_ψ p hxU
  have hw0 : w ≠ 0 := mt (D.ψ_eq_zero_iff p hxU).mp hxp
  have hφw : D.φ p w = x := D.rightInvOn p hxU
  have hpb := q.coeff_pullback (φ := D.φ p) (x := w)
    (e := chartAt ℂ w) (d := chartAt ℂ x)
    (chart_mem_maximalAtlas w) (chart_mem_maximalAtlas x) (mem_chart_source ℂ w)
    (hφw ▸ mem_chart_source ℂ x) (D.mdiffAt_φ p hw)
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm,
    id_eq, comp_id] at hpb
  rw [hφw, D.pullback_coeff p w ⟨hw, hw0⟩] at hpb
  have hne_lhs : -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / w ^ 2 ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero one_ne_zero
      (mul_ne_zero two_ne_zero pi_ne_zero_C)))) (pow_ne_zero 2 hw0)
  have hq_ne : q.coeff (chartAt ℂ x) (chartAt ℂ x x) ≠ 0 :=
    left_ne_zero_of_mul (hpb.symm ▸ hne_lhs)
  have hxP : x ∉ P := fun hmem ↦ by
    have hp := (hq.isStrebelRingPole hmem).2.2.1
    rw [hp] at hx
    exact absurd hx (by decide)
  have hhol : q.HolomorphicAt x := hq.holomorphicAt_of_notMem hxP
  have ha : AnalyticAt ℂ (q.coeff (chartAt ℂ x)) (chartAt ℂ x x) :=
    (QuadraticDifferential.holomorphicAt_def q x).mp hhol
  have hord0 : q.order x = 0 := by
    rw [QuadraticDifferential.order_def, ha.meromorphicOrderAt_eq]
    simp [analyticOrderAt_eq_zero.mpr (Or.inr hq_ne)]
  rw [hord0] at hx
  exact lt_irrefl _ hx

end RingAtlas

/-! ### 2. Complex analysis helpers: identity theorem on `OnePoint ℂ`, local primitives, and ODEs -/

/-- Identity theorem for holomorphic maps from a connected open subset of `ℂ` into `OnePoint ℂ`. -/
lemma mdifferentiableOn_eqOn_of_eventuallyEq {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    {f g : ℂ → OnePoint ℂ} (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U)
    (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hev : f =ᶠ[𝓝 z₀] g) :
    EqOn f g U := by
  let S : Set ℂ := {z ∈ U | f =ᶠ[𝓝 z] g}
  have hSsub : S ⊆ U := fun _ h ↦ h.1
  have hSopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzU, hfg⟩
    filter_upwards [hUo.mem_nhds hzU, hfg.eventually_nhds] with w hwU hwfg
    exact ⟨hwU, hwfg⟩
  have hSclosed : ∀ z ∈ U, z ∈ closure S → z ∈ S := by
    intro z hzU hzcl
    have hfc : ContinuousAt f z := (hf.mdifferentiableAt (hUo.mem_nhds hzU)).continuousAt
    have hgc : ContinuousAt g z := (hg.mdifferentiableAt (hUo.mem_nhds hzU)).continuousAt
    have hfz_eq : f z = g z := by
      by_contra hne
      obtain ⟨V₁, V₂, hV₁, hV₂, hfV₁, hgV₂, hdisj⟩ := t2_separation hne
      have hnhds : f ⁻¹' V₁ ∩ g ⁻¹' V₂ ∈ 𝓝 z :=
        Filter.inter_mem (hfc.preimage_mem_nhds (hV₁.mem_nhds hfV₁))
          (hgc.preimage_mem_nhds (hV₂.mem_nhds hgV₂))
      obtain ⟨w, ⟨hw1, hw2⟩, hwS⟩ := mem_closure_iff_nhds.mp hzcl _ hnhds
      exact Set.disjoint_left.mp hdisj hw1 (hwS.2.self_of_nhds ▸ hw2)
    let e := chartAt ℂ (f z)
    have hnhds : U ∩ f ⁻¹' e.source ∩ g ⁻¹' e.source ∈ 𝓝 z :=
      Filter.inter_mem
        (Filter.inter_mem (hUo.mem_nhds hzU)
          (hfc.preimage_mem_nhds (e.open_source.mem_nhds (mem_chart_source ℂ (f z)))))
        (hgc.preimage_mem_nhds (e.open_source.mem_nhds (hfz_eq ▸ mem_chart_source ℂ (f z))))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    obtain ⟨w, hwB, hwS⟩ := mem_closure_iff_nhds.mp hzcl (ball z r) (ball_mem_nhds z hr)
    have hfa : AnalyticOnNhd ℂ (e ∘ f) (ball z r) := by
      refine DifferentiableOn.analyticOnNhd (fun t ht ↦ ?_) isOpen_ball
      have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ f) t :=
        (mdifferentiableAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (f z)) (hball ht).1.2).comp
          t (hf.mdifferentiableAt (hUo.mem_nhds (hball ht).1.1))
      exact (mdifferentiableAt_iff_differentiableAt.mp h1).differentiableWithinAt
    have hga : AnalyticOnNhd ℂ (e ∘ g) (ball z r) := by
      refine DifferentiableOn.analyticOnNhd (fun t ht ↦ ?_) isOpen_ball
      have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ g) t :=
        (mdifferentiableAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (f z)) (hball ht).2).comp
          t (hg.mdifferentiableAt (hUo.mem_nhds (hball ht).1.1))
      exact (mdifferentiableAt_iff_differentiableAt.mp h1).differentiableWithinAt
    have heq_ball : EqOn (e ∘ f) (e ∘ g) (ball z r) :=
      hfa.eqOn_of_preconnected_of_eventuallyEq hga (convex_ball z r).isPreconnected hwB
        (hwS.2.mono fun _ h ↦ congrArg e h)
    refine ⟨hzU, Filter.mem_of_superset (ball_mem_nhds z hr) fun t ht ↦ ?_⟩
    have h1 := heq_ball ht
    have h2 := congrArg e.symm h1
    simp only [Function.comp_apply] at h2
    rwa [e.left_inv (hball ht).1.2, e.left_inv (hball ht).2] at h2
  have hcompl_open : IsOpen (U \ S) := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzU, hzS⟩
    have hz_not_cl : z ∉ closure S := fun hcl ↦ hzS (hSclosed z hzU hcl)
    filter_upwards [hUo.mem_nhds hzU, isClosed_closure.isOpen_compl.mem_nhds hz_not_cl]
      with w hwU hwnc
    exact ⟨hwU, fun hwS ↦ hwnc (subset_closure hwS)⟩
  have hUsub : U ⊆ S ∪ (U \ S) := fun z hz ↦ by
    by_cases h : z ∈ S
    · exact Or.inl h
    · exact Or.inr ⟨hz, h⟩
  have hdisj : Disjoint S (U \ S) := disjoint_sdiff_self_right
  have h1 : (U ∩ S).Nonempty := ⟨z₀, hz₀, hz₀, hev⟩
  have h2 : ¬ (U ∩ (U \ S)).Nonempty := by
    intro hne
    have hsplit := hUc S (U \ S) hSopen hcompl_open hUsub h1 hne
    obtain ⟨w, _, hwS, _, hwnS⟩ := hsplit
    exact hwnS hwS
  intro z hz
  have hzS : z ∈ S := by
    by_contra h
    exact h2 ⟨z, hz, hz, h⟩
  exact hzS.2.self_of_nhds

/-- Open annuli `{w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂}` (`0 ≤ r₁ < r₂`) are preconnected. -/
lemma isPreconnected_annulus {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (_h : r₁ < r₂) :
    IsPreconnected {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} := by
  let S : Set (ℝ × ℝ) := Ioo r₁ r₂ ×ˢ univ
  have hSc : IsPreconnected S := isPreconnected_Ioo.prod isPreconnected_univ
  let Φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hΦc : Continuous Φ := by fun_prop
  have himg : Φ '' S = {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} := by
    ext w
    simp only [mem_image, mem_ofPred_eq, Prod.exists, Φ]
    constructor
    · rintro ⟨r, θ, ⟨⟨hr1, hr2⟩, -⟩, rfl⟩
      have hrpos : 0 < r := lt_of_le_of_lt hr₁ hr1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨hr1, hr2⟩
    · rintro ⟨hr1, hr2⟩
      refine ⟨‖w‖, Complex.arg w, ⟨⟨hr1, hr2⟩, trivial⟩, ?_⟩
      exact Complex.norm_mul_exp_arg_mul_I w
  rw [← himg]
  exact hSc.image Φ hΦc.continuousOn

/-- On a connected open set `W ⊆ ℂ \ {0}`, a nonvanishing holomorphic function `g` satisfying
`(g' z)² = (g z / z)²` is either `z ↦ a * z` or `z ↦ a / z`. -/
lemma eq_mul_or_div_of_deriv_sq_eq {W : Set ℂ} (hWo : IsOpen W) (hWc : IsPreconnected W)
    (hW0 : (0 : ℂ) ∉ W) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g W) (hg0 : ∀ w ∈ W, g w ≠ 0)
    (hode : ∀ w ∈ W, (deriv g w) ^ 2 = (g w / w) ^ 2) :
    ∃ a : ℂ, a ≠ 0 ∧ ((∀ w ∈ W, g w = a * w) ∨ (∀ w ∈ W, g w = a / w)) := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · exact ⟨1, one_ne_zero, Or.inl fun _ h ↦ h.elim⟩
  have hga : AnalyticOnNhd ℂ g W := hg.analyticOnNhd hWo
  have hg'a : AnalyticOnNhd ℂ (deriv g) W := (hg.deriv hWo).analyticOnNhd hWo
  let f₁ : ℂ → ℂ := fun w ↦ w * deriv g w - g w
  let f₂ : ℂ → ℂ := fun w ↦ w * deriv g w + g w
  have hf₁ : AnalyticOnNhd ℂ f₁ W := (analyticOnNhd_id.mul hg'a).sub hga
  have hf₂ : AnalyticOnNhd ℂ f₂ W := (analyticOnNhd_id.mul hg'a).add hga
  have hprod : ∀ w ∈ W, f₁ w * f₂ w = 0 := fun w hw ↦ by
    have hw_ne : w ≠ 0 := fun h ↦ hW0 (h ▸ hw)
    have h1 := hode w hw
    rw [div_pow] at h1
    have h2 : w ^ 2 * deriv g w ^ 2 = g w ^ 2 := by
      have := congrArg (fun t ↦ w ^ 2 * t) h1
      simpa [mul_div_cancel₀ _ (pow_ne_zero 2 hw_ne)] using this
    dsimp only [f₁, f₂]
    linear_combination h2
  have hcase : (∀ w ∈ W, f₁ w = 0) ∨ (∀ w ∈ W, f₂ w = 0) := by
    by_cases h1 : ∀ w ∈ W, f₁ w = 0
    · exact Or.inl h1
    · right
      push Not at h1
      obtain ⟨w₁, hw₁, hne1⟩ := h1
      have hopen1 : IsOpen {w ∈ W | f₁ w ≠ 0} :=
        (hf₁.continuousOn.isOpen_inter_preimage hWo isOpen_ne)
      have hev2 : f₂ =ᶠ[𝓝 w₁] 0 := by
        filter_upwards [hopen1.mem_nhds ⟨hw₁, hne1⟩] with w ⟨hwW, hwf₁⟩
        exact (mul_eq_zero.mp (hprod w hwW)).resolve_left hwf₁
      exact fun w hw ↦ hf₂.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hWc hw₁ hev2 hw
  rcases hcase with h1 | h2
  · have hdiff : DifferentiableOn ℂ (fun w ↦ g w / w) W :=
      hg.div differentiableOn_id fun w hw h ↦ hW0 (h ▸ hw)
    have hder0 : W.EqOn (deriv (fun t ↦ g t / t)) 0 := fun w hw ↦ by
      have hw_ne : w ≠ 0 := fun h ↦ hW0 (h ▸ hw)
      have hdg := (hg.differentiableAt (hWo.mem_nhds hw)).hasDerivAt
      have hdiv := hdg.div (hasDerivAt_id w) hw_ne
      change deriv (g / id) w = 0
      rw [hdiv.deriv, id_eq, mul_one, show deriv g w * w - g w = f₁ w by dsimp [f₁]; ring,
        h1 w hw, zero_div]
    have hconst : ∀ w ∈ W, g w / w = g w₀ / w₀ := fun w hw ↦
      hWo.is_const_of_deriv_eq_zero hWc hdiff hder0 hw hw₀
    have hw₀_ne : w₀ ≠ 0 := fun h ↦ hW0 (h ▸ hw₀)
    refine ⟨g w₀ / w₀, div_ne_zero (hg0 w₀ hw₀) hw₀_ne, Or.inl fun w hw ↦ ?_⟩
    have hw_ne : w ≠ 0 := fun h ↦ hW0 (h ▸ hw)
    exact (div_eq_iff hw_ne).mp (hconst w hw)
  · have hdiff : DifferentiableOn ℂ (fun w ↦ w * g w) W := differentiableOn_id.mul hg
    have hder0 : W.EqOn (deriv (fun t ↦ t * g t)) 0 := fun w hw ↦ by
      have hdg := (hg.differentiableAt (hWo.mem_nhds hw)).hasDerivAt
      have hmul := (hasDerivAt_id w).mul hdg
      change deriv (id * g) w = 0
      rw [hmul.deriv, id_eq, one_mul, show g w + w * deriv g w = f₂ w by dsimp [f₂]; ring,
        h2 w hw]
    have hconst : ∀ w ∈ W, w * g w = w₀ * g w₀ := fun w hw ↦
      hWo.is_const_of_deriv_eq_zero hWc hdiff hder0 hw hw₀
    have hw₀_ne : w₀ ≠ 0 := fun h ↦ hW0 (h ▸ hw₀)
    refine ⟨w₀ * g w₀, mul_ne_zero hw₀_ne (hg0 w₀ hw₀), Or.inr fun w hw ↦ ?_⟩
    have hw_ne : w ≠ 0 := fun h ↦ hW0 (h ▸ hw)
    exact (eq_div_iff_mul_eq hw_ne).mpr (by rw [mul_comm]; exact hconst w hw)

/-- On a connected open set `W ⊆ ℂ`, a nonvanishing holomorphic function `g` satisfying
`(g' z)² = (w' z)² * (g z)²` has the form `g z = c * exp (w z)` or `g z = c * exp (-w z)`. -/
lemma eq_mul_exp_or_exp_neg_of_deriv_sq_eq {W : Set ℂ} (hWo : IsOpen W) (hWc : IsPreconnected W)
    {g w : ℂ → ℂ} (hg : DifferentiableOn ℂ g W) (hw : DifferentiableOn ℂ w W)
    (hg0 : ∀ z ∈ W, g z ≠ 0) (hode : ∀ z ∈ W, (deriv g z) ^ 2 = (deriv w z) ^ 2 * (g z) ^ 2) :
    ∃ c : ℂ, c ≠ 0 ∧ ((∀ z ∈ W, g z = c * Complex.exp (w z)) ∨
      (∀ z ∈ W, g z = c * Complex.exp (-w z))) := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨1, one_ne_zero, Or.inl fun _ h ↦ h.elim⟩
  have hga : AnalyticOnNhd ℂ g W := hg.analyticOnNhd hWo
  have hg'a : AnalyticOnNhd ℂ (deriv g) W := (hg.deriv hWo).analyticOnNhd hWo
  have hw'a : AnalyticOnNhd ℂ (deriv w) W := (hw.deriv hWo).analyticOnNhd hWo
  let f₁ : ℂ → ℂ := fun z ↦ deriv g z - deriv w z * g z
  let f₂ : ℂ → ℂ := fun z ↦ deriv g z + deriv w z * g z
  have hf₁ : AnalyticOnNhd ℂ f₁ W := hg'a.sub (hw'a.mul hga)
  have hf₂ : AnalyticOnNhd ℂ f₂ W := hg'a.add (hw'a.mul hga)
  have hprod : ∀ z ∈ W, f₁ z * f₂ z = 0 := fun z hz ↦ by
    dsimp only [f₁, f₂]; linear_combination hode z hz
  have hcase : (∀ z ∈ W, f₁ z = 0) ∨ (∀ z ∈ W, f₂ z = 0) := by
    by_cases h1 : ∀ z ∈ W, f₁ z = 0
    · exact Or.inl h1
    · right
      push Not at h1
      obtain ⟨z₁, hz₁, hne1⟩ := h1
      have hopen1 : IsOpen {z ∈ W | f₁ z ≠ 0} :=
        hf₁.continuousOn.isOpen_inter_preimage hWo isOpen_ne
      have hev2 : f₂ =ᶠ[𝓝 z₁] 0 := by
        filter_upwards [hopen1.mem_nhds ⟨hz₁, hne1⟩] with z ⟨hzW, hzf₁⟩
        exact (mul_eq_zero.mp (hprod z hzW)).resolve_left hzf₁
      exact fun z hz ↦ hf₂.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hWc hz₁ hev2 hz
  rcases hcase with h1 | h2
  · have hdiff : DifferentiableOn ℂ (fun z ↦ g z * Complex.exp (-w z)) W :=
      hg.mul (Complex.differentiable_exp.comp_differentiableOn hw.neg)
    have hder0 : W.EqOn (deriv (fun t ↦ g t * Complex.exp (-w t))) 0 := fun z hz ↦ by
      have hdg := (hg.differentiableAt (hWo.mem_nhds hz)).hasDerivAt
      have hdw := (hw.differentiableAt (hWo.mem_nhds hz)).hasDerivAt
      have hmul := hdg.mul (hdw.neg.cexp)
      change deriv (g * fun x ↦ Complex.exp ((-w) x)) z = 0
      rw [hmul.deriv]
      have hf1z : deriv g z = deriv w z * g z := sub_eq_zero.mp (h1 z hz)
      rw [hf1z]; ring
    have hconst : ∀ z ∈ W, g z * Complex.exp (-w z) = g z₀ * Complex.exp (-w z₀) := fun z hz ↦
      hWo.is_const_of_deriv_eq_zero hWc hdiff hder0 hz hz₀
    refine ⟨g z₀ * Complex.exp (-w z₀), mul_ne_zero (hg0 z₀ hz₀) (Complex.exp_ne_zero _),
      Or.inl fun z hz ↦ ?_⟩
    have := congrArg (fun t ↦ t * Complex.exp (w z)) (hconst z hz)
    simpa [mul_assoc, ← Complex.exp_add] using this
  · have hdiff : DifferentiableOn ℂ (fun z ↦ g z * Complex.exp (w z)) W :=
      hg.mul (Complex.differentiable_exp.comp_differentiableOn hw)
    have hder0 : W.EqOn (deriv (fun t ↦ g t * Complex.exp (w t))) 0 := fun z hz ↦ by
      have hdg := (hg.differentiableAt (hWo.mem_nhds hz)).hasDerivAt
      have hdw := (hw.differentiableAt (hWo.mem_nhds hz)).hasDerivAt
      have hmul := hdg.mul hdw.cexp
      change deriv (g * fun x ↦ Complex.exp (w x)) z = 0
      rw [hmul.deriv]
      have hf2z : deriv g z = -(deriv w z * g z) := eq_neg_of_add_eq_zero_left (h2 z hz)
      rw [hf2z]; ring
    have hconst : ∀ z ∈ W, g z * Complex.exp (w z) = g z₀ * Complex.exp (w z₀) := fun z hz ↦
      hWo.is_const_of_deriv_eq_zero hWc hdiff hder0 hz hz₀
    refine ⟨g z₀ * Complex.exp (w z₀), mul_ne_zero (hg0 z₀ hz₀) (Complex.exp_ne_zero _),
      Or.inr fun z hz ↦ ?_⟩
    have := congrArg (fun t ↦ t * Complex.exp (-w z)) (hconst z hz)
    simpa [mul_assoc, ← Complex.exp_add] using this

/-- Existence of a holomorphic square root on a small ball around a nonvanishing point. -/
lemma exists_holomorphic_sqrt_ball {f : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball z₀ r)) (h0 : f z₀ ≠ 0) :
    ∃ δ > 0, δ ≤ r ∧ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball z₀ δ) ∧
      ∀ z ∈ ball z₀ δ, g z ^ 2 = f z ∧ g z ≠ 0 := by
  have hcont : ContinuousAt (fun z ↦ f z / f z₀) z₀ :=
    (hf.differentiableAt (ball_mem_nhds z₀ hr)).continuousAt.div_const (f z₀)
  have hmem : (fun z ↦ f z / f z₀) ⁻¹' ball 1 1 ∈ 𝓝 z₀ :=
    hcont.preimage_mem_nhds (by simpa [div_self h0] using ball_mem_nhds (1 : ℂ) one_pos)
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.mem_nhds_iff.mp hmem
  let δ := min δ₁ r
  have hδ : 0 < δ := lt_min hδ₁ hr
  let c : ℂ := Complex.exp (Complex.log (f z₀) / 2)
  have hc2 : c ^ 2 = f z₀ := by
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log h0]
  let g : ℂ → ℂ := fun z ↦ c * Complex.exp (Complex.log (f z / f z₀) / 2)
  refine ⟨δ, hδ, min_le_right _ _, g, ?_, ?_⟩
  · intro z hz
    have hz1 : z ∈ ball z₀ δ₁ := ball_subset_ball (min_le_left _ _) hz
    have hzr : z ∈ ball z₀ r := ball_subset_ball (min_le_right _ _) hz
    have hdist : ‖f z / f z₀ - 1‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hsub₁ hz1
    have hslit : f z / f z₀ ∈ Complex.slitPlane := by
      left
      have hre : (f z / f z₀ - 1).re > -1 := by
        have := (Complex.abs_re_le_norm (f z / f z₀ - 1)).trans_lt hdist
        linarith [neg_abs_le (f z / f z₀ - 1).re]
      simp only [Complex.sub_re, Complex.one_re] at hre; linarith
    have hdf : DifferentiableAt ℂ (fun t ↦ f t / f z₀) z :=
      (hf.differentiableAt (isOpen_ball.mem_nhds hzr)).div_const (f z₀)
    exact ((((Complex.hasDerivAt_log hslit).differentiableAt).comp z hdf).div_const 2
      |>.cexp.const_mul c).differentiableWithinAt
  · intro z hz
    have hz1 : z ∈ ball z₀ δ₁ := ball_subset_ball (min_le_left _ _) hz
    have hdist : ‖f z / f z₀ - 1‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hsub₁ hz1
    have hne : f z / f z₀ ≠ 0 := by
      intro h0'
      rw [h0', zero_sub, norm_neg, norm_one] at hdist
      exact lt_irrefl 1 hdist
    refine ⟨?_, mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)⟩
    dsimp only [g]
    rw [mul_pow, hc2, sq, ← Complex.exp_add, add_halves, Complex.exp_log hne,
      mul_div_cancel₀ _ h0]

/-- Local biholomorphic primitive chart for `-4π² q_aff` around any finite point `z₀` where
`q` is holomorphic and nonvanishing. -/
lemma exists_local_primitive_chart {q : QuadraticDifferential (OnePoint ℂ)} {z₀ : ℂ}
    (hhol : q.HolomorphicAt (z₀ : OnePoint ℂ)) (hne : q.coeff affineChart z₀ ≠ 0) :
    ∃ (V : Set ℂ) (δ : ℝ) (w v : ℂ → ℂ),
      IsOpen V ∧ z₀ ∈ V ∧ 0 < δ ∧
      MapsTo w V (ball 0 δ) ∧ MapsTo v (ball 0 δ) V ∧
      LeftInvOn v w V ∧ RightInvOn v w (ball 0 δ) ∧
      w z₀ = 0 ∧ v 0 = z₀ ∧
      DifferentiableOn ℂ w V ∧ DifferentiableOn ℂ v (ball 0 δ) ∧
      ∀ z ∈ V, (deriv w z) ^ 2 = -(4 * (Real.pi : ℂ) ^ 2) * q.coeff affineChart z ∧
        deriv w z ≠ 0 := by
  have ha : AnalyticAt ℂ (q.coeff affineChart) z₀ := by
    simpa [QuadraticDifferential.holomorphicAt_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe]
      using hhol
  obtain ⟨r, hr, hdiff_q⟩ : ∃ r > 0, DifferentiableOn ℂ (q.coeff affineChart) (ball z₀ r) := by
    obtain ⟨U, hU, hUo, hzU⟩ := _root_.eventually_nhds_iff.mp ha.eventually_analyticAt
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo z₀ hzU
    exact ⟨r, hr, fun z hz ↦ (hU z (hball hz)).differentiableAt.differentiableWithinAt⟩
  have hdiff_f : DifferentiableOn ℂ (fun z ↦ -(4 * (Real.pi : ℂ) ^ 2) * q.coeff affineChart z)
      (ball z₀ r) := differentiableOn_const _ |>.mul hdiff_q
  have hf0 : -(4 * (Real.pi : ℂ) ^ 2) * q.coeff affineChart z₀ ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr four_pi_sq_ne_zero) hne
  obtain ⟨δ₁, hδ₁, -, g, hg_diff, hg_sq⟩ := exists_holomorphic_sqrt_ball hr hdiff_f hf0
  obtain ⟨W, hW_deriv⟩ := hg_diff.isExactOn_ball
  let w : ℂ → ℂ := fun z ↦ W z - W z₀
  have hw_deriv : ∀ z ∈ ball z₀ δ₁, HasDerivAt w (g z) z := fun z hz ↦
    (hW_deriv z hz).sub_const (W z₀)
  have hw_diff : DifferentiableOn ℂ w (ball z₀ δ₁) := fun z hz ↦
    (hw_deriv z hz).differentiableAt.differentiableWithinAt
  have hw_ana : AnalyticAt ℂ w z₀ :=
    (hw_diff.analyticOnNhd isOpen_ball) z₀ (mem_ball_self hδ₁)
  have hw_strict : HasStrictDerivAt w (g z₀) z₀ := by
    have := hw_ana.hasStrictDerivAt
    rwa [(hw_deriv z₀ (mem_ball_self hδ₁)).deriv] at this
  have hg0 : g z₀ ≠ 0 := (hg_sq z₀ (mem_ball_self hδ₁)).2
  let L : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (g z₀) hg0)
  have hstrictF : HasStrictFDerivAt w (L : ℂ →L[ℂ] ℂ) z₀ := by
    convert hw_strict.hasStrictFDerivAt using 1
    exact ContinuousLinearMap.ext fun x ↦ by simp [L]
  let e := hstrictF.toOpenPartialHomeomorph w
  have hz0_src : z₀ ∈ e.source := hstrictF.mem_toOpenPartialHomeomorph_source
  have h0_tgt : (0 : ℂ) ∈ e.target := by
    have h := hstrictF.image_mem_toOpenPartialHomeomorph_target
    simpa [w, e] using h
  have htgt_nhds : e.target ∩ e.symm ⁻¹' (e.source ∩ ball z₀ δ₁) ∈ 𝓝 (0 : ℂ) := by
    have h1 : e.target ∈ 𝓝 (0 : ℂ) := e.open_target.mem_nhds h0_tgt
    have h2 : e.symm 0 = z₀ := by
      have : e z₀ = 0 := by simp [e, w]
      rw [← this, e.left_inv hz0_src]
    have h3 : e.symm ⁻¹' (e.source ∩ ball z₀ δ₁) ∈ 𝓝 (0 : ℂ) :=
      (e.continuousAt_symm h0_tgt).preimage_mem_nhds
        ((e.open_source.inter isOpen_ball).mem_nhds
          ⟨by rw [h2]; exact hz0_src, by rw [h2]; exact mem_ball_self hδ₁⟩)
    exact Filter.inter_mem h1 h3
  obtain ⟨δ, hδ, hballδ⟩ := Metric.mem_nhds_iff.mp htgt_nhds
  let V : Set ℂ := e.symm '' ball 0 δ
  have hV_eq : V = e.source ∩ w ⁻¹' ball 0 δ := by
    ext z
    simp only [V, mem_image, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(hballδ hu).2.1, ?_⟩
      change e (e.symm u) ∈ ball 0 δ
      rw [e.right_inv (hballδ hu).1]; exact hu
    · rintro ⟨hzs, hzw⟩
      exact ⟨w z, hzw, by change e.symm (e z) = z; exact e.left_inv hzs⟩
  have hV_open : IsOpen V := by
    rw [hV_eq]
    exact e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
  have hV_sub_ball : V ⊆ ball z₀ δ₁ := by
    rintro z ⟨u, hu, rfl⟩; exact (hballδ hu).2.2
  have hV_sub_src : V ⊆ e.source := by
    rintro z ⟨u, hu, rfl⟩; exact (hballδ hu).2.1
  have hz0_V : z₀ ∈ V := by
    rw [hV_eq]; exact ⟨hz0_src, by simp [w, hδ]⟩
  have hv_diff : DifferentiableOn ℂ e.symm (ball 0 δ) := by
    intro u hu
    have hvu_ball : e.symm u ∈ ball z₀ δ₁ := (hballδ hu).2.2
    have hvu_src : e.symm u ∈ e.source := (hballδ hu).2.1
    have hgu : g (e.symm u) ≠ 0 := (hg_sq (e.symm u) hvu_ball).2
    have hwa_u : AnalyticAt ℂ w (e.symm u) := (hw_diff.analyticOnNhd isOpen_ball) _ hvu_ball
    have hws_u : HasStrictDerivAt w (g (e.symm u)) (e.symm u) := by
      have := hwa_u.hasStrictDerivAt
      rwa [(hw_deriv _ hvu_ball).deriv] at this
    have hinv_u : HasDerivAt e.symm (g (e.symm u))⁻¹ u := by
      have hev_r : w ∘ e.symm =ᶠ[𝓝 u] id :=
        Filter.mem_of_superset (e.open_target.mem_nhds (hballδ hu).1) fun t ht ↦
          e.right_inv ht
      have hcont_symm : ContinuousAt e.symm u := e.continuousAt_symm (hballδ hu).1
      exact hws_u.hasDerivAt.of_local_left_inverse hcont_symm hgu hev_r
    exact hinv_u.differentiableAt.differentiableWithinAt
  refine ⟨V, δ, w, e.symm, hV_open, hz0_V, hδ, ?_, ?_, ?_, ?_, by simp [w], ?_,
    hw_diff.mono hV_sub_ball, hv_diff, ?_⟩
  · intro z hz; rw [hV_eq] at hz; exact hz.2
  · intro u hu; exact ⟨u, hu, rfl⟩
  · intro z hz; exact e.left_inv (hV_sub_src hz)
  · intro u hu; exact e.right_inv (hballδ hu).1
  · have : e z₀ = 0 := by simp [e, w]
    rw [← this, e.left_inv hz0_src]
  · intro z hz
    rw [(hw_deriv z (hV_sub_ball hz)).deriv]
    exact hg_sq z (hV_sub_ball hz)

/-! ### 3. Ring-domain uniqueness and non-extendability past the unit circle -/

private lemma coeff_refl_pullback_eq_zero {q : QuadraticDifferential (OnePoint ℂ)}
    {f : ℂ → OnePoint ℂ} {w : ℂ} (hq0 : q (f w) = 0) :
    (q.pullback f).coeff (OpenPartialHomeomorph.refl ℂ) w = 0 := by
  rw [QuadraticDifferential.coeff_def, QuadraticDifferential.pullback_apply]
  have h : q (f ((OpenPartialHomeomorph.refl ℂ).symm w)) = 0 := hq0
  rw [h]; rfl

private lemma coeff_refl_pullback_congr {q : QuadraticDifferential (OnePoint ℂ)}
    {f g : ℂ → OnePoint ℂ} {w : ℂ} (hfg : f =ᶠ[𝓝 w] g) :
    (q.pullback f).coeff (OpenPartialHomeomorph.refl ℂ) w =
      (q.pullback g).coeff (OpenPartialHomeomorph.refl ℂ) w := by
  have hmf : mfderiv 𝓘(ℂ) 𝓘(ℂ) f ((OpenPartialHomeomorph.refl ℂ).symm w) =
      mfderiv 𝓘(ℂ) 𝓘(ℂ) g ((OpenPartialHomeomorph.refl ℂ).symm w) := hfg.mfderiv_eq
  have hv : f ((OpenPartialHomeomorph.refl ℂ).symm w) =
      g ((OpenPartialHomeomorph.refl ℂ).symm w) := hfg.self_of_nhds
  have h1 : q.pullback f ((OpenPartialHomeomorph.refl ℂ).symm w) =
      q.pullback g ((OpenPartialHomeomorph.refl ℂ).symm w) := by
    refine ContinuousLinearMap.ext fun v₁ ↦ ContinuousLinearMap.ext fun v₂ ↦ ?_
    simp only [QuadraticDifferential.pullback_apply]
    generalize mfderiv 𝓘(ℂ) 𝓘(ℂ) f ((OpenPartialHomeomorph.refl ℂ).symm w) = L₁ at hmf ⊢
    generalize mfderiv 𝓘(ℂ) 𝓘(ℂ) g ((OpenPartialHomeomorph.refl ℂ).symm w) = L₂ at hmf ⊢
    generalize f ((OpenPartialHomeomorph.refl ℂ).symm w) = y₁ at hv L₁ ⊢
    generalize g ((OpenPartialHomeomorph.refl ℂ).symm w) = y₂ at hv L₂ ⊢
    subst hv; subst hmf; rfl
  rw [QuadraticDifferential.coeff_def, QuadraticDifferential.coeff_def, h1]

/-- Pullback ODE between two ring-domain charts `D₁.φ p₁` and `D₂.ψ p₂` on an overlap. -/
lemma RingAtlas.deriv_ψ_comp_φ_sq {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} (D₁ D₂ : RingAtlas q P) (p₁ p₂ : P) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (hw0 : w ≠ 0) (hmem : D₁.φ p₁ w ∈ D₂.U p₂) :
    DifferentiableAt ℂ (D₂.ψ p₂ ∘ D₁.φ p₁) w ∧
      (deriv (D₂.ψ p₂ ∘ D₁.φ p₁) w) ^ 2 = (D₂.ψ p₂ (D₁.φ p₁ w) / w) ^ 2 := by
  have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D₂.ψ p₂ ∘ D₁.φ p₁) w :=
    (D₂.mdiffAt_ψ p₂ hmem).comp w (D₁.mdiffAt_φ p₁ hw)
  have hdiff : DifferentiableAt ℂ (D₂.ψ p₂ ∘ D₁.φ p₁) w :=
    mdifferentiableAt_iff_differentiableAt.mp hmd
  refine ⟨hdiff, ?_⟩
  set u := D₂.ψ p₂ (D₁.φ p₁ w)
  have hu : u ∈ ball (0 : ℂ) 1 := D₂.mapsTo_ψ p₂ hmem
  have hu0 : u ≠ 0 := by
    intro h0
    have heq : D₁.φ p₁ w = p₂.1 := (D₂.ψ_eq_zero_iff p₂ hmem).mp h0
    rcases eq_or_ne p₁ p₂ with rfl | hne
    · exact hw0 ((D₁.φ_eq_pole_iff p₁ hw).mp heq)
    · exact Set.disjoint_left.mp (D₁.pairwise_disjoint hne) (D₁.mapsTo_φ p₁ hw)
        (heq.symm ▸ (D₁.isOpen_mem p₂).2)
  have hcomp_ev : D₁.φ p₁ =ᶠ[𝓝 w] D₂.φ p₂ ∘ (D₂.ψ p₂ ∘ D₁.φ p₁) := by
    have hnhds : D₁.φ p₁ ⁻¹' D₂.U p₂ ∈ 𝓝 w :=
      (D₁.mdiffAt_φ p₁ hw).continuousAt.preimage_mem_nhds
        ((D₂.isOpen_mem p₂).1.mem_nhds hmem)
    filter_upwards [hnhds] with t ht
    exact (D₂.rightInvOn p₂ ht).symm
  have hpb1 : (q.pullback (D₁.φ p₁)).coeff (OpenPartialHomeomorph.refl ℂ) w =
      ((q.pullback (D₂.φ p₂)).pullback (D₂.ψ p₂ ∘ D₁.φ p₁)).coeff
        (OpenPartialHomeomorph.refl ℂ) w := by
    rw [coeff_refl_pullback_congr hcomp_ev]
    change q.pullback (D₂.φ p₂ ∘ (D₂.ψ p₂ ∘ D₁.φ p₁)) w _ _ =
      ((q.pullback (D₂.φ p₂)).pullback (D₂.ψ p₂ ∘ D₁.φ p₁)) w _ _
    rw [q.pullback_comp_apply hmd (D₂.mdiffAt_φ p₂ hu)]
  have hpb2 := (q.pullback (D₂.φ p₂)).coeff_pullback (φ := D₂.ψ p₂ ∘ D₁.φ p₁) (x := w)
    (e := chartAt ℂ w) (d := chartAt ℂ u) (chart_mem_maximalAtlas w) (chart_mem_maximalAtlas u)
    (mem_chart_source ℂ w) (mem_chart_source ℂ u) hmd
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm,
    id_eq, comp_id, id_comp] at hpb2
  have hc_ne : -(((1 : ℂ) / (2 * Real.pi)) ^ 2) ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero_C)))
  have h3 : -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / w ^ 2 =
      -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / u ^ 2 * deriv (D₂.ψ p₂ ∘ D₁.φ p₁) w ^ 2 := by
    rw [← D₁.pullback_coeff p₁ w ⟨hw, hw0⟩, hpb1, hpb2,
      show (D₂.ψ p₂ ∘ D₁.φ p₁) w = u from rfl, D₂.pullback_coeff p₂ u ⟨hu, hu0⟩]
  have h4 : deriv (D₂.ψ p₂ ∘ D₁.φ p₁) w ^ 2 * w ^ 2 = u ^ 2 := by
    have hmul := congrArg (fun t ↦ t * (w ^ 2 * u ^ 2)) h3
    have hL : -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / w ^ 2 * (w ^ 2 * u ^ 2) =
        -(((1 : ℂ) / (2 * Real.pi)) ^ 2) * u ^ 2 := by field_simp [hw0]
    have hR : -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / u ^ 2 * deriv (D₂.ψ p₂ ∘ D₁.φ p₁) w ^ 2 *
        (w ^ 2 * u ^ 2) =
        -(((1 : ℂ) / (2 * Real.pi)) ^ 2) *
          (deriv (D₂.ψ p₂ ∘ D₁.φ p₁) w ^ 2 * w ^ 2) := by field_simp [hu0]
    rw [hL, hR] at hmul
    exact (mul_left_cancel₀ hc_ne hmul).symm
  rw [div_pow, eq_div_iff (pow_ne_zero 2 hw0)]
  exact h4

/-- **Uniqueness of unit-circumference Strebel ring domains** (`3 ≤ P.card`): any two ring-domain
decompositions of `q` have identical ring domains `U p`, and their uniformizing coordinates `ψ p`
differ by a constant of unit modulus. -/
theorem ringDomain_unique {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    (hP : 3 ≤ P.card) (D₁ D₂ : RingAtlas q P) (p : P) :
    D₂.U p = D₁.U p ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x ∈ D₁.U p, D₂.ψ p x = c * D₁.ψ p x := by
  classical
  -- Helper: the local scaling constant `c` near `p` satisfies `‖c‖ ≤ 1`.
  have hscale : ∀ (A B : RingAtlas q P),
      ∃ c : ℂ, c ≠ 0 ∧ ‖c‖ ≤ 1 ∧ ∀ᶠ w in 𝓝 (0 : ℂ), B.ψ p (A.φ p w) = c * w := by
    intro A B
    have hnhds : A.φ p ⁻¹' B.U p ∩ ball 0 1 ∈ 𝓝 (0 : ℂ) :=
      Filter.inter_mem
        ((A.mdiffAt_φ p (mem_ball_self one_pos)).continuousAt.preimage_mem_nhds
          ((B.isOpen_mem p).1.mem_nhds (by rw [A.φ_zero p]; exact (B.isOpen_mem p).2)))
        (ball_mem_nhds 0 one_pos)
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hnhds
    let W := ball (0 : ℂ) ε \ {0}
    have hWo : IsOpen W := isOpen_ball.sdiff isClosed_singleton
    have hWc : IsPreconnected W := by
      have : W = {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < ε} := by
        ext w; simp [W, Metric.mem_ball, dist_eq_norm, norm_pos_iff, and_comm]
      rw [this]; exact isPreconnected_annulus le_rfl hε
    have hg_diff : DifferentiableOn ℂ (B.ψ p ∘ A.φ p) W := fun w hw ↦
      (A.deriv_ψ_comp_φ_sq B p p (hεsub hw.1).2 hw.2 (hεsub hw.1).1).1.differentiableWithinAt
    have hg0 : ∀ w ∈ W, (B.ψ p ∘ A.φ p) w ≠ 0 := fun w hw h0 ↦ by
      have heq := (B.ψ_eq_zero_iff p (hεsub hw.1).1).mp h0
      exact hw.2 ((A.φ_eq_pole_iff p (hεsub hw.1).2).mp heq)
    have hode : ∀ w ∈ W, (deriv (B.ψ p ∘ A.φ p) w) ^ 2 = ((B.ψ p ∘ A.φ p) w / w) ^ 2 :=
      fun w hw ↦ (A.deriv_ψ_comp_φ_sq B p p (hεsub hw.1).2 hw.2 (hεsub hw.1).1).2
    obtain ⟨c, hc0, hmul | hdiv⟩ :=
      eq_mul_or_div_of_deriv_sq_eq hWo hWc (by simp [W]) hg_diff hg0 hode
    · have hev : ∀ᶠ w in 𝓝 (0 : ℂ), B.ψ p (A.φ p w) = c * w := by
        filter_upwards [ball_mem_nhds 0 hε] with w hw
        rcases eq_or_ne w 0 with rfl | hw0
        · simp [A.φ_zero p, B.ψ_pole p]
        · exact hmul w ⟨hw, hw0⟩
      refine ⟨c, hc0, ?_, hev⟩
      by_contra hgt
      push Not at hgt
      have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
      have hinv_lt : 1 / ‖c‖ < 1 := (div_lt_one hc_pos).mpr hgt
      -- On `ball 0 (1 / ‖c‖)`, `B.φ p (c * w) = A.φ p w`.
      have hball_eq : EqOn (fun w ↦ B.φ p (c * w)) (A.φ p) (ball 0 (1 / ‖c‖)) := by
        refine mdifferentiableOn_eqOn_of_eventuallyEq isOpen_ball (convex_ball _ _).isPreconnected
          ?_ (A.mdiff_φ p |>.mono (ball_subset_ball hinv_lt.le)) (mem_ball_self (by positivity)) ?_
        · intro w hw
          have hcw : c * w ∈ ball (0 : ℂ) 1 := by
            rw [Metric.mem_ball, dist_zero_right, norm_mul]
            have hw' : ‖w‖ < 1 / ‖c‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw
            calc ‖c‖ * ‖w‖ < ‖c‖ * (1 / ‖c‖) := mul_lt_mul_of_pos_left hw' hc_pos
              _ = 1 := mul_one_div_cancel hc_pos.ne'
          exact (B.mdiffAt_φ p hcw).comp w
            ((differentiableAt_const c |>.mul differentiableAt_id).mdifferentiableAt)
            |>.mdifferentiableWithinAt
        · filter_upwards [hev, hnhds] with w hcw hwU
          rw [← hcw, B.rightInvOn p hwU.1]
      -- Hence `B.U p = A.φ p '' ball 0 (1 / ‖c‖)`.
      have hBU_eq : B.U p = A.φ p '' ball 0 (1 / ‖c‖) := by
        ext x; constructor
        · intro hx
          set u := B.ψ p x
          have hu : u ∈ ball (0 : ℂ) 1 := B.mapsTo_ψ p hx
          have huc : u / c ∈ ball (0 : ℂ) (1 / ‖c‖) := by
            rw [Metric.mem_ball, dist_zero_right, norm_div, one_div]
            have hu' : ‖u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu
            exact (div_lt_iff₀ hc_pos).mpr (by rw [inv_mul_cancel₀ hc_pos.ne']; exact hu')
          refine ⟨u / c, huc, ?_⟩
          have hbe : B.φ p (c * (u / c)) = A.φ p (u / c) := hball_eq huc
          rw [← hbe, mul_div_cancel₀ _ hc0]
          exact B.rightInvOn p hx
        · rintro ⟨w, hw, rfl⟩
          have hbe : B.φ p (c * w) = A.φ p w := hball_eq hw
          rw [← hbe]
          apply B.mapsTo_φ p
          rw [Metric.mem_ball, dist_zero_right, norm_mul]
          have hw' : ‖w‖ < 1 / ‖c‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw
          calc ‖c‖ * ‖w‖ < ‖c‖ * (1 / ‖c‖) := mul_lt_mul_of_pos_left hw' hc_pos
            _ = 1 := mul_one_div_cancel hc_pos.ne'
      -- The nonempty open annulus `A.φ p '' {1/‖c‖ < ‖w‖ < 1}` meets some `B.U p₂` with `p₂ ≠ p`.
      let Ann : Set ℂ := {w : ℂ | 1 / ‖c‖ < ‖w‖ ∧ ‖w‖ < 1}
      have hAnn_open : IsOpen Ann :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      have hAnn_ne : Ann.Nonempty := by
        refine ⟨(((1 / ‖c‖ + 1) / 2 : ℝ) : ℂ), ?_, ?_⟩
        · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
        · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
      let VAnn : Set (OnePoint ℂ) := A.U p ∩ A.ψ p ⁻¹' Ann
      have hVAnn_open : IsOpen VAnn :=
        (A.continuousOn_ψ p).isOpen_inter_preimage (A.isOpen_mem p).1 hAnn_open
      have hVAnn_ne : VAnn.Nonempty := by
        obtain ⟨w₀, hw₀⟩ := hAnn_ne
        have hw₀b : w₀ ∈ ball (0 : ℂ) 1 := by simp [Metric.mem_ball, hw₀.2]
        exact ⟨A.φ p w₀, A.mapsTo_φ p hw₀b, by simp [A.leftInvOn p hw₀b, hw₀]⟩
      obtain ⟨x₁, hx₁V, hx₁U⟩ := B.dense_iUnion.inter_open_nonempty VAnn hVAnn_open hVAnn_ne
      obtain ⟨p₂, hx₁p₂⟩ := mem_iUnion.mp hx₁U
      set w₁ := A.ψ p x₁
      have hw₁Ann : w₁ ∈ Ann := hx₁V.2
      have hw₁b : w₁ ∈ ball (0 : ℂ) 1 := by simp [Metric.mem_ball, hw₁Ann.2]
      have hφw₁ : A.φ p w₁ = x₁ := A.rightInvOn p hx₁V.1
      have hp₂_ne : p₂ ≠ p := by
        rintro rfl
        rw [hBU_eq] at hx₁p₂
        obtain ⟨w', hw', hw'eq⟩ := hx₁p₂
        have hw'b : w' ∈ ball (0 : ℂ) 1 := ball_subset_ball hinv_lt.le hw'
        have hweq := A.φ_injOn p₂ hw'b hw₁b (hw'eq.trans hφw₁.symm)
        rw [hweq] at hw'
        have : ‖w₁‖ < 1 / ‖c‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw'
        linarith [hw₁Ann.1]
      -- On a small ball around `w₁`, `B.ψ p₂ ∘ A.φ p` is either `a * w` or `a / w`.
      have hnhds1 : Ann ∩ A.φ p ⁻¹' B.U p₂ ∈ 𝓝 w₁ :=
        Filter.inter_mem (hAnn_open.mem_nhds hw₁Ann)
          ((A.mdiffAt_φ p hw₁b).continuousAt.preimage_mem_nhds
            ((B.isOpen_mem p₂).1.mem_nhds (hφw₁.symm ▸ hx₁p₂)))
      obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hnhds1
      have h0notB : (0 : ℂ) ∉ ball w₁ δ := fun h0 ↦ by
        have h := (hδsub h0).1.1
        rw [norm_zero] at h
        linarith [show (0 : ℝ) < 1 / ‖c‖ by positivity]
      have hdiff1 : DifferentiableOn ℂ (B.ψ p₂ ∘ A.φ p) (ball w₁ δ) := fun w hw ↦
        (A.deriv_ψ_comp_φ_sq B p p₂ (by simp [Metric.mem_ball, (hδsub hw).1.2])
          (fun h0 ↦ h0notB (h0 ▸ hw)) (hδsub hw).2).1.differentiableWithinAt
      have hg01 : ∀ w ∈ ball w₁ δ, (B.ψ p₂ ∘ A.φ p) w ≠ 0 := fun w hw h0 ↦ by
        have heq := (B.ψ_eq_zero_iff p₂ (hδsub hw).2).mp h0
        exact Set.disjoint_left.mp (A.pairwise_disjoint hp₂_ne.symm)
          (A.mapsTo_φ p (by simp [Metric.mem_ball, (hδsub hw).1.2]))
          (heq.symm ▸ (A.isOpen_mem p₂).2)
      have hode1 : ∀ w ∈ ball w₁ δ,
          (deriv (B.ψ p₂ ∘ A.φ p) w) ^ 2 = ((B.ψ p₂ ∘ A.φ p) w / w) ^ 2 := fun w hw ↦
        (A.deriv_ψ_comp_φ_sq B p p₂ (by simp [Metric.mem_ball, (hδsub hw).1.2])
          (fun h0 ↦ h0notB (h0 ▸ hw)) (hδsub hw).2).2
      obtain ⟨a, ha0, hmul1 | hdiv1⟩ :=
        eq_mul_or_div_of_deriv_sq_eq isOpen_ball (convex_ball _ _).isPreconnected h0notB
          hdiff1 hg01 hode1
      · -- Case `B.ψ p₂ (A.φ p w) = a * w` near `w₁`: extends to `ball 0 ‖w₁‖`, giving `p₂ = p`.
        have haw₁ : ‖a * w₁‖ < 1 := by
          rw [← hmul1 w₁ (mem_ball_self hδ)]
          simpa [Metric.mem_ball, dist_zero_right] using B.mapsTo_ψ p₂ (hφw₁ ▸ hx₁p₂)
        have hw₁pos : 0 < ‖w₁‖ := lt_trans (by positivity) hw₁Ann.1
        have ha_bound : ∀ w ∈ ball (0 : ℂ) ‖w₁‖, a * w ∈ ball (0 : ℂ) 1 := fun w hw ↦ by
          rw [Metric.mem_ball, dist_zero_right, norm_mul]
          rw [norm_mul] at haw₁
          have hw' : ‖w‖ < ‖w₁‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw
          exact lt_trans (mul_lt_mul_of_pos_left hw' (norm_pos_iff.mpr ha0)) haw₁
        let t₀ : ℝ := max (1 / 2) (1 - δ / (2 * ‖w₁‖))
        have ht₀_lt : t₀ < 1 := max_lt (by norm_num) (by
          have : 0 < δ / (2 * ‖w₁‖) := by positivity
          linarith)
        have ht₀_pos : 0 < t₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
        let w₂ : ℂ := (t₀ : ℂ) * w₁
        have hw₂_b1 : w₂ ∈ ball (0 : ℂ) ‖w₁‖ := by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ht₀_pos.le]
          nlinarith
        have hw₂_b2 : w₂ ∈ ball w₁ δ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have : w₂ - w₁ = ((t₀ - 1 : ℝ) : ℂ) * w₁ := by push_cast [w₂]; ring
          rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonpos (by linarith)]
          have h1 : 1 - t₀ ≤ δ / (2 * ‖w₁‖) := by
            linarith [le_max_right (1 / 2) (1 - δ / (2 * ‖w₁‖))]
          calc -(t₀ - 1) * ‖w₁‖ = (1 - t₀) * ‖w₁‖ := by ring
            _ ≤ (δ / (2 * ‖w₁‖)) * ‖w₁‖ := by gcongr
            _ = δ / 2 := by field_simp [hw₁pos.ne']
            _ < δ := by linarith
        have heq_b : EqOn (fun w ↦ B.φ p₂ (a * w)) (A.φ p) (ball 0 ‖w₁‖) := by
          refine mdifferentiableOn_eqOn_of_eventuallyEq isOpen_ball (convex_ball _ _).isPreconnected
            (fun w hw ↦ ((B.mdiffAt_φ p₂ (ha_bound w hw)).comp w
              ((differentiableAt_const a |>.mul differentiableAt_id).mdifferentiableAt))
              |>.mdifferentiableWithinAt)
            (A.mdiff_φ p |>.mono (ball_subset_ball hw₁Ann.2.le)) hw₂_b1 ?_
          filter_upwards [isOpen_ball.mem_nhds hw₂_b2] with w hw
          have hm : B.ψ p₂ (A.φ p w) = a * w := hmul1 w hw
          rw [← hm, B.rightInvOn p₂ (hδsub hw).2]
        have h0 := heq_b (mem_ball_self hw₁pos)
        simp only [mul_zero, B.φ_zero p₂, A.φ_zero p] at h0
        exact hp₂_ne (Subtype.ext h0)
      · -- Case `B.ψ p₂ (A.φ p w) = a / w`: `A.U p ∪ B.U p₂` is clopen, impossible for `|P| ≥ 3`.
        have ha_lt : ‖a‖ < ‖w₁‖ := by
          have hlt : ‖a / w₁‖ < 1 := by
            rw [← hdiv1 w₁ (mem_ball_self hδ)]
            simpa [Metric.mem_ball, dist_zero_right] using B.mapsTo_ψ p₂ (hφw₁ ▸ hx₁p₂)
          rw [norm_div] at hlt
          exact (div_lt_one (lt_trans (by positivity) hw₁Ann.1)).mp hlt
        have ha_lt1 : ‖a‖ < 1 := lt_trans ha_lt hw₁Ann.2
        let Ω : Set ℂ := {w : ℂ | ‖a‖ < ‖w‖ ∧ ‖w‖ < 1}
        have hΩo : IsOpen Ω :=
          (isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)
        have hΩc : IsPreconnected Ω := isPreconnected_annulus (norm_nonneg a) ha_lt1
        have hw₁Ω : w₁ ∈ Ω := ⟨ha_lt, hw₁Ann.2⟩
        have hΩ_div : ∀ w ∈ Ω, a / w ∈ ball (0 : ℂ) 1 := fun w hw ↦ by
          rw [Metric.mem_ball, dist_zero_right, norm_div]
          exact (div_lt_one (lt_of_le_of_lt (norm_nonneg a) hw.1)).mpr hw.1
        have heq_Ω : EqOn (fun w ↦ B.φ p₂ (a / w)) (A.φ p) Ω := by
          refine mdifferentiableOn_eqOn_of_eventuallyEq hΩo hΩc
            (fun w hw ↦ ((B.mdiffAt_φ p₂ (hΩ_div w hw)).comp w
              ((differentiableAt_const a |>.div differentiableAt_id
                (norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg a) hw.1))).mdifferentiableAt))
              |>.mdifferentiableWithinAt)
            (A.mdiff_φ p |>.mono fun w hw ↦ by simp [Metric.mem_ball, hw.2]) hw₁Ω ?_
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with w hw
          have hd : B.ψ p₂ (A.φ p w) = a / w := hdiv1 w hw
          rw [← hd, B.rightInvOn p₂ (hδsub hw).2]
        let r := (‖a‖ + 1) / 2
        have hr_gt : ‖a‖ < r := by dsimp only [r]; linarith
        have hr_lt : r < 1 := by dsimp only [r]; linarith
        have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg a) hr_gt
        have har_lt : ‖a‖ / r < 1 := (div_lt_one hr_pos).mpr hr_gt
        let K := A.φ p '' closedBall 0 r ∪ B.φ p₂ '' closedBall 0 (‖a‖ / r)
        have hK_eq : A.U p ∪ B.U p₂ = K := by
          ext x; constructor
          · rintro (hx | hx)
            · set w := A.ψ p x
              have hwb : w ∈ ball (0 : ℂ) 1 := A.mapsTo_ψ p hx
              by_cases hwr : ‖w‖ ≤ r
              · exact Or.inl ⟨w, by simpa [Metric.mem_closedBall, dist_zero_right] using hwr,
                  A.rightInvOn p hx⟩
              · push Not at hwr
                have hwΩ : w ∈ Ω := ⟨lt_trans hr_gt hwr, by simpa [Metric.mem_ball] using hwb⟩
                refine Or.inr ⟨a / w, ?_, (heq_Ω hwΩ).trans (A.rightInvOn p hx)⟩
                rw [Metric.mem_closedBall, dist_zero_right, norm_div]
                exact div_le_div_of_nonneg_left (norm_nonneg a) hr_pos hwr.le
            · set u := B.ψ p₂ x
              have hub : u ∈ ball (0 : ℂ) 1 := B.mapsTo_ψ p₂ hx
              by_cases hur : ‖u‖ ≤ ‖a‖ / r
              · exact Or.inr ⟨u, by simpa [Metric.mem_closedBall, dist_zero_right] using hur,
                  B.rightInvOn p₂ hx⟩
              · push Not at hur
                have hu_pos : 0 < ‖u‖ := lt_of_le_of_lt (by positivity) hur
                have hau_lt_r : ‖a / u‖ < r := by
                  rw [norm_div, div_lt_iff₀ hu_pos]
                  have := (div_lt_iff₀ hr_pos).mp hur
                  linarith
                have hau_gt_a : ‖a‖ < ‖a / u‖ := by
                  rw [norm_div, lt_div_iff₀ hu_pos]
                  have hu1 : ‖u‖ < 1 := by simpa [Metric.mem_ball] using hub
                  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
                  nlinarith
                have hauΩ : a / u ∈ Ω := ⟨hau_gt_a, lt_trans hau_lt_r hr_lt⟩
                refine Or.inl ⟨a / u, by simpa [Metric.mem_closedBall] using hau_lt_r.le, ?_⟩
                have hbe : B.φ p₂ (a / (a / u)) = A.φ p (a / u) := heq_Ω hauΩ
                rw [← hbe, div_div_eq_mul_div, mul_div_cancel_left₀ u ha0]
                exact B.rightInvOn p₂ hx
          · rintro (⟨w, hw, rfl⟩ | ⟨u, hu, rfl⟩)
            · exact Or.inl (A.mapsTo_φ p (closedBall_subset_ball hr_lt hw))
            · exact Or.inr (B.mapsTo_φ p₂ (closedBall_subset_ball har_lt hu))
        have hK_compact : IsCompact K :=
          ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
            ((A.continuousOn_φ p).mono (closedBall_subset_ball hr_lt))).union
          ((isCompact_closedBall (0 : ℂ) (‖a‖ / r)).image_of_continuousOn
            ((B.continuousOn_φ p₂).mono (closedBall_subset_ball har_lt)))
        have hW_clopen : IsClopen (A.U p ∪ B.U p₂) :=
          ⟨hK_eq ▸ hK_compact.isClosed, (A.isOpen_mem p).1.union (B.isOpen_mem p₂).1⟩
        have hW_univ : A.U p ∪ B.U p₂ = univ :=
          hW_clopen.eq_univ ⟨p.1, Or.inl (A.isOpen_mem p).2⟩
        have hcard3 : 0 < ((P.erase p.1).erase p₂.1).card := by
          have hp2_mem : p₂.1 ∈ P.erase p.1 :=
            Finset.mem_erase.mpr ⟨fun h ↦ hp₂_ne (Subtype.ext h), p₂.2⟩
          rw [Finset.card_erase_of_mem hp2_mem, Finset.card_erase_of_mem p.2]; omega
        obtain ⟨q₃, hq₃⟩ := Finset.card_pos.mp hcard3
        have hq₃_ne2 : q₃ ≠ p₂.1 := (Finset.mem_erase.mp hq₃).1
        have hq₃_ne1 : q₃ ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq₃).2).1
        have hq₃_mem : q₃ ∈ P := (Finset.mem_erase.mp (Finset.mem_erase.mp hq₃).2).2
        let p₃ : P := ⟨q₃, hq₃_mem⟩
        have hmemW : p₃.1 ∈ A.U p ∪ B.U p₂ := hW_univ ▸ mem_univ _
        rcases hmemW with hA | hB
        · exact Set.disjoint_left.mp
            (A.pairwise_disjoint (fun h ↦ hq₃_ne1 (congrArg Subtype.val h)))
            (A.isOpen_mem p₃).2 hA
        · exact Set.disjoint_left.mp
            (B.pairwise_disjoint (fun h ↦ hq₃_ne2 (congrArg Subtype.val h)))
            (B.isOpen_mem p₃).2 hB
    · -- `B.ψ p (A.φ p w) = c / w` near `0` contradicts continuity at `0` (`B.ψ p (A.φ p 0) = 0`).
      exfalso
      have hcont : ContinuousAt (B.ψ p ∘ A.φ p) 0 :=
        ((B.mdiffAt_ψ p (by rw [A.φ_zero p]; exact (B.isOpen_mem p).2)).comp 0
          (A.mdiffAt_φ p (mem_ball_self one_pos))).continuousAt
      have h0val : (B.ψ p ∘ A.φ p) 0 = 0 := by simp [A.φ_zero p, B.ψ_pole p]
      obtain ⟨δ, hδ, hδsub⟩ :=
        Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hcont.tendsto 1 one_pos)
      let t : ℝ := min (ε / 2) (min (δ / 2) (‖c‖ / 2))
      have ht_pos : 0 < t := lt_min (by positivity) (lt_min (by positivity) (by
        have := norm_pos_iff.mpr hc0; positivity))
      have ht_W : (t : ℂ) ∈ W := ⟨by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith),
        Complex.ofReal_ne_zero.mpr ht_pos.ne'⟩
      have ht_lt : dist ((B.ψ p ∘ A.φ p) (t : ℂ)) 0 < 1 := by
        rw [← h0val]
        exact hδsub (by
          rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
          exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith))
      rw [hdiv (t : ℂ) ht_W, dist_zero_right, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le] at ht_lt
      have ht_le : t ≤ ‖c‖ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have : 2 ≤ ‖c‖ / t := (le_div_iff₀ ht_pos).mpr (by linarith)
      linarith
  obtain ⟨c₁, hc₁0, hc₁le, hev₁⟩ := hscale D₁ D₂
  obtain ⟨c₂, hc₂0, hc₂le, hev₂⟩ := hscale D₂ D₁
  -- Since `D₁.ψ p ∘ D₂.φ p` and `D₂.ψ p ∘ D₁.φ p` are inverses near `0`, `c₂ * c₁ = 1`.
  have hprod1 : c₂ * c₁ = 1 := by
    have hcomp : ∀ᶠ w in 𝓝 (0 : ℂ), w = c₂ * (c₁ * w) := by
      have h1 : (fun w ↦ c₁ * w) ⁻¹' {u | D₁.ψ p (D₂.φ p u) = c₂ * u} ∈ 𝓝 (0 : ℂ) :=
        ((continuous_const_mul c₁).continuousAt.tendsto.mono_right (by simp)).eventually hev₂
      have hU : D₁.φ p ⁻¹' D₂.U p ∈ 𝓝 (0 : ℂ) :=
        (D₁.mdiffAt_φ p (mem_ball_self one_pos)).continuousAt.preimage_mem_nhds
          ((D₂.isOpen_mem p).1.mem_nhds (by rw [D₁.φ_zero p]; exact (D₂.isOpen_mem p).2))
      filter_upwards [hev₁, h1, hU, ball_mem_nhds 0 one_pos] with w hw1 hw2 hwU hwb
      have h2 : D₁.ψ p (D₂.φ p (D₂.ψ p (D₁.φ p w))) = c₂ * (c₁ * w) := by
        simpa [hw1] using hw2
      rw [D₂.rightInvOn p hwU, D₁.leftInvOn p hwb] at h2
      exact h2
    obtain ⟨δ, hδ, hδsub⟩ := Metric.eventually_nhds_iff.mp hcomp
    have hpt := hδsub (y := ((δ / 2 : ℝ) : ℂ)) (by
      rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith)
    have hne : ((δ / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have : (1 - c₂ * c₁) * ((δ / 2 : ℝ) : ℂ) = 0 := by linear_combination hpt
    have := (mul_eq_zero.mp this).resolve_right hne
    linear_combination -this
  have hc₁_norm : ‖c₁‖ = 1 := by
    have h1 : ‖c₂‖ * ‖c₁‖ = 1 := by rw [← norm_mul, hprod1, norm_one]
    nlinarith [norm_nonneg c₁, norm_nonneg c₂]
  -- Now `D₂.φ p (c₁ * w) = D₁.φ p w` on the entire unit disk `ball 0 1`.
  have hφ_eq : EqOn (fun w ↦ D₂.φ p (c₁ * w)) (D₁.φ p) (ball 0 1) := by
    refine mdifferentiableOn_eqOn_of_eventuallyEq isOpen_ball (convex_ball _ _).isPreconnected
      (fun w hw ↦ ((D₂.mdiffAt_φ p (by
        rw [Metric.mem_ball, dist_zero_right]
        dsimp only [Pi.mul_apply, id_eq]
        rw [norm_mul, hc₁_norm, one_mul]
        simpa [Metric.mem_ball, dist_zero_right] using hw)).comp w
        ((differentiableAt_const c₁ |>.mul differentiableAt_id).mdifferentiableAt))
        |>.mdifferentiableWithinAt)
      (D₁.mdiff_φ p) (mem_ball_self one_pos) ?_
    have hU : D₁.φ p ⁻¹' D₂.U p ∈ 𝓝 (0 : ℂ) :=
      (D₁.mdiffAt_φ p (mem_ball_self one_pos)).continuousAt.preimage_mem_nhds
        ((D₂.isOpen_mem p).1.mem_nhds (by rw [D₁.φ_zero p]; exact (D₂.isOpen_mem p).2))
    filter_upwards [hev₁, hU] with w hw1 hwU
    rw [← hw1, D₂.rightInvOn p hwU]
  refine ⟨?_, c₁, hc₁_norm, ?_⟩
  · ext x; constructor
    · intro hx
      set u := D₂.ψ p x
      have hu : u ∈ ball (0 : ℂ) 1 := D₂.mapsTo_ψ p hx
      have huc : u / c₁ ∈ ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_div, hc₁_norm, div_one]
        simpa [Metric.mem_ball, dist_zero_right] using hu
      have hx_eq : D₁.φ p (u / c₁) = x := by
        have hbe : D₂.φ p (c₁ * (u / c₁)) = D₁.φ p (u / c₁) := hφ_eq huc
        rw [← hbe, mul_div_cancel₀ _ hc₁0]
        exact D₂.rightInvOn p hx
      rw [← hx_eq]
      exact D₁.mapsTo_φ p huc
    · intro hx
      have hwb : D₁.ψ p x ∈ ball (0 : ℂ) 1 := D₁.mapsTo_ψ p hx
      have hx_eq : D₂.φ p (c₁ * D₁.ψ p x) = x := (hφ_eq hwb).trans (D₁.rightInvOn p hx)
      rw [← hx_eq]
      apply D₂.mapsTo_φ p
      rw [Metric.mem_ball, dist_zero_right, norm_mul, hc₁_norm, one_mul]
      simpa [Metric.mem_ball, dist_zero_right] using hwb
  · intro x hx
    have hwb : D₁.ψ p x ∈ ball (0 : ℂ) 1 := D₁.mapsTo_ψ p hx
    have hcwb : c₁ * D₁.ψ p x ∈ ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, hc₁_norm, one_mul]
      simpa [Metric.mem_ball, dist_zero_right] using hwb
    have hx_eq : D₂.φ p (c₁ * D₁.ψ p x) = x := (hφ_eq hwb).trans (D₁.rightInvOn p hx)
    calc D₂.ψ p x = D₂.ψ p (D₂.φ p (c₁ * D₁.ψ p x)) := by rw [hx_eq]
      _ = c₁ * D₁.ψ p x := D₂.leftInvOn p hcwb

/-- A unit-circumference ring-domain chart `D.φ p` (when `3 ≤ P.card`) cannot extend injectively
as a holomorphic map `φ₀` on `ball 0 R` (`1 < R`) pulling back `q` to `-1/(4π²) dw²/w²`. -/
theorem not_holomorphic_extension_past_unitDisk {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} (hP : 3 ≤ P.card) (hq : q.IsStrebelOn P (fun _ ↦ 1))
    (D : RingAtlas q P) (p : P) {R : ℝ} (hR : 1 < R) {φ₀ : ℂ → OnePoint ℂ}
    (hdiff : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ₀ (ball 0 R)) (hinj : InjOn φ₀ (ball 0 R))
    (heq : EqOn φ₀ (D.φ p) (ball 0 1))
    (hpb : ∀ w ∈ ball (0 : ℂ) R \ {0},
      (q.pullback φ₀).coeff (OpenPartialHomeomorph.refl ℂ) w =
        -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / w ^ 2) : False := by
  classical
  -- Helper: on `ball 0 R \ {0}` mapping into `D.U p₂`, `D.ψ p₂ ∘ φ₀` obeys the ODE.
  have hode_ext : ∀ (p₂ : P) (w : ℂ), w ∈ ball (0 : ℂ) R → w ≠ 0 → φ₀ w ∈ D.U p₂ →
      DifferentiableAt ℂ (D.ψ p₂ ∘ φ₀) w ∧
        (deriv (D.ψ p₂ ∘ φ₀) w) ^ 2 = (D.ψ p₂ (φ₀ w) / w) ^ 2 := by
    intro p₂ w hw hw0 hmem
    have hmdφ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ₀ w :=
      hdiff.mdifferentiableAt (isOpen_ball.mem_nhds hw)
    have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D.ψ p₂ ∘ φ₀) w :=
      (D.mdiffAt_ψ p₂ hmem).comp w hmdφ
    refine ⟨mdifferentiableAt_iff_differentiableAt.mp hmd, ?_⟩
    set u := D.ψ p₂ (φ₀ w)
    have hu : u ∈ ball (0 : ℂ) 1 := D.mapsTo_ψ p₂ hmem
    have hu0 : u ≠ 0 := by
      intro h0
      have hpeq : φ₀ w = p₂.1 := (D.ψ_eq_zero_iff p₂ hmem).mp h0
      rcases eq_or_ne p₂ p with rfl | hne
      · exact hw0 (hinj hw (mem_ball_self (by linarith))
          (hpeq.trans ((heq (mem_ball_self one_pos)).trans (D.φ_zero p₂)).symm))
      · -- `φ₀ w = p₂.1` is a pole of `q`, impossible since `q.pullback φ₀` is finite at `w`.
        have hval := coeff_refl_pullback_eq_zero (q := q) (f := φ₀) (w := w)
          (hpeq ▸ hq.apply_eq_zero p₂.2)
        rw [hpb w ⟨hw, hw0⟩] at hval
        exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero one_ne_zero
          (mul_ne_zero two_ne_zero pi_ne_zero_C)))) (pow_ne_zero 2 hw0) hval
    have hcomp_ev : φ₀ =ᶠ[𝓝 w] D.φ p₂ ∘ (D.ψ p₂ ∘ φ₀) := by
      filter_upwards [hmdφ.continuousAt.preimage_mem_nhds ((D.isOpen_mem p₂).1.mem_nhds hmem)]
        with t ht
      exact (D.rightInvOn p₂ ht).symm
    have hpb1 : (q.pullback φ₀).coeff (OpenPartialHomeomorph.refl ℂ) w =
        ((q.pullback (D.φ p₂)).pullback (D.ψ p₂ ∘ φ₀)).coeff
          (OpenPartialHomeomorph.refl ℂ) w := by
      rw [coeff_refl_pullback_congr hcomp_ev]
      change q.pullback (D.φ p₂ ∘ (D.ψ p₂ ∘ φ₀)) w _ _ =
        ((q.pullback (D.φ p₂)).pullback (D.ψ p₂ ∘ φ₀)) w _ _
      rw [q.pullback_comp_apply hmd (D.mdiffAt_φ p₂ hu)]
    have hpb2 := (q.pullback (D.φ p₂)).coeff_pullback (φ := D.ψ p₂ ∘ φ₀) (x := w)
      (e := chartAt ℂ w) (d := chartAt ℂ u)
      (chart_mem_maximalAtlas w) (chart_mem_maximalAtlas u) (mem_chart_source ℂ w)
      (mem_chart_source ℂ u) hmd
    simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm,
      id_eq, comp_id, id_comp] at hpb2
    have h3 : -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / w ^ 2 =
        -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / u ^ 2 * deriv (D.ψ p₂ ∘ φ₀) w ^ 2 := by
      rw [← hpb w ⟨hw, hw0⟩, hpb1, hpb2, show (D.ψ p₂ ∘ φ₀) w = u from rfl,
        D.pullback_coeff p₂ u ⟨hu, hu0⟩]
    have hc_ne : -(((1 : ℂ) / (2 * Real.pi)) ^ 2) ≠ 0 :=
      neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero one_ne_zero
        (mul_ne_zero two_ne_zero pi_ne_zero_C)))
    have h4 : deriv (D.ψ p₂ ∘ φ₀) w ^ 2 * w ^ 2 = u ^ 2 := by
      have hmul := congrArg (fun t ↦ t * (w ^ 2 * u ^ 2)) h3
      have hL : -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / w ^ 2 * (w ^ 2 * u ^ 2) =
          -(((1 : ℂ) / (2 * Real.pi)) ^ 2) * u ^ 2 := by
        field_simp [hw0]
      have hR : -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / u ^ 2 * deriv (D.ψ p₂ ∘ φ₀) w ^ 2 *
          (w ^ 2 * u ^ 2) =
          -(((1 : ℂ) / (2 * Real.pi)) ^ 2) * (deriv (D.ψ p₂ ∘ φ₀) w ^ 2 * w ^ 2) := by
        field_simp [hu0]
      rw [hL, hR] at hmul
      exact (mul_left_cancel₀ hc_ne hmul).symm
    rw [div_pow, eq_div_iff (pow_ne_zero 2 hw0)]
    exact h4
  -- Also note `φ₀` is an open map on `ball 0 R` (since it is nonconstant holomorphic/injective).
  have hopen_img : ∀ {s : Set ℂ}, IsOpen s → s ⊆ ball 0 R → IsOpen (φ₀ '' s) := by
    intro s hs hssub
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨w, hws, rfl⟩
    let e := chartAt ℂ (φ₀ w)
    have hmdφ := hdiff.mdifferentiableAt (isOpen_ball.mem_nhds (hssub hws))
    have hnhds : s ∩ φ₀ ⁻¹' e.source ∈ 𝓝 w :=
      Filter.inter_mem (hs.mem_nhds hws) (hmdφ.continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds (mem_chart_source ℂ (φ₀ w))))
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hnhds
    have hfa : AnalyticOnNhd ℂ (e ∘ φ₀) (ball w δ) := by
      refine DifferentiableOn.analyticOnNhd (fun t ht ↦ ?_) isOpen_ball
      have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ φ₀) t :=
        (mdifferentiableAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (φ₀ w)) (hδsub ht).2).comp
          t (hdiff.mdifferentiableAt (isOpen_ball.mem_nhds (hssub (hδsub ht).1)))
      exact (mdifferentiableAt_iff_differentiableAt.mp h1).differentiableWithinAt
    have hnotconst : ¬ (e ∘ φ₀) =ᶠ[𝓝 w] fun _ ↦ (e ∘ φ₀) w := by
      intro hc
      obtain ⟨δ', hδ', hδ'sub⟩ := Metric.eventually_nhds_iff.mp
        (hc.and (ball_mem_nhds w hδ))
      let w' : ℂ := w + ((δ' / 2 : ℝ) : ℂ)
      have hdw' : dist w' w < δ' := by
        rw [dist_eq_norm, show w' - w = ((δ' / 2 : ℝ) : ℂ) by simp [w'],
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
      have hw' := hδ'sub hdw'
      have h1 := congrArg e.symm hw'.1
      simp only [Function.comp_apply] at h1
      rw [e.left_inv (hδsub hw'.2).2, e.left_inv (mem_chart_source ℂ (φ₀ w))] at h1
      have h2 := hinj (hssub (hδsub hw'.2).1) (hssub hws) h1
      have : ((δ' / 2 : ℝ) : ℂ) = 0 := by simpa [w'] using h2
      have : δ' / 2 = 0 := by exact_mod_cast this
      linarith
    have hmap : e '' (φ₀ '' ball w δ) ∈ 𝓝 (e (φ₀ w)) := by
      rw [← Set.image_comp]
      exact ((hfa w (mem_ball_self hδ)).eventually_constant_or_nhds_le_map_nhds.resolve_left
        hnotconst) (Filter.image_mem_map (ball_mem_nhds w hδ))
    have hpre : e.source ∩ e ⁻¹' (e '' (φ₀ '' ball w δ)) ⊆ φ₀ '' s := by
      rintro y ⟨hys, _, ⟨t, ht, rfl⟩, hy⟩
      have h1 := congrArg e.symm hy
      rw [e.left_inv (hδsub ht).2, e.left_inv hys] at h1
      exact ⟨t, (hδsub ht).1, h1⟩
    exact Filter.mem_of_superset
      (Filter.inter_mem (e.open_source.mem_nhds (mem_chart_source ℂ (φ₀ w)))
        ((e.continuousAt (mem_chart_source ℂ (φ₀ w))).preimage_mem_nhds hmap)) hpre
  -- The annulus `1 < ‖w‖ < R` meets some `D.U p₂` with `p₂ ≠ p`.
  let Ann := {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < R}
  have hAnn_open : IsOpen Ann :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hAnn_sub : Ann ⊆ ball 0 R := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right]; exact hw.2
  have hAnn_ne : Ann.Nonempty := ⟨(((1 + R) / 2 : ℝ) : ℂ), by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith, by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith⟩
  obtain ⟨_, ⟨w₁, hw₁Ann, rfl⟩, hx₁U⟩ := D.dense_iUnion.inter_open_nonempty (φ₀ '' Ann)
    (hopen_img hAnn_open hAnn_sub) (hAnn_ne.image φ₀)
  obtain ⟨p₂, hx₁p₂⟩ := mem_iUnion.mp hx₁U
  have hp₂_ne : p₂ ≠ p := by
    rintro rfl
    have hwb : D.ψ p₂ (φ₀ w₁) ∈ ball (0 : ℂ) 1 := D.mapsTo_ψ p₂ hx₁p₂
    have heq1 : φ₀ (D.ψ p₂ (φ₀ w₁)) = φ₀ w₁ :=
      (heq hwb).trans (D.rightInvOn p₂ hx₁p₂)
    have heq2 := hinj (ball_subset_ball hR.le hwb) (hAnn_sub hw₁Ann) heq1
    rw [heq2] at hwb
    have : ‖w₁‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hwb
    linarith [hw₁Ann.1]
  have hnhds1 : Ann ∩ φ₀ ⁻¹' D.U p₂ ∈ 𝓝 w₁ :=
    Filter.inter_mem (hAnn_open.mem_nhds hw₁Ann)
      ((hdiff.mdifferentiableAt (isOpen_ball.mem_nhds (hAnn_sub hw₁Ann))).continuousAt
        |>.preimage_mem_nhds ((D.isOpen_mem p₂).1.mem_nhds hx₁p₂))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hnhds1
  have h0not : (0 : ℂ) ∉ ball w₁ δ := fun h0 ↦ by
    have := (hδsub h0).1.1; rw [norm_zero] at this; linarith
  have hdiff1 : DifferentiableOn ℂ (D.ψ p₂ ∘ φ₀) (ball w₁ δ) := fun w hw ↦
    (hode_ext p₂ w (hAnn_sub (hδsub hw).1) (fun h ↦ h0not (h ▸ hw))
      (hδsub hw).2).1.differentiableWithinAt
  have hg01 : ∀ w ∈ ball w₁ δ, (D.ψ p₂ ∘ φ₀) w ≠ 0 := fun w hw h0 ↦ by
    have hpeq := (D.ψ_eq_zero_iff p₂ (hδsub hw).2).mp h0
    have hval := coeff_refl_pullback_eq_zero (q := q) (f := φ₀) (w := w)
      (hpeq ▸ hq.apply_eq_zero p₂.2)
    have hw0 : w ≠ 0 := fun h ↦ h0not (h ▸ hw)
    rw [hpb w ⟨hAnn_sub (hδsub hw).1, hw0⟩] at hval
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero one_ne_zero
      (mul_ne_zero two_ne_zero pi_ne_zero_C)))) (pow_ne_zero 2 hw0) hval
  have hode1 : ∀ w ∈ ball w₁ δ,
      (deriv (D.ψ p₂ ∘ φ₀) w) ^ 2 = ((D.ψ p₂ ∘ φ₀) w / w) ^ 2 := fun w hw ↦
    (hode_ext p₂ w (hAnn_sub (hδsub hw).1) (fun h ↦ h0not (h ▸ hw)) (hδsub hw).2).2
  obtain ⟨a, ha0, hmul1 | hdiv1⟩ :=
    eq_mul_or_div_of_deriv_sq_eq isOpen_ball (convex_ball _ _).isPreconnected h0not
      hdiff1 hg01 hode1
  · have haw₁ : ‖a * w₁‖ < 1 := by
      rw [← hmul1 w₁ (mem_ball_self hδ)]
      simpa [Metric.mem_ball, dist_zero_right] using D.mapsTo_ψ p₂ hx₁p₂
    have hw₁pos : 0 < ‖w₁‖ := lt_trans zero_lt_one hw₁Ann.1
    have ha_bound : ∀ w ∈ ball (0 : ℂ) ‖w₁‖, a * w ∈ ball (0 : ℂ) 1 := fun w hw ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_mul]
      rw [norm_mul] at haw₁
      have hw' : ‖w‖ < ‖w₁‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw
      exact lt_trans (mul_lt_mul_of_pos_left hw' (norm_pos_iff.mpr ha0)) haw₁
    let t₀ : ℝ := max (1 / 2) (1 - δ / (2 * ‖w₁‖))
    have ht₀_lt : t₀ < 1 := max_lt (by norm_num) (by
      have : 0 < δ / (2 * ‖w₁‖) := by positivity
      linarith)
    have ht₀_pos : 0 < t₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    let w₂ : ℂ := (t₀ : ℂ) * w₁
    have hw₂_b1 : w₂ ∈ ball (0 : ℂ) ‖w₁‖ := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht₀_pos.le]; nlinarith
    have hw₂_b2 : w₂ ∈ ball w₁ δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : w₂ - w₁ = ((t₀ - 1 : ℝ) : ℂ) * w₁ := by push_cast [w₂]; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonpos (by linarith)]
      have h1 : 1 - t₀ ≤ δ / (2 * ‖w₁‖) := by linarith [le_max_right (1 / 2) (1 - δ / (2 * ‖w₁‖))]
      calc -(t₀ - 1) * ‖w₁‖ = (1 - t₀) * ‖w₁‖ := by ring
        _ ≤ (δ / (2 * ‖w₁‖)) * ‖w₁‖ := by gcongr
        _ = δ / 2 := by field_simp [hw₁pos.ne']
        _ < δ := by linarith
    have heq_b : EqOn (fun w ↦ D.φ p₂ (a * w)) φ₀ (ball 0 ‖w₁‖) := by
      refine mdifferentiableOn_eqOn_of_eventuallyEq isOpen_ball (convex_ball _ _).isPreconnected
        (fun w hw ↦ ((D.mdiffAt_φ p₂ (ha_bound w hw)).comp w
          ((differentiableAt_const a |>.mul differentiableAt_id).mdifferentiableAt))
          |>.mdifferentiableWithinAt)
        (hdiff.mono (ball_subset_ball hw₁Ann.2.le)) hw₂_b1 ?_
      filter_upwards [isOpen_ball.mem_nhds hw₂_b2] with w hw
      have hm : D.ψ p₂ (φ₀ w) = a * w := hmul1 w hw
      rw [← hm, D.rightInvOn p₂ (hδsub hw).2]
    have h0 : D.φ p₂ (a * 0) = φ₀ 0 := heq_b (mem_ball_self hw₁pos)
    rw [mul_zero, D.φ_zero p₂, heq (mem_ball_self one_pos), D.φ_zero p] at h0
    exact hp₂_ne (Subtype.ext h0)
  · have ha_lt : ‖a‖ < ‖w₁‖ := by
      have hlt : ‖a / w₁‖ < 1 := by
        rw [← hdiv1 w₁ (mem_ball_self hδ)]
        simpa [Metric.mem_ball, dist_zero_right] using D.mapsTo_ψ p₂ hx₁p₂
      rw [norm_div] at hlt
      exact (div_lt_one (lt_trans zero_lt_one hw₁Ann.1)).mp hlt
    have ha_ltR : ‖a‖ < R := lt_trans ha_lt hw₁Ann.2
    let Ω := {w : ℂ | ‖a‖ < ‖w‖ ∧ ‖w‖ < R}
    have hΩo : IsOpen Ω :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have hΩc : IsPreconnected Ω := isPreconnected_annulus (norm_nonneg a) ha_ltR
    have hw₁Ω : w₁ ∈ Ω := ⟨ha_lt, hw₁Ann.2⟩
    have hΩ_div : ∀ w ∈ Ω, a / w ∈ ball (0 : ℂ) 1 := fun w hw ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_div]
      exact (div_lt_one (lt_of_le_of_lt (norm_nonneg a) hw.1)).mpr hw.1
    have heq_Ω : EqOn (fun w ↦ D.φ p₂ (a / w)) φ₀ Ω := by
      refine mdifferentiableOn_eqOn_of_eventuallyEq hΩo hΩc
        (fun w hw ↦ ((D.mdiffAt_φ p₂ (hΩ_div w hw)).comp w
          ((differentiableAt_const a |>.div differentiableAt_id
            (norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg a) hw.1))).mdifferentiableAt))
          |>.mdifferentiableWithinAt)
        (hdiff.mono fun w hw ↦ by simp [Metric.mem_ball, hw.2]) hw₁Ω ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with w hw
      have hd : D.ψ p₂ (φ₀ w) = a / w := hdiv1 w hw
      rw [← hd, D.rightInvOn p₂ (hδsub hw).2]
    let r := (‖a‖ + R) / 2
    have hr_gt : ‖a‖ < r := by dsimp only [r]; linarith
    have hr_lt : r < R := by dsimp only [r]; linarith
    have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg a) hr_gt
    have har_lt : ‖a‖ / r < 1 := (div_lt_one hr_pos).mpr hr_gt
    let K := φ₀ '' closedBall 0 r ∪ D.φ p₂ '' closedBall 0 (‖a‖ / r)
    have hK_eq : φ₀ '' ball 0 R ∪ D.U p₂ = K := by
      ext x; constructor
      · rintro (⟨w, hwb, rfl⟩ | hx)
        · by_cases hwr : ‖w‖ ≤ r
          · exact Or.inl ⟨w, by simpa [Metric.mem_closedBall, dist_zero_right] using hwr, rfl⟩
          · push Not at hwr
            have hwΩ : w ∈ Ω := ⟨lt_trans hr_gt hwr, by simpa [Metric.mem_ball] using hwb⟩
            refine Or.inr ⟨a / w, ?_, heq_Ω hwΩ⟩
            rw [Metric.mem_closedBall, dist_zero_right, norm_div]
            exact div_le_div_of_nonneg_left (norm_nonneg a) hr_pos hwr.le
        · set u := D.ψ p₂ x
          have hub : u ∈ ball (0 : ℂ) 1 := D.mapsTo_ψ p₂ hx
          by_cases hur : ‖u‖ ≤ ‖a‖ / r
          · exact Or.inr ⟨u, by simpa [Metric.mem_closedBall, dist_zero_right] using hur,
              D.rightInvOn p₂ hx⟩
          · push Not at hur
            have hu_pos : 0 < ‖u‖ := lt_of_le_of_lt (by positivity) hur
            have hau_lt_r : ‖a / u‖ < r := by
              rw [norm_div, div_lt_iff₀ hu_pos]
              have := (div_lt_iff₀ hr_pos).mp hur
              linarith
            have hau_gt_a : ‖a‖ < ‖a / u‖ := by
              rw [norm_div, lt_div_iff₀ hu_pos]
              have hu1 : ‖u‖ < 1 := by simpa [Metric.mem_ball] using hub
              have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
              nlinarith
            have hauΩ : a / u ∈ Ω := ⟨hau_gt_a, lt_trans hau_lt_r hr_lt⟩
            refine Or.inl ⟨a / u, by simpa [Metric.mem_closedBall] using hau_lt_r.le, ?_⟩
            have hbe : D.φ p₂ (a / (a / u)) = φ₀ (a / u) := heq_Ω hauΩ
            rw [← hbe, div_div_eq_mul_div, mul_div_cancel_left₀ u ha0]
            exact D.rightInvOn p₂ hx
      · rintro (⟨w, hw, rfl⟩ | ⟨u, hu, rfl⟩)
        · exact Or.inl ⟨w, closedBall_subset_ball hr_lt hw, rfl⟩
        · exact Or.inr (D.mapsTo_φ p₂ (closedBall_subset_ball har_lt hu))
    have hK_compact : IsCompact K :=
      ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
        (hdiff.continuousOn.mono (closedBall_subset_ball hr_lt))).union
      ((isCompact_closedBall (0 : ℂ) (‖a‖ / r)).image_of_continuousOn
        ((D.continuousOn_φ p₂).mono (closedBall_subset_ball har_lt)))
    have hW_clopen : IsClopen (φ₀ '' ball 0 R ∪ D.U p₂) :=
      ⟨hK_eq ▸ hK_compact.isClosed, (hopen_img isOpen_ball Subset.rfl).union (D.isOpen_mem p₂).1⟩
    have hW_univ : φ₀ '' ball 0 R ∪ D.U p₂ = univ :=
      hW_clopen.eq_univ ⟨p₂.1, Or.inr (D.isOpen_mem p₂).2⟩
    have hcard3 : 0 < ((P.erase p.1).erase p₂.1).card := by
      have hp2_mem : p₂.1 ∈ P.erase p.1 :=
        Finset.mem_erase.mpr ⟨fun h ↦ hp₂_ne (Subtype.ext h), p₂.2⟩
      rw [Finset.card_erase_of_mem hp2_mem, Finset.card_erase_of_mem p.2]; omega
    obtain ⟨q₃, hq₃⟩ := Finset.card_pos.mp hcard3
    have hq₃_ne2 : q₃ ≠ p₂.1 := (Finset.mem_erase.mp hq₃).1
    have hq₃_ne1 : q₃ ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq₃).2).1
    have hq₃_mem : q₃ ∈ P := (Finset.mem_erase.mp (Finset.mem_erase.mp hq₃).2).2
    let p₃ : P := ⟨q₃, hq₃_mem⟩
    have hmemW : p₃.1 ∈ φ₀ '' ball 0 R ∪ D.U p₂ := hW_univ ▸ mem_univ _
    rcases hmemW with ⟨w, hw, hφw⟩ | hU₂
    · have hw0 : w ≠ 0 := by
        rintro rfl
        rw [heq (mem_ball_self one_pos), D.φ_zero p] at hφw
        exact hq₃_ne1 hφw.symm
      have hval := coeff_refl_pullback_eq_zero (q := q) (f := φ₀) (w := w)
        (hφw ▸ hq.apply_eq_zero p₃.2)
      rw [hpb w ⟨hw, hw0⟩] at hval
      exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero one_ne_zero
        (mul_ne_zero two_ne_zero pi_ne_zero_C)))) (pow_ne_zero 2 hw0) hval
    · exact Set.disjoint_left.mp
        (D.pairwise_disjoint (fun h ↦ hq₃_ne2 (congrArg Subtype.val h)))
        (D.isOpen_mem p₃).2 hU₂

end TauCeti.RiemannSurface
