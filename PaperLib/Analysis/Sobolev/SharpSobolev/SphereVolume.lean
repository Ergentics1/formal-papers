/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
public import TauCeti.Analysis.PDE.Yamabe.Bubble.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.Yamabe.Bubble.Energy
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Stereographic

/-!
# Stereographic Volume and Conformal Energy Pullback on the Round Sphere

For a real inner product space `E` of dimension `n + 1` and a pole `v ∈ Sⁿ = sphere (0 : E) 1`
with the round metric `TauCeti.sphereRoundMetric`, the equatorial inverse stereographic projection
`TauCeti.equatorialStereoInv n v : ℝⁿ → Sⁿ` (defined in
`PaperLib.Geometry.Riemannian.SphereSobolev.Volume`), `y ↦ (stereographic' n v).symm (2 • y)`, is a
conformal diffeomorphism onto `Sⁿ \ {v}` with metric conformal factor `(2 / (1 + ‖y‖²))²`.

For `n > 0`, `{v}` has Riemannian volume zero, yielding the stereographic integral pullback formulas
and `riemannianTotalVolume (𝓡 n) (sphere (0 : E) 1) = roundSphereVolume n`.
For `n > 2`, with the Yamabe bubble `U = Yamabe.bubble 1 0` and `-Δ U = (n(n-2)/4) U^{pₙ-1}`,
we prove the pointwise conformal gradient pullback, the conformal weak-Laplacian identity, the
global conformal energy identity, and compactly supported cutoff approximations for the conformal
Dirichlet energy and critical `L^{pₙ}` norm.

## Main declarations

* `TauCeti.equatorialStereoInv_apply`, `TauCeti.half_smul_stereographic'_equatorialStereoInv`,
  `TauCeti.equatorialStereoInv_half_smul_stereographic'`,
  `TauCeti.mdifferentiable_equatorialStereoInv`, `TauCeti.riemannianVolume_singleton_sphere`,
  `TauCeti.lintegral_comp_equatorialStereoInv`, `TauCeti.integral_comp_equatorialStereoInv`,
  `TauCeti.riemannianTotalVolume_sphere`.
* `TauCeti.mgradient_equatorialStereoInv`, `TauCeti.inner_mgradient_equatorialStereoInv`,
  `TauCeti.norm_mgradient_equatorialStereoInv_sq`, `TauCeti.stereoPullbackDivBubble`,
  `TauCeti.integral_inner_gradient_bubble_mul_eq`, `TauCeti.integral_norm_fderiv_bubble_mul_sq_eq`,
  `TauCeti.tendsto_integral_norm_fderiv_cutoff_bubble_mul_sq`,
  `TauCeti.tendsto_integral_abs_rpow_cutoff_bubble_mul`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (finrank ℝ E = n + 1)]

/-! ### Equatorial Inverse Stereographic Projection -/

/-- Unfolding lemma for `TauCeti.equatorialStereoInv`. -/
@[grind =]
theorem equatorialStereoInv_apply (v : sphere (0 : E) 1) (y : EuclideanSpace ℝ (Fin n)) :
    equatorialStereoInv n v y = (stereographic' n v).symm ((2 : ℝ) • y) :=
  equatorialStereoInv_def n v y

/-- Left inverse of `equatorialStereoInv n v` via the stereographic chart. -/
@[simp]
theorem half_smul_stereographic'_equatorialStereoInv (v : sphere (0 : E) 1)
    (y : EuclideanSpace ℝ (Fin n)) :
    (2 : ℝ)⁻¹ • stereographic' n v (equatorialStereoInv n v y) = y := by
  rw [equatorialStereoInv_apply, (stereographic' n v).right_inv (by simp),
    inv_smul_smul₀ two_ne_zero]

/-- Right inverse of `equatorialStereoInv n v` away from the pole `v`. -/
@[simp]
theorem equatorialStereoInv_half_smul_stereographic' {v x : sphere (0 : E) 1} (hx : x ≠ v) :
    equatorialStereoInv n v ((2 : ℝ)⁻¹ • stereographic' n v x) = x := by
  rw [equatorialStereoInv_apply, smul_inv_smul₀ two_ne_zero]
  exact (stereographic' n v).left_inv (by simpa [stereographic'_source] using hx)

/-- `equatorialStereoInv n v` is manifold-differentiable everywhere. -/
theorem mdifferentiable_equatorialStereoInv (v : sphere (0 : E) 1) :
    MDifferentiable (𝓡 n) (𝓡 n) (equatorialStereoInv n v) :=
  (contMDiff_equatorialStereoInv n v).mdifferentiable (by simp)

/-- The forward equatorial stereographic map `x ↦ 2⁻¹ • stereographic' n v x` is smooth on
`{v}ᶜ`. -/
private theorem contMDiffOn_half_smul_stereographic' (v : sphere (0 : E) 1) {m : WithTop ℕ∞} :
    ContMDiffOn (𝓡 n) (𝓡 n) m
      (fun x : sphere (0 : E) 1 ↦ (2 : ℝ)⁻¹ • stereographic' n v x) {v}ᶜ := by
  have hchart : ContMDiffOn (𝓡 n) (𝓡 n) m (stereographic' n v) {v}ᶜ := by
    simpa only [stereographic'_source] using
      contMDiffOn_of_mem_maximalAtlas (stereographic'_mem_maximalAtlas (n := n) v)
  exact (contDiff_const_smul (2 : ℝ)⁻¹).contMDiff.comp_contMDiffOn hchart

/-! ### Conformal Metric Pullback and Riemannian Volume -/

/-- Continuity of the stereographic volume weight `y ↦ (2 / (1 + ‖y‖²))ⁿ`. -/
private theorem continuous_conformal_weight :
    Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ (2 / (1 + ‖y‖ ^ 2)) ^ n) :=
  (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
    fun y ↦ ne_of_gt (by positivity : 0 < 1 + ‖y‖ ^ 2)).pow n

/-- Measurability of the `ℝ≥0∞` stereographic volume density. -/
private theorem measurable_ofReal_conformal_weight :
    Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal ((2 / (1 + ‖y‖ ^ 2)) ^ n)) :=
  ENNReal.continuous_ofReal.measurable.comp continuous_conformal_weight.measurable

section Volume

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- In positive dimension `n > 0`, a singleton on the unit sphere has Riemannian volume zero. -/
theorem riemannianVolume_singleton_sphere (hn : 0 < n) (v : sphere (0 : E) 1) :
    riemannianVolume (𝓡 n) (sphere (0 : E) 1) {v} = 0 :=
  riemannianVolume_sphere_singleton (Nat.succ_le_of_lt hn) v

/-- **Lebesgue integral pullback on the unit round sphere.** For `n > 0` and any `f : Sⁿ → ℝ≥0∞`,
`∫⁻ x, f x dV = ∫⁻ y, ENNReal.ofReal ((2 / (1 + ‖y‖²))ⁿ) * f (Φ y) dy`. -/
theorem lintegral_comp_equatorialStereoInv (hn : 0 < n) (v : sphere (0 : E) 1)
    (f : sphere (0 : E) 1 → ℝ≥0∞) :
    ∫⁻ x, f x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
      ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal ((2 / (1 + ‖y‖ ^ 2)) ^ n) * f (equatorialStereoInv n v y) :=
  lintegral_riemannianVolume_sphere_eq_equatorialStereo n (Nat.succ_le_of_lt hn) v f

/-- **Bochner integral pullback on the unit round sphere.** For `n > 0` and any `f : Sⁿ → ℝ`,
`∫ x, f x dV = ∫ y, (2 / (1 + ‖y‖²))ⁿ * f (Φ y) dy`. -/
theorem integral_comp_equatorialStereoInv (hn : 0 < n) (v : sphere (0 : E) 1)
    (f : sphere (0 : E) 1 → ℝ) :
    ∫ x, f x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
      ∫ y : EuclideanSpace ℝ (Fin n),
        (2 / (1 + ‖y‖ ^ 2)) ^ n * f (equatorialStereoInv n v y) := by
  simpa only [smul_eq_mul] using
    integral_riemannianVolume_sphere_eq_equatorialStereo n (Nat.succ_le_of_lt hn) v f

/-- **The total Riemannian volume of the unit round sphere** in every positive dimension `n > 0`
equals the normalized `n`-dimensional Hausdorff area `TauCeti.roundSphereVolume n`. -/
theorem riemannianTotalVolume_sphere (_hn : 0 < n) :
    riemannianTotalVolume (𝓡 n) (sphere (0 : E) 1) = roundSphereVolume n :=
  riemannianTotalVolume_sphere_eq_roundSphereVolume

end Volume

/-! ### Pointwise Conformal Gradient Pullback -/

/-- The differential of `equatorialStereoInv n v` is surjective onto `TangentSpace (𝓡 n) (Φ y)`. -/
private theorem surjective_mfderiv_equatorialStereoInv (v : sphere (0 : E) 1)
    (y : EuclideanSpace ℝ (Fin n)) :
    Function.Surjective (mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n v) y) := by
  have hinj : Function.Injective (mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n v) y).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hconf := inner_mfderiv_equatorialStereoInv n v y a a
    have h0 : inner ℝ (mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n v) y a)
        (mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n v) y a) = 0 := by
      change inner ℝ ((mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n v) y).toLinearMap a) _ = 0
      rw [ha, inner_zero_left]
    rw [h0] at hconf
    exact inner_self_eq_zero.mp ((mul_eq_zero.mp hconf.symm).resolve_left (by positivity))
  exact LinearMap.injective_iff_surjective.mp hinj

/-- **Pointwise conformal gradient pullback** on `Sⁿ`:
`∇_{Sⁿ} u (Φ y) = (2 / (1 + ‖y‖²))⁻² • dΦ_y (∇ (u ∘ Φ) y)`. -/
theorem mgradient_equatorialStereoInv (v : sphere (0 : E) 1) {u : sphere (0 : E) 1 → ℝ}
    {y : EuclideanSpace ℝ (Fin n)}
    (hu : MDifferentiableAt (𝓡 n) 𝓘(ℝ) u (equatorialStereoInv n v y)) :
    Manifold.mgradient (𝓡 n) u (equatorialStereoInv n v y) =
      ((2 / (1 + ‖y‖ ^ 2)) ^ (-2 : ℤ)) •
        mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n v) y (∇ (u ∘ equatorialStereoInv n v) y) := by
  refine (Manifold.eq_mgradient_iff.2 fun ξ ↦ ?_).symm
  obtain ⟨a, rfl⟩ := surjective_mfderiv_equatorialStereoInv v y ξ
  have hlam : 2 / (1 + ‖y‖ ^ 2) ≠ 0 := by positivity
  let g : EuclideanSpace ℝ (Fin n) := ∇ (u ∘ equatorialStereoInv n v) y
  let a' : EuclideanSpace ℝ (Fin n) := a
  rw [real_inner_smul_left]
  change (2 / (1 + ‖y‖ ^ 2)) ^ (-2 : ℤ) *
      inner ℝ (mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n v) y g)
        (mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n v) y a') = _
  rw [inner_mfderiv_equatorialStereoInv n v y g a', ← mul_assoc, zpow_neg, zpow_ofNat,
    inv_mul_cancel₀ (pow_ne_zero 2 hlam), one_mul]
  change inner ℝ (∇ (u ∘ equatorialStereoInv n v) y) a' = _
  rw [inner_gradient_left,
    show fderiv ℝ (u ∘ equatorialStereoInv n v) y a' =
        mvfderiv (𝓡 n) (u ∘ equatorialStereoInv n v) y a by rw [mvfderiv_eq_fderiv_apply],
    mvfderiv_comp y hu (mdifferentiable_equatorialStereoInv v y), ContinuousLinearMap.comp_apply]

/-- **Pointwise inner product of spherical gradients** in equatorial stereographic coordinates. -/
theorem inner_mgradient_equatorialStereoInv (v : sphere (0 : E) 1)
    {u φ : sphere (0 : E) 1 → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hu : MDifferentiableAt (𝓡 n) 𝓘(ℝ) u (equatorialStereoInv n v y))
    (hφ : MDifferentiableAt (𝓡 n) 𝓘(ℝ) φ (equatorialStereoInv n v y)) :
    inner ℝ (Manifold.mgradient (𝓡 n) u (equatorialStereoInv n v y))
        (Manifold.mgradient (𝓡 n) φ (equatorialStereoInv n v y)) =
      (2 / (1 + ‖y‖ ^ 2)) ^ (-2 : ℤ) *
        inner ℝ (∇ (u ∘ equatorialStereoInv n v) y) (∇ (φ ∘ equatorialStereoInv n v) y) := by
  have hlam : 2 / (1 + ‖y‖ ^ 2) ≠ 0 := by positivity
  rw [mgradient_equatorialStereoInv v hu, mgradient_equatorialStereoInv v hφ,
    real_inner_smul_left, real_inner_smul_right]
  let g₁ : EuclideanSpace ℝ (Fin n) := ∇ (u ∘ equatorialStereoInv n v) y
  let g₂ : EuclideanSpace ℝ (Fin n) := ∇ (φ ∘ equatorialStereoInv n v) y
  change (2 / (1 + ‖y‖ ^ 2)) ^ (-2 : ℤ) * ((2 / (1 + ‖y‖ ^ 2)) ^ (-2 : ℤ) *
      inner ℝ (mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n v) y g₁)
        (mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n v) y g₂)) =
    (2 / (1 + ‖y‖ ^ 2)) ^ (-2 : ℤ) * inner ℝ g₁ g₂
  rw [inner_mfderiv_equatorialStereoInv n v y g₁ g₂, zpow_neg, zpow_ofNat]; field_simp

/-- **Pointwise squared norm of the spherical gradient** in equatorial stereographic coordinates. -/
theorem norm_mgradient_equatorialStereoInv_sq (v : sphere (0 : E) 1)
    {u : sphere (0 : E) 1 → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hu : MDifferentiableAt (𝓡 n) 𝓘(ℝ) u (equatorialStereoInv n v y)) :
    ‖Manifold.mgradient (𝓡 n) u (equatorialStereoInv n v y)‖ ^ 2 =
      (2 / (1 + ‖y‖ ^ 2)) ^ (-2 : ℤ) * ‖fderiv ℝ (u ∘ equatorialStereoInv n v) y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_mgradient_equatorialStereoInv v hu hu,
    real_inner_self_eq_norm_sq, norm_gradient_eq_norm_fderiv]

/-! ### Conformal Weak-Laplacian and Energy Identities (`n > 2`) -/

/-- Pullback of `ψ : ℝⁿ → ℝ` divided by `Yamabe.bubble 1 0` to `Sⁿ`, extended by `0` at `v`. -/
def stereoPullbackDivBubble (v : sphere (0 : E) 1)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (x : sphere (0 : E) 1) : ℝ := by
  classical
  exact if x = v then 0 else
    ψ ((2 : ℝ)⁻¹ • stereographic' n v x) / Yamabe.bubble 1 0 ((2 : ℝ)⁻¹ • stereographic' n v x)

/-- At the pole `v`, `stereoPullbackDivBubble v ψ` vanishes. -/
@[simp, grind =]
theorem stereoPullbackDivBubble_self (v : sphere (0 : E) 1) (ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    stereoPullbackDivBubble v ψ v = 0 := by classical simp [stereoPullbackDivBubble]

/-- Along `equatorialStereoInv n v`, `stereoPullbackDivBubble v ψ` equals `ψ / U`. -/
@[simp, grind =]
theorem stereoPullbackDivBubble_equatorialStereoInv (v : sphere (0 : E) 1)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    stereoPullbackDivBubble v ψ (equatorialStereoInv n v y) = ψ y / Yamabe.bubble 1 0 y := by
  classical
  rw [stereoPullbackDivBubble, ite_eq_right (equatorialStereoInv_ne n v y)]
  simp only [half_smul_stereographic'_equatorialStereoInv]

/-- If `ψ : ℝⁿ → ℝ` is `C^m` with compact support, then `stereoPullbackDivBubble v ψ` is `C^m` on
the entire sphere `Sⁿ` (it vanishes identically on a neighbourhood of the pole `v`). -/
theorem contMDiff_stereoPullbackDivBubble (v : sphere (0 : E) 1) {m : WithTop ℕ∞}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ m ψ) (hψc : HasCompactSupport ψ) :
    ContMDiff (𝓡 n) 𝓘(ℝ) m (stereoPullbackDivBubble v ψ) := by
  classical
  intro x
  rcases eq_or_ne x v with rfl | hx
  · have hK : IsCompact (equatorialStereoInv n x '' tsupport ψ) :=
      hψc.image (continuous_equatorialStereoInv n x)
    have hv_not : x ∉ equatorialStereoInv n x '' tsupport ψ :=
      fun ⟨y, _, hy⟩ ↦ equatorialStereoInv_ne n x y hy
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hv_not] with z hz
    by_cases hzv : z = x
    · simp [hzv]
    · rw [stereoPullbackDivBubble, ite_eq_right hzv,
        image_eq_zero_of_notMem_tsupport fun hy ↦
          hz ⟨_, hy, equatorialStereoInv_half_smul_stereographic' hzv⟩, zero_div]
  · have hopen : ({v}ᶜ : Set (sphere (0 : E) 1)) ∈ 𝓝 x := isOpen_compl_singleton.mem_nhds hx
    have hdiv : ContDiff ℝ m (fun y : EuclideanSpace ℝ (Fin n) ↦ ψ y / Yamabe.bubble 1 0 y) :=
      hψ.div (Yamabe.contDiff_bubble 1 0) fun y ↦ (Yamabe.bubble_pos one_pos 0 y).ne'
    refine (hdiv.contMDiff.contMDiffAt.comp x
      ((contMDiffOn_half_smul_stereographic' v).contMDiffAt hopen)).congr_of_eventuallyEq ?_
    filter_upwards [hopen] with z hz
    rw [stereoPullbackDivBubble, ite_eq_right (mem_compl_singleton_iff.mp hz)]; rfl

/-- Product rule for the Euclidean gradient of two scalar functions. -/
private theorem gradient_mul {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {f g : F → ℝ} {y : F}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    ∇ (fun z ↦ f z * g z) y = f y • ∇ g y + g y • ∇ f y := by
  apply ext_inner_right ℝ; intro v
  rw [inner_gradient_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_gradient_left, inner_gradient_left]
  change fderiv ℝ (f * g) y v = _
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]

/-- Pointwise algebraic identity `⟪∇(U * f), ∇(U * g)⟫ = U² ⟪∇f, ∇g⟫ + ⟪∇U, ∇(U * f * g)⟫`. -/
private theorem inner_gradient_mul_bubble_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {U f g : F → ℝ} {y : F}
    (hU : DifferentiableAt ℝ U y) (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    ⟪∇ (fun z ↦ U z * f z) y, ∇ (fun z ↦ U z * g z) y⟫_ℝ =
      U y ^ 2 * ⟪∇ f y, ∇ g y⟫_ℝ + ⟪∇ U y, ∇ (fun z ↦ U z * f z * g z) y⟫_ℝ := by
  have hUf := gradient_mul hU hf
  have hUg := gradient_mul hU hg
  have hUfg : ∇ (fun z ↦ U z * f z * g z) y =
      (f y * g y) • ∇ U y + (U y * g y) • ∇ f y + (U y * f y) • ∇ g y := by
    rw [gradient_mul (f := fun z ↦ U z * f z) (g := g) (hU.mul hf) hg, hUf]
    simp only [smul_add, smul_smul]; module
  rw [hUf, hUg, hUfg]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (∇ f y) (∇ U y)]
  ring

/-- The sphere volume weight times the inverse squared conformal factor equals `U²` for `n > 2`. -/
private theorem conformal_weight_mul_zpow_neg_two (hn : 2 < n) (y : EuclideanSpace ℝ (Fin n)) :
    (2 / (1 + ‖y‖ ^ 2)) ^ n * (2 / (1 + ‖y‖ ^ 2)) ^ (-2 : ℤ) = Yamabe.bubble 1 0 y ^ 2 := by
  have hlam : 0 < 2 / (1 + ‖y‖ ^ 2) := by positivity
  have hsq := Yamabe.bubble_sq (E := EuclideanSpace ℝ (Fin n))
    (by rw [finrank_euclideanSpace_fin]; omega) zero_le_one (0 : EuclideanSpace ℝ (Fin n)) y
  rw [finrank_euclideanSpace_fin] at hsq; simp only [mul_one, one_pow, sub_zero] at hsq
  rw [hsq, zpow_neg, zpow_two, ← sq,
    show (2 / (1 + ‖y‖ ^ 2)) ^ n = (2 / (1 + ‖y‖ ^ 2)) ^ (n - 2) * (2 / (1 + ‖y‖ ^ 2)) ^ 2 by
      rw [← pow_add, Nat.sub_add_cancel (by omega)],
    mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hlam.ne'), mul_one]

/-- Integrability of `‖fderiv (Yamabe.bubble 1 0)‖²` on `ℝⁿ` for `n > 2`. -/
private theorem integrable_norm_fderiv_bubble_sq_euclid (hn : 2 < n) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖fderiv ℝ (Yamabe.bubble (E := EuclideanSpace ℝ (Fin n)) 1 0) y‖ ^ 2) := by
  simpa [finrank_euclideanSpace_fin] using
    Yamabe.integrable_norm_fderiv_bubble_sq (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (by rw [finrank_euclideanSpace_fin]; exact hn) one_pos (0 : EuclideanSpace ℝ (Fin n))

/-- `R⁻¹ • y → 0` as `R → ∞`. -/
private theorem tendsto_inv_smul_zero (y : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun R : ℝ ↦ R⁻¹ • y) atTop (𝓝 0) := by
  simpa only [zero_smul] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const y

section ConformalEnergy

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Conformal weak-Laplacian identity on the round sphere.** For `n > 2`, a `C¹` function
`u : Sⁿ → ℝ`, and a compactly supported `C¹` function `ψ : ℝⁿ → ℝ`, let
`φ = stereoPullbackDivBubble v ψ` (so `φ (Φ y) = ψ y / U y` and `φ v = 0`). Then
`∫_{ℝⁿ} ⟪∇(U · (u ∘ Φ)), ∇ψ⟫ dy = ∫_{Sⁿ} (⟪∇u, ∇φ⟫ + (n(n-2)/4) u φ) dV_{Sⁿ}`. -/
theorem integral_inner_gradient_bubble_mul_eq (hn : 2 < n) (v : sphere (0 : E) 1)
    {u : sphere (0 : E) 1 → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 1 u)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∫ y, ⟪∇ (fun z ↦ Yamabe.bubble 1 0 z * u (equatorialStereoInv n v z)) y, ∇ ψ y⟫_ℝ =
      ∫ x, (⟪Manifold.mgradient (𝓡 n) u x,
          Manifold.mgradient (𝓡 n) (stereoPullbackDivBubble v ψ) x⟫_ℝ +
        ((n : ℝ) * (n - 2) / 4) * u x * stereoPullbackDivBubble v ψ x)
        ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
  let U : EuclideanSpace ℝ (Fin n) → ℝ := Yamabe.bubble 1 0
  let Φ := equatorialStereoInv n v
  let φ := stereoPullbackDivBubble v ψ
  let u' : EuclideanSpace ℝ (Fin n) → ℝ := u ∘ Φ
  let φ' : EuclideanSpace ℝ (Fin n) → ℝ := φ ∘ Φ
  have hU_smooth : ContDiff ℝ 2 U := Yamabe.contDiff_bubble 1 0
  have hU_c1 : ContDiff ℝ 1 U := hU_smooth.of_le (by norm_num)
  have hu'_c1 : ContDiff ℝ 1 u' :=
    (hu.comp ((contMDiff_equatorialStereoInv n v).of_le le_top)).contDiff
  have hφ_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 φ := contMDiff_stereoPullbackDivBubble v hψ hψc
  have hφ'_c1 : ContDiff ℝ 1 φ' :=
    (hφ_c1.comp ((contMDiff_equatorialStereoInv n v).of_le le_top)).contDiff
  have hψ_eq : ψ = fun z ↦ U z * φ' z := funext fun z ↦ by
    simp only [φ', Function.comp_apply, φ, Φ, stereoPullbackDivBubble_equatorialStereoInv, U]
    exact (mul_div_cancel₀ (ψ z) (Yamabe.bubble_pos one_pos 0 z).ne').symm
  have hpt (y : EuclideanSpace ℝ (Fin n)) :
      ⟪∇ (fun z ↦ U z * u' z) y, ∇ ψ y⟫_ℝ =
        U y ^ 2 * ⟪∇ u' y, ∇ φ' y⟫_ℝ + ⟪∇ U y, ∇ (fun z ↦ U z * u' z * φ' z) y⟫_ℝ := by
    rw [hψ_eq]
    exact inner_gradient_mul_bubble_eq (hU_c1.differentiable one_ne_zero y)
      (hu'_c1.differentiable one_ne_zero y) (hφ'_c1.differentiable one_ne_zero y)
  have hφ'_cs : HasCompactSupport φ' := hψc.mono' fun y hy ↦ subset_tsupport ψ fun hψ0 ↦ hy (by
    simp only [φ', Function.comp_apply, φ, Φ, stereoPullbackDivBubble_equatorialStereoInv,
      hψ0, zero_div])
  have hprod_cs : HasCompactSupport (fun z ↦ U z * u' z * φ' z) := by
    rw [show (fun z ↦ U z * u' z * φ' z) = fun z ↦ u' z * ψ z from funext fun z ↦ by
      rw [hψ_eq]; ring]
    exact hψc.mul_left
  have hint1 : Integrable (fun y ↦ U y ^ 2 * ⟪∇ u' y, ∇ φ' y⟫_ℝ) :=
    ((hU_smooth.continuous.pow 2).mul ((hu'_c1.continuous_gradient one_ne_zero).inner
      (hφ'_c1.continuous_gradient one_ne_zero))).integrable_of_hasCompactSupport
      ((hφ'_cs.gradient.mono' fun _ hy ↦ subset_tsupport _ fun h0 ↦ hy (by simp [h0])).mul_left)
  have hprod_c1 : ContDiff ℝ 1 (fun z ↦ U z * u' z * φ' z) := (hU_c1.mul hu'_c1).mul hφ'_c1
  have hint2 : Integrable (fun y ↦ ⟪∇ U y, ∇ (fun z ↦ U z * u' z * φ' z) y⟫_ℝ) :=
    ((hU_c1.continuous_gradient one_ne_zero).inner
      (hprod_c1.continuous_gradient one_ne_zero)).integrable_of_hasCompactSupport
      (hprod_cs.gradient.mono' fun _ hy ↦ subset_tsupport _ fun h0 ↦ hy (by simp [h0]))
  have h_ibp : ∫ y, ⟪∇ U y, ∇ (fun z ↦ U z * u' z * φ' z) y⟫_ℝ =
      ∫ y, (2 / (1 + ‖y‖ ^ 2)) ^ n * (((n : ℝ) * (n - 2) / 4) * u' y * φ' y) := by
    rw [integral_inner_gradient_eq_neg_integral_mul_laplacian hU_smooth hprod_c1 hprod_cs,
      ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hlap := Yamabe.laplacian_bubble (E := EuclideanSpace ℝ (Fin n)) one_pos 0 y
    rw [finrank_euclideanSpace_fin] at hlap
    have hpow : U y * U y ^ (Yamabe.criticalExponent n - 1) = (2 / (1 + ‖y‖ ^ 2)) ^ n := by
      have hpos := Yamabe.bubble_pos (E := EuclideanSpace ℝ (Fin n)) one_pos 0 y
      rw [← Real.rpow_one_add' hpos.le (by linarith [Yamabe.criticalExponent_pos hn]),
        show (1 : ℝ) + (Yamabe.criticalExponent n - 1) = Yamabe.criticalExponent n by ring]
      simpa [finrank_euclideanSpace_fin, U] using
        Yamabe.bubble_rpow_criticalExponent (E := EuclideanSpace ℝ (Fin n))
          (by rw [finrank_euclideanSpace_fin]; omega) one_pos (0 : EuclideanSpace ℝ (Fin n)) y
    change -(U y * u' y * φ' y * Laplacian.laplacian U y) = _
    rw [hlap, show -(U y * u' y * φ' y * (-((n : ℝ) * (n - 2) / 4) *
        U y ^ (Yamabe.criticalExponent n - 1))) =
      (U y * U y ^ (Yamabe.criticalExponent n - 1)) *
        (((n : ℝ) * (n - 2) / 4) * u' y * φ' y) by ring, hpow]
  have hint3 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (2 / (1 + ‖y‖ ^ 2)) ^ n * (((n : ℝ) * (n - 2) / 4) * u' y * φ' y)) :=
    (continuous_conformal_weight.mul ((continuous_const.mul hu'_c1.continuous).mul
      hφ'_c1.continuous)).integrable_of_hasCompactSupport hφ'_cs.mul_left.mul_left
  change ∫ y, ⟪∇ (fun z ↦ U z * u' z) y, ∇ ψ y⟫_ℝ = _
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add hint1 hint2, h_ibp,
    integral_comp_equatorialStereoInv (by omega) v, ← integral_add hint1 hint3]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [inner_mgradient_equatorialStereoInv v (hu.mdifferentiable one_ne_zero _)
    (hφ_c1.mdifferentiable one_ne_zero _), mul_add,
    ← mul_assoc ((2 / (1 + ‖y‖ ^ 2)) ^ n) ((2 / (1 + ‖y‖ ^ 2)) ^ (-2 : ℤ)),
    conformal_weight_mul_zpow_neg_two hn y]
  dsimp only [U, u', φ', Φ, φ, Function.comp_apply]

/-- Outside `ball 0 r`, the standard bubble is controlled by `‖y‖ * ‖fderiv U y‖`. -/
private theorem bubble_one_zero_le_mul_norm_fderiv (hn : 2 < n)
    {r : ℝ} (hr : 0 < r) {y : EuclideanSpace ℝ (Fin n)} (hy : r ≤ ‖y‖) :
    Yamabe.bubble 1 0 y ≤
      ((1 + r ^ 2) / (r ^ 2 * ((n : ℝ) - 2))) * ‖y‖ * ‖fderiv ℝ (Yamabe.bubble 1 0) y‖ := by
  have hd : 0 < (n : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast hn)
  have hnorm := Yamabe.norm_fderiv_bubble (E := EuclideanSpace ℝ (Fin n)) one_pos 0 y
  rw [finrank_euclideanSpace_fin, sub_zero, one_pow, abs_of_pos hd] at hnorm
  have h1 : 1 + ‖y‖ ^ 2 ≤ ((1 + r ^ 2) / r ^ 2) * ‖y‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hr)]
    nlinarith [(sq_le_sq₀ hr.le (norm_nonneg y)).mpr hy]
  have hr2 : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
  rw [hnorm, show (1 + r ^ 2) / (r ^ 2 * ((n : ℝ) - 2)) * ‖y‖ *
        (((n : ℝ) - 2) * Yamabe.bubble 1 0 y * ‖y‖ / (1 + ‖y‖ ^ 2)) =
      Yamabe.bubble 1 0 y * (((1 + r ^ 2) / r ^ 2) * ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2) by field_simp,
    le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left h1 (Yamabe.bubble_pos one_pos 0 y).le

/-- Uniform domination of `‖fderiv (χ(R⁻¹ • ·)) y‖ * U y` by `K * ‖fderiv U y‖` for `R ≥ 1`. -/
private theorem exists_bound_fderiv_cutoff_mul_bubble (hn : 2 < n)
    (χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ y : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (fun z ↦ χ (R⁻¹ • z)) y‖ * Yamabe.bubble 1 0 y ≤
        K * ‖fderiv ℝ (Yamabe.bubble 1 0) y‖ := by
  obtain ⟨C, hC⟩ := (continuous_norm.mul
    ((χ.contDiff : ContDiff ℝ ∞ χ).continuous_fderiv
      (by simp)).norm).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ).norm.mul_left
  have hC0 : 0 ≤ C := by simpa using hC 0
  let A : ℝ := (1 + χ.rIn ^ 2) / (χ.rIn ^ 2 * ((n : ℝ) - 2))
  have hA : 0 ≤ A := by
    have : 0 < (n : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast hn); have := χ.rIn_pos; positivity
  refine ⟨C * A, mul_nonneg hC0 hA, fun {R} hR y ↦ ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  by_cases hy : χ.rIn ≤ ‖y‖
  · have hfd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ χ (R⁻¹ • z)) y =
        R⁻¹ • fderiv ℝ (χ : EuclideanSpace ℝ (Fin n) → ℝ) (R⁻¹ • y) := by
      have hc := fderiv_comp y ((χ.contDiff : ContDiff ℝ ∞ χ).differentiable (by simp) _)
        (differentiable_id.const_smul R⁻¹).differentiableAt
      rw [fderiv_const_smul (differentiable_id y), fderiv_id] at hc
      simpa only [Function.comp_def, Pi.smul_apply, id_eq,
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] using hc
    have hs : ‖fderiv ℝ (fun z ↦ χ (R⁻¹ • z)) y‖ * ‖y‖ ≤ C := by
      rw [hfd, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR0.le)]
      have h1 := (Real.le_norm_self _).trans (hC (R⁻¹ • y))
      simp only [Pi.mul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR0.le)] at h1
      linarith
    calc ‖fderiv ℝ (fun z ↦ χ (R⁻¹ • z)) y‖ * Yamabe.bubble 1 0 y
        ≤ ‖fderiv ℝ (fun z ↦ χ (R⁻¹ • z)) y‖ * (A * ‖y‖ * ‖fderiv ℝ (Yamabe.bubble 1 0) y‖) :=
          mul_le_mul_of_nonneg_left (bubble_one_zero_le_mul_norm_fderiv hn χ.rIn_pos hy)
            (norm_nonneg _)
      _ = (‖fderiv ℝ (fun z ↦ χ (R⁻¹ • z)) y‖ * ‖y‖) * A * ‖fderiv ℝ (Yamabe.bubble 1 0) y‖ := by
          ring
      _ ≤ C * A * ‖fderiv ℝ (Yamabe.bubble 1 0) y‖ := by gcongr
  · have hball : R⁻¹ • y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) χ.rIn := by
      simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR0.le)]
      exact (mul_le_of_le_one_left (norm_nonneg y) (inv_le_one_of_one_le₀ hR)).trans_lt
        (lt_of_not_ge hy)
    have hev : (fun z : EuclideanSpace ℝ (Fin n) ↦ χ (R⁻¹ • z)) =ᶠ[𝓝 y] 1 :=
      (continuous_const_smul R⁻¹).continuousAt.eventually (χ.eventuallyEq_one_of_mem_ball hball)
    rw [show fderiv ℝ (fun z ↦ χ (R⁻¹ • z)) y = 0 by simpa using hev.fderiv_eq (𝕜 := ℝ),
      norm_zero, zero_mul]
    exact mul_nonneg (mul_nonneg hC0 hA) (norm_nonneg _)

/-- Integrability of `U^{pₙ} = (2 / (1 + ‖y‖²))ⁿ` on `ℝⁿ` for `n > 2`. -/
private theorem integrable_bubble_rpow_euclid (hn : 2 < n) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      Yamabe.bubble (E := EuclideanSpace ℝ (Fin n)) 1 0 y ^ Yamabe.criticalExponent n) := by
  simpa [finrank_euclideanSpace_fin] using
    Yamabe.integrable_bubble_rpow_criticalExponent (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (by rw [finrank_euclideanSpace_fin]; omega)
      (by rw [finrank_euclideanSpace_fin]; omega) one_pos (0 : EuclideanSpace ℝ (Fin n))

/-- **Cutoff convergence for the critical `L^{pₙ}` norm** under equatorial stereographic pullback:
`∫_{ℝⁿ} |χ(R⁻¹ • y) U(y) u(Φ y)|^{pₙ} dy → ∫_{Sⁿ} |u|^{pₙ} dV_{Sⁿ}` as `R → ∞`. -/
theorem tendsto_integral_abs_rpow_cutoff_bubble_mul (hn : 2 < n) (v : sphere (0 : E) 1)
    (χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    {u : sphere (0 : E) 1 → ℝ} (hu : Continuous u) :
    Tendsto (fun R : ℝ ↦ ∫ y, |χ (R⁻¹ • y) * Yamabe.bubble 1 0 y * u (equatorialStereoInv n v y)| ^
        Yamabe.criticalExponent n)
      atTop (𝓝 (∫ x, |u x| ^ Yamabe.criticalExponent n
        ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1))) := by
  set p := Yamabe.criticalExponent n
  have hp : 0 < p := Yamabe.criticalExponent_pos hn
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM v (mem_univ v))
  rw [integral_comp_equatorialStereoInv (by omega) v,
    show (fun y : EuclideanSpace ℝ (Fin n) ↦
        (2 / (1 + ‖y‖ ^ 2)) ^ n * |u (equatorialStereoInv n v y)| ^ p) =
      fun y ↦ |Yamabe.bubble 1 0 y * u (equatorialStereoInv n v y)| ^ p from funext fun y ↦ by
    have hUpos := Yamabe.bubble_pos (E := EuclideanSpace ℝ (Fin n)) one_pos 0 y
    have hpow : Yamabe.bubble (E := EuclideanSpace ℝ (Fin n)) 1 0 y ^ p =
        (2 / (1 + ‖y‖ ^ 2)) ^ n := by
      simpa [finrank_euclideanSpace_fin] using
        Yamabe.bubble_rpow_criticalExponent (E := EuclideanSpace ℝ (Fin n))
          (by rw [finrank_euclideanSpace_fin]; omega) one_pos (0 : EuclideanSpace ℝ (Fin n)) y
    rw [abs_mul, abs_of_pos hUpos, Real.mul_rpow hUpos.le (abs_nonneg _), hpow]]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ M ^ p * Yamabe.bubble 1 0 y ^ p) ?_ ?_ ((integrable_bubble_rpow_euclid hn).const_mul _)
    ?_
  · exact Filter.Eventually.of_forall fun R ↦
      ((((χ.continuous.comp (continuous_const_smul R⁻¹)).mul
        (Yamabe.contDiff_bubble (m := 0) 1 0).continuous).mul
        (hu.comp (continuous_equatorialStereoInv n v))).abs.rpow_const
          fun _ ↦ Or.inr hp.le).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun R ↦ Filter.Eventually.of_forall fun y ↦ ?_
    have hUpos := Yamabe.bubble_pos (E := EuclideanSpace ℝ (Fin n)) one_pos 0 y
    have hχ0 : 0 ≤ χ (R⁻¹ • y) := χ.nonneg
    have hχ1 : χ (R⁻¹ • y) ≤ 1 := χ.le_one
    have huM : |u (equatorialStereoInv n v y)| ≤ M := by
      simpa [Real.norm_eq_abs] using hM _ (mem_univ _)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_mul, abs_mul,
      abs_of_nonneg hχ0, abs_of_pos hUpos, ← Real.mul_rpow hM0 hUpos.le]
    have hle : χ (R⁻¹ • y) * Yamabe.bubble 1 0 y * |u (equatorialStereoInv n v y)| ≤
        1 * Yamabe.bubble 1 0 y * M := by gcongr
    exact Real.rpow_le_rpow (by positivity) (by linarith) hp.le
  · refine Filter.Eventually.of_forall fun y ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_inv_smul_zero y).eventually
      (ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) χ.rIn_pos)] with R hR
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hR), one_mul]

/-- The squared conformal gradient `U² ‖∇(u ∘ Φ)‖²` is integrable on `ℝⁿ` for `C¹` `u : Sⁿ → ℝ`. -/
private theorem integrable_bubble_sq_mul_norm_gradient_sq (hn : 2 < n) (v : sphere (0 : E) 1)
    {u : sphere (0 : E) 1 → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 1 u) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      Yamabe.bubble 1 0 y ^ 2 * ‖∇ (u ∘ equatorialStereoInv n v) y‖ ^ 2) := by
  have hs : Integrable (fun x ↦ ‖Manifold.mgradient (𝓡 n) u x‖ ^ 2)
      (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
    (Manifold.continuous_norm_sq_mgradient hu).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← map_withDensity_equatorialStereoInv n (by omega) v] at hs
  refine ((integrable_withDensity_iff measurable_ofReal_conformal_weight
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp
      ((measurableEmbedding_equatorialStereoInv n v).integrable_map_iff.mp hs)).congr
    (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal (by positivity),
    norm_mgradient_equatorialStereoInv_sq v (hu.mdifferentiable one_ne_zero _),
    mul_comm ((2 / (1 + ‖y‖ ^ 2)) ^ (-2 : ℤ) * _), ← mul_assoc,
    conformal_weight_mul_zpow_neg_two hn y, norm_gradient_eq_norm_fderiv]

/-- Cutoff energy convergence to both the Euclidean and spherical conformal energies. -/
private theorem tendsto_conformal_cutoff_aux (hn : 2 < n) (v : sphere (0 : E) 1)
    (χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    {u : sphere (0 : E) 1 → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 1 u) :
    Tendsto (fun R : ℝ ↦ ∫ y, ‖fderiv ℝ (fun z ↦ χ (R⁻¹ • z) * Yamabe.bubble 1 0 z *
        u (equatorialStereoInv n v z)) y‖ ^ 2) atTop
      (𝓝 (∫ y, ‖fderiv ℝ (fun z ↦ Yamabe.bubble 1 0 z *
        u (equatorialStereoInv n v z)) y‖ ^ 2)) ∧
    Tendsto (fun R : ℝ ↦ ∫ y, ‖fderiv ℝ (fun z ↦ χ (R⁻¹ • z) * Yamabe.bubble 1 0 z *
        u (equatorialStereoInv n v z)) y‖ ^ 2) atTop
      (𝓝 (∫ x, (‖Manifold.mgradient (𝓡 n) u x‖ ^ 2 + ((n : ℝ) * (n - 2) / 4) * u x ^ 2)
        ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1))) := by
  let U : EuclideanSpace ℝ (Fin n) → ℝ := Yamabe.bubble 1 0
  let Φ := equatorialStereoInv n v
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ U z * u (Φ z)
  let wR : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun R z ↦ χ (R⁻¹ • z) * U z * u (Φ z)
  have hU_c1 : ContDiff ℝ 1 U := Yamabe.contDiff_bubble 1 0
  have hu'_c1 : ContDiff ℝ 1 (u ∘ Φ) :=
    (hu.comp ((contMDiff_equatorialStereoInv n v).of_le le_top)).contDiff
  have hw_c1 : ContDiff ℝ 1 w := hU_c1.mul hu'_c1
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM v (mem_univ v))
  obtain ⟨K, _, hK⟩ := exists_bound_fderiv_cutoff_mul_bubble hn χ
  have hdw_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖fderiv ℝ w y‖ ^ 2) := by
    refine (((integrable_bubble_sq_mul_norm_gradient_sq hn v hu).const_mul 2).add
        (((integrable_norm_fderiv_bubble_sq_euclid hn).const_mul (M ^ 2)).const_mul 2)).mono'
      ((hw_c1.continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hfd : fderiv ℝ w y = U y • fderiv ℝ (u ∘ Φ) y + u (Φ y) • fderiv ℝ U y :=
      fderiv_mul (hU_c1.differentiable one_ne_zero y) (hu'_c1.differentiable one_ne_zero y)
    have htri : ‖fderiv ℝ w y‖ ≤ U y * ‖∇ (u ∘ Φ) y‖ + M * ‖fderiv ℝ U y‖ := by
      rw [hfd]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (Yamabe.bubble_pos one_pos 0 y).le,
          norm_gradient_eq_norm_fderiv]
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hM _ (mem_univ _))
          (norm_nonneg _)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    simp only [Pi.add_apply]; nlinarith [sq_nonneg (U y * ‖∇ (u ∘ Φ) y‖ - M * ‖fderiv ℝ U y‖)]
  have hwR_eq (R : ℝ) : wR R = fun z ↦ χ (R⁻¹ • z) * w z := funext fun z ↦ mul_assoc _ _ _
  have hχR_c1 (R : ℝ) : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) ↦ χ (R⁻¹ • z)) :=
    ((χ.contDiff : ContDiff ℝ ∞ χ).of_le (by simp)).comp (contDiff_const_smul R⁻¹)
  have hbound_wR {R : ℝ} (hR : 1 ≤ R) (y : EuclideanSpace ℝ (Fin n)) :
      ‖fderiv ℝ (wR R) y‖ ≤ ‖fderiv ℝ w y‖ + M * K * ‖fderiv ℝ U y‖ := by
    rw [hwR_eq R, show (fun z ↦ χ (R⁻¹ • z) * w z) = (fun z ↦ χ (R⁻¹ • z)) * w from rfl,
      fderiv_mul ((hχR_c1 R).differentiable one_ne_zero y) (hw_c1.differentiable one_ne_zero y)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Yamabe.bubble_pos one_pos 0 y)]
      have h1 := mul_le_mul (by simpa [Real.norm_eq_abs] using hM (Φ y) (mem_univ _)) (hK hR y)
        (mul_nonneg (norm_nonneg _) (Yamabe.bubble_pos one_pos 0 y).le) hM0
      linarith
  have hev_wR (y : EuclideanSpace ℝ (Fin n)) :
      ∀ᶠ R : ℝ in atTop, fderiv ℝ (wR R) y = fderiv ℝ w y := by
    filter_upwards [(tendsto_inv_smul_zero y).eventually
      (ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) χ.rIn_pos)] with R hR
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [(continuous_const_smul R⁻¹).continuousAt.eventually
      (χ.eventuallyEq_one_of_mem_ball hR)] with z hz
    simp only [wR, w, Pi.one_apply] at hz ⊢; rw [hz, one_mul]
  have hstep1 : Tendsto (fun R : ℝ ↦ ∫ y, ‖fderiv ℝ (wR R) y‖ ^ 2) atTop
      (𝓝 (∫ y, ‖fderiv ℝ w y‖ ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ 2 * ‖fderiv ℝ w y‖ ^ 2 + 2 * ((M * K) ^ 2 * ‖fderiv ℝ U y‖ ^ 2)) ?_ ?_
      ((hdw_int.const_mul 2).add
        (((integrable_norm_fderiv_bubble_sq_euclid hn).const_mul ((M * K) ^ 2)).const_mul 2)) ?_
    · exact Filter.Eventually.of_forall fun R ↦ by
        rw [hwR_eq R]; exact ((((hχR_c1 R).mul hw_c1).continuous_fderiv
          one_ne_zero).norm.pow 2).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      refine Filter.Eventually.of_forall fun y ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hbound_wR hR y) 2
      nlinarith [sq_nonneg (‖fderiv ℝ w y‖ - M * K * ‖fderiv ℝ U y‖)]
    · exact Filter.Eventually.of_forall fun y ↦ tendsto_const_nhds.congr'
        ((hev_wR y).mono fun _ hR ↦ by dsimp only; rw [hR])
  have hstep2 : Tendsto (fun R : ℝ ↦ ∫ y, ⟪∇ w y, ∇ (wR R) y⟫_ℝ) atTop
      (𝓝 (∫ y, ‖fderiv ℝ w y‖ ^ 2)) := by
    rw [show (∫ y, ‖fderiv ℝ w y‖ ^ 2) = ∫ y, ⟪∇ w y, ∇ w y⟫_ℝ from
      integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        simp only [real_inner_self_eq_norm_sq, norm_gradient_eq_norm_fderiv])]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ 2 * ‖fderiv ℝ w y‖ ^ 2 + (M * K) ^ 2 * ‖fderiv ℝ U y‖ ^ 2) ?_ ?_
      ((hdw_int.const_mul 2).add
        ((integrable_norm_fderiv_bubble_sq_euclid hn).const_mul ((M * K) ^ 2))) ?_
    · exact Filter.Eventually.of_forall fun R ↦ by
        rw [hwR_eq R]; exact ((hw_c1.continuous_gradient one_ne_zero).inner
          (((hχR_c1 R).mul hw_c1).continuous_gradient one_ne_zero)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      refine Filter.Eventually.of_forall fun y ↦ ?_
      have hcs : |⟪∇ w y, ∇ (wR R) y⟫_ℝ| ≤ ‖fderiv ℝ w y‖ * ‖fderiv ℝ (wR R) y‖ := by
        simpa only [norm_gradient_eq_norm_fderiv] using abs_real_inner_le_norm (∇ w y) (∇ (wR R) y)
      rw [Real.norm_eq_abs]
      nlinarith [mul_le_mul_of_nonneg_left (hbound_wR hR y) (norm_nonneg (fderiv ℝ w y)),
        sq_nonneg (‖fderiv ℝ w y‖ - M * K * ‖fderiv ℝ U y‖)]
    · exact Filter.Eventually.of_forall fun y ↦ tendsto_const_nhds.congr'
        ((hev_wR y).mono fun _ hR ↦ by dsimp only; rw [gradient, gradient, hR])
  have hUp_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ (2 / (1 + ‖y‖ ^ 2)) ^ n) :=
    (integrable_bubble_rpow_euclid hn).congr (Filter.Eventually.of_forall fun y ↦ by
      simpa [finrank_euclideanSpace_fin] using
        Yamabe.bubble_rpow_criticalExponent (E := EuclideanSpace ℝ (Fin n))
          (by rw [finrank_euclideanSpace_fin]; omega) one_pos (0 : EuclideanSpace ℝ (Fin n)) y)
  have hstep3 : Tendsto (fun R : ℝ ↦ ∫ y, ⟪∇ w y, ∇ (wR R) y⟫_ℝ) atTop
      (𝓝 (∫ x, (‖Manifold.mgradient (𝓡 n) u x‖ ^ 2 + ((n : ℝ) * (n - 2) / 4) * u x ^ 2)
        ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1))) := by
    have hev_eq : ∀ᶠ R : ℝ in atTop, ∫ y, ⟪∇ w y, ∇ (wR R) y⟫_ℝ =
        ∫ y, (U y ^ 2 * ⟪∇ (u ∘ Φ) y, ∇ (fun z ↦ χ (R⁻¹ • z) * u (Φ z)) y⟫_ℝ +
          (2 / (1 + ‖y‖ ^ 2)) ^ n * (((n : ℝ) * (n - 2) / 4) * χ (R⁻¹ • y) * u (Φ y) ^ 2)) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hwR_c1 : ContDiff ℝ 1 (wR R) := hwR_eq R ▸ (hχR_c1 R).mul hw_c1
      have hwR_cs : HasCompactSupport (wR R) := hwR_eq R ▸ (χ.hasCompactSupport.comp_smul
        (inv_ne_zero (lt_of_lt_of_le one_pos hR).ne')).mul_right
      rw [integral_inner_gradient_bubble_mul_eq hn v hu hwR_c1 hwR_cs,
        integral_comp_equatorialStereoInv (by omega) v]
      have hφ_c1 := contMDiff_stereoPullbackDivBubble v hwR_c1 hwR_cs
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      have hφ_comp : stereoPullbackDivBubble v (wR R) ∘ Φ = fun z ↦ χ (R⁻¹ • z) * u (Φ z) :=
        funext fun z ↦ by
          simp only [Function.comp_apply, Φ, stereoPullbackDivBubble_equatorialStereoInv, wR, U]
          have hUp := (Yamabe.bubble_pos (E := EuclideanSpace ℝ (Fin n)) one_pos 0 z).ne'
          field_simp
      dsimp only
      rw [inner_mgradient_equatorialStereoInv v (hu.mdifferentiable one_ne_zero _)
        (hφ_c1.mdifferentiable one_ne_zero _), hφ_comp, stereoPullbackDivBubble_equatorialStereoInv,
        mul_add, ← mul_assoc, conformal_weight_mul_zpow_neg_two hn y]
      have hUp := (Yamabe.bubble_pos (E := EuclideanSpace ℝ (Fin n)) one_pos 0 y).ne'
      rw [show wR R y / U y = χ (R⁻¹ • y) * u (Φ y) by dsimp only [wR, U]; field_simp]; ring
    refine Tendsto.congr' (hev_eq.mono fun _ h ↦ h.symm) ?_
    rw [integral_comp_equatorialStereoInv (by omega) v,
      show (fun y : EuclideanSpace ℝ (Fin n) ↦ (2 / (1 + ‖y‖ ^ 2)) ^ n *
            (‖Manifold.mgradient (𝓡 n) u (Φ y)‖ ^ 2 + ((n : ℝ) * (n - 2) / 4) * u (Φ y) ^ 2)) =
          fun y ↦ U y ^ 2 * ⟪∇ (u ∘ Φ) y, ∇ (u ∘ Φ) y⟫_ℝ +
            (2 / (1 + ‖y‖ ^ 2)) ^ n * (((n : ℝ) * (n - 2) / 4) * u (Φ y) ^ 2) from funext fun y ↦ by
        rw [mul_add, norm_mgradient_equatorialStereoInv_sq v (hu.mdifferentiable one_ne_zero _),
          ← mul_assoc, conformal_weight_mul_zpow_neg_two hn y,
          real_inner_self_eq_norm_sq, norm_gradient_eq_norm_fderiv]]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ 2 * (U y ^ 2 * ‖∇ (u ∘ Φ) y‖ ^ 2) + (M * K) ^ 2 * ‖fderiv ℝ U y‖ ^ 2 +
        ((n : ℝ) * (n - 2) / 4) * M ^ 2 * (2 / (1 + ‖y‖ ^ 2)) ^ n) ?_ ?_
      ((((integrable_bubble_sq_mul_norm_gradient_sq hn v hu).const_mul 2).add
        ((integrable_norm_fderiv_bubble_sq_euclid hn).const_mul ((M * K) ^ 2))).add
        (hUp_int.const_mul (((n : ℝ) * (n - 2) / 4) * M ^ 2))) ?_
    · exact Filter.Eventually.of_forall fun R ↦
        (((hU_c1.continuous.pow 2).mul ((hu'_c1.continuous_gradient one_ne_zero).inner
          (((hχR_c1 R).mul hu'_c1).continuous_gradient one_ne_zero))).add
          (continuous_conformal_weight.mul
            ((continuous_const.mul (χ.continuous.comp (continuous_const_smul R⁻¹))).mul
              (hu'_c1.continuous.pow 2)))).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      refine Filter.Eventually.of_forall fun y ↦ ?_
      have hgprod : ∇ (fun z ↦ χ (R⁻¹ • z) * u (Φ z)) y =
          χ (R⁻¹ • y) • ∇ (u ∘ Φ) y + u (Φ y) • ∇ (fun z ↦ χ (R⁻¹ • z)) y :=
        gradient_mul ((hχR_c1 R).differentiable one_ne_zero y) (hu'_c1.differentiable one_ne_zero y)
      have huM : |u (Φ y)| ≤ M := by simpa [Real.norm_eq_abs] using hM _ (mem_univ _)
      have hUpos := Yamabe.bubble_pos (E := EuclideanSpace ℝ (Fin n)) one_pos 0 y
      have hn_coeff : 0 ≤ (n : ℝ) * (n - 2) / 4 := by
        have h2n : (2 : ℝ) < n := by exact_mod_cast hn
        nlinarith
      have hterm1 : |U y ^ 2 * ⟪∇ (u ∘ Φ) y, ∇ (fun z ↦ χ (R⁻¹ • z) * u (Φ z)) y⟫_ℝ| ≤
          2 * (U y ^ 2 * ‖∇ (u ∘ Φ) y‖ ^ 2) + (M * K) ^ 2 * ‖fderiv ℝ U y‖ ^ 2 := by
        rw [hgprod, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, mul_add, two_mul, add_assoc]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_of_nonneg (by have := χ.nonneg (x := R⁻¹ • y); positivity)]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) χ.le_one)
            (sq_nonneg _)
        · have hcs := abs_real_inner_le_norm (∇ (u ∘ Φ) y) (∇ (fun z ↦ χ (R⁻¹ • z)) y)
          rw [norm_gradient_eq_norm_fderiv (f := fun z ↦ χ (R⁻¹ • z))] at hcs
          have h1 : |U y ^ 2 * (u (Φ y) * ⟪∇ (u ∘ Φ) y, ∇ (fun z ↦ χ (R⁻¹ • z)) y⟫_ℝ)| ≤
              (U y * ‖∇ (u ∘ Φ) y‖) * (M * K * ‖fderiv ℝ U y‖) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
            have ha : U y ^ 2 * (|u (Φ y)| * |⟪∇ (u ∘ Φ) y, ∇ (fun z ↦ χ (R⁻¹ • z)) y⟫_ℝ|) ≤
                U y ^ 2 * (M * (‖∇ (u ∘ Φ) y‖ * ‖fderiv ℝ (fun z ↦ χ (R⁻¹ • z)) y‖)) := by gcongr
            have hb : (U y * ‖∇ (u ∘ Φ) y‖) * (M * (‖fderiv ℝ (fun z ↦ χ (R⁻¹ • z)) y‖ * U y)) ≤
                (U y * ‖∇ (u ∘ Φ) y‖) * (M * (K * ‖fderiv ℝ U y‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK hR y) hM0) (by positivity)
            linarith
          nlinarith [sq_nonneg (U y * ‖∇ (u ∘ Φ) y‖ - M * K * ‖fderiv ℝ U y‖)]
      have hterm2 : |(2 / (1 + ‖y‖ ^ 2)) ^ n *
            (((n : ℝ) * (n - 2) / 4) * χ (R⁻¹ • y) * u (Φ y) ^ 2)| ≤
          ((n : ℝ) * (n - 2) / 4) * M ^ 2 * (2 / (1 + ‖y‖ ^ 2)) ^ n := by
        rw [abs_of_nonneg (by have := χ.nonneg (x := R⁻¹ • y); positivity)]
        have hu2 : u (Φ y) ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) huM 2
        have hle : (2 / (1 + ‖y‖ ^ 2)) ^ n * (((n : ℝ) * (n - 2) / 4) * χ (R⁻¹ • y) * u (Φ y) ^ 2) ≤
            (2 / (1 + ‖y‖ ^ 2)) ^ n * (((n : ℝ) * (n - 2) / 4) * 1 * M ^ 2) := by
          gcongr; exact χ.le_one
        linarith
      rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    · refine Filter.Eventually.of_forall fun y ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_inv_smul_zero y).eventually
        (ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) χ.rIn_pos)] with R hR
      have hev : (fun z ↦ χ (R⁻¹ • z) * u (Φ z)) =ᶠ[𝓝 y] (u ∘ Φ) := by
        filter_upwards [(continuous_const_smul R⁻¹).continuousAt.eventually
          (χ.eventuallyEq_one_of_mem_ball hR)] with z hz
        simp only [Pi.one_apply, Function.comp_apply] at hz ⊢; rw [hz, one_mul]
      rw [gradient, gradient, hev.fderiv_eq, χ.one_of_mem_closedBall (ball_subset_closedBall hR),
        mul_one]
  exact ⟨hstep1, tendsto_nhds_unique hstep2 hstep3 ▸ hstep1⟩

/-- **Cutoff convergence for the conformal Dirichlet energy** on `Sⁿ`: for `n > 2`, `C¹` `u`, and
`χ : ContDiffBump 0`, `∫ ‖fderiv (χ(R⁻¹ • ·) · U · (u ∘ Φ))‖² → ∫ (‖∇u‖² + (n(n-2)/4) u²) dV`. -/
theorem tendsto_integral_norm_fderiv_cutoff_bubble_mul_sq (hn : 2 < n) (v : sphere (0 : E) 1)
    (χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    {u : sphere (0 : E) 1 → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 1 u) :
    Tendsto (fun R : ℝ ↦ ∫ y, ‖fderiv ℝ (fun z ↦ χ (R⁻¹ • z) * Yamabe.bubble 1 0 z *
        u (equatorialStereoInv n v z)) y‖ ^ 2)
      atTop (𝓝 (∫ x, (‖Manifold.mgradient (𝓡 n) u x‖ ^ 2 + ((n : ℝ) * (n - 2) / 4) * u x ^ 2)
        ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1))) :=
  (tendsto_conformal_cutoff_aux hn v χ hu).2

/-- **Global conformal energy identity on the round sphere**: for `n > 2` and `C¹` `u : Sⁿ → ℝ`,
`∫_{ℝⁿ} ‖fderiv (U · (u ∘ Φ))‖² dy = ∫_{Sⁿ} (‖∇u‖² + (n(n-2)/4) u²) dV_{Sⁿ}`. -/
theorem integral_norm_fderiv_bubble_mul_sq_eq (hn : 2 < n) (v : sphere (0 : E) 1)
    {u : sphere (0 : E) 1 → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 1 u) :
    ∫ y, ‖fderiv ℝ (fun z ↦ Yamabe.bubble 1 0 z *
        u (equatorialStereoInv n v z)) y‖ ^ 2 =
      ∫ x, (‖Manifold.mgradient (𝓡 n) u x‖ ^ 2 + ((n : ℝ) * (n - 2) / 4) * u x ^ 2)
        ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, one_pos, one_lt_two⟩
  exact tendsto_nhds_unique (tendsto_conformal_cutoff_aux hn v χ hu).1
    (tendsto_conformal_cutoff_aux hn v χ hu).2

end ConformalEnergy

end TauCeti
