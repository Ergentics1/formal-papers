module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces

import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport
import TauCeti.Topology.Instances.Real.TSupport

/-!
# Gauss--Green Domains and Smooth Neumann Witnesses for Euclidean Balls

This module proves the $n$-dimensional Euclidean ball Gauss--Green divergence theorem for all
$n \ge 2$ via polar coordinates and the one-dimensional Du Bois--Reymond lemma, and combines it
with `TauCeti.PDE.exists_hasCkHolderBoundary_ball` (from
`PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity`) to derive the canonical unit-ball
smooth $C^{2,\theta}$ Neumann domain witness together with its reversed-normal negative witness.

## Main declarations

* `TauCeti.PDE.ballGaussGreenBundle`, `TauCeti.PDE.isGaussGreenBoundaryDomain_ball`: canonical
  $n$-dimensional ball Gauss--Green bundle and $C^1$ divergence theorem for all $n \ge 2$.
* `TauCeti.PDE.unitBallNeumannDomain`, `TauCeti.PDE.isSmoothNeumannDomain_unitBallNeumannDomain`:
  canonical unit-ball smooth $C^{2,\theta}$ Neumann domain witness ($n \ge 2$, $\theta \in (0, 1)$).
* `TauCeti.PDE.unitBallReversedNormalDomain`,
  `TauCeti.PDE.not_isSmoothNeumannDomain_unitBall_neg_normal`: orientation-sharpness counterexample
  showing that reversing the outward normal violates `IsSmoothNeumannDomain`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace TauCeti.PDE

/-! ### $n$-Dimensional Euclidean Ball Gauss--Green Bundle and Divergence Theorem ($n \ge 2$) -/

section BallGaussGreen

/-- Canonical Gauss--Green bundle on $B(x_0, R) \subset \mathbb{R}^n$ equipped with Lebesgue
volume, normalized $(n - 1)$-dimensional Euclidean Hausdorff measure
$\mathcal{H}^{n-1}_{\mathrm{E}} \llcorner \partial B(x_0, R)$, and radial unit normal
$\|x - x_0\|^{-1}(x - x_0)$. -/
noncomputable def ballGaussGreenBundle {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    GaussGreenBundle n where
  interiorSet := ball x₀ R
  boundarySet := frontier (ball x₀ R)
  interiorMeasure := volume
  boundaryMeasure :=
    (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (ball x₀ R))
  outwardNormal := fun x ↦ ‖x - x₀‖⁻¹ • (x - x₀)

/-- Explicit constructor formula for `ballGaussGreenBundle`. -/
theorem ballGaussGreenBundle_def {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    ballGaussGreenBundle x₀ R =
      ⟨ball x₀ R, frontier (ball x₀ R), volume,
        (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (ball x₀ R)),
        fun x ↦ ‖x - x₀‖⁻¹ • (x - x₀)⟩ := by rfl

/-- Interior set of `ballGaussGreenBundle`. -/
@[simp, grind =] theorem ballGaussGreenBundle_interiorSet {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    (ballGaussGreenBundle x₀ R).interiorSet = ball x₀ R := by rfl

/-- Boundary set of `ballGaussGreenBundle`. -/
@[simp, grind =] theorem ballGaussGreenBundle_boundarySet {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    (ballGaussGreenBundle x₀ R).boundarySet = frontier (ball x₀ R) := by rfl

/-- Interior measure of `ballGaussGreenBundle`. -/
@[simp, grind =] theorem ballGaussGreenBundle_interiorMeasure {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    (ballGaussGreenBundle x₀ R).interiorMeasure = volume := by rfl

/-- Boundary surface measure of `ballGaussGreenBundle`. -/
@[simp, grind =] theorem ballGaussGreenBundle_boundaryMeasure {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    (ballGaussGreenBundle x₀ R).boundaryMeasure =
      (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (ball x₀ R)) := by rfl

/-- Outward normal field of `ballGaussGreenBundle`. -/
@[simp, grind =] theorem ballGaussGreenBundle_outwardNormal {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    (ballGaussGreenBundle x₀ R).outwardNormal = fun x ↦ ‖x - x₀‖⁻¹ • (x - x₀) := by rfl

private lemma continuous_fderivDivergence_of_contDiff {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiff ℝ 1 F) :
    Continuous (fderivDivergence F) := by
  rw [fderivDivergence_def]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact ((pj.contDiff.comp hF).continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma integral_fderivDivergence_eq_zero_of_hasCompactSupport {n : ℕ} (hn : 0 < n)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    Integrable (fderivDivergence F) ∧ ∫ x, fderivDivergence F x = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    let e : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
      EuclideanSpace.equiv (Fin (m + 1)) ℝ
    let f : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun u ↦ e (F (e.symm u))
    have hf : ContDiff ℝ 1 f := e.contDiff.comp (hF.comp e.symm.contDiff)
    have hfc : HasCompactSupport f := by
      change HasCompactSupport ((e ∘ F) ∘ e.toHomeomorph.symm)
      exact (hc.comp_left (map_zero e)).comp_homeomorph e.toHomeomorph.symm
    obtain ⟨hfi, hfz⟩ := MeasureTheory.integral_divergence_eq_zero hf hfc
    have hdiv_eq : ∀ u : Fin (m + 1) → ℝ,
        (∑ j : Fin (m + 1), fderiv ℝ f u (Pi.single j 1) j) =
          fderivDivergence F (e.symm u) := by
      intro u; rw [fderivDivergence_apply]
      have hfd : DifferentiableAt ℝ f u := hf.differentiable one_ne_zero u
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      let pj : (Fin (m + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
      have hproj : HasFDerivAt (pj ∘ f) (pj.comp (fderiv ℝ f u)) u :=
        pj.hasFDerivAt.comp u hfd.hasFDerivAt
      let qj : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := EuclideanSpace.proj j
      have hF_j : DifferentiableAt ℝ (qj ∘ F) (e.symm u) :=
        (qj.contDiff.comp hF).differentiable one_ne_zero (e.symm u)
      have hchain : HasFDerivAt (pj ∘ f)
          ((fderiv ℝ (qj ∘ F) (e.symm u)).comp e.symm.toContinuousLinearMap) u :=
        hF_j.hasFDerivAt.comp u e.symm.hasFDerivAt
      have happ := DFunLike.congr_fun (hproj.unique hchain) (Pi.single j 1)
      have hsingle : e.symm (Pi.single j 1) = EuclideanSpace.single j 1 := by ext k; simp [e]
      simpa [pj, qj, Function.comp_def, ContinuousLinearMap.comp_apply, hsingle] using happ
    let me : (Fin (m + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
      MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)
    have hmp : MeasurePreserving me volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).symm
    have hme_eq : ∀ u : Fin (m + 1) → ℝ, me u = e.symm u := fun _ ↦ rfl
    refine ⟨?_, ?_⟩
    · rw [← hmp.integrable_comp_emb me.measurableEmbedding]
      exact hfi.congr (ae_of_all _ fun u ↦ by simp only [Function.comp_apply, hme_eq, hdiv_eq])
    · rw [← hmp.integral_comp me.measurableEmbedding]
      simpa only [Function.comp_def, hme_eq, ← hdiv_eq] using hfz

private lemma fderivDivergence_radial_smul {n : ℕ} {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiff ℝ 1 F)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (fun y ↦ ρ (‖y‖ ^ 2) • F y) x =
      2 * deriv ρ (‖x‖ ^ 2) * ⟪F x, x⟫_ℝ + ρ (‖x‖ ^ 2) * fderivDivergence F x := by
  have hη : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ρ (‖y‖ ^ 2))
      (deriv ρ (‖x‖ ^ 2) • (2 • innerSL ℝ x)) x :=
    (hρ.differentiable (by simp) (‖x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hterm : ∀ j : Fin n,
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ρ (‖y‖ ^ 2) * F y j) x
          (EuclideanSpace.single j 1) =
        2 * deriv ρ (‖x‖ ^ 2) * (x j * F x j) +
          ρ (‖x‖ ^ 2) * fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) := by
    intro j
    let qj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hFj : HasFDerivAt (fun y ↦ F y j) (fderiv ℝ (fun y ↦ F y j) x) x :=
      ((qj.contDiff.comp hF).differentiable one_ne_zero x).hasFDerivAt
    rw [(hη.fun_mul hFj).fderiv]; simp [PiLp.inner_apply, PiLp.single_apply]; ring
  simp only [fderivDivergence_apply, PiLp.smul_apply, smul_eq_mul, hterm, Finset.sum_add_distrib,
    ← Finset.mul_sum, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

private lemma gaussGreen_ball_zero {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiff ℝ 1 F) :
    ∫ x in ball 0 R, fderivDivergence F x =
      ∫ x in sphere 0 R, ⟪F x, ‖x‖⁻¹ • x⟫_ℝ ∂μHE[n - 1] := by
  let En := EuclideanSpace ℝ (Fin n)
  have : Nontrivial En :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let σ := (volume : Measure En).toSphere
  let g : En → ℝ := fderivDivergence F
  have hg_cont : Continuous g := continuous_fderivDivergence_of_contDiff hF
  let f₁ : En → ℝ := fun x ↦ ⟪F x, x⟫_ℝ
  have hf₁_cont : Continuous f₁ := hF.continuous.inner (𝕜 := ℝ) continuous_id
  let Φ : ℝ → ℝ := fun r ↦ r ^ (n - 2) * ∫ θ : sphere (0 : En) 1, f₁ (r • (θ : En)) ∂σ
  let γ₀ : ℝ → ℝ := fun s ↦ s ^ (n - 1) * ∫ θ : sphere (0 : En) 1, g (s • (θ : En)) ∂σ
  let γ : ℝ → ℝ := fun r ↦ γ₀ (max r 0)
  let Ψ : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, γ t
  have hΦ_cont : ContinuousOn Φ (Icc 0 R) :=
    (continuousOn_id.pow (n - 2)).mul (hf₁_cont.continuousOn.integral_toSphere_smul (μ := volume))
  have hγ_cont : Continuous γ := by
    rw [continuous_iff_continuousAt]; intro r
    have hγ₀_B : ContinuousOn γ₀ (Icc 0 (|r| + 1)) :=
      (continuousOn_id.pow (n - 1)).mul (hg_cont.continuousOn.integral_toSphere_smul (μ := volume))
    exact (hγ₀_B.comp (continuous_id.max continuous_const).continuousOn fun s hs ↦
      ⟨le_max_right s 0, max_le hs (by positivity)⟩).continuousAt
        (Iic_mem_nhds (by linarith [le_abs_self r]))
  have hΨ_deriv : ∀ r : ℝ, HasDerivAt Ψ (γ r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right (hγ_cont.intervalIntegrable _ _)
      (hγ_cont.stronglyMeasurableAtFilter _ _) hγ_cont.continuousAt
  have hΨ_cont : Continuous Ψ := Differentiable.continuous fun r ↦ (hΨ_deriv r).differentiableAt
  have hΦ_r : ∀ r : ℝ,
      Φ r = r ^ (n - 1) * ∫ θ : sphere (0 : En) 1, ⟪F (r • (θ : En)), (θ : En)⟫_ℝ ∂σ := fun r ↦ by
    have hc : ∀ θ : sphere (0 : En) 1, f₁ (r • (θ : En)) = r * ⟪F (r • (θ : En)), (θ : En)⟫_ℝ :=
      fun θ ↦ by simp [f₁, inner_smul_right]
    have hpow : r ^ (n - 2) * r = r ^ (n - 1) := by
      rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
    simp only [Φ, hc, integral_const_mul, ← mul_assoc, hpow]
  have hkey : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo 0 R →
      ∫ r, deriv ψ r • (Φ r - Ψ r) = 0 := by
    intro ψ hψ hψs
    obtain ⟨R', _, _, hψs'⟩ := TauCeti.exists_lt_tsupport_subset_Ioo hR hψs
    let ρ : ℝ → ℝ := fun t ↦ ψ (√t) / (√t) ^ 0
    have hρ : ContDiff ℝ ∞ ρ := Real.contDiff_div_sqrt_pow hψ (hψs'.trans Ioo_subset_Ioi_self) 0
    have hρ_eq : ∀ t : ℝ, ρ t = ψ (√t) := fun t ↦ by simp [ρ]
    have hψ_comp : ∀ r : ℝ, 0 < r → ψ r = ρ (r ^ 2) := fun r hr ↦ by
      rw [hρ_eq, Real.sqrt_sq hr.le]
    have hderiv_ψ : ∀ r : ℝ, 0 < r → deriv ψ r = 2 * r * deriv ρ (r ^ 2) := by
      intro r hr
      have hev : ψ =ᶠ[𝓝 r] (ρ ∘ fun s : ℝ ↦ s ^ 2) := eventually_of_mem (Ioi_mem_nhds hr) hψ_comp
      have hd := ((hρ.differentiable (by simp) (r ^ 2)).hasDerivAt).comp r (hasDerivAt_pow 2 r)
      rw [hev.deriv_eq, hd.deriv]; push_cast; ring
    let G : En → En := fun x ↦ ρ (‖x‖ ^ 2) • F x
    have hG : ContDiff ℝ 1 G := ((hρ.comp (contDiff_norm_sq ℝ)).of_le (by simp)).smul hF
    have hGc : HasCompactSupport G := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : En) R') ?_
      intro x hx; rw [Function.mem_support] at hx; rw [mem_closedBall_zero_iff]
      by_contra! hgt
      have hsq : R' ≤ √(‖x‖ ^ 2) := by rw [Real.sqrt_sq (norm_nonneg x)]; exact hgt.le
      have h0 : ρ (‖x‖ ^ 2) = 0 := (hρ_eq _).trans
        (image_eq_zero_of_notMem_tsupport fun hm ↦ (hψs' hm).2.not_ge hsq)
      exact hx (by simp [G, h0])
    obtain ⟨hGi, hGz⟩ :=
      integral_fderivDivergence_eq_zero_of_hasCompactSupport (by omega) hG hGc
    have hpol := TauCeti.integral_eq_integral_Ioi_integral_toSphere (μ := volume) _ hGi
    rw [hGz, finrank_euclideanSpace_fin] at hpol
    have hslice : ∀ r ∈ Ioi (0 : ℝ),
        (r ^ (n - 1) • ∫ θ : sphere (0 : En) 1, fderivDivergence G (r • (θ : En)) ∂σ) =
          deriv ψ r * Φ r + ψ r * γ r := by
      intro r hr; rw [mem_Ioi] at hr
      have hpt : ∀ θ : sphere (0 : En) 1, fderivDivergence G (r • (θ : En)) =
          (2 * deriv ρ (r ^ 2) * r) * ⟪F (r • (θ : En)), (θ : En)⟫_ℝ +
            ρ (r ^ 2) * g (r • (θ : En)) := fun θ ↦ by
        have hnorm : ‖r • (θ : En)‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
        rw [fderivDivergence_radial_smul hρ hF, hnorm, inner_smul_right]; ring
      have : IsFiniteMeasure σ :=
        ⟨by rw [TauCeti.toSphere_volume_apply_univ]; exact ENNReal.ofReal_lt_top⟩
      have hc_smul : Continuous fun θ : sphere (0 : En) 1 ↦ r • (θ : En) :=
        (continuous_const : Continuous fun _ : sphere (0 : En) 1 ↦ r).smul continuous_subtype_val
      have hc1 : Continuous fun θ : sphere (0 : En) 1 ↦ ⟪F (r • (θ : En)), (θ : En)⟫_ℝ :=
        (hF.continuous.comp hc_smul).inner (𝕜 := ℝ) continuous_subtype_val
      have hc2 : Continuous fun θ : sphere (0 : En) 1 ↦ g (r • (θ : En)) := hg_cont.comp hc_smul
      have hi1 : Integrable (fun θ : sphere (0 : En) 1 ↦ ⟪F (r • (θ : En)), (θ : En)⟫_ℝ) σ :=
        hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun θ : sphere (0 : En) 1 ↦ g (r • (θ : En))) σ :=
        hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp_rw [hpt]
      rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
        smul_eq_mul, hΦ_r r, ← hψ_comp r hr, hderiv_ψ r hr]
      simp only [γ, γ₀, max_eq_left hr.le]; ring
    have hpol' : ∫ r in Ioi (0 : ℝ), (deriv ψ r * Φ r + ψ r * γ r) = 0 :=
      (setIntegral_congr_fun measurableSet_Ioi hslice).symm.trans hpol.symm
    have hsupp_ψ : ∀ r, r ∉ Ioo 0 R → ψ r = 0 := fun r hr ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hr (hψs hm)
    have hsupp_dψ : ∀ r, r ∉ Ioo 0 R → deriv ψ r = 0 := fun r hr ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hr (hψs (tsupport_deriv_subset hm))
    have hIoi_eq : ∫ r in Ioi (0 : ℝ), (deriv ψ r * Φ r + ψ r * γ r) =
        ∫ r in (0 : ℝ)..R, (deriv ψ r * Φ r + ψ r * γ r) := by
      rw [intervalIntegral.integral_of_le hR.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self]
      intro r ⟨_, hrn⟩; rw [hsupp_ψ r hrn, hsupp_dψ r hrn, zero_mul, zero_mul, add_zero]
    rw [hIoi_eq] at hpol'
    have hiΨ : IntervalIntegrable (fun r ↦ deriv ψ r * Ψ r + ψ r * γ r) volume 0 R :=
      (((hψ.continuous_deriv (by simp)).mul hΨ_cont).add
        (hψ.continuous.mul hγ_cont)).intervalIntegrable 0 R
    have hibp : ∫ r in (0 : ℝ)..R, (deriv ψ r * Ψ r + ψ r * γ r) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ (hψ.differentiable (by simp) r).hasDerivAt.mul (hΨ_deriv r)) hiΨ]
      simp only [Pi.mul_apply, hsupp_ψ R (fun h ↦ h.2.ne rfl), hsupp_ψ 0 (fun h ↦ h.1.ne rfl),
        zero_mul, sub_self]
    have hiΦ : IntervalIntegrable (fun r ↦ deriv ψ r * Φ r + ψ r * γ r) volume 0 R :=
      (((hψ.continuous_deriv (by simp)).continuousOn.mul hΦ_cont).add
        (hψ.continuous.mul hγ_cont).continuousOn).intervalIntegrable_of_Icc hR.le
    have hdiff0R : ∫ r in (0 : ℝ)..R, deriv ψ r * (Φ r - Ψ r) = 0 := by
      have hsub : (fun r ↦ deriv ψ r * (Φ r - Ψ r)) =
          fun r ↦ (deriv ψ r * Φ r + ψ r * γ r) - (deriv ψ r * Ψ r + ψ r * γ r) := by ext r; ring
      rw [hsub, intervalIntegral.integral_sub hiΦ hiΨ, hpol', hibp, sub_self]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc 0 R) fun r hr ↦ by
      simp [hsupp_dψ r fun hm ↦ hr ⟨hm.1, hm.2.le⟩]]
    simpa [smul_eq_mul, intervalIntegral.integral_of_le hR.le] using hdiff0R
  obtain ⟨c, hc⟩ := (hΦ_cont.sub hΨ_cont.continuousOn |>.mono Ioo_subset_Icc_self
    ).exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero hkey
  have hcl : EqOn (Φ - Ψ) (fun _ ↦ c) (closure (Ioo 0 R)) :=
    hc.of_subset_closure (by rw [closure_Ioo hR.ne]; exact hΦ_cont.sub hΨ_cont.continuousOn)
      continuousOn_const subset_closure subset_rfl
  rw [closure_Ioo hR.ne] at hcl
  have hc0 : c = 0 := by simpa [Φ, Ψ, f₁] using (hcl (left_mem_Icc.mpr hR.le)).symm
  have hR_eq : Φ R = Ψ R := sub_eq_zero.mp ((hcl (right_mem_Icc.mpr hR.le)).trans hc0)
  have hΨR : Ψ R = ∫ x in ball (0 : En) R, g x := by
    have hint_g : IntegrableOn g (ball 0 R) volume :=
      (hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
        ball_subset_closedBall
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint_g, finrank_euclideanSpace_fin]
    simp only [Ψ, γ, γ₀, intervalIntegral.integral_of_le hR.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, smul_eq_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by rw [max_eq_left hr.1.le]
  have hΦR : Φ R = ∫ x in sphere (0 : En) R, ⟪F x, ‖x‖⁻¹ • x⟫_ℝ ∂μHE[n - 1] := by
    have hfin : n - 1 = Module.finrank ℝ En - 1 := by rw [finrank_euclideanSpace_fin]
    rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (n - 1) 0 hR, hfin,
      TauCeti.euclideanHausdorffMeasure_restrict_sphere,
      (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map, ← hfin,
      hΦ_r R, smul_eq_mul]
    congr 1; refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    have hnorm : ‖(0 : En) + R • (θ : En)‖ = R := by
      rw [zero_add, norm_smul, Real.norm_of_nonneg hR.le, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
    rw [hnorm, zero_add, inv_smul_smul₀ hR.ne']
  exact hΨR.symm.trans (hR_eq.symm.trans hΦR)

/-- Every open Euclidean ball $B(x_0, R) \subset \mathbb{R}^n$ ($n \ge 2$, $R > 0$) satisfies
`IsGaussGreenBoundaryDomain` with respect to `ballGaussGreenBundle x₀ R`. -/
theorem isGaussGreenBoundaryDomain_ball {n : ℕ} (hn : 2 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) :
    IsGaussGreenBoundaryDomain (ball x₀ R) (ballGaussGreenBundle x₀ R) := by
  let En := EuclideanSpace ℝ (Fin n)
  have : Nontrivial En :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hfr : frontier (ball x₀ R) = sphere x₀ R := frontier_ball x₀ hR.ne'
  have hfin_bd : IsFiniteMeasure (ballGaussGreenBundle x₀ R).boundaryMeasure := by
    refine ⟨?_⟩
    have hfin : n - 1 = Module.finrank ℝ En - 1 := by rw [finrank_euclideanSpace_fin]
    rw [ballGaussGreenBundle_boundaryMeasure, Measure.restrict_apply_univ, hfr, hfin,
      TauCeti.euclideanHausdorffMeasure_sphere x₀ hR, finrank_euclideanSpace_fin]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) measure_ball_lt_top)
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  have hcompl : (ballGaussGreenBundle x₀ R).boundaryMeasure (frontier (ball x₀ R))ᶜ = 0 := by
    rw [ballGaussGreenBundle_boundaryMeasure,
      Measure.restrict_apply isClosed_frontier.measurableSet.compl, compl_inter_self, measure_empty]
  have hmeas_ν : Measurable (ballGaussGreenBundle x₀ R).outwardNormal := by
    rw [ballGaussGreenBundle_outwardNormal]
    exact (measurable_id.sub measurable_const).norm.inv.smul (measurable_id.sub measurable_const)
  have hunit_ν : ∀ x ∈ frontier (ball x₀ R),
      ‖(ballGaussGreenBundle x₀ R).outwardNormal x‖ = 1 := by
    intro x hx; rw [hfr, mem_sphere_iff_norm] at hx
    rw [ballGaussGreenBundle_outwardNormal, norm_smul, Real.norm_eq_abs, hx,
      abs_of_pos (inv_pos.mpr hR), inv_mul_cancel₀ hR.ne']
  refine isGaussGreenBoundaryDomain_iff.mpr
    ⟨rfl, rfl, rfl, hfin_bd, hcompl, hmeas_ν, hunit_ν, fun F hF ↦ ?_⟩
  have hint_div : IntegrableOn (fderivDivergence F) (ball x₀ R) volume :=
    ((continuous_fderivDivergence_of_contDiff hF).continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ R)).mono_set ball_subset_closedBall
  have hint_flux : IntegrableOn (fun x ↦ ⟪F x, (ballGaussGreenBundle x₀ R).outwardNormal x⟫_ℝ)
      (frontier (ball x₀ R)) (ballGaussGreenBundle x₀ R).boundaryMeasure := by
    obtain ⟨C, hC⟩ :=
      (isCompact_sphere x₀ R).exists_bound_of_continuousOn hF.continuous.continuousOn
    have hmeas_f : Measurable fun x ↦ ⟪F x, (ballGaussGreenBundle x₀ R).outwardNormal x⟫_ℝ :=
      (continuous_inner (𝕜 := ℝ)).measurable.comp (hF.continuous.measurable.prodMk hmeas_ν)
    refine Integrable.mono' (integrable_const C) hmeas_f.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    calc ‖⟪F x, (ballGaussGreenBundle x₀ R).outwardNormal x⟫_ℝ‖
      _ ≤ ‖F x‖ * ‖(ballGaussGreenBundle x₀ R).outwardNormal x‖ := norm_inner_le_norm _ _
      _ = ‖F x‖ := by rw [hunit_ν x hx, mul_one]
      _ ≤ C := hC x (hfr ▸ hx)
  refine ⟨hint_div, hint_flux, ?_⟩
  let F₀ : En → En := fun x ↦ F (x₀ + x)
  have hF₀ : ContDiff ℝ 1 F₀ := hF.comp (contDiff_const.add contDiff_id)
  have hdiv_shift : ∀ x : En, fderivDivergence F₀ x = fderivDivergence F (x₀ + x) := fun x ↦ by
    simp only [fderivDivergence_apply, F₀]
    exact Finset.sum_congr rfl fun j _ ↦
      DFunLike.congr_fun (fderiv_comp_add_left (f := fun y : En ↦ F y j) x₀)
        (EuclideanSpace.single j 1)
  have hvol_eq : ∫ y in ball x₀ R, fderivDivergence F y =
      ∫ x in ball 0 R, fderivDivergence F₀ x := by
    have hmp := measurePreserving_add_left (volume : Measure En) x₀
    have hpre : (x₀ + ·) ⁻¹' ball x₀ R = ball 0 R := by rw [preimage_add_ball, sub_self]
    rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft x₀), hpre]
    exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ (hdiv_shift x).symm
  have hbd_eq : ∫ y in frontier (ball x₀ R),
        ⟪F y, (ballGaussGreenBundle x₀ R).outwardNormal y⟫_ℝ
          ∂(ballGaussGreenBundle x₀ R).boundaryMeasure =
      ∫ x in sphere 0 R, ⟪F₀ x, ‖x‖⁻¹ • x⟫_ℝ ∂μHE[n - 1] := by
    rw [ballGaussGreenBundle_boundaryMeasure, Measure.restrict_restrict_of_subset subset_rfl,
      hfr, ballGaussGreenBundle_outwardNormal,
      TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (n - 1) x₀ hR,
      TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (n - 1) 0 hR]
    congr 1; refine setIntegral_congr_fun isClosed_sphere.measurableSet fun u _ ↦ ?_
    simp [F₀, add_sub_cancel_left]
  rw [hvol_eq, hbd_eq]
  exact gaussGreen_ball_zero hn hR hF₀

end BallGaussGreen

/-! ### Unit-Ball Smooth Neumann Domain Witness and Reversed-Normal Counterexample -/

section UnitBallWitness

/-- Canonical Gauss--Green bundle on the open Euclidean unit ball $B(0, 1) \subset \mathbb{R}^n$. -/
noncomputable def unitBallNeumannDomain (n : ℕ) : GaussGreenBundle n :=
  ballGaussGreenBundle (0 : EuclideanSpace ℝ (Fin n)) 1

/-- Unfolding of `unitBallNeumannDomain`. -/
theorem unitBallNeumannDomain_def (n : ℕ) :
    unitBallNeumannDomain n = ballGaussGreenBundle (0 : EuclideanSpace ℝ (Fin n)) 1 := by rfl

/-- Interior set of `unitBallNeumannDomain`. -/
@[simp, grind =] theorem unitBallNeumannDomain_interiorSet (n : ℕ) :
    (unitBallNeumannDomain n).interiorSet = ball 0 1 := by rfl

/-- Boundary set of `unitBallNeumannDomain`, equal to the Euclidean unit sphere $S^{n-1}$. -/
@[simp, grind =] theorem unitBallNeumannDomain_boundarySet (n : ℕ) :
    (unitBallNeumannDomain n).boundarySet = sphere 0 1 := by
  rw [unitBallNeumannDomain_def, ballGaussGreenBundle_boundarySet, frontier_ball 0 one_ne_zero]

/-- Interior measure of `unitBallNeumannDomain`. -/
@[simp, grind =] theorem unitBallNeumannDomain_interiorMeasure (n : ℕ) :
    (unitBallNeumannDomain n).interiorMeasure = volume := by rfl

/-- Boundary surface measure of `unitBallNeumannDomain`. -/
@[simp, grind =] theorem unitBallNeumannDomain_boundaryMeasure (n : ℕ) :
    (unitBallNeumannDomain n).boundaryMeasure =
      (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (sphere 0 1) := by
  rw [unitBallNeumannDomain_def, ballGaussGreenBundle_boundaryMeasure, frontier_ball 0 one_ne_zero]

/-- Outward normal field of `unitBallNeumannDomain`. -/
@[simp, grind =] theorem unitBallNeumannDomain_outwardNormal (n : ℕ) :
    (unitBallNeumannDomain n).outwardNormal = fun x ↦ ‖x‖⁻¹ • x := by
  funext x; simp [unitBallNeumannDomain_def]

/-- Positive witness: in every dimension $n \ge 2$ and for every $\theta \in (0, 1)$, the open
unit ball `unitBallNeumannDomain n` is a smooth $C^{2,\theta}$ Neumann domain. -/
theorem isSmoothNeumannDomain_unitBallNeumannDomain {n : ℕ} {θ : ℝ} (hn : 2 ≤ n)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) : IsSmoothNeumannDomain θ (unitBallNeumannDomain n) := by
  refine isSmoothNeumannDomain_iff.mpr ⟨hn, hθ0, hθ1, ?_, ?_, ?_, ?_, ?_⟩
  · simp [nonempty_ball]
  · simp [isBounded_ball]
  · exact isGaussGreenBoundaryDomain_ball hn 0 zero_lt_one
  · rw [unitBallNeumannDomain_outwardNormal, unitBallNeumannDomain_boundarySet]
    exact (continuous_norm.continuousOn.inv₀ fun x hx ↦ by
      rw [mem_sphere_zero_iff_norm.mp hx]; exact one_ne_zero).smul continuousOn_id
  · simp only [unitBallNeumannDomain_interiorSet]
    exact exists_hasCkHolderBoundary_ball hn (by omega) hθ0.le hθ1.le zero_lt_one 0

/-- Unit-ball `GaussGreenBundle` with reversed (inward) unit normal $-\nu$ on $S^{n-1}$. -/
noncomputable def unitBallReversedNormalDomain (n : ℕ) : GaussGreenBundle n :=
  { unitBallNeumannDomain n with
    outwardNormal := fun x ↦ -(unitBallNeumannDomain n).outwardNormal x }

/-- Unfolding of `unitBallReversedNormalDomain`. -/
theorem unitBallReversedNormalDomain_def (n : ℕ) :
    unitBallReversedNormalDomain n =
      { unitBallNeumannDomain n with
        outwardNormal := fun x ↦ -(unitBallNeumannDomain n).outwardNormal x } := by rfl

/-- Interior set of `unitBallReversedNormalDomain`. -/
@[simp, grind =] theorem unitBallReversedNormalDomain_interiorSet (n : ℕ) :
    (unitBallReversedNormalDomain n).interiorSet = ball 0 1 := by rfl

/-- Boundary set of `unitBallReversedNormalDomain`. -/
@[simp, grind =] theorem unitBallReversedNormalDomain_boundarySet (n : ℕ) :
    (unitBallReversedNormalDomain n).boundarySet = sphere 0 1 :=
  unitBallNeumannDomain_boundarySet n

/-- Interior measure of `unitBallReversedNormalDomain`. -/
@[simp, grind =] theorem unitBallReversedNormalDomain_interiorMeasure (n : ℕ) :
    (unitBallReversedNormalDomain n).interiorMeasure = volume := by rfl

/-- Boundary surface measure of `unitBallReversedNormalDomain`. -/
@[simp, grind =] theorem unitBallReversedNormalDomain_boundaryMeasure (n : ℕ) :
    (unitBallReversedNormalDomain n).boundaryMeasure =
      (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (sphere 0 1) :=
  unitBallNeumannDomain_boundaryMeasure n

/-- Outward normal field of `unitBallReversedNormalDomain`. -/
@[simp, grind =] theorem unitBallReversedNormalDomain_outwardNormal (n : ℕ) :
    (unitBallReversedNormalDomain n).outwardNormal = fun x ↦ -(‖x‖⁻¹ • x) := by
  funext x; simp [unitBallReversedNormalDomain_def]

/-- Negative witness: replacing the outward unit normal $\nu$ on `unitBallNeumannDomain n` by the
inward unit normal $-\nu$ (`unitBallReversedNormalDomain n`) violates `IsSmoothNeumannDomain` in
every ambient dimension $n$ and for every $\theta \in \mathbb{R}$ via Gauss--Green failure on
$F(x) = x$. -/
theorem not_isSmoothNeumannDomain_unitBall_neg_normal {n : ℕ} {θ : ℝ} :
    ¬ IsSmoothNeumannDomain θ (unitBallReversedNormalDomain n) := by
  intro hrev
  have hn : 2 ≤ n := hrev.two_le_dim
  have hD := isSmoothNeumannDomain_unitBallNeumannDomain (θ := 1 / 2) hn (by norm_num) (by norm_num)
  have heq_pos :=
    ((isGaussGreenBoundaryDomain_iff.mp hD.isGaussGreen).2.2.2.2.2.2.2 (fun x ↦ x) contDiff_id).2.2
  have heq_neg :=
    ((isGaussGreenBoundaryDomain_iff.mp hrev.isGaussGreen).2.2.2.2.2.2.2
      (fun x ↦ x) contDiff_id).2.2
  simp only [unitBallReversedNormalDomain_interiorSet, unitBallNeumannDomain_interiorSet,
    unitBallReversedNormalDomain_boundaryMeasure, unitBallNeumannDomain_boundaryMeasure,
    unitBallReversedNormalDomain_outwardNormal, unitBallNeumannDomain_outwardNormal,
    inner_neg_right, integral_neg] at heq_pos heq_neg
  have hint : (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, fderivDivergence (fun y ↦ y) x) =
      ∫ _ in ball (0 : EuclideanSpace ℝ (Fin n)) 1, (n : ℝ) :=
    setIntegral_congr_fun isOpen_ball.measurableSet fun x _ ↦ fderivDivergence_id x
  rw [← heq_pos, hint] at heq_neg
  have hpos : 0 < ∫ _ in ball (0 : EuclideanSpace ℝ (Fin n)) 1, (n : ℝ) := by
    rw [setIntegral_const, smul_eq_mul]
    exact mul_pos
      (ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne)
      (by exact_mod_cast (by omega : 0 < n))
  linarith

end UnitBallWitness

end TauCeti.PDE
