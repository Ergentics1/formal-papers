module

public import PaperLib.Analysis.SectorialCalculus.Generation
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Semigroups.Identity

import PaperLib.Analysis.Fredholm.AnalyticResolvent
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Vishik Spectral Persistence under Compact Perturbations of `C₀`-Semigroups

This module proves the unconditional **Vishik spectral persistence theorem** for compactly
perturbed families of complex-linear `C₀`-semigroups on an arbitrary complex Banach space `X`
(without Hilbert-space or second-countability assumptions): if `(S ν)_{ν ≥ 0}` satisfies a uniform
exponential growth bound `(ω, M)`, is strongly right-continuous at `ν = 0`, and `C : X →L[ℂ] X` is
compact, then every isolated eigenvalue `μ₀` of `A₀ + C` in the open right half-plane
`{z : ℂ | ω < z.re}` (with **nonzero** eigenvector `w₀ ≠ 0`) persists to nearby eigenvalues `z_ν`
of `A_ν + C` with nonzero eigenvectors `w_ν` for all sufficiently small `ν ≥ 0`.

The proof proceeds through four modular stages:

1. **Birman–Schwinger equivalence** (`eigenpair_add_iff_resolvent_comp`,
   `eigenpair_complexGenerator_add_iff`): for any complex resolvent point `z ∈ ρ(A)`, eigenpairs
   `(z, w)` of `A + C` correspond bijectively to fixed points `R(z, A) (C w) = w`, and any eigenpair
   `(μ₀, w₀)` satisfies `(1 - R(z, A) ∘L C) w₀ = (z - μ₀) • R(z, A) w₀`.
2. **Strong resolvent right-continuity**
   (`tendsto_resolvent_complexGenerator_of_tendsto_realOperator`): dominated convergence on the
   Laplace-transform representation `R(z, A_ν) w = ∫₀^∞ e^{-z t} S_ν(t) w dt`.
3. **Uniform convergence on compacts** (`tendstoUniformlyOn_resolvent_apply`,
   `tendstoUniformlyOn_resolvent_comp_compact`): uniform Lipschitz equicontinuity of `z ↦ R(z, A_ν)`
   from the first resolvent identity and the uniform Hille–Yosida bound `‖R(z, A_ν)‖ ≤ M/(Re z-ω)`,
   combined with a finite `ε`-net over the compact closure `closure (C '' closedBall 0 1)`.
4. **Riesz contour-integral persistence** (`exists_eigenpair_near_of_compact_perturbation`,
   `exists_mem_Ioc_eigenpair_near_of_compact_perturbation`,
   `exists_eigenpair_of_contraction_compact_perturbation`): isolation of `μ₀` via the analytic
   Fredholm theorem (`PaperLib.ContinuousLinearMap.analytic_fredholm_one_sub_compact`), uniform
   convergence of the contour integrand `Q_ν(z) w₀ = (1 - R(z, A_ν) C)⁻¹ R(z, A_ν) w₀` on a small
   circle around `μ₀` where `∮ Q₀(z) w₀ dz = 2πi w₀ ≠ 0`, contradiction against Cauchy–Goursat
   (`DiffContOnCl.circleIntegral_eq_zero`), and the compact Fredholm alternative.

## Main declarations

* `eigenpair_add_iff_resolvent_comp`, `one_sub_resolvent_comp_apply_of_eigenpair`,
  `ringInverse_one_sub_resolvent_comp_apply_of_eigenpair`, `eigenpair_complexGenerator_add_iff`:
  Birman–Schwinger eigenvalue equivalence and resolvent inversion identity.
* `tendsto_resolvent_complexGenerator_of_tendsto_realOperator`: strong right-continuity of
  `ν ↦ R(z, A_ν) w` at `ν = 0` on the right half-plane `{z : ℂ | ω < z.re}`.
* `tendstoUniformlyOn_resolvent_apply`, `tendstoUniformlyOn_resolvent_comp_compact`: uniform strong
  and operator-norm convergence of `R(z, A_ν)` and `R(z, A_ν) ∘L C` on compact subsets of
  `{z : ℂ | ω < z.re}`.
* `exists_eigenpair_near_of_compact_perturbation`,
  `exists_mem_Ioc_eigenpair_near_of_compact_perturbation`: Vishik spectral persistence under a
  general uniform exponential growth bound `(ω, M)`.
* `exists_eigenpair_of_contraction_compact_perturbation`: specialization to contraction semigroups
  (`ω = 0`, `M = 1`, `δ = μ₀.re / 2`).
* `StronglyContinuousSemigroup.id_isComplexLinear`: complex-linearity of the identity
  `C₀`-semigroup.
* `spectralPersistence_positive_witness`: concrete positive witness on `ℂ` with
  `S ν = (id ℂ).expShift ν` and `C = id`.
* `spectralPersistence_zero_eigenvector_counterexample`: sharpness counterexample showing that
  omitting the non-vanishing hypothesis `w₀ ≠ 0` breaks the persistence conclusion.
-/

public section

noncomputable section

open scoped Topology NNReal Real
open Filter MeasureTheory Metric Complex

namespace TauCeti.Semigroups

/-! ### Section 1: Birman–Schwinger equivalence and resolvent identities -/

section BirmanSchwinger

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Pointwise Birman–Schwinger equivalence for an arbitrary unbounded complex operator `A` at a
resolvent point `z ∈ ρ(A)`: `w` lies in `D(A)` and solves `(A + C) w = z • w` if and only if
`R(z, A) (C w) = w`. -/
theorem eigenpair_add_iff_resolvent_comp {A : X →ₗ.[ℂ] X} {C : X →L[ℂ] X} {z : ℂ}
    (hz : z ∈ LinearPMap.resolventSet A) (w : X) :
    (∃ hw : w ∈ A.domain, A ⟨w, hw⟩ + C w = z • w) ↔ LinearPMap.resolvent A z (C w) = w := by
  constructor
  · rintro ⟨hw, h⟩
    rw [← sub_eq_iff_eq_add'.mpr h.symm]
    exact LinearPMap.resolvent_smul_sub_apply hz ⟨w, hw⟩
  · intro h
    have hw : w ∈ A.domain := h ▸ LinearPMap.resolvent_mem_domain hz (C w)
    refine ⟨hw, ?_⟩
    have hright := LinearPMap.smul_sub_apply_resolvent hz (C w)
    have hsub : (⟨LinearPMap.resolvent A z (C w),
        LinearPMap.resolvent_mem_domain hz (C w)⟩ : A.domain) = ⟨w, hw⟩ := Subtype.ext h
    rw [hsub, h] at hright
    exact eq_of_sub_eq_zero (by rw [← hright]; abel)

/-- For an eigenpair `(μ₀, w)` of `A + C` and any resolvent point `z ∈ ρ(A)`, the Birman–Schwinger
operator satisfies `(1 - R(z, A) ∘L C) w = (z - μ₀) • R(z, A) w`. -/
theorem one_sub_resolvent_comp_apply_of_eigenpair {A : X →ₗ.[ℂ] X} {C : X →L[ℂ] X}
    {z μ₀ : ℂ} (hz : z ∈ LinearPMap.resolventSet A) {w : X} (hw : w ∈ A.domain)
    (heig : A ⟨w, hw⟩ + C w = μ₀ • w) :
    (1 - LinearPMap.resolvent A z ∘L C) w = (z - μ₀) • LinearPMap.resolvent A z w := by
  have hsplit : z • w - A ⟨w, hw⟩ = (z - μ₀) • w + C w := by
    rw [sub_smul, ← sub_eq_iff_eq_add'.mpr heig.symm]; abel
  have hleft := LinearPMap.resolvent_smul_sub_apply hz ⟨w, hw⟩
  rw [hsplit, map_add, map_smul] at hleft
  simp only [sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply]
  exact sub_eq_of_eq_add hleft.symm

/-- Whenever `1 - R(z, A) ∘L C` is invertible and `z ≠ μ₀`, applying its inverse to `R(z, A) w` for
an eigenpair `(μ₀, w)` of `A + C` yields `(z - μ₀)⁻¹ • w`. -/
theorem ringInverse_one_sub_resolvent_comp_apply_of_eigenpair {A : X →ₗ.[ℂ] X} {C : X →L[ℂ] X}
    {z μ₀ : ℂ} (hz : z ∈ LinearPMap.resolventSet A) (hzne : z ≠ μ₀) {w : X}
    (hw : w ∈ A.domain) (heig : A ⟨w, hw⟩ + C w = μ₀ • w)
    (hu : IsUnit (1 - LinearPMap.resolvent A z ∘L C)) :
    Ring.inverse (1 - LinearPMap.resolvent A z ∘L C) (LinearPMap.resolvent A z w) =
      (z - μ₀)⁻¹ • w := by
  have hid := one_sub_resolvent_comp_apply_of_eigenpair hz hw heig
  have hap : Ring.inverse (1 - LinearPMap.resolvent A z ∘L C)
      ((1 - LinearPMap.resolvent A z ∘L C) w) = w := by
    simpa [ContinuousLinearMap.mul_def] using
      congrArg (fun T : X →L[ℂ] X ↦ T w)
        (Ring.inverse_mul_cancel (1 - LinearPMap.resolvent A z ∘L C) hu)
  rw [hid, map_smul] at hap
  calc Ring.inverse (1 - LinearPMap.resolvent A z ∘L C) (LinearPMap.resolvent A z w)
      = (z - μ₀)⁻¹ • ((z - μ₀) •
          Ring.inverse (1 - LinearPMap.resolvent A z ∘L C) (LinearPMap.resolvent A z w)) :=
        (inv_smul_smul₀ (sub_ne_zero.mpr hzne) _).symm
    _ = (z - μ₀)⁻¹ • w := by rw [hap]

/-- **Birman–Schwinger Equivalence for `C₀`-Semigroups**: on the open right half-plane
`{z : ℂ | ω < z.re}`, `A + C` has a nonzero eigenvector for `z` if and only if `1` is an
eigenvalue of `R(z, A) ∘L C`. -/
theorem eigenpair_complexGenerator_add_iff [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {ω M : ℝ} (hb : S.HasGrowthBound ω M) (C : X →L[ℂ] X) {z : ℂ} (hz : ω < z.re) :
    (∃ (w : X) (hw : w ∈ (S.complexGenerator hS).domain),
      w ≠ 0 ∧ S.complexGenerator hS ⟨w, hw⟩ + C w = z • w) ↔
    ∃ w : X, w ≠ 0 ∧ LinearPMap.resolvent (S.complexGenerator hS) z (C w) = w := by
  have hres := S.mem_resolventSet_complexGenerator hS hb hz
  refine ⟨fun ⟨w, hw, hne, heig⟩ ↦
      ⟨w, hne, (eigenpair_add_iff_resolvent_comp hres w).mp ⟨hw, heig⟩⟩,
    fun ⟨w, hne, hfix⟩ ↦ ?_⟩
  obtain ⟨hw, heig⟩ := (eigenpair_add_iff_resolvent_comp hres w).mpr hfix
  exact ⟨w, hw, hne, heig⟩

end BirmanSchwinger

/-! ### Section 2: Strong resolvent continuity at `ν = 0` -/

section StrongResolventContinuity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Strong Resolvent Right-Continuity at `ν = 0`**: for a family of complex-linear `C₀`-semigroups
with a uniform growth bound `(ω, M)` that is strongly right-continuous at `ν = 0`, the complex
resolvent `ν ↦ R(z, A_ν) w` is right-continuous at `ν = 0` for every `z` with `ω < z.re` and every
`w : X`. -/
theorem tendsto_resolvent_complexGenerator_of_tendsto_realOperator
    {S : ℝ → StronglyContinuousSemigroup X} (hS : ∀ ν ≥ 0, (S ν).IsComplexLinear)
    {ω M : ℝ} (hb : ∀ ν ≥ 0, (S ν).HasGrowthBound ω M)
    (hcont : ∀ τ : ℝ, 0 ≤ τ → ∀ w : X,
      Tendsto (fun ν ↦ (S ν).realOperator τ w) (𝓝[≥] 0) (𝓝 ((S 0).realOperator τ w)))
    {z : ℂ} (hz : ω < z.re) (w : X) :
    Tendsto (fun ν : Set.Ici (0 : ℝ) ↦
        LinearPMap.resolvent ((S ν).complexGenerator (hS ν ν.2)) z w)
      (𝓝 ⟨0, le_rfl⟩)
      (𝓝 (LinearPMap.resolvent ((S 0).complexGenerator (hS 0 le_rfl)) z w)) := by
  have hlap : ∀ ν : Set.Ici (0 : ℝ),
      LinearPMap.resolvent ((S ν).complexGenerator (hS ν ν.2)) z w =
        ∫ t : ℝ in Set.Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) • (S ν).realOperator t w :=
    fun ν ↦ (S ν).resolvent_complexGenerator_apply (hS ν ν.2) (hb ν ν.2) hz w
  simp_rw [hlap]
  rw [(S 0).resolvent_complexGenerator_apply (hS 0 le_rfl) (hb 0 le_rfl) hz w]
  let bound : ℝ → ℝ := fun t ↦ M * ‖w‖ * Real.exp (-(z.re - ω) * t)
  have hIoi : MeasurableSet (Set.Ioi (0 : ℝ)) := measurableSet_Ioi
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hz)).integrable.const_mul (M * ‖w‖)
  have hmeas : ∀ᶠ ν : Set.Ici (0 : ℝ) in 𝓝 ⟨0, le_rfl⟩,
      AEStronglyMeasurable
        (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) • (S ν).realOperator t w)
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
    Eventually.of_forall fun ν ↦ ContinuousOn.aestronglyMeasurable
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal).neg).continuousOn.smul
        (((S ν).realOperator_continuousOn_Ici w).mono Set.Ioi_subset_Ici_self)) hIoi
  have hdom : ∀ᶠ ν : Set.Ici (0 : ℝ) in 𝓝 ⟨0, le_rfl⟩,
      ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ‖Complex.exp (-(z * (t : ℂ))) • (S ν).realOperator t w‖ ≤ bound t :=
    Eventually.of_forall fun ν ↦ (ae_restrict_mem hIoi).mono fun t (ht : 0 < t) ↦ by
      rw [norm_smul, Complex.norm_exp,
        show (-(z * (t : ℂ))).re = -(z.re * t) by simp [Complex.mul_re]]
      have hSn : ‖(S ν).realOperator t w‖ ≤ M * Real.exp (ω * t) * ‖w‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ((hb ν ν.2).bound t ht.le) (norm_nonneg w))
      calc Real.exp (-(z.re * t)) * ‖(S ν).realOperator t w‖
          ≤ Real.exp (-(z.re * t)) * (M * Real.exp (ω * t) * ‖w‖) :=
            mul_le_mul_of_nonneg_left hSn (Real.exp_nonneg _)
        _ = M * ‖w‖ * (Real.exp (-(z.re * t)) * Real.exp (ω * t)) := by ring
        _ = bound t := by rw [← Real.exp_add]; congr 2; ring
  have hcoe : Tendsto (Subtype.val : Set.Ici (0 : ℝ) → ℝ) (𝓝 ⟨0, le_rfl⟩) (𝓝[≥] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      continuous_subtype_val.continuousAt (Eventually.of_forall fun ν ↦ ν.2)
  have hlim : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Tendsto (fun ν : Set.Ici (0 : ℝ) ↦ Complex.exp (-(z * (t : ℂ))) • (S ν).realOperator t w)
        (𝓝 ⟨0, le_rfl⟩)
        (𝓝 (Complex.exp (-(z * (t : ℂ))) • (S 0).realOperator t w)) :=
    (ae_restrict_mem hIoi).mono fun t (ht : 0 < t) ↦ ((hcont t ht.le w).comp hcoe).const_smul _
  exact tendsto_integral_filter_of_dominated_convergence bound hmeas hdom hbound_int hlim

end StrongResolventContinuity

/-! ### Section 3: Uniform strong and operator-norm convergence on compacts -/

section UniformResolventConvergence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private lemma exists_pos_le_re_sub_of_isCompact {ω : ℝ} {K : Set ℂ}
    (hK_comp : IsCompact K) (hK_sub : K ⊆ {z : ℂ | ω < z.re}) :
    ∃ m : ℝ, 0 < m ∧ ∀ z ∈ K, m ≤ z.re - ω := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun _ h ↦ h.elim⟩
  · obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK_comp.exists_isMinOn hne
      (Complex.continuous_re.sub continuous_const).continuousOn
    exact ⟨z₀.re - ω, sub_pos.mpr (hK_sub hz₀K), fun z hz ↦ hz₀_min hz⟩

private lemma norm_resolvent_le_uniform {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {ω M m : ℝ} (hb : S.HasGrowthBound ω M)
    (hm : 0 < m) {z : ℂ} (hz : m ≤ z.re - ω) :
    ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ M / m :=
  (S.norm_resolvent_complexGenerator_le hS hb (by linarith)).trans
    (div_le_div_of_nonneg_left (zero_le_one.trans hb.one_le) hm hz)

private lemma norm_resolvent_sub_resolvent_le_uniform {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {ω M m : ℝ} (hb : S.HasGrowthBound ω M)
    (hm : 0 < m) {z₁ z₂ : ℂ} (hz₁ : m ≤ z₁.re - ω) (hz₂ : m ≤ z₂.re - ω) :
    ‖LinearPMap.resolvent (S.complexGenerator hS) z₁ -
      LinearPMap.resolvent (S.complexGenerator hS) z₂‖ ≤ (M / m) ^ 2 * ‖z₁ - z₂‖ := by
  rw [LinearPMap.resolvent_sub_resolvent
    (S.mem_resolventSet_complexGenerator hS hb (by linarith))
    (S.mem_resolventSet_complexGenerator hS hb (by linarith)), norm_smul, norm_sub_rev z₂ z₁]
  have hB₁ := norm_resolvent_le_uniform hS hb hm hz₁
  have hB₂ := norm_resolvent_le_uniform hS hb hm hz₂
  have hM0 : 0 ≤ M / m := div_nonneg (zero_le_one.trans hb.one_le) hm.le
  calc ‖z₁ - z₂‖ * ‖LinearPMap.resolvent (S.complexGenerator hS) z₁ ∘L
        LinearPMap.resolvent (S.complexGenerator hS) z₂‖
      ≤ ‖z₁ - z₂‖ * (‖LinearPMap.resolvent (S.complexGenerator hS) z₁‖ *
          ‖LinearPMap.resolvent (S.complexGenerator hS) z₂‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖z₁ - z₂‖ * ((M / m) * (M / m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hB₁ hB₂ (norm_nonneg _) hM0) (norm_nonneg _)
    _ = (M / m) ^ 2 * ‖z₁ - z₂‖ := by ring

/-- Uniform strong convergence of `z ↦ R(z, A_ν) w` to `R(z, A_0) w` on any compact subset `K` of
the open right half-plane `{z : ℂ | ω < z.re}`. -/
theorem tendstoUniformlyOn_resolvent_apply
    {S : ℝ → StronglyContinuousSemigroup X} (hS : ∀ ν ≥ 0, (S ν).IsComplexLinear)
    {ω M : ℝ} (hb : ∀ ν ≥ 0, (S ν).HasGrowthBound ω M)
    (hcont : ∀ τ : ℝ, 0 ≤ τ → ∀ w : X,
      Tendsto (fun ν ↦ (S ν).realOperator τ w) (𝓝[≥] 0) (𝓝 ((S 0).realOperator τ w)))
    {K : Set ℂ} (hK_comp : IsCompact K) (hK_sub : K ⊆ {z : ℂ | ω < z.re}) (w : X) :
    ∀ ε > 0, ∀ᶠ ν in 𝓝[≥] (0 : ℝ), ∀ (hν : 0 ≤ ν), ∀ z ∈ K,
      ‖LinearPMap.resolvent ((S ν).complexGenerator (hS ν hν)) z w -
        LinearPMap.resolvent ((S 0).complexGenerator (hS 0 le_rfl)) z w‖ ≤ ε := by
  intro ε hε
  obtain ⟨m, hm, hm_le⟩ := exists_pos_le_re_sub_of_isCompact hK_comp hK_sub
  set B : ℝ := M / m
  set L : ℝ := B ^ 2 * ‖w‖ + 1
  have hL_pos : 0 < L := by positivity
  set η : ℝ := ε / (3 * L)
  have hη_pos : 0 < η := by positivity
  obtain ⟨t, ht_sub, hcov⟩ := hK_comp.elim_nhds_subcover _ fun x _ ↦ Metric.ball_mem_nhds x hη_pos
  have hpt : ∀ z ∈ t, ∀ᶠ ν in 𝓝[≥] (0 : ℝ), ∀ (hν : 0 ≤ ν),
      ‖LinearPMap.resolvent ((S ν).complexGenerator (hS ν hν)) z w -
        LinearPMap.resolvent ((S 0).complexGenerator (hS 0 le_rfl)) z w‖ ≤ ε / 3 := by
    intro z hz
    have htend := tendsto_resolvent_complexGenerator_of_tendsto_realOperator hS hb hcont
      (hK_sub (ht_sub z hz)) w
    have hev_sub := htend.eventually
      (Metric.closedBall_mem_nhds _ (by positivity : (0 : ℝ) < ε / 3))
    rw [nhds_induced, Filter.eventually_comap] at hev_sub
    filter_upwards [nhdsWithin_le_nhds hev_sub] with ν hνU hν
    simpa [Metric.mem_closedBall, dist_eq_norm] using hνU ⟨ν, hν⟩ rfl
  filter_upwards [(Filter.eventually_all_finset t).mpr hpt] with ν hν_all hν z hz
  obtain ⟨z₀, hz₀t, hz_ball⟩ := Set.mem_iUnion₂.mp (hcov hz)
  have hz₀K : z₀ ∈ K := ht_sub z₀ hz₀t
  have hdist : ‖z - z₀‖ < η := by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
  have hLip : ∀ (u : ℝ) (hu : 0 ≤ u),
      ‖LinearPMap.resolvent ((S u).complexGenerator (hS u hu)) z w -
        LinearPMap.resolvent ((S u).complexGenerator (hS u hu)) z₀ w‖ ≤ ε / 3 := fun u hu ↦ by
    rw [← sub_apply]
    calc ‖(LinearPMap.resolvent ((S u).complexGenerator (hS u hu)) z -
          LinearPMap.resolvent ((S u).complexGenerator (hS u hu)) z₀) w‖
        ≤ (B ^ 2 * ‖z - z₀‖) * ‖w‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
            (norm_resolvent_sub_resolvent_le_uniform (hS u hu) (hb u hu) hm
              (hm_le z hz) (hm_le z₀ hz₀K)) (norm_nonneg w))
      _ = (B ^ 2 * ‖w‖) * ‖z - z₀‖ := by ring
      _ ≤ L * η := mul_le_mul (by linarith) hdist.le (norm_nonneg _) hL_pos.le
      _ = ε / 3 := by dsimp [η]; field_simp [hL_pos.ne']
  have hLip0 : ‖LinearPMap.resolvent ((S 0).complexGenerator (hS 0 le_rfl)) z₀ w -
      LinearPMap.resolvent ((S 0).complexGenerator (hS 0 le_rfl)) z w‖ ≤ ε / 3 := by
    rw [norm_sub_rev]; exact hLip 0 le_rfl
  calc ‖LinearPMap.resolvent ((S ν).complexGenerator (hS ν hν)) z w -
        LinearPMap.resolvent ((S 0).complexGenerator (hS 0 le_rfl)) z w‖
      = ‖(LinearPMap.resolvent ((S ν).complexGenerator (hS ν hν)) z w -
            LinearPMap.resolvent ((S ν).complexGenerator (hS ν hν)) z₀ w) +
          (LinearPMap.resolvent ((S ν).complexGenerator (hS ν hν)) z₀ w -
            LinearPMap.resolvent ((S 0).complexGenerator (hS 0 le_rfl)) z₀ w) +
          (LinearPMap.resolvent ((S 0).complexGenerator (hS 0 le_rfl)) z₀ w -
            LinearPMap.resolvent ((S 0).complexGenerator (hS 0 le_rfl)) z w)‖ := by
          congr 1; abel
    _ ≤ ε / 3 + ε / 3 + ε / 3 := norm_add₃_le.trans
          (add_le_add (add_le_add (hLip ν hν) (hν_all z₀ hz₀t hν)) hLip0)
    _ = ε := by ring

/-- **Uniform Operator-Norm Convergence of `R(z, A_ν) ∘L C` on Compacts**: when `C : X →L[ℂ] X` is
compact, `R(z, A_ν) ∘L C → R(z, A_0) ∘L C` in operator norm uniformly on any compact subset
`K ⊆ {z : ℂ | ω < z.re}` as `ν → 0⁺`. -/
theorem tendstoUniformlyOn_resolvent_comp_compact
    {S : ℝ → StronglyContinuousSemigroup X} (hS : ∀ ν ≥ 0, (S ν).IsComplexLinear)
    {ω M : ℝ} (hb : ∀ ν ≥ 0, (S ν).HasGrowthBound ω M)
    (hcont : ∀ τ : ℝ, 0 ≤ τ → ∀ w : X,
      Tendsto (fun ν ↦ (S ν).realOperator τ w) (𝓝[≥] 0) (𝓝 ((S 0).realOperator τ w)))
    {C : X →L[ℂ] X} (hC : IsCompactOperator C)
    {K : Set ℂ} (hK_comp : IsCompact K) (hK_sub : K ⊆ {z : ℂ | ω < z.re}) :
    ∀ ε > 0, ∀ᶠ ν in 𝓝[≥] (0 : ℝ), ∀ (hν : 0 ≤ ν), ∀ z ∈ K,
      ‖LinearPMap.resolvent ((S ν).complexGenerator (hS ν hν)) z ∘L C -
        LinearPMap.resolvent ((S 0).complexGenerator (hS 0 le_rfl)) z ∘L C‖ ≤ ε := by
  intro ε hε
  obtain ⟨m, hm, hm_le⟩ := exists_pos_le_re_sub_of_isCompact hK_comp hK_sub
  set B : ℝ := M / m
  have hB_pos : 0 < B := div_pos (by linarith [(hb 0 le_rfl).one_le]) hm
  set δy : ℝ := ε / (6 * B)
  have hδy_pos : 0 < δy := by positivity
  have hY_comp : IsCompact (closure (C '' Metric.closedBall (0 : X) 1)) :=
    hC.isCompact_closure_image_closedBall (f := C.toLinearMap) 1
  obtain ⟨t, _, hcov⟩ := hY_comp.elim_nhds_subcover _ fun y _ ↦ Metric.ball_mem_nhds y hδy_pos
  have hpt : ∀ y ∈ t, ∀ᶠ ν in 𝓝[≥] (0 : ℝ), ∀ (hν : 0 ≤ ν), ∀ z ∈ K,
      ‖LinearPMap.resolvent ((S ν).complexGenerator (hS ν hν)) z y -
        LinearPMap.resolvent ((S 0).complexGenerator (hS 0 le_rfl)) z y‖ ≤ ε / 3 :=
    fun y _ ↦ tendstoUniformlyOn_resolvent_apply hS hb hcont hK_comp hK_sub y (ε / 3)
      (by positivity)
  filter_upwards [(Filter.eventually_all_finset t).mpr hpt] with ν hν_all hν z hz
  refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun x ↦ ?_
  by_cases hx : x = 0
  · subst hx; simp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : X := (‖x‖ : ℂ)⁻¹ • x
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    exact inv_mul_cancel₀ hx_pos.ne'
  obtain ⟨y, hyt, hy_ball⟩ := Set.mem_iUnion₂.mp
    (hcov (subset_closure ⟨u, by simp [Metric.mem_closedBall, hu_norm], rfl⟩))
  have hdy : ‖C u - y‖ < δy := by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
  set Rν := LinearPMap.resolvent ((S ν).complexGenerator (hS ν hν)) z
  set R₀ := LinearPMap.resolvent ((S 0).complexGenerator (hS 0 le_rfl)) z
  have hRν : ‖Rν‖ ≤ B := norm_resolvent_le_uniform (hS ν hν) (hb ν hν) hm (hm_le z hz)
  have hR₀ : ‖R₀‖ ≤ B := norm_resolvent_le_uniform (hS 0 le_rfl) (hb 0 le_rfl) hm (hm_le z hz)
  have hunit : ‖(Rν ∘L C - R₀ ∘L C) u‖ ≤ ε := by
    have hsplit : (Rν ∘L C - R₀ ∘L C) u = Rν (C u - y) + (Rν y - R₀ y) + R₀ (y - C u) := by
      simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]; abel
    have h1 : ‖Rν (C u - y)‖ ≤ ε / 6 :=
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hRν hdy.le (norm_nonneg _) hB_pos.le)).trans_eq
        (by dsimp [δy]; field_simp [hB_pos.ne'])
    have h3 : ‖R₀ (y - C u)‖ ≤ ε / 6 := by
      calc ‖R₀ (y - C u)‖ ≤ ‖R₀‖ * ‖y - C u‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖R₀‖ * ‖C u - y‖ := by rw [norm_sub_rev]
        _ ≤ B * δy := mul_le_mul hR₀ hdy.le (norm_nonneg _) hB_pos.le
        _ = ε / 6 := by dsimp [δy]; field_simp [hB_pos.ne']
    rw [hsplit]
    exact norm_add₃_le.trans (by linarith [hν_all y hyt hν z hz])
  have hxu : x = (‖x‖ : ℂ) • u := by
    simp [u, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx_pos.ne')]
  calc ‖(Rν ∘L C - R₀ ∘L C) x‖
      = ‖(‖x‖ : ℂ) • (Rν ∘L C - R₀ ∘L C) u‖ := by conv_lhs => rw [hxu, map_smul]
    _ = ‖x‖ * ‖(Rν ∘L C - R₀ ∘L C) u‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    _ ≤ ‖x‖ * ε := mul_le_mul_of_nonneg_left hunit hx_pos.le
    _ = ε * ‖x‖ := mul_comm _ _

end UniformResolventConvergence

/-! ### Section 4: Vishik spectral persistence (general growth bound) -/

section SpectralPersistence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private lemma isUnit_and_norm_inverse_sub_le {R : Type*} [NormedRing R] [HasSummableGeomSeries R]
    {a b : R} (ha : IsUnit a) {M : ℝ} (hM : 0 < M) (ha_inv : ‖Ring.inverse a‖ ≤ M)
    (hab : ‖b - a‖ ≤ (2 * M)⁻¹) :
    IsUnit b ∧ ‖Ring.inverse b‖ ≤ 2 * M ∧
      ‖Ring.inverse b - Ring.inverse a‖ ≤ 2 * M ^ 2 * ‖b - a‖ := by
  rcases subsingleton_or_nontrivial R with hsub | _
  · rw [Subsingleton.elim b a]
    exact ⟨ha, by linarith [norm_nonneg (Ring.inverse a)], by simp⟩
  · let u : Rˣ := ha.unit
    have hu_val : (u : R) = a := ha.unit_spec
    have hu_inv : (↑u⁻¹ : R) = Ring.inverse a := by rw [← hu_val, Ring.inverse_unit]
    have hlt : ‖b - (u : R)‖ < ‖(↑u⁻¹ : R)‖⁻¹ := by
      rw [hu_val]
      calc ‖b - a‖ ≤ (2 * M)⁻¹ := hab
        _ < M⁻¹ := by rw [inv_lt_inv₀ (by linarith) hM]; linarith
        _ ≤ ‖(↑u⁻¹ : R)‖⁻¹ := inv_anti₀ (Units.norm_pos u⁻¹) (hu_inv.symm ▸ ha_inv)
    let v : Rˣ := u.ofNearby b hlt
    have hv_val : (v : R) = b := rfl
    have hv_inv : (↑v⁻¹ : R) = Ring.inverse b := by rw [← hv_val, Ring.inverse_unit]
    have hdiff_id : (↑v⁻¹ : R) - (↑u⁻¹ : R) = (↑v⁻¹ : R) * (a - b) * (↑u⁻¹ : R) := by
      rw [← hu_val, ← hv_val]
      simp only [mul_sub, sub_mul, mul_assoc, Units.mul_inv, Units.inv_mul, mul_one, one_mul]
    have hdiff_norm : ‖(↑v⁻¹ : R) - (↑u⁻¹ : R)‖ ≤ ‖(↑v⁻¹ : R)‖ * ‖b - a‖ * M := by
      rw [hdiff_id]
      calc ‖(↑v⁻¹ : R) * (a - b) * (↑u⁻¹ : R)‖
          ≤ ‖(↑v⁻¹ : R) * (a - b)‖ * ‖(↑u⁻¹ : R)‖ := norm_mul_le _ _
        _ ≤ (‖(↑v⁻¹ : R)‖ * ‖a - b‖) * ‖(↑u⁻¹ : R)‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ = ‖(↑v⁻¹ : R)‖ * ‖b - a‖ * ‖(↑u⁻¹ : R)‖ := by rw [norm_sub_rev]
        _ ≤ ‖(↑v⁻¹ : R)‖ * ‖b - a‖ * M := mul_le_mul_of_nonneg_left
            (hu_inv.symm ▸ ha_inv) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hhalf : ‖b - a‖ * M ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right hab hM.le).trans_eq (by field_simp [hM.ne'])
    have hv_bound : ‖(↑v⁻¹ : R)‖ ≤ 2 * M := by
      have htri : ‖(↑v⁻¹ : R)‖ ≤ ‖(↑u⁻¹ : R)‖ + ‖(↑v⁻¹ : R) - (↑u⁻¹ : R)‖ := by
        simpa [add_sub_cancel] using norm_add_le (↑u⁻¹ : R) ((↑v⁻¹ : R) - (↑u⁻¹ : R))
      have hprod : ‖(↑v⁻¹ : R)‖ * ‖b - a‖ * M ≤ ‖(↑v⁻¹ : R)‖ * (1 / 2) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hhalf (norm_nonneg _)
      linarith [hu_inv.symm ▸ ha_inv]
    refine ⟨hv_val ▸ v.isUnit, hv_inv ▸ hv_bound, ?_⟩
    rw [← hv_inv, ← hu_inv]
    calc ‖(↑v⁻¹ : R) - (↑u⁻¹ : R)‖
        ≤ ‖(↑v⁻¹ : R)‖ * ‖b - a‖ * M := hdiff_norm
      _ ≤ (2 * M) * ‖b - a‖ * M := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hv_bound (norm_nonneg _)) hM.le
      _ = 2 * M ^ 2 * ‖b - a‖ := by ring

private lemma isConnected_halfPlane (ω : ℝ) : IsConnected {z : ℂ | ω < z.re} := by
  refine Convex.isConnected ?_ ⟨((ω + 1 : ℝ) : ℂ), by simp⟩
  intro x hx y hy a b ha hb hab
  change ω < (a • x + b • y).re
  simp only [Set.mem_ofPred_eq] at hx hy
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  by_cases ha0 : a = 0
  · subst ha0; have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : a * ω < a * x.re := mul_lt_mul_of_pos_left hx ha_pos
    have h2 : b * ω ≤ b * y.re := mul_le_mul_of_nonneg_left hy.le hb
    have hsum : a * ω + b * ω = ω := by rw [← add_mul, hab, one_mul]
    linarith

private lemma exists_isolated_circle_of_eigenpair
    {S₀ : StronglyContinuousSemigroup X} (hS₀ : S₀.IsComplexLinear)
    {ω M : ℝ} (hb₀ : S₀.HasGrowthBound ω M) {C : X →L[ℂ] X} (hC : IsCompactOperator C)
    {μ₀ : ℂ} (hμ₀ : ω < μ₀.re) {w₀ : X} (hw₀_ne : w₀ ≠ 0)
    (hw₀_dom : w₀ ∈ (S₀.complexGenerator hS₀).domain)
    (hw₀_eig : S₀.complexGenerator hS₀ ⟨w₀, hw₀_dom⟩ + C w₀ = μ₀ • w₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < δ ∧ Metric.closedBall μ₀ r ⊆ {z : ℂ | ω < z.re} ∧
      (∀ z ∈ Metric.sphere μ₀ r,
        IsUnit (1 - LinearPMap.resolvent (S₀.complexGenerator hS₀) z ∘L C)) ∧
      ∃ M_inv : ℝ, 0 < M_inv ∧ ∀ z ∈ Metric.sphere μ₀ r,
        ‖Ring.inverse (1 - LinearPMap.resolvent (S₀.complexGenerator hS₀) z ∘L C)‖ ≤ M_inv := by
  set U : Set ℂ := {z : ℂ | ω < z.re}
  set R₀ : ℂ → X →L[ℂ] X := LinearPMap.resolvent (S₀.complexGenerator hS₀)
  set K₀ : ℂ → X →L[ℂ] X := fun z ↦ R₀ z ∘L C
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hK₀_diff : DifferentiableOn ℂ K₀ U :=
    (((ContinuousLinearMap.compL ℂ X X X).flip C).differentiable).comp_differentiableOn
      (S₀.analyticOnNhd_resolvent_complexGenerator hS₀ hb₀).differentiableOn
  have hK₀_comp : ∀ z ∈ U, IsCompactOperator (K₀ z) := fun z _ ↦ hC.clm_comp (R₀ z)
  have hMC : 0 ≤ M * ‖C‖ := mul_nonneg (zero_le_one.trans hb₀.one_le) (norm_nonneg C)
  set zstar : ℂ := ((ω + M * ‖C‖ + 1 : ℝ) : ℂ)
  have hzstar_mem : zstar ∈ U := by change ω < zstar.re; simp [zstar]; linarith
  have hzstar_unit : IsUnit (1 - K₀ zstar) := by
    have hR := S₀.norm_resolvent_complexGenerator_le hS₀ hb₀ hzstar_mem
    rw [show zstar.re - ω = M * ‖C‖ + 1 by simp [zstar]; ring] at hR
    have hnorm : ‖K₀ zstar‖ < 1 :=
      calc ‖K₀ zstar‖ ≤ ‖R₀ zstar‖ * ‖C‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (M / (M * ‖C‖ + 1)) * ‖C‖ := mul_le_mul_of_nonneg_right hR (norm_nonneg C)
        _ = (M * ‖C‖) / (M * ‖C‖ + 1) := by ring
        _ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    exact (Units.oneSub (K₀ zstar) hnorm).isUnit
  have hnot_all : ¬ ∀ z ∈ U, Module.End.HasEigenvalue (K₀ z : Module.End ℂ X) 1 := by
    intro hall
    have hspec := ((hK₀_comp zstar hzstar_mem).hasEigenvalue_iff_mem_spectrum one_ne_zero).mp
      (hall zstar hzstar_mem)
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, one_smul] at hspec
    exact hspec hzstar_unit
  rcases (PaperLib.ContinuousLinearMap.analytic_fredholm_one_sub_compact
      hU_open (isConnected_halfPlane ω) hK₀_diff hK₀_comp).resolve_left hnot_all with
    ⟨_, _, _, _, _, hDiffInv, _, hLaur⟩
  have hμ₀_sing : μ₀ ∈ {z ∈ U | ¬ IsUnit (1 - K₀ z)} := by
    refine ⟨hμ₀, fun hu ↦ ?_⟩
    have hfix : R₀ μ₀ (C w₀) = w₀ := (eigenpair_add_iff_resolvent_comp
      (S₀.mem_resolventSet_complexGenerator hS₀ hb₀ hμ₀) w₀).mp ⟨hw₀_dom, hw₀_eig⟩
    have hker : (1 - K₀ μ₀) w₀ = 0 := by simp [K₀, hfix]
    have hw0 : Ring.inverse (1 - K₀ μ₀) ((1 - K₀ μ₀) w₀) = w₀ := by
      simpa [ContinuousLinearMap.mul_def] using
        congrArg (fun T : X →L[ℂ] X ↦ T w₀) (Ring.inverse_mul_cancel (1 - K₀ μ₀) hu)
    rw [hker, map_zero] at hw0
    exact hw₀_ne hw0.symm
  obtain ⟨_, _, _, _, _, _, W, hW_open, hμ₀W, hWU, hWS, _⟩ := hLaur μ₀ hμ₀_sing
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hW_open μ₀ hμ₀W
  set r : ℝ := min (ρ / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (by linarith) (by linarith)
  have hcb_sub_W : Metric.closedBall μ₀ r ⊆ W :=
    (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))).trans hρ_sub
  have hcb_sub_U : Metric.closedBall μ₀ r ⊆ U := hcb_sub_W.trans hWU
  have hsphere_unit : ∀ z ∈ Metric.sphere μ₀ r, IsUnit (1 - K₀ z) := fun z hz ↦ by
    have hzW : z ∈ W := hcb_sub_W (Metric.sphere_subset_closedBall hz)
    have hzne : z ≠ μ₀ := fun heq ↦ by subst heq; simp at hz; linarith
    by_contra hnu
    exact hzne (Set.mem_singleton_iff.mp (hWS ▸ ⟨hzW, hWU hzW, hnu⟩))
  obtain ⟨C₀, hC₀⟩ := (isCompact_sphere μ₀ r).exists_bound_of_continuousOn
    (hDiffInv.continuousOn.mono fun z hz ↦
      ⟨hcb_sub_U (Metric.sphere_subset_closedBall hz), fun h ↦ h.2 (hsphere_unit z hz)⟩)
  exact ⟨r, hr_pos, (min_le_right _ _).trans_lt (by linarith), hcb_sub_U, hsphere_unit,
    max C₀ 1, by positivity, fun z hz ↦ (hC₀ z hz).trans (le_max_left _ _)⟩

private lemma exists_eigenpair_of_not_isUnit_one_sub_resolvent_comp
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {ω M : ℝ} (hb : S.HasGrowthBound ω M) {C : X →L[ℂ] X} (hC : IsCompactOperator C)
    {z : ℂ} (hz : ω < z.re)
    (hnu : ¬ IsUnit (1 - LinearPMap.resolvent (S.complexGenerator hS) z ∘L C)) :
    ∃ (w : X) (hw : w ∈ (S.complexGenerator hS).domain),
      w ≠ 0 ∧ S.complexGenerator hS ⟨w, hw⟩ + C w = z • w := by
  set K := LinearPMap.resolvent (S.complexGenerator hS) z ∘L C
  have hspec : (1 : ℂ) ∈ spectrum ℂ K := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, one_smul]; exact hnu
  obtain ⟨w, hw⟩ := (((hC.clm_comp _).hasEigenvalue_iff_mem_spectrum one_ne_zero).mpr
    hspec).exists_hasEigenvector
  exact (eigenpair_complexGenerator_add_iff S hS hb C hz).mpr
    ⟨w, hw.2, by simpa [K] using hw.apply_eq_smul⟩

/-- **Vishik Spectral Persistence Theorem (general growth bound)**:
Let `(S ν)_{ν ≥ 0}` be a family of complex-linear `C₀`-semigroups on a complex Banach space `X`
satisfying a uniform growth bound `(ω, M)` and strongly right-continuous at `ν = 0`, and let
`C : X →L[ℂ] X` be compact. If `μ₀ ∈ ℂ` satisfies `ω < μ₀.re` and `w₀ ≠ 0` is an eigenvector of
`A₀ + C` for `μ₀`, then for every `δ > 0`, eventually for `ν` in `𝓝[≥] 0`, `A_ν + C` admits an
eigenvalue `z_ν` with `‖z_ν - μ₀‖ < δ` (and `ω < z_ν.re`) and a nonzero eigenvector `w_ν`. -/
theorem exists_eigenpair_near_of_compact_perturbation
    {S : ℝ → StronglyContinuousSemigroup X} (hS : ∀ ν ≥ 0, (S ν).IsComplexLinear)
    {ω M : ℝ} (hb : ∀ ν ≥ 0, (S ν).HasGrowthBound ω M)
    (hcont : ∀ τ : ℝ, 0 ≤ τ → ∀ w : X,
      Tendsto (fun ν ↦ (S ν).realOperator τ w) (𝓝[≥] 0) (𝓝 ((S 0).realOperator τ w)))
    {C : X →L[ℂ] X} (hC : IsCompactOperator C)
    {μ₀ : ℂ} (hμ₀ : ω < μ₀.re) {w₀ : X} (hw₀_ne : w₀ ≠ 0)
    (hw₀_dom : w₀ ∈ ((S 0).complexGenerator (hS 0 le_rfl)).domain)
    (hw₀_eig : (S 0).complexGenerator (hS 0 le_rfl) ⟨w₀, hw₀_dom⟩ + C w₀ = μ₀ • w₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ν in 𝓝[≥] (0 : ℝ), ∀ (hν : 0 ≤ ν),
      ∃ z : ℂ, ‖z - μ₀‖ < δ ∧ ω < z.re ∧
        ∃ (w : X) (hw : w ∈ ((S ν).complexGenerator (hS ν hν)).domain),
          w ≠ 0 ∧ (S ν).complexGenerator (hS ν hν) ⟨w, hw⟩ + C w = z • w := by
  obtain ⟨r, hr_pos, hr_lt_δ, hcb_sub, hsphere_unit, M_inv, hMinv_pos, hMinv_le⟩ :=
    exists_isolated_circle_of_eigenpair (hS 0 le_rfl) (hb 0 le_rfl) hC hμ₀ hw₀_ne hw₀_dom hw₀_eig hδ
  have hsphere_comp : IsCompact (Metric.sphere μ₀ r) := isCompact_sphere μ₀ r
  have hsphere_sub : Metric.sphere μ₀ r ⊆ {z : ℂ | ω < z.re} :=
    Metric.sphere_subset_closedBall.trans hcb_sub
  obtain ⟨m, hm_pos, hm_le⟩ := exists_pos_le_re_sub_of_isCompact hsphere_comp hsphere_sub
  set B₀ : ℝ := M / m
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  set εQ : ℝ := ‖w₀‖ / (2 * r)
  have hεQ_pos : 0 < εQ := by positivity
  set ε₁ : ℝ := min (2 * M_inv)⁻¹ (εQ / (4 * M_inv ^ 2 * (B₀ * ‖w₀‖ + 1)))
  set ε₂ : ℝ := εQ / (4 * M_inv)
  have hB₀_nn : 0 ≤ B₀ := div_nonneg (zero_le_one.trans (hb 0 le_rfl).one_le) hm_pos.le
  set R₀ : ℂ → X →L[ℂ] X := LinearPMap.resolvent ((S 0).complexGenerator (hS 0 le_rfl))
  set K₀ : ℂ → X →L[ℂ] X := fun z ↦ R₀ z ∘L C
  set Q₀ : ℂ → X := fun z ↦ Ring.inverse (1 - K₀ z) (R₀ z w₀)
  have hQ₀_eq : Set.EqOn Q₀ (fun z ↦ (z - μ₀)⁻¹ • w₀) (Metric.sphere μ₀ r) := fun z hz ↦
    ringInverse_one_sub_resolvent_comp_apply_of_eigenpair
      ((S 0).mem_resolventSet_complexGenerator (hS 0 le_rfl) (hb 0 le_rfl) (hsphere_sub hz))
      (fun heq ↦ by subst heq; simp at hz; linarith)
      hw₀_dom hw₀_eig (hsphere_unit z hz)
  have hQ₀_int : CircleIntegrable Q₀ μ₀ r := ContinuousOn.circleIntegrable hr_pos.le <|
    (((continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦ sub_ne_zero.mpr fun heq ↦ by
      subst heq; simp at hz; linarith).smul continuousOn_const).congr hQ₀_eq
  have hI₀ : (∮ z in C(μ₀, r), Q₀ z) = (2 * ↑π * I : ℂ) • w₀ := by
    rw [circleIntegral.integral_congr hr_pos.le hQ₀_eq, circleIntegral.integral_smul_const,
      circleIntegral.integral_sub_center_inv μ₀ hr_pos.ne']
  have hK_unif := tendstoUniformlyOn_resolvent_comp_compact hS hb hcont hC hsphere_comp hsphere_sub
    ε₁ (lt_min (by positivity) (by positivity))
  have hR_unif := tendstoUniformlyOn_resolvent_apply hS hb hcont hsphere_comp hsphere_sub w₀
    ε₂ (by positivity)
  filter_upwards [hK_unif, hR_unif] with ν hKν hRν hν
  set Rν : ℂ → X →L[ℂ] X := LinearPMap.resolvent ((S ν).complexGenerator (hS ν hν))
  set Kν : ℂ → X →L[ℂ] X := fun z ↦ Rν z ∘L C
  set Qν : ℂ → X := fun z ↦ Ring.inverse (1 - Kν z) (Rν z w₀)
  have hpert : ∀ z ∈ Metric.sphere μ₀ r, IsUnit (1 - Kν z) ∧ ‖Qν z - Q₀ z‖ ≤ εQ := fun z hz ↦ by
    have hsub_norm : ‖(1 - Kν z) - (1 - K₀ z)‖ ≤ ε₁ := by
      rw [show (1 - Kν z) - (1 - K₀ z) = -(Kν z - K₀ z) by abel, norm_neg]
      exact hKν hν z hz
    have hinv_est := isUnit_and_norm_inverse_sub_le (hsphere_unit z hz) hMinv_pos (hMinv_le z hz)
      (hsub_norm.trans (min_le_left _ _))
    refine ⟨hinv_est.1, ?_⟩
    have hsplit : Qν z - Q₀ z = Ring.inverse (1 - Kν z) (Rν z w₀ - R₀ z w₀) +
        (Ring.inverse (1 - Kν z) - Ring.inverse (1 - K₀ z)) (R₀ z w₀) := by
      simp only [Qν, Q₀, map_sub, sub_apply]; abel
    have h1 : ‖Ring.inverse (1 - Kν z) (Rν z w₀ - R₀ z w₀)‖ ≤ εQ / 2 :=
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hinv_est.2.1 (hRν hν z hz)
        (norm_nonneg _) (by positivity))).trans_eq
        (by dsimp [ε₂]; field_simp [hMinv_pos.ne']; ring)
    have hR₀w : ‖R₀ z w₀‖ ≤ B₀ * ‖w₀‖ := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right
        (norm_resolvent_le_uniform (hS 0 le_rfl) (hb 0 le_rfl) hm_pos (hm_le z hz))
        (norm_nonneg w₀))
    have h2 : ‖(Ring.inverse (1 - Kν z) - Ring.inverse (1 - K₀ z)) (R₀ z w₀)‖ ≤ εQ / 2 := by
      have hε₁_le : ε₁ ≤ εQ / (4 * M_inv ^ 2 * (B₀ * ‖w₀‖ + 1)) := min_le_right _ _
      calc ‖(Ring.inverse (1 - Kν z) - Ring.inverse (1 - K₀ z)) (R₀ z w₀)‖
          ≤ ‖Ring.inverse (1 - Kν z) - Ring.inverse (1 - K₀ z)‖ * ‖R₀ z w₀‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (2 * M_inv ^ 2 * ε₁) * (B₀ * ‖w₀‖ + 1) := mul_le_mul
            (hinv_est.2.2.trans (mul_le_mul_of_nonneg_left hsub_norm (by positivity)))
            (by linarith) (norm_nonneg _) (by positivity)
        _ ≤ (2 * M_inv ^ 2 * (εQ / (4 * M_inv ^ 2 * (B₀ * ‖w₀‖ + 1)))) * (B₀ * ‖w₀‖ + 1) := by
            gcongr
        _ = εQ / 2 := by
            have hden : B₀ * ‖w₀‖ + 1 ≠ 0 := by positivity
            field_simp [hMinv_pos.ne', hden]; ring
    rw [hsplit]; exact (norm_add_le _ _).trans (by linarith)
  have hQν_diff_at : ∀ z, z ∈ {w : ℂ | ω < w.re} → IsUnit (1 - Kν z) →
      DifferentiableAt ℂ Qν z := fun z hzU hunit ↦ by
    have hR_at : DifferentiableAt ℂ Rν z :=
      ((S ν).analyticOnNhd_resolvent_complexGenerator (hS ν hν) (hb ν hν) z hzU).differentiableAt
    have hK_at : DifferentiableAt ℂ Kν z :=
      (((ContinuousLinearMap.compL ℂ X X X).flip C).differentiable _).comp z hR_at
    exact ((differentiableAt_inverse hunit).comp z
      ((differentiableAt_const 1).sub hK_at)).clm_apply
      (hR_at.clm_apply (differentiableAt_const w₀))
  have hQν_int : CircleIntegrable Qν μ₀ r := ContinuousOn.circleIntegrable hr_pos.le fun z hz ↦
    (hQν_diff_at z (hsphere_sub hz) (hpert z hz).1).continuousAt.continuousWithinAt
  have hIν_ne : (∮ z in C(μ₀, r), Qν z) ≠ 0 := fun hzero ↦ by
    have hsub_le : ‖(∮ z in C(μ₀, r), Qν z) - (∮ z in C(μ₀, r), Q₀ z)‖ ≤ 2 * π * r * εQ := by
      rw [← circleIntegral.integral_sub hQν_int hQ₀_int]
      exact circleIntegral.norm_integral_le_of_norm_le_const hr_pos.le fun z hz ↦ (hpert z hz).2
    rw [hzero, zero_sub, norm_neg, hI₀, norm_smul,
      show ‖(2 * ↑π * I : ℂ)‖ = 2 * π by
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le],
      show 2 * π * r * εQ = π * ‖w₀‖ by dsimp [εQ]; field_simp [hr_pos.ne']] at hsub_le
    linarith [mul_pos Real.pi_pos hw₀_pos]
  have hex_sing : ∃ z ∈ Metric.closedBall μ₀ r, ¬ IsUnit (1 - Kν z) := by
    by_contra hall
    push Not at hall
    have hdiff_cl : DiffContOnCl ℂ Qν (Metric.ball μ₀ r) :=
      ⟨fun z hz ↦ (hQν_diff_at z (hcb_sub (Metric.ball_subset_closedBall hz))
          (hall z (Metric.ball_subset_closedBall hz))).differentiableWithinAt,
        fun z hz ↦ (hQν_diff_at z (hcb_sub (Metric.closure_ball_subset_closedBall hz))
          (hall z (Metric.closure_ball_subset_closedBall hz))).continuousAt.continuousWithinAt⟩
    exact hIν_ne (hdiff_cl.circleIntegral_eq_zero hr_pos.le)
  obtain ⟨z, hz_cb, hnu⟩ := hex_sing
  exact ⟨z, (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz_cb : ‖z - μ₀‖ ≤ r).trans_lt
      hr_lt_δ, hcb_sub hz_cb,
    exists_eigenpair_of_not_isUnit_one_sub_resolvent_comp (hS ν hν) (hb ν hν) hC (hcb_sub hz_cb)
      hnu⟩

/-- Concrete `Set.Ioc 0 ν₀` extraction from `exists_eigenpair_near_of_compact_perturbation`: for
every `δ > 0` and every `ν₀ > 0`, there exists `ν ∈ Set.Ioc 0 ν₀` admitting an eigenpair `(z, w)`
of `A_ν + C` with `‖z - μ₀‖ < δ`, `ω < z.re`, and `w ≠ 0`. -/
theorem exists_mem_Ioc_eigenpair_near_of_compact_perturbation
    {S : ℝ → StronglyContinuousSemigroup X} (hS : ∀ ν ≥ 0, (S ν).IsComplexLinear)
    {ω M : ℝ} (hb : ∀ ν ≥ 0, (S ν).HasGrowthBound ω M)
    (hcont : ∀ τ : ℝ, 0 ≤ τ → ∀ w : X,
      Tendsto (fun ν ↦ (S ν).realOperator τ w) (𝓝[≥] 0) (𝓝 ((S 0).realOperator τ w)))
    {C : X →L[ℂ] X} (hC : IsCompactOperator C)
    {μ₀ : ℂ} (hμ₀ : ω < μ₀.re) {w₀ : X} (hw₀_ne : w₀ ≠ 0)
    (hw₀_dom : w₀ ∈ ((S 0).complexGenerator (hS 0 le_rfl)).domain)
    (hw₀_eig : (S 0).complexGenerator (hS 0 le_rfl) ⟨w₀, hw₀_dom⟩ + C w₀ = μ₀ • w₀)
    {δ ν₀ : ℝ} (hδ : 0 < δ) (hν₀ : 0 < ν₀) :
    ∃ (ν : ℝ) (hν : ν ∈ Set.Ioc 0 ν₀),
      ∃ z : ℂ, ‖z - μ₀‖ < δ ∧ ω < z.re ∧
        ∃ (w : X) (hw : w ∈ ((S ν).complexGenerator (hS ν hν.1.le)).domain),
          w ≠ 0 ∧ (S ν).complexGenerator (hS ν hν.1.le) ⟨w, hw⟩ + C w = z • w := by
  have hev := exists_eigenpair_near_of_compact_perturbation hS hb hcont hC hμ₀ hw₀_ne
    hw₀_dom hw₀_eig hδ
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hε_imp⟩ := hev
  set ν : ℝ := min (ε / 2) ν₀
  have hν_pos : 0 < ν := lt_min (by linarith) hν₀
  have hν_ball : dist ν 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hν_pos]
    exact (min_le_left _ _).trans_lt (by linarith)
  exact ⟨ν, ⟨hν_pos, min_le_right _ _⟩, hε_imp hν_ball hν_pos.le hν_pos.le⟩

end SpectralPersistence

/-! ### Section 5: Contraction semigroup corollary -/

section ContractionCorollary

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Contraction Semigroup Spectral Persistence**: specialization of Vishik's spectral
persistence theorem to a family `(S ν)_{ν ≥ 0}` of complex-linear contraction semigroups on an
arbitrary complex Banach space `X` (`ω = 0`, `M = 1`, `δ = μ₀.re / 2`). Given `0 < μ₀.re` and a
nonzero eigenvector `w₀` of `A₀ + C`, for every `ν₀ > 0` there exist `ν ∈ (0, ν₀]`, `z : ℂ` with
`μ₀.re / 2 < z.re`, and a nonzero eigenvector `w ∈ D(A_ν)` with `(A_ν + C) w = z • w`. -/
theorem exists_eigenpair_of_contraction_compact_perturbation
    {S : ℝ → ContractionSemigroup X}
    (hS : ∀ ν ≥ 0, (S ν).toStronglyContinuousSemigroup.IsComplexLinear)
    (hcont : ∀ τ : ℝ, 0 ≤ τ → ∀ w : X,
      Tendsto (fun ν ↦ (S ν).toStronglyContinuousSemigroup.realOperator τ w)
        (𝓝[≥] 0) (𝓝 ((S 0).toStronglyContinuousSemigroup.realOperator τ w)))
    {C : X →L[ℂ] X} (hC : IsCompactOperator C)
    {μ₀ : ℂ} (hμ₀ : 0 < μ₀.re) {w₀ : X} (hw₀_ne : w₀ ≠ 0)
    (hw₀_dom : w₀ ∈ ((S 0).toStronglyContinuousSemigroup.complexGenerator (hS 0 le_rfl)).domain)
    (hw₀_eig : (S 0).toStronglyContinuousSemigroup.complexGenerator (hS 0 le_rfl)
      ⟨w₀, hw₀_dom⟩ + C w₀ = μ₀ • w₀)
    {ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    ∃ (ν : ℝ) (hν : ν ∈ Set.Ioc 0 ν₀),
      ∃ z : ℂ, μ₀.re / 2 < z.re ∧
        ∃ (w : X) (hw : w ∈
            ((S ν).toStronglyContinuousSemigroup.complexGenerator (hS ν hν.1.le)).domain),
          w ≠ 0 ∧ (S ν).toStronglyContinuousSemigroup.complexGenerator (hS ν hν.1.le) ⟨w, hw⟩ +
            C w = z • w := by
  obtain ⟨ν, hν, z, hz_dist, _, w, hw, hw_ne, heig⟩ :=
    exists_mem_Ioc_eigenpair_near_of_compact_perturbation
      (S := fun ν ↦ (S ν).toStronglyContinuousSemigroup) hS
      (fun ν _ ↦ (S ν).hasGrowthBound) hcont hC hμ₀ hw₀_ne
      hw₀_dom hw₀_eig (by linarith : 0 < μ₀.re / 2) hν₀
  have h1 : (μ₀ - z).re ≤ ‖μ₀ - z‖ := Complex.re_le_norm (μ₀ - z)
  rw [Complex.sub_re, norm_sub_rev] at h1
  exact ⟨ν, hν, z, by linarith, w, hw, hw_ne, heig⟩

end ContractionCorollary

/-! ### Section 6: Complex-linearity helpers, positive witness, and sharpness counterexample -/

section Witnesses

/-- The identity `C₀`-semigroup on any complex normed space is complex-linear. -/
theorem StronglyContinuousSemigroup.id_isComplexLinear {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] : (StronglyContinuousSemigroup.id X).IsComplexLinear := by
  rw [StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t z x
  simp

private lemma linearPMap_apply_eq_zero_of_eq_zero {X : Type*} [AddCommGroup X] [Module ℝ X]
    {A : X →ₗ.[ℝ] X} (hA : A = 0) (x : A.domain) : A x = 0 := by
  subst hA; rfl

/-- **Concrete Positive Witness on `ℂ`**: for the contraction family
`S ν := (StronglyContinuousSemigroup.id ℂ).expShift ν` (`t ↦ e^{-ν t} id`) and compact perturbation
`C = id : ℂ →L[ℂ] ℂ`, `μ₀ = 1` with nonzero eigenvector `w₀ = 1` satisfies all hypotheses of
`exists_eigenpair_near_of_compact_perturbation`, yielding persistent eigenpairs with `z_ν.re > 1/2`
for every `ν₀ > 0`. -/
theorem spectralPersistence_positive_witness :
    let S : ℝ → StronglyContinuousSemigroup ℂ :=
      fun ν ↦ (StronglyContinuousSemigroup.id ℂ).expShift ν
    let hS : ∀ ν ≥ 0, (S ν).IsComplexLinear :=
      fun ν _ ↦ (StronglyContinuousSemigroup.id_isComplexLinear (X := ℂ)).expShift ν
    ∀ ν₀ : ℝ, 0 < ν₀ →
      ∃ (ν : ℝ) (hν : ν ∈ Set.Ioc 0 ν₀),
        ∃ z : ℂ, (1 : ℝ) / 2 < z.re ∧
          ∃ (w : ℂ) (hw : w ∈ ((S ν).complexGenerator (hS ν hν.1.le)).domain),
            w ≠ 0 ∧ (S ν).complexGenerator (hS ν hν.1.le) ⟨w, hw⟩ +
              ContinuousLinearMap.id ℂ ℂ w = z • w := by
  intro S hS ν₀ hν₀
  have hb : ∀ ν ≥ 0, (S ν).HasGrowthBound 0 1 := fun ν hν ↦
    ((StronglyContinuousSemigroup.id_hasGrowthBound (X := ℂ)).expShift (lambda := ν)).mono_omega
      (by linarith)
  have hcont : ∀ τ : ℝ, 0 ≤ τ → ∀ w : ℂ,
      Tendsto (fun ν ↦ (S ν).realOperator τ w) (𝓝[≥] 0) (𝓝 ((S 0).realOperator τ w)) := by
    intro τ hτ w
    have heq : (fun ν : ℝ ↦ (S ν).realOperator τ w) =
        fun ν : ℝ ↦ Real.exp (-(ν * τ)) • w := funext fun ν ↦ by
      simp [S, hτ, StronglyContinuousSemigroup.realOperator_def]
    rw [congrFun heq 0, heq]
    have hc : Continuous fun ν : ℝ ↦ Real.exp (-(ν * τ)) • w :=
      (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg).smul continuous_const
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hC : IsCompactOperator (ContinuousLinearMap.id ℂ ℂ) :=
    isCompactOperator_of_locallyCompactSpace_dom _
  have hS0 : S 0 = StronglyContinuousSemigroup.id ℂ := StronglyContinuousSemigroup.expShift_zero _
  have hw₀_dom : (1 : ℂ) ∈ ((S 0).complexGenerator (hS 0 le_rfl)).domain := by
    rw [StronglyContinuousSemigroup.complexGenerator_domain,
      StronglyContinuousSemigroup.mem_complexDomain_iff, hS0]
    exact StronglyContinuousSemigroup.mem_id_domain 1
  have hw₀_eig : (S 0).complexGenerator (hS 0 le_rfl) ⟨1, hw₀_dom⟩ +
      ContinuousLinearMap.id ℂ ℂ 1 = (1 : ℂ) • (1 : ℂ) := by
    rw [StronglyContinuousSemigroup.complexGenerator_apply]
    have hgen0 : (S 0).generator = 0 := by
      rw [hS0]
      exact StronglyContinuousSemigroup.id_generator_eq_zero
    rw [linearPMap_apply_eq_zero_of_eq_zero hgen0]; simp
  obtain ⟨ν, hν, z, hz_dist, _, w, hw, hw_ne, heig⟩ :=
    exists_mem_Ioc_eigenpair_near_of_compact_perturbation hS hb hcont hC
      (μ₀ := (1 : ℂ)) (by simp) one_ne_zero hw₀_dom hw₀_eig
      (δ := (1 : ℝ) / 2) (by norm_num) hν₀
  have h1 : ((1 : ℂ) - z).re ≤ ‖(1 : ℂ) - z‖ := Complex.re_le_norm _
  rw [Complex.sub_re, Complex.one_re, norm_sub_rev] at h1
  exact ⟨ν, hν, z, by linarith, w, hw, hw_ne, heig⟩

/-- **Sharpness Counterexample (`w₀ ≠ 0` is essential)**:
On `X = ℂ` with the constant identity contraction semigroup `S ν = id` (`A ν = 0`) and compact
operator `C = 0`, all hypotheses of `exists_eigenpair_of_contraction_compact_perturbation` except
`w₀ ≠ 0` are satisfied by `μ₀ = 1` (`0 < μ₀.re`) and `w₀ = 0`, yet no `ν ≥ 0` (hence no
`ν ∈ (0, ν₀]` for any `ν₀ > 0`) admits a nonzero eigenvector `w` with `z.re > 1 / 2` (in fact no
nonzero eigenvalue exists). -/
theorem spectralPersistence_zero_eigenvector_counterexample :
    let S : ℝ → ContractionSemigroup ℂ := fun _ ↦ ContractionSemigroup.id ℂ
    let hS : ∀ ν ≥ 0, (S ν).toStronglyContinuousSemigroup.IsComplexLinear :=
      fun _ _ ↦ by simpa [S] using StronglyContinuousSemigroup.id_isComplexLinear (X := ℂ)
    let C : ℂ →L[ℂ] ℂ := 0
    IsCompactOperator C ∧
    (∀ τ : ℝ, 0 ≤ τ → ∀ w : ℂ,
      Tendsto (fun ν ↦ (S ν).toStronglyContinuousSemigroup.realOperator τ w)
        (𝓝[≥] 0) (𝓝 ((S 0).toStronglyContinuousSemigroup.realOperator τ w))) ∧
    (0 < (1 : ℂ).re) ∧
    (∃ hw₀ : (0 : ℂ) ∈ ((S 0).toStronglyContinuousSemigroup.complexGenerator (hS 0 le_rfl)).domain,
      (S 0).toStronglyContinuousSemigroup.complexGenerator (hS 0 le_rfl) ⟨0, hw₀⟩ + C 0 =
        (1 : ℂ) • (0 : ℂ)) ∧
    ¬ ∃ (ν : ℝ) (hν : 0 ≤ ν) (z : ℂ),
        (1 : ℂ).re / 2 < z.re ∧
        ∃ (w : ℂ) (hw : w ∈
            ((S ν).toStronglyContinuousSemigroup.complexGenerator (hS ν hν)).domain),
          w ≠ 0 ∧ (S ν).toStronglyContinuousSemigroup.complexGenerator (hS ν hν) ⟨w, hw⟩ +
            C w = z • w := by
  intro S hS C
  have hzero_gen : ∀ (ν : ℝ) (hν : 0 ≤ ν) (w : ℂ)
      (hw : w ∈ ((S ν).toStronglyContinuousSemigroup.complexGenerator (hS ν hν)).domain),
      (S ν).toStronglyContinuousSemigroup.complexGenerator (hS ν hν) ⟨w, hw⟩ = 0 := by
    intro ν hν w hw
    rw [StronglyContinuousSemigroup.complexGenerator_apply]
    have hgen : (S ν).toStronglyContinuousSemigroup.generator = 0 := by
      simp [S, StronglyContinuousSemigroup.id_generator_eq_zero]
    exact linearPMap_apply_eq_zero_of_eq_zero hgen _
  refine ⟨isCompactOperator_zero, fun τ _ w ↦ tendsto_const_nhds, by simp,
    ⟨zero_mem _, by rw [hzero_gen 0 le_rfl 0 (zero_mem _)]; simp [C]⟩, ?_⟩
  rintro ⟨ν, hν, z, hz_re, w, hw, hw_ne, heig⟩
  rw [hzero_gen ν hν w hw] at heig
  simp only [C, zero_apply, add_zero, smul_eq_mul] at heig
  have hz0 : z = 0 := (mul_eq_zero.mp heig.symm).resolve_right hw_ne
  subst hz0
  norm_num at hz_re

end Witnesses

end TauCeti.Semigroups

end
