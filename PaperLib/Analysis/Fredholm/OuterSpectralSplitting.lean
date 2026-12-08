module

public import PaperLib.Analysis.Fredholm.AnalyticResolvent
public import PaperLib.Analysis.Fredholm.EssentialSpectralRadius
public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.Spectral.RieszProjection.SimplePole
public import TauCeti.Analysis.Normed.Algebra.GelfandRadius

import PaperLib.LinearAlgebra.Eigenspace.Fitting
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Outer Fredholm Spectral Splitting

For a bounded endomorphism `T : E →L[ℂ] E` on a complex Banach space `E`, Gelfand's formula in the
Calkin algebra bounds `essentialSpectrum ℂ T` by the real essential spectral radius
`T.essentialSpectralRadiusReal` (`PaperLib.Analysis.Fredholm.EssentialSpectralRadius`), so
`T - μ • 1` is Fredholm of index `0` on `{z : ℂ | T.essentialSpectralRadiusReal < ‖z‖}`. The
Analytic Fredholm Theorem then yields discrete finite-rank outer spectrum, Browderness,
generalized-eigenspace matching, and the canonical outer hyperbolic Riesz splitting `E = X₀ ⊕ X₁`
at any `ρ > T.essentialSpectralRadiusReal`.

## Main declarations

* `ContinuousLinearMap.isFredholm_sub_smul_of_essentialSpectralRadius_lt`,
  `ContinuousLinearMap.isWeyl_sub_smul_of_essentialSpectralRadius_lt`
* `ContinuousLinearMap.hasFiniteRankPoleAt_sub_smul_of_essentialSpectralRadius_lt`,
  `isIsolatedSpectralPoint_of_essentialSpectralRadius_lt`,
  `finite_spectrum_inter_ge_essentialSpectralRadius`,
  `finite_spectrum_inter_gt_essentialSpectralRadius`,
  `finiteDimensional_range_pointRieszProjection_of_essentialSpectralRadius_lt`,
  `maxGenEigenspace_eq_range_pointRieszProjection_of_essentialSpectralRadius_lt`,
  `isBrowder_sub_smul_of_essentialSpectralRadius_lt`,
  `exists_eigenvector_of_essentialSpectralRadius_lt`,
  `hasEigenvalue_of_essentialSpectralRadius_lt`
* `ContinuousLinearMap.outerRieszProjection`, `outerSpectralPart`, `innerSpectralPart`,
  `spectrum_outerSpectralPart`, `spectrum_innerSpectralPart`, `gelfandRadius_innerSpectralPart_le`,
  `gelfandRadius_outerSpectralPart_eq`, `map_genEigenspace_outerSpectralPart_eq`,
  `tendsto_norm_pow_div_pow_zero_of_mem_ker_outerRieszProjection`, `exists_outerSpectralSplitting`
* `ContinuousLinearMap.essentialSpectralRadiusReal_lpCoordProjZero`,
  `outerSpectralSplitting_lpTwo_witness`
-/

@[expose] public section

open Filter Set Submodule TauCeti.Contour
open scoped Topology ENNReal

namespace ContinuousLinearMap

open PaperLib.ContinuousLinearMap
  (index_eq_of_differentiableOn_isFredholm fredholmSingularSet mem_fredholmSingularSet_iff
    HasFiniteRankPoleAt analytic_fredholm_dichotomy fredholmResolvent fredholmResolvent_eq_inverse
    laurentPrincipalPart laurentPrincipalPart_apply differentiableOn_laurentPrincipalPart
    lpCoordProjZero lpCoordProjZero_apply lpCoordProjZero_mul_self
    isCompactOperator_lpCoordProjZero)

/-! ### Complex Banach spaces: outer Fredholm annulus -/

section ComplexEssentialRadius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private lemma norm_le_gelfandRadius_of_mem_spectrum {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {a : A} {μ : ℂ} (hμ : μ ∈ spectrum ℂ a) : ‖μ‖ ≤ gelfandRadius a := by
  have hle : (‖μ‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (gelfandRadius a) := by
    rw [← spectrum.spectralRadius_eq_gelfandRadius, spectralRadius_eq_of_unital]
    exact le_biSup (fun k : ℂ ↦ (‖k‖₊ : ℝ≥0∞)) hμ
  rw [← ENNReal.ofReal_coe_nnreal] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (gelfandRadius_nonneg a)).mp hle

private lemma isConnected_outerAnnulus {r : ℝ} (hr : 0 ≤ r) : IsConnected {z : ℂ | r < ‖z‖} := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · rw [show {z : ℂ | (0 : ℝ) < ‖z‖} = Complex.exp '' Set.univ by
      ext z; simp only [Set.mem_ofPred_eq, norm_pos_iff, Set.image_univ, Set.mem_range]
      exact ⟨fun hz ↦ ⟨Complex.log z, Complex.exp_log hz⟩,
        fun ⟨w, hw⟩ ↦ hw ▸ Complex.exp_ne_zero w⟩]
    exact isConnected_univ.image Complex.exp Complex.continuous_exp.continuousOn
  · let H : Set ℂ := {w : ℂ | Real.log r < w.re}
    have hH : IsConnected H := ⟨⟨((Real.log r + 1 : ℝ) : ℂ), by simp [H]⟩,
      ((convex_Ioi (Real.log r)).linear_preimage Complex.reCLM.toLinearMap).isPreconnected⟩
    rw [show {z : ℂ | r < ‖z‖} = Complex.exp '' H by
      ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, H]
      refine ⟨fun hz ↦ ⟨Complex.log z, by rw [Complex.log_re]; exact Real.log_lt_log hrpos hz,
        Complex.exp_log (norm_pos_iff.mp (hrpos.trans hz))⟩, fun ⟨w, hw, hzw⟩ ↦ hzw ▸ ?_⟩
      rw [Complex.norm_exp, ← Real.exp_log hrpos]; exact Real.exp_lt_exp.mpr hw]
    exact hH.image Complex.exp Complex.continuous_exp.continuousOn

private lemma outer_unit_witness (T : E →L[ℂ] E) :
    T.essentialSpectralRadiusReal < ‖((‖T‖ + 1 : ℝ) : ℂ)‖ ∧
      IsUnit (T - ((‖T‖ + 1 : ℝ) : ℂ) • (1 : E →L[ℂ] E)) := by
  have hnorm : ‖((‖T‖ + 1 : ℝ) : ℂ)‖ = ‖T‖ + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨by rw [hnorm]; linarith [T.essentialSpectralRadiusReal_le_opNorm], ?_⟩
  have hres : ((‖T‖ + 1 : ℝ) : ℂ) ∈ resolventSet ℂ T := spectrum.mem_resolventSet_of_norm_lt_mul (by
    rw [hnorm]; have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := norm_id_le; nlinarith [norm_nonneg T])
  rw [resolventSet, Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one] at hres
  simpa only [neg_sub] using hres.neg

/-- Outside the closed disk of radius `T.essentialSpectralRadiusReal`, `T - μ • 1` is Fredholm of
index `0`. -/
theorem isFredholm_sub_smul_of_essentialSpectralRadius_lt {T : E →L[ℂ] E} {μ : ℂ}
    (hμ : T.essentialSpectralRadiusReal < ‖μ‖) :
    (T - μ • (1 : E →L[ℂ] E)).IsFredholm ∧ (T - μ • (1 : E →L[ℂ] E)).index = 0 := by
  let U : Set ℂ := {z : ℂ | T.essentialSpectralRadiusReal < ‖z‖}
  have hFred : ∀ z ∈ U, (T - z • (1 : E →L[ℂ] E)).IsFredholm := fun z hz ↦ by
    by_contra hnot
    exact not_le_of_gt hz (norm_le_essentialSpectralRadiusReal_of_mem_essentialSpectrum
      (mem_essentialSpectrum_iff.mpr hnot))
  have hDiff : DifferentiableOn ℂ (fun z : ℂ ↦ T - z • (1 : E →L[ℂ] E)) U :=
    ((differentiable_const T).sub (differentiable_id.smul_const (1 : E →L[ℂ] E))).differentiableOn
  obtain ⟨hz₀U, hz₀_unit⟩ := outer_unit_witness T
  refine ⟨hFred μ hμ, ?_⟩
  have hconn := (isConnected_outerAnnulus (essentialSpectralRadiusReal_nonneg T)).isPreconnected
  rw [index_eq_of_differentiableOn_isFredholm hconn hDiff hFred hμ hz₀U]
  exact (T - ((‖T‖ + 1 : ℝ) : ℂ) • (1 : E →L[ℂ] E)).index_eq_zero_of_bijective
    (isUnit_iff_bijective.mp hz₀_unit)

/-- Outside the closed disk of radius `T.essentialSpectralRadiusReal`, `T - μ • 1` is Weyl. -/
theorem isWeyl_sub_smul_of_essentialSpectralRadius_lt {T : E →L[ℂ] E} {μ : ℂ}
    (hμ : T.essentialSpectralRadiusReal < ‖μ‖) : (T - μ • (1 : E →L[ℂ] E)).IsWeyl :=
  isWeyl_iff.mpr (isFredholm_sub_smul_of_essentialSpectralRadius_lt hμ)

end ComplexEssentialRadius

/-! ### Outer discrete spectrum, finite-rank Riesz projections, and Browder property -/

section OuterDiscreteSpectrum

private lemma coe_restrict_sub_smul_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} {X : Submodule ℂ E} (hX : ∀ x ∈ X, T x ∈ X) (μ : ℂ) (n : ℕ) (x : X) :
    (((((T.comp X.subtypeL).codRestrict X fun y ↦ hX y y.2).toLinearMap - μ • 1) ^ n) x : E) =
      ((T.toLinearMap - μ • 1) ^ n) (x : E) := by
  let TX : X →L[ℂ] X := (T.comp X.subtypeL).codRestrict X fun y ↦ hX y y.2
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.sub_apply,
      LinearMap.smul_apply, one_apply_eq_self, Submodule.coe_sub, SetLike.val_smul]
    change T (((TX.toLinearMap - μ • 1) ^ n) x : E) - μ • (((TX.toLinearMap - μ • 1) ^ n) x : E) =
      (T.toLinearMap - μ • 1) (((T.toLinearMap - μ • 1) ^ n) (x : E))
    rw [ih]; rfl

private lemma cycleIntegral_finset_sum_aux {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {C : Cycle} (s : Finset ι) {f : ι → ℂ → F}
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Cycle.trace C)) :
    ContinuousOn (fun z ↦ ∑ i ∈ s, f i z) (Cycle.trace C) ∧
      Cycle.integral (fun z ↦ ∑ i ∈ s, f i z) C = ∑ i ∈ s, Cycle.integral (f i) C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using continuousOn_const, ?_⟩
    simp only [Finset.sum_empty]
    rw [show (fun _ : ℂ ↦ (0 : F)) = fun _ ↦ (0 : ℂ) • (0 : F) by ext; simp,
      Cycle.integral_smul, zero_smul]
  | @insert a s ha ih =>
    obtain ⟨hcont_s, hint_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hcont_a := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨hcont_a.add hcont_s, (Cycle.integral_add hcont_a hcont_s).trans (by rw [hint_s])⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private lemma fredholmSingularSet_sub_smul_eq (U : Set ℂ) (T : E →L[ℂ] E) :
    fredholmSingularSet U (fun z : ℂ ↦ T - z • (1 : E →L[ℂ] E)) = spectrum ℂ T ∩ U := by
  ext z
  simp only [mem_fredholmSingularSet_iff, Set.mem_inter_iff, spectrum.mem_iff,
    Algebra.algebraMap_eq_smul_one, ← isUnit_iff_bijective]
  rw [show z • (1 : E →L[ℂ] E) - T = -(T - z • 1) by abel, IsUnit.neg_iff, and_comm]

private lemma outer_analytic_fredholm_branch (T : E →L[ℂ] E) :
    (∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | T.essentialSpectralRadiusReal < ‖z‖} →
      Set.Finite ((spectrum ℂ T ∩ {z : ℂ | T.essentialSpectralRadiusReal < ‖z‖}) ∩ K)) ∧
    ∀ μ ∈ spectrum ℂ T, T.essentialSpectralRadiusReal < ‖μ‖ →
      HasFiniteRankPoleAt {z : ℂ | T.essentialSpectralRadiusReal < ‖z‖}
        (fun z : ℂ ↦ T - z • (1 : E →L[ℂ] E)) μ := by
  let U : Set ℂ := {z : ℂ | T.essentialSpectralRadiusReal < ‖z‖}
  have hU_open : IsOpen U := by
    rw [show U = (Metric.closedBall (0 : ℂ) T.essentialSpectralRadiusReal)ᶜ by
      ext z; simp [U, Metric.mem_closedBall, dist_zero_right]]
    exact Metric.isClosed_closedBall.isOpen_compl
  have hDiff : DifferentiableOn ℂ (fun z : ℂ ↦ T - z • (1 : E →L[ℂ] E)) U :=
    ((differentiable_const T).sub (differentiable_id.smul_const (1 : E →L[ℂ] E))).differentiableOn
  have hFred : ∀ z ∈ U, (T - z • (1 : E →L[ℂ] E)).IsFredholm := fun z hz ↦
    (isFredholm_sub_smul_of_essentialSpectralRadius_lt hz).1
  obtain ⟨hz₀U, hz₀_unit⟩ := outer_unit_witness T
  have hdich := (analytic_fredholm_dichotomy hU_open
    (isConnected_outerAnnulus (essentialSpectralRadiusReal_nonneg T)) hDiff hFred).resolve_left
      fun hall ↦ hall ((‖T‖ + 1 : ℝ) : ℂ) hz₀U (isUnit_iff_bijective.mp hz₀_unit)
  refine ⟨fun K hK hKU ↦ ?_, fun μ hμ hlt ↦ ?_⟩
  · simpa only [fredholmSingularSet_sub_smul_eq] using hdich.2.2.2.1 K hK hKU
  · exact hdich.2.2.2.2.2.2.2.2.2 μ (by rw [fredholmSingularSet_sub_smul_eq]; exact ⟨hμ, hlt⟩)

/-- Every `μ ∈ spectrum ℂ T` with `T.essentialSpectralRadiusReal < ‖μ‖` is a finite-order,
finite-rank pole of `z ↦ (T - z • 1)⁻¹`. -/
theorem hasFiniteRankPoleAt_sub_smul_of_essentialSpectralRadius_lt {T : E →L[ℂ] E} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ T) (hlt : T.essentialSpectralRadiusReal < ‖μ‖) :
    HasFiniteRankPoleAt {z : ℂ | T.essentialSpectralRadiusReal < ‖z‖}
      (fun z : ℂ ↦ T - z • (1 : E →L[ℂ] E)) μ :=
  (outer_analytic_fredholm_branch T).2 μ hμ hlt

/-- Every `μ ∈ spectrum ℂ T` with `T.essentialSpectralRadiusReal < ‖μ‖` is an isolated point of
`(T.toLinearMap.toPMap ⊤).spectrum`. -/
theorem isIsolatedSpectralPoint_of_essentialSpectralRadius_lt {T : E →L[ℂ] E} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ T) (hlt : T.essentialSpectralRadiusReal < ‖μ‖) :
    (T.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint μ := by
  obtain ⟨_, _, _, _, _, W, hWo, hμW, hWU, hWS, _⟩ :=
    hasFiniteRankPoleAt_sub_smul_of_essentialSpectralRadius_lt hμ hlt
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hWo μ hμW
  rw [LinearPMap.isIsolatedSpectralPoint_iff]
  refine ⟨r, hr, ?_⟩
  rw [ContinuousLinearMap.spectrum_toPMap_top]; ext z
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hzb, hzs⟩ ↦ Set.mem_singleton_iff.mp (hWS ▸ ?_),
    fun h ↦ by subst h; exact ⟨Metric.mem_ball_self hr, hμ⟩⟩
  rw [Set.mem_inter_iff, fredholmSingularSet_sub_smul_eq]
  exact ⟨hball hzb, hzs, hWU (hball hzb)⟩

/-- For every `ρ > T.essentialSpectralRadiusReal`, `spectrum ℂ T ∩ {z | ρ ≤ ‖z‖}` is finite. -/
theorem finite_spectrum_inter_ge_essentialSpectralRadius (T : E →L[ℂ] E) {ρ : ℝ}
    (hρ : T.essentialSpectralRadiusReal < ρ) : (spectrum ℂ T ∩ {z : ℂ | ρ ≤ ‖z‖}).Finite := by
  let K : Set ℂ := Metric.closedBall 0 ‖T‖ ∩ (Metric.ball 0 ρ)ᶜ
  have hK_cpt : IsCompact K := (isCompact_closedBall (0 : ℂ) ‖T‖).of_isClosed_subset
    (Metric.isClosed_closedBall.inter Metric.isOpen_ball.isClosed_compl) Set.inter_subset_left
  have hKU : K ⊆ {z : ℂ | T.essentialSpectralRadiusReal < ‖z‖} := fun z hz ↦
    hρ.trans_le (by simpa [Metric.mem_ball, dist_zero_right] using hz.2)
  exact ((outer_analytic_fredholm_branch T).1 K hK_cpt hKU).subset fun z ⟨hzS, hzρ⟩ ↦
    ⟨⟨hzS, hρ.trans_le hzρ⟩,
      by rw [Metric.mem_closedBall, dist_zero_right]
         exact (norm_le_gelfandRadius_of_mem_spectrum hzS).trans (gelfandRadius_le_norm T),
      by simpa [Metric.mem_ball, dist_zero_right] using hzρ⟩

/-- For every `ρ > T.essentialSpectralRadiusReal`, `spectrum ℂ T ∩ {z | ρ < ‖z‖}` is finite. -/
theorem finite_spectrum_inter_gt_essentialSpectralRadius (T : E →L[ℂ] E) {ρ : ℝ}
    (hρ : T.essentialSpectralRadiusReal < ρ) : (spectrum ℂ T ∩ {z : ℂ | ρ < ‖z‖}).Finite :=
  (finite_spectrum_inter_ge_essentialSpectralRadius T hρ).subset
    fun _ ⟨h1, h2⟩ ↦ ⟨h1, le_of_lt (show ρ < ‖_‖ from h2)⟩

private lemma cycleIntegral_inv_sub_pow_circleCycle (μ : ℂ) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    Cycle.integral (fun s : ℂ ↦ ((s - μ) ^ (k + 1))⁻¹) (circleCycle μ δ) =
      if k = 0 then 2 * (Real.pi : ℂ) * Complex.I else 0 := by
  have hoff : μ ∉ Cycle.trace (circleCycle μ δ) := by
    rw [Cycle.trace_circleCycle, abs_of_pos hδ, Metric.mem_sphere, dist_self]; linarith
  have hcf := Cycle.cauchyIntegralFormula_iteratedDeriv_nullHomologous (f := fun _ : ℂ ↦ (1 : ℂ))
    isOpen_univ (differentiableOn_const 1) (Cycle.isIn_iff.mpr (Set.subset_univ _))
    (Cycle.isNullHomologous_univ _) hoff k
  rw [show (fun s : ℂ ↦ ((s - μ) ^ (k + 1))⁻¹) = fun s : ℂ ↦ (1 : ℂ) / (s - μ) ^ (k + 1) by
    ext s; rw [one_div], hcf,
    Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simpa using hδ), mul_one]
  cases k with
  | zero => simp
  | succ k => simp [iteratedDeriv_const]

/-- At an outer spectral point `μ ∈ spectrum ℂ T` with `T.essentialSpectralRadiusReal < ‖μ‖`, the
canonical point Riesz projection has finite-dimensional range. -/
theorem finiteDimensional_range_pointRieszProjection_of_essentialSpectralRadius_lt
    {T : E →L[ℂ] E} {μ : ℂ} (hμ : μ ∈ spectrum ℂ T)
    (hlt : T.essentialSpectralRadiusReal < ‖μ‖) :
    FiniteDimensional ℂ
      (LinearMap.range ((T.toLinearMap.toPMap ⊤).pointRieszProjection μ).toLinearMap) := by
  obtain ⟨m, hm, A, _, hAfin, W, hWo, hμW, hWU, hWS, H, _, hDiffH, hEqH⟩ :=
    hasFiniteRankPoleAt_sub_smul_of_essentialSpectralRadius_lt hμ hlt
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hWo μ hμW
  have hiso : Metric.ball μ r ∩ (T.toLinearMap.toPMap ⊤).spectrum = {μ} := by
    rw [ContinuousLinearMap.spectrum_toPMap_top]; ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hzb, hzs⟩ ↦ Set.mem_singleton_iff.mp (hWS ▸ ?_),
      fun h ↦ by subst h; exact ⟨Metric.mem_ball_self hr, hμ⟩⟩
    rw [Set.mem_inter_iff, fredholmSingularSet_sub_smul_eq]
    exact ⟨hball hzb, hzs, hWU (hball hzb)⟩
  set δ := r / 2; have hδ0 : 0 < δ := half_pos hr; have hδr : δ < r := half_lt_self hr
  let Γ := circleCycle μ δ
  have htr_sub : Cycle.trace Γ ⊆ Metric.ball μ r \ {μ} := by
    rw [Cycle.trace_circleCycle, abs_of_pos hδ0]; intro z hz
    have hdist : dist z μ = δ := Metric.mem_sphere.mp hz
    refine ⟨Metric.mem_ball.mpr (hdist.trans_lt hδr), fun h ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp h, dist_self] at hdist; linarith
  have htr_W : Cycle.trace Γ ⊆ W \ {μ} := fun z hz ↦ ⟨hball (htr_sub hz).1, (htr_sub hz).2⟩
  have hP_eq : (T.toLinearMap.toPMap ⊤).pointRieszProjection μ = -A 0 := by
    rw [LinearPMap.pointRieszProjection_eq_circleCycle hiso hδ0 hδr,
      LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def]
    have hcongr : Cycle.integral (fun s ↦ (1 : ℂ) • (T.toLinearMap.toPMap ⊤).resolvent s) Γ =
        Cycle.integral (fun s ↦ -laurentPrincipalPart m A μ s - H s) Γ := by
      refine Cycle.integral_congr fun s hs ↦ ?_
      have hsW := htr_W hs
      have hs_res : s ∈ resolventSet ℂ T := by
        by_contra hnot
        have hs_spec : s ∈ (T.toLinearMap.toPMap ⊤).spectrum := by
          rw [ContinuousLinearMap.spectrum_toPMap_top]; exact hnot
        exact hsW.2 (Set.mem_singleton_iff.mp (hiso ▸ ⟨(htr_sub hs).1, hs_spec⟩))
      rw [one_smul, ContinuousLinearMap.resolvent_toPMap_top T hs_res]
      have hres_neg : resolvent T s =
          -fredholmResolvent (fun z : ℂ ↦ T - z • (1 : E →L[ℂ] E)) s := by
        obtain ⟨u, hu⟩ := hs_res
        have hu_eq : resolvent T s = (u⁻¹ : (E →L[ℂ] E)ˣ) := by
          rw [resolvent, ← hu, Ring.inverse_unit]
        have hneg : T - s • (1 : E →L[ℂ] E) = ((-u : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) := by
          change T - s • 1 = -(u : E →L[ℂ] E); rw [hu, Algebra.algebraMap_eq_smul_one]; abel
        rw [hu_eq, fredholmResolvent_eq_inverse, ← ringInverse_eq_inverse, hneg, Ring.inverse_unit]
        simp
      rw [hres_neg, eq_add_of_sub_eq (hEqH s hsW)]; abel
    have hcont_L :
        ContinuousOn (fun s ↦ -laurentPrincipalPart m A μ s) (Cycle.trace Γ) :=
      ((differentiableOn_laurentPrincipalPart m A μ).continuousOn.mono
        fun s hs ↦ (htr_sub hs).2).neg
    have hH_zero : Cycle.integral H Γ = 0 :=
      Cycle.homologyCauchyTheorem Metric.isOpen_ball (Cycle.isIn_iff.mpr fun s hs ↦ (htr_sub hs).1)
        (hDiffH.mono hball) (Cycle.isNullHomologous_iff.mpr fun z hz ↦
          Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hδ0.le
            (hδr.trans_le (not_lt.mp fun h ↦ hz (Metric.mem_ball.mpr h))))
    have hL_eval : Cycle.integral (fun s ↦ -laurentPrincipalPart m A μ s) Γ =
        -(2 * (Real.pi : ℂ) * Complex.I) • A 0 := by
      have hfun : (fun s ↦ -laurentPrincipalPart m A μ s) =
          fun s ↦ (-1 : ℂ) • ∑ k ∈ Finset.range m, ((s - μ) ^ (k + 1))⁻¹ • A k := by
        ext s; rw [laurentPrincipalPart_apply, neg_one_smul]
      have hsum_eq := (cycleIntegral_finset_sum_aux (C := Γ) (Finset.range m)
        (f := fun k s ↦ ((s - μ) ^ (k + 1))⁻¹ • A k) fun k _ ↦
          (((continuousOn_id.sub continuousOn_const).pow (k + 1)).inv₀
            fun s hs ↦ pow_ne_zero _ (sub_ne_zero.mpr (htr_sub hs).2)).smul continuousOn_const).2
      rw [hfun, Cycle.integral_smul, hsum_eq]
      have hterm : ∀ k ∈ Finset.range m,
          Cycle.integral (fun s ↦ ((s - μ) ^ (k + 1))⁻¹ • A k) Γ =
            if k = 0 then (2 * (Real.pi : ℂ) * Complex.I) • A 0 else 0 := fun k _ ↦ by
        rw [Cycle.integral_smul_const, cycleIntegral_inv_sub_pow_circleCycle μ hδ0 k]
        split_ifs with hk
        · subst hk; rfl
        · rw [zero_smul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range m) 0]
      simp [show 0 < m by omega]
    rw [hcongr, Cycle.integral_sub hcont_L (hDiffH.continuousOn.mono fun s hs ↦ (htr_W hs).1),
      hH_zero, sub_zero, hL_eval, smul_smul, mul_neg,
      inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), neg_one_smul]
  rw [hP_eq, toLinearMap_neg, LinearMap.range_neg]
  exact Module.Finite.iff_fg.mpr (hAfin 0 (by omega))

private lemma exists_sub_smul_pow_eq_zero_of_spectrum_singleton {M : Type*}
    [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
    {S : M →L[ℂ] M} {μ : ℂ} (hspec : spectrum ℂ S = {μ}) :
    ∃ p : ℕ, (S.toLinearMap - μ • 1) ^ p = 0 := by
  obtain ⟨p, hp⟩ := Module.End.exists_stable_genEigenspace_genEigenrange S.toLinearMap μ
  refine ⟨p, ?_⟩
  have hcompl := Module.End.isCompl_maxGenEigenspace_genEigenrange_top S.toLinearMap μ
  set R := Module.End.genEigenrange S.toLinearMap μ ⊤
  have hR_bot : R = ⊥ := by
    by_contra hne
    have : Nontrivial R := Submodule.nontrivial_iff_ne_bot.mpr hne
    have hR_inv : ∀ x ∈ R, S.toLinearMap x ∈ R := fun x hx ↦
      (Module.End.genEigenrange_mem_invtSubmodule S.toLinearMap μ ⊤) hx
    obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue (S.toLinearMap.restrict hR_inv)
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hν
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    have hSv : S (v : M) = ν • (v : M) := congrArg Subtype.val hv_mem
    have hνμ : ν = μ := Set.mem_singleton_iff.mp <| hspec ▸ by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
      intro hu
      exact (Submodule.coe_eq_zero.not.mpr hv_ne)
        ((isUnit_iff_bijective.mp hu).injective (by simp [hSv]))
    rw [hνμ] at hSv
    have hker : (S.toLinearMap - μ • 1).restrict
        (Module.End.mapsTo_sub_smul_genEigenrange_top S.toLinearMap μ) v = 0 :=
      Subtype.ext (by change S (v : M) - μ • (v : M) = 0; rw [hSv, sub_self])
    have hbij := Module.End.bijective_restrict_sub_smul_genEigenrange_top S.toLinearMap μ
    exact hv_ne (hbij.injective (hker.trans (map_zero _).symm))
  have htop : Module.End.maxGenEigenspace S.toLinearMap μ = ⊤ := by
    have hcod := hcompl.codisjoint.eq_top; rwa [hR_bot, sup_bot_eq] at hcod
  have hgen_top : Module.End.genEigenspace S.toLinearMap μ p = ⊤ := by rw [← hp.2.2.1, htop]
  ext x; exact Module.End.mem_genEigenspace_nat.mp (hgen_top ▸ Submodule.mem_top : x ∈ _)

private lemma genEigenspace_le_range_of_commute_idempotent {T P : E →L[ℂ] E}
    (hP_idem : P * P = P) (hTP : Commute T P)
    (hN_inv : ∀ x ∈ LinearMap.ker P.toLinearMap, T x ∈ LinearMap.ker P.toLinearMap) {μ : ℂ}
    (hμ_not : μ ∉ spectrum ℂ ((T.comp (LinearMap.ker P.toLinearMap).subtypeL).codRestrict
      (LinearMap.ker P.toLinearMap) fun x ↦ hN_inv x x.2)) (k : ℕ∞) :
    Module.End.genEigenspace T.toLinearMap μ k ≤ LinearMap.range P.toLinearMap := by
  let N := LinearMap.ker P.toLinearMap
  let TN : N →L[ℂ] N := (T.comp N.subtypeL).codRestrict N fun x ↦ hN_inv x x.2
  have hTN_unit : IsUnit (TN - μ • (1 : N →L[ℂ] N)) := by
    have h1 : IsUnit (algebraMap ℂ (N →L[ℂ] N) μ - TN) :=
      not_not.mp (spectrum.mem_iff.not.mp hμ_not)
    rw [Algebra.algebraMap_eq_smul_one] at h1; simpa only [neg_sub] using h1.neg
  intro x hx
  obtain ⟨n, -, hxn⟩ := Module.End.mem_genEigenspace.mp hx
  have hyN : x - P x ∈ N := by
    change P (x - P x) = 0; rw [map_sub, ← mul_apply_eq_comp, hP_idem, sub_self]
  have hcomm_n : Commute ((T.toLinearMap - μ • (1 : Module.End ℂ E)) ^ n) (1 - P.toLinearMap) := by
    have hTP' : Commute T.toLinearMap P.toLinearMap := congrArg toLinearMap hTP.eq
    exact ((Commute.one_right _).sub_right
      (hTP'.sub_left ((Commute.one_left _).smul_left μ))).pow_left n
  have h0 : ((TN.toLinearMap - μ • (1 : Module.End ℂ N)) ^ n) ⟨x - P x, hyN⟩ = 0 := by
    apply Subtype.ext
    rw [coe_restrict_sub_smul_pow hN_inv μ n ⟨x - P x, hyN⟩]
    change ((T.toLinearMap - μ • (1 : Module.End ℂ E)) ^ n) ((1 - P.toLinearMap) x) = 0
    rw [← mul_apply_eq_comp, hcomm_n.eq, mul_apply_eq_comp, hxn, map_zero]
  have hinj : Function.Injective ((TN.toLinearMap - μ • (1 : Module.End ℂ N)) ^ n) := by
    have hcoe : ((TN - μ • (1 : N →L[ℂ] N)) ^ n).toLinearMap =
        (TN.toLinearMap - μ • (1 : Module.End ℂ N)) ^ n := by rw [toLinearMap_pow]; rfl
    rw [← hcoe]; exact (isUnit_iff_bijective.mp (hTN_unit.pow n)).injective
  exact ⟨x, (sub_eq_zero.mp (congrArg Subtype.val (hinj (h0.trans (map_zero _).symm)))).symm⟩

private lemma spectrum_restrict_ker_rieszProjection {T : E →L[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : (T.toLinearMap.toPMap ⊤).IsSpectralCycle W C) :
    let P := (T.toLinearMap.toPMap ⊤).rieszProjection C
    let N := LinearMap.ker P.toLinearMap
    ∃ hN_inv : ∀ x ∈ N, T x ∈ N,
      spectrum ℂ ((T.comp N.subtypeL).codRestrict N fun x ↦ hN_inv x x.2) = spectrum ℂ T \ W := by
  let P := (T.toLinearMap.toPMap ⊤).rieszProjection C
  let N := LinearMap.ker P.toLinearMap
  have hN_inv : ∀ x ∈ N, T x ∈ N := fun x hx ↦
    (LinearPMap.isInvariant_ker_rieszProjection hC.isIn_resolventSet).apply_mem
      ⟨x, Submodule.mem_top⟩ hx
  refine ⟨hN_inv, ?_⟩
  let TN : N →L[ℂ] N := (T.comp N.subtypeL).codRestrict N fun x ↦ hN_inv x x.2
  have hpmap : TN.toLinearMap.toPMap ⊤ = LinearPMap.spectralPartOnKer hC.isIn_resolventSet := by
    apply LinearPMap.ext
    · ext x; rw [LinearMap.toPMap_domain, LinearPMap.mem_spectralPartOnKer_domain]; simp
    · intro x _ hg; apply Subtype.ext
      exact (LinearPMap.coe_spectralPartOnKer_apply hC.isIn_resolventSet ⟨x, hg⟩).symm
  rw [← ContinuousLinearMap.spectrum_toPMap_top TN, hpmap,
    LinearPMap.spectrum_spectralPartOnKer hC, ContinuousLinearMap.spectrum_toPMap_top]

private lemma finiteDimensional_range_rieszProjection_of_cycle {T : E →L[ℂ] E} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ T) (hlt : T.essentialSpectralRadiusReal < ‖μ‖) {C : TauCeti.Contour.Cycle}
    (hC : (T.toLinearMap.toPMap ⊤).IsSpectralCycle {μ} C) :
    FiniteDimensional ℂ
      (LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) := by
  have hiso := isIsolatedSpectralPoint_of_essentialSpectralRadius_lt hμ hlt
  rw [← LinearPMap.pointRieszProjection_eq_rieszProjection hiso hC]
  exact finiteDimensional_range_pointRieszProjection_of_essentialSpectralRadius_lt hμ hlt

/-- At an outer spectral point `μ ∈ spectrum ℂ T` with `T.essentialSpectralRadiusReal < ‖μ‖`,
`Module.End.maxGenEigenspace T.toLinearMap μ` equals `range (pointRieszProjection μ)`. -/
theorem maxGenEigenspace_eq_range_pointRieszProjection_of_essentialSpectralRadius_lt
    {T : E →L[ℂ] E} {μ : ℂ} (hμ : μ ∈ spectrum ℂ T)
    (hlt : T.essentialSpectralRadiusReal < ‖μ‖) :
    Module.End.maxGenEigenspace T.toLinearMap μ =
      LinearMap.range ((T.toLinearMap.toPMap ⊤).pointRieszProjection μ).toLinearMap := by
  have hiso := isIsolatedSpectralPoint_of_essentialSpectralRadius_lt hμ hlt
  obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
  rw [LinearPMap.pointRieszProjection_eq_rieszProjection hiso hC]
  let P := (T.toLinearMap.toPMap ⊤).rieszProjection C; let M := LinearMap.range P.toLinearMap
  have hM_fin : FiniteDimensional ℂ M :=
    finiteDimensional_range_rieszProjection_of_cycle hμ hlt hC
  obtain ⟨p, hp⟩ := exists_sub_smul_pow_eq_zero_of_spectrum_singleton
    (LinearPMap.spectrum_spectralPartOnRange hC)
  obtain ⟨hN_inv, hTN_spec⟩ := spectrum_restrict_ker_rieszProjection hC
  have hP_comm : Commute T P := ext fun x ↦
    (LinearPMap.rieszProjection_apply_comm hC.isIn_resolventSet ⟨x, Submodule.mem_top⟩).symm
  have hM_inv : ∀ x ∈ M, T x ∈ M := by
    rintro x ⟨u, rfl⟩; exact ⟨T u, (DFunLike.congr_fun hP_comm.eq u).symm⟩
  have hTM_eq : LinearPMap.spectralPartOnRange hC =
      (T.comp M.subtypeL).codRestrict M fun x ↦ hM_inv x x.2 :=
    ext fun x ↦ Subtype.ext (LinearPMap.coe_spectralPartOnRange_apply hC x)
  refine le_antisymm (genEigenspace_le_range_of_commute_idempotent
    (LinearPMap.rieszProjection_mul_self hC) hP_comm hN_inv
    (by rw [hTN_spec]; exact fun h ↦ h.2 rfl) ⊤) fun x hx ↦ ?_
  refine Module.End.mem_genEigenspace.mpr ⟨p, le_top, ?_⟩
  rw [LinearMap.mem_ker, ← coe_restrict_sub_smul_pow hM_inv μ p ⟨x, hx⟩, ← hTM_eq, hp,
    LinearMap.zero_apply, ZeroMemClass.coe_zero]

/-- For every `μ : ℂ` with `T.essentialSpectralRadiusReal < ‖μ‖`, `T - μ • 1` is a Browder
operator. -/
theorem isBrowder_sub_smul_of_essentialSpectralRadius_lt {T : E →L[ℂ] E} {μ : ℂ}
    (hlt : T.essentialSpectralRadiusReal < ‖μ‖) : (T - μ • (1 : E →L[ℂ] E)).IsBrowder := by
  by_cases hμ : μ ∈ spectrum ℂ T
  · obtain ⟨C, hC⟩ :=
      (isIsolatedSpectralPoint_of_essentialSpectralRadius_lt hμ hlt).exists_isSpectralCycle
    let P := (T.toLinearMap.toPMap ⊤).rieszProjection C
    let M := LinearMap.range P.toLinearMap; let N := LinearMap.ker P.toLinearMap
    have hM_fin : FiniteDimensional ℂ M :=
      finiteDimensional_range_rieszProjection_of_cycle hμ hlt hC
    obtain ⟨hN_inv, hTN_spec⟩ := spectrum_restrict_ker_rieszProjection hC
    let TN : N →L[ℂ] N := (T.comp N.subtypeL).codRestrict N fun x ↦ hN_inv x x.2
    have hTN_bij : Function.Bijective (TN - μ • (1 : N →L[ℂ] N)) := by
      have hnot : μ ∉ spectrum ℂ TN := by rw [hTN_spec]; exact fun h ↦ h.2 rfl
      have h1 : IsUnit (algebraMap ℂ (N →L[ℂ] N) μ - TN) :=
        not_not.mp (spectrum.mem_iff.not.mp hnot)
      rw [Algebra.algebraMap_eq_smul_one] at h1
      exact isUnit_iff_bijective.mp (by simpa only [neg_sub] using h1.neg)
    have hP_idem : P * P = P := LinearPMap.rieszProjection_mul_self hC
    have hP_comm : Commute T P := ext fun x ↦
      (LinearPMap.rieszProjection_apply_comm hC.isIn_resolventSet ⟨x, Submodule.mem_top⟩).symm
    let A := T - μ • (1 : E →L[ℂ] E)
    have hAP : Commute A P := hP_comm.sub_left ((Commute.one_left P).smul_left μ)
    let U : E →L[ℂ] E := A * (1 - P) + P; let R : E →L[ℂ] E := (A - 1) * P
    have hU_unit : IsUnit U := isUnit_iff_bijective.mpr ⟨fun x y hxy ↦ by
      set z := x - y; have hUz : U z = 0 := by rw [map_sub, hxy, sub_self]
      have hPU : P * U = P := by
        dsimp only [U]
        rw [mul_add, ← mul_assoc, ← hAP.eq, mul_assoc, mul_sub, mul_one, hP_idem, sub_self,
          mul_zero, zero_add]
      have hPz : P z = 0 := by simpa [hUz] using (DFunLike.congr_fun hPU z).symm
      have hAz : (TN - μ • (1 : N →L[ℂ] N)) ⟨z, hPz⟩ = 0 := Subtype.ext <| by
        have hU_eval : A (z - P z) + P z = 0 := hUz; rwa [hPz, sub_zero, add_zero] at hU_eval
      exact sub_eq_zero.mp (congrArg Subtype.val (hTN_bij.injective (hAz.trans (map_zero _).symm))),
      fun w ↦ by
        have hwN : w - P w ∈ N := by
          change P (w - P w) = 0; rw [map_sub, ← mul_apply_eq_comp, hP_idem, sub_self]
        obtain ⟨v, hv⟩ := hTN_bij.surjective ⟨w - P w, hwN⟩
        refine ⟨P w + (v : E), ?_⟩
        change A ((P w + (v : E)) - P (P w + (v : E))) + P (P w + (v : E)) = w
        rw [map_add, LinearPMap.rieszProjection_apply_idem hC w, show P (v : E) = 0 from v.2,
          add_zero, add_sub_cancel_left, show A (v : E) = w - P w from congrArg Subtype.val hv]
        abel⟩
    have hR_fin : LinearMap.HasFiniteRange R.toLinearMap := by
      have hle : LinearMap.range R.toLinearMap ≤ M := by
        rw [show R = P * (A - 1) from (hAP.sub_left (Commute.one_left P)).eq]
        rintro _ ⟨x, rfl⟩; exact ⟨(A - 1) x, rfl⟩
      have : FiniteDimensional ℂ (LinearMap.range R.toLinearMap) :=
        Submodule.finiteDimensional_of_le hle
      exact Module.Finite.iff_fg.mp inferInstance
    have hUR : Commute U R := by
      have h1 : Commute A R := ((Commute.refl A).sub_right (Commute.one_right A)).mul_right hAP
      have h2 : Commute P R := (hAP.symm.sub_right (Commute.one_right P)).mul_right (Commute.refl P)
      exact (h1.mul_left ((Commute.one_left R).sub_left h2)).add_left h2
    have hA_eq : A = U + R := by
      have h1 : A * (1 - P) = A - A * P := by rw [mul_sub, mul_one]
      have h2 : (A - 1) * P = A * P - P := by rw [sub_mul, one_mul]
      dsimp only [U, R]; rw [h1, h2]; abel
    exact isBrowder_iff_exists_isUnit_add_hasFiniteRange_commute.mpr
      ⟨U, R, hU_unit, hR_fin, hUR, hA_eq⟩
  · have hu : IsUnit (algebraMap ℂ (E →L[ℂ] E) μ - T) := not_not.mp (spectrum.mem_iff.not.mp hμ)
    rw [Algebra.algebraMap_eq_smul_one] at hu
    exact (neg_sub (μ • (1 : E →L[ℂ] E)) T ▸ hu.neg).isBrowder

/-- Every `μ ∈ spectrum ℂ T` with `T.essentialSpectralRadiusReal < ‖μ‖` has a nonzero
eigenvector. -/
theorem exists_eigenvector_of_essentialSpectralRadius_lt {T : E →L[ℂ] E} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ T) (hlt : T.essentialSpectralRadiusReal < ‖μ‖) :
    ∃ v : E, v ≠ 0 ∧ T v = μ • v := by
  obtain ⟨C, hC⟩ :=
    (isIsolatedSpectralPoint_of_essentialSpectralRadius_lt hμ hlt).exists_isSpectralCycle
  let M := LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap
  have hM_fin : FiniteDimensional ℂ M :=
    finiteDimensional_range_rieszProjection_of_cycle hμ hlt hC
  have hM_nt : Nontrivial M := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact LinearPMap.rieszProjection_ne_zero_of_nonempty hC (Set.singleton_nonempty μ) <|
      ext fun x ↦ congrArg Subtype.val
        (Subsingleton.elim (⟨(T.toLinearMap.toPMap ⊤).rieszProjection C x, ⟨x, rfl⟩⟩ : M) 0)
  let TM := LinearPMap.spectralPartOnRange hC
  obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue TM.toLinearMap
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hν
  rw [Module.End.mem_eigenspace_iff] at hv_mem
  have hνμ : ν = μ := Set.mem_singleton_iff.mp <| LinearPMap.spectrum_spectralPartOnRange hC ▸ by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]; intro hu
    have hTMv : LinearPMap.spectralPartOnRange hC v = ν • v := hv_mem
    exact hv_ne ((isUnit_iff_bijective.mp hu).injective (by simp [hTMv]))
  rw [hνμ] at hv_mem
  refine ⟨(v : E), Submodule.coe_eq_zero.not.mpr hv_ne, ?_⟩
  rw [← show (TM v : E) = T (v : E) from LinearPMap.coe_spectralPartOnRange_apply hC v]
  exact congrArg Subtype.val hv_mem

/-- Every `μ ∈ spectrum ℂ T` with `T.essentialSpectralRadiusReal < ‖μ‖` is an eigenvalue of `T`. -/
theorem hasEigenvalue_of_essentialSpectralRadius_lt {T : E →L[ℂ] E} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ T) (hlt : T.essentialSpectralRadiusReal < ‖μ‖) :
    Module.End.HasEigenvalue T.toLinearMap μ := by
  obtain ⟨v, hv_ne, hv_eq⟩ := exists_eigenvector_of_essentialSpectralRadius_lt hμ hlt
  exact Module.End.hasEigenvalue_iff.mpr fun hbot ↦ hv_ne <| by
    have hmem : v ∈ Module.End.eigenspace T.toLinearMap μ := Module.End.mem_eigenspace_iff.mpr hv_eq
    rwa [hbot, Submodule.mem_bot] at hmem

end OuterDiscreteSpectrum

/-! ### Outer hyperbolic spectral splitting -/

section OuterRieszDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The **outer Riesz projection** of `T : E →L[ℂ] E` at threshold `ρ : ℝ`: the sum of point Riesz
projections over `{μ ∈ spectrum ℂ T | ρ < ‖μ‖}` when finite, and `0` otherwise. -/
noncomputable def outerRieszProjection (T : E →L[ℂ] E) (ρ : ℝ) : E →L[ℂ] E := by
  classical
  exact if h : (spectrum ℂ T ∩ {z : ℂ | ρ < ‖z‖}).Finite then
    ∑ μ ∈ h.toFinset, (T.toLinearMap.toPMap ⊤).pointRieszProjection μ
  else 0

/-- Definitional unfolding of `ContinuousLinearMap.outerRieszProjection`. -/
theorem outerRieszProjection_def (T : E →L[ℂ] E) (ρ : ℝ) :
    T.outerRieszProjection ρ =
      @dite _ ((spectrum ℂ T ∩ {z : ℂ | ρ < ‖z‖}).Finite) (Classical.propDecidable _)
        (fun h ↦ ∑ μ ∈ h.toFinset, (T.toLinearMap.toPMap ⊤).pointRieszProjection μ)
        (fun _ ↦ 0) := rfl

/-- The kernel of `T.outerRieszProjection ρ` is closed in `E`. -/
theorem isClosed_ker_outerRieszProjection (T : E →L[ℂ] E) (ρ : ℝ) :
    IsClosed (LinearMap.ker (T.outerRieszProjection ρ).toLinearMap : Set E) :=
  (T.outerRieszProjection ρ).isClosed_ker

private lemma spectrum_codRestrict_congr {T : E →L[ℂ] E} {X Y : Submodule ℂ E} (hXY : X = Y)
    (hX : ∀ x ∈ X, T x ∈ X) (hY : ∀ y ∈ Y, T y ∈ Y) :
    spectrum ℂ ((T.comp X.subtypeL).codRestrict X fun x ↦ hX x x.2) =
      spectrum ℂ ((T.comp Y.subtypeL).codRestrict Y fun y ↦ hY y y.2) := by
  subst hXY; rfl

end OuterRieszDef

section OuterSpectralSplitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Explicit finite-sum formula for `T.outerRieszProjection ρ` when
`T.essentialSpectralRadiusReal < ρ`. -/
theorem outerRieszProjection_eq_sum (T : E →L[ℂ] E) {ρ : ℝ}
    (hρ : T.essentialSpectralRadiusReal < ρ) :
    T.outerRieszProjection ρ =
      ∑ μ ∈ (T.finite_spectrum_inter_gt_essentialSpectralRadius hρ).toFinset,
        (T.toLinearMap.toPMap ⊤).pointRieszProjection μ := by
  classical
  rw [outerRieszProjection_def,
    dite_eq_left (T.finite_spectrum_inter_gt_essentialSpectralRadius hρ)]

/-- Existence of a contour spectral cycle isolating `spectrum ℂ T ∩ {z | ρ < ‖z‖}` whose Riesz
projection equals `T.outerRieszProjection ρ`. -/
theorem exists_isSpectralCycle_outerSpectrum (T : E →L[ℂ] E) {ρ : ℝ}
    (hρ : T.essentialSpectralRadiusReal < ρ) :
    ∃ C : Cycle,
      (T.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ T ∩ {z : ℂ | ρ < ‖z‖}) C ∧
        T.outerRieszProjection ρ = (T.toLinearMap.toPMap ⊤).rieszProjection C := by
  classical
  let hfin := T.finite_spectrum_inter_gt_essentialSpectralRadius hρ
  let S : Finset ℂ := hfin.toFinset
  have hS_iso : ∀ μ ∈ S, (T.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint μ := fun μ hμ ↦ by
    obtain ⟨hspec, hgt⟩ := hfin.mem_toFinset.mp hμ
    exact isIsolatedSpectralPoint_of_essentialSpectralRadius_lt hspec (hρ.trans hgt)
  let Γ : ℂ → Cycle := fun μ ↦
    if h : μ ∈ S then (hS_iso μ h).exists_isSpectralCycle.choose else 0
  have hΓ_sc : ∀ μ ∈ S, (T.toLinearMap.toPMap ⊤).IsSpectralCycle {μ} (Γ μ) := fun μ hμ ↦ by
    simpa only [Γ, dite_eq_left hμ] using (hS_iso μ hμ).exists_isSpectralCycle.choose_spec
  have hsum : ∀ F : Finset ℂ, F ⊆ S →
      (T.toLinearMap.toPMap ⊤).IsSpectralCycle (F : Set ℂ) (∑ μ ∈ F, Γ μ) := fun F ↦ by
    induction F using Finset.induction_on with
    | empty =>
      intro _; rw [Finset.coe_empty, Finset.sum_empty]
      exact LinearPMap.isSpectralCycle_empty_zero _
    | @insert a F ha ih =>
      intro hFS
      rw [Finset.coe_insert, Finset.sum_insert ha, Set.insert_eq]
      exact (hΓ_sc a (hFS (Finset.mem_insert_self a F))).add
        (ih fun x hx ↦ hFS (Finset.mem_insert_of_mem hx)) (Set.disjoint_singleton_left.mpr ha)
  refine ⟨∑ μ ∈ S, Γ μ, hfin.coe_toFinset ▸ hsum S Finset.Subset.rfl, ?_⟩
  rw [outerRieszProjection_eq_sum T hρ, LinearPMap.rieszProjection_def,
    LinearPMap.rieszIntegral_sum_cycle]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  rw [← LinearPMap.rieszProjection_def]
  exact LinearPMap.pointRieszProjection_eq_rieszProjection (hS_iso μ hμ) (hΓ_sc μ hμ)

/-- For `ρ > T.essentialSpectralRadiusReal`, `T.outerRieszProjection ρ` is idempotent. -/
theorem outerRieszProjection_mul_self (T : E →L[ℂ] E) {ρ : ℝ}
    (hρ : T.essentialSpectralRadiusReal < ρ) :
    T.outerRieszProjection ρ * T.outerRieszProjection ρ = T.outerRieszProjection ρ := by
  obtain ⟨C, hC, hP⟩ := exists_isSpectralCycle_outerSpectrum T hρ
  rw [hP]; exact LinearPMap.rieszProjection_mul_self hC

/-- For `ρ > T.essentialSpectralRadiusReal`, `T.outerRieszProjection ρ` commutes with `T`. -/
theorem commute_outerRieszProjection (T : E →L[ℂ] E) {ρ : ℝ}
    (hρ : T.essentialSpectralRadiusReal < ρ) : Commute T (T.outerRieszProjection ρ) := by
  obtain ⟨C, hC, hP⟩ := exists_isSpectralCycle_outerSpectrum T hρ
  rw [hP]
  exact ext fun x ↦
    (LinearPMap.rieszProjection_apply_comm hC.isIn_resolventSet ⟨x, Submodule.mem_top⟩).symm

/-- For `ρ > T.essentialSpectralRadiusReal`, `range (T.outerRieszProjection ρ)` is
finite-dimensional. -/
theorem finiteDimensional_range_outerRieszProjection (T : E →L[ℂ] E) {ρ : ℝ}
    (hρ : T.essentialSpectralRadiusReal < ρ) :
    FiniteDimensional ℂ (LinearMap.range (T.outerRieszProjection ρ).toLinearMap) := by
  classical
  let hfin := T.finite_spectrum_inter_gt_essentialSpectralRadius hρ
  let S : Finset ℂ := hfin.toFinset
  let f : ℂ → Submodule ℂ E := fun μ ↦
    LinearMap.range ((T.toLinearMap.toPMap ⊤).pointRieszProjection μ).toLinearMap
  rw [outerRieszProjection_eq_sum T hρ]
  have hle : LinearMap.range (∑ μ ∈ S, (T.toLinearMap.toPMap ⊤).pointRieszProjection μ).toLinearMap
      ≤ S.sup f := by
    rintro _ ⟨x, rfl⟩
    simp only [toLinearMap_sum, LinearMap.coe_sum, Finset.sum_apply]
    exact Submodule.sum_mem _ fun μ hμ ↦ Finset.le_sup (f := f) hμ ⟨x, rfl⟩
  have hsup_fin : ∀ F : Finset ℂ, F ⊆ S → FiniteDimensional ℂ ↥(F.sup f) := fun F ↦ by
    induction F using Finset.induction_on with
    | empty => intro _; rw [Finset.sup_empty]; infer_instance
    | @insert a F _ ih =>
      intro hFS; rw [Finset.sup_insert]
      obtain ⟨ha_spec, ha_gt⟩ := hfin.mem_toFinset.mp (hFS (Finset.mem_insert_self a F))
      have : FiniteDimensional ℂ ↥(f a) :=
        finiteDimensional_range_pointRieszProjection_of_essentialSpectralRadius_lt
          ha_spec (hρ.trans ha_gt)
      have := ih fun x hx ↦ hFS (Finset.mem_insert_of_mem hx)
      infer_instance
  have := hsup_fin S Finset.Subset.rfl
  exact Submodule.finiteDimensional_of_le hle

/-- For `ρ > T.essentialSpectralRadiusReal`, `ker (T.outerRieszProjection ρ)` and
`range (T.outerRieszProjection ρ)` are complementary subspaces of `E`. -/
theorem isCompl_ker_range_outerRieszProjection (T : E →L[ℂ] E) {ρ : ℝ}
    (hρ : T.essentialSpectralRadiusReal < ρ) :
    IsCompl (LinearMap.ker (T.outerRieszProjection ρ).toLinearMap)
      (LinearMap.range (T.outerRieszProjection ρ).toLinearMap) := by
  obtain ⟨C, hC, hP⟩ := exists_isSpectralCycle_outerSpectrum T hρ
  rw [hP]; exact (LinearPMap.isCompl_range_ker_rieszProjection hC).symm

/-- `T` leaves `range (T.outerRieszProjection ρ)` invariant. -/
theorem mapsTo_range_outerRieszProjection (T : E →L[ℂ] E) {ρ : ℝ}
    (hρ : T.essentialSpectralRadiusReal < ρ) :
    ∀ x ∈ LinearMap.range (T.outerRieszProjection ρ).toLinearMap,
      T x ∈ LinearMap.range (T.outerRieszProjection ρ).toLinearMap := by
  rintro x ⟨u, rfl⟩
  exact ⟨T u, (DFunLike.congr_fun (commute_outerRieszProjection T hρ).eq u).symm⟩

/-- `T` leaves `ker (T.outerRieszProjection ρ)` invariant. -/
theorem mapsTo_ker_outerRieszProjection (T : E →L[ℂ] E) {ρ : ℝ}
    (hρ : T.essentialSpectralRadiusReal < ρ) :
    ∀ x ∈ LinearMap.ker (T.outerRieszProjection ρ).toLinearMap,
      T x ∈ LinearMap.ker (T.outerRieszProjection ρ).toLinearMap := by
  intro x hx
  change T.outerRieszProjection ρ (T x) = 0
  rw [← mul_apply_eq_comp, ← (commute_outerRieszProjection T hρ).eq, mul_apply_eq_comp,
    show T.outerRieszProjection ρ x = 0 from hx, map_zero]

/-- The **outer spectral part** `T₁ : X₁ →L[ℂ] X₁` obtained by restricting `T` to
`X₁ = range (T.outerRieszProjection ρ)`. -/
noncomputable def outerSpectralPart (T : E →L[ℂ] E) (ρ : ℝ)
    (hρ : T.essentialSpectralRadiusReal < ρ) :
    LinearMap.range (T.outerRieszProjection ρ).toLinearMap →L[ℂ]
      LinearMap.range (T.outerRieszProjection ρ).toLinearMap :=
  (T.comp (LinearMap.range (T.outerRieszProjection ρ).toLinearMap).subtypeL).codRestrict
    (LinearMap.range (T.outerRieszProjection ρ).toLinearMap)
    fun x ↦ mapsTo_range_outerRieszProjection T hρ x x.2

/-- Definitional unfolding of `ContinuousLinearMap.outerSpectralPart`. -/
theorem outerSpectralPart_def (T : E →L[ℂ] E) (ρ : ℝ) (hρ : T.essentialSpectralRadiusReal < ρ) :
    T.outerSpectralPart ρ hρ =
      (T.comp (LinearMap.range (T.outerRieszProjection ρ).toLinearMap).subtypeL).codRestrict
        (LinearMap.range (T.outerRieszProjection ρ).toLinearMap)
        fun x ↦ mapsTo_range_outerRieszProjection T hρ x x.2 := rfl

@[simp, grind =] theorem coe_outerSpectralPart_apply (T : E →L[ℂ] E) {ρ : ℝ}
    (hρ : T.essentialSpectralRadiusReal < ρ)
    (x : LinearMap.range (T.outerRieszProjection ρ).toLinearMap) :
    (T.outerSpectralPart ρ hρ x : E) = T (x : E) := rfl

/-- The **inner spectral part** `T₀ : X₀ →L[ℂ] X₀` obtained by restricting `T` to
`X₀ = ker (T.outerRieszProjection ρ)`. -/
noncomputable def innerSpectralPart (T : E →L[ℂ] E) (ρ : ℝ)
    (hρ : T.essentialSpectralRadiusReal < ρ) :
    LinearMap.ker (T.outerRieszProjection ρ).toLinearMap →L[ℂ]
      LinearMap.ker (T.outerRieszProjection ρ).toLinearMap :=
  (T.comp (LinearMap.ker (T.outerRieszProjection ρ).toLinearMap).subtypeL).codRestrict
    (LinearMap.ker (T.outerRieszProjection ρ).toLinearMap)
    fun x ↦ mapsTo_ker_outerRieszProjection T hρ x x.2

/-- Definitional unfolding of `ContinuousLinearMap.innerSpectralPart`. -/
theorem innerSpectralPart_def (T : E →L[ℂ] E) (ρ : ℝ) (hρ : T.essentialSpectralRadiusReal < ρ) :
    T.innerSpectralPart ρ hρ =
      (T.comp (LinearMap.ker (T.outerRieszProjection ρ).toLinearMap).subtypeL).codRestrict
        (LinearMap.ker (T.outerRieszProjection ρ).toLinearMap)
        fun x ↦ mapsTo_ker_outerRieszProjection T hρ x x.2 := rfl

@[simp, grind =] theorem coe_innerSpectralPart_apply (T : E →L[ℂ] E) {ρ : ℝ}
    (hρ : T.essentialSpectralRadiusReal < ρ)
    (x : LinearMap.ker (T.outerRieszProjection ρ).toLinearMap) :
    (T.innerSpectralPart ρ hρ x : E) = T (x : E) := rfl

/-- The spectrum of `T.outerSpectralPart ρ hρ` equals `spectrum ℂ T ∩ {z | ρ < ‖z‖}`. -/
theorem spectrum_outerSpectralPart (T : E →L[ℂ] E) {ρ : ℝ}
    (hρ : T.essentialSpectralRadiusReal < ρ) :
    spectrum ℂ (T.outerSpectralPart ρ hρ) = spectrum ℂ T ∩ {z : ℂ | ρ < ‖z‖} := by
  obtain ⟨C, hC, hP⟩ := exists_isSpectralCycle_outerSpectrum T hρ
  have hM_inv : ∀ x ∈ LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap,
      T x ∈ LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap := by
    rw [← hP]; exact mapsTo_range_outerRieszProjection T hρ
  have hTM_eq : LinearPMap.spectralPartOnRange hC =
      (T.comp (LinearMap.range
        ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL).codRestrict
        _ fun x ↦ hM_inv x x.2 :=
    ext fun x ↦ Subtype.ext (LinearPMap.coe_spectralPartOnRange_apply hC x)
  rw [outerSpectralPart_def,
    spectrum_codRestrict_congr (congrArg (fun Q : E →L[ℂ] E ↦ LinearMap.range Q.toLinearMap) hP)
      (mapsTo_range_outerRieszProjection T hρ) hM_inv,
    ← hTM_eq, LinearPMap.spectrum_spectralPartOnRange hC]

/-- The spectrum of `T.innerSpectralPart ρ hρ` equals `spectrum ℂ T ∩ {z | ‖z‖ ≤ ρ}`. -/
theorem spectrum_innerSpectralPart (T : E →L[ℂ] E) {ρ : ℝ}
    (hρ : T.essentialSpectralRadiusReal < ρ) :
    spectrum ℂ (T.innerSpectralPart ρ hρ) = spectrum ℂ T ∩ {z : ℂ | ‖z‖ ≤ ρ} := by
  obtain ⟨C, hC, hP⟩ := exists_isSpectralCycle_outerSpectrum T hρ
  obtain ⟨hN_inv, hspec⟩ := spectrum_restrict_ker_rieszProjection hC
  rw [innerSpectralPart_def,
    spectrum_codRestrict_congr (congrArg (fun Q : E →L[ℂ] E ↦ LinearMap.ker Q.toLinearMap) hP)
      (mapsTo_ker_outerRieszProjection T hρ) hN_inv, hspec]
  ext z; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩⟩

/-- The Gelfand spectral radius of the inner spectral part `T₀` is at most `ρ`. -/
theorem gelfandRadius_innerSpectralPart_le (T : E →L[ℂ] E) {ρ : ℝ}
    (hρ : T.essentialSpectralRadiusReal < ρ) : gelfandRadius (T.innerSpectralPart ρ hρ) ≤ ρ := by
  have : CompleteSpace (LinearMap.ker (T.outerRieszProjection ρ).toLinearMap) :=
    (isClosed_ker_outerRieszProjection T ρ).completeSpace_coe
  have hρ0 : 0 ≤ ρ := (essentialSpectralRadiusReal_nonneg T).trans hρ.le
  rw [← ENNReal.ofReal_le_ofReal_iff hρ0, ← spectrum.spectralRadius_eq_gelfandRadius,
    spectralRadius_eq_of_unital, spectrum_innerSpectralPart T hρ]
  refine iSup₂_le fun z hz ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hz.2

/-- When `ρ < gelfandRadius T`, every peripheral spectral point `μ ∈ spectrum ℂ T` with
`‖μ‖ = gelfandRadius T` lies in `spectrum ℂ (T.outerSpectralPart ρ hρ)`. -/
theorem mem_spectrum_outerSpectralPart_of_norm_eq_gelfandRadius {T : E →L[ℂ] E} {ρ : ℝ}
    (hρ : T.essentialSpectralRadiusReal < ρ) (hρr : ρ < gelfandRadius T)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ T) (hnorm : ‖μ‖ = gelfandRadius T) :
    μ ∈ spectrum ℂ (T.outerSpectralPart ρ hρ) := by
  rw [spectrum_outerSpectralPart T hρ]; exact ⟨hμ, by rw [← hnorm] at hρr; exact hρr⟩

/-- When `T.essentialSpectralRadiusReal < ρ < gelfandRadius T`, `range (T.outerRieszProjection ρ)`
is nontrivial and `gelfandRadius (T.outerSpectralPart ρ hρ) = gelfandRadius T`. -/
theorem nontrivial_and_gelfandRadius_outerSpectralPart_eq (T : E →L[ℂ] E) {ρ : ℝ}
    (hρ : T.essentialSpectralRadiusReal < ρ) (hρr : ρ < gelfandRadius T) :
    Nontrivial (LinearMap.range (T.outerRieszProjection ρ).toLinearMap) ∧
      gelfandRadius (T.outerSpectralPart ρ hρ) = gelfandRadius T := by
  have hE_nt : Nontrivial E := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have hT0 : T = 0 := Subsingleton.elim T 0
    rw [hT0, gelfandRadius_zero] at hρr
    linarith [essentialSpectralRadiusReal_nonneg (0 : E →L[ℂ] E), hT0 ▸ hρ]
  have : Nontrivial (E →L[ℂ] E) := ⟨1, 0, fun h10 ↦ by
    obtain ⟨x, hx⟩ := exists_ne (0 : E); exact hx (by simpa using DFunLike.congr_fun h10 x)⟩
  obtain ⟨μ₀, hμ₀_spec, hμ₀_norm⟩ := spectrum.exists_nnNorm_eq_spectralRadius T
  rw [spectrum.spectralRadius_eq_gelfandRadius, ← ENNReal.ofReal_coe_nnreal] at hμ₀_norm
  have hnorm_eq : ‖μ₀‖ = gelfandRadius T :=
    (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg μ₀) (gelfandRadius_nonneg T)).mp hμ₀_norm
  have hμ₀_T1 := mem_spectrum_outerSpectralPart_of_norm_eq_gelfandRadius hρ hρr hμ₀_spec hnorm_eq
  have : FiniteDimensional ℂ (LinearMap.range (T.outerRieszProjection ρ).toLinearMap) :=
    finiteDimensional_range_outerRieszProjection T hρ
  have hX1_nt : Nontrivial (LinearMap.range (T.outerRieszProjection ρ).toLinearMap) := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact hμ₀_T1 (spectrum.mem_resolventSet_of_left_right_inverse (b := 0) (c := 0)
      (ext fun _ ↦ Subsingleton.elim _ _) (ext fun _ ↦ Subsingleton.elim _ _))
  refine ⟨hX1_nt, le_antisymm ?_ (hnorm_eq ▸ norm_le_gelfandRadius_of_mem_spectrum hμ₀_T1)⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (gelfandRadius_nonneg T),
    ← spectrum.spectralRadius_eq_gelfandRadius, ← spectrum.spectralRadius_eq_gelfandRadius,
    spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, spectrum_outerSpectralPart T hρ]
  exact iSup₂_le fun z hz ↦ le_biSup (fun k : ℂ ↦ (‖k‖₊ : ℝ≥0∞)) hz.1

/-- When `T.essentialSpectralRadiusReal < ρ < gelfandRadius T`,
`gelfandRadius (T.outerSpectralPart ρ hρ) = gelfandRadius T`. -/
theorem gelfandRadius_outerSpectralPart_eq (T : E →L[ℂ] E) {ρ : ℝ}
    (hρ : T.essentialSpectralRadiusReal < ρ) (hρr : ρ < gelfandRadius T) :
    gelfandRadius (T.outerSpectralPart ρ hρ) = gelfandRadius T :=
  (nontrivial_and_gelfandRadius_outerSpectralPart_eq T hρ hρr).2

/-- For every `μ : ℂ` with `ρ < ‖μ‖` and `k : ℕ∞`, `genEigenspace T.toLinearMap μ k` lies in
`range (T.outerRieszProjection ρ)`. -/
theorem genEigenspace_le_range_outerRieszProjection (T : E →L[ℂ] E) {ρ : ℝ}
    (hρ : T.essentialSpectralRadiusReal < ρ) {μ : ℂ} (hμ_gt : ρ < ‖μ‖) (k : ℕ∞) :
    Module.End.genEigenspace T.toLinearMap μ k ≤
      LinearMap.range (T.outerRieszProjection ρ).toLinearMap :=
  genEigenspace_le_range_of_commute_idempotent (outerRieszProjection_mul_self T hρ)
    (commute_outerRieszProjection T hρ) (mapsTo_ker_outerRieszProjection T hρ)
    (by rw [← innerSpectralPart_def T ρ hρ, spectrum_innerSpectralPart T hρ]
        exact fun h ↦ not_le_of_gt hμ_gt h.2) k

/-- An element `x` of `range (T.outerRieszProjection ρ)` lies in the generalized eigenspace of
`T.outerSpectralPart ρ hρ` iff `(x : E)` lies in `Module.End.genEigenspace T.toLinearMap μ k`. -/
theorem mem_genEigenspace_outerSpectralPart_iff (T : E →L[ℂ] E) {ρ : ℝ}
    (hρ : T.essentialSpectralRadiusReal < ρ) (μ : ℂ) (k : ℕ∞)
    (x : LinearMap.range (T.outerRieszProjection ρ).toLinearMap) :
    x ∈ Module.End.genEigenspace (T.outerSpectralPart ρ hρ).toLinearMap μ k ↔
      (x : E) ∈ Module.End.genEigenspace T.toLinearMap μ k := by
  simp only [Module.End.mem_genEigenspace]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ← Subtype.coe_inj, ZeroMemClass.coe_zero,
    outerSpectralPart_def, coe_restrict_sub_smul_pow (mapsTo_range_outerRieszProjection T hρ) μ n x]

/-- For `ρ < ‖μ‖` and `k : ℕ∞`, the subspace inclusion maps the generalized eigenspace of
`T.outerSpectralPart ρ hρ` onto `Module.End.genEigenspace T.toLinearMap μ k`. -/
theorem map_genEigenspace_outerSpectralPart_eq (T : E →L[ℂ] E) {ρ : ℝ}
    (hρ : T.essentialSpectralRadiusReal < ρ) {μ : ℂ} (hμ_gt : ρ < ‖μ‖) (k : ℕ∞) :
    Submodule.map (LinearMap.range (T.outerRieszProjection ρ).toLinearMap).subtype
        (Module.End.genEigenspace (T.outerSpectralPart ρ hρ).toLinearMap μ k) =
      Module.End.genEigenspace T.toLinearMap μ k := by
  ext x; simp only [Submodule.mem_map, Submodule.coe_subtype]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (mem_genEigenspace_outerSpectralPart_iff T hρ μ k y).mp hy,
    fun hx ↦ ?_⟩
  have hx1 := genEigenspace_le_range_outerRieszProjection T hρ hμ_gt k hx
  exact ⟨⟨x, hx1⟩, (mem_genEigenspace_outerSpectralPart_iff T hρ μ k ⟨x, hx1⟩).mpr hx, rfl⟩

private lemma coe_innerSpectralPart_pow_apply (T : E →L[ℂ] E) {ρ : ℝ}
    (hρ : T.essentialSpectralRadiusReal < ρ) (n : ℕ)
    (x₀ : LinearMap.ker (T.outerRieszProjection ρ).toLinearMap) :
    (((T.innerSpectralPart ρ hρ) ^ n) x₀ : E) = (T ^ n) (x₀ : E) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      coe_innerSpectralPart_apply, ih]

/-- **Geometric iterate bound on `X₀`**: for `r > gelfandRadius (T.innerSpectralPart ρ hρ)`, there
exists `C > 0` with `‖(T.innerSpectralPart ρ hρ) ^ n‖ ≤ C * r ^ n` for all `n : ℕ`. -/
theorem exists_norm_pow_innerSpectralPart_le (T : E →L[ℂ] E) {ρ r : ℝ}
    (hρ : T.essentialSpectralRadiusReal < ρ)
    (hr : gelfandRadius (T.innerSpectralPart ρ hρ) < r) :
    ∃ C > 0, ∀ n : ℕ, ‖(T.innerSpectralPart ρ hρ) ^ n‖ ≤ C * r ^ n :=
  norm_pow_le_mul_pow_of_gelfandRadius_lt (T.innerSpectralPart ρ hρ) hr

/-- **Iterate decay on `X₀`**: for `r > gelfandRadius (T.innerSpectralPart ρ hρ)` and
`x₀ ∈ ker (T.outerRieszProjection ρ)`, `‖(T ^ n) x₀‖ / r ^ n → 0` as `n → ∞`. -/
theorem tendsto_norm_pow_div_pow_zero_of_mem_ker_outerRieszProjection (T : E →L[ℂ] E) {ρ r : ℝ}
    (hρ : T.essentialSpectralRadiusReal < ρ)
    (hr : gelfandRadius (T.innerSpectralPart ρ hρ) < r)
    {x₀ : E} (hx₀ : x₀ ∈ LinearMap.ker (T.outerRieszProjection ρ).toLinearMap) :
    Tendsto (fun n : ℕ ↦ ‖(T ^ n) x₀‖ / r ^ n) atTop (𝓝 0) := by
  let r₀ := (gelfandRadius (T.innerSpectralPart ρ hρ) + r) / 2
  have hr₀_gt : gelfandRadius (T.innerSpectralPart ρ hρ) < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < r := by dsimp [r₀]; linarith
  have hr₀_nonneg : 0 ≤ r₀ := (gelfandRadius_nonneg _).trans hr₀_gt.le
  have hr_pos : 0 < r := hr₀_nonneg.trans_lt hr₀_lt
  obtain ⟨C, _, hC⟩ := exists_norm_pow_innerSpectralPart_le T hρ hr₀_gt
  have hlim : Tendsto (fun n : ℕ ↦ (C * ‖x₀‖) * (r₀ / r) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hr₀_nonneg hr_pos.le) ((div_lt_one hr_pos).mpr hr₀_lt)).const_mul (C * ‖x₀‖)
  refine squeeze_zero
    (fun n ↦ div_nonneg (norm_nonneg _) (pow_nonneg hr_pos.le n)) (fun n ↦ ?_) hlim
  have hpow : ‖(T ^ n) x₀‖ ≤ C * r₀ ^ n * ‖x₀‖ := by
    have hnorm : ‖(T ^ n) x₀‖ = ‖((T.innerSpectralPart ρ hρ) ^ n) ⟨x₀, hx₀⟩‖ := by
      rw [← coe_innerSpectralPart_pow_apply T hρ n ⟨x₀, hx₀⟩]; rfl
    rw [hnorm]
    exact (le_opNorm ((T.innerSpectralPart ρ hρ) ^ n) ⟨x₀, hx₀⟩).trans
      (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
  calc ‖(T ^ n) x₀‖ / r ^ n ≤ (C * r₀ ^ n * ‖x₀‖) / r ^ n :=
        div_le_div_of_nonneg_right hpow (pow_nonneg hr_pos.le n)
    _ = (C * ‖x₀‖) * (r₀ / r) ^ n := by
        rw [mul_right_comm C (r₀ ^ n) ‖x₀‖, mul_div_assoc, ← div_pow]

/-- **Outer Hyperbolic Spectral Splitting Theorem**: for `T : E →L[ℂ] E` and
`ρ > T.essentialSpectralRadiusReal`, there exists a continuous idempotent projection `P` commuting
with `T` splitting `E = ker P ⊕ range P` with `FiniteDimensional ℂ (range P)`, closed `ker P`,
restrictions `T₀, T₁` separating `spectrum ℂ T` at modulus `ρ`, `gelfandRadius T₀ ≤ ρ` with
geometric iterate decay, matching generalized eigenspaces on `range P`, and
`gelfandRadius T₁ = gelfandRadius T` whenever `ρ < gelfandRadius T`. -/
theorem exists_outerSpectralSplitting (T : E →L[ℂ] E) {ρ : ℝ}
    (hρ : T.essentialSpectralRadiusReal < ρ) :
    ∃ P : E →L[ℂ] E,
      P * P = P ∧ T * P = P * T ∧
      FiniteDimensional ℂ (LinearMap.range P.toLinearMap) ∧
      IsClosed (LinearMap.ker P.toLinearMap : Set E) ∧
      IsCompl (LinearMap.ker P.toLinearMap) (LinearMap.range P.toLinearMap) ∧
      ∃ (T₀ : LinearMap.ker P.toLinearMap →L[ℂ] LinearMap.ker P.toLinearMap)
        (T₁ : LinearMap.range P.toLinearMap →L[ℂ] LinearMap.range P.toLinearMap),
        (∀ x : LinearMap.ker P.toLinearMap, (T₀ x : E) = T (x : E)) ∧
        (∀ x : LinearMap.range P.toLinearMap, (T₁ x : E) = T (x : E)) ∧
        spectrum ℂ T₁ = spectrum ℂ T ∩ {z : ℂ | ρ < ‖z‖} ∧
        spectrum ℂ T₀ = spectrum ℂ T ∩ {z : ℂ | ‖z‖ ≤ ρ} ∧
        gelfandRadius T₀ ≤ ρ ∧
        (ρ < gelfandRadius T →
          Nontrivial (LinearMap.range P.toLinearMap) ∧ gelfandRadius T₁ = gelfandRadius T ∧
            ∀ μ ∈ spectrum ℂ T, ‖μ‖ = gelfandRadius T → μ ∈ spectrum ℂ T₁) ∧
        (∀ μ ∈ spectrum ℂ T, ρ < ‖μ‖ → ∀ k : ℕ∞,
          (∀ x ∈ Module.End.genEigenspace T.toLinearMap μ k,
            ∃ hx : x ∈ LinearMap.range P.toLinearMap,
              P x = x ∧ ⟨x, hx⟩ ∈ Module.End.genEigenspace T₁.toLinearMap μ k) ∧
          (∀ x ∈ Module.End.genEigenspace T₁.toLinearMap μ k,
            (x : E) ∈ Module.End.genEigenspace T.toLinearMap μ k)) ∧
        (∀ r : ℝ, gelfandRadius T₀ < r →
          (∃ C > 0, ∀ n : ℕ, ‖T₀ ^ n‖ ≤ C * r ^ n) ∧
          (∀ x₀ ∈ LinearMap.ker P.toLinearMap,
            Tendsto (fun n : ℕ ↦ ‖(T ^ n) x₀‖ / r ^ n) atTop (𝓝 0))) := by
  refine ⟨T.outerRieszProjection ρ, outerRieszProjection_mul_self T hρ,
    (commute_outerRieszProjection T hρ).eq, finiteDimensional_range_outerRieszProjection T hρ,
    isClosed_ker_outerRieszProjection T ρ, isCompl_ker_range_outerRieszProjection T hρ,
    T.innerSpectralPart ρ hρ, T.outerSpectralPart ρ hρ,
    fun x ↦ coe_innerSpectralPart_apply T hρ x, fun x ↦ coe_outerSpectralPart_apply T hρ x,
    spectrum_outerSpectralPart T hρ, spectrum_innerSpectralPart T hρ,
    gelfandRadius_innerSpectralPart_le T hρ, fun hρr ↦ ?_, fun μ _ hμ_gt k ↦ ?_,
    fun r hr ↦ ⟨exists_norm_pow_innerSpectralPart_le T hρ hr,
      fun x₀ hx₀ ↦ tendsto_norm_pow_div_pow_zero_of_mem_ker_outerRieszProjection T hρ hr hx₀⟩⟩
  · obtain ⟨hnt, hrad⟩ := nontrivial_and_gelfandRadius_outerSpectralPart_eq T hρ hρr
    exact ⟨hnt, hrad, fun μ hμ hnorm ↦
      mem_spectrum_outerSpectralPart_of_norm_eq_gelfandRadius hρ hρr hμ hnorm⟩
  · refine ⟨fun x hx ↦ ?_, fun x hx ↦
      (mem_genEigenspace_outerSpectralPart_iff T hρ μ k x).mp hx⟩
    have hx1 := genEigenspace_le_range_outerRieszProjection T hρ hμ_gt k hx
    refine ⟨hx1, ?_, (mem_genEigenspace_outerSpectralPart_iff T hρ μ k ⟨x, hx1⟩).mpr hx⟩
    obtain ⟨u, rfl⟩ := hx1; exact DFunLike.congr_fun (outerRieszProjection_mul_self T hρ) u

end OuterSpectralSplitting

/-! ### Concrete infinite-dimensional witnesses on `ℓ²(ℕ; ℂ)` -/

section Witnesses

/-- **Compact witness on `ℓ²(ℕ; ℂ)`**: `lpCoordProjZero` has real essential spectral radius `0` and
Gelfand spectral radius `1`. -/
theorem essentialSpectralRadiusReal_lpCoordProjZero :
    lpCoordProjZero.essentialSpectralRadiusReal = 0 ∧ gelfandRadius lpCoordProjZero = 1 := by
  have hne : lpCoordProjZero ≠ 0 := fun h0 ↦ by
    have heval := congrArg (fun S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦
      S (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)) 0) h0
    simp [lpCoordProjZero_apply, lp.single_apply] at heval
  exact ⟨essentialSpectralRadiusReal_of_isCompactOperator isCompactOperator_lpCoordProjZero,
    IsIdempotentElem.gelfandRadius_eq_one lpCoordProjZero_mul_self hne⟩

/-- **Strict intermediate essential-spectral-radius witness on `ℓ²(ℕ; ℂ)`**: `T = (1 / 2) • I + P₀`
has `T.essentialSpectralRadiusReal = 1 / 2`, `3 / 2 ≤ gelfandRadius T`, and a nontrivial
finite-dimensional outer spectral subspace at `ρ = 1`. -/
theorem outerSpectralSplitting_lpTwo_witness :
    let T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
      ((1 / 2 : ℂ) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) + lpCoordProjZero
    T.essentialSpectralRadiusReal = 1 / 2 ∧ (3 / 2 : ℝ) ≤ gelfandRadius T ∧
      Nontrivial (LinearMap.range (T.outerRieszProjection 1).toLinearMap) ∧
      FiniteDimensional ℂ (LinearMap.range (T.outerRieszProjection 1).toLinearMap) := by
  let T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    ((1 / 2 : ℂ) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) + lpCoordProjZero
  have hess : T.essentialSpectralRadiusReal = 1 / 2 := by
    dsimp only [T]
    have hinf : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
      nontrivial_calkinAlgebra_iff.mp instNontrivialCalkinAlgebraL2Complex
    rw [essentialSpectralRadiusReal_add_of_isCompactOperator _ isCompactOperator_lpCoordProjZero,
      essentialSpectralRadiusReal_smul,
      show (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).essentialSpectralRadiusReal = 1
        from essentialSpectralRadiusReal_id hinf, mul_one]
    norm_num
  have hmem : (3 / 2 : ℂ) ∈ spectrum ℂ T := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro hu
    let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
    have hTe₀ : T e₀ = (3 / 2 : ℂ) • e₀ := by
      ext n; by_cases hn : n = 0
      · subst hn
        simp only [T, add_apply, smul_apply, one_apply_eq_self, lpCoordProjZero_apply,
          lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e₀,
          lp.single_apply]
        norm_num
      · simp only [T, add_apply, smul_apply, one_apply_eq_self, lpCoordProjZero_apply,
          lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e₀,
          lp.single_apply, Pi.single_eq_of_ne hn, mul_zero, add_zero]
    have he₀_0 : e₀ = 0 := (isUnit_iff_bijective.mp hu).injective (by simp [hTe₀])
    have h10 := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0) he₀_0
    simp [e₀, lp.single_apply] at h10
  have hrad : (3 / 2 : ℝ) ≤ gelfandRadius T := by
    have hle := norm_le_gelfandRadius_of_mem_spectrum hmem
    rwa [show ‖(3 / 2 : ℂ)‖ = 3 / 2 by norm_num] at hle
  have hρ : T.essentialSpectralRadiusReal < 1 := by linarith
  exact ⟨hess, hrad, (nontrivial_and_gelfandRadius_outerSpectralPart_eq T hρ (by linarith)).1,
    finiteDimensional_range_outerRieszProjection T hρ⟩

end Witnesses

end ContinuousLinearMap
