module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Probability.Independence.Basic
public import PaperLib.Analysis.Matrix.AscendingWeyl
public import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic

import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.SpectralMeasure.Wasserstein
import TauCeti.MeasureTheory.Measure.ResolventTransform.Expansion
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Empirical Spectral Convergence in Probability and Spectral Perturbation Bounds

Varying-space weak convergence in probability of empirical spectral measures of Hermitian random
matrices, Hoffman–Wielandt Frobenius and continuous functional calculus congruence perturbations,
flat-regime fourth-moment sample covariance Frobenius bounds, and non-vacuity witnesses.

## Main declarations

* `Matrix.IsHermitian.{real_affine, conj_cfc}`.
* `ProbabilityTheory.TendstoSpectralDistributionInProb`, `_def`, `_iff`.
* `ProbabilityTheory.tendstoSpectralDistributionInProb_{smul_one, of_affine, of_affine_tendsto,
  of_congr_inProb, of_levyProkhorov, iff_levyProkhorov, of_resolventTransform_closure,
  of_tendsto_resolventTransform_inProb, iff_tendsto_resolventTransform_inProb}`.
* `ProbabilityTheory.tendstoSpectralDistributionInProb_{of_frobenius, of_integral_frobenius_div}`.
* `ProbabilityTheory.tendstoSpectralDistributionInProb_{conj_cfc, conj_diagonal}`.
* `ProbabilityTheory.integrable_frobenius_norm_sampleCovariance_sub_smul_one_sq`,
  `integral_frobenius_norm_sampleCovariance_sub_smul_one_sq_{eq, le, eq_of_const}`,
  `integral_frobenius_norm_sampleCovariance_sub_one_sq_{le, le_sup', eq_of_const}`,
  `tendstoSpectralDistributionInProb_sampleCovariance_dirac{, _one}`.
* `ProbabilityTheory.tendstoSpectralDistributionInProb_zero_dirac_zero`,
  `not_tendstoSpectralDistributionInProb_{smul_one_dirac_of_ne, zero_dirac_one}`.
-/

public section
noncomputable section

open Filter Matrix MeasureTheory Polynomial Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Hermitian closure helpers -/

namespace Matrix.IsHermitian

/-- Real affine combinations `a • A + b • 1` preserve Hermiticity. -/
theorem real_affine {ι 𝕜 : Type*} [DecidableEq ι] [RCLike 𝕜] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (a b : ℝ) : (a • A + b • (1 : Matrix ι ι 𝕜)).IsHermitian :=
  (hA.smul_real a).add (isHermitian_one.smul_real b)

/-- Real continuous functional calculus congruence `cfc f D * M * cfc f D` is Hermitian. -/
theorem conj_cfc {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {M : Matrix ι ι 𝕜}
    (hM : M.IsHermitian) (D : Matrix ι ι 𝕜) (f : ℝ → ℝ) : (cfc f D * M * cfc f D).IsHermitian := by
  have hcf : (cfc f D).IsHermitian := by
    simpa only [IsHermitian, isSelfAdjoint_iff, Matrix.star_eq_conjTranspose]
      using cfc_predicate f D
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hcf.eq, hM.eq, Matrix.mul_assoc]

end Matrix.IsHermitian

namespace ProbabilityTheory

/-! ### Varying-space weak convergence in probability of empirical spectral measures -/

section WeakConvergenceInProb

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]
variable {𝕜 : Type*} [RCLike 𝕜]

/-- Varying-space weak convergence in probability of empirical spectral measures of Hermitian
random matrices `M n : Ω n → Matrix (ι n) (ι n) 𝕜` on `(Ω n, P n)` to `μ` on `ℝ`. -/
@[expose] def TendstoSpectralDistributionInProb (P : ∀ n, Measure (Ω n))
    (M : ∀ n, Ω n → Matrix (ι n) (ι n) 𝕜) (hM : ∀ n ω, (M n ω).IsHermitian) (μ : Measure ℝ) :
    Prop :=
  ∀ (f : BoundedContinuousFunction ℝ ℝ) {ε : ℝ}, 0 < ε → Tendsto (fun n ↦ (P n).real {ω : Ω n |
    ε ≤ |∫ t, f t ∂((M n ω).spectralMeasure (hM n ω) : Measure ℝ) - ∫ t, f t ∂μ|}) atTop (𝓝 0)

theorem tendstoSpectralDistributionInProb_def (P : ∀ n, Measure (Ω n))
    (M : ∀ n, Ω n → Matrix (ι n) (ι n) 𝕜) (hM : ∀ n ω, (M n ω).IsHermitian) (μ : Measure ℝ) :
    TendstoSpectralDistributionInProb P M hM μ =
      (∀ (f : BoundedContinuousFunction ℝ ℝ) {ε : ℝ}, 0 < ε → Tendsto (fun n ↦ (P n).real {ω : Ω n |
        ε ≤ |∫ t, f t ∂((M n ω).spectralMeasure (hM n ω) : Measure ℝ) - ∫ t, f t ∂μ|})
        atTop (𝓝 0)) := rfl

@[simp, grind =]
theorem tendstoSpectralDistributionInProb_iff (P : ∀ n, Measure (Ω n))
    (M : ∀ n, Ω n → Matrix (ι n) (ι n) 𝕜) (hM : ∀ n ω, (M n ω).IsHermitian) (μ : Measure ℝ) :
    TendstoSpectralDistributionInProb P M hM μ ↔
      ∀ (f : BoundedContinuousFunction ℝ ℝ) {ε : ℝ}, 0 < ε → Tendsto (fun n ↦ (P n).real {ω : Ω n |
        ε ≤ |∫ t, f t ∂((M n ω).spectralMeasure (hM n ω) : Measure ℝ) - ∫ t, f t ∂μ|})
        atTop (𝓝 0) := Iff.rfl

private lemma tendsto_mReal_of_subset {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {s t : ∀ n, Set (Ω n)} (hst : ∀ᶠ n in atTop, s n ⊆ t n)
    (ht : Tendsto (fun n ↦ (P n).real (t n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real (s n)) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (hst.mono fun n h ↦ measureReal_mono h (measure_ne_top (P n) _)) ht

private lemma tendsto_mReal_union {P : ∀ n, Measure (Ω n)}
    {s t : ∀ n, Set (Ω n)} (hs : Tendsto (fun n ↦ (P n).real (s n)) atTop (𝓝 0))
    (ht : Tendsto (fun n ↦ (P n).real (t n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real (s n ∪ t n)) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_union_le (s n) (t n))
    (by simpa using hs.add ht)

private lemma exists_finset_resolventTransform_mem_of_mem_nhds
    {μ : ProbabilityMeasure ℝ} {U : Set (ProbabilityMeasure ℝ)} (hU : U ∈ 𝓝 μ)
    {D : Set ℂ} (hD : {z : ℂ | 0 < z.im} ⊆ closure D) :
    ∃ (s : Finset ℂ) (η : ℝ), (↑s : Set ℂ) ⊆ D ∧ 0 < η ∧ ∀ ν : ProbabilityMeasure ℝ,
      (∀ z ∈ s, ‖resolventTransform (ν : Measure ℝ) z - resolventTransform (μ : Measure ℝ) z‖ < η) →
        ν ∈ U := by
  classical
  obtain ⟨C, hCD, hCc, hDC⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace D).exists_countable_dense_subset
  have hC_clos : {z : ℂ | 0 < z.im} ⊆ closure C := hD.trans (closure_minimal hDC isClosed_closure)
  have hC_ne : C.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    simpa [h] using hC_clos (show Complex.I ∈ {z : ℂ | 0 < z.im} by simp)
  obtain ⟨q, hq_surj⟩ := hCc.exists_eq_range hC_ne
  by_contra hno; push Not at hno
  have hex : ∀ m : ℕ, ∃ ν : ProbabilityMeasure ℝ,
      (∀ j ≤ m, ‖resolventTransform (ν : Measure ℝ) (q j) -
        resolventTransform (μ : Measure ℝ) (q j)‖ < ((m : ℝ) + 1)⁻¹) ∧ ν ∉ U := fun m ↦ by
    obtain ⟨ν, hν_lt, hνU⟩ := hno ((Finset.range (m + 1)).image q) ((m : ℝ) + 1)⁻¹ (by
      rw [Finset.coe_image, Finset.coe_range, Set.image_subset_iff]
      exact fun j _ ↦ hCD (hq_surj.symm ▸ Set.mem_range_self j)) (by positivity)
    exact ⟨ν, fun j (hj : j ≤ m) ↦ hν_lt _
      (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩), hνU⟩
  choose ν hν_lt hνU using hex
  have hconv (z : ℂ) (hz : z ∈ C) : Tendsto (fun m ↦ resolventTransform (ν m : Measure ℝ) z)
      atTop (𝓝 (resolventTransform (μ : Measure ℝ) z)) := by
    rcases (hq_surj ▸ hz) with ⟨j, rfl⟩; rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop j).mono fun m hm ↦ (hν_lt m j hm).le) (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  obtain ⟨m, hm⟩ := ((ProbabilityMeasure.tendsto_of_tendsto_resolventTransform_of_subset_closure
    hC_clos hconv).eventually hU).exists
  exact hνU m hm

private lemma tendsto_mReal_notMem_of_resolvent {P : ∀ n, Measure (Ω n)}
    [∀ n, IsFiniteMeasure (P n)] {M : ∀ n, Ω n → Matrix (ι n) (ι n) 𝕜}
    (hM : ∀ n ω, (M n ω).IsHermitian) {μ : ProbabilityMeasure ℝ} {D : Set ℂ}
    (hD : {z : ℂ | 0 < z.im} ⊆ closure D) {U : Set (ProbabilityMeasure ℝ)} (hU : U ∈ 𝓝 μ)
    (hres : ∀ z ∈ D, ∀ {ε : ℝ}, 0 < ε → Tendsto (fun n ↦ (P n).real {ω : Ω n |
      ε ≤ ‖resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z -
        resolventTransform (μ : Measure ℝ) z‖}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real {ω : Ω n | (M n ω).spectralMeasure (hM n ω) ∉ U}) atTop (𝓝 0) := by
  classical
  obtain ⟨s, η, hsD, hη, hs_imp⟩ := exists_finset_resolventTransform_mem_of_mem_nhds hU hD
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ (measureReal_mono (fun ω hω ↦ by
    by_contra hno; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hno
    exact hω (hs_imp _ hno)) (measure_ne_top (P n) _)).trans
      (measureReal_biUnion_finset_le s fun z ↦ {ω : Ω n | η ≤ ‖resolventTransform
        ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z - resolventTransform (μ : Measure ℝ) z‖}))
    (by simpa using tendsto_finsetSum s fun z hz ↦ hres z (hsD hz) hη)

private lemma spectralMeasure_affine {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {A : Matrix α α 𝕜} (hA : A.IsHermitian) (a b : ℝ)
    (haff : (a • A + b • (1 : Matrix α α 𝕜)).IsHermitian) :
    ((a • A + b • (1 : Matrix α α 𝕜)).spectralMeasure haff : Measure ℝ) =
      (A.spectralMeasure hA : Measure ℝ).map (fun x ↦ a * x + b) := by
  have hcfc : cfc (fun x : ℝ ↦ a * x + b) A = a • A + b • (1 : Matrix α α 𝕜) := by
    have hc (g : ℝ → ℝ) := A.finite_real_spectrum.continuousOn g
    rw [cfc_add A _ _ (hc _) (hc _), show cfc (fun x : ℝ ↦ a * x) A = a • cfc (fun x : ℝ ↦ x) A
      from by simpa [smul_eq_mul] using cfc_const_mul a (fun x : ℝ ↦ x) A,
      cfc_id' ℝ A hA.isSelfAdjoint, cfc_const b A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  have hcf : (cfc (fun x : ℝ ↦ a * x + b) A).IsHermitian := by rw [hcfc]; exact haff
  rw [Matrix.spectralMeasure_eq_of_charpoly_eq haff hcf (congrArg Matrix.charpoly hcfc.symm),
    show (cfc (fun x : ℝ ↦ a * x + b) A).spectralMeasure hcf =
      (A.spectralMeasure hA).map (fun x ↦ a * x + b) from by
    rw [Matrix.spectralMeasure_def, Matrix.spectralMeasure_def,
      map_empiricalMeasureOfFintype (by fun_prop)]
    refine empiricalMeasureOfFintype_eq_of_map_univ_val_eq
      (Multiset.map_injective (RCLike.ofReal_injective (K := 𝕜)) ?_)
    rw [Multiset.map_map, ← hcf.roots_charpoly_eq_eigenvalues, hA.charpoly_cfc_eq,
      show (∏ i : α, (X - C (((a * hA.eigenvalues i + b : ℝ) : 𝕜)))) =
        (Multiset.map (fun x : 𝕜 ↦ X - C x) (Multiset.map
          (fun i : α ↦ ((a * hA.eigenvalues i + b : ℝ) : 𝕜)) Finset.univ.val)).prod from by
        rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl,
      roots_multiset_prod_X_sub_C]; simp [Multiset.map_map], ProbabilityMeasure.toMeasure_map]

private lemma spectralMeasure_smul_one {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (c : ℝ) (hc : (c • (1 : Matrix α α 𝕜)).IsHermitian) :
    ((c • (1 : Matrix α α 𝕜)).spectralMeasure hc : Measure ℝ) = Measure.dirac c := by
  have h0 : (0 : Matrix α α 𝕜).IsHermitian := isHermitian_zero
  rw [Matrix.spectralMeasure_eq_of_charpoly_eq hc (h0.real_affine 0 c)
    (congrArg Matrix.charpoly (show c • (1 : Matrix α α 𝕜) = (0 : ℝ) • 0 + c • 1 by simp)),
    spectralMeasure_affine h0 0 c (h0.real_affine 0 c)]
  simp only [zero_mul, zero_add]; exact (Measure.map_const _ c).trans (by simp)

/-- Constant scalar matrices `c • 1` converge weakly in probability to `Measure.dirac c`. -/
theorem tendstoSpectralDistributionInProb_smul_one (P : ∀ n, Measure (Ω n)) (c : ℝ) :
    TendstoSpectralDistributionInProb P (fun n _ ↦ c • (1 : Matrix (ι n) (ι n) 𝕜))
      (fun _ _ ↦ isHermitian_one.smul_real c) (Measure.dirac c) := fun f ε hε ↦ by
  simp_rw [show ∀ n, {ω : Ω n | ε ≤ |∫ t, f t ∂((c • (1 : Matrix (ι n) (ι n) 𝕜)).spectralMeasure
    (isHermitian_one.smul_real c) : Measure ℝ) - ∫ t, f t ∂Measure.dirac c|} = ∅ from fun _ ↦ by
      ext; simp [spectralMeasure_smul_one, not_le_of_gt hε], measureReal_empty]
  exact tendsto_const_nhds

/-- Affine spectral transfer with constant coefficients `a, b : ℝ`. -/
theorem tendstoSpectralDistributionInProb_of_affine {P : ∀ n, Measure (Ω n)}
    {M : ∀ n, Ω n → Matrix (ι n) (ι n) 𝕜} (hM : ∀ n ω, (M n ω).IsHermitian) {μ : Measure ℝ}
    (hlim : TendstoSpectralDistributionInProb P M hM μ) (a b : ℝ) :
    TendstoSpectralDistributionInProb P (fun n ω ↦ a • M n ω + b • (1 : Matrix (ι n) (ι n) 𝕜))
      (fun n ω ↦ (hM n ω).real_affine a b) (μ.map (fun x ↦ a * x + b)) := fun f _ hε ↦ by
  have hm : Measurable (fun x : ℝ ↦ a * x + b) := by fun_prop
  simp_rw [spectralMeasure_affine (hM _ _) a b,
    integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
  exact hlim (f.compContinuous ⟨fun x : ℝ ↦ a * x + b, by fun_prop⟩) hε

section FiniteMeasureTransfers
variable {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]

/-- Congruence in probability preserves empirical spectral convergence. -/
theorem tendstoSpectralDistributionInProb_of_congr_inProb {M M' : ∀ n, Ω n → Matrix (ι n) (ι n) 𝕜}
    (hM : ∀ n ω, (M n ω).IsHermitian) (hM' : ∀ n ω, (M' n ω).IsHermitian) {μ : Measure ℝ}
    (hlim : TendstoSpectralDistributionInProb P M hM μ)
    (heq : Tendsto (fun n ↦ (P n).real {ω : Ω n | M n ω ≠ M' n ω}) atTop (𝓝 0)) :
    TendstoSpectralDistributionInProb P M' hM' μ := fun f _ hε ↦
  tendsto_mReal_of_subset (Eventually.of_forall fun n ω hω ↦ by
    by_cases h : M n ω = M' n ω
    · right; simpa only [Set.mem_ofPred_eq, Matrix.spectralMeasure_eq_of_charpoly_eq (hM n ω)
        (hM' n ω) (congrArg Matrix.charpoly h)] using hω
    · exact Or.inl h) (tendsto_mReal_union heq (hlim f hε))

variable {M : ∀ n, Ω n → Matrix (ι n) (ι n) 𝕜} (hM : ∀ n ω, (M n ω).IsHermitian)
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Convergence in probability of `levyProkhorovDist` implies weak convergence in probability. -/
theorem tendstoSpectralDistributionInProb_of_levyProkhorov
    (hLP : ∀ {δ : ℝ}, 0 < δ → Tendsto (fun n ↦ (P n).real {ω : Ω n |
      δ ≤ levyProkhorovDist ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) μ}) atTop (𝓝 0)) :
    TendstoSpectralDistributionInProb P M hM μ := fun f ε hε ↦ by
  let μP : ProbabilityMeasure ℝ := ⟨μ, inferInstance⟩
  obtain ⟨δ, hδ, hmap⟩ := Metric.continuousAt_iff.mp
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
      LevyProkhorov.continuous_toMeasure_probabilityMeasure).continuousAt ε hε
  refine tendsto_mReal_of_subset (Eventually.of_forall fun n ω hω ↦ ?_) (hLP hδ)
  by_contra hlt; simp only [Set.mem_ofPred_eq, not_le] at hlt
  exact not_le_of_gt (by simpa [Real.dist_eq, μP] using hmap (show dist
    (LevyProkhorov.ofMeasure ((M n ω).spectralMeasure (hM n ω))) (LevyProkhorov.ofMeasure μP) < δ
    by simpa [LevyProkhorov.dist_probabilityMeasure_def, μP])) hω

/-- Weak convergence in probability from resolvent (Stieltjes) transform convergence on any
`D ⊆ ℂ` whose closure contains `{z : ℂ | 0 < z.im}` (no measurability on `M` needed). -/
theorem tendstoSpectralDistributionInProb_of_resolventTransform_closure {D : Set ℂ}
    (hD : {z : ℂ | 0 < z.im} ⊆ closure D)
    (hres : ∀ z ∈ D, ∀ {ε : ℝ}, 0 < ε → Tendsto (fun n ↦ (P n).real {ω : Ω n |
      ε ≤ ‖resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z -
        resolventTransform μ z‖}) atTop (𝓝 0)) : TendstoSpectralDistributionInProb P M hM μ :=
  fun f ε hε ↦ by
    let μP : ProbabilityMeasure ℝ := ⟨μ, inferInstance⟩
    simpa only [Set.mem_ofPred_eq, not_lt] using tendsto_mReal_notMem_of_resolvent hM (μ := μP) hD
      (U := {ν : ProbabilityMeasure ℝ | |∫ t, f t ∂(ν : Measure ℝ) - ∫ t, f t ∂μ| < ε})
      (((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).tendsto μP).eventually
        (Metric.ball_mem_nhds _ hε) |>.mono fun _ hν ↦ by simpa [Real.dist_eq, μP] using hν) hres

/-- Weak convergence in probability from resolvent transform convergence on `{z : ℂ | 0 < z.im}`. -/
theorem tendstoSpectralDistributionInProb_of_tendsto_resolventTransform_inProb
    (hres : ∀ z : ℂ, 0 < z.im → ∀ {ε : ℝ}, 0 < ε → Tendsto (fun n ↦ (P n).real {ω : Ω n |
      ε ≤ ‖resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z -
        resolventTransform μ z‖}) atTop (𝓝 0)) : TendstoSpectralDistributionInProb P M hM μ :=
  tendstoSpectralDistributionInProb_of_resolventTransform_closure hM subset_closure
    fun z hz _ hε ↦ hres z hz hε

private lemma tendsto_resolventTransform_inProb_of_esd {hM : ∀ n ω, (M n ω).IsHermitian}
    (hlim : TendstoSpectralDistributionInProb P M hM μ) {z : ℂ} (hz : z.im ≠ 0) {ε : ℝ}
    (hε : 0 < ε) : Tendsto (fun n ↦ (P n).real {ω : Ω n |
      ε ≤ ‖resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z -
        resolventTransform μ z‖}) atTop (𝓝 0) := by
  let mk (L : ℂ →L[ℝ] ℝ) (hL : ∀ w, |L w| ≤ ‖w‖) : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ ↦ L (resolvent (R := ℝ) z x))
      (L.continuous.comp (Complex.continuous_resolvent_real hz)) |z.im|⁻¹
      fun x ↦ by rw [Real.norm_eq_abs]; exact (hL _).trans (Complex.norm_resolvent_real_le z x hz)
  have hint (ν : Measure ℝ) [IsFiniteMeasure ν] : Integrable (resolvent (R := ℝ) z) ν :=
    (integrable_const |z.im|⁻¹).mono' (Complex.continuous_resolvent_real hz).aestronglyMeasurable
      (ae_of_all _ fun x ↦ Complex.norm_resolvent_real_le z x hz)
  have hproj (L : ℂ →L[ℝ] ℝ) (hL : ∀ w, |L w| ≤ ‖w‖) (ν : Measure ℝ) [IsFiniteMeasure ν] :
      L (resolventTransform ν z - resolventTransform μ z) =
        ∫ t, mk L hL t ∂ν - ∫ t, mk L hL t ∂μ := by
    rw [map_sub, resolventTransform_apply, resolventTransform_apply,
      ← L.integral_comp_comm (hint ν), ← L.integral_comp_comm (hint μ)]; rfl
  refine tendsto_mReal_of_subset (Eventually.of_forall fun n ω hω ↦ ?_)
    (tendsto_mReal_union (hlim (mk Complex.reCLM Complex.abs_re_le_norm) (half_pos hε))
      (hlim (mk Complex.imCLM Complex.abs_im_le_norm) (half_pos hε)))
  have hle := Complex.norm_le_abs_re_add_abs_im
    (resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z - resolventTransform μ z)
  rw [← Complex.reCLM_apply, hproj Complex.reCLM Complex.abs_re_le_norm,
    ← Complex.imCLM_apply, hproj Complex.imCLM Complex.abs_im_le_norm] at hle
  by_contra hno; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hno
  linarith [hω.trans hle]

/-- Equivalence between weak convergence and resolvent transform convergence in probability. -/
theorem tendstoSpectralDistributionInProb_iff_tendsto_resolventTransform_inProb :
    TendstoSpectralDistributionInProb P M hM μ ↔ ∀ z : ℂ, 0 < z.im → ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω : Ω n | ε ≤ ‖resolventTransform ((M n ω).spectralMeasure
        (hM n ω) : Measure ℝ) z - resolventTransform μ z‖}) atTop (𝓝 0) :=
  ⟨fun h _ hz _ hε ↦ tendsto_resolventTransform_inProb_of_esd h hz.ne' hε,
    tendstoSpectralDistributionInProb_of_tendsto_resolventTransform_inProb hM⟩

/-- Equivalence between weak convergence and Lévy–Prokhorov convergence in probability. -/
theorem tendstoSpectralDistributionInProb_iff_levyProkhorov :
    TendstoSpectralDistributionInProb P M hM μ ↔ ∀ {δ : ℝ}, 0 < δ → Tendsto (fun n ↦ (P n).real
      {ω : Ω n | δ ≤ levyProkhorovDist ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) μ})
      atTop (𝓝 0) := by
  refine ⟨fun hlim {δ} hδ ↦ ?_, tendstoSpectralDistributionInProb_of_levyProkhorov hM⟩
  let μP : ProbabilityMeasure ℝ := ⟨μ, inferInstance⟩
  simpa only [Set.mem_ofPred_eq, not_lt] using tendsto_mReal_notMem_of_resolvent hM (μ := μP)
    (D := {z : ℂ | 0 < z.im}) subset_closure
    (U := {ν : ProbabilityMeasure ℝ | levyProkhorovDist (ν : Measure ℝ) μ < δ})
    (((LevyProkhorov.continuous_ofMeasure_probabilityMeasure (Ω := ℝ)).tendsto μP).eventually
      (Metric.ball_mem_nhds _ hδ) |>.mono fun _ hν ↦ by
        simpa [LevyProkhorov.dist_probabilityMeasure_def, μP] using hν)
    fun _ hz _ hε ↦ tendsto_resolventTransform_inProb_of_esd hlim hz.ne' hε

/-- Affine spectral transfer with convergent coefficients `a n → a₀`, `b n → b₀`. -/
theorem tendstoSpectralDistributionInProb_of_affine_tendsto
    (hlim : TendstoSpectralDistributionInProb P M hM μ) {a b : ℕ → ℝ} {a₀ b₀ : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
    TendstoSpectralDistributionInProb P (fun n ω ↦ a n • M n ω + b n • (1 : Matrix (ι n) (ι n) 𝕜))
      (fun n ω ↦ (hM n ω).real_affine (a n) (b n)) (μ.map (fun x ↦ a₀ * x + b₀)) := by
  refine tendstoSpectralDistributionInProb_of_tendsto_resolventTransform_inProb _
    fun z hz {ε} hε ↦ ?_
  have hgim : Tendsto (fun y : ℝ ↦ y * (resolventTransform μ (y * Complex.I)).im) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      ((Complex.continuous_re.tendsto _).comp (tendsto_mul_I_mul_resolventTransform (μ := μ))).neg
  obtain ⟨y, hy_pos, _⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hgim).const_mul 2 :
      Tendsto (fun y : ℝ ↦ 2 * (1 - y * (resolventTransform μ (y * Complex.I)).im)) atTop (𝓝 0)
      ).eventually (gt_mem_nhds (by positivity : 0 < ε * z.im / 16)))).exists
  refine tendsto_mReal_of_subset ?_ (tendsto_mReal_union
    (tendsto_resolventTransform_inProb_of_esd hlim (z := y * Complex.I)
      (by simpa using hy_pos.ne') (ε := ε * z.im / (32 * y)) (by positivity))
    (tendsto_resolventTransform_inProb_of_esd
      (tendstoSpectralDistributionInProb_of_affine hM hlim a₀ b₀) hz.ne' (half_pos hε)))
  filter_upwards [(ha.eventually (Metric.ball_mem_nhds a₀
    (by positivity : 0 < ε * z.im ^ 2 / (8 * y)))).and (hb.eventually (Metric.ball_mem_nhds b₀
    (by positivity : 0 < ε * z.im ^ 2 / 8)))] with n ⟨han, hbn⟩ ω hω
  by_contra hno; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hno
  let ν : Measure ℝ := ((M n ω).spectralMeasure (hM n ω) : Measure ℝ)
  set T : Set ℝ := {t : ℝ | y ≤ |t|}; let g (c d x : ℝ) := resolvent (R := ℝ) z (c * x + d)
  have hν_tail : ν.real T < ε * z.im / 8 := by
    have h1 := measureReal_le_abs_le_two_mul_sub_mul_im_resolventTransform (ν := ν) hy_pos
    have him := (Complex.abs_im_le_norm _).trans_lt hno.1; rw [Complex.sub_im] at him
    have hmul : y * ((resolventTransform μ (y * Complex.I)).im -
        (resolventTransform ν (y * Complex.I)).im) < y * (ε * z.im / (32 * y)) :=
      mul_lt_mul_of_pos_left (by linarith [(abs_lt.mp him).1]) hy_pos
    rw [mul_sub, show y * (ε * z.im / (32 * y)) = ε * z.im / 32 by field_simp] at hmul
    rw [probReal_univ] at h1; linarith
  have hdiff_pt (x : ℝ) : ‖g (a n) (b n) x - g a₀ b₀ x‖ ≤
      ε / 4 + (2 / z.im) * T.indicator (fun _ ↦ 1) x := by
    by_cases hx : x ∈ T
    · simp only [Set.indicator_of_mem hx, mul_one, g]
      have h1 := Complex.norm_resolvent_real_le z (a n * x + b n) hz.ne'
      have h2 := Complex.norm_resolvent_real_le z (a₀ * x + b₀) hz.ne'
      rw [abs_of_pos hz] at h1 h2
      linarith [(norm_sub_le _ _).trans (add_le_add h1 h2), show z.im⁻¹ + z.im⁻¹ = 2 / z.im by ring]
    · simp only [Set.indicator_of_notMem hx, mul_zero, add_zero, g]
      have hx' : |x| < y := not_le.mp hx
      set u : ℂ := ((a n * x + b n : ℝ) : ℂ) - z; set v : ℂ := ((a₀ * x + b₀ : ℝ) : ℂ) - z
      have hu : z.im ≤ ‖u‖ := by simpa [u, abs_of_pos hz] using Complex.abs_im_le_norm u
      have hv : z.im ≤ ‖v‖ := by simpa [v, abs_of_pos hz] using Complex.abs_im_le_norm v
      rw [show resolvent (R := ℝ) z (a n * x + b n) - resolvent (R := ℝ) z (a₀ * x + b₀) =
          (((a₀ - a n) * x + (b₀ - b n) : ℝ) : ℂ) / (u * v) from by
        simp only [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap]
        rw [inv_sub_inv (norm_pos_iff.mp (hz.trans_le hu)) (norm_pos_iff.mp (hz.trans_le hv))]
        congr 1; simp only [u, v]; push_cast; ring,
        norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hnum : |(a₀ - a n) * x + (b₀ - b n)| ≤ |a n - a₀| * y + |b n - b₀| :=
        ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_sub_comm a₀, abs_sub_comm b₀])).trans
          (by gcongr)
      have ha' : |a n - a₀| * y < ε * z.im ^ 2 / 8 :=
        (mul_lt_mul_of_pos_right (by simpa [Real.dist_eq] using han) hy_pos).trans_eq
          (by field_simp [hy_pos.ne'])
      have hb' : |b n - b₀| < ε * z.im ^ 2 / 8 := by simpa [Real.dist_eq] using hbn
      have hd : |(a₀ - a n) * x + (b₀ - b n)| / (‖u‖ * ‖v‖) ≤ (ε * z.im ^ 2 / 4) / (z.im * z.im) :=
        div_le_div₀ (by positivity) (by linarith) (mul_pos hz hz)
          (mul_le_mul hu hv hz.le (by positivity))
      exact hd.trans_eq (by field_simp [hz.ne'])
  have hint_fn (c d : ℝ) : Integrable (g c d) ν := (integrable_const |z.im|⁻¹).mono'
    ((Complex.continuous_resolvent_real hz.ne').comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ Complex.norm_resolvent_real_le z _ hz.ne')
  have hT : MeasurableSet T := measurableSet_le measurable_const continuous_abs.measurable
  let rM (c d : ℝ) :=
    resolventTransform ((c • M n ω + d • (1 : Matrix (ι n) (ι n) 𝕜)).spectralMeasure
      ((hM n ω).real_affine c d) : Measure ℝ) z
  have hres_eq (c d : ℝ) : rM c d = ∫ x, g c d x ∂ν := by
    dsimp only [rM, g]; rw [resolventTransform_apply, spectralMeasure_affine (hM n ω) c d,
      integral_map (by fun_prop : Measurable (fun x : ℝ ↦ c * x + d)).aemeasurable
        (Complex.continuous_resolvent_real hz.ne').aestronglyMeasurable]
  have hdiff_int : ‖rM (a n) (b n) - rM a₀ b₀‖ < ε / 2 := by
    rw [hres_eq (a n) (b n), hres_eq a₀ b₀, ← integral_sub (hint_fn _ _) (hint_fn _ _)]
    have h2 := integral_mono ((hint_fn _ _).sub (hint_fn _ _)).norm
      ((integrable_const (ε / 4)).add (((integrable_const (1 : ℝ)).indicator hT).const_mul _))
      hdiff_pt
    dsimp only [Pi.sub_apply, Pi.add_apply] at h2
    rw [integral_add (integrable_const _) (((integrable_const (1 : ℝ)).indicator hT).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_indicator_const _ hT,
      smul_eq_mul, mul_one] at h2
    have h3 : (2 / z.im) * ν.real T < ε / 4 :=
      (mul_lt_mul_of_pos_left hν_tail (by positivity)).trans_eq (by field_simp [hz.ne']; ring)
    linarith [(norm_integral_le_integral_norm (μ := ν) _).trans h2]
  have htri := norm_sub_le_norm_sub_add_norm_sub (rM (a n) (b n)) (rM a₀ b₀)
    (resolventTransform (μ.map (fun x ↦ a₀ * x + b₀)) z)
  have hω' : ε ≤ ‖rM (a n) (b n) - resolventTransform (μ.map (fun x ↦ a₀ * x + b₀)) z‖ := hω
  linarith [hω', htri, hdiff_int, hno.2]

end FiniteMeasureTransfers
end WeakConvergenceInProb

/-! ### Hoffman–Wielandt Frobenius perturbation -/

section FrobeniusPerturbation
open scoped Matrix.Norms.Frobenius

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
variable {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {𝕜 : Type*} [RCLike 𝕜]
variable {p : ℕ → ℕ} [∀ n, Nonempty (Fin (p n))]
variable {M M' : ∀ n, Ω n → Matrix (Fin (p n)) (Fin (p n)) 𝕜}
variable (hM : ∀ n ω, (M n ω).IsHermitian) (hM' : ∀ n ω, (M' n ω).IsHermitian)
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- **Hoffman–Wielandt Frobenius perturbation.** If `M` converges weakly in probability to `μ`
and `‖M' n ω - M n ω‖_F ^ 2 / p n → 0` in probability, then `M'` converges to `μ`. -/
theorem tendstoSpectralDistributionInProb_of_frobenius
    (hlim : TendstoSpectralDistributionInProb P M hM μ)
    (hfrob : ∀ {ε : ℝ}, 0 < ε → Tendsto (fun n ↦ (P n).real {ω : Ω n |
      ε ≤ ‖M' n ω - M n ω‖ ^ 2 / (p n : ℝ)}) atTop (𝓝 0)) :
    TendstoSpectralDistributionInProb P M' hM' μ := by
  rw [tendstoSpectralDistributionInProb_iff_levyProkhorov] at hlim ⊢
  intro δ hδ; let η : ℝ := δ / 4; have hη : 0 < η := by positivity
  refine tendsto_mReal_of_subset (Eventually.of_forall fun n ω hω ↦ ?_)
    (tendsto_mReal_union (hfrob (by positivity : 0 < η ^ 4)) (hlim (half_pos hδ)))
  by_contra hno; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hno
  have hp : (0 : ℝ) < (p n : ℝ) := by
    exact_mod_cast (by simpa using Fintype.card_pos (α := Fin (p n)) : 0 < p n)
  have hdiv_lt : ‖M' n ω - M n ω‖ / Real.sqrt (p n : ℝ) < η * η := by
    have hsq : (‖M' n ω - M n ω‖ / Real.sqrt (p n : ℝ)) ^ 2 < (η * η) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hp.le]; convert hno.1 using 1; ring
    nlinarith [show 0 ≤ ‖M' n ω - M n ω‖ / Real.sqrt (p n : ℝ) by positivity, mul_pos hη hη]
  have hLP_d : levyProkhorovDist ((M' n ω).spectralMeasure (hM' n ω) : Measure ℝ)
      ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) ≤ η :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (TauCeti.levyProkhorovEDist_le_of_wassersteinEDist_lt_mul_self measurable_edist le_rfl
        ((Matrix.wassersteinEDist_one_spectralMeasure_le _ _ _ _).trans_lt (by
          rw [Fintype.card_fin, ← ENNReal.ofReal_mul hη.le]
          exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hη hη)).2 hdiv_lt)))).trans_eq
      (ENNReal.toReal_ofReal hη.le)
  have htri := levyProkhorovDist_triangle ((M' n ω).spectralMeasure (hM' n ω) : Measure ℝ)
    ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) μ
  have hω' : δ ≤ levyProkhorovDist ((M' n ω).spectralMeasure (hM' n ω) : Measure ℝ) μ := hω
  dsimp [η] at hLP_d; linarith [hω', htri, hLP_d, hno.2]

/-- Markov `L¹` Frobenius perturbation: if `‖M' n ω - M n ω‖_F ^ 2` is integrable and
`𝔼[‖M' n ω - M n ω‖_F ^ 2] / p n → 0`, then `M` and `M'` share the same limiting spectral law. -/
theorem tendstoSpectralDistributionInProb_of_integral_frobenius_div
    (hlim : TendstoSpectralDistributionInProb P M hM μ)
    (hint : ∀ n, Integrable (fun ω ↦ ‖M' n ω - M n ω‖ ^ 2) (P n))
    (hdiv : Tendsto (fun n ↦ (∫ ω, ‖M' n ω - M n ω‖ ^ 2 ∂(P n)) / (p n : ℝ)) atTop (𝓝 0)) :
    TendstoSpectralDistributionInProb P M' hM' μ := by
  refine tendstoSpectralDistributionInProb_of_frobenius hM hM' hlim fun {ε} hε ↦ ?_
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (by simpa using hdiv.const_mul ε⁻¹)
  have hp : (0 : ℝ) < (p n : ℝ) := by
    exact_mod_cast (by simpa using Fintype.card_pos (α := Fin (p n)) : 0 < p n)
  rw [show {ω : Ω n | ε ≤ ‖M' n ω - M n ω‖ ^ 2 / (p n : ℝ)} =
      {ω : Ω n | ε * (p n : ℝ) ≤ ‖M' n ω - M n ω‖ ^ 2} by ext ω; simp [le_div_iff₀ hp],
    show ε⁻¹ * ((∫ ω, ‖M' n ω - M n ω‖ ^ 2 ∂(P n)) / (p n : ℝ)) =
      (∫ ω, ‖M' n ω - M n ω‖ ^ 2 ∂(P n)) / (ε * (p n : ℝ)) by field_simp,
    le_div_iff₀' (mul_pos hε hp)]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (hint n) (ε * (p n : ℝ))

end FrobeniusPerturbation

/-! ### Continuous functional calculus congruence perturbation -/

section CFCCongruencePerturbation

private lemma frobenius_norm_sq_eq_sum_norm_sq {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]
    (A : Matrix m n 𝕜) :
    (open scoped Matrix.Norms.Frobenius in ‖A‖ ^ 2) = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two]

private lemma frob_mul_le_op_frob {l m n 𝕜 : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq m] [RCLike 𝕜] (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    (open scoped Matrix.Norms.Frobenius in ‖A * B‖) ≤ (open scoped Matrix.Norms.L2Operator in ‖A‖) *
      (open scoped Matrix.Norms.Frobenius in ‖B‖) := by
  refine (sq_le_sq₀ (open scoped Matrix.Norms.Frobenius in norm_nonneg (A * B))
    (mul_nonneg (open scoped Matrix.Norms.L2Operator in norm_nonneg A)
      (open scoped Matrix.Norms.Frobenius in norm_nonneg B))).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_sum_norm_sq, frobenius_norm_sq_eq_sum_norm_sq]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let v : EuclideanSpace 𝕜 m := WithLp.toLp 2 (fun r ↦ B r j)
  rw [show ∑ i : l, ‖(A * B) i j‖ ^ 2 = ‖(EuclideanSpace.equiv l 𝕜).symm (A *ᵥ v)‖ ^ 2 from by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [v, Matrix.mul_apply, Matrix.mulVec, dotProduct],
    show ∑ r : m, ‖B r j‖ ^ 2 = ‖v‖ ^ 2 by simp [v, EuclideanSpace.norm_sq_eq], ← mul_pow]
  open scoped Matrix.Norms.L2Operator in
  exact pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec v) 2

private lemma frob_mul_le_frob_op {l m n 𝕜 : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq n] [RCLike 𝕜] (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    (open scoped Matrix.Norms.Frobenius in ‖A * B‖) ≤ (open scoped Matrix.Norms.Frobenius in ‖A‖) *
      (open scoped Matrix.Norms.L2Operator in ‖B‖) := by
  classical
  simpa only [← Matrix.conjTranspose_mul, Matrix.frobenius_norm_conjTranspose,
    Matrix.l2_opNorm_conjTranspose, mul_comm] using frob_mul_le_op_frob Bᴴ Aᴴ

private lemma frob_conj_sub_sq_smul_le {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (C M : Matrix ι ι 𝕜) (c : ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖C * M * C - (c ^ 2) • M‖) ≤
      (2 * |c| + (open scoped Matrix.Norms.L2Operator in ‖C - c • (1 : Matrix ι ι 𝕜)‖)) *
        (open scoped Matrix.Norms.L2Operator in ‖C - c • (1 : Matrix ι ι 𝕜)‖) *
        (open scoped Matrix.Norms.Frobenius in ‖M‖) := by
  let E : Matrix ι ι 𝕜 := C - c • (1 : Matrix ι ι 𝕜)
  have hexp : C * M * C - (c ^ 2) • M = c • (E * M) + c • (M * E) + E * M * E := by
    conv_lhs => rw [show C = c • (1 : Matrix ι ι 𝕜) + E by simp [E]]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_add, smul_smul, ← sq]; abel
  have hsm (X : Matrix ι ι 𝕜) : (open scoped Matrix.Norms.Frobenius in ‖c • X‖) =
      |c| * (open scoped Matrix.Norms.Frobenius in ‖X‖) := by
    open scoped Matrix.Norms.Frobenius in
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), norm_smul, RCLike.norm_ofReal]
  have htri : (open scoped Matrix.Norms.Frobenius in ‖C * M * C - (c ^ 2) • M‖) ≤
      |c| * (open scoped Matrix.Norms.Frobenius in ‖E * M‖) + |c| *
        (open scoped Matrix.Norms.Frobenius in ‖M * E‖) +
      (open scoped Matrix.Norms.Frobenius in ‖E * M * E‖) := by
    rw [hexp, ← hsm (E * M), ← hsm (M * E)]
    open scoped Matrix.Norms.Frobenius in
    linarith [norm_add_le (c • (E * M) + c • (M * E)) (E * M * E),
      norm_add_le (c • (E * M)) (c • (M * E))]
  linarith [htri, mul_le_mul_of_nonneg_left (frob_mul_le_op_frob E M) (abs_nonneg c),
    mul_le_mul_of_nonneg_left (frob_mul_le_frob_op M E) (abs_nonneg c),
    (frob_mul_le_frob_op (E * M) E).trans (mul_le_mul_of_nonneg_right
      (frob_mul_le_op_frob E M) (open scoped Matrix.Norms.L2Operator in norm_nonneg E))]

private lemma l2_opNorm_cfc_sub_const_le {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {D : Matrix ι ι 𝕜} (hD : D.IsHermitian) {lam : ℝ} {f : ℝ → ℝ} {δ η : ℝ} (hη : 0 ≤ η)
    (hcont : ∀ x : ℝ, |x - lam| < δ → |f x - f lam| < η)
    (hDop : (open scoped Matrix.Norms.L2Operator in ‖D - lam • (1 : Matrix ι ι 𝕜)‖) < δ) :
    (open scoped Matrix.Norms.L2Operator in ‖cfc f D - (f lam) • (1 : Matrix ι ι 𝕜)‖) ≤ η := by
  open scoped Matrix.Norms.L2Operator in
  let U := hD.eigenvectorUnitary
  have hdn (g : ι → ℝ) (c : ℝ) : ‖(U : Matrix ι ι 𝕜) * Matrix.diagonal (fun i ↦ (g i : 𝕜)) *
      star (U : Matrix ι ι 𝕜) - c • (1 : Matrix ι ι 𝕜)‖ = ‖fun i ↦ ((g i - c : ℝ) : 𝕜)‖ := by
    have hc : c • (1 : Matrix ι ι 𝕜) = (U : Matrix ι ι 𝕜) *
        Matrix.diagonal (fun _ : ι ↦ (c : 𝕜)) * star (U : Matrix ι ι 𝕜) := by
      rw [show Matrix.diagonal (fun _ : ι ↦ (c : 𝕜)) = (c : 𝕜) • (1 : Matrix ι ι 𝕜) from by
        ext i j; by_cases h : i = j <;> simp [h], mul_smul_comm, smul_mul_assoc, mul_one,
        ← Unitary.coe_star, Unitary.coe_mul_star_self, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    rw [hc, ← sub_mul, ← mul_sub, show Matrix.diagonal (fun i ↦ (g i : 𝕜)) -
        Matrix.diagonal (fun _ : ι ↦ (c : 𝕜)) = Matrix.diagonal (fun i ↦ ((g i - c : ℝ) : 𝕜)) from
      by ext i j; by_cases h : i = j <;> simp [h, map_sub], ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  have hnorm_D : ‖D - lam • (1 : Matrix ι ι 𝕜)‖ = ‖fun i ↦ ((hD.eigenvalues i - lam : ℝ) : 𝕜)‖ := by
    conv_lhs => rw [hD.spectral_theorem, Unitary.conjStarAlgAut_apply]
    exact hdn hD.eigenvalues lam
  conv_lhs => rw [hD.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  change ‖(U : Matrix ι ι 𝕜) * Matrix.diagonal (fun i ↦ (f (hD.eigenvalues i) : 𝕜)) *
      star (U : Matrix ι ι 𝕜) - (f lam) • (1 : Matrix ι ι 𝕜)‖ ≤ η
  rw [hdn]; refine (pi_norm_le_iff_of_nonneg hη).mpr fun i ↦ ?_
  have heig : |hD.eigenvalues i - lam| < δ := by
    have hle := norm_le_pi_norm (fun j ↦ ((hD.eigenvalues j - lam : ℝ) : 𝕜)) i
    rw [← hnorm_D] at hle; simpa only [RCLike.norm_ofReal] using hle.trans_lt hDop
  simpa only [RCLike.norm_ofReal] using (hcont _ heig).le

private lemma cfc_diagonal_real_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ) (v : ι → ℝ) :
    cfc f (Matrix.diagonal v) = Matrix.diagonal (fun i ↦ f (v i)) := by
  have hD : (Matrix.diagonal v).IsHermitian := by ext i j; by_cases h : i = j <;> simp [h, Ne.symm]
  refine Matrix.toEuclideanLin.injective ((EuclideanSpace.basisFun ι ℝ).toBasis.ext fun j ↦ ?_)
  rw [OrthonormalBasis.coe_toBasis]
  have hact (w : ι → ℝ) : (Matrix.diagonal w).toEuclideanLin (EuclideanSpace.basisFun ι ℝ j) =
      (w j) • (EuclideanSpace.basisFun ι ℝ j) := by
    ext i; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply]
    by_cases h : i = j <;> simp [h]
  simpa using (hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f (hact v)).trans
    (hact (fun i ↦ f (v i))).symm

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
variable {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
variable {p : ℕ → ℕ} [∀ n, Nonempty (Fin (p n))] {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- **Continuous functional calculus congruence perturbation.** If `M` converges weakly in
probability to `μ`, `‖M n ω‖_F ^ 2` is integrable with `𝔼[‖M n ω‖_F ^ 2] = O(p n)`, `D` is
Hermitian with `‖D n ω - lam • 1‖_op → 0` in probability, and `f : ℝ → ℝ` is continuous at `lam`,
then `cfc f (D n ω) * M n ω * cfc f (D n ω)` converges weakly in probability to
`μ.map (fun x ↦ f lam ^ 2 * x)`. -/
theorem tendstoSpectralDistributionInProb_conj_cfc {𝕜 : Type*} [RCLike 𝕜]
    {M D : ∀ n, Ω n → Matrix (Fin (p n)) (Fin (p n)) 𝕜}
    (hM : ∀ n ω, (M n ω).IsHermitian) (hD : ∀ n ω, (D n ω).IsHermitian)
    (hlim : TendstoSpectralDistributionInProb P M hM μ)
    (hint : ∀ n, Integrable (fun ω ↦ (open scoped Matrix.Norms.Frobenius in ‖M n ω‖ ^ 2)) (P n))
    (hbdd : ∃ C : ℝ, ∀ᶠ n in atTop,
      ∫ ω, (open scoped Matrix.Norms.Frobenius in ‖M n ω‖ ^ 2) ∂(P n) ≤ C * (p n : ℝ))
    {lam : ℝ} (hD_op : ∀ {ε : ℝ}, 0 < ε → Tendsto (fun n ↦ (P n).real {ω : Ω n | ε ≤
      (open scoped Matrix.Norms.L2Operator in
        ‖D n ω - lam • (1 : Matrix (Fin (p n)) (Fin (p n)) 𝕜)‖)}) atTop (𝓝 0))
    {f : ℝ → ℝ} (hf : ContinuousAt f lam) :
    TendstoSpectralDistributionInProb P (fun n ω ↦ cfc f (D n ω) * M n ω * cfc f (D n ω))
      (fun n ω ↦ (hM n ω).conj_cfc (D n ω) f) (μ.map (fun x ↦ f lam ^ 2 * x)) := by
  have hsc : TendstoSpectralDistributionInProb P (fun n ω ↦ (f lam ^ 2) • M n ω)
      (fun n ω ↦ (hM n ω).smul_real (f lam ^ 2)) (μ.map (fun x ↦ f lam ^ 2 * x)) := by
    simpa only [zero_smul, add_zero] using
      tendstoSpectralDistributionInProb_of_affine hM hlim (f lam ^ 2) 0
  refine tendstoSpectralDistributionInProb_of_frobenius _ _ hsc fun {ε} hε ↦ ?_
  rw [Metric.tendsto_atTop]; intro γ hγ; obtain ⟨C, hC⟩ := hbdd
  let C₀ : ℝ := max C 1; have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le (le_max_right C 1)
  have hK_tend : Tendsto (fun t : ℝ ↦ ((2 * |f lam| + t) * t) ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ ↦ ((2 * |f lam| + t) * t) ^ 2) by fun_prop).tendsto 0
  obtain ⟨r, hr, hr_lt⟩ := Metric.tendsto_nhds_nhds.mp hK_tend (ε * γ / (4 * C₀)) (by positivity)
  let η : ℝ := r / 2; have hη : 0 < η := half_pos hr; let K : ℝ := ((2 * |f lam| + η) * η) ^ 2
  have hK_le : K < ε * γ / (4 * C₀) := by
    have h := hr_lt (show dist η 0 < r by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη]; exact half_lt_self hr)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ((2 * |f lam| + η) * η))] at h
  have hK_pos : 0 < K := sq_pos_of_pos (mul_pos (by linarith [abs_nonneg (f lam)]) hη)
  obtain ⟨δ, hδ, hcont_δ⟩ := Metric.continuousAt_iff.mp hf η hη
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hC.mono fun _ hn ↦ hn.trans (mul_le_mul_of_nonneg_right
    (le_max_left C 1) (Nat.cast_nonneg _))).and ((hD_op hδ).eventually (gt_mem_nhds (half_pos hγ))))
  refine ⟨N, fun n hn ↦ ?_⟩; obtain ⟨hCn, hDn⟩ := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hp : (0 : ℝ) < (p n : ℝ) := by
    exact_mod_cast (by simpa using Fintype.card_pos (α := Fin (p n)) : 0 < p n)
  let A : Set (Ω n) := {ω | δ ≤ (open scoped Matrix.Norms.L2Operator in
    ‖D n ω - lam • (1 : Matrix (Fin (p n)) (Fin (p n)) 𝕜)‖)}
  let B : Set (Ω n) := {ω | ε * (p n : ℝ) / K ≤ (open scoped Matrix.Norms.Frobenius in ‖M n ω‖ ^ 2)}
  have hsub : {ω : Ω n | ε ≤ (open scoped Matrix.Norms.Frobenius in
        ‖cfc f (D n ω) * M n ω * cfc f (D n ω) - (f lam ^ 2) • M n ω‖ ^ 2) / (p n : ℝ)} ⊆
      A ∪ B := fun ω hω ↦ by
    by_cases hbad : ω ∈ A
    · exact Or.inl hbad
    · right
      have hcfc_le := l2_opNorm_cfc_sub_const_le (f := f) (hD n ω) hη.le (fun x hx ↦ by
        simpa [Real.dist_eq] using hcont_δ (show dist x lam < δ by simpa [Real.dist_eq] using hx))
        (not_le.mp hbad)
      have hbd1 := (frob_conj_sub_sq_smul_le (cfc f (D n ω)) (M n ω) (f lam)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul (add_le_add le_rfl hcfc_le) hcfc_le
          (open scoped Matrix.Norms.L2Operator in norm_nonneg _) (by linarith [abs_nonneg (f lam)]))
          (open scoped Matrix.Norms.Frobenius in norm_nonneg _))
      have hbd_sq : (open scoped Matrix.Norms.Frobenius in
          ‖cfc f (D n ω) * M n ω * cfc f (D n ω) - (f lam ^ 2) • M n ω‖ ^ 2) ≤
          K * (open scoped Matrix.Norms.Frobenius in ‖M n ω‖ ^ 2) := by
        open scoped Matrix.Norms.Frobenius in
        simpa [K, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hbd1 2
      simp only [Set.mem_ofPred_eq, B] at hω ⊢
      rw [le_div_iff₀ hp] at hω; rw [div_le_iff₀ hK_pos]; linarith
  have hmk : (P n).real B ≤ γ / 4 := by
    have hpos : 0 < ε * (p n : ℝ) / K := by positivity
    exact (((le_div_iff₀' hpos).mpr (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun _ ↦ sq_nonneg _) (hint n) _)).trans
      ((div_le_div_of_nonneg_right hCn hpos.le).trans_eq (by field_simp :
        (C₀ * (p n : ℝ)) / (ε * (p n : ℝ) / K) = C₀ * K / ε))).trans
      (by have : C₀ * K / ε ≤ C₀ * (ε * γ / (4 * C₀)) / ε := by gcongr
          exact this.trans_eq (by field_simp))
  have hDn' : (P n).real A < γ / 2 := hDn
  linarith [(measureReal_mono hsub (measure_ne_top (P n) _)).trans (measureReal_union_le A B)]

/-- **Diagonal congruence perturbation.** Specialization of
`tendstoSpectralDistributionInProb_conj_cfc` to `D n ω = Matrix.diagonal (d n ω)`. -/
theorem tendstoSpectralDistributionInProb_conj_diagonal
    {M : ∀ n, Ω n → Matrix (Fin (p n)) (Fin (p n)) ℝ} (hM : ∀ n ω, (M n ω).IsHermitian)
    {d : ∀ n, Ω n → Fin (p n) → ℝ} (hlim : TendstoSpectralDistributionInProb P M hM μ)
    (hint : ∀ n, Integrable (fun ω ↦ (open scoped Matrix.Norms.Frobenius in ‖M n ω‖ ^ 2)) (P n))
    (hbdd : ∃ C : ℝ, ∀ᶠ n in atTop,
      ∫ ω, (open scoped Matrix.Norms.Frobenius in ‖M n ω‖ ^ 2) ∂(P n) ≤ C * (p n : ℝ))
    {lam : ℝ} (hD_op : ∀ {ε : ℝ}, 0 < ε → Tendsto (fun n ↦ (P n).real {ω : Ω n | ε ≤
      (open scoped Matrix.Norms.L2Operator in
        ‖Matrix.diagonal (d n ω) - lam • (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ)‖)}) atTop (𝓝 0))
    {f : ℝ → ℝ} (hf : ContinuousAt f lam) :
    TendstoSpectralDistributionInProb P (fun n ω ↦ Matrix.diagonal (fun k ↦ f (d n ω k)) * M n ω *
        Matrix.diagonal (fun k ↦ f (d n ω k)))
      (fun n ω ↦ (hM n ω).conj_diagonal (fun k ↦ f (d n ω k))) (μ.map (fun x ↦ f lam ^ 2 * x)) := by
  have hdiag : ∀ n ω, (Matrix.diagonal (d n ω)).IsHermitian := fun _ _ ↦ by
    ext i j; by_cases h : i = j <;> simp [h, Ne.symm]
  refine tendstoSpectralDistributionInProb_of_congr_inProb _ _
    (tendstoSpectralDistributionInProb_conj_cfc hM hdiag hlim hint hbdd hD_op hf) ?_
  have h (n : ℕ) : {ω : Ω n | cfc f (Matrix.diagonal (d n ω)) * M n ω *
      cfc f (Matrix.diagonal (d n ω)) ≠ Matrix.diagonal (fun k ↦ f (d n ω k)) * M n ω *
        Matrix.diagonal (fun k ↦ f (d n ω k))} = ∅ := by ext; simp [cfc_diagonal_real_eq]
  simp_rw [h, measureReal_empty]; exact tendsto_const_nhds

end CFCCongruencePerturbation

/-! ### Flat-regime sample covariance fourth-moment Frobenius bounds -/

section FlatSampleCovariance
open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sampleCov_sub_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (X : Matrix α β ℝ) (σSq : ℝ) :
    ‖Matrix.sampleCovariance X - σSq • (1 : Matrix α α ℝ)‖ ^ 2 =
      (((Fintype.card β : ℝ) ^ 2)⁻¹ * ∑ k : α, ∑ l : α, ∑ t : β, ∑ s : β,
        X k t * X l t * X k s * X l s) -
      (2 * σSq * (Fintype.card β : ℝ)⁻¹ * ∑ k : α, ∑ t : β, (X k t) ^ 2) +
      (Fintype.card α : ℝ) * σSq ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_norm_sq]
  have hsplit (k : α) : ∑ l : α, ‖(Matrix.sampleCovariance X - σSq • (1 : Matrix α α ℝ)) k l‖ ^ 2 =
      (∑ l : α, (Matrix.sampleCovariance X k l) ^ 2) - 2 * σSq * Matrix.sampleCovariance X k k +
        σSq ^ 2 := by
    have hoff : ∑ l ∈ Finset.univ.erase k,
        ‖(Matrix.sampleCovariance X - σSq • (1 : Matrix α α ℝ)) k l‖ ^ 2 =
        ∑ l ∈ Finset.univ.erase k, (Matrix.sampleCovariance X k l) ^ 2 :=
      Finset.sum_congr rfl fun l hl ↦ by
        simp only [Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply_ne (Finset.ne_of_mem_erase hl).symm, smul_zero, sub_zero,
          Real.norm_eq_abs, sq_abs]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hoff, ← Finset.add_sum_erase _
      (fun l ↦ (Matrix.sampleCovariance X k l) ^ 2) (Finset.mem_univ k)]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Real.norm_eq_abs, sq_abs]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hS2 : ∑ k : α, ∑ l : α, (Matrix.sampleCovariance X k l) ^ 2 = ((Fintype.card β : ℝ) ^ 2)⁻¹ *
      ∑ k : α, ∑ l : α, ∑ t : β, ∑ s : β, X k t * X l t * X k s * X l s := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.sampleCovariance_apply, smul_eq_mul, one_div, mul_pow, inv_pow, sq (∑ t : β, _),
      Finset.sum_mul]; simp_rw [Finset.mul_sum, star_trivial]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  have htr : ∑ k : α, Matrix.sampleCovariance X k k =
      (Fintype.card β : ℝ)⁻¹ * ∑ k : α, ∑ t : β, (X k t) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.sampleCovariance_apply, sq]
  rw [hS2, htr]; ring

private lemma card_erase_real {γ : Type*} [Fintype γ] [DecidableEq γ] (x : γ) :
    ((Finset.univ.erase x).card : ℝ) = (Fintype.card γ : ℝ) - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
    Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨x⟩), Nat.cast_one]

section FixedSpace
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma integrable_mul_four_of_memLp {f₁ f₂ f₃ f₄ : Ω → ℝ}
    (h₁ : MemLp f₁ 4 P) (h₂ : MemLp f₂ 4 P) (h₃ : MemLp f₃ 4 P) (h₄ : MemLp f₄ 4 P) :
    Integrable (fun ω ↦ f₁ ω * f₂ ω * f₃ ω * f₄ ω) P := by
  have hp4 {f : Ω → ℝ} (hf : MemLp f 4 P) : Integrable (fun ω ↦ f ω ^ 4) P :=
    (hf.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)])
  refine ((((hp4 h₁).add (hp4 h₂)).add (hp4 h₃)).add (hp4 h₄)).mono'
    (((h₁.aestronglyMeasurable.mul h₂.aestronglyMeasurable).mul
      h₃.aestronglyMeasurable).mul h₄.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
  have am (x y : ℝ) : |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  have hp : |f₁ ω * f₂ ω * f₃ ω * f₄ ω| ≤
      ((f₁ ω ^ 2 + f₂ ω ^ 2) / 2) * ((f₃ ω ^ 2 + f₄ ω ^ 2) / 2) := by
    rw [mul_assoc (f₁ ω * f₂ ω), abs_mul]
    exact mul_le_mul (am _ _) (am _ _) (abs_nonneg _) (by positivity)
  nlinarith [sq_nonneg (f₁ ω ^ 2 - f₂ ω ^ 2), sq_nonneg (f₃ ω ^ 2 - f₄ ω ^ 2),
    sq_nonneg (f₁ ω ^ 2 + f₂ ω ^ 2 - (f₃ ω ^ 2 + f₄ ω ^ 2))]

private lemma integrable_sq_of_memLp_four [IsFiniteMeasure P] {f : Ω → ℝ} (hf : MemLp f 4 P) :
    Integrable (fun ω ↦ f ω ^ 2) P :=
  (hf.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq

private lemma integral_quad_sampleCov_eq_zero_of_ne {α β : Type*}
    {X : Ω → Matrix α β ℝ} (hindep : iIndepFun (fun q : α × β ↦ fun ω ↦ X ω q.1 q.2) P)
    (hmem : ∀ k t, MemLp (fun ω ↦ X ω k t) 4 P) (hmean : ∀ k t, ∫ ω, X ω k t ∂P = 0)
    {k l : α} {t s : β} (hkl : k ≠ l) (hts : t ≠ s) :
    ∫ ω, X ω k t * X ω l t * X ω k s * X ω l s ∂P = 0 := by
  classical
  let S : Finset (α × β) := {(l, t), (k, s), (l, s)}
  have hind0 := hindep.indepFun_finsetProd_of_notMem₀
    (fun q ↦ (hmem q.1 q.2).aestronglyMeasurable.aemeasurable) (by simp [S, hkl, hts] : (k, t) ∉ S)
  rw [show (∏ q ∈ S, fun ω ↦ X ω q.1 q.2) = fun ω ↦ X ω l t * X ω k s * X ω l s by
    ext ω; simp [S, hkl, hkl.symm, hts]; ring] at hind0
  rw [show (fun ω ↦ X ω k t * X ω l t * X ω k s * X ω l s) =
      fun ω ↦ (X ω l t * X ω k s * X ω l s) * X ω k t by ext ω; ring,
    hind0.integral_fun_mul_eq_mul_integral (((hmem l t).aestronglyMeasurable.mul
      (hmem k s).aestronglyMeasurable).mul (hmem l s).aestronglyMeasurable)
      (hmem k t).aestronglyMeasurable, hmean k t, mul_zero]

/-- Integrability of `‖Matrix.sampleCovariance (X ω) - σSq • 1‖_F ^ 2` for entrywise `L⁴` data. -/
theorem integrable_frobenius_norm_sampleCovariance_sub_smul_one_sq [IsFiniteMeasure P]
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {X : Ω → Matrix α β ℝ}
    (hmem : ∀ k t, MemLp (fun ω ↦ X ω k t) 4 P) (σSq : ℝ) :
    Integrable (fun ω ↦ ‖Matrix.sampleCovariance (X ω) - σSq • (1 : Matrix α α ℝ)‖ ^ 2) P := by
  simp_rw [frobenius_norm_sampleCov_sub_eq]
  refine (((integrable_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
    integrable_finsetSum Finset.univ fun t _ ↦ integrable_finsetSum Finset.univ fun s _ ↦
      integrable_mul_four_of_memLp (hmem k t) (hmem l t) (hmem k s) (hmem l s)).const_mul _).sub
    ((integrable_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun t _ ↦
      integrable_sq_of_memLp_four (hmem k t)).const_mul _)).add (integrable_const _)

variable [IsProbabilityMeasure P]

section GeneralIndex
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [Nonempty β]
variable {X : Ω → Matrix α β ℝ} (hindep : iIndepFun (fun q : α × β ↦ fun ω ↦ X ω q.1 q.2) P)
variable (hmem : ∀ k t, MemLp (fun ω ↦ X ω k t) 4 P) (hmean : ∀ k t, ∫ ω, X ω k t ∂P = 0)
include hindep hmem hmean

/-- **Exact fourth-moment Frobenius identity for flat sample covariance matrices.** For a
`card α × card β` (`Nonempty β`) matrix `X` of mutually independent, centered, `L⁴` real random
variables with common variance `σSq`, `𝔼[‖Matrix.sampleCovariance X - σSq • 1‖_F ^ 2] =
(card β)⁻² ∑_{k, t} 𝔼[X_{k, t}⁴] + (card α / card β) * ((card α - 2) * σSq²)`. -/
theorem integral_frobenius_norm_sampleCovariance_sub_smul_one_sq_eq {σSq : ℝ}
    (hvar : ∀ k t, ∫ ω, (X ω k t) ^ 2 ∂P = σSq) :
    ∫ ω, ‖Matrix.sampleCovariance (X ω) - σSq • (1 : Matrix α α ℝ)‖ ^ 2 ∂P =
      ((Fintype.card β : ℝ) ^ 2)⁻¹ * (∑ k : α, ∑ t : β, ∫ ω, (X ω k t) ^ 4 ∂P) +
        ((Fintype.card α : ℝ) / (Fintype.card β : ℝ)) * (((Fintype.card α : ℝ) - 2) * σSq ^ 2) := by
  classical
  set N : ℝ := (Fintype.card β : ℝ)
  have hN_ne : N ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hint_s (k l : α) (t : β) := integrable_finsetSum Finset.univ fun s _ ↦
    integrable_mul_four_of_memLp (hmem k t) (hmem l t) (hmem k s) (hmem l s)
  have hint_ts (k l : α) := integrable_finsetSum Finset.univ fun t _ ↦ hint_s k l t
  let f4 : Ω → ℝ := fun ω ↦ (N ^ 2)⁻¹ * ∑ k, ∑ l, ∑ t, ∑ s, X ω k t * X ω l t * X ω k s * X ω l s
  let f2 : Ω → ℝ := fun ω ↦ 2 * σSq * N⁻¹ * ∑ k, ∑ t, (X ω k t) ^ 2
  have hint4 : Integrable f4 P := (integrable_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ hint_ts k l).const_mul _
  have hint2 : Integrable f2 P := (integrable_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun t _ ↦ integrable_sq_of_memLp_four (hmem k t)).const_mul _
  rw [show (fun ω ↦ ‖Matrix.sampleCovariance (X ω) - σSq • (1 : Matrix α α ℝ)‖ ^ 2) =
      fun ω ↦ (f4 ω - f2 ω) + (Fintype.card α : ℝ) * σSq ^ 2 from
    funext fun ω ↦ frobenius_norm_sampleCov_sub_eq (X ω) σSq,
    integral_add (show Integrable (fun ω ↦ f4 ω - f2 ω) P from hint4.sub hint2)
    (integrable_const _), integral_sub hint4 hint2, integral_const, probReal_univ, one_smul]
  dsimp only [f4, f2]; rw [integral_const_mul, integral_const_mul]
  have htr_eq : ∫ ω, ∑ k : α, ∑ t : β, (X ω k t) ^ 2 ∂P = (Fintype.card α : ℝ) * N * σSq := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun t _ ↦
      integrable_sq_of_memLp_four (hmem k t)]
    simp_rw [integral_finsetSum Finset.univ fun _ _ ↦ integrable_sq_of_memLp_four (hmem _ _), hvar,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]; ring
  have hsq {k₁ k₂ : α} {t₁ t₂ : β} (hne : (k₁, t₁) ≠ (k₂, t₂)) :
      ∫ ω, (X ω k₁ t₁) ^ 2 * (X ω k₂ t₂) ^ 2 ∂P = σSq ^ 2 := by
    have hind : IndepFun (fun ω ↦ (X ω k₁ t₁) ^ 2) (fun ω ↦ (X ω k₂ t₂) ^ 2) P :=
      (hindep.indepFun hne).comp (show Measurable (fun x : ℝ ↦ x ^ 2) by fun_prop)
        (show Measurable (fun x : ℝ ↦ x ^ 2) by fun_prop)
    rw [hind.integral_fun_mul_eq_mul_integral ((hmem k₁ t₁).aestronglyMeasurable.pow 2)
      ((hmem k₂ t₂).aestronglyMeasurable.pow 2), hvar k₁ t₁, hvar k₂ t₂, sq]
  have h4_inner (k l : α) : ∫ ω, ∑ t : β, ∑ s : β, X ω k t * X ω l t * X ω k s * X ω l s ∂P =
      if k = l then (∑ t : β, ∫ ω, (X ω k t) ^ 4 ∂P) + N * (N - 1) * σSq ^ 2 else N * σSq ^ 2 := by
    rw [integral_finsetSum Finset.univ fun t _ ↦ hint_s k l t]
    simp_rw [integral_finsetSum Finset.univ fun _ _ ↦
      integrable_mul_four_of_memLp (hmem k _) (hmem l _) (hmem k _) (hmem l _)]
    split_ifs with hkl
    · subst hkl
      have ht (t : β) : ∑ s : β, ∫ ω, X ω k t * X ω k t * X ω k s * X ω k s ∂P =
          ∫ ω, (X ω k t) ^ 4 ∂P + (N - 1) * σSq ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]; congr 1
        · exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
        · exact (Finset.sum_congr rfl fun s hs ↦ by
            rw [show (fun ω ↦ X ω k t * X ω k t * X ω k s * X ω k s) =
                fun ω ↦ (X ω k t) ^ 2 * (X ω k s) ^ 2 by ext; ring,
              hsq (by simp [(Finset.ne_of_mem_erase hs).symm])]).trans
            (by rw [Finset.sum_const, nsmul_eq_mul, card_erase_real t])
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
      ring
    · have ht (t : β) : ∑ s : β, ∫ ω, X ω k t * X ω l t * X ω k s * X ω l s ∂P = σSq ^ 2 := by
        rw [Finset.sum_eq_single t
          (fun s _ hst ↦ integral_quad_sampleCov_eq_zero_of_ne hindep hmem hmean hkl hst.symm)
          (fun h ↦ absurd (Finset.mem_univ t) h),
          show (fun ω ↦ X ω k t * X ω l t * X ω k t * X ω l t) =
            fun ω ↦ (X ω k t) ^ 2 * (X ω l t) ^ 2 by ext; ring]
        exact hsq (by simp [hkl])
      simp [ht, N]
  have h4_eq : ∫ ω, ∑ k : α, ∑ l : α, ∑ t : β, ∑ s : β, X ω k t * X ω l t * X ω k s * X ω l s ∂P =
      (∑ k : α, ∑ t : β, ∫ ω, (X ω k t) ^ 4 ∂P) + (Fintype.card α : ℝ) * N * (N - 1) * σSq ^ 2 +
        (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) * N * σSq ^ 2 := by
    rw [integral_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hint_ts k l]
    have hk (k : α) : ∫ ω, ∑ l : α, ∑ t : β, ∑ s : β, X ω k t * X ω l t * X ω k s * X ω l s ∂P =
        (∑ t : β, ∫ ω, (X ω k t) ^ 4 ∂P) + N * (N - 1) * σSq ^ 2 +
          ((Fintype.card α : ℝ) - 1) * (N * σSq ^ 2) := by
      rw [integral_finsetSum Finset.univ fun l _ ↦ hint_ts k l,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ k), h4_inner k k, ite_eq_left rfl]; congr 1
      exact (Finset.sum_congr rfl fun l hl ↦ by
        rw [h4_inner k l, ite_eq_right (Finset.ne_of_mem_erase hl).symm]).trans
        (by rw [Finset.sum_const, nsmul_eq_mul, card_erase_real k])
    simp_rw [hk, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [h4_eq, htr_eq]; field_simp [hN_ne]; ring

/-- **Flat-regime sample covariance fourth-moment Frobenius bound (general variance `σSq`).** -/
theorem integral_frobenius_norm_sampleCovariance_sub_smul_one_sq_le {σSq M₄ : ℝ}
    (hvar : ∀ k t, ∫ ω, (X ω k t) ^ 2 ∂P = σSq) (hm₄ : ∀ k t, ∫ ω, (X ω k t) ^ 4 ∂P ≤ M₄) :
    ∫ ω, ‖Matrix.sampleCovariance (X ω) - σSq • (1 : Matrix α α ℝ)‖ ^ 2 ∂P ≤
      ((Fintype.card α : ℝ) / (Fintype.card β : ℝ)) *
        (((Fintype.card α : ℝ) - 2) * σSq ^ 2 + M₄) := by
  rw [integral_frobenius_norm_sampleCovariance_sub_smul_one_sq_eq hindep hmem hmean hvar]
  have hN : (Fintype.card β : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hsum : ∑ k : α, ∑ t : β, ∫ ω, (X ω k t) ^ 4 ∂P ≤
      (Fintype.card α : ℝ) * (Fintype.card β : ℝ) * M₄ :=
    (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun t _ ↦ hm₄ k t).trans_eq (by simp [mul_assoc])
  linarith [(mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ ((Fintype.card β : ℝ) ^ 2)⁻¹)
    ).trans_eq (show ((Fintype.card β : ℝ) ^ 2)⁻¹ * ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) *
      M₄) = ((Fintype.card α : ℝ) / (Fintype.card β : ℝ)) * M₄ by field_simp [hN])]

/-- Exact fourth-moment Frobenius equality for constant fourth moment and general variance. -/
theorem integral_frobenius_norm_sampleCovariance_sub_smul_one_sq_eq_of_const {σSq m₄ : ℝ}
    (hvar : ∀ k t, ∫ ω, (X ω k t) ^ 2 ∂P = σSq) (hm₄ : ∀ k t, ∫ ω, (X ω k t) ^ 4 ∂P = m₄) :
    ∫ ω, ‖Matrix.sampleCovariance (X ω) - σSq • (1 : Matrix α α ℝ)‖ ^ 2 ∂P =
      ((Fintype.card α : ℝ) / (Fintype.card β : ℝ)) *
        (((Fintype.card α : ℝ) - 2) * σSq ^ 2 + m₄) := by
  rw [integral_frobenius_norm_sampleCovariance_sub_smul_one_sq_eq hindep hmem hmean hvar]
  have hN : (Fintype.card β : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  simp_rw [hm₄, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hN]; ring

end GeneralIndex

section UnitVarianceFin
variable {p n : ℕ} {X : Ω → Matrix (Fin p) (Fin n) ℝ}
variable (hindep : iIndepFun (fun q : Fin p × Fin n ↦ fun ω ↦ X ω q.1 q.2) P)
variable (hmem : ∀ k t, MemLp (fun ω ↦ X ω k t) 4 P)
variable (hmean : ∀ k t, ∫ ω, X ω k t ∂P = 0) (hvar : ∀ k t, ∫ ω, (X ω k t) ^ 2 ∂P = 1)
include hindep hmem hmean hvar

/-- **Flat-regime sample covariance fourth-moment Frobenius bound (unit variance).** -/
theorem integral_frobenius_norm_sampleCovariance_sub_one_sq_le (hn : 0 < n) {M₄ : ℝ}
    (hm₄ : ∀ k t, ∫ ω, (X ω k t) ^ 4 ∂P ≤ M₄) :
    ∫ ω, ‖Matrix.sampleCovariance (X ω) - (1 : Matrix (Fin p) (Fin p) ℝ)‖ ^ 2 ∂P ≤
      ((p : ℝ) / (n : ℝ)) * ((p : ℝ) + M₄ - 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := integral_frobenius_norm_sampleCovariance_sub_smul_one_sq_le hindep hmem hmean hvar hm₄
  simp only [one_smul, one_pow, mul_one, Fintype.card_fin] at h; linarith

/-- Maximum-entry fourth-moment bound for positive dimensions `p > 0`, `n > 0`. -/
theorem integral_frobenius_norm_sampleCovariance_sub_one_sq_le_sup' (hp : 0 < p) (hn : 0 < n) :
    ∫ ω, ‖Matrix.sampleCovariance (X ω) - (1 : Matrix (Fin p) (Fin p) ℝ)‖ ^ 2 ∂P ≤
      ((p : ℝ) / (n : ℝ)) * ((p : ℝ) + (Finset.univ : Finset (Fin p × Fin n)).sup'
        (⟨(⟨0, hp⟩, ⟨0, hn⟩), Finset.mem_univ _⟩) (fun q ↦ ∫ ω, (X ω q.1 q.2) ^ 4 ∂P) - 2) :=
  integral_frobenius_norm_sampleCovariance_sub_one_sq_le hindep hmem hmean hvar hn fun k t ↦
    Finset.le_sup' (f := fun q : Fin p × Fin n ↦ ∫ ω, (X ω q.1 q.2) ^ 4 ∂P) (Finset.mem_univ (k, t))

/-- Exact fourth-moment Frobenius equality for unit-variance entries with common fourth moment. -/
theorem integral_frobenius_norm_sampleCovariance_sub_one_sq_eq_of_const (hn : 0 < n) {m₄ : ℝ}
    (hm₄ : ∀ k t, ∫ ω, (X ω k t) ^ 4 ∂P = m₄) :
    ∫ ω, ‖Matrix.sampleCovariance (X ω) - (1 : Matrix (Fin p) (Fin p) ℝ)‖ ^ 2 ∂P =
      ((p : ℝ) / (n : ℝ)) * ((p : ℝ) + m₄ - 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := integral_frobenius_norm_sampleCovariance_sub_smul_one_sq_eq_of_const
    hindep hmem hmean hvar hm₄
  simp only [one_smul, one_pow, mul_one, Fintype.card_fin] at h; linarith

end UnitVarianceFin
end FixedSpace

section DiracLimits
variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
variable [∀ k, IsProbabilityMeasure (P k)] {p m : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
variable (hm : ∀ k, 0 < m k) {X : ∀ k, Ω k → Matrix (Fin (p k)) (Fin (m k)) ℝ}
variable (hindep : ∀ k, iIndepFun (fun q : Fin (p k) × Fin (m k) ↦ fun ω ↦ X k ω q.1 q.2) (P k))
variable (hmem : ∀ k i t, MemLp (fun ω ↦ X k ω i t) 4 (P k))
variable (hmean : ∀ k i t, ∫ ω, X k ω i t ∂(P k) = 0)
variable {M₄ : ℕ → ℝ} (hm₄ : ∀ k i t, ∫ ω, (X k ω i t) ^ 4 ∂(P k) ≤ M₄ k)
include hm hindep hmem hmean hm₄

/-- **Flat-regime Dirac limit for sample covariance matrices.** When `p k / m k → 0` and
`M₄ k / m k → 0`, `Matrix.sampleCovariance (X k ω)` converges weakly in prob. to `δ_{σSq}`. -/
theorem tendstoSpectralDistributionInProb_sampleCovariance_dirac {σSq : ℝ}
    (hvar : ∀ k i t, ∫ ω, (X k ω i t) ^ 2 ∂(P k) = σSq)
    (hratio : Tendsto (fun k ↦ (p k : ℝ) / (m k : ℝ)) atTop (𝓝 0))
    (hM₄ : Tendsto (fun k ↦ M₄ k / (m k : ℝ)) atTop (𝓝 0)) :
    TendstoSpectralDistributionInProb P (fun k ω ↦ Matrix.sampleCovariance (X k ω))
      (fun k ω ↦ Matrix.isHermitian_sampleCovariance (X k ω)) (Measure.dirac σSq) := by
  refine tendstoSpectralDistributionInProb_of_integral_frobenius_div _ _
    (tendstoSpectralDistributionInProb_smul_one P (ι := fun k ↦ Fin (p k)) (𝕜 := ℝ) σSq)
    (fun k ↦ integrable_frobenius_norm_sampleCovariance_sub_smul_one_sq (hmem k) σSq) ?_
  have hp_pos (k : ℕ) : 0 < p k := by simpa using Fintype.card_pos (α := Fin (p k))
  have hinv_m : Tendsto (fun k ↦ (m k : ℝ)⁻¹) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity) (fun k ↦ by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right (Nat.one_le_cast.mpr (hp_pos k)) (Nat.cast_nonneg _)) hratio
  refine squeeze_zero (fun _ ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (Nat.cast_nonneg _))
    (fun k ↦ ?_) (by simpa using ((hratio.mul_const (σSq ^ 2)).sub
      (hinv_m.const_mul (2 * σSq ^ 2))).add hM₄ : Tendsto (fun k ↦ ((p k : ℝ) / (m k : ℝ)) *
        σSq ^ 2 - 2 * σSq ^ 2 * (m k : ℝ)⁻¹ + M₄ k / (m k : ℝ)) atTop (𝓝 0))
  have hp : (0 : ℝ) < (p k : ℝ) := Nat.cast_pos.mpr (hp_pos k)
  have hm' : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr (hm k)
  have : Nonempty (Fin (m k)) := ⟨⟨0, hm k⟩⟩
  have hle := integral_frobenius_norm_sampleCovariance_sub_smul_one_sq_le
    (hindep k) (hmem k) (hmean k) (hvar k) (hm₄ k)
  simp only [Fintype.card_fin] at hle
  exact (div_le_div_of_nonneg_right hle hp.le).trans_eq (by field_simp [hp.ne', hm'.ne'])

/-- Unit-variance flat-regime Dirac limit (`Measure.dirac 1`). -/
theorem tendstoSpectralDistributionInProb_sampleCovariance_dirac_one
    (hvar : ∀ k i t, ∫ ω, (X k ω i t) ^ 2 ∂(P k) = 1)
    (hratio : Tendsto (fun k ↦ (p k : ℝ) / (m k : ℝ)) atTop (𝓝 0))
    (hM₄ : Tendsto (fun k ↦ M₄ k / (m k : ℝ)) atTop (𝓝 0)) :
    TendstoSpectralDistributionInProb P (fun k ω ↦ Matrix.sampleCovariance (X k ω))
      (fun k ω ↦ Matrix.isHermitian_sampleCovariance (X k ω)) (Measure.dirac 1) :=
  tendstoSpectralDistributionInProb_sampleCovariance_dirac hm hindep hmem hmean hm₄ hvar hratio hM₄

end DiracLimits
end FlatSampleCovariance

/-! ### Non-vacuity witnesses -/

section NonVacuity
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {𝕜 : Type*} [RCLike 𝕜]
variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]

/-- Positive witness: constant zero matrices converge weakly in probability to `Measure.dirac 0`. -/
theorem tendstoSpectralDistributionInProb_zero_dirac_zero (P : ∀ n, Measure (Ω n)) :
    TendstoSpectralDistributionInProb P (fun n _ ↦ (0 : Matrix (ι n) (ι n) 𝕜))
      (fun _ _ ↦ isHermitian_zero) (Measure.dirac 0) := by
  simpa only [zero_smul] using tendstoSpectralDistributionInProb_smul_one P (ι := ι) (𝕜 := 𝕜) 0

/-- Negative witness: `c₁ • 1` does not converge to `Measure.dirac c₂` whenever `c₁ ≠ c₂`. -/
theorem not_tendstoSpectralDistributionInProb_smul_one_dirac_of_ne (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] {c₁ c₂ : ℝ} (hne : c₁ ≠ c₂) :
    ¬ TendstoSpectralDistributionInProb P (fun n _ ↦ c₁ • (1 : Matrix (ι n) (ι n) 𝕜))
        (fun _ _ ↦ isHermitian_one.smul_real c₁) (Measure.dirac c₂) := fun hlim ↦ by
  let f : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ (1 + (x - c₁) ^ 2)⁻¹)
    ((show Continuous (fun x : ℝ ↦ 1 + (x - c₁) ^ 2) by fun_prop).inv₀ fun _ ↦ by positivity) 1
    (fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
                exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (x - c₁)]))
  have hfc₁ : f c₁ = 1 := by simp [f]
  have hfc₂ : f c₂ < 1 := by
    simpa [f] using inv_lt_one_of_one_lt₀
      (by linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)] : 1 < 1 + (c₂ - c₁) ^ 2)
  have hconv := hlim f (sub_pos.mpr hfc₂)
  simp_rw [show ∀ n, {ω : Ω n | 1 - f c₂ ≤ |∫ t, f t ∂((c₁ • (1 : Matrix (ι n) (ι n) 𝕜)
    ).spectralMeasure (isHermitian_one.smul_real c₁) : Measure ℝ) - ∫ t, f t ∂Measure.dirac c₂|}
      = Set.univ from fun _ ↦ by ext; simp [spectralMeasure_smul_one,
        integral_dirac' _ _ f.continuous.stronglyMeasurable, hfc₁, abs_of_pos (sub_pos.mpr hfc₂)],
    probReal_univ] at hconv
  exact zero_ne_one (tendsto_nhds_unique hconv tendsto_const_nhds)

/-- Concrete negative witness: constant zero matrices do not converge to `Measure.dirac 1`. -/
theorem not_tendstoSpectralDistributionInProb_zero_dirac_one (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] : ¬ TendstoSpectralDistributionInProb P
      (fun n _ ↦ (0 : Matrix (ι n) (ι n) 𝕜)) (fun _ _ ↦ isHermitian_zero) (Measure.dirac 1) := by
  simpa only [zero_smul] using
    not_tendstoSpectralDistributionInProb_smul_one_dirac_of_ne P (ι := ι) (𝕜 := 𝕜) zero_ne_one

end NonVacuity
end ProbabilityTheory
