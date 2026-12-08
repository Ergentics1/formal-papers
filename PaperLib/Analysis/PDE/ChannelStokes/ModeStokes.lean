module

public import PaperLib.Analysis.PDE.ChannelStokes.FourierMode

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Complex Helmholtz and Clamped Biharmonic Solvers

This module develops the one-dimensional complex Dirichlet Helmholtz solver and the clamped
biharmonic solver on `(-1, 1)` on top of `PaperLib.Analysis.PDE.ChannelStokes.FourierMode`.
These boundary-value solvers provide the elliptic foundation for the Fourier-mode channel Stokes
system, whose solution predicate `IsModeStokesSol` and downstream solvability theory live in
`PaperLib.Analysis.PDE.ChannelStokes.ModeStokesCore` and its dependents.

## Main declarations

* Dirichlet Helmholtz solver: `helmholtz_energy_identity`, `helmholtz_unique_on_Icc`,
  `existsUnique_helmholtz_dirichlet`.
* Clamped biharmonic solver: `biharmonic_apriori_estimate`, `biharmonic_apriori_estimate_l2`,
  `clamped_biharmonic_unique`, `existsUnique_clamped_biharmonic`.

## Source correspondence

* Reusable 1D complex Dirichlet Helmholtz and clamped biharmonic solver infrastructure
  (`PaperLib`), independent of any specific paper.
-/

@[expose] public section

namespace TauCeti.PDE.ChannelStokes

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal Interval Topology InnerProductSpace

/-! ### Private analytic and Hilbert-space helpers on `(-1, 1)` -/

private abbrev I1 : Set ℝ := Set.Icc (-1 : ℝ) 1

private abbrev O1 : Set ℝ := Set.Ioo (-1 : ℝ) 1

private abbrev L2O1 : Type := MeasureTheory.Lp ℂ 2 (volume.restrict O1)

private lemma neg_one_lt_one : (-1 : ℝ) < 1 := by norm_num

private lemma neg_one_le_one : (-1 : ℝ) ≤ 1 := by norm_num

private lemma uniqueDiffOn_I1 : UniqueDiffOn ℝ I1 := uniqueDiffOn_Icc neg_one_lt_one

private lemma derivWithin_I1_eq_deriv_of_mem {u : ℝ → ℂ} {y : ℝ} (hy : y ∈ O1) :
    derivWithin u I1 y = deriv u y :=
  derivWithin_of_mem_nhds (Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self)

private lemma deriv_derivWithin_I1_eq_deriv2_of_mem {u : ℝ → ℂ} {y : ℝ} (hy : y ∈ O1) :
    deriv (derivWithin u I1) y = deriv (deriv u) y :=
  Filter.EventuallyEq.deriv_eq <|
    Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun _ ht ↦ derivWithin_I1_eq_deriv_of_mem ht

private lemma intervalIntegral_congr_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (h : ∀ y ∈ O1, f y = g y) :
    ∫ y in (-1 : ℝ)..1, f y = ∫ y in (-1 : ℝ)..1, g y := by
  rw [intervalIntegral.integral_of_le neg_one_le_one,
    intervalIntegral.integral_of_le neg_one_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma intervalIntegral_congr_ae_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (h : f =ᵐ[volume.restrict O1] g) :
    ∫ y in (-1 : ℝ)..1, f y = ∫ y in (-1 : ℝ)..1, g y := by
  rw [intervalIntegral.integral_of_le neg_one_le_one,
    intervalIntegral.integral_of_le neg_one_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae h

private lemma integrable_norm_sq_of_isInL2 {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    IntervalIntegrable (fun y ↦ ‖f y‖ ^ 2) volume (-1) 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one).2
    (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1 hf).2

private lemma intervalIntegrable_mul_of_isInL2 {f g : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval (-1) 1 f) (hg : TauCeti.IsInL2Interval (-1) 1 g) :
    IntervalIntegrable (fun y ↦ f y * g y) volume (-1) 1 := by
  simpa only [star_star] using
    TauCeti.intervalIntegrable_mul_star_of_isInL2Interval neg_one_le_one hf hg.star

private lemma intervalIntegral_star_eq (f : ℝ → ℂ) :
    ∫ y in (-1 : ℝ)..1, star (f y) = star (∫ y in (-1 : ℝ)..1, f y) := by
  rw [intervalIntegral.integral_of_le neg_one_le_one,
    intervalIntegral.integral_of_le neg_one_le_one, Complex.star_def, integral_conj]

private noncomputable def toL2O1 {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) : L2O1 :=
  (TauCeti.isInL2Interval_iff.1 hf).toLp f

private lemma toL2O1_coeFn {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    (toL2O1 hf : ℝ → ℂ) =ᵐ[volume.restrict O1] f :=
  (TauCeti.isInL2Interval_iff.1 hf).coeFn_toLp

private lemma toL2O1_inner {f g : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f)
    (hg : TauCeti.IsInL2Interval (-1) 1 g) :
    ⟪toL2O1 hf, toL2O1 hg⟫_ℂ = ∫ y in (-1 : ℝ)..1, star (f y) * g y := by
  rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le neg_one_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [toL2O1_coeFn hf, toL2O1_coeFn hg] with y hfy hgy
  rw [hfy, hgy, RCLike.inner_apply', Complex.star_def]

private lemma toL2O1_norm_sq {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    ‖toL2O1 hf‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) (toL2O1 hf), toL2O1_inner]
  have heq : (fun y ↦ star (f y) * f y) = fun y ↦ ((‖f y‖ ^ 2 : ℝ) : ℂ) := funext fun y ↦ by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [heq, intervalIntegral.integral_ofReal, RCLike.re_to_complex, Complex.ofReal_re]

private lemma norm_integral_mul_le_l2 {f g : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval (-1) 1 f) (hg : TauCeti.IsInL2Interval (-1) 1 g) :
    ‖∫ y in (-1 : ℝ)..1, f y * g y‖ ≤
      Real.sqrt (∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2) *
        Real.sqrt (∫ y in (-1 : ℝ)..1, ‖g y‖ ^ 2) := by
  have hinner : ∫ y in (-1 : ℝ)..1, f y * g y = ⟪toL2O1 hf.star, toL2O1 hg⟫_ℂ := by
    rw [toL2O1_inner]; exact intervalIntegral_congr_Ioo fun y _ ↦ by rw [star_star]
  have hnf : ∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2 = ‖toL2O1 hf.star‖ ^ 2 := by
    rw [toL2O1_norm_sq]; exact intervalIntegral_congr_Ioo fun y _ ↦ by rw [norm_star]
  rw [hinner, hnf, ← toL2O1_norm_sq hg, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  exact norm_inner_le_norm (toL2O1 hf.star) (toL2O1 hg)

private lemma deriv_add_ae_of_isInH1 {u v : ℝ → ℂ}
    (hu : TauCeti.IsInH1Interval (-1) 1 u) (hv : TauCeti.IsInH1Interval (-1) 1 v) :
    deriv (u + v) =ᵐ[volume.restrict O1] deriv u + deriv v := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hu.ae_hasDerivAt neg_one_le_one, hv.ae_hasDerivAt neg_one_le_one]
    with y hu' hv' hy
  have hI : y ∈ uIoc (-1 : ℝ) 1 := by rw [uIoc_of_le neg_one_le_one]; exact Ioo_subset_Ioc_self hy
  exact ((hu' hI).add (hv' hI)).deriv

private lemma deriv_sub_ae_of_isInH1 {u v : ℝ → ℂ}
    (hu : TauCeti.IsInH1Interval (-1) 1 u) (hv : TauCeti.IsInH1Interval (-1) 1 v) :
    deriv (u - v) =ᵐ[volume.restrict O1] deriv u - deriv v := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hu.ae_hasDerivAt neg_one_le_one, hv.ae_hasDerivAt neg_one_le_one]
    with y hu' hv' hy
  have hI : y ∈ uIoc (-1 : ℝ) 1 := by rw [uIoc_of_le neg_one_le_one]; exact Ioo_subset_Ioc_self hy
  exact ((hu' hI).sub (hv' hI)).deriv

private lemma deriv_smul_ae_of_isInH1 {u : ℝ → ℂ} (hu : TauCeti.IsInH1Interval (-1) 1 u)
    (c : ℂ) : deriv (c • u) =ᵐ[volume.restrict O1] c • deriv u := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hu.ae_hasDerivAt neg_one_le_one] with y hu' hy
  have hI : y ∈ uIoc (-1 : ℝ) 1 := by rw [uIoc_of_le neg_one_le_one]; exact Ioo_subset_Ioc_self hy
  exact ((hu' hI).const_smul c).deriv

private lemma deriv_star_ae_of_isInH1 {u : ℝ → ℂ} (hu : TauCeti.IsInH1Interval (-1) 1 u) :
    deriv (fun y ↦ star (u y)) =ᵐ[volume.restrict O1] fun y ↦ star (deriv u y) := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hu.ae_hasDerivAt neg_one_le_one] with y hu' hy
  have hI : y ∈ uIoc (-1 : ℝ) 1 := by rw [uIoc_of_le neg_one_le_one]; exact Ioo_subset_Ioc_self hy
  exact (by simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    Complex.star_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt y (hu' hI) :
    HasDerivAt (fun t ↦ star (u t)) (star (deriv u y)) y).deriv

private lemma deriv2_sub_ae_of_isInH2 {u v : ℝ → ℂ} (hu : IsInH2Interval u)
    (hv : IsInH2Interval v) :
    deriv (deriv (u - v)) =ᵐ[volume.restrict O1] deriv (deriv u) - deriv (deriv v) := by
  have h3 : EqOn (derivWithin (u - v) I1) (derivWithin u I1 - derivWithin v I1) I1 :=
    fun t ht ↦ ((hu.hasDerivWithinAt ht).sub (hv.hasDerivWithinAt ht)).derivWithin
      (uniqueDiffOn_I1 t ht)
  have h4 : deriv (derivWithin (u - v) I1) =ᵐ[volume.restrict O1]
      deriv (derivWithin u I1) - deriv (derivWithin v I1) :=
    (by rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
        exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
          Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
            h3 (Ioo_subset_Icc_self ht)
      : deriv (derivWithin (u - v) I1) =ᵐ[volume.restrict O1]
          deriv (derivWithin u I1 - derivWithin v I1)).trans (deriv_sub_ae_of_isInH1 hu.2 hv.2)
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at h4 ⊢
  filter_upwards [h4] with y hy hyO
  simpa only [Pi.sub_apply, deriv_derivWithin_I1_eq_deriv2_of_mem hyO] using hy hyO

private lemma toL2O1_add_of_ae {f g h : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f)
    (hg : TauCeti.IsInL2Interval (-1) 1 g) (hh : TauCeti.IsInL2Interval (-1) 1 h)
    (hae : h =ᵐ[volume.restrict O1] f + g) : toL2O1 hh = toL2O1 hf + toL2O1 hg := by
  apply MeasureTheory.Lp.ext
  filter_upwards [toL2O1_coeFn hh, MeasureTheory.Lp.coeFn_add (toL2O1 hf) (toL2O1 hg),
    toL2O1_coeFn hf, toL2O1_coeFn hg, hae] with y h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4]; exact h5

private lemma toL2O1_smul_of_ae (c : ℂ) {f h : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval (-1) 1 f) (hh : TauCeti.IsInL2Interval (-1) 1 h)
    (hae : h =ᵐ[volume.restrict O1] c • f) : toL2O1 hh = c • toL2O1 hf := by
  apply MeasureTheory.Lp.ext
  filter_upwards [toL2O1_coeFn hh, MeasureTheory.Lp.coeFn_smul c (toL2O1 hf),
    toL2O1_coeFn hf, hae] with y h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3]; exact h4

private lemma isInH1Interval_congr_on_I1 {u v : ℝ → ℂ} (huv : EqOn u v I1)
    (hu : TauCeti.IsInH1Interval (-1) 1 u) : TauCeti.IsInH1Interval (-1) 1 v := by
  obtain ⟨hcu, u', hwd, hlp⟩ := TauCeti.isInH1Interval_iff.1 hu
  refine TauCeti.isInH1Interval_iff.2 ⟨hcu.congr huv.symm, u', hwd.congr_ae ?_, hlp⟩
  change u =ᵐ[volume.restrict O1] v
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun _ hy ↦ huv (Ioo_subset_Icc_self hy)

private noncomputable def h1ZeroStar (u : H1ZeroComplex) : H1ZeroComplex :=
  ⟨fun y ↦ star (u.1 y), u.2.star, fun y hy ↦ by simp [u.3 y hy]⟩

private noncomputable def h2ZeroStar (u : H2ZeroComplex) : H2ZeroComplex :=
  ⟨fun y ↦ star (u.1 y), u.2.star, fun y hy ↦ by simp [u.3 y hy]⟩

private lemma h1ZeroStar_h1ZeroStar (u : H1ZeroComplex) : h1ZeroStar (h1ZeroStar u) = u := by
  ext y; simp [h1ZeroStar]

private lemma h2ZeroStar_h2ZeroStar (u : H2ZeroComplex) : h2ZeroStar (h2ZeroStar u) = u := by
  ext y; simp [h2ZeroStar]

private lemma h1ZeroStar_add (u v : H1ZeroComplex) :
    h1ZeroStar (u + v) = h1ZeroStar u + h1ZeroStar v := by
  ext y; change star (u.1 y + v.1 y) = star (u.1 y) + star (v.1 y); rw [star_add]

private lemma h1ZeroStar_smul (c : ℂ) (u : H1ZeroComplex) :
    h1ZeroStar (c • u) = star c • h1ZeroStar u := by
  ext y; change star (c * u.1 y) = star c * star (u.1 y); rw [star_mul']

private lemma deriv_h1ZeroStar_ae (u : H1ZeroComplex) :
    deriv (h1ZeroStar u).1 =ᵐ[volume.restrict O1] fun y ↦ star (deriv u.1 y) :=
  deriv_star_ae_of_isInH1 u.2.isInH1Interval

private lemma deriv2_h2ZeroStar_ae (u : H2ZeroComplex) :
    deriv (deriv (h2ZeroStar u).1) =ᵐ[volume.restrict O1] fun y ↦ star (deriv (deriv u.1) y) := by
  have h2 : deriv (derivWithin (h2ZeroStar u).1 I1) =ᵐ[volume.restrict O1]
      deriv (fun y ↦ star (derivWithin u.1 I1 y)) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <| by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht
      have hd := (u.2.isInH2Interval.hasDerivWithinAt (Ioo_subset_Icc_self ht)).hasDerivAt
        (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)
      have hds : HasDerivAt (fun r ↦ star (u.1 r)) (star (derivWithin u.1 I1 t)) t := by
        simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
          Complex.star_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hd
      change derivWithin (fun r ↦ star (u.1 r)) I1 t = _
      rw [derivWithin_I1_eq_deriv_of_mem ht, hds.deriv]
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at h2 ⊢
  filter_upwards [h2, (ae_restrict_iff' measurableSet_Ioo).1
    (deriv_star_ae_of_isInH1 u.2.isInH2Interval.2)] with y hy2 hy3 hy
  rw [← deriv_derivWithin_I1_eq_deriv2_of_mem hy, hy2 hy, hy3 hy,
    deriv_derivWithin_I1_eq_deriv2_of_mem hy]

private noncomputable def prim (f : ℝ → ℂ) (y : ℝ) : ℂ := ∫ s in (-1 : ℝ)..y, f s

private lemma prim_isInH1 {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    TauCeti.IsInH1Interval (-1) 1 (prim f) ∧ deriv (prim f) =ᵐ[volume.restrict O1] f := by
  have hmem := TauCeti.isInL2Interval_iff.1 hf
  have hL1 : IntegrableOn f O1 volume := hmem.integrable one_le_two
  have hint1 : IntegrableOn f (uIcc (-1 : ℝ) 1) volume := by
    rwa [uIcc_of_le neg_one_le_one, integrableOn_Icc_iff_integrableOn_Ioo]
  have hcont : ContinuousOn (prim f) I1 := by
    have hsub := intervalIntegral.continuousOn_primitive_interval (a := -1) (b := 1) hint1
    rwa [uIcc_of_le neg_one_le_one] at hsub
  have h1 : TauCeti.IsInH1Interval (-1) 1 (prim f) :=
    TauCeti.isInH1Interval_of_integral_eq_sub hcont hmem fun t _ ↦ by
      simp only [prim, intervalIntegral.integral_same, sub_zero]
  have hwd : TauCeti.HasWeakLineDerivOn volume ⟨O1, isOpen_Ioo⟩ (prim f) f 1 :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral_left (a := -1) (b := 1) hL1
  exact ⟨h1, (h1.ae_eq_deriv hwd).symm⟩

private lemma exists_h1Zero_of_integral_eq_zero {g : ℝ → ℂ}
    (hg : TauCeti.IsInL2Interval (-1) 1 g) (hint : ∫ y in (-1 : ℝ)..1, g y = 0) :
    ∃ u : H1ZeroComplex, deriv u.1 =ᵐ[volume.restrict O1] g := by
  classical
  obtain ⟨hp_h1, hp_deriv⟩ := prim_isInH1 hg
  let u : ℝ → ℂ := fun y ↦ if y ∈ I1 then prim g y else 0
  have heq : EqOn (prim g) u I1 := fun y hy ↦ by simp only [u, hy, ↓reduceIte]
  have hu_h1 : TauCeti.IsInH1Interval (-1) 1 u := isInH1Interval_congr_on_I1 heq hp_h1
  have hu_neg1 : u (-1) = 0 := by
    simp only [u, show (-1 : ℝ) ∈ I1 from ⟨le_rfl, neg_one_le_one⟩, ↓reduceIte, prim,
      intervalIntegral.integral_same]
  have hu_pos1 : u 1 = 0 := by
    simp only [u, show (1 : ℝ) ∈ I1 from ⟨neg_one_le_one, le_rfl⟩, ↓reduceIte, prim, hint]
  refine ⟨⟨u, TauCeti.isInH1ZeroInterval_iff.2 ⟨hu_h1, hu_neg1, hu_pos1⟩,
    fun y hy ↦ by simp only [u, hy, ↓reduceIte]⟩, ?_⟩
  have hloc : deriv u =ᵐ[volume.restrict O1] deriv (prim g) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
      Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
        (heq (Ioo_subset_Icc_self ht)).symm
  exact hloc.trans hp_deriv

private lemma ae_eq_const_of_orthogonal_h1Zero {W : ℝ → ℂ} (hW : TauCeti.IsInL2Interval (-1) 1 W)
    (horth : ∀ v : H1ZeroComplex, ∫ y in (-1 : ℝ)..1, W y * deriv v.1 y = 0) :
    ∃ c : ℂ, W =ᵐ[volume.restrict O1] fun _ ↦ c := by
  let c : ℂ := (1 / 2 : ℂ) * ∫ y in (-1 : ℝ)..1, W y
  let g : ℝ → ℂ := fun y ↦ W y - c
  have hg_l2 : TauCeti.IsInL2Interval (-1) 1 g :=
    hW.sub (TauCeti.isInL2Interval_of_continuousOn continuousOn_const)
  have hg_int : ∫ y in (-1 : ℝ)..1, g y = 0 := by
    rw [intervalIntegral.integral_sub (hW.intervalIntegrable neg_one_le_one)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_eq_zero,
      show (1 - (-1 : ℝ)) • c = (2 : ℂ) * c from by rw [Complex.real_smul]; norm_num]
    simp only [c]; ring
  have hg_star_int : ∫ y in (-1 : ℝ)..1, star (g y) = 0 := by
    rw [intervalIntegral_star_eq, hg_int, star_zero]
  obtain ⟨v, hv⟩ := exists_h1Zero_of_integral_eq_zero hg_l2.star hg_star_int
  have hnorm_zero : ∫ y in (-1 : ℝ)..1, ‖g y‖ ^ 2 = 0 := by
    have hae : (fun y ↦ ((‖g y‖ ^ 2 : ℝ) : ℂ)) =ᵐ[volume.restrict O1]
        fun y ↦ W y * deriv v.1 y - c * star (g y) := by
      filter_upwards [hv] with y hy
      rw [hy, show W y = g y + c from by simp only [g]; ring, Complex.ofReal_pow,
        ← Complex.mul_conj', ← Complex.star_def]; ring
    have h0 : ∫ y in (-1 : ℝ)..1, ((‖g y‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [intervalIntegral_congr_ae_Ioo hae, intervalIntegral.integral_sub
        (intervalIntegrable_mul_of_isInL2 hW
          (TauCeti.isInL2Interval_iff.2 v.2.isInH1Interval.memLp_deriv))
        ((hg_l2.star.intervalIntegrable neg_one_le_one).const_mul c),
        horth v, intervalIntegral.integral_const_mul, hg_star_int, mul_zero, sub_zero]
    rw [intervalIntegral.integral_ofReal] at h0
    exact Complex.ofReal_eq_zero.1 h0
  refine ⟨c, ?_⟩
  have hzero_l2 : toL2O1 hg_l2 = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, toL2O1_norm_sq, hnorm_zero]
  filter_upwards [toL2O1_coeFn hg_l2, MeasureTheory.Lp.coeFn_zero ℂ 2 (volume.restrict O1)]
    with y h1 h2
  have hgy : g y = 0 := by rw [← h1, hzero_l2, h2]; rfl
  exact sub_eq_zero.1 hgy

private lemma ae_eq_affine_of_orthogonal_h2Zero {W : ℝ → ℂ}
    (hW : TauCeti.IsInL2Interval (-1) 1 W)
    (horth : ∀ v : H2ZeroComplex, ∫ y in (-1 : ℝ)..1, W y * deriv (deriv v.1) y = 0) :
    ∃ c₀ c₁ : ℂ, W =ᵐ[volume.restrict O1] fun y ↦ c₀ + c₁ * (y : ℂ) := by
  let c₀ : ℂ := (1 / 2 : ℂ) * ∫ y in (-1 : ℝ)..1, W y
  let c₁ : ℂ := (3 / 2 : ℂ) * ∫ y in (-1 : ℝ)..1, (y : ℂ) * W y
  let g : ℝ → ℂ := fun y ↦ W y - (c₀ + c₁ * (y : ℂ))
  have hl2_1 : TauCeti.IsInL2Interval (-1) 1 (fun _ : ℝ ↦ (1 : ℂ)) :=
    TauCeti.isInL2Interval_of_continuousOn continuousOn_const
  have hl2_y : TauCeti.IsInL2Interval (-1) 1 (fun y : ℝ ↦ (y : ℂ)) :=
    TauCeti.isInL2Interval_of_continuousOn Complex.continuous_ofReal.continuousOn
  have hg_l2 : TauCeti.IsInL2Interval (-1) 1 g := by
    have ha : (fun y : ℝ ↦ c₀ + c₁ * (y : ℂ)) =
        (c₀ • fun _ : ℝ ↦ (1 : ℂ)) + c₁ • fun y : ℝ ↦ (y : ℂ) :=
      funext fun _ ↦ by simp
    rw [show g = W - (fun y : ℝ ↦ c₀ + c₁ * (y : ℂ)) from rfl, ha]
    exact hW.sub ((hl2_1.const_smul c₀).add (hl2_y.const_smul c₁))
  have hint_y : ∫ y in (-1 : ℝ)..1, (y : ℂ) = 0 := by
    rw [intervalIntegral.integral_ofReal, integral_id]; norm_num
  have hint_y2 : ∫ y in (-1 : ℝ)..1, ((y : ℂ) * (y : ℂ)) = (2 / 3 : ℂ) := by
    simp only [← sq, ← Complex.ofReal_pow, intervalIntegral.integral_ofReal]
    rw [integral_pow]; norm_num
  have hg0 : ∫ y in (-1 : ℝ)..1, g y = 0 := by
    rw [intervalIntegral.integral_sub (hW.intervalIntegrable neg_one_le_one)
      ((intervalIntegrable_const).add ((hl2_y.intervalIntegrable neg_one_le_one).const_mul c₁)),
      intervalIntegral.integral_add intervalIntegrable_const
        ((hl2_y.intervalIntegrable neg_one_le_one).const_mul c₁),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hint_y,
      mul_zero, add_zero, show (1 - (-1 : ℝ)) • c₀ = (2 : ℂ) * c₀ from by
        rw [Complex.real_smul]; norm_num]
    simp only [c₀]; ring
  have hg1 : ∫ y in (-1 : ℝ)..1, (y : ℂ) * g y = 0 := by
    have hmul : (fun y : ℝ ↦ (y : ℂ) * g y) =
        fun y : ℝ ↦ (y : ℂ) * W y - (c₀ * (y : ℂ) + c₁ * ((y : ℂ) * (y : ℂ))) :=
      funext fun _ ↦ by simp only [g]; ring
    rw [hmul, intervalIntegral.integral_sub (intervalIntegrable_mul_of_isInL2 hl2_y hW)
      (((hl2_y.intervalIntegrable neg_one_le_one).const_mul c₀).add
        ((intervalIntegrable_mul_of_isInL2 hl2_y hl2_y).const_mul c₁)),
      intervalIntegral.integral_add ((hl2_y.intervalIntegrable neg_one_le_one).const_mul c₀)
        ((intervalIntegrable_mul_of_isInL2 hl2_y hl2_y).const_mul c₁),
      intervalIntegral.integral_const_mul, hint_y, mul_zero, zero_add,
      intervalIntegral.integral_const_mul, hint_y2]
    simp only [c₁]; ring
  have hg0s : ∫ y in (-1 : ℝ)..1, star (g y) = 0 := by
    rw [intervalIntegral_star_eq, hg0, star_zero]
  have hg1s : ∫ y in (-1 : ℝ)..1, (y : ℂ) * star (g y) = 0 := by
    have heq : (fun y : ℝ ↦ (y : ℂ) * star (g y)) = fun y : ℝ ↦ star ((y : ℂ) * g y) :=
      funext fun y ↦ by rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [heq, intervalIntegral_star_eq, hg1, star_zero]
  obtain ⟨w, hw⟩ := exists_h1Zero_of_integral_eq_zero hg_l2.star hg0s
  have hw_int : ∫ y in (-1 : ℝ)..1, w.1 y = 0 := by
    have hcoord : TauCeti.IsInH1Interval (-1) 1 (fun y : ℝ ↦ (y : ℂ)) :=
      TauCeti.isInH1Interval_of_contDiff Complex.ofRealCLM.contDiff
    have hibp := TauCeti.integral_deriv_mul_star_of_h1Zero neg_one_le_one hcoord w.2
    have hd1 : ∀ y, deriv (fun t : ℝ ↦ (t : ℂ)) y = 1 := fun y ↦ by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, id_eq, Complex.ofReal_one] using
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).deriv
    simp only [hd1, one_mul] at hibp
    have hae : (fun y : ℝ ↦ (y : ℂ) * star (deriv w.1 y)) =ᵐ[volume.restrict O1]
        fun y : ℝ ↦ (y : ℂ) * g y := by
      filter_upwards [hw] with y hy
      rw [hy, star_star]
    rw [intervalIntegral_congr_ae_Ioo hae, hg1, neg_zero, intervalIntegral_star_eq] at hibp
    exact star_eq_zero.1 hibp
  obtain ⟨u, hu⟩ := exists_h1Zero_of_integral_eq_zero w.2.isInH1Interval.isInL2Interval hw_int
  have ⟨hu2, heq⟩ := isInH2Interval_of_deriv_ae_eq u.2.isInH1Interval w.2.isInH1Interval hu.symm
  let v : H2ZeroComplex :=
    ⟨u.1, ⟨hu2, u.2.left_eq_zero, u.2.right_eq_zero,
      (heq ⟨le_rfl, neg_one_le_one⟩).trans w.2.left_eq_zero,
      (heq ⟨neg_one_le_one, le_rfl⟩).trans w.2.right_eq_zero⟩, u.3⟩
  have hv2 : deriv (deriv v.1) =ᵐ[volume.restrict O1] fun y ↦ star (g y) := by
    have hloc : deriv (deriv v.1) =ᵐ[volume.restrict O1] deriv w.1 := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun y hy ↦ by
        rw [← deriv_derivWithin_I1_eq_deriv2_of_mem hy]
        exact Filter.EventuallyEq.deriv_eq <|
          Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ heq (Ioo_subset_Icc_self ht)
    exact hloc.trans hw
  have hnorm_zero : ∫ y in (-1 : ℝ)..1, ‖g y‖ ^ 2 = 0 := by
    have hae : (fun y ↦ ((‖g y‖ ^ 2 : ℝ) : ℂ)) =ᵐ[volume.restrict O1]
        fun y ↦ W y * deriv (deriv v.1) y - c₀ * star (g y) - c₁ * ((y : ℂ) * star (g y)) := by
      filter_upwards [hv2] with y hy
      rw [hy, show W y = g y + (c₀ + c₁ * (y : ℂ)) from by simp only [g]; ring,
        Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]; ring
    have h0 : ∫ y in (-1 : ℝ)..1, ((‖g y‖ ^ 2 : ℝ) : ℂ) = 0 := by
      have hi1 := intervalIntegrable_mul_of_isInL2 hW v.2.isInH2Interval.isInL2Interval_deriv2
      have hi2 := (hg_l2.star.intervalIntegrable neg_one_le_one).const_mul c₀
      have hi3 := (intervalIntegrable_mul_of_isInL2 hl2_y hg_l2.star).const_mul c₁
      rw [intervalIntegral_congr_ae_Ioo hae, intervalIntegral.integral_sub (hi1.sub hi2) hi3,
        intervalIntegral.integral_sub hi1 hi2, horth v, intervalIntegral.integral_const_mul, hg0s,
        intervalIntegral.integral_const_mul, hg1s]; ring
    rw [intervalIntegral.integral_ofReal] at h0
    exact Complex.ofReal_eq_zero.1 h0
  refine ⟨c₀, c₁, ?_⟩
  have hzero_l2 : toL2O1 hg_l2 = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, toL2O1_norm_sq, hnorm_zero]
  filter_upwards [toL2O1_coeFn hg_l2, MeasureTheory.Lp.coeFn_zero ℂ 2 (volume.restrict O1)]
    with y h1 h2
  have hgy : g y = 0 := by rw [← h1, hzero_l2, h2]; rfl
  exact sub_eq_zero.1 hgy

private lemma existsUnique_riesz_of_coercive_map {H E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : H →L[ℂ] E) (hcoerc : ∀ u : H, ‖u‖ ≤ ‖T u‖) (ℓ : H →L[ℂ] ℂ) :
    ∃! u : H, ∀ v : H, ⟪T u, T v⟫_ℂ = ℓ v := by
  have hanti : AntilipschitzWith 1 T :=
    AddMonoidHomClass.antilipschitz_of_bound T fun u ↦ by
      simpa only [NNReal.coe_one, one_mul] using hcoerc u
  have hT_ui : IsUniformInducing T := hanti.isUniformInducing T.uniformContinuous
  have hT_inj : Function.Injective T := hanti.injective
  let S : Submodule ℂ E := LinearMap.range T.toLinearMap
  have hS_comp : IsComplete (S : Set E) := hT_ui.isComplete_range
  have : CompleteSpace S := hS_comp.completeSpace_coe
  let e_lin : H ≃ₗ[ℂ] S := LinearEquiv.ofInjective T.toLinearMap hT_inj
  let e : H ≃L[ℂ] S :=
    LinearEquiv.toContinuousLinearEquivOfBounds e_lin ‖T‖ 1
      (fun x ↦ by change ‖T x‖ ≤ ‖T‖ * ‖x‖; exact T.le_opNorm x)
      (fun y ↦ by
        obtain ⟨x, hx⟩ := y.2
        have heq : e_lin.symm y = x := e_lin.symm_apply_eq.2 (Subtype.ext hx.symm)
        rw [heq, one_mul]
        refine (hcoerc x).trans ?_
        have hxy : T x = (y : E) := hx
        change ‖T x‖ ≤ ‖(y : E)‖
        rw [hxy])
  let ℓS : StrongDual ℂ S := ℓ.comp (e.symm : S →L[ℂ] H)
  let z : S := (InnerProductSpace.toDual ℂ S).symm ℓS
  refine ⟨e.symm z, fun v ↦ ?_, fun u' hu' ↦ ?_⟩
  · have h1 := InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (x := e v) (y := ℓS)
    change ⟪z, e v⟫_ℂ = ℓS (e v) at h1
    have hez : T (e.symm z) = z.1 := congrArg Subtype.val (e.apply_symm_apply z)
    change ⟪z.1, (e v).1⟫_ℂ = _ at h1
    rw [← hez, show (e v).1 = T v from rfl] at h1
    simpa only [ℓS, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      e.symm_apply_apply] using h1
  · have huniq : e u' = z := by
      apply ext_inner_right ℂ
      intro w
      obtain ⟨v, rfl⟩ := e.surjective w
      have h1 := hu' v
      have h2 := InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (x := e v) (y := ℓS)
      change ⟪z, e v⟫_ℂ = ℓS (e v) at h2
      have hℓv : ℓS (e v) = ℓ v := by
        simp only [ℓS, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          e.symm_apply_apply]
      have hinner : ⟪e u', e v⟫_ℂ = ⟪T u', T v⟫_ℂ := rfl
      rw [hinner, h1, ← hℓv, ← h2]
    exact e.injective (huniq.trans (e.apply_symm_apply z).symm)

private lemma ibp_h2Zero_deriv1 {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f)
    (v : H2ZeroComplex) :
    ∫ y in (-1 : ℝ)..1, prim f y * deriv (deriv v.1) y =
      -∫ y in (-1 : ℝ)..1, f y * deriv v.1 y := by
  obtain ⟨hp_h1, hp_deriv⟩ := prim_isInH1 hf
  have hibp := TauCeti.integral_deriv_mul_star_add_mul_deriv_star neg_one_le_one
    hp_h1 (h2ZeroStar v).2.isInH2Interval.2
  have hbdy : prim f 1 * star (derivWithin (h2ZeroStar v).1 I1 1) -
      prim f (-1) * star (derivWithin (h2ZeroStar v).1 I1 (-1)) = 0 := by
    rw [(h2ZeroStar v).2.isInH1ZeroInterval_derivWithin.right_eq_zero,
      (h2ZeroStar v).2.isInH1ZeroInterval_derivWithin.left_eq_zero]; simp
  rw [hbdy] at hibp
  have hl : ∫ y in (-1 : ℝ)..1, deriv (prim f) y * star (derivWithin (h2ZeroStar v).1 I1 y) =
      ∫ y in (-1 : ℝ)..1, f y * deriv v.1 y := by
    have hae : (fun y ↦ deriv (prim f) y *
          star (derivWithin (h2ZeroStar v).1 I1 y)) =ᵐ[volume.restrict O1]
        fun y ↦ f y * deriv v.1 y := by
      filter_upwards [hp_deriv, deriv_star_ae_of_isInH1 v.2.isInH2Interval.1,
        (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun y (hy : y ∈ O1) ↦ hy)]
        with y hy1 hy2 hy
      rw [derivWithin_I1_eq_deriv_of_mem hy]
      change _ * star (deriv (fun t ↦ star (v.1 t)) y) = _
      rw [hy2, star_star, hy1]
    exact intervalIntegral_congr_ae_Ioo hae
  have hr : ∫ y in (-1 : ℝ)..1, prim f y * star (deriv (derivWithin (h2ZeroStar v).1 I1) y) =
      ∫ y in (-1 : ℝ)..1, prim f y * deriv (deriv v.1) y := by
    have hae : (fun y ↦ prim f y *
          star (deriv (derivWithin (h2ZeroStar v).1 I1) y)) =ᵐ[volume.restrict O1]
        fun y ↦ prim f y * deriv (deriv v.1) y := by
      filter_upwards [deriv2_h2ZeroStar_ae v,
        (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun y (hy : y ∈ O1) ↦ hy)]
        with y hy2 hy
      rw [deriv_derivWithin_I1_eq_deriv2_of_mem hy]
      have hy2' : deriv (deriv (h2ZeroStar v).1) y = star (deriv (deriv v.1) y) := hy2
      rw [hy2', star_star]
    exact intervalIntegral_congr_ae_Ioo hae
  rw [hl, hr] at hibp
  linear_combination hibp

private lemma ibp_h2Zero_deriv0 {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f)
    (v : H2ZeroComplex) :
    ∫ y in (-1 : ℝ)..1, prim (prim f) y * deriv (deriv v.1) y =
      ∫ y in (-1 : ℝ)..1, f y * v.1 y := by
  obtain ⟨hp1_h1, _⟩ := prim_isInH1 hf
  rw [ibp_h2Zero_deriv1 hp1_h1.isInL2Interval v]
  have hibp := TauCeti.integral_deriv_mul_star_add_mul_deriv_star neg_one_le_one
    hp1_h1 (h2ZeroStar v).2.isInH1ZeroInterval.isInH1Interval
  have hbdy : prim f 1 * star ((h2ZeroStar v).1 1) -
      prim f (-1) * star ((h2ZeroStar v).1 (-1)) = 0 := by
    rw [(h2ZeroStar v).2.isInH1ZeroInterval.right_eq_zero,
      (h2ZeroStar v).2.isInH1ZeroInterval.left_eq_zero]; simp
  rw [hbdy] at hibp
  have hl : ∫ y in (-1 : ℝ)..1, deriv (prim f) y * star ((h2ZeroStar v).1 y) =
      ∫ y in (-1 : ℝ)..1, f y * v.1 y := by
    have hae : (fun y ↦ deriv (prim f) y * star ((h2ZeroStar v).1 y)) =ᵐ[volume.restrict O1]
        fun y ↦ f y * v.1 y := by
      filter_upwards [(prim_isInH1 hf).2] with y hy
      change _ * star (star (v.1 y)) = _
      rw [star_star, hy]
    exact intervalIntegral_congr_ae_Ioo hae
  have hr : ∫ y in (-1 : ℝ)..1, prim f y * star (deriv (h2ZeroStar v).1 y) =
      ∫ y in (-1 : ℝ)..1, prim f y * deriv v.1 y := by
    have hae : (fun y ↦ prim f y * star (deriv (h2ZeroStar v).1 y)) =ᵐ[volume.restrict O1]
        fun y ↦ prim f y * deriv v.1 y := by
      filter_upwards [deriv_star_ae_of_isInH1 v.2.isInH2Interval.1] with y hy
      change _ * star (deriv (fun t ↦ star (v.1 t)) y) = _
      rw [hy, star_star]
    exact intervalIntegral_congr_ae_Ioo hae
  rw [hl, hr] at hibp
  linear_combination -hibp

/-! ### 1D Complex Dirichlet Helmholtz Solver -/

section Helmholtz

private noncomputable def helmholtzMap (ξ : ℝ) :
    H1ZeroComplex →L[ℂ] WithLp 2 (L2O1 × L2O1) :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦ WithLp.toLp 2
         (h1ZeroToL2 u, (ξ : ℂ) • toL2O1 u.2.isInH1Interval.isInL2Interval)
       map_add' := fun u v ↦ by
         have h1 := toL2O1_add_of_ae u.2.isInH1Interval.isInL2Interval
           v.2.isInH1Interval.isInL2Interval (u + v).2.isInH1Interval.isInL2Interval
           (EventuallyEq.of_eq rfl)
         apply (WithLp.equiv 2 (L2O1 × L2O1)).injective
         change (h1ZeroToL2 (u + v), (ξ : ℂ) • toL2O1 _) =
           (h1ZeroToL2 u, (ξ : ℂ) • toL2O1 _) + (h1ZeroToL2 v, (ξ : ℂ) • toL2O1 _)
         exact Prod.ext (map_add h1ZeroToL2 u v) (by rw [h1, smul_add]; rfl)
       map_smul' := fun c u ↦ by
         have h1 := toL2O1_smul_of_ae c u.2.isInH1Interval.isInL2Interval
           (c • u).2.isInH1Interval.isInL2Interval (EventuallyEq.of_eq rfl)
         apply (WithLp.equiv 2 (L2O1 × L2O1)).injective
         change (h1ZeroToL2 (c • u), (ξ : ℂ) • toL2O1 _) =
           c • (h1ZeroToL2 u, (ξ : ℂ) • toL2O1 _)
         exact Prod.ext (map_smul h1ZeroToL2 c u) (by rw [h1, smul_comm]; rfl) } :
      H1ZeroComplex →ₗ[ℂ] WithLp 2 (L2O1 × L2O1))
    (Real.sqrt (1 + 4 * ξ ^ 2)) fun u ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
        mul_pow, Real.sq_sqrt (by positivity), WithLp.prod_norm_sq_eq_of_L2]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.toLp_fst, WithLp.toLp_snd]
      rw [show ‖h1ZeroToL2 u‖ ^ 2 = ‖u‖ ^ 2 from rfl, norm_smul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs, toL2O1_norm_sq, h1ZeroComplex_norm_sq_apply]
      have hp := integral_norm_sq_le_four_mul_integral_deriv_sq_of_h1Zero u.2
      nlinarith [sq_nonneg ξ]

private lemma helmholtzMap_coercive (ξ : ℝ) (u : H1ZeroComplex) :
    ‖u‖ ≤ ‖helmholtzMap ξ u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  exact le_add_of_le_of_nonneg (le_of_eq rfl) (sq_nonneg _)

private lemma helmholtzMap_inner (ξ : ℝ) (u v : H1ZeroComplex) :
    ⟪helmholtzMap ξ u, helmholtzMap ξ v⟫_ℂ =
      ∫ y in (-1 : ℝ)..1,
        (star (deriv u.1 y) * deriv v.1 y + (ξ : ℂ) ^ 2 * (star (u.1 y) * v.1 y)) := by
  rw [WithLp.prod_inner_apply]
  dsimp only [helmholtzMap, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.toLp_fst, WithLp.toLp_snd]
  have hfst : ⟪h1ZeroToL2 u, h1ZeroToL2 v⟫_ℂ = ⟪u, v⟫_ℂ := by
    rw [h1ZeroComplex_inner_apply]
    exact toL2O1_inner (TauCeti.isInL2Interval_iff.2 u.2.isInH1Interval.memLp_deriv)
      (TauCeti.isInL2Interval_iff.2 v.2.isInH1Interval.memLp_deriv)
  have hsnd : ⟪(ξ : ℂ) • toL2O1 u.2.isInH1Interval.isInL2Interval,
      (ξ : ℂ) • toL2O1 v.2.isInH1Interval.isInL2Interval⟫_ℂ =
      ∫ y in (-1 : ℝ)..1, (ξ : ℂ) ^ 2 * (star (u.1 y) * v.1 y) := by
    rw [inner_smul_left, inner_smul_right, toL2O1_inner, starRingEnd_apply, Complex.star_def,
      Complex.conj_ofReal, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    congr 1; ext y; ring
  rw [hfst, h1ZeroComplex_inner_apply, hsnd,
    ← intervalIntegral.integral_add
      (intervalIntegrable_mul_of_isInL2
        (TauCeti.isInL2Interval_iff.2 u.2.isInH1Interval.memLp_deriv).star
        (TauCeti.isInL2Interval_iff.2 v.2.isInH1Interval.memLp_deriv))
      ((intervalIntegrable_mul_of_isInL2 u.2.isInH1Interval.isInL2Interval.star
        v.2.isInH1Interval.isInL2Interval).const_mul _)]

private lemma weak_helmholtz_existsUnique (ξ : ℝ) (ℓ : H1ZeroComplex →L[ℂ] ℂ) :
    ∃! u : H1ZeroComplex, ∀ v : H1ZeroComplex,
      ∫ y in (-1 : ℝ)..1,
          (deriv u.1 y * star (deriv v.1 y) + (ξ : ℂ) ^ 2 * (u.1 y * star (v.1 y))) =
        ℓ (h1ZeroStar v) := by
  let ℓ' : H1ZeroComplex →L[ℂ] ℂ :=
    { toFun := fun v ↦ star (ℓ (h1ZeroStar v))
      map_add' := fun u v ↦ by rw [h1ZeroStar_add, map_add, star_add]
      map_smul' := fun c u ↦ by
        rw [h1ZeroStar_smul, map_smul, smul_eq_mul, star_mul', star_star, RingHom.id_apply,
          smul_eq_mul]
      cont := by
        have hc : Continuous (fun v : H1ZeroComplex ↦ h1ZeroStar v) := by
          refine (Isometry.of_dist_eq fun u v ↦ ?_).continuous
          rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
            h1ZeroComplex_norm_sq_apply, h1ZeroComplex_norm_sq_apply]
          have hsub : h1ZeroStar u - h1ZeroStar v = h1ZeroStar (u - v) := by
            ext y; change star (u.1 y) - star (v.1 y) = star (u.1 y - v.1 y); rw [star_sub]
          rw [hsub]
          refine intervalIntegral_congr_ae_Ioo ?_
          filter_upwards [deriv_h1ZeroStar_ae (u - v)] with y hy
          rw [hy, norm_star]
        exact continuous_star.comp (ℓ.continuous.comp hc) }
  obtain ⟨u, hu, hu_uniq⟩ := existsUnique_riesz_of_coercive_map (helmholtzMap ξ)
    (helmholtzMap_coercive ξ) ℓ'
  refine ⟨u, fun v ↦ ?_, fun w hw ↦ hu_uniq w fun v ↦ ?_⟩
  · have h1 := congrArg star (hu v)
    have hℓv : star (ℓ' v) = ℓ (h1ZeroStar v) := star_star _
    rw [helmholtzMap_inner, hℓv, ← intervalIntegral_star_eq] at h1
    rw [← h1]
    refine intervalIntegral_congr_Ioo fun y _ ↦ ?_
    simp only [star_add, star_mul', map_pow, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj, mul_comm]
  · have h1 : ∫ y in (-1 : ℝ)..1, star (deriv w.1 y * star (deriv v.1 y) +
        (ξ : ℂ) ^ 2 * (w.1 y * star (v.1 y))) = ℓ' v := by
      rw [intervalIntegral_star_eq, hw v]; rfl
    rw [helmholtzMap_inner, ← h1]
    refine intervalIntegral_congr_Ioo fun y _ ↦ ?_
    simp only [star_add, star_mul', map_pow, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj, mul_comm]

/-- Energy identity for `u ∈ H² ∩ H¹₀` solving `-u'' + ξ² u = f` a.e. on `(-1, 1)`:
`∫ (‖u''‖² + 2ξ²‖u'‖² + ξ⁴‖u‖²) = ∫ ‖f‖²`. -/
theorem helmholtz_energy_identity {ξ : ℝ} {f u : ℝ → ℂ}
    (hu : IsInH2Interval u) (hu0 : u (-1) = 0) (hu1 : u 1 = 0)
    (heq : ∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
      -deriv (deriv u) y + (ξ : ℂ) ^ 2 * u y = f y) :
    ∫ y in (-1 : ℝ)..1,
      (‖deriv (deriv u) y‖ ^ 2 + 2 * ξ ^ 2 * ‖deriv u y‖ ^ 2 + ξ ^ 4 * ‖u y‖ ^ 2) =
      ∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2 := by
  have hz : TauCeti.IsInH1ZeroInterval (-1) 1 u :=
    TauCeti.isInH1ZeroInterval_iff.2 ⟨hu.1, hu0, hu1⟩
  have h1 : IntervalIntegrable (fun y ↦ ‖deriv (deriv u) y‖ ^ 2) volume (-1) 1 :=
    integrable_norm_sq_of_isInL2 hu.isInL2Interval_deriv2
  have h2 : IntervalIntegrable (fun y ↦ ‖deriv u y‖ ^ 2) volume (-1) 1 :=
    integrable_norm_sq_of_isInL2 (TauCeti.isInL2Interval_iff.2 hu.1.memLp_deriv)
  have h3 : IntervalIntegrable (fun y ↦ ‖u y‖ ^ 2) volume (-1) 1 :=
    integrable_norm_sq_of_isInL2 hu.1.isInL2Interval
  have hid : ∫ y in (-1 : ℝ)..1, ((‖f y‖ ^ 2 : ℝ) : ℂ) =
      ∫ y in (-1 : ℝ)..1, ((((‖deriv (deriv u) y‖ ^ 2 + 2 * ξ ^ 2 * ‖deriv u y‖ ^ 2 +
        ξ ^ 4 * ‖u y‖ ^ 2) : ℝ) : ℂ)) := by
    have hL : ∫ y in (-1 : ℝ)..1, ((‖f y‖ ^ 2 : ℝ) : ℂ) =
        ∫ y in (-1 : ℝ)..1, (-deriv (deriv u) y + (ξ : ℂ) ^ 2 * u y) *
          star (-deriv (deriv u) y + (ξ : ℂ) ^ 2 * u y) := by
      refine intervalIntegral_congr_ae_Ioo ?_
      filter_upwards [heq] with y hy
      rw [hy, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [hL]
    have hexp : (fun y ↦ (-deriv (deriv u) y + (ξ : ℂ) ^ 2 * u y) *
          star (-deriv (deriv u) y + (ξ : ℂ) ^ 2 * u y)) =
        fun y ↦ ((‖deriv (deriv u) y‖ ^ 2 : ℝ) : ℂ) +
          ((ξ ^ 4 * ‖u y‖ ^ 2 : ℝ) : ℂ) -
          (ξ : ℂ) ^ 2 * (deriv (deriv u) y * star (u y) + u y * star (deriv (deriv u) y)) := by
      ext y
      have hdd : deriv (deriv u) y * (starRingEnd ℂ) (deriv (deriv u) y) =
          ((‖deriv (deriv u) y‖ : ℂ) ^ 2) := by
        rw [Complex.mul_conj']
      have huu : u y * (starRingEnd ℂ) (u y) = ((‖u y‖ : ℂ) ^ 2) := by
        rw [Complex.mul_conj']
      simp only [star_add, star_neg, star_mul', Complex.star_def, map_pow, Complex.conj_ofReal,
        Complex.ofReal_mul, Complex.ofReal_pow]
      linear_combination hdd + ((ξ : ℂ) ^ 4) * huu
    have hibp1 := integral_deriv2_mul_star_of_h1Zero hu hz
    have hibp2 : ∫ y in (-1 : ℝ)..1, u y * star (deriv (deriv u) y) =
        -∫ y in (-1 : ℝ)..1, deriv u y * star (deriv u y) := by
      have h := congrArg star hibp1
      rw [← intervalIntegral_star_eq, star_neg, ← intervalIntegral_star_eq] at h
      have hL' : ∫ y in (-1 : ℝ)..1, u y * star (deriv (deriv u) y) =
          ∫ y in (-1 : ℝ)..1, star (deriv (deriv u) y * star (u y)) :=
        intervalIntegral_congr_Ioo fun y _ ↦ by rw [star_mul', star_star, mul_comm]
      have hR' : ∫ y in (-1 : ℝ)..1, star (deriv u y * star (deriv u y)) =
          ∫ y in (-1 : ℝ)..1, deriv u y * star (deriv u y) :=
        intervalIntegral_congr_Ioo fun y _ ↦ by rw [star_mul', star_star, mul_comm]
      rw [hL', h, hR']
    have hae_d : ∫ y in (-1 : ℝ)..1, deriv u y * star (deriv u y) =
        ((∫ y in (-1 : ℝ)..1, ‖deriv u y‖ ^ 2 : ℝ) : ℂ) := by
      have heq' : (fun y ↦ deriv u y * star (deriv u y)) = fun y ↦ ((‖deriv u y‖ ^ 2 : ℝ) : ℂ) :=
        funext fun y ↦ by rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [heq', intervalIntegral.integral_ofReal]
    have i1 : IntervalIntegrable (fun y ↦ ((‖deriv (deriv u) y‖ ^ 2 : ℝ) : ℂ)) volume (-1) 1 :=
      ⟨h1.1.ofReal, h1.2.ofReal⟩
    have i2 : IntervalIntegrable (fun y ↦ ((ξ ^ 4 * ‖u y‖ ^ 2 : ℝ) : ℂ)) volume (-1) 1 :=
      ⟨(h3.1.const_mul _).ofReal, (h3.2.const_mul _).ofReal⟩
    have i3 := intervalIntegrable_mul_of_isInL2 hu.isInL2Interval_deriv2 hu.1.isInL2Interval.star
    have i4 := intervalIntegrable_mul_of_isInL2 hu.1.isInL2Interval hu.isInL2Interval_deriv2.star
    rw [hexp, intervalIntegral.integral_sub (i1.add i2) ((i3.add i4).const_mul _),
      intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add i3 i4, hibp1, hibp2, hae_d]
    have hre_rhs : ∫ y in (-1 : ℝ)..1, ((((‖deriv (deriv u) y‖ ^ 2 + 2 * ξ ^ 2 * ‖deriv u y‖ ^ 2 +
        ξ ^ 4 * ‖u y‖ ^ 2) : ℝ) : ℂ)) =
        ((∫ y in (-1 : ℝ)..1, ‖deriv (deriv u) y‖ ^ 2 : ℝ) : ℂ) +
        (2 * (ξ : ℂ) ^ 2 * ((∫ y in (-1 : ℝ)..1, ‖deriv u y‖ ^ 2 : ℝ) : ℂ) +
          (ξ : ℂ) ^ 4 * ((∫ y in (-1 : ℝ)..1, ‖u y‖ ^ 2 : ℝ) : ℂ)) := by
      rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_add (h1.add (h2.const_mul _))
        (h3.const_mul _), intervalIntegral.integral_add h1 (h2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
      ring
    rw [hre_rhs, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_const_mul]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal] at hid
  exact (Complex.ofReal_injective hid).symm

/-- Uniqueness on `[-1, 1]` of `H² ∩ H¹₀` solutions to `-u'' + ξ² u = f`. -/
theorem helmholtz_unique_on_Icc (ξ : ℝ) {f u₁ u₂ : ℝ → ℂ}
    (hu₁ : IsInH2Interval u₁) (hu₁0 : u₁ (-1) = 0) (hu₁1 : u₁ 1 = 0)
    (hu₂ : IsInH2Interval u₂) (hu₂0 : u₂ (-1) = 0) (hu₂1 : u₂ 1 = 0)
    (heq₁ : ∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
      -deriv (deriv u₁) y + (ξ : ℂ) ^ 2 * u₁ y = f y)
    (heq₂ : ∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
      -deriv (deriv u₂) y + (ξ : ℂ) ^ 2 * u₂ y = f y) :
    EqOn u₁ u₂ (Set.Icc (-1 : ℝ) 1) := by
  have hd : IsInH2Interval (u₁ - u₂) := hu₁.sub hu₂
  have hz : TauCeti.IsInH1ZeroInterval (-1) 1 (u₁ - u₂) :=
    TauCeti.isInH1ZeroInterval_iff.2 ⟨hd.1, by simp [hu₁0, hu₂0], by simp [hu₁1, hu₂1]⟩
  have hdiff_ae : ∀ᵐ y ∂(volume.restrict O1),
      -deriv (deriv (u₁ - u₂)) y + (ξ : ℂ) ^ 2 * (u₁ - u₂) y = 0 := by
    filter_upwards [deriv2_sub_ae_of_isInH2 hu₁ hu₂, heq₁, heq₂] with y hy hy1 hy2
    rw [hy, Pi.sub_apply, Pi.sub_apply]
    linear_combination hy1 - hy2
  have hen := helmholtz_energy_identity hd (by simp [hu₁0, hu₂0]) (by simp [hu₁1, hu₂1]) hdiff_ae
  simp only [norm_zero, zero_pow two_ne_zero, intervalIntegral.integral_zero] at hen
  have h1 := integrable_norm_sq_of_isInL2 hd.isInL2Interval_deriv2
  have h2 := integrable_norm_sq_of_isInL2 (TauCeti.isInL2Interval_iff.2 hd.1.memLp_deriv)
  have h3 := integrable_norm_sq_of_isInL2 hd.1.isInL2Interval
  rw [intervalIntegral.integral_add (h1.add (h2.const_mul _)) (h3.const_mul _),
    intervalIntegral.integral_add h1 (h2.const_mul _), intervalIntegral.integral_const_mul] at hen
  have hi1 : 0 ≤ ∫ y in (-1 : ℝ)..1, ‖deriv (deriv (u₁ - u₂)) y‖ ^ 2 :=
    intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _
  have hi2 : 0 ≤ 2 * ξ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖deriv (u₁ - u₂) y‖ ^ 2 :=
    mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _)
  have hi3 : 0 ≤ ∫ y in (-1 : ℝ)..1, ξ ^ 4 * ‖(u₁ - u₂) y‖ ^ 2 :=
    intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ by positivity
  have hd2_zero : ∫ y in (-1 : ℝ)..1, ‖deriv (deriv (u₁ - u₂)) y‖ ^ 2 = 0 := by linarith
  have hnorm_zero : ∫ y in (-1 : ℝ)..1, ‖deriv (u₁ - u₂) y‖ ^ 2 = 0 := by
    have hto0 : toL2O1 hd.isInL2Interval_deriv2 = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff, toL2O1_norm_sq, hd2_zero]
    have hd2_ae : deriv (deriv (u₁ - u₂)) =ᵐ[volume.restrict O1] 0 := by
      filter_upwards [toL2O1_coeFn hd.isInL2Interval_deriv2,
        MeasureTheory.Lp.coeFn_zero ℂ 2 (volume.restrict O1)] with y hy1 hy2
      rw [← hy1, hto0, hy2]
    have hdw_ae : deriv (derivWithin (u₁ - u₂) I1) =ᵐ[volume.restrict O1] 0 := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hd2_ae ⊢
      filter_upwards [hd2_ae] with y hy hyO
      rw [deriv_derivWithin_I1_eq_deriv2_of_mem hyO]
      exact hy hyO
    have hconst : ∀ y ∈ I1, derivWithin (u₁ - u₂) I1 y = derivWithin (u₁ - u₂) I1 (-1) := by
      intro y hy
      have hint := hd.2.integral_deriv_eq_sub ⟨le_rfl, neg_one_le_one⟩ hy
      have hi0 : ∫ t in (-1 : ℝ)..y, deriv (derivWithin (u₁ - u₂) I1) t = 0 := by
        rw [intervalIntegral.integral_of_le hy.1, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have hae' : deriv (derivWithin (u₁ - u₂) I1) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) y)] 0 :=
          ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hy.2) hdw_ae
        rw [integral_congr_ae hae']
        exact MeasureTheory.integral_zero _ _
      rw [hi0, eq_comm, sub_eq_zero] at hint
      exact hint
    have h0_int : ∫ y in (-1 : ℝ)..1, deriv (u₁ - u₂) y = 0 := by
      rw [hd.1.integral_deriv_eq_sub ⟨le_rfl, neg_one_le_one⟩ ⟨neg_one_le_one, le_rfl⟩,
        hz.right_eq_zero, hz.left_eq_zero, sub_self]
    have hconst0 : derivWithin (u₁ - u₂) I1 (-1) = 0 := by
      have hae : deriv (u₁ - u₂) =ᵐ[volume.restrict O1] fun _ ↦ derivWithin (u₁ - u₂) I1 (-1) := by
        rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
        exact Eventually.of_forall fun y hy ↦ by
          rw [← derivWithin_I1_eq_deriv_of_mem hy, hconst y (Ioo_subset_Icc_self hy)]
      rw [intervalIntegral_congr_ae_Ioo hae, intervalIntegral.integral_const,
        show (1 - (-1 : ℝ)) • derivWithin (u₁ - u₂) I1 (-1) =
          (2 : ℂ) * derivWithin (u₁ - u₂) I1 (-1) from by rw [Complex.real_smul]; norm_num]
        at h0_int
      exact (mul_eq_zero.1 h0_int).resolve_left (by norm_num)
    have hae0 : deriv (u₁ - u₂) =ᵐ[volume.restrict O1] 0 := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun y hy ↦ by
        rw [← derivWithin_I1_eq_deriv_of_mem hy, hconst y (Ioo_subset_Icc_self hy), hconst0]; rfl
    rw [intervalIntegral_congr_ae_Ioo (by
      filter_upwards [hae0] with y hy; rw [hy, Pi.zero_apply, norm_zero, zero_pow two_ne_zero])]
    exact intervalIntegral.integral_zero
  intro y hy
  have hle := norm_sq_le_half_integral_deriv_sq_of_h1Zero hz hy
  rw [hnorm_zero, mul_zero] at hle
  have hny : ‖u₁ y - u₂ y‖ = 0 := by
    have hle' : ‖u₁ y - u₂ y‖ ^ 2 ≤ 0 := hle
    nlinarith [norm_nonneg (u₁ y - u₂ y)]
  exact sub_eq_zero.1 (norm_eq_zero.1 hny)

/-- Existence and uniqueness on `[-1, 1]` of the 1D complex Dirichlet Helmholtz problem
`-u'' + ξ² u = f` on `(-1, 1)`, `u(-1) = u(1) = 0`, with weighted energy bound
`∫ (‖u''‖² + 2ξ²‖u'‖² + ξ⁴‖u‖²) = ∫ ‖f‖²`. -/
theorem existsUnique_helmholtz_dirichlet (ξ : ℝ) {f : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    ∃ u : ℝ → ℂ, IsInH2Interval u ∧ u (-1) = 0 ∧ u 1 = 0 ∧
      (∀ y, y ∉ Set.Icc (-1 : ℝ) 1 → u y = 0) ∧
      (∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
        -deriv (deriv u) y + (ξ : ℂ) ^ 2 * u y = f y) ∧
      ∫ y in (-1 : ℝ)..1,
        (‖deriv (deriv u) y‖ ^ 2 + 2 * ξ ^ 2 * ‖deriv u y‖ ^ 2 + ξ ^ 4 * ‖u y‖ ^ 2) =
        ∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2 ∧
      (∀ u' : ℝ → ℂ, IsInH2Interval u' → u' (-1) = 0 → u' 1 = 0 →
        (∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
          -deriv (deriv u') y + (ξ : ℂ) ^ 2 * u' y = f y) →
        EqOn u' u (Set.Icc (-1 : ℝ) 1)) := by
  let ℓ : H1ZeroComplex →L[ℂ] ℂ := l2ToHMinusOne f hf
  obtain ⟨u, hu, _⟩ := weak_helmholtz_existsUnique ξ ℓ
  let g : ℝ → ℂ := fun y ↦ (ξ : ℂ) ^ 2 * u.1 y - f y
  have hg_l2 : TauCeti.IsInL2Interval (-1) 1 g :=
    (u.2.isInH1Interval.isInL2Interval.const_smul ((ξ : ℂ) ^ 2)).sub hf
  have hweak_ibp : ∀ v : H1ZeroComplex,
      ∫ y in (-1 : ℝ)..1, (deriv u.1 y - prim g y) * deriv v.1 y = 0 := by
    intro v
    let vs := h1ZeroStar v
    have htest := hu vs
    have hprim_ibp : ∫ y in (-1 : ℝ)..1, prim g y * deriv v.1 y =
        -∫ y in (-1 : ℝ)..1, g y * v.1 y := by
      obtain ⟨hp_h1, hp_deriv⟩ := prim_isInH1 hg_l2
      have hibp := TauCeti.integral_deriv_mul_star_add_mul_deriv_star neg_one_le_one
        hp_h1 vs.2.isInH1Interval
      have hbdy : prim g 1 * star (vs.1 1) - prim g (-1) * star (vs.1 (-1)) = 0 := by
        rw [vs.2.right_eq_zero, vs.2.left_eq_zero]; simp
      rw [hbdy] at hibp
      have hae1 : (fun y ↦ deriv (prim g) y * star (vs.1 y)) =ᵐ[volume.restrict O1]
          fun y ↦ g y * v.1 y := by
        filter_upwards [hp_deriv] with y hy
        change _ * star (star (v.1 y)) = _; rw [star_star, hy]
      have hae2 : (fun y ↦ prim g y * star (deriv vs.1 y)) =ᵐ[volume.restrict O1]
          fun y ↦ prim g y * deriv v.1 y := by
        filter_upwards [deriv_h1ZeroStar_ae v] with y hy
        change _ * star (deriv (h1ZeroStar v).1 y) = _; rw [hy, star_star]
      rw [intervalIntegral_congr_ae_Ioo hae1, intervalIntegral_congr_ae_Ioo hae2] at hibp
      linear_combination hibp
    have htest' : (∫ y in (-1 : ℝ)..1, deriv u.1 y * deriv v.1 y) +
        ∫ y in (-1 : ℝ)..1, g y * v.1 y = 0 := by
      have hae_lhs : (fun y ↦ deriv u.1 y * star (deriv vs.1 y) +
            (ξ : ℂ) ^ 2 * (u.1 y * star (vs.1 y))) =ᵐ[volume.restrict O1]
          fun y ↦ deriv u.1 y * deriv v.1 y + (ξ : ℂ) ^ 2 * (u.1 y * v.1 y) := by
        filter_upwards [deriv_h1ZeroStar_ae v] with y hy
        change deriv u.1 y * star (deriv (h1ZeroStar v).1 y) +
            (ξ : ℂ) ^ 2 * (u.1 y * star (star (v.1 y))) = _
        rw [hy, star_star, star_star]
      have hae_rhs : ℓ (h1ZeroStar vs) = ∫ y in (-1 : ℝ)..1, f y * v.1 y := by
        rw [show vs = h1ZeroStar v from rfl, h1ZeroStar_h1ZeroStar]; rfl
      rw [intervalIntegral_congr_ae_Ioo hae_lhs, hae_rhs] at htest
      have hi1 := intervalIntegrable_mul_of_isInL2
        (TauCeti.isInL2Interval_iff.2 u.2.isInH1Interval.memLp_deriv)
        (TauCeti.isInL2Interval_iff.2 v.2.isInH1Interval.memLp_deriv)
      have hi2 := (intervalIntegrable_mul_of_isInL2 u.2.isInH1Interval.isInL2Interval
        v.2.isInH1Interval.isInL2Interval).const_mul ((ξ : ℂ) ^ 2)
      have hi3 := intervalIntegrable_mul_of_isInL2 hf v.2.isInH1Interval.isInL2Interval
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul] at htest
      have hgm : (fun y ↦ g y * v.1 y) = fun y ↦ (ξ : ℂ) ^ 2 * (u.1 y * v.1 y) - f y * v.1 y :=
        funext fun _ ↦ by simp only [g]; ring
      rw [hgm, intervalIntegral.integral_sub hi2 hi3, intervalIntegral.integral_const_mul]
      linear_combination htest
    have hi_sub : (fun y ↦ (deriv u.1 y - prim g y) * deriv v.1 y) =
        fun y ↦ deriv u.1 y * deriv v.1 y - prim g y * deriv v.1 y := funext fun _ ↦ by ring
    rw [hi_sub, intervalIntegral.integral_sub
      (intervalIntegrable_mul_of_isInL2
        (TauCeti.isInL2Interval_iff.2 u.2.isInH1Interval.memLp_deriv)
        (TauCeti.isInL2Interval_iff.2 v.2.isInH1Interval.memLp_deriv))
      (intervalIntegrable_mul_of_isInL2 (prim_isInH1 hg_l2).1.isInL2Interval
        (TauCeti.isInL2Interval_iff.2 v.2.isInH1Interval.memLp_deriv)),
      hprim_ibp]
    linear_combination htest'
  have hW_l2 : TauCeti.IsInL2Interval (-1) 1 (fun y ↦ deriv u.1 y - prim g y) :=
    (TauCeti.isInL2Interval_iff.2 u.2.isInH1Interval.memLp_deriv).sub
      (prim_isInH1 hg_l2).1.isInL2Interval
  obtain ⟨c, hc⟩ := ae_eq_const_of_orthogonal_h1Zero hW_l2 hweak_ibp
  let w : ℝ → ℂ := fun y ↦ prim g y + c
  have hw_h1 : TauCeti.IsInH1Interval (-1) 1 w :=
    (prim_isInH1 hg_l2).1.add (TauCeti.isInH1Interval_const (-1) 1 c)
  have hw_ae : w =ᵐ[volume.restrict O1] deriv u.1 := by
    filter_upwards [hc] with y hy
    change prim g y + c = deriv u.1 y
    have hy' : deriv u.1 y - prim g y = c := hy
    linear_combination -hy'
  obtain ⟨hu2, heq_w⟩ := isInH2Interval_of_deriv_ae_eq u.2.isInH1Interval hw_h1 hw_ae
  have hd2_ae : deriv (deriv u.1) =ᵐ[volume.restrict O1] g := by
    have hloc : deriv (derivWithin u.1 I1) =ᵐ[volume.restrict O1] deriv w := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
        Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
          heq_w (Ioo_subset_Icc_self ht)
    have hdw_ae : deriv w =ᵐ[volume.restrict O1] deriv (prim g) := by
      have hc0 : TauCeti.IsInH1Interval (-1) 1 (fun _ : ℝ ↦ c) :=
        TauCeti.isInH1Interval_const (-1) 1 c
      filter_upwards [deriv_add_ae_of_isInH1 (prim_isInH1 hg_l2).1 hc0] with y hy
      rw [show w = prim g + fun _ ↦ c from rfl, hy, Pi.add_apply, deriv_const, add_zero]
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hloc hdw_ae ⊢
    filter_upwards [hloc, hdw_ae, (ae_restrict_iff' measurableSet_Ioo).1 (prim_isInH1 hg_l2).2]
      with y hy1 hy2 hy3 hyO
    rw [← deriv_derivWithin_I1_eq_deriv2_of_mem hyO, hy1 hyO, hy2 hyO, hy3 hyO]
  have hpde : ∀ᵐ y ∂(volume.restrict O1), -deriv (deriv u.1) y + (ξ : ℂ) ^ 2 * u.1 y = f y := by
    filter_upwards [hd2_ae] with y hy
    rw [hy]; simp only [g]; ring
  exact ⟨u.1, hu2, u.2.left_eq_zero, u.2.right_eq_zero, u.3, hpde,
    helmholtz_energy_identity hu2 u.2.left_eq_zero u.2.right_eq_zero hpde,
    fun u' hu' hu'0 hu'1 hpde' ↦
      helmholtz_unique_on_Icc ξ hu' hu'0 hu'1 hu2 u.2.left_eq_zero u.2.right_eq_zero hpde' hpde⟩

end Helmholtz

/-! ### 1D Clamped Biharmonic Solver -/

section Biharmonic

private noncomputable def biharmonicMap (ξ : ℝ) :
    H2ZeroComplex →L[ℂ] WithLp 2 (L2O1 × WithLp 2 (L2O1 × L2O1)) :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦ WithLp.toLp 2
         (h2ZeroToL2 u,
          WithLp.toLp 2
            (((Real.sqrt 2 * ξ : ℝ) : ℂ) •
               toL2O1 (TauCeti.isInL2Interval_iff.2 u.2.isInH2Interval.isInH1Interval.memLp_deriv),
             (ξ ^ 2 : ℂ) • toL2O1 u.2.isInH2Interval.isInH1Interval.isInL2Interval))
       map_add' := fun u v ↦ by
         have hd := toL2O1_add_of_ae
           (TauCeti.isInL2Interval_iff.2 u.2.isInH2Interval.isInH1Interval.memLp_deriv)
           (TauCeti.isInL2Interval_iff.2 v.2.isInH2Interval.isInH1Interval.memLp_deriv)
           (TauCeti.isInL2Interval_iff.2 (u + v).2.isInH2Interval.isInH1Interval.memLp_deriv)
           (deriv_add_ae_of_isInH1 u.2.isInH2Interval.isInH1Interval
             v.2.isInH2Interval.isInH1Interval)
         have h0 := toL2O1_add_of_ae u.2.isInH2Interval.isInH1Interval.isInL2Interval
           v.2.isInH2Interval.isInH1Interval.isInL2Interval
           (u + v).2.isInH2Interval.isInH1Interval.isInL2Interval (EventuallyEq.of_eq rfl)
         apply (WithLp.equiv 2 (L2O1 × WithLp 2 (L2O1 × L2O1))).injective
         refine Prod.ext (map_add h2ZeroToL2 u v) ?_
         apply (WithLp.equiv 2 (L2O1 × L2O1)).injective
         exact Prod.ext (by rw [hd, smul_add]; rfl) (by rw [h0, smul_add]; rfl)
       map_smul' := fun c u ↦ by
         have hd := toL2O1_smul_of_ae c
           (TauCeti.isInL2Interval_iff.2 u.2.isInH2Interval.isInH1Interval.memLp_deriv)
           (TauCeti.isInL2Interval_iff.2 (c • u).2.isInH2Interval.isInH1Interval.memLp_deriv)
           (deriv_smul_ae_of_isInH1 u.2.isInH2Interval.isInH1Interval c)
         have h0 := toL2O1_smul_of_ae c u.2.isInH2Interval.isInH1Interval.isInL2Interval
           (c • u).2.isInH2Interval.isInH1Interval.isInL2Interval (EventuallyEq.of_eq rfl)
         apply (WithLp.equiv 2 (L2O1 × WithLp 2 (L2O1 × L2O1))).injective
         refine Prod.ext (map_smul h2ZeroToL2 c u) ?_
         apply (WithLp.equiv 2 (L2O1 × L2O1)).injective
         exact Prod.ext (by rw [hd, smul_comm]; rfl) (by rw [h0, smul_comm]; rfl) } :
      H2ZeroComplex →ₗ[ℂ] WithLp 2 (L2O1 × WithLp 2 (L2O1 × L2O1)))
    (Real.sqrt (1 + 2 * ξ ^ 2 + ξ ^ 4)) fun u ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
        mul_pow, Real.sq_sqrt (by positivity), WithLp.prod_norm_sq_eq_of_L2,
        WithLp.prod_norm_sq_eq_of_L2]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.toLp_fst, WithLp.toLp_snd]
      rw [show ‖h2ZeroToL2 u‖ ^ 2 = ‖u‖ ^ 2 from rfl, norm_smul, norm_smul,
        Complex.norm_real, Complex.norm_pow, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
        show (|ξ| ^ 2) ^ 2 = ξ ^ 4 from by rw [sq_abs]; ring,
        mul_pow, Real.sq_sqrt (by norm_num), toL2O1_norm_sq, toL2O1_norm_sq,
        h2ZeroComplex_norm_sq_apply]
      have hd1 := integral_deriv_sq_le_integral_deriv2_sq_of_h2Zero u.2
      have hd0 := integral_norm_sq_le_integral_deriv2_sq_of_h2Zero u.2
      nlinarith [sq_nonneg ξ, sq_nonneg (ξ ^ 2)]

private lemma biharmonicMap_coercive (ξ : ℝ) (u : H2ZeroComplex) :
    ‖u‖ ≤ ‖biharmonicMap ξ u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  exact le_add_of_le_of_nonneg (le_of_eq rfl) (sq_nonneg _)

private lemma biharmonicMap_inner (ξ : ℝ) (u v : H2ZeroComplex) :
    ⟪biharmonicMap ξ u, biharmonicMap ξ v⟫_ℂ =
      ∫ y in (-1 : ℝ)..1,
        (star (deriv (deriv u.1) y) * deriv (deriv v.1) y +
          2 * (ξ : ℂ) ^ 2 * (star (deriv u.1 y) * deriv v.1 y) +
          (ξ : ℂ) ^ 4 * (star (u.1 y) * v.1 y)) := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  dsimp only [biharmonicMap, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.toLp_fst, WithLp.toLp_snd]
  have hfst : ⟪h2ZeroToL2 u, h2ZeroToL2 v⟫_ℂ =
      ∫ y in (-1 : ℝ)..1, star (deriv (deriv u.1) y) * deriv (deriv v.1) y :=
    toL2O1_inner u.2.isInH2Interval.isInL2Interval_deriv2 v.2.isInH2Interval.isInL2Interval_deriv2
  have hsnd1 : ⟪((Real.sqrt 2 * ξ : ℝ) : ℂ) •
        toL2O1 (TauCeti.isInL2Interval_iff.2 u.2.isInH2Interval.isInH1Interval.memLp_deriv),
      ((Real.sqrt 2 * ξ : ℝ) : ℂ) •
        toL2O1 (TauCeti.isInL2Interval_iff.2 v.2.isInH2Interval.isInH1Interval.memLp_deriv)⟫_ℂ =
      ∫ y in (-1 : ℝ)..1, 2 * (ξ : ℂ) ^ 2 * (star (deriv u.1 y) * deriv v.1 y) := by
    rw [inner_smul_left, inner_smul_right, toL2O1_inner, starRingEnd_apply, Complex.star_def,
      Complex.conj_ofReal, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    congr 1; ext y
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    simp only [Complex.ofReal_mul]
    calc ((Real.sqrt 2 : ℂ) * ξ) * (((Real.sqrt 2 : ℂ) * ξ) * (star (deriv u.1 y) * deriv v.1 y))
        = ((Real.sqrt 2 : ℂ) ^ 2) * (ξ : ℂ) ^ 2 * (star (deriv u.1 y) * deriv v.1 y) := by ring
      _ = 2 * (ξ : ℂ) ^ 2 * (star (deriv u.1 y) * deriv v.1 y) := by rw [hs2]
  have hsnd2 : ⟪(ξ ^ 2 : ℂ) • toL2O1 u.2.isInH2Interval.isInH1Interval.isInL2Interval,
      (ξ ^ 2 : ℂ) • toL2O1 v.2.isInH2Interval.isInH1Interval.isInL2Interval⟫_ℂ =
      ∫ y in (-1 : ℝ)..1, (ξ : ℂ) ^ 4 * (star (u.1 y) * v.1 y) := by
    rw [inner_smul_left, inner_smul_right, toL2O1_inner, starRingEnd_apply, Complex.star_def,
      ← Complex.ofReal_pow, Complex.conj_ofReal, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, Complex.ofReal_pow]
    congr 1; ext y; ring
  have i1 := intervalIntegrable_mul_of_isInL2 u.2.isInH2Interval.isInL2Interval_deriv2.star
    v.2.isInH2Interval.isInL2Interval_deriv2
  have i2 := (intervalIntegrable_mul_of_isInL2
    (TauCeti.isInL2Interval_iff.2 u.2.isInH2Interval.isInH1Interval.memLp_deriv).star
    (TauCeti.isInL2Interval_iff.2 v.2.isInH2Interval.isInH1Interval.memLp_deriv)).const_mul
      (2 * (ξ : ℂ) ^ 2)
  have i3 := (intervalIntegrable_mul_of_isInL2 u.2.isInH2Interval.isInH1Interval.isInL2Interval.star
    v.2.isInH2Interval.isInH1Interval.isInL2Interval).const_mul ((ξ : ℂ) ^ 4)
  rw [hfst, hsnd1, hsnd2, ← intervalIntegral.integral_add i2 i3,
    ← intervalIntegral.integral_add i1 (i2.add i3)]
  refine intervalIntegral_congr_Ioo fun y _ ↦ ?_; ring

private lemma weak_biharmonic_bilinear_existsUnique (ξ : ℝ) (h : HMinusOneComplex) :
    ∃! φ : H2ZeroComplex, ∀ v : H2ZeroComplex,
      ∫ y in (-1 : ℝ)..1,
          (deriv (deriv φ.1) y * deriv (deriv v.1) y +
            2 * (ξ : ℂ) ^ 2 * (deriv φ.1 y * deriv v.1 y) +
            (ξ : ℂ) ^ 4 * (φ.1 y * v.1 y)) =
        h (h2ZeroToH1ZeroL v) := by
  let ℓ' : H2ZeroComplex →L[ℂ] ℂ :=
    { toFun := fun v ↦ star (h (h2ZeroToH1ZeroL (h2ZeroStar v)))
      map_add' := fun u v ↦ by
        have hadd : h2ZeroStar (u + v) = h2ZeroStar u + h2ZeroStar v := by
          ext y; change star (u.1 y + v.1 y) = star (u.1 y) + star (v.1 y); rw [star_add]
        rw [hadd, map_add, map_add, star_add]
      map_smul' := fun c u ↦ by
        have hsm : h2ZeroStar (c • u) = star c • h2ZeroStar u := by
          ext y; change star (c * u.1 y) = star c * star (u.1 y); rw [star_mul']
        rw [hsm, map_smul, map_smul, smul_eq_mul, star_mul', star_star, RingHom.id_apply,
          smul_eq_mul]
      cont := by
        have hc : Continuous (fun v : H2ZeroComplex ↦ h2ZeroStar v) := by
          refine (Isometry.of_dist_eq fun u v ↦ ?_).continuous
          rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
            h2ZeroComplex_norm_sq_apply, h2ZeroComplex_norm_sq_apply]
          have hsub : h2ZeroStar u - h2ZeroStar v = h2ZeroStar (u - v) := by
            ext y; change star (u.1 y) - star (v.1 y) = star (u.1 y - v.1 y); rw [star_sub]
          rw [hsub]
          refine intervalIntegral_congr_ae_Ioo ?_
          filter_upwards [deriv2_h2ZeroStar_ae (u - v)] with y hy
          rw [hy, norm_star]
        exact continuous_star.comp (h.continuous.comp (h2ZeroToH1ZeroL.continuous.comp hc)) }
  obtain ⟨φ, hφ, hφ_uniq⟩ := existsUnique_riesz_of_coercive_map (biharmonicMap ξ)
    (biharmonicMap_coercive ξ) ℓ'
  refine ⟨φ, fun v ↦ ?_, fun ψ hψ ↦ hφ_uniq ψ fun v ↦ ?_⟩
  · have h1 := congrArg star (hφ (h2ZeroStar v))
    have hℓv : star (ℓ' (h2ZeroStar v)) = h (h2ZeroToH1ZeroL v) := by
      change star (star (h (h2ZeroToH1ZeroL (h2ZeroStar (h2ZeroStar v))))) = _
      rw [star_star, h2ZeroStar_h2ZeroStar]
    rw [biharmonicMap_inner, hℓv, ← intervalIntegral_star_eq] at h1
    rw [← h1]
    refine intervalIntegral_congr_ae_Ioo ?_
    filter_upwards [deriv2_h2ZeroStar_ae v,
      deriv_star_ae_of_isInH1 v.2.isInH2Interval.isInH1Interval] with y hy2 hy1
    have hy1' : deriv (h2ZeroStar v).1 y = star (deriv v.1 y) := hy1
    have hval : (h2ZeroStar v).1 y = star (v.1 y) := rfl
    rw [hy2, hy1', hval]
    simp only [star_add, star_mul', map_pow, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj, star_ofNat]
  · have h1 : ∫ y in (-1 : ℝ)..1, star (deriv (deriv ψ.1) y * deriv (deriv (h2ZeroStar v).1) y +
        2 * (ξ : ℂ) ^ 2 * (deriv ψ.1 y * deriv (h2ZeroStar v).1 y) +
        (ξ : ℂ) ^ 4 * (ψ.1 y * (h2ZeroStar v).1 y)) = ℓ' v := by
      rw [intervalIntegral_star_eq, hψ (h2ZeroStar v)]; rfl
    rw [biharmonicMap_inner, ← h1]
    refine intervalIntegral_congr_ae_Ioo ?_
    filter_upwards [deriv2_h2ZeroStar_ae v,
      deriv_star_ae_of_isInH1 v.2.isInH2Interval.isInH1Interval] with y hy2 hy1
    have hy1' : deriv (h2ZeroStar v).1 y = star (deriv v.1 y) := hy1
    have hval : (h2ZeroStar v).1 y = star (v.1 y) := rfl
    rw [hy2, hy1', hval]
    simp only [star_add, star_mul', map_pow, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj, star_ofNat]

/-- Clamped biharmonic energy bound in `H⁻¹(-1, 1; ℂ)`:
`∫ (‖φ''‖² + 2ξ²‖φ'‖² + ξ⁴‖φ‖²) ≤ ‖h‖²`. -/
theorem biharmonic_apriori_estimate (ξ : ℝ) (h : HMinusOneComplex) {φ : H2ZeroComplex}
    (hsol : ∀ v : H2ZeroComplex,
      ∫ y in (-1 : ℝ)..1,
          (deriv (deriv φ.1) y * deriv (deriv v.1) y +
            2 * (ξ : ℂ) ^ 2 * (deriv φ.1 y * deriv v.1 y) +
            (ξ : ℂ) ^ 4 * (φ.1 y * v.1 y)) =
        h (h2ZeroToH1ZeroL v)) :
    ∫ y in (-1 : ℝ)..1,
      (‖deriv (deriv φ.1) y‖ ^ 2 + 2 * ξ ^ 2 * ‖deriv φ.1 y‖ ^ 2 + ξ ^ 4 * ‖φ.1 y‖ ^ 2) ≤
      ‖h‖ ^ 2 := by
  have htest := hsol (h2ZeroStar φ)
  have hstar_norm : ‖h2ZeroToH1ZeroL (h2ZeroStar φ)‖ ≤ ‖φ‖ := by
    refine (h2ZeroToH1ZeroL.le_opNorm (h2ZeroStar φ)).trans ?_
    have hop : ‖h2ZeroToH1ZeroL‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    have hn : ‖h2ZeroStar φ‖ = ‖φ‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h2ZeroComplex_norm_sq_apply,
        h2ZeroComplex_norm_sq_apply]
      refine intervalIntegral_congr_ae_Ioo ?_
      filter_upwards [deriv2_h2ZeroStar_ae φ] with y hy
      rw [hy, norm_star]
    nlinarith [norm_nonneg (h2ZeroStar φ)]
  have h1 := integrable_norm_sq_of_isInL2 φ.2.isInH2Interval.isInL2Interval_deriv2
  have h2 := integrable_norm_sq_of_isInL2
    (TauCeti.isInL2Interval_iff.2 φ.2.isInH2Interval.isInH1Interval.memLp_deriv)
  have h3 := integrable_norm_sq_of_isInL2 φ.2.isInH2Interval.isInH1Interval.isInL2Interval
  have hL : ∫ y in (-1 : ℝ)..1,
        (deriv (deriv φ.1) y * deriv (deriv (h2ZeroStar φ).1) y +
          2 * (ξ : ℂ) ^ 2 * (deriv φ.1 y * deriv (h2ZeroStar φ).1 y) +
          (ξ : ℂ) ^ 4 * (φ.1 y * (h2ZeroStar φ).1 y)) =
      ((∫ y in (-1 : ℝ)..1,
        (‖deriv (deriv φ.1) y‖ ^ 2 + 2 * ξ ^ 2 * ‖deriv φ.1 y‖ ^ 2 + ξ ^ 4 * ‖φ.1 y‖ ^ 2) : ℝ) :
        ℂ) := by
    have hae : (fun y ↦ deriv (deriv φ.1) y * deriv (deriv (h2ZeroStar φ).1) y +
          2 * (ξ : ℂ) ^ 2 * (deriv φ.1 y * deriv (h2ZeroStar φ).1 y) +
          (ξ : ℂ) ^ 4 * (φ.1 y * (h2ZeroStar φ).1 y)) =ᵐ[volume.restrict O1]
        fun y ↦ (((‖deriv (deriv φ.1) y‖ ^ 2 + 2 * ξ ^ 2 * ‖deriv φ.1 y‖ ^ 2 +
          ξ ^ 4 * ‖φ.1 y‖ ^ 2) : ℝ) : ℂ) := by
      filter_upwards [deriv2_h2ZeroStar_ae φ,
        deriv_star_ae_of_isInH1 φ.2.isInH2Interval.isInH1Interval] with y hy2 hy1
      have hy1' : deriv (h2ZeroStar φ).1 y = star (deriv φ.1 y) := hy1
      have hval : (h2ZeroStar φ).1 y = star (φ.1 y) := rfl
      rw [hy2, hy1', hval, Complex.star_def, Complex.mul_conj', Complex.mul_conj',
        Complex.mul_conj']
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
    rw [intervalIntegral_congr_ae_Ioo hae, intervalIntegral.integral_ofReal]
  have hnorm_eq : ‖((∫ y in (-1 : ℝ)..1, (‖deriv (deriv φ.1) y‖ ^ 2 +
      2 * ξ ^ 2 * ‖deriv φ.1 y‖ ^ 2 + ξ ^ 4 * ‖φ.1 y‖ ^ 2) : ℝ) : ℂ)‖ =
      ∫ y in (-1 : ℝ)..1,
        (‖deriv (deriv φ.1) y‖ ^ 2 + 2 * ξ ^ 2 * ‖deriv φ.1 y‖ ^ 2 + ξ ^ 4 * ‖φ.1 y‖ ^ 2) := by
    rw [Complex.norm_real, Real.norm_of_nonneg]
    exact intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ by positivity
  have hbd : ∫ y in (-1 : ℝ)..1,
      (‖deriv (deriv φ.1) y‖ ^ 2 + 2 * ξ ^ 2 * ‖deriv φ.1 y‖ ^ 2 + ξ ^ 4 * ‖φ.1 y‖ ^ 2) ≤
      ‖h‖ * ‖φ‖ := by
    rw [← hnorm_eq, ← hL, htest]
    exact (h.le_opNorm _).trans (mul_le_mul_of_nonneg_left hstar_norm (norm_nonneg h))
  have hφ_le : ‖φ‖ ^ 2 ≤ ∫ y in (-1 : ℝ)..1,
      (‖deriv (deriv φ.1) y‖ ^ 2 + 2 * ξ ^ 2 * ‖deriv φ.1 y‖ ^ 2 + ξ ^ 4 * ‖φ.1 y‖ ^ 2) := by
    rw [h2ZeroComplex_norm_sq_apply,
      intervalIntegral.integral_add (h1.add (h2.const_mul _)) (h3.const_mul _),
      intervalIntegral.integral_add h1 (h2.const_mul _)]
    have hi2 : 0 ≤ ∫ y in (-1 : ℝ)..1, 2 * ξ ^ 2 * ‖deriv φ.1 y‖ ^ 2 :=
      intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ by positivity
    have hi3 : 0 ≤ ∫ y in (-1 : ℝ)..1, ξ ^ 4 * ‖φ.1 y‖ ^ 2 :=
      intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ by positivity
    linarith
  nlinarith [norm_nonneg h, norm_nonneg φ, sq_nonneg (‖h‖ - ‖φ‖)]

/-- Frequency-weighted `L²` clamped biharmonic bound for `h = l2ToHMinusOne f hf` and `ξ ≠ 0`:
`∫ (‖φ''‖² + 2ξ²‖φ'‖² + ξ⁴‖φ‖²) ≤ ξ⁻² ∫ ‖f‖²`. -/
theorem biharmonic_apriori_estimate_l2 {ξ : ℝ} (hξ : ξ ≠ 0) {f : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval (-1) 1 f) {φ : H2ZeroComplex}
    (hsol : ∀ v : H2ZeroComplex,
      ∫ y in (-1 : ℝ)..1,
          (deriv (deriv φ.1) y * deriv (deriv v.1) y +
            2 * (ξ : ℂ) ^ 2 * (deriv φ.1 y * deriv v.1 y) +
            (ξ : ℂ) ^ 4 * (φ.1 y * v.1 y)) =
        l2ToHMinusOne f hf (h2ZeroToH1ZeroL v)) :
    ∫ y in (-1 : ℝ)..1,
      (‖deriv (deriv φ.1) y‖ ^ 2 + 2 * ξ ^ 2 * ‖deriv φ.1 y‖ ^ 2 + ξ ^ 4 * ‖φ.1 y‖ ^ 2) ≤
      ξ⁻¹ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2 := by
  have htest := hsol (h2ZeroStar φ)
  have h1 := integrable_norm_sq_of_isInL2 φ.2.isInH2Interval.isInL2Interval_deriv2
  have h2 := integrable_norm_sq_of_isInL2
    (TauCeti.isInL2Interval_iff.2 φ.2.isInH2Interval.isInH1Interval.memLp_deriv)
  have h3 := integrable_norm_sq_of_isInL2 φ.2.isInH2Interval.isInH1Interval.isInL2Interval
  have hL : ∫ y in (-1 : ℝ)..1,
        (deriv (deriv φ.1) y * deriv (deriv (h2ZeroStar φ).1) y +
          2 * (ξ : ℂ) ^ 2 * (deriv φ.1 y * deriv (h2ZeroStar φ).1 y) +
          (ξ : ℂ) ^ 4 * (φ.1 y * (h2ZeroStar φ).1 y)) =
      ((∫ y in (-1 : ℝ)..1,
        (‖deriv (deriv φ.1) y‖ ^ 2 + 2 * ξ ^ 2 * ‖deriv φ.1 y‖ ^ 2 + ξ ^ 4 * ‖φ.1 y‖ ^ 2) : ℝ) :
        ℂ) := by
    have hae : (fun y ↦ deriv (deriv φ.1) y * deriv (deriv (h2ZeroStar φ).1) y +
          2 * (ξ : ℂ) ^ 2 * (deriv φ.1 y * deriv (h2ZeroStar φ).1 y) +
          (ξ : ℂ) ^ 4 * (φ.1 y * (h2ZeroStar φ).1 y)) =ᵐ[volume.restrict O1]
        fun y ↦ (((‖deriv (deriv φ.1) y‖ ^ 2 + 2 * ξ ^ 2 * ‖deriv φ.1 y‖ ^ 2 +
          ξ ^ 4 * ‖φ.1 y‖ ^ 2) : ℝ) : ℂ) := by
      filter_upwards [deriv2_h2ZeroStar_ae φ,
        deriv_star_ae_of_isInH1 φ.2.isInH2Interval.isInH1Interval] with y hy2 hy1
      have hy1' : deriv (h2ZeroStar φ).1 y = star (deriv φ.1 y) := hy1
      have hval : (h2ZeroStar φ).1 y = star (φ.1 y) := rfl
      rw [hy2, hy1', hval, Complex.star_def, Complex.mul_conj', Complex.mul_conj',
        Complex.mul_conj']
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
    rw [intervalIntegral_congr_ae_Ioo hae, intervalIntegral.integral_ofReal]
  have hnorm_eq : ‖((∫ y in (-1 : ℝ)..1, (‖deriv (deriv φ.1) y‖ ^ 2 +
      2 * ξ ^ 2 * ‖deriv φ.1 y‖ ^ 2 + ξ ^ 4 * ‖φ.1 y‖ ^ 2) : ℝ) : ℂ)‖ =
      ∫ y in (-1 : ℝ)..1,
        (‖deriv (deriv φ.1) y‖ ^ 2 + 2 * ξ ^ 2 * ‖deriv φ.1 y‖ ^ 2 + ξ ^ 4 * ‖φ.1 y‖ ^ 2) := by
    rw [Complex.norm_real, Real.norm_of_nonneg]
    exact intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ by positivity
  have hcs := norm_integral_mul_le_l2 hf φ.2.isInH2Interval.isInH1Interval.isInL2Interval.star
  have hrhs_eq : ‖l2ToHMinusOne f hf (h2ZeroToH1ZeroL (h2ZeroStar φ))‖ =
      ‖∫ y in (-1 : ℝ)..1, f y * star (φ.1 y)‖ := rfl
  have hstar_norm : ∫ y in (-1 : ℝ)..1, ‖star (φ.1 y)‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖φ.1 y‖ ^ 2 :=
    intervalIntegral_congr_Ioo fun y _ ↦ by rw [norm_star]
  rw [hstar_norm] at hcs
  set E := ∫ y in (-1 : ℝ)..1,
    (‖deriv (deriv φ.1) y‖ ^ 2 + 2 * ξ ^ 2 * ‖deriv φ.1 y‖ ^ 2 + ξ ^ 4 * ‖φ.1 y‖ ^ 2)
  set F := ∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2
  set U := ∫ y in (-1 : ℝ)..1, ‖φ.1 y‖ ^ 2
  have hE_le : E ≤ Real.sqrt F * Real.sqrt U := by
    rw [← hnorm_eq, ← hL, htest, hrhs_eq]; exact hcs
  have hF_nonneg : 0 ≤ F := intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _
  have hU_nonneg : 0 ≤ U := intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _
  have hE_nonneg : 0 ≤ E := intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ by positivity
  have hsq : E ^ 2 ≤ F * U := by
    have h1' := pow_le_pow_left₀ hE_nonneg hE_le 2
    rw [mul_pow, Real.sq_sqrt hF_nonneg, Real.sq_sqrt hU_nonneg] at h1'
    exact h1'
  have hU_le_E : U ≤ E := by
    have hpoinc := integral_norm_sq_le_integral_deriv2_sq_of_h2Zero φ.2
    have hi2 : 0 ≤ ∫ y in (-1 : ℝ)..1, 2 * ξ ^ 2 * ‖deriv φ.1 y‖ ^ 2 :=
      intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ by positivity
    have hi3 : 0 ≤ ∫ y in (-1 : ℝ)..1, ξ ^ 4 * ‖φ.1 y‖ ^ 2 :=
      intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ by positivity
    rw [show E = ∫ y in (-1 : ℝ)..1, (‖deriv (deriv φ.1) y‖ ^ 2 +
        2 * ξ ^ 2 * ‖deriv φ.1 y‖ ^ 2 + ξ ^ 4 * ‖φ.1 y‖ ^ 2) from rfl,
      intervalIntegral.integral_add (h1.add (h2.const_mul _)) (h3.const_mul _),
      intervalIntegral.integral_add h1 (h2.const_mul _)]
    linarith
  have hξ2_pos : 0 < ξ ^ 2 := sq_pos_of_ne_zero hξ
  rcases eq_or_lt_of_le hE_nonneg with hE0 | hE_pos
  · rw [← hE0]; positivity
  · rcases le_or_gt (ξ ^ 2) 1 with hξ_le | hξ_gt
    · have hEF : E ≤ F := by
        have h1' : E ^ 2 ≤ F * E := hsq.trans (mul_le_mul_of_nonneg_left hU_le_E hF_nonneg)
        nlinarith
      have hinv : 1 ≤ ξ⁻¹ ^ 2 := by
        rw [inv_pow, one_le_inv₀ hξ2_pos]; exact hξ_le
      nlinarith
    · have hξ4U_le_E : ξ ^ 4 * U ≤ E := by
        have hi12 : 0 ≤ ∫ y in (-1 : ℝ)..1,
            (‖deriv (deriv φ.1) y‖ ^ 2 + 2 * ξ ^ 2 * ‖deriv φ.1 y‖ ^ 2) :=
          intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ by positivity
        rw [show E = ∫ y in (-1 : ℝ)..1, (‖deriv (deriv φ.1) y‖ ^ 2 +
            2 * ξ ^ 2 * ‖deriv φ.1 y‖ ^ 2 + ξ ^ 4 * ‖φ.1 y‖ ^ 2) from rfl,
          intervalIntegral.integral_add (h1.add (h2.const_mul _)) (h3.const_mul _),
          intervalIntegral.integral_const_mul]
        linarith
      have hξ4E_le_F : ξ ^ 4 * E ≤ F := by
        have h1' : ξ ^ 4 * E ^ 2 ≤ F * (ξ ^ 4 * U) := by
          calc ξ ^ 4 * E ^ 2 ≤ ξ ^ 4 * (F * U) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = F * (ξ ^ 4 * U) := by ring
        have h2' : ξ ^ 4 * E ^ 2 ≤ F * E :=
          h1'.trans (mul_le_mul_of_nonneg_left hξ4U_le_E hF_nonneg)
        nlinarith
      have hinv : ξ⁻¹ ^ 4 ≤ ξ⁻¹ ^ 2 := by
        rw [inv_pow, inv_pow, inv_le_inv₀ (by positivity) hξ2_pos]
        nlinarith
      have hE_le_4 : E ≤ ξ⁻¹ ^ 4 * F := by
        have hmul := mul_le_mul_of_nonneg_left hξ4E_le_F (by positivity : 0 ≤ ξ⁻¹ ^ 4)
        have hid : ξ⁻¹ ^ 4 * (ξ ^ 4 * E) = E := by field_simp [hξ]
        rwa [hid] at hmul
      exact hE_le_4.trans (mul_le_mul_of_nonneg_right hinv hF_nonneg)

/-- Uniqueness in `H2ZeroComplex` of weak clamped biharmonic solutions. -/
theorem clamped_biharmonic_unique (ξ : ℝ) (h : HMinusOneComplex) {φ₁ φ₂ : H2ZeroComplex}
    (hsol₁ : ∀ v : H2ZeroComplex,
      ∫ y in (-1 : ℝ)..1,
          (deriv (deriv φ₁.1) y * deriv (deriv v.1) y +
            2 * (ξ : ℂ) ^ 2 * (deriv φ₁.1 y * deriv v.1 y) +
            (ξ : ℂ) ^ 4 * (φ₁.1 y * v.1 y)) =
        h (h2ZeroToH1ZeroL v))
    (hsol₂ : ∀ v : H2ZeroComplex,
      ∫ y in (-1 : ℝ)..1,
          (deriv (deriv φ₂.1) y * deriv (deriv v.1) y +
            2 * (ξ : ℂ) ^ 2 * (deriv φ₂.1 y * deriv v.1 y) +
            (ξ : ℂ) ^ 4 * (φ₂.1 y * v.1 y)) =
        h (h2ZeroToH1ZeroL v)) :
    φ₁ = φ₂ :=
  (weak_biharmonic_bilinear_existsUnique ξ h).unique hsol₁ hsol₂

/-- Existence, `H³ ∩ H²₀` regularity, and uniqueness of the 1D clamped biharmonic problem
`φ'''' - 2ξ² φ'' + ξ⁴ φ = h` on `(-1, 1)`, `φ(±1) = φ'(±1) = 0`, for any `ξ : ℝ` and
`h : HMinusOneComplex`. -/
theorem existsUnique_clamped_biharmonic (ξ : ℝ) (h : HMinusOneComplex) :
    ∃! φ : H2ZeroComplex, IsInH3ZeroInterval φ.1 ∧
      ∀ v : H2ZeroComplex,
        ∫ y in (-1 : ℝ)..1,
            (deriv (deriv φ.1) y * deriv (deriv v.1) y +
              2 * (ξ : ℂ) ^ 2 * (deriv φ.1 y * deriv v.1 y) +
              (ξ : ℂ) ^ 4 * (φ.1 y * v.1 y)) =
          h (h2ZeroToH1ZeroL v) := by
  obtain ⟨φ, hφ, hφ_uniq⟩ := weak_biharmonic_bilinear_existsUnique ξ h
  let h' : H1ZeroComplex →L[ℂ] ℂ :=
    { toFun := fun v ↦ star (h (h1ZeroStar v))
      map_add' := fun u v ↦ by rw [h1ZeroStar_add, map_add, star_add]
      map_smul' := fun c u ↦ by
        rw [h1ZeroStar_smul, map_smul, smul_eq_mul, star_mul', star_star, RingHom.id_apply,
          smul_eq_mul]
      cont := by
        have hc : Continuous (fun v : H1ZeroComplex ↦ h1ZeroStar v) := by
          refine (Isometry.of_dist_eq fun u v ↦ ?_).continuous
          rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
            h1ZeroComplex_norm_sq_apply, h1ZeroComplex_norm_sq_apply]
          have hsub : h1ZeroStar u - h1ZeroStar v = h1ZeroStar (u - v) := by
            ext y; change star (u.1 y) - star (v.1 y) = star (u.1 y - v.1 y); rw [star_sub]
          rw [hsub]
          refine intervalIntegral_congr_ae_Ioo ?_
          filter_upwards [deriv_h1ZeroStar_ae (u - v)] with y hy
          rw [hy, norm_star]
        exact continuous_star.comp (h.continuous.comp hc) }
  let z : H1ZeroComplex := (InnerProductSpace.toDual ℂ H1ZeroComplex).symm h'
  have hz_rep : ∀ v : H1ZeroComplex, h v = ∫ y in (-1 : ℝ)..1, deriv z.1 y * deriv v.1 y := by
    intro v
    have h1 := congrArg star (InnerProductSpace.toDual_symm_apply (𝕜 := ℂ)
      (x := h1ZeroStar v) (y := h'))
    change star ⟪z, h1ZeroStar v⟫_ℂ = star (h' (h1ZeroStar v)) at h1
    have hrh : star (h' (h1ZeroStar v)) = h v := by
      change star (star (h (h1ZeroStar (h1ZeroStar v)))) = h v
      rw [star_star, h1ZeroStar_h1ZeroStar]
    rw [hrh, h1ZeroComplex_inner_apply, ← intervalIntegral_star_eq] at h1
    rw [← h1]
    refine intervalIntegral_congr_ae_Ioo ?_
    filter_upwards [deriv_h1ZeroStar_ae v] with y hy
    rw [hy, star_mul', star_star, star_star]
  let g₁ : ℝ → ℂ := fun y ↦ 2 * (ξ : ℂ) ^ 2 * deriv φ.1 y - deriv z.1 y
  let g₀ : ℝ → ℂ := fun y ↦ -((ξ : ℂ) ^ 4 * φ.1 y)
  have hg₁_l2 : TauCeti.IsInL2Interval (-1) 1 g₁ :=
    ((TauCeti.isInL2Interval_iff.2 φ.2.isInH2Interval.isInH1Interval.memLp_deriv).const_smul
      _).sub (TauCeti.isInL2Interval_iff.2 z.2.isInH1Interval.memLp_deriv)
  have hg₀_l2 : TauCeti.IsInL2Interval (-1) 1 g₀ :=
    (φ.2.isInH2Interval.isInH1Interval.isInL2Interval.const_smul _).neg
  let W : ℝ → ℂ := fun y ↦ deriv (deriv φ.1) y - prim g₁ y - prim (prim g₀) y
  have hW_l2 : TauCeti.IsInL2Interval (-1) 1 W :=
    (φ.2.isInH2Interval.isInL2Interval_deriv2.sub (prim_isInH1 hg₁_l2).1.isInL2Interval).sub
      (prim_isInH1 (prim_isInH1 hg₀_l2).1.isInL2Interval).1.isInL2Interval
  have horth : ∀ v : H2ZeroComplex, ∫ y in (-1 : ℝ)..1, W y * deriv (deriv v.1) y = 0 := by
    intro v
    have htest := hφ v
    have hv_rep : h (h2ZeroToH1ZeroL v) = ∫ y in (-1 : ℝ)..1, deriv z.1 y * deriv v.1 y :=
      hz_rep (h2ZeroToH1ZeroL v)
    have hibp1 := ibp_h2Zero_deriv1 hg₁_l2 v
    have hibp0 := ibp_h2Zero_deriv0 hg₀_l2 v
    have hi_dd := intervalIntegrable_mul_of_isInL2 φ.2.isInH2Interval.isInL2Interval_deriv2
      v.2.isInH2Interval.isInL2Interval_deriv2
    have hi_p1 := intervalIntegrable_mul_of_isInL2 (prim_isInH1 hg₁_l2).1.isInL2Interval
      v.2.isInH2Interval.isInL2Interval_deriv2
    have hi_p0 := intervalIntegrable_mul_of_isInL2
      (prim_isInH1 (prim_isInH1 hg₀_l2).1.isInL2Interval).1.isInL2Interval
      v.2.isInH2Interval.isInL2Interval_deriv2
    have hsplit : (fun y ↦ W y * deriv (deriv v.1) y) = fun y ↦
        deriv (deriv φ.1) y * deriv (deriv v.1) y - prim g₁ y * deriv (deriv v.1) y -
          prim (prim g₀) y * deriv (deriv v.1) y := funext fun _ ↦ by simp only [W]; ring
    rw [hsplit, intervalIntegral.integral_sub (hi_dd.sub hi_p1) hi_p0,
      intervalIntegral.integral_sub hi_dd hi_p1, hibp1, hibp0]
    have i1 := intervalIntegrable_mul_of_isInL2
      (TauCeti.isInL2Interval_iff.2 φ.2.isInH2Interval.isInH1Interval.memLp_deriv)
      (TauCeti.isInL2Interval_iff.2 v.2.isInH2Interval.isInH1Interval.memLp_deriv)
    have i2 := intervalIntegrable_mul_of_isInL2
      (TauCeti.isInL2Interval_iff.2 z.2.isInH1Interval.memLp_deriv)
      (TauCeti.isInL2Interval_iff.2 v.2.isInH2Interval.isInH1Interval.memLp_deriv)
    have i3 := (intervalIntegrable_mul_of_isInL2 φ.2.isInH2Interval.isInH1Interval.isInL2Interval
      v.2.isInH2Interval.isInH1Interval.isInL2Interval).const_mul ((ξ : ℂ) ^ 4)
    have hg₁_mul : ∫ y in (-1 : ℝ)..1, g₁ y * deriv v.1 y =
        2 * (ξ : ℂ) ^ 2 * (∫ y in (-1 : ℝ)..1, deriv φ.1 y * deriv v.1 y) -
          ∫ y in (-1 : ℝ)..1, deriv z.1 y * deriv v.1 y := by
      have hgm : (fun y ↦ g₁ y * deriv v.1 y) = fun y ↦
          2 * (ξ : ℂ) ^ 2 * (deriv φ.1 y * deriv v.1 y) - deriv z.1 y * deriv v.1 y :=
        funext fun _ ↦ by simp only [g₁]; ring
      rw [hgm, intervalIntegral.integral_sub (i1.const_mul _) i2,
        intervalIntegral.integral_const_mul]
    have hg₀_mul : ∫ y in (-1 : ℝ)..1, g₀ y * v.1 y =
        -((ξ : ℂ) ^ 4 * ∫ y in (-1 : ℝ)..1, φ.1 y * v.1 y) := by
      have hgm : (fun y ↦ g₀ y * v.1 y) = fun y ↦ -((ξ : ℂ) ^ 4) * (φ.1 y * v.1 y) :=
        funext fun _ ↦ by simp only [g₀]; ring
      rw [hgm, intervalIntegral.integral_const_mul]; ring
    have htest_split : (∫ y in (-1 : ℝ)..1, deriv (deriv φ.1) y * deriv (deriv v.1) y) +
        (2 * (ξ : ℂ) ^ 2 * (∫ y in (-1 : ℝ)..1, deriv φ.1 y * deriv v.1 y) +
          (ξ : ℂ) ^ 4 * ∫ y in (-1 : ℝ)..1, φ.1 y * v.1 y) =
        ∫ y in (-1 : ℝ)..1, deriv z.1 y * deriv v.1 y := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (i1.const_mul _) i3,
        ← intervalIntegral.integral_add hi_dd ((i1.const_mul _).add i3), ← hv_rep, ← htest]
      refine intervalIntegral_congr_Ioo fun y _ ↦ ?_; ring
    rw [hg₁_mul, hg₀_mul]
    linear_combination htest_split
  obtain ⟨c₀, c₁, hc⟩ := ae_eq_affine_of_orthogonal_h2Zero hW_l2 horth
  let w : ℝ → ℂ := fun y ↦ prim g₁ y + prim (prim g₀) y + (c₀ + c₁ * (y : ℂ))
  have hw_h1 : TauCeti.IsInH1Interval (-1) 1 w :=
    ((prim_isInH1 hg₁_l2).1.add (prim_isInH1 (prim_isInH1 hg₀_l2).1.isInL2Interval).1).add
      ((TauCeti.isInH1Interval_const (-1) 1 c₀).add
        ((TauCeti.isInH1Interval_of_contDiff Complex.ofRealCLM.contDiff).const_smul c₁))
  have hw_ae : w =ᵐ[volume.restrict O1] deriv (deriv φ.1) := by
    filter_upwards [hc] with y hy
    change prim g₁ y + prim (prim g₀) y + (c₀ + c₁ * (y : ℂ)) = deriv (deriv φ.1) y
    have hy' : deriv (deriv φ.1) y - prim g₁ y - prim (prim g₀) y = c₀ + c₁ * (y : ℂ) := hy
    linear_combination -hy'
  exact ⟨φ, ⟨⟨isInH3Interval_of_deriv2_ae_eq φ.2.isInH2Interval hw_h1 hw_ae, φ.2⟩, hφ⟩,
    fun ψ hψ ↦ hφ_uniq ψ hψ.2⟩

end Biharmonic

end TauCeti.PDE.ChannelStokes
