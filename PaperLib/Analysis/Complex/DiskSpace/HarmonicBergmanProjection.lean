/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.BergmanProjection
public import PaperLib.Analysis.Complex.DiskSpace.HarmonicBergman

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Hilbert Structure, Reproducing Kernel, and Projections on $b^2(\mathbb{D})$

Equips `Complex.DiskHarmonicBergmanSpace 2` ($b^2(\mathbb{D})$) with its diamond-free Hilbert
space structure (`InnerProductSpace ℂ (DiskHarmonicBergmanSpace 2)`) induced by
`DiskHarmonicBergmanSpace.toLpTwo : DiskHarmonicBergmanSpace 2 →ₗᵢ[ℂ] Lp ℂ 2 diskAreaMeasure`,
proves the orthogonal decomposition
$b^2(\mathbb{D}) = z A^2(\mathbb{D}) \oplus \overline{A^2(\mathbb{D})}$, constructs the two-sided
orthonormal Hilbert basis `Complex.DiskHarmonicBergmanSpace.orthonormalBasis` and density of
harmonic polynomials, develops the harmonic Bergman reproducing kernel
`Complex.harmonicBergmanKernel` / `Complex.DiskHarmonicBergmanSpace.reproducingKernel`, defines
the closed $L^2$ harmonic Bergman subspace `Complex.harmonicBergmanSubmodule` and orthogonal
projection `Complex.harmonicBergmanProj` / `Complex.harmonicBergmanProjSpace`, and establishes the
$L^1(\mathbb{D}, \mathrm{d}A)$ integral harmonic Bergman projection
`Complex.harmonicBergmanProjL1Fun` and `Complex.harmonicBergmanProjL1`, compact-open continuity,
agreement with $Q$ on $L^2$, the relation $Q(f) = P(f) + \overline{P(\bar{f})} - P(f)(0)$, and
its explicit action on monomial products $z^p \bar{z}^q$.

## Main declarations

* `Complex.DiskHarmonicBergmanSpace.instFactOneLeTwo`,
  `Complex.DiskHarmonicBergmanSpace.memLp_two`, `Complex.DiskHarmonicBergmanSpace.toLpTwo`,
  `Complex.DiskHarmonicBergmanSpace.toLpTwo_def`,
  `Complex.DiskHarmonicBergmanSpace.toLpTwo_coeFn_ae`,
  `Complex.DiskHarmonicBergmanSpace.toLpTwo_injective`:
  bridge between `DiskHarmonicBergmanSpace 2` and `Lp ℂ 2 diskAreaMeasure`.
* `Complex.DiskHarmonicBergmanSpace.instInner`,
  `Complex.DiskHarmonicBergmanSpace.instInnerProductSpace`,
  `Complex.DiskHarmonicBergmanSpace.inner_def`,
  `Complex.DiskHarmonicBergmanSpace.inner_eq_integral`,
  `Complex.DiskHarmonicBergmanSpace.inner_ofBergman_ofBergman`,
  `Complex.DiskHarmonicBergmanSpace.inner_conjBergman_conjBergman`,
  `Complex.DiskHarmonicBergmanSpace.inner_ofBergman_conjBergman`,
  `Complex.DiskHarmonicBergmanSpace.inner_ofBergman_conjBergman_eq_zero`,
  `Complex.DiskHarmonicBergmanSpace.norm_sq_ofBergman_add_conjBergman`,
  `Complex.DiskHarmonicBergmanSpace.existsUnique_decomp_ofBergman_add_conjBergman`:
  Hilbert space structure, inner-product relations, and orthogonal splitting
  $b^2(\mathbb{D}) = z A^2(\mathbb{D}) \oplus \overline{A^2(\mathbb{D})}$.
* `Complex.DiskHarmonicBergmanSpace.orthonormalBasis`,
  `Complex.DiskHarmonicBergmanSpace.orthonormalBasis_apply_nonneg`,
  `Complex.DiskHarmonicBergmanSpace.orthonormalBasis_apply_neg`,
  `Complex.DiskHarmonicBergmanSpace.dense_span_monomial_union_conjMonomial`:
  two-sided Hilbert basis and density of harmonic polynomials in $b^2(\mathbb{D})$.
* `Complex.harmonicBergmanKernel`, `Complex.DiskHarmonicBergmanSpace.reproducingKernel`,
  `Complex.DiskHarmonicBergmanSpace.reproducingKernel_eq_add_sub`,
  `Complex.DiskHarmonicBergmanSpace.inner_reproducingKernel`:
  harmonic Bergman reproducing kernel $R(z, w) = K(z, w) + K(w, z) - 1$.
* `Complex.harmonicBergmanSubmodule`, `Complex.harmonicBergmanProj`,
  `Complex.harmonicBergmanProjSpace`, `Complex.harmonicBergmanProjL1Fun`,
  `Complex.harmonicBergmanProjL1`, `Complex.continuous_harmonicBergmanProjL1`,
  `Complex.harmonicBergmanProjSpace_eq_harmonicBergmanProjL1Fun`,
  `Complex.harmonicBergmanProjSpace_apply_eq_bergmanProjSpace`,
  `Complex.harmonicBergmanProjSpace_star`,
  `Complex.harmonicBergmanProjL1Fun_pow_mul_star_pow`,
  `Complex.harmonicBergmanProjSpace_pow_mul_star_pow`,
  `Complex.harmonicBergmanProj_pow_mul_star_pow`:
  $L^2$ orthogonal harmonic projection, $L^1$ integral harmonic projection, compact-open
  continuity, agreement on $L^2$, relation to $P$, and monomial product projection formula.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ComplexInnerProductSpace ENNReal InnerProductSpace Real

namespace Complex

private lemma ofReal_two_ne_zero : ENNReal.ofReal (2 : ℝ) ≠ 0 := by
  simp

private lemma harmonicOnNhd_of_diff {f : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hf : DifferentiableOn ℂ f s) : InnerProductSpace.HarmonicOnNhd f s :=
  fun z hz ↦ (hf.analyticOnNhd hs z hz).harmonicAt

private lemma harmonicOnNhd_conj_iff {u : ℂ → ℂ} {s : Set ℂ} :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ star (u z)) s ↔
      InnerProductSpace.HarmonicOnNhd u s := by
  change InnerProductSpace.HarmonicOnNhd (Complex.conjCLE ∘ u) s ↔ _
  exact InnerProductSpace.harmonicOnNhd_comp_CLE_iff Complex.conjCLE

namespace DiskHarmonicBergmanSpace

/-! ### Bridge to `Lp ℂ 2 diskAreaMeasure` and Hilbert Space Structure on $b^2(\mathbb{D})$ -/

section HilbertSpaceStructure

/-- Canonical witness `Fact (1 ≤ (2 : ℝ))` for the Hilbert harmonic Bergman space
`DiskHarmonicBergmanSpace 2`. -/
instance instFactOneLeTwo : Fact (1 ≤ (2 : ℝ)) := ⟨by norm_num⟩

/-- Every element of `DiskHarmonicBergmanSpace 2` lies in `MemLp _ 2 diskAreaMeasure`. -/
theorem memLp_two (u : DiskHarmonicBergmanSpace 2) : MemLp (u : ℂ → ℂ) 2 diskAreaMeasure := by
  simpa [ENNReal.ofReal_ofNat] using u.memLp

/-- Canonical linear isometry embedding `DiskHarmonicBergmanSpace 2` into
`Lp ℂ 2 diskAreaMeasure`. -/
def toLpTwo : DiskHarmonicBergmanSpace 2 →ₗᵢ[ℂ] Lp ℂ 2 diskAreaMeasure where
  toFun u := (memLp_two u).toLp u
  map_add' u v := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_two (u + v)),
      Lp.coeFn_add ((memLp_two u).toLp u) ((memLp_two v).toLp v),
      MemLp.coeFn_toLp (memLp_two u), MemLp.coeFn_toLp (memLp_two v)] with z huv hadd hu hv
    rw [huv, hadd, Pi.add_apply, hu, hv]; rfl
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_two (c • u)),
      Lp.coeFn_smul c ((memLp_two u).toLp u),
      MemLp.coeFn_toLp (memLp_two u)] with z hcu hsmul hu
    rw [hcu, RingHom.id_apply, hsmul, Pi.smul_apply, hu]; rfl
  norm_map' u := by
    change ‖(memLp_two u).toLp u‖ = ‖u‖
    rw [Lp.norm_toLp (u : ℂ → ℂ) (memLp_two u), norm_eq_eLpNorm]
    congr 1; norm_num

/-- Definitional expansion of `DiskHarmonicBergmanSpace.toLpTwo`. -/
theorem toLpTwo_def (u : DiskHarmonicBergmanSpace 2) : toLpTwo u = (memLp_two u).toLp u :=
  rfl

/-- `toLpTwo u` agrees almost everywhere with `u` under `Complex.diskAreaMeasure`. -/
theorem toLpTwo_coeFn_ae (u : DiskHarmonicBergmanSpace 2) :
    (toLpTwo u : ℂ → ℂ) =ᵐ[diskAreaMeasure] u :=
  (memLp_two u).coeFn_toLp

/-- `DiskHarmonicBergmanSpace.toLpTwo` is injective. -/
theorem toLpTwo_injective :
    Function.Injective (toLpTwo : DiskHarmonicBergmanSpace 2 → Lp ℂ 2 diskAreaMeasure) :=
  toLpTwo.injective

/-- Inner product on `DiskHarmonicBergmanSpace 2` induced by `Lp ℂ 2 diskAreaMeasure`. -/
instance instInner : Inner ℂ (DiskHarmonicBergmanSpace 2) where
  inner u v := ⟪toLpTwo u, toLpTwo v⟫_ℂ

/-- Diamond-free `InnerProductSpace ℂ (DiskHarmonicBergmanSpace 2)` instance reusing the existing
`NormedAddCommGroup` and `NormedSpace` instances. -/
instance instInnerProductSpace : InnerProductSpace ℂ (DiskHarmonicBergmanSpace 2) where
  norm_sq_eq_re_inner u := by
    change ‖u‖ ^ 2 = RCLike.re ⟪toLpTwo u, toLpTwo u⟫_ℂ
    rw [← toLpTwo.norm_map u]
    exact InnerProductSpace.norm_sq_eq_re_inner (toLpTwo u)
  conj_inner_symm u v := @inner_conj_symm ℂ _ _ _ _ (toLpTwo u) (toLpTwo v)
  add_left u₁ u₂ v := by
    change ⟪toLpTwo (u₁ + u₂), toLpTwo v⟫_ℂ =
      ⟪toLpTwo u₁, toLpTwo v⟫_ℂ + ⟪toLpTwo u₂, toLpTwo v⟫_ℂ
    rw [map_add, inner_add_left]
  smul_left u v r := by
    change ⟪toLpTwo (r • u), toLpTwo v⟫_ℂ = (starRingEnd ℂ) r * ⟪toLpTwo u, toLpTwo v⟫_ℂ
    rw [map_smul, inner_smul_left]

/-- Definitional expansion of the inner product on `DiskHarmonicBergmanSpace 2`. -/
theorem inner_def (u v : DiskHarmonicBergmanSpace 2) : ⟪u, v⟫_ℂ = ⟪toLpTwo u, toLpTwo v⟫_ℂ :=
  rfl

/-- Integral representation of the inner product on `DiskHarmonicBergmanSpace 2`:
`⟪u, v⟫_ℂ = ∫ z, star (u z) * v z ∂diskAreaMeasure`. -/
theorem inner_eq_integral (u v : DiskHarmonicBergmanSpace 2) :
    ⟪u, v⟫_ℂ = ∫ z, star (u z) * v z ∂diskAreaMeasure := by
  rw [inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [toLpTwo_coeFn_ae u, toLpTwo_coeFn_ae v] with z hu hv
  rw [hu, hv, RCLike.inner_apply, mul_comm, Complex.star_def]

/-- `ofBergman 2` preserves the Hilbert inner product. -/
theorem inner_ofBergman_ofBergman (f g : DiskBergmanSpace 2) :
    ⟪ofBergman 2 f, ofBergman 2 g⟫_ℂ = ⟪f, g⟫_ℂ := by
  rw [inner_eq_integral, DiskBergmanSpace.inner_eq_integral]
  rfl

/-- `conjBergman 2` reverses the order of the Hilbert inner product. -/
theorem inner_conjBergman_conjBergman (f g : DiskBergmanSpace 2) :
    ⟪conjBergman 2 f, conjBergman 2 g⟫_ℂ = ⟪g, f⟫_ℂ := by
  rw [inner_eq_integral, DiskBergmanSpace.inner_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp [mul_comm]

/-- Inner product between a holomorphic Bergman element and an anti-holomorphic Bergman
element: `⟪ofBergman 2 f, conjBergman 2 g⟫_ℂ = star (f 0) * star (g 0)`. -/
theorem inner_ofBergman_conjBergman (f g : DiskBergmanSpace 2) :
    ⟪ofBergman 2 f, conjBergman 2 g⟫_ℂ = star (f 0) * star (g 0) := by
  rw [inner_eq_integral]
  have hmul_eq : (fun z ↦ star (ofBergman 2 f z) * conjBergman 2 g z) =
      fun z ↦ star (f z * g z) := by
    ext z; simp
  have hint : Integrable (fun z ↦ f z * g z) diskAreaMeasure :=
    (DiskBergmanSpace.memLp_two f).integrable_mul (DiskBergmanSpace.memLp_two g)
  have hid : ∫ z, f z * g z ∂diskAreaMeasure = f 0 * g 0 := by
    rw [integral_diskAreaMeasure_eq_integral_circleAverage hint]
    have havg : ∀ r ∈ Ioo (0 : ℝ) 1,
        (2 * r) • Real.circleAverage (fun z ↦ f z * g z) 0 r = (2 * r) • (f 0 * g 0) := by
      intro r ⟨hr0, hr1⟩
      have hdiff : DiffContOnCl ℂ (fun z ↦ f z * g z) (ball (0 : ℂ) |r|) := by
        rw [abs_of_pos hr0]
        exact ⟨(f.differentiableOn.mul g.differentiableOn).mono (ball_subset_ball hr1.le),
          (f.continuousOn.mul g.continuousOn).mono
            (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr1))⟩
      rw [hdiff.circleAverage]
    rw [setIntegral_congr_fun measurableSet_Ioo havg,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hsmul : (fun r : ℝ ↦ (2 * r) • (f 0 * g 0)) =
        fun r : ℝ ↦ ((2 * r : ℝ) : ℂ) * (f 0 * g 0) := by
      ext r; rw [Complex.real_smul]
    rw [hsmul, intervalIntegral.integral_mul_const]
    have hint2r : ∫ r in (0 : ℝ)..1, ((2 * r : ℝ) : ℂ) = 1 := by
      have heq : (fun r : ℝ ↦ ((2 * r : ℝ) : ℂ)) = fun r : ℝ ↦ (2 : ℂ) * (r : ℂ) := by
        ext r; push_cast; rfl
      rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
        integral_id]
      norm_num
    rw [hint2r, one_mul]
  rw [hmul_eq]
  change ∫ z, (Complex.conjCLE : ℂ →L[ℝ] ℂ) (f z * g z) ∂diskAreaMeasure = _
  rw [Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint]
  change star (∫ z, f z * g z ∂diskAreaMeasure) = _
  rw [hid, star_mul', mul_comm]

/-- Orthogonality between `ofBergman 2 f` with `f 0 = 0` and `conjBergman 2 g`. -/
theorem inner_ofBergman_conjBergman_eq_zero {f g : DiskBergmanSpace 2} (hf : f 0 = 0) :
    ⟪ofBergman 2 f, conjBergman 2 g⟫_ℂ = 0 := by
  rw [inner_ofBergman_conjBergman, hf, star_zero, zero_mul]

/-- Orthogonality between `conjBergman 2 g` and `ofBergman 2 f`:
`⟪conjBergman 2 g, ofBergman 2 f⟫_ℂ = f 0 * g 0`. -/
theorem inner_conjBergman_ofBergman (f g : DiskBergmanSpace 2) :
    ⟪conjBergman 2 g, ofBergman 2 f⟫_ℂ = f 0 * g 0 := by
  rw [← inner_conj_symm (𝕜 := ℂ), inner_ofBergman_conjBergman, map_mul,
    ← Complex.star_def, star_star, star_star]

/-- Pythagorean norm identity for `ofBergman 2 f + conjBergman 2 g` when `f 0 = 0`. -/
theorem norm_sq_ofBergman_add_conjBergman {f g : DiskBergmanSpace 2} (hf : f 0 = 0) :
    ‖ofBergman 2 f + conjBergman 2 g‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 := by
  have h0 : ⟪ofBergman 2 f, conjBergman 2 g⟫_ℂ = 0 := inner_ofBergman_conjBergman_eq_zero hf
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ h0,
    ← sq, ← sq, (ofBergman 2).norm_map, (conjBergman 2).norm_map]

private lemma memLp_two_of_ball_integral_le {h : ℂ → ℂ}
    (hh_cont : ContinuousOn h (ball (0 : ℂ) 1)) {C : ℝ}
    (hbound : ∀ R ∈ Ioo (0 : ℝ) 1, ∫ z in ball (0 : ℂ) R, ‖h z‖ ^ 2 ∂diskAreaMeasure ≤ C) :
    MemLp h (ENNReal.ofReal 2) diskAreaMeasure := by
  have hsm : AEStronglyMeasurable h diskAreaMeasure :=
    aestronglyMeasurable_diskAreaMeasure_of_continuousOn hh_cont
  rw [← integrable_norm_rpow_iff hsm ofReal_two_ne_zero ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by norm_num)]
  have heq : (fun z : ℂ ↦ ‖h z‖ ^ (2 : ℝ)) = fun z : ℂ ↦ ‖h z‖ ^ 2 := by
    ext z; exact Real.rpow_two _
  rw [heq]
  let rseq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hrseq_mem : ∀ n : ℕ, rseq n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hdiv1 : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one hn]; linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨by dsimp [rseq]; linarith,
      by dsimp [rseq]; linarith [show 0 < 1 / ((n : ℝ) + 2) by positivity]⟩
  have hrseq_mono : Monotone rseq := fun m n hmn ↦ by
    dsimp only [rseq]
    have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    linarith [one_div_le_one_div_of_le hm hle]
  let φ : ℕ → ℂ → ℝ≥0∞ := fun n z ↦
    (ball (0 : ℂ) (rseq n)).indicator (fun w ↦ ENNReal.ofReal (‖h w‖ ^ 2)) z
  have hφ_meas : ∀ n : ℕ, AEMeasurable (φ n) diskAreaMeasure := fun n ↦
    ((hsm.norm.pow 2).aemeasurable.ennreal_ofReal).indicator isOpen_ball.measurableSet
  have hφ_mono : Monotone φ := fun m n hmn z ↦
    indicator_le_indicator_of_subset (ball_subset_ball (hrseq_mono hmn)) (fun _ ↦ bot_le) z
  have hφ_lint : ∀ n : ℕ, ∫⁻ z, φ n z ∂diskAreaMeasure ≤ ENNReal.ofReal C := fun n ↦ by
    have hsub : closedBall (0 : ℂ) (rseq n) ⊆ ball (0 : ℂ) 1 :=
      closedBall_subset_ball (hrseq_mem n).2
    have hint_vol : IntegrableOn (fun w ↦ ‖h w‖ ^ 2) (ball (0 : ℂ) (rseq n)) volume :=
      (((hh_cont.mono hsub).norm.pow 2).integrableOn_compact
        (isCompact_closedBall 0 (rseq n))).mono_set ball_subset_closedBall
    have hint_ball :
        IntegrableOn (fun w ↦ ‖h w‖ ^ 2) (ball (0 : ℂ) (rseq n)) diskAreaMeasure := by
      rw [IntegrableOn, diskAreaMeasure_def, Measure.restrict_smul,
        Measure.restrict_restrict isOpen_ball.measurableSet,
        inter_eq_left.mpr (ball_subset_closedBall.trans hsub)]
      exact hint_vol.smul_measure ENNReal.ofReal_ne_top
    rw [lintegral_indicator isOpen_ball.measurableSet,
      ← ofReal_integral_eq_lintegral_ofReal hint_ball (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hbound (rseq n) (hrseq_mem n))
  have hsup_eq : ∀ z ∈ ball (0 : ℂ) 1, ⨆ n : ℕ, φ n z = ENNReal.ofReal (‖h z‖ ^ 2) := by
    intro z hz
    have hz1 : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hz1
    have hzn : z ∈ ball (0 : ℂ) (rseq n) := by
      rw [mem_ball_zero_iff]; dsimp only [rseq]
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    refine le_antisymm (iSup_le fun m ↦ ?_) (le_iSup_of_le n ?_)
    · dsimp only [φ]
      by_cases hzm : z ∈ ball (0 : ℂ) (rseq m)
      · rw [indicator_of_mem hzm]
      · rw [indicator_of_notMem hzm]; exact bot_le
    · dsimp only [φ]; rw [indicator_of_mem hzn]
  have hfin : ∫⁻ z, ‖‖h z‖ ^ 2‖ₑ ∂diskAreaMeasure < ⊤ := by
    calc
      ∫⁻ z, ‖‖h z‖ ^ 2‖ₑ ∂diskAreaMeasure
          = ∫⁻ z, ENNReal.ofReal (‖h z‖ ^ 2) ∂diskAreaMeasure := by
            refine lintegral_congr fun z ↦ ?_
            rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
      _ = ∫⁻ z, ⨆ n : ℕ, φ n z ∂diskAreaMeasure :=
            lintegral_congr_ae
              (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ (hsup_eq z hz).symm)
      _ = ⨆ n : ℕ, ∫⁻ z, φ n z ∂diskAreaMeasure :=
            lintegral_iSup' hφ_meas
              (Eventually.of_forall fun z _ _ hmn ↦ hφ_mono hmn z)
      _ ≤ ENNReal.ofReal C := iSup_le hφ_lint
      _ < ⊤ := ENNReal.ofReal_lt_top
  exact ⟨(hsm.norm.pow 2), hfin⟩

/-- **Orthogonal decomposition**
$b^2(\mathbb{D}) = z A^2(\mathbb{D}) \oplus \overline{A^2(\mathbb{D})}$:
every `u : DiskHarmonicBergmanSpace 2` decomposes uniquely as `u = ofBergman 2 f + conjBergman 2 g`
with `f, g : DiskBergmanSpace 2` and `f 0 = 0`. -/
theorem existsUnique_decomp_ofBergman_add_conjBergman (u : DiskHarmonicBergmanSpace 2) :
    ∃! fg : DiskBergmanSpace 2 × DiskBergmanSpace 2,
      fg.1 0 = 0 ∧ u = ofBergman 2 fg.1 + conjBergman 2 fg.2 := by
  obtain ⟨f₀, g₀, hf₀_diff, hg₀_diff, hf₀_zero, hu_eq⟩ :=
    exists_holomorphic_add_conj_of_harmonicOnNhd u.harmonicOnNhd
  have hball_int : ∀ R ∈ Ioo (0 : ℝ) 1,
      ∫ z in ball (0 : ℂ) R, ‖f₀ z‖ ^ 2 ∂diskAreaMeasure ≤ ‖u‖ ^ 2 ∧
        ∫ z in ball (0 : ℂ) R, ‖g₀ z‖ ^ 2 ∂diskAreaMeasure ≤ ‖u‖ ^ 2 := by
    intro R ⟨hR0, hR1⟩
    have hsub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hR1
    have hf_int : IntegrableOn (fun z ↦ ‖f₀ z‖ ^ 2) (ball (0 : ℂ) R) volume :=
      (((hf₀_diff.continuousOn.mono hsub).norm.pow 2).integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    have hg_int : IntegrableOn (fun z ↦ ‖g₀ z‖ ^ 2) (ball (0 : ℂ) R) volume :=
      (((hg₀_diff.continuousOn.mono hsub).norm.pow 2).integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    have hu_int : IntegrableOn (fun z ↦ ‖u z‖ ^ 2) (ball (0 : ℂ) R) volume :=
      (((u.continuousOn.mono hsub).norm.pow 2).integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    have hu_int_dA : Integrable (fun z ↦ ‖u z‖ ^ 2) diskAreaMeasure := by
      simpa only [Real.rpow_two] using u.integrable_norm_rpow
    have hsum_eq :
        ∫ z in ball (0 : ℂ) R, ‖f₀ z‖ ^ 2 ∂diskAreaMeasure +
          ∫ z in ball (0 : ℂ) R, ‖g₀ z‖ ^ 2 ∂diskAreaMeasure =
          ∫ z in ball (0 : ℂ) R, ‖u z‖ ^ 2 ∂diskAreaMeasure := by
      rw [setIntegral_ball_diskAreaMeasure_eq_circleAverage hR1.le hf_int,
        setIntegral_ball_diskAreaMeasure_eq_circleAverage hR1.le hg_int,
        setIntegral_ball_diskAreaMeasure_eq_circleAverage hR1.le hu_int]
      have havg_int : ∀ {h : ℂ → ℂ}, IntegrableOn (fun z ↦ ‖h z‖ ^ 2) (ball (0 : ℂ) R) volume →
          IntegrableOn (fun r : ℝ ↦ (2 * r) • Real.circleAverage (fun z ↦ ‖h z‖ ^ 2) 0 r)
            (Ioo (0 : ℝ) R) volume := fun {h} hh ↦ by
        let g' : ℂ → ℝ := (ball (0 : ℂ) R).indicator (fun z ↦ ‖h z‖ ^ 2)
        have hg'_int : Integrable g' diskAreaMeasure := by
          rw [integrable_diskAreaMeasure_iff]
          exact ((hh.integrable_indicator isOpen_ball.measurableSet).integrableOn).congr_fun
            (fun z hz ↦ by
              by_cases hzR : z ∈ ball (0 : ℂ) R
              · simp [g', hzR]
              · simp [g', hzR])
            isOpen_ball.measurableSet
        have hrad :=
          (integrableOn_radial_circleAverage hg'_int).mono_set (Ioo_subset_Ioo_right hR1.le)
        refine hrad.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
        dsimp only [smul_eq_mul]
        congr 1
        refine Real.circleAverage_congr_sphere fun w hw ↦ ?_
        have hwn : ‖w‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr.1] using hw
        have hwR : w ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff, hwn]; exact hr.2
        simp [g', hwR]
      rw [← integral_add (havg_int hf_int) (havg_int hg_int)]
      refine setIntegral_congr_fun measurableSet_Ioo fun r ⟨hr0, hrR⟩ ↦ ?_
      dsimp only [smul_eq_mul]
      rw [← mul_add, ← circleAverage_norm_sq_add_conj_eq hf₀_diff hg₀_diff hf₀_zero hr0.le
        (hrR.trans hR1)]
      congr 1
      refine Real.circleAverage_congr_sphere fun w hw ↦ ?_
      have hwn : ‖w‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr0] using hw
      have hwB : w ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hwn]; exact hrR.trans hR1
      rw [hu_eq w hwB]
    have hu_le : ∫ z in ball (0 : ℂ) R, ‖u z‖ ^ 2 ∂diskAreaMeasure ≤ ‖u‖ ^ 2 := by
      have hpow : ‖u‖ ^ 2 = ∫ z, ‖u z‖ ^ 2 ∂diskAreaMeasure := by
        simpa only [Real.rpow_two] using u.norm_rpow_eq_integral
      rw [hpow]
      exact setIntegral_le_integral hu_int_dA (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hf_nn : 0 ≤ ∫ z in ball (0 : ℂ) R, ‖f₀ z‖ ^ 2 ∂diskAreaMeasure :=
      setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _
    have hg_nn : 0 ≤ ∫ z in ball (0 : ℂ) R, ‖g₀ z‖ ^ 2 ∂diskAreaMeasure :=
      setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _
    exact ⟨by linarith, by linarith⟩
  have hf_mem : MemLp f₀ (ENNReal.ofReal 2) diskAreaMeasure :=
    memLp_two_of_ball_integral_le hf₀_diff.continuousOn fun R hR ↦ (hball_int R hR).1
  have hg_mem : MemLp g₀ (ENNReal.ofReal 2) diskAreaMeasure :=
    memLp_two_of_ball_integral_le hg₀_diff.continuousOn fun R hR ↦ (hball_int R hR).2
  let f : DiskBergmanSpace 2 := DiskBergmanSpace.mkOfDifferentiableOn 2 f₀ hf₀_diff hf_mem
  let g : DiskBergmanSpace 2 := DiskBergmanSpace.mkOfDifferentiableOn 2 g₀ hg₀_diff hg_mem
  refine ⟨(f, g), ⟨?_, ?_⟩, ?_⟩
  · simp [f, mem_ball_self zero_lt_one, hf₀_zero]
  · ext z hz
    simp [f, g, hz, hu_eq z hz]
  · rintro ⟨f', g'⟩ ⟨hf'_zero, hu_eq'⟩
    have h1 : ofBergman 2 f' + conjBergman 2 g' = ofBergman 2 f + conjBergman 2 g := by
      rw [← hu_eq']
      ext z hz; simp [f, g, hz, hu_eq z hz]
    have hdiff_zero : ofBergman 2 (f' - f) + conjBergman 2 (g' - g) = 0 := by
      rw [map_sub, map_sub]
      rw [← sub_eq_zero] at h1
      convert h1 using 1
      abel
    have hsub0 : (f' - f) 0 = 0 := by
      simp [f, mem_ball_self zero_lt_one, hf'_zero, hf₀_zero]
    have hnorm := norm_sq_ofBergman_add_conjBergman (g := g' - g) hsub0
    rw [hdiff_zero, norm_zero, zero_pow two_ne_zero] at hnorm
    have hf_eq : f' = f := sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg ‖g' - g‖]) (sq_nonneg _))))
    have hg_eq : g' = g := sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg ‖f' - f‖]) (sq_nonneg _))))
    exact Prod.ext hf_eq hg_eq

/-! ### Orthonormal Basis and Polynomial Density on $b^2(\mathbb{D})$ -/

private noncomputable def basisVec (n : ℤ) : DiskHarmonicBergmanSpace 2 :=
  if 0 ≤ n then
    ((Real.sqrt ((n.toNat : ℝ) + 1) : ℝ) : ℂ) • monomial 2 n.toNat
  else
    ((Real.sqrt (((-n).toNat : ℝ) + 1) : ℝ) : ℂ) • conjMonomial 2 (-n).toNat

private lemma orthonormal_basisVec : Orthonormal ℂ basisVec := by
  rw [orthonormal_iff_ite]
  intro m n
  by_cases hm : 0 ≤ m <;> by_cases hn : 0 ≤ n
  · simp only [basisVec, hm, hn, ↓reduceIte]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      ← ofBergman_monomial m.toNat, ← ofBergman_monomial n.toNat,
      inner_ofBergman_ofBergman, DiskBergmanSpace.inner_monomial_monomial]
    by_cases hmn : m = n
    · subst hmn
      have hpos : (0 : ℝ) < (m.toNat : ℝ) + 1 := by positivity
      simp only [↓reduceIte, ← Complex.ofReal_mul, ← mul_assoc,
        Real.mul_self_sqrt hpos.le, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one]
    · have htoNat : m.toNat ≠ n.toNat := by omega
      simp [hmn, htoNat]
  · simp only [basisVec, hm, hn, ↓reduceIte]
    have hne : m ≠ n := by omega
    have hnpos : (-n).toNat ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    rw [inner_smul_left, inner_smul_right,
      ← ofBergman_monomial m.toNat, ← conjBergman_monomial (-n).toNat,
      inner_ofBergman_conjBergman,
      DiskBergmanSpace.monomial_apply_of_mem 2 (-n).toNat (mem_ball_self zero_lt_one),
      zero_pow hnpos, star_zero, mul_zero, mul_zero, mul_zero]
  · simp only [basisVec, hm, hn, ↓reduceIte]
    have hne : m ≠ n := by omega
    have hmpos : (-m).toNat ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    rw [inner_smul_left, inner_smul_right,
      ← conjBergman_monomial (-m).toNat, ← ofBergman_monomial n.toNat,
      inner_conjBergman_ofBergman,
      DiskBergmanSpace.monomial_apply_of_mem 2 (-m).toNat (mem_ball_self zero_lt_one),
      zero_pow hmpos, mul_zero, mul_zero, mul_zero]
  · simp only [basisVec, hm, hn, ↓reduceIte]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      ← conjBergman_monomial (-m).toNat, ← conjBergman_monomial (-n).toNat,
      inner_conjBergman_conjBergman, DiskBergmanSpace.inner_monomial_monomial]
    by_cases hmn : m = n
    · subst hmn
      have hpos : (0 : ℝ) < ((-m).toNat : ℝ) + 1 := by positivity
      simp only [↓reduceIte, ← Complex.ofReal_mul, ← mul_assoc,
        Real.mul_self_sqrt hpos.le, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one]
    · have htoNat : (-n).toNat ≠ (-m).toNat := by omega
      simp [hmn, htoNat]

/-- Canonical two-sided orthonormal Hilbert basis of `DiskHarmonicBergmanSpace 2`, mapping
`n ≥ 0` to `√(n + 1) • z ^ n` and `n < 0` to `√((-n) + 1) • star z ^ (-n)`. -/
def orthonormalBasis : HilbertBasis ℤ ℂ (DiskHarmonicBergmanSpace 2) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun n : ℤ ↦
      if 0 ≤ n then
        ((Real.sqrt ((n.toNat : ℝ) + 1) : ℝ) : ℂ) • monomial 2 n.toNat
      else
        ((Real.sqrt (((-n).toNat : ℝ) + 1) : ℝ) : ℂ) • conjMonomial 2 (-n).toNat)
    (by exact orthonormal_basisVec) (by
    rw [eq_bot_iff]
    intro u hu
    have hzero_bv : ∀ n : ℤ, ⟪u, basisVec n⟫_ℂ = 0 := fun n ↦
      (Submodule.mem_orthogonal' _ u).mp hu _ (Submodule.subset_span ⟨n, rfl⟩)
    have hzero_mon : ∀ k : ℕ, ⟪monomial 2 k, u⟫_ℂ = 0 := fun k ↦ by
      have h0 := hzero_bv (k : ℤ)
      have hk : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
      simp only [basisVec, hk, ↓reduceIte, Int.toNat_natCast] at h0
      rw [inner_smul_right] at h0
      have hne : ((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
      have h1 : ⟪u, monomial 2 k⟫_ℂ = 0 := (mul_eq_zero.mp h0).resolve_left hne
      rw [← inner_conj_symm, h1, map_zero]
    have hzero_conj : ∀ k : ℕ, ⟪conjMonomial 2 k, u⟫_ℂ = 0 := fun k ↦ by
      rcases k with _ | k
      · have h0 := hzero_mon 0
        have heq : conjMonomial 2 0 = monomial 2 0 := by ext z hz; simp [hz]
        rwa [heq]
      · have h0 := hzero_bv (-((k + 1 : ℕ) : ℤ))
        have hk : ¬ (0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) := by omega
        simp only [basisVec, hk, ↓reduceIte, neg_neg, Int.toNat_natCast] at h0
        rw [inner_smul_right] at h0
        have hne : ((Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
        have h1 : ⟪u, conjMonomial 2 (k + 1)⟫_ℂ = 0 := (mul_eq_zero.mp h0).resolve_left hne
        rw [← inner_conj_symm, h1, map_zero]
    obtain ⟨⟨f, g⟩, ⟨hf0, hu_eq⟩, _⟩ := existsUnique_decomp_ofBergman_add_conjBergman u
    dsimp only at hf0 hu_eq
    have hg_zero : g = 0 := by
      have hg_orth : ∀ k : ℕ, ⟪DiskBergmanSpace.monomial 2 k, g⟫_ℂ = 0 := fun k ↦ by
        have h1 := hzero_conj k
        rw [hu_eq, inner_add_right, ← conjBergman_monomial k, inner_conjBergman_ofBergman,
          hf0, zero_mul, zero_add, inner_conjBergman_conjBergman] at h1
        rw [← inner_conj_symm (𝕜 := ℂ), h1, map_zero]
      have hspan : Set.EqOn (fun x : DiskBergmanSpace 2 ↦ ⟪x, g⟫_ℂ) 0
          (Submodule.span ℂ (Set.range (DiskBergmanSpace.monomial 2)) :
            Set (DiskBergmanSpace 2)) := fun x hx ↦ by
        refine Submodule.span_induction (p := fun y _ ↦ ⟪y, g⟫_ℂ = 0) ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨k, rfl⟩; exact hg_orth k
        · exact inner_zero_left g
        · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
        · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
      have hcont : Continuous (fun x : DiskBergmanSpace 2 ↦ ⟪x, g⟫_ℂ) :=
        (continuous_inner (𝕜 := ℂ)).comp (continuous_id.prodMk continuous_const)
      have hfull := Continuous.ext_on (DiskBergmanSpace.dense_span_monomial (p := 2))
        hcont continuous_zero hspan
      exact inner_self_eq_zero.mp (congrFun hfull g)
    have hf_zero : f = 0 := by
      have hf_orth : ∀ k : ℕ, ⟪DiskBergmanSpace.monomial 2 k, f⟫_ℂ = 0 := fun k ↦ by
        have h1 := hzero_mon k
        rw [hu_eq, hg_zero, map_zero, add_zero, ← ofBergman_monomial k,
          inner_ofBergman_ofBergman] at h1
        exact h1
      have hspan : Set.EqOn (fun x : DiskBergmanSpace 2 ↦ ⟪x, f⟫_ℂ) 0
          (Submodule.span ℂ (Set.range (DiskBergmanSpace.monomial 2)) :
            Set (DiskBergmanSpace 2)) := fun x hx ↦ by
        refine Submodule.span_induction (p := fun y _ ↦ ⟪y, f⟫_ℂ = 0) ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨k, rfl⟩; exact hf_orth k
        · exact inner_zero_left f
        · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
        · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
      have hcont : Continuous (fun x : DiskBergmanSpace 2 ↦ ⟪x, f⟫_ℂ) :=
        (continuous_inner (𝕜 := ℂ)).comp (continuous_id.prodMk continuous_const)
      have hfull := Continuous.ext_on (DiskBergmanSpace.dense_span_monomial (p := 2))
        hcont continuous_zero hspan
      exact inner_self_eq_zero.mp (congrFun hfull f)
    rw [hu_eq, hf_zero, hg_zero, map_zero, map_zero, add_zero]
    rfl)

/-- Explicit formula for `DiskHarmonicBergmanSpace.orthonormalBasis` at `n ≥ 0`. -/
@[simp]
theorem orthonormalBasis_apply_nonneg {n : ℤ} (hn : 0 ≤ n) :
    orthonormalBasis n = ((Real.sqrt ((n.toNat : ℝ) + 1) : ℝ) : ℂ) • monomial 2 n.toNat := by
  rw [orthonormalBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  simp [hn]

/-- Explicit formula for `DiskHarmonicBergmanSpace.orthonormalBasis` at `n < 0`. -/
@[simp]
theorem orthonormalBasis_apply_neg {n : ℤ} (hn : n < 0) :
    orthonormalBasis n =
      ((Real.sqrt (((-n).toNat : ℝ) + 1) : ℝ) : ℂ) • conjMonomial 2 (-n).toNat := by
  rw [orthonormalBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  simp [not_le.mpr hn]

/-- Harmonic polynomials (the `ℂ`-linear span of `monomial 2` and `conjMonomial 2`) are
norm-dense in `DiskHarmonicBergmanSpace 2`. -/
theorem dense_span_monomial_union_conjMonomial :
    Dense (Submodule.span ℂ
      (Set.range (monomial 2) ∪ Set.range (conjMonomial 2)) :
      Set (DiskHarmonicBergmanSpace 2)) := by
  have hsub : Set.range (orthonormalBasis : ℤ → DiskHarmonicBergmanSpace 2) ⊆
      (Submodule.span ℂ (Set.range (monomial 2) ∪ Set.range (conjMonomial 2)) :
        Set (DiskHarmonicBergmanSpace 2)) := by
    rintro _ ⟨n, rfl⟩
    by_cases hn : 0 ≤ n
    · rw [orthonormalBasis_apply_nonneg hn]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨n.toNat, rfl⟩))
    · rw [orthonormalBasis_apply_neg (not_le.mp hn)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨(-n).toNat, rfl⟩))
  have hspan_top : (Submodule.span ℂ
      (Set.range (orthonormalBasis : ℤ → DiskHarmonicBergmanSpace 2))).topologicalClosure ≤
      (Submodule.span ℂ
        (Set.range (monomial 2) ∪ Set.range (conjMonomial 2))).topologicalClosure :=
    Submodule.topologicalClosure_mono (Submodule.span_le.mpr hsub)
  rw [orthonormalBasis.dense_span] at hspan_top
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  exact top_unique hspan_top

end HilbertSpaceStructure

end DiskHarmonicBergmanSpace

/-! ### Harmonic Bergman Reproducing Kernel -/

section HarmonicBergmanKernel

/-- The harmonic Bergman reproducing kernel
$R(z, w) = K(z, w) + K(w, z) - 1 = (1 - \bar{z} w)^{-2} + (1 - \bar{w} z)^{-2} - 1$. -/
def harmonicBergmanKernel (z w : ℂ) : ℂ :=
  diskBergmanKernel z w + diskBergmanKernel w z - 1

/-- Definitional expansion of `Complex.harmonicBergmanKernel`. -/
theorem harmonicBergmanKernel_def (z w : ℂ) :
    harmonicBergmanKernel z w = diskBergmanKernel z w + diskBergmanKernel w z - 1 :=
  rfl

/-- Symmetry of `Complex.harmonicBergmanKernel`:
`harmonicBergmanKernel z w = harmonicBergmanKernel w z`. -/
theorem harmonicBergmanKernel_symm (z w : ℂ) :
    harmonicBergmanKernel z w = harmonicBergmanKernel w z := by
  rw [harmonicBergmanKernel_def, harmonicBergmanKernel_def]; ring

/-- `Complex.harmonicBergmanKernel` is real-valued (`star`-invariant). -/
theorem harmonicBergmanKernel_conj (z w : ℂ) :
    star (harmonicBergmanKernel z w) = harmonicBergmanKernel z w := by
  rw [harmonicBergmanKernel_def, star_sub, star_add, star_one, diskBergmanKernel_conj_symm,
    diskBergmanKernel_conj_symm]
  ring

/-- For fixed `z ∈ Metric.ball (0 : ℂ) 1`, `w ↦ harmonicBergmanKernel z w` is harmonic on
`Metric.ball (0 : ℂ) 1`. -/
theorem harmonicOnNhd_harmonicBergmanKernel {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    InnerProductSpace.HarmonicOnNhd (harmonicBergmanKernel z) (ball (0 : ℂ) 1) := by
  have heq : harmonicBergmanKernel z =
      fun w ↦ diskBergmanKernel z w + star (diskBergmanKernel z w) - 1 := by
    ext w
    rw [harmonicBergmanKernel_def, diskBergmanKernel_conj_symm]
  rw [heq]
  have h1 : InnerProductSpace.HarmonicOnNhd (diskBergmanKernel z) (ball (0 : ℂ) 1) :=
    harmonicOnNhd_of_diff isOpen_ball (differentiableOn_bergmanKernel hz)
  have h2 :
      InnerProductSpace.HarmonicOnNhd (fun w ↦ star (diskBergmanKernel z w)) (ball (0 : ℂ) 1) :=
    harmonicOnNhd_conj_iff.mpr h1
  exact (h1.add h2).sub (InnerProductSpace.harmonicOnNhd_const 1)

/-- For fixed `z ∈ Metric.ball (0 : ℂ) 1`, `w ↦ harmonicBergmanKernel z w` lies in
`MemLp _ (ENNReal.ofReal 2) diskAreaMeasure`. -/
theorem memLp_harmonicBergmanKernel {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    MemLp (harmonicBergmanKernel z) (ENNReal.ofReal 2) diskAreaMeasure := by
  have heq : harmonicBergmanKernel z =
      fun w ↦ diskBergmanKernel z w + star (diskBergmanKernel z w) - 1 := by
    ext w
    rw [harmonicBergmanKernel_def, diskBergmanKernel_conj_symm]
  rw [heq]
  have h1 : MemLp (diskBergmanKernel z) (ENNReal.ofReal 2) diskAreaMeasure :=
    memLp_bergmanKernel hz
  have h2 : MemLp (fun w ↦ star (diskBergmanKernel z w)) (ENNReal.ofReal 2) diskAreaMeasure :=
    h1.of_le_mul (c := 1) (continuous_star.comp_aestronglyMeasurable h1.aestronglyMeasurable)
      (Eventually.of_forall fun w ↦ by simp)
  exact (h1.add h2).sub (memLp_const 1)

end HarmonicBergmanKernel

namespace DiskHarmonicBergmanSpace

section ReproducingKernel

/-- Reproducing kernel element $R_z(w) = K_z(w) + \overline{K_z(w)} - 1$ in
`DiskHarmonicBergmanSpace 2` for `z ∈ Metric.ball (0 : ℂ) 1`. -/
def reproducingKernel (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : DiskHarmonicBergmanSpace 2 :=
  mkOfHarmonicOnNhd 2 (harmonicBergmanKernel z) (harmonicOnNhd_harmonicBergmanKernel hz)
    (memLp_harmonicBergmanKernel hz)

/-- Definitional expansion of `DiskHarmonicBergmanSpace.reproducingKernel`. -/
theorem reproducingKernel_def (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (w : ℂ) :
    reproducingKernel z hz w = (ball (0 : ℂ) 1).indicator (harmonicBergmanKernel z) w :=
  rfl

@[simp, grind =]
theorem reproducingKernel_apply_of_mem (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    reproducingKernel z hz w = harmonicBergmanKernel z w :=
  mkOfHarmonicOnNhd_apply_of_mem 2 (harmonicBergmanKernel z) _ _ hw

/-- Outside `Metric.ball (0 : ℂ) 1`, `reproducingKernel z hz` vanishes. -/
@[grind =]
theorem reproducingKernel_apply_of_notMem (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) {w : ℂ}
    (hw : w ∉ ball (0 : ℂ) 1) :
    reproducingKernel z hz w = 0 :=
  mkOfHarmonicOnNhd_apply_of_notMem 2 (harmonicBergmanKernel z) _ _ hw

/-- Decomposition of the harmonic reproducing kernel as
`ofBergman 2 (DiskBergmanSpace.reproducingKernel z hz) +`
`conjBergman 2 (DiskBergmanSpace.reproducingKernel z hz) - monomial 2 0`. -/
theorem reproducingKernel_eq_add_sub {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    reproducingKernel z hz =
      ofBergman 2 (DiskBergmanSpace.reproducingKernel z hz) +
        conjBergman 2 (DiskBergmanSpace.reproducingKernel z hz) - monomial 2 0 := by
  ext w hw
  simp [hw, harmonicBergmanKernel_def, diskBergmanKernel_conj_symm]

/-- **Reproducing-kernel property** of $b^2(\mathbb{D})$: for every `z ∈ Metric.ball (0 : ℂ) 1`
and `u : DiskHarmonicBergmanSpace 2`, `⟪reproducingKernel z hz, u⟫_ℂ = u z`. -/
theorem inner_reproducingKernel {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (u : DiskHarmonicBergmanSpace 2) :
    ⟪reproducingKernel z hz, u⟫_ℂ = u z := by
  obtain ⟨⟨f, g⟩, ⟨hf0, hu_eq⟩, _⟩ := existsUnique_decomp_ofBergman_add_conjBergman u
  dsimp only at hf0 hu_eq
  let kz := DiskBergmanSpace.reproducingKernel z hz
  have hkz0 : kz 0 = 1 := by
    simp [kz, mem_ball_self zero_lt_one, diskBergmanKernel_def]
  let m0 := DiskBergmanSpace.monomial 2 0
  have hm0_0 : m0 0 = 1 := by simp [m0, mem_ball_self zero_lt_one]
  have hm0_eq : monomial 2 0 = ofBergman 2 m0 := (ofBergman_monomial 0).symm
  have hm0_f : ⟪m0, f⟫_ℂ = 0 := by
    rw [DiskBergmanSpace.inner_monomial_eq_taylorCoeffCLM, DiskBergmanSpace.taylorCoeffCLM_apply]
    simp [hf0]
  rw [reproducingKernel_eq_add_sub hz, hm0_eq, hu_eq, inner_sub_left, inner_add_left,
    inner_add_right, inner_add_right, inner_add_right,
    inner_ofBergman_ofBergman, DiskBergmanSpace.inner_reproducingKernel hz f,
    inner_ofBergman_conjBergman, hkz0, star_one, one_mul,
    inner_conjBergman_ofBergman, hf0, zero_mul, zero_add,
    inner_conjBergman_conjBergman, ← inner_conj_symm (𝕜 := ℂ),
    DiskBergmanSpace.inner_reproducingKernel hz g,
    inner_ofBergman_ofBergman, hm0_f, inner_ofBergman_conjBergman, hm0_0, star_one, one_mul,
    zero_add]
  have hstar_add : (ofBergman 2 f + conjBergman 2 g) z = f z + star (g z) := rfl
  rw [← Complex.star_def, hstar_add]
  ring

end ReproducingKernel

end DiskHarmonicBergmanSpace

/-! ### Closed Harmonic Bergman Subspace and Orthogonal Projection $Q$ on $L^2(\mathbb{D})$ -/

section HarmonicBergmanProjectionL2

/-- The harmonic Bergman subspace $L_h^2(\mathbb{D}) \subseteq L^2(\mathbb{D}, \mathrm{d}A)$ as the
range of `DiskHarmonicBergmanSpace.toLpTwo`. -/
def harmonicBergmanSubmodule : Submodule ℂ (Lp ℂ 2 diskAreaMeasure) :=
  LinearMap.range DiskHarmonicBergmanSpace.toLpTwo.toLinearMap

/-- `Complex.harmonicBergmanSubmodule` is a closed subspace of `Lp ℂ 2 diskAreaMeasure`. -/
theorem isClosed_harmonicBergmanSubmodule :
    IsClosed (harmonicBergmanSubmodule : Set (Lp ℂ 2 diskAreaMeasure)) :=
  DiskHarmonicBergmanSpace.toLpTwo.isometry.isClosedEmbedding.isClosed_range

/-- `harmonicBergmanSubmodule` is complete as a closed subspace of `Lp ℂ 2 diskAreaMeasure`. -/
instance instCompleteSpaceHarmonicBergmanSubmodule : CompleteSpace harmonicBergmanSubmodule :=
  isClosed_harmonicBergmanSubmodule.completeSpace_coe

/-- Membership characterization for `Complex.harmonicBergmanSubmodule`. -/
theorem mem_harmonicBergmanSubmodule_iff {u : Lp ℂ 2 diskAreaMeasure} :
    u ∈ harmonicBergmanSubmodule ↔
      ∃ v : DiskHarmonicBergmanSpace 2, DiskHarmonicBergmanSpace.toLpTwo v = u :=
  Iff.rfl

/-- Canonical linear isometric equivalence between `DiskHarmonicBergmanSpace 2` and the closed
submodule `Complex.harmonicBergmanSubmodule`. -/
def harmonicBergmanSubspaceEquiv :
    DiskHarmonicBergmanSpace 2 ≃ₗᵢ[ℂ] harmonicBergmanSubmodule :=
  LinearIsometryEquiv.ofSurjective
    ({ toFun := fun v ↦ ⟨DiskHarmonicBergmanSpace.toLpTwo v, v, rfl⟩
       map_add' := fun u v ↦ Subtype.ext (map_add DiskHarmonicBergmanSpace.toLpTwo u v)
       map_smul' := fun c v ↦ Subtype.ext (map_smul DiskHarmonicBergmanSpace.toLpTwo c v)
       norm_map' := fun v ↦ DiskHarmonicBergmanSpace.toLpTwo.norm_map v } :
      DiskHarmonicBergmanSpace 2 →ₗᵢ[ℂ] harmonicBergmanSubmodule)
    fun ⟨_, v, hv⟩ ↦ ⟨v, Subtype.ext hv⟩

@[simp]
theorem harmonicBergmanSubspaceEquiv_apply (v : DiskHarmonicBergmanSpace 2) :
    (harmonicBergmanSubspaceEquiv v : Lp ℂ 2 diskAreaMeasure) =
      DiskHarmonicBergmanSpace.toLpTwo v :=
  rfl

@[simp]
theorem toLpTwo_harmonicBergmanSubspaceEquiv_symm (u : harmonicBergmanSubmodule) :
    DiskHarmonicBergmanSpace.toLpTwo (harmonicBergmanSubspaceEquiv.symm u) = u :=
  Subtype.ext_iff.mp (harmonicBergmanSubspaceEquiv.apply_symm_apply u)

/-- The orthogonal harmonic Bergman projection
$Q : L^2(\mathbb{D}, \mathrm{d}A) \to L^2(\mathbb{D}, \mathrm{d}A)$ onto
`Complex.harmonicBergmanSubmodule`. -/
def harmonicBergmanProj : Lp ℂ 2 diskAreaMeasure →L[ℂ] Lp ℂ 2 diskAreaMeasure :=
  harmonicBergmanSubmodule.starProjection

/-- Definitional expansion of `Complex.harmonicBergmanProj`. -/
theorem harmonicBergmanProj_def :
    harmonicBergmanProj = harmonicBergmanSubmodule.starProjection :=
  rfl

/-- The orthogonal harmonic Bergman projection viewed as a bounded operator
`Lp ℂ 2 diskAreaMeasure →L[ℂ] DiskHarmonicBergmanSpace 2`. -/
def harmonicBergmanProjSpace :
    Lp ℂ 2 diskAreaMeasure →L[ℂ] DiskHarmonicBergmanSpace 2 :=
  harmonicBergmanSubspaceEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    harmonicBergmanSubmodule.orthogonalProjectionOnto

/-- `harmonicBergmanProj f` is the image of `harmonicBergmanProjSpace f` under
`DiskHarmonicBergmanSpace.toLpTwo`. -/
theorem harmonicBergmanProj_eq_toLpTwo_harmonicBergmanProjSpace
    (f : Lp ℂ 2 diskAreaMeasure) :
    harmonicBergmanProj f = DiskHarmonicBergmanSpace.toLpTwo (harmonicBergmanProjSpace f) := by
  rw [harmonicBergmanProj_def, Submodule.starProjection_apply]
  change (harmonicBergmanSubmodule.orthogonalProjectionOnto f : Lp ℂ 2 diskAreaMeasure) =
    DiskHarmonicBergmanSpace.toLpTwo
      (harmonicBergmanSubspaceEquiv.symm (harmonicBergmanSubmodule.orthogonalProjectionOnto f))
  rw [toLpTwo_harmonicBergmanSubspaceEquiv_symm]

/-- `harmonicBergmanProj f` belongs to `Complex.harmonicBergmanSubmodule`. -/
theorem harmonicBergmanProj_apply_mem (f : Lp ℂ 2 diskAreaMeasure) :
    harmonicBergmanProj f ∈ harmonicBergmanSubmodule := by
  rw [harmonicBergmanProj_def]
  exact Submodule.starProjection_apply_mem harmonicBergmanSubmodule f

/-- Idempotence of `Complex.harmonicBergmanProj`:
`harmonicBergmanProj (harmonicBergmanProj f) = harmonicBergmanProj f`. -/
theorem harmonicBergmanProj_idempotent (f : Lp ℂ 2 diskAreaMeasure) :
    harmonicBergmanProj (harmonicBergmanProj f) = harmonicBergmanProj f := by
  rw [harmonicBergmanProj_def]
  exact Submodule.starProjection_eq_self_iff.mpr
    (Submodule.starProjection_apply_mem harmonicBergmanSubmodule f)

/-- `Complex.harmonicBergmanProj` is self-adjoint on `Lp ℂ 2 diskAreaMeasure`. -/
theorem harmonicBergmanProj_isSelfAdjoint : IsSelfAdjoint harmonicBergmanProj :=
  isSelfAdjoint_starProjection harmonicBergmanSubmodule

/-- Self-adjointness inner-product identity for `Complex.harmonicBergmanProj`:
`⟪harmonicBergmanProj f, g⟫_ℂ = ⟪f, harmonicBergmanProj g⟫_ℂ`. -/
theorem inner_harmonicBergmanProj_left (f g : Lp ℂ 2 diskAreaMeasure) :
    ⟪harmonicBergmanProj f, g⟫_ℂ = ⟪f, harmonicBergmanProj g⟫_ℂ :=
  Submodule.inner_starProjection_left_eq_right harmonicBergmanSubmodule f g

/-- `Complex.harmonicBergmanProj` fixes elements of `Complex.harmonicBergmanSubmodule`. -/
theorem harmonicBergmanProj_eq_self_of_mem {f : Lp ℂ 2 diskAreaMeasure}
    (hf : f ∈ harmonicBergmanSubmodule) :
    harmonicBergmanProj f = f := by
  rw [harmonicBergmanProj_def]
  exact Submodule.starProjection_eq_self_iff.mpr hf

/-- `Complex.harmonicBergmanProjSpace` is a left inverse to
`DiskHarmonicBergmanSpace.toLpTwo`. -/
@[simp]
theorem harmonicBergmanProjSpace_toLpTwo (v : DiskHarmonicBergmanSpace 2) :
    harmonicBergmanProjSpace (DiskHarmonicBergmanSpace.toLpTwo v) = v := by
  apply DiskHarmonicBergmanSpace.toLpTwo_injective
  rw [← harmonicBergmanProj_eq_toLpTwo_harmonicBergmanProjSpace]
  exact harmonicBergmanProj_eq_self_of_mem ⟨v, rfl⟩

end HarmonicBergmanProjectionL2

/-! ### Integral Harmonic Bergman Projection on $L^1(\mathbb{D}, \mathrm{d}A)$ and Agreement -/

section HarmonicBergmanProjectionL1

/-- Integral harmonic Bergman projection
$(Q f)(z) = (P f)(z) + \overline{(P \bar{f})(z)} - (P f)(0)$. -/
def harmonicBergmanProjL1Fun (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  bergmanProjL1Fun f z + star (bergmanProjL1Fun (fun w ↦ star (f w)) z) - bergmanProjL1Fun f 0

/-- Definitional expansion of `Complex.harmonicBergmanProjL1Fun`. -/
theorem harmonicBergmanProjL1Fun_def (f : ℂ → ℂ) (z : ℂ) :
    harmonicBergmanProjL1Fun f z =
      bergmanProjL1Fun f z + star (bergmanProjL1Fun (fun w ↦ star (f w)) z) -
        bergmanProjL1Fun f 0 :=
  rfl

/-- Harmonicity of `harmonicBergmanProjL1Fun f` on `Metric.ball (0 : ℂ) 1` for every
`Integrable f diskAreaMeasure`. -/
theorem harmonicOnNhd_harmonicBergmanProjL1Fun {f : ℂ → ℂ}
    (hf : Integrable f diskAreaMeasure) :
    InnerProductSpace.HarmonicOnNhd (harmonicBergmanProjL1Fun f) (ball (0 : ℂ) 1) := by
  have hf_star : Integrable (fun w ↦ star (f w)) diskAreaMeasure :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hf
  have h1 : InnerProductSpace.HarmonicOnNhd (bergmanProjL1Fun f) (ball (0 : ℂ) 1) :=
    harmonicOnNhd_of_diff isOpen_ball (differentiableOn_bergmanProjL1Fun hf)
  have h2 : InnerProductSpace.HarmonicOnNhd
      (fun z ↦ star (bergmanProjL1Fun (fun w ↦ star (f w)) z)) (ball (0 : ℂ) 1) :=
    harmonicOnNhd_conj_iff.mpr
      (harmonicOnNhd_of_diff isOpen_ball (differentiableOn_bergmanProjL1Fun hf_star))
  exact (h1.add h2).sub (InnerProductSpace.harmonicOnNhd_const _)

/-- Conjugation equivariance of `Complex.harmonicBergmanProjL1Fun`. -/
theorem harmonicBergmanProjL1Fun_star (f : ℂ → ℂ) (z : ℂ) :
    harmonicBergmanProjL1Fun (fun w ↦ star (f w)) z = star (harmonicBergmanProjL1Fun f z) := by
  rw [harmonicBergmanProjL1Fun_def, harmonicBergmanProjL1Fun_def]
  simp only [star_star, bergmanProjL1Fun_conj_zero, star_sub, star_add]
  ring

/-- Additivity of `Complex.harmonicBergmanProjL1Fun` on `Metric.ball (0 : ℂ) 1` for integrable
functions. -/
theorem harmonicBergmanProjL1Fun_add {f g : ℂ → ℂ}
    (hf : Integrable f diskAreaMeasure) (hg : Integrable g diskAreaMeasure)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicBergmanProjL1Fun (f + g) z =
      harmonicBergmanProjL1Fun f z + harmonicBergmanProjL1Fun g z := by
  have hf_star : Integrable (fun w ↦ star (f w)) diskAreaMeasure :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hf
  have hg_star : Integrable (fun w ↦ star (g w)) diskAreaMeasure :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hg
  have hadd : ∀ u ∈ ball (0 : ℂ) 1,
      bergmanProjL1Fun (f + g) u = bergmanProjL1Fun f u + bergmanProjL1Fun g u := fun u hu ↦ by
    rw [bergmanProjL1Fun_def, bergmanProjL1Fun_def, bergmanProjL1Fun_def,
      ← integral_add (integrable_bergmanKernel_div hf hu) (integrable_bergmanKernel_div hg hu)]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp [Pi.add_apply, add_div]
  have hadd_star : bergmanProjL1Fun (fun w ↦ star ((f + g) w)) z =
      bergmanProjL1Fun (fun w ↦ star (f w)) z + bergmanProjL1Fun (fun w ↦ star (g w)) z := by
    rw [bergmanProjL1Fun_def, bergmanProjL1Fun_def, bergmanProjL1Fun_def,
      ← integral_add (integrable_bergmanKernel_div hf_star hz)
        (integrable_bergmanKernel_div hg_star hz)]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp [Pi.add_apply, star_add, add_div]
  rw [harmonicBergmanProjL1Fun_def, harmonicBergmanProjL1Fun_def, harmonicBergmanProjL1Fun_def,
    hadd z hz, hadd 0 (mem_ball_self zero_lt_one), hadd_star, star_add]
  ring

/-- `ℂ`-homogeneity of `Complex.harmonicBergmanProjL1Fun`. -/
theorem harmonicBergmanProjL1Fun_const_mul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    harmonicBergmanProjL1Fun (fun w ↦ c * f w) z = c * harmonicBergmanProjL1Fun f z := by
  have hmul : ∀ u : ℂ, bergmanProjL1Fun (fun w ↦ c * f w) u = c * bergmanProjL1Fun f u :=
    fun u ↦ by
      rw [bergmanProjL1Fun_def, bergmanProjL1Fun_def, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      simp [mul_div_assoc]
  have hmul_star : bergmanProjL1Fun (fun w ↦ star (c * f w)) z =
      star c * bergmanProjL1Fun (fun w ↦ star (f w)) z := by
    rw [bergmanProjL1Fun_def, bergmanProjL1Fun_def, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp [star_mul', mul_div_assoc]
  rw [harmonicBergmanProjL1Fun_def, harmonicBergmanProjL1Fun_def, hmul z, hmul 0, hmul_star,
    star_mul', star_star]
  ring

private lemma norm_harmonicBergmanProjL1Fun_sub_le {f₁ f₂ : ℂ → ℂ}
    (hf₁ : Integrable f₁ diskAreaMeasure) (hf₂ : Integrable f₂ diskAreaMeasure)
    {K : Set ℂ} {ρ : ℝ} (hK : K ⊆ closedBall (0 : ℂ) ρ) (hρ : ρ < 1)
    {z : ℂ} (hz : z ∈ K) :
    ‖harmonicBergmanProjL1Fun f₁ z - harmonicBergmanProjL1Fun f₂ z‖ ≤
      (2 * (1 - ρ)⁻¹ ^ 2 + 1) * ∫ w, ‖f₁ w - f₂ w‖ ∂diskAreaMeasure := by
  have h1 := norm_bergmanProjL1Fun_sub_le hf₁ hf₂ hK hρ hz
  have hf₁_star : Integrable (fun w ↦ star (f₁ w)) diskAreaMeasure :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hf₁
  have hf₂_star : Integrable (fun w ↦ star (f₂ w)) diskAreaMeasure :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hf₂
  have h2 := norm_bergmanProjL1Fun_sub_le hf₁_star hf₂_star hK hρ hz
  have h2_eq : ∫ w, ‖star (f₁ w) - star (f₂ w)‖ ∂diskAreaMeasure =
      ∫ w, ‖f₁ w - f₂ w‖ ∂diskAreaMeasure := by
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [← star_sub, norm_star]
  rw [h2_eq] at h2
  have h0_mem : (0 : ℂ) ∈ ({0} : Set ℂ) := mem_singleton 0
  have h0_sub : ({0} : Set ℂ) ⊆ closedBall (0 : ℂ) 0 := by simp
  have h3 := norm_bergmanProjL1Fun_sub_le hf₁ hf₂ h0_sub zero_lt_one h0_mem
  rw [sub_zero, inv_one, one_pow, one_mul] at h3
  have hstar_norm : ‖star (bergmanProjL1Fun (fun w ↦ star (f₁ w)) z) -
      star (bergmanProjL1Fun (fun w ↦ star (f₂ w)) z)‖ ≤
      (1 - ρ)⁻¹ ^ 2 * ∫ w, ‖f₁ w - f₂ w‖ ∂diskAreaMeasure := by
    rw [← star_sub, norm_star]; exact h2
  have hdecomp : harmonicBergmanProjL1Fun f₁ z - harmonicBergmanProjL1Fun f₂ z =
      (bergmanProjL1Fun f₁ z - bergmanProjL1Fun f₂ z) +
        (star (bergmanProjL1Fun (fun w ↦ star (f₁ w)) z) -
          star (bergmanProjL1Fun (fun w ↦ star (f₂ w)) z)) -
        (bergmanProjL1Fun f₁ 0 - bergmanProjL1Fun f₂ 0) := by
    rw [harmonicBergmanProjL1Fun_def, harmonicBergmanProjL1Fun_def]; ring
  rw [hdecomp]
  calc
    ‖(bergmanProjL1Fun f₁ z - bergmanProjL1Fun f₂ z) +
        (star (bergmanProjL1Fun (fun w ↦ star (f₁ w)) z) -
          star (bergmanProjL1Fun (fun w ↦ star (f₂ w)) z)) -
        (bergmanProjL1Fun f₁ 0 - bergmanProjL1Fun f₂ 0)‖
        ≤ ‖bergmanProjL1Fun f₁ z - bergmanProjL1Fun f₂ z‖ +
            ‖star (bergmanProjL1Fun (fun w ↦ star (f₁ w)) z) -
              star (bergmanProjL1Fun (fun w ↦ star (f₂ w)) z)‖ +
            ‖bergmanProjL1Fun f₁ 0 - bergmanProjL1Fun f₂ 0‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ (1 - ρ)⁻¹ ^ 2 * ∫ w, ‖f₁ w - f₂ w‖ ∂diskAreaMeasure +
          (1 - ρ)⁻¹ ^ 2 * ∫ w, ‖f₁ w - f₂ w‖ ∂diskAreaMeasure +
          ∫ w, ‖f₁ w - f₂ w‖ ∂diskAreaMeasure := by gcongr
    _ = (2 * (1 - ρ)⁻¹ ^ 2 + 1) * ∫ w, ‖f₁ w - f₂ w‖ ∂diskAreaMeasure := by ring

/-- The $L^1(\mathbb{D}, \mathrm{d}A) \to \mathrm{Harm}(\mathbb{D})$ integral harmonic Bergman
projection as a $\mathbb{C}$-linear map into `C(↥(Metric.ball (0 : ℂ) 1), ℂ)` equipped with the
compact-open topology. -/
def harmonicBergmanProjL1 :
    Lp ℂ 1 diskAreaMeasure →ₗ[ℂ] C(↥(ball (0 : ℂ) 1), ℂ) where
  toFun f :=
    { toFun := fun z ↦ harmonicBergmanProjL1Fun (f : ℂ → ℂ) z.1
      continuous_toFun :=
        (continuousOn_iff_continuous_domRestrict.mp
          (harmonicOnNhd_harmonicBergmanProjL1Fun (L1.integrable_coeFn f)).continuousOn) }
  map_add' f g := by
    ext z
    have hcongr : ∀ u ∈ ball (0 : ℂ) 1,
        bergmanProjL1Fun ((f + g : Lp ℂ 1 diskAreaMeasure) : ℂ → ℂ) u =
          bergmanProjL1Fun ((f : ℂ → ℂ) + (g : ℂ → ℂ)) u := fun u _ ↦ by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add f g] with w hw
      rw [hw, Pi.add_apply]
    have hcongr_star :
        bergmanProjL1Fun (fun w ↦ star (((f + g : Lp ℂ 1 diskAreaMeasure) : ℂ → ℂ) w)) z.1 =
          bergmanProjL1Fun (fun w ↦ star (((f : ℂ → ℂ) + (g : ℂ → ℂ)) w)) z.1 := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add f g] with w hw
      rw [hw, Pi.add_apply]
    change harmonicBergmanProjL1Fun ((f + g : Lp ℂ 1 diskAreaMeasure) : ℂ → ℂ) z.1 =
      harmonicBergmanProjL1Fun (f : ℂ → ℂ) z.1 + harmonicBergmanProjL1Fun (g : ℂ → ℂ) z.1
    rw [harmonicBergmanProjL1Fun_def, hcongr z.1 z.2, hcongr 0 (mem_ball_self zero_lt_one),
      hcongr_star, ← harmonicBergmanProjL1Fun_def,
      harmonicBergmanProjL1Fun_add (L1.integrable_coeFn f) (L1.integrable_coeFn g) z.2]
  map_smul' c f := by
    ext z
    have hcongr : ∀ u ∈ ball (0 : ℂ) 1,
        bergmanProjL1Fun ((c • f : Lp ℂ 1 diskAreaMeasure) : ℂ → ℂ) u =
          bergmanProjL1Fun (fun w ↦ c * (f : ℂ → ℂ) w) u := fun u _ ↦ by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c f] with w hw
      rw [hw, Pi.smul_apply, smul_eq_mul]
    have hcongr_star :
        bergmanProjL1Fun (fun w ↦ star (((c • f : Lp ℂ 1 diskAreaMeasure) : ℂ → ℂ) w)) z.1 =
          bergmanProjL1Fun (fun w ↦ star (c * (f : ℂ → ℂ) w)) z.1 := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c f] with w hw
      rw [hw, Pi.smul_apply, smul_eq_mul]
    change harmonicBergmanProjL1Fun ((c • f : Lp ℂ 1 diskAreaMeasure) : ℂ → ℂ) z.1 =
      c * harmonicBergmanProjL1Fun (f : ℂ → ℂ) z.1
    rw [harmonicBergmanProjL1Fun_def, hcongr z.1 z.2, hcongr 0 (mem_ball_self zero_lt_one),
      hcongr_star, ← harmonicBergmanProjL1Fun_def, harmonicBergmanProjL1Fun_const_mul]

/-- Definitional expansion of `Complex.harmonicBergmanProjL1`. -/
theorem harmonicBergmanProjL1_def (f : Lp ℂ 1 diskAreaMeasure) (z : ↥(ball (0 : ℂ) 1)) :
    harmonicBergmanProjL1 f z = harmonicBergmanProjL1Fun (f : ℂ → ℂ) z.1 :=
  rfl

@[simp, grind =]
theorem harmonicBergmanProjL1_apply (f : Lp ℂ 1 diskAreaMeasure) (z : ↥(ball (0 : ℂ) 1)) :
    harmonicBergmanProjL1 f z = harmonicBergmanProjL1Fun (f : ℂ → ℂ) z.1 :=
  rfl

private lemma L1_dist_eq_integral_norm' (g f : Lp ℂ 1 diskAreaMeasure) :
    dist g f = ∫ w, ‖g w - f w‖ ∂diskAreaMeasure := by
  rw [dist_eq_norm, L1.norm_sub_eq_lintegral]
  have hint : Integrable (fun w ↦ ‖g w - f w‖) diskAreaMeasure :=
    ((L1.integrable_coeFn g).sub (L1.integrable_coeFn f)).norm
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
    hint.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun w ↦ ?_
  rw [ofReal_norm]

/-- Continuity of `Complex.harmonicBergmanProjL1` from `Lp ℂ 1 diskAreaMeasure` into
`C(↥(Metric.ball (0 : ℂ) 1), ℂ)` with the compact-open topology. -/
theorem continuous_harmonicBergmanProjL1 :
    Continuous
      (harmonicBergmanProjL1 : Lp ℂ 1 diskAreaMeasure → C(↥(ball (0 : ℂ) 1), ℂ)) := by
  rw [continuous_iff_continuousAt]
  intro f
  change Tendsto harmonicBergmanProjL1 (𝓝 f) (𝓝 (harmonicBergmanProjL1 f))
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  by_cases hne : K.Nonempty
  · have hK_val : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
    obtain ⟨z₀, hz₀_mem, hmax⟩ := hK_val.exists_isMaxOn (hne.image _) continuous_norm.continuousOn
    obtain ⟨w₀, _, rfl⟩ := hz₀_mem
    have hρ : ‖w₀.1‖ < 1 := mem_ball_zero_iff.mp w₀.2
    have h1ρ : 0 < 1 - ‖w₀.1‖ := sub_pos.mpr hρ
    let M : ℝ := 2 * (1 - ‖w₀.1‖)⁻¹ ^ 2 + 1
    have hM : 0 < M := by positivity
    have hK_sub : Subtype.val '' K ⊆ closedBall (0 : ℂ) ‖w₀.1‖ := fun z hz ↦
      mem_closedBall_zero_iff.mpr (hmax hz)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let δ : ℝ := ε / M
    have hδ : 0 < δ := div_pos hε hM
    filter_upwards [Metric.ball_mem_nhds f hδ] with g hg z hz
    have hdist_lt : ∫ w, ‖g w - f w‖ ∂diskAreaMeasure < δ := by
      rw [← L1_dist_eq_integral_norm' g f]
      exact Metric.mem_ball.mp hg
    have hle := norm_harmonicBergmanProjL1Fun_sub_le (L1.integrable_coeFn g)
      (L1.integrable_coeFn f) hK_sub hρ (mem_image_of_mem Subtype.val hz)
    rw [dist_eq_norm, norm_sub_rev, harmonicBergmanProjL1_apply, harmonicBergmanProjL1_apply]
    calc ‖harmonicBergmanProjL1Fun (g : ℂ → ℂ) z.1 -
          harmonicBergmanProjL1Fun (f : ℂ → ℂ) z.1‖
        ≤ M * ∫ w, ‖g w - f w‖ ∂diskAreaMeasure := hle
      _ < M * δ := mul_lt_mul_of_pos_left hdist_lt hM
      _ = ε := mul_div_cancel₀ ε hM.ne'
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    exact tendstoUniformlyOn_empty

/-- On `Lp ℂ 2 diskAreaMeasure`, `harmonicBergmanProjSpace f` agrees everywhere on
`Metric.ball (0 : ℂ) 1` with `harmonicBergmanProjL1Fun (f : ℂ → ℂ)`. -/
theorem harmonicBergmanProjSpace_eq_harmonicBergmanProjL1Fun (f : Lp ℂ 2 diskAreaMeasure)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicBergmanProjSpace f z = harmonicBergmanProjL1Fun (f : ℂ → ℂ) z := by
  have hk_mem : DiskHarmonicBergmanSpace.toLpTwo
      (DiskHarmonicBergmanSpace.reproducingKernel z hz) ∈ harmonicBergmanSubmodule :=
    ⟨DiskHarmonicBergmanSpace.reproducingKernel z hz, rfl⟩
  have hid : harmonicBergmanProjSpace f z =
      ⟪DiskHarmonicBergmanSpace.toLpTwo
        (DiskHarmonicBergmanSpace.reproducingKernel z hz), f⟫_ℂ := by
    calc harmonicBergmanProjSpace f z
        = ⟪DiskHarmonicBergmanSpace.reproducingKernel z hz,
            harmonicBergmanProjSpace f⟫_ℂ :=
          (DiskHarmonicBergmanSpace.inner_reproducingKernel hz (harmonicBergmanProjSpace f)).symm
      _ = ⟪DiskHarmonicBergmanSpace.toLpTwo (DiskHarmonicBergmanSpace.reproducingKernel z hz),
            DiskHarmonicBergmanSpace.toLpTwo (harmonicBergmanProjSpace f)⟫_ℂ := rfl
      _ = ⟪DiskHarmonicBergmanSpace.toLpTwo (DiskHarmonicBergmanSpace.reproducingKernel z hz),
            harmonicBergmanProj f⟫_ℂ := by
          rw [harmonicBergmanProj_eq_toLpTwo_harmonicBergmanProjSpace]
      _ = ⟪harmonicBergmanProj
            (DiskHarmonicBergmanSpace.toLpTwo (DiskHarmonicBergmanSpace.reproducingKernel z hz)),
            f⟫_ℂ := (inner_harmonicBergmanProj_left _ _).symm
      _ = ⟪DiskHarmonicBergmanSpace.toLpTwo (DiskHarmonicBergmanSpace.reproducingKernel z hz),
            f⟫_ℂ := by
          rw [harmonicBergmanProj_eq_self_of_mem hk_mem]
  have hf_int : Integrable (f : ℂ → ℂ) diskAreaMeasure :=
    (Lp.memLp f).integrable one_le_two
  have hf_star_int : Integrable (fun w ↦ star (f w)) diskAreaMeasure :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hf_int
  have h1 : Integrable (fun w ↦ f w / (1 - z * star w) ^ 2) diskAreaMeasure :=
    integrable_bergmanKernel_div hf_int hz
  have h2 : Integrable (fun w ↦ f w / (1 - star z * w) ^ 2) diskAreaMeasure := by
    have hconj :
        Integrable (fun w ↦ star (star (f w) / (1 - z * star w) ^ 2)) diskAreaMeasure :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp
        (integrable_bergmanKernel_div hf_star_int hz)
    refine hconj.congr (Eventually.of_forall fun w ↦ ?_)
    simp [star_div₀, star_pow, star_sub, star_mul']
  have hrhs : harmonicBergmanProjL1Fun (f : ℂ → ℂ) z =
      ∫ w, harmonicBergmanKernel z w * f w ∂diskAreaMeasure := by
    rw [harmonicBergmanProjL1Fun_def, bergmanProjL1Fun_def, bergmanProjL1Fun_def,
      bergmanProjL1Fun_zero]
    have hstar_int : star (∫ w, star (f w) / (1 - z * star w) ^ 2 ∂diskAreaMeasure) =
        ∫ w, f w / (1 - star z * w) ^ 2 ∂diskAreaMeasure := by
      change (Complex.conjCLE : ℂ →L[ℝ] ℂ)
        (∫ w, star (f w) / (1 - z * star w) ^ 2 ∂diskAreaMeasure) = _
      rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
        (integrable_bergmanKernel_div hf_star_int hz)]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      simp
    have hadd_sub :
        (∫ w, f w / (1 - z * star w) ^ 2 ∂diskAreaMeasure +
          ∫ w, f w / (1 - star z * w) ^ 2 ∂diskAreaMeasure) - ∫ w, f w ∂diskAreaMeasure =
        ∫ w, (f w / (1 - z * star w) ^ 2 + f w / (1 - star z * w) ^ 2 - f w) ∂diskAreaMeasure := by
      rw [← integral_add h1 h2]
      exact (integral_sub (h1.add h2) hf_int).symm
    rw [hstar_int, hadd_sub]
    refine integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun w _ ↦ ?_)
    dsimp only
    rw [harmonicBergmanKernel_def, diskBergmanKernel_def, diskBergmanKernel_def]
    simp only [inv_pow, div_eq_mul_inv]
    ring
  rw [hid, hrhs, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [DiskHarmonicBergmanSpace.toLpTwo_coeFn_ae
      (DiskHarmonicBergmanSpace.reproducingKernel z hz), ae_mem_ball_diskAreaMeasure] with w hkw hw
  rw [hkw, RCLike.inner_apply, mul_comm,
    DiskHarmonicBergmanSpace.reproducingKernel_apply_of_mem z hz hw,
    ← Complex.star_def, harmonicBergmanKernel_conj]

/-- `harmonicBergmanProj f` agrees almost everywhere under `Complex.diskAreaMeasure` with
`harmonicBergmanProjL1Fun (f : ℂ → ℂ)`. -/
theorem harmonicBergmanProj_coeFn_ae (f : Lp ℂ 2 diskAreaMeasure) :
    (harmonicBergmanProj f : ℂ → ℂ) =ᵐ[diskAreaMeasure] harmonicBergmanProjL1Fun (f : ℂ → ℂ) := by
  filter_upwards [DiskHarmonicBergmanSpace.toLpTwo_coeFn_ae (harmonicBergmanProjSpace f),
    ae_mem_ball_diskAreaMeasure] with z hz hball
  rw [harmonicBergmanProj_eq_toLpTwo_harmonicBergmanProjSpace, hz,
    harmonicBergmanProjSpace_eq_harmonicBergmanProjL1Fun f hball]

/-- Pointwise relation between the $L^2$ harmonic Bergman projection $Q$ and the holomorphic
Bergman projection $P$: $Q(f)(z) = P(f)(z) + \overline{P(\bar{f})(z)} - P(f)(0)$ for
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem harmonicBergmanProjSpace_apply_eq_bergmanProjSpace (f : Lp ℂ 2 diskAreaMeasure)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicBergmanProjSpace f z =
      bergmanProjSpace f z + star (bergmanProjSpace (star f) z) - bergmanProjSpace f 0 := by
  rw [harmonicBergmanProjSpace_eq_harmonicBergmanProjL1Fun f hz, harmonicBergmanProjL1Fun_def,
    bergmanProjSpace_eq_bergmanProjL1Fun f hz,
    bergmanProjSpace_eq_bergmanProjL1Fun f (mem_ball_self zero_lt_one),
    bergmanProjSpace_eq_bergmanProjL1Fun (star f) hz]
  have hcongr : bergmanProjL1Fun (fun w ↦ star (f w)) z =
      bergmanProjL1Fun ((star f : Lp ℂ 2 diskAreaMeasure) : ℂ → ℂ) z := by
    rw [bergmanProjL1Fun_def, bergmanProjL1Fun_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_star f] with w hw
    rw [hw, Pi.star_apply]
  rw [hcongr]

/-- Conjugation equivariance of the $L^2$ harmonic Bergman projection:
`harmonicBergmanProjSpace (star f) =`
`DiskHarmonicBergmanSpace.conjMap 2 (harmonicBergmanProjSpace f)`. -/
theorem harmonicBergmanProjSpace_star (f : Lp ℂ 2 diskAreaMeasure) :
    harmonicBergmanProjSpace (star f) =
      DiskHarmonicBergmanSpace.conjMap 2 (harmonicBergmanProjSpace f) := by
  ext z hz
  rw [harmonicBergmanProjSpace_eq_harmonicBergmanProjL1Fun (star f) hz,
    DiskHarmonicBergmanSpace.conjMap_apply_of_mem _ hz,
    harmonicBergmanProjSpace_eq_harmonicBergmanProjL1Fun f hz,
    ← harmonicBergmanProjL1Fun_star]
  have hcongr : ∀ u : ℂ,
      bergmanProjL1Fun ((star f : Lp ℂ 2 diskAreaMeasure) : ℂ → ℂ) u =
        bergmanProjL1Fun (fun w ↦ star (f w)) u := fun u ↦ by
    rw [bergmanProjL1Fun_def, bergmanProjL1Fun_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_star f] with w hw
    rw [hw, Pi.star_apply]
  have hcongr_star :
      bergmanProjL1Fun (fun w ↦ star (((star f : Lp ℂ 2 diskAreaMeasure) : ℂ → ℂ) w)) z =
        bergmanProjL1Fun (fun w ↦ star (star (f w))) z := by
    rw [bergmanProjL1Fun_def, bergmanProjL1Fun_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_star f] with w hw
    rw [hw, Pi.star_apply]
  rw [harmonicBergmanProjL1Fun_def, hcongr z, hcongr 0, hcongr_star, ← harmonicBergmanProjL1Fun_def]

/-- Explicit harmonic Bergman projection formula for monomial products $z^p \bar{z}^q$:
for `z ∈ Metric.ball (0 : ℂ) 1`, `harmonicBergmanProjL1Fun (fun w ↦ w ^ p * star w ^ q) z` equals
`((p - q + 1 : ℝ) / (p + 1 : ℝ) : ℂ) * z ^ (p - q)` when `q ≤ p` and
`((q - p + 1 : ℝ) / (q + 1 : ℝ) : ℂ) * star z ^ (q - p)` when `p < q`. -/
theorem harmonicBergmanProjL1Fun_pow_mul_star_pow (p q : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicBergmanProjL1Fun (fun w ↦ w ^ p * star w ^ q) z =
      if q ≤ p then (((p - q + 1 : ℝ) / (p + 1 : ℝ) : ℝ) : ℂ) * z ^ (p - q)
      else (((q - p + 1 : ℝ) / (q + 1 : ℝ) : ℝ) : ℂ) * star z ^ (q - p) := by
  have h1 := bergmanProjL1Fun_pow_mul_star_pow p q hz
  have h0 := bergmanProjL1Fun_pow_mul_star_pow p q (mem_ball_self zero_lt_one)
  have hstar_fun : (fun w : ℂ ↦ star (w ^ p * star w ^ q)) = fun w : ℂ ↦ w ^ q * star w ^ p := by
    ext w; simp [mul_comm]
  have h2 := bergmanProjL1Fun_pow_mul_star_pow q p hz
  rw [harmonicBergmanProjL1Fun_def, hstar_fun, h1, h2, h0]
  by_cases hqp : q ≤ p
  · simp only [hqp, ↓reduceIte]
    by_cases hpq : p ≤ q
    · have heq : p = q := le_antisymm hpq hqp
      subst heq
      simp
    · have hne : p - q ≠ 0 := by omega
      simp [hpq, zero_pow hne]
  · have hpq : p ≤ q := by omega
    simp [hqp, hpq, star_pow]

/-- `Complex.harmonicBergmanProjSpace` applied to the $L^2$ monomial product $z^p \bar{z}^q$. -/
theorem harmonicBergmanProjSpace_pow_mul_star_pow (p q : ℕ) :
    harmonicBergmanProjSpace
        ((memLp_pow_mul_star_pow p q).toLp (fun w : ℂ ↦ w ^ p * star w ^ q)) =
      if q ≤ p then
        (((p - q + 1 : ℝ) / (p + 1 : ℝ) : ℝ) : ℂ) •
          DiskHarmonicBergmanSpace.monomial 2 (p - q)
      else
        (((q - p + 1 : ℝ) / (q + 1 : ℝ) : ℝ) : ℂ) •
          DiskHarmonicBergmanSpace.conjMonomial 2 (q - p) := by
  ext z hz
  rw [harmonicBergmanProjSpace_eq_harmonicBergmanProjL1Fun _ hz]
  have hcongr : ∀ u : ℂ,
      bergmanProjL1Fun
          (((memLp_pow_mul_star_pow p q).toLp (fun w : ℂ ↦ w ^ p * star w ^ q) : ℂ → ℂ)) u =
        bergmanProjL1Fun (fun w ↦ w ^ p * star w ^ q) u := fun u ↦ by
    rw [bergmanProjL1Fun_def, bergmanProjL1Fun_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_pow_mul_star_pow p q).coeFn_toLp] with w hw
    rw [hw]
  have hcongr_star :
      bergmanProjL1Fun (fun w ↦ star
          (((memLp_pow_mul_star_pow p q).toLp (fun w : ℂ ↦ w ^ p * star w ^ q) : ℂ → ℂ) w)) z =
        bergmanProjL1Fun (fun w ↦ star (w ^ p * star w ^ q)) z := by
    rw [bergmanProjL1Fun_def, bergmanProjL1Fun_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_pow_mul_star_pow p q).coeFn_toLp] with w hw
    rw [hw]
  rw [harmonicBergmanProjL1Fun_def, hcongr z, hcongr 0,
    hcongr_star, ← harmonicBergmanProjL1Fun_def,
    harmonicBergmanProjL1Fun_pow_mul_star_pow p q hz]
  split_ifs with h <;> simp [hz]

/-- `Complex.harmonicBergmanProj` applied to the $L^2$ monomial product $z^p \bar{z}^q$. -/
theorem harmonicBergmanProj_pow_mul_star_pow (p q : ℕ) :
    harmonicBergmanProj
        ((memLp_pow_mul_star_pow p q).toLp (fun w : ℂ ↦ w ^ p * star w ^ q)) =
      if q ≤ p then
        (((p - q + 1 : ℝ) / (p + 1 : ℝ) : ℝ) : ℂ) •
          DiskHarmonicBergmanSpace.toLpTwo (DiskHarmonicBergmanSpace.monomial 2 (p - q))
      else
        (((q - p + 1 : ℝ) / (q + 1 : ℝ) : ℝ) : ℂ) •
          DiskHarmonicBergmanSpace.toLpTwo (DiskHarmonicBergmanSpace.conjMonomial 2 (q - p)) := by
  rw [harmonicBergmanProj_eq_toLpTwo_harmonicBergmanProjSpace,
    harmonicBergmanProjSpace_pow_mul_star_pow]
  split_ifs <;> simp

end HarmonicBergmanProjectionL1

end Complex

end
