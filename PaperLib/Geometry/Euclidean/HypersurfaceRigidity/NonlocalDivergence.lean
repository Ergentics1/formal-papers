module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import PaperLib.Geometry.HypersurfaceRigidity.EuclideanMeanCurvature

import PaperLib.Geometry.HypersurfaceRigidity.AnisotropicMinkowski
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Ball

/-!
# Regularized Nonlocal Divergence Representation on $C^2$ Domains

Boundary divergence representation of the principal-value Riesz signed-indicator kernel on $C^2$
bounded open subsets of $\mathbb{R}^{m+1}$ ($m \ge 1$) for $s \in (0, 1/2)$.

## Main declarations

* `div_rieszKernelField`: pointwise divergence of the Riesz kernel vector field away from $p$.
* `integrableOn_inv_norm_rpow_compl_ball_riesz`: exterior integrability of the Riesz kernel.
* `integrableOn_rieszBoundaryKernel_c2BoundedOpen`: integrability of
  $x \mapsto \langle x - p, \nu(x)\rangle / \|x - p\|^{m+1+2s}$ on $\partial\Omega$ with respect
  to `Measure.euclideanHausdorffMeasure m`.
* `tendsto_rieszPrincipalValue_boundary_c2BoundedOpen`: convergence of the truncated signed
  indicator Riesz integral as $\varepsilon \to 0^+$ to the boundary integral multiplied by $s^{-1}$.
-/

public section

open Filter HypersurfaceRigidity MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise

namespace PaperLib.HypersurfaceRigidity

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable def rieszSign {n : ℕ} (Ω : Set (Euc n)) (x : Euc n) : ℝ :=
  1 - 2 * Ω.indicator (fun _ ↦ (1 : ℝ)) x

private lemma abs_rieszSign {n : ℕ} (Ω : Set (Euc n)) (x : Euc n) : |rieszSign Ω x| = 1 := by
  by_cases h : x ∈ Ω <;> simp [rieszSign, h]
  norm_num

private lemma measurable_rieszSign {n : ℕ} {Ω : Set (Euc n)} (hΩ : MeasurableSet Ω) :
    Measurable (rieszSign Ω) :=
  measurable_const.sub (measurable_const.mul (measurable_const.indicator hΩ))

private theorem measurePreserving_isometryEquiv_div {n : ℕ} (e : Euc n ≃ᵢ Euc n) :
    MeasurePreserving e volume volume := by
  have hcomp : ((· + e 0) ∘ e.toRealLinearIsometryEquiv) = e := funext fun x ↦ by
    simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]
  rw [← hcomp]
  exact (measurePreserving_add_right volume (e 0)).comp
    e.toRealLinearIsometryEquiv.measurePreserving

private lemma measurePreserving_affineIsometryEquiv {m : ℕ}
    (e : Euc (m + 1) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × Euc m)) :
    MeasurePreserving e volume volume := by
  have hcomp : ((· + e 0) ∘ e.linearIsometryEquiv) = e := funext fun x ↦ by
    simpa [vadd_eq_add, add_comm] using (e.map_vadd (0 : Euc (m + 1)) x).symm
  rw [← hcomp]
  exact (measurePreserving_add_right volume (e 0)).comp e.linearIsometryEquiv.measurePreserving

private noncomputable def rieszDivField (n : ℕ) (s : ℝ) (p x : Euc n) : Euc n :=
  (‖x - p‖ ^ (-(n : ℝ) - 2 * s)) • (x - p)

/-- Pointwise divergence of the Riesz kernel vector field
$x \mapsto \|x - p\|^{-n - 2s}(x - p)$ away from $p$:
$\mathrm{div}(\|x - p\|^{-n - 2s}(x - p)) = -2s \|x - p\|^{-n - 2s}$. -/
theorem div_rieszKernelField {n : ℕ} (s : ℝ) {p x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ p) :
    ∑ i : Fin n,
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
        (‖y - p‖ ^ (-(n : ℝ) - 2 * s)) • (y - p)) x (EuclideanSpace.single i 1) i =
      -(2 * s) * ‖x - p‖ ^ (-(n : ℝ) - 2 * s) := by
  set α : ℝ := -(n : ℝ) - 2 * s
  have hnorm_pos : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hsub : HasFDerivAt (· - p) (ContinuousLinearMap.id ℝ (Euc n)) x :=
    (hasFDerivAt_id x).sub_const p
  have hsq : HasFDerivAt (fun y : Euc n ↦ ‖y - p‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - p)) x := by
    convert hsub.norm_sq using 1; ext v; simp [two_smul]
  have hscalar_sq : HasFDerivAt (fun y : Euc n ↦ ‖y - p‖ ^ α)
      (((α / 2) * (‖x - p‖ ^ 2) ^ (α / 2 - 1)) • ((2 : ℝ) • innerSL ℝ (x - p))) x := by
    have hc := (Real.hasDerivAt_rpow_const (p := α / 2)
      (Or.inl (pow_pos hnorm_pos 2).ne')).comp_hasFDerivAt x hsq
    rwa [show ((fun t : ℝ ↦ t ^ (α / 2)) ∘ fun y : Euc n ↦ ‖y - p‖ ^ 2) = fun y ↦ ‖y - p‖ ^ α from
      funext fun y ↦ by
        simp only [Function.comp_apply]
        rw [← Real.rpow_natCast ‖y - p‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; push_cast; ring] at hc
  have hfield : HasFDerivAt (rieszDivField n s p) ((‖x - p‖ ^ α) • ContinuousLinearMap.id ℝ
      (Euc n) + (((α / 2) * (‖x - p‖ ^ 2) ^ (α / 2 - 1)) • ((2 : ℝ) • innerSL ℝ (x - p))).smulRight
      (x - p)) x := hscalar_sq.smul hsub
  change ∑ i : Fin n, fderiv ℝ (rieszDivField n s p) x (EuclideanSpace.single i 1) i = _
  rw [hfield.fderiv]
  have hterm : ∀ i : Fin n,
      (((‖x - p‖ ^ α) • ContinuousLinearMap.id ℝ (Euc n) +
        (((α / 2) * (‖x - p‖ ^ 2) ^ (α / 2 - 1)) • ((2 : ℝ) • innerSL ℝ (x - p))).smulRight
          (x - p)) (EuclideanSpace.single i 1)) i =
      ‖x - p‖ ^ α + α * (‖x - p‖ ^ 2) ^ (α / 2 - 1) * ((x - p) i) ^ 2 := fun i ↦ by
    simp only [FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Pi.add_apply, Pi.smul_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_single_right,
      PiLp.single_apply, ite_true, one_mul, starRingEnd_apply, star_trivial]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  have hsum_sq : ∑ i : Fin n, ((x - p) i) ^ 2 = ‖x - p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hsum_sq, mul_assoc,
    show (‖x - p‖ ^ 2) ^ (α / 2 - 1) * ‖x - p‖ ^ 2 = ‖x - p‖ ^ α from by
      conv_lhs => rhs; rw [← Real.rpow_one (‖x - p‖ ^ 2)]
      rw [← Real.rpow_add (pow_pos hnorm_pos 2), sub_add_cancel,
        ← Real.rpow_natCast ‖x - p‖ 2, ← Real.rpow_mul hnorm_pos.le]
      congr 1; push_cast; ring]
  dsimp [α]; ring

private lemma div_rieszDivField {n : ℕ} (s : ℝ) {p x : Euc n} (hx : x ≠ p) :
    ∑ i : Fin n, fderiv ℝ (rieszDivField n s p) x (EuclideanSpace.single i 1) i =
      -(2 * s) * ‖x - p‖ ^ (-(n : ℝ) - 2 * s) :=
  div_rieszKernelField s hx

/-- Exterior integrability of the Riesz kernel $x \mapsto \|x - p\|^{-(n + 2s)}$ outside any
positive-radius ball `Metric.ball p ε` in $\mathbb{R}^n$ (`1 ≤ n`, `0 < s`). -/
theorem integrableOn_inv_norm_rpow_compl_ball_riesz {n : ℕ} (hn : 1 ≤ n) {s ε : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (p : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 / ‖x - p‖ ^ ((n : ℝ) + 2 * s))
      (Metric.ball p ε)ᶜ volume := by
  have : Nontrivial (Euc n) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hshift :
      IntegrableOn (fun x : Euc n ↦ 1 / ‖x - p‖ ^ ((n : ℝ) + 2 * s)) (Metric.ball p ε)ᶜ volume ↔
      IntegrableOn (fun x : Euc n ↦ 1 / ‖x‖ ^ ((n : ℝ) + 2 * s))
        (Metric.ball (0 : Euc n) ε)ᶜ volume := by
    have hiff := (measurePreserving_add_right (volume : Measure (Euc n)) p)
      |>.integrableOn_comp_preimage (Homeomorph.addRight p).measurableEmbedding
        (f := fun x : Euc n ↦ 1 / ‖x - p‖ ^ ((n : ℝ) + 2 * s)) (s := (Metric.ball p ε)ᶜ)
    rw [show (· + p) ⁻¹' (Metric.ball p ε)ᶜ = (Metric.ball (0 : Euc n) ε)ᶜ by
      ext x; simp [Metric.mem_ball, dist_eq_norm]] at hiff
    simpa [Function.comp_def, add_sub_cancel_right] using hiff.symm
  have hind : (Metric.ball (0 : Euc n) ε)ᶜ.indicator
      (fun x : Euc n ↦ 1 / ‖x‖ ^ ((n : ℝ) + 2 * s)) =
      fun x : Euc n ↦ (Set.Ici ε).indicator (fun t : ℝ ↦ t ^ (-((n : ℝ) + 2 * s))) ‖x‖ := by
    ext x
    by_cases h : ε ≤ ‖x‖
    · have hx : x ∈ (Metric.ball (0 : Euc n) ε)ᶜ := by
        simpa [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using h
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_Ici.mpr h),
        Real.rpow_neg (norm_nonneg x), one_div]
    · have hx : x ∉ (Metric.ball (0 : Euc n) ε)ᶜ := by
        simpa [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using h
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (by simpa [Set.mem_Ici] using h)]
  rw [hshift, ← integrable_indicator_iff measurableSet_ball.compl, hind,
    integrable_fun_norm_addHaar volume, finrank_euclideanSpace_fin]
  have hcongr : IntegrableOn (fun y : ℝ ↦ (Set.Ici ε).indicator (fun t : ℝ ↦ t ^ (-1 - 2 * s)) y)
      (Set.Ioi 0) volume := by
    rw [MeasureTheory.integrableOn_iff_integrable_of_support_subset]
    · exact (integrable_indicator_iff measurableSet_Ici).2
        ((integrableOn_Ioi_rpow_of_lt (by linarith) hε).congr_set_ae Ioi_ae_eq_Ici.symm)
    · intro y hy; simp only [Function.mem_support, Set.indicator_apply_ne_zero] at hy
      exact hε.trans_le hy.1
  refine hcongr.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
  have hy_pos : 0 < y := hy
  by_cases hyε : y ∈ Set.Ici ε
  · dsimp only
    rw [Set.indicator_of_mem hyε, Set.indicator_of_mem hyε, smul_eq_mul,
      ← Real.rpow_natCast y (n - 1), ← Real.rpow_add hy_pos]
    congr 1; rw [Nat.cast_sub hn, Nat.cast_one]; ring
  · dsimp only; rw [Set.indicator_of_notMem hyε, Set.indicator_of_notMem hyε, smul_zero]

/-! ### Smooth radial cutoff and regularized divergence field -/

private noncomputable def unitBump1D : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def smoothStep1D (t : ℝ) : ℝ :=
  1 - unitBump1D t

private lemma smoothStep1D_contDiff : ContDiff ℝ (⊤ : ℕ∞) smoothStep1D :=
  contDiff_const.sub unitBump1D.contDiff

private lemma smoothStep1D_nonneg (t : ℝ) : 0 ≤ smoothStep1D t :=
  sub_nonneg.mpr unitBump1D.le_one

private lemma smoothStep1D_le_one (t : ℝ) : smoothStep1D t ≤ 1 :=
  sub_le_self 1 unitBump1D.nonneg

private lemma smoothStep1D_eq_zero {t : ℝ} (ht : |t| ≤ 1 / 2) : smoothStep1D t = 0 := by
  have hmem : t ∈ Metric.closedBall (0 : ℝ) unitBump1D.rIn := by
    simpa [unitBump1D, Metric.mem_closedBall, Real.dist_eq] using ht
  simp [smoothStep1D, unitBump1D.one_of_mem_closedBall hmem]

private lemma smoothStep1D_eq_one {t : ℝ} (ht : 1 ≤ |t|) : smoothStep1D t = 1 := by
  have hdist : unitBump1D.rOut ≤ dist t (0 : ℝ) := by
    simpa [unitBump1D, Real.dist_eq] using ht
  simp [smoothStep1D, unitBump1D.zero_of_le_dist hdist]

private lemma deriv_smoothStep1D_eq_zero_of_lt {t : ℝ} (ht : |t| < 1 / 2) :
    deriv smoothStep1D t = 0 := by
  have hev : smoothStep1D =ᶠ[𝓝 t] 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show t ∈ Metric.ball (0 : ℝ) (1 / 2) by
      simpa [Metric.mem_ball, Real.dist_eq] using ht)] with u hu
    exact smoothStep1D_eq_zero (le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hu))
  simpa using hev.deriv_eq

private lemma deriv_smoothStep1D_eq_zero_of_gt {t : ℝ} (ht : 1 < |t|) :
    deriv smoothStep1D t = 0 := by
  have hev : smoothStep1D =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
    filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds
      (show t ∈ (Metric.closedBall (0 : ℝ) 1)ᶜ by
        simpa [Metric.mem_closedBall, Real.dist_eq, not_le] using ht)] with u hu
    exact smoothStep1D_eq_one (le_of_lt (by
      simpa [Metric.mem_closedBall, Real.dist_eq, not_le] using hu))
  simpa using hev.deriv_eq

private lemma exists_bound_deriv_smoothStep1D :
    ∃ M ≥ 0, ∀ t : ℝ, |deriv smoothStep1D t| ≤ M := by
  have hcont : Continuous (deriv smoothStep1D) :=
    smoothStep1D_contDiff.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ) 1).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun t ↦ ?_⟩
  by_cases ht : |t| ≤ 1
  · have hmem : t ∈ Metric.closedBall (0 : ℝ) 1 := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using ht
    have h := hM t hmem
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left M 0)
  · rw [deriv_smoothStep1D_eq_zero_of_gt (lt_of_not_ge ht), abs_zero]
    exact le_max_right M 0

private noncomputable def radialCutoff {n : ℕ} (p : Euc n) (ε : ℝ) (x : Euc n) : ℝ :=
  smoothStep1D (‖x - p‖ / ε)

private noncomputable def regRieszDivField (n : ℕ) (s : ℝ) (p : Euc n) (ε : ℝ)
    (x : Euc n) : Euc n :=
  radialCutoff p ε x • rieszDivField n s p x

private lemma radialCutoff_eq_zero_of_lt {n : ℕ} {p x : Euc n} {ε : ℝ} (hε : 0 < ε)
    (hx : ‖x - p‖ < ε / 2) : radialCutoff p ε x = 0 := by
  apply smoothStep1D_eq_zero
  rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hε.le), div_le_div_iff₀ hε two_pos]
  linarith

private lemma radialCutoff_eq_one_of_le {n : ℕ} {p x : Euc n} {ε : ℝ} (hε : 0 < ε)
    (hx : ε ≤ ‖x - p‖) : radialCutoff p ε x = 1 := by
  apply smoothStep1D_eq_one
  rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hε.le), le_div_iff₀ hε, one_mul]
  exact hx

private lemma contDiffAt_norm_sub {n : ℕ} {p x : Euc n} (hx : x ≠ p) :
    ContDiffAt ℝ 1 (fun y : Euc n ↦ ‖y - p‖) x := by
  have hsq : ContDiffAt ℝ 1 (fun y : Euc n ↦ ‖y - p‖ ^ 2) x :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt
  have hpos : 0 < ‖x - p‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) 2
  have hrt : ContDiffAt ℝ 1 (fun y : Euc n ↦ Real.sqrt (‖y - p‖ ^ 2)) x :=
    (Real.contDiffAt_sqrt hpos.ne').comp x hsq
  exact hrt.congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (Real.sqrt_sq (norm_nonneg (y - p))).symm)

private lemma contDiff_regRieszDivField {n : ℕ} (s : ℝ) (p : Euc n) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (regRieszDivField n s p ε) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x - p‖ < ε / 2
  · have hmem : x ∈ Metric.ball p (ε / 2) := by rwa [Metric.mem_ball, dist_eq_norm]
    have hev : regRieszDivField n s p ε =ᶠ[𝓝 x] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      simp [regRieszDivField, radialCutoff_eq_zero_of_lt hε hy]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hxne : x ≠ p := fun h ↦ hx (by subst h; simp; linarith)
    have hnorm : ContDiffAt ℝ 1 (fun y : Euc n ↦ ‖y - p‖) x := contDiffAt_norm_sub hxne
    have hcut : ContDiffAt ℝ 1 (radialCutoff p ε) x :=
      (smoothStep1D_contDiff.of_le (by simp)).contDiffAt.comp x (hnorm.div_const ε)
    have hrpow : ContDiffAt ℝ 1 (fun t : ℝ ↦ t ^ (-(n : ℝ) - 2 * s)) ‖x - p‖ :=
      Real.contDiffAt_rpow_const (Or.inl (norm_pos_iff.mpr (sub_ne_zero.mpr hxne)).ne')
    have hpow : ContDiffAt ℝ 1 (fun y : Euc n ↦ ‖y - p‖ ^ (-(n : ℝ) - 2 * s)) x :=
      ContDiffAt.comp (f := fun y : Euc n ↦ ‖y - p‖) x hrpow hnorm
    have hF : ContDiffAt ℝ 1 (rieszDivField n s p) x :=
      hpow.smul (contDiffAt_id.sub contDiffAt_const)
    exact hcut.smul hF

private lemma trace_fderiv_eq_sum_inner {n : ℕ} (Z : Euc n → Euc n) (x : Euc n) :
    LinearMap.trace ℝ (Euc n) (fderiv ℝ Z x : Euc n →ₗ[ℝ] Euc n) =
      ∑ i : Fin n, inner ℝ (fderiv ℝ Z x (EuclideanSpace.single i 1))
        (EuclideanSpace.single i 1) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe,
    EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]

private lemma div_regRieszDivField {n : ℕ} (s : ℝ) (p : Euc n) {ε : ℝ} (hε : 0 < ε)
    (x : Euc n) :
    ∑ i : Fin n, inner ℝ (fderiv ℝ (regRieszDivField n s p ε) x
        (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1) =
      -(2 * s) * radialCutoff p ε x * ‖x - p‖ ^ (-(n : ℝ) - 2 * s) +
        (deriv smoothStep1D (‖x - p‖ / ε) / ε) * ‖x - p‖ ^ (1 - (n : ℝ) - 2 * s) := by
  by_cases hx : ‖x - p‖ < ε / 2
  · have hmem : x ∈ Metric.ball p (ε / 2) := by rwa [Metric.mem_ball, dist_eq_norm]
    have hev : regRieszDivField n s p ε =ᶠ[𝓝 x] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      simp [regRieszDivField, radialCutoff_eq_zero_of_lt hε hy]
    have hlt : |‖x - p‖ / ε| < 1 / 2 := by
      rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hε.le), div_lt_div_iff₀ hε two_pos]
      linarith
    rw [hev.fderiv_eq, radialCutoff_eq_zero_of_lt hε hx, deriv_smoothStep1D_eq_zero_of_lt hlt]
    simp
  · have hxne : x ≠ p := fun h ↦ hx (by subst h; simp; linarith)
    have hnorm_pos : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxne)
    have hsub : HasFDerivAt (fun y : Euc n ↦ y - p) (ContinuousLinearMap.id ℝ (Euc n)) x :=
      (hasFDerivAt_id x).sub_const p
    have hsq : HasFDerivAt (fun y : Euc n ↦ ‖y - p‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - p)) x := by
      convert hsub.norm_sq using 1; ext v; simp [two_smul]
    have hnorm_fd : HasFDerivAt (fun y : Euc n ↦ ‖y - p‖)
        (‖x - p‖⁻¹ • innerSL ℝ (x - p)) x := by
      have hrt := (Real.hasDerivAt_sqrt (pow_pos hnorm_pos 2).ne').comp_hasFDerivAt x hsq
      have hrt' : HasFDerivAt (fun y : Euc n ↦ ‖y - p‖)
          ((1 / (2 * Real.sqrt (‖x - p‖ ^ 2))) • ((2 : ℝ) • innerSL ℝ (x - p))) x :=
        hrt.congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ (Real.sqrt_sq (norm_nonneg (y - p))).symm)
      convert hrt' using 1
      ext v
      simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
        Real.sqrt_sq hnorm_pos.le]
      field_simp [hnorm_pos.ne']
    have hcut_fd : HasFDerivAt (radialCutoff p ε)
        ((deriv smoothStep1D (‖x - p‖ / ε) / ε) • (‖x - p‖⁻¹ • innerSL ℝ (x - p))) x := by
      have hd1 : HasDerivAt smoothStep1D (deriv smoothStep1D (‖x - p‖ / ε)) (‖x - p‖ / ε) :=
        ((smoothStep1D_contDiff.of_le (by simp)).differentiable one_ne_zero _).hasDerivAt
      have hdiv : HasFDerivAt (fun y : Euc n ↦ ‖y - p‖ / ε)
          (ε⁻¹ • (‖x - p‖⁻¹ • innerSL ℝ (x - p))) x := by
        simpa [div_eq_inv_mul] using hnorm_fd.const_mul ε⁻¹
      have hcomp : HasFDerivAt (radialCutoff p ε)
          (deriv smoothStep1D (‖x - p‖ / ε) • (ε⁻¹ • (‖x - p‖⁻¹ • innerSL ℝ (x - p)))) x :=
        hd1.comp_hasFDerivAt x hdiv
      rwa [← mul_smul, ← div_eq_mul_inv] at hcomp
    have hrpow : ContDiffAt ℝ 1 (fun t : ℝ ↦ t ^ (-(n : ℝ) - 2 * s)) ‖x - p‖ :=
      Real.contDiffAt_rpow_const (Or.inl hnorm_pos.ne')
    have hF_diff : DifferentiableAt ℝ (rieszDivField n s p) x :=
      ((hrpow.comp x (contDiffAt_norm_sub hxne)).smul
        (contDiffAt_id.sub contDiffAt_const)).differentiableAt one_ne_zero
    have hZ_fd := hcut_fd.smul hF_diff.hasFDerivAt
    rw [show regRieszDivField n s p ε = radialCutoff p ε • rieszDivField n s p from rfl,
      hZ_fd.fderiv]
    have hterm : ∀ i : Fin n,
        inner ℝ ((radialCutoff p ε x • fderiv ℝ (rieszDivField n s p) x +
          ((deriv smoothStep1D (‖x - p‖ / ε) / ε) •
            (‖x - p‖⁻¹ • innerSL ℝ (x - p))).smulRight (rieszDivField n s p x))
          (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1) =
        radialCutoff p ε x * fderiv ℝ (rieszDivField n s p) x (EuclideanSpace.single i 1) i +
          (deriv smoothStep1D (‖x - p‖ / ε) / ε) * ‖x - p‖⁻¹ *
            ‖x - p‖ ^ (-(n : ℝ) - 2 * s) * ((x - p) i) ^ 2 := fun i ↦ by
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_add_left,
        EuclideanSpace.inner_single_right, one_mul,
        starRingEnd_apply, star_trivial, rieszDivField, PiLp.smul_apply]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, div_rieszDivField s hxne]
    have hsum_sq : ∑ i : Fin n, ((x - p) i) ^ 2 = ‖x - p‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hsum_sq]
    have hpow : ‖x - p‖⁻¹ * ‖x - p‖ ^ (-(n : ℝ) - 2 * s) * ‖x - p‖ ^ 2 =
        ‖x - p‖ ^ (1 - (n : ℝ) - 2 * s) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast ‖x - p‖ 2,
        ← Real.rpow_add hnorm_pos, ← Real.rpow_add hnorm_pos]
      congr 1; push_cast; ring
    rw [show (deriv smoothStep1D (‖x - p‖ / ε) / ε) * ‖x - p‖⁻¹ * ‖x - p‖ ^ (-(n : ℝ) - 2 * s) *
        ‖x - p‖ ^ 2 = (deriv smoothStep1D (‖x - p‖ / ε) / ε) *
        (‖x - p‖⁻¹ * ‖x - p‖ ^ (-(n : ℝ) - 2 * s) * ‖x - p‖ ^ 2) by ring, hpow]
    ring

private lemma div_regRieszDivField_eq_of_ge {n : ℕ} (s : ℝ) (p : Euc n) {ε : ℝ} (hε : 0 < ε)
    {x : Euc n} (hx : ε < ‖x - p‖) :
    ∑ i : Fin n, inner ℝ (fderiv ℝ (regRieszDivField n s p ε) x
        (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1) =
      -(2 * s) * (1 / ‖x - p‖ ^ ((n : ℝ) + 2 * s)) := by
  have hgt : 1 < |‖x - p‖ / ε| := by
    rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hε.le), lt_div_iff₀ hε, one_mul]
    exact hx
  rw [div_regRieszDivField s p hε x, radialCutoff_eq_one_of_le hε hx.le,
    deriv_smoothStep1D_eq_zero_of_gt hgt]
  simp only [mul_one, zero_div, zero_mul, add_zero, one_div]
  rw [← Real.rpow_neg (norm_nonneg (x - p))]
  congr 2; ring

private lemma integrable_div_regRieszDivField {n : ℕ} (hn : 1 ≤ n) {s ε : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (p : Euc n) :
    Integrable (fun x : Euc n ↦ ∑ i : Fin n, inner ℝ (fderiv ℝ (regRieszDivField n s p ε) x
      (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)) volume := by
  set divZ : Euc n → ℝ := fun x ↦ ∑ i : Fin n, inner ℝ (fderiv ℝ (regRieszDivField n s p ε) x
    (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)
  have hcont : Continuous divZ := by
    have hf : Continuous (fderiv ℝ (regRieszDivField n s p ε)) :=
      (contDiff_regRieszDivField s p hε).continuous_fderiv one_ne_zero
    fun_prop
  have hin : IntegrableOn divZ (Metric.closedBall p (2 * ε)) volume :=
    hcont.continuousOn.integrableOn_compact (isCompact_closedBall p (2 * ε))
  have hout : IntegrableOn divZ (Metric.closedBall p (2 * ε))ᶜ volume := by
    have hbase0 : IntegrableOn (fun x : Euc n ↦ -(2 * s) * (1 / ‖x - p‖ ^ ((n : ℝ) + 2 * s)))
        (Metric.ball p (2 * ε))ᶜ volume :=
      (integrableOn_inv_norm_rpow_compl_ball_riesz hn hs (by positivity : 0 < 2 * ε) p).const_mul _
    have hbase : IntegrableOn (fun x : Euc n ↦ -(2 * s) * (1 / ‖x - p‖ ^ ((n : ℝ) + 2 * s)))
        (Metric.closedBall p (2 * ε))ᶜ volume :=
      hbase0.mono_set (fun x hx ↦ by
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, Metric.mem_ball] at hx ⊢
        exact fun hlt ↦ hx hlt.le)
    refine hbase.congr_fun (fun x hx ↦ ?_) isClosed_closedBall.measurableSet.compl
    have hxgt : ε < ‖x - p‖ := by
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le] at hx
      linarith
    exact (div_regRieszDivField_eq_of_ge s p hε hxgt).symm
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.closedBall p (2 * ε))]
  exact hin.union hout

private lemma integral_div_regRieszDivField_eq_zero {n : ℕ} (hn : 1 ≤ n) {s ε : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (p : Euc n) :
    ∫ x : Euc n, (∑ i : Fin n, inner ℝ (fderiv ℝ (regRieszDivField n s p ε) x
      (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)) = 0 := by
  have : Nontrivial (Euc n) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set divZ : Euc n → ℝ := fun x ↦ ∑ i : Fin n, inner ℝ (fderiv ℝ (regRieszDivField n s p ε) x
    (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)
  have hint : Integrable divZ volume := integrable_div_regRieszDivField hn hs hε p
  have ht1 : Tendsto (fun R : ℝ ↦ ∫ x in Metric.ball p R, divZ x) atTop (𝓝 (∫ x, divZ x)) := by
    have hrew : (fun R : ℝ ↦ ∫ x in Metric.ball p R, divZ x) =
        fun R : ℝ ↦ ∫ x, (Metric.ball p R).indicator divZ x :=
      funext fun R ↦ (integral_indicator measurableSet_ball).symm
    rw [hrew]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖divZ x‖)
      (Eventually.of_forall fun R ↦ hint.aestronglyMeasurable.indicator measurableSet_ball)
      (Eventually.of_forall fun R ↦ Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ Metric.ball p R <;> simp [hx])
      hint.norm (Eventually.of_forall fun x ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (dist x p)] with R hR
    exact (Set.indicator_of_mem (Metric.mem_ball.mpr hR) divZ).symm
  have heval : ∀ R : ℝ, ε < R →
      ∫ x in Metric.ball p R, divZ x =
        R ^ (-(2 * s)) * (Measure.toSphere (volume : Measure (Euc n))).real Set.univ := by
    intro R hR
    have hR0 : 0 < R := hε.trans hR
    have htr : ∀ x, divZ x = LinearMap.trace ℝ (Euc n)
        (fderiv ℝ (regRieszDivField n s p ε) x : Euc n →ₗ[ℝ] Euc n) :=
      fun x ↦ (trace_fderiv_eq_sum_inner _ x).symm
    simp_rw [htr]
    rw [TauCeti.setIntegral_ball_trace_fderiv p hR0.le (fun x _ ↦
      (contDiff_regRieszDivField s p hε).contDiffAt)]
    have hpt : ∀ θ : Metric.sphere (0 : Euc n) 1,
        inner ℝ (regRieszDivField n s p ε (p + R • (θ : Euc n))) (θ : Euc n) =
          R ^ (1 - (n : ℝ) - 2 * s) := fun θ ↦ by
      have hθ : ‖(θ : Euc n)‖ = 1 := by simp
      have hsub : (p + R • (θ : Euc n)) - p = R • (θ : Euc n) := add_sub_cancel_left p _
      have hnorm : ‖(p + R • (θ : Euc n)) - p‖ = R := by
        rw [hsub, norm_smul, hθ, mul_one, Real.norm_of_nonneg hR0.le]
      rw [regRieszDivField, radialCutoff_eq_one_of_le hε (by rw [hnorm]; exact hR.le),
        one_smul, rieszDivField, hnorm, hsub, smul_smul, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hθ, one_pow, mul_one]
      conv_lhs => rhs; rw [← Real.rpow_one R]
      rw [← Real.rpow_add hR0]; congr 1; ring
    simp_rw [hpt, integral_const, smul_eq_mul, finrank_euclideanSpace_fin]
    have hpow : R ^ (n - 1) * R ^ (1 - (n : ℝ) - 2 * s) = R ^ (-(2 * s)) := by
      rw [← Real.rpow_natCast R (n - 1), ← Real.rpow_add hR0, Nat.cast_sub hn, Nat.cast_one]
      congr 1; ring
    calc R ^ (n - 1) * ((Measure.toSphere (volume : Measure (Euc n))).real Set.univ *
            R ^ (1 - (n : ℝ) - 2 * s))
        = (R ^ (n - 1) * R ^ (1 - (n : ℝ) - 2 * s)) *
            (Measure.toSphere (volume : Measure (Euc n))).real Set.univ := by ring
      _ = R ^ (-(2 * s)) * (Measure.toSphere (volume : Measure (Euc n))).real Set.univ := by
            rw [hpow]
  have ht2 : Tendsto (fun R : ℝ ↦ ∫ x in Metric.ball p R, divZ x) atTop (𝓝 0) := by
    have h0 : Tendsto (fun R : ℝ ↦
        R ^ (-(2 * s)) * (Measure.toSphere (volume : Measure (Euc n))).real Set.univ)
        atTop (𝓝 (0 * (Measure.toSphere (volume : Measure (Euc n))).real Set.univ)) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * s)).mul tendsto_const_nhds
    rw [zero_mul] at h0
    exact h0.congr' (by filter_upwards [eventually_gt_atTop ε] with R hR; exact (heval R hR).symm)
  exact tendsto_nhds_unique ht1 ht2

/-! ### Quadratic bounds and half-space symmetry -/

private lemma exists_quad_bound_of_contDiff_two {m : ℕ} {g : Euc m → ℝ}
    (hg : ContDiff ℝ 2 g) (hsupp : HasCompactSupport g) (hg0 : g 0 = 0)
    (hdg0 : fderiv ℝ g 0 = 0) :
    ∃ C ≥ 0, (∀ y : Euc m, ‖fderiv ℝ g y‖ ≤ C * ‖y‖) ∧
      (∀ y : Euc m, |g y| ≤ C * ‖y‖ ^ 2) := by
  have hfd1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hcont2 : Continuous (fderiv ℝ (fderiv ℝ g)) := hfd1.continuous_fderiv one_ne_zero
  obtain ⟨C₀, hC₀⟩ := hsupp.exists_bound_of_continuousOn hcont2.continuousOn
  let C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right C₀ 0
  have hbd2 : ∀ y : Euc m, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ C := fun y ↦ by
    by_cases hy : y ∈ tsupport g
    · exact (hC₀ y hy).trans (le_max_left C₀ 0)
    · have hev1 : fderiv ℝ g =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hy] with w hw
        have hevw : g =ᶠ[𝓝 w] 0 := by
          filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hw] with z hz
          exact image_eq_zero_of_notMem_tsupport hz
        simpa using hevw.fderiv_eq
      rw [hev1.fderiv_eq]; simp [hC_nonneg]
  have hbd1 : ∀ y : Euc m, ‖fderiv ℝ g y‖ ≤ C * ‖y‖ := fun y ↦ by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hfd1.differentiable one_ne_zero z) (fun z _ ↦ hbd2 z) convex_univ
      (Set.mem_univ (0 : Euc m)) (Set.mem_univ y)
    simpa [hdg0] using h
  refine ⟨C, hC_nonneg, hbd1, fun y ↦ ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hg.differentiable (by norm_num) z)
    (fun z hz ↦ (hbd1 z).trans (mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hz) hC_nonneg))
    (convex_closedBall (0 : Euc m) ‖y‖)
    (show (0 : Euc m) ∈ Metric.closedBall (0 : Euc m) ‖y‖ by simp)
    (show y ∈ Metric.closedBall (0 : Euc m) ‖y‖ by simp)
  simpa [hg0, Real.norm_eq_abs, mul_assoc, sq] using h

private lemma integral_ball_rieszSign_halfSpace_radial_eq_zero {m : ℕ}
    (e : Euc (m + 1) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × Euc m)) {p : Euc (m + 1)} (hep : e p = 0)
    (ε : ℝ) (w : ℝ → ℝ) :
    ∫ x in Metric.ball p ε,
      rieszSign {y : Euc (m + 1) | 0 < (WithLp.ofLp (e y)).1} x * w ‖x - p‖ = 0 := by
  let H : Set (Euc (m + 1)) := {y | 0 < (WithLp.ofLp (e y)).1}
  let refl : WithLp 2 (ℝ × Euc m) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × Euc m) :=
    { toFun := fun z ↦ WithLp.toLp 2 (-(WithLp.ofLp z).1, (WithLp.ofLp z).2)
      invFun := fun z ↦ WithLp.toLp 2 (-(WithLp.ofLp z).1, (WithLp.ofLp z).2)
      left_inv := fun z ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      right_inv := fun z ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      map_add' := fun z₁ z₂ ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp; ring) (by simp))
      map_smul' := fun c z ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      norm_map' := fun z ↦ by
        rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]; simp }
  let φ : Euc (m + 1) ≃ᵢ Euc (m + 1) :=
    e.toIsometryEquiv.trans (refl.toIsometryEquiv.trans e.symm.toIsometryEquiv)
  have hφp : φ p = p := by
    simp only [φ, IsometryEquiv.trans_apply, AffineIsometryEquiv.coe_toIsometryEquiv, hep,
      LinearIsometryEquiv.coe_toIsometryEquiv, map_zero, AffineIsometryEquiv.symm_apply_eq]
  have hφH : φ '' H = {y : Euc (m + 1) | (WithLp.ofLp (e y)).1 < 0} := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      change (WithLp.ofLp (e (e.symm (refl (e x))))).1 < 0
      rw [e.apply_symm_apply]
      change -(WithLp.ofLp (e x)).1 < 0
      exact neg_lt_zero.mpr hx
    · intro hy
      refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
      change 0 < (WithLp.ofLp (e (e.symm (refl.symm (e y))))).1
      rw [e.apply_symm_apply]
      change 0 < -(WithLp.ofLp (e y)).1
      exact neg_pos.mpr hy
  have hnull : volume {x : Euc (m + 1) | (WithLp.ofLp (e x)).1 = 0} = 0 := by
    have hmp := measurePreserving_affineIsometryEquiv e
    have hmeas_z : MeasurableSet {z : WithLp 2 (ℝ × Euc m) | (WithLp.ofLp z).1 = 0} :=
      isClosed_eq (continuous_fst.comp (WithLp.homeomorphProd 2 ℝ (Euc m)).continuous)
        continuous_const |>.measurableSet
    have hpre : {x : Euc (m + 1) | (WithLp.ofLp (e x)).1 = 0} =
        e ⁻¹' {z : WithLp 2 (ℝ × Euc m) | (WithLp.ofLp z).1 = 0} := rfl
    rw [hpre, hmp.measure_preimage hmeas_z.nullMeasurableSet]
    let K : Submodule ℝ (WithLp 2 (ℝ × Euc m)) :=
      LinearMap.ker ((LinearMap.fst ℝ ℝ (Euc m)).comp
        (WithLp.linearEquiv 2 ℝ (ℝ × Euc m)).toLinearMap)
    rw [show {z : WithLp 2 (ℝ × Euc m) | (WithLp.ofLp z).1 = 0} = (K : Set _) by
      ext z; simp [K]]
    refine Measure.addHaar_submodule volume K fun htop ↦ ?_
    have hmem : WithLp.toLp 2 ((1 : ℝ), (0 : Euc m)) ∈ K := by rw [htop]; trivial
    simp [K] at hmem
  have hneg : (∫ x in Metric.ball p ε, rieszSign H x * w ‖x - p‖) =
      -(∫ x in Metric.ball p ε, rieszSign H x * w ‖x - p‖) := by
    have hball : φ '' Metric.ball p ε = Metric.ball p ε := by rw [φ.image_ball, hφp]
    have hch := (measurePreserving_isometryEquiv_div φ).setIntegral_image_emb
      φ.toHomeomorph.measurableEmbedding (fun x ↦ rieszSign H x * w ‖x - p‖)
      (Metric.ball p ε)
    rw [hball] at hch
    conv_lhs => rw [hch]
    rw [← integral_neg]
    refine setIntegral_congr_ae measurableSet_ball ?_
    filter_upwards [show ∀ᵐ x : Euc (m + 1) ∂volume, (WithLp.ofLp (e x)).1 ≠ 0 by
      rw [ae_iff]; simpa using hnull] with x hx _
    have hnorm : ‖φ x - p‖ = ‖x - p‖ := by
      conv_lhs => rw [← dist_eq_norm, ← hφp]
      rw [φ.dist_eq, dist_eq_norm]
    have hmem_iff : φ x ∈ H ↔ x ∈ φ.symm '' H := by
      constructor
      · intro h; exact ⟨φ x, h, φ.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩; simpa using hy
    have hrefl_symm : refl.symm = refl := LinearIsometryEquiv.ext fun _ ↦ rfl
    have hφsymm_eq : φ.symm = φ := by
      ext y; simp [φ, hrefl_symm]
    have hsign : rieszSign H (φ x) = -rieszSign H x := by
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · have h1 : φ x ∈ H := by rw [hmem_iff, hφsymm_eq, hφH]; exact hlt
        have h2 : x ∉ H := fun h ↦ lt_asymm hlt h
        simp only [rieszSign, Set.indicator_of_mem h1, Set.indicator_of_notMem h2]; norm_num
      · have h1 : φ x ∉ H := by
          rw [hmem_iff, hφsymm_eq, hφH]; exact fun h ↦ lt_asymm hgt h
        have h2 : x ∈ H := hgt
        simp only [rieszSign, Set.indicator_of_notMem h1, Set.indicator_of_mem h2]; norm_num
    rw [hnorm, hsign]
    ring
  linarith

/-! ### Boundary kernel integrability and principal-value convergence -/

/-- For `1 ≤ m` (ambient dimension `m + 1 ≥ 2`), `s ∈ (0, 1/2)`, any $C^2$ bounded open set
$\Omega \subseteq \mathbb{R}^{m+1}$ with outward unit normal $\nu$, and any $p \in \partial\Omega$,
the boundary Riesz kernel $x \mapsto \langle x - p, \nu(x) \rangle / \|x - p\|^{m + 1 + 2s}$ is
integrable on $\partial\Omega$ with respect to `Measure.euclideanHausdorffMeasure m`. -/
theorem integrableOn_rieszBoundaryKernel_c2BoundedOpen {m : ℕ} (hm : 1 ≤ m)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC2BoundedOpen m Ω)
    {ν : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hν : IsOutwardUnitNormal Ω ν) {p : EuclideanSpace ℝ (Fin (m + 1))}
    (hp : p ∈ frontier Ω) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        inner ℝ (x - p) (ν x) / ‖x - p‖ ^ (((m + 1 : ℕ) : ℝ) + 2 * s))
      (frontier Ω) (Measure.euclideanHausdorffMeasure m) := by
  obtain ⟨e, g, a, b, hep, -, ha, hb, hg_cd, hg_supp, hg0, hdg0, -, hmem_fr, -, hnorm_f⟩ :=
    exists_c2GraphChart_of_isC2BoundedOpen hm hΩ hν hp
  obtain ⟨N, hN_cd, -, hN_eq⟩ := exists_global_c1_outwardNormal hΩ hν
  obtain ⟨C, hC_nonneg, hdg_bd, hg_bd⟩ := exists_quad_bound_of_contDiff_two hg_cd hg_supp hg0 hdg0
  set f : Euc (m + 1) → ℝ := fun x ↦
    inner ℝ (x - p) (ν x) / ‖x - p‖ ^ (((m + 1 : ℕ) : ℝ) + 2 * s)
  set fN : Euc (m + 1) → ℝ := fun x ↦
    inner ℝ (x - p) (N x) / ‖x - p‖ ^ (((m + 1 : ℕ) : ℝ) + 2 * s)
  have hfN_meas : Measurable fN :=
    ((continuous_id.sub continuous_const).inner hN_cd.continuous).measurable.div
      ((continuous_id.sub continuous_const).norm.measurable.pow_const _)
  have hf_eq_fN : EqOn f fN (frontier Ω) := fun x hx ↦ by simp [f, fN, hN_eq x hx]
  let U : Set (Euc (m + 1)) := e.symm '' TauCeti.normalCylinder a b
  have hU_open : IsOpen U :=
    e.symm.toHomeomorph.isOpenMap _ (TauCeti.isOpen_normalCylinder a b)
  have hpU : p ∈ U := ⟨0, TauCeti.zero_mem_normalCylinder ha hb, by
    rw [← hep, e.symm_apply_apply]⟩
  obtain ⟨δ, hδ, hballU⟩ := Metric.isOpen_iff.mp hU_open p hpU
  have hfar : IntegrableOn f (frontier Ω \ U) (Measure.euclideanHausdorffMeasure m) := by
    have hfin : Measure.euclideanHausdorffMeasure m (frontier Ω \ U) < ⊤ :=
      (measure_mono Set.sdiff_subset).trans_lt hΩ.measure_frontier_lt_top
    refine IntegrableOn.congr_fun ?_ (hf_eq_fN.mono Set.sdiff_subset).symm
      (isClosed_frontier.measurableSet.diff hU_open.measurableSet)
    have hdom : IntegrableOn (fun _ : Euc (m + 1) ↦ δ ^ (-((m : ℝ) + 2 * s)))
        (frontier Ω \ U) (Measure.euclideanHausdorffMeasure m) :=
      integrableOn_const hfin.ne
    refine hdom.mono' hfN_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (isClosed_frontier.measurableSet.diff hU_open.measurableSet)]
      with x hx
    have hnorm_ge : δ ≤ ‖x - p‖ := by
      by_contra hlt; push Not at hlt
      exact hx.2 (hballU (by simpa [Metric.mem_ball, dist_eq_norm] using hlt))
    have hnorm_pos : 0 < ‖x - p‖ := hδ.trans_le hnorm_ge
    have hν1 : ‖N x‖ = 1 := by rw [hN_eq x hx.1]; exact (hν x hx.1).1
    have hcs : |inner ℝ (x - p) (N x)| ≤ ‖x - p‖ := by
      simpa [hν1] using abs_real_inner_le_norm (x - p) (N x)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg hnorm_pos.le _)]
    calc |inner ℝ (x - p) (N x)| / ‖x - p‖ ^ (((m + 1 : ℕ) : ℝ) + 2 * s)
        ≤ ‖x - p‖ / ‖x - p‖ ^ (((m + 1 : ℕ) : ℝ) + 2 * s) :=
          div_le_div_of_nonneg_right hcs (Real.rpow_nonneg hnorm_pos.le _)
      _ = ‖x - p‖ ^ (-((m : ℝ) + 2 * s)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hnorm_pos.le]
          conv_lhs => lhs; rw [← Real.rpow_one ‖x - p‖]
          rw [← Real.rpow_add hnorm_pos]
          congr 1; push_cast; ring
      _ ≤ δ ^ (-((m : ℝ) + 2 * s)) := by
          rw [Real.rpow_neg hnorm_pos.le, Real.rpow_neg hδ.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hδ _)
            (Real.rpow_le_rpow hδ.le hnorm_ge (by positivity))
  have hnear : IntegrableOn f (frontier Ω ∩ U) (Measure.euclideanHausdorffMeasure m) := by
    let S : Set (Euc m) := TauCeti.normalGraphEmbedding g ⁻¹' TauCeti.normalCylinder a b
    have hng_cont : Continuous (TauCeti.normalGraphEmbedding g) := by
      have h : TauCeti.normalGraphEmbedding g = fun y ↦ WithLp.toLp 2 (g y, y) :=
        funext fun y ↦ WithLp.ofLp_injective 2
          (Prod.ext (TauCeti.normalGraphEmbedding_fst g y) (TauCeti.normalGraphEmbedding_snd g y))
      rw [h]
      exact (WithLp.homeomorphProd 2 ℝ (Euc m)).symm.continuous.comp
        (hg_cd.continuous.prodMk continuous_id)
    have hS_meas : MeasurableSet S :=
      ((TauCeti.isOpen_normalCylinder a b).preimage hng_cont).measurableSet
    have hS_sub : S ⊆ Metric.ball (0 : Euc m) b := fun y hy ↦ by
      have hc := TauCeti.mem_normalCylinder.mp hy
      simpa [Metric.mem_ball, dist_zero_right] using hc.2.2
    have himg : TauCeti.normalGraphEmbedding g '' S = e.symm ⁻¹' (frontier Ω ∩ U) := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(hmem_fr _ hy).mpr (by simp), ⟨TauCeti.normalGraphEmbedding g y, hy, rfl⟩⟩
      · rintro ⟨hzfr, w, hw, hwz⟩
        have hzw : z = w := e.symm.injective hwz.symm; subst hzw
        have hfst : (WithLp.ofLp z).1 = g (WithLp.ofLp z).2 := (hmem_fr z hw).mp hzfr
        have hng : TauCeti.normalGraphEmbedding g (WithLp.ofLp z).2 = z :=
          WithLp.ofLp_injective 2 (Prod.ext
            ((TauCeti.normalGraphEmbedding_fst g _).trans hfst.symm)
            (TauCeti.normalGraphEmbedding_snd g _))
        refine ⟨(WithLp.ofLp z).2, ?_, hng⟩
        change TauCeti.normalGraphEmbedding g (WithLp.ofLp z).2 ∈ TauCeti.normalCylinder a b
        rwa [hng]
    have hmp : MeasurePreserving e.symm (Measure.euclideanHausdorffMeasure m)
        (Measure.euclideanHausdorffMeasure m) :=
      e.symm.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure m
    rw [← hmp.integrableOn_comp_preimage e.symm.toHomeomorph.measurableEmbedding, ← himg]
    have hμ : (Measure.euclideanHausdorffMeasure (Module.finrank ℝ (Euc m)) :
        Measure (WithLp 2 (ℝ × Euc m))) = Measure.euclideanHausdorffMeasure m := by
      rw [finrank_euclideanSpace_fin]
    open TauCeti in
    rw [← hμ,
      integrableOn_normalGraphEmbedding_image_iff_integrableOn_sqrt_one_add_norm_fderiv_sq_smul
        hS_meas (fun y _ ↦ hg_cd.differentiable (by norm_num) y)]
    set α : ℝ := (m : ℝ) - 1 + 2 * s
    have hdom_ball : IntegrableOn (fun y : Euc m ↦ (2 * C) * ‖y‖ ^ (-α))
        (Metric.ball (0 : Euc m) b) volume := by
      refine integrableOn_ball_of_norm_le_rpow (C := 2 * C) (α := α)
        (by rw [finrank_euclideanSpace_fin]; exact hm)
        (by rw [finrank_euclideanSpace_fin]; dsimp [α]; linarith) ?_
        (measurable_const.mul (continuous_norm.measurable.pow_const _)).aestronglyMeasurable
      filter_upwards with y
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg y) _))]
    have hdom : IntegrableOn (fun y : Euc m ↦ (2 * C) * ‖y‖ ^ (-α)) S volume :=
      hdom_ball.mono_set hS_sub
    have hmeas_pb : AEStronglyMeasurable
        (fun y : Euc m ↦ Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) •
          f (e.symm (TauCeti.normalGraphEmbedding g y))) (volume.restrict S) := by
      have hcongr_pb : EqOn
          (fun y : Euc m ↦ Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) •
            f (e.symm (TauCeti.normalGraphEmbedding g y)))
          (fun y : Euc m ↦ Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) •
            fN (e.symm (TauCeti.normalGraphEmbedding g y))) S := fun y hy ↦ by
        have hxfr : e.symm (TauCeti.normalGraphEmbedding g y) ∈ frontier Ω :=
          (hmem_fr _ hy).mpr (by simp)
        simp only [hf_eq_fN hxfr]
      refine AEStronglyMeasurable.congr ?_ (ae_restrict_of_forall_mem hS_meas fun y hy ↦
        (hcongr_pb hy).symm)
      have hm1 : Measurable (fun y : Euc m ↦ Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2)) :=
        (((hg_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous.norm.pow
          2).const_add 1).sqrt.measurable
      exact (hm1.smul (hfN_meas.comp (e.symm.continuous.measurable.comp hng_cont.measurable))
        ).aestronglyMeasurable
    refine hdom.mono' hmeas_pb ?_
    filter_upwards [ae_restrict_mem hS_meas] with y hy
    by_cases hy0 : y = 0
    · subst hy0
      have he0 : e.symm (TauCeti.normalGraphEmbedding g 0) = p := by
        have hng0 : TauCeti.normalGraphEmbedding g 0 = 0 := WithLp.ofLp_injective 2 (by
          ext <;> simp [hg0])
        rw [hng0, ← hep, e.symm_apply_apply]
      dsimp only [Function.comp_apply, f]
      rw [he0, sub_self, inner_zero_left, zero_div, smul_zero, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      set x : Euc (m + 1) := e.symm (TauCeti.normalGraphEmbedding g y)
      have hex : e x = WithLp.toLp 2 (g y, y) := by
        dsimp [x]; rw [e.apply_symm_apply]
        exact WithLp.ofLp_injective 2
          (Prod.ext (TauCeti.normalGraphEmbedding_fst g y) (TauCeti.normalGraphEmbedding_snd g y))
      have hlin_sub : e.linearIsometryEquiv (x - p) = WithLp.toLp 2 (g y, y) := by
        have h := e.map_vsub x p
        rw [vsub_eq_sub, vsub_eq_sub, hex, hep, sub_zero] at h
        exact h
      have hnorm_ge : ‖y‖ ≤ ‖x - p‖ := by
        have hnorm_eq : ‖x - p‖ = ‖WithLp.toLp 2 (g y, y)‖ := by
          rw [← hlin_sub, e.linearIsometryEquiv.norm_map]
        rw [hnorm_eq, WithLp.prod_norm_eq_of_L2]
        have hle : ‖y‖ ^ 2 ≤ ‖g y‖ ^ 2 + ‖y‖ ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
        simpa [Real.sqrt_sq (norm_nonneg y)] using Real.sqrt_le_sqrt hle
      have hx_pos : 0 < ‖x - p‖ := hy_pos.trans_le hnorm_ge
      have hsq_pos : 0 < Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hnum : Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) * inner ℝ (x - p) (ν x) =
          inner ℝ y (gradient g y) - g y := by
        have hν_lin : e.linearIsometryEquiv (ν x) =
            -(Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2))⁻¹ • WithLp.toLp 2 (1, -gradient g y) :=
          hnorm_f y hy
        rw [← e.linearIsometryEquiv.inner_map_map (x - p) (ν x), hlin_sub, hν_lin,
          real_inner_smul_right, ← mul_assoc, mul_neg, mul_inv_cancel₀ hsq_pos.ne', neg_one_mul,
          WithLp.prod_inner_apply]
        simp only [RCLike.inner_apply, conj_trivial, inner_neg_right]
        ring
      have hgrad_norm : ‖gradient g y‖ = ‖fderiv ℝ g y‖ := by simp [gradient]
      have hnum_bd : |Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) * inner ℝ (x - p) (ν x)| ≤
          (2 * C) * ‖y‖ ^ 2 := by
        rw [hnum]
        have h1 : |inner ℝ y (gradient g y)| ≤ C * ‖y‖ ^ 2 := by
          calc |inner ℝ y (gradient g y)| ≤ ‖y‖ * ‖gradient g y‖ := abs_real_inner_le_norm _ _
            _ = ‖y‖ * ‖fderiv ℝ g y‖ := by rw [hgrad_norm]
            _ ≤ ‖y‖ * (C * ‖y‖) := mul_le_mul_of_nonneg_left (hdg_bd y) (norm_nonneg y)
            _ = C * ‖y‖ ^ 2 := by ring
        calc |inner ℝ y (gradient g y) - g y|
            ≤ |inner ℝ y (gradient g y)| + |g y| := abs_sub _ _
          _ ≤ C * ‖y‖ ^ 2 + C * ‖y‖ ^ 2 := add_le_add h1 (hg_bd y)
          _ = (2 * C) * ‖y‖ ^ 2 := by ring
      dsimp only [Function.comp_apply, f]
      rw [Real.norm_eq_abs, smul_eq_mul, ← mul_div_assoc, abs_div,
        abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
      calc |Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) * inner ℝ (x - p) (ν x)| /
              ‖x - p‖ ^ (((m + 1 : ℕ) : ℝ) + 2 * s)
          ≤ ((2 * C) * ‖y‖ ^ 2) / ‖y‖ ^ (((m + 1 : ℕ) : ℝ) + 2 * s) :=
            div_le_div₀ (by positivity) hnum_bd (Real.rpow_pos_of_pos hy_pos _)
              (Real.rpow_le_rpow hy_pos.le hnorm_ge (by positivity))
        _ = (2 * C) * ‖y‖ ^ (-α) := by
            rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg hy_pos.le,
              ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_add hy_pos]
            congr 2; dsimp [α]; push_cast; ring
  rw [show frontier Ω = (frontier Ω \ U) ∪ (frontier Ω ∩ U) from (Set.sdiff_union_inter _ _).symm]
  exact hfar.union hnear

/-- Principal-value boundary divergence limit on $C^2$ bounded open domains: for `1 ≤ m`,
`s ∈ (0, 1/2)`, any $C^2$ bounded open set $\Omega \subseteq \mathbb{R}^{m+1}$ with outward unit
normal $\nu$, and any $p \in \partial\Omega$, the truncated signed-indicator Riesz integral
converges as $\varepsilon \to 0^+$ to
$s^{-1} \int_{\partial\Omega} \langle x - p, \nu(x)\rangle / \|x - p\|^{m+1+2s}\,d\mathcal{H}^m$. -/
theorem tendsto_rieszPrincipalValue_boundary_c2BoundedOpen {m : ℕ} (hm : 1 ≤ m)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC2BoundedOpen m Ω)
    {ν : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hν : IsOutwardUnitNormal Ω ν) {p : EuclideanSpace ℝ (Fin (m + 1))}
    (hp : p ∈ frontier Ω) :
    Tendsto
      (fun ε : ℝ ↦ ∫ x in (Metric.ball p ε)ᶜ,
        (1 - 2 * Ω.indicator (fun _ ↦ (1 : ℝ)) x) / ‖x - p‖ ^ (((m + 1 : ℕ) : ℝ) + 2 * s))
      (𝓝[>] 0)
      (𝓝 (s⁻¹ * ∫ x in frontier Ω,
        inner ℝ (x - p) (ν x) / ‖x - p‖ ^ (((m + 1 : ℕ) : ℝ) + 2 * s)
          ∂Measure.euclideanHausdorffMeasure m)) := by
  have : Nontrivial (Euc m) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨e, g, a, b, hep, -, ha, hb, hg_cd, hg_supp, hg0, hdg0, hmem_Ω, -, -, -⟩ :=
    exists_c2GraphChart_of_isC2BoundedOpen hm hΩ hν hp
  obtain ⟨C, hC_nonneg, -, hg_bd⟩ := exists_quad_bound_of_contDiff_two hg_cd hg_supp hg0 hdg0
  obtain ⟨M, hM_nonneg, hM_bd⟩ := exists_bound_deriv_smoothStep1D
  set f : Euc (m + 1) → ℝ := fun x ↦
    inner ℝ (x - p) (ν x) / ‖x - p‖ ^ (((m + 1 : ℕ) : ℝ) + 2 * s)
  have hf_int : IntegrableOn f (frontier Ω) (Measure.euclideanHausdorffMeasure m) :=
    integrableOn_rieszBoundaryKernel_c2BoundedOpen hm hs0 hs1 hΩ hν hp
  let w : ℝ → ℝ → ℝ := fun ε r ↦
    -(2 * s) * smoothStep1D (r / ε) * r ^ (-(((m + 1 : ℕ) : ℝ) + 2 * s)) +
      (deriv smoothStep1D (r / ε) / ε) * r ^ (1 - ((m + 1 : ℕ) : ℝ) - 2 * s)
  have hrep : ∀ ε : ℝ, 0 < ε →
      (∫ x in (Metric.ball p ε)ᶜ,
        rieszSign Ω x / ‖x - p‖ ^ (((m + 1 : ℕ) : ℝ) + 2 * s)) =
        s⁻¹ * (∫ x in frontier Ω, radialCutoff p ε x * f x
            ∂Measure.euclideanHausdorffMeasure m) +
          (2 * s)⁻¹ * (∫ x in Metric.ball p ε, rieszSign Ω x * w ε ‖x - p‖) := by
    intro ε hε
    set divZ : Euc (m + 1) → ℝ := fun x ↦
      ∑ i : Fin (m + 1), inner ℝ (fderiv ℝ (regRieszDivField (m + 1) s p ε) x
        (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)
    have hdivZ_eq : ∀ x : Euc (m + 1), divZ x = w ε ‖x - p‖ := fun x ↦ by
      dsimp [divZ, w]
      rw [div_regRieszDivField s p hε x, radialCutoff,
        show -(((m + 1 : ℕ) : ℝ) + 2 * s) = -((m + 1 : ℕ) : ℝ) - 2 * s by ring]
    have hdivZ_int : Integrable divZ volume :=
      integrable_div_regRieszDivField (by omega) hs0 hε p
    have hdivZ_tot : ∫ x, divZ x = 0 :=
      integral_div_regRieszDivField_eq_zero (by omega) hs0 hε p
    have hgg : ∫ x in Ω, divZ x =
        ∫ x in frontier Ω, radialCutoff p ε x * f x ∂Measure.euclideanHausdorffMeasure m := by
      have h := gaussGreen_c2BoundedOpen hm hΩ hν (contDiff_regRieszDivField s p hε)
      refine h.trans (setIntegral_congr_fun isClosed_frontier.measurableSet fun x _ ↦ ?_)
      simp only [regRieszDivField, rieszDivField, f, real_inner_smul_left]
      rw [div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg (x - p)),
        show -(((m + 1 : ℕ) : ℝ) + 2 * s) = -((m + 1 : ℕ) : ℝ) - 2 * s by ring]
      ring
    have hchi_int : Integrable (fun x ↦ rieszSign Ω x * divZ x) volume := by
      refine hdivZ_int.norm.mono'
        ((measurable_rieszSign hΩ.1.measurableSet).aestronglyMeasurable.mul
          hdivZ_int.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [norm_mul, Real.norm_eq_abs, abs_rieszSign, one_mul]
    have hchi_eq : ∫ x, rieszSign Ω x * divZ x =
        -2 * ∫ x in frontier Ω, radialCutoff p ε x * f x ∂Measure.euclideanHausdorffMeasure m := by
      have hpt : ∀ x, rieszSign Ω x * divZ x =
          divZ x - 2 * Ω.indicator divZ x := fun x ↦ by
        by_cases hx : x ∈ Ω <;> simp [rieszSign, hx]
        ring
      simp_rw [hpt]
      rw [integral_sub hdivZ_int ((hdivZ_int.indicator hΩ.1.measurableSet).const_mul 2),
        integral_const_mul, integral_indicator hΩ.1.measurableSet, hdivZ_tot, hgg]
      ring
    have hsplit : ∫ x, rieszSign Ω x * divZ x =
        (∫ x in Metric.ball p ε, rieszSign Ω x * divZ x) +
          ∫ x in (Metric.ball p ε)ᶜ, rieszSign Ω x * divZ x := by
      rw [← setIntegral_union disjoint_compl_right measurableSet_ball.compl
        hchi_int.integrableOn hchi_int.integrableOn, Set.union_compl_self, setIntegral_univ]
    have hout : ∫ x in (Metric.ball p ε)ᶜ, rieszSign Ω x * divZ x =
        -(2 * s) * ∫ x in (Metric.ball p ε)ᶜ,
          rieszSign Ω x / ‖x - p‖ ^ (((m + 1 : ℕ) : ℝ) + 2 * s) := by
      rw [← integral_const_mul]
      have hnull_sph : volume (Metric.sphere p ε) = 0 := Measure.addHaar_sphere volume p ε
      refine setIntegral_congr_ae measurableSet_ball.compl ?_
      filter_upwards [show ∀ᵐ x : Euc (m + 1) ∂volume, x ∉ Metric.sphere p ε by
        rw [ae_iff]
        have heq : {a : Euc (m + 1) | ¬a ∉ Metric.sphere p ε} = Metric.sphere p ε := by
          ext; simp
        rw [heq]; exact hnull_sph] with x hxs hx
      have hxge : ε ≤ ‖x - p‖ := by
        simpa [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt] using hx
      have hxne : ‖x - p‖ ≠ ε := by
        simpa [Metric.mem_sphere, dist_eq_norm] using hxs
      dsimp only [divZ]
      rw [div_regRieszDivField_eq_of_ge s p hε (lt_of_le_of_ne hxge hxne.symm)]
      ring
    rw [hchi_eq, hout] at hsplit
    simp_rw [hdivZ_eq] at hsplit
    field_simp [hs0.ne'] at hsplit ⊢
    linarith
  have hbdry_tend : Tendsto (fun ε : ℝ ↦
      ∫ x in frontier Ω, radialCutoff p ε x * f x ∂Measure.euclideanHausdorffMeasure m)
      (𝓝[>] 0) (𝓝 (∫ x in frontier Ω, f x ∂Measure.euclideanHausdorffMeasure m)) := by
    have hp_null : Measure.euclideanHausdorffMeasure m ({p} : Set (Euc (m + 1))) = 0 := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hH0 : (Measure.hausdorffMeasure (m : ℝ) : Measure (Euc (m + 1))) {p} = 0 :=
        (Measure.hausdorffMeasure_zero_or_top hm_pos {p}).resolve_right (by simp)
      rw [Measure.euclideanHausdorffMeasure_def, smul_apply, hH0, smul_zero]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x‖)
      (Eventually.of_forall fun ε ↦
        (((smoothStep1D_contDiff.continuous.comp
          ((continuous_id.sub continuous_const).norm.div_const ε)).aestronglyMeasurable).mul
          hf_int.aestronglyMeasurable))
      (Eventually.of_forall fun ε ↦ Eventually.of_forall fun x ↦ by
        dsimp only [radialCutoff]
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (smoothStep1D_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (smoothStep1D_le_one _))
      hf_int.norm ?_
    have hae_ne : ∀ᵐ x ∂((Measure.euclideanHausdorffMeasure m).restrict (frontier Ω)), x ≠ p := by
      rw [ae_iff]
      have hle : ((Measure.euclideanHausdorffMeasure m).restrict (frontier Ω)) {p} = 0 :=
        le_antisymm ((Measure.restrict_le_self _).trans hp_null.le) bot_le
      exact measure_mono_null (fun x hx ↦ by simpa using hx) hle
    filter_upwards [hae_ne] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.mpr (sub_ne_zero.mpr hx))] with ε hε
    rw [radialCutoff_eq_one_of_le hε.1 hε.2.le, one_mul]
  have herr_tend : Tendsto (fun ε : ℝ ↦
      ∫ x in Metric.ball p ε, rieszSign Ω x * w ε ‖x - p‖) (𝓝[>] 0) (𝓝 0) := by
    let H : Set (Euc (m + 1)) := {y | 0 < (WithLp.ofLp (e y)).1}
    set K₁ : ℝ := (2 * s + M) * (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) + 2 * s)
    set K₂ : ℝ := 2 * C * volume.real (Metric.ball (0 : Euc m) 1)
    have hK₁ : 0 ≤ K₁ := by positivity
    have hK₂ : 0 ≤ K₂ := by positivity
    have hbound : ∀ ε : ℝ, 0 < ε → ε < min a b →
        ‖∫ x in Metric.ball p ε, rieszSign Ω x * w ε ‖x - p‖‖ ≤
          2 * K₁ * K₂ * ε ^ (1 - 2 * s) := by
      intro ε hε hεab
      have hH0 := integral_ball_rieszSign_halfSpace_radial_eq_zero e hep ε (w ε)
      have hw_int : IntegrableOn (fun x : Euc (m + 1) ↦ w ε ‖x - p‖) (Metric.ball p ε) volume := by
        have hdiv_int := (integrable_div_regRieszDivField (n := m + 1) (by omega) hs0 hε p
          ).integrableOn (s := Metric.ball p ε)
        refine hdiv_int.congr_fun (fun x _ ↦ ?_) measurableSet_ball
        dsimp [w]
        rw [div_regRieszDivField s p hε x, radialCutoff,
          show -(((m + 1 : ℕ) : ℝ) + 2 * s) = -((m + 1 : ℕ) : ℝ) - 2 * s by ring]
      have hH_meas : MeasurableSet H :=
        (isOpen_lt continuous_const
          (continuous_fst.comp
            ((WithLp.homeomorphProd 2 ℝ (Euc m)).continuous.comp e.continuous))).measurableSet
      have hsub : (∫ x in Metric.ball p ε, rieszSign Ω x * w ε ‖x - p‖) =
          ∫ x in Metric.ball p ε, (rieszSign Ω x - rieszSign H x) * w ε ‖x - p‖ := by
        have h1 : IntegrableOn (fun x ↦ rieszSign Ω x * w ε ‖x - p‖)
            (Metric.ball p ε) volume := by
          refine hw_int.norm.mono' ((measurable_rieszSign hΩ.1.measurableSet
            ).aestronglyMeasurable.mul hw_int.aestronglyMeasurable) ?_
          filter_upwards with x
          rw [norm_mul, Real.norm_eq_abs, abs_rieszSign, one_mul]
        have h2 : IntegrableOn (fun x ↦ rieszSign H x * w ε ‖x - p‖)
            (Metric.ball p ε) volume := by
          refine hw_int.norm.mono' ((measurable_rieszSign hH_meas
            ).aestronglyMeasurable.mul hw_int.aestronglyMeasurable) ?_
          filter_upwards with x
          rw [norm_mul, Real.norm_eq_abs, abs_rieszSign, one_mul]
        rw [← sub_zero (∫ x in Metric.ball p ε, rieszSign Ω x * w ε ‖x - p‖), ← hH0,
          ← integral_sub h1 h2]
        exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ by ring
      rw [hsub]
      let P_ε : Set (ℝ × Euc m) :=
        Set.Icc (-(C * ε ^ 2)) (C * ε ^ 2) ×ˢ Metric.ball (0 : Euc m) ε
      let S_ε : Set (Euc (m + 1)) := e ⁻¹' (WithLp.toLp 2 '' P_ε)
      have hP_meas : MeasurableSet P_ε := measurableSet_Icc.prod measurableSet_ball
      have himg_meas : MeasurableSet (WithLp.toLp 2 '' P_ε) :=
        (WithLp.homeomorphProd 2 ℝ (Euc m)).symm.measurableEmbedding.measurableSet_image.mpr hP_meas
      have hS_meas : MeasurableSet S_ε := himg_meas.preimage e.continuous.measurable
      have hv : volume S_ε = volume P_ε := by
        have hmp_e := measurePreserving_affineIsometryEquiv e
        have hmp_lp : MeasurePreserving (WithLp.toLp 2 : ℝ × Euc m → WithLp 2 (ℝ × Euc m))
            volume volume := WithLp.volume_preserving_toLp ℝ (Euc m)
        have hpre_lp : (WithLp.toLp 2 : ℝ × Euc m → WithLp 2 (ℝ × Euc m)) ⁻¹'
            (WithLp.toLp 2 '' P_ε) = P_ε := Set.preimage_image_eq _ (WithLp.toLp_injective 2)
        rw [hmp_e.measure_preimage himg_meas.nullMeasurableSet,
          ← hmp_lp.measure_preimage himg_meas.nullMeasurableSet, hpre_lp]
      have hvol_S_ne_top : volume S_ε ≠ ⊤ := by
        rw [hv, Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
          measure_ball_lt_top.ne
      have hvol_S : volume.real S_ε = K₂ * ε ^ (m + 2) := by
        rw [Measure.real, hv, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
          Measure.addHaar_ball volume (0 : Euc m) hε.le, finrank_euclideanSpace_fin,
          ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by nlinarith [sq_nonneg ε]),
          ENNReal.toReal_ofReal (pow_nonneg hε.le m)]
        dsimp [K₂, Measure.real]; ring
      have hw_bd : ∀ x ∈ Metric.ball p ε,
          |w ε ‖x - p‖| ≤ K₁ * ε ^ (-(((m + 1 : ℕ) : ℝ) + 2 * s)) := fun x hx ↦ by
        by_cases hlt : ‖x - p‖ < ε / 2
        · have hlt' : |‖x - p‖ / ε| < 1 / 2 := by
            rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hε.le), div_lt_div_iff₀ hε two_pos]
            linarith
          have hw0 : w ε ‖x - p‖ = 0 := by
            dsimp [w]
            rw [smoothStep1D_eq_zero hlt'.le, deriv_smoothStep1D_eq_zero_of_lt hlt']
            simp
          rw [hw0, abs_zero]
          exact mul_nonneg hK₁ (Real.rpow_nonneg hε.le _)
        · have hge : ε / 2 ≤ ‖x - p‖ := le_of_not_gt hlt
          have hx_pos : 0 < ‖x - p‖ := lt_of_lt_of_le (half_pos hε) hge
          have hx_lt : ‖x - p‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hx
          have hpow1 : ‖x - p‖ ^ (-(((m + 1 : ℕ) : ℝ) + 2 * s)) ≤
              (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) + 2 * s) * ε ^ (-(((m + 1 : ℕ) : ℝ) + 2 * s)) := by
            rw [Real.rpow_neg hx_pos.le, Real.rpow_neg hε.le, ← div_eq_mul_inv,
              ← Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) hε.le,
              show (2 : ℝ) / ε = (ε / 2)⁻¹ by field_simp,
              Real.inv_rpow (half_pos hε).le]
            exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos hε) _)
              (Real.rpow_le_rpow (half_pos hε).le hge (by positivity))
          have hpow2 : ε⁻¹ * ‖x - p‖ ^ (1 - ((m + 1 : ℕ) : ℝ) - 2 * s) ≤
              (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) + 2 * s) * ε ^ (-(((m + 1 : ℕ) : ℝ) + 2 * s)) := by
            have hstep : ‖x - p‖ ^ (1 - ((m + 1 : ℕ) : ℝ) - 2 * s) =
                ‖x - p‖ * ‖x - p‖ ^ (-(((m + 1 : ℕ) : ℝ) + 2 * s)) := by
              conv_rhs => lhs; rw [← Real.rpow_one ‖x - p‖]
              rw [← Real.rpow_add hx_pos]; congr 1; ring
            rw [hstep, ← mul_assoc]
            have hratio : ε⁻¹ * ‖x - p‖ ≤ 1 := by
              rw [inv_mul_le_iff₀ hε, mul_one]; exact hx_lt.le
            calc (ε⁻¹ * ‖x - p‖) * ‖x - p‖ ^ (-(((m + 1 : ℕ) : ℝ) + 2 * s))
                ≤ 1 * ‖x - p‖ ^ (-(((m + 1 : ℕ) : ℝ) + 2 * s)) :=
                  mul_le_mul_of_nonneg_right hratio (Real.rpow_nonneg hx_pos.le _)
              _ = ‖x - p‖ ^ (-(((m + 1 : ℕ) : ℝ) + 2 * s)) := one_mul _
              _ ≤ _ := hpow1
          have ht1 : |-(2 * s) * smoothStep1D (‖x - p‖ / ε) *
              ‖x - p‖ ^ (-(((m + 1 : ℕ) : ℝ) + 2 * s))| ≤
              (2 * s) * ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) + 2 * s) *
                ε ^ (-(((m + 1 : ℕ) : ℝ) + 2 * s))) := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * s),
              abs_of_nonneg (smoothStep1D_nonneg _),
              abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
            calc 2 * s * smoothStep1D (‖x - p‖ / ε) *
                    ‖x - p‖ ^ (-(((m + 1 : ℕ) : ℝ) + 2 * s))
                ≤ 2 * s * 1 * ‖x - p‖ ^ (-(((m + 1 : ℕ) : ℝ) + 2 * s)) := by
                  gcongr; exact smoothStep1D_le_one _
              _ = 2 * s * ‖x - p‖ ^ (-(((m + 1 : ℕ) : ℝ) + 2 * s)) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hpow1 (by positivity)
          have ht2 : |(deriv smoothStep1D (‖x - p‖ / ε) / ε) *
              ‖x - p‖ ^ (1 - ((m + 1 : ℕ) : ℝ) - 2 * s)| ≤
              M * ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) + 2 * s) *
                ε ^ (-(((m + 1 : ℕ) : ℝ) + 2 * s))) := by
            rw [abs_mul, abs_div, abs_of_pos hε,
              abs_of_nonneg (Real.rpow_nonneg hx_pos.le _), div_eq_mul_inv, mul_assoc]
            calc |deriv smoothStep1D (‖x - p‖ / ε)| *
                    (ε⁻¹ * ‖x - p‖ ^ (1 - ((m + 1 : ℕ) : ℝ) - 2 * s))
                ≤ M * (ε⁻¹ * ‖x - p‖ ^ (1 - ((m + 1 : ℕ) : ℝ) - 2 * s)) :=
                  mul_le_mul_of_nonneg_right (hM_bd _) (by positivity)
              _ ≤ _ := mul_le_mul_of_nonneg_left hpow2 hM_nonneg
          calc |w ε ‖x - p‖|
              ≤ |-(2 * s) * smoothStep1D (‖x - p‖ / ε) *
                    ‖x - p‖ ^ (-(((m + 1 : ℕ) : ℝ) + 2 * s))| +
                  |(deriv smoothStep1D (‖x - p‖ / ε) / ε) *
                    ‖x - p‖ ^ (1 - ((m + 1 : ℕ) : ℝ) - 2 * s)| := abs_add_le _ _
            _ ≤ _ := by linarith
      have hsupp_pt : ∀ x ∈ Metric.ball p ε,
          ‖(rieszSign Ω x - rieszSign H x) * w ε ‖x - p‖‖ ≤
            S_ε.indicator (fun _ ↦ 2 * K₁ * ε ^ (-(((m + 1 : ℕ) : ℝ) + 2 * s))) x := by
        intro x hx
        by_cases hxS : x ∈ S_ε
        · rw [Set.indicator_of_mem hxS, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          have hdiff : |rieszSign Ω x - rieszSign H x| ≤ 2 := by
            calc |rieszSign Ω x - rieszSign H x|
                ≤ |rieszSign Ω x| + |rieszSign H x| := abs_sub _ _
              _ = 2 := by rw [abs_rieszSign, abs_rieszSign]; norm_num
          calc |rieszSign Ω x - rieszSign H x| * |w ε ‖x - p‖|
              ≤ 2 * (K₁ * ε ^ (-(((m + 1 : ℕ) : ℝ) + 2 * s))) :=
                mul_le_mul hdiff (hw_bd x hx) (abs_nonneg _) zero_le_two
            _ = 2 * K₁ * ε ^ (-(((m + 1 : ℕ) : ℝ) + 2 * s)) := by ring
        · rw [Set.indicator_of_notMem hxS]
          have hnorm_ex : ‖e x‖ < ε := by
            have h : ‖e x - e p‖ < ε := by
              rw [← dist_eq_norm, e.isometry.dist_eq, dist_eq_norm]
              simpa [Metric.mem_ball, dist_eq_norm] using hx
            simpa [hep] using h
          set t : ℝ := (WithLp.ofLp (e x)).1
          set y : Euc m := (WithLp.ofLp (e x)).2
          have ht_lt : |t| < ε := by
            have hle : |t| ≤ ‖e x‖ := by
              rw [WithLp.prod_norm_eq_of_L2]
              have hsq : t ^ 2 ≤ ‖(e x).fst‖ ^ 2 + ‖(e x).snd‖ ^ 2 := by
                change t ^ 2 ≤ ‖t‖ ^ 2 + ‖y‖ ^ 2
                rw [Real.norm_eq_abs, sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _)
              simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
            exact hle.trans_lt hnorm_ex
          have hy_lt : ‖y‖ < ε := by
            have hle : ‖y‖ ≤ ‖e x‖ := by
              rw [WithLp.prod_norm_eq_of_L2]
              have hsq : ‖y‖ ^ 2 ≤ ‖(e x).fst‖ ^ 2 + ‖(e x).snd‖ ^ 2 := by
                change ‖y‖ ^ 2 ≤ ‖t‖ ^ 2 + ‖y‖ ^ 2
                exact le_add_of_nonneg_left (sq_nonneg _)
              simpa [Real.sqrt_sq (norm_nonneg y)] using Real.sqrt_le_sqrt hsq
            exact hle.trans_lt hnorm_ex
          have hcyl : e x ∈ TauCeti.normalCylinder a b := by
            rw [TauCeti.mem_normalCylinder]
            have ht' : |t| < a := ht_lt.trans (hεab.trans_le (min_le_left a b))
            exact ⟨(abs_lt.mp ht').1, (abs_lt.mp ht').2,
              hy_lt.trans (hεab.trans_le (min_le_right a b))⟩
          have ht_gt : C * ε ^ 2 < |t| := by
            by_contra hle; push Not at hle
            apply hxS
            refine ⟨(t, y), ⟨abs_le.mp hle,
              by simpa [Metric.mem_ball, dist_zero_right] using hy_lt⟩,
              WithLp.ofLp_injective 2 rfl⟩
          have hgy_lt : |g y| < |t| := by
            calc |g y| ≤ C * ‖y‖ ^ 2 := hg_bd y
              _ ≤ C * ε ^ 2 := mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg y) hy_lt.le 2) hC_nonneg
              _ < |t| := ht_gt
          have hiff : x ∈ Ω ↔ x ∈ H := by
            have hΩx := hmem_Ω (e x) hcyl
            rw [e.symm_apply_apply] at hΩx
            rw [hΩx]
            change g y < t ↔ 0 < t
            rcases lt_or_ge t 0 with htn | htp
            · have h1 : ¬ g y < t := by
                have hgt : g y ≥ -|g y| := neg_abs_le (g y)
                rw [abs_of_neg htn] at hgy_lt; linarith
              exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h (not_lt.mpr htn.le)⟩
            · have h1 : g y < t := by
                have hle : g y ≤ |g y| := le_abs_self (g y)
                rw [abs_of_nonneg htp] at hgy_lt; linarith
              have htp_pos : 0 < t := lt_of_le_of_ne htp (fun h0 ↦ by
                rw [← h0, abs_zero] at hgy_lt; linarith [abs_nonneg (g y)])
              exact ⟨fun _ ↦ htp_pos, fun _ ↦ h1⟩
          have hchi_eq : rieszSign Ω x = rieszSign H x := by
            by_cases hxH : x ∈ H
            · simp only [rieszSign, Set.indicator_of_mem (hiff.mpr hxH), Set.indicator_of_mem hxH]
            · simp only [rieszSign, Set.indicator_of_notMem (mt hiff.mp hxH),
                Set.indicator_of_notMem hxH]
          simp [hchi_eq]
      have hdom_int : IntegrableOn (S_ε.indicator (fun _ : Euc (m + 1) ↦
          2 * K₁ * ε ^ (-(((m + 1 : ℕ) : ℝ) + 2 * s)))) (Metric.ball p ε) volume :=
        (integrableOn_const (measure_ball_lt_top.ne)).indicator hS_meas
      have hdiff_int : IntegrableOn
          (fun x : Euc (m + 1) ↦ (rieszSign Ω x - rieszSign H x) * w ε ‖x - p‖)
          (Metric.ball p ε) volume := by
        refine (hw_int.norm.const_mul 2).mono'
          (((measurable_rieszSign hΩ.1.measurableSet).sub
            (measurable_rieszSign hH_meas)).aestronglyMeasurable.mul
            hw_int.aestronglyMeasurable) ?_
        filter_upwards with x
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        calc |rieszSign Ω x - rieszSign H x| * |w ε ‖x - p‖|
            ≤ (|rieszSign Ω x| + |rieszSign H x|) * |w ε ‖x - p‖| :=
              mul_le_mul_of_nonneg_right (abs_sub _ _) (abs_nonneg _)
          _ = 2 * |w ε ‖x - p‖| := by rw [abs_rieszSign, abs_rieszSign]; norm_num
          _ = 2 * ‖w ε ‖x - p‖‖ := by rw [Real.norm_eq_abs]
      have hnorm_le := (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on hdiff_int.norm hdom_int measurableSet_ball hsupp_pt)
      have hdom_eval : ∫ x in Metric.ball p ε, S_ε.indicator (fun _ : Euc (m + 1) ↦
          2 * K₁ * ε ^ (-(((m + 1 : ℕ) : ℝ) + 2 * s))) x ≤
          2 * K₁ * K₂ * ε ^ (1 - 2 * s) := by
        rw [setIntegral_indicator hS_meas, setIntegral_const, smul_eq_mul]
        have hvol_le : volume.real (Metric.ball p ε ∩ S_ε) ≤ volume.real S_ε :=
          ENNReal.toReal_mono hvol_S_ne_top (measure_mono Set.inter_subset_right)
        calc volume.real (Metric.ball p ε ∩ S_ε) *
                (2 * K₁ * ε ^ (-(((m + 1 : ℕ) : ℝ) + 2 * s)))
            ≤ volume.real S_ε * (2 * K₁ * ε ^ (-(((m + 1 : ℕ) : ℝ) + 2 * s))) :=
              mul_le_mul_of_nonneg_right hvol_le (by positivity)
          _ = (K₂ * ε ^ (m + 2)) * (2 * K₁ * ε ^ (-(((m + 1 : ℕ) : ℝ) + 2 * s))) := by
              rw [hvol_S]
          _ = 2 * K₁ * K₂ * (ε ^ (m + 2) * ε ^ (-(((m + 1 : ℕ) : ℝ) + 2 * s))) := by ring
          _ = 2 * K₁ * K₂ * ε ^ (1 - 2 * s) := by
              rw [← Real.rpow_natCast ε (m + 2), ← Real.rpow_add hε]
              congr 2; push_cast; ring
      exact hnorm_le.trans hdom_eval
    refine squeeze_zero_norm' ?_ (by
      have hr : Tendsto (fun ε : ℝ ↦ ε ^ (1 - 2 * s)) (𝓝[>] 0) (𝓝 0) := by
        have hc := (Real.continuousAt_rpow_const 0 (1 - 2 * s)
          (Or.inr (by linarith))).continuousWithinAt.tendsto (s := Set.Ioi 0)
        simpa [Real.zero_rpow (by linarith : (1 - 2 * s) ≠ 0)] using hc
      have h0 : Tendsto (fun ε : ℝ ↦ (2 * K₁ * K₂) * ε ^ (1 - 2 * s)) (𝓝[>] 0)
          (𝓝 ((2 * K₁ * K₂) * 0)) := tendsto_const_nhds.mul hr
      simpa using h0)
    filter_upwards [Ioo_mem_nhdsGT (lt_min ha hb)] with ε hε
    exact hbound ε hε.1 hε.2
  have hsum := (hbdry_tend.const_mul s⁻¹).add (herr_tend.const_mul (2 * s)⁻¹)
  rw [mul_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (hrep ε hε).symm

end PaperLib.HypersurfaceRigidity
