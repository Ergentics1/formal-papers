module

public import PaperLib.Analysis.ODE.CrumDarboux
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.ODE.Gronwall

/-!
# Sub-Threshold Decaying Jost Solutions for 1D Schrödinger Equations

Construction, Volterra integral equation, exponential decay asymptotics, `L²([0, ∞))` membership,
uniqueness, and continuous parameter dependence as `x → +∞` for the decaying Jost branch
`ODE.jostDecay κ q` of the 1D Schrödinger equation `y''(x) = (κ^2 - q(x)) y(x)` (`κ > 0`) for
continuous short-range potentials `q ∈ C(ℝ) ∩ L¹([0, ∞))`.

## Main declarations

* `ODE.jostDecay`, `ODE.contDiff_jostDecay`, `ODE.deriv_deriv_jostDecay`,
  `ODE.schrodingerOp_jostDecay`, `ODE.schrodingerOp_sub_jostDecay`.
* `ODE.tendsto_exp_mul_jostDecay`, `ODE.tendsto_exp_mul_deriv_jostDecay`,
  `ODE.integrableOn_sq_jostDecay`, `ODE.volterra_jostDecay`,
  `ODE.eq_jostDecay_of_tendsto_exp_mul`.
* `ODE.continuousAt_jostDecay_left`, `ODE.continuousAt_deriv_jostDecay_left`.
* `ODE.jostDecay_zero_pot`, `ODE.jostDecay_nonintegrable_pot_counterexample`.

## Source correspondence

- Textbooks: E. A. Coddington and N. Levinson, *Theory of Ordinary Differential Equations*,
  McGraw-Hill (1955), Ch. 3, §8; K. Chadan and P. C. Sabatier, *Inverse Problems in Quantum
  Scattering Theory*, 2nd ed., Springer (1989), Ch. I; M. Reed and B. Simon, *Methods of Modern
  Mathematical Physics, Vol. III: Scattering Theory*, Academic Press (1979), §XI.8.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open Real (exp)
open scoped ContDiff NNReal Topology intervalIntegral

namespace ODE

private abbrev BCF (X : ℝ) := BoundedContinuousFunction (Ici X) ℝ

/-! ### Internal Propagator, Tail-Integral, and Separable Volterra Contraction Helpers -/

private lemma c2Props {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y) :
    Differentiable ℝ y ∧ Differentiable ℝ (deriv y) ∧ Continuous (deriv y) ∧
      ∀ x, HasDerivAt y (deriv y x) x ∧ HasDerivAt (deriv y) (deriv (deriv y) x) x := by
  have h2 : ContDiff ℝ ((1 : ℕ) + 1) y := hy
  obtain ⟨hd, _, hc1⟩ := contDiff_succ_iff_deriv.mp h2
  obtain ⟨hd', _⟩ := contDiff_one_iff_deriv.mp hc1
  exact ⟨hd, hd', hc1.continuous, fun x ↦ ⟨(hd x).hasDerivAt, (hd' x).hasDerivAt⟩⟩

private lemma hd_expMul (c x : ℝ) : HasDerivAt (fun s ↦ exp (c * s)) (c * exp (c * x)) x :=
  ((hasDerivAt_id' x).const_mul c).exp.congr_deriv (by ring)

private lemma expAddMul (a b x : ℝ) : exp (a * x) * exp (b * x) = exp ((a + b) * x) := by
  rw [← Real.exp_add, add_mul]

private lemma expMul_cancel (a x : ℝ) : exp (a * x) * exp (-a * x) = 1 := by
  rw [expAddMul]; simp

private lemma expMul_neg2_cancel (a x : ℝ) : exp (2 * a * x) * exp (-2 * a * x) = 1 := by
  rw [expAddMul]; simp

private lemma expNeg2_mul_exp (a x : ℝ) : exp (-2 * a * x) * exp (a * x) = exp (-a * x) := by
  rw [expAddMul]; congr 1; ring

private def companionCLM (Q : ℝ → ℝ) (x : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) +
    Q x • (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)

private lemma companionCLM_apply (Q : ℝ → ℝ) (x : ℝ) (p : ℝ × ℝ) :
    companionCLM Q x p = (p.2, Q x * p.1) := by ext <;> simp [companionCLM]

private lemma contCLM {Q : ℝ → ℝ} (hQ : Continuous Q) : Continuous (companionCLM Q) :=
  continuous_const.add (hQ.smul continuous_const)

private def ext2 (Q : ℝ → ℝ) (x₀ u₀ v₀ x : ℝ) : ℝ :=
  (TauCeti.linearPropagator (companionCLM Q) x x₀ (u₀, v₀)).1

private def ext2' (Q : ℝ → ℝ) (x₀ u₀ v₀ x : ℝ) : ℝ :=
  (TauCeti.linearPropagator (companionCLM Q) x x₀ (u₀, v₀)).2

private lemma hasDerivAt_ext2 {Q : ℝ → ℝ} (hQ : Continuous Q) (x₀ u₀ v₀ x : ℝ) :
    HasDerivAt (ext2 Q x₀ u₀ v₀) (ext2' Q x₀ u₀ v₀ x) x ∧
      HasDerivAt (ext2' Q x₀ u₀ v₀) (Q x * ext2 Q x₀ u₀ v₀ x) x := by
  have hW := TauCeti.hasDerivAt_linearPropagator_apply (contCLM hQ) x₀ (u₀, v₀) x
  rw [companionCLM_apply] at hW
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hW,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hW⟩

private lemma deriv_ext2 {Q : ℝ → ℝ} (hQ : Continuous Q) (x₀ u₀ v₀ : ℝ) :
    deriv (ext2 Q x₀ u₀ v₀) = ext2' Q x₀ u₀ v₀ :=
  funext fun x ↦ (hasDerivAt_ext2 hQ x₀ u₀ v₀ x).1.deriv

private lemma deriv_deriv_ext2 {Q : ℝ → ℝ} (hQ : Continuous Q) (x₀ u₀ v₀ x : ℝ) :
    deriv (deriv (ext2 Q x₀ u₀ v₀)) x = Q x * ext2 Q x₀ u₀ v₀ x := by
  rw [deriv_ext2 hQ]; exact (hasDerivAt_ext2 hQ x₀ u₀ v₀ x).2.deriv

private lemma contDiff_ext2 {Q : ℝ → ℝ} (hQ : Continuous Q) (x₀ u₀ v₀ : ℝ) :
    ContDiff ℝ 2 (ext2 Q x₀ u₀ v₀) := by
  have hy : Differentiable ℝ (ext2 Q x₀ u₀ v₀) :=
    fun x ↦ (hasDerivAt_ext2 hQ x₀ u₀ v₀ x).1.differentiableAt
  have hy' : Differentiable ℝ (ext2' Q x₀ u₀ v₀) :=
    fun x ↦ (hasDerivAt_ext2 hQ x₀ u₀ v₀ x).2.differentiableAt
  have hc1 : ContDiff ℝ 1 (ext2' Q x₀ u₀ v₀) := contDiff_one_iff_deriv.mpr ⟨hy', by
    rw [show deriv (ext2' Q x₀ u₀ v₀) = fun x ↦ Q x * ext2 Q x₀ u₀ v₀ x from
      funext fun x ↦ (hasDerivAt_ext2 hQ x₀ u₀ v₀ x).2.deriv]; exact hQ.mul hy.continuous⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hy, by simp, by rwa [deriv_ext2 hQ]⟩

private lemma eq_ext2_of_global {Q y : ℝ → ℝ} (hQ : Continuous Q) (hy : ContDiff ℝ 2 y)
    (hode : ∀ x, deriv (deriv y) x = Q x * y x) (x₀ x : ℝ) :
    y x = ext2 Q x₀ (y x₀) (deriv y x₀) x ∧ deriv y x = ext2' Q x₀ (y x₀) (deriv y x₀) x := by
  obtain ⟨_, _, _, hd⟩ := c2Props hy
  have hpair : ∀ t, HasDerivAt (fun s ↦ (y s, deriv y s))
      (companionCLM Q t (y t, deriv y t)) t := fun t ↦ by
    rw [companionCLM_apply, ← hode t]; exact (hd t).1.prodMk (hd t).2
  have heq := TauCeti.eq_linearPropagator_apply (contCLM hQ) hpair x x₀
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

private lemma eq_evEq2 {Q y₁ y₂ : ℝ → ℝ} (hQ : Continuous Q)
    (hy₁ : ContDiff ℝ 2 y₁) (h₁ : ∀ x, deriv (deriv y₁) x = Q x * y₁ x)
    (hy₂ : ContDiff ℝ 2 y₂) (h₂ : ∀ x, deriv (deriv y₂) x = Q x * y₂ x)
    {x₀ : ℝ} (hev : y₁ =ᶠ[𝓝 x₀] y₂) (x : ℝ) : y₁ x = y₂ x := by
  rw [(eq_ext2_of_global hQ hy₁ h₁ x₀ x).1, hev.eq_of_nhds, hev.deriv_eq,
    ← (eq_ext2_of_global hQ hy₂ h₂ x₀ x).1]

private lemma contAt_param2 {α : Type*} [TopologicalSpace α]
    {Q : α → ℝ → ℝ} (hQ : Continuous (Function.uncurry Q)) {w : α → ℝ × ℝ} {a₀ : α}
    (hw : ContinuousAt w a₀) (X x : ℝ) :
    ContinuousAt (fun a ↦ TauCeti.linearPropagator (companionCLM (Q a)) x X (w a)) a₀ := by
  have hP : Continuous (Function.uncurry fun a ↦ companionCLM (Q a)) := by
    change Continuous fun p : α × ℝ ↦ (ContinuousLinearMap.inl ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ) + Q p.1 p.2 •
        (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ); fun_prop
  have hc : Continuous fun a ↦ TauCeti.linearPropagator (companionCLM (Q a)) x X := by
    simp only [TauCeti.linearPropagator_def]
    exact ((TauCeti.continuous_parametric_dysonSeriesLeft hP).comp
      (continuous_id.prodMk continuous_const)).mul ((TauCeti.continuous_parametric_dysonSeries
        (p := fun a ↦ -companionCLM (Q a)) hP.neg).comp (continuous_id.prodMk continuous_const))
  exact hc.continuousAt.clm_apply hw

private lemma eqOn_Ici_ext2 {Q u u' : ℝ → ℝ} {x₀ : ℝ} (hQ : Continuous Q)
    (hu : ∀ x ∈ Ici x₀, HasDerivWithinAt u (u' x) (Ici x₀) x)
    (hu' : ∀ x ∈ Ici x₀, HasDerivWithinAt u' (Q x * u x) (Ici x₀) x) :
    ∀ x ≥ x₀, u x = ext2 Q x₀ (u x₀) (u' x₀) x ∧ u' x = deriv (ext2 Q x₀ (u x₀) (u' x₀)) x := by
  intro x hx
  let y := ext2 Q x₀ (u x₀) (u' x₀); let y' := ext2' Q x₀ (u x₀) (u' x₀)
  let Z : ℝ → ℝ × ℝ := fun t ↦ (u t - y t, u' t - y' t)
  obtain ⟨K, hK⟩ :=
    (isCompact_Icc (a := x₀) (b := x)).exists_bound_of_continuousOn (contCLM hQ).continuousOn
  have hZderiv : ∀ t ∈ Icc x₀ x, HasDerivWithinAt Z (companionCLM Q t (Z t)) (Icc x₀ x) t :=
    fun t ht ↦ by
      obtain ⟨hy1, hy2⟩ := hasDerivAt_ext2 hQ x₀ (u x₀) (u' x₀) t
      exact (((hu t ht.1).mono Icc_subset_Ici_self).sub (hy1.hasDerivWithinAt (s := Icc x₀ x))
        |>.prodMk (((hu' t ht.1).mono Icc_subset_Ici_self).sub
        (hy2.hasDerivWithinAt (s := Icc x₀ x)))).congr_deriv
        (by simp [Z, y, y', companionCLM_apply]; ring)
  have hZ0 : Z x₀ = 0 := by
    simp [Z, y, y', ext2, ext2', TauCeti.linearPropagator_self (contCLM hQ) x₀]
  have hzero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hZderiv
    (fun t ht ↦ (companionCLM Q t).le_opNorm (Z t) |>.trans
      (mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg _)))
    (left_mem_Icc.mpr hx) hZ0 x (right_mem_Icc.mpr hx)
  rw [deriv_ext2 hQ]
  exact ⟨sub_eq_zero.mp (congrArg Prod.fst hzero), sub_eq_zero.mp (congrArg Prod.snd hzero)⟩

private lemma setInt_mono {f : ℝ → ℝ} {s t : Set ℝ} (ht : MeasurableSet t) (hst : s ⊆ t)
    (hf : IntegrableOn f t) (h0 : ∀ x ∈ t, 0 ≤ f x) : ∫ x in s, f x ≤ ∫ x in t, f x :=
  setIntegral_mono_set hf (by filter_upwards [ae_restrict_mem ht] with x hx; exact h0 x hx)
    (Eventually.of_forall hst)

private lemma intOn_Ici {f g : ℝ → ℝ} {X : ℝ} (hf : Continuous f) (hg : IntegrableOn g (Ici X))
    (hle : ∀ t ≥ X, |f t| ≤ g t) : IntegrableOn f (Ici X) := by
  refine hg.mono' (hf.aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  simpa only [Real.norm_eq_abs] using hle t ht

private lemma abs_setInt_Ici_mul_le {f g : ℝ → ℝ} {x C : ℝ} (_ : 0 ≤ C) (hf : Continuous f)
    (hg : IntegrableOn g (Ici x)) (hle : ∀ t ≥ x, |f t| ≤ C * g t) :
    |∫ t in Ici x, f t| ≤ C * ∫ t in Ici x, g t := by
  have h := abs_integral_le_integral_abs.trans
    (integral_mono_ae (intOn_Ici hf (hg.const_mul C) hle).abs (hg.const_mul C) (by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht; exact hle t ht))
  rwa [integral_const_mul] at h

private lemma setInt_Ici_eq_sub {f : ℝ → ℝ} {X x : ℝ} (hf : IntegrableOn f (Ici X))
    (hx : X ≤ x) : ∫ t in Ici x, f t = (∫ t in Ici X, f t) - ∫ t in X..x, f t := by
  have h1 : (∫ t in Ico X x, f t) + ∫ t in Ici x, f t = ∫ t in Ici X, f t := by
    rw [← setIntegral_union (disjoint_left.mpr fun _ (h1 : _ ∈ Ico X x) h2 ↦ not_lt_of_ge h2 h1.2)
      measurableSet_Ici (hf.mono_set Ico_subset_Ici_self)
      (hf.mono_set (Ici_subset_Ici.mpr hx)), Ico_union_Ici_eq_Ici hx]
  rw [intervalIntegral.integral_of_le hx, integral_Ioc_eq_integral_Ioo,
    ← integral_Ico_eq_integral_Ioo]; linarith

private lemma hdw_setInt_Ici {f : ℝ → ℝ} {X : ℝ} (hf_cont : Continuous f)
    (hf_int : IntegrableOn f (Ici X)) {x : ℝ} (hx : x ∈ Ici X) :
    HasDerivWithinAt (fun s ↦ ∫ t in Ici s, f t) (-f x) (Ici X) x :=
  (show HasDerivAt (fun s ↦ (∫ t in Ici X, f t) - ∫ t in X..s, f t) (-f x) x from by
    simpa using (hf_cont.integral_hasStrictDerivAt X x).hasDerivAt.const_sub _
  ).hasDerivWithinAt.congr (fun s hs ↦ setInt_Ici_eq_sub hf_int hs) (setInt_Ici_eq_sub hf_int hx)

private lemma intInt_tendsto_Ici {f : ℝ → ℝ} (a : ℝ) (hfi : IntegrableOn f (Ici a)) :
    Tendsto (fun x ↦ ∫ t in a..x, f t) atTop (𝓝 (∫ t in Ici a, f t)) := by
  rw [integral_Ici_eq_integral_Ioi]
  exact intervalIntegral_tendsto_integral_Ioi a (hfi.mono_set Ioi_subset_Ici_self) tendsto_id

private lemma tendsto_expNeg_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ exp (-c * x)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
    (tendsto_id.const_mul_atTop' hc)).congr fun _ ↦ by dsimp; ring)

private lemma exists_nat_tail_le {w : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∫ t in Ici (N : ℝ), w t ≤ ε := by
  obtain ⟨N, hN⟩ := (((tendsto_order.mp
    (tendsto_integral_Ici_zero (f := w) tendsto_natCast_atTop_atTop)).2 ε hε)).exists
  exact ⟨N, hN.le⟩

private def extZ {X : ℝ} (z : BCF X) (t : ℝ) : ℝ := z ⟨max t X, le_max_right t X⟩

private lemma continuous_extZ {X : ℝ} (z : BCF X) : Continuous (extZ z) :=
  z.continuous.comp ((continuous_id.max continuous_const).subtype_mk _)

private lemma abs_extZ_le {X : ℝ} (z : BCF X) (t : ℝ) : |extZ z t| ≤ ‖z‖ := z.norm_coe_le_norm _

private lemma abs_extZ_sub_le {X : ℝ} (z₁ z₂ : BCF X) (t : ℝ) :
    |extZ z₁ t - extZ z₂ t| ≤ dist z₁ z₂ := by
  simpa only [Real.dist_eq, extZ] using
    BoundedContinuousFunction.dist_coe_le_dist (f := z₁) (g := z₂) ⟨max t X, le_max_right t X⟩

private lemma extZ_of_ge {X : ℝ} (z : BCF X) {t : ℝ} (ht : X ≤ t) : extZ z t = z ⟨t, ht⟩ := by
  simp [extZ, max_eq_left ht]

private lemma intOn_mul_extZ {X : ℝ} {b : ℝ → ℝ} (hb : Continuous b)
    (hb_int : IntegrableOn b (Ici X)) (z : BCF X) :
    IntegrableOn (fun t ↦ b t * extZ z t) (Ici X) :=
  intOn_Ici (hb.mul (continuous_extZ z)) (hb_int.abs.const_mul ‖z‖) fun t _ ↦ by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (abs_extZ_le z t) (abs_nonneg _)

private def sepVOp {X : ℝ} {a₁ a₂ b₁ b₂ w : ℝ → ℝ} (ha₁ : Continuous a₁) (ha₂ : Continuous a₂)
    (hb₁ : Continuous b₁) (hb₂ : Continuous b₂) (hb₁_int : IntegrableOn b₁ (Ici X))
    (hb₂_int : IntegrableOn b₂ (Ici X)) (hw_int : IntegrableOn w (Ici X))
    (hw_nn : ∀ t ≥ X, 0 ≤ w t) (hK : ∀ x ≥ X, ∀ t ≥ x, |a₁ x * b₁ t + a₂ x * b₂ t| ≤ w t)
    (z : BCF X) : BCF X :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : Ici X ↦ 1 - ∫ t in Ici x.1, (a₁ x.1 * b₁ t + a₂ x.1 * b₂ t) * extZ z t)
    (by
      have hi1 := intOn_mul_extZ hb₁ hb₁_int z; have hi2 := intOn_mul_extZ hb₂ hb₂_int z
      rw [show (fun x : Ici X ↦
            1 - ∫ t in Ici x.1, (a₁ x.1 * b₁ t + a₂ x.1 * b₂ t) * extZ z t) =
          fun x : Ici X ↦ 1 - a₁ x.1 * ((∫ t in Ici X, b₁ t * extZ z t) -
            ∫ t in X..x.1, b₁ t * extZ z t) - a₂ x.1 * ((∫ t in Ici X, b₂ t * extZ z t) -
            ∫ t in X..x.1, b₂ t * extZ z t) by
        ext x; have hsub : Ici x.1 ⊆ Ici X := Ici_subset_Ici.mpr x.2
        rw [show (fun t ↦ (a₁ x.1 * b₁ t + a₂ x.1 * b₂ t) * extZ z t) = fun t ↦
            a₁ x.1 * (b₁ t * extZ z t) + a₂ x.1 * (b₂ t * extZ z t) by ext; ring,
          integral_add ((hi1.mono_set hsub).const_mul _) ((hi2.mono_set hsub).const_mul _),
          integral_const_mul, integral_const_mul, setInt_Ici_eq_sub hi1 x.2,
          setInt_Ici_eq_sub hi2 x.2]; ring]
      have hc1 := intervalIntegral.continuous_primitive (μ := volume)
        (fun p q ↦ (hb₁.mul (continuous_extZ z)).intervalIntegrable p q) X
      have hc2 := intervalIntegral.continuous_primitive (μ := volume)
        (fun p q ↦ (hb₂.mul (continuous_extZ z)).intervalIntegrable p q) X
      fun_prop)
    (1 + ‖z‖ * ∫ t in Ici X, w t)
    (fun x ↦ by
      have hsub : Ici x.1 ⊆ Ici X := Ici_subset_Ici.mpr x.2; rw [Real.norm_eq_abs]
      have hbd := abs_setInt_Ici_mul_le (norm_nonneg z)
        (f := fun t ↦ (a₁ x.1 * b₁ t + a₂ x.1 * b₂ t) * extZ z t)
        (((hb₁.const_mul _).add (hb₂.const_mul _)).mul (continuous_extZ z))
        (hw_int.mono_set hsub) fun t ht ↦ by
          rw [abs_mul, mul_comm]
          exact mul_le_mul (abs_extZ_le z t) (hK x.1 x.2 t ht) (abs_nonneg _) (norm_nonneg z)
      have hmono := mul_le_mul_of_nonneg_left
        (setInt_mono measurableSet_Ici hsub hw_int hw_nn) (norm_nonneg z)
      linarith [abs_sub (1 : ℝ) (∫ t in Ici x.1, (a₁ x.1 * b₁ t + a₂ x.1 * b₂ t) * extZ z t),
        abs_one (α := ℝ)])

private lemma sepVOp_apply {X : ℝ} {a₁ a₂ b₁ b₂ w : ℝ → ℝ} (ha₁ : Continuous a₁)
    (ha₂ : Continuous a₂) (hb₁ : Continuous b₁) (hb₂ : Continuous b₂)
    (hb₁_int : IntegrableOn b₁ (Ici X)) (hb₂_int : IntegrableOn b₂ (Ici X))
    (hw_int : IntegrableOn w (Ici X)) (hw_nn : ∀ t ≥ X, 0 ≤ w t)
    (hK : ∀ x ≥ X, ∀ t ≥ x, |a₁ x * b₁ t + a₂ x * b₂ t| ≤ w t) (z : BCF X) (x : Ici X) :
    sepVOp ha₁ ha₂ hb₁ hb₂ hb₁_int hb₂_int hw_int hw_nn hK z x =
      1 - ∫ t in Ici x.1, (a₁ x.1 * b₁ t + a₂ x.1 * b₂ t) * extZ z t := rfl

private lemma cw_sepVOp {X : ℝ} {a₁ a₂ b₁ b₂ w : ℝ → ℝ} (ha₁ : Continuous a₁)
    (ha₂ : Continuous a₂) (hb₁ : Continuous b₁) (hb₂ : Continuous b₂)
    (hb₁_int : IntegrableOn b₁ (Ici X)) (hb₂_int : IntegrableOn b₂ (Ici X))
    (hw_int : IntegrableOn w (Ici X)) (hw_nn : ∀ t ≥ X, 0 ≤ w t)
    (hK : ∀ x ≥ X, ∀ t ≥ x, |a₁ x * b₁ t + a₂ x * b₂ t| ≤ w t)
    (htail : ∫ t in Ici X, w t ≤ 1 / 2) :
    ContractingWith (1 / 2 : ℝ≥0) (sepVOp ha₁ ha₂ hb₁ hb₂ hb₁_int hb₂_int hw_int hw_nn hK) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun x ↦ ?_
  have hsub : Ici x.1 ⊆ Ici X := Ici_subset_Ici.mpr x.2
  have hi : ∀ z : BCF X,
      IntegrableOn (fun t ↦ (a₁ x.1 * b₁ t + a₂ x.1 * b₂ t) * extZ z t) (Ici x.1) := fun z ↦
    intOn_Ici (((hb₁.const_mul _).add (hb₂.const_mul _)).mul (continuous_extZ z))
      ((hw_int.mono_set hsub).const_mul ‖z‖) fun t ht ↦ by
        rw [abs_mul, mul_comm]
        exact mul_le_mul (abs_extZ_le z t) (hK x.1 x.2 t ht) (abs_nonneg _) (norm_nonneg z)
  rw [sepVOp_apply, sepVOp_apply, Real.dist_eq,
    show (1 - ∫ t in Ici x.1, (a₁ x.1 * b₁ t + a₂ x.1 * b₂ t) * extZ z₁ t) -
        (1 - ∫ t in Ici x.1, (a₁ x.1 * b₁ t + a₂ x.1 * b₂ t) * extZ z₂ t) =
        -(∫ t in Ici x.1, (a₁ x.1 * b₁ t + a₂ x.1 * b₂ t) * (extZ z₁ t - extZ z₂ t)) by
      rw [show (1 - ∫ t in Ici x.1, (a₁ x.1 * b₁ t + a₂ x.1 * b₂ t) * extZ z₁ t) -
          (1 - ∫ t in Ici x.1, (a₁ x.1 * b₁ t + a₂ x.1 * b₂ t) * extZ z₂ t) =
          -((∫ t in Ici x.1, (a₁ x.1 * b₁ t + a₂ x.1 * b₂ t) * extZ z₁ t) -
            ∫ t in Ici x.1, (a₁ x.1 * b₁ t + a₂ x.1 * b₂ t) * extZ z₂ t) by ring,
        ← integral_sub (hi z₁) (hi z₂)]
      congr 1; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring), abs_neg]
  have hbd := abs_setInt_Ici_mul_le dist_nonneg
    (f := fun t ↦ (a₁ x.1 * b₁ t + a₂ x.1 * b₂ t) * (extZ z₁ t - extZ z₂ t))
    (((hb₁.const_mul _).add (hb₂.const_mul _)).mul
      ((continuous_extZ z₁).sub (continuous_extZ z₂)))
    (hw_int.mono_set hsub) fun t ht ↦ by
      rw [abs_mul, mul_comm]
      exact mul_le_mul (abs_extZ_sub_le z₁ z₂ t) (hK x.1 x.2 t ht) (abs_nonneg _) dist_nonneg
  nlinarith [(setInt_mono measurableSet_Ici hsub hw_int hw_nn).trans htail,
    dist_nonneg (x := z₁) (y := z₂)]

/-! ### 1. Sub-Threshold Decaying Jost Solution (`κ > 0`) -/

private def jCutD (κ : ℝ) (q : ℝ → ℝ) : ℝ := by
  classical exact (Nat.find
    (exists_nat_tail_le (w := fun t ↦ |q t| / (2 * κ)) (by norm_num : (0 : ℝ) < 1 / 2)) : ℝ)

private lemma jCutD_spec (κ : ℝ) (q : ℝ → ℝ) :
    0 ≤ jCutD κ q ∧ ∫ t in Ici (jCutD κ q), |q t| / (2 * κ) ≤ 1 / 2 := by
  classical exact ⟨by dsimp [jCutD]; positivity,
    Nat.find_spec (exists_nat_tail_le (w := fun t ↦ |q t| / (2 * κ)) (by norm_num))⟩

private lemma jostKernel_eq (κ x t qt : ℝ) :
    (2 * κ)⁻¹ * qt + (-(2 * κ)⁻¹ * exp (2 * κ * x)) * (exp (-2 * κ * t) * qt) =
      ((1 - exp (-2 * κ * (t - x))) / (2 * κ)) * qt := by
  rw [show -2 * κ * (t - x) = 2 * κ * x + (-2 * κ * t) by ring, Real.exp_add]; ring

private lemma jostKernel_bound {κ x t : ℝ} (hκ : 0 < κ) (hxt : x ≤ t) (qt : ℝ) :
    |((2 * κ)⁻¹ * qt + (-(2 * κ)⁻¹ * exp (2 * κ * x)) * (exp (-2 * κ * t) * qt))| ≤
      |qt| / (2 * κ) := by
  rw [jostKernel_eq]
  have hexp_le : exp (-2 * κ * (t - x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_pos : 0 < exp (-2 * κ * (t - x)) := Real.exp_pos _
  rw [abs_mul, abs_of_nonneg (div_nonneg (by linarith) (by positivity)), mul_comm,
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg qt) (by linarith))
    (by positivity)

private def jVOp {X κ : ℝ} {q : ℝ → ℝ} (hX : 0 ≤ X) (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) : BCF X → BCF X :=
  have hqX := hq_int.mono_set (Ici_subset_Ici.mpr hX)
  have hb₂ : IntegrableOn (fun t ↦ exp (-2 * κ * t) * q t) (Ici X) :=
    intOn_Ici ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hq_cont)
      (hqX.abs.const_mul (exp (-2 * κ * X))) fun t ht ↦ by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (abs_nonneg _)
  sepVOp continuous_const
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    hq_cont ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hq_cont)
    hqX hb₂ (hqX.abs.div_const _) (fun _ _ ↦ by positivity)
    (fun _ _ _ hxt ↦ jostKernel_bound hκ hxt _)

private lemma jVOp_apply {X κ : ℝ} {q : ℝ → ℝ} (hX : 0 ≤ X) (hκ : 0 < κ)
    (hq_cont : Continuous q) (hq_int : IntegrableOn q (Ici 0)) (z : BCF X) (x : Ici X) :
    jVOp hX hκ hq_cont hq_int z x =
      1 - ∫ t in Ici x.1, ((1 - exp (-2 * κ * (t - x.1))) / (2 * κ)) * q t * extZ z t := by
  dsimp [jVOp, sepVOp]; congr 1
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [jostKernel_eq])

private lemma cw_jVOp {X κ : ℝ} {q : ℝ → ℝ} (hX : 0 ≤ X) (hκ : 0 < κ)
    (hq_cont : Continuous q) (hq_int : IntegrableOn q (Ici 0))
    (htail : ∫ t in Ici X, |q t| / (2 * κ) ≤ 1 / 2) :
    ContractingWith (1 / 2 : ℝ≥0) (jVOp hX hκ hq_cont hq_int) :=
  cw_sepVOp _ _ _ _ _ _ _ _ _ htail

private def jFix {κ : ℝ} {q : ℝ → ℝ} (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) : BCF (jCutD κ q) :=
  (cw_jVOp (jCutD_spec κ q).1 hκ hq_cont hq_int
    (jCutD_spec κ q).2).efixedPoint _ 0 (edist_ne_top _ _)

private lemma jFix_isFP {κ : ℝ} {q : ℝ → ℝ} (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) :
    Function.IsFixedPt (jVOp (jCutD_spec κ q).1 hκ hq_cont hq_int)
      (jFix hκ hq_cont hq_int) :=
  (cw_jVOp (jCutD_spec κ q).1 hκ hq_cont hq_int
    (jCutD_spec κ q).2).efixedPoint_isFixedPt (edist_ne_top _ _)

private def jDecayAux (κ : ℝ) (q : ℝ → ℝ) (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) : ℝ → ℝ :=
  let X := jCutD κ q; let z := jFix hκ hq_cont hq_int
  let z'X := ∫ t in Ici X, exp (-2 * κ * (t - X)) * q t * extZ z t
  ext2 (fun t ↦ κ ^ 2 - q t) X (exp (-κ * X) * z ⟨X, le_rfl⟩)
    (exp (-κ * X) * (z'X - κ * z ⟨X, le_rfl⟩))

/-- The **sub-threshold decaying Jost solution** `ODE.jostDecay κ q : ℝ → ℝ` of
`y''(x) = (κ^2 - q(x)) y(x)` for `κ > 0` and `q ∈ C(ℝ) ∩ L¹([0, ∞))`, normalized by
`exp (κ * x) * jostDecay κ q x → 1` as `x → +∞` (and totalized to `0` outside that domain). -/
def jostDecay (κ : ℝ) (q : ℝ → ℝ) : ℝ → ℝ := by
  classical exact if h : 0 < κ ∧ Continuous q ∧ IntegrableOn q (Ici 0) then
    jDecayAux κ q h.1 h.2.1 h.2.2 else 0

@[simp]
private lemma jDecay_eqAux {κ : ℝ} {q : ℝ → ℝ} (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) : jostDecay κ q = jDecayAux κ q hκ hq_cont hq_int := by
  classical simp [jostDecay, hκ, hq_cont, hq_int]

/-- `ODE.jostDecay κ q` is of class `C^2` on `ℝ`. -/
theorem contDiff_jostDecay {κ : ℝ} {q : ℝ → ℝ} (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) : ContDiff ℝ 2 (jostDecay κ q) := by
  rw [jDecay_eqAux hκ hq_cont hq_int]; exact contDiff_ext2 (continuous_const.sub hq_cont) _ _ _

/-- `ODE.jostDecay κ q` solves `y''(x) = (κ^2 - q(x)) y(x)` for all `x ∈ ℝ`. -/
theorem deriv_deriv_jostDecay {κ : ℝ} {q : ℝ → ℝ} (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) (x : ℝ) :
    deriv (deriv (jostDecay κ q)) x = (κ ^ 2 - q x) * jostDecay κ q x := by
  rw [jDecay_eqAux hκ hq_cont hq_int]
  exact deriv_deriv_ext2 (continuous_const.sub hq_cont) _ _ _ x

/-- Eigenfunction equation `(H_{-q} f_-)(x) = -κ^2 f_-(x)` for `ODE.jostDecay`. -/
theorem schrodingerOp_jostDecay {κ : ℝ} {q : ℝ → ℝ} (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) (x : ℝ) :
    schrodingerOp (-q) (jostDecay κ q) x = -(κ ^ 2) * jostDecay κ q x := by
  rw [schrodingerOp_def, deriv_deriv_jostDecay hκ hq_cont hq_int]; simp; ring

/-- Homogeneous operator form `(H_{κ^2 - q} f_-)(x) = 0` for `ODE.jostDecay`. -/
theorem schrodingerOp_sub_jostDecay {κ : ℝ} {q : ℝ → ℝ} (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) (x : ℝ) :
    schrodingerOp (fun t ↦ κ ^ 2 - q t) (jostDecay κ q) x = 0 := by
  rw [schrodingerOp_def, deriv_deriv_jostDecay hκ hq_cont hq_int]; ring

private lemma intOn_expNeg2 {X κ : ℝ} {q Z : ℝ → ℝ} {B : ℝ} (hX : 0 ≤ X)
    (hκ : 0 < κ) (hq_cont : Continuous q) (hq_int : IntegrableOn q (Ici 0))
    (hZ_cont : Continuous Z) (hZ_bd : ∀ t ≥ X, |Z t| ≤ B) :
    IntegrableOn (fun t ↦ exp (-2 * κ * t) * q t * Z t) (Ici X) :=
  intOn_Ici (by fun_prop) ((hq_int.mono_set (Ici_subset_Ici.mpr hX)).abs.const_mul B)
    fun t ht ↦ by
      have hexp : exp (-2 * κ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hexp (abs_nonneg _)) (hZ_bd t ht)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma hdw_volterraRhs {X κ : ℝ} {q Z : ℝ → ℝ} {B : ℝ}
    (hX : 0 ≤ X) (hκ : 0 < κ) (hq_cont : Continuous q) (hq_int : IntegrableOn q (Ici 0))
    (hZ_cont : Continuous Z) (hZ_bd : ∀ t ≥ X, |Z t| ≤ B) :
    (∀ x ∈ Ici X, HasDerivWithinAt
        (fun s ↦ 1 - ∫ t in Ici s, ((1 - exp (-2 * κ * (t - s))) / (2 * κ)) * q t * Z t)
        (∫ t in Ici x, exp (-2 * κ * (t - x)) * q t * Z t) (Ici X) x) ∧
      (∀ x ∈ Ici X, HasDerivWithinAt
        (fun s ↦ ∫ t in Ici s, exp (-2 * κ * (t - s)) * q t * Z t)
        (2 * κ * (∫ t in Ici x, exp (-2 * κ * (t - x)) * q t * Z t) - q x * Z x)
        (Ici X) x) := by
  have hqX := hq_int.mono_set (Ici_subset_Ici.mpr hX)
  have hi1 : IntegrableOn (fun t ↦ q t * Z t) (Ici X) :=
    intOn_Ici (by fun_prop) (hqX.abs.const_mul B) fun t ht ↦ by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hZ_bd t ht) (abs_nonneg _)
  have hi2 := intOn_expNeg2 hX hκ hq_cont hq_int hZ_cont hZ_bd
  let Rsplit := fun x ↦ 1 - (2 * κ)⁻¹ * (∫ t in Ici x, q t * Z t) +
    (2 * κ)⁻¹ * exp (2 * κ * x) * (∫ t in Ici x, exp (-2 * κ * t) * q t * Z t)
  let R'split := fun x ↦ exp (2 * κ * x) * ∫ t in Ici x, exp (-2 * κ * t) * q t * Z t
  have hR_eq : ∀ x ∈ Ici X, (1 - ∫ t in Ici x,
      ((1 - exp (-2 * κ * (t - x))) / (2 * κ)) * q t * Z t) = Rsplit x := fun x hx ↦ by
    have hsub : Ici x ⊆ Ici X := Ici_subset_Ici.mpr hx
    have hfn : (fun t ↦ ((1 - exp (-2 * κ * (t - x))) / (2 * κ)) * q t * Z t) = fun t ↦
        (2 * κ)⁻¹ * (q t * Z t) + (-(2 * κ)⁻¹ * exp (2 * κ * x)) *
          (exp (-2 * κ * t) * q t * Z t) := by
      ext t; rw [show -2 * κ * (t - x) = 2 * κ * x + (-2 * κ * t) by ring, Real.exp_add]; ring
    rw [hfn, integral_add ((hi1.mono_set hsub).const_mul _) ((hi2.mono_set hsub).const_mul _),
      integral_const_mul, integral_const_mul]; dsimp [Rsplit]; ring
  have hR'_eq : ∀ x : ℝ, (∫ t in Ici x, exp (-2 * κ * (t - x)) * q t * Z t) = R'split x :=
    fun x ↦ by
      dsimp [R'split]; rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by
        dsimp only; rw [show -2 * κ * (t - x) = 2 * κ * x + (-2 * κ * t) by ring, Real.exp_add]
        ring)
  have hexp_d : ∀ x : ℝ,
      HasDerivWithinAt (fun s ↦ exp (2 * κ * s)) (2 * κ * exp (2 * κ * x)) (Ici X) x :=
    fun x ↦ (hd_expMul (2 * κ) x).hasDerivWithinAt
  have hd2 := fun x hx ↦ hdw_setInt_Ici (f := fun t ↦ exp (-2 * κ * t) * q t * Z t)
    (by fun_prop) hi2 (x := x) hx
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hd1 := hdw_setInt_Ici (f := fun t ↦ q t * Z t) (by fun_prop) hi1 hx
    have hds : HasDerivWithinAt Rsplit (R'split x) (Ici X) x := by
      have hlin := ((hasDerivWithinAt_const x (Ici X) (1 : ℝ)).sub (hd1.const_mul (2 * κ)⁻¹)).add
        (((hexp_d x).mul (hd2 x hx)).const_mul (2 * κ)⁻¹)
      refine (hlin.congr (fun _ _ ↦ by dsimp [Rsplit]; ring)
        (by dsimp [Rsplit]; ring)).congr_deriv ?_
      have hk_inv : (2 * κ)⁻¹ * (2 * κ) = 1 := inv_mul_cancel₀ (by positivity)
      dsimp [R'split]
      linear_combination -(2 * κ)⁻¹ * (q x * Z x) * expMul_neg2_cancel κ x +
        (exp (2 * κ * x) * ∫ t in Ici x, exp (-2 * κ * t) * q t * Z t) * hk_inv
    rw [hR'_eq x]; exact hds.congr (fun s hs ↦ hR_eq s hs) (hR_eq x hx)
  · have hds : HasDerivWithinAt R'split (2 * κ * R'split x - q x * Z x) (Ici X) x := by
      refine (((hexp_d x).mul (hd2 x hx)).congr (fun _ _ ↦ rfl) rfl).congr_deriv ?_
      dsimp [R'split]; linear_combination -(q x * Z x) * expMul_neg2_cancel κ x
    rw [hR'_eq x]; exact hds.congr (fun s _ ↦ hR'_eq s) (hR'_eq x)

private lemma jDecay_tail {κ : ℝ} {q : ℝ → ℝ} (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) {x : ℝ} (hx : jCutD κ q ≤ x) :
    extZ (jFix hκ hq_cont hq_int) x =
      1 - ∫ t in Ici x, ((1 - exp (-2 * κ * (t - x))) / (2 * κ)) * q t *
        extZ (jFix hκ hq_cont hq_int) t ∧
    jostDecay κ q x = exp (-κ * x) * extZ (jFix hκ hq_cont hq_int) x ∧
    deriv (jostDecay κ q) x = exp (-κ * x) *
      ((∫ t in Ici x, exp (-2 * κ * (t - x)) * q t * extZ (jFix hκ hq_cont hq_int) t) -
        κ * extZ (jFix hκ hq_cont hq_int) x) := by
  let X := jCutD κ q; let z := jFix hκ hq_cont hq_int
  have hfp : ∀ s ≥ X, extZ z s =
      1 - ∫ t in Ici s, ((1 - exp (-2 * κ * (t - s))) / (2 * κ)) * q t * extZ z t :=
    fun s hs ↦ by
      have hz := congrArg (fun f : BCF X ↦ f ⟨s, hs⟩) (jFix_isFP hκ hq_cont hq_int)
      rw [jVOp_apply] at hz; rw [extZ_of_ge z hs, ← hz]
  obtain ⟨hR, hR'⟩ := hdw_volterraRhs (jCutD_spec κ q).1 hκ hq_cont hq_int
    (continuous_extZ z) (fun t _ ↦ abs_extZ_le z t)
  let R' := fun s ↦ ∫ t in Ici s, exp (-2 * κ * (t - s)) * q t * extZ z t
  have hz_d : ∀ s ∈ Ici X, HasDerivWithinAt (extZ z) (R' s) (Ici X) s := fun s hs ↦
    (hR s hs).congr (fun r hr ↦ hfp r hr) (hfp s hs)
  let u := fun s ↦ exp (-κ * s) * extZ z s
  let u' := fun s ↦ exp (-κ * s) * (R' s - κ * extZ z s)
  have hexp_d : ∀ s : ℝ, HasDerivWithinAt (fun r ↦ exp (-κ * r))
      (-κ * exp (-κ * s)) (Ici X) s := fun s ↦ (hd_expMul (-κ) s).hasDerivWithinAt
  have hu_d : ∀ s ∈ Ici X, HasDerivWithinAt u (u' s) (Ici X) s := fun s hs ↦
    ((hexp_d s).mul (hz_d s hs)).congr_deriv (by dsimp [u']; ring)
  have hu'_d : ∀ s ∈ Ici X, HasDerivWithinAt u' ((κ ^ 2 - q s) * u s) (Ici X) s := fun s hs ↦
    ((hexp_d s).mul ((hR' s hs).sub ((hz_d s hs).const_mul κ))).congr_deriv
      (by dsimp [u, R']; ring)
  obtain ⟨h1, h2⟩ := eqOn_Ici_ext2 (continuous_const.sub hq_cont) hu_d hu'_d x hx
  have hX0 : extZ z X = z ⟨X, le_rfl⟩ := extZ_of_ge z le_rfl
  rw [jDecay_eqAux hκ hq_cont hq_int]; dsimp only [jDecayAux]; rw [← hX0]
  exact ⟨hfp x hx, h1.symm, h2.symm⟩

private def bcfTendsto {X : ℝ} {f : ℝ → ℝ} {L : ℝ} (hf : Continuous f)
    (hlim : Tendsto f atTop (𝓝 L)) : BCF X := by
  have hbd : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ≥ X, |f x| ≤ B := by
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
      (((tendsto_order.mp hlim).2 (|L| + 1) (by linarith [le_abs_self L])).and
        ((tendsto_order.mp hlim).1 (-(|L| + 1)) (by linarith [neg_abs_le L])))
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := X) (b := max R₀ X)).exists_bound_of_continuousOn
      hf.continuousOn
    refine ⟨max (max M₀ (|L| + 1)) 0, le_max_right _ 0, fun t ht ↦ ?_⟩
    by_cases htR : t ≤ max R₀ X
    · exact (by simpa [Real.norm_eq_abs] using hM₀ t ⟨ht, htR⟩ : |f t| ≤ M₀).trans
        ((le_max_left _ _).trans (le_max_left _ 0))
    · push Not at htR
      obtain ⟨h1, h2⟩ := hR₀ t ((le_max_left R₀ X).trans htR.le)
      exact (abs_le.mpr ⟨h2.le, h1.le⟩).trans ((le_max_right _ _).trans (le_max_left _ 0))
  exact BoundedContinuousFunction.ofNormedAddCommGroup (fun x : Ici X ↦ f x.1)
    (hf.comp continuous_subtype_val) (Classical.choose hbd) fun x ↦ by
      rw [Real.norm_eq_abs]; exact (Classical.choose_spec hbd).2 x.1 x.2

private lemma bcfTendsto_apply {X : ℝ} {f : ℝ → ℝ} {L : ℝ} (hf : Continuous f)
    (hlim : Tendsto f atTop (𝓝 L)) (x : Ici X) : bcfTendsto hf hlim x = f x.1 := rfl

private lemma jostKernel_abs_le {κ x t : ℝ} (hκ : 0 < κ) (hxt : x ≤ t) (qt : ℝ) :
    |((1 - exp (-2 * κ * (t - x))) / (2 * κ)) * qt| ≤ |qt| / (2 * κ) := by
  rw [← jostKernel_eq]; exact jostKernel_bound hκ hxt qt

private lemma tendsto_jVInt_zero {X κ : ℝ} {q Z : ℝ → ℝ} {B : ℝ}
    (hX : 0 ≤ X) (hκ : 0 < κ) (hq_cont : Continuous q) (hq_int : IntegrableOn q (Ici 0))
    (hZ_cont : Continuous Z) (hZ_bd : ∀ t ≥ X, |Z t| ≤ B) (hB : 0 ≤ B) :
    Tendsto (fun x ↦ ∫ t in Ici x, ((1 - exp (-2 * κ * (t - x))) / (2 * κ)) * q t * Z t)
      atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by simpa using (tendsto_integral_Ici_zero
    (μ := volume) (f := fun t ↦ |q t| / (2 * κ)) tendsto_id).const_mul B)
  filter_upwards [eventually_ge_atTop X] with x hx
  rw [Real.norm_eq_abs]
  exact abs_setInt_Ici_mul_le hB (by fun_prop)
    ((hq_int.mono_set (Ici_subset_Ici.mpr (hX.trans hx))).abs.div_const (2 * κ))
    fun t ht ↦ by
      rw [abs_mul, mul_comm]
      exact mul_le_mul (hZ_bd t (hx.trans ht)) (jostKernel_abs_le hκ ht (q t)) (abs_nonneg _) hB

/-- Asymptotic normalization `exp (κ * x) * jostDecay κ q x → 1` as `x → +∞`. -/
theorem tendsto_exp_mul_jostDecay {κ : ℝ} {q : ℝ → ℝ} (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) :
    Tendsto (fun x ↦ exp (κ * x) * jostDecay κ q x) atTop (𝓝 1) := by
  let z := jFix hκ hq_cont hq_int
  have h1 : Tendsto (fun x ↦ 1 - ∫ t in Ici x,
      ((1 - exp (-2 * κ * (t - x))) / (2 * κ)) * q t * extZ z t) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_jVInt_zero
      (jCutD_spec κ q).1 hκ hq_cont hq_int (continuous_extZ z)
      (fun t _ ↦ abs_extZ_le z t) (norm_nonneg z))
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (jCutD κ q)] with x hx
  obtain ⟨hfp, hy, _⟩ := jDecay_tail hκ hq_cont hq_int hx
  rw [hy, ← mul_assoc, expMul_cancel, one_mul, hfp]

/-- Derivative asymptotic `exp (κ * x) * (jostDecay κ q)'(x) → -κ` as `x → +∞`. -/
theorem tendsto_exp_mul_deriv_jostDecay {κ : ℝ} {q : ℝ → ℝ} (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) :
    Tendsto (fun x ↦ exp (κ * x) * deriv (jostDecay κ q) x) atTop (𝓝 (-κ)) := by
  let X := jCutD κ q; let z := jFix hκ hq_cont hq_int
  have hz_lim : Tendsto (extZ z) atTop (𝓝 1) := by
    refine (tendsto_exp_mul_jostDecay hκ hq_cont hq_int).congr' ?_
    filter_upwards [eventually_ge_atTop X] with x hx
    rw [(jDecay_tail hκ hq_cont hq_int hx).2.1, ← mul_assoc, expMul_cancel, one_mul]
  have hI_lim : Tendsto (fun x ↦ ∫ t in Ici x, exp (-2 * κ * (t - x)) * q t * extZ z t)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using
      (tendsto_integral_Ici_zero (μ := volume) (f := fun t ↦ |q t|) tendsto_id).const_mul ‖z‖)
    filter_upwards [eventually_ge_atTop X] with x hx
    rw [Real.norm_eq_abs]
    exact abs_setInt_Ici_mul_le (norm_nonneg z) (by have := continuous_extZ z; fun_prop)
      (hq_int.mono_set (Ici_subset_Ici.mpr ((jCutD_spec κ q).1.trans hx))).abs fun t ht ↦ by
        have hexp_le : exp (-2 * κ * (t - x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul (mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)) (abs_extZ_le z t)
          (abs_nonneg _) (by positivity)).trans_eq (by ring)
  refine (by simpa using hI_lim.sub (hz_lim.const_mul κ) :
    Tendsto (fun x ↦ (∫ t in Ici x, exp (-2 * κ * (t - x)) * q t * extZ z t) - κ * extZ z x)
      atTop (𝓝 (-κ))).congr' ?_
  filter_upwards [eventually_ge_atTop X] with x hx
  rw [(jDecay_tail hκ hq_cont hq_int hx).2.2, ← mul_assoc, expMul_cancel, one_mul]

/-- Square-integrability `(jostDecay κ q)^2 ∈ L¹([0, ∞))` of the decaying Jost solution. -/
theorem integrableOn_sq_jostDecay {κ : ℝ} {q : ℝ → ℝ} (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) : IntegrableOn (fun x ↦ jostDecay κ q x ^ 2) (Ici 0) := by
  let z0 := bcfTendsto (X := 0) (f := fun x ↦ exp (κ * x) * jostDecay κ q x)
    (by have := (contDiff_jostDecay hκ hq_cont hq_int).continuous; fun_prop)
    (tendsto_exp_mul_jostDecay hκ hq_cont hq_int)
  have hexp_int : IntegrableOn (fun x ↦ ‖z0‖ ^ 2 * exp (-2 * κ * x)) (Ici 0) :=
    ((integrableOn_exp_mul_Ioi (by linarith : -2 * κ < 0) 0).congr_set_ae
      Ioi_ae_eq_Ici.symm).const_mul (‖z0‖ ^ 2)
  refine intOn_Ici ((contDiff_jostDecay hκ hq_cont hq_int).continuous.pow 2) hexp_int
    fun x hx ↦ ?_
  have hz : |exp (κ * x) * jostDecay κ q x| ≤ ‖z0‖ := z0.norm_coe_le_norm ⟨x, hx⟩
  rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hz
  have hy : |jostDecay κ q x| ≤ ‖z0‖ * exp (-κ * x) := by
    calc |jostDecay κ q x| = exp (-κ * x) * (exp (κ * x) * |jostDecay κ q x|) := by
          rw [← mul_assoc, expAddMul]; simp
      _ ≤ ‖z0‖ * exp (-κ * x) := by
          linarith [mul_le_mul_of_nonneg_left hz (Real.exp_pos (-κ * x)).le]
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  calc |jostDecay κ q x| ^ 2 ≤ (‖z0‖ * exp (-κ * x)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hy 2
    _ = ‖z0‖ ^ 2 * exp (-2 * κ * x) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

private lemma not_tendsto_of_deriv_ge {Z Z' : ℝ → ℝ} {δ L : ℝ} (hδ : 0 < δ)
    (hZ : ∀ t, HasDerivAt Z (Z' t) t) (hZ' : Continuous Z')
    (hev : ∀ᶠ t in atTop, δ ≤ Z' t) (hlim : Tendsto Z atTop (𝓝 L)) : False := by
  obtain ⟨S, hS⟩ := eventually_atTop.mp hev
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 (L + 1) (by linarith))
  let T := max (max T₀ S) (S + (|L - Z S| + 2) / δ)
  have hST : S ≤ T := (le_max_right T₀ S).trans (le_max_left _ _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := S) (b := T)
    (fun t _ ↦ hZ t) (hZ'.intervalIntegrable S T)
  have hmono : ∫ _ in S..T, δ ≤ ∫ t in S..T, Z' t :=
    intervalIntegral.integral_mono_on hST intervalIntegrable_const (hZ'.intervalIntegrable S T)
      fun t ht ↦ hS t ht.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hZT_lt : Z T < L + 1 := hT₀ T ((le_max_left T₀ S).trans (le_max_left _ _))
  have h2 : |L - Z S| + 2 ≤ (T - S) * δ :=
    (div_le_iff₀ hδ).mp (by linarith [le_max_right (max T₀ S) (S + (|L - Z S| + 2) / δ)])
  linarith [le_abs_self (L - Z S)]

private lemma volterra_deriv_of_lim {κ : ℝ} {q y : ℝ → ℝ} (hκ : 0 < κ)
    (hq_cont : Continuous q) (hq_int : IntegrableOn q (Ici 0)) (hy : ContDiff ℝ 2 y)
    (hode : ∀ x, deriv (deriv y) x = (κ ^ 2 - q x) * y x)
    (hlim : Tendsto (fun x ↦ exp (κ * x) * y x) atTop (𝓝 1)) :
    ∀ x ≥ 0,
      (exp (κ * x) * y x = 1 - ∫ t in Ici x,
        (1 - exp (-2 * κ * (t - x))) / (2 * κ) * q t * (exp (κ * t) * y t)) ∧
      deriv y x = exp (-κ * x) *
        ((∫ t in Ici x, exp (-2 * κ * (t - x)) * q t * (exp (κ * t) * y t)) -
          κ * (exp (κ * x) * y x)) := by
  obtain ⟨_, _, hy'_cont, hd⟩ := c2Props hy
  let Z := fun x ↦ exp (κ * x) * y x
  have hZ_cont : Continuous Z := by have := hy.continuous; fun_prop
  let z0 := bcfTendsto (X := 0) hZ_cont hlim
  have hZ_bd : ∀ t ≥ 0, |Z t| ≤ ‖z0‖ := fun t ht ↦ z0.norm_coe_le_norm ⟨t, ht⟩
  let W := fun x ↦ exp (-κ * x) * (deriv y x + κ * y x)
  have hW_cont : Continuous W := by have := hy.continuous; fun_prop
  have hZ_deriv : ∀ x : ℝ, HasDerivAt Z (exp (2 * κ * x) * W x) x := fun x ↦ by
    refine ((hd_expMul κ x).mul (hd x).1).congr_deriv ?_
    dsimp [W]; rw [← mul_assoc, expAddMul, show 2 * κ + -κ = κ by ring]; ring
  have hW_deriv : ∀ x : ℝ, HasDerivAt W (-(exp (-2 * κ * x) * q x * Z x)) x := fun x ↦ by
    refine ((hd_expMul (-κ) x).mul ((hd x).2.add ((hd x).1.const_mul κ))).congr_deriv ?_
    rw [hode x]; dsimp [Z]; rw [show exp (-2 * κ * x) * q x * (exp (κ * x) * y x) =
      (exp (-2 * κ * x) * exp (κ * x)) * q x * y x by ring, expNeg2_mul_exp]; ring
  let g := fun t ↦ exp (-2 * κ * t) * q t * Z t
  have hg_cont : Continuous g := by fun_prop
  have hg_int : IntegrableOn g (Ici 0) :=
    intOn_expNeg2 le_rfl hκ hq_cont hq_int hZ_cont hZ_bd
  have hW_eq : ∀ x : ℝ, W x = W 0 - ∫ t in (0 : ℝ)..x, g t := fun x ↦ by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hW_deriv t)
      (hg_cont.neg.intervalIntegrable 0 x)
    rw [intervalIntegral.integral_neg] at hint; linarith
  let c := W 0 - ∫ t in Ici 0, g t
  have hW_lim : Tendsto W atTop (𝓝 c) := by
    rw [show W = fun x ↦ W 0 - ∫ t in (0 : ℝ)..x, g t from funext hW_eq]
    exact (intInt_tendsto_Ici 0 hg_int).const_sub (W 0)
  have hc_zero : c = 0 := by
    rcases lt_trichotomy c 0 with hc_lt | hc_eq | hc_gt
    · refine False.elim (not_tendsto_of_deriv_ge (δ := -c / 2) (L := -1)
        (by linarith) (fun t ↦ (hZ_deriv t).neg) (by fun_prop) ?_ hlim.neg)
      filter_upwards [(tendsto_order.mp hW_lim).2 (c / 2) (by linarith),
        eventually_ge_atTop (0 : ℝ)] with t hWt ht
      have : 1 ≤ exp (2 * κ * t) := Real.one_le_exp (by nlinarith); nlinarith
    · exact hc_eq
    · refine False.elim (not_tendsto_of_deriv_ge (δ := c / 2) (L := 1)
        (by linarith) hZ_deriv (by fun_prop) ?_ hlim)
      filter_upwards [(tendsto_order.mp hW_lim).1 (c / 2) (by linarith),
        eventually_ge_atTop (0 : ℝ)] with t hWt ht
      have : 1 ≤ exp (2 * κ * t) := Real.one_le_exp (by nlinarith); nlinarith
  have hW_tail : ∀ x ≥ 0, W x = ∫ t in Ici x, g t := fun x hx ↦ by
    rw [hW_eq x, sub_eq_zero.mp hc_zero, ← setInt_Ici_eq_sub hg_int hx]
  let R := fun x ↦ 1 - ∫ t in Ici x, ((1 - exp (-2 * κ * (t - x))) / (2 * κ)) * q t * Z t
  let R' := fun x ↦ ∫ t in Ici x, exp (-2 * κ * (t - x)) * q t * Z t
  have hZR' : ∀ x ≥ 0, exp (2 * κ * x) * W x = R' x := fun x hx ↦ by
    rw [hW_tail x hx, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by
      dsimp [g]; rw [show -2 * κ * (t - x) = 2 * κ * x + (-2 * κ * t) by ring, Real.exp_add]
      ring)
  obtain ⟨hRd, _⟩ := hdw_volterraRhs le_rfl hκ hq_cont hq_int hZ_cont hZ_bd
  have hdiff_zero : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ Z r - R r) 0 (Ici 0) s :=
    fun s hs ↦ by
      have hZd : HasDerivWithinAt Z (R' s) (Ici 0) s := by
        rw [← hZR' s hs]; exact (hZ_deriv s).hasDerivWithinAt
      exact (hZd.sub (hRd s hs)).congr_deriv (sub_self _)
  have hconst : ∀ x ≥ 0, ∀ s ≥ 0, Z x - R x = Z s - R s := fun x hx s hs ↦ by
    have hmvt := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      hdiff_zero (fun _ _ ↦ by simp) hs hx
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt; exact hmvt
  have hR_lim : Tendsto R atTop (𝓝 1) := by
    simpa [R] using tendsto_const_nhds.sub
      (tendsto_jVInt_zero le_rfl hκ hq_cont hq_int hZ_cont hZ_bd (norm_nonneg z0))
  intro x hx
  have hZR_eq : Z x = R x := by
    have hlim_diff : Tendsto (fun s ↦ Z s - R s) atTop (𝓝 0) := by simpa using hlim.sub hR_lim
    have hev : (fun s ↦ Z s - R s) =ᶠ[atTop] fun _ ↦ Z x - R x := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs; exact (hconst x hx s hs).symm
    exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds (hlim_diff.congr' hev))
  refine ⟨by simpa only [Z, R, mul_assoc] using hZR_eq, ?_⟩
  have h1 : exp (2 * κ * x) * W x = exp (κ * x) * (deriv y x + κ * y x) := by
    dsimp [W]; rw [← mul_assoc, expAddMul]; ring_nf
  have hcan : exp (-κ * x) * exp (κ * x) = 1 := by rw [expAddMul]; simp
  dsimp only [R', Z] at hZR' ⊢; rw [← hZR' x hx, h1]
  linear_combination -deriv y x * hcan

/-- Global Volterra integral representation of `exp (κ * x) * jostDecay κ q x` on `[0, ∞)`. -/
theorem volterra_jostDecay {κ : ℝ} {q : ℝ → ℝ} (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) {x : ℝ} (hx : 0 ≤ x) :
    exp (κ * x) * jostDecay κ q x =
      1 - ∫ t in Ici x,
        (1 - exp (-2 * κ * (t - x))) / (2 * κ) * q t *
          (exp (κ * t) * jostDecay κ q t) :=
  (volterra_deriv_of_lim hκ hq_cont hq_int
    (contDiff_jostDecay hκ hq_cont hq_int) (deriv_deriv_jostDecay hκ hq_cont hq_int)
    (tendsto_exp_mul_jostDecay hκ hq_cont hq_int) x hx).1

/-- Uniqueness of the decaying Jost solution: any `C^2` solution of `y'' = (κ^2 - q) y` satisfying
`exp (κ * x) * y x → 1` as `x → +∞` coincides globally with `ODE.jostDecay κ q`. -/
theorem eq_jostDecay_of_tendsto_exp_mul {κ : ℝ} {q y : ℝ → ℝ} (hκ : 0 < κ)
    (hq_cont : Continuous q) (hq_int : IntegrableOn q (Ici 0)) (hy : ContDiff ℝ 2 y)
    (hode : ∀ x, deriv (deriv y) x = (κ ^ 2 - q x) * y x)
    (hlim : Tendsto (fun x ↦ exp (κ * x) * y x) atTop (𝓝 1)) : y = jostDecay κ q := by
  let X := jCutD κ q; have hX : 0 ≤ X := (jCutD_spec κ q).1
  let zy := bcfTendsto (X := X) (by have := hy.continuous; fun_prop) hlim
  have hfp_y : Function.IsFixedPt (jVOp hX hκ hq_cont hq_int) zy := by
    ext x
    rw [jVOp_apply, bcfTendsto_apply, (volterra_deriv_of_lim hκ
      hq_cont hq_int hy hode hlim x.1 (hX.trans x.2)).1]
    congr 1; exact setIntegral_congr_fun measurableSet_Ici fun t ht ↦ by
      rw [extZ_of_ge zy (x.2.trans ht), bcfTendsto_apply]
  have hzy_eq : zy = jFix hκ hq_cont hq_int :=
    (cw_jVOp hX hκ hq_cont hq_int
      (jCutD_spec κ q).2).fixedPoint_unique' hfp_y
      (jFix_isFP hκ hq_cont hq_int)
  have hev : y =ᶠ[𝓝 (X + 1)] jostDecay κ q := by
    filter_upwards [Ioo_mem_nhds (by linarith : X < X + 1) (by linarith : X + 1 < X + 2)]
      with t ht
    have hz_eq := congrArg (fun f : BCF X ↦ f ⟨t, ht.1.le⟩) hzy_eq
    have hf_eq := (jDecay_tail hκ hq_cont hq_int ht.1.le).2.1
    rw [extZ_of_ge _ ht.1.le, ← hz_eq, bcfTendsto_apply] at hf_eq
    rw [hf_eq, ← mul_assoc, ← Real.exp_add]; simp
  exact funext (eq_evEq2 (continuous_const.sub hq_cont) hy hode
    (contDiff_jostDecay hκ hq_cont hq_int) (deriv_deriv_jostDecay hκ hq_cont hq_int) hev)

private lemma abs_jKern_sub_le {c κ κ₀ u : ℝ} (hc : 0 < c) (hκ : c ≤ κ) (hκ₀ : c ≤ κ₀)
    (hu : 0 ≤ u) :
    |(1 - exp (-2 * κ * u)) / (2 * κ) - (1 - exp (-2 * κ₀ * u)) / (2 * κ₀)| ≤
      (2 * c ^ 2)⁻¹ * |κ - κ₀| := by
  let g := fun s : ℝ ↦ (1 - exp (-2 * s * u)) / (2 * s)
  let g' := fun s : ℝ ↦ ((2 * s * u + 1) * exp (-2 * s * u) - 1) / (2 * s ^ 2)
  have hgd : ∀ s ∈ Ici c, HasDerivWithinAt g (g' s) (Ici c) s := fun s hs ↦ by
    have hs_pos : 0 < s := hc.trans_le hs
    have hexp : HasDerivWithinAt (fun r ↦ exp (-2 * r * u))
        ((-2 * u) * exp (-2 * s * u)) (Ici c) s :=
      ((((hasDerivAt_id' s).const_mul (-2)).mul_const u).exp.congr_deriv
        (by ring)).hasDerivWithinAt
    have hnum : HasDerivWithinAt (fun r ↦ 1 - exp (-2 * r * u))
        (2 * u * exp (-2 * s * u)) (Ici c) s :=
      ((hasDerivWithinAt_const s (Ici c) (1 : ℝ)).sub hexp).congr_deriv (by ring)
    have hden : HasDerivWithinAt (fun r ↦ 2 * r) 2 (Ici c) s :=
      (((hasDerivAt_id' s).const_mul 2).congr_deriv (by ring)).hasDerivWithinAt
    exact (hnum.div hden (by positivity)).congr_deriv (by dsimp [g']; field_simp; ring)
  have hg_bd : ∀ s ∈ Ici c, ‖g' s‖ ≤ (2 * c ^ 2)⁻¹ := fun s hs ↦ by
    have hs_pos : 0 < s := hc.trans_le hs
    have hw_le : (2 * s * u + 1) * exp (-2 * s * u) ≤ 1 := calc
      (2 * s * u + 1) * exp (-2 * s * u) ≤ exp (2 * s * u) * exp (-2 * s * u) :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * s * u)) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
    have hw_pos : 0 ≤ (2 * s * u + 1) * exp (-2 * s * u) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * s ^ 2)]
    calc |(2 * s * u + 1) * exp (-2 * s * u) - 1| / (2 * s ^ 2)
        ≤ 1 / (2 * s ^ 2) := div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩)
          (by positivity)
      _ ≤ 1 / (2 * c ^ 2) := one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hs 2) (by norm_num))
      _ = (2 * c ^ 2)⁻¹ := one_div _
  simpa only [Real.norm_eq_abs, g] using
    (convex_Ici c).norm_image_sub_le_of_norm_hasDerivWithin_le hgd hg_bd hκ₀ hκ

private lemma abs_expNeg2_sub_le {c κ κ₀ u : ℝ} (hc : 0 < c) (hκ : c ≤ κ) (hκ₀ : c ≤ κ₀)
    (hu : 0 ≤ u) : |exp (-2 * κ * u) - exp (-2 * κ₀ * u)| ≤ c⁻¹ * |κ - κ₀| := by
  let h := fun s : ℝ ↦ exp (-2 * s * u); let h' := fun s : ℝ ↦ -2 * u * exp (-2 * s * u)
  have hhd : ∀ s ∈ Ici c, HasDerivWithinAt h (h' s) (Ici c) s := fun s _ ↦
    ((((hasDerivAt_id' s).const_mul (-2)).mul_const u).exp.congr_deriv
      (by dsimp [h']; ring)).hasDerivWithinAt
  have hh_bd : ∀ s ∈ Ici c, ‖h' s‖ ≤ c⁻¹ := fun s hs ↦ by
    have hs_pos : 0 < s := hc.trans_le hs
    have hw_le : 2 * s * u * exp (-2 * s * u) ≤ 1 := calc
      2 * s * u * exp (-2 * s * u) ≤ (2 * s * u + 1) * exp (-2 * s * u) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ ≤ exp (2 * s * u) * exp (-2 * s * u) :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * s * u)) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
    rw [Real.norm_eq_abs, show h' s = -(2 * u * exp (-2 * s * u)) by dsimp [h']; ring,
      abs_neg, abs_of_nonneg (by positivity)]
    exact ((le_div_iff₀ hs_pos).mpr (by linarith)).trans_eq (inv_eq_one_div s).symm |>.trans
      (inv_anti₀ hc hs)
  simpa only [Real.norm_eq_abs, h] using
    (convex_Ici c).norm_image_sub_le_of_norm_hasDerivWithin_le hhd hh_bd hκ₀ hκ

private lemma contAt_jDecay_pair {κ₀ : ℝ} {q : ℝ → ℝ} (hκ₀ : 0 < κ₀)
    (hq_cont : Continuous q) (hq_int : IntegrableOn q (Ici 0)) (x : ℝ) :
    ContinuousAt (fun κ ↦ (jostDecay κ q x, deriv (jostDecay κ q) x)) κ₀ := by
  let c := κ₀ / 2; have hc : 0 < c := by dsimp [c]; linarith
  have hc_le₀ : c ≤ κ₀ := by dsimp [c]; linarith
  let X := jCutD c q; have hX : 0 ≤ X := (jCutD_spec c q).1
  have htail_c : ∫ t in Ici X, |q t| / (2 * c) ≤ 1 / 2 := (jCutD_spec c q).2
  have hqX : IntegrableOn q (Ici X) := hq_int.mono_set (Ici_subset_Ici.mpr hX)
  let Zbcf : ∀ {κ : ℝ}, 0 < κ → BCF X := fun {κ} hκ ↦ bcfTendsto
    (by have := (contDiff_jostDecay hκ hq_cont hq_int).continuous; fun_prop)
    (tendsto_exp_mul_jostDecay hκ hq_cont hq_int)
  have hZ_fp : ∀ {κ : ℝ} (hκ : 0 < κ),
      Function.IsFixedPt (jVOp hX hκ hq_cont hq_int) (Zbcf hκ) := fun {κ} hκ ↦ by
    ext s; rw [jVOp_apply, bcfTendsto_apply, volterra_jostDecay hκ hq_cont hq_int (hX.trans s.2)]
    congr 1; exact setIntegral_congr_fun measurableSet_Ici fun t ht ↦ by
      rw [extZ_of_ge _ (s.2.trans ht), bcfTendsto_apply]
  let Z₀ := Zbcf hκ₀
  have hZ_dist : ∀ {κ : ℝ} (hκ : c ≤ κ), dist Z₀ (Zbcf (hc.trans_le hκ)) ≤
      2 * ((2 * c ^ 2)⁻¹ * |κ - κ₀| * ‖Z₀‖ * ∫ t in Ici X, |q t|) := fun {κ} hκ ↦ by
    have hκ_pos : 0 < κ := hc.trans_le hκ
    have htail_κ : ∫ t in Ici X, |q t| / (2 * κ) ≤ 1 / 2 := (integral_mono_ae
      (hqX.abs.div_const _) (hqX.abs.div_const _) (Eventually.of_forall fun t ↦
        div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith))).trans htail_c
    have hfp_le := (cw_jVOp hX hκ_pos hq_cont hq_int
      htail_κ).dist_le_of_fixedPoint Z₀ (hZ_fp hκ_pos)
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_div_eq_mul_div, div_one] at hfp_le
    have hZ0_eq : jVOp hX hκ₀ hq_cont hq_int Z₀ = Z₀ := hZ_fp hκ₀
    have hstep : dist Z₀ (jVOp hX hκ_pos hq_cont hq_int Z₀) ≤
        (2 * c ^ 2)⁻¹ * |κ - κ₀| * ‖Z₀‖ * ∫ t in Ici X, |q t| := by
      nth_rw 1 [← hZ0_eq]
      refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun s ↦ ?_
      have hsub : Ici s.1 ⊆ Ici X := Ici_subset_Ici.mpr s.2
      rw [jVOp_apply, jVOp_apply, Real.dist_eq]
      have hi : ∀ {r : ℝ}, 0 < r → IntegrableOn
          (fun t ↦ ((1 - exp (-2 * r * (t - s.1))) / (2 * r)) * q t * extZ Z₀ t)
          (Ici s.1) := fun {r} hr ↦ intOn_Ici (by have := continuous_extZ Z₀; fun_prop)
        (((hqX.mono_set hsub).abs.div_const (2 * r)).const_mul ‖Z₀‖) fun t ht ↦ by
          rw [abs_mul, mul_comm]; exact mul_le_mul (abs_extZ_le Z₀ t)
            (jostKernel_abs_le hr ht (q t)) (abs_nonneg _) (norm_nonneg Z₀)
      rw [sub_sub_sub_cancel_left, ← integral_sub (hi hκ_pos) (hi hκ₀),
        integral_congr_ae (Eventually.of_forall fun _ ↦ show
          ((1 - exp (-2 * κ * (_ - s.1))) / (2 * κ)) * q _ * extZ Z₀ _ -
            ((1 - exp (-2 * κ₀ * (_ - s.1))) / (2 * κ₀)) * q _ * extZ Z₀ _ =
            (((1 - exp (-2 * κ * (_ - s.1))) / (2 * κ)) -
              ((1 - exp (-2 * κ₀ * (_ - s.1))) / (2 * κ₀))) * q _ * extZ Z₀ _ by ring)]
      have hbd := abs_setInt_Ici_mul_le (by positivity : 0 ≤ (2 * c ^ 2)⁻¹ * |κ - κ₀| * ‖Z₀‖)
        (f := fun t ↦ (((1 - exp (-2 * κ * (t - s.1))) / (2 * κ)) -
          ((1 - exp (-2 * κ₀ * (t - s.1))) / (2 * κ₀))) * q t * extZ Z₀ t)
        (by have := continuous_extZ Z₀; fun_prop) (hqX.mono_set hsub).abs fun t ht ↦ by
          rw [abs_mul, abs_mul]
          exact (mul_le_mul (mul_le_mul_of_nonneg_right
            (abs_jKern_sub_le hc hκ hc_le₀ (sub_nonneg.mpr ht)) (abs_nonneg _))
            (abs_extZ_le Z₀ t) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      exact hbd.trans (mul_le_mul_of_nonneg_left
        (setInt_mono measurableSet_Ici hsub hqX.abs fun _ _ ↦ abs_nonneg _) (by positivity))
    linarith
  have hZX : ContinuousAt (fun κ ↦ exp (κ * X) * jostDecay κ q X) κ₀ := by
    rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
    have h0 := (by fun_prop : Continuous
      fun κ : ℝ ↦ 2 * ((2 * c ^ 2)⁻¹ * |κ - κ₀| * ‖Z₀‖ * ∫ t in Ici X, |q t|)).tendsto κ₀
    rw [sub_self, abs_zero, mul_zero, zero_mul, zero_mul, mul_zero] at h0
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [Ici_mem_nhds (by dsimp [c]; linarith : c < κ₀)] with κ hκ
    rw [Real.norm_eq_abs]
    have hd := BoundedContinuousFunction.dist_coe_le_dist (f := Z₀)
      (g := Zbcf (hc.trans_le hκ)) ⟨X, le_rfl⟩
    rw [Real.dist_eq, abs_sub_comm] at hd; exact hd.trans (hZ_dist hκ)
  have hanchor_u : ContinuousAt (fun κ ↦ jostDecay κ q X) κ₀ :=
    ((by fun_prop : Continuous fun κ : ℝ ↦ exp (-κ * X)).continuousAt.mul hZX).congr
      (Eventually.of_forall fun κ ↦ by
        dsimp only [Pi.mul_apply]; rw [← mul_assoc, ← Real.exp_add]; simp)
  have hanchor_v : ContinuousAt (fun κ ↦ deriv (jostDecay κ q) X) κ₀ := by
    let I := fun κ : ℝ ↦
      ∫ t in Ici X, exp (-2 * κ * (t - X)) * q t * (exp (κ * t) * jostDecay κ q t)
    have hI_cont : ContinuousAt I κ₀ := by
      rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
      have h0 := (by fun_prop : Continuous fun κ : ℝ ↦ (c⁻¹ * |κ - κ₀| * ‖Z₀‖ +
        2 * ((2 * c ^ 2)⁻¹ * |κ - κ₀| * ‖Z₀‖ * ∫ t in Ici X, |q t|)) *
          ∫ t in Ici X, |q t|).tendsto κ₀
      simp only [sub_self, abs_zero, mul_zero, zero_mul, add_zero] at h0
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [Ici_mem_nhds (by dsimp [c]; linarith : c < κ₀)] with κ hκ
      have hκ_pos : 0 < κ := hc.trans_le hκ; let Zκ := Zbcf hκ_pos
      have hi : ∀ {r : ℝ} (hr : 0 < r), IntegrableOn (fun t ↦
          exp (-2 * r * (t - X)) * q t * (exp (r * t) * jostDecay r q t)) (Ici X) := fun {r} hr ↦
        intOn_Ici (by have := (contDiff_jostDecay hr hq_cont hq_int).continuous; fun_prop)
          (hqX.abs.const_mul ‖Zbcf hr‖) fun t ht ↦ by
            have hexp_le : exp (-2 * r * (t - X)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [show X ≤ t from ht])
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact (mul_le_mul (mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _))
              ((Zbcf hr).norm_coe_le_norm ⟨t, ht⟩) (abs_nonneg _) (by positivity)).trans_eq
              (by ring)
      rw [Real.norm_eq_abs]; dsimp [I]; rw [← integral_sub (hi hκ_pos) (hi hκ₀)]
      have hbd := abs_setInt_Ici_mul_le (by positivity : 0 ≤ c⁻¹ * |κ - κ₀| * ‖Z₀‖ + dist Z₀ Zκ)
        (f := fun t ↦ exp (-2 * κ * (t - X)) * q t * (exp (κ * t) * jostDecay κ q t) -
          exp (-2 * κ₀ * (t - X)) * q t * (exp (κ₀ * t) * jostDecay κ₀ q t))
        (by have := (contDiff_jostDecay hκ_pos hq_cont hq_int).continuous
            have := (contDiff_jostDecay hκ₀ hq_cont hq_int).continuous; fun_prop)
        hqX.abs fun t ht ↦ by
          have hexp_sub := abs_expNeg2_sub_le hc hκ hc_le₀ (sub_nonneg.mpr ht)
          have hexp_le : exp (-2 * κ * (t - X)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [show X ≤ t from ht])
          have hZ_diff : |exp (κ * t) * jostDecay κ q t -
              exp (κ₀ * t) * jostDecay κ₀ q t| ≤ dist Z₀ Zκ := by
            have hd := BoundedContinuousFunction.dist_coe_le_dist (f := Z₀) (g := Zκ) ⟨t, ht⟩
            rwa [Real.dist_eq, abs_sub_comm] at hd
          have h1 : |(exp (-2 * κ * (t - X)) - exp (-2 * κ₀ * (t - X))) *
              (exp (κ₀ * t) * jostDecay κ₀ q t)| ≤ c⁻¹ * |κ - κ₀| * ‖Z₀‖ := by
            rw [abs_mul]
            exact mul_le_mul hexp_sub (Z₀.norm_coe_le_norm ⟨t, ht⟩) (abs_nonneg _) (by positivity)
          have h2 : |exp (-2 * κ * (t - X)) * (exp (κ * t) * jostDecay κ q t -
              exp (κ₀ * t) * jostDecay κ₀ q t)| ≤ 1 * dist Z₀ Zκ := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul hexp_le hZ_diff (abs_nonneg _) zero_le_one
          rw [show exp (-2 * κ * (t - X)) * q t * (exp (κ * t) * jostDecay κ q t) -
              exp (-2 * κ₀ * (t - X)) * q t * (exp (κ₀ * t) * jostDecay κ₀ q t) =
              ((exp (-2 * κ * (t - X)) - exp (-2 * κ₀ * (t - X))) *
                (exp (κ₀ * t) * jostDecay κ₀ q t) + exp (-2 * κ * (t - X)) *
                (exp (κ * t) * jostDecay κ q t - exp (κ₀ * t) * jostDecay κ₀ q t)) *
              q t by ring, abs_mul]
          exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
      exact hbd.trans (mul_le_mul_of_nonneg_right (add_le_add_right (hZ_dist hκ) _)
        (integral_nonneg fun _ ↦ abs_nonneg _))
    refine (((by fun_prop : Continuous fun κ : ℝ ↦ exp (-κ * X)).continuousAt).mul
      (hI_cont.sub (continuousAt_id.mul hZX))).congr ?_
    filter_upwards [Ioi_mem_nhds hκ₀] with r hr
    exact ((volterra_deriv_of_lim hr hq_cont hq_int
      (contDiff_jostDecay hr hq_cont hq_int) (deriv_deriv_jostDecay hr hq_cont hq_int)
      (tendsto_exp_mul_jostDecay hr hq_cont hq_int) X hX).2).symm
  have hQjoint : Continuous (Function.uncurry fun (κ s : ℝ) ↦ κ ^ 2 - q s) := by
    change Continuous fun p : ℝ × ℝ ↦ p.1 ^ 2 - q p.2; fun_prop
  refine (contAt_param2 hQjoint (hanchor_u.prodMk hanchor_v) X x).congr ?_
  filter_upwards [Ioi_mem_nhds hκ₀] with r hr
  obtain ⟨h1, h2⟩ := eq_ext2_of_global (continuous_const.sub hq_cont)
    (contDiff_jostDecay hr hq_cont hq_int) (deriv_deriv_jostDecay hr hq_cont hq_int) X x
  exact (Prod.ext h1 h2).symm

/-- Pointwise continuity of `κ ↦ ODE.jostDecay κ q x` on `(0, ∞)`. -/
theorem continuousAt_jostDecay_left {κ₀ : ℝ} {q : ℝ → ℝ} (hκ₀ : 0 < κ₀) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) (x : ℝ) : ContinuousAt (fun κ ↦ jostDecay κ q x) κ₀ :=
  continuous_fst.continuousAt.comp (contAt_jDecay_pair hκ₀ hq_cont hq_int x)

/-- Pointwise continuity of `κ ↦ deriv (ODE.jostDecay κ q) x` on `(0, ∞)`. -/
theorem continuousAt_deriv_jostDecay_left {κ₀ : ℝ} {q : ℝ → ℝ} (hκ₀ : 0 < κ₀)
    (hq_cont : Continuous q) (hq_int : IntegrableOn q (Ici 0)) (x : ℝ) :
    ContinuousAt (fun κ ↦ deriv (jostDecay κ q) x) κ₀ :=
  continuous_snd.continuousAt.comp (contAt_jDecay_pair hκ₀ hq_cont hq_int x)

/-! ### 2. Free-Particle Base Case and Non-Integrable Potential Counterexample -/

/-- Free-particle decaying Jost solution: `jostDecay κ 0 x = exp (-κ * x)` for `κ > 0`. -/
theorem jostDecay_zero_pot {κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    jostDecay κ 0 x = exp (-κ * x) := by
  let y := fun t : ℝ ↦ exp (-κ * t)
  have hd1 : ∀ t, HasDerivAt y (-κ * y t) t := fun t ↦ hd_expMul (-κ) t
  have hd2 : ∀ t, HasDerivAt (fun s ↦ -κ * y s) ((κ ^ 2 - (0 : ℝ → ℝ) t) * y t) t := fun t ↦
    ((hd1 t).const_mul (-κ)).congr_deriv (by simp; ring)
  have hode : ∀ t, deriv (deriv y) t = (κ ^ 2 - (0 : ℝ → ℝ) t) * y t := fun t ↦ by
    rw [show deriv y = fun s ↦ -κ * y s from funext fun s ↦ (hd1 s).deriv]; exact (hd2 t).deriv
  have hlim : Tendsto (fun t ↦ exp (κ * t) * y t) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun t ↦ by dsimp [y]; rw [← Real.exp_add]; simp
  exact (congrFun (eq_jostDecay_of_tendsto_exp_mul hκ continuous_zero integrableOn_zero
    (by dsimp [y]; fun_prop) hode hlim) x).symm

/-- Non-integrable potential counterexample (`q ≡ -3`, `κ = 1`): `q` is continuous on `ℝ` and
not integrable on `[0, ∞)`, admits a strictly positive `C^2` solution `y(x) = exp (-2 * x)` of
`y'' = (1^2 - q) y` in `L²([0, ∞))`, and yet no `C^2` solution `y` of `y'' = (1^2 - q) y`
satisfies `exp (1 * x) * y x → c` for any `c ≠ 0` (in particular, none satisfies
`exp (1 * x) * y x → 1`), demonstrating that `IntegrableOn q (Ici 0)` cannot be omitted. -/
theorem jostDecay_nonintegrable_pot_counterexample :
    ∃ q : ℝ → ℝ, Continuous q ∧ ¬IntegrableOn q (Ici 0) ∧
      (∀ y : ℝ → ℝ, ContDiff ℝ 2 y →
        (∀ x, deriv (deriv y) x = (1 ^ 2 - q x) * y x) →
        ∀ c ≠ 0, ¬Tendsto (fun x ↦ exp (1 * x) * y x) atTop (𝓝 c)) ∧
      (∃ y : ℝ → ℝ, ContDiff ℝ 2 y ∧
        (∀ x, deriv (deriv y) x = (1 ^ 2 - q x) * y x) ∧
        (∀ x, 0 < y x) ∧ MemLp y 2 (volume.restrict (Ici 0))) := by
  let q : ℝ → ℝ := fun _ ↦ -3
  have hnot_int : ¬IntegrableOn q (Ici 0) := fun hi ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (∫ t in Ici (0 : ℝ), |q t|)
    have hmono := setInt_mono measurableSet_Ici (Icc_subset_Ici_self : Icc (0 : ℝ) N ⊆ Ici 0)
      hi.abs fun _ _ ↦ abs_nonneg _
    have heval : ∫ t in Icc (0 : ℝ) (N : ℝ), |q t| = 3 * (N : ℝ) := by
      dsimp [q]; simp only [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3), setIntegral_const,
        Real.volume_real_Icc_of_le (Nat.cast_nonneg N), sub_zero, smul_eq_mul, mul_comm]
    have hN_pos : (1 : ℝ) ≤ (N : ℝ) := by
      have hint_nn : 0 ≤ ∫ t in Ici (0 : ℝ), |q t| := integral_nonneg fun _ ↦ abs_nonneg _
      have hN1 : 0 < N := by exact_mod_cast lt_of_le_of_lt hint_nn hN
      exact_mod_cast hN1
    linarith
  have hno_jost : ∀ y : ℝ → ℝ, ContDiff ℝ 2 y →
      (∀ x, deriv (deriv y) x = (1 ^ 2 - q x) * y x) →
      ∀ c ≠ 0, ¬Tendsto (fun x ↦ exp (1 * x) * y x) atTop (𝓝 c) := by
    intro y hy hode c hc hlim
    let A : ℝ := (2 * y 0 + deriv y 0) / 4
    let B : ℝ := (2 * y 0 - deriv y 0) / 4
    let w : ℝ → ℝ := fun x ↦ A * exp (2 * x) + B * exp (-2 * x)
    have hwd1 : ∀ x, HasDerivAt w (2 * A * exp (2 * x) - 2 * B * exp (-2 * x)) x := fun x ↦
      (((hd_expMul 2 x).const_mul A).add ((hd_expMul (-2) x).const_mul B)).congr_deriv (by ring)
    have hwd2 : ∀ x, HasDerivAt (fun s ↦ 2 * A * exp (2 * s) - 2 * B * exp (-2 * s))
        ((1 ^ 2 - q x) * w x) x := fun x ↦
      (((hd_expMul 2 x).const_mul (2 * A)).sub
        ((hd_expMul (-2) x).const_mul (2 * B))).congr_deriv (by dsimp [q, w]; ring)
    have hw_ode : ∀ x, deriv (deriv w) x = (1 ^ 2 - q x) * w x := fun x ↦ by
      rw [show deriv w = fun s ↦ 2 * A * exp (2 * s) - 2 * B * exp (-2 * s) from
        funext fun s ↦ (hwd1 s).deriv]
      exact (hwd2 x).deriv
    have hw0 : w 0 = y 0 := by dsimp [w, A, B]; simp; ring
    have hwd0 : deriv w 0 = deriv y 0 := by
      rw [(hwd1 0).deriv]; dsimp [A, B]; simp; ring
    have hy_eq : ∀ x, y x = w x := fun x ↦ by
      have hQ : Continuous fun s ↦ 1 ^ 2 - q s := continuous_const.sub continuous_const
      rw [(eq_ext2_of_global hQ hy hode 0 x).1, ← hw0, ← hwd0,
        ← (eq_ext2_of_global hQ (by dsimp [w]; fun_prop) hw_ode 0 x).1]
    have hB_lim : Tendsto (fun x ↦ B * exp (-1 * x)) atTop (𝓝 0) := by
      simpa using (tendsto_expNeg_atTop (by norm_num : (0 : ℝ) < 1)).const_mul B
    have hA_lim : Tendsto (fun x ↦ A * exp (3 * x)) atTop (𝓝 c) := by
      refine (by simpa using hlim.sub hB_lim :
        Tendsto (fun x ↦ exp (1 * x) * y x - B * exp (-1 * x)) atTop (𝓝 c)).congr fun x ↦ ?_
      rw [hy_eq x]; dsimp [w]
      have h1 : exp (1 * x) * exp (2 * x) = exp (3 * x) := by rw [expAddMul]; norm_num
      have h2 : exp (1 * x) * exp (-2 * x) = exp (-1 * x) := by rw [expAddMul]; norm_num
      linear_combination A * h1 + B * h2
    have hA_zero : A = 0 := by
      have hprod : Tendsto (fun x ↦ (A * exp (3 * x)) * exp (-3 * x)) atTop (𝓝 0) := by
        simpa using hA_lim.mul (tendsto_expNeg_atTop (by norm_num : (0 : ℝ) < 3))
      have hconst : (fun x ↦ (A * exp (3 * x)) * exp (-3 * x)) = fun _ ↦ A :=
        funext fun x ↦ by rw [mul_assoc, expMul_cancel, mul_one]
      rw [hconst] at hprod
      exact tendsto_nhds_unique tendsto_const_nhds hprod
    rw [hA_zero] at hA_lim
    exact hc (tendsto_nhds_unique hA_lim (by simp))
  let y₀ : ℝ → ℝ := fun x ↦ exp (-2 * x)
  have hd1 : ∀ x, HasDerivAt y₀ (-2 * y₀ x) x := fun x ↦ hd_expMul (-2) x
  have hd2 : ∀ x, HasDerivAt (fun s ↦ -2 * y₀ s) ((1 ^ 2 - q x) * y₀ x) x := fun x ↦
    ((hd1 x).const_mul (-2)).congr_deriv (by dsimp [q]; ring)
  have hode₀ : ∀ x, deriv (deriv y₀) x = (1 ^ 2 - q x) * y₀ x := fun x ↦ by
    rw [show deriv y₀ = fun s ↦ -2 * y₀ s from funext fun s ↦ (hd1 s).deriv]
    exact (hd2 x).deriv
  have hl2 : MemLp y₀ 2 (volume.restrict (Ici 0)) := by
    rw [memLp_two_iff_integrable_sq ((by dsimp [y₀]; fun_prop : Continuous y₀
      ).aestronglyMeasurable.mono_measure Measure.restrict_le_self)]
    rw [show (fun x ↦ y₀ x ^ 2) = fun x ↦ exp (-4 * x) from funext fun x ↦ by
      dsimp [y₀]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
    exact (integrableOn_exp_mul_Ioi (by norm_num : (-4 : ℝ) < 0) 0).congr_set_ae
      Ioi_ae_eq_Ici.symm
  exact ⟨q, continuous_const, hnot_int, hno_jost,
    ⟨y₀, by dsimp [y₀]; fun_prop, hode₀, fun x ↦ Real.exp_pos _, hl2⟩⟩

end ODE
