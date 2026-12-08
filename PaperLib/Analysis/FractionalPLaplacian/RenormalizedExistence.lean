module

public import PaperLib.Analysis.FractionalPLaplacian.RenormalizedDirichlet

import PaperLib.Analysis.Sobolev.FractionalEmbedding
import PaperLib.MeasureTheory.Function.BrezisLieb
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Real.Cardinality
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Existence of Nonnegative Renormalized Dirichlet Solutions for the Fractional `p`-Laplacian

Existence of nonnegative renormalized Dirichlet solutions for `(-Δ)_p^s u = f` in bounded smooth
domains `Ω ⊆ E` with `0 ≤ f ∈ L¹(Ω)` (`1 < p < ∞`, `0 < s < 1`), strong `W_0^{s,p}(Ω)`
convergence of fixed-height truncations along monotone weak approximations, and non-vanishing
renormalized unit-ball witnesses for `f = 1`, proved under standard Lean axioms.

## Main declarations

* `MeasureTheory.tendsto_gagliardoSeminorm_symmTrunc_sub_zero`: strong `W_0^{s,p}` convergence of
  `T_k(vₙ) → T_k(u)` along monotone nonnegative weak approximations.
* `MeasureTheory.exists_isRenormalizedFracPLaplaceSol_nonneg`: existence of a measurable
  nonnegative renormalized solution vanishing on `Ωᶜ` for `0 ≤ f ∈ L¹(Ω)`.
* `MeasureTheory.exists_not_ae_eq_zero_isRenormalizedFracPLaplaceSol_ball`: concrete non-vanishing
  nonnegative renormalized solution on `Metric.ball (0 : E) 1` for `f = 1`.
-/

public section
noncomputable section
namespace MeasureTheory

open Bornology Filter Function Metric Module PaperLib Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Strong Truncation Convergence Along Monotone Approximations -/

section TruncationStrongConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma abs_symmTrunc_sub_le' (k a b : ℝ) :
    |PDE.symmTrunc k a - PDE.symmTrunc k b| ≤ |a - b| := by
  have hmin (x : ℝ) : min k x = -max (-x) (-k) := by
    rcases le_total k x with h | h <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, neg_le_neg, h, neg_neg]
  rw [PDE.symmTrunc_def, PDE.symmTrunc_def, max_comm (-k), max_comm (-k)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_; rw [hmin, hmin, neg_sub_neg, abs_sub_comm]
  exact (abs_max_sub_max_le_abs _ _ _).trans (by rw [neg_sub_neg, abs_sub_comm])

private lemma symmTrunc_sub_le_sub' (k : ℝ) {a b : ℝ} (hba : b ≤ a) :
    PDE.symmTrunc k a - PDE.symmTrunc k b ≤ a - b := by
  simpa [abs_of_nonneg (sub_nonneg.mpr (PDE.symmTrunc_mono k hba)),
    abs_of_nonneg (sub_nonneg.mpr hba)] using abs_symmTrunc_sub_le' k a b

private lemma setIntegral_abs_le_of_nonneg_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {f g : α → ℝ} (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ)
    (hnn : 0 ≤ᵐ[μ.restrict s] f) (hle : f ≤ᵐ[μ.restrict s] g) :
    ∫ x in s, |f x| ∂μ ≤ ∫ x in s, |g x| ∂μ :=
  integral_mono_ae hf.abs hg.abs (hnn.mp (hle.mono fun _ h2 h1 ↦ by
    dsimp only; rw [abs_of_nonneg h1]; exact h2.trans (le_abs_self _)))

private lemma memLp_fracPDiffQuot_wsp {p s : ℝ} (hp0 : 0 < p) {Ω : Set E} {u : E → ℝ}
    (hu : MemWspZero p s Ω u) :
    MemLp (fracPDiffQuot p s u) (ENNReal.ofReal p) (volume.prod volume) :=
  (memLp_fracPDiffQuot_iff hp0 s (memWspZero_aemeasurable hu)).mpr
    hu.memWsp_univ.gagliardoEnergy_ne_top

private lemma integrable_fracPLaplaceIntegrand_wsp {p s : ℝ} (hp : 1 < p) {Ω : Set E}
    {u v : E → ℝ} (hu : MemWspZero p s Ω u) (hv : MemWspZero p s Ω v) :
    Integrable (fracPLaplaceIntegrand p s u v) (volume.prod volume) :=
  integrable_fracPLaplaceIntegrand hp (memWspZero_aemeasurable hu) (memWspZero_aemeasurable hv)
    hu.memWsp_univ.gagliardoEnergy_ne_top hv.memWsp_univ.gagliardoEnergy_ne_top

private lemma gagliardoSeminorm_symmTrunc_le_of_nonneg_le {p s k : ℝ} (hp : 1 < p) (hk : 0 < k)
    {Ω : Set E} {f f₀ v : E → ℝ} (hf : IntegrableOn f Ω volume) (hf₀ : IntegrableOn f₀ Ω volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict Ω] f) (hf_le : f ≤ᵐ[volume.restrict Ω] f₀)
    (hv : IsWeakFracPLaplaceSol p s Ω f v) :
    gagliardoSeminorm p s Set.univ (fun x ↦ PDE.symmTrunc k (v x)) ≤
      (k * ∫ x in Ω, |f₀ x| ∂volume) ^ (1 / p) := by
  have hp0 := zero_lt_one.trans hp
  have hbd := (gagliardoSeminorm_rpow_symmTrunc_le_of_isWeakFracPLaplaceSol hp hv hf hk).trans
    (mul_le_mul_of_nonneg_left (setIntegral_abs_le_of_nonneg_le hf hf₀ hf_nn hf_le) hk.le)
  simpa [← Real.rpow_mul (gagliardoSeminorm_nonneg _ _ _ _), hp0.ne'] using
    Real.rpow_le_rpow (Real.rpow_nonneg (gagliardoSeminorm_nonneg _ _ _ _) _) hbd
      (one_div_pos.mpr hp0).le

private lemma integrable_abs_rpow_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 0 < p) {f : α → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun z ↦ |f z| ^ p) μ := by
  simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using
    integrable_norm_rpow_of_memLp hf (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

private lemma integral_abs_rpow_eq_eLpNorm_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 0 < p) {f : α → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    ∫ z, |f z| ^ p ∂μ = (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p := by
  have h := Lp.integral_norm_rpow_eq_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top (hf.toLp f)
  rwa [ENNReal.toReal_ofReal hp.le, integral_congr_ae (show (fun z ↦ ‖(hf.toLp f) z‖ ^ p) =ᵐ[μ]
    fun z ↦ |f z| ^ p from hf.coeFn_toLp.mono fun _ hz ↦ by dsimp only; rw [hz]; rfl),
    Lp.norm_toLp] at h

private lemma memLp_porosityPhi_conjExponent' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 < p) {D : α → ℝ} (hD : MemLp D (ENNReal.ofReal p) μ) :
    MemLp (fun z ↦ PDE.porosityPhi (p - 1) (D z)) (ENNReal.ofReal (p / (p - 1))) μ ∧
      (eLpNorm (fun z ↦ PDE.porosityPhi (p - 1) (D z)) (ENNReal.ofReal (p / (p - 1))) μ).toReal =
        (eLpNorm D (ENNReal.ofReal p) μ).toReal ^ (p - 1) := by
  have hp0 := zero_lt_one.trans hp; have hp1 := sub_pos.mpr hp; have hq0 := div_pos hp0 hp1
  have hpow (z) : |PDE.porosityPhi (p - 1) (D z)| ^ (p / (p - 1)) = |D z| ^ p := by
    rw [PDE.abs_porosityPhi hp1, ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp1.ne']
  have hmem : MemLp (fun z ↦ PDE.porosityPhi (p - 1) (D z)) (ENNReal.ofReal (p / (p - 1))) μ :=
    (integrable_norm_rpow_iff ((PDE.continuous_porosityPhi hp1).comp_aestronglyMeasurable
      hD.aestronglyMeasurable) (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top).mp
      ((integrable_abs_rpow_of_memLp hp0 hD).congr (Eventually.of_forall fun z ↦ by
        dsimp only; rw [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le, hpow z]))
  have heq := congrArg (· ^ ((p - 1) / p)) (((integral_abs_rpow_eq_eLpNorm_rpow hq0
    hmem).symm.trans (integral_congr_ae (Eventually.of_forall hpow))).trans
    (integral_abs_rpow_eq_eLpNorm_rpow hp0 hD))
  rw [← Real.rpow_mul ENNReal.toReal_nonneg, show p / (p - 1) * ((p - 1) / p) = 1 by
    field_simp [hp0.ne', hp1.ne'], Real.rpow_one, ← Real.rpow_mul ENNReal.toReal_nonneg,
    show p * ((p - 1) / p) = p - 1 by field_simp [hp0.ne', hp1.ne']] at heq
  exact ⟨hmem, heq⟩

private lemma norm_integral_mul_le_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ} (hpq : p.HolderConjugate q) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    ‖∫ z, f z * g z ∂μ‖ ≤
      (eLpNorm f (ENNReal.ofReal p) μ).toReal * (eLpNorm g (ENNReal.ofReal q) μ).toReal := by
  have h := integral_mul_norm_le_Lp_mul_Lq hpq hf hg; simp only [Real.norm_eq_abs] at h
  rw [integral_abs_rpow_eq_eLpNorm_rpow hpq.pos hf, integral_abs_rpow_eq_eLpNorm_rpow hpq.symm.pos
    hg, ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hpq.pos.ne', Real.rpow_one,
    ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hpq.symm.pos.ne', Real.rpow_one] at h
  exact (norm_integral_le_integral_norm _).trans (by simpa [Real.norm_eq_abs, abs_mul] using h)

private lemma tendsto_integral_mul_sub_zero_of_ae_of_eLpNorm_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {p q : ℝ} (hp : 1 < p) (hpq : p.HolderConjugate q)
    {g : α → ℝ} (hg : MemLp g (ENNReal.ofReal q) μ) {F : ℕ → α → ℝ}
    (hF_lp : ∀ n, MemLp (F n) (ENNReal.ofReal p) μ) {M : ℝ}
    (hF_bd : ∀ n, (eLpNorm (F n) (ENNReal.ofReal p) μ).toReal ≤ M) {F₀ : α → ℝ}
    (hF₀_lp : MemLp F₀ (ENNReal.ofReal p) μ)
    (hF_ae : ∀ᵐ z ∂μ, Tendsto (fun n ↦ F n z) atTop (𝓝 (F₀ z))) :
    Tendsto (fun n ↦ ∫ z, g z * (F n z - F₀ z) ∂μ) atTop (𝓝 0) := by
  have hp0 := zero_lt_one.trans hp; have hp1 := sub_pos.mpr hp; have hq0 := hpq.symm.pos
  have _ := hpq.symm.ennrealOfReal
  have hF_sub (n) : MemLp (fun z ↦ F n z - F₀ z) (ENNReal.ofReal p) μ := (hF_lp n).sub hF₀_lp
  set M₁ : ℝ := max M 0 + (eLpNorm F₀ (ENNReal.ofReal p) μ).toReal + 1
  have hM₁ : 0 < M₁ := by positivity
  have hF_sub_eLp (n) : (eLpNorm (fun z ↦ F n z - F₀ z) (ENNReal.ofReal p) μ).toReal ≤ M₁ := by
    have h1 := (hF_lp n).eLpNorm_lt_top.ne; have h2 := hF₀_lp.eLpNorm_lt_top.ne
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) (eLpNorm_sub_le ?_)).trans ?_
    · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
    · rw [ENNReal.toReal_add h1 h2]; linarith [hF_bd n, le_max_left M 0]
  let B_K (K : ℕ) : Set α := {y ∈ spanningSets μ K | |g y| ≤ (K : ℝ)}
  let gK (K : ℕ) : α → ℝ := (B_K K).indicator g
  have hgK_le (K z) : |gK K z| ≤ |g z| := by by_cases hz : z ∈ B_K K <;> simp [gK, hz]
  have hgK_lp (K) : MemLp (gK K) (ENNReal.ofReal q) μ := hg.mono (hg.aestronglyMeasurable.indicator₀
    ((measurableSet_spanningSets μ K).nullMeasurableSet.inter
      (hg.aestronglyMeasurable.norm.aemeasurable.nullMeasurableSet_preimage
        isClosed_Iic.measurableSet))) (Eventually.of_forall fun z ↦ by
    simpa [Real.norm_eq_abs] using hgK_le K z)
  have hgK_pow : Tendsto (fun K ↦ ∫ z, |g z - gK K z| ^ q ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (G := ℝ) (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun z ↦ |g z| ^ q)
      (fun K ↦ (integrable_abs_rpow_of_memLp hq0 (hg.sub (hgK_lp K))).aestronglyMeasurable)
      (integrable_abs_rpow_of_memLp hq0 hg) (fun K ↦ Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        by_cases hz : z ∈ B_K K <;> simp [gK, hz, Real.zero_rpow hq0.ne', Real.rpow_nonneg])
      (Eventually.of_forall fun z ↦ by
        obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (eventually_mem_spanningSets μ z)
        obtain ⟨K₂, hK₂⟩ := exists_nat_ge |g z|
        exact tendsto_atTop_of_eventually_const (i₀ := max K₁ K₂) fun K hK ↦ by
          simp [gK, indicator_of_mem (s := B_K K) ⟨hK₁ K ((le_max_left K₁ K₂).trans hK),
            hK₂.trans (Nat.cast_le.mpr ((le_max_right K₁ K₂).trans hK))⟩, Real.zero_rpow hq0.ne'])
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hgK_pow.eventually
    (gt_mem_nhds (Real.rpow_pos_of_pos (div_pos hε (by positivity : 0 < 2 * M₁)) q)))
  set A := spanningSets μ K; have hA_m := measurableSet_spanningSets μ K
  have hK_tend : Tendsto (fun R : ℝ ↦ (K : ℝ) * M₁ ^ p / R ^ (p - 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (K : ℝ) * M₁ ^ p)).mul
      (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hp1))
  obtain ⟨R, hR1, hK_tail⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hK_tend.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)))).exists
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hR_int : Integrable (A.indicator fun _ : α ↦ R) μ :=
    (integrableOn_const (hs := (measure_spanningSets_lt_top μ K).ne)).integrable_indicator hA_m
  let m (n : ℕ) (z : α) : ℝ := A.indicator (fun y ↦ min |F n y - F₀ y| R) z
  have hmin_bd (n z) : ‖m n z‖ ≤ A.indicator (fun _ ↦ R) z := by
    by_cases hz : z ∈ A <;> simp [m, hz, Real.norm_of_nonneg (le_min (abs_nonneg _) hR0.le)]
  have hmin_int (n) : Integrable (m n) μ := hR_int.mono' (((hF_sub n
    ).aestronglyMeasurable.aemeasurable.norm.min aemeasurable_const).indicator hA_m
    ).aestronglyMeasurable (Eventually.of_forall (hmin_bd n))
  have hmin_tend : Tendsto (fun n ↦ ∫ z, m n z ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (G := ℝ) (μ := μ)]
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ (hmin_int n).aestronglyMeasurable)
      hR_int (fun n ↦ Eventually.of_forall (hmin_bd n)) (hF_ae.mono fun z hz ↦ by
        by_cases hzA : z ∈ A
        · simpa [m, hzA, hR0.le] using (hz.sub_const (F₀ z)).abs.min (tendsto_const_nhds (x := R))
        · simp [m, hzA])
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hmin_tend.eventually
    (gt_mem_nhds (div_pos (by positivity : 0 < ε / 4) (by positivity : 0 < (K : ℝ) + 1))))
  have h_g_sub : MemLp (fun z ↦ g z - gK K z) (ENNReal.ofReal q) μ := hg.sub (hgK_lp K)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hq_lt : (eLpNorm (fun z ↦ g z - gK K z) (ENNReal.ofReal q) μ).toReal < ε / (2 * M₁) := by
    have hr := Real.rpow_lt_rpow (by positivity) (hK K le_rfl) (one_div_pos.mpr hq0)
    rwa [integral_abs_rpow_eq_eLpNorm_rpow hq0 h_g_sub, ← Real.rpow_mul ENNReal.toReal_nonneg,
      mul_one_div_cancel hq0.ne', Real.rpow_one, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hq0.ne', Real.rpow_one] at hr
  have hb1 : ‖∫ z, (g z - gK K z) * (F n z - F₀ z) ∂μ‖ < ε / 2 :=
    (norm_integral_mul_le_eLpNorm hpq.symm h_g_sub (hF_sub n)).trans_lt
      ((mul_le_mul_of_nonneg_left (hF_sub_eLp n) ENNReal.toReal_nonneg).trans_lt
        ((mul_lt_mul_of_pos_right hq_lt hM₁).trans_eq (by field_simp [hM₁.ne'])))
  have hP_int := (integrable_abs_rpow_of_memLp hp0 (hF_sub n)).const_mul ((K : ℝ) / R ^ (p - 1))
  have hb2 : ‖∫ z, gK K z * (F n z - F₀ z) ∂μ‖ < ε / 2 := by
    have htr (x : ℝ) : |x| ≤ min |x| R + |x| ^ p / R ^ (p - 1) := by
      rcases le_or_gt |x| R with ht | ht
      · rw [min_eq_left ht]; exact le_add_of_nonneg_right (by positivity)
      · have h2 := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hR0.le ht.le hp1.le) (abs_nonneg x)
        rw [← Real.rpow_add_one (hR0.trans ht).ne', sub_add_cancel] at h2
        exact ((le_div_iff₀' (Real.rpow_pos_of_pos hR0 _)).mpr h2).trans
          (le_add_of_nonneg_left (le_min (abs_nonneg _) hR0.le))
    have hpt (z) : ‖gK K z * (F n z - F₀ z)‖ ≤
        (K : ℝ) * m n z + ((K : ℝ) / R ^ (p - 1)) * |F n z - F₀ z| ^ p := by
      rw [Real.norm_eq_abs, abs_mul]; by_cases hz : z ∈ A
      · rw [show m n z = min |F n z - F₀ z| R from indicator_of_mem hz _]
        have hbd : |gK K z| ≤ K := by
          by_cases hb : z ∈ B_K K <;> [simpa [gK, hb] using hb.2; simp [gK, hb]]
        exact (mul_le_mul hbd (htr _) (abs_nonneg _) (Nat.cast_nonneg K)).trans_eq (by ring)
      · dsimp only [gK]; rw [indicator_of_notMem (s := B_K K) (fun h ↦ hz h.1), abs_zero, zero_mul]
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg K)
          (indicator_nonneg (fun _ _ ↦ le_min (abs_nonneg _) hR0.le) z)) (by positivity)
    have hN_mul : (K : ℝ) * ∫ z, m n z ∂μ < ε / 4 :=
      (mul_le_mul_of_nonneg_right (by linarith : (K : ℝ) ≤ (K : ℝ) + 1) (integral_nonneg fun z ↦
        indicator_nonneg (fun _ _ ↦ le_min (abs_nonneg _) hR0.le) z)).trans_lt
          ((mul_lt_mul_of_pos_left (hN n hn) (by positivity)).trans_eq
            (mul_div_cancel₀ _ (by positivity)))
    refine (norm_integral_le_integral_norm _).trans_lt (((integral_mono ((hgK_lp K
      ).integrable_mul (hF_sub n)).norm (((hmin_int n).const_mul (K : ℝ)).add hP_int) hpt).trans
      ?_).trans_lt ((add_lt_add hN_mul hK_tail).trans_eq (by ring)))
    simp only [Pi.add_apply]; rw [integral_add ((hmin_int n).const_mul (K : ℝ)) hP_int,
      integral_const_mul, integral_const_mul, integral_abs_rpow_eq_eLpNorm_rpow hp0 (hF_sub n)]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ENNReal.toReal_nonneg (hF_sub_eLp n) hp0.le) (by positivity)).trans_eq
        (by ring))
  have h1 : Integrable (fun z ↦ (g z - gK K z) * (F n z - F₀ z)) μ :=
    h_g_sub.integrable_mul (hF_sub n)
  have h2 : Integrable (fun z ↦ gK K z * (F n z - F₀ z)) μ := (hgK_lp K).integrable_mul (hF_sub n)
  rw [dist_zero_right, show ∫ z, g z * (F n z - F₀ z) ∂μ =
      ∫ z, (g z - gK K z) * (F n z - F₀ z) ∂μ + ∫ z, gK K z * (F n z - F₀ z) ∂μ by
    rw [← integral_add h1 h2]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)]
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma porosityPhi_symmTrunc_mul_le_of_nonneg_le {p k a₁ a₂ b₁ b₂ : ℝ} (hp1 : 0 < p - 1)
    (hk : 0 < k) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) :
    PDE.porosityPhi (p - 1) (PDE.symmTrunc k a₁ - PDE.symmTrunc k a₂) *
        ((PDE.symmTrunc k a₁ - PDE.symmTrunc k b₁) - (PDE.symmTrunc k a₂ - PDE.symmTrunc k b₂)) ≤
      PDE.porosityPhi (p - 1) (a₁ - a₂) * ((PDE.symmTrunc k a₁ - PDE.symmTrunc k b₁) -
        (PDE.symmTrunc k a₂ - PDE.symmTrunc k b₂)) := by
  rcases le_or_gt a₁ k with h1k | h1k <;> rcases le_or_gt a₂ k with h2k | h2k
  · rw [PDE.symmTrunc_eq_self (by rwa [abs_of_nonneg ha₁]),
      PDE.symmTrunc_eq_self (by rwa [abs_of_nonneg ha₂])]
  · have hk2 : PDE.symmTrunc k a₂ = PDE.symmTrunc k b₂ := by
      rw [PDE.symmTrunc_of_le hk.le h2k.le, PDE.symmTrunc_of_le hk.le (h2k.le.trans h2)]
    exact mul_le_mul_of_nonpos_right (PDE.monotone_porosityPhi hp1 (by
      rw [PDE.symmTrunc_eq_self (by rwa [abs_of_nonneg ha₁]), PDE.symmTrunc_of_le hk.le h2k.le]
      linarith)) (by rw [hk2, sub_self, sub_zero]; exact sub_nonpos.mpr (PDE.symmTrunc_mono k h1))
  · have hk1 : PDE.symmTrunc k a₁ = PDE.symmTrunc k b₁ := by
      rw [PDE.symmTrunc_of_le hk.le h1k.le, PDE.symmTrunc_of_le hk.le (h1k.le.trans h1)]
    exact mul_le_mul_of_nonneg_right (PDE.monotone_porosityPhi hp1 (by
      rw [PDE.symmTrunc_of_le hk.le h1k.le, PDE.symmTrunc_eq_self (by rwa [abs_of_nonneg ha₂])]
      linarith)) (by
      rw [hk1, sub_self, zero_sub, neg_sub]; exact sub_nonneg.mpr (PDE.symmTrunc_mono k h2))
  · simp [PDE.symmTrunc_of_le hk.le h1k.le, PDE.symmTrunc_of_le hk.le (h1k.le.trans h1),
      PDE.symmTrunc_of_le hk.le h2k.le, PDE.symmTrunc_of_le hk.le (h2k.le.trans h2)]

private lemma tendsto_integral_abs_sub_rpow_of_porosityPhi_diff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p M : ℝ} (hp : 1 < p) {D : ℕ → α → ℝ}
    (hD : ∀ n, MemLp (D n) (ENNReal.ofReal p) μ)
    (hD_bd : ∀ n, (eLpNorm (D n) (ENNReal.ofReal p) μ).toReal ≤ M)
    {D₀ : α → ℝ} (hD₀ : MemLp D₀ (ENNReal.ofReal p) μ)
    (hJ_int : ∀ n, Integrable (fun z ↦ (PDE.porosityPhi (p - 1) (D n z) -
      PDE.porosityPhi (p - 1) (D₀ z)) * (D n z - D₀ z)) μ)
    (hJ_tend : Tendsto (fun n ↦ ∫ z, (PDE.porosityPhi (p - 1) (D n z) -
      PDE.porosityPhi (p - 1) (D₀ z)) * (D n z - D₀ z) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z, |D n z - D₀ z| ^ p ∂μ) atTop (𝓝 0) := by
  have hp0 := zero_lt_one.trans hp; have hp1 := sub_pos.mpr hp
  have hC_pos := PDE.porosityEquivConst_pos (p - 1)
  have hD_int (n) := integrable_abs_rpow_of_memLp hp0 ((hD n).sub hD₀)
  have hA_le_J (n z) : (|D n z| + |D₀ z|) ^ (p - 2) * (D n z - D₀ z) ^ 2 ≤
      PDE.porosityEquivConst (p - 1) * ((PDE.porosityPhi (p - 1) (D n z) -
        PDE.porosityPhi (p - 1) (D₀ z)) * (D n z - D₀ z)) := by
    have h := mul_le_mul_of_nonneg_left
      (PDE.porosityEquivConst_inv_mul_sq_le hp1 (D n z) (D₀ z)) hC_pos.le
    rwa [show p - 1 - 1 = p - 2 by ring, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ hC_pos.ne', one_mul] at h
  have hJ' : Tendsto (fun n ↦ PDE.porosityEquivConst (p - 1) * ∫ z, (PDE.porosityPhi (p - 1)
      (D n z) - PDE.porosityPhi (p - 1) (D₀ z)) * (D n z - D₀ z) ∂μ) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := PDE.porosityEquivConst (p - 1))).mul hJ_tend
  rcases le_or_gt 2 p with hp2 | hp2
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hJ'
      (fun _ ↦ integral_nonneg fun _ ↦ by positivity) fun n ↦ ?_
    rw [← integral_const_mul]
    refine integral_mono (hD_int n) ((hJ_int n).const_mul _) fun z ↦ (hA_le_J n z).trans' ?_
    by_cases hab : D n z - D₀ z = 0; · simp [hab, Real.zero_rpow hp0.ne']
    rw [show |D n z - D₀ z| ^ p = |D n z - D₀ z| ^ (p - 2) * (D n z - D₀ z) ^ 2 by
      rw [← sq_abs, ← Real.rpow_natCast |D n z - D₀ z| 2, Nat.cast_ofNat,
        ← Real.rpow_add (abs_pos.mpr hab)]; ring_nf]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _)
      ((abs_sub _ _).trans (by linarith)) (sub_nonneg.mpr hp2)) (sq_nonneg _)
  · set r : ℝ := 2 / p; set r' : ℝ := 2 / (2 - p); have h2p := sub_pos.mpr hp2
    have hr_conj : r.HolderConjugate r' :=
      (Real.holderConjugate_iff).mpr ⟨(one_lt_div hp0).mpr hp2, by simp [r, r']; ring⟩
    have := hr_conj.ennrealOfReal
    let A (n : ℕ) (z : α) : ℝ := (|D n z| + |D₀ z|) ^ (p - 2) * (D n z - D₀ z) ^ 2
    let B (n : ℕ) (z : α) : ℝ := (|D n z| + |D₀ z|) ^ p
    have hAD_m (n) : AEStronglyMeasurable (fun z ↦ |D n z| + |D₀ z|) μ :=
      (hD n).aestronglyMeasurable.norm.add hD₀.aestronglyMeasurable.norm
    have hA_int (n) : Integrable (A n) μ := ((hJ_int n).const_mul _).mono'
      (((hAD_m n).aemeasurable.pow_const _).mul (((hD n).aestronglyMeasurable.sub
        hD₀.aestronglyMeasurable).aemeasurable.pow_const _)).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hA_le_J n z)
    have hB_le (n z) : B n z ≤ (2 : ℝ) ^ p * (|D n z| ^ p + |D₀ z| ^ p) :=
      (Real.rpow_le_rpow (by positivity) ((add_le_add (le_max_left |D n z| |D₀ z|)
        (le_max_right _ _)).trans_eq (two_mul _).symm) hp0.le).trans (by
          rw [Real.mul_rpow zero_le_two (by positivity)]; gcongr
          rcases le_total |D n z| |D₀ z| with h | h <;> simp [h, Real.rpow_nonneg])
    have hB_int (n) : Integrable (B n) μ := (((integrable_abs_rpow_of_memLp hp0 (hD n)).add
      (integrable_abs_rpow_of_memLp hp0 hD₀)).const_mul _).mono'
      ((hAD_m n).aemeasurable.pow_const _).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hB_le n z)
    have hpow_lp (q α₁ : ℝ) (hq : 0 < q) (hqα : α₁ * q = 1) {X : α → ℝ} (hX_nn : ∀ z, 0 ≤ X z)
        (hX : Integrable X μ) :
        MemLp (fun z ↦ X z ^ α₁) (ENNReal.ofReal q) μ ∧ ∫ z, (X z ^ α₁) ^ q ∂μ = ∫ z, X z ∂μ :=
      ⟨(integrable_norm_rpow_iff (hX.aestronglyMeasurable.aemeasurable.pow_const
          _).aestronglyMeasurable (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).mp
        (hX.congr (Eventually.of_forall fun z ↦ by
          dsimp only; rw [Real.norm_of_nonneg (Real.rpow_nonneg (hX_nn z) _),
            ENNReal.toReal_ofReal hq.le, ← Real.rpow_mul (hX_nn z), hqα, Real.rpow_one])),
        integral_congr_ae (Eventually.of_forall fun z ↦ by
          dsimp only; rw [← Real.rpow_mul (hX_nn z), hqα, Real.rpow_one])⟩
    set CB : ℝ := (2 : ℝ) ^ p * (max M 0 ^ p + (eLpNorm D₀ (ENNReal.ofReal p) μ).toReal ^ p)
    have hc0 := (Real.continuous_rpow_const (by positivity : 0 ≤ p / 2)).tendsto 0
    rw [Real.zero_rpow (by positivity)] at hc0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hc0.comp hJ').mul_const (CB ^ ((2 - p) / 2)))
      (fun _ ↦ integral_nonneg fun _ ↦ by positivity) fun n ↦ ?_
    obtain ⟨hf₁_lp, hAn_eq⟩ := hpow_lp r (p / 2) hr_conj.pos (by dsimp [r]; field_simp [hp0.ne'])
      (fun _ ↦ by positivity) (hA_int n)
    obtain ⟨hf₂_lp, hBn_eq⟩ := hpow_lp r' ((2 - p) / 2) hr_conj.symm.pos
      (by dsimp [r']; field_simp [h2p.ne']) (fun _ ↦ by positivity) (hB_int n)
    have hD_le_prod (z) : |D n z - D₀ z| ^ p ≤ A n z ^ (p / 2) * B n z ^ ((2 - p) / 2) := by
      by_cases hab : D n z - D₀ z = 0; · rw [hab, abs_zero, Real.zero_rpow hp0.ne']; positivity
      have hspos : 0 < |D n z| + |D₀ z| := (abs_pos.mpr hab).trans_le (abs_sub _ _)
      dsimp only [A, B]; rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_mul hspos.le,
        ← Real.rpow_mul hspos.le, ← sq_abs (D n z - D₀ z), ← Real.rpow_natCast _ 2, Nat.cast_ofNat,
        ← Real.rpow_mul (abs_nonneg _), mul_assoc, mul_comm (_ ^ (2 * _)), ← mul_assoc,
        ← Real.rpow_add hspos, show (p - 2) * (p / 2) + p * ((2 - p) / 2) = 0 by ring,
        Real.rpow_zero, one_mul, show 2 * (p / 2) = p by ring]
    have hAn_le : ∫ z, A n z ∂μ ≤ PDE.porosityEquivConst (p - 1) * ∫ z, (PDE.porosityPhi (p - 1)
        (D n z) - PDE.porosityPhi (p - 1) (D₀ z)) * (D n z - D₀ z) ∂μ := by
      rw [← integral_const_mul]; exact integral_mono (hA_int n) ((hJ_int n).const_mul _) (hA_le_J n)
    have hBn_le : ∫ z, B n z ∂μ ≤ CB := (integral_mono (hB_int n) (((integrable_abs_rpow_of_memLp
      hp0 (hD n)).add (integrable_abs_rpow_of_memLp hp0 hD₀)).const_mul _) (hB_le n)).trans (by
      simp only [Pi.add_apply]; rw [integral_const_mul, integral_add (integrable_abs_rpow_of_memLp
        hp0 (hD n)) (integrable_abs_rpow_of_memLp hp0 hD₀), integral_abs_rpow_eq_eLpNorm_rpow hp0
        (hD n), integral_abs_rpow_eq_eLpNorm_rpow hp0 hD₀]
      exact mul_le_mul_of_nonneg_left (add_le_add (Real.rpow_le_rpow ENNReal.toReal_nonneg
        ((hD_bd n).trans (le_max_left M 0)) hp0.le) le_rfl) (by positivity))
    refine (integral_mono (hD_int n) (hf₁_lp.integrable_mul hf₂_lp) hD_le_prod).trans
      ((integral_mul_le_Lp_mul_Lq_of_nonneg hr_conj (Eventually.of_forall fun _ ↦ by positivity)
        (Eventually.of_forall fun _ ↦ by positivity) hf₁_lp hf₂_lp).trans ?_)
    rw [hAn_eq, hBn_eq, show (1 / r) = p / 2 by simp [r], show (1 / r') = (2 - p) / 2 by simp [r']]
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) hAn_le (by positivity))
      (Real.rpow_le_rpow (by positivity) hBn_le (by positivity)) (by positivity)
      (Real.rpow_nonneg ((integral_nonneg fun _ ↦ by positivity).trans hAn_le) _)

/-- Strong `W_0^{s,p}` convergence of fixed-height symmetric truncations `T_k(vₙ) → T_k(u)`
along a sequence of nonnegative weak solutions `vₙ` for `0 ≤ fₙ ≤ f₀ ∈ L¹(Ω)` converging
`volume`-a.e. from below to `u` with `T_k(u) ∈ W_0^{s,p}(Ω)`. -/
theorem tendsto_gagliardoSeminorm_symmTrunc_sub_zero {p s : ℝ} (hp : 1 < p) {Ω : Set E}
    {f₀ : E → ℝ} (hf₀ : IntegrableOn f₀ Ω volume) {f : ℕ → E → ℝ}
    (hf_int : ∀ n, IntegrableOn (f n) Ω volume) (hf_nn : ∀ n, 0 ≤ᵐ[volume.restrict Ω] f n)
    (hf_le : ∀ n, f n ≤ᵐ[volume.restrict Ω] f₀) {v : ℕ → E → ℝ}
    (hv_sol : ∀ n, IsWeakFracPLaplaceSol p s Ω (f n) (v n)) (hv_nn : ∀ n x, 0 ≤ v n x)
    {u : E → ℝ} (hvu : ∀ n, v n ≤ᵐ[volume] u)
    (hv_ae : ∀ᵐ x ∂volume, Tendsto (fun n ↦ v n x) atTop (𝓝 (u x)))
    {k : ℝ} (hk : 0 < k) (huT : MemWspZero p s Ω (fun x ↦ PDE.symmTrunc k (u x))) :
    Tendsto (fun n ↦ gagliardoSeminorm p s Set.univ
        (fun x ↦ PDE.symmTrunc k (v n x) - PDE.symmTrunc k (u x))) atTop (𝓝 0) := by
  have hp0 := zero_lt_one.trans hp; have hp1 := sub_pos.mpr hp
  set μ₂ : Measure (E × E) := volume.prod volume
  let w (n : ℕ) (x : E) : ℝ := PDE.symmTrunc k (v n x); let w₀ (x : E) := PDE.symmTrunc k (u x)
  let D (n : ℕ) := fracPDiffQuot p s (w n); let D₀ := fracPDiffQuot p s w₀
  have hw (n) := memWspZero_symmTrunc hp0.le hk.le (hv_sol n).memWspZero (k := k)
  have hDw_lp (n) := memLp_fracPDiffQuot_wsp hp0 (hw n)
  have hDw₀_lp := memLp_fracPDiffQuot_wsp hp0 huT
  have hdiff (n) : MemWspZero p s Ω (w n - w₀) := (hw n).sub hp.le huT
  have hint (n) {zFn : E → ℝ} (hzFn : MemWspZero p s Ω zFn) :
      Integrable (fracPLaplaceIntegrand p s zFn (w n - w₀)) μ₂ :=
    integrable_fracPLaplaceIntegrand_wsp hp hzFn (hdiff n)
  have hDw_bd (n) : (eLpNorm (D n) (ENNReal.ofReal p) μ₂).toReal ≤
      (k * ∫ x in Ω, |f₀ x| ∂volume) ^ (1 / p) := by
    rw [eLpNorm_fracPDiffQuot_toReal hp0 s (memWspZero_aemeasurable (hw n))]
    exact gagliardoSeminorm_symmTrunc_le_of_nonneg_le hp hk (hf_int n) hf₀ (hf_nn n) (hf_le n)
      (hv_sol n)
  have hDw_ae : ∀ᵐ z ∂μ₂, Tendsto (fun n ↦ D n z) atTop (𝓝 (D₀ z)) :=
    ((Measure.quasiMeasurePreserving_fst.ae hv_ae).and
      (Measure.quasiMeasurePreserving_snd.ae hv_ae)).mono fun z ⟨h1, h2⟩ ↦ by
      simp only [D, D₀, fracPDiffQuot_def]
      exact (((PDE.continuous_symmTrunc k).continuousAt.tendsto.comp h1).sub
        ((PDE.continuous_symmTrunc k).continuousAt.tendsto.comp h2)).div_const _
  have hw₀_tend :
      Tendsto (fun n ↦ ∫ z, fracPLaplaceIntegrand p s w₀ (w n - w₀) z ∂μ₂) atTop (𝓝 0) :=
    (tendsto_integral_mul_sub_zero_of_ae_of_eLpNorm_le hp
      ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl) (memLp_porosityPhi_conjExponent' hp
      hDw₀_lp).1 hDw_lp hDw_bd hDw₀_lp hDw_ae).congr fun n ↦ by
      simp only [fracPLaplaceIntegrand_eq_porosityPhi_fracPDiffQuot hp s w₀ (w n - w₀),
        fracPDiffQuot_sub]; rfl
  have hwn_le_0 (n) : ∫ z, fracPLaplaceIntegrand p s (w n) (w n - w₀) z ∂μ₂ ≤ 0 := by
    refine (integral_mono_ae (hint n (hw n)) (hint n (hv_sol n).memWspZero) (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hvu n),
        Measure.quasiMeasurePreserving_snd.ae (hvu n)] with z h1 h2
      rw [fracPLaplaceIntegrand_eq_porosityPhi, fracPLaplaceIntegrand_eq_porosityPhi]
      exact div_le_div_of_nonneg_right (by simpa only [Pi.sub_apply, w, w₀, sub_sub_sub_comm] using
        porosityPhi_symmTrunc_mul_le_of_nonneg_le hp1 hk (hv_nn n z.1) (hv_nn n z.2) h1 h2)
        (by positivity))).trans ?_
    rw [(hv_sol n).integral_eq (hdiff n)]
    exact integral_nonpos_of_ae ((hf_nn n).mp ((ae_restrict_of_ae (hvu n)).mono fun _ hx hfx ↦
      mul_nonpos_of_nonneg_of_nonpos hfx (sub_nonpos.mpr (PDE.symmTrunc_mono k hx))))
  have hJ_pt (n z) : fracPLaplaceIntegrand p s (w n) (w n - w₀) z -
      fracPLaplaceIntegrand p s w₀ (w n - w₀) z =
      (PDE.porosityPhi (p - 1) (D n z) - PDE.porosityPhi (p - 1) (D₀ z)) * (D n z - D₀ z) := by
    rw [fracPLaplaceIntegrand_eq_porosityPhi_fracPDiffQuot hp s (w n) (w n - w₀) z,
      fracPLaplaceIntegrand_eq_porosityPhi_fracPDiffQuot hp s w₀ (w n - w₀) z,
      fracPDiffQuot_sub p s (w n) w₀ z]; dsimp only [D, D₀]; ring
  have hJ_tend := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hw₀_tend.neg) (fun n ↦ integral_nonneg fun z ↦ by
      rcases le_total (D n z) (D₀ z) with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (PDE.monotone_porosityPhi hp1 h))
          (sub_nonpos.mpr h)
      · exact mul_nonneg (sub_nonneg.mpr (PDE.monotone_porosityPhi hp1 h)) (sub_nonneg.mpr h))
    fun n ↦ by
      rw [show (fun z ↦ (PDE.porosityPhi (p - 1) (D n z) - PDE.porosityPhi (p - 1) (D₀ z)) *
        (D n z - D₀ z)) = fun z ↦ fracPLaplaceIntegrand p s (w n) (w n - w₀) z -
        fracPLaplaceIntegrand p s w₀ (w n - w₀) z from funext fun z ↦ (hJ_pt n z).symm,
        integral_sub (hint n (hw n)) (hint n huT)]; linarith [hwn_le_0 n]
  have hpow := tendsto_integral_abs_sub_rpow_of_porosityPhi_diff hp hDw_lp hDw_bd hDw₀_lp
    (fun n ↦ ((hint n (hw n)).sub (hint n huT)).congr (Eventually.of_forall (hJ_pt n))) hJ_tend
  have hgs_eq (n) : gagliardoSeminorm p s Set.univ (w n - w₀) =
      (∫ z, |D n z - D₀ z| ^ p ∂μ₂) ^ (1 / p) := by
    have heq := integral_abs_rpow_eq_eLpNorm_rpow hp0 (memLp_fracPDiffQuot_wsp hp0 (hdiff n))
    rw [eLpNorm_fracPDiffQuot_toReal hp0 s (memWspZero_aemeasurable (hdiff n)),
      show (fun z ↦ |fracPDiffQuot p s (w n - w₀) z| ^ p) = fun z ↦ |D n z - D₀ z| ^ p from
        funext fun z ↦ by simp only [D, D₀, fracPDiffQuot_sub]] at heq
    rw [heq, ← Real.rpow_mul (gagliardoSeminorm_nonneg _ _ _ _), mul_one_div_cancel hp0.ne',
      Real.rpow_one]
  change Tendsto (fun n ↦ gagliardoSeminorm p s Set.univ (w n - w₀)) atTop (𝓝 0)
  simp_rw [hgs_eq]
  have hc0 := (Real.continuous_rpow_const (one_div_pos.mpr hp0).le).tendsto 0
  rw [Real.zero_rpow (one_div_pos.mpr hp0).ne'] at hc0; exact hc0.comp hpow

end TruncationStrongConvergence

/-! ### 2. Existence for Nonnegative `L¹(Ω)` Data and Unit-Ball Witness -/

section ExistenceNonneg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma tendsto_setIntegral_indicator_lt_abs {Ω : Set E} {f u : E → ℝ}
    (hf : IntegrableOn f Ω volume) (hu : AEMeasurable u volume) :
    (∀ h : ℝ, IntegrableOn (({y : E | h < |u y|}).indicator (fun y ↦ |f y|)) Ω volume) ∧
      Tendsto (fun h : ℝ ↦ ∫ x in Ω, ({y : E | h < |u y|}).indicator (fun y ↦ |f y|) x ∂volume)
        atTop (𝓝 0) := by
  have hbd (h x) : ‖({y : E | h < |u y|}).indicator (fun y ↦ |f y|) x‖ ≤ |f x| := by
    rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ abs_nonneg _) x)]
    exact indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ abs_nonneg _) x
  have hint (h : ℝ) : IntegrableOn (({y : E | h < |u y|}).indicator (fun y ↦ |f y|)) Ω volume :=
    hf.abs.mono' (hf.abs.aestronglyMeasurable.indicator₀
      ((hu.norm.nullMeasurableSet_preimage isOpen_Ioi.measurableSet).mono_ac
        Measure.restrict_le_self.absolutelyContinuous)) (Eventually.of_forall (hbd h))
  have hnat : Tendsto (fun n : ℕ ↦
      ∫ x in Ω, ({y : E | (n : ℝ) < |u y|}).indicator (fun y ↦ |f y|) x ∂volume) atTop (𝓝 0) := by
    rw [← integral_zero (G := ℝ) (μ := volume.restrict Ω)]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |f x|)
      (fun n ↦ (hint (n : ℝ)).aestronglyMeasurable) hf.abs (fun n ↦ Eventually.of_forall (hbd n))
      (Eventually.of_forall fun x ↦ let ⟨N, hN⟩ := exists_nat_ge |u x|
        tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
          simp [not_lt.mpr (hN.trans (Nat.cast_le.mpr hn))])
  refine ⟨hint, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hnat.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨(N : ℝ), fun _ ↦ Nat.le_floor⟩))
    (Eventually.of_forall fun _ ↦
      integral_nonneg fun x ↦ indicator_nonneg (fun _ _ ↦ abs_nonneg _) x)
    ((eventually_ge_atTop (0 : ℝ)).mono fun h hh0 ↦ integral_mono (hint h) (hint _) fun x ↦ by
      by_cases hx : h < |u x|
      · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ {y : E | (Nat.floor h : ℝ) < |u y|}
          from (Nat.floor_le hh0).trans_lt hx)]
      · rw [indicator_of_notMem hx]; exact indicator_nonneg (fun _ _ ↦ abs_nonneg _) x)⟩

private lemma exists_mem_Icc_measure_preimage_eq_zero {u : E → ℝ} (hu : Measurable u) (a : ℝ) :
    ∃ K' ∈ Set.Icc a (a + 1), (volume : Measure E) {x : E | u x = K'} = 0 := by
  obtain ⟨K', h1, h2⟩ : (Set.Icc a (a + 1) \ {t | 0 < (volume : Measure E) {x | u x = t}}
    ).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact (by rw [Cardinal.Real.Icc_countable_iff]; linarith : ¬ (Set.Icc a (a + 1)).Countable)
      ((Measure.countable_meas_level_set_pos hu).mono hemp)
  exact ⟨K', h1, nonpos_iff_eq_zero.mp (not_lt.mp h2)⟩

private lemma memWspZero_comp_mul_of_symmTrunc_and_bound {p s M B_S B_φ : ℝ} {L : ℝ≥0}
    (hp : 1 ≤ p) (hM : 0 ≤ M) (hBS : 0 ≤ B_S) (hBφ : 0 ≤ B_φ) {Ω : Set E} {φ : E → ℝ}
    (hφ_wsp : MemWspZero p s Ω φ) (hφ_bd : ∀ x : E, |φ x| ≤ B_φ) {S : ℝ → ℝ}
    (hS_lip : LipschitzWith L S) (hS_zero : ∀ t : ℝ, M < |t| → S t = 0)
    (hS_bd : ∀ t : ℝ, |S t| ≤ B_S) {u : E → ℝ} (hu_m : AEMeasurable u volume)
    (huT : MemWspZero p s Ω (fun x ↦ PDE.symmTrunc (M + 1) (u x))) :
    MemWspZero p s Ω (fun x ↦ S (u x) * φ x) ∧
      (eLpNorm (fracPDiffQuot p s (fun x ↦ S (u x) * φ x))
        (ENNReal.ofReal p) (volume.prod volume)).toReal ≤ B_S * gagliardoSeminorm p s Set.univ φ +
          B_φ * (L : ℝ) * gagliardoSeminorm p s Set.univ (fun x ↦ PDE.symmTrunc (M + 1) (u x)) := by
  have hp0 := zero_lt_one.trans_le hp
  set q := ENNReal.ofReal p; set μ₂ : Measure (E × E) := volume.prod volume
  let w (x : E) : ℝ := S (u x) * φ x; let uT (x : E) : ℝ := PDE.symmTrunc (M + 1) (u x)
  have hw_m : AEMeasurable w volume :=
    (hS_lip.continuous.measurable.comp_aemeasurable hu_m).mul (memWspZero_aemeasurable hφ_wsp)
  have hS_tr (t : ℝ) : S t = S (PDE.symmTrunc (M + 1) t) := by
    rcases le_or_gt t (-(M + 1)) with h1 | h1
    · rw [PDE.symmTrunc_of_le_neg (by linarith) h1,
        hS_zero t (by rw [abs_of_neg (by linarith)]; linarith),
        hS_zero _ (by rw [abs_of_neg (by linarith)]; linarith)]
    · rcases le_or_gt (M + 1) t with h2 | h2
      · rw [PDE.symmTrunc_of_le (by linarith) h2,
          hS_zero t (by rw [abs_of_nonneg (by linarith)]; linarith),
          hS_zero _ (by rw [abs_of_nonneg (by linarith)]; linarith)]
      · rw [PDE.symmTrunc_eq_self (abs_le.mpr ⟨h1.le, h2.le⟩)]
  let T₁ : E × E → ℝ := B_S • fun z ↦ ‖fracPDiffQuot p s φ z‖
  let T₂ : E × E → ℝ := (B_φ * (L : ℝ)) • fun z ↦ ‖fracPDiffQuot p s uT z‖
  have hT₁_lp := (memLp_fracPDiffQuot_wsp hp0 hφ_wsp).norm.const_smul B_S
  have hT₂_lp := (memLp_fracPDiffQuot_wsp hp0 huT).norm.const_smul (B_φ * (L : ℝ))
  have hDw_le (z : E × E) : ‖fracPDiffQuot p s w z‖ ≤ ‖(T₁ + T₂) z‖ := by
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, T₁, T₂]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
      show fracPDiffQuot p s w z = S (u z.1) * fracPDiffQuot p s φ z +
        ((S (u z.1) - S (u z.2)) / ‖z.1 - z.2‖ ^ (((finrank ℝ E : ℝ) + p * s) / p)) * φ z.2 by
        simp only [fracPDiffQuot_def, w]; ring]
    refine (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hS_bd _) (abs_nonneg _))
      (by rw [abs_mul, mul_comm _ |φ z.2|, mul_assoc, Real.norm_eq_abs]
          refine mul_le_mul (hφ_bd _) ?_ (abs_nonneg _) hBφ
          rw [abs_div, hS_tr (u z.1), hS_tr (u z.2), fracPDiffQuot_def, abs_div, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right
            (by simpa [Real.dist_eq, uT] using hS_lip.dist_le_mul (uT z.1) (uT z.2))
            (abs_nonneg _)))
  have hDw_lp := (hT₁_lp.add hT₂_lp).mono
    (aemeasurable_fracPDiffQuot p s hw_m).aestronglyMeasurable (Eventually.of_forall hDw_le)
  have hsmul (c : ℝ) (hc : 0 ≤ c) (v : E → ℝ) (hv : MemWspZero p s Ω v) :
      (eLpNorm (c • fun z ↦ ‖fracPDiffQuot p s v z‖) q μ₂).toReal =
        c * gagliardoSeminorm p s Set.univ v := by
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc,
      eLpNorm_norm _ (memLp_fracPDiffQuot_wsp hp0 hv).aestronglyMeasurable,
      eLpNorm_fracPDiffQuot_toReal hp0 s (memWspZero_aemeasurable hv)]
  refine ⟨(memWspZero_iff p s Ω w).mpr ⟨(memWsp_iff p s Set.univ w).mpr ⟨by
      have hφ_lp := hφ_wsp.memWsp_univ.memLp; rw [Measure.restrict_univ] at hφ_lp ⊢
      exact (hφ_lp.const_smul B_S).mono hw_m.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        simp only [w, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hBS]
        exact mul_le_mul_of_nonneg_right (hS_bd _) (abs_nonneg _)),
      (memLp_fracPDiffQuot_iff hp0 s hw_m).mp hDw_lp⟩,
    hφ_wsp.ae_eq_zero_compl.mono fun _ hx ↦ by simp [w, hx]⟩, ?_⟩
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hT₁_lp.eLpNorm_lt_top.ne,
    hT₂_lp.eLpNorm_lt_top.ne⟩) ((eLpNorm_mono_ae hDw_lp.aestronglyMeasurable
    (Eventually.of_forall hDw_le)).trans (eLpNorm_add_le (p := q) (f := T₁) (g := T₂)
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp)))
  rwa [ENNReal.toReal_add hT₁_lp.eLpNorm_lt_top.ne hT₂_lp.eLpNorm_lt_top.ne,
    hsmul B_S hBS φ hφ_wsp, hsmul (B_φ * (L : ℝ)) (mul_nonneg hBφ L.coe_nonneg) uT huT] at h1

private lemma gagliardoEnergy_le_of_tendsto_of_le {p s : ℝ} (hp0 : 0 < p) {B : ℝ≥0∞}
    {w : ℕ → E → ℝ} {w₀ : E → ℝ} (hw_m : ∀ n, AEMeasurable (w n) volume)
    (hw₀_m : AEMeasurable w₀ volume) (hlim : ∀ z : E × E,
      Tendsto (fun n ↦ fracPDiffQuot p s (w n) z) atTop (𝓝 (fracPDiffQuot p s w₀ z)))
    (hbd : ∀ n, gagliardoEnergy p s Set.univ (w n) ≤ B) :
    gagliardoEnergy p s Set.univ w₀ ≤ B := by
  rw [gagliardoEnergy_univ_eq_lintegral_fracPDiffQuot hp0 s hw₀_m]
  refine (lintegral_congr fun z ↦ ((ENNReal.continuous_rpow_const.tendsto _).comp
    ((continuous_eNorm.tendsto _).comp (hlim z))).liminf_eq.symm).trans_le
    ((lintegral_liminf_le' fun n ↦
      (aemeasurable_fracPDiffQuot p s (hw_m n)).eNorm.pow_const p).trans ?_)
  simp_rw [← gagliardoEnergy_univ_eq_lintegral_fracPDiffQuot hp0 s (hw_m _)]
  exact Filter.liminf_le_of_frequently_le (Eventually.of_forall hbd).frequently

private def shellBump (c h t : ℝ) : ℝ := PDE.symmTrunc 1 (c * (t - PDE.symmTrunc h t))

private lemma shellBump_props {c h : ℝ} (hc : 1 ≤ c) (hh : 0 ≤ h) :
    Monotone (shellBump c h) ∧ LipschitzWith ⟨c, by positivity⟩ (shellBump c h) ∧
      (∀ t, |t| ≤ h → shellBump c h t = 0) ∧ (∀ t, h + 1 ≤ t → shellBump c h t = 1) ∧
      (∀ t, shellBump c h t = shellBump c h (PDE.symmTrunc (h + 1) t)) ∧
      (∀ a b : ℝ, b ≤ a → shellBump c h a - shellBump c h b ≤ c * (a - b)) := by
  have hc0 := zero_le_one.trans hc
  have hmono : Monotone (shellBump c h) := fun _ _ hba ↦ PDE.symmTrunc_mono 1
    (mul_le_mul_of_nonneg_left (by linarith [symmTrunc_sub_le_sub' h hba]) hc0)
  have hle (a b : ℝ) (hba : b ≤ a) : shellBump c h a - shellBump c h b ≤ c * (a - b) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr (hmono hba))]
    exact (abs_symmTrunc_sub_le' 1 _ _).trans (by
      rw [← mul_sub, abs_mul, abs_of_nonneg hc0,
        abs_of_nonneg (sub_nonneg.mpr (by linarith [symmTrunc_sub_le_sub' h hba]))]
      linarith [mul_le_mul_of_nonneg_left (PDE.symmTrunc_mono h hba) hc0])
  have hone (t : ℝ) (ht : h + 1 ≤ t) : shellBump c h t = 1 := by
    dsimp only [shellBump]
    rw [PDE.symmTrunc_of_le hh (by linarith), PDE.symmTrunc_of_le zero_le_one (by nlinarith)]
  refine ⟨hmono, LipschitzWith.of_dist_le_mul fun a b ↦ ?_, fun t ht ↦ by
      simp [shellBump, PDE.symmTrunc_eq_self ht, PDE.symmTrunc_zero_right zero_le_one],
    hone, fun t ↦ ?_, hle⟩
  · wlog hba : b ≤ a generalizing a b
    · simpa only [dist_comm] using this b a (le_of_not_ge hba)
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact (hle a b hba).trans_eq rfl
  · rcases le_total t (-(h + 1)) with ht | ht
    · have hlo (s : ℝ) (hs : s ≤ -(h + 1)) : shellBump c h s = -1 := by
        dsimp only [shellBump]
        rw [PDE.symmTrunc_of_le_neg hh (by linarith),
          PDE.symmTrunc_of_le_neg zero_le_one (by nlinarith)]
      rw [PDE.symmTrunc_of_le_neg (by linarith) ht, hlo t ht, hlo (-(h + 1)) le_rfl]
    · rcases le_total (h + 1) t with ht2 | ht2
      · rw [PDE.symmTrunc_of_le (by linarith) ht2, hone t ht2, hone (h + 1) le_rfl]
      · rw [PDE.symmTrunc_eq_self (abs_le.mpr ⟨ht, ht2⟩)]

private lemma weakSol_monotone_tail_bound {p s h : ℝ} (hp : 1 < p) {Ω : Set E} {f : E → ℝ}
    {fₙ : ℕ → E → ℝ} (hfₙ_nn : ∀ n, 0 ≤ᵐ[volume.restrict Ω] fₙ n)
    (hfₙ_le : ∀ n, fₙ n ≤ᵐ[volume.restrict Ω] f) {v : ℕ → E → ℝ}
    (hv_sol : ∀ n, IsWeakFracPLaplaceSol p s Ω (fₙ n) (v n)) (hv_nn : ∀ n x, 0 ≤ v n x)
    {u : E → ℝ} (hvu : ∀ n x, v n x ≤ u x)
    (hI_int : IntegrableOn (({y : E | h < |u y|}).indicator (fun y ↦ |f y|)) Ω volume)
    (hh : 0 ≤ h) {g : ℝ → ℝ} {L : ℝ≥0} (hg0 : g 0 = 0) (hg_mono : Monotone g)
    (hg_lip : LipschitzWith L g) (hg_bd : ∀ t, |g t| ≤ 1) (hg_zero : ∀ t, |t| ≤ h → g t = 0)
    (hg_trunc : ∀ t, g t = g (PDE.symmTrunc (h + 1) t)) :
    (∀ n, MemWspZero p s Ω (fun x ↦ g (v n x))) ∧
      (∀ n z, 0 ≤ fracPLaplaceIntegrand p s (v n) (fun x ↦ g (v n x)) z) ∧
      (∀ n, ∫ z in nonlocalComplement Ω,
          fracPLaplaceIntegrand p s (v n) (fun x ↦ g (v n x)) z ∂(volume.prod volume) ≤
        ∫ x in Ω, ({y : E | h < |u y|}).indicator (fun y ↦ |f y|) x ∂volume) := by
  have hp0 := zero_lt_one.trans hp
  have hgw (n) : MemWspZero p s Ω (fun x ↦ g (v n x)) := memWspZero_comp_symmTrunc hp0.le
    (memWspZero_symmTrunc hp0.le (by linarith) (hv_sol n).memWspZero) hg0 hg_lip hg_trunc
  refine ⟨hgw, fun n z ↦ ?_, fun n ↦ ?_⟩
  · rw [fracPLaplaceIntegrand_eq_porosityPhi]; refine div_nonneg ?_ (by positivity)
    rcases le_total (v n z.2) (v n z.1) with hle | hge
    · exact mul_nonneg (PDE.porosityPhi_nonneg_iff.mpr (sub_nonneg.mpr hle))
        (sub_nonneg.mpr (hg_mono hle))
    · exact mul_nonneg_of_nonpos_of_nonpos (PDE.porosityPhi_nonpos_iff.mpr (sub_nonpos.mpr hge))
        (sub_nonpos.mpr (hg_mono hge))
  · rw [(hv_sol n).setIntegral_eq (hgw n)]
    refine integral_mono_ae ((hv_sol n).integrableOn (hgw n)) hI_int ?_
    filter_upwards [hfₙ_nn n, hfₙ_le n] with x hfx_nn hfx_le
    by_cases hx : h < |u x|
    · rw [indicator_of_mem hx]
      exact (le_abs_self _).trans (((abs_mul _ _).trans_le (mul_le_mul
        (by rw [abs_of_nonneg hfx_nn]; exact hfx_le.trans (le_abs_self _)) (hg_bd _)
        (abs_nonneg _) (abs_nonneg _))).trans_eq (mul_one _))
    · rw [hg_zero (v n x) (by
          rw [abs_of_nonneg (hv_nn n x)]
          exact (hvu n x).trans ((le_abs_self _).trans (not_lt.mp hx))), mul_zero]
      exact indicator_nonneg (fun _ _ ↦ abs_nonneg _) x

private lemma levelJump_integrable_and_le {p s : ℝ} (hp : 1 < p) {Ω : Set E}
    (hΩ : MeasurableSet Ω) {f : E → ℝ} (hf : IntegrableOn f Ω volume)
    {fₙ : ℕ → E → ℝ} (hfₙ_nn : ∀ n, 0 ≤ᵐ[volume.restrict Ω] fₙ n)
    (hfₙ_le : ∀ n, fₙ n ≤ᵐ[volume.restrict Ω] f) {v : ℕ → E → ℝ}
    (hv_sol : ∀ n, IsWeakFracPLaplaceSol p s Ω (fₙ n) (v n)) (hv_nn : ∀ n x, 0 ≤ v n x)
    {u : E → ℝ} (hu_meas : Measurable u) (hu_nn : ∀ x, 0 ≤ u x) (hvu : ∀ n x, v n x ≤ u x)
    (hv_tend : ∀ x, Tendsto (fun n ↦ v n x) atTop (𝓝 (u x))) {h : ℝ} (hh : 0 ≤ h) :
    IntegrableOn (fun z : E × E ↦ |u z.1 - u z.2| ^ (p - 1) /
        ‖z.1 - z.2‖ ^ ((finrank ℝ E : ℝ) + p * s))
      {z ∈ nonlocalComplement Ω | (u z.1, u z.2) ∈ levelJumpRegion h} (volume.prod volume) ∧
      ∫ z in {z ∈ nonlocalComplement Ω | (u z.1, u z.2) ∈ levelJumpRegion h},
          |u z.1 - u z.2| ^ (p - 1) / ‖z.1 - z.2‖ ^ ((finrank ℝ E : ℝ) + p * s)
            ∂(volume.prod volume) ≤
        ∫ x in Ω, ({y : E | h < |u y|}).indicator (fun y ↦ |f y|) x ∂volume := by
  have hp1 := sub_pos.mpr hp
  let μ₂ : Measure (E × E) := volume.prod volume; let φ := shellBump 2 h
  obtain ⟨hφ_mono, hφ_lip, hφ_zero, hφ_one, hφ_trunc, _⟩ := shellBump_props one_le_two hh
  obtain ⟨hφv_wsp, hF_nn, hF_bd⟩ := weakSol_monotone_tail_bound hp hfₙ_nn hfₙ_le hv_sol hv_nn hvu
    ((tendsto_setIntegral_indicator_lt_abs hf hu_meas.aemeasurable).1 h) hh
    (hφ_zero 0 (by simpa using hh)) hφ_mono hφ_lip
    (fun _ ↦ PDE.abs_symmTrunc_le zero_le_one _) hφ_zero hφ_trunc
  let F (n : ℕ) (z : E × E) : ℝ := fracPLaplaceIntegrand p s (v n) (fun x ↦ φ (v n x)) z
  let K (z : E × E) : ℝ := |u z.1 - u z.2| ^ (p - 1) / ‖z.1 - z.2‖ ^ ((finrank ℝ E : ℝ) + p * s)
  let R : Set (E × E) := {z ∈ nonlocalComplement Ω | (u z.1, u z.2) ∈ levelJumpRegion h}
  have hR_meas : MeasurableSet R := (measurableSet_nonlocalComplement hΩ).inter
    ((measurableSet_levelJumpRegion h).preimage
      ((hu_meas.comp measurable_fst).prodMk (hu_meas.comp measurable_snd)))
  have hF_lim (z) (hz : z ∈ R) : Tendsto (fun n ↦ F n z) atTop (𝓝 (K z)) := by
    have hKu : fracPLaplaceIntegrand p s u (fun x ↦ φ (u x)) z = K z := by
      wlog hle : u z.2 ≤ u z.1 generalizing z
      · rw [← fracPLaplaceIntegrand_swap p s u (fun x ↦ φ (u x)) z,
          this z.swap ⟨swap_mem_nonlocalComplement.mpr hz.1, by
            have := hz.2; rw [mem_levelJumpRegion] at this ⊢; simpa [max_comm, min_comm] using this⟩
            (le_of_not_ge hle)]
        simp only [K, Prod.fst_swap, Prod.snd_swap, abs_sub_comm, norm_sub_rev]
      have hzJ := hz.2
      rw [mem_levelJumpRegion, abs_of_nonneg (hu_nn z.1), abs_of_nonneg (hu_nn z.2),
        max_eq_left hle, min_eq_right hle] at hzJ
      dsimp only [K, φ]; rw [fracPLaplaceIntegrand_eq_porosityPhi, hφ_one (u z.1) hzJ.1,
        hφ_zero (u z.2) (by rw [abs_of_nonneg (hu_nn z.2)]; exact hzJ.2), sub_zero, mul_one,
        PDE.porosityPhi_eq_rpow_of_nonneg hp1 (sub_nonneg.mpr hle),
        abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [← hKu]; simp only [F, fracPLaplaceIntegrand_eq_porosityPhi]
    exact (((PDE.continuous_porosityPhi hp1).continuousAt.tendsto.comp
      ((hv_tend z.1).sub (hv_tend z.2))).mul
      ((hφ_lip.continuous.continuousAt.tendsto.comp (hv_tend z.1)).sub
        (hφ_lip.continuous.continuousAt.tendsto.comp (hv_tend z.2)))).div_const _
  have hF_int (n) : IntegrableOn (F n) (nonlocalComplement Ω) μ₂ :=
    (integrable_fracPLaplaceIntegrand_wsp hp (hv_sol n).memWspZero (hφv_wsp n)).integrableOn
  have hFatou : ∫⁻ z in R, ENNReal.ofReal (K z) ∂μ₂ ≤
      ENNReal.ofReal (∫ x in Ω, ({y : E | h < |u y|}).indicator (fun y ↦ |f y|) x ∂volume) :=
    ((lintegral_congr_ae ((ae_restrict_mem hR_meas).mono fun z hz ↦
      ((ENNReal.continuous_ofReal.tendsto (K z)).comp (hF_lim z hz)).liminf_eq.symm)).trans_le
      (lintegral_liminf_le' fun n ↦ (aestronglyMeasurable_fracPLaplaceIntegrand hp s
        (memWspZero_aemeasurable (hv_sol n).memWspZero)
        (memWspZero_aemeasurable (hφv_wsp n))).aemeasurable.ennreal_ofReal.restrict)).trans
      (Filter.liminf_le_of_frequently_le (Eventually.of_forall fun n ↦
        (lintegral_mono_set (fun _ hz ↦ hz.1 : R ⊆ nonlocalComplement Ω)).trans
          ((ofReal_integral_eq_lintegral_ofReal (hF_int n)
            (Eventually.of_forall (hF_nn n))).symm.trans_le
            (ENNReal.ofReal_le_ofReal (hF_bd n)))).frequently)
  have hK_nn : ∀ z, 0 ≤ K z := fun _ ↦ by dsimp only [K]; positivity
  have hK_int : IntegrableOn K R μ₂ := ⟨((((hu_meas.comp measurable_fst).sub
    (hu_meas.comp measurable_snd)).norm.pow_const _).div
      ((measurable_fst.sub measurable_snd).norm.pow_const _)).aestronglyMeasurable.restrict, by
    rw [HasFiniteIntegral, show (fun z ↦ ‖K z‖ₑ) = fun z ↦ ENNReal.ofReal (K z) from
      funext fun z ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hK_nn z)]]
    exact hFatou.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hK_int, ?_⟩
  rwa [← ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg hΩ fun _ _ ↦
      indicator_nonneg (fun _ _ ↦ abs_nonneg _) _),
    ofReal_integral_eq_lintegral_ofReal hK_int (Eventually.of_forall hK_nn)]

private lemma tendsto_gagliardoSeminorm_unit_shell {p s : ℝ} (hp : 1 < p) {Ω : Set E}
    (hΩ : MeasurableSet Ω) {f : E → ℝ} (hf : IntegrableOn f Ω volume)
    {fₙ : ℕ → E → ℝ} (hfₙ_nn : ∀ n, 0 ≤ᵐ[volume.restrict Ω] fₙ n)
    (hfₙ_le : ∀ n, fₙ n ≤ᵐ[volume.restrict Ω] f) {v : ℕ → E → ℝ}
    (hv_sol : ∀ n, IsWeakFracPLaplaceSol p s Ω (fₙ n) (v n)) (hv_nn : ∀ n x, 0 ≤ v n x)
    {u : E → ℝ} (hu_meas : Measurable u) (hu_nn : ∀ x, 0 ≤ u x) (hvu : ∀ n x, v n x ≤ u x)
    (hv_tend : ∀ x, Tendsto (fun n ↦ v n x) atTop (𝓝 (u x))) :
    Tendsto (fun h : ℝ ↦ gagliardoSeminorm p s Set.univ
      (fun x ↦ PDE.symmTrunc (h + 1) (u x) - PDE.symmTrunc h (u x))) atTop (𝓝 0) := by
  have hp0 := zero_lt_one.trans hp; have hp1 := sub_pos.mpr hp
  obtain ⟨hI_int, hI_tend⟩ := tendsto_setIntegral_indicator_lt_abs hf hu_meas.aemeasurable
  have hshell_eq (h t : ℝ) (hh : 0 ≤ h) (ht : 0 ≤ t) :
      PDE.symmTrunc (h + 1) t - PDE.symmTrunc h t = shellBump 1 h t := by
    dsimp only [shellBump]; rcases le_or_gt t h with h1 | h1
    · rw [PDE.symmTrunc_eq_self (k := h + 1) (by rw [abs_of_nonneg ht]; linarith),
        PDE.symmTrunc_eq_self (k := h) (by rwa [abs_of_nonneg ht]), sub_self, mul_zero,
        PDE.symmTrunc_zero_right zero_le_one]
    · rw [PDE.symmTrunc_of_le hh h1.le]
      rcases le_or_gt t (h + 1) with h2 | h2
      · rw [PDE.symmTrunc_eq_self (by rw [abs_of_nonneg ht]; exact h2), one_mul,
          PDE.symmTrunc_eq_self (by rw [abs_of_nonneg (by linarith)]; linarith)]
      · rw [PDE.symmTrunc_of_le (by linarith) h2.le, PDE.symmTrunc_of_le zero_le_one (by linarith)]
        ring
  have hgs_le (h : ℝ) (hh : 0 ≤ h) : gagliardoSeminorm p s Set.univ
      (fun x ↦ PDE.symmTrunc (h + 1) (u x) - PDE.symmTrunc h (u x)) ≤
        (∫ x in Ω, ({y : E | h < |u y|}).indicator (fun y ↦ |f y|) x ∂volume) ^ (1 / p) := by
    let g := shellBump 1 h
    obtain ⟨hg_mono, hg_lip, hg_zero, _, hg_trunc, hg_lip_le⟩ := shellBump_props le_rfl hh
    obtain ⟨hgn_wsp, _, hgn_tail⟩ := weakSol_monotone_tail_bound hp hfₙ_nn hfₙ_le hv_sol hv_nn
      hvu (hI_int h) hh (hg_zero 0 (by simpa using hh)) hg_mono hg_lip
      (fun _ ↦ PDE.abs_symmTrunc_le zero_le_one _) hg_zero hg_trunc
    have hgn_energy (n) : gagliardoEnergy p s Set.univ (fun x ↦ g (v n x)) ≤
        ENNReal.ofReal (∫ x in Ω, ({y : E | h < |u y|}).indicator (fun y ↦ |f y|) x ∂volume) := by
      have hpt (z : E × E) : fracPLaplaceIntegrand p s (fun x ↦ g (v n x))
          (fun x ↦ g (v n x)) z ≤ fracPLaplaceIntegrand p s (v n) (fun x ↦ g (v n x)) z := by
        wlog hba : v n z.2 ≤ v n z.1 generalizing z
        · simpa only [fracPLaplaceIntegrand_swap] using this z.swap (le_of_not_ge hba)
        rw [fracPLaplaceIntegrand_self_eq_rpow_div hp, fracPLaplaceIntegrand_eq_porosityPhi]
        refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
        have hgn_nn : 0 ≤ g (v n z.1) - g (v n z.2) := sub_nonneg.mpr (hg_mono hba)
        rw [abs_of_nonneg hgn_nn, PDE.porosityPhi_eq_rpow_of_nonneg hp1 (sub_nonneg.mpr hba)]
        rcases hgn_nn.eq_or_lt with heq | hpos
        · rw [← heq, Real.zero_rpow hp0.ne', mul_zero]
        · rw [show (g (v n z.1) - g (v n z.2)) ^ p =
              (g (v n z.1) - g (v n z.2)) ^ (p - 1) * (g (v n z.1) - g (v n z.2)) by
            rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hgn_nn
            (by simpa using hg_lip_le (v n z.1) (v n z.2) hba) hp1.le) hgn_nn
      have hgs_bd : (gagliardoSeminorm p s Set.univ (fun x ↦ g (v n x))) ^ p ≤
          ∫ x in Ω, ({y : E | h < |u y|}).indicator (fun y ↦ |f y|) x ∂volume := by
        rw [← integral_fracPLaplaceIntegrand_self hp (memWspZero_aemeasurable (hgn_wsp n))
          (hgn_wsp n).memWsp_univ.gagliardoEnergy_ne_top]
        refine (integral_mono (integrable_fracPLaplaceIntegrand_wsp hp (hgn_wsp n) (hgn_wsp n))
          (integrable_fracPLaplaceIntegrand_wsp hp (hv_sol n).memWspZero (hgn_wsp n)) hpt).trans ?_
        rw [(hv_sol n).integral_eq (hgn_wsp n), ← (hv_sol n).setIntegral_eq (hgn_wsp n)]
        exact hgn_tail n
      rw [gagliardoSeminorm_def, ← Real.rpow_mul ENNReal.toReal_nonneg,
        one_div_mul_cancel hp0.ne', Real.rpow_one] at hgs_bd
      rw [← ENNReal.ofReal_toReal (hgn_wsp n).memWsp_univ.gagliardoEnergy_ne_top]
      exact ENNReal.ofReal_le_ofReal hgs_bd
    have hFatou := gagliardoEnergy_le_of_tendsto_of_le hp0
      (fun n ↦ memWspZero_aemeasurable (hgn_wsp n))
      (hg_lip.continuous.measurable.comp hu_meas).aemeasurable (fun z ↦ by
        simp only [fracPDiffQuot_def]
        exact (((hg_lip.continuous.continuousAt.tendsto.comp (hv_tend z.1)).sub
          (hg_lip.continuous.continuousAt.tendsto.comp (hv_tend z.2)))).div_const _) hgn_energy
    rw [funext fun x ↦ hshell_eq h (u x) hh (hu_nn x), gagliardoSeminorm_def]
    refine Real.rpow_le_rpow ENNReal.toReal_nonneg ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
      hFatou).trans_eq (ENNReal.toReal_ofReal (setIntegral_nonneg hΩ fun _ _ ↦
        indicator_nonneg (fun _ _ ↦ abs_nonneg _) _))) (one_div_pos.mpr hp0).le
  have hc0 := (Real.continuous_rpow_const (one_div_pos.mpr hp0).le).tendsto 0
  rw [Real.zero_rpow (one_div_pos.mpr hp0).ne'] at hc0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hc0.comp hI_tend)
    (Eventually.of_forall fun _ ↦ gagliardoSeminorm_nonneg _ _ _ _)
    ((eventually_ge_atTop (0 : ℝ)).mono hgs_le)

private lemma abs_setIntegral_compl_lt_le_levelJump {p s B M K' : ℝ} (hp : 1 < p) {Ω : Set E}
    (hC_meas : MeasurableSet (nonlocalComplement Ω)) {φ : E → ℝ} {S : ℝ → ℝ}
    (hS_zero : ∀ t, M < |t| → S t = 0) (hMK : M + 1 ≤ K' - 1) (_hK0 : 0 ≤ K' - 1)
    {y : E → ℝ} (hy_m : Measurable y) (hy_nn : ∀ x, 0 ≤ y x)
    (hwy_bd : ∀ x, |S (y x) * φ x| ≤ B) (_hB : 0 ≤ B)
    (hKy_int : IntegrableOn (fun z : E × E ↦ |y z.1 - y z.2| ^ (p - 1) /
        ‖z.1 - z.2‖ ^ ((finrank ℝ E : ℝ) + p * s))
      {z ∈ nonlocalComplement Ω | (y z.1, y z.2) ∈ levelJumpRegion (K' - 1)}
      (volume.prod volume)) :
    |∫ z in nonlocalComplement Ω \ {z ∈ nonlocalComplement Ω | max (y z.1) (y z.2) < K'},
        fracPLaplaceIntegrand p s y (fun x ↦ S (y x) * φ x) z ∂(volume.prod volume)| ≤
      2 * B * ∫ z in {z ∈ nonlocalComplement Ω | (y z.1, y z.2) ∈ levelJumpRegion (K' - 1)},
        |y z.1 - y z.2| ^ (p - 1) / ‖z.1 - z.2‖ ^ ((finrank ℝ E : ℝ) + p * s)
          ∂(volume.prod volume) := by
  let C := nonlocalComplement Ω; let G := {z ∈ C | max (y z.1) (y z.2) < K'}
  let R := {z ∈ C | (y z.1, y z.2) ∈ levelJumpRegion (K' - 1)}
  have hG_meas : MeasurableSet G := hC_meas.inter
    (((hy_m.comp measurable_fst).max (hy_m.comp measurable_snd)) isOpen_Iio.measurableSet)
  have hR_meas : MeasurableSet R := hC_meas.inter ((measurableSet_levelJumpRegion _).preimage
    ((hy_m.comp measurable_fst).prodMk (hy_m.comp measurable_snd)))
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((hKy_int.integrable_indicator hR_meas).const_mul (2 * B) |>.integrableOn)
    ((ae_restrict_mem (hC_meas.diff hG_meas)).mono fun z hz ↦ ?_)).trans ?_)
  · dsimp only; by_cases hzR : z ∈ R
    · rw [indicator_of_mem hzR]
      exact abs_fracPLaplaceIntegrand_le_of_abs_le hp (hwy_bd z.1) (hwy_bd z.2)
    · have hmax : K' ≤ max (y z.1) (y z.2) := not_lt.mp fun h ↦ hz.2 ⟨hz.1, h⟩
      have hmin : M < min (y z.1) (y z.2) := by_contra fun hle ↦ hzR ⟨hz.1, by
        rw [mem_levelJumpRegion, abs_of_nonneg (hy_nn z.1), abs_of_nonneg (hy_nn z.2)]
        exact ⟨by linarith, (not_lt.mp hle).trans (by linarith)⟩⟩
      rw [fracPLaplaceIntegrand_def, show S (y z.1) * φ z.1 = 0 by
          simp [hS_zero _ (by
            rw [abs_of_nonneg (hy_nn z.1)]; exact hmin.trans_le (min_le_left _ _))],
        show S (y z.2) * φ z.2 = 0 by
          simp [hS_zero _ (by
            rw [abs_of_nonneg (hy_nn z.2)]; exact hmin.trans_le (min_le_right _ _))],
        sub_zero, mul_zero, zero_div, norm_zero]
      exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ by positivity) _)
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral (hKy_int.integrable_indicator hR_meas)
        (Eventually.of_forall fun _ ↦ indicator_nonneg (fun _ _ ↦ by positivity) _))
      (by positivity)).trans_eq (by rw [integral_indicator hR_meas])

private lemma renormalized_pairing_eq [Nontrivial E] {p s : ℝ} (hp : 1 < p) (hs0 : 0 < s)
    (hs1 : s < 1) {Ω : Set E} (hΩ : IsSmoothOpenDomain Ω) {f : E → ℝ} (hf : IntegrableOn f Ω volume)
    {fₙ : ℕ → E → ℝ} (hfₙ_int : ∀ n, IntegrableOn (fₙ n) Ω volume)
    (hfₙ_nn : ∀ n, 0 ≤ᵐ[volume.restrict Ω] fₙ n) (hfₙ_le : ∀ n, fₙ n ≤ᵐ[volume.restrict Ω] f)
    (hfₙ_tend : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n ↦ fₙ n x) atTop (𝓝 (f x)))
    {v : ℕ → E → ℝ} (hv_sol : ∀ n, IsWeakFracPLaplaceSol p s Ω (fₙ n) (v n))
    (hv_meas : ∀ n, Measurable (v n)) (hv_nn : ∀ n x, 0 ≤ v n x) {u : E → ℝ}
    (hu_meas : Measurable u) (hu_nn : ∀ x, 0 ≤ u x) (hvu : ∀ n x, v n x ≤ u x)
    (hv_tend : ∀ x, Tendsto (fun n ↦ v n x) atTop (𝓝 (u x)))
    (hu_trunc : ∀ k : ℝ, 0 < k → MemWspZero p s Ω (fun x ↦ PDE.symmTrunc k (u x)))
    (hu_jump_int : ∀ h : ℝ, 0 ≤ h → IntegrableOn (fun z : E × E ↦ |u z.1 - u z.2| ^ (p - 1) /
        ‖z.1 - z.2‖ ^ ((finrank ℝ E : ℝ) + p * s))
      {z ∈ nonlocalComplement Ω | (u z.1, u z.2) ∈ levelJumpRegion h} (volume.prod volume))
    (hu_jump_tend : Tendsto (fun h : ℝ ↦ ∫ z in {z ∈ nonlocalComplement Ω |
        (u z.1, u z.2) ∈ levelJumpRegion h}, |u z.1 - u z.2| ^ (p - 1) /
          ‖z.1 - z.2‖ ^ ((finrank ℝ E : ℝ) + p * s) ∂(volume.prod volume)) atTop (𝓝 0))
    {φ : E → ℝ} (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ Ω) {S : ℝ → ℝ} (hS_cpt : HasCompactSupport S) {L : ℝ≥0}
    (hS_lip : LipschitzWith L S) :
    IntegrableOn (fracPLaplaceIntegrand p s u (fun x ↦ S (u x) * φ x))
        (nonlocalComplement Ω) (volume.prod volume) ∧
      IntegrableOn (fun x ↦ f x * (S (u x) * φ x)) Ω volume ∧
      ∫ z in nonlocalComplement Ω,
          fracPLaplaceIntegrand p s u (fun x ↦ S (u x) * φ x) z ∂(volume.prod volume) =
        ∫ x in Ω, f x * (S (u x) * φ x) ∂volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let μ₂ : Measure (E × E) := volume.prod volume; let C : Set (E × E) := nonlocalComplement Ω
  have hC_meas := measurableSet_nonlocalComplement hΩ.measurableSet
  obtain ⟨M₀, hM₀⟩ := hS_cpt.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set M : ℝ := max M₀ 0; have hM : 0 ≤ M := le_max_right M₀ 0
  have hS_zero (t : ℝ) (ht : M < |t|) : S t = 0 := image_eq_zero_of_notMem_tsupport
    fun hm ↦ by linarith [show |t| ≤ M₀ by simpa [Real.norm_eq_abs] using hM₀ hm, le_max_left M₀ 0]
  set B_S : ℝ := |S 0| + (L : ℝ) * M; have hBS : 0 ≤ B_S := by positivity
  have hS_bd (t : ℝ) : |S t| ≤ B_S := by
    rcases le_or_gt |t| M with ht | ht
    · have hd := hS_lip.dist_le_mul t 0; simp only [Real.dist_eq, sub_zero] at hd
      have htri : |S t| ≤ |S t - S 0| + |S 0| := by simpa using abs_add_le (S t - S 0) (S 0)
      linarith [mul_le_mul_of_nonneg_left ht L.coe_nonneg]
    · rw [hS_zero t ht, abs_zero]; exact hBS
  obtain ⟨B_φ₀, hBφ₀⟩ := hφ_cpt.isCompact.bddAbove_image hφ_cd.continuous.norm.continuousOn
  set B_φ : ℝ := max B_φ₀ 0; have hBφ : 0 ≤ B_φ := le_max_right _ _
  have hφ_bd (x : E) : |φ x| ≤ B_φ := by
    by_cases hx : x ∈ tsupport φ
    · exact (hBφ₀ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact hBφ
  have hφ_wsp : MemWspZero p s Ω φ := (memWspZero_iff p s Ω _).mpr
    ⟨memWsp_univ_of_contDiff_hasCompactSupport hp.le hs0 hs1 hφ_cd hφ_cpt,
      (ae_restrict_mem hΩ.measurableSet.compl).mono fun _ hx ↦
        image_eq_zero_of_notMem_tsupport fun hxt ↦ hx (hφ_sub hxt)⟩
  set B : ℝ := B_S * B_φ; have hB : 0 ≤ B := mul_nonneg hBS hBφ
  let w₀ (x : E) : ℝ := S (u x) * φ x; let w (n : ℕ) (x : E) : ℝ := S (v n x) * φ x
  have hw_bd_all (y : E → ℝ) (x : E) : |S (y x) * φ x| ≤ B :=
    (abs_mul _ _).trans_le (mul_le_mul (hS_bd _) (hφ_bd _) (abs_nonneg _) hBS)
  have hw₀_m : Measurable w₀ :=
    (hS_lip.continuous.measurable.comp hu_meas).mul hφ_cd.continuous.measurable
  have hRHS_int : IntegrableOn (fun x ↦ f x * w₀ x) Ω volume := (hf.abs.const_mul B).mono'
    (hf.aestronglyMeasurable.mul hw₀_m.aestronglyMeasurable.restrict)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hw_bd_all u x) (abs_nonneg _))
  obtain ⟨hw₀_wsp, _⟩ := memWspZero_comp_mul_of_symmTrunc_and_bound hp.le hM hBS hBφ hφ_wsp hφ_bd
    hS_lip hS_zero hS_bd hu_meas.aemeasurable (hu_trunc (M + 1) (by positivity))
  have hw_wsp_bd (n) : MemWspZero p s Ω (w n) ∧
      (eLpNorm (fracPDiffQuot p s (w n)) (ENNReal.ofReal p) μ₂).toReal ≤ B_S *
        gagliardoSeminorm p s Set.univ φ + B_φ * (L : ℝ) *
          ((M + 1) * ∫ x in Ω, |f x| ∂volume) ^ (1 / p) :=
    let ⟨hw, he⟩ := memWspZero_comp_mul_of_symmTrunc_and_bound hp.le hM hBS hBφ hφ_wsp hφ_bd
      hS_lip hS_zero hS_bd (hv_meas n).aemeasurable
      (memWspZero_symmTrunc hp0.le (by positivity) (hv_sol n).memWspZero)
    ⟨hw, he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (gagliardoSeminorm_symmTrunc_le_of_nonneg_le hp (by positivity) (hfₙ_int n) hf (hfₙ_nn n)
        (hfₙ_le n) (hv_sol n)) (by positivity)))⟩
  have hLHS_int : IntegrableOn (fracPLaplaceIntegrand p s u w₀) C μ₂ := by
    let R₂ := {z ∈ C | (u z.1, u z.2) ∈ levelJumpRegion M}
    let R₁ := {z ∈ C | max |u z.1| |u z.2| < M + 1}
    have hR₂_m : MeasurableSet R₂ := hC_meas.inter ((measurableSet_levelJumpRegion M).preimage
      ((hu_meas.comp measurable_fst).prodMk (hu_meas.comp measurable_snd)))
    have hR₁_m : MeasurableSet R₁ := hC_meas.inter (((hu_meas.comp measurable_fst).norm.max
      (hu_meas.comp measurable_snd).norm) isOpen_Iio.measurableSet)
    have hR₂_int : IntegrableOn (fracPLaplaceIntegrand p s u w₀) R₂ μ₂ :=
      ((hu_jump_int M hM).const_mul (2 * B)).mono' (aestronglyMeasurable_fracPLaplaceIntegrand hp s
        hu_meas.aemeasurable hw₀_m.aemeasurable).restrict (Eventually.of_forall fun z ↦
          abs_fracPLaplaceIntegrand_le_of_abs_le hp (hw_bd_all u z.1) (hw_bd_all u z.2))
    have hR₁_int : IntegrableOn (fracPLaplaceIntegrand p s u w₀) R₁ μ₂ :=
      (integrable_fracPLaplaceIntegrand_wsp hp (hu_trunc (M + 1) (by positivity))
        hw₀_wsp).integrableOn.congr ((ae_restrict_mem hR₁_m).mono fun z hz ↦ by
          simp [fracPLaplaceIntegrand_def, w₀, PDE.symmTrunc_eq_self ((le_max_left _ _).trans_lt
            hz.2).le, PDE.symmTrunc_eq_self ((le_max_right _ _).trans_lt hz.2).le])
    have hR₁₂ : (R₁ ∪ R₂).indicator (fracPLaplaceIntegrand p s u w₀) =
        C.indicator (fracPLaplaceIntegrand p s u w₀) := funext fun z ↦ by
      by_cases hz : z ∈ R₁ ∪ R₂
      · rw [indicator_of_mem hz, indicator_of_mem (by rcases hz with h | h <;> exact h.1)]
      · rw [indicator_of_notMem hz]; by_cases hzC : z ∈ C
        · rw [indicator_of_mem hzC]; rw [mem_union, not_or] at hz
          have hm : M < min |u z.1| |u z.2| := by_contra fun hle ↦ hz.2 ⟨hzC,
            mem_levelJumpRegion.mpr ⟨not_lt.mp fun h ↦ hz.1 ⟨hzC, h⟩, not_lt.mp hle⟩⟩
          simp [fracPLaplaceIntegrand_def, w₀, hS_zero _ (hm.trans_le (min_le_left _ _)),
            hS_zero _ (hm.trans_le (min_le_right _ _))]
        · rw [indicator_of_notMem hzC]
    exact (integrable_indicator_iff hC_meas).mp
      (hR₁₂ ▸ (hR₁_int.union hR₂_int).integrable_indicator (hR₁_m.union hR₂_m))
  refine ⟨hLHS_int, hRHS_int, eq_of_forall_dist_le fun ε hε ↦ ?_⟩; rw [Real.dist_eq]
  have hRHS_tend : Tendsto (fun n ↦ ∫ x in Ω, fₙ n x * w n x ∂volume) atTop
      (𝓝 (∫ x in Ω, f x * w₀ x ∂volume)) := tendsto_integral_of_dominated_convergence
    (fun x ↦ B * |f x|) (fun n ↦ ((hv_sol n).integrableOn (hw_wsp_bd n).1).aestronglyMeasurable)
    (hf.abs.const_mul B) (fun n ↦ (hfₙ_nn n).mp ((hfₙ_le n).mono fun x hle hnn ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, mul_comm B]
      exact mul_le_mul (hle.trans (le_abs_self _)) (hw_bd_all (v n) x)
        (abs_nonneg _) (abs_nonneg _)))
    (hfₙ_tend.mono fun _ hfx ↦ hfx.mul
      ((hS_lip.continuous.continuousAt.tendsto.comp (hv_tend _)).mul tendsto_const_nhds))
  obtain ⟨hI_int, hI_tend⟩ := tendsto_setIntegral_indicator_lt_abs hf hu_meas.aemeasurable
  have h2B_mul : (2 * B) * (ε / (5 * (2 * B + 1))) ≤ ε / 5 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hsum_tend := hu_jump_tend.add hI_tend; rw [add_zero] at hsum_tend
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hsum_tend.eventually
    (gt_mem_nhds (by positivity : 0 < ε / (5 * (2 * B + 1)))))
  obtain ⟨K', hK'_mem, hK'_null⟩ :=
    exists_mem_Icc_measure_preimage_eq_zero hu_meas (max (M + 2) (K₀ + 1))
  have hK'_M : M + 1 ≤ K' - 1 := by linarith [le_max_left (M + 2) (K₀ + 1), hK'_mem.1]
  have hK'_pos : 0 < K' := by linarith
  have hK_lt := hK₀ (K' - 1) (by linarith [le_max_right (M + 2) (K₀ + 1), hK'_mem.1])
  have hK1_lt : ∫ z in {z ∈ C | (u z.1, u z.2) ∈ levelJumpRegion (K' - 1)}, |u z.1 - u z.2| ^
      (p - 1) / ‖z.1 - z.2‖ ^ ((finrank ℝ E : ℝ) + p * s) ∂μ₂ < ε / (5 * (2 * B + 1)) :=
    (le_add_of_nonneg_right (setIntegral_nonneg hΩ.measurableSet fun _ _ ↦
      indicator_nonneg (fun _ _ ↦ abs_nonneg _) _)).trans_lt hK_lt
  have hK2_lt : ∫ x in Ω, ({y : E | K' - 1 < |u y|}).indicator (fun y ↦ |f y|) x ∂volume <
      ε / (5 * (2 * B + 1)) :=
    (le_add_of_nonneg_left (setIntegral_nonneg (hC_meas.inter ((measurableSet_levelJumpRegion _
      ).preimage ((hu_meas.comp measurable_fst).prodMk (hu_meas.comp measurable_snd))))
      fun _ _ ↦ by positivity)).trans_lt hK_lt
  let G₀ := {z ∈ C | max (u z.1) (u z.2) < K'}
  let G (n : ℕ) := {z ∈ C | max (v n z.1) (v n z.2) < K'}
  have hG₀_m : MeasurableSet G₀ := hC_meas.inter
    (((hu_meas.comp measurable_fst).max (hu_meas.comp measurable_snd)) isOpen_Iio.measurableSet)
  have hG_m (n) : MeasurableSet (G n) := hC_meas.inter ((((hv_meas n).comp measurable_fst).max
    ((hv_meas n).comp measurable_snd)) isOpen_Iio.measurableSet)
  have herr_u : |∫ z in C \ G₀, fracPLaplaceIntegrand p s u w₀ z ∂μ₂| ≤ ε / 5 :=
    ((abs_setIntegral_compl_lt_le_levelJump hp hC_meas hS_zero hK'_M (by linarith) hu_meas hu_nn
      (hw_bd_all u) hB (hu_jump_int (K' - 1) (by linarith))).trans
      (mul_le_mul_of_nonneg_left hK1_lt.le (by positivity))).trans h2B_mul
  have herr_v (n) : |∫ z in C \ G n, fracPLaplaceIntegrand p s (v n) (w n) z ∂μ₂| ≤ ε / 5 := by
    obtain ⟨hRv_int, hRv_le⟩ := integrableOn_and_setIntegral_levelJumpRegion_le hp (hv_sol n)
      (hfₙ_int n) (by linarith : 0 ≤ K' - 1)
    have hAv_m : MeasurableSet {x : E | K' - 1 < |v n x|} :=
      (hv_meas n).norm isOpen_Ioi.measurableSet
    have htail : ∫ x in {x ∈ Ω | K' - 1 < |v n x|}, |fₙ n x| ∂volume ≤
        ∫ x in Ω, ({y : E | K' - 1 < |u y|}).indicator (fun y ↦ |f y|) x ∂volume := by
      change ∫ x in Ω ∩ {x : E | K' - 1 < |v n x|}, |fₙ n x| ∂volume ≤ _
      rw [← setIntegral_indicator hAv_m]
      refine integral_mono_ae ((hfₙ_int n).abs.indicator hAv_m) (hI_int (K' - 1)) ?_
      filter_upwards [hfₙ_nn n, hfₙ_le n] with x hfx_nn hfx_le
      by_cases hx : K' - 1 < |v n x|
      · have hx_u : K' - 1 < |u x| := by
          rw [abs_of_nonneg (hu_nn x)]; rw [abs_of_nonneg (hv_nn n x)] at hx
          exact hx.trans_le (hvu n x)
        rw [indicator_of_mem hx, indicator_of_mem hx_u, abs_of_nonneg hfx_nn]
        exact hfx_le.trans (le_abs_self _)
      · rw [indicator_of_notMem hx]; exact indicator_nonneg (fun _ _ ↦ abs_nonneg _) x
    exact ((abs_setIntegral_compl_lt_le_levelJump hp hC_meas hS_zero hK'_M (by linarith)
      (hv_meas n) (hv_nn n) (hw_bd_all (v n)) hB hRv_int).trans
      (mul_le_mul_of_nonneg_left (hRv_le.trans htail) (by positivity))).trans
      ((mul_le_mul_of_nonneg_left hK2_lt.le (by positivity)).trans h2B_mul)
  let uT (n : ℕ) (x : E) : ℝ := PDE.symmTrunc K' (v n x)
  let uT₀ (x : E) := PDE.symmTrunc K' (u x)
  let D (n : ℕ) := fracPDiffQuot p s (uT n); let D₀ := fracPDiffQuot p s uT₀
  let gₙ (n : ℕ) (z : E × E) : ℝ := PDE.porosityPhi (p - 1) (D n z)
  let g₀ (z : E × E) : ℝ := PDE.porosityPhi (p - 1) (D₀ z)
  let Fₙ (n : ℕ) := (G n).indicator (fracPDiffQuot p s (w n))
  let F₀ := G₀.indicator (fracPDiffQuot p s w₀)
  have huT_wsp (n) := memWspZero_symmTrunc hp0.le hK'_pos.le (hv_sol n).memWspZero
  have hD_lp (n) := memLp_fracPDiffQuot_wsp hp0 (huT_wsp n)
  have hD₀_lp := memLp_fracPDiffQuot_wsp hp0 (hu_trunc K' hK'_pos)
  set q' : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q' := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have _ := hpq.symm.ennrealOfReal
  have hgₙ_lp (n) : MemLp (gₙ n) (ENNReal.ofReal q') μ₂ :=
    (memLp_porosityPhi_conjExponent' hp (hD_lp n)).1
  have hg₀_lp : MemLp g₀ (ENNReal.ofReal q') μ₂ :=
    (memLp_porosityPhi_conjExponent' hp hD₀_lp).1
  set M_w : ℝ := B_S * gagliardoSeminorm p s Set.univ φ +
    B_φ * (L : ℝ) * ((M + 1) * ∫ x in Ω, |f x| ∂volume) ^ (1 / p)
  have hFn_lp (n) : MemLp (Fₙ n) (ENNReal.ofReal p) μ₂ :=
    (memLp_fracPDiffQuot_wsp hp0 (hw_wsp_bd n).1).indicator (hG_m n).nullMeasurableSet
  have hFn_bd (n) : (eLpNorm (Fₙ n) (ENNReal.ofReal p) μ₂).toReal ≤ M_w :=
    (ENNReal.toReal_mono (memLp_fracPDiffQuot_wsp hp0 (hw_wsp_bd n).1).eLpNorm_lt_top.ne
      (eLpNorm_indicator_le _ (hG_m n).nullMeasurableSet)).trans (hw_wsp_bd n).2
  have hF₀_lp : MemLp F₀ (ENNReal.ofReal p) μ₂ :=
    (memLp_fracPDiffQuot_wsp hp0 hw₀_wsp).indicator hG₀_m.nullMeasurableSet
  have hD_sub_tend : Tendsto (fun n ↦ eLpNorm (D n - D₀) (ENNReal.ofReal p) μ₂) atTop (𝓝 0) := by
    have heq (n) : eLpNorm (D n - D₀) (ENNReal.ofReal p) μ₂ =
        ENNReal.ofReal (gagliardoSeminorm p s Set.univ (fun x ↦ uT n x - uT₀ x)) := by
      let wdiff : E → ℝ := fun x ↦ uT n x - uT₀ x
      have hdiff : MemWspZero p s Ω wdiff := (huT_wsp n).sub hp.le (hu_trunc K' hK'_pos)
      rw [show D n - D₀ = fracPDiffQuot p s wdiff from
          funext fun z ↦ (fracPDiffQuot_sub p s (uT n) uT₀ z).symm,
        ← ENNReal.ofReal_toReal (memLp_fracPDiffQuot_wsp hp0 hdiff).eLpNorm_lt_top.ne,
        eLpNorm_fracPDiffQuot_toReal hp0 s (memWspZero_aemeasurable hdiff)]
    simp_rw [heq]; simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (tendsto_gagliardoSeminorm_symmTrunc_sub_zero hp hf hfₙ_int hfₙ_nn hfₙ_le hv_sol hv_nn
        (fun n ↦ Eventually.of_forall (hvu n)) (Eventually.of_forall hv_tend)
        hK'_pos (hu_trunc K' hK'_pos))
  have hg_sub_tend : Tendsto (fun n ↦ eLpNorm (gₙ n - g₀) (ENNReal.ofReal q') μ₂) atTop (𝓝 0) := by
    have hg_norm_r : Tendsto (fun n ↦ (eLpNorm (gₙ n) (ENNReal.ofReal q') μ₂).toReal) atTop
        (𝓝 (eLpNorm g₀ (ENNReal.ofReal q') μ₂).toReal) := by
      rw [show (fun n ↦ (eLpNorm (gₙ n) (ENNReal.ofReal q') μ₂).toReal) =
          fun n ↦ (eLpNorm (D n) (ENNReal.ofReal p) μ₂).toReal ^ (p - 1) from
          funext fun n ↦ (memLp_porosityPhi_conjExponent' hp (hD_lp n)).2,
        (memLp_porosityPhi_conjExponent' hp hD₀_lp).2]
      exact ((Real.continuous_rpow_const (sub_pos.mpr hp).le).tendsto _).comp
        ((ENNReal.tendsto_toReal hD₀_lp.eLpNorm_lt_top.ne).comp
          (tendsto_eLpNorm_of_tendsto_eLpNorm_sub (ENNReal.ofReal_pos.mpr hp0).ne'
            ENNReal.ofReal_ne_top hD_lp hD₀_lp hD_sub_tend))
    have hg_norm := (ENNReal.tendsto_ofReal hg_norm_r).congr'
      (Eventually.of_forall fun n ↦ ENNReal.ofReal_toReal (hgₙ_lp n).eLpNorm_lt_top.ne)
    rw [ENNReal.ofReal_toReal hg₀_lp.eLpNorm_lt_top.ne] at hg_norm
    exact (tendsto_eLpNorm_sub_iff_of_ae (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
      ENNReal.ofReal_ne_top hgₙ_lp hg₀_lp (Eventually.of_forall fun z ↦
        (PDE.continuous_porosityPhi (sub_pos.mpr hp)).continuousAt.tendsto.comp (by
          simp only [D, D₀, uT, uT₀, fracPDiffQuot_def]
          exact (((PDE.continuous_symmTrunc K').continuousAt.tendsto.comp (hv_tend z.1)).sub
            ((PDE.continuous_symmTrunc K').continuousAt.tendsto.comp
              (hv_tend z.2))).div_const _))).mpr hg_norm
  have hT1_tend : Tendsto (fun n ↦ ∫ z, (gₙ n z - g₀ z) * Fₙ n z ∂μ₂) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds
      (by simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hg_sub_tend).mul_const M_w)
      (fun _ ↦ norm_nonneg _) fun n ↦ by
        rw [sub_zero]; exact (norm_integral_mul_le_eLpNorm hpq.symm ((hgₙ_lp n).sub hg₀_lp)
          (hFn_lp n)).trans (mul_le_mul_of_nonneg_left (hFn_bd n) ENNReal.toReal_nonneg))
  have hF_ae : ∀ᵐ z ∂μ₂, Tendsto (fun n ↦ Fₙ n z) atTop (𝓝 (F₀ z)) := by
    have hne : ∀ᵐ x ∂volume, u x ≠ K' := compl_mem_ae_iff.mpr hK'_null
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae hne,
      (Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae hne] with z hne1 hne2
    by_cases hzG₀ : z ∈ G₀
    · have hFn_eq (n) : Fₙ n z = fracPDiffQuot p s (w n) z := indicator_of_mem (s := G n)
        ⟨hzG₀.1, (max_le_max (hvu n z.1) (hvu n z.2)).trans_lt hzG₀.2⟩ (fracPDiffQuot p s (w n))
      simp only [hFn_eq, show F₀ z = fracPDiffQuot p s w₀ z from indicator_of_mem hzG₀ _,
        fracPDiffQuot_def, w, w₀]
      exact Tendsto.div_const
        (((hS_lip.continuous.continuousAt.tendsto.comp (hv_tend z.1)).mul tendsto_const_nhds).sub
          ((hS_lip.continuous.continuousAt.tendsto.comp (hv_tend z.2)).mul tendsto_const_nhds)) _
    · rw [show F₀ z = 0 from indicator_of_notMem hzG₀ _]
      by_cases hzC : z ∈ C
      · have hmax_gt : K' < max (u z.1) (u z.2) := lt_of_le_of_ne
          (not_lt.mp fun h ↦ hzG₀ ⟨hzC, h⟩) fun heq ↦ by
            rcases max_choice (u z.1) (u z.2) with hm | hm <;>
              [exact hne1 (hm ▸ heq.symm); exact hne2 (hm ▸ heq.symm)]
        exact tendsto_const_nhds.congr' (((((hv_tend z.1).max (hv_tend z.2)).eventually
          (lt_mem_nhds hmax_gt)).mono fun n hn ↦
            (indicator_of_notMem (fun hgn : z ∈ G n ↦ not_le_of_gt hn hgn.2.le) _).symm))
      · simp only [Fₙ, indicator_of_notMem (fun h : z ∈ G _ ↦ hzC h.1), tendsto_const_nhds]
  have hT2_tend := tendsto_integral_mul_sub_zero_of_ae_of_eLpNorm_le hp hpq hg₀_lp hFn_lp
    hFn_bd hF₀_lp hF_ae
  have hG_int_eq (y : E → ℝ) (hy_nn : ∀ x, 0 ≤ y x) (Gy : Set (E × E))
      (hGy_m : MeasurableSet Gy) (hGy_sub : ∀ z ∈ Gy, max (y z.1) (y z.2) < K') :
      ∫ z in Gy, fracPLaplaceIntegrand p s y (fun x ↦ S (y x) * φ x) z ∂μ₂ =
        ∫ z, PDE.porosityPhi (p - 1) (fracPDiffQuot p s (fun x ↦ PDE.symmTrunc K' (y x)) z) *
          Gy.indicator (fracPDiffQuot p s (fun x ↦ S (y x) * φ x)) z ∂μ₂ := by
    rw [← integral_indicator hGy_m]; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only; by_cases hz : z ∈ Gy
    · rw [indicator_of_mem hz, indicator_of_mem hz,
        fracPLaplaceIntegrand_eq_porosityPhi_fracPDiffQuot hp s y _ z]
      congr 2; simp only [fracPDiffQuot_def]
      rw [PDE.symmTrunc_eq_self (by
            rw [abs_of_nonneg (hy_nn z.1)]; exact ((le_max_left _ _).trans_lt (hGy_sub z hz)).le),
        PDE.symmTrunc_eq_self (by
          rw [abs_of_nonneg (hy_nn z.2)]; exact ((le_max_right _ _).trans_lt (hGy_sub z hz)).le)]
    · simp [indicator_of_notMem hz]
  have hG_diff_tend : Tendsto (fun n ↦ ∫ z in G n, fracPLaplaceIntegrand p s (v n) (w n) z ∂μ₂ -
      ∫ z in G₀, fracPLaplaceIntegrand p s u w₀ z ∂μ₂) atTop (𝓝 0) := by
    have hsplit (n) : ∫ z, gₙ n z * Fₙ n z ∂μ₂ - ∫ z, g₀ z * F₀ z ∂μ₂ =
        ∫ z, (gₙ n z - g₀ z) * Fₙ n z ∂μ₂ + ∫ z, g₀ z * (Fₙ n z - F₀ z) ∂μ₂ := by
      have hI1 : Integrable (fun z ↦ (gₙ n z - g₀ z) * Fₙ n z) μ₂ :=
        ((hgₙ_lp n).sub hg₀_lp).integrable_mul (hFn_lp n)
      have hI2 : Integrable (fun z ↦ g₀ z * (Fₙ n z - F₀ z)) μ₂ :=
        hg₀_lp.integrable_mul ((hFn_lp n).sub hF₀_lp)
      have hI3 : Integrable (fun z ↦ gₙ n z * Fₙ n z) μ₂ := (hgₙ_lp n).integrable_mul (hFn_lp n)
      have hI4 : Integrable (fun z ↦ g₀ z * F₀ z) μ₂ := hg₀_lp.integrable_mul hF₀_lp
      rw [← integral_add hI1 hI2, ← integral_sub hI3 hI4]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    dsimp only [w, w₀]; dsimp only [gₙ, g₀, Fₙ, F₀, D, D₀, uT, uT₀, w, w₀] at hsplit
    simp_rw [fun n ↦ hG_int_eq (v n) (hv_nn n) (G n) (hG_m n) (fun _ h ↦ h.2),
      hG_int_eq u hu_nn G₀ hG₀_m (fun _ h ↦ h.2), hsplit]
    simpa only [add_zero] using hT1_tend.add hT2_tend
  obtain ⟨N, h1, h2⟩ := ((hG_diff_tend.eventually (Metric.ball_mem_nhds 0
    (by positivity : 0 < ε / 5))).and (hRHS_tend.eventually
      (Metric.ball_mem_nhds (∫ x in Ω, f x * w₀ x ∂volume) (by positivity : 0 < ε / 5)))).exists
  rw [Real.dist_eq, sub_zero] at h1; rw [Real.dist_eq] at h2
  have hsplit_set : ∀ {F : E × E → ℝ} {S : Set (E × E)}, S ⊆ C → MeasurableSet S →
      IntegrableOn F C μ₂ → ∫ z in C, F z ∂μ₂ = ∫ z in S, F z ∂μ₂ + ∫ z in C \ S, F z ∂μ₂ :=
    fun hsub hSm hFi ↦ by rw [← setIntegral_union disjoint_sdiff_self_right (hC_meas.diff hSm)
      (hFi.mono_set hsub) (hFi.mono_set Set.sdiff_subset), Set.union_sdiff_cancel hsub]
  have hweq : ∫ z in C, fracPLaplaceIntegrand p s (v N) (w N) z ∂μ₂ =
      ∫ x in Ω, fₙ N x * w N x ∂volume := (hv_sol N).setIntegral_eq (hw_wsp_bd N).1
  change |∫ z in C, fracPLaplaceIntegrand p s u w₀ z ∂μ₂ - ∫ x in Ω, f x * w₀ x ∂volume| ≤ ε
  rw [hsplit_set (S := G₀) (fun _ h ↦ h.1) hG₀_m hLHS_int]
  rw [hsplit_set (S := G N) (fun _ h ↦ h.1) (hG_m N) ((integrable_fracPLaplaceIntegrand_wsp hp
    (hv_sol N).memWspZero (hw_wsp_bd N).1).integrableOn (s := C))] at hweq
  have hd_u := herr_u; have hd_v := herr_v N
  exact abs_le.mpr
    ⟨by linarith [(abs_le.mp hd_u).1, (abs_le.mp hd_v).2, (abs_lt.mp h1).2, (abs_lt.mp h2).1],
     by linarith [(abs_le.mp hd_u).2, (abs_le.mp hd_v).1, (abs_lt.mp h1).1, (abs_lt.mp h2).2]⟩

/-- **Existence of Nonnegative Renormalized Solutions for `L¹(Ω)` Data.**
On a bounded smooth domain `Ω ⊆ E` (`[Nontrivial E]`, `1 < p < ∞`, `0 < s < 1`) with
`0 ≤ f ∈ L¹(Ω)`, there exists a measurable function `u : E → ℝ` satisfying `0 ≤ u` everywhere,
`u = 0` on `Ωᶜ`, and `IsRenormalizedFracPLaplaceSol p s Ω f u`. -/
theorem exists_isRenormalizedFracPLaplaceSol_nonneg [Nontrivial E]
    {p s : ℝ} (hp : 1 < p) (hs0 : 0 < s) (hs1 : s < 1) {Ω : Set E}
    (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω) {f : E → ℝ}
    (hf_int : IntegrableOn f Ω volume) (hf_nn : 0 ≤ᵐ[volume.restrict Ω] f) :
    ∃ u : E → ℝ, Measurable u ∧ (∀ x, 0 ≤ u x) ∧ (∀ x ∈ Ωᶜ, u x = 0) ∧
      IsRenormalizedFracPLaplaceSol p s Ω f u := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let fₙ (n : ℕ) (x : E) : ℝ := min (max (f x) 0) n
  have hfₙ_aesm (n) : AEStronglyMeasurable (fₙ n) (volume.restrict Ω) :=
    ((continuous_id.max continuous_const).min continuous_const).comp_aestronglyMeasurable
      hf_int.aestronglyMeasurable
  have hfₙ_nn (n) : 0 ≤ᵐ[volume.restrict Ω] fₙ n :=
    Eventually.of_forall fun _ ↦ le_min (le_max_right _ _) (Nat.cast_nonneg n)
  have hfₙ_le (n) : fₙ n ≤ᵐ[volume.restrict Ω] f :=
    hf_nn.mono fun _ hx ↦ (min_le_left _ _).trans_eq (max_eq_left hx)
  have hfₙ_int (n) : IntegrableOn (fₙ n) Ω volume := hf_int.abs.mono' (hfₙ_aesm n)
    ((hfₙ_le n).mono fun _ h ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (le_max_right _ _) (Nat.cast_nonneg _))]
      exact h.trans (le_abs_self _))
  have hfₙ_tend : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n ↦ fₙ n x) atTop (𝓝 (f x)) :=
    hf_nn.mono fun x hx ↦ let ⟨N, hN⟩ := exists_nat_ge (f x); tendsto_atTop_of_eventually_const
      (i₀ := N) fun n hn ↦ by
        simp [fₙ, max_eq_left (show (0 : ℝ) ≤ f x from hx),
          min_eq_left (hN.trans (Nat.cast_le.mpr hn))]
  choose v₀ hv₀_meas hv₀_compl hv₀_sol using fun n : ℕ ↦ exists_isWeakFracPLaplaceSol hp hs0
    hΩ.measurableSet hb (memLp_top_of_bound (hfₙ_aesm n) n (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (le_max_right _ _) (Nat.cast_nonneg _))]
      exact min_le_right _ _))
  have hv₀_nn (n) := ae_nonneg_of_isWeakFracPLaplaceSol hp hs0 hb (hv₀_sol n) (hfₙ_nn n)
  have hv₀_mono (n) := ae_le_of_isWeakFracPLaplaceSol hp hs0 hb (hv₀_sol n) (hv₀_sol (n + 1))
    (Eventually.of_forall fun _ ↦ min_le_min le_rfl (Nat.cast_le.mpr (Nat.le_succ n)))
  set C₀ : ℝ := fracPoincareConst p s Ω ^ p * ∫ x in Ω, |f x| ∂volume
  let S (n k : ℕ) : Set E := {x ∈ Ω | (k : ℝ) ≤ v₀ n x}
  have hS_vol (n k : ℕ) (hk : 1 ≤ k) :
      (volume : Measure E) (S n k) ≤ ENNReal.ofReal (C₀ / (k : ℝ) ^ (p - 1)) := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hwₙk := memWspZero_symmTrunc hp0.le hk_pos.le (hv₀_sol n).memWspZero
    have hw_int := integrable_abs_rpow_of_memLp hp0
      (by simpa [Measure.restrict_univ] using hwₙk.memWsp_univ.memLp)
    have hSnk_lt : (volume : Measure E) (S n k) < ⊤ :=
      (measure_mono (fun _ (h : _ ∈ S n k) ↦ h.1)).trans_lt hb.measure_lt_top
    have h1 : (k : ℝ) ^ p * (volume : Measure E).real (S n k) ≤
        ∫ x in Ω, |PDE.symmTrunc k (v₀ n x)| ^ p ∂volume := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      exact (setIntegral_mono_on (integrableOn_const (hs := hSnk_lt.ne)) hw_int.integrableOn
        (hΩ.measurableSet.inter ((hv₀_meas n) measurableSet_Ici)) fun _ hx ↦ by
          rw [PDE.symmTrunc_of_le hk_pos.le hx.2, abs_of_pos hk_pos]).trans
        (setIntegral_mono_set hw_int.integrableOn (Eventually.of_forall fun _ ↦ by positivity)
          (show S n k ⊆ Ω from fun _ h ↦ h.1).eventuallySubset)
    have h2 : (k : ℝ) ^ p * (volume : Measure E).real (S n k) ≤ C₀ * (k : ℝ) := h1.trans
      ((integral_abs_rpow_le_gagliardoSeminorm_rpow_of_memWspZero hb hp.le hs0 hwₙk).trans
        ((mul_le_mul_of_nonneg_left
          ((gagliardoSeminorm_rpow_symmTrunc_le_of_isWeakFracPLaplaceSol hp
            (hv₀_sol n) (hfₙ_int n) hk_pos).trans (mul_le_mul_of_nonneg_left
              (setIntegral_abs_le_of_nonneg_le (hfₙ_int n) hf_int (hfₙ_nn n) (hfₙ_le n))
              hk_pos.le)) (Real.rpow_nonneg (fracPoincareConst_pos p s Ω).le _)).trans_eq
          (by ring)))
    rw [← ofReal_measureReal hSnk_lt.ne]
    exact ENNReal.ofReal_le_ofReal (((le_div_iff₀' (Real.rpow_pos_of_pos hk_pos p)).mpr h2).trans_eq
      (by rw [show (k : ℝ) ^ p = (k : ℝ) ^ (p - 1) * (k : ℝ) by
        rw [← Real.rpow_add_one hk_pos.ne', sub_add_cancel], mul_div_mul_right _ _ hk_pos.ne']))
  let N_bad := (⋃ n : ℕ, {x : E | v₀ n x < 0}) ∪ (⋃ n : ℕ, {x : E | v₀ (n + 1) x < v₀ n x})
  have hN_bad_null : (volume : Measure E) N_bad = 0 := measure_union_null
    (measure_iUnion_null fun n ↦ by simpa only [Pi.zero_apply, not_le] using ae_iff.mp (hv₀_nn n))
    (measure_iUnion_null fun n ↦ by simpa only [not_le] using ae_iff.mp (hv₀_mono n))
  have hv₀_mono_pt (x) (hx : x ∉ N_bad) : Monotone (fun n ↦ v₀ n x) :=
    monotone_nat_of_le_succ fun n ↦ not_lt.mp fun h ↦ hx (Or.inr (mem_iUnion.mpr ⟨n, h⟩))
  let U (k : ℕ) : Set E := ⋃ n : ℕ, S n k \ N_bad
  have hU_vol (k : ℕ) (hk : 1 ≤ k) :
      (volume : Measure E) (U k) ≤ ENNReal.ofReal (C₀ / (k : ℝ) ^ (p - 1)) := by
    have hUm : Monotone (fun n ↦ S n k \ N_bad) := fun m n hmn x ⟨hxS, hxN⟩ ↦
      ⟨⟨hxS.1, hxS.2.trans (hv₀_mono_pt x hxN hmn)⟩, hxN⟩
    rw [hUm.measure_iUnion]
    exact iSup_le fun n ↦ (measure_mono Set.sdiff_subset).trans (hS_vol n k hk)
  have hB_inf_null : (volume : Measure E) (⋂ k : ℕ, ⋂ (_ : 1 ≤ k), U k) = 0 :=
    nonpos_iff_eq_zero.mp <| le_of_tendsto_of_tendsto tendsto_const_nhds (by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
        ((tendsto_const_nhds (x := C₀)).div_atTop (by
          simpa only [Function.comp_def] using
            (tendsto_rpow_atTop hp1).comp tendsto_natCast_atTop_atTop)))
      (eventually_atTop.mpr ⟨1, fun k hk ↦
        (measure_mono ((iInter_subset _ k).trans (iInter_subset _ hk))).trans (hU_vol k hk)⟩)
  obtain ⟨M₀, hM₀_sub, hM₀_m, hM₀_null⟩ :=
    exists_measurable_superset_of_null (measure_union_null hN_bad_null hB_inf_null)
  let v (n : ℕ) (x : E) : ℝ := if x ∈ M₀ then 0 else v₀ n x
  have hv_meas (n) : Measurable (v n) := Measurable.ite hM₀_m measurable_const (hv₀_meas n)
  have hv_nn (n x) : 0 ≤ v n x := by
    by_cases hx : x ∈ M₀ <;> simp only [v, hx, ↓reduceIte]
    exacts [le_rfl, not_lt.mp fun h ↦ hx (hM₀_sub (Or.inl (Or.inl (mem_iUnion.mpr ⟨n, h⟩))))]
  have hv_mono (x) : Monotone (fun n ↦ v n x) := fun m n hmn ↦ by
    by_cases hx : x ∈ M₀ <;> simp only [v, hx, ↓reduceIte]
    exacts [le_rfl, hv₀_mono_pt x (fun h ↦ hx (hM₀_sub (Or.inl h))) hmn]
  have hv_bdd (x) : BddAbove (Set.range fun n ↦ v n x) := by
    by_cases hx : x ∈ M₀; · exact ⟨0, by rintro _ ⟨n, rfl⟩; simp [v, hx]⟩
    by_cases hxΩ : x ∈ Ω
    · obtain ⟨k, _, hxU⟩ : ∃ k : ℕ, 1 ≤ k ∧ x ∉ U k := by
        by_contra h; push Not at h
        exact hx (hM₀_sub (Or.inr (mem_iInter.mpr fun k ↦ mem_iInter.mpr (h k))))
      exact ⟨k, by
        rintro _ ⟨n, rfl⟩; simp only [v, hx, ↓reduceIte]
        exact le_of_not_ge fun hge ↦
          hxU (mem_iUnion.mpr ⟨n, ⟨⟨hxΩ, hge⟩, fun hN ↦ hx (hM₀_sub (Or.inl hN))⟩⟩)⟩
    · exact ⟨0, by rintro _ ⟨n, rfl⟩; simp [v, hx, hv₀_compl n x hxΩ]⟩
  let u (x : E) : ℝ := ⨆ n : ℕ, v n x
  have hv_tend (x) : Tendsto (fun n ↦ v n x) atTop (𝓝 (u x)) :=
    tendsto_atTop_ciSup (hv_mono x) (hv_bdd x)
  have hu_meas : Measurable u :=
    measurable_of_tendsto_metrizable hv_meas (tendsto_pi_nhds.mpr hv_tend)
  have hvu (n x) : v n x ≤ u x := le_ciSup (hv_bdd x) n
  have hu_nn (x) : 0 ≤ u x := (hv_nn 0 x).trans (hvu 0 x)
  have hu_compl (x) (hx : x ∈ Ωᶜ) : u x = 0 := by
    simp [u, show ∀ n, v n x = 0 from fun n ↦ by
      by_cases hm : x ∈ M₀ <;> simp [v, hm, hv₀_compl n x hx]]
  have hM₀_ae : ∀ᵐ x ∂volume, x ∉ M₀ := compl_mem_ae_iff.mpr hM₀_null
  have hv_sol (n) : IsWeakFracPLaplaceSol p s Ω (fₙ n) (v n) :=
    (hv₀_sol n).congr_ae EventuallyEq.rfl (hM₀_ae.mono fun x hx ↦ by simp [v, hx])
  have hu_trunc (k : ℝ) (hk : 0 < k) : MemWspZero p s Ω (fun x ↦ PDE.symmTrunc k (u x)) := by
    let w₀ (x : E) : ℝ := PDE.symmTrunc k (u x)
    have hw₀_m : Measurable w₀ := (PDE.continuous_symmTrunc k).measurable.comp hu_meas
    have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    have hw₀_lp : MemLp w₀ (ENNReal.ofReal p) volume :=
      ((memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr (memLp_const k)).mono
        hw₀_m.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ Ω
          · simpa [hx, Real.norm_of_nonneg hk.le] using PDE.abs_symmTrunc_le hk.le (u x)
          · simp [hx, w₀, hu_compl x hx, hk.le])
    have hFatou := gagliardoEnergy_le_of_tendsto_of_le hp0
      (fun n ↦ ((PDE.continuous_symmTrunc k).measurable.comp (hv_meas n)).aemeasurable)
      hw₀_m.aemeasurable (fun z ↦ by
        simp only [fracPDiffQuot_def, w₀]
        exact (((PDE.continuous_symmTrunc k).continuousAt.tendsto.comp (hv_tend z.1)).sub
          ((PDE.continuous_symmTrunc k).continuousAt.tendsto.comp (hv_tend z.2))).div_const _)
      fun n ↦ (gagliardoEnergy_symmTrunc_le_of_isWeakFracPLaplaceSol hp (hv_sol n)
        (hfₙ_int n) hk).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (setIntegral_abs_le_of_nonneg_le (hfₙ_int n) hf_int (hfₙ_nn n) (hfₙ_le n)) hk.le))
    exact (memWspZero_iff p s Ω w₀).mpr ⟨(memWsp_iff p s Set.univ w₀).mpr
      ⟨by rwa [Measure.restrict_univ], ne_top_of_lt (hFatou.trans_lt ENNReal.ofReal_lt_top)⟩,
      (ae_restrict_mem hΩ.measurableSet.compl).mono fun x hx ↦ by simp [w₀, hu_compl x hx, hk.le]⟩
  have hu_jump (h : ℝ) (hh : 0 ≤ h) := levelJump_integrable_and_le hp hΩ.measurableSet hf_int
    hfₙ_nn hfₙ_le hv_sol hv_nn hu_meas hu_nn hvu hv_tend hh
  have hu_jump_tend : Tendsto (fun h : ℝ ↦ ∫ z in {z ∈ nonlocalComplement Ω |
        (u z.1, u z.2) ∈ levelJumpRegion h}, |u z.1 - u z.2| ^ (p - 1) /
          ‖z.1 - z.2‖ ^ ((finrank ℝ E : ℝ) + p * s) ∂(volume.prod volume)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_setIntegral_indicator_lt_abs hf_int hu_meas.aemeasurable).2
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg
        ((measurableSet_nonlocalComplement hΩ.measurableSet).inter
          ((measurableSet_levelJumpRegion _).preimage ((hu_meas.comp measurable_fst).prodMk
            (hu_meas.comp measurable_snd)))) fun _ _ ↦ by positivity)
      ((eventually_ge_atTop (0 : ℝ)).mono fun h hh ↦ (hu_jump h hh).2)
  exact ⟨u, hu_meas, hu_nn, hu_compl, isRenormalizedFracPLaplaceSol_iff.mpr
    ⟨hu_trunc, fun h hh ↦ (hu_jump h hh).1, hu_jump_tend, tendsto_gagliardoSeminorm_unit_shell hp
      hΩ.measurableSet hf_int hfₙ_nn hfₙ_le hv_sol hv_nn hu_meas hu_nn hvu hv_tend,
      fun φ S hφ_cd hφ_cpt hφ_sub hS_cpt ⟨_, hS_lip⟩ ↦ renormalized_pairing_eq hp hs0 hs1 hΩ
        hf_int hfₙ_int hfₙ_nn hfₙ_le hfₙ_tend hv_sol hv_meas hv_nn hu_meas hu_nn hvu hv_tend
        hu_trunc (fun h hh ↦ (hu_jump h hh).1) hu_jump_tend hφ_cd hφ_cpt hφ_sub hS_cpt hS_lip⟩⟩

/-- **Non-Triviality Witness for Renormalized Solutions on `Metric.ball (0 : E) 1` (`f = 1`).**
For `[Nontrivial E]`, `1 < p`, and `0 < s < 1`, there exists a measurable nonnegative renormalized
solution `u` of `(-Δ)_p^s u = 1` in `Metric.ball (0 : E) 1` vanishing outside the ball such that
`¬ (u =ᵐ[volume.restrict (Metric.ball (0 : E) 1)] 0)`. -/
theorem exists_not_ae_eq_zero_isRenormalizedFracPLaplaceSol_ball [Nontrivial E]
    {p s : ℝ} (hp : 1 < p) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ u : E → ℝ, Measurable u ∧ (∀ x, 0 ≤ u x) ∧ (∀ x ∈ (ball (0 : E) 1)ᶜ, u x = 0) ∧
      IsRenormalizedFracPLaplaceSol p s (ball (0 : E) 1) (fun _ ↦ 1) u ∧
      ¬ (u =ᵐ[volume.restrict (ball (0 : E) 1)] 0) := by
  obtain ⟨u, hu_m, hu_nn, hu_compl, hu_sol⟩ := exists_isRenormalizedFracPLaplaceSol_nonneg hp hs0
    hs1 (isSmoothOpenDomain_ball (0 : E) one_pos) isBounded_ball
    (integrableOn_const (hs := measure_ball_lt_top.ne)) (Eventually.of_forall fun _ ↦ zero_le_one)
  refine ⟨u, hu_m, hu_nn, hu_compl, hu_sol, fun h0 ↦ ?_⟩
  have hu_all : u =ᵐ[volume] 0 := (ae_imp_of_ae_restrict h0).mono fun x hx ↦ by
    by_cases hxB : x ∈ ball (0 : E) 1 <;> [exact hx hxB; exact hu_compl x hxB]
  let φ : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let S (t : ℝ) : ℝ := max 0 (1 - |t|)
  have hS_cpt : HasCompactSupport S := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun t ht ↦ by_contra fun hn ↦ ht <| max_eq_left
      (by rw [mem_Icc, not_and_or, not_le, not_le] at hn
          rcases hn with h | h <;> linarith [neg_le_abs t, le_abs_self t])
  have hS_lip : LipschitzWith 1 S := LipschitzWith.of_dist_le_mul fun a b ↦ by
    dsimp only [S]
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs (1 - |a|) (1 - |b|) 0).trans ?_
    rw [sub_sub_sub_cancel_left, abs_sub_comm]; exact abs_abs_sub_abs_le a b
  obtain ⟨_, hint_rhs, heq⟩ := (isRenormalizedFracPLaplaceSol_iff.mp hu_sol).2.2.2.2 φ S
    φ.contDiff φ.hasCompactSupport
    (by rw [φ.tsupport_eq]; exact closedBall_subset_ball (by norm_num)) hS_cpt ⟨1, hS_lip⟩
  have hLHS : ∫ z in nonlocalComplement (ball (0 : E) 1),
      fracPLaplaceIntegrand p s u (fun x ↦ S (u x) * φ x) z ∂(volume.prod volume) = 0 :=
    setIntegral_eq_zero_of_ae_eq_zero <| (Measure.quasiMeasurePreserving_fst.ae hu_all).mp
      ((Measure.quasiMeasurePreserving_snd.ae hu_all).mono fun z h2 h1 _ ↦ by
        simp only [Pi.zero_apply] at h1 h2; simp [fracPLaplaceIntegrand_def, h1, h2])
  have hint_φ : IntegrableOn (φ : E → ℝ) (ball (0 : E) 1) volume :=
    hint_rhs.congr (h0.mono fun x hx ↦ by dsimp only [Pi.zero_apply] at hx; simp [hx, S])
  have hsub : ball (0 : E) (1 / 4) ⊆ ball (0 : E) 1 := ball_subset_ball (by norm_num)
  have h14 : (volume : Measure E).real (ball (0 : E) (1 / 4)) ≤
      ∫ x in ball (0 : E) (1 / 4), (φ : E → ℝ) x ∂volume :=
    (setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      (hint_φ.mono_set hsub) isOpen_ball.measurableSet
      fun x hx ↦ (φ.one_of_mem_closedBall (ball_subset_closedBall hx)).ge).trans_eq' (by simp)
  have hle_b :=
    setIntegral_mono_set hint_φ (Eventually.of_forall fun _ ↦ φ.nonneg) hsub.eventuallySubset
  have hpos_vol : 0 < (volume : Measure E).real (ball (0 : E) (1 / 4)) := by
    rw [measureReal_def]; exact ENNReal.toReal_pos
      (measure_ball_pos volume (0 : E) (by norm_num)).ne' measure_ball_lt_top.ne
  rw [hLHS, integral_congr_ae (show (fun x ↦ 1 * (S (u x) * (φ : E → ℝ) x)) =ᵐ[volume.restrict
    (ball (0 : E) 1)] φ from h0.mono fun x hx ↦ by
      dsimp only [Pi.zero_apply] at hx; simp [hx, S])] at heq
  linarith

end ExistenceNonneg

end MeasureTheory
