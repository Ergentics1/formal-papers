module

public import PaperLib.Analysis.ODE.PeriodicStability.FastAveraging
public import PaperLib.Analysis.ODE.PeriodicStability.PoincareStability

import PaperLib.Analysis.ODE.PeriodicStability.BogolyubovRectification
import PaperLib.Analysis.ODE.PeriodicStability.PeriodicTubeFlow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.ODE.Gronwall.TwoSided
import TauCeti.Dynamics.Flow.Variational

/-!
# Commensurable Bogolyubov Averaging Persistence and Orbital Stability

This module establishes the commensurable-period Bogolyubov averaging persistence theorem for
planar systems perturbed by fast-oscillating trigonometric harmonics at integer multiples of
`omega₀` (`omega₀ * T = 2 * π`), together with intended-domain active and noncommensurable
witnesses, proved under standard Lean axioms:

* `ODE.exists_asymptoticallyStable_periodic_sol_of_fastOscAveraging`: commensurable-period
  Bogolyubov averaging persistence theorem. Any `T`-periodic orbit `xBar` of `f₀` whose
  variational monodromy matrix satisfies the strict Schur--Cohn inequalities persists for all
  sufficiently large `k : ℕ` as a `T`-periodic solution `x_k` of
  `f₀ t z + ODE.fastOscHarmonicTerm omega₀ m k A B t z` within `O(1 / k)` of `xBar`, retaining
  strict Schur--Cohn monodromy and local asymptotic stability on `Set.Ici t₀` for every `t₀ : ℝ`.
* `ODE.witness_bogolyubovAveraging_dampedOscillator`: active `2π`-periodic witness for a damped
  forced harmonic oscillator with fast parametric sine nonlinearity.
* `ODE.witness_bogolyubovAveraging_noncommensurable_not_periodic`: noncommensurable obstruction at
  `omega₀ = √2` (`T = 2 * π`) demonstrating that `2π`-periodic solutions fail to exist without
  commensurability.

## Main declarations

* `ODE.exists_asymptoticallyStable_periodic_sol_of_fastOscAveraging`
* `ODE.witness_bogolyubovAveraging_dampedOscillator`
* `ODE.witness_bogolyubovAveraging_noncommensurable_not_periodic`
-/

public section

open Filter Function Matrix Metric Set Topology
open scoped ContDiff ENNReal Matrix.Norms.Operator NNReal Pointwise

namespace ODE

section BogolyubovHelpers

private lemma periodic_shift_mem_Icc_ba {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ∃ k : ℤ, t - (k : ℝ) * T ∈ Icc (0 : ℝ) T := by
  refine ⟨⌊t / T⌋, ?_, ?_⟩
  · have hfl := Int.floor_le (t / T); rw [le_div_iff₀ hT] at hfl; linarith
  · have hlt := Int.lt_floor_add_one (t / T); rw [div_lt_iff₀ hT] at hlt; linarith

private noncomputable def clmToMat (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    let v := L (if j = 0 then (1, 0) else (0, 1))
    if i = 0 then v.1 else v.2

private lemma clmToMat_sub (L₁ L₂ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    clmToMat (L₁ - L₂) = clmToMat L₁ - clmToMat L₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [clmToMat]

private lemma prodMatrixCLM_clmToMat (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    prodMatrixCLM (clmToMat L) = L := by
  refine ContinuousLinearMap.ext fun p ↦ ?_
  have hp : p = p.1 • (1, (0 : ℝ)) + p.2 • (0, (1 : ℝ)) := by ext <;> simp
  conv_rhs => rw [hp, map_add, map_smul, map_smul]
  ext <;> simp [prodMatrixCLM_apply, clmToMat] <;> ring

private lemma clmToMat_prodMatrixCLM (M : Matrix (Fin 2) (Fin 2) ℝ) :
    clmToMat (prodMatrixCLM M) = M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [clmToMat, prodMatrixCLM_apply]

private lemma norm_prodMatrixCLM_le (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖prodMatrixCLM M‖ ≤ 2 * ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_
  have hbd : ∀ i : Fin 2, ‖M i 0 * p.1 + M i 1 * p.2‖ ≤ 2 * ‖M‖ * ‖p‖ := fun i ↦ by
    have hi0 : |M i 0| ≤ ‖M‖ := by
      simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm M i 0
    have hi1 : |M i 1| ≤ ‖M‖ := by
      simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm M i 1
    calc ‖M i 0 * p.1 + M i 1 * p.2‖
        ≤ |M i 0| * |p.1| + |M i 1| * |p.2| := by
          simpa [Real.norm_eq_abs, abs_mul] using norm_add_le (M i 0 * p.1) (M i 1 * p.2)
      _ ≤ ‖M‖ * ‖p‖ + ‖M‖ * ‖p‖ := add_le_add
          (mul_le_mul hi0 (le_max_left _ _) (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul hi1 (le_max_right _ _) (abs_nonneg _) (norm_nonneg _))
      _ = 2 * ‖M‖ * ‖p‖ := by ring
  simpa [prodMatrixCLM_apply, Prod.norm_def] using max_le (hbd 0) (hbd 1)

private lemma norm_clmToMat_le (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : ‖clmToMat L‖ ≤ 2 * ‖L‖ := by
  rw [Matrix.linfty_opNorm_def]
  norm_cast
  have hent : ∀ i j : Fin 2, ‖clmToMat L i j‖₊ ≤ ‖L‖₊ := fun i j ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
    let e : ℝ × ℝ := if j = 0 then (1, 0) else (0, 1)
    have he_norm : ‖e‖ = 1 := by fin_cases j <;> simp [e, Prod.norm_def]
    have hv_le : ‖L e‖ ≤ ‖L‖ := (L.le_opNorm e).trans_eq (by rw [he_norm, mul_one])
    dsimp only [clmToMat, Matrix.of_apply]
    change ‖if i = 0 then (L e).1 else (L e).2‖ ≤ ‖L‖
    rw [Real.norm_eq_abs]
    split_ifs
    · exact (le_max_left _ _).trans hv_le
    · exact (le_max_right _ _).trans hv_le
  exact_mod_cast (Finset.sup_le fun i _ ↦
    (by rw [Fin.sum_univ_two, two_mul]; exact add_le_add (hent i 0) (hent i 1)) :
      Finset.univ.sup (fun i : Fin 2 ↦ ∑ j : Fin 2, ‖clmToMat L i j‖₊) ≤ 2 * ‖L‖₊)

private lemma gronwallBound_le_mul_exp_ba {δ K ε x : ℝ} (_hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (hε : 0 ≤ ε) (_hx : 0 ≤ x) :
    gronwallBound δ K ε x ≤ (δ + ε * x) * Real.exp (K * x) := by
  by_cases hK0 : K = 0
  · subst hK0; simp [gronwallBound_K0]
  · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    rw [gronwallBound_of_K_ne_0 hK0]
    have hmul := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(K * x))] :
      1 - K * x ≤ Real.exp (-(K * x))) (Real.exp_pos (K * x)).le
    rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    have hdiv : (Real.exp (K * x) - 1) / K ≤ x * Real.exp (K * x) :=
      (div_le_iff₀ hKpos).mpr (by linarith)
    calc δ * Real.exp (K * x) + ε / K * (Real.exp (K * x) - 1)
        = δ * Real.exp (K * x) + ε * ((Real.exp (K * x) - 1) / K) := by ring
      _ ≤ δ * Real.exp (K * x) + ε * (x * Real.exp (K * x)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiv hε)
      _ = (δ + ε * x) * Real.exp (K * x) := by ring

private lemma posDef_norm_smul_nonneg (P : Matrix (Fin 2) (Fin 2) ℝ) {c : ℝ} (hc : 0 ≤ c)
    (v : ℝ × ℝ) :
    Real.sqrt (dotProduct ![(c • v).1, (c • v).2] (P *ᵥ ![(c • v).1, (c • v).2])) =
      c * Real.sqrt (dotProduct ![v.1, v.2] (P *ᵥ ![v.1, v.2])) := by
  have hsq : dotProduct ![(c • v).1, (c • v).2] (P *ᵥ ![(c • v).1, (c • v).2]) =
      c ^ 2 * dotProduct ![v.1, v.2] (P *ᵥ ![v.1, v.2]) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma exists_radius_of_periodic_in_open {T : ℝ} (hT : 0 < T) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {xStar : ℝ → ℝ × ℝ} (hx_cont : Continuous xStar)
    (hx_per : Function.Periodic xStar T) (hx_U : ∀ t : ℝ, xStar t ∈ U) :
    ∃ r > 0, ∀ t : ℝ, ∀ z : ℝ × ℝ, ‖z - xStar t‖ ≤ r → z ∈ U := by
  classical
  let K₀ : Set (ℝ × ℝ) := xStar '' Icc 0 T
  have hK₀_cpt : IsCompact K₀ := isCompact_Icc.image hx_cont
  have hK₀_sub : K₀ ⊆ U := by rintro _ ⟨t, _, rfl⟩; exact hx_U t
  have hex_rad : ∀ z ∈ K₀, ∃ rad > 0, Metric.closedBall z rad ⊆ U := fun z hz ↦ by
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp hU z (hK₀_sub hz)
    exact ⟨ρ / 2, half_pos hρ, Metric.closedBall_subset_ball (half_lt_self hρ) |>.trans hρ_sub⟩
  obtain ⟨S, hS⟩ := hK₀_cpt.elim_finite_subcover
    (fun z : ℝ × ℝ ↦ if hz : z ∈ K₀ then Metric.ball z (Classical.choose (hex_rad z hz) / 2) else ∅)
    (fun z ↦ by split_ifs; exacts [isOpen_ball, isOpen_empty])
    (fun z hz ↦ mem_iUnion.mpr ⟨z, by
      simp [hz, Metric.mem_ball_self (half_pos (Classical.choose_spec (hex_rad z hz)).1)]⟩)
  have hSne : (S.filter (· ∈ K₀)).Nonempty := by
    by_contra hemp
    have h0 : xStar 0 ∈ K₀ := ⟨0, left_mem_Icc.mpr hT.le, rfl⟩
    obtain ⟨z, hzS, hz_ball⟩ := mem_iUnion₂.mp (hS h0)
    split_ifs at hz_ball with hzK
    · exact hemp ⟨z, Finset.mem_filter.mpr ⟨hzS, hzK⟩⟩
    · exact False.elim hz_ball
  let Sf := S.filter (· ∈ K₀)
  let r : ℝ := Sf.attach.inf' (Finset.Nonempty.attach hSne)
    fun z ↦ Classical.choose (hex_rad z.1 (Finset.mem_filter.mp z.2).2) / 2
  refine ⟨r, (Finset.lt_inf'_iff _).mpr fun z _ ↦
    half_pos (Classical.choose_spec (hex_rad z.1 (Finset.mem_filter.mp z.2).2)).1, fun t z hz ↦ ?_⟩
  obtain ⟨j, hj⟩ := periodic_shift_mem_Icc_ba hT t
  let t₀ : ℝ := t - (j : ℝ) * T
  have hxt : xStar t = xStar t₀ := (hx_per.sub_int_mul_eq j).symm
  obtain ⟨zc, hzcS, hzc_ball⟩ := mem_iUnion₂.mp (hS ⟨t₀, hj, rfl⟩)
  split_ifs at hzc_ball with hzcK
  · have hzm : zc ∈ Sf := Finset.mem_filter.mpr ⟨hzcS, hzcK⟩
    let ρz : ℝ := Classical.choose (hex_rad zc hzcK)
    have hρz := Classical.choose_spec (hex_rad zc hzcK)
    have hdist : dist z zc ≤ ρz := by
      have h1 : dist (xStar t₀) zc < ρz / 2 := hzc_ball
      have h2 : dist z (xStar t₀) ≤ r := by simpa [dist_eq_norm, ← hxt] using hz
      have h3 : r ≤ ρz / 2 := Finset.inf'_le (f := fun u : Sf ↦
        Classical.choose (hex_rad u.1 (Finset.mem_filter.mp u.2).2) / 2)
        (Finset.mem_attach Sf ⟨zc, hzm⟩)
      exact (dist_triangle z (xStar t₀) zc).trans (by linarith)
    exact hρz.2 hdist
  · exact False.elim hzc_ball

private lemma exists_tube_bounds_f0 {T : ℝ} (hT : 0 < T) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f₀ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hf₀_an : AnalyticOnNhd ℝ (Function.uncurry f₀) (univ ×ˢ U))
    (hf₀_per : ∀ t z, f₀ (t + T) z = f₀ t z)
    {xBar : ℝ → ℝ × ℝ} (hxBar_per : IsNonautPeriodicODESol T f₀ xBar)
    (hxBar_U : ∀ t ∈ Icc (0 : ℝ) T, xBar t ∈ U) :
    ∃ r₀ > 0, (∀ t : ℝ, ∀ y : ℝ × ℝ, ‖y - xBar t‖ ≤ r₀ → y ∈ U) ∧
      ∃ M₂ ≥ 0, ∀ t : ℝ, ∀ y : ℝ × ℝ, ‖y - xBar t‖ ≤ r₀ →
        ‖f₀ t y‖ ≤ M₂ ∧ ‖fderiv ℝ (f₀ t) y‖ ≤ M₂ ∧
        ‖fderiv ℝ (fun w ↦ fderiv ℝ (f₀ t) w) y‖ ≤ M₂ := by
  have hxBar_U_all : ∀ t : ℝ, xBar t ∈ U := fun t ↦ by
    obtain ⟨j, hj⟩ := periodic_shift_mem_Icc_ba hT t
    rw [(hxBar_per.1.sub_int_mul_eq j).symm]
    exact hxBar_U _ hj
  obtain ⟨r₀_raw, hr₀_raw, hUx_raw⟩ :=
    exists_radius_of_periodic_in_open hT hU hxBar_per.continuous hxBar_per.1 hxBar_U_all
  let r₀ : ℝ := r₀_raw / 2
  have hr₀ : 0 < r₀ := half_pos hr₀_raw
  let K₀ : Set (ℝ × ℝ) := xBar '' Icc 0 T
  have hK₀_cpt : IsCompact K₀ := isCompact_Icc.image hxBar_per.continuous
  let K_tub : Set (ℝ × ℝ) := K₀ + Metric.closedBall (0 : ℝ × ℝ) r₀
  have hK_cpt : IsCompact K_tub := hK₀_cpt.add (isCompact_closedBall 0 r₀)
  have hK_sub : K_tub ⊆ U := by
    rintro _ ⟨_, ⟨t₀, _, rfl⟩, w, hw, rfl⟩
    have hle : ‖(xBar t₀ + w) - xBar t₀‖ ≤ r₀_raw := by
      have hwn : ‖w‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      simpa only [add_sub_cancel_left] using hwn.trans (half_le_self hr₀_raw.le)
    exact hUx_raw t₀ _ hle
  have hK_cov : ∀ t : ℝ, ∀ y : ℝ × ℝ, ‖y - xBar t‖ ≤ r₀ → y ∈ K_tub := fun t y hy ↦ by
    obtain ⟨k, hk⟩ := periodic_shift_mem_Icc_ba hT t
    let t₀ : ℝ := t - (k : ℝ) * T
    have hxt : xBar t = xBar t₀ := (hxBar_per.1.sub_int_mul_eq k).symm
    refine ⟨xBar t₀, ⟨t₀, hk, rfl⟩, y - xBar t, ?_, ?_⟩
    · simpa [Metric.mem_closedBall, dist_zero_right] using hy
    · rw [← hxt]; abel_nf
  obtain ⟨M₂, hM₂0, hM₂⟩ := (analyticOnNhd_time_space_deriv_bounds (T := T) hU hK_cpt hK_sub
    hf₀_an).2.2.2.2
  refine ⟨r₀, hr₀, fun t y hy ↦ hK_sub (hK_cov t y hy), M₂, hM₂0, fun t y hy ↦ ?_⟩
  obtain ⟨j, hj⟩ := periodic_shift_mem_Icc_ba hT t
  have heq : f₀ t = f₀ (t - (j : ℝ) * T) := funext fun w ↦
    ((show Function.Periodic (fun r ↦ f₀ r w) T from fun r ↦ hf₀_per r w).sub_int_mul_eq j).symm
  rw [heq]
  have hmem := hK_cov t y hy
  exact ⟨(hM₂ _ hj y hmem).1, (hM₂ _ hj y hmem).2.2.1, (hM₂ _ hj y hmem).2.2.2.2⟩

private lemma flow_stays_in_agree_tube {T r_agree L_g eps_g : ℝ} (hT : 0 < T)
    (hr_ag : 0 < r_agree) (hLg : 0 ≤ L_g) (heps : 0 ≤ eps_g)
    {f₀ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    {xBar : ℝ → ℝ × ℝ} (hxBar_c1 : ∀ t : ℝ, HasDerivAt xBar (f₀ t (xBar t)) t)
    (hxBar_cont : Continuous xBar)
    {g_k g_cut : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} {K_lip : ℝ≥0}
    (hlip : LipschitzWith K_lip (TauCeti.timeDependentSuspension g_cut))
    (hg_c1 : ContDiffOn ℝ 1 (Function.uncurry g_k)
      {q : ℝ × (ℝ × ℝ) | ‖q.2 - xBar q.1‖ < 2 * r_agree})
    (hagree : ∀ t ∈ Icc (0 : ℝ) T, ∀ z : ℝ × ℝ, ‖z - xBar t‖ ≤ r_agree → g_cut t z = g_k t z)
    (hDg_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ z : ℝ × ℝ, ‖z - xBar t‖ ≤ r_agree →
      ‖fderiv ℝ (g_k t) z‖ ≤ L_g)
    (hdiff_xBar : ∀ t ∈ Icc (0 : ℝ) T, ‖g_k t (xBar t) - f₀ t (xBar t)‖ ≤ eps_g)
    {y₀ : ℝ × ℝ} (hinit_lt : (‖y₀ - xBar 0‖ + T * eps_g) * Real.exp (L_g * T) < r_agree) :
    ∀ t ∈ Icc (0 : ℝ) T,
      let y := TauCeti.timeDependentFlow g_cut hlip 0 t y₀
      ‖y - xBar t‖ < r_agree ∧
      ‖y - xBar t‖ ≤ (‖y₀ - xBar 0‖ + T * eps_g) * Real.exp (L_g * T) := by
  let y : ℝ → ℝ × ℝ := fun t ↦ TauCeti.timeDependentFlow g_cut hlip 0 t y₀
  have hy_cont : Continuous y := (TauCeti.continuous_timeDependentFlow g_cut hlip).comp
    ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have hgr_on : ∀ τ ∈ Icc (0 : ℝ) T, (∀ s ∈ Ico (0 : ℝ) τ, ‖y s - xBar s‖ ≤ r_agree) →
      ‖y τ - xBar τ‖ ≤ (‖y₀ - xBar 0‖ + T * eps_g) * Real.exp (L_g * T) := fun τ hτ hstay ↦ by
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun s ↦ y s - xBar s) (f' := fun s ↦ g_cut s (y s) - f₀ s (xBar s))
      (a := 0) (b := τ) (δ := ‖y₀ - xBar 0‖) (K := L_g) (ε := eps_g)
      (hy_cont.sub hxBar_cont).continuousOn
      (fun s _ ↦ ((TauCeti.hasDerivAt_timeDependentFlow g_cut hlip 0 s y₀).sub
        (hxBar_c1 s)).hasDerivWithinAt)
      (by simp [y, TauCeti.timeDependentFlow_self])
      (fun s hs ↦ by
        have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans hτ.2⟩
        have hys : ‖y s - xBar s‖ ≤ r_agree := hstay s hs
        have hball_sub : Metric.closedBall (xBar s) r_agree ⊆
            {w : ℝ × ℝ | (s, w) ∈ {q : ℝ × (ℝ × ℝ) | ‖q.2 - xBar q.1‖ < 2 * r_agree}} :=
          fun w hw ↦ by
            simp only [mem_ofPred_eq]; rw [Metric.mem_closedBall, dist_eq_norm] at hw; linarith
        have hopen_s : IsOpen {w : ℝ × ℝ | ‖w - xBar s‖ < 2 * r_agree} :=
          isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
        have hcd_s : ContDiffOn ℝ 1 (g_k s) {w : ℝ × ℝ | ‖w - xBar s‖ < 2 * r_agree} :=
          hg_c1.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hw ↦ hw
        have hmvt := (convex_closedBall (xBar s) r_agree).norm_image_sub_le_of_norm_fderiv_le
          (f := g_k s) (C := L_g)
          (fun w hw ↦ (hcd_s.contDiffAt (hopen_s.mem_nhds (by
            simpa only [mem_ofPred_eq] using hball_sub hw))).differentiableAt one_ne_zero)
          (fun w hw ↦ hDg_bd s hsIcc w (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw))
          (Metric.mem_closedBall_self hr_ag.le)
          (by simpa [Metric.mem_closedBall, dist_eq_norm] using hys)
        rw [hagree s hsIcc (y s) hys]
        calc ‖g_k s (y s) - f₀ s (xBar s)‖
            ≤ ‖g_k s (y s) - g_k s (xBar s)‖ + ‖g_k s (xBar s) - f₀ s (xBar s)‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ L_g * ‖y s - xBar s‖ + eps_g := add_le_add hmvt (hdiff_xBar s hsIcc))
      τ ⟨hτ.1, le_rfl⟩
    rw [sub_zero] at hgr
    have h1 : ‖y₀ - xBar 0‖ + eps_g * τ ≤ ‖y₀ - xBar 0‖ + T * eps_g := by
      rw [mul_comm eps_g τ]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hτ.2 heps)
    have h2 : Real.exp (L_g * τ) ≤ Real.exp (L_g * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 hLg)
    have hgb := (gronwallBound_le_mul_exp_ba (norm_nonneg _) hLg heps hτ.1).trans
      (mul_le_mul h1 h2 (Real.exp_pos _).le (add_nonneg (norm_nonneg _) (mul_nonneg hT.le heps)))
    exact hgr.trans hgb
  let S_bad : Set ℝ := {t ∈ Icc (0 : ℝ) T | r_agree ≤ ‖y t - xBar t‖}
  have hS_empty : S_bad = ∅ := by
    by_contra hne
    have hSne : S_bad.Nonempty := nonempty_iff_ne_empty.mpr hne
    have hS_closed : IsClosed S_bad := isClosed_Icc.inter
      (isClosed_le continuous_const (hy_cont.sub hxBar_cont).norm)
    let τ : ℝ := sInf S_bad
    have hτ_mem : τ ∈ S_bad := hS_closed.csInf_mem hSne ⟨0, fun _ h ↦ h.1.1⟩
    have hstay : ∀ s ∈ Ico (0 : ℝ) τ, ‖y s - xBar s‖ ≤ r_agree := fun s hs ↦ by
      by_contra hlt; push Not at hlt
      exact not_le.mpr hs.2
        (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hτ_mem.1.2⟩, hlt.le⟩)
    have hle := hgr_on τ hτ_mem.1 hstay
    linarith [hτ_mem.2]
  have hlt_all : ∀ t ∈ Icc (0 : ℝ) T, ‖y t - xBar t‖ < r_agree := fun t ht ↦ by
    by_contra hle; push Not at hle
    have hmem : t ∈ S_bad := ⟨ht, hle⟩
    rw [hS_empty] at hmem; exact hmem
  exact fun t ht ↦ ⟨hlt_all t ht, hgr_on t ht fun s hs ↦ (hlt_all s ⟨hs.1, hs.2.le.trans ht.2⟩).le⟩

private lemma continuousOn_fderiv_snd_univ_prod {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {g : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (univ ×ˢ U)) :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (g q.1) q.2) (univ ×ˢ U) := by
  have h1 := (hg.continuousOn_iteratedFDerivWithin (m := 1) le_rfl
    (isOpen_univ.prod hU).uniqueDiffOn).congr fun q hq ↦
      (iteratedFDerivWithin_of_isOpen 1 (isOpen_univ.prod hU) hq).symm
  have hfun : (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (Function.uncurry g) q) =
      (continuousMultilinearCurryFin1 ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ)) ∘
        (fun q : ℝ × (ℝ × ℝ) ↦ iteratedFDeriv ℝ 1 (Function.uncurry g) q) := by
    funext q; refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [continuousMultilinearCurryFin1_apply]
  have hc : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (Function.uncurry g) q) (univ ×ˢ U) := by
    rw [hfun]
    exact (continuousMultilinearCurryFin1 ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ)).continuous.comp_continuousOn h1
  let L : ((ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × (ℝ × ℝ)) (ℝ × ℝ)).flip
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
  refine (L.continuous.comp_continuousOn hc).congr fun q hq ↦ ?_
  have hd := ((hg.contDiffAt ((isOpen_univ.prod hU).mem_nhds hq)).differentiableAt
    one_ne_zero).hasFDerivAt
  have hprod : HasFDerivAt (fun y : ℝ × ℝ ↦ (q.1, y))
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) q.2 :=
    ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)).congr_fderiv
      (ContinuousLinearMap.ext fun y ↦ by ext <;> simp)
  simpa [L, Function.comp_def] using (hd.comp q.2 hprod).fderiv

private lemma bogolyubov_monodromy_near
    {T r_tub r₀ r₂ r₁ r_agree M₂ L₀ C_g C_dg c₁ R_cap E_dys η₀ : ℝ}
    (hT : 0 < T) (_hr₂ : 0 < r₂) (hr₁ : 0 < r₁) (hr_ag : 0 < r_agree)
    (hM₂0 : 0 ≤ M₂) (hL₀0 : 0 ≤ L₀) (hCg0 : 0 ≤ C_g) (hCdg0 : 0 ≤ C_dg)
    (hc₁ : 0 < c₁) (hη₀ : 0 < η₀) (hR0 : 0 ≤ R_cap)
    (hr₂_le : r₂ ≤ min (r_tub / 4) (r₀ / 2)) (hr₁_le : r₁ ≤ r₂) (hr_ag_le : r_agree ≤ r₁ / 2)
    (hE_dys_def : E_dys = 2 * T * Real.exp ((2 * L₀ + 2 * M₂) * T))
    (hR_cap_bd : R_cap ≤ η₀ * c₁ / (4 * (E_dys * M₂ * Real.exp (L₀ * T) + 1)))
    {k : ℕ} (hk_pos : (0 : ℝ) < (k : ℝ))
    (hE_dys_le : E_dys * (C_dg / (k : ℝ) + M₂ * (T * C_g * Real.exp (L₀ * T) / (k : ℝ))) ≤
      η₀ / 4)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f₀ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} (hf₀_an : AnalyticOnNhd ℝ (Function.uncurry f₀) (univ ×ˢ U))
    {xBar : ℝ → ℝ × ℝ}
    (hU_r₀ : ∀ t : ℝ, ∀ y : ℝ × ℝ, ‖y - xBar t‖ ≤ r₀ → y ∈ U)
    (hf₀_bd : ∀ t : ℝ, ∀ y : ℝ × ℝ, ‖y - xBar t‖ ≤ r₀ →
      ‖f₀ t y‖ ≤ M₂ ∧ ‖fderiv ℝ (f₀ t) y‖ ≤ M₂ ∧
      ‖fderiv ℝ (fun w ↦ fderiv ℝ (f₀ t) w) y‖ ≤ M₂)
    {A₀ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA₀_cont : Continuous A₀)
    (hA₀_eq : ∀ t ∈ Icc (0 : ℝ) T, A₀ t = clmToMat (fderiv ℝ (f₀ t) (xBar t)))
    (hA₀_bd : ∀ t ∈ Icc (0 : ℝ) T, ‖A₀ t‖ ≤ 2 * M₂)
    {g_k g_cut : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} {K_lip : ℝ≥0}
    (hgc_lip : LipschitzWith K_lip (TauCeti.timeDependentSuspension g_cut))
    (hgc_cd : ContDiff ℝ 1 (Function.uncurry g_cut))
    (hgc_agree : ∀ t : ℝ, ∀ z : ℝ × ℝ, ‖z - xBar t‖ ≤ r_agree → g_cut t z = g_k t z)
    (hg_pt : ∀ t : ℝ, ∀ y : ℝ × ℝ, ‖y - xBar t‖ ≤ r_tub / 4 →
      ‖fderiv ℝ (g_k t) y - fderiv ℝ (f₀ t) y‖ ≤ C_dg / (k : ℝ) ∧
      ‖fderiv ℝ (g_k t) y‖ ≤ L₀)
    {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP_equiv : ∀ v : ℝ × ℝ,
      c₁ * ‖v‖ ≤ Real.sqrt (dotProduct ![v.1, v.2] (P *ᵥ ![v.1, v.2])))
    {y₀ : ℝ × ℝ}
    (hy₀ : Real.sqrt (dotProduct ![(y₀ - xBar 0).1, (y₀ - xBar 0).2]
      (P *ᵥ ![(y₀ - xBar 0).1, (y₀ - xBar 0).2])) ≤ R_cap)
    (hy₀_traj : ∀ t ∈ Icc (0 : ℝ) T,
      let y := TauCeti.timeDependentFlow g_cut hgc_lip 0 t y₀
      ‖y - xBar t‖ < r_agree ∧
      ‖y - xBar t‖ ≤ (‖y₀ - xBar 0‖ + T * (C_g / (k : ℝ))) * Real.exp (L₀ * T)) :
    ∃ M_y : Matrix (Fin 2) (Fin 2) ℝ,
      HasFDerivAt (TauCeti.timeDependentFlow g_cut hgc_lip 0 T) (prodMatrixCLM M_y) y₀ ∧
      ‖M_y - TauCeti.dysonSeriesLeft A₀ T‖ < η₀ := by
  let flowY : ℝ → ℝ × ℝ := fun r ↦ TauCeti.timeDependentFlow g_cut hgc_lip 0 r y₀
  let A_y : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun r ↦
    clmToMat (fderiv ℝ (g_cut (0 + r)) (flowY (0 + r)))
  let M_y : Matrix (Fin 2) (Fin 2) ℝ := TauCeti.dysonSeriesLeft A_y T
  have hcont_dz : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (g_cut q.1) q.2) := by
    have hc := continuousOn_fderiv_snd_univ_prod isOpen_univ
      (by simpa only [univ_prod_univ] using hgc_cd.contDiffOn)
    simpa only [univ_prod_univ, continuousOn_univ] using hc
  have hflowY_cont : Continuous flowY := (TauCeti.continuous_timeDependentFlow g_cut hgc_lip).comp
    ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have hAy_cont : Continuous A_y := by
    refine continuous_matrix fun i j ↦ ?_
    have hc_l := hcont_dz.comp (((continuous_const (y := (0 : ℝ))).add continuous_id).prodMk
      (hflowY_cont.comp ((continuous_const (y := (0 : ℝ))).add continuous_id)))
    have hc_v := (ContinuousLinearMap.apply ℝ (ℝ × ℝ)
      (if j = 0 then (1, 0) else (0, 1))).continuous.comp hc_l
    have hproj : Continuous (fun p : ℝ × ℝ ↦ if i = 0 then p.1 else p.2) := by
      fin_cases i <;> [exact continuous_fst; exact continuous_snd]
    exact hproj.comp hc_v
  have hfd_raw := (TauCeti.differentiable_timeDependentFlow hgc_lip hgc_cd 0 T y₀).hasFDerivAt
  have hvar := TauCeti.fderiv_timeDependentFlow_eq_dysonSeriesLeft hgc_lip hgc_cd 0 T y₀
  rw [sub_zero] at hvar
  let L_clm : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    LinearMap.mkContinuous
      { toFun := prodMatrixCLM
        map_add' := fun M N ↦ ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ by
          ext <;> simp [prodMatrixCLM_apply] <;> ring
        map_smul' := fun c M ↦ ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ by
          ext <;> simp [prodMatrixCLM_apply] <;> ring }
      2 norm_prodMatrixCLM_le
  let Y : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun r ↦ prodMatrixCLM (TauCeti.dysonSeriesLeft A_y r)
  have hY : ∀ r : ℝ, HasDerivAt Y (prodMatrixCLM (A_y r) * Y r) r := fun r ↦ by
    refine (L_clm.hasFDerivAt.comp_hasDerivAt r
      (TauCeti.hasDerivAt_dysonSeriesLeft hAy_cont r)).congr_deriv ?_
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_
    ext <;> simp [L_clm, Y, prodMatrixCLM_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have heq_dys : TauCeti.dysonSeriesLeft (fun r ↦ fderiv ℝ (g_cut (0 + r))
      (flowY (0 + r))) T * Y 0 = Y T := by
    have hagree_A : (fun r ↦ prodMatrixCLM (A_y r)) =
        fun r ↦ fderiv ℝ (g_cut (0 + r)) (flowY (0 + r)) := funext fun r ↦
      prodMatrixCLM_clmToMat _
    have hcontA : Continuous (fun r ↦ fderiv ℝ (g_cut (0 + r)) (flowY (0 + r))) :=
      hcont_dz.comp (((continuous_const (y := (0 : ℝ))).add continuous_id).prodMk
        (hflowY_cont.comp ((continuous_const (y := (0 : ℝ))).add continuous_id)))
    have hY' : ∀ r : ℝ, HasDerivAt Y (fderiv ℝ (g_cut (0 + r)) (flowY (0 + r)) * Y r) r :=
      fun r ↦ by
        have hr := congrFun hagree_A r
        rw [← hr]
        exact hY r
    exact (TauCeti.eq_dysonSeriesLeft_mul hcontA hY' T).symm
  have hY0 : Y 0 = 1 := by
    change prodMatrixCLM (TauCeti.dysonSeriesLeft A_y 0) = ContinuousLinearMap.id ℝ (ℝ × ℝ)
    rw [TauCeti.dysonSeriesLeft_zero, prodMatrixCLM_one]
  rw [hvar, ← mul_one (TauCeti.dysonSeriesLeft _ T), ← hY0, heq_dys] at hfd_raw
  have hfd_agree : ∀ r ∈ Icc (0 : ℝ) T,
      fderiv ℝ (g_cut r) (flowY r) = fderiv ℝ (g_k r) (flowY r) := fun r hr ↦ by
    have hlt : ‖flowY r - xBar r‖ < r_agree := (hy₀_traj r hr).1
    have hopen : IsOpen {w : ℝ × ℝ | ‖w - xBar r‖ < r_agree} :=
      isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    have hev : g_cut r =ᶠ[𝓝 (flowY r)] g_k r :=
      Filter.mem_of_superset (hopen.mem_nhds hlt) fun w (hw : ‖w - xBar r‖ < r_agree) ↦
        hgc_agree r w hw.le
    exact hev.fderiv_eq
  have hr_ag_r4 : r_agree ≤ r_tub / 4 :=
    hr_ag_le.trans ((half_le_self hr₁.le).trans
      (hr₁_le.trans (hr₂_le.trans (min_le_left (r_tub / 4) (r₀ / 2)))))
  have hr₂_pos : 0 < r₂ := hr₁.trans_le hr₁_le
  have hr₀_nn : 0 ≤ r₀ := by
    linarith [hr₂_pos, hr₂_le.trans (min_le_right (r_tub / 4) (r₀ / 2))]
  have hr_ag_r0 : r_agree ≤ r₀ :=
    hr_ag_le.trans ((half_le_self hr₁.le).trans
      (hr₁_le.trans (hr₂_le.trans ((min_le_right (r_tub / 4) (r₀ / 2)).trans
        (half_le_self hr₀_nn)))))
  have hAy_bd : ∀ r ∈ Icc (0 : ℝ) T, ‖A_y r‖ ≤ 2 * L₀ := fun r hr ↦ by
    dsimp only [A_y]; rw [zero_add, hfd_agree r hr]
    have hr4 : ‖flowY r - xBar r‖ ≤ r_tub / 4 := (hy₀_traj r hr).1.le.trans hr_ag_r4
    exact (norm_clmToMat_le _).trans
      (mul_le_mul_of_nonneg_left (hg_pt r (flowY r) hr4).2 zero_le_two)
  have hy₀_euc : ‖y₀ - xBar 0‖ ≤ R_cap / c₁ := by
    rw [le_div_iff₀ hc₁, mul_comm]; exact (hP_equiv (y₀ - xBar 0)).trans hy₀
  let B_init : ℝ := T * C_g * Real.exp (L₀ * T)
  let δ_A : ℝ := 2 * (C_dg / (k : ℝ) + M₂ * ((R_cap / c₁ + T * (C_g / (k : ℝ))) *
    Real.exp (L₀ * T)))
  have hAy_diff : ∀ r ∈ Icc (0 : ℝ) T, ‖A_y r - A₀ r‖ ≤ δ_A := fun r hr ↦ by
    have hdr_eq : A_y r - A₀ r =
        clmToMat (fderiv ℝ (g_k r) (flowY r) - fderiv ℝ (f₀ r) (xBar r)) := by
      dsimp only [A_y]; rw [zero_add, hfd_agree r hr, hA₀_eq r hr, ← clmToMat_sub]
    rw [hdr_eq]
    have hnorm_yr : ‖flowY r - xBar r‖ ≤ r_tub / 4 := (hy₀_traj r hr).1.le.trans hr_ag_r4
    have hnorm_yr_r0 : ‖flowY r - xBar r‖ ≤ r₀ := (hy₀_traj r hr).1.le.trans hr_ag_r0
    have h1 : ‖fderiv ℝ (g_k r) (flowY r) - fderiv ℝ (f₀ r) (flowY r)‖ ≤ C_dg / (k : ℝ) :=
      (hg_pt r (flowY r) hnorm_yr).1
    have h2 : ‖fderiv ℝ (f₀ r) (flowY r) - fderiv ℝ (f₀ r) (xBar r)‖ ≤
        M₂ * ‖flowY r - xBar r‖ := by
      have hf₀_c2 : ContDiffOn ℝ 2 (Function.uncurry f₀) (univ ×ˢ U) :=
        hf₀_an.contDiffOn (n := 2) (isOpen_univ.prod hU).uniqueDiffOn
      have hpair : ContDiffOn ℝ 2 (fun w : ℝ × ℝ ↦ (r, w)) U :=
        contDiffOn_const.prodMk contDiffOn_id
      have hslice : ContDiffOn ℝ 2 (fun w ↦ f₀ r w) U :=
        hf₀_c2.comp hpair fun x hx ↦ ⟨trivial, hx⟩
      have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (f₀ r)) U := hslice.fderiv_of_isOpen hU (by norm_num)
      exact (convex_closedBall (xBar r) r₀).norm_image_sub_le_of_norm_fderiv_le
        (f := fderiv ℝ (f₀ r)) (C := M₂)
        (fun w hw ↦ (hfd_cd.contDiffAt (hU.mem_nhds (hU_r₀ r w (by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hw)))).differentiableAt
            one_ne_zero)
        (fun w hw ↦ (hf₀_bd r w (by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hw)).2.2)
        (Metric.mem_closedBall_self (hr_ag.le.trans hr_ag_r0))
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm_yr_r0)
    have h3 : ‖flowY r - xBar r‖ ≤ (R_cap / c₁ + T * (C_g / (k : ℝ))) * Real.exp (L₀ * T) :=
      (hy₀_traj r hr).2.trans (by gcongr)
    have htri : ‖fderiv ℝ (g_k r) (flowY r) - fderiv ℝ (f₀ r) (xBar r)‖ ≤
        C_dg / (k : ℝ) + M₂ * ((R_cap / c₁ + T * (C_g / (k : ℝ))) * Real.exp (L₀ * T)) :=
      calc ‖fderiv ℝ (g_k r) (flowY r) - fderiv ℝ (f₀ r) (xBar r)‖
          ≤ ‖fderiv ℝ (g_k r) (flowY r) - fderiv ℝ (f₀ r) (flowY r)‖ +
              ‖fderiv ℝ (f₀ r) (flowY r) - fderiv ℝ (f₀ r) (xBar r)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ C_dg / (k : ℝ) + M₂ * ‖flowY r - xBar r‖ := add_le_add h1 h2
        _ ≤ C_dg / (k : ℝ) + M₂ * ((R_cap / c₁ + T * (C_g / (k : ℝ))) * Real.exp (L₀ * T)) :=
            by gcongr
    exact (norm_clmToMat_le _).trans (mul_le_mul_of_nonneg_left htri zero_le_two)
  have hdys_diff : ‖M_y - TauCeti.dysonSeriesLeft A₀ T‖ ≤
      E_dys * (C_dg / (k : ℝ) +
        M₂ * ((R_cap / c₁ + T * (C_g / (k : ℝ))) * Real.exp (L₀ * T))) := by
    have hδ0 : 0 ≤ δ_A := by dsimp only [δ_A]; positivity
    have hraw := dysonSeriesLeft_sub_le hT.le (mul_nonneg zero_le_two hL₀0)
      (mul_nonneg zero_le_two hM₂0) hδ0 hAy_cont hA₀_cont hAy_bd hA₀_bd hAy_diff
    exact hraw.trans_eq (by rw [hE_dys_def]; dsimp only [δ_A]; ring)
  have hR_dys : E_dys * (M₂ * (R_cap / c₁ * Real.exp (L₀ * T))) ≤ η₀ / 4 := by
    have hE0 : 0 ≤ E_dys := by rw [hE_dys_def]; positivity
    have hden_pos : 0 < 4 * (E_dys * M₂ * Real.exp (L₀ * T) + 1) := by positivity
    have h1 : R_cap * (4 * (E_dys * M₂ * Real.exp (L₀ * T) + 1)) ≤ η₀ * c₁ :=
      (le_div_iff₀ hden_pos).mp hR_cap_bd
    have hle1 : R_cap * (E_dys * M₂ * Real.exp (L₀ * T)) ≤
        R_cap * (E_dys * M₂ * Real.exp (L₀ * T) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hR0
    have hle2 : R_cap * (E_dys * M₂ * Real.exp (L₀ * T) + 1) ≤ η₀ * c₁ / 4 := by linarith
    calc E_dys * (M₂ * (R_cap / c₁ * Real.exp (L₀ * T)))
        = (R_cap * (E_dys * M₂ * Real.exp (L₀ * T))) / c₁ := by ring
      _ ≤ (η₀ * c₁ / 4) / c₁ := div_le_div_of_nonneg_right (hle1.trans hle2) hc₁.le
      _ = η₀ / 4 := by field_simp [hc₁.ne']
  have hlt_eta : ‖M_y - TauCeti.dysonSeriesLeft A₀ T‖ < η₀ := by
    calc ‖M_y - TauCeti.dysonSeriesLeft A₀ T‖
        ≤ E_dys * (C_dg / (k : ℝ) + M₂ * ((R_cap / c₁ + T * (C_g / (k : ℝ))) *
            Real.exp (L₀ * T))) := hdys_diff
      _ = E_dys * (C_dg / (k : ℝ) + M₂ * (T * C_g * Real.exp (L₀ * T) / (k : ℝ))) +
            E_dys * (M₂ * (R_cap / c₁ * Real.exp (L₀ * T))) := by ring
      _ ≤ η₀ / 4 + η₀ / 4 := add_le_add hE_dys_le hR_dys
      _ < η₀ := by linarith
  exact ⟨M_y, hfd_raw, hlt_eta⟩

private lemma contraction_fixed_point_posDef_ball
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) {c₁ c₂ θ theta1 η₀ R_cap : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (htheta1_pos : 0 < theta1) (htheta1_lt : theta1 < 1)
    (htheta1_eq : theta1 = (1 + θ) / 2) (hη₀_bd : η₀ ≤ (1 - θ) * c₁ / (8 * c₂))
    (hR_cap : 0 < R_cap) {x₀ : ℝ × ℝ} {M₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (hP_equiv : ∀ v : ℝ × ℝ,
      c₁ * ‖v‖ ≤ Real.sqrt (dotProduct ![v.1, v.2] (P *ᵥ ![v.1, v.2])) ∧
      Real.sqrt (dotProduct ![v.1, v.2] (P *ᵥ ![v.1, v.2])) ≤ c₂ * ‖v‖)
    (hP_contr : ∀ v : ℝ × ℝ,
      Real.sqrt (dotProduct ![(prodMatrixCLM M₀ v).1, (prodMatrixCLM M₀ v).2]
        (P *ᵥ ![(prodMatrixCLM M₀ v).1, (prodMatrixCLM M₀ v).2])) ≤
        θ * Real.sqrt (dotProduct ![v.1, v.2] (P *ᵥ ![v.1, v.2])))
    {Pi_k : ℝ × ℝ → ℝ × ℝ} (hPi_cont : Continuous Pi_k)
    (hPi_mon : ∀ y : ℝ × ℝ,
      Real.sqrt (dotProduct ![(y - x₀).1, (y - x₀).2] (P *ᵥ ![(y - x₀).1, (y - x₀).2])) ≤ R_cap →
      ∃ M_y : Matrix (Fin 2) (Fin 2) ℝ,
        HasFDerivAt Pi_k (prodMatrixCLM M_y) y ∧ ‖M_y - M₀‖ < η₀)
    (hPi_x0 : Real.sqrt (dotProduct ![(Pi_k x₀ - x₀).1, (Pi_k x₀ - x₀).2]
        (P *ᵥ ![(Pi_k x₀ - x₀).1, (Pi_k x₀ - x₀).2])) ≤ (1 - theta1) * R_cap) :
    ∃ yStar : ℝ × ℝ,
      Real.sqrt (dotProduct ![(yStar - x₀).1, (yStar - x₀).2]
        (P *ᵥ ![(yStar - x₀).1, (yStar - x₀).2])) ≤ R_cap ∧
      Pi_k yStar = yStar ∧
      Real.sqrt (dotProduct ![(yStar - x₀).1, (yStar - x₀).2]
        (P *ᵥ ![(yStar - x₀).1, (yStar - x₀).2])) ≤
        Real.sqrt (dotProduct ![(Pi_k x₀ - x₀).1, (Pi_k x₀ - x₀).2]
          (P *ᵥ ![(Pi_k x₀ - x₀).1, (Pi_k x₀ - x₀).2])) / (1 - theta1) := by
  let normP : ℝ × ℝ → ℝ := fun v ↦ Real.sqrt (dotProduct ![v.1, v.2] (P *ᵥ ![v.1, v.2]))
  let B_P : Set (ℝ × ℝ) := {y : ℝ × ℝ | normP (y - x₀) ≤ R_cap}
  have hBP_conv : Convex ℝ B_P := by
    intro u hu v hv a b ha hb hab
    have hsub : (a • u + b • v) - x₀ = a • (u - x₀) + b • (v - x₀) := by
      calc (a • u + b • v) - x₀
          = (a • u + b • v) - (a + b) • x₀ := by rw [hab, one_smul]
        _ = a • (u - x₀) + b • (v - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
    change normP ((a • u + b • v) - x₀) ≤ R_cap
    rw [hsub]
    calc normP (a • (u - x₀) + b • (v - x₀))
        ≤ normP (a • (u - x₀)) + normP (b • (v - x₀)) := posDef_norm_triangle P hP _ _
      _ = a * normP (u - x₀) + b * normP (v - x₀) := by
          dsimp only [normP]
          rw [posDef_norm_smul_nonneg P ha, posDef_norm_smul_nonneg P hb]
      _ ≤ a * R_cap + b * R_cap := add_le_add (mul_le_mul_of_nonneg_left hu ha)
          (mul_le_mul_of_nonneg_left hv hb)
      _ = R_cap := by rw [← add_mul, hab, one_mul]
  have hcontr : ∀ u ∈ B_P, ∀ v ∈ B_P, normP (Pi_k u - Pi_k v) ≤ theta1 * normP (u - v) := by
    intro u hu v hv
    let H : ℝ × ℝ → ℝ × ℝ := fun y ↦ Pi_k y - prodMatrixCLM M₀ y
    have hmvt := hBP_conv.norm_image_sub_le_of_norm_fderiv_le (f := H) (C := 2 * η₀)
      (fun y hy ↦ by
        obtain ⟨M_y, hfd, _⟩ := hPi_mon y hy
        exact (hfd.sub (prodMatrixCLM M₀).hasFDerivAt).differentiableAt)
      (fun y hy ↦ by
        obtain ⟨M_y, hfd, hlt⟩ := hPi_mon y hy
        have hfdH : fderiv ℝ H y = prodMatrixCLM (M_y - M₀) := by
          have hfd_sub : HasFDerivAt H (prodMatrixCLM M_y - prodMatrixCLM M₀) y :=
            hfd.sub (prodMatrixCLM M₀).hasFDerivAt
          rw [hfd_sub.fderiv]
          ext <;> simp [prodMatrixCLM_apply]
        rw [hfdH]
        exact (norm_prodMatrixCLM_le _).trans (mul_le_mul_of_nonneg_left hlt.le zero_le_two))
      hv hu
    have hH_eq : H u - H v = (Pi_k u - Pi_k v) - prodMatrixCLM M₀ (u - v) := by
      dsimp only [H]; rw [map_sub]; abel
    rw [hH_eq] at hmvt
    have hrem_P : normP ((Pi_k u - Pi_k v) - prodMatrixCLM M₀ (u - v)) ≤
        (1 - theta1) * normP (u - v) := by
      have hmul_bd : c₂ * (2 * η₀) ≤ (1 - theta1) * c₁ := by
        have h2 : η₀ * (8 * c₂) ≤ (1 - θ) * c₁ :=
          (le_div_iff₀ (mul_pos (by norm_num) hc₂)).mp hη₀_bd
        have h1θ : 1 - theta1 = (1 - θ) / 2 := by rw [htheta1_eq]; ring
        have hpos : 0 ≤ (1 - θ) * c₁ := by nlinarith [htheta1_lt, htheta1_eq, hc₁]
        have h3 : (1 - θ) * c₁ / 4 ≤ (1 - θ) / 2 * c₁ := by linarith
        calc c₂ * (2 * η₀) = (η₀ * (8 * c₂)) / 4 := by ring
          _ ≤ (1 - θ) * c₁ / 4 := div_le_div_of_nonneg_right h2 (by norm_num)
          _ ≤ (1 - θ) / 2 * c₁ := h3
          _ = (1 - theta1) * c₁ := by rw [h1θ]
      calc normP ((Pi_k u - Pi_k v) - prodMatrixCLM M₀ (u - v))
          ≤ c₂ * ‖(Pi_k u - Pi_k v) - prodMatrixCLM M₀ (u - v)‖ := (hP_equiv _).2
        _ ≤ c₂ * (2 * η₀ * ‖u - v‖) := mul_le_mul_of_nonneg_left hmvt hc₂.le
        _ = (c₂ * (2 * η₀)) * ‖u - v‖ := by ring
        _ ≤ ((1 - theta1) * c₁) * ‖u - v‖ := by gcongr
        _ = (1 - theta1) * (c₁ * ‖u - v‖) := by ring
        _ ≤ (1 - theta1) * normP (u - v) :=
            mul_le_mul_of_nonneg_left (hP_equiv (u - v)).1 (by linarith)
    calc normP (Pi_k u - Pi_k v)
        ≤ normP (prodMatrixCLM M₀ (u - v)) +
            normP ((Pi_k u - Pi_k v) - prodMatrixCLM M₀ (u - v)) := by
          have htri := posDef_norm_triangle P hP (prodMatrixCLM M₀ (u - v))
            ((Pi_k u - Pi_k v) - prodMatrixCLM M₀ (u - v))
          simpa only [add_sub_cancel] using htri
      _ ≤ θ * normP (u - v) + (1 - theta1) * normP (u - v) := add_le_add (hP_contr (u - v)) hrem_P
      _ = theta1 * normP (u - v) := by rw [htheta1_eq]; ring
  have h0_BP : x₀ ∈ B_P := by
    change normP (x₀ - x₀) ≤ R_cap
    simp [normP, hR_cap.le]
  let y_seq : ℕ → ℝ × ℝ := fun n ↦ Pi_k^[n] x₀
  have hy_succ : ∀ m : ℕ, y_seq (m + 1) = Pi_k (y_seq m) := fun m ↦
    Function.iterate_succ_apply' Pi_k m x₀
  have hy_seq_prop : ∀ n : ℕ, y_seq n ∈ B_P ∧
      normP (y_seq (n + 1) - y_seq n) ≤ theta1 ^ n * normP (Pi_k x₀ - x₀) := by
    intro n
    induction n with
    | zero => exact ⟨h0_BP, by simp [y_seq]⟩
    | succ n ih =>
      have hy_next : y_seq (n + 1) ∈ B_P := by
        have htri : normP (y_seq (n + 1) - x₀) ≤
            normP (y_seq (n + 1) - Pi_k x₀) + normP (Pi_k x₀ - x₀) := by
          have h := posDef_norm_triangle P hP (y_seq (n + 1) - Pi_k x₀) (Pi_k x₀ - x₀)
          simpa only [sub_add_sub_cancel] using h
        have hc1 : normP (y_seq (n + 1) - Pi_k x₀) ≤ theta1 * normP (y_seq n - x₀) := by
          rw [hy_succ n]
          exact hcontr (y_seq n) ih.1 x₀ h0_BP
        change normP (y_seq (n + 1) - x₀) ≤ R_cap
        have hle_R : normP (y_seq n - x₀) ≤ R_cap := ih.1
        have hPi_x0' : normP (Pi_k x₀ - x₀) ≤ (1 - theta1) * R_cap := hPi_x0
        calc normP (y_seq (n + 1) - x₀)
            ≤ normP (y_seq (n + 1) - Pi_k x₀) + normP (Pi_k x₀ - x₀) := htri
          _ ≤ theta1 * R_cap + (1 - theta1) * R_cap := add_le_add
                (hc1.trans (mul_le_mul_of_nonneg_left hle_R htheta1_pos.le)) hPi_x0'
          _ = R_cap := by ring
      refine ⟨hy_next, ?_⟩
      rw [hy_succ (n + 1)]
      calc normP (Pi_k (y_seq (n + 1)) - y_seq (n + 1))
          = normP (Pi_k (y_seq (n + 1)) - Pi_k (y_seq n)) := by rw [hy_succ n]
        _ ≤ theta1 * normP (y_seq (n + 1) - y_seq n) := hcontr _ hy_next _ ih.1
        _ ≤ theta1 * (theta1 ^ n * normP (Pi_k x₀ - x₀)) :=
            mul_le_mul_of_nonneg_left ih.2 htheta1_pos.le
        _ = theta1 ^ (n + 1) * normP (Pi_k x₀ - x₀) := by rw [pow_succ']; ring
  have hy_cauchy : CauchySeq y_seq := by
    refine cauchySeq_of_le_geometric theta1 (normP (Pi_k x₀ - x₀) / c₁) htheta1_lt fun n ↦ ?_
    rw [dist_comm, dist_eq_norm]
    have h1 := (hP_equiv (y_seq (n + 1) - y_seq n)).1
    have h2 := (hy_seq_prop n).2
    calc ‖y_seq (n + 1) - y_seq n‖
        ≤ normP (y_seq (n + 1) - y_seq n) / c₁ := (le_div_iff₀' hc₁).mpr h1
      _ ≤ (theta1 ^ n * normP (Pi_k x₀ - x₀)) / c₁ := div_le_div_of_nonneg_right h2 hc₁.le
      _ = (normP (Pi_k x₀ - x₀) / c₁) * theta1 ^ n := by ring
  obtain ⟨yStar, hyStar_lim⟩ := cauchySeq_tendsto_of_complete hy_cauchy
  have hnormP_cont : Continuous normP := by
    refine Continuous.sqrt ?_
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    fun_prop
  have hyStar_BP : yStar ∈ B_P := le_of_tendsto
    (hnormP_cont.continuousAt.tendsto.comp (hyStar_lim.sub tendsto_const_nhds))
    (Eventually.of_forall fun n ↦ (hy_seq_prop n).1)
  have hyStar_fix : Pi_k yStar = yStar := tendsto_nhds_unique
    (hPi_cont.continuousAt.tendsto.comp hyStar_lim)
    ((hyStar_lim.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ hy_succ n)
  have hsum_le : ∀ n : ℕ, normP (y_seq n - x₀) ≤ normP (Pi_k x₀ - x₀) / (1 - theta1) := fun n ↦ by
    induction n with
    | zero =>
      change normP (x₀ - x₀) ≤ normP (Pi_k x₀ - x₀) / (1 - theta1)
      rw [sub_self, show normP (0 : ℝ × ℝ) = 0 by
        simp [normP, dotProduct, Matrix.mulVec, Fin.sum_univ_two]]
      exact div_nonneg (Real.sqrt_nonneg _) (sub_pos.mpr htheta1_lt).le
    | succ n ih =>
      have htri := posDef_norm_triangle P hP (y_seq (n + 1) - Pi_k x₀) (Pi_k x₀ - x₀)
      simp only [sub_add_sub_cancel] at htri
      have hc1 : normP (y_seq (n + 1) - Pi_k x₀) ≤ theta1 * normP (y_seq n - x₀) := by
        rw [hy_succ n]; exact hcontr (y_seq n) (hy_seq_prop n).1 x₀ h0_BP
      calc normP (y_seq (n + 1) - x₀)
          ≤ normP (y_seq (n + 1) - Pi_k x₀) + normP (Pi_k x₀ - x₀) := htri
        _ ≤ theta1 * (normP (Pi_k x₀ - x₀) / (1 - theta1)) + normP (Pi_k x₀ - x₀) :=
            add_le_add (hc1.trans (mul_le_mul_of_nonneg_left ih htheta1_pos.le)) le_rfl
        _ = normP (Pi_k x₀ - x₀) / (1 - theta1) := by
            have hne : 1 - theta1 ≠ 0 := by linarith
            field_simp [hne]; ring
  exact ⟨yStar, hyStar_BP, hyStar_fix, le_of_tendsto
    (hnormP_cont.continuousAt.tendsto.comp (hyStar_lim.sub tendsto_const_nhds))
    (Eventually.of_forall hsum_le)⟩

private lemma fastOscField_periodic_and_c1 {T omega₀ : ℝ} (hω_pos : 0 < omega₀)
    (hωT : omega₀ * T = 2 * Real.pi) (m k : ℕ) (hk1 : 1 ≤ k) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f₀ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hf₀_an : AnalyticOnNhd ℝ (Function.uncurry f₀) (univ ×ˢ U))
    (hf₀_per : ∀ t z, f₀ (t + T) z = f₀ t z)
    {A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hA_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (A j)) (univ ×ˢ U))
    (hB_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (B j)) (univ ×ˢ U))
    (hA_per : ∀ j < m, ∀ t z, A j (t + T) z = A j t z)
    (hB_per : ∀ j < m, ∀ t z, B j (t + T) z = B j t z) :
    let f_k : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun t z ↦ f₀ t z + fastOscHarmonicTerm omega₀ m k A B t z
    (∀ t z, f_k (t + T) z = f_k t z) ∧ ContDiffOn ℝ 1 (Function.uncurry f_k) (univ ×ˢ U) := by
  refine ⟨fun t z ↦ ?_, ?_⟩
  · dsimp only; rw [hf₀_per t z]; congr 1; simp only [fastOscHarmonicTerm_apply]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.mp hj
    have harg : ((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * (t + T) =
        ((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t + (((j + 1) * k : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [Nat.cast_mul]; linear_combination ((j + 1 : ℕ) : ℝ) * (k : ℝ) * hωT
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, hA_per j hjm t z,
      hB_per j hjm t z]
  · exact (hf₀_an.contDiffOn (n := 1) (isOpen_univ.prod hU).uniqueDiffOn).add
      (bogolyubovCorrector_contDiff_and_derivs hω_pos m hU hA_an hB_an k hk1).2.2.2.1

private lemma norm_sub_le_of_suspension_lip {v : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) (t : ℝ) (a b : ℝ × ℝ) :
    ‖v t a - v t b‖ ≤ (K : ℝ) * ‖a - b‖ := by
  have hprod : dist ((1 : ℝ), v t a) ((1 : ℝ), v t b) =
      max (dist (1 : ℝ) 1) (dist (v t a) (v t b)) := Prod.dist_eq
  calc ‖v t a - v t b‖
      = dist (v t a) (v t b) := (dist_eq_norm _ _).symm
    _ ≤ max (dist (1 : ℝ) 1) (dist (v t a) (v t b)) := le_max_right _ _
    _ = dist (TauCeti.timeDependentSuspension v (t, a))
          (TauCeti.timeDependentSuspension v (t, b)) := by
        rw [TauCeti.timeDependentSuspension_apply, TauCeti.timeDependentSuspension_apply, hprod]
    _ ≤ (K : ℝ) * dist (t, a) (t, b) := hv.dist_le_mul (t, a) (t, b)
    _ = (K : ℝ) * ‖a - b‖ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]

private lemma exists_fk_cutoff_along_orbit {T : ℝ} (hT : 0 < T) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f_k : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hfk_per : ∀ t z, f_k (t + T) z = f_k t z)
    (hfk_c1 : ContDiffOn ℝ 1 (Function.uncurry f_k) (univ ×ˢ U))
    {x_k : ℝ → ℝ × ℝ} (hx_k_sol : IsNonautPeriodicODESol T f_k x_k)
    (hx_k_U : ∀ t : ℝ, x_k t ∈ U) :
    ∃ r_xk > 0, ∃ (fk_cut : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (K_fk : ℝ≥0),
      LipschitzWith K_fk (TauCeti.timeDependentSuspension fk_cut) ∧
      ContDiff ℝ 1 (Function.uncurry fk_cut) ∧
      (∀ t z, ‖z - x_k t‖ ≤ r_xk / 8 → fk_cut t z = f_k t z) := by
  have hx_k_c1 : ContDiff ℝ 1 x_k := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hx_k_sol.2 t).differentiableAt, ?_⟩
    have hdx : deriv x_k = fun t ↦ f_k t (x_k t) := funext fun t ↦ (hx_k_sol.2 t).deriv
    rw [hdx, ← continuousOn_univ]
    exact hfk_c1.continuousOn.comp (continuous_id.prodMk hx_k_sol.continuous).continuousOn
      fun t _ ↦ ⟨trivial, hx_k_U t⟩
  obtain ⟨r_xk, hr_xk, hUxk⟩ := exists_radius_of_periodic_in_open hT hU hx_k_sol.continuous
    hx_k_sol.1 hx_k_U
  have htube_sub : {q : ℝ × (ℝ × ℝ) | ‖q.2 - x_k q.1‖ < 2 * (r_xk / 2)} ⊆ univ ×ˢ U :=
    fun q (hq : ‖q.2 - x_k q.1‖ < 2 * (r_xk / 2)) ↦
      ⟨trivial, hUxk q.1 q.2 (by linarith [hq])⟩
  obtain ⟨_, _, hcut⟩ := smooth_periodic_tube_extension (by positivity : 0 < r_xk / 4)
    (by linarith : r_xk / 4 < r_xk / 2)
  obtain ⟨fk_cut, _, hfk_cd, ⟨K_fk, hfk_lip⟩, hfk_agree, _⟩ :=
    hcut hT hx_k_c1 hx_k_sol.1 (hfk_c1.mono htube_sub) hfk_per
  exact ⟨r_xk, hr_xk, fk_cut, K_fk, hfk_lip, hfk_cd,
    fun t z hz ↦ hfk_agree t z (by linarith)⟩

private lemma bogolyubovCorrector_continuousOn {omega₀ : ℝ} (hω_pos : 0 < omega₀) (m : ℕ)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hA_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (A j)) (univ ×ˢ U))
    (hB_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (B j)) (univ ×ˢ U))
    (k : ℕ) (hk1 : 1 ≤ k) :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ bogolyubovCorrector omega₀ m k A B q.1 q.2)
      (univ ×ˢ U) :=
  (bogolyubovCorrector_contDiff_and_derivs hω_pos m hU hA_an hB_an k hk1).1.continuousOn

private lemma exists_rectified_tube_nhd
    {T omega₀ r₀ r_agree r_xk : ℝ} (hω_pos : 0 < omega₀)
    (hr_ag_r0 : r_agree ≤ r₀) (hr_xk : 0 < r_xk) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {m k : ℕ} (hk1 : 1 ≤ k) {A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hA_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (A j)) (univ ×ˢ U))
    (hB_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (B j)) (univ ×ˢ U))
    {xBar : ℝ → ℝ × ℝ} (hxBar_cont : Continuous xBar)
    (hU_r₀ : ∀ t : ℝ, ∀ y : ℝ × ℝ, ‖y - xBar t‖ ≤ r₀ → y ∈ U)
    {g_cut : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} {K_gc : ℝ≥0}
    (hgc_lip : LipschitzWith K_gc (TauCeti.timeDependentSuspension g_cut))
    {yStar : ℝ × ℝ} {y_k x_k : ℝ → ℝ × ℝ}
    (hy_k_eqOn : EqOn y_k (fun t ↦ TauCeti.timeDependentFlow g_cut hgc_lip 0 t yStar) (Icc 0 T))
    (hy_k_diff : ∀ t : ℝ, ‖y_k t - xBar t‖ < r_agree)
    (hx_k_def : x_k = fun t ↦ y_k t + bogolyubovCorrector omega₀ m k A B t (y_k t))
    (hx_k_cont : Continuous x_k) :
    ∃ V_y : Set (ℝ × ℝ), IsOpen V_y ∧ yStar ∈ V_y ∧ ∀ w ∈ V_y, ∀ t ∈ Icc (0 : ℝ) T,
      ‖TauCeti.timeDependentFlow g_cut hgc_lip 0 t w - xBar t‖ < r_agree ∧
      ‖TauCeti.timeDependentFlow g_cut hgc_lip 0 t w +
        bogolyubovCorrector omega₀ m k A B t (TauCeti.timeDependentFlow g_cut hgc_lip 0 t w) -
        x_k t‖ < r_xk / 8 := by
  have hPhi_cont : Continuous (fun p : ℝ × (ℝ × ℝ) ↦
      TauCeti.timeDependentFlow g_cut hgc_lip 0 p.1 p.2) :=
    (TauCeti.continuous_timeDependentFlow g_cut hgc_lip).comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  have hV1_open : IsOpen
      {p : ℝ × (ℝ × ℝ) | ‖TauCeti.timeDependentFlow g_cut hgc_lip 0 p.1 p.2 - xBar p.1‖ <
        r_agree} :=
    isOpen_lt (hPhi_cont.sub (hxBar_cont.comp continuous_fst)).norm continuous_const
  have hu_on_V1 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦
      bogolyubovCorrector omega₀ m k A B p.1
        (TauCeti.timeDependentFlow g_cut hgc_lip 0 p.1 p.2))
      {p : ℝ × (ℝ × ℝ) | ‖TauCeti.timeDependentFlow g_cut hgc_lip 0 p.1 p.2 - xBar p.1‖ <
        r_agree} := by
    have hto : MapsTo (fun p : ℝ × (ℝ × ℝ) ↦
        (p.1, TauCeti.timeDependentFlow g_cut hgc_lip 0 p.1 p.2))
        {p : ℝ × (ℝ × ℝ) | ‖TauCeti.timeDependentFlow g_cut hgc_lip 0 p.1 p.2 - xBar p.1‖ <
          r_agree}
        (univ ×ˢ U) := fun p hp ↦
      ⟨trivial, hU_r₀ p.1 _ ((le_of_lt hp).trans hr_ag_r0)⟩
    have hcomp := (bogolyubovCorrector_continuousOn hω_pos m hU hA_an hB_an k hk1).comp
      (continuous_fst.prodMk hPhi_cont).continuousOn hto
    dsimp only [Function.comp_def] at hcomp
    exact hcomp
  have hg_err_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦
      ‖TauCeti.timeDependentFlow g_cut hgc_lip 0 p.1 p.2 +
        bogolyubovCorrector omega₀ m k A B p.1
          (TauCeti.timeDependentFlow g_cut hgc_lip 0 p.1 p.2) - x_k p.1‖)
      {p : ℝ × (ℝ × ℝ) | ‖TauCeti.timeDependentFlow g_cut hgc_lip 0 p.1 p.2 - xBar p.1‖ <
        r_agree} :=
    ((hPhi_cont.continuousOn.add hu_on_V1).sub
      (hx_k_cont.comp continuous_fst).continuousOn).norm
  have hV2_open := hg_err_cont.isOpen_inter_preimage hV1_open (isOpen_Iio (a := r_xk / 8))
  have hIcc_sub : Icc (0 : ℝ) T ×ˢ ({yStar} : Set (ℝ × ℝ)) ⊆
      {p : ℝ × (ℝ × ℝ) | ‖TauCeti.timeDependentFlow g_cut hgc_lip 0 p.1 p.2 - xBar p.1‖ <
        r_agree} ∩
      (fun p : ℝ × (ℝ × ℝ) ↦
        ‖TauCeti.timeDependentFlow g_cut hgc_lip 0 p.1 p.2 +
          bogolyubovCorrector omega₀ m k A B p.1
            (TauCeti.timeDependentFlow g_cut hgc_lip 0 p.1 p.2) - x_k p.1‖) ⁻¹'
        Iio (r_xk / 8) := by
    rintro ⟨t, w⟩ ⟨ht, hw⟩
    rw [mem_singleton_iff] at hw; dsimp only at ht hw; rw [hw]
    have hpy : TauCeti.timeDependentFlow g_cut hgc_lip 0 t yStar = y_k t := (hy_k_eqOn ht).symm
    refine ⟨?_, ?_⟩
    · change ‖TauCeti.timeDependentFlow g_cut hgc_lip 0 t yStar - xBar t‖ < r_agree
      rw [hpy]; exact hy_k_diff t
    · change ‖TauCeti.timeDependentFlow g_cut hgc_lip 0 t yStar +
        bogolyubovCorrector omega₀ m k A B t
          (TauCeti.timeDependentFlow g_cut hgc_lip 0 t yStar) - x_k t‖ < r_xk / 8
      rw [hpy, hx_k_def, sub_self, norm_zero]; positivity
  obtain ⟨U_t, V_y, _, hVy_open, hUt_sub, hyStar_Vy, hUV_sub⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hV2_open hIcc_sub
  refine ⟨V_y, hVy_open, hyStar_Vy rfl, fun w hw t ht ↦ ?_⟩
  have hmem := hUV_sub (show (t, w) ∈ U_t ×ˢ V_y from ⟨hUt_sub ht, hw⟩)
  exact ⟨hmem.1, hmem.2⟩

private lemma rectified_flow_eventuallyEq_near
    {T omega₀ r_tub r₀ r_agree r_xk : ℝ} (hT : 0 < T) (hω_pos : 0 < omega₀)
    (hωT : omega₀ * T = 2 * Real.pi) (hr_ag_r4 : r_agree ≤ r_tub / 4)
    (hr_ag_r0 : r_agree ≤ r₀) (hr_xk : 0 < r_xk) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f₀ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} {m k : ℕ} (hk1 : 1 ≤ k)
    {A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hA_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (A j)) (univ ×ˢ U))
    (hB_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (B j)) (univ ×ˢ U))
    {xBar : ℝ → ℝ × ℝ} (hxBar_cont : Continuous xBar)
    (hU_r₀ : ∀ t : ℝ, ∀ y : ℝ × ℝ, ‖y - xBar t‖ ≤ r₀ → y ∈ U)
    {g_k g_cut fk_cut : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} {K_gc K_fk : ℝ≥0}
    (hgc_lip : LipschitzWith K_gc (TauCeti.timeDependentSuspension g_cut))
    (hgc_agree : ∀ t : ℝ, ∀ z : ℝ × ℝ, ‖z - xBar t‖ ≤ r_agree → g_cut t z = g_k t z)
    (hfk_lip : LipschitzWith K_fk (TauCeti.timeDependentSuspension fk_cut))
    {yStar : ℝ × ℝ} {y_k x_k : ℝ → ℝ × ℝ}
    (hfk_agree8 : ∀ t : ℝ, ∀ z : ℝ × ℝ, ‖z - x_k t‖ ≤ r_xk / 8 →
      fk_cut t z = f₀ t z + fastOscHarmonicTerm omega₀ m k A B t z)
    (hrect_ode : ∀ y : ℝ → ℝ × ℝ, ∀ t : ℝ, ‖y t - xBar t‖ ≤ r_tub / 4 →
      HasDerivAt y (g_k t (y t)) t →
      HasDerivAt (fun s ↦ y s + bogolyubovCorrector omega₀ m k A B s (y s))
        (f₀ t (y t + bogolyubovCorrector omega₀ m k A B t (y t)) +
          fastOscHarmonicTerm omega₀ m k A B t
            (y t + bogolyubovCorrector omega₀ m k A B t (y t))) t)
    (hy_k_eqOn : EqOn y_k (fun t ↦ TauCeti.timeDependentFlow g_cut hgc_lip 0 t yStar) (Icc 0 T))
    (hy_k_diff : ∀ t : ℝ, ‖y_k t - xBar t‖ < r_agree)
    (hx_k_def : x_k = fun t ↦ y_k t + bogolyubovCorrector omega₀ m k A B t (y_k t))
    (hx_k_cont : Continuous x_k) :
    TauCeti.timeDependentFlow fk_cut hfk_lip 0 T =ᶠ[𝓝 yStar]
      TauCeti.timeDependentFlow g_cut hgc_lip 0 T := by
  obtain ⟨V_y, hVy_open, hyStar_Vy, hVy_bd⟩ := exists_rectified_tube_nhd hω_pos hr_ag_r0 hr_xk hU
    hk1 hA_an hB_an hxBar_cont hU_r₀ hgc_lip hy_k_eqOn hy_k_diff hx_k_def hx_k_cont
  have hu_cont := bogolyubovCorrector_continuousOn hω_pos m hU hA_an hB_an k hk1
  refine Filter.mem_of_superset (hVy_open.mem_nhds hyStar_Vy) fun w hw ↦ ?_
  have hy_w_cont : Continuous (fun t ↦ TauCeti.timeDependentFlow g_cut hgc_lip 0 t w) :=
    (TauCeti.continuous_timeDependentFlow g_cut hgc_lip).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have hu_w_cont : ContinuousOn (fun t ↦ bogolyubovCorrector omega₀ m k A B t
      (TauCeti.timeDependentFlow g_cut hgc_lip 0 t w)) (Icc 0 T) := by
    have hcomp := hu_cont.comp (continuous_id.prodMk hy_w_cont).continuousOn fun t ht ↦
      ⟨trivial, hU_r₀ t _ ((hVy_bd w hw t ht).1.le.trans hr_ag_r0)⟩
    dsimp only [Function.comp_def] at hcomp
    exact hcomp
  have hx_w_cont : ContinuousOn (fun t ↦ TauCeti.timeDependentFlow g_cut hgc_lip 0 t w +
      bogolyubovCorrector omega₀ m k A B t
        (TauCeti.timeDependentFlow g_cut hgc_lip 0 t w)) (Icc 0 T) :=
    hy_w_cont.continuousOn.add hu_w_cont
  have hz_w_cont : Continuous (fun t ↦ TauCeti.timeDependentFlow fk_cut hfk_lip 0 t w) :=
    (TauCeti.continuous_timeDependentFlow fk_cut hfk_lip).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have hx_w0 : TauCeti.timeDependentFlow g_cut hgc_lip 0 0 w +
      bogolyubovCorrector omega₀ m k A B 0 (TauCeti.timeDependentFlow g_cut hgc_lip 0 0 w) = w := by
    rw [TauCeti.timeDependentFlow_self, bogolyubovCorrector_zero_left, add_zero]
  have hz_w0 : TauCeti.timeDependentFlow fk_cut hfk_lip 0 0 w = w :=
    TauCeti.timeDependentFlow_self _ _ _ _
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun t ↦ (TauCeti.timeDependentFlow g_cut hgc_lip 0 t w +
      bogolyubovCorrector omega₀ m k A B t (TauCeti.timeDependentFlow g_cut hgc_lip 0 t w)) -
      TauCeti.timeDependentFlow fk_cut hfk_lip 0 t w)
    (f' := fun t ↦ fk_cut t (TauCeti.timeDependentFlow g_cut hgc_lip 0 t w +
        bogolyubovCorrector omega₀ m k A B t (TauCeti.timeDependentFlow g_cut hgc_lip 0 t w)) -
      fk_cut t (TauCeti.timeDependentFlow fk_cut hfk_lip 0 t w))
    (a := 0) (b := T) (δ := 0) (K := (K_fk : ℝ)) (ε := 0)
    (hx_w_cont.sub hz_w_cont.continuousOn)
    (fun t ht ↦ by
      have hbd := hVy_bd w hw t (Ico_subset_Icc_self ht)
      have hy_d : HasDerivAt (fun s ↦ TauCeti.timeDependentFlow g_cut hgc_lip 0 s w)
          (g_k t (TauCeti.timeDependentFlow g_cut hgc_lip 0 t w)) t := by
        have hd := TauCeti.hasDerivAt_timeDependentFlow g_cut hgc_lip 0 t w
        rwa [hgc_agree t _ hbd.1.le] at hd
      have hx_d := hrect_ode (fun s ↦ TauCeti.timeDependentFlow g_cut hgc_lip 0 s w) t
        (hbd.1.le.trans hr_ag_r4) hy_d
      rw [← hfk_agree8 t _ hbd.2.le] at hx_d
      have hz_d := TauCeti.hasDerivAt_timeDependentFlow fk_cut hfk_lip 0 t w
      exact (hx_d.sub hz_d).hasDerivWithinAt)
    (by rw [hx_w0, hz_w0, sub_self, norm_zero])
    (fun t _ ↦ by
      rw [add_zero]
      exact norm_sub_le_of_suspension_lip hfk_lip t _ _)
    T ⟨hT.le, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at hgr
  have hxz := sub_eq_zero.mp (norm_le_zero_iff.mp hgr)
  rw [bogolyubovCorrector_period_left hωT, add_zero] at hxz
  exact hxz.symm

private lemma monodromy_eq_of_rectification
    {T omega₀ r_tub r₀ r_agree : ℝ} (hT : 0 < T) (hω_pos : 0 < omega₀)
    (hωT : omega₀ * T = 2 * Real.pi) (hr_ag_r4 : r_agree ≤ r_tub / 4)
    (hr_ag_r0 : r_agree ≤ r₀) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f₀ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hf₀_an : AnalyticOnNhd ℝ (Function.uncurry f₀) (univ ×ˢ U))
    (hf₀_per : ∀ t z, f₀ (t + T) z = f₀ t z)
    {m k : ℕ} (hk1 : 1 ≤ k) {A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hA_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (A j)) (univ ×ˢ U))
    (hB_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (B j)) (univ ×ˢ U))
    (hA_per : ∀ j < m, ∀ t z, A j (t + T) z = A j t z)
    (hB_per : ∀ j < m, ∀ t z, B j (t + T) z = B j t z)
    {xBar : ℝ → ℝ × ℝ} (hxBar_cont : Continuous xBar)
    (hU_r₀ : ∀ t : ℝ, ∀ y : ℝ × ℝ, ‖y - xBar t‖ ≤ r₀ → y ∈ U)
    {g_k g_cut : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} {K_gc : ℝ≥0}
    (hgc_lip : LipschitzWith K_gc (TauCeti.timeDependentSuspension g_cut))
    (hgc_agree : ∀ t : ℝ, ∀ z : ℝ × ℝ, ‖z - xBar t‖ ≤ r_agree → g_cut t z = g_k t z)
    (hrect_ode : ∀ y : ℝ → ℝ × ℝ, ∀ t : ℝ, ‖y t - xBar t‖ ≤ r_tub / 4 →
      HasDerivAt y (g_k t (y t)) t →
      HasDerivAt (fun s ↦ y s + bogolyubovCorrector omega₀ m k A B s (y s))
        (f₀ t (y t + bogolyubovCorrector omega₀ m k A B t (y t)) +
          fastOscHarmonicTerm omega₀ m k A B t
            (y t + bogolyubovCorrector omega₀ m k A B t (y t))) t)
    {yStar : ℝ × ℝ} {y_k x_k : ℝ → ℝ × ℝ}
    (hy_k_eqOn : EqOn y_k (fun t ↦ TauCeti.timeDependentFlow g_cut hgc_lip 0 t yStar) (Icc 0 T))
    (hy_k_diff : ∀ t : ℝ, ‖y_k t - xBar t‖ < r_agree)
    (hx_k_def : x_k = fun t ↦ y_k t + bogolyubovCorrector omega₀ m k A B t (y_k t))
    (hx_k_sol : IsNonautPeriodicODESol T
      (fun t z ↦ f₀ t z + fastOscHarmonicTerm omega₀ m k A B t z) x_k)
    (hx_k_U : ∀ t : ℝ, x_k t ∈ U)
    {M_y : Matrix (Fin 2) (Fin 2) ℝ}
    (hPi_fd : HasFDerivAt (TauCeti.timeDependentFlow g_cut hgc_lip 0 T)
      (prodMatrixCLM M_y) yStar) :
    TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
      let vec := fderiv ℝ
        (fun z ↦ (fun t z ↦ f₀ t z + fastOscHarmonicTerm omega₀ m k A B t z)
          (projIcc 0 T hT.le t) z)
        (x_k (projIcc 0 T hT.le t)) (if j = 0 then (1, 0) else (0, 1))
      if i = 0 then vec.1 else vec.2) T 0 = M_y := by
  let f_k : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun t z ↦ f₀ t z + fastOscHarmonicTerm omega₀ m k A B t z
  let M_k : Matrix (Fin 2) (Fin 2) ℝ := TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
    let vec := fderiv ℝ (fun z ↦ f_k (projIcc 0 T hT.le t) z)
      (x_k (projIcc 0 T hT.le t)) (if j = 0 then (1, 0) else (0, 1))
    if i = 0 then vec.1 else vec.2) T 0
  obtain ⟨hfk_per, hfk_c1⟩ := fastOscField_periodic_and_c1 hω_pos hωT m k hk1 hU hf₀_an hf₀_per
    hA_an hB_an hA_per hB_per
  obtain ⟨r_xk, hr_xk, fk_cut, K_fk, hfk_lip, hfk_cd, hfk_agree8⟩ :=
    exists_fk_cutoff_along_orbit hT hU hfk_per hfk_c1 hx_k_sol hx_k_U
  have hx0_eq : x_k 0 = yStar := by
    have hy0 : y_k 0 = TauCeti.timeDependentFlow g_cut hgc_lip 0 0 yStar :=
      hy_k_eqOn (left_mem_Icc.mpr hT.le)
    rw [TauCeti.timeDependentFlow_self] at hy0
    rw [hx_k_def]; dsimp only
    rw [bogolyubovCorrector_zero_left, add_zero, hy0]
  have hPhi_fd : HasFDerivAt (TauCeti.timeDependentFlow fk_cut hfk_lip 0 T)
      (prodMatrixCLM M_k) yStar := by
    rw [← hx0_eq]
    exact fderiv_timeDependentFlow_period_eq_monodromy hT hfk_lip hfk_cd hx_k_sol
      (fun t _ ↦ ⟨r_xk / 8, by positivity, fun w hw ↦
        hfk_agree8 t w (by simpa [Metric.mem_ball, dist_eq_norm] using hw.le)⟩)
      (fun t ↦ by
        rw [hfk_agree8 t (x_k t) (by rw [sub_self, norm_zero]; positivity)]
        exact hx_k_sol.2 t)
  have hev_flow : TauCeti.timeDependentFlow fk_cut hfk_lip 0 T =ᶠ[𝓝 yStar]
      TauCeti.timeDependentFlow g_cut hgc_lip 0 T :=
    rectified_flow_eventuallyEq_near hT hω_pos hωT hr_ag_r4 hr_ag_r0 hr_xk hU hk1 hA_an hB_an
      hxBar_cont hU_r₀ hgc_lip hgc_agree hfk_lip hfk_agree8 hrect_ode hy_k_eqOn hy_k_diff hx_k_def
      hx_k_sol.continuous
  have heq_clm : prodMatrixCLM M_k = prodMatrixCLM M_y :=
    (hPhi_fd.congr_of_eventuallyEq hev_flow.symm).unique hPi_fd
  simpa only [clmToMat_prodMatrixCLM] using congrArg clmToMat heq_clm

end BogolyubovHelpers

section BogolyubovAveragingMain

/-- **Commensurable Bogolyubov averaging persistence and orbital asymptotic stability**:
for any `T`-periodic `C^ω` planar system `x' = f₀(t, x)` on `ℝ × U` admitting a `T`-periodic
solution `xBar` inside `U` whose period-`T` variational monodromy matrix `M₀` satisfies the strict
Schur–Cohn inequalities `|M₀.det| < 1` and `|M₀.trace| < 1 + M₀.det`, and for any commensurable
fast-oscillating trigonometric harmonic perturbation (`omega₀ * T = 2 * π`), there exist `C ≥ 0`
and `K₀ ≥ 1` such that for all `k ≥ K₀` the perturbed system admits a `T`-periodic solution `x_k`
in `U` within `C / k` of `xBar` retaining strict Schur–Cohn monodromy and local asymptotic
stability on `Set.Ici t₀` for every `t₀ : ℝ`. -/
theorem exists_asymptoticallyStable_periodic_sol_of_fastOscAveraging
    {T omega₀ : ℝ} (hT : 0 < T) (hω_pos : 0 < omega₀) (hωT : omega₀ * T = 2 * Real.pi)
    (m : ℕ) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f₀ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hf₀_an : AnalyticOnNhd ℝ (Function.uncurry f₀) (univ ×ˢ U))
    (hf₀_per : ∀ t z, f₀ (t + T) z = f₀ t z)
    {A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hA_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (A j)) (univ ×ˢ U))
    (hB_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (B j)) (univ ×ˢ U))
    (hA_per : ∀ j < m, ∀ t z, A j (t + T) z = A j t z)
    (hB_per : ∀ j < m, ∀ t z, B j (t + T) z = B j t z)
    {xBar : ℝ → ℝ × ℝ} (hxBar_per : IsNonautPeriodicODESol T f₀ xBar)
    (hxBar_U : ∀ t ∈ Icc (0 : ℝ) T, xBar t ∈ U)
    (hSC : let M₀ := TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
        let vec := fderiv ℝ (fun z ↦ f₀ (projIcc 0 T hT.le t) z)
          (xBar (projIcc 0 T hT.le t)) (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2) T 0;
      |M₀.det| < 1 ∧ |M₀.trace| < 1 + M₀.det) :
    ∃ (C : ℝ) (K₀ : ℕ), 0 ≤ C ∧ 1 ≤ K₀ ∧ ∀ k ≥ K₀, ∃ x_k : ℝ → ℝ × ℝ,
      let f_k : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun t z ↦ f₀ t z + fastOscHarmonicTerm omega₀ m k A B t z
      IsNonautPeriodicODESol T f_k x_k ∧
      (∀ t : ℝ, x_k t ∈ U) ∧
      (∀ t : ℝ, ‖x_k t - xBar t‖ ≤ C / (k : ℝ)) ∧
      (let M_k := TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
          let vec := fderiv ℝ (fun z ↦ f_k (projIcc 0 T hT.le t) z)
            (x_k (projIcc 0 T hT.le t)) (if j = 0 then (1, 0) else (0, 1))
          if i = 0 then vec.1 else vec.2) T 0;
        |M_k.det| < 1 ∧ |M_k.trace| < 1 + M_k.det) ∧
      ∀ t₀ : ℝ, IsNonautAsymptoticallyStableOn f_k x_k t₀ := by
  have hxBar_U_all : ∀ t : ℝ, xBar t ∈ U := fun t ↦ by
    obtain ⟨j, hj⟩ := periodic_shift_mem_Icc_ba hT t
    rw [(hxBar_per.1.sub_int_mul_eq j).symm]
    exact hxBar_U _ hj
  have hf₀_c1 : ContDiffOn ℝ 1 (Function.uncurry f₀) (univ ×ˢ U) :=
    hf₀_an.contDiffOn (n := 1) (isOpen_univ.prod hU).uniqueDiffOn
  have hxBar_c1 : ContDiff ℝ 1 xBar := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hxBar_per.2 t).differentiableAt, ?_⟩
    have hdx : deriv xBar = fun t ↦ f₀ t (xBar t) := funext fun t ↦ (hxBar_per.2 t).deriv
    rw [hdx, ← continuousOn_univ]
    exact hf₀_c1.continuousOn.comp (continuous_id.prodMk hxBar_per.continuous).continuousOn
      fun t _ ↦ ⟨trivial, hxBar_U_all t⟩
  obtain ⟨r₀, hr₀, hU_r₀, M₂, hM₂0, hf₀_bd⟩ :=
    exists_tube_bounds_f0 hT hU hf₀_an hf₀_per hxBar_per hxBar_U
  obtain ⟨r_tub, C_u, C_g, C_dg, _, L₀, K₁, hr_tub, hCu0, hCg0, hCdg0, _, hL₀0, hK₁_ge,
      hrect_k⟩ := exists_bogolyubov_rectification_field hT hω_pos hωT m hU hf₀_an hf₀_per
    hA_an hB_an hA_per hB_per hxBar_per hxBar_U
  let A₀ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of fun i j : Fin 2 ↦
    let vec := fderiv ℝ (fun z ↦ f₀ (projIcc 0 T hT.le t) z)
      (xBar (projIcc 0 T hT.le t)) (if j = 0 then (1, 0) else (0, 1))
    if i = 0 then vec.1 else vec.2
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ := TauCeti.dysonSeriesLeft A₀ T
  have hSC' : |M₀.det| < 1 ∧ |M₀.trace| < 1 + M₀.det := by
    simpa only [M₀, ← TauCeti.monodromyOp_zero_right A₀ T] using hSC
  have hA₀_cont : Continuous A₀ := by
    refine continuous_matrix fun i j ↦ ?_
    have hDf := continuousOn_fderiv_snd_univ_prod hU hf₀_c1
    have hpath : Continuous (fun r : ℝ ↦
        ((projIcc 0 T hT.le r : ℝ), xBar (projIcc 0 T hT.le r))) :=
      (continuous_subtype_val.comp (continuous_projIcc (h := hT.le))).prodMk
        (hxBar_per.continuous.comp (continuous_subtype_val.comp (continuous_projIcc (h := hT.le))))
    have hto : MapsTo (fun r : ℝ ↦ ((projIcc 0 T hT.le r : ℝ), xBar (projIcc 0 T hT.le r)))
        univ (univ ×ˢ U) := fun r _ ↦ ⟨trivial, hxBar_U _ (projIcc 0 T hT.le r).2⟩
    have hcomp := (ContinuousLinearMap.apply ℝ (ℝ × ℝ)
      (if j = 0 then (1, 0) else (0, 1))).continuous.comp_continuousOn
      (hDf.comp hpath.continuousOn hto)
    have hproj : Continuous (fun p : ℝ × ℝ ↦ if i = 0 then p.1 else p.2) := by
      fin_cases i <;> [exact continuous_fst; exact continuous_snd]
    exact continuousOn_univ.mp (hproj.continuousOn.comp hcomp (mapsTo_univ _ _))
  have hA₀_eq : ∀ t ∈ Icc (0 : ℝ) T, A₀ t = clmToMat (fderiv ℝ (f₀ t) (xBar t)) := fun t ht ↦ by
    ext i j
    simp only [A₀, clmToMat, Matrix.of_apply, projIcc_of_mem hT.le ht]
  have hA₀_bd : ∀ t ∈ Icc (0 : ℝ) T, ‖A₀ t‖ ≤ 2 * M₂ := fun t ht ↦ by
    rw [hA₀_eq t ht]
    exact (norm_clmToMat_le _).trans (mul_le_mul_of_nonneg_left
      (hf₀_bd t (xBar t) (by rw [sub_self, norm_zero]; exact hr₀.le)).2.1 zero_le_two)
  obtain ⟨η_sc, hη_sc, hSC_ball⟩ := schurCohn_open_ball hSC'.1 hSC'.2
  obtain ⟨P, θ, hP, ⟨hθ0, hθ1⟩, hP_contr⟩ := exists_posDef_norm_mulVec_le_of_schurCohn hSC'.1 hSC'.2
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hP_equiv⟩ := prodFinTwo_posDef_norm_equiv P hP
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  let theta1 : ℝ := (1 + θ) / 2
  have htheta1_pos : 0 < theta1 := by dsimp only [theta1]; linarith
  have htheta1_lt : theta1 < 1 := by dsimp only [theta1]; linarith
  let η₀ : ℝ := min η_sc ((1 - θ) * c₁ / (8 * c₂))
  have hη₀ : 0 < η₀ := lt_min hη_sc (by positivity)
  let r₂ : ℝ := min (r_tub / 4) (r₀ / 2)
  have hr₂ : 0 < r₂ := lt_min (by positivity) (by positivity)
  let r₁ : ℝ := r₂ / 2
  have hr₁ : 0 < r₁ := half_pos hr₂
  have hr₁₂ : r₁ < r₂ := half_lt_self hr₂
  let r_agree : ℝ := r₁ / 2
  have hr_ag : 0 < r_agree := half_pos hr₁
  let E_dys : ℝ := 2 * T * Real.exp ((2 * L₀ + 2 * M₂) * T)
  let R_cap : ℝ := min (c₁ * r_agree / (4 * Real.exp (L₀ * T)))
    (η₀ * c₁ / (4 * (E_dys * M₂ * Real.exp (L₀ * T) + 1)))
  have hR_cap : 0 < R_cap := lt_min (by positivity) (by positivity)
  let C_y : ℝ := (c₂ * T * C_g * Real.exp (L₀ * T) / (c₁ * (1 - theta1)) + T * C_g) *
    Real.exp (L₀ * T)
  have hCy0 : 0 ≤ C_y := by positivity
  let C : ℝ := C_y + C_u
  have hC0 : 0 ≤ C := add_nonneg hCy0 hCu0
  let B_dys : ℝ := E_dys * (C_dg + M₂ * (T * C_g * Real.exp (L₀ * T)))
  let B_fix : ℝ := c₂ * (T * C_g * Real.exp (L₀ * T))
  let B_ag : ℝ := T * C_g * Real.exp (L₀ * T)
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt
    (max (4 * B_dys / η₀) (max (B_fix / ((1 - theta1) * R_cap)) (4 * B_ag / r_agree)) + (K₁ : ℝ))
  let K₀ : ℕ := max K₁ K₂
  have hK₀_ge : 1 ≤ K₀ := hK₁_ge.trans (le_max_left K₁ K₂)
  refine ⟨C, K₀, hC0, hK₀_ge, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := hK₀_ge.trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk_K1 : K₁ ≤ k := (le_max_left K₁ K₂).trans hk
  have hk_gt : max (4 * B_dys / η₀) (max (B_fix / ((1 - theta1) * R_cap)) (4 * B_ag / r_agree)) <
      (k : ℝ) := by
    have hK2_le : (K₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_right K₁ K₂).trans hk
    linarith [hK₂, show (0 : ℝ) ≤ (K₁ : ℝ) by positivity]
  have hE_dys_le : E_dys * (C_dg / (k : ℝ) + M₂ * (T * C_g * Real.exp (L₀ * T) / (k : ℝ))) ≤
      η₀ / 4 := by
    have hlt1 : 4 * B_dys / η₀ < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk_gt
    have hbd1 : B_dys ≤ (η₀ / 4) * (k : ℝ) := by
      rw [div_lt_iff₀ hη₀] at hlt1; linarith
    have h1 : B_dys / (k : ℝ) ≤ η₀ / 4 := (div_le_iff₀ hk_pos).mpr hbd1
    refine (le_of_eq ?_).trans h1
    dsimp only [B_dys]; ring
  have hPi_x0_bd : c₂ * (T * C_g * Real.exp (L₀ * T) / (k : ℝ)) ≤ (1 - theta1) * R_cap := by
    have hlt2 : B_fix / ((1 - theta1) * R_cap) < (k : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hk_gt
    have hden : 0 < (1 - theta1) * R_cap := mul_pos (by linarith) hR_cap
    rw [div_lt_iff₀ hden] at hlt2
    have hbd2 : B_fix ≤ (1 - theta1) * R_cap * (k : ℝ) := by linarith
    have h2 : B_fix / (k : ℝ) ≤ (1 - theta1) * R_cap := (div_le_iff₀ hk_pos).mpr hbd2
    refine (le_of_eq ?_).trans h2
    dsimp only [B_fix]; ring
  have hBag_bd : T * (C_g / (k : ℝ)) * Real.exp (L₀ * T) < r_agree / 4 := by
    have hlt3 : 4 * B_ag / r_agree < (k : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hk_gt
    have hbd3 : 4 * B_ag < (k : ℝ) * r_agree := (div_lt_iff₀ hr_ag).mp hlt3
    have h3 : B_ag / (k : ℝ) < r_agree / 4 := by
      rw [div_lt_div_iff₀ hk_pos (by norm_num)]; linarith
    refine (le_of_eq ?_).trans_lt h3
    dsimp only [B_ag]; ring
  obtain ⟨g_k, hg_per, hg_c1, hg_pt, hrect_ode⟩ := hrect_k k hk_K1
  have hr₂_r4 : 2 * r₂ ≤ r_tub / 2 := by
    have := min_le_left (r_tub / 4) (r₀ / 2); dsimp only [r₂]; linarith
  have hg_c1_sub : {q : ℝ × (ℝ × ℝ) | ‖q.2 - xBar q.1‖ < 2 * r₂} ⊆
      {q : ℝ × (ℝ × ℝ) | ‖q.2 - xBar q.1‖ < r_tub / 2} := fun _ hq ↦ lt_of_lt_of_le hq hr₂_r4
  obtain ⟨_, _, hcut⟩ := smooth_periodic_tube_extension hr₁ hr₁₂
  obtain ⟨g_cut, hgc_per, hgc_cd, ⟨K_gc, hgc_lip⟩, hgc_agree, _⟩ :=
    hcut hT hxBar_c1 hxBar_per.1 (hg_c1.mono hg_c1_sub) hg_per
  let Pi_k : ℝ × ℝ → ℝ × ℝ := TauCeti.timeDependentFlow g_cut hgc_lip 0 T
  have hPi_cont : Continuous Pi_k := (TauCeti.continuous_timeDependentFlow g_cut hgc_lip).comp
    ((continuous_const.prodMk continuous_const).prodMk continuous_id)
  have hr₂_sub_r0 : r₂ ≤ r₀ / 2 := min_le_right _ _
  have hr₂_sub_r4 : r₂ ≤ r_tub / 4 := min_le_left _ _
  have hr_ag_r4 : r_agree ≤ r_tub / 4 :=
    (half_le_self hr₁.le).trans ((half_le_self hr₂.le).trans hr₂_sub_r4)
  have hr_ag_r0 : r_agree ≤ r₀ :=
    (half_le_self hr₁.le).trans
      ((half_le_self hr₂.le).trans (hr₂_sub_r0.trans (half_le_self hr₀.le)))
  have h2ag_sub_tube : {q : ℝ × (ℝ × ℝ) | ‖q.2 - xBar q.1‖ < 2 * r_agree} ⊆
      {q : ℝ × (ℝ × ℝ) | ‖q.2 - xBar q.1‖ < r_tub / 2} := fun _ hq ↦
    lt_of_lt_of_le hq
      (by change 2 * r_agree ≤ r_tub / 2; dsimp only [r_agree, r₁]; linarith [hr₂_r4])
  have hDg_bd_ag : ∀ t ∈ Icc (0 : ℝ) T, ∀ z : ℝ × ℝ, ‖z - xBar t‖ ≤ r_agree →
      ‖fderiv ℝ (g_k t) z‖ ≤ L₀ := fun t _ z hz ↦
    (hg_pt t z (hz.trans hr_ag_r4)).2.2.2.2.2.2
  have hdiff_xBar : ∀ t ∈ Icc (0 : ℝ) T, ‖g_k t (xBar t) - f₀ t (xBar t)‖ ≤ C_g / (k : ℝ) :=
    fun t _ ↦ by
      obtain ⟨_, _, _, _, hdiff, _, _⟩ := hg_pt t (xBar t) (by rw [sub_self, norm_zero]; positivity)
      exact hdiff
  let normP : ℝ × ℝ → ℝ := fun v ↦ Real.sqrt (dotProduct ![v.1, v.2] (P *ᵥ ![v.1, v.2]))
  have hinit_of_ball : ∀ y₀ : ℝ × ℝ, normP (y₀ - xBar 0) ≤ R_cap →
      (‖y₀ - xBar 0‖ + T * (C_g / (k : ℝ))) * Real.exp (L₀ * T) < r_agree := fun y₀ hy₀ ↦ by
    have heuc : ‖y₀ - xBar 0‖ ≤ R_cap / c₁ := by
      rw [le_div_iff₀ hc₁, mul_comm]; exact (hP_equiv (y₀ - xBar 0)).1.trans hy₀
    have hR1 : R_cap ≤ c₁ * r_agree / (4 * Real.exp (L₀ * T)) := min_le_left _ _
    have h1 : ‖y₀ - xBar 0‖ * Real.exp (L₀ * T) ≤ r_agree / 4 := by
      have hdiv : R_cap / c₁ ≤ r_agree / (4 * Real.exp (L₀ * T)) := by
        rw [div_le_div_iff₀ hc₁ (by positivity)]
        have hmul := (le_div_iff₀ (by positivity : 0 < 4 * Real.exp (L₀ * T))).mp hR1
        rw [mul_comm r_agree c₁]
        exact hmul
      calc ‖y₀ - xBar 0‖ * Real.exp (L₀ * T)
          ≤ (r_agree / (4 * Real.exp (L₀ * T))) * Real.exp (L₀ * T) :=
            mul_le_mul_of_nonneg_right (heuc.trans hdiv) (Real.exp_pos _).le
        _ = r_agree / 4 := by field_simp [(Real.exp_pos (L₀ * T)).ne']
    rw [add_mul]; linarith
  have htraj_of_ball : ∀ y₀ : ℝ × ℝ, normP (y₀ - xBar 0) ≤ R_cap →
      ∀ t ∈ Icc (0 : ℝ) T,
        let y := TauCeti.timeDependentFlow g_cut hgc_lip 0 t y₀
        ‖y - xBar t‖ < r_agree ∧
        ‖y - xBar t‖ ≤ (‖y₀ - xBar 0‖ + T * (C_g / (k : ℝ))) * Real.exp (L₀ * T) :=
    fun y₀ hy₀ ↦ flow_stays_in_agree_tube hT hr_ag hL₀0 (div_nonneg hCg0 hk_pos.le)
      hxBar_per.2 hxBar_per.continuous hgc_lip (hg_c1.mono h2ag_sub_tube)
      (fun t _ z hz ↦ hgc_agree t z hz) hDg_bd_ag hdiff_xBar (hinit_of_ball y₀ hy₀)
  have hPi_mon : ∀ y₀ : ℝ × ℝ, normP (y₀ - xBar 0) ≤ R_cap →
      ∃ M_y : Matrix (Fin 2) (Fin 2) ℝ,
        HasFDerivAt Pi_k (prodMatrixCLM M_y) y₀ ∧ ‖M_y - M₀‖ < η₀ := fun y₀ hy₀ ↦
    bogolyubov_monodromy_near hT hr₂ hr₁ hr_ag hM₂0 hL₀0 hCg0 hCdg0 hc₁ hη₀ hR_cap.le le_rfl
      (half_le_self hr₂.le) le_rfl rfl (min_le_right _ _) hk_pos hE_dys_le hU hf₀_an hU_r₀ hf₀_bd
      hA₀_cont hA₀_eq hA₀_bd hgc_lip hgc_cd hgc_agree
      (fun t y hy ↦ ⟨(hg_pt t y hy).2.2.2.2.2.1, (hg_pt t y hy).2.2.2.2.2.2⟩)
      (fun v ↦ (hP_equiv v).1) hy₀ (htraj_of_ball y₀ hy₀)
  have hxBar_T : xBar T = xBar 0 := by simpa only [zero_add] using hxBar_per.1 0
  have hPi_x0_norm : normP (Pi_k (xBar 0) - xBar 0) ≤ (1 - theta1) * R_cap := by
    have h0_mem : normP (xBar 0 - xBar 0) ≤ R_cap := by
      simp [normP, hR_cap.le]
    have hT_bd := (htraj_of_ball (xBar 0) h0_mem T ⟨hT.le, le_rfl⟩).2
    rw [sub_self, norm_zero, zero_add, hxBar_T] at hT_bd
    have hP_bd : normP (Pi_k (xBar 0) - xBar 0) ≤ c₂ * (T * (C_g / (k : ℝ)) * Real.exp (L₀ * T)) :=
      (hP_equiv _).2.trans (mul_le_mul_of_nonneg_left hT_bd hc₂.le)
    refine hP_bd.trans ((le_of_eq (by ring)).trans hPi_x0_bd)
  obtain ⟨yStar, hyStar_ball, hyStar_fix, hyStar_dist⟩ := contraction_fixed_point_posDef_ball hP
    hc₁ hc₂ htheta1_pos htheta1_lt rfl (min_le_right _ _) hR_cap hP_equiv hP_contr hPi_cont
    hPi_mon hPi_x0_norm
  obtain ⟨M_y, hPi_fd, hMy_eta⟩ := hPi_mon yStar hyStar_ball
  let y_k : ℝ → ℝ × ℝ := fun t ↦ TauCeti.timeDependentFlow g_cut hgc_lip 0 t yStar
  have hyk_per : Function.Periodic y_k T := fun t ↦ by
    let z : ℝ → ℝ × ℝ := fun s ↦ y_k (s + T)
    have hz : ∀ s : ℝ, HasDerivAt z (g_cut s (z s)) s := fun s ↦ by
      have hd := ((TauCeti.hasDerivAt_timeDependentFlow g_cut hgc_lip 0 (s + T) yStar).scomp_of_eq s
        ((hasDerivAt_id' s).add_const T) rfl).congr_deriv (one_smul _ _)
      simpa only [z, y_k, Function.comp_def, hgc_per s] using hd
    have heq := TauCeti.eq_timeDependentFlow g_cut hgc_lip hz 0 t
    have hz0 : z 0 = yStar := by
      dsimp only [z, y_k]; rw [zero_add]; exact hyStar_fix
    rw [hz0] at heq
    exact heq
  have hyk_diff_Icc : ∀ t ∈ Icc (0 : ℝ) T,
      ‖y_k t - xBar t‖ < r_agree ∧ ‖y_k t - xBar t‖ ≤ C_y / (k : ℝ) := fun t ht ↦ by
    have htr := htraj_of_ball yStar hyStar_ball t ht
    refine ⟨htr.1, htr.2.trans ?_⟩
    have h0_mem : normP (xBar 0 - xBar 0) ≤ R_cap := by simp [normP, hR_cap.le]
    have hT_bd := (htraj_of_ball (xBar 0) h0_mem T ⟨hT.le, le_rfl⟩).2
    rw [sub_self, norm_zero, zero_add, hxBar_T] at hT_bd
    have hP_x0 : normP (Pi_k (xBar 0) - xBar 0) ≤
        c₂ * (T * (C_g / (k : ℝ)) * Real.exp (L₀ * T)) :=
      (hP_equiv _).2.trans (mul_le_mul_of_nonneg_left hT_bd hc₂.le)
    have hyStar_euc : ‖yStar - xBar 0‖ ≤
        (c₂ * T * C_g * Real.exp (L₀ * T) / (c₁ * (1 - theta1))) / (k : ℝ) := by
      have h1 : c₁ * ‖yStar - xBar 0‖ ≤ normP (Pi_k (xBar 0) - xBar 0) / (1 - theta1) :=
        (hP_equiv _).1.trans hyStar_dist
      have hden : 0 < c₁ * (1 - theta1) := mul_pos hc₁ (by linarith)
      calc ‖yStar - xBar 0‖
          ≤ (normP (Pi_k (xBar 0) - xBar 0) / (1 - theta1)) / c₁ :=
            (le_div_iff₀' hc₁).mpr h1
        _ = normP (Pi_k (xBar 0) - xBar 0) / (c₁ * (1 - theta1)) := by rw [div_div, mul_comm c₁]
        _ ≤ (c₂ * (T * (C_g / (k : ℝ)) * Real.exp (L₀ * T))) / (c₁ * (1 - theta1)) :=
            div_le_div_of_nonneg_right hP_x0 hden.le
        _ = (c₂ * T * C_g * Real.exp (L₀ * T) / (c₁ * (1 - theta1))) / (k : ℝ) := by ring
    calc (‖yStar - xBar 0‖ + T * (C_g / (k : ℝ))) * Real.exp (L₀ * T)
        ≤ ((c₂ * T * C_g * Real.exp (L₀ * T) / (c₁ * (1 - theta1))) / (k : ℝ) +
            T * (C_g / (k : ℝ))) * Real.exp (L₀ * T) := by gcongr
      _ = C_y / (k : ℝ) := by dsimp only [C_y]; ring
  have hyk_diff_all : ∀ t : ℝ, ‖y_k t - xBar t‖ < r_agree := fun t ↦ by
    obtain ⟨j, hj⟩ := periodic_shift_mem_Icc_ba hT t
    rw [(hyk_per.sub_int_mul_eq j).symm, (hxBar_per.1.sub_int_mul_eq j).symm]
    exact (hyk_diff_Icc _ hj).1
  let u_k := bogolyubovCorrector omega₀ m k A B
  let f_k : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun t z ↦ f₀ t z + fastOscHarmonicTerm omega₀ m k A B t z
  let x_k : ℝ → ℝ × ℝ := fun t ↦ y_k t + u_k t (y_k t)
  have hxk_per : Function.Periodic x_k T := fun t ↦ by
    dsimp only [x_k, u_k]
    rw [hyk_per t, bogolyubovCorrector_periodic hωT m k hA_per hB_per]
  have hxk_ode : ∀ t : ℝ, HasDerivAt x_k (f_k t (x_k t)) t := fun t ↦ by
    have h_r4 : ‖y_k t - xBar t‖ ≤ r_tub / 4 := (hyk_diff_all t).le.trans hr_ag_r4
    have hy_d : HasDerivAt y_k (g_k t (y_k t)) t := by
      have hd := TauCeti.hasDerivAt_timeDependentFlow g_cut hgc_lip 0 t yStar
      rwa [hgc_agree t (y_k t) (hyk_diff_all t).le] at hd
    exact hrect_ode y_k t h_r4 hy_d
  have hxk_sol : IsNonautPeriodicODESol T f_k x_k := ⟨hxk_per, hxk_ode⟩
  have hxk_U : ∀ t : ℝ, x_k t ∈ U := fun t ↦
    (hg_pt t (y_k t) ((hyk_diff_all t).le.trans hr_ag_r4)).2.2.1
  have hxk_dist : ∀ t : ℝ, ‖x_k t - xBar t‖ ≤ C / (k : ℝ) := fun t ↦ by
    obtain ⟨j, hj⟩ := periodic_shift_mem_Icc_ba hT t
    rw [(hxk_per.sub_int_mul_eq j).symm, (hxBar_per.1.sub_int_mul_eq j).symm]
    let t₀ : ℝ := t - (j : ℝ) * T
    have h1 : ‖y_k t₀ - xBar t₀‖ ≤ C_y / (k : ℝ) := (hyk_diff_Icc t₀ hj).2
    have h2 : ‖u_k t₀ (y_k t₀)‖ ≤ C_u / (k : ℝ) :=
      (hg_pt t₀ (y_k t₀) ((hyk_diff_all t₀).le.trans hr_ag_r4)).1
    calc ‖(y_k t₀ + u_k t₀ (y_k t₀)) - xBar t₀‖
        = ‖(y_k t₀ - xBar t₀) + u_k t₀ (y_k t₀)‖ := by ring_nf
      _ ≤ ‖y_k t₀ - xBar t₀‖ + ‖u_k t₀ (y_k t₀)‖ := norm_add_le _ _
      _ ≤ C_y / (k : ℝ) + C_u / (k : ℝ) := add_le_add h1 h2
      _ = C / (k : ℝ) := by dsimp only [C]; ring
  have hMk_eq : TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
      let vec := fderiv ℝ (fun z ↦ f_k (projIcc 0 T hT.le t) z)
        (x_k (projIcc 0 T hT.le t)) (if j = 0 then (1, 0) else (0, 1))
      if i = 0 then vec.1 else vec.2) T 0 = M_y :=
    monodromy_eq_of_rectification hT hω_pos hωT hr_ag_r4 hr_ag_r0 hU hf₀_an hf₀_per hk1 hA_an
      hB_an hA_per hB_per hxBar_per.continuous hU_r₀ hgc_lip hgc_agree hrect_ode
      (fun _ _ ↦ rfl) hyk_diff_all rfl hxk_sol hxk_U hPi_fd
  have hMk_SC : let M_k := TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
        let vec := fderiv ℝ (fun z ↦ f_k (projIcc 0 T hT.le t) z)
          (x_k (projIcc 0 T hT.le t)) (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2) T 0;
      |M_k.det| < 1 ∧ |M_k.trace| < 1 + M_k.det := by
    dsimp only; rw [hMk_eq]; exact hSC_ball M_y (hMy_eta.trans_le (min_le_left _ _))
  obtain ⟨hfk_per, hfk_c1⟩ := fastOscField_periodic_and_c1 hω_pos hωT m k hk1 hU hf₀_an hf₀_per
    hA_an hB_an hA_per hB_per
  have hxk_stab : ∀ t₀ : ℝ, IsNonautAsymptoticallyStableOn f_k x_k t₀ := fun t₀ ↦
    isNonautAsymptoticallyStableOn_of_monodromy_schurCohn hT (isOpen_univ.prod hU) hfk_c1 hfk_per
      hxk_sol (fun t _ ↦ ⟨trivial, hxk_U t⟩) hMk_SC.1 hMk_SC.2 t₀
  exact ⟨x_k, hxk_sol, hxk_U, hxk_dist, hMk_SC, hxk_stab⟩

end BogolyubovAveragingMain

section BogolyubovAveragingWitnesses

/-- Active `2π`-periodic witness for
`ODE.exists_asymptoticallyStable_periodic_sol_of_fastOscAveraging`:
the damped forced harmonic oscillator `f₀(t, (x₁, x₂)) = (x₂, -x₁ - x₂ + (1 / 4) cos t)` with
`2π`-periodic orbit `xBar(t) = ((1 / 4) sin t, (1 / 4) cos t)` and fast parametric sine harmonic
`A₀(t, (x₁, x₂)) = (0, sin x₁)` admits, for all sufficiently large `k`, asymptotically stable
`2π`-periodic solutions `x_k` of `x' = f₀(t, x) + cos(k t) A₀(t, x)` within `O(1 / k)` of
`xBar`. -/
theorem witness_bogolyubovAveraging_dampedOscillator :
    let f₀ : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun t z ↦ (z.2, -z.1 - z.2 + (1 / 4) * Real.cos t)
    let A₀ : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun _ z ↦ (0, Real.sin z.1)
    let xBar : ℝ → ℝ × ℝ := fun t ↦ ((1 / 4) * Real.sin t, (1 / 4) * Real.cos t)
    ∃ (C : ℝ) (K₀ : ℕ), 0 ≤ C ∧ 1 ≤ K₀ ∧ ∀ k ≥ K₀, ∃ x_k : ℝ → ℝ × ℝ,
      let f_k : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun t z ↦ f₀ t z + Real.cos ((k : ℝ) * t) • A₀ t z
      IsNonautPeriodicODESol (2 * Real.pi) f_k x_k ∧
      (∀ t : ℝ, ‖x_k t - xBar t‖ ≤ C / (k : ℝ)) ∧
      ∀ t₀ : ℝ, IsNonautAsymptoticallyStableOn f_k x_k t₀ := by
  intro f₀ A₀ xBar
  let A : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun _ ↦ A₀
  let B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun _ _ _ ↦ (0, 0)
  let Ac : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![-1, -1]]
  have hf₀_an : AnalyticOnNhd ℝ (Function.uncurry f₀) (univ ×ˢ univ) := fun q _ ↦
    (analyticAt_snd.comp analyticAt_snd).prod
      (((analyticAt_fst.comp analyticAt_snd).neg.sub (analyticAt_snd.comp analyticAt_snd)).add
        (analyticAt_const.mul (Real.analyticAt_cos.comp analyticAt_fst)))
  have hf₀_per : ∀ t z, f₀ (t + 2 * Real.pi) z = f₀ t z := fun t z ↦ by
    simp [f₀, Real.cos_add_two_pi]
  have hA_an : ∀ j < 1, AnalyticOnNhd ℝ (Function.uncurry (A j)) (univ ×ˢ univ) := fun _ _ q _ ↦
    analyticAt_const.prod (Real.analyticAt_sin.comp (analyticAt_fst.comp analyticAt_snd))
  have hB_an : ∀ j < 1, AnalyticOnNhd ℝ (Function.uncurry (B j)) (univ ×ˢ univ) :=
    fun _ _ ↦ analyticOnNhd_const
  have hxBar_per : IsNonautPeriodicODESol (2 * Real.pi) f₀ xBar :=
    ⟨fun t ↦ Prod.ext (by simp [xBar, Real.sin_add_two_pi])
        (by simp [xBar, Real.cos_add_two_pi]), fun t ↦
      (((Real.hasDerivAt_sin t).const_mul (1 / 4 : ℝ)).congr_deriv (by simp [xBar])).prodMk
        (((Real.hasDerivAt_cos t).const_mul (1 / 4 : ℝ)).congr_deriv (by simp [xBar]))⟩
  have hfd_Ac : ∀ s (w : ℝ × ℝ), HasFDerivAt (fun z ↦ f₀ s z) (prodMatrixCLM Ac) w := fun s w ↦ by
    have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ -z.1 - z.2 + (1 / 4) * Real.cos s)
        (-(ContinuousLinearMap.fst ℝ ℝ ℝ) - ContinuousLinearMap.snd ℝ ℝ ℝ) w :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.neg.sub
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).add_const _
    exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.prodMk h2).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ by
        rw [prodMatrixCLM_apply]; ext <;> [simp [Ac]; (simp [Ac]; ring)])
  have hvar_eq : (fun t : ℝ ↦ Matrix.of fun i j : Fin 2 ↦
      let vec := fderiv ℝ (fun z ↦ f₀ (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t) z)
        (xBar (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t)) (if j = 0 then (1, 0) else (0, 1))
      if i = 0 then vec.1 else vec.2) = fun _ ↦ Ac := by
    funext t; ext i j
    rw [Matrix.of_apply, (hfd_Ac _ _).fderiv]
    fin_cases i <;> fin_cases j <;> dsimp only <;> rw [prodMatrixCLM_apply] <;> norm_num [Ac]
  have hSC : let M₀ := TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
      let vec := fderiv ℝ (fun z ↦ f₀ (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t) z)
        (xBar (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t)) (if j = 0 then (1, 0) else (0, 1))
      if i = 0 then vec.1 else vec.2) (2 * Real.pi) 0;
      |M₀.det| < 1 ∧ |M₀.trace| < 1 + M₀.det := by
    rw [hvar_eq]
    exact monodromyOp_const_hurwitz_schurCohn Real.two_pi_pos
      (by rw [Matrix.trace_fin_two]; norm_num [Ac]) (by rw [Matrix.det_fin_two]; norm_num [Ac])
  obtain ⟨C, K₀, hC0, hK₀, hk⟩ := exists_asymptoticallyStable_periodic_sol_of_fastOscAveraging
    Real.two_pi_pos zero_lt_one (one_mul _) 1 isOpen_univ hf₀_an hf₀_per hA_an hB_an
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) hxBar_per (fun _ _ ↦ trivial) hSC
  refine ⟨C, K₀, hC0, hK₀, fun k hk_ge ↦ ?_⟩
  obtain ⟨x_k, hx_sol, _, hx_dist, _, hx_stab⟩ := hk k hk_ge
  have hfk_eq : (fun t z ↦ f₀ t z + fastOscHarmonicTerm 1 1 k A B t z) =
      fun t z ↦ f₀ t z + Real.cos ((k : ℝ) * t) • A₀ t z := by
    funext t z; congr 1; rw [fastOscHarmonicTerm_apply]; simp [A, B]
  rw [hfk_eq] at hx_sol hx_stab; exact ⟨x_k, hx_sol, hx_dist, hx_stab⟩

/-- Sharpness witness for noncommensurable frequencies (`omega₀ = √2`, `T = 2π`): for
`f₀(t, x) = -x`, `A₀(t, x) = (1, 0)`, and any `k ≥ 1`, the fast-oscillating system
`x' = (-x₁ + cos(k √2 t), -x₂)` admits no `2π`-periodic solution. -/
theorem witness_bogolyubovAveraging_noncommensurable_not_periodic :
    let f₀ : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun _ z ↦ (-z.1, -z.2)
    let A₀ : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun _ _ ↦ (1, 0)
    ∀ k : ℕ, 1 ≤ k → ¬ ∃ x : ℝ → ℝ × ℝ,
      IsNonautPeriodicODESol (2 * Real.pi)
        (fun t z ↦ f₀ t z + Real.cos ((k : ℝ) * Real.sqrt 2 * t) • A₀ t z) x := by
  intro f₀ A₀ k hk ⟨x, hx_per, hx_ode⟩
  have hper1 : Function.Periodic (fun t ↦ (x t).1) (2 * Real.pi) := fun t ↦
    congrArg Prod.fst (hx_per t)
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s ↦ (x s).1)
      (-(x t).1 + Real.cos ((k : ℝ) * Real.sqrt 2 * t)) t := fun t ↦ by
    have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hx_ode t)
    change HasDerivAt (fun s ↦ (x s).1) _ t at h
    simpa [f₀, A₀, smul_eq_mul] using h
  have h0 : deriv (fun s ↦ (x s).1) 0 = -(x 0).1 + 1 := by
    rw [(hd1 0).deriv, mul_zero, Real.cos_zero]
  have h2pi : deriv (fun s ↦ (x s).1) (0 + 2 * Real.pi) =
      -(x 0).1 + Real.cos ((k : ℝ) * Real.sqrt 2 * (2 * Real.pi)) := by
    rw [(hd1 (0 + 2 * Real.pi)).deriv, congrArg Prod.fst (hx_per 0), zero_add]
  have hcos1 : Real.cos ((k : ℝ) * Real.sqrt 2 * (2 * Real.pi)) = 1 := by
    linarith [hper1.deriv 0]
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp hcos1
  have hmk : (m : ℝ) = (k : ℝ) * Real.sqrt 2 := mul_right_cancel₀ Real.two_pi_pos.ne' hm
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  exact irrational_sqrt_two.ne_rat (m / k) (by push_cast; field_simp [hk_ne]; linarith)

end BogolyubovAveragingWitnesses

end ODE
