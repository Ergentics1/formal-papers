module

public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Optimization.Convex.PolyhedralErrorBound
public import PaperLib.Optimization.MonotoneOperator.ProxDouglasRachford

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Infeasible Douglas–Rachford Asymptotics and Polyhedral Best Approximation

Asymptotic behavior of proximal Douglas–Rachford iterations
$w_{k+1} = T_{\mathrm{DR}}^{f,g,\sigma}(w_k)$ for $f(d) = \langle c, d \rangle + I_{C_1}(d)$
and $g(d) = I_{C_2}(d)$ on a finite-dimensional real inner product space when $C_1 \cap C_2$ may be
empty: step-difference convergence $w_k - w_{k+1} \to v = \mathrm{proj}_{C_1 - C_2}(0)$,
asymptotic regularity $d_{k+1} - d_k \to 0$ of the primal shadow sequence
$d_k = \mathrm{prox}_{\sigma f}(w_k)$, minimal-distance optimality of every cluster point of
$(d_k, z_k)$, full convergence of $(d_k)$ to a best-approximation minimizer of
$\langle c, \cdot \rangle$ on $C_1 \cap (C_2 + v)$ when $C_1$ and $C_2$ are convex polyhedra, and
concrete non-vacuity witnesses in $\mathbb{R}^2$.

## Main declarations

- Step convergence & primal shadow asymptotics:
  `MonotoneOperator.tendsto_sub_proxDouglasRachford_iterate_minimalDisplacementVec`,
  `MonotoneOperator.tendsto_primalShadow_sub_succ_zero`,
  `MonotoneOperator.clusterPt_primalShadow_mem_argmin_dist`.
- Polyhedral best-approximation convergence:
  `MonotoneOperator.tendsto_primalShadow_polyhedral_best_approx`.
- Non-vacuity & sharpness witnesses:
  `MonotoneOperator.feasible_square_pair_witness_finTwo`,
  `MonotoneOperator.disjoint_square_pair_witness_finTwo`.
-/

public section

noncomputable section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal Pointwise

namespace MonotoneOperator

/-! ### Infeasible Douglas–Rachford Asymptotics and Polyhedral Best Approximation -/
section InfeasibleAsymptotics
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
private lemma linearAddIndicator_regularity {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (c : H) :
    let f : H → EReal := fun d ↦ ((⟪c, d⟫_ℝ : ℝ) : EReal) + TauCeti.erealIndicator C d
    TauCeti.IsProper f ∧ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} ∧ LowerSemicontinuous f := by
  dsimp only
  refine ⟨TauCeti.isProper_iff.mpr ⟨fun x ↦ by by_cases hx : x ∈ C <;> simp [hx],
    let ⟨x₀, hx₀⟩ := hC_ne; ⟨x₀, by simp [hx₀]⟩⟩, ?_, ?_⟩
  · intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    have hpC : p.1 ∈ C := by
      by_contra hnot; simp [hnot] at hp
    have hqC : q.1 ∈ C := by
      by_contra hnot; simp [hnot] at hq
    have hp_le : ⟪c, p.1⟫_ℝ ≤ p.2 := by
      simpa [hpC, EReal.coe_le_coe_iff] using hp
    have hq_le : ⟪c, q.1⟫_ℝ ≤ q.2 := by
      simpa [hqC, EReal.coe_le_coe_iff] using hq
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
      TauCeti.erealIndicator_of_mem (hC_conv hpC hqC ha hb hab), add_zero, EReal.coe_le_coe_iff,
      inner_add_right, real_inner_smul_right]
    nlinarith
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    induction a using EReal.rec with
    | bot =>
      convert isClosed_empty using 1
      ext x; by_cases hx : x ∈ C <;> simp [hx]
    | top =>
      convert isClosed_univ using 1
      ext x; simp
    | coe r =>
      have hsub :
          ((fun d ↦ ((⟪c, d⟫_ℝ : ℝ) : EReal) +
            TauCeti.erealIndicator C d) ⁻¹' Set.Iic (r : EReal)) =
            C ∩ {x : H | ⟪c, x⟫_ℝ ≤ r} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, Set.mem_ofPred_eq]
        by_cases hx : x ∈ C <;> simp [hx, EReal.coe_le_coe_iff]
      rw [hsub]
      exact hC_closed.inter
        (isClosed_le (continuous_const.inner (𝕜 := ℝ) (continuous_id : Continuous (id : H → H)))
          continuous_const)

private lemma proximalMap_linearAddIndicator {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (c : H) {σ : ℝ≥0} (hσ : 0 < σ) (w : H) :
    TauCeti.proximalMap (fun d ↦ ((⟪c, d⟫_ℝ : ℝ) : EReal) + TauCeti.erealIndicator C d) σ w =
      GameTheory.hilbertProjection C hC_ne hC_closed.isComplete hC_conv (w - (σ : ℝ) • c) := by
  obtain ⟨hf_prop, hf_conv, hf_lsc⟩ := linearAddIndicator_regularity hC_ne hC_closed hC_conv c
  set p := GameTheory.hilbertProjection C hC_ne hC_closed.isComplete hC_conv (w - (σ : ℝ) • c)
  have hpC : p ∈ C := GameTheory.hilbertProjection_mem C hC_ne hC_closed.isComplete hC_conv _
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hf_prop hf_conv hf_lsc hσ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hf_prop hf_conv hσ,
    TauCeti.mem_subdifferential_iff]
  refine ⟨hf_prop.ne_bot p, by simp [hpC], fun y ↦ ?_⟩
  by_cases hyC : y ∈ C
  · have hproj := GameTheory.inner_hilbertProjection_le_zero
      hC_ne hC_closed.isComplete hC_conv (w - (σ : ℝ) • c) hyC
    change ⟪w - (σ : ℝ) • c - p, y - p⟫_ℝ ≤ 0 at hproj
    rw [show w - (σ : ℝ) • c - p = (w - p) - (σ : ℝ) • c by abel,
      inner_sub_left, real_inner_smul_left] at hproj
    have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
    simp only [hpC, hyC, TauCeti.erealIndicator_of_mem, add_zero, innerₗ_apply_apply,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hmul : ⟪w - p, y - p⟫_ℝ ≤ (σ : ℝ) * ⟪c, y - p⟫_ℝ := by linarith
    have hdiv : (σ : ℝ)⁻¹ * ⟪w - p, y - p⟫_ℝ ≤ ⟪c, y⟫_ℝ - ⟪c, p⟫_ℝ := by
      rw [← inner_sub_right, inv_mul_le_iff₀ hσ_pos]
      exact hmul
    rw [real_inner_smul_right, real_inner_comm (w - p) (y - p)]
    linarith
  · simp [hyC]

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma bailion_bruck_reich_norm_sub_le {T : H → H}
    (hT_firm : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    (hT_lip : LipschitzWith 1 T) (w₀ y : H) :
    let w : ℕ → H := fun k ↦ T^[k] w₀
    ∃ L ≥ 0, Tendsto (fun k ↦ ‖w k - w (k + 1)‖) atTop (𝓝 L) ∧ L ≤ ‖y - T y‖ := by
  intro w
  have hanti : Antitone (fun k ↦ ‖w k - w (k + 1)‖) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hk1 : w (k + 1) = T (w k) := Function.iterate_succ_apply' T k w₀
    have hk2 : w (k + 2) = T (w (k + 1)) := Function.iterate_succ_apply' T (k + 1) w₀
    have hdist : ‖T (w (k + 1)) - T (w k)‖ ≤ ‖w (k + 1) - w k‖ := by
      simpa [dist_eq_norm] using hT_lip.dist_le_mul (w (k + 1)) (w k)
    change ‖w (k + 1) - w (k + 2)‖ ≤ ‖w k - w (k + 1)‖
    rw [hk2, hk1, norm_sub_rev (T (w k)) (T (T (w k))), norm_sub_rev (w k) (T (w k))]
    simpa [hk1] using hdist
  set L : ℝ := ⨅ k, ‖w k - w (k + 1)‖
  have hL_nn : 0 ≤ L := le_ciInf fun k ↦ norm_nonneg _
  have hL_lim : Tendsto (fun k ↦ ‖w k - w (k + 1)‖) atTop (𝓝 L) :=
    tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨k, rfl⟩; exact norm_nonneg _⟩
  let z : ℕ → H := fun k ↦ T^[k] y
  have hstep_sq : ∀ k, ‖w (k + 1) - z (k + 1)‖ ^ 2 +
      ‖(w k - w (k + 1)) - (z k - z (k + 1))‖ ^ 2 ≤ ‖w k - z k‖ ^ 2 := fun k ↦ by
    have hwk : w (k + 1) = T (w k) := Function.iterate_succ_apply' T k w₀
    have hzk : z (k + 1) = T (z k) := Function.iterate_succ_apply' T k y
    rw [hwk, hzk]
    exact hT_firm (w k) (z k)
  have hsum_bd : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, ‖(w k - w (k + 1)) - (z k - z (k + 1))‖ ^ 2 ≤ ‖w 0 - z 0‖ ^ 2 := by
    intro N
    have hall : ‖w N - z N‖ ^ 2 +
        ∑ k ∈ Finset.range N, ‖(w k - w (k + 1)) - (z k - z (k + 1))‖ ^ 2 ≤ ‖w 0 - z 0‖ ^ 2 := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have hN := hstep_sq N
        linarith
    linarith [sq_nonneg ‖w N - z N‖]
  have hdiff_sum : Summable (fun k ↦ ‖(w k - w (k + 1)) - (z k - z (k + 1))‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum_bd
  have hdiff_lim : Tendsto (fun k ↦ ‖(w k - w (k + 1)) - (z k - z (k + 1))‖) atTop (𝓝 0) := by
    simpa using hdiff_sum.tendsto_atTop_zero.sqrt
  have hz_lip : ∀ k, ‖z k - z (k + 1)‖ ≤ ‖y - T y‖ := by
    intro k
    have hzk1 : z (k + 1) = T^[k] (T y) := Function.iterate_succ_apply T k y
    change ‖T^[k] y - z (k + 1)‖ ≤ ‖y - T y‖
    rw [hzk1]
    simpa [dist_eq_norm] using (hT_lip.iterate k).dist_le_mul y (T y)
  have hub : ∀ k, ‖w k - w (k + 1)‖ ≤ ‖y - T y‖ + ‖(w k - w (k + 1)) - (z k - z (k + 1))‖ :=
    fun k ↦ by
      have htri := norm_add_le (z k - z (k + 1)) ((w k - w (k + 1)) - (z k - z (k + 1)))
      rw [add_sub_cancel] at htri
      linarith [hz_lip k]
  have hlim_ub : Tendsto (fun k ↦ ‖y - T y‖ + ‖(w k - w (k + 1)) - (z k - z (k + 1))‖)
      atTop (𝓝 ‖y - T y‖) := by
    simpa using tendsto_const_nhds.add hdiff_lim
  exact ⟨L, hL_nn, hL_lim, le_of_tendsto_of_tendsto' hL_lim hlim_ub hub⟩

private lemma exists_norm_sub_proxDouglasRachford_le {C₁ C₂ : Set H}
    (hC₁_ne : C₁.Nonempty) (hC₁_comp : IsCompact C₁) (hC₁_conv : Convex ℝ C₁)
    (hC₂_ne : C₂.Nonempty) (hC₂_closed : IsClosed C₂) (hC₂_conv : Convex ℝ C₂)
    (c : H) {σ : ℝ≥0} (hσ : 0 < σ) {ε : ℝ} (hε : 0 < ε) :
    let f : H → EReal := fun d ↦ ((⟪c, d⟫_ℝ : ℝ) : EReal) + TauCeti.erealIndicator C₁ d
    let g : H → EReal := TauCeti.erealIndicator C₂
    let v := minimalDisplacementVec C₁ C₂ hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv
    ∃ y : H, ‖y - proxDouglasRachfordOp f g σ y‖ ≤ ‖v‖ + ε := by
  intro f g v
  have hv_mem := minimalDisplacementVec_mem_sub
    hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv
  obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩ := Set.mem_sub.mp hv_mem
  have hv_eq : x₁ - x₂ = v := hx₁₂
  obtain ⟨R₁, hR₁⟩ := isBounded_iff_forall_norm_le.mp hC₁_comp.isBounded
  set M₁ : ℝ := max 1 R₁
  have hM₁ : ∀ x ∈ C₁, ‖x‖ ≤ M₁ := fun x hx ↦ (hR₁ x hx).trans (le_max_right 1 R₁)
  set C_obj : ℝ := |⟪c, x₁⟫_ℝ| + ‖c‖ * M₁ + 1
  have hC_obj_pos : 0 < C_obj := by positivity
  set q_eps : ℝ := ε / (2 + Real.sqrt ‖v‖ + 1)
  have hq_eps_pos : 0 < q_eps := div_pos hε (by positivity)
  set δ : ℝ := min 1 (q_eps ^ 2)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (sq_pos_of_pos hq_eps_pos)
  set lam : ℝ := 2 * C_obj / (δ ^ 2) + 1
  have hlam_pos : 0 < lam := by positivity
  let E₂ := WithLp 2 (H × H)
  have hE₂_cont : Continuous (WithLp.ofLp : E₂ → H × H) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H H).toContinuousLinearMap.continuous
  let K : Set E₂ := {p : E₂ | p.ofLp.1 ∈ C₁ ∧ p.ofLp.2 - v ∈ C₂}
  have hK_closed : IsClosed K :=
    (hC₁_comp.isClosed.preimage (continuous_fst.comp hE₂_cont)).inter
      (hC₂_closed.preimage ((continuous_snd.comp hE₂_cont).sub continuous_const))
  have hK_conv : Convex ℝ K := by
    intro p hp q hq a b ha hb hab
    refine ⟨hC₁_conv hp.1 hq.1 ha hb hab, ?_⟩
    have heq : (a • p + b • q).ofLp.2 - v = a • (p.ofLp.2 - v) + b • (q.ofLp.2 - v) := by
      calc a • p.ofLp.2 + b • q.ofLp.2 - v
          = a • p.ofLp.2 + b • q.ofLp.2 - (a + b) • v := by rw [hab, one_smul]
        _ = a • (p.ofLp.2 - v) + b • (q.ofLp.2 - v) := by module
    rw [heq]
    exact hC₂_conv hp.2 hq.2 ha hb hab
  let Φ : E₂ → ℝ := fun p ↦ ⟪c, p.ofLp.1⟫_ℝ + (lam / 2) * ‖p.ofLp.1 - p.ofLp.2‖ ^ 2
  have hΦ_cont : Continuous Φ := by
    have h1 : Continuous (fun p : E₂ ↦ p.ofLp.1) := continuous_fst.comp hE₂_cont
    have h2 : Continuous (fun p : E₂ ↦ p.ofLp.2) := continuous_snd.comp hE₂_cont
    exact (continuous_const.inner h1).add (continuous_const.mul ((h1.sub h2).norm.pow 2))
  let p₀ : E₂ := WithLp.toLp 2 (x₁, x₁)
  have hp₀K : p₀ ∈ K := ⟨hx₁, by simp [p₀, ← hv_eq, hx₂]⟩
  set R_ball : ℝ := M₁ + (M₁ + δ) + ‖p₀‖ + 1
  let B : Set E₂ := K ∩ Metric.closedBall 0 R_ball
  have hB_comp : IsCompact B :=
    Metric.isCompact_of_isClosed_isBounded (hK_closed.inter Metric.isClosed_closedBall)
      (Metric.isBounded_closedBall.subset Set.inter_subset_right)
  have hp₀B : p₀ ∈ B := ⟨hp₀K, by
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖p₀‖ ≤ M₁ + (M₁ + δ) + ‖p₀‖ + 1
    linarith [hM₁ x₁ hx₁, norm_nonneg x₁]⟩
  obtain ⟨pStar, hpStarB, hpStar_min⟩ := hB_comp.exists_isMinOn ⟨p₀, hp₀B⟩ hΦ_cont.continuousOn
  set dStar := pStar.ofLp.1
  set zStar := pStar.ofLp.2
  have hdStarC₁ : dStar ∈ C₁ := hpStarB.1.1
  have hzStarC₂ : zStar - v ∈ C₂ := hpStarB.1.2
  have hΦ_le : Φ pStar ≤ Φ p₀ := hpStar_min hp₀B
  have hdiff_sq : ‖dStar - zStar‖ ^ 2 ≤ δ ^ 2 := by
    have h1 : (lam / 2) * ‖dStar - zStar‖ ^ 2 ≤ C_obj := by
      have hc1 : -⟪c, dStar⟫_ℝ ≤ ‖c‖ * M₁ := by
        rw [← inner_neg_right]
        exact (real_inner_le_norm c (-dStar)).trans
          (by simpa [norm_neg] using mul_le_mul_of_nonneg_left (hM₁ dStar hdStarC₁) (norm_nonneg c))
      have hc0 : ⟪c, x₁⟫_ℝ ≤ |⟪c, x₁⟫_ℝ| := le_abs_self _
      change ⟪c, dStar⟫_ℝ + (lam / 2) * ‖dStar - zStar‖ ^ 2 ≤
        ⟪c, x₁⟫_ℝ + (lam / 2) * ‖x₁ - x₁‖ ^ 2 at hΦ_le
      simp only [sub_self, norm_zero, sq, mul_zero, add_zero] at hΦ_le
      dsimp only [C_obj]; linarith
    have h2 : 2 * C_obj ≤ lam * δ ^ 2 := by
      dsimp only [lam]
      have : 2 * C_obj / δ ^ 2 * δ ^ 2 = 2 * C_obj := div_mul_cancel₀ _ (sq_pos_of_pos hδ_pos).ne'
      nlinarith [sq_pos_of_pos hδ_pos]
    nlinarith
  have hdiff_le : ‖dStar - zStar‖ ≤ δ := by nlinarith [norm_nonneg (dStar - zStar), hδ_pos]
  have hpStar_global : ∀ q ∈ K, Φ pStar ≤ Φ q := by
    intro q hqK
    by_cases hqB : q ∈ B
    · exact hpStar_min hqB
    · have hnorm_gt : R_ball < ‖q‖ := by
        have hq_not : ¬ (q ∈ K ∧ q ∈ Metric.closedBall (0 : E₂) R_ball) := hqB
        rw [not_and, Metric.mem_closedBall, dist_zero_right, not_le] at hq_not
        exact hq_not hqK
      have hq1 : ‖q.ofLp.1‖ ≤ M₁ := hM₁ q.ofLp.1 hqK.1
      have hq_sq : ‖q‖ ^ 2 = ‖q.ofLp.1‖ ^ 2 + ‖q.ofLp.2‖ ^ 2 := by
        simpa using WithLp.prod_norm_sq_eq_of_L2 q
      have hq2_gt : M₁ + δ < ‖q.ofLp.2‖ := by
        by_contra! hle
        have hsum : ‖q‖ ≤ ‖q.ofLp.1‖ + ‖q.ofLp.2‖ := by
          nlinarith [norm_nonneg q, norm_nonneg q.ofLp.1, norm_nonneg q.ofLp.2]
        dsimp only [R_ball] at hnorm_gt; linarith [norm_nonneg p₀]
      have hdiff_q : δ < ‖q.ofLp.1 - q.ofLp.2‖ := by
        linarith [norm_sub_norm_le q.ofLp.2 q.ofLp.1, norm_sub_rev q.ofLp.1 q.ofLp.2]
      have hΦ_q_gt : Φ p₀ < Φ q := by
        have hc_q : -⟪c, q.ofLp.1⟫_ℝ ≤ ‖c‖ * M₁ := by
          rw [← inner_neg_right]
          exact (real_inner_le_norm c (-q.ofLp.1)).trans
            (by simpa [norm_neg] using
              mul_le_mul_of_nonneg_left (hM₁ q.ofLp.1 hqK.1) (norm_nonneg c))
        have hc0 : ⟪c, x₁⟫_ℝ ≤ |⟪c, x₁⟫_ℝ| := le_abs_self _
        have hsq_gt : δ ^ 2 < ‖q.ofLp.1 - q.ofLp.2‖ ^ 2 := by nlinarith
        have hlam_gt : C_obj < (lam / 2) * ‖q.ofLp.1 - q.ofLp.2‖ ^ 2 := by
          have : (lam / 2) * δ ^ 2 > C_obj := by
            dsimp only [lam]
            have : 2 * C_obj / δ ^ 2 * δ ^ 2 = 2 * C_obj :=
              div_mul_cancel₀ _ (sq_pos_of_pos hδ_pos).ne'
            nlinarith [sq_pos_of_pos hδ_pos]
          nlinarith
        change ⟪c, x₁⟫_ℝ + (lam / 2) * ‖x₁ - x₁‖ ^ 2 <
          ⟪c, q.ofLp.1⟫_ℝ + (lam / 2) * ‖q.ofLp.1 - q.ofLp.2‖ ^ 2
        simp only [sub_self, norm_zero, sq, mul_zero, add_zero]
        dsimp only [C_obj] at hlam_gt; linarith
      exact hΦ_le.trans hΦ_q_gt.le
  set νStar : H := lam • (zStar - dStar)
  have hopt₁ : ∀ x ∈ C₁, 0 ≤ ⟪c - νStar, x - dStar⟫_ℝ := by
    intro x hxC₁
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    let t : ℝ := min 1 (η / (lam * ‖x - dStar‖ ^ 2 + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hη (by positivity))
    have ht_le : t ≤ 1 := min_le_left _ _
    let xt : H := (1 - t) • dStar + t • x
    have hxtK : WithLp.toLp 2 (xt, zStar) ∈ K :=
      ⟨hC₁_conv hdStarC₁ hxC₁ (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t), hzStarC₂⟩
    have hle := hpStar_global _ hxtK
    change ⟪c, dStar⟫_ℝ + (lam / 2) * ‖dStar - zStar‖ ^ 2 ≤
      ⟪c, xt⟫_ℝ + (lam / 2) * ‖xt - zStar‖ ^ 2 at hle
    have hxt_sub : xt - dStar = t • (x - dStar) := by dsimp only [xt]; module
    have hxt_z : xt - zStar = (dStar - zStar) + t • (x - dStar) := by rw [← hxt_sub]; abel
    rw [hxt_z, norm_add_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht_pos.le, mul_pow,
      show xt = dStar + t • (x - dStar) by rw [← hxt_sub]; abel,
      inner_add_right, real_inner_smul_right] at hle
    have hlin : 0 ≤ t * (⟪c, x - dStar⟫_ℝ + lam * ⟪dStar - zStar, x - dStar⟫_ℝ +
        t * ((lam / 2) * ‖x - dStar‖ ^ 2)) := by linarith
    have hdiv : 0 ≤ ⟪c, x - dStar⟫_ℝ + lam * ⟪dStar - zStar, x - dStar⟫_ℝ +
        t * ((lam / 2) * ‖x - dStar‖ ^ 2) := nonneg_of_mul_nonneg_right hlin ht_pos
    have ht_bd : t * ((lam / 2) * ‖x - dStar‖ ^ 2) ≤ η := by
      have h1 : t * (lam * ‖x - dStar‖ ^ 2 + 1) ≤ η :=
        (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      nlinarith [sq_nonneg ‖x - dStar‖]
    have hν_in : ⟪c - νStar, x - dStar⟫_ℝ =
        ⟪c, x - dStar⟫_ℝ + lam * ⟪dStar - zStar, x - dStar⟫_ℝ := by
      dsimp only [νStar]
      rw [inner_sub_left, real_inner_smul_left, show zStar - dStar = -(dStar - zStar) by abel,
        inner_neg_left]; ring
    linarith
  have hopt₂ : ∀ y ∈ C₂, 0 ≤ ⟪νStar, y - (zStar - v)⟫_ℝ := by
    intro y hyC₂
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    let t : ℝ := min 1 (η / (lam * ‖y - (zStar - v)‖ ^ 2 + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hη (by positivity))
    have ht_le : t ≤ 1 := min_le_left _ _
    let yt : H := (1 - t) • (zStar - v) + t • y
    have hytC₂ : yt ∈ C₂ :=
      hC₂_conv hzStarC₂ hyC₂ (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t)
    have hytK : WithLp.toLp 2 (dStar, yt + v) ∈ K := ⟨hdStarC₁, by simpa using hytC₂⟩
    have hle := hpStar_global _ hytK
    change ⟪c, dStar⟫_ℝ + (lam / 2) * ‖dStar - zStar‖ ^ 2 ≤
      ⟪c, dStar⟫_ℝ + (lam / 2) * ‖dStar - (yt + v)‖ ^ 2 at hle
    have hyt_sub : (yt + v) - zStar = t • (y - (zStar - v)) := by
      dsimp only [yt]
      calc (1 - t) • (zStar - v) + t • y + v - zStar
          = (1 - t) • (zStar - v) + t • y - (zStar - v) := by abel
        _ = t • (y - (zStar - v)) := by module
    have hdz : dStar - (yt + v) = (dStar - zStar) - t • (y - (zStar - v)) := by
      rw [← hyt_sub]; abel
    rw [hdz, norm_sub_sq_real (dStar - zStar) (t • (y - (zStar - v))), real_inner_smul_right,
      norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at hle
    have hlin : 0 ≤ t * (-lam * ⟪dStar - zStar, y - (zStar - v)⟫_ℝ +
        t * ((lam / 2) * ‖y - (zStar - v)‖ ^ 2)) := by linarith
    have hdiv : 0 ≤ -lam * ⟪dStar - zStar, y - (zStar - v)⟫_ℝ +
        t * ((lam / 2) * ‖y - (zStar - v)‖ ^ 2) := nonneg_of_mul_nonneg_right hlin ht_pos
    have ht_bd : t * ((lam / 2) * ‖y - (zStar - v)‖ ^ 2) ≤ η := by
      have h1 : t * (lam * ‖y - (zStar - v)‖ ^ 2 + 1) ≤ η :=
        (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      nlinarith [sq_nonneg ‖y - (zStar - v)‖]
    have hν_in : ⟪νStar, y - (zStar - v)⟫_ℝ = -lam * ⟪dStar - zStar, y - (zStar - v)⟫_ℝ := by
      dsimp only [νStar]
      rw [real_inner_smul_left, show zStar - dStar = -(dStar - zStar) by abel,
        inner_neg_left]; ring
    linarith
  set τ : ℝ := (σ : ℝ)
  have hτ_pos : 0 < τ := NNReal.coe_pos.2 hσ
  set wStar : H := dStar + τ • νStar
  refine ⟨wStar, ?_⟩
  have hd_proj : TauCeti.proximalMap f σ wStar = dStar := by
    rw [proximalMap_linearAddIndicator hC₁_ne hC₁_comp.isClosed hC₁_conv c hσ wStar]
    symm
    rw [GameTheory.eq_hilbertProjection_iff]
    refine ⟨hdStarC₁, fun x hx ↦ ?_⟩
    have h1 := hopt₁ x hx
    rw [show wStar - τ • c - dStar = τ • (νStar - c) by dsimp only [wStar]; module,
      real_inner_smul_left, show νStar - c = -(c - νStar) by abel, inner_neg_left]
    nlinarith
  set yStar : H := zStar - v
  set p₂ : H := GameTheory.hilbertProjection C₂ hC₂_ne hC₂_closed.isComplete hC₂_conv
    (yStar + v - τ • νStar)
  have hp₂C₂ : p₂ ∈ C₂ :=
    GameTheory.hilbertProjection_mem C₂ hC₂_ne hC₂_closed.isComplete hC₂_conv _
  have hp₂_dist : ‖yStar - p₂‖ ≤ Real.sqrt (‖v‖ * δ) := by
    have hproj := GameTheory.inner_hilbertProjection_le_zero
      hC₂_ne hC₂_closed.isComplete hC₂_conv (yStar + v - τ • νStar) hzStarC₂
    change ⟪yStar + v - τ • νStar - p₂, yStar - p₂⟫_ℝ ≤ 0 at hproj
    rw [show yStar + v - τ • νStar - p₂ = (yStar - p₂) + v - τ • νStar by abel,
      inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left] at hproj
    have hν_term : 0 ≤ τ * ⟪νStar, p₂ - yStar⟫_ℝ := mul_nonneg hτ_pos.le (hopt₂ p₂ hp₂C₂)
    have hν_neg : ⟪νStar, yStar - p₂⟫_ℝ = -⟪νStar, p₂ - yStar⟫_ℝ := by
      rw [show yStar - p₂ = -(p₂ - yStar) by abel, inner_neg_right]
    rw [hν_neg, mul_neg, sub_neg_eq_add] at hproj
    have hv_term : -⟪v, dStar - zStar⟫_ℝ ≤ ⟪v, yStar - p₂⟫_ℝ := by
      have h1 := norm_sq_le_inner_minimalDisplacementVec_sub
        hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv hdStarC₁ hp₂C₂
      dsimp only at h1
      have h2 := norm_sq_le_inner_minimalDisplacementVec_sub
        hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv hx₁ hx₂
      dsimp only at h2
      rw [hv_eq, real_inner_self_eq_norm_sq] at h2
      have hsplit : dStar - p₂ = (dStar - zStar) + (yStar - p₂) + v := by
        dsimp only [yStar]; abel
      rw [hsplit, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq] at h1
      linarith
    have hcs : -⟪v, dStar - zStar⟫_ℝ ≥ -(‖v‖ * δ) := by
      have := (real_inner_le_norm v (dStar - zStar)).trans
        (mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg v))
      linarith
    have hsq_le : ‖yStar - p₂‖ ^ 2 ≤ ‖v‖ * δ := by linarith
    rw [← Real.sqrt_sq (norm_nonneg (yStar - p₂))]
    exact Real.sqrt_le_sqrt hsq_le
  have hz_proj : TauCeti.proximalMap g σ ((2 : ℝ) • dStar - wStar) =
      GameTheory.hilbertProjection C₂ hC₂_ne hC₂_closed.isComplete hC₂_conv
        ((2 : ℝ) • dStar - wStar) := by
    have hg_eq : g = fun d ↦ ((⟪(0 : H), d⟫_ℝ : ℝ) : EReal) + TauCeti.erealIndicator C₂ d := by
      funext d; simp [g]
    rw [hg_eq, proximalMap_linearAddIndicator hC₂_ne hC₂_closed hC₂_conv 0 hσ]; simp
  have hz_dist : ‖TauCeti.proximalMap g σ ((2 : ℝ) • dStar - wStar) - p₂‖ ≤ δ := by
    rw [hz_proj]
    have hlip := GameTheory.lipschitzWith_one_hilbertProjection
      C₂ hC₂_ne hC₂_closed.isComplete hC₂_conv
    have hd : ‖GameTheory.hilbertProjection C₂ hC₂_ne hC₂_closed.isComplete hC₂_conv
          ((2 : ℝ) • dStar - wStar) - p₂‖ ≤
        ‖((2 : ℝ) • dStar - wStar) - (yStar + v - τ • νStar)‖ := by
      simpa [p₂, dist_eq_norm] using
        hlip.dist_le_mul ((2 : ℝ) • dStar - wStar) (yStar + v - τ • νStar)
    have harg : ((2 : ℝ) • dStar - wStar) - (yStar + v - τ • νStar) = dStar - zStar := by
      dsimp only [wStar, yStar]; module
    rw [harg] at hd
    exact hd.trans hdiff_le
  have hstep_eq : wStar - proxDouglasRachfordOp f g σ wStar =
      (dStar - zStar) + v + (yStar - p₂) +
        (p₂ - TauCeti.proximalMap g σ ((2 : ℝ) • dStar - wStar)) := by
    rw [sub_proxDouglasRachfordOp_eq_sub, hd_proj]
    dsimp only [yStar]; abel
  have hsqrt_δ : Real.sqrt δ ≤ q_eps := by
    calc Real.sqrt δ ≤ Real.sqrt (q_eps ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
      _ = q_eps := Real.sqrt_sq hq_eps_pos.le
  have hδ_le_sqrt : δ ≤ Real.sqrt δ := by
    have hsq : δ ^ 2 ≤ δ := by nlinarith [min_le_left (1 : ℝ) (q_eps ^ 2), hδ_pos]
    calc δ = Real.sqrt (δ ^ 2) := (Real.sqrt_sq hδ_pos.le).symm
      _ ≤ Real.sqrt δ := Real.sqrt_le_sqrt hsq
  have hq_eps_bd : (2 + Real.sqrt ‖v‖) * q_eps ≤ ε := by
    have h1 : q_eps * (2 + Real.sqrt ‖v‖ + 1) = ε :=
      div_mul_cancel₀ _ (by positivity)
    nlinarith [Real.sqrt_nonneg ‖v‖, hq_eps_pos]
  calc ‖wStar - proxDouglasRachfordOp f g σ wStar‖
      ≤ ‖dStar - zStar‖ + ‖v‖ + ‖yStar - p₂‖ +
          ‖p₂ - TauCeti.proximalMap g σ ((2 : ℝ) • dStar - wStar)‖ := by
        rw [hstep_eq]
        linarith [norm_add_le ((dStar - zStar) + v + (yStar - p₂))
          (p₂ - TauCeti.proximalMap g σ ((2 : ℝ) • dStar - wStar)),
          norm_add_le ((dStar - zStar) + v) (yStar - p₂), norm_add_le (dStar - zStar) v]
    _ ≤ δ + ‖v‖ + Real.sqrt (‖v‖ * δ) + δ := by
        linarith [norm_sub_rev p₂ (TauCeti.proximalMap g σ ((2 : ℝ) • dStar - wStar))]
    _ = ‖v‖ + (2 * δ + Real.sqrt ‖v‖ * Real.sqrt δ) := by
        rw [Real.sqrt_mul (norm_nonneg v)]; ring
    _ ≤ ‖v‖ + (2 + Real.sqrt ‖v‖) * q_eps := by
        nlinarith [Real.sqrt_nonneg ‖v‖]
    _ ≤ ‖v‖ + ε := by linarith

/-- **Infeasible Douglas–Rachford step convergence to the minimal displacement vector**: for
$f(d) = \langle c, d \rangle + I_{C_1}(d)$ and $g(d) = I_{C_2}(d)$ with $C_1$ nonempty compact
convex, $C_2$ nonempty closed convex in a finite-dimensional real inner product space, and
$\sigma > 0$, the step differences $w_k - w_{k+1}$ of $w_k = (T_{\mathrm{DR}}^{f,g,\sigma})^k(w_0)$
converge to $v = \mathrm{proj}_{C_1 - C_2}(0)$. -/
theorem tendsto_sub_proxDouglasRachford_iterate_minimalDisplacementVec {C₁ C₂ : Set H}
    (hC₁_ne : C₁.Nonempty) (hC₁_comp : IsCompact C₁) (hC₁_conv : Convex ℝ C₁)
    (hC₂_ne : C₂.Nonempty) (hC₂_closed : IsClosed C₂) (hC₂_conv : Convex ℝ C₂)
    (c : H) {σ : ℝ≥0} (hσ : 0 < σ) (w₀ : H) :
    let f : H → EReal := fun d ↦ ((⟪c, d⟫_ℝ : ℝ) : EReal) + TauCeti.erealIndicator C₁ d
    let g : H → EReal := TauCeti.erealIndicator C₂
    let w : ℕ → H := fun k ↦ (proxDouglasRachfordOp f g σ)^[k] w₀
    Tendsto (fun k ↦ w k - w (k + 1)) atTop
      (𝓝 (minimalDisplacementVec C₁ C₂ hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv)) := by
  intro f g w
  set v := minimalDisplacementVec C₁ C₂ hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv
  set T := proxDouglasRachfordOp f g σ
  obtain ⟨hf_prop, hf_conv, hf_lsc⟩ :=
    linearAddIndicator_regularity hC₁_ne hC₁_comp.isClosed hC₁_conv c
  have hg_eq : g = fun d ↦ ((⟪(0 : H), d⟫_ℝ : ℝ) : EReal) + TauCeti.erealIndicator C₂ d := by
    funext d; simp [g]
  obtain ⟨hg_prop, hg_conv, hg_lsc⟩ :=
    hg_eq ▸ linearAddIndicator_regularity hC₂_ne hC₂_closed hC₂_conv 0
  have hT_firm : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
    norm_proxDouglasRachfordOp_sub_sq_add_le hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hσ
  have hT_lip : LipschitzWith 1 T :=
    lipschitzWith_one_proxDouglasRachfordOp hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hσ
  obtain ⟨L, _, hL_lim, _⟩ := bailion_bruck_reich_norm_sub_le hT_firm hT_lip w₀ w₀
  have hstep_mem : ∀ k, TauCeti.proximalMap f σ (w k) ∈ C₁ ∧
      TauCeti.proximalMap g σ ((2 : ℝ) • TauCeti.proximalMap f σ (w k) - w k) ∈ C₂ ∧
      w k - w (k + 1) = TauCeti.proximalMap f σ (w k) -
        TauCeti.proximalMap g σ ((2 : ℝ) • TauCeti.proximalMap f σ (w k) - w k) := by
    intro k
    refine ⟨?_, ?_, ?_⟩
    · rw [proximalMap_linearAddIndicator hC₁_ne hC₁_comp.isClosed hC₁_conv c hσ]
      exact GameTheory.hilbertProjection_mem _ _ _ _ _
    · rw [hg_eq, proximalMap_linearAddIndicator hC₂_ne hC₂_closed hC₂_conv 0 hσ]
      exact GameTheory.hilbertProjection_mem _ _ _ _ _
    · have hk1 : w (k + 1) = T (w k) := Function.iterate_succ_apply' T k w₀
      rw [hk1]; exact sub_proxDouglasRachfordOp_eq_sub f g σ (w k)
  have hL_ge : ‖v‖ ≤ L := by
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hL_lim fun k ↦ ?_
    obtain ⟨hdC₁, hzC₂, heq⟩ := hstep_mem k
    change ‖v‖ ≤ ‖w k - w (k + 1)‖
    rw [heq]
    exact norm_minimalDisplacementVec_le_norm_sub
      hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv hdC₁ hzC₂
  have hL_le : L ≤ ‖v‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, hy⟩ := exists_norm_sub_proxDouglasRachford_le
      hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv c hσ hε
    obtain ⟨L', _, hL'_lim, hL'_le⟩ := bailion_bruck_reich_norm_sub_le hT_firm hT_lip w₀ y
    rw [tendsto_nhds_unique hL_lim hL'_lim]
    exact hL'_le.trans hy
  have hL_eq : L = ‖v‖ := le_antisymm hL_le hL_ge
  rw [hL_eq] at hL_lim
  have hsq_le : ∀ k, ‖(w k - w (k + 1)) - v‖ ^ 2 ≤ ‖w k - w (k + 1)‖ ^ 2 - ‖v‖ ^ 2 := by
    intro k
    obtain ⟨hdC₁, hzC₂, heq⟩ := hstep_mem k
    have hin := norm_sq_le_inner_minimalDisplacementVec_sub
      hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv hdC₁ hzC₂
    dsimp only at hin
    rw [← heq, real_inner_comm] at hin
    rw [norm_sub_sq_real]
    linarith
  have hsq_lim : Tendsto (fun k ↦ ‖(w k - w (k + 1)) - v‖ ^ 2) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k ↦ ‖w k - w (k + 1)‖ ^ 2 - ‖v‖ ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ ‖w k - w (k + 1)‖ ^ 2) atTop (𝓝 (‖v‖ ^ 2)) :=
        hL_lim.pow 2
      have h2 : Tendsto (fun k ↦ ‖w k - w (k + 1)‖ ^ 2 - ‖v‖ ^ 2) atTop (𝓝 (‖v‖ ^ 2 - ‖v‖ ^ 2)) :=
        h1.sub_const (‖v‖ ^ 2)
      rwa [sub_self] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hsq_le)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using hsq_lim.sqrt)

/-- **Asymptotic regularity of the primal shadow sequence**: under the standing assumptions of
`tendsto_sub_proxDouglasRachford_iterate_minimalDisplacementVec`, the primal shadow steps
$d_{k+1} - d_k$ converge to $0$. -/
theorem tendsto_primalShadow_sub_succ_zero {C₁ C₂ : Set H}
    (hC₁_ne : C₁.Nonempty) (hC₁_comp : IsCompact C₁) (hC₁_conv : Convex ℝ C₁)
    (hC₂_ne : C₂.Nonempty) (hC₂_closed : IsClosed C₂) (hC₂_conv : Convex ℝ C₂)
    (c : H) {σ : ℝ≥0} (hσ : 0 < σ) (w₀ : H) :
    let f : H → EReal := fun d ↦ ((⟪c, d⟫_ℝ : ℝ) : EReal) + TauCeti.erealIndicator C₁ d
    let g : H → EReal := TauCeti.erealIndicator C₂
    let w : ℕ → H := fun k ↦ (proxDouglasRachfordOp f g σ)^[k] w₀
    let d : ℕ → H := fun k ↦ TauCeti.proximalMap f σ (w k)
    Tendsto (fun k ↦ d (k + 1) - d k) atTop (𝓝 0) := by
  intro f g w d
  set v := minimalDisplacementVec C₁ C₂ hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv
  obtain ⟨x₁, hx₁, x₂, hx₂, hv_eq⟩ := Set.mem_sub.mp (minimalDisplacementVec_mem_sub
    hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv)
  have hw_lim := tendsto_sub_proxDouglasRachford_iterate_minimalDisplacementVec
    hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv c hσ w₀
  dsimp only at hw_lim
  have hg_eq : g = fun u ↦ ((⟪(0 : H), u⟫_ℝ : ℝ) : EReal) + TauCeti.erealIndicator C₂ u := by
    funext u; simp [g]
  let z : ℕ → H := fun k ↦ TauCeti.proximalMap g σ ((2 : ℝ) • d k - w k)
  have hd_mem : ∀ k, d k ∈ C₁ := fun k ↦ by
    dsimp only [d]
    rw [proximalMap_linearAddIndicator hC₁_ne hC₁_comp.isClosed hC₁_conv c hσ]
    exact GameTheory.hilbertProjection_mem _ _ _ _ _
  have hz_mem : ∀ k, z k ∈ C₂ := fun k ↦ by
    dsimp only [z]
    rw [hg_eq, proximalMap_linearAddIndicator hC₂_ne hC₂_closed hC₂_conv 0 hσ]
    exact GameTheory.hilbertProjection_mem _ _ _ _ _
  have hdz_eq : ∀ k, d k - z k = w k - w (k + 1) := fun k ↦ by
    have hk1 : w (k + 1) = proxDouglasRachfordOp f g σ (w k) :=
      Function.iterate_succ_apply' _ k w₀
    rw [hk1]; exact (sub_proxDouglasRachfordOp_eq_sub f g σ (w k)).symm
  have hvv : ⟪v, x₁⟫_ℝ - ⟪v, x₂⟫_ℝ = ‖v‖ ^ 2 := by
    rw [← inner_sub_right, hv_eq, real_inner_self_eq_norm_sq]
  have hd_in_lim : Tendsto (fun k ↦ ⟪v, d k⟫_ℝ) atTop (𝓝 ⟪v, x₁⟫_ℝ) := by
    have hlim_rhs : Tendsto (fun k ↦ ⟪v, x₂⟫_ℝ + ⟪v, w k - w (k + 1)⟫_ℝ)
        atTop (𝓝 ⟪v, x₁⟫_ℝ) := by
      have h1 : Tendsto (fun k ↦ ⟪v, w k - w (k + 1)⟫_ℝ) atTop (𝓝 (‖v‖ ^ 2)) := by
        have hin : Tendsto (fun k ↦ ⟪v, w k - w (k + 1)⟫_ℝ) atTop (𝓝 ⟪v, v⟫_ℝ) :=
          ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ v) atTop (𝓝 v)).inner (𝕜 := ℝ) hw_lim)
        simpa only [real_inner_self_eq_norm_sq] using hin
      have hsub : Tendsto (fun k ↦ ⟪v, w k - w (k + 1)⟫_ℝ - ‖v‖ ^ 2) atTop (𝓝 0) := by
        have h' := h1.sub_const (‖v‖ ^ 2)
        rwa [sub_self] at h'
      have hadd := (tendsto_const_nhds (x := ⟪v, x₂⟫_ℝ + ‖v‖ ^ 2)).add hsub
      rw [add_zero, show ⟪v, x₂⟫_ℝ + ‖v‖ ^ 2 = ⟪v, x₁⟫_ℝ by linarith [hvv]] at hadd
      exact hadd.congr fun _ ↦ by linarith [hvv]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (Eventually.of_forall fun k ↦ ?_) (Eventually.of_forall fun k ↦ ?_)
    · have h1 := norm_sq_le_inner_minimalDisplacementVec_sub
        hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv (hd_mem k) hx₂
      dsimp only at h1; rw [inner_sub_right] at h1; linarith [hvv]
    · have h2 := norm_sq_le_inner_minimalDisplacementVec_sub
        hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv hx₁ (hz_mem k)
      dsimp only at h2; rw [inner_sub_right] at h2
      have h3 : ⟪v, d k⟫_ℝ - ⟪v, z k⟫_ℝ = ⟪v, w k - w (k + 1)⟫_ℝ := by
        rw [← inner_sub_right, hdz_eq k]
      change ⟪v, d k⟫_ℝ ≤ ⟪v, x₂⟫_ℝ + ⟪v, w k - w (k + 1)⟫_ℝ
      linarith [hvv]
  obtain ⟨R₁, hR₁⟩ := isBounded_iff_forall_norm_le.mp hC₁_comp.isBounded
  have hd_sq_le : ∀ k, ‖d (k + 1) - d k‖ ^ 2 ≤
      ‖(w k - w (k + 1)) - v‖ * (2 * max 0 R₁) - ⟪v, d (k + 1) - d k⟫_ℝ := by
    intro k
    have hproj := GameTheory.norm_hilbertProjection_sub_sq_le_inner
      hC₁_ne hC₁_comp.isClosed.isComplete hC₁_conv
      (w (k + 1) - (σ : ℝ) • c) (w k - (σ : ℝ) • c)
    have hdk : d k = GameTheory.hilbertProjection C₁ hC₁_ne hC₁_comp.isClosed.isComplete hC₁_conv
        (w k - (σ : ℝ) • c) :=
      proximalMap_linearAddIndicator hC₁_ne hC₁_comp.isClosed hC₁_conv c hσ (w k)
    have hdk1 : d (k + 1) = GameTheory.hilbertProjection C₁ hC₁_ne hC₁_comp.isClosed.isComplete
        hC₁_conv (w (k + 1) - (σ : ℝ) • c) :=
      proximalMap_linearAddIndicator hC₁_ne hC₁_comp.isClosed hC₁_conv c hσ (w (k + 1))
    rw [← hdk1, ← hdk, sub_sub_sub_cancel_right] at hproj
    have hsplit : w (k + 1) - w k = -((w k - w (k + 1)) - v) - v := by abel
    rw [hsplit, inner_sub_left, inner_neg_left] at hproj
    have hd_bd : ‖d (k + 1) - d k‖ ≤ 2 * max 0 R₁ := by
      have h1 : ‖d (k + 1)‖ ≤ max 0 R₁ := (hR₁ _ (hd_mem (k + 1))).trans (le_max_right 0 R₁)
      have h2 : ‖d k‖ ≤ max 0 R₁ := (hR₁ _ (hd_mem k)).trans (le_max_right 0 R₁)
      linarith [norm_sub_le (d (k + 1)) (d k)]
    have hcs : -⟪(w k - w (k + 1)) - v, d (k + 1) - d k⟫_ℝ ≤
        ‖(w k - w (k + 1)) - v‖ * (2 * max 0 R₁) := by
      have hle := (real_inner_le_norm (-((w k - w (k + 1)) - v)) (d (k + 1) - d k)).trans
        (mul_le_mul_of_nonneg_left hd_bd (norm_nonneg _))
      rwa [inner_neg_left, norm_neg] at hle
    linarith
  have hd_sq_lim : Tendsto (fun k ↦ ‖d (k + 1) - d k‖ ^ 2) atTop (𝓝 0) := by
    have hlim1 : Tendsto (fun k ↦ ‖(w k - w (k + 1)) - v‖ * (2 * max 0 R₁) -
        ⟪v, d (k + 1) - d k⟫_ℝ) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ ‖(w k - w (k + 1)) - v‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hw_lim
      have h2 : Tendsto (fun k ↦ ⟪v, d (k + 1) - d k⟫_ℝ) atTop (𝓝 0) := by
        simpa [inner_sub_right] using (hd_in_lim.comp (tendsto_add_atTop_nat 1)).sub hd_in_lim
      simpa using (h1.mul_const (2 * max 0 R₁)).sub h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim1
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hd_sq_le)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using hd_sq_lim.sqrt)

/-- **Cluster points of infeasible primal shadows realize the minimal distance**: any cluster
point $(\bar{d}, \bar{z})$ of $(d_k, z_k)$ satisfies $\bar{d} \in C_1$, $\bar{z} \in C_2$,
$\bar{d} - \bar{z} = v$, and $\|\bar{d} - \bar{z}\| \le \|x - y\|$ for all $x \in C_1$ and
$y \in C_2$. -/
theorem clusterPt_primalShadow_mem_argmin_dist {C₁ C₂ : Set H}
    (hC₁_ne : C₁.Nonempty) (hC₁_comp : IsCompact C₁) (hC₁_conv : Convex ℝ C₁)
    (hC₂_ne : C₂.Nonempty) (hC₂_closed : IsClosed C₂) (hC₂_conv : Convex ℝ C₂)
    (c : H) {σ : ℝ≥0} (hσ : 0 < σ) (w₀ : H) {dBar zBar : H}
    (hclust : MapClusterPt (dBar, zBar) atTop
      (fun k ↦
        let f : H → EReal := fun d ↦ ((⟪c, d⟫_ℝ : ℝ) : EReal) + TauCeti.erealIndicator C₁ d
        let g : H → EReal := TauCeti.erealIndicator C₂
        let w : ℕ → H := fun m ↦ (proxDouglasRachfordOp f g σ)^[m] w₀
        let d := TauCeti.proximalMap f σ (w k)
        (d, TauCeti.proximalMap g σ ((2 : ℝ) • d - w k)))) :
    dBar ∈ C₁ ∧ zBar ∈ C₂ ∧
      dBar - zBar =
        minimalDisplacementVec C₁ C₂ hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv ∧
      ∀ x ∈ C₁, ∀ y ∈ C₂, ‖dBar - zBar‖ ≤ ‖x - y‖ := by
  let f : H → EReal := fun d ↦ ((⟪c, d⟫_ℝ : ℝ) : EReal) + TauCeti.erealIndicator C₁ d
  let g : H → EReal := TauCeti.erealIndicator C₂
  let w : ℕ → H := fun m ↦ (proxDouglasRachfordOp f g σ)^[m] w₀
  let seq : ℕ → H × H := fun k ↦
    let d := TauCeti.proximalMap f σ (w k)
    (d, TauCeti.proximalMap g σ ((2 : ℝ) • d - w k))
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := subseq_tendsto_of_neBot hclust
  have hd_lim : Tendsto (fun j ↦ (seq (φ j)).1) atTop (𝓝 dBar) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hz_lim : Tendsto (fun j ↦ (seq (φ j)).2) atTop (𝓝 zBar) :=
    continuous_snd.continuousAt.tendsto.comp hφ_lim
  have hg_eq : g = fun u ↦ ((⟪(0 : H), u⟫_ℝ : ℝ) : EReal) + TauCeti.erealIndicator C₂ u := by
    funext u; simp [g]
  have hd_mem : ∀ k, (seq k).1 ∈ C₁ := fun k ↦ by
    dsimp only [seq]
    rw [proximalMap_linearAddIndicator hC₁_ne hC₁_comp.isClosed hC₁_conv c hσ]
    exact GameTheory.hilbertProjection_mem _ _ _ _ _
  have hz_mem : ∀ k, (seq k).2 ∈ C₂ := fun k ↦ by
    dsimp only [seq]
    rw [hg_eq, proximalMap_linearAddIndicator hC₂_ne hC₂_closed hC₂_conv 0 hσ]
    exact GameTheory.hilbertProjection_mem _ _ _ _ _
  have hdBarC₁ : dBar ∈ C₁ :=
    hC₁_comp.isClosed.mem_of_tendsto hd_lim (Eventually.of_forall fun j ↦ hd_mem _)
  have hzBarC₂ : zBar ∈ C₂ :=
    hC₂_closed.mem_of_tendsto hz_lim (Eventually.of_forall fun j ↦ hz_mem _)
  have hw_lim := tendsto_sub_proxDouglasRachford_iterate_minimalDisplacementVec
    hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv c hσ w₀
  have hsub_eq : ∀ k, (seq k).1 - (seq k).2 = w k - w (k + 1) := fun k ↦ by
    have hk1 : w (k + 1) = proxDouglasRachfordOp f g σ (w k) :=
      Function.iterate_succ_apply' _ k w₀
    rw [hk1]; exact (sub_proxDouglasRachfordOp_eq_sub f g σ (w k)).symm
  have hdiff_lim : Tendsto (fun j ↦ (seq (φ j)).1 - (seq (φ j)).2) atTop
      (𝓝 (minimalDisplacementVec C₁ C₂ hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv)) := by
    simp_rw [hsub_eq]; exact hw_lim.comp hφ_mono.tendsto_atTop
  have hdv : dBar - zBar =
      minimalDisplacementVec C₁ C₂ hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv :=
    tendsto_nhds_unique (hd_lim.sub hz_lim) hdiff_lim
  refine ⟨hdBarC₁, hzBarC₂, hdv, fun x hx y hy ↦ ?_⟩
  rw [hdv]
  exact norm_minimalDisplacementVec_le_norm_sub
    hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv hx hy

private lemma exists_strictMono_mul_tendsto_zero {a : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k)
    (ha_sum : Summable a) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun j ↦ (ψ j : ℝ) * a (ψ j)) atTop (𝓝 0) := by
  classical
  have htail : Tendsto (fun M ↦ ∑' k, a (k + M)) atTop (𝓝 0) := by
    have heq : (fun M ↦ ∑' k, a (k + M)) = fun M ↦ (∑' k, a k) - ∑ k ∈ Finset.range M, a k := by
      funext M
      linarith [ha_sum.sum_add_tsum_nat_add M]
    rw [heq]
    have hsub := (tendsto_const_nhds (x := ∑' k, a k)).sub ha_sum.hasSum.tendsto_sum_nat
    simpa [sub_self] using hsub
  have hM : ∀ j : ℕ, ∃ M : ℕ, ∑' k, a (k + M) < 1 / ((j : ℝ) + 1) := fun j ↦
    ((tendsto_order.mp htail).2 (1 / ((j : ℝ) + 1)) (by positivity)).exists
  let N : ℕ → ℕ := Nat.rec (max 1 (Nat.find (hM 0)))
    fun j prev ↦ max (2 * prev) (Nat.find (hM (j + 1)))
  have hN_pos : ∀ j, 1 ≤ N j := by
    intro j
    induction j with
    | zero => exact le_max_left 1 _
    | succ j ih =>
      exact le_trans ih (le_trans (Nat.le_mul_of_pos_left (N j) two_pos) (le_max_left _ _))
  have hN_step : ∀ j, 2 * N j ≤ N (j + 1) := fun _ ↦ le_max_left _ _
  have hN_sum : ∀ j, ∑' k, a (k + N j) < 1 / ((j : ℝ) + 1) := by
    intro j
    have hle : Nat.find (hM j) ≤ N j := by cases j <;> exact le_max_right _ _
    have hle_sum : ∑' k, a (k + N j) ≤ ∑' k, a (k + Nat.find (hM j)) := by
      refine Summable.tsum_le_tsum_of_inj (fun k ↦ k + (N j - Nat.find (hM j)))
        (fun _ _ h ↦ Nat.add_right_cancel h) (fun _ _ ↦ ha_nn _) (fun k ↦ ?_)
        ((summable_nat_add_iff (N j)).mpr ha_sum)
        ((summable_nat_add_iff (Nat.find (hM j))).mpr ha_sum)
      rw [add_assoc, Nat.sub_add_cancel hle]
    exact hle_sum.trans_lt (Nat.find_spec (hM j))
  have hIco_ne : ∀ j, (Finset.Ico (N j) (2 * N j)).Nonempty := fun j ↦
    Finset.nonempty_Ico.mpr (by have := hN_pos j; omega)
  choose ψ hψ_mem hψ_min using fun j ↦ Finset.exists_min_image _ a (hIco_ne j)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun j ↦ by
    have h1 := (Finset.mem_Ico.mp (hψ_mem j)).2
    have h2 := hN_step j
    have h3 := (Finset.mem_Ico.mp (hψ_mem (j + 1))).1
    omega
  refine ⟨ψ, hψ_mono, ?_⟩
  have hub : ∀ j : ℕ, (ψ j : ℝ) * a (ψ j) ≤ 2 / ((j : ℝ) + 1) := by
    intro j
    obtain ⟨_, hhi⟩ := Finset.mem_Ico.mp (hψ_mem j)
    let Nj : ℕ := N j
    have hsum_ico : (Nat.cast Nj : ℝ) * a (ψ j) ≤ ∑ k ∈ Finset.Ico Nj (2 * Nj), a k := by
      have hcard : (Finset.Ico Nj (2 * Nj)).card = Nj := by rw [Nat.card_Ico]; omega
      calc (Nat.cast Nj : ℝ) * a (ψ j)
          = (Nat.cast (Finset.Ico Nj (2 * Nj)).card : ℝ) * a (ψ j) := by rw [hcard]
        _ = (Finset.Ico Nj (2 * Nj)).card • a (ψ j) := (nsmul_eq_mul _ _).symm
        _ = ∑ _ ∈ Finset.Ico Nj (2 * Nj), a (ψ j) := (Finset.sum_const _).symm
        _ ≤ ∑ k ∈ Finset.Ico Nj (2 * Nj), a k := Finset.sum_le_sum fun k hk ↦ hψ_min j k hk
    have hsum_le_tsum : ∑ k ∈ Finset.Ico Nj (2 * Nj), a k ≤ ∑' k, a (k + Nj) := by
      rw [Finset.sum_Ico_eq_sum_range, show 2 * Nj - Nj = Nj by omega]
      have hcongr : ∑ m ∈ Finset.range Nj, a (Nj + m) =
          ∑ m ∈ Finset.range Nj, a (m + Nj) :=
        Finset.sum_congr rfl fun m _ ↦ by ring_nf
      rw [hcongr]
      exact ((summable_nat_add_iff Nj).mpr ha_sum).sum_le_tsum _ fun _ _ ↦ ha_nn _
    have hNa : (Nat.cast Nj : ℝ) * a (ψ j) ≤ 1 / ((j : ℝ) + 1) :=
      hsum_ico.trans (hsum_le_tsum.trans (hN_sum j).le)
    have hψ_cast : (ψ j : ℝ) ≤ 2 * (Nat.cast Nj : ℝ) := by exact_mod_cast hhi.le
    calc (ψ j : ℝ) * a (ψ j) ≤ (2 * (Nat.cast Nj : ℝ)) * a (ψ j) :=
          mul_le_mul_of_nonneg_right hψ_cast (ha_nn _)
      _ = 2 * ((Nat.cast Nj : ℝ) * a (ψ j)) := by ring
      _ ≤ 2 * (1 / ((j : ℝ) + 1)) := by linarith
      _ = 2 / ((j : ℝ) + 1) := by ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    (Eventually.of_forall fun j ↦ mul_nonneg (Nat.cast_nonneg _) (ha_nn _))
    (Eventually.of_forall hub)

/-- **Polyhedral best-approximation convergence of infeasible Douglas–Rachford**: when $C_1$ is a
nonempty compact convex polyhedron and $C_2$ is a nonempty convex polyhedron in a
finite-dimensional real inner product space, $c \in H$, $\sigma > 0$, and $w_0 \in H$, the primal
shadow sequence $d_k = \mathrm{prox}_{\sigma f}(w_k)$ for $f(d) = \langle c, d \rangle + I_{C_1}(d)$
and $g(d) = I_{C_2}(d)$ converges to a point $\bar{d} \in C_1 \cap (C_2 + v)$ minimizing
$x \mapsto \langle c, x \rangle$ on $C_1 \cap (C_2 + v)$, where
$v = \mathrm{minimalDisplacementVec}(C_1, C_2)$. -/
theorem tendsto_primalShadow_polyhedral_best_approx {C₁ C₂ : Set H}
    (hC₁_ne : C₁.Nonempty) (hC₁_comp : IsCompact C₁) (hC₁_poly : TauCeti.IsConvexPolyhedron C₁)
    (hC₂_ne : C₂.Nonempty) (hC₂_poly : TauCeti.IsConvexPolyhedron C₂)
    (c : H) {σ : ℝ≥0} (hσ : 0 < σ) (w₀ : H) :
    let f : H → EReal := fun d ↦ ((⟪c, d⟫_ℝ : ℝ) : EReal) + TauCeti.erealIndicator C₁ d
    let g : H → EReal := TauCeti.erealIndicator C₂
    let w : ℕ → H := fun k ↦ (proxDouglasRachfordOp f g σ)^[k] w₀
    let d : ℕ → H := fun k ↦ TauCeti.proximalMap f σ (w k)
    let v := minimalDisplacementVec C₁ C₂ hC₁_ne hC₁_comp hC₁_poly.convex
      hC₂_ne hC₂_poly.isClosed hC₂_poly.convex
    ∃ dBar ∈ C₁ ∩ ((fun y ↦ y + v) '' C₂),
      IsMinOn (fun x ↦ ⟪c, x⟫_ℝ) (C₁ ∩ ((fun y ↦ y + v) '' C₂)) dBar ∧
      Tendsto d atTop (𝓝 dBar) := by
  intro f g w d v
  have hC₁_conv : Convex ℝ C₁ := hC₁_poly.convex
  have hC₂_closed : IsClosed C₂ := hC₂_poly.isClosed
  have hC₂_conv : Convex ℝ C₂ := hC₂_poly.convex
  obtain ⟨m₁, a₁, b₁, hC₁_eq⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp hC₁_poly
  obtain ⟨m₂, a₂, b₂, hC₂_eq⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp hC₂_poly
  have hv_mem := minimalDisplacementVec_mem_sub
    hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv
  obtain ⟨x₁, hx₁, x₂, hx₂, hv_eq⟩ := Set.mem_sub.mp hv_mem
  let Kv : Set H := C₁ ∩ ((fun y ↦ y + v) '' C₂)
  have hKv_ne : Kv.Nonempty :=
    ⟨x₁, hx₁, x₂, hx₂, show x₂ + v = x₁ by dsimp only [v]; rw [← hv_eq]; abel⟩
  have hC₂v_closed : IsClosed ((fun y ↦ y + v) '' C₂) := by
    have heq : (fun y ↦ y + v) '' C₂ = (fun x ↦ x - v) ⁻¹' C₂ := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy,
        fun hx ↦ ⟨x - v, hx, sub_add_cancel x v⟩⟩
    rw [heq]
    exact hC₂_closed.preimage ((continuous_id : Continuous (id : H → H)).sub continuous_const)
  have hKv_comp : IsCompact Kv := hC₁_comp.inter_right hC₂v_closed
  obtain ⟨dHat, hdHat_kv, hdHat_min⟩ :=
    hKv_comp.exists_isMinOn hKv_ne
      ((continuous_const.inner (𝕜 := ℝ)
        (continuous_id : Continuous (id : H → H))).continuousOn)
  let A : Fin m₁ ⊕ Fin m₂ → H := Sum.elim a₁ a₂
  let B : Fin m₁ ⊕ Fin m₂ → ℝ := Sum.elim b₁ (fun j ↦ b₂ j + ⟪a₂ j, v⟫_ℝ)
  have hKv_iff : ∀ x : H, x ∈ Kv ↔ ∀ idx : Fin m₁ ⊕ Fin m₂, ⟪A idx, x⟫_ℝ ≤ B idx := by
    intro x
    simp only [Kv, Set.mem_inter_iff, Set.mem_image, hC₁_eq, hC₂_eq, Set.mem_ofPred_eq,
      Sum.forall, A, B, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨hx₁', y₂, hy₂, rfl⟩
      exact ⟨hx₁', fun j ↦ by rw [inner_add_right]; linarith [hy₂ j]⟩
    · rintro ⟨hx₁', hx₂'⟩
      refine ⟨hx₁', x - v, fun j ↦ ?_, sub_add_cancel x v⟩
      rw [inner_sub_right]
      linarith [hx₂' j]
  have hsum_nonpos : ∀ {ι : Type} [Fintype ι] (a : ι → H) (b lam : ι → ℝ) (p q : H),
      (∀ i, 0 ≤ lam i) → (∀ i, ⟪a i, p⟫_ℝ ≤ b i) → (∀ i, ⟪a i, p⟫_ℝ < b i → lam i = 0) →
      (∀ i, ⟪a i, q⟫_ℝ ≤ b i) → ∑ i : ι, ⟪lam i • a i, q - p⟫_ℝ ≤ 0 := by
    intro ι _ a b lam p q hnn hp hsupp hq
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [real_inner_smul_left]
    rcases eq_or_lt_of_le (hp i) with hact | hinact
    · rw [inner_sub_right]
      exact mul_nonpos_of_nonneg_of_nonpos (hnn i) (by linarith [hq i])
    · rw [hsupp i hinact, zero_mul]
  obtain ⟨d₀, ν₀, hd₀₁, hd₀₂, hopt₀₁, hopt₀₂⟩ : ∃ dH νH : H,
      dH ∈ C₁ ∧ dH - v ∈ C₂ ∧
      (∀ x ∈ C₁, 0 ≤ ⟪c - νH, x - dH⟫_ℝ) ∧
      (∀ y ∈ C₂, 0 ≤ ⟪νH, y - (dH - v)⟫_ℝ) := by
    obtain ⟨lam, hlam_nn, hlam_supp, hlam_eq⟩ :=
      TauCeti.mem_active_cone_of_forall_inner_le_zero A B ((hKv_iff dHat).mp hdHat_kv)
        fun y hy ↦ by
          have hmin : ⟪c, dHat⟫_ℝ ≤ ⟪c, y⟫_ℝ := (isMinOn_iff.mp hdHat_min) y ((hKv_iff y).mpr hy)
          rw [inner_neg_left, inner_sub_right]; linarith
    let νH : H := -(∑ j : Fin m₂, lam (Sum.inr j) • a₂ j)
    refine ⟨dHat, νH, hdHat_kv.1, ?_, fun x hxC₁ ↦ ?_, fun y hyC₂ ↦ ?_⟩
    · obtain ⟨y₂, hy₂, heq⟩ := hdHat_kv.2
      rwa [← heq, add_sub_cancel_right]
    · have hdiff : c - νH = -(∑ i : Fin m₁, lam (Sum.inl i) • a₁ i) := by
        have hsum_split : -c = (∑ i : Fin m₁, lam (Sum.inl i) • a₁ i) +
            (∑ j : Fin m₂, lam (Sum.inr j) • a₂ j) := by
          simpa [A, Fintype.sum_sum_type] using hlam_eq
        have := congrArg Neg.neg hsum_split
        dsimp only [νH]; rw [neg_neg] at this; rw [this]; abel
      rw [hdiff, inner_neg_left, sum_inner, neg_nonneg]
      exact hsum_nonpos (ι := Fin m₁) a₁ b₁ (fun i ↦ lam (Sum.inl i)) dHat x
        (fun i ↦ hlam_nn (Sum.inl i))
        (fun i ↦ ((hKv_iff dHat).mp hdHat_kv) (Sum.inl i))
        (fun i h ↦ hlam_supp (Sum.inl i) h)
        (fun i ↦ by rw [hC₁_eq] at hxC₁; exact hxC₁ i)
    · rw [show νH = -(∑ j : Fin m₂, lam (Sum.inr j) • a₂ j) from rfl,
        inner_neg_left, sum_inner, neg_nonneg]
      exact hsum_nonpos (ι := Fin m₂) a₂ b₂ (fun j ↦ lam (Sum.inr j)) (dHat - v) y
        (fun j ↦ hlam_nn (Sum.inr j))
        (fun j ↦ by
          have h := ((hKv_iff dHat).mp hdHat_kv) (Sum.inr j)
          dsimp only [A, B, Sum.elim_inr] at h
          rw [inner_sub_right]
          linarith)
        (fun j h ↦ hlam_supp (Sum.inr j) (by
          dsimp only [A, B, Sum.elim_inr]; rw [inner_sub_right] at h; linarith))
        (fun j ↦ by rw [hC₂_eq] at hyC₂; exact hyC₂ j)
  set T := proxDouglasRachfordOp f g σ
  set τ : ℝ := (σ : ℝ)
  have hτ_pos : 0 < τ := NNReal.coe_pos.2 hσ
  obtain ⟨hf_prop, hf_conv, hf_lsc⟩ :=
    linearAddIndicator_regularity hC₁_ne hC₁_comp.isClosed hC₁_conv c
  have hg_eq : g = fun u ↦ ((⟪(0 : H), u⟫_ℝ : ℝ) : EReal) + TauCeti.erealIndicator C₂ u := by
    funext u; simp [g]
  obtain ⟨hg_prop, hg_conv, hg_lsc⟩ :=
    hg_eq ▸ linearAddIndicator_regularity hC₂_ne hC₂_closed hC₂_conv 0
  have hT_firm : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
    norm_proxDouglasRachfordOp_sub_sq_add_le hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hσ
  let z : ℕ → H := fun k ↦ TauCeti.proximalMap g σ ((2 : ℝ) • d k - w k)
  have hd_mem : ∀ k, d k ∈ C₁ := fun k ↦ by
    dsimp only [d]; rw [proximalMap_linearAddIndicator hC₁_ne hC₁_comp.isClosed hC₁_conv c hσ]
    exact GameTheory.hilbertProjection_mem _ _ _ _ _
  have hz_mem : ∀ k, z k ∈ C₂ := fun k ↦ by
    dsimp only [z]; rw [hg_eq, proximalMap_linearAddIndicator hC₂_ne hC₂_closed hC₂_conv 0 hσ]
    exact GameTheory.hilbertProjection_mem _ _ _ _ _
  have hdz_eq : ∀ k, d k - z k = w k - w (k + 1) := fun k ↦ by
    have hk1 : w (k + 1) = T (w k) := Function.iterate_succ_apply' T k w₀
    rw [hk1]; exact (sub_proxDouglasRachfordOp_eq_sub f g σ (w k)).symm
  let u : ℕ → H := fun k ↦ w k + (k : ℝ) • v
  have hu_diff : ∀ k, u k - u (k + 1) = d k - z k - v := fun k ↦ by
    dsimp only [u]; rw [Nat.cast_add_one, add_smul, one_smul, hdz_eq k]; abel
  set w₀Hat := d₀ + τ • ν₀
  have hT_shift₀ : ∀ k : ℕ, T (w₀Hat - (k : ℝ) • v) = w₀Hat - ((k + 1 : ℕ) : ℝ) • v := by
    intro k
    have hd_p : TauCeti.proximalMap f σ (w₀Hat - (k : ℝ) • v) = d₀ := by
      rw [proximalMap_linearAddIndicator hC₁_ne hC₁_comp.isClosed hC₁_conv c hσ]
      symm; rw [GameTheory.eq_hilbertProjection_iff]
      refine ⟨hd₀₁, fun x hx ↦ ?_⟩
      have h1 := hopt₀₁ x hx
      have h2 := norm_sq_le_inner_minimalDisplacementVec_sub
        hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv hx hd₀₂
      dsimp only at h2
      rw [show x - (d₀ - v) = (x - d₀) + v by abel, inner_add_right,
        real_inner_self_eq_norm_sq] at h2
      have hsplit : w₀Hat - (k : ℝ) • v - τ • c - d₀ = τ • (ν₀ - c) - (k : ℝ) • v := by
        dsimp only [w₀Hat]; module
      rw [hsplit, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        show ν₀ - c = -(c - ν₀) by abel, inner_neg_left]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hz_p : TauCeti.proximalMap g σ ((2 : ℝ) • d₀ - (w₀Hat - (k : ℝ) • v)) = d₀ - v := by
      rw [hg_eq, proximalMap_linearAddIndicator hC₂_ne hC₂_closed hC₂_conv 0 hσ,
        smul_zero, sub_zero]
      symm; rw [GameTheory.eq_hilbertProjection_iff]
      refine ⟨hd₀₂, fun y hy ↦ ?_⟩
      have h1 := hopt₀₂ y hy
      have h2 := norm_sq_le_inner_minimalDisplacementVec_sub
        hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv hd₀₁ hy
      dsimp only at h2
      rw [show d₀ - y = v - (y - (d₀ - v)) by abel, inner_sub_right,
        real_inner_self_eq_norm_sq] at h2
      have hsplit : (2 : ℝ) • d₀ - (w₀Hat - (k : ℝ) • v) - (d₀ - v) =
          -τ • ν₀ + ((k : ℝ) + 1) • v := by
        dsimp only [w₀Hat]; module
      rw [hsplit, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    dsimp only [T]; rw [proxDouglasRachfordOp_apply, hd_p, hz_p, Nat.cast_add_one]; module
  have hfejer₀ : ∀ k, ‖u (k + 1) - w₀Hat‖ ^ 2 + ‖(d k - z k) - v‖ ^ 2 ≤ ‖u k - w₀Hat‖ ^ 2 := by
    intro k
    have hfirm := hT_firm (w k) (w₀Hat - (k : ℝ) • v)
    have hwk1 : T (w k) = w (k + 1) := (Function.iterate_succ_apply' T k w₀).symm
    rw [hwk1, hT_shift₀ k] at hfirm
    rw [show w (k + 1) - (w₀Hat - ((k + 1 : ℕ) : ℝ) • v) = u (k + 1) - w₀Hat by
        dsimp only [u]; module,
      show (w k - w (k + 1)) - ((w₀Hat - (k : ℝ) • v) - (w₀Hat - ((k + 1 : ℕ) : ℝ) • v)) =
        (d k - z k) - v by rw [← hdz_eq k, Nat.cast_add_one]; module,
      show w k - (w₀Hat - (k : ℝ) • v) = u k - w₀Hat by dsimp only [u]; module] at hfirm
    exact hfirm
  have hu_le₀ : ∀ k, ‖u k - w₀Hat‖ ≤ ‖u 0 - w₀Hat‖ := by
    intro k; induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have h1 := hfejer₀ k
      have h2 : ‖u (k + 1) - w₀Hat‖ ≤ ‖u k - w₀Hat‖ := by
        nlinarith [sq_nonneg ‖(d k - z k) - v‖, norm_nonneg (u (k + 1) - w₀Hat),
          norm_nonneg (u k - w₀Hat)]
      exact h2.trans ih
  let a : ℕ → ℝ := fun k ↦ ⟪v, d k - z k - v⟫_ℝ
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ by
    have h1 := norm_sq_le_inner_minimalDisplacementVec_sub
      hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv (hd_mem k) (hz_mem k)
    dsimp only [a] at h1 ⊢; rw [inner_sub_right, real_inner_self_eq_norm_sq]; linarith
  have ha_sum_eq : ∀ N : ℕ, ∑ k ∈ Finset.range N, a k = ⟪v, u 0 - u N⟫_ℝ := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]; dsimp only [a]
      rw [← hu_diff N, ← inner_add_right, sub_add_sub_cancel]
  have ha_sum : Summable a := by
    refine summable_of_sum_range_le (c := ‖v‖ * (2 * ‖u 0 - w₀Hat‖)) ha_nn fun N ↦ ?_
    rw [ha_sum_eq N]
    have h1 : ⟪v, u 0 - u N⟫_ℝ ≤ ‖v‖ * ‖u 0 - u N‖ := real_inner_le_norm v (u 0 - u N)
    have h2 : ‖u 0 - u N‖ ≤ 2 * ‖u 0 - w₀Hat‖ := by
      have htri := norm_sub_le_norm_sub_add_norm_sub (u 0) w₀Hat (u N)
      rw [norm_sub_rev w₀Hat (u N)] at htri; linarith [hu_le₀ N]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg v))
  obtain ⟨ψ, hψ_mono, hψ_lim⟩ := exists_strictMono_mul_tendsto_zero ha_nn ha_sum
  obtain ⟨R₁, hR₁⟩ := isBounded_iff_forall_norm_le.mp hC₁_comp.isBounded
  have hbd_pair : Bornology.IsBounded (Set.range fun j ↦ (u (ψ j), d (ψ j))) := by
    refine isBounded_iff_forall_norm_le.mpr
      ⟨max (‖u 0 - w₀Hat‖ + ‖w₀Hat‖) (max 0 R₁), ?_⟩
    rintro _ ⟨j, rfl⟩; rw [Prod.norm_def]; refine max_le ?_ ?_
    · have h1 := hu_le₀ (ψ j); have h2 := norm_le_norm_sub_add (u (ψ j)) w₀Hat
      exact (by linarith : ‖u (ψ j)‖ ≤ ‖u 0 - w₀Hat‖ + ‖w₀Hat‖).trans (le_max_left _ _)
    · exact ((hR₁ _ (hd_mem (ψ j))).trans (le_max_right 0 R₁)).trans (le_max_right _ _)
  obtain ⟨⟨uBar, dBar⟩, _, ρ, hρ_mono, hρ_lim⟩ :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hbd_pair.closure).tendsto_subseq
      fun j ↦ subset_closure (mem_range_self j)
  let φ : ℕ → ℕ := ψ ∘ ρ
  have hφ_mono : StrictMono φ := hψ_mono.comp hρ_mono
  have hu_φ : Tendsto (fun m ↦ u (φ m)) atTop (𝓝 uBar) :=
    continuous_fst.continuousAt.tendsto.comp hρ_lim
  have hd_φ : Tendsto (fun m ↦ d (φ m)) atTop (𝓝 dBar) :=
    continuous_snd.continuousAt.tendsto.comp hρ_lim
  have hw_step_lim : Tendsto (fun k ↦ w k - w (k + 1)) atTop (𝓝 v) :=
    tendsto_sub_proxDouglasRachford_iterate_minimalDisplacementVec
      hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv c hσ w₀
  have hdzv_φ : Tendsto (fun m ↦ d (φ m) - z (φ m) - v) atTop (𝓝 0) := by
    have heq : (fun m ↦ d (φ m) - z (φ m) - v) = fun m ↦ (w (φ m) - w (φ m + 1)) - v := by
      funext m; rw [hdz_eq (φ m)]
    rw [heq]; simpa [sub_self] using (hw_step_lim.comp hφ_mono.tendsto_atTop).sub_const v
  have hz_φ : Tendsto (fun m ↦ z (φ m)) atTop (𝓝 (dBar - v)) := by
    have heq : (fun m ↦ z (φ m)) = fun m ↦ d (φ m) - (w (φ m) - w (φ m + 1)) := by
      funext m; rw [← hdz_eq (φ m)]; abel
    rw [heq]; exact hd_φ.sub (hw_step_lim.comp hφ_mono.tendsto_atTop)
  have hdBar₁ : dBar ∈ C₁ :=
    hC₁_comp.isClosed.mem_of_tendsto hd_φ (Eventually.of_forall fun m ↦ hd_mem (φ m))
  have hdBar₂ : dBar - v ∈ C₂ :=
    hC₂_closed.mem_of_tendsto hz_φ (Eventually.of_forall fun m ↦ hz_mem (φ m))
  have ha_d_bd : ∀ k, 0 ≤ ⟪v, d k - dBar⟫_ℝ := fun k ↦ by
    have h1 := norm_sq_le_inner_minimalDisplacementVec_sub
      hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv (hd_mem k) hdBar₂
    dsimp only at h1
    rw [show d k - (dBar - v) = (d k - dBar) + v by abel, inner_add_right,
      real_inner_self_eq_norm_sq] at h1
    linarith
  have hfaceBar₁ : ∀ x ∈ C₁, ⟪v, x - dBar⟫_ℝ = 0 → ⟪uBar - τ • c - dBar, x - dBar⟫_ℝ ≤ 0 := by
    intro x hxC₁ hvx0
    have hproj_le : ∀ m : ℕ, ⟪u (φ m) - τ • c - d (φ m), x - d (φ m)⟫_ℝ ≤ 0 := by
      intro m
      have hproj := GameTheory.inner_hilbertProjection_le_zero
        hC₁_ne hC₁_comp.isClosed.isComplete hC₁_conv (w (φ m) - τ • c) hxC₁
      have hdk : GameTheory.hilbertProjection C₁ hC₁_ne hC₁_comp.isClosed.isComplete hC₁_conv
          (w (φ m) - τ • c) = d (φ m) :=
        (proximalMap_linearAddIndicator hC₁_ne hC₁_comp.isClosed hC₁_conv c hσ (w (φ m))).symm
      rw [hdk] at hproj
      rw [show w (φ m) - τ • c - d (φ m) = (u (φ m) - τ • c - d (φ m)) - (φ m : ℝ) • v by
          dsimp only [u]; module,
        inner_sub_left, real_inner_smul_left,
        show ⟪v, x - d (φ m)⟫_ℝ = -⟪v, d (φ m) - dBar⟫_ℝ by
          rw [show x - d (φ m) = (x - dBar) - (d (φ m) - dBar) by abel,
            inner_sub_right, hvx0, zero_sub],
        mul_neg, sub_neg_eq_add] at hproj
      have hb : 0 ≤ (φ m : ℝ) * ⟪v, d (φ m) - dBar⟫_ℝ :=
        mul_nonneg (Nat.cast_nonneg _) (ha_d_bd (φ m))
      linarith
    exact le_of_tendsto'
      (((hu_φ.sub tendsto_const_nhds).sub hd_φ).inner (tendsto_const_nhds.sub hd_φ)) hproj_le
  have ha_z_bd : ∀ k, 0 ≤ ⟪v, (dBar - v) - z k⟫_ℝ := fun k ↦ by
    have h1 := norm_sq_le_inner_minimalDisplacementVec_sub
      hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv hdBar₁ (hz_mem k)
    dsimp only at h1
    rw [show dBar - z k = ((dBar - v) - z k) + v by abel, inner_add_right,
      real_inner_self_eq_norm_sq] at h1
    linarith
  have hfaceBar₂ : ∀ y ∈ C₂, ⟪v, y - (dBar - v)⟫_ℝ = 0 →
      ⟪dBar - uBar, y - (dBar - v)⟫_ℝ ≤ 0 := by
    intro y hyC₂ hvy0
    have hproj_le : ∀ m : ℕ, ⟪d (φ m) - u (φ m) + (d (φ m) - z (φ m) - v), y - z (φ m)⟫_ℝ ≤ 0 := by
      intro m
      have hproj := GameTheory.inner_hilbertProjection_le_zero
        hC₂_ne hC₂_closed.isComplete hC₂_conv ((2 : ℝ) • d (φ m) - w (φ m)) hyC₂
      have hzk : GameTheory.hilbertProjection C₂ hC₂_ne hC₂_closed.isComplete hC₂_conv
          ((2 : ℝ) • d (φ m) - w (φ m)) = z (φ m) := by
        dsimp only [z]
        rw [hg_eq, proximalMap_linearAddIndicator hC₂_ne hC₂_closed hC₂_conv 0 hσ]; simp
      rw [hzk] at hproj
      rw [show (2 : ℝ) • d (φ m) - w (φ m) - z (φ m) =
          (d (φ m) - u (φ m) + (d (φ m) - z (φ m) - v)) + ((φ m : ℝ) + 1) • v by
          dsimp only [u]; module,
        inner_add_left, real_inner_smul_left,
        show ⟪v, y - z (φ m)⟫_ℝ = ⟪v, (dBar - v) - z (φ m)⟫_ℝ by
          rw [show y - z (φ m) = (y - (dBar - v)) + ((dBar - v) - z (φ m)) by abel,
            inner_add_right, hvy0, zero_add]] at hproj
      have hb : 0 ≤ ((φ m : ℝ) + 1) * ⟪v, (dBar - v) - z (φ m)⟫_ℝ :=
        mul_nonneg (by positivity) (ha_z_bd (φ m))
      linarith
    have hlim_lhs : Tendsto
        (fun m ↦ ⟪d (φ m) - u (φ m) + (d (φ m) - z (φ m) - v), y - z (φ m)⟫_ℝ)
        atTop (𝓝 ⟪dBar - uBar + 0, y - (dBar - v)⟫_ℝ) :=
      ((hd_φ.sub hu_φ).add hdzv_φ).inner (tendsto_const_nhds.sub hz_φ)
    have hle0 := le_of_tendsto' hlim_lhs hproj_le
    rwa [add_zero] at hle0
  have hdBar_kv : dBar ∈ C₁ ∩ ((fun y ↦ y + v) '' C₂) :=
    ⟨hdBar₁, ⟨dBar - v, hdBar₂, sub_add_cancel dBar v⟩⟩
  have hdBar_min : IsMinOn (fun x ↦ ⟪c, x⟫_ℝ) (C₁ ∩ ((fun y ↦ y + v) '' C₂)) dBar := by
    refine isMinOn_iff.mpr fun x ⟨hx₁, y₂, hy₂, hy_eq⟩ ↦ ?_
    subst hy_eq
    have hv_eq0 : ⟪v, (y₂ + v) - dBar⟫_ℝ = 0 := by
      have hge : 0 ≤ ⟪v, (y₂ + v) - dBar⟫_ℝ := by
        have h1 := norm_sq_le_inner_minimalDisplacementVec_sub
          hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv hx₁ hdBar₂
        dsimp only at h1
        rw [show (y₂ + v) - (dBar - v) = ((y₂ + v) - dBar) + v by abel, inner_add_right,
          real_inner_self_eq_norm_sq] at h1
        linarith
      have hle : ⟪v, (y₂ + v) - dBar⟫_ℝ ≤ 0 := by
        have h1 := norm_sq_le_inner_minimalDisplacementVec_sub
          hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv hdBar₁ hy₂
        dsimp only at h1
        rw [show dBar - y₂ = v - ((y₂ + v) - dBar) by abel, inner_sub_right,
          real_inner_self_eq_norm_sq] at h1
        linarith
      linarith
    have h1 := hfaceBar₁ (y₂ + v) hx₁ hv_eq0
    have h2 := hfaceBar₂ y₂ hy₂ (by
      have heq : y₂ - (dBar - v) = (y₂ + v) - dBar := by abel
      rw [heq]; exact hv_eq0)
    have heq2 : y₂ - (dBar - v) = (y₂ + v) - dBar := by abel
    dsimp only
    rw [show uBar - τ • c - dBar = (uBar - dBar) - τ • c by abel,
      inner_sub_left, real_inner_smul_left, inner_sub_right] at h1
    rw [heq2, show dBar - uBar = -(uBar - dBar) by abel, inner_neg_left, inner_sub_right] at h2
    have h12 : 0 ≤ τ * ⟪c, y₂ + v - dBar⟫_ℝ := by linarith
    have hc_nn : 0 ≤ ⟪c, y₂ + v - dBar⟫_ℝ := nonneg_of_mul_nonneg_right h12 hτ_pos
    rw [inner_sub_right] at hc_nn
    linarith
  let A₁ : Fin m₁ ⊕ Unit → H := Sum.elim a₁ (fun _ ↦ v)
  let B₁ : Fin m₁ ⊕ Unit → ℝ := Sum.elim b₁ (fun _ ↦ ⟪v, dBar⟫_ℝ)
  have hdBar_A₁ : ∀ idx : Fin m₁ ⊕ Unit, ⟪A₁ idx, dBar⟫_ℝ ≤ B₁ idx := fun idx ↦ by
    cases idx with
    | inl i => dsimp only [A₁, B₁, Sum.elim_inl]; rw [hC₁_eq] at hdBar₁; exact hdBar₁ i
    | inr _ => dsimp only [A₁, B₁, Sum.elim_inr]; exact le_rfl
  obtain ⟨lam₁, hlam₁_nn, hlam₁_supp, hlam₁_eq⟩ :=
    TauCeti.mem_active_cone_of_forall_inner_le_zero A₁ B₁ hdBar_A₁ fun y hy ↦ by
      have hyC₁ : y ∈ C₁ := by rw [hC₁_eq]; exact fun i ↦ hy (Sum.inl i)
      have hvy_le : ⟪v, y - dBar⟫_ℝ ≤ 0 := by
        have h1 : ⟪v, y⟫_ℝ ≤ ⟪v, dBar⟫_ℝ := hy (Sum.inr ())
        rw [inner_sub_right]; linarith
      have hvy_ge : 0 ≤ ⟪v, y - dBar⟫_ℝ := by
        have h1 := norm_sq_le_inner_minimalDisplacementVec_sub
          hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv hyC₁ hdBar₂
        dsimp only at h1
        rw [show y - (dBar - v) = (y - dBar) + v by abel, inner_add_right,
          real_inner_self_eq_norm_sq] at h1
        linarith
      exact hfaceBar₁ y hyC₁ (le_antisymm hvy_le hvy_ge)
  let A₂ : Fin m₂ ⊕ Unit → H := Sum.elim a₂ (fun _ ↦ -v)
  let B₂ : Fin m₂ ⊕ Unit → ℝ := Sum.elim b₂ (fun _ ↦ ⟪-v, dBar - v⟫_ℝ)
  have hdBar_A₂ : ∀ idx : Fin m₂ ⊕ Unit, ⟪A₂ idx, dBar - v⟫_ℝ ≤ B₂ idx := fun idx ↦ by
    cases idx with
    | inl j => dsimp only [A₂, B₂, Sum.elim_inl]; rw [hC₂_eq] at hdBar₂; exact hdBar₂ j
    | inr _ => dsimp only [A₂, B₂, Sum.elim_inr]; exact le_rfl
  obtain ⟨lam₂, hlam₂_nn, hlam₂_supp, hlam₂_eq⟩ :=
    TauCeti.mem_active_cone_of_forall_inner_le_zero A₂ B₂ hdBar_A₂ fun y hy ↦ by
      have hyC₂ : y ∈ C₂ := by rw [hC₂_eq]; exact fun j ↦ hy (Sum.inl j)
      have hvy_ge : 0 ≤ ⟪v, y - (dBar - v)⟫_ℝ := by
        have h1 : ⟪-v, y⟫_ℝ ≤ ⟪-v, dBar - v⟫_ℝ := hy (Sum.inr ())
        rw [inner_neg_left, inner_neg_left] at h1
        rw [inner_sub_right]
        linarith
      have hvy_le : ⟪v, y - (dBar - v)⟫_ℝ ≤ 0 := by
        have h1 := norm_sq_le_inner_minimalDisplacementVec_sub
          hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv hdBar₁ hyC₂
        dsimp only at h1
        rw [show dBar - y = v - (y - (dBar - v)) by abel, inner_sub_right,
          real_inner_self_eq_norm_sq] at h1
        linarith
      exact hfaceBar₂ y hyC₂ (le_antisymm hvy_le hvy_ge)
  set μ₁ : ℝ := lam₁ (Sum.inr ())
  set μ₂ : ℝ := lam₂ (Sum.inr ())
  let K₀ : ℕ := ⌈max μ₁ μ₂⌉₊
  have hd_tail : ∀ k : ℕ, K₀ ≤ k → TauCeti.proximalMap f σ (uBar - (k : ℝ) • v) = dBar := by
    intro k hk
    have hk₁ : μ₁ ≤ (k : ℝ) := (le_max_left μ₁ μ₂).trans (Nat.ceil_le.mp hk)
    rw [proximalMap_linearAddIndicator hC₁_ne hC₁_comp.isClosed hC₁_conv c hσ]
    symm; rw [GameTheory.eq_hilbertProjection_iff]; refine ⟨hdBar₁, fun x hxC₁ ↦ ?_⟩
    have hsum₁ : uBar - (σ : ℝ) • c - dBar =
        (∑ i : Fin m₁, lam₁ (Sum.inl i) • a₁ i) + μ₁ • v := by
      simpa [A₁, μ₁, τ, Fintype.sum_sum_type] using hlam₁_eq
    have hsplit : uBar - (k : ℝ) • v - (σ : ℝ) • c - dBar =
        (∑ i : Fin m₁, lam₁ (Sum.inl i) • a₁ i) - ((k : ℝ) - μ₁) • v := by
      rw [show uBar - (k : ℝ) • v - (σ : ℝ) • c - dBar =
        (uBar - (σ : ℝ) • c - dBar) - (k : ℝ) • v by abel, hsum₁]; module
    rw [hsplit, inner_sub_left, sum_inner, real_inner_smul_left]
    have hsum_le : ∑ i : Fin m₁, ⟪lam₁ (Sum.inl i) • a₁ i, x - dBar⟫_ℝ ≤ 0 :=
      hsum_nonpos (ι := Fin m₁) a₁ b₁ (fun i ↦ lam₁ (Sum.inl i)) dBar x
        (fun i ↦ hlam₁_nn (Sum.inl i))
        (fun i ↦ hdBar_A₁ (Sum.inl i)) (fun i h ↦ hlam₁_supp (Sum.inl i) h)
        (fun i ↦ by rw [hC₁_eq] at hxC₁; exact hxC₁ i)
    have hv_ge : 0 ≤ ⟪v, x - dBar⟫_ℝ := by
      have h1 := norm_sq_le_inner_minimalDisplacementVec_sub
        hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv hxC₁ hdBar₂
      dsimp only at h1
      rw [show x - (dBar - v) = (x - dBar) + v by abel, inner_add_right,
        real_inner_self_eq_norm_sq] at h1
      linarith
    linarith [mul_nonneg (sub_nonneg.mpr hk₁) hv_ge]
  have hT_tail : ∀ k : ℕ, K₀ ≤ k → T (uBar - (k : ℝ) • v) = uBar - ((k + 1 : ℕ) : ℝ) • v := by
    intro k hk
    have hk₂ : μ₂ ≤ (k : ℝ) + 1 := by
      linarith [(le_max_right μ₁ μ₂).trans (Nat.ceil_le.mp hk)]
    have hz_p : TauCeti.proximalMap g σ ((2 : ℝ) • dBar - (uBar - (k : ℝ) • v)) = dBar - v := by
      rw [hg_eq, proximalMap_linearAddIndicator hC₂_ne hC₂_closed hC₂_conv 0 hσ,
        smul_zero, sub_zero]
      symm; rw [GameTheory.eq_hilbertProjection_iff]; refine ⟨hdBar₂, fun y hyC₂ ↦ ?_⟩
      have hsum₂ : dBar - uBar =
          (∑ j : Fin m₂, lam₂ (Sum.inl j) • a₂ j) + μ₂ • (-v) := by
        simpa [A₂, μ₂, Fintype.sum_sum_type] using hlam₂_eq
      have hsplit : (2 : ℝ) • dBar - (uBar - (k : ℝ) • v) - (dBar - v) =
          (∑ j : Fin m₂, lam₂ (Sum.inl j) • a₂ j) + ((k : ℝ) + 1 - μ₂) • v := by
        rw [show (2 : ℝ) • dBar - (uBar - (k : ℝ) • v) - (dBar - v) =
          (dBar - uBar) + ((k : ℝ) + 1) • v by module, hsum₂]; module
      rw [hsplit, inner_add_left, sum_inner, real_inner_smul_left]
      have hsum_le : ∑ j : Fin m₂, ⟪lam₂ (Sum.inl j) • a₂ j, y - (dBar - v)⟫_ℝ ≤ 0 :=
        hsum_nonpos (ι := Fin m₂) a₂ b₂ (fun j ↦ lam₂ (Sum.inl j)) (dBar - v) y
          (fun j ↦ hlam₂_nn (Sum.inl j))
          (fun j ↦ hdBar_A₂ (Sum.inl j)) (fun j h ↦ hlam₂_supp (Sum.inl j) h)
          (fun j ↦ by rw [hC₂_eq] at hyC₂; exact hyC₂ j)
      have hv_le : ⟪v, y - (dBar - v)⟫_ℝ ≤ 0 := by
        have h1 := norm_sq_le_inner_minimalDisplacementVec_sub
          hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv hdBar₁ hyC₂
        dsimp only at h1
        rw [show dBar - y = v - (y - (dBar - v)) by abel, inner_sub_right,
          real_inner_self_eq_norm_sq] at h1
        linarith
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hk₂) hv_le]
    dsimp only [T]; rw [proxDouglasRachfordOp_apply, hd_tail k hk, hz_p, Nat.cast_add_one]; module
  have hu_step_tail : ∀ k : ℕ, K₀ ≤ k → ‖u (k + 1) - uBar‖ ≤ ‖u k - uBar‖ := by
    intro k hk
    have hfirm := hT_firm (w k) (uBar - (k : ℝ) • v)
    have hwk1 : T (w k) = w (k + 1) := (Function.iterate_succ_apply' T k w₀).symm
    rw [hwk1, hT_tail k hk,
      show w (k + 1) - (uBar - ((k + 1 : ℕ) : ℝ) • v) = u (k + 1) - uBar by
        dsimp only [u]; module,
      show (w k - w (k + 1)) - ((uBar - (k : ℝ) • v) - (uBar - ((k + 1 : ℕ) : ℝ) • v)) =
        (d k - z k) - v by rw [← hdz_eq k, Nat.cast_add_one]; module,
      show w k - (uBar - (k : ℝ) • v) = u k - uBar by dsimp only [u]; module] at hfirm
    nlinarith [sq_nonneg ‖(d k - z k) - v‖, norm_nonneg (u (k + 1) - uBar),
      norm_nonneg (u k - uBar)]
  have hu_mono_tail : ∀ m n : ℕ, K₀ ≤ m → m ≤ n → ‖u n - uBar‖ ≤ ‖u m - uBar‖ := by
    intro m n hm hmn
    induction hmn with
    | refl => exact le_rfl
    | @step n hmn ih => exact (hu_step_tail n (hm.trans hmn)).trans ih
  have hd_le_tail : ∀ k : ℕ, K₀ ≤ k → ‖d k - dBar‖ ≤ ‖u k - uBar‖ := by
    intro k hk
    have hlip := TauCeti.lipschitzWith_proximalMap hf_prop hf_conv hf_lsc hσ
    have hdk : d k = TauCeti.proximalMap f σ (w k) := rfl
    rw [hdk, ← hd_tail k hk]
    have hdist := hlip.dist_le_mul (w k) (uBar - (k : ℝ) • v)
    simpa [dist_eq_norm, show w k - (uBar - (k : ℝ) • v) = u k - uBar by dsimp only [u]; module]
      using hdist
  have hu_tendsto : Tendsto u atTop (𝓝 uBar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    have hsub0 : Tendsto (fun m ↦ ‖u (φ m) - uBar‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (by simpa using hu_φ.sub_const uBar)
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hsub0) ε hε
    let M' := max M K₀
    have hφM'_ge : K₀ ≤ φ M' := (le_max_right M K₀).trans (hφ_mono.id_le M')
    refine ⟨φ M', fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hM'' := hM M' (le_max_left M K₀)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hM''
    exact (hu_mono_tail (φ M') k hφM'_ge hk).trans_lt hM''
  have hd_tendsto : Tendsto d atTop (𝓝 dBar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    have hu_norm0 : Tendsto (fun k ↦ ‖u k - uBar‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hu_tendsto
    obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hu_norm0) ε hε
    refine ⟨max K₀ K₁, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have h1 := hK₁ k ((le_max_right K₀ K₁).trans hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
    exact (hd_le_tail k ((le_max_left K₀ K₁).trans hk)).trans_lt h1
  exact ⟨dBar, hdBar_kv, hdBar_min, hd_tendsto⟩

end InfeasibleAsymptotics

/-! ### Non-Vacuity and Sharpness Witnesses in $\mathbb{R}^2$ -/
section Witnesses

private lemma isCompact_unitSquare_finTwo
    (hclosed : IsClosed {x : EuclideanSpace ℝ (Fin 2) | ∀ i, (0 : ℝ) ≤ x i ∧ x i ≤ 1}) :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | ∀ i, (0 : ℝ) ≤ x i ∧ x i ≤ 1} := by
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  refine isBounded_iff_forall_norm_le.mpr ⟨2, fun x hx ↦ ?_⟩
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  have h0 : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
  have h1 : x 0 ^ 2 + x 1 ^ 2 ≤ 4 := by nlinarith [(hx 0).1, (hx 0).2, (hx 1).1, (hx 1).2]
  calc Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = 2 := Real.sqrt_sq (by norm_num)

/-- **Feasible overlapping squares witness in $\mathbb{R}^2$**: for $C_1 = [0, 1]^2$,
$C_2 = [1/2, 3/2]^2$, $c = (1, 1)$, and $\sigma = 1$, the minimal displacement vector is $0$,
$(1/2, 1/2)$ uniquely minimizes $\langle c, \cdot \rangle$ on $C_1 \cap (C_2 + v)$, and for every
starting point $w_0 \in \mathbb{R}^2$ the primal shadow sequence $d_k$ converges to $(1/2, 1/2)$. -/
theorem feasible_square_pair_witness_finTwo (w₀ : EuclideanSpace ℝ (Fin 2)) :
    let E := EuclideanSpace ℝ (Fin 2)
    let C₁ : Set E := {x | ∀ i, (0 : ℝ) ≤ x i ∧ x i ≤ 1}
    let C₂ : Set E := {x | ∀ i, (1 / 2 : ℝ) ≤ x i ∧ x i ≤ 3 / 2}
    let c : E := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
    let f : E → EReal := fun d ↦ ((⟪c, d⟫_ℝ : ℝ) : EReal) + TauCeti.erealIndicator C₁ d
    let g : E → EReal := TauCeti.erealIndicator C₂
    let w : ℕ → E := fun k ↦ (proxDouglasRachfordOp f g 1)^[k] w₀
    let d : ℕ → E := fun k ↦ TauCeti.proximalMap f 1 (w k)
    let dStar : E := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
    ∃ (hC₁_ne : C₁.Nonempty) (hC₁_comp : IsCompact C₁) (hC₁_poly : TauCeti.IsConvexPolyhedron C₁)
      (hC₂_ne : C₂.Nonempty) (hC₂_poly : TauCeti.IsConvexPolyhedron C₂),
      minimalDisplacementVec C₁ C₂ hC₁_ne hC₁_comp hC₁_poly.convex
        hC₂_ne hC₂_poly.isClosed hC₂_poly.convex = 0 ∧
      dStar ∈ C₁ ∩ ((fun y ↦ y + (0 : E)) '' C₂) ∧
      Tendsto d atTop (𝓝 dStar) := by
  intro E C₁ C₂ c f g w d dStar
  have hC₁_poly : TauCeti.IsConvexPolyhedron C₁ :=
    TauCeti.isConvexPolyhedron_box (fun _ ↦ 0) (fun _ ↦ 1)
  have hC₂_poly : TauCeti.IsConvexPolyhedron C₂ :=
    TauCeti.isConvexPolyhedron_box (fun _ ↦ 1 / 2) (fun _ ↦ 3 / 2)
  have hdStar₁ : dStar ∈ C₁ := fun i ↦ by norm_num [dStar]
  have hdStar₂ : dStar ∈ C₂ := fun i ↦ by norm_num [dStar]
  have hC₁_ne : C₁.Nonempty := ⟨dStar, hdStar₁⟩
  have hC₂_ne : C₂.Nonempty := ⟨dStar, hdStar₂⟩
  have hC₁_comp : IsCompact C₁ := isCompact_unitSquare_finTwo hC₁_poly.isClosed
  have hv_zero : minimalDisplacementVec C₁ C₂ hC₁_ne hC₁_comp hC₁_poly.convex
      hC₂_ne hC₂_poly.isClosed hC₂_poly.convex = 0 :=
    (minimalDisplacementVec_eq_zero_iff hC₁_ne hC₁_comp hC₁_poly.convex
      hC₂_ne hC₂_poly.isClosed hC₂_poly.convex).mpr ⟨dStar, hdStar₁, hdStar₂⟩
  obtain ⟨dBar, hdBar_mem, hdBar_min, hdBar_lim⟩ :=
    tendsto_primalShadow_polyhedral_best_approx
      hC₁_ne hC₁_comp hC₁_poly hC₂_ne hC₂_poly c zero_lt_one w₀
  dsimp only at hdBar_mem hdBar_min hdBar_lim
  rw [hv_zero] at hdBar_mem hdBar_min
  have hdStar_mem0 : dStar ∈ C₁ ∩ ((fun y ↦ y + (0 : E)) '' C₂) :=
    ⟨hdStar₁, ⟨dStar, hdStar₂, add_zero dStar⟩⟩
  have hdBar_eq : dBar = dStar := by
    have hle := (isMinOn_iff.mp hdBar_min) dStar hdStar_mem0
    obtain ⟨y₂, hy₂, hy_eq⟩ := hdBar_mem.2
    have hy_eq' : y₂ + (0 : E) = dBar := hy_eq
    have hdBar_C₂ : dBar ∈ C₂ := by
      have hy₂' : y₂ + (0 : E) ∈ C₂ := by simpa using hy₂
      rwa [hy_eq'] at hy₂'
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at hle
    simp only [c, dStar, dotProduct, Fin.sum_univ_two, star_trivial, mul_one] at hle
    have h0 := (hdBar_C₂ 0).1
    have h1 := (hdBar_C₂ 1).1
    ext i
    fin_cases i <;> simp only [dStar, Fin.zero_eta, Fin.mk_one] <;> linarith
  rw [hdBar_eq] at hdBar_lim
  exact ⟨hC₁_ne, hC₁_comp, hC₁_poly, hC₂_ne, hC₂_poly, hv_zero, hdStar_mem0, hdBar_lim⟩

/-- **Infeasible disjoint squares witness in $\mathbb{R}^2$**: for $C_1 = [0, 1]^2$,
$C_2 = [2, 3] \times [0, 1]$, $c = (0, 1)$, and $\sigma = 1$, $C_1$ and $C_2$ are disjoint, the
minimal displacement vector is $v = (-1, 0)$, $(1, 0) \in C_1 \cap (C_2 + v)$, and for every
starting point $w_0 \in \mathbb{R}^2$ the primal shadow sequence $d_k$ converges to $(1, 0)$. -/
theorem disjoint_square_pair_witness_finTwo (w₀ : EuclideanSpace ℝ (Fin 2)) :
    let E := EuclideanSpace ℝ (Fin 2)
    let C₁ : Set E := {x | ∀ i, (0 : ℝ) ≤ x i ∧ x i ≤ 1}
    let C₂ : Set E := {x | ∀ i, (if i = 0 then (2 : ℝ) else 0) ≤ x i ∧
      x i ≤ (if i = 0 then (3 : ℝ) else 1)}
    let c : E := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1)
    let f : E → EReal := fun d ↦ ((⟪c, d⟫_ℝ : ℝ) : EReal) + TauCeti.erealIndicator C₁ d
    let g : E → EReal := TauCeti.erealIndicator C₂
    let w : ℕ → E := fun k ↦ (proxDouglasRachfordOp f g 1)^[k] w₀
    let d : ℕ → E := fun k ↦ TauCeti.proximalMap f 1 (w k)
    let vStar : E := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else 0)
    let dStar : E := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
    ∃ (hC₁_ne : C₁.Nonempty) (hC₁_comp : IsCompact C₁) (hC₁_poly : TauCeti.IsConvexPolyhedron C₁)
      (hC₂_ne : C₂.Nonempty) (hC₂_poly : TauCeti.IsConvexPolyhedron C₂),
      Disjoint C₁ C₂ ∧
      minimalDisplacementVec C₁ C₂ hC₁_ne hC₁_comp hC₁_poly.convex
        hC₂_ne hC₂_poly.isClosed hC₂_poly.convex = vStar ∧
      dStar ∈ C₁ ∩ ((fun y ↦ y + vStar) '' C₂) ∧
      Tendsto d atTop (𝓝 dStar) := by
  intro E C₁ C₂ c f g w d vStar dStar
  have hC₁_poly : TauCeti.IsConvexPolyhedron C₁ :=
    TauCeti.isConvexPolyhedron_box (fun _ ↦ 0) (fun _ ↦ 1)
  have hC₂_poly : TauCeti.IsConvexPolyhedron C₂ :=
    TauCeti.isConvexPolyhedron_box
      (fun i ↦ if i = 0 then 2 else 0) (fun i ↦ if i = 0 then 3 else 1)
  let yStar : E := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 0)
  have hdStar₁ : dStar ∈ C₁ := fun i ↦ by fin_cases i <;> norm_num [dStar]
  have hyStar₂ : yStar ∈ C₂ := fun i ↦ by fin_cases i <;> norm_num [yStar]
  have hC₁_ne : C₁.Nonempty := ⟨dStar, hdStar₁⟩
  have hC₂_ne : C₂.Nonempty := ⟨yStar, hyStar₂⟩
  have hC₁_comp : IsCompact C₁ := isCompact_unitSquare_finTwo hC₁_poly.isClosed
  have hdisj : Disjoint C₁ C₂ := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    have h1 := (hx₁ 0).2
    have h2 : (2 : ℝ) ≤ x 0 := by simpa using (hx₂ 0).1
    linarith
  have hv_eq : minimalDisplacementVec C₁ C₂ hC₁_ne hC₁_comp hC₁_poly.convex
      hC₂_ne hC₂_poly.isClosed hC₂_poly.convex = vStar := by
    rw [minimalDisplacementVec_def]
    symm
    rw [GameTheory.eq_hilbertProjection_iff]
    refine ⟨Set.mem_sub.mpr ⟨dStar, hdStar₁, yStar, hyStar₂, by
      ext i
      fin_cases i
      · change (1 : ℝ) - 2 = -1; norm_num
      · change (0 : ℝ) - 0 = 0; norm_num⟩, ?_⟩
    rintro _ ⟨x, hx₁, y, hy₂, rfl⟩
    rw [zero_sub, inner_neg_left, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [vStar, dotProduct, Fin.sum_univ_two, star_trivial, Fin.isValue]
    have h01 : ((1 : Fin 2) = 0) = False := by decide
    simp only [ite_true, h01, ite_false, mul_zero, add_zero, mul_neg, mul_one, neg_neg]
    have hx0 : x.ofLp 0 ≤ 1 := (hx₁ 0).2
    have hy0 : (2 : ℝ) ≤ y.ofLp 0 := by simpa using (hy₂ 0).1
    have hsub0 : (x - y - WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else 0).ofLp 0 =
        x.ofLp 0 - y.ofLp 0 + 1 := by
      change x.ofLp 0 - y.ofLp 0 - (-1 : ℝ) = x.ofLp 0 - y.ofLp 0 + 1
      ring
    rw [hsub0]
    linarith
  obtain ⟨dBar, hdBar_mem, hdBar_min, hdBar_lim⟩ :=
    tendsto_primalShadow_polyhedral_best_approx
      hC₁_ne hC₁_comp hC₁_poly hC₂_ne hC₂_poly c zero_lt_one w₀
  dsimp only at hdBar_mem hdBar_min hdBar_lim
  rw [hv_eq] at hdBar_mem hdBar_min
  have hdStar_memv : dStar ∈ C₁ ∩ ((fun y ↦ y + vStar) '' C₂) :=
    ⟨hdStar₁, ⟨yStar, hyStar₂, by
      ext i
      fin_cases i
      · change (2 : ℝ) + (-1 : ℝ) = (1 : ℝ); norm_num
      · change (0 : ℝ) + (0 : ℝ) = (0 : ℝ); norm_num⟩⟩
  have hdBar_eq : dBar = dStar := by
    have hle := (isMinOn_iff.mp hdBar_min) dStar hdStar_memv
    obtain ⟨y₂, hy₂, heq⟩ := hdBar_mem.2
    have hdBar_x0 : dBar 0 = 1 := by
      have h1 : dBar 0 ≤ 1 := (hdBar_mem.1 0).2
      have h2 : (2 : ℝ) ≤ y₂ 0 := by simpa using (hy₂ 0).1
      have h3 : y₂ 0 + (-1 : ℝ) = dBar 0 := congrFun (congrArg WithLp.ofLp heq) 0
      linarith
    have hdBar_x1 : dBar 1 = 0 := by
      have h1 : 0 ≤ dBar 1 := (hdBar_mem.1 1).1
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at hle
      simp only [c, dStar, dotProduct, Fin.sum_univ_two, star_trivial, ite_true] at hle
      norm_num at hle
      linarith
    ext i
    fin_cases i
    · simpa [dStar] using hdBar_x0
    · simpa [dStar] using hdBar_x1
  rw [hdBar_eq] at hdBar_lim
  exact ⟨hC₁_ne, hC₁_comp, hC₁_poly, hC₂_ne, hC₂_poly, hdisj, hv_eq, hdStar_memv, hdBar_lim⟩

end Witnesses

end MonotoneOperator
