module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Holomorphic Support Bumping for the Euclidean Unit Ball

Constructs strictly nested pseudoconvex sectorial/slit-cone bumped domains `Ω_half ⊂ Ω_star`
around `ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1` at an arbitrary boundary point
`p ∈ frontier (ball 0 1)`, paired with the entire holomorphic linear support function
`Φ(z) = inner ℂ p (z - p)` and uniform comparability constants independent of `p`.

## Main declarations

* `Complex.unitBall_slitCone_bumping_data`: constructs `Ω_half`, `Ω_star`, and `Φ` for each
  `p ∈ frontier (ball 0 1)` with uniform distance bounds
  `(1 / 100) * ‖Φ q‖ ≤ infDist q (frontier Ω_half / Ω_star) ≤ ‖Φ q‖`.
-/

@[expose] public section

open Filter Metric Set
open scoped ContDiff Topology

namespace Complex

private lemma isPlurisubharmonicOn_re_of_diffOn {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {U : Set V} (hU : IsOpen U) {f : V → ℂ} (hf : DifferentiableOn ℂ f U) :
    IsPlurisubharmonicOn (fun z ↦ ((f z).re : EReal)) U :=
  (isPlurisubharmonicOn_log_ofReal_norm hU
    (Complex.differentiable_exp.comp_differentiableOn hf)).congr fun z _ ↦ by
      dsimp only [Function.comp_apply]
      rw [Complex.norm_exp, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]

private lemma isPlurisubharmonicOn_norm_univ_aux {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] :
    IsPlurisubharmonicOn (fun z : V ↦ (‖z‖ : EReal)) univ := by
  refine (isPlurisubharmonicOn_coe_iff continuous_norm.continuousOn).2 fun z _ v _ ↦ ?_
  have hf : DiffContOnCl ℂ (fun ζ : ℂ ↦ z + ζ • v) (ball (0 : ℂ) |(1 : ℝ)|) :=
    ((differentiable_const z).add (differentiable_id.smul_const v)).diffContOnCl
  simpa [show Real.circleAverage (fun ζ : ℂ ↦ z + ζ • v) 0 1 = z by
      simpa using hf.circleAverage (c := (0 : ℂ)) (R := 1)] using
    Real.norm_circleAverage_le_circleAverage_norm (f := fun ζ : ℂ ↦ z + ζ • v)
      (c := (0 : ℂ)) (R := 1)

private lemma isPlurisubharmonicOn_neg_inv_aux {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {W : Set V} {u : V → ℝ}
    (hu_cont : ContinuousOn u W) (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) W) :
    IsPlurisubharmonicOn (fun z ↦ ((-(u z)⁻¹ : ℝ) : EReal)) {z ∈ W | u z < 0} := by
  let Ω : Set V := {z ∈ W | u z < 0}; have hsub : Ω ⊆ W := fun _ hz ↦ hz.1
  have hinv_c : ContinuousOn (fun z ↦ -(u z)⁻¹) Ω :=
    ((hu_cont.mono hsub).inv₀ fun _ hz ↦ ne_of_lt hz.2).neg
  refine (isPlurisubharmonicOn_coe_iff hinv_c).2 fun z hz v hD ↦ ?_
  let a : ℝ := -(u z)⁻¹
  have hmem : ∀ ζ ∈ sphere (0 : ℂ) |(1 : ℝ)|, z + ζ • v ∈ Ω := fun ζ hζ ↦
    hD ⟨ζ, sphere_subset_closedBall (by simpa using hζ), rfl⟩
  have hcu : CircleIntegrable (fun ζ ↦ u (z + ζ • v)) 0 1 :=
    ((hu_cont.mono hsub).comp (by fun_prop) hmem).circleIntegrable'
  have hci : CircleIntegrable (fun ζ ↦ -(u (z + ζ • v))⁻¹) 0 1 :=
    (hinv_c.comp (by fun_prop) hmem).circleIntegrable'
  have htan : ∀ ζ ∈ sphere (0 : ℂ) |(1 : ℝ)|,
      a ^ 2 * u (z + ζ • v) + 2 * a ≤ -(u (z + ζ • v))⁻¹ := fun ζ hζ ↦ by
    have hlt : u (z + ζ • v) < 0 := (hmem ζ hζ).2
    have hid : -(u (z + ζ • v))⁻¹ - (a ^ 2 * u (z + ζ • v) + 2 * a) =
        (a * u (z + ζ • v) + 1) ^ 2 / (-u (z + ζ • v)) := by field_simp [hlt.ne]; ring
    linarith [show 0 ≤ (a * u (z + ζ • v) + 1) ^ 2 / (-u (z + ζ • v)) from
      div_nonneg (sq_nonneg _) (neg_pos.mpr hlt).le]
  have havg := Real.circleAverage_mono
    ((hcu.const_smul (a := a ^ 2)).add (circleIntegrable_const (2 * a) 0 1)) hci fun ζ hζ ↦ by
      simpa [Pi.add_apply, Pi.smul_def, smul_eq_mul] using htan ζ hζ
  rw [Real.circleAverage_add (hcu.const_smul (a := a ^ 2)) (circleIntegrable_const (2 * a) 0 1),
    Real.circleAverage_smul, smul_eq_mul, Real.circleAverage_const] at havg
  have hz_eq : -(u z)⁻¹ = a ^ 2 * u z + 2 * a := by dsimp only [a]; field_simp [hz.2.ne]; ring
  have hle := mul_le_mul_of_nonneg_left (hu_psh.le_circleAverage hu_cont hz.1 (hD.trans hsub))
    (sq_nonneg a)
  linarith

private lemma isPseudoconvex_pshSublevel_aux {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {W : Set V} (hW : IsPseudoconvex W) {u : V → ℝ}
    (hu_cont : ContinuousOn u W) (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) W) :
    IsPseudoconvex {z ∈ W | u z < 0} := by
  obtain ⟨hW_open, ψ₀, hψ₀_cont, hψ₀_psh, hψ₀_exh⟩ := isPseudoconvex_iff.mp hW
  let Ω : Set V := {z ∈ W | u z < 0}; have hsub : Ω ⊆ W := fun _ hz ↦ hz.1
  have hΩ_open : IsOpen Ω := hu_cont.isOpen_inter_preimage hW_open isOpen_Iio
  let ψ : V → ℝ := fun z ↦ -(u z)⁻¹ + ψ₀ z
  have hψ_cont : ContinuousOn ψ Ω :=
    ((hu_cont.mono hsub).inv₀ fun _ hz ↦ ne_of_lt hz.2).neg.add (hψ₀_cont.mono hsub)
  refine isPseudoconvex_iff.mpr ⟨hΩ_open, ψ, hψ_cont,
    ((isPlurisubharmonicOn_neg_inv_aux hu_cont hu_psh).add
      (hψ₀_psh.mono hsub)).congr fun _ _ ↦ (EReal.coe_add _ _).symm, fun c ↦ ?_⟩
  let S : Set V := {z ∈ Ω | ψ z ≤ c}; let K : Set V := {z ∈ W | ψ₀ z ≤ c}
  have hSK : S ⊆ K := fun z hz ↦ ⟨hz.1.1, by linarith [neg_pos.mpr (inv_neg''.mpr hz.1.2), hz.2]⟩
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · change IsCompact S; rw [hSe]; exact isCompact_empty
  · obtain ⟨w₀, _, hw₀⟩ := (hψ₀_exh c).exists_isMinOn (hSne.mono hSK) (hψ₀_cont.mono fun _ h ↦ h.1)
    let B : ℝ := max (c - ψ₀ w₀) 1; have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine (hψ₀_exh c).of_isClosed_subset (closure_subset_iff_isClosed.mp fun z hz_cl ↦ ?_) hSK
    have hzK : z ∈ K := (hψ₀_exh c).isClosed.closure_subset_iff.mpr hSK hz_cl
    have hne := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
    have huz : u z ≤ -B⁻¹ := le_of_tendsto
      ((hu_cont.continuousAt (hW_open.mem_nhds hzK.1)).tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun w (hw : w ∈ S) ↦ by
        have hmw : ψ₀ w₀ ≤ ψ₀ w := hw₀ (hSK hw)
        have h1 : (-u w)⁻¹ ≤ B := by
          rw [inv_neg]
          exact (show -(u w)⁻¹ ≤ c - ψ₀ w₀ by linarith [hw.2, hmw]).trans (le_max_left _ _)
        linarith [(inv_le_comm₀ (neg_pos.mpr hw.1.2) hB).mp h1])
    have hzΩ : z ∈ Ω := ⟨hzK.1, lt_of_le_of_lt huz (neg_lt_zero.mpr (inv_pos.mpr hB))⟩
    exact ⟨hzΩ, le_of_tendsto ((hψ_cont.continuousAt (hΩ_open.mem_nhds hzΩ)).tendsto.mono_left
      nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun _ (hw : _ ∈ S) ↦ hw.2)⟩

private lemma slitSqrt_props_aux {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    let s : ℂ := Complex.exp ((1 / 2 : ℂ) * Complex.log w)
    0 < s.re ∧ s ^ 2 = w ∧ w.re = s.re ^ 2 - s.im ^ 2 ∧
      ‖w‖ = s.re ^ 2 + s.im ^ 2 ∧ 2 * s.re ^ 2 = ‖w‖ + w.re := by
  intro s
  have harg := lt_of_le_of_ne (Complex.arg_le_pi w) (Complex.slitPlane_arg_ne_pi hw)
  have hs_pos : 0 < s.re := by
    rw [Complex.exp_re, show ((1 / 2 : ℂ) * Complex.log w).im = w.arg / 2 by
      simp [Complex.mul_im, Complex.log_im]; ring]
    exact mul_pos (Real.exp_pos _)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith⟩)
  have hs_sq : s ^ 2 = w := by
    rw [sq, ← Complex.exp_add, show (1 / 2 : ℂ) * Complex.log w + (1 / 2 : ℂ) * Complex.log w =
      Complex.log w by ring, Complex.exp_log (Complex.slitPlane_ne_zero hw)]
  have hw_re : w.re = s.re ^ 2 - s.im ^ 2 := by rw [← hs_sq, sq, Complex.mul_re]; ring
  have hw_n : ‖w‖ = s.re ^ 2 + s.im ^ 2 := by
    rw [← hs_sq, norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  exact ⟨hs_pos, hs_sq, hw_re, hw_n, by linarith⟩

private lemma isPseudoconvex_slitPreimage_aux {n : ℕ} (p : EuclideanSpace ℂ (Fin (n + 1))) :
    IsPseudoconvex {z : EuclideanSpace ℂ (Fin (n + 1)) |
      -(inner ℂ p (z - p)) ∈ Complex.slitPlane} := by
  let T : EuclideanSpace ℂ (Fin (n + 1)) → ℂ := fun z ↦ -(inner ℂ p (z - p))
  let W : Set (EuclideanSpace ℂ (Fin (n + 1))) := {z | T z ∈ Complex.slitPlane}
  have hT_cont : Continuous T := (continuous_const.inner (continuous_id.sub continuous_const)).neg
  have hW_open : IsOpen W := Complex.isOpen_slitPlane.preimage hT_cont
  obtain ⟨_, ψℂ, hψℂ_cont, hψℂ_psh, hψℂ_exh⟩ :=
    isPseudoconvex_iff.mp (isPseudoconvex_of_isOpen_complex Complex.isOpen_slitPlane)
  have hψT_cont : ContinuousOn (fun z ↦ ψℂ (T z)) W :=
    hψℂ_cont.comp hT_cont.continuousOn fun _ hz ↦ hz
  have hψT_psh : IsPlurisubharmonicOn (fun z ↦ (ψℂ (T z) : EReal)) W := by
    refine (isPlurisubharmonicOn_coe_iff hψT_cont).2 fun z hz v hD ↦ ?_
    have hT_lin (ζ : ℂ) : T (z + ζ • v) = T z + ζ • (-(inner ℂ p v)) := by
      simp only [T, add_sub_right_comm, inner_add_right, inner_smul_right, smul_eq_mul]; ring
    have hD' : (fun ζ : ℂ ↦ T z + ζ • (-(inner ℂ p v))) '' closedBall 0 1 ⊆ Complex.slitPlane := by
      rintro _ ⟨ζ, hζ, rfl⟩; dsimp only; rw [← hT_lin ζ]; exact hD ⟨ζ, hζ, rfl⟩
    simpa [hT_lin] using hψℂ_psh.le_circleAverage hψℂ_cont hz hD'
  let ψ : EuclideanSpace ℂ (Fin (n + 1)) → ℝ := fun z ↦ max (ψℂ (T z)) ‖z‖
  refine isPseudoconvex_iff.mpr ⟨hW_open, ψ, hψT_cont.sup continuous_norm.continuousOn,
    (hψT_psh.max (isPlurisubharmonicOn_norm_univ_aux.mono (subset_univ _))).congr fun _ _ ↦
      (EReal.coe_strictMono.monotone.map_max).symm, fun c ↦ ?_⟩
  have hsub_eq : {z ∈ W | ψ z ≤ c} = T ⁻¹' {w ∈ Complex.slitPlane | ψℂ w ≤ c} ∩ closedBall 0 c := by
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_closedBall_zero_iff, ψ, W,
      max_le_iff, and_assoc]
  rw [hsub_eq]
  exact (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin (n + 1))) c).of_isClosed_subset
    (((hψℂ_exh c).isClosed.preimage hT_cont).inter isClosed_closedBall) inter_subset_right

private lemma isPseudoconvex_unitBallCone {n : ℕ} {p : EuclideanSpace ℂ (Fin (n + 1))}
    {c γ : ℝ} (hc : 0 ≤ c) (hγ : 0 ≤ γ) :
    IsPseudoconvex {z : EuclideanSpace ℂ (Fin (n + 1)) |
      -(inner ℂ p (z - p)) ∈ Complex.slitPlane ∧
        c * ‖z - (inner ℂ p z) • p‖ +
          γ * |(Complex.exp ((1 / 2 : ℂ) * Complex.log (-(inner ℂ p (z - p))))).im| <
          (Complex.exp ((1 / 2 : ℂ) * Complex.log (-(inner ℂ p (z - p))))).re} := by
  let W : Set (EuclideanSpace ℂ (Fin (n + 1))) := {z | -(inner ℂ p (z - p)) ∈ Complex.slitPlane}
  have hW_psc : IsPseudoconvex W := isPseudoconvex_slitPreimage_aux p
  let P_perp : EuclideanSpace ℂ (Fin (n + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (n + 1)) :=
    ContinuousLinearMap.id ℂ _ - (innerSL ℂ p).smulRight p
  let s (z : EuclideanSpace ℂ (Fin (n + 1))) : ℂ :=
    Complex.exp ((1 / 2 : ℂ) * Complex.log (-(inner ℂ p (z - p))))
  let u (z : EuclideanSpace ℂ (Fin (n + 1))) : ℝ := c * ‖P_perp z‖ + γ * |(s z).im| - (s z).re
  have hT_diff : Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦ -(inner ℂ p (z - p))) :=
    ((innerSL ℂ p).differentiable.comp (differentiable_id.sub (differentiable_const p))).neg
  have hs_diff : DifferentiableOn ℂ s W := fun z hz ↦
    ((((Complex.differentiableAt_log hz).comp z (hT_diff z)).const_mul
      (1 / 2 : ℂ)).cexp).differentiableWithinAt
  have hp1 : IsPlurisubharmonicOn (fun z ↦ ((c * ‖P_perp z‖ : ℝ) : EReal)) W :=
    (((isPlurisubharmonicOn_norm_univ_aux.comp_continuousLinearMap P_perp).mono
      (subset_univ _)).const_mul hc).congr fun _ _ ↦ (EReal.coe_mul _ _).symm
  have hp_im : IsPlurisubharmonicOn (fun z ↦ ((γ * |(s z).im| : ℝ) : EReal)) W := by
    have hpos : IsPlurisubharmonicOn (fun z ↦ (((s z).im : ℝ) : EReal)) W :=
      (isPlurisubharmonicOn_re_of_diffOn hW_psc.isOpen
        ((differentiableOn_const (-Complex.I)).mul hs_diff)).congr fun z _ ↦ by
          simp [Complex.mul_re]
    have hneg : IsPlurisubharmonicOn (fun z ↦ ((-(s z).im : ℝ) : EReal)) W :=
      (isPlurisubharmonicOn_re_of_diffOn hW_psc.isOpen
        ((differentiableOn_const Complex.I).mul hs_diff)).congr fun z _ ↦ by
          simp [Complex.mul_re]
    exact ((hpos.max hneg).const_mul hγ).congr fun z _ ↦ by
      dsimp only; rw [← EReal.coe_strictMono.monotone.map_max, ← EReal.coe_mul]; rfl
  have hp_re : IsPlurisubharmonicOn (fun z ↦ ((-(s z).re : ℝ) : EReal)) W :=
    (isPlurisubharmonicOn_re_of_diffOn hW_psc.isOpen hs_diff.neg).congr fun _ _ ↦ by
      simp [Complex.neg_re]
  have hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) W :=
    ((hp1.add hp_im).add hp_re).congr fun z _ ↦ by
      simp only [Pi.add_apply, ← EReal.coe_add, u, sub_eq_add_neg]
  have hu_cont : ContinuousOn u W :=
    ((continuous_const.mul P_perp.continuous.norm).continuousOn.add
      (continuousOn_const.mul
        (Complex.continuous_im.comp_continuousOn hs_diff.continuousOn).abs)).sub
      (Complex.continuous_re.comp_continuousOn hs_diff.continuousOn)
  have hset : {z : EuclideanSpace ℂ (Fin (n + 1)) |
      -(inner ℂ p (z - p)) ∈ Complex.slitPlane ∧
        c * ‖z - (inner ℂ p z) • p‖ + γ * |(s z).im| < (s z).re} = {z ∈ W | u z < 0} := by
    ext z; simp [W, u, P_perp, sub_neg]
  rw [hset]
  exact isPseudoconvex_pshSublevel_aux hW_psc hu_cont hu_psh

private lemma infDist_frontier_le_of_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {q q' : E} (hq : q ∈ Ω) (hq' : q' ∉ Ω) :
    infDist q (frontier Ω) ≤ dist q q' := by
  let f : ℝ → E := fun t ↦ q + t • (q' - q)
  have hf_cont : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | f t ∉ Ω}
  have h1S : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, by simpa [f] using hq'⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter (hΩ.isClosed_compl.preimage hf_cont)
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  let t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem ⟨1, h1S⟩ hS_bdd
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h0 ↦
    ht₀_mem.2 (by rw [← h0]; simpa [f] using hq)
  have ht₀_cl : f t₀ ∈ closure Ω := Metric.mem_closure_iff.mpr fun ε hε ↦ by
    by_cases hqq' : q' - q = 0
    · exact ⟨q, hq, by simpa [f, hqq'] using hε⟩
    · have hnorm_pos : 0 < ‖q' - q‖ := norm_pos_iff.mpr hqq'
      let δ : ℝ := min (t₀ / 2) (ε / (2 * ‖q' - q‖))
      have hδ_pos : 0 < δ := lt_min (half_pos ht₀_pos) (by positivity)
      have ht_lt : t₀ - δ < t₀ := sub_lt_self t₀ hδ_pos
      have ht_nn : 0 ≤ t₀ - δ := by linarith [min_le_left (t₀ / 2) (ε / (2 * ‖q' - q‖))]
      have ht_le1 : t₀ - δ ≤ 1 := by linarith [ht₀_mem.1.2]
      have hmem : f (t₀ - δ) ∈ Ω := by
        by_contra hnot; exact not_le_of_gt ht_lt (csInf_le hS_bdd ⟨⟨ht_nn, ht_le1⟩, hnot⟩)
      refine ⟨f (t₀ - δ), hmem, ?_⟩
      have hsub : f t₀ - f (t₀ - δ) = δ • (q' - q) := by
        dsimp only [f]; rw [add_sub_add_left_eq_sub, ← sub_smul, sub_sub_cancel]
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hδ_pos.le]
      have hδ_le : δ ≤ ε / (2 * ‖q' - q‖) := min_le_right _ _
      calc δ * ‖q' - q‖ ≤ (ε / (2 * ‖q' - q‖)) * ‖q' - q‖ :=
            mul_le_mul_of_nonneg_right hδ_le hnorm_pos.le
        _ = ε / 2 := by field_simp [hnorm_pos.ne']
        _ < ε := half_lt_self hε
  have ht₀_fr : f t₀ ∈ frontier Ω := ⟨ht₀_cl, hΩ.interior_eq.symm ▸ ht₀_mem.2⟩
  refine (infDist_le_dist_of_mem ht₀_fr).trans ?_
  have hsub : q - f t₀ = (-t₀) • (q' - q) := by dsimp only [f]; rw [neg_smul]; abel
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht₀_pos.le,
    dist_comm, dist_eq_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) ht₀_mem.1.2

private lemma unitBall_slitCone_ball_subset {n : ℕ} {p q w : EuclideanSpace ℂ (Fin (n + 1))}
    (hp_norm : ‖p‖ = 1) (hq_norm : ‖q‖ = 1)
    (hpyth_q : ‖q‖ ^ 2 = 1 + 2 * (inner ℂ p (q - p)).re + ‖inner ℂ p (q - p)‖ ^ 2 +
      ‖q - inner ℂ p q • p‖ ^ 2)
    (hΦ_lip : ∀ v₁ v₂ : EuclideanSpace ℂ (Fin (n + 1)),
      ‖inner ℂ p (v₁ - p) - inner ℂ p (v₂ - p)‖ ≤ ‖v₁ - v₂‖)
    (hP_lip : ∀ v₁ v₂ : EuclideanSpace ℂ (Fin (n + 1)),
      ‖(v₁ - inner ℂ p v₁ • p) - (v₂ - inner ℂ p v₂ • p)‖ ≤ ‖v₁ - v₂‖)
    (hq_slit : -(inner ℂ p (q - p)) ∈ Complex.slitPlane)
    (hw : w ∈ ball q ((1 / 100 : ℝ) * ‖inner ℂ p (q - p)‖)) :
    -(inner ℂ p (w - p)) ∈ Complex.slitPlane ∧
      (1 / 10 : ℝ) * ‖w - (inner ℂ p w) • p‖ +
        (1 / 2 : ℝ) * |(Complex.exp ((1 / 2 : ℂ) * Complex.log (-(inner ℂ p (w - p))))).im| <
        (Complex.exp ((1 / 2 : ℂ) * Complex.log (-(inner ℂ p (w - p))))).re := by
  let Φ (z : EuclideanSpace ℂ (Fin (n + 1))) : ℂ := inner ℂ p (z - p)
  let P_perp (z : EuclideanSpace ℂ (Fin (n + 1))) := z - (inner ℂ p z) • p
  let s (z : EuclideanSpace ℂ (Fin (n + 1))) : ℂ :=
    Complex.exp ((1 / 2 : ℂ) * Complex.log (-(Φ z)))
  rw [mem_ball, dist_eq_norm] at hw
  set u : ℂ := -(Φ q); set v : ℂ := -(Φ w)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hq_slit)
  have hu_le2 : ‖u‖ ≤ 2 := by
    calc ‖u‖ = ‖Φ q - Φ p‖ := by simp [u, Φ]
      _ ≤ ‖q - p‖ := hΦ_lip q p
      _ ≤ ‖q‖ + ‖p‖ := norm_sub_le q p
      _ = 2 := by rw [hq_norm, hp_norm]; norm_num
  have hu_re_eq : 2 * u.re = ‖u‖ ^ 2 + ‖P_perp q‖ ^ 2 := by
    rw [hq_norm, one_pow] at hpyth_q
    have hure : u.re = -(Φ q).re := rfl
    have hun : ‖u‖ = ‖Φ q‖ := norm_neg _
    change 1 = 1 + 2 * (Φ q).re + ‖Φ q‖ ^ 2 + ‖P_perp q‖ ^ 2 at hpyth_q
    rw [← hun] at hpyth_q; linarith
  have hu_re_nn : 0 ≤ u.re := by linarith [sq_nonneg ‖u‖, sq_nonneg ‖P_perp q‖]
  have hP_q_sq : ‖P_perp q‖ ^ 2 ≤ 2 * ‖u‖ := by
    have hu_le : u.re ≤ ‖u‖ := (le_abs_self _).trans (Complex.abs_re_le_norm u)
    linarith [sq_nonneg ‖u‖]
  have hvu : ‖v - u‖ ≤ ‖w - q‖ := by
    have : v - u = -(Φ w - Φ q) := by dsimp only [u, v]; ring
    rw [this, norm_neg]; exact hΦ_lip w q
  have hd : ‖w - q‖ < (1 / 100 : ℝ) * ‖u‖ := by simpa [u] using hw
  have hvu_lt : ‖v - u‖ < (1 / 100 : ℝ) * ‖u‖ := hvu.trans_lt hd
  have hv_norm_gt : (99 / 100 : ℝ) * ‖u‖ < ‖v‖ := by
    have := norm_sub_norm_le u v
    rw [norm_sub_rev] at this; linarith
  have hv_re_gt : -(1 / 100 : ℝ) * ‖u‖ < v.re := by
    have : u.re - v.re ≤ ‖v - u‖ := by
      have heq : u.re - v.re = -(v - u).re := by simp
      rw [heq]; exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    linarith
  have hv_slit : v ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra hnot; push Not at hnot
    have hv_n : ‖v‖ = -v.re := by
      have hsq : ‖v‖ ^ 2 = (-v.re) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hnot.2]; ring
      nlinarith [norm_nonneg v, hnot.1]
    linarith
  obtain ⟨hs_pos, _, hv_re, _, h2sre⟩ := slitSqrt_props_aux hv_slit
  have hs_re_sq : (49 / 100 : ℝ) * ‖u‖ < (s w).re ^ 2 := by
    change 2 * (s w).re ^ 2 = ‖v‖ + v.re at h2sre; linarith
  have hs_im_sq : (s w).im ^ 2 < (25 / 16 : ℝ) * (s w).re ^ 2 := by
    change v.re = (s w).re ^ 2 - (s w).im ^ 2 at hv_re
    linarith
  have hs_im_lt : |(s w).im| < (5 / 4 : ℝ) * (s w).re := by
    rw [← sq_abs] at hs_im_sq
    by_contra hge
    push Not at hge
    have hsq := pow_le_pow_left₀ (by linarith [hs_pos]) hge 2
    rw [mul_pow] at hsq
    linarith
  have hPw_le : ‖P_perp w‖ ≤ ‖P_perp q‖ + ‖w - q‖ := by
    have htri : ‖P_perp w‖ ≤ ‖P_perp w - P_perp q‖ + ‖P_perp q‖ := by
      simpa [sub_add_cancel] using norm_add_le (P_perp w - P_perp q) (P_perp q)
    linarith [hP_lip w q]
  have hPw_sq : ‖P_perp w‖ ^ 2 < 5 * ‖u‖ := by
    have h1 : ‖P_perp w‖ ^ 2 ≤ 2 * (‖P_perp q‖ ^ 2 + ‖w - q‖ ^ 2) := by
      have hsq := sq_nonneg (‖P_perp q‖ - ‖w - q‖)
      have hle_sq : ‖P_perp w‖ ^ 2 ≤ (‖P_perp q‖ + ‖w - q‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hPw_le 2
      linarith
    have h2 : ‖w - q‖ ^ 2 < (1 / 10000 : ℝ) * ‖u‖ ^ 2 := by
      have h2' := pow_lt_pow_left₀ hd (norm_nonneg _) (by norm_num : 2 ≠ 0)
      rw [mul_pow] at h2'; norm_num at h2'; exact h2'
    have h3 : ‖u‖ ^ 2 ≤ 2 * ‖u‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hu_le2 (norm_nonneg _)
    linarith
  have hPw_lt : (1 / 10 : ℝ) * ‖P_perp w‖ < (3 / 8 : ℝ) * (s w).re := by
    have hsq : ((1 / 10 : ℝ) * ‖P_perp w‖) ^ 2 < ((3 / 8 : ℝ) * (s w).re) ^ 2 := by
      calc ((1 / 10 : ℝ) * ‖P_perp w‖) ^ 2 = (1 / 100 : ℝ) * ‖P_perp w‖ ^ 2 := by ring
        _ < (1 / 100 : ℝ) * (5 * ‖u‖) := by linarith
        _ < (9 / 64 : ℝ) * ((49 / 100 : ℝ) * ‖u‖) := by linarith
        _ < (9 / 64 : ℝ) * (s w).re ^ 2 := by linarith
        _ = ((3 / 8 : ℝ) * (s w).re) ^ 2 := by ring
    by_contra hge
    push Not at hge
    have hsq' := pow_le_pow_left₀ (by linarith [hs_pos]) hge 2
    linarith
  refine ⟨hv_slit, ?_⟩
  change (1 / 10 : ℝ) * ‖P_perp w‖ + (1 / 2 : ℝ) * |(s w).im| < (s w).re
  linarith

private lemma unitBall_slitCone_dist_bounds {n : ℕ} {p : EuclideanSpace ℂ (Fin (n + 1))}
    (hp_norm : ‖p‖ = 1) (hpp : inner ℂ p p = 1)
    (hpyth_z : ∀ z : EuclideanSpace ℂ (Fin (n + 1)),
      ‖z‖ ^ 2 = 1 + 2 * (inner ℂ p (z - p)).re + ‖inner ℂ p (z - p)‖ ^ 2 +
        ‖z - inner ℂ p z • p‖ ^ 2)
    (hΦ_lip : ∀ v w : EuclideanSpace ℂ (Fin (n + 1)),
      ‖inner ℂ p (v - p) - inner ℂ p (w - p)‖ ≤ ‖v - w‖)
    (hP_lip : ∀ v w : EuclideanSpace ℂ (Fin (n + 1)),
      ‖(v - inner ℂ p v • p) - (w - inner ℂ p w • p)‖ ≤ ‖v - w‖)
    {Ω_half Ω_star : Set (EuclideanSpace ℂ (Fin (n + 1)))}
    (hΩh_eq : Ω_half = {z | -(inner ℂ p (z - p)) ∈ Complex.slitPlane ∧
      (1 / 10 : ℝ) * ‖z - (inner ℂ p z) • p‖ +
        (1 / 2 : ℝ) * |(Complex.exp ((1 / 2 : ℂ) * Complex.log (-(inner ℂ p (z - p))))).im| <
        (Complex.exp ((1 / 2 : ℂ) * Complex.log (-(inner ℂ p (z - p))))).re})
    (hΩs_eq : Ω_star = {z | -(inner ℂ p (z - p)) ∈ Complex.slitPlane ∧
      (1 / 20 : ℝ) * ‖z - (inner ℂ p z) • p‖ <
        (Complex.exp ((1 / 2 : ℂ) * Complex.log (-(inner ℂ p (z - p))))).re})
    (hopen_h : IsOpen Ω_half) (hopen_s : IsOpen Ω_star) (hsub_hs : Ω_half ⊆ Ω_star)
    (hp_fr_h : p ∈ frontier Ω_half) (hp_fr_s : p ∈ frontier Ω_star)
    (hcl_bh : (closure (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) \ {p}) ⊆ Ω_half)
    {q : EuclideanSpace ℂ (Fin (n + 1))}
    (hq : q ∈ frontier (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)) :
    ((1 / 100 : ℝ) * ‖inner ℂ p (q - p)‖ ≤ infDist q (frontier Ω_half) ∧
      infDist q (frontier Ω_half) ≤ ‖inner ℂ p (q - p)‖) ∧
    ((1 / 100 : ℝ) * ‖inner ℂ p (q - p)‖ ≤ infDist q (frontier Ω_star) ∧
      infDist q (frontier Ω_star) ≤ ‖inner ℂ p (q - p)‖) := by
  let Φ (z : EuclideanSpace ℂ (Fin (n + 1))) : ℂ := inner ℂ p (z - p)
  by_cases hqp : q = p
  · subst hqp
    simp [infDist_zero_of_mem hp_fr_h, infDist_zero_of_mem hp_fr_s]
  · have hq_norm : ‖q‖ = 1 := by
      rwa [frontier_ball (0 : EuclideanSpace ℂ (Fin (n + 1))) one_ne_zero,
        mem_sphere_zero_iff_norm] at hq
    have hq_half : q ∈ Ω_half := hcl_bh ⟨frontier_subset_closure hq, hqp⟩
    have hq_star : q ∈ Ω_star := hsub_hs hq_half
    have hq'_not_star : q - Φ q • p ∉ Ω_star := fun h ↦ by
      rw [hΩs_eq] at h
      have h0 : -(inner ℂ p (q - Φ q • p - p)) = 0 := by
        have hsub : q - Φ q • p - p = (q - p) - Φ q • p := by abel
        rw [hsub, inner_sub_right, inner_smul_right, hpp, mul_one]; simp [Φ]
      exact Complex.slitPlane_ne_zero (h0 ▸ h.1) rfl
    have hq'_dist : dist q (q - Φ q • p) = ‖Φ q‖ := by
      rw [dist_eq_norm, sub_sub_cancel, norm_smul, hp_norm, mul_one]
    have hhi_half : infDist q (frontier Ω_half) ≤ ‖Φ q‖ :=
      (infDist_frontier_le_of_segment hopen_h hq_half
        (fun h ↦ hq'_not_star (hsub_hs h))).trans_eq hq'_dist
    have hhi_star : infDist q (frontier Ω_star) ≤ ‖Φ q‖ :=
      (infDist_frontier_le_of_segment hopen_s hq_star hq'_not_star).trans_eq hq'_dist
    have hball_half : ball q ((1 / 100 : ℝ) * ‖Φ q‖) ⊆ Ω_half := fun w hw ↦
      hΩh_eq.symm ▸ unitBall_slitCone_ball_subset hp_norm hq_norm (hpyth_z q) hΦ_lip hP_lip
        (hΩh_eq ▸ hq_half).1 hw
    have hlo_half : (1 / 100 : ℝ) * ‖Φ q‖ ≤ infDist q (frontier Ω_half) := by
      rw [le_infDist ⟨p, hp_fr_h⟩]; intro x hx
      by_contra hlt; push Not at hlt
      exact hx.2 (hopen_h.interior_eq.symm ▸
        hball_half (by simpa [mem_ball, dist_comm] using hlt))
    have hlo_star : (1 / 100 : ℝ) * ‖Φ q‖ ≤ infDist q (frontier Ω_star) := by
      rw [le_infDist ⟨p, hp_fr_s⟩]; intro x hx
      by_contra hlt; push Not at hlt
      exact hx.2 (hopen_s.interior_eq.symm ▸
        hsub_hs (hball_half (by simpa [mem_ball, dist_comm] using hlt)))
    exact ⟨⟨hlo_half, hhi_half⟩, ⟨hlo_star, hhi_star⟩⟩

/-- Geometric and analytic data for uniform intermediate holomorphic support bumping of the
Euclidean unit ball `ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1` at `p ∈ frontier (ball 0 1)`,
using the linear holomorphic support function `Φ(z) = inner ℂ p (z - p)` and strictly nested
pseudoconvex sectorial/slit-cone bumped domains `Ω_half ⊂ Ω_star`. -/
theorem unitBall_slitCone_bumping_data {n : ℕ} {p : EuclideanSpace ℂ (Fin (n + 1))}
    (hp : p ∈ frontier (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)) :
    let Φ : EuclideanSpace ℂ (Fin (n + 1)) → ℂ := fun z ↦ inner ℂ p (z - p)
    let Ω_half : Set (EuclideanSpace ℂ (Fin (n + 1))) :=
      {z | -(Φ z) ∈ Complex.slitPlane ∧
        (1 / 10 : ℝ) * ‖z - (inner ℂ p z) • p‖ +
          (1 / 2 : ℝ) * |(Complex.exp ((1 / 2 : ℂ) * Complex.log (-(Φ z)))).im| <
          (Complex.exp ((1 / 2 : ℂ) * Complex.log (-(Φ z)))).re}
    let Ω_star : Set (EuclideanSpace ℂ (Fin (n + 1))) :=
      {z | -(Φ z) ∈ Complex.slitPlane ∧
        (1 / 20 : ℝ) * ‖z - (inner ℂ p z) • p‖ <
          (Complex.exp ((1 / 2 : ℂ) * Complex.log (-(Φ z)))).re}
    IsPseudoconvex Ω_half ∧ IsPseudoconvex Ω_star ∧ Ω_half ⊆ Ω_star ∧
      p ∈ frontier Ω_half ∧ p ∈ frontier Ω_star ∧
      (closure (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) \ {p}) ⊆ Ω_half ∧
      (closure Ω_half \ {p}) ⊆ Ω_star ∧ p ∈ closure (Ω_star \ Ω_half) ∧
      ContDiffOn ℝ ∞ Φ (ball p 1) ∧ DifferentiableAt ℂ Φ p ∧ fderiv ℂ Φ p ≠ 0 ∧
      {z ∈ closure Ω_star ∩ ball p 1 | Φ z = 0} = {p} ∧
      ∀ q ∈ frontier (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1),
        ((1 / 100 : ℝ) * ‖Φ q‖ ≤ infDist q (frontier Ω_half) ∧
          infDist q (frontier Ω_half) ≤ ‖Φ q‖) ∧
        ((1 / 100 : ℝ) * ‖Φ q‖ ≤ infDist q (frontier Ω_star) ∧
          infDist q (frontier Ω_star) ≤ ‖Φ q‖) := by
  intro Φ Ω_half Ω_star
  have hp_norm : ‖p‖ = 1 := by
    rwa [frontier_ball (0 : EuclideanSpace ℂ (Fin (n + 1))) one_ne_zero,
      mem_sphere_zero_iff_norm] at hp
  have hpp : inner ℂ p p = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hp_norm]; simp
  let P_perp (z : EuclideanSpace ℂ (Fin (n + 1))) := z - (inner ℂ p z) • p
  let s (z : EuclideanSpace ℂ (Fin (n + 1))) : ℂ :=
    Complex.exp ((1 / 2 : ℂ) * Complex.log (-(Φ z)))
  have hdecomp (z : EuclideanSpace ℂ (Fin (n + 1))) : z - p = Φ z • p + P_perp z := by
    simp only [Φ, P_perp, inner_sub_right, hpp, sub_smul, one_smul]; abel
  have horth (z : EuclideanSpace ℂ (Fin (n + 1))) : inner ℂ p (P_perp z) = 0 := by
    simp [P_perp, inner_sub_right, inner_smul_right, hp_norm]
  have hpyth_z (z : EuclideanSpace ℂ (Fin (n + 1))) :
      ‖z‖ ^ 2 = 1 + 2 * (Φ z).re + ‖Φ z‖ ^ 2 + ‖P_perp z‖ ^ 2 := by
    have hz : z = (1 + Φ z) • p + P_perp z := by
      rw [add_smul, one_smul, add_assoc, ← hdecomp z, add_sub_cancel]
    have hperp : inner ℂ ((1 + Φ z) • p) (P_perp z) = 0 := by
      rw [inner_smul_left, horth, mul_zero]
    have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ((1 + Φ z) • p) (P_perp z) hperp
    rw [← hz, norm_smul, hp_norm, mul_one] at hsq
    have h1 : ‖1 + Φ z‖ ^ 2 = 1 + 2 * (Φ z).re + ‖Φ z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]; simp; ring
    linarith
  have hP_norm_le (v : EuclideanSpace ℂ (Fin (n + 1))) : ‖P_perp v‖ ≤ ‖v‖ := by
    have hv : v = (inner ℂ p v) • p + P_perp v := by simp [P_perp]
    have hperp : inner ℂ ((inner ℂ p v) • p) (P_perp v) = 0 := by
      rw [inner_smul_left, horth, mul_zero]
    have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ((inner ℂ p v) • p) (P_perp v)
      hperp
    rw [← hv] at hsq
    nlinarith [norm_nonneg v, norm_nonneg (P_perp v), sq_nonneg ‖(inner ℂ p v) • p‖]
  have hΦ_lip (v w : EuclideanSpace ℂ (Fin (n + 1))) : ‖Φ v - Φ w‖ ≤ ‖v - w‖ := by
    have hsub : Φ v - Φ w = inner ℂ p (v - w) := by
      simp only [Φ, ← inner_sub_right, sub_sub_sub_cancel_right]
    rw [hsub]; simpa [hp_norm] using norm_inner_le_norm p (v - w)
  have hP_lip (v w : EuclideanSpace ℂ (Fin (n + 1))) : ‖P_perp v - P_perp w‖ ≤ ‖v - w‖ := by
    have hsub : P_perp v - P_perp w = P_perp (v - w) := by
      simp only [P_perp, inner_sub_right, sub_smul]; abel
    rw [hsub]; exact hP_norm_le (v - w)
  have hpsc_half : IsPseudoconvex Ω_half :=
    isPseudoconvex_unitBallCone (p := p) (c := 1 / 10) (γ := 1 / 2) (by norm_num) (by norm_num)
  have hpsc_star : IsPseudoconvex Ω_star := by
    simpa [Ω_star, zero_mul, add_zero] using
      isPseudoconvex_unitBallCone (p := p) (c := 1 / 20) (γ := 0) (by norm_num) le_rfl
  have hsub_hs : Ω_half ⊆ Ω_star := fun z hz ↦ by
    refine ⟨hz.1, ?_⟩
    have h1 := hz.2
    linarith [norm_nonneg (P_perp z), abs_nonneg (s z).im]
  have hp_cl_half : p ∈ closure Ω_half := Metric.mem_closure_iff.mpr fun δ hδ ↦ by
    let t : ℝ := min (δ / 2) 1; have ht_pos : 0 < t := lt_min (half_pos hδ) zero_lt_one
    let z : EuclideanSpace ℂ (Fin (n + 1)) := ((1 - t : ℝ) : ℂ) • p
    have hz_Φ : -(Φ z) = (t : ℂ) := by
      simp only [Φ, z, ← sub_one_mul, inner_sub_right, inner_smul_right, hpp]; push_cast; ring
    have hz_slit : -(Φ z) ∈ Complex.slitPlane := by
      rw [hz_Φ, Complex.mem_slitPlane_iff]; exact Or.inl (by simpa using ht_pos)
    have hz_s : s z = (Real.sqrt t : ℂ) := by
      have hs := slitSqrt_props_aux hz_slit
      have hsq : (s z - (Real.sqrt t : ℂ)) * (s z + (Real.sqrt t : ℂ)) = 0 := by
        have h1 : (s z) ^ 2 = ((Real.sqrt t : ℂ)) ^ 2 := by
          rw [hs.2.1, hz_Φ, ← Complex.ofReal_pow, Real.sq_sqrt ht_pos.le]
        linear_combination h1
      have hne : s z + (Real.sqrt t : ℂ) ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
        linarith [hs.1, Real.sqrt_pos.mpr ht_pos]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right hne)
    have hz_P : P_perp z = 0 := by
      dsimp only [P_perp, z]; rw [inner_smul_right, hpp, mul_one, sub_self]
    refine ⟨z, ⟨hz_slit, ?_⟩, ?_⟩
    · change (1 / 10 : ℝ) * ‖P_perp z‖ + (1 / 2 : ℝ) * |(s z).im| < (s z).re
      rw [hz_P, hz_s]; simp [Real.sqrt_pos.mpr ht_pos]
    · have hsub : z - p = (-(t : ℂ)) • p := by
        dsimp only [z]
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, neg_smul]; abel
      rw [dist_comm, dist_eq_norm, hsub, norm_smul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le, hp_norm, mul_one]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hp_fr_half : p ∈ frontier Ω_half :=
    ⟨hp_cl_half, fun h ↦ by
      have hpΩ : p ∈ Ω_half := hpsc_half.isOpen.interior_eq ▸ h
      have h0 : -(Φ p) = 0 := by simp [Φ]
      exact Complex.slitPlane_ne_zero (h0 ▸ hpΩ.1) rfl⟩
  have hp_fr_star : p ∈ frontier Ω_star :=
    ⟨closure_mono hsub_hs hp_cl_half, fun h ↦ by
      have hpΩ : p ∈ Ω_star := hpsc_star.isOpen.interior_eq ▸ h
      have h0 : -(Φ p) = 0 := by simp [Φ]
      exact Complex.slitPlane_ne_zero (h0 ▸ hpΩ.1) rfl⟩
  have hcl_ball_half : (closure (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) \ {p}) ⊆ Ω_half := by
    rintro z ⟨hz_cl, hzp⟩
    rw [closure_ball (0 : EuclideanSpace ℂ (Fin (n + 1))) one_ne_zero,
      mem_closedBall_zero_iff] at hz_cl
    have hnorm_le : ‖z‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg z)).mpr hz_cl
    set w : ℂ := -(Φ z)
    have hw_re_ge : ‖Φ z‖ ^ 2 + ‖P_perp z‖ ^ 2 ≤ 2 * w.re := by
      have hpy := hpyth_z z
      have : w.re = -(Φ z).re := rfl
      linarith
    have hw_ne : w ≠ 0 := by
      intro h0
      have hΦ0 : Φ z = 0 := neg_eq_zero.mp h0
      have hP0 : P_perp z = 0 := by
        have hre0 : w.re = 0 := by rw [h0]; simp
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp
          (by nlinarith [sq_nonneg ‖Φ z‖, sq_nonneg ‖P_perp z‖]))
      exact hzp (sub_eq_zero.mp (by rw [hdecomp z, hΦ0, hP0]; simp))
    have hw_slit : w ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_cases hre : 0 < w.re
      · exact Or.inl hre
      · refine Or.inr fun him ↦ hw_ne (Complex.ext ?_ him)
        simp only [Complex.zero_re]
        linarith [sq_nonneg ‖Φ z‖, sq_nonneg ‖P_perp z‖]
    obtain ⟨hs_pos, _, hw_re, _, _⟩ := slitSqrt_props_aux hw_slit
    have him_le : |(s z).im| ≤ (s z).re := by
      have hsq : (s z).im ^ 2 ≤ (s z).re ^ 2 := by
        nlinarith [sq_nonneg ‖Φ z‖, sq_nonneg ‖P_perp z‖]
      rw [← sq_abs] at hsq; nlinarith [abs_nonneg (s z).im]
    have hP_sq : ‖P_perp z‖ ^ 2 ≤ 2 * (s z).re ^ 2 := by
      nlinarith [sq_nonneg ‖Φ z‖, sq_nonneg (s z).im]
    have hP_lt : (1 / 10 : ℝ) * ‖P_perp z‖ < (1 / 2 : ℝ) * (s z).re := by
      nlinarith [norm_nonneg (P_perp z)]
    refine ⟨hw_slit, ?_⟩
    change (1 / 10 : ℝ) * ‖P_perp z‖ + (1 / 2 : ℝ) * |(s z).im| < (s z).re
    linarith
  have hcl_half_ineq (z : EuclideanSpace ℂ (Fin (n + 1))) (hz : z ∈ closure Ω_half) :
      0 ≤ 3 * ‖-(Φ z)‖ + 5 * (-(Φ z)).re ∧ ‖P_perp z‖ ^ 2 ≤ 100 * ‖-(Φ z)‖ := by
    have hΦ_cont : Continuous Φ :=
      (innerSL ℂ p).continuous.comp (continuous_id.sub continuous_const)
    have hP_cont : Continuous P_perp :=
      continuous_id.sub (((innerSL ℂ p).continuous).smul continuous_const)
    have h1 : ∀ y ∈ Ω_half, 0 ≤ 3 * ‖-(Φ y)‖ + 5 * (-(Φ y)).re := fun y hy ↦ by
      obtain ⟨hs_pos, _, _, _, h2re⟩ := slitSqrt_props_aux hy.1
      have hy2 : (1 / 10 : ℝ) * ‖P_perp y‖ + (1 / 2 : ℝ) * |(s y).im| < (s y).re := hy.2
      have him : |(s y).im| ≤ 2 * (s y).re := by linarith [norm_nonneg (P_perp y)]
      have him_sq : (s y).im ^ 2 ≤ 4 * (s y).re ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (s y).im]
      obtain ⟨_, _, _, hwn, _⟩ := slitSqrt_props_aux hy.1
      nlinarith
    have h2 : ∀ y ∈ Ω_half, ‖P_perp y‖ ^ 2 ≤ 100 * ‖-(Φ y)‖ := fun y hy ↦ by
      obtain ⟨hs_pos, _, _, hwn, _⟩ := slitSqrt_props_aux hy.1
      have hy2 : (1 / 10 : ℝ) * ‖P_perp y‖ + (1 / 2 : ℝ) * |(s y).im| < (s y).re := hy.2
      have hle : (1 / 10 : ℝ) * ‖P_perp y‖ ≤ (s y).re := by linarith [abs_nonneg (s y).im]
      nlinarith [norm_nonneg (P_perp y), sq_nonneg (s y).im]
    constructor
    · exact (isClosed_le continuous_const
        ((continuous_const.mul hΦ_cont.neg.norm).add
          (continuous_const.mul (Complex.continuous_re.comp hΦ_cont.neg)))).closure_subset_iff.mpr
        h1 hz
    · exact (isClosed_le (hP_cont.norm.pow 2)
        (continuous_const.mul hΦ_cont.neg.norm)).closure_subset_iff.mpr h2 hz
  have hcl_half_star : (closure Ω_half \ {p}) ⊆ Ω_star := by
    rintro z ⟨hz_cl, hzp⟩
    obtain ⟨hcone, hP_bd⟩ := hcl_half_ineq z hz_cl
    set w : ℂ := -(Φ z)
    have hw_ne : w ≠ 0 := by
      intro h0
      have hΦ0 : Φ z = 0 := neg_eq_zero.mp h0
      have hP0 : P_perp z = 0 := by
        rw [h0, norm_zero, mul_zero] at hP_bd
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖P_perp z‖]))
      exact hzp (sub_eq_zero.mp (by rw [hdecomp z, hΦ0, hP0]; simp))
    have hw_slit : w ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_contra hnot; push Not at hnot
      have hw_norm : ‖w‖ = -w.re := by
        have hsq : ‖w‖ ^ 2 = (-w.re) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hnot.2]; ring
        nlinarith [norm_nonneg w, hnot.1]
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      linarith
    have hs_contAt : ContinuousAt s z := by
      have hT : DifferentiableAt ℂ (fun y ↦ -(Φ y)) z :=
        (((innerSL ℂ p).differentiable.comp (differentiable_id.sub (differentiable_const p))).neg z)
      exact ((((Complex.differentiableAt_log hw_slit).comp z hT).const_mul
        (1 / 2 : ℂ)).cexp).continuousAt
    have hP_contAt : ContinuousAt P_perp z :=
      (continuous_id.sub (((innerSL ℂ p).continuous).smul continuous_const)).continuousAt
    have hle_lim : (1 / 10 : ℝ) * ‖P_perp z‖ + (1 / 2 : ℝ) * |(s z).im| ≤ (s z).re := by
      have hne := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
      have hcont : ContinuousAt
          (fun y ↦ (1 / 10 : ℝ) * ‖P_perp y‖ + (1 / 2 : ℝ) * |(s y).im| - (s y).re) z :=
        ((continuousAt_const.mul hP_contAt.norm).add
          (continuousAt_const.mul (Complex.continuous_im.continuousAt.comp hs_contAt).abs)).sub
          (Complex.continuous_re.continuousAt.comp hs_contAt)
      have h0 := le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun y (hy : y ∈ Ω_half) ↦ sub_nonpos.mpr hy.2.le)
      linarith
    obtain ⟨hs_pos, _, _, _, _⟩ := slitSqrt_props_aux hw_slit
    refine ⟨hw_slit, ?_⟩
    change (1 / 20 : ℝ) * ‖P_perp z‖ < (s z).re
    linarith [abs_nonneg (s z).im, norm_nonneg (P_perp z)]
  have hp_cl_diff : p ∈ closure (Ω_star \ Ω_half) := Metric.mem_closure_iff.mpr fun δ hδ ↦ by
    let t : ℝ := min (δ / 20) 1; have ht_pos : 0 < t := lt_min (by positivity) zero_lt_one
    let c : ℂ := ((t ^ 2 : ℝ) : ℂ) * (8 - 6 * Complex.I)
    let z : EuclideanSpace ℂ (Fin (n + 1)) := p + c • p
    have hz_Φ : -(Φ z) = ((t ^ 2 : ℝ) : ℂ) * (-8 + 6 * Complex.I) := by
      simp only [Φ, z, add_sub_cancel_left, inner_smul_right, hpp, mul_one, c]; ring
    have hz_slit : -(Φ z) ∈ Complex.slitPlane := by
      rw [hz_Φ, Complex.mem_slitPlane_iff]; right
      have him : (((t ^ 2 : ℝ) : ℂ) * (-8 + 6 * Complex.I)).im = 6 * t ^ 2 := by
        rw [Complex.im_ofReal_mul]; simp; ring
      rw [him]; positivity
    have hz_s : s z = (t : ℂ) * (1 + 3 * Complex.I) := by
      have hs := slitSqrt_props_aux hz_slit
      have hsq : (s z - (t : ℂ) * (1 + 3 * Complex.I)) * (s z + (t : ℂ) * (1 + 3 * Complex.I)) =
          0 := by
        have h1 : (s z) ^ 2 = ((t : ℂ) * (1 + 3 * Complex.I)) ^ 2 := by
          rw [hs.2.1, hz_Φ]; push_cast
          ring_nf; rw [Complex.I_sq]; ring
        linear_combination h1
      have hne : s z + (t : ℂ) * (1 + 3 * Complex.I) ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0
        simp [Complex.mul_re] at this
        linarith [hs.1]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right hne)
    have hz_P : P_perp z = 0 := by
      simp only [P_perp, z, inner_add_right, inner_smul_right, hpp, mul_one, add_smul, one_smul]
      abel
    have hz_star : z ∈ Ω_star := by
      refine ⟨hz_slit, ?_⟩
      change (1 / 20 : ℝ) * ‖P_perp z‖ < (s z).re
      rw [hz_P, hz_s]; simp [Complex.mul_re, ht_pos]
    have hz_nhalf : z ∉ Ω_half := by
      intro h; have h2 : (1 / 10 : ℝ) * ‖P_perp z‖ + (1 / 2 : ℝ) * |(s z).im| < (s z).re := h.2
      rw [hz_P, hz_s] at h2
      have hre : ((t : ℂ) * (1 + 3 * Complex.I)).re = t := by simp [Complex.mul_re]
      have him : ((t : ℂ) * (1 + 3 * Complex.I)).im = 3 * t := by simp [Complex.mul_im]; ring
      rw [norm_zero, mul_zero, zero_add, hre, him, abs_of_pos (by linarith)] at h2
      linarith
    refine ⟨z, ⟨hz_star, hz_nhalf⟩, ?_⟩
    rw [dist_comm, dist_eq_norm]
    have hsub : z - p = c • p := by simp [z]
    rw [hsub, norm_smul, hp_norm, mul_one]
    have hc_norm : ‖c‖ = 10 * t ^ 2 := by
      have hsq : ‖(8 - 6 * Complex.I : ℂ)‖ = 10 := by
        have : ‖(8 - 6 * Complex.I : ℂ)‖ ^ 2 = 10 ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; norm_num
        nlinarith [norm_nonneg (8 - 6 * Complex.I : ℂ)]
      dsimp only [c]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg t), hsq]; ring
    rw [hc_norm]
    have ht1 : t ≤ 1 := min_le_right _ _
    have ht_δ : t ≤ δ / 20 := min_le_left _ _
    nlinarith
  have hcl_star_zero : {z ∈ closure Ω_star ∩ ball p 1 | Φ z = 0} = {p} := by
    have hΦ_cont : Continuous Φ :=
      (innerSL ℂ p).continuous.comp (continuous_id.sub continuous_const)
    have hP_cont : Continuous P_perp :=
      continuous_id.sub (((innerSL ℂ p).continuous).smul continuous_const)
    have hP_bd : ∀ z ∈ closure Ω_star, ‖P_perp z‖ ^ 2 ≤ 400 * ‖Φ z‖ :=
      (isClosed_le (hP_cont.norm.pow 2)
        (continuous_const.mul hΦ_cont.norm)).closure_subset_iff.mpr fun y hy ↦ by
          obtain ⟨hs_pos, _, _, hwn, _⟩ := slitSqrt_props_aux hy.1
          have hy2 : (1 / 20 : ℝ) * ‖P_perp y‖ <
              (Complex.exp ((1 / 2 : ℂ) * Complex.log (-(Φ y)))).re := hy.2
          rw [norm_neg] at hwn
          have hsq : ((1 / 20 : ℝ) * ‖P_perp y‖) ^ 2 ≤
              (Complex.exp ((1 / 2 : ℂ) * Complex.log (-(Φ y)))).re ^ 2 := by
            nlinarith [norm_nonneg (P_perp y)]
          have hle : (Complex.exp ((1 / 2 : ℂ) * Complex.log (-(Φ y)))).re ^ 2 ≤ ‖Φ y‖ := by
            nlinarith [sq_nonneg (Complex.exp ((1 / 2 : ℂ) * Complex.log (-(Φ y)))).im]
          rw [mul_pow] at hsq; norm_num at hsq
          change ‖P_perp y‖ ^ 2 ≤ 400 * ‖Φ y‖
          linarith
    ext z; simp only [mem_ofPred_eq, mem_inter_iff, mem_singleton_iff]
    refine ⟨fun ⟨⟨hz_cl, _⟩, hΦ0⟩ ↦ ?_, ?_⟩
    · have hbd := hP_bd z hz_cl
      rw [hΦ0, norm_zero, mul_zero] at hbd
      have hP0 : P_perp z = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖P_perp z‖]))
      exact sub_eq_zero.mp (by rw [hdecomp z, hΦ0, hP0]; simp)
    · rintro rfl
      exact ⟨⟨frontier_subset_closure hp_fr_star, mem_ball_self zero_lt_one⟩, by simp [Φ]⟩
  have hdist_bounds (q : EuclideanSpace ℂ (Fin (n + 1)))
      (hq : q ∈ frontier (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)) :
      ((1 / 100 : ℝ) * ‖Φ q‖ ≤ infDist q (frontier Ω_half) ∧
        infDist q (frontier Ω_half) ≤ ‖Φ q‖) ∧
      ((1 / 100 : ℝ) * ‖Φ q‖ ≤ infDist q (frontier Ω_star) ∧
        infDist q (frontier Ω_star) ≤ ‖Φ q‖) :=
    unitBall_slitCone_dist_bounds hp_norm hpp hpyth_z hΦ_lip hP_lip rfl rfl
      hpsc_half.isOpen hpsc_star.isOpen hsub_hs hp_fr_half hp_fr_star hcl_ball_half hq
  have hΦ_hfd : HasFDerivAt Φ (innerSL ℂ p) p := by
    have heq : Φ = fun z ↦ innerSL ℂ p z - 1 := by
      ext z; simp [Φ, inner_sub_right, hp_norm]
    rw [heq]; exact ((innerSL ℂ p).hasFDerivAt (x := p)).sub_const (1 : ℂ)
  have hΦ_cd : ContDiffOn ℝ ∞ Φ (ball p 1) :=
    ((((innerSL ℂ p).contDiff (n := ∞)).comp
      (contDiff_id.sub contDiff_const)).restrict_scalars ℝ).contDiffOn
  have hΦ_fderiv_ne : fderiv ℂ Φ p ≠ 0 := by
    rw [hΦ_hfd.fderiv]; intro h0
    have := congrArg (fun L : EuclideanSpace ℂ (Fin (n + 1)) →L[ℂ] ℂ ↦ L p) h0
    simp [hp_norm] at this
  exact ⟨hpsc_half, hpsc_star, hsub_hs, hp_fr_half, hp_fr_star, hcl_ball_half, hcl_half_star,
    hp_cl_diff, hΦ_cd, hΦ_hfd.differentiableAt, hΦ_fderiv_ne, hcl_star_zero, hdist_bounds⟩

end Complex
