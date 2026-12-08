module

public import PaperLib.Analysis.FractionalPLaplacian.RenormalizedDirichlet

import PaperLib.Analysis.Sobolev.FractionalEmbedding

/-!
# Test-Function Extension, Truncation Estimates, and Nonnegativity for Renormalized Solutions

Monotone Lipschitz test-function estimates, truncation-gap tail decay, uniform symmetric-truncation
Gagliardo energy bounds, and nonnegativity for renormalized Dirichlet solutions of the fractional
`p`-Laplacian `(-Δ)_p^s u = f` in bounded smooth domains `Ω ⊆ E` (`1 < p < ∞`, `0 < s < 1`,
`f ∈ L¹(Ω)`), proved under standard Lean axioms.

## Main declarations

* `MeasureTheory.IsRenormalizedFracPLaplaceSol.integral_eq_comp_of_monotone`: renormalized testing
  identity for bounded monotone Lipschitz compositions `φ(u)` with asymmetric plateaus
  `cLo ≤ 0 ≤ cHi`.
* `MeasureTheory.tendsto_integral_fracPLaplaceIntegrand_symmTrunc_gap`: `W_0^{s,p}(Ω)` membership,
  renormalized pairing identity, and vanishing large-level limit for truncation-gap test functions
  `T_δ(γ (u - T_h u))`.
* `MeasureTheory.gagliardoSeminorm_rpow_symmTrunc_le_of_isRenormalizedFracPLaplaceSol`: uniform
  Gagliardo energy bound `[T_k u]_{W^{s,p}(E)}^p ≤ k ∫_Ω |f|` for all `k > 0`.
* `MeasureTheory.IsRenormalizedFracPLaplaceSol.ae_nonneg`: nonnegativity `0 ≤ᵐ[volume] u` when
  `0 ≤ᵐ[volume.restrict Ω] f`.
-/

public section

noncomputable section

namespace MeasureTheory

open Bornology Filter Function Metric Module PaperLib Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Monotone Bounded Test Functions with Asymmetric Plateaus -/

section MonotoneComp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma min_eq_neg_max_neg (k x : ℝ) : min k x = -max (-x) (-k) := by
  rcases le_total k x with h | h <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, neg_le_neg, h, neg_neg]

private def cutoffHat (M t : ℝ) : ℝ := max 0 (min 1 (M + 1 - |t|))

private lemma cutoffHat_nonneg (M t : ℝ) : 0 ≤ cutoffHat M t := le_max_left _ _

private lemma cutoffHat_le_one (M t : ℝ) : cutoffHat M t ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma abs_cutoffHat_le_one (M t : ℝ) : |cutoffHat M t| ≤ 1 :=
  abs_le.mpr ⟨by linarith [cutoffHat_nonneg M t], cutoffHat_le_one M t⟩

private lemma cutoffHat_eq_one_of_abs_le {M t : ℝ} (ht : |t| ≤ M) : cutoffHat M t = 1 := by
  dsimp only [cutoffHat]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma cutoffHat_eq_zero_of_le_abs {M t : ℝ} (ht : M + 1 ≤ |t|) : cutoffHat M t = 0 := by
  dsimp only [cutoffHat]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma abs_symmTrunc_eq_of_le_abs {k t : ℝ} (hk : 0 ≤ k) (ht : k ≤ |t|) :
    |PDE.symmTrunc k t| = k := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h] at ht; rw [PDE.symmTrunc_of_le hk ht, abs_of_nonneg hk]
  · rw [abs_of_neg h] at ht
    rw [PDE.symmTrunc_of_le_neg hk (by linarith), abs_of_nonpos (neg_nonpos.mpr hk), neg_neg]

private lemma hasCompactSupport_cutoffHat {M : ℝ} : HasCompactSupport (cutoffHat M) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(M + 1)) (b := M + 1))
    fun x ht ↦ by_contra fun hn ↦ ht <| cutoffHat_eq_zero_of_le_abs <| by
      rw [mem_Icc, not_and_or, not_le, not_le] at hn
      rcases hn with h | h <;> linarith [neg_le_abs x, le_abs_self x]

private lemma lipschitzWith_cutoffHat (M : ℝ) : LipschitzWith 1 (cutoffHat M) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, cutoffHat]
    rw [max_comm 0, max_comm 0 (min 1 _)]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [min_eq_neg_max_neg, min_eq_neg_max_neg, neg_sub_neg, abs_sub_comm]
    exact (abs_max_sub_max_le_abs _ _ _).trans ((show |-(M + 1 - |a|) - -(M + 1 - |b|)| =
      |(|a| - |b|)| by ring_nf).le.trans (abs_abs_sub_abs_le a b))

private lemma abs_symmTrunc_sub_le' (k a b : ℝ) :
    |PDE.symmTrunc k a - PDE.symmTrunc k b| ≤ |a - b| := by
  rw [PDE.symmTrunc_def, PDE.symmTrunc_def, max_comm (-k) (min k a), max_comm (-k) (min k b)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [min_eq_neg_max_neg, min_eq_neg_max_neg, neg_sub_neg, abs_sub_comm]
  exact (abs_max_sub_max_le_abs _ _ _).trans (by rw [neg_sub_neg, abs_sub_comm])

private lemma symmTrunc_sub_le_sub' (k : ℝ) {a b : ℝ} (hba : b ≤ a) :
    PDE.symmTrunc k a - PDE.symmTrunc k b ≤ a - b := by
  simpa [abs_of_nonneg (sub_nonneg.mpr (PDE.symmTrunc_mono k hba)),
    abs_of_nonneg (sub_nonneg.mpr hba)] using abs_symmTrunc_sub_le' k a b

private lemma lipschitzWith_mul_bounded {f₁ f₂ : ℝ → ℝ} {L₁ L₂ : ℝ≥0} {B₁ B₂ : ℝ}
    (hf₁ : LipschitzWith L₁ f₁) (hf₂ : LipschitzWith L₂ f₂)
    (hB₁ : ∀ t, |f₁ t| ≤ B₁) (hB₂ : ∀ t, |f₂ t| ≤ B₂) (hb₁ : 0 ≤ B₁) (hb₂ : 0 ≤ B₂) :
    LipschitzWith (Real.toNNReal B₁ * L₂ + Real.toNNReal B₂ * L₁) (fun t ↦ f₁ t * f₂ t) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    simp only [Real.dist_eq, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal B₁ hb₁,
      Real.coe_toNNReal B₂ hb₂]
    have h1 := mul_le_mul (hB₁ a) (by simpa [Real.dist_eq] using hf₂.dist_le_mul a b)
      (abs_nonneg _) hb₁
    have h2 := mul_le_mul (by simpa [Real.dist_eq] using hf₁.dist_le_mul a b) (hB₂ b)
      (abs_nonneg _) (mul_nonneg L₁.coe_nonneg (abs_nonneg _))
    have h3 := abs_add_le (f₁ a * (f₂ a - f₂ b)) ((f₁ a - f₁ b) * f₂ b)
    rw [abs_mul, abs_mul] at h3
    exact (le_of_eq (show |f₁ a * f₂ a - f₁ b * f₂ b| = |f₁ a * (f₂ a - f₂ b) +
      (f₁ a - f₁ b) * f₂ b| by ring_nf)).trans (h3.trans (by linarith))

private lemma gagliardoSeminorm_add_le_univ {p : ℝ} (hp : 1 ≤ p) {s : ℝ} {Ω : Set E}
    {w₁ w₂ : E → ℝ} (hw₁ : MemWspZero p s Ω w₁) (hw₂ : MemWspZero p s Ω w₂) :
    gagliardoSeminorm p s Set.univ (w₁ + w₂) ≤
      gagliardoSeminorm p s Set.univ w₁ + gagliardoSeminorm p s Set.univ w₂ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hm₁ := memWspZero_aemeasurable hw₁; have hm₂ := memWspZero_aemeasurable hw₂
  have h1 := (memLp_fracPDiffQuot_iff hp0 s hm₁).mpr hw₁.memWsp_univ.gagliardoEnergy_ne_top
  have h2 := (memLp_fracPDiffQuot_iff hp0 s hm₂).mpr hw₂.memWsp_univ.gagliardoEnergy_ne_top
  rw [← eLpNorm_fracPDiffQuot_toReal hp0 s (hm₁.add hm₂), ← eLpNorm_fracPDiffQuot_toReal hp0 s hm₁,
    ← eLpNorm_fracPDiffQuot_toReal hp0 s hm₂, show fracPDiffQuot p s (w₁ + w₂) =
      fracPDiffQuot p s w₁ + fracPDiffQuot p s w₂ from funext (fracPDiffQuot_add p s w₁ w₂)]
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1.eLpNorm_lt_top.ne,
    h2.eLpNorm_lt_top.ne⟩) (eLpNorm_add_le (p := ENNReal.ofReal p) (f := fracPDiffQuot p s w₁)
      (g := fracPDiffQuot p s w₂) (μ := volume.prod volume)
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp))
  rwa [ENNReal.toReal_add h1.eLpNorm_lt_top.ne h2.eLpNorm_lt_top.ne] at hr

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma fracPLaplaceIntegrand_comp_nonneg {p s : ℝ} {u : E → ℝ} {g : ℝ → ℝ}
    (hg : Monotone g) (z : E × E) : 0 ≤ fracPLaplaceIntegrand p s u (fun x ↦ g (u x)) z := by
  rw [fracPLaplaceIntegrand_eq_porosityPhi]
  refine div_nonneg ?_ (Real.rpow_nonneg (norm_nonneg _) _)
  rcases le_total (u z.1) (u z.2) with hab | hab
  · exact mul_nonneg_of_nonpos_of_nonpos (PDE.porosityPhi_nonpos_iff.mpr (sub_nonpos.mpr hab))
      (sub_nonpos.mpr (hg hab))
  · exact mul_nonneg (PDE.porosityPhi_nonneg_iff.mpr (sub_nonneg.mpr hab)) (sub_nonneg.mpr (hg hab))

private lemma abs_le_max_plateau {φ : ℝ → ℝ} (hφ_mono : Monotone φ) {cLo cHi R : ℝ}
    (hcLo : cLo ≤ 0) (hcHi : 0 ≤ cHi)
    (hφ_hi : ∀ t, R ≤ t → φ t = cHi) (hφ_lo : ∀ t, t ≤ -R → φ t = cLo) (t : ℝ) :
    |φ t| ≤ max (-cLo) cHi := by
  rcases le_or_gt R t with htR | htR
  · rw [hφ_hi t htR, abs_of_nonneg hcHi]; exact le_max_right _ _
  · rcases le_or_gt t (-R) with htl | htl
    · rw [hφ_lo t htl, abs_of_nonpos hcLo]; exact le_max_left _ _
    · have h1 : cLo ≤ φ t := (hφ_lo (-R) le_rfl).symm.trans_le (hφ_mono htl.le)
      have h2 : φ t ≤ cHi := (hφ_mono htR.le).trans_eq (hφ_hi R le_rfl)
      exact abs_le.mpr
        ⟨(neg_le.mp (le_max_left (-cLo) cHi)).trans h1, h2.trans (le_max_right _ _)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma cutoff_mul_integrand_ge_neg_majorant {p s cLo cHi R : ℝ} (hp : 1 < p)
    (hcLo : cLo ≤ 0) (hcHi : 0 ≤ cHi) (hR : 0 < R) {Ω : Set E} {u : E → ℝ} {φ : ℝ → ℝ}
    (hφ_mono : Monotone φ) (hφ0 : φ 0 = 0)
    (hφ_hi : ∀ t, R ≤ t → φ t = cHi) (hφ_lo : ∀ t, t ≤ -R → φ t = cLo)
    {n : ℕ} (hnR : R + 1 ≤ (n : ℝ)) :
    let B : ℝ := max (-cLo) cHi
    let K : E × E → ℝ := fun z ↦
      |u z.1 - u z.2| ^ (p - 1) / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + p * s)
    let Gn : E → ℝ :=
      fun x ↦ PDE.symmTrunc ((n : ℝ) + 2) (u x) - PDE.symmTrunc ((n : ℝ) - 1) (u x)
    let R₁ : Set (E × E) :=
      {z ∈ nonlocalComplement Ω | (u z.1, u z.2) ∈ levelJumpRegion ((n : ℝ) - 1)}
    let R₂ : Set (E × E) :=
      {z ∈ nonlocalComplement Ω | (u z.1, u z.2) ∈ levelJumpRegion ((n : ℝ) + 1)}
    ∀ z ∈ nonlocalComplement Ω, ¬ (|u z.1| ≤ (n : ℝ) ∧ |u z.2| ≤ (n : ℝ)) →
      -((2 * B) * (R₁ ∪ R₂).indicator K z + B * fracPLaplaceIntegrand p s Gn Gn z) ≤
          fracPLaplaceIntegrand p s u (fun x ↦ cutoffHat (n : ℝ) (u x) * φ (u x)) z ∧
        |fracPLaplaceIntegrand p s u (fun x ↦ cutoffHat (n : ℝ) (u x) * φ (u x)) z -
            fracPLaplaceIntegrand p s u (fun x ↦ φ (u x)) z| ≤
          fracPLaplaceIntegrand p s u (fun x ↦ φ (u x)) z +
            ((2 * B) * (R₁ ∪ R₂).indicator K z + B * fracPLaplaceIntegrand p s Gn Gn z) := by
  intro B K Gn R₁ R₂ z hzC hzQ
  have hB_nn : 0 ≤ B := le_max_of_le_right hcHi
  have hφ_bd : ∀ t, |φ t| ≤ B := abs_le_max_plateau hφ_mono hcLo hcHi hφ_hi hφ_lo
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let ψ : ℝ → ℝ := fun t ↦ cutoffHat (n : ℝ) t * φ t
  let A := fracPLaplaceIntegrand p s u (fun x ↦ ψ (u x)) z
  let B₀ := fracPLaplaceIntegrand p s u (fun x ↦ φ (u x)) z
  let H₀ := (2 * B) * (R₁ ∪ R₂).indicator K z + B * fracPLaplaceIntegrand p s Gn Gn z
  have hH_nn : 0 ≤ H₀ := add_nonneg (mul_nonneg (by positivity)
    (indicator_nonneg (fun _ _ ↦ by dsimp only [K]; positivity) _))
    (mul_nonneg hB_nn (by rw [fracPLaplaceIntegrand_self_eq_rpow_div hp]; positivity))
  have hF₀_nn : 0 ≤ B₀ := fracPLaplaceIntegrand_comp_nonneg hφ_mono z
  have himp : |A| ≤ H₀ → -H₀ ≤ A ∧ |A - B₀| ≤ B₀ + H₀ := fun h ↦
    ⟨(abs_le.mp h).1, abs_le.mpr ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩⟩
  have hψ_bd : ∀ t, |ψ t| ≤ B := fun t ↦ (abs_mul _ _).trans_le
    ((mul_le_mul (abs_cutoffHat_le_one _ _) (hφ_bd t) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul B))
  have hψ_pos : ∀ t, 0 ≤ t → 0 ≤ ψ t ∧ ψ t ≤ φ t := fun t ht ↦
    ⟨mul_nonneg (cutoffHat_nonneg _ _) (hφ0 ▸ hφ_mono ht),
      mul_le_of_le_one_left (hφ0 ▸ hφ_mono ht) (cutoffHat_le_one _ _)⟩
  have hψ_neg : ∀ t, t ≤ 0 → φ t ≤ ψ t ∧ ψ t ≤ 0 := fun t ht ↦
    ⟨by nlinarith [cutoffHat_le_one (n : ℝ) t, (hφ_mono ht).trans_eq hφ0],
      mul_nonpos_of_nonneg_of_nonpos (cutoffHat_nonneg _ _) ((hφ_mono ht).trans_eq hφ0)⟩
  set a := u z.1; set b := u z.2
  by_cases hopp : (0 ≤ a ∧ b ≤ 0) ∨ (a ≤ 0 ∧ 0 ≤ b)
  · have hbounds : 0 ≤ A ∧ A ≤ B₀ := by
      dsimp only [A, B₀]
      rw [fracPLaplaceIntegrand_eq_porosityPhi, fracPLaplaceIntegrand_eq_porosityPhi]
      rcases hopp with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hp_nn := PDE.porosityPhi_nonneg_iff (m := p - 1).mpr (sub_nonneg.mpr (hb.trans ha))
        exact ⟨div_nonneg (mul_nonneg hp_nn (sub_nonneg.mpr ((hψ_neg b hb).2.trans
          (hψ_pos a ha).1))) (by positivity), div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sub_le_sub (hψ_pos a ha).2 (hψ_neg b hb).1) hp_nn)
          (by positivity)⟩
      · have hp_np := PDE.porosityPhi_nonpos_iff (m := p - 1).mpr (sub_nonpos.mpr (ha.trans hb))
        exact ⟨div_nonneg (mul_nonneg_of_nonpos_of_nonpos hp_np (sub_nonpos.mpr
          ((hψ_neg a ha).2.trans (hψ_pos b hb).1))) (by positivity), div_le_div_of_nonneg_right
          (mul_le_mul_of_nonpos_left (sub_le_sub (hψ_neg a ha).1 (hψ_pos b hb).2) hp_np)
          (by positivity)⟩
    exact ⟨(neg_nonpos.mpr hH_nn).trans hbounds.1, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · by_cases hmin_hi : (n : ℝ) + 1 ≤ min |a| |b|
    · have h0 : A = 0 := by simp [A, fracPLaplaceIntegrand_def, ψ, cutoffHat_eq_zero_of_le_abs
        (hmin_hi.trans (min_le_left _ _)), cutoffHat_eq_zero_of_le_abs
        (hmin_hi.trans (min_le_right _ _)), a, b]
      change -H₀ ≤ A ∧ |A - B₀| ≤ B₀ + H₀
      rw [h0, zero_sub, abs_neg, abs_of_nonneg hF₀_nn]
      exact ⟨neg_nonpos.mpr hH_nn, le_add_of_nonneg_right hH_nn⟩
    · by_cases hR' : z ∈ R₁ ∪ R₂
      · refine himp ((abs_fracPLaplaceIntegrand_le_of_abs_le (u := u) (w := fun x ↦ ψ (u x)) hp
          (hψ_bd a) (hψ_bd b)).trans ?_)
        dsimp only [H₀]; rw [indicator_of_mem hR']
        exact le_add_of_nonneg_right (mul_nonneg hB_nn
          (by rw [fracPLaplaceIntegrand_self_eq_rpow_div hp]; positivity))
      · push Not at hopp hmin_hi; rw [mem_union, not_or] at hR'
        have hmin_gt : (n : ℝ) - 1 < min |a| |b| := by_contra fun hle ↦
          hR'.1 ⟨hzC, mem_levelJumpRegion.mpr ⟨by
            have : (n : ℝ) < max |a| |b| := by_contra fun h ↦
              hzQ ⟨(le_max_left _ _).trans (not_lt.mp h), (le_max_right _ _).trans (not_lt.mp h)⟩
            linarith, not_lt.mp hle⟩⟩
        have hmax_lt : max |a| |b| < (n : ℝ) + 2 := by_contra fun hle ↦
          hR'.2 ⟨hzC, mem_levelJumpRegion.mpr ⟨by linarith [not_lt.mp hle], hmin_hi.le⟩⟩
        have ha_mem : (n : ℝ) - 1 ≤ |a| ∧ |a| ≤ (n : ℝ) + 2 :=
          ⟨(hmin_gt.trans_le (min_le_left _ _)).le, ((le_max_left _ _).trans_lt hmax_lt).le⟩
        have hb_mem : (n : ℝ) - 1 ≤ |b| ∧ |b| ≤ (n : ℝ) + 2 :=
          ⟨(hmin_gt.trans_le (min_le_right _ _)).le, ((le_max_right _ _).trans_lt hmax_lt).le⟩
        have hsign : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) := by
          rcases lt_or_gt_of_ne (fun h ↦ by linarith [hopp.1 h.ge, hopp.2 h.le] : a ≠ 0) with h | h
          · exact Or.inr ⟨h, lt_of_not_ge fun hb ↦ by linarith [hopp.2 h.le]⟩
          · exact Or.inl ⟨h, lt_of_not_ge fun hb ↦ by linarith [hopp.1 h.le]⟩
        have hcut : |cutoffHat (n : ℝ) a - cutoffHat (n : ℝ) b| ≤ |a - b| := by
          simpa [Real.dist_eq] using (lipschitzWith_cutoffHat (n : ℝ)).dist_le_mul a b
        have hsub_eq : a - b = Gn z.1 - Gn z.2 ∧ |ψ a - ψ b| ≤ B * |a - b| := by
          dsimp only [Gn, a, b] at ha_mem hb_mem ⊢
          rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [abs_of_pos ha] at ha_mem; rw [abs_of_pos hb] at hb_mem
            refine ⟨by rw [PDE.symmTrunc_eq_self (t := u z.1) (abs_le.mpr ⟨by linarith, ha_mem.2⟩),
              PDE.symmTrunc_eq_self (t := u z.2) (abs_le.mpr ⟨by linarith, hb_mem.2⟩),
              PDE.symmTrunc_of_le (by linarith) ha_mem.1,
              PDE.symmTrunc_of_le (by linarith) hb_mem.1]; ring, ?_⟩
            dsimp only [ψ]; rw [hφ_hi (u z.1) (by linarith), hφ_hi (u z.2) (by linarith),
              ← sub_mul, abs_mul, abs_of_nonneg hcHi, mul_comm]
            exact (mul_le_mul_of_nonneg_left hcut hcHi).trans
              (mul_le_mul_of_nonneg_right (le_max_right (-cLo) cHi) (abs_nonneg _))
          · rw [abs_of_neg ha] at ha_mem; rw [abs_of_neg hb] at hb_mem
            refine ⟨by rw [PDE.symmTrunc_eq_self (t := u z.1) (abs_le.mpr ⟨by linarith, by
              linarith⟩), PDE.symmTrunc_eq_self (t := u z.2) (abs_le.mpr ⟨by linarith, by
              linarith⟩), PDE.symmTrunc_of_le_neg (by linarith) (by linarith),
              PDE.symmTrunc_of_le_neg (by linarith) (by linarith)]; ring, ?_⟩
            dsimp only [ψ]; rw [hφ_lo (u z.1) (by linarith), hφ_lo (u z.2) (by linarith),
              ← sub_mul, abs_mul, abs_of_nonpos hcLo, mul_comm]
            exact (mul_le_mul_of_nonneg_left hcut (neg_nonneg.mpr hcLo)).trans
              (mul_le_mul_of_nonneg_right (le_max_left (-cLo) cHi) (abs_nonneg _))
        refine himp (le_trans ?_ (by
          dsimp only [H₀]; rw [indicator_of_notMem (by rw [mem_union, not_or]; exact hR'),
            mul_zero, zero_add]))
        dsimp only [A]
        rw [fracPLaplaceIntegrand_eq_porosityPhi, fracPLaplaceIntegrand_self_eq_rpow_div hp,
          abs_div, abs_mul, PDE.abs_porosityPhi hp1,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
        change |a - b| ^ (p - 1) * |ψ a - ψ b| ≤ B * |Gn z.1 - Gn z.2| ^ p; rw [← hsub_eq.1]
        by_cases hab : a - b = 0
        · simp [hab, Real.zero_rpow hp1.ne', Real.zero_rpow hp0.ne']
        · calc |a - b| ^ (p - 1) * |ψ a - ψ b| ≤ |a - b| ^ (p - 1) * (B * |a - b|) :=
                mul_le_mul_of_nonneg_left hsub_eq.2 (by positivity)
            _ = B * |a - b| ^ p := by
                rw [mul_left_comm, ← Real.rpow_add_one (abs_pos.mpr hab).ne', sub_add_cancel]

/-- **Monotone Bounded Test-Function Identity.** For a renormalized solution `u` on a bounded
smooth domain `Ω ⊆ E` (`1 < p`, `0 < s < 1`, `f ∈ L¹(Ω)`) and any monotone Lipschitz function
`φ : ℝ → ℝ` satisfying `φ 0 = 0` with constant plateaus `φ t = cHi ≥ 0` (`t ≥ R`) and
`φ t = cLo ≤ 0` (`t ≤ -R`), `φ ∘ u` satisfies the renormalized pairing identity. -/
theorem IsRenormalizedFracPLaplaceSol.integral_eq_comp_of_monotone [Nontrivial E]
    {p s : ℝ} (hp : 1 < p) (hs0 : 0 < s) (hs1 : s < 1) {Ω : Set E}
    (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω) {f u : E → ℝ}
    (hf : IntegrableOn f Ω volume) (hu : IsRenormalizedFracPLaplaceSol p s Ω f u)
    {φ : ℝ → ℝ} (hφ_mono : Monotone φ) (hφ0 : φ 0 = 0) {L : ℝ≥0} (hφ_lip : LipschitzWith L φ)
    {cLo cHi R : ℝ} (hcLo : cLo ≤ 0) (hcHi : 0 ≤ cHi) (hR : 0 < R)
    (hφ_hi : ∀ t, R ≤ t → φ t = cHi) (hφ_lo : ∀ t, t ≤ -R → φ t = cLo) :
    IntegrableOn (fracPLaplaceIntegrand p s u (fun x ↦ φ (u x)))
        (nonlocalComplement Ω) (volume.prod volume) ∧
      IntegrableOn (fun x ↦ f x * φ (u x)) Ω volume ∧
      ∫ z in nonlocalComplement Ω,
          fracPLaplaceIntegrand p s u (fun x ↦ φ (u x)) z ∂(volume.prod volume) =
        ∫ x in Ω, f x * φ (u x) ∂volume := by
  set B : ℝ := max (-cLo) cHi
  have hB_nn : 0 ≤ B := le_max_of_le_right hcHi
  have hφ_bd : ∀ t, |φ t| ≤ B := abs_le_max_plateau hφ_mono hcLo hcHi hφ_hi hφ_lo
  set μ₂ : Measure (E × E) := volume.prod volume; set C : Set (E × E) := nonlocalComplement Ω
  have hC_meas := measurableSet_nonlocalComplement hΩ.measurableSet; have hu_m := hu.aemeasurable
  have hu1_m : AEMeasurable (fun z : E × E ↦ u z.1) μ₂ :=
    hu_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hu2_m : AEMeasurable (fun z : E × E ↦ u z.2) μ₂ :=
    hu_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hφ_m := hφ_lip.continuous.measurable.comp_aemeasurable hu_m
  let F₀ : E × E → ℝ := fracPLaplaceIntegrand p s u (fun x ↦ φ (u x))
  have hF₀_nn := fracPLaplaceIntegrand_comp_nonneg (p := p) (s := s) (u := u) hφ_mono
  have hF₀_m := aestronglyMeasurable_fracPLaplaceIntegrand hp s hu_m hφ_m
  have hRHS_int : IntegrableOn (fun x ↦ f x * φ (u x)) Ω volume := (hf.abs.const_mul B).mono'
    (hf.aestronglyMeasurable.mul hφ_m.restrict.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hφ_bd _) (abs_nonneg _))
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max (R + 1) 2)
  have hN₀_R : R + 1 ≤ (N₀ : ℝ) := (le_max_left _ _).trans hN₀
  have hN₀_2 : (2 : ℝ) ≤ (N₀ : ℝ) := (le_max_right _ _).trans hN₀
  let ψ : ℕ → ℝ → ℝ := fun k t ↦ cutoffHat ((k + N₀ : ℕ) : ℝ) t * φ t
  let F : ℕ → E × E → ℝ := fun k z ↦ fracPLaplaceIntegrand p s u (fun x ↦ ψ k (u x)) z
  have hψ_bd : ∀ k t, |ψ k t| ≤ B := fun k t ↦ (abs_mul _ _).trans_le
    ((mul_le_mul (abs_cutoffHat_le_one _ _) (hφ_bd _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul B))
  have hψ_eq_mem : ∀ k : ℕ, IntegrableOn (F k) C μ₂ ∧ IntegrableOn (fun x ↦ f x * ψ k (u x)) Ω
      volume ∧ ∫ z in C, F k z ∂μ₂ = ∫ x in Ω, f x * ψ k (u x) ∂volume := fun k ↦ by
    have hn_lip := lipschitzWith_mul_bounded (lipschitzWith_cutoffHat ((k + N₀ : ℕ) : ℝ)) hφ_lip
      (abs_cutoffHat_le_one _) hφ_bd zero_le_one hB_nn
    have hn_wsp : MemWspZero p s Ω (fun x ↦ ψ k (u x) * (1 : ℝ)) := by
      simp only [mul_one]
      refine memWspZero_comp_symmTrunc (zero_le_one.trans hp.le)
        (hu.memWspZero_symmTrunc (k := ((k + N₀ : ℕ) : ℝ) + 1) (by positivity))
        (by simp [ψ, hφ0]) hn_lip fun t ↦ ?_
      rcases le_or_gt |t| (((k + N₀ : ℕ) : ℝ) + 1) with ht | ht
      · rw [PDE.symmTrunc_eq_self ht]
      · dsimp only [ψ]; rw [cutoffHat_eq_zero_of_le_abs ht.le,
          cutoffHat_eq_zero_of_le_abs (by rw [abs_symmTrunc_eq_of_le_abs (by positivity) ht.le]),
          zero_mul, zero_mul]
    simpa [F] using hu.integral_eq_mul_of_memWspZero hp hs0 hs1 hΩ hb hf (fun _ ↦ 1) (ψ k)
      hasCompactSupport_cutoffHat.mul_right hn_wsp
      ⟨B, hB_nn, Filter.Eventually.of_forall fun x ↦ by simpa using hψ_bd k (u x)⟩
  let K : E × E → ℝ := fun z ↦
    |u z.1 - u z.2| ^ (p - 1) / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + p * s)
  let gd : ℕ → ℝ → E → ℝ := fun k c x ↦
    PDE.symmTrunc (((k + N₀ : ℕ) : ℝ) + c + 1) (u x) - PDE.symmTrunc (((k + N₀ : ℕ) : ℝ) + c) (u x)
  let Gn : ℕ → E → ℝ := fun k x ↦
    PDE.symmTrunc (((k + N₀ : ℕ) : ℝ) + 2) (u x) - PDE.symmTrunc (((k + N₀ : ℕ) : ℝ) - 1) (u x)
  let R_set : ℕ → ℝ → Set (E × E) := fun k c ↦
    {z ∈ C | (u z.1, u z.2) ∈ levelJumpRegion (((k + N₀ : ℕ) : ℝ) + c)}
  let R₁ := fun k ↦ R_set k (-1); let R₂ := fun k ↦ R_set k 1
  let H : ℕ → E × E → ℝ := fun k z ↦ (2 * B) * ((R₁ k).indicator K z + (R₂ k).indicator K z) +
    B * fracPLaplaceIntegrand p s (Gn k) (Gn k) z
  let Q : ℕ → Set (E × E) := fun k ↦
    {z ∈ C | |u z.1| ≤ ((k + N₀ : ℕ) : ℝ) ∧ |u z.2| ≤ ((k + N₀ : ℕ) : ℝ)}
  have hQ_null : ∀ k, NullMeasurableSet (Q k) μ₂ := fun k ↦ hC_meas.nullMeasurableSet.inter
    ((hu1_m.norm.nullMeasurableSet_preimage isClosed_Iic.measurableSet).inter
      (hu2_m.norm.nullMeasurableSet_preimage isClosed_Iic.measurableSet))
  have hR_null : ∀ k c, NullMeasurableSet (R_set k c) μ₂ := fun k c ↦
    hC_meas.nullMeasurableSet.inter ((hu1_m.prodMk hu2_m).nullMeasurableSet_preimage
      (measurableSet_levelJumpRegion _))
  have hK_nn : ∀ z, 0 ≤ K z := fun _ ↦ by dsimp only [K]; positivity
  have hK_int : ∀ k c, (-1 : ℝ) ≤ c → Integrable ((R_set k c).indicator K) μ₂ := fun k c hc ↦
    (hu.integrableOn_levelJumpRegion (by push_cast; linarith)).integrable_indicator₀ (hR_null k c)
  have hGn_wsp : ∀ k, MemWspZero p s Ω (Gn k) := fun k ↦
    (hu.memWspZero_symmTrunc (by positivity)).sub hp.le (hu.memWspZero_symmTrunc (by
      push_cast; linarith))
  have hGn_int : ∀ k, Integrable (fracPLaplaceIntegrand p s (Gn k) (Gn k)) μ₂ := fun k ↦
    integrable_fracPLaplaceIntegrand hp (memWspZero_aemeasurable (hGn_wsp k))
      (memWspZero_aemeasurable (hGn_wsp k)) (hGn_wsp k).memWsp_univ.gagliardoEnergy_ne_top
      (hGn_wsp k).memWsp_univ.gagliardoEnergy_ne_top
  have hH_int : ∀ k, Integrable (H k) μ₂ := fun k ↦
    (((hK_int k (-1) le_rfl).add (hK_int k 1 (by norm_num))).const_mul (2 * B)).add
      ((hGn_int k).const_mul B)
  have hH_nn : ∀ k z, 0 ≤ H k z := fun k z ↦ add_nonneg (mul_nonneg (by positivity) (add_nonneg
    (indicator_nonneg (fun _ _ ↦ hK_nn _) _) (indicator_nonneg (fun _ _ ↦ hK_nn _) _)))
    (mul_nonneg hB_nn (by rw [fracPLaplaceIntegrand_self_eq_rpow_div hp]; positivity))
  have hcast : ∀ c : ℝ, Tendsto (fun k : ℕ ↦ ((k + N₀ : ℕ) : ℝ) + c) atTop atTop := fun c ↦
    tendsto_atTop_atTop.mpr fun M ↦ ⟨Nat.ceil (max (M - c) 0), fun k hk ↦ by
      have hMc : M - c ≤ (k : ℝ) :=
        (le_max_left _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast hk))
      push_cast; linarith⟩
  have hH_tend : Tendsto (fun k ↦ ∫ z in C, H k z ∂μ₂) atTop (𝓝 0) := by
    have hK_tend : Tendsto (fun k ↦ ∫ z, (R₁ k).indicator K z ∂μ₂ +
        ∫ z, (R₂ k).indicator K z ∂μ₂) atTop (𝓝 0) := by
      rw [← add_zero (0 : ℝ)]; dsimp only [R₁, R₂]
      simp_rw [fun k ↦ integral_indicator₀ (f := K) (hR_null k (-1)),
        fun k ↦ integral_indicator₀ (f := K) (hR_null k 1)]
      exact (hu.tendsto_levelJumpRegion.comp (hcast (-1))).add
        (hu.tendsto_levelJumpRegion.comp (hcast 1))
    have hgd : ∀ k c, (-1 : ℝ) ≤ c → MemWspZero p s Ω (gd k c) := fun k c hc ↦
      (hu.memWspZero_symmTrunc (by push_cast; linarith)).sub hp.le
        (hu.memWspZero_symmTrunc (by push_cast; linarith))
    have hg_tend : ∀ c : ℝ, Tendsto (fun k ↦ gagliardoSeminorm p s Set.univ (gd k c)) atTop (𝓝 0) :=
      fun c ↦ hu.tendsto_gagliardoSeminorm_symmTrunc_diff.comp (hcast c)
    have hGn_tend : Tendsto (fun k ↦ gagliardoSeminorm p s Set.univ (Gn k)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (hg_tend 1).add ((hg_tend 0).add (hg_tend (-1))))
        (fun _ ↦ gagliardoSeminorm_nonneg _ _ _ _) fun k ↦ by
          rw [show Gn k = gd k 1 + (gd k 0 + gd k (-1)) from funext fun x ↦ by
            simp only [Gn, gd, Pi.add_apply]; ring_nf]
          exact (gagliardoSeminorm_add_le_univ hp.le (hgd k 1 (by norm_num))
            ((hgd k 0 (by norm_num)).add hp.le (hgd k (-1) le_rfl))).trans
            (add_le_add le_rfl (gagliardoSeminorm_add_le_univ hp.le
              (hgd k 0 (by norm_num)) (hgd k (-1) le_rfl)))
    have hp0 : 0 < p := zero_lt_one.trans hp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
        simpa [Real.zero_rpow hp0.ne'] using ((tendsto_const_nhds (x := 2 * B)).mul hK_tend).add
          ((tendsto_const_nhds (x := B)).mul (hGn_tend.rpow_const (Or.inr hp0.le))))
      (fun k ↦ setIntegral_nonneg hC_meas fun z _ ↦ hH_nn k z) fun k ↦
        (setIntegral_le_integral (hH_int k) (Filter.Eventually.of_forall (hH_nn k))).trans <| by
          dsimp only [H, R₁, R₂]
          have hKsum : Integrable (fun z ↦ 2 * B * ((R_set k (-1)).indicator K z +
              (R_set k 1).indicator K z)) μ₂ :=
            ((hK_int k (-1) le_rfl).add (hK_int k 1 (by norm_num))).const_mul _
          rw [integral_add hKsum ((hGn_int k).const_mul _), integral_const_mul,
            integral_const_mul, integral_add (hK_int k (-1) le_rfl) (hK_int k 1 (by norm_num)),
            integral_fracPLaplaceIntegrand_self hp (memWspZero_aemeasurable (hGn_wsp k))
              (hGn_wsp k).memWsp_univ.gagliardoEnergy_ne_top]
  have hF_on_Q : ∀ k, ∀ z ∈ Q k, F k z = F₀ z := fun k z hz ↦ by
    simp only [F, F₀, fracPLaplaceIntegrand_def, ψ, cutoffHat_eq_one_of_abs_le hz.2.1,
      cutoffHat_eq_one_of_abs_le hz.2.2, one_mul]
  have hQ_ev : ∀ z ∈ C, ∃ M : ℕ, ∀ k ≥ M, z ∈ Q k := fun z hzC ↦ by
    obtain ⟨M, hM⟩ := exists_nat_ge (max |u z.1| |u z.2|)
    refine ⟨M, fun k hk ↦ ⟨hzC, (le_max_left _ _).trans (hM.trans ?_),
      (le_max_right _ _).trans (hM.trans ?_)⟩⟩ <;> exact_mod_cast hk.trans (Nat.le_add_right k N₀)
  have hH_ge : ∀ k, ∀ z ∈ C \ Q k, -H k z ≤ F k z ∧ |F k z - F₀ z| ≤ F₀ z + H k z :=
    fun k z ⟨hzC, hzQ⟩ ↦ by
      have hm := cutoff_mul_integrand_ge_neg_majorant (s := s) hp hcLo hcHi hR hφ_mono hφ0
        hφ_hi hφ_lo (by push_cast; linarith) z hzC fun h ↦ hzQ ⟨hzC, h⟩
      have hle : (2 * B) * (R₁ k ∪ R₂ k).indicator K z +
          B * fracPLaplaceIntegrand p s (Gn k) (Gn k) z ≤ H k z := by
        dsimp only [H]; gcongr
        by_cases h1 : z ∈ R₁ k <;> by_cases h2 : z ∈ R₂ k <;> dsimp only [R₁, R₂] at h1 h2 ⊢ <;>
          simp [h1, h2, hK_nn z]
      dsimp only [F, F₀, R₁, R₂, R_set, K, Gn, ψ, C] at hm hle ⊢; push_cast at hm hle ⊢
      simp only [← sub_eq_add_neg] at hle ⊢
      exact ⟨(neg_le_neg hle).trans hm.1, hm.2.trans (add_le_add le_rfl hle)⟩
  have hF₀_int : IntegrableOn F₀ C μ₂ := by
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hH_tend.eventually (Iic_mem_nhds zero_lt_one))
    let G : ℕ → E × E → ℝ := fun k ↦ F k + H k
    have hG_nn : ∀ k, ∀ z ∈ C, 0 ≤ G k z := fun k z hzC ↦ by
      by_cases hzQ : z ∈ Q k
      · dsimp only [G, Pi.add_apply]; rw [hF_on_Q k z hzQ]; exact add_nonneg (hF₀_nn z) (hH_nn k z)
      · dsimp only [G, Pi.add_apply]; linarith [(hH_ge k z ⟨hzC, hzQ⟩).1]
    have hG_bd : ∀ k ≥ K₁, ∫⁻ z in C, ENNReal.ofReal (G k z) ∂μ₂ ≤
        ENNReal.ofReal (B * ∫ x in Ω, |f x| ∂volume + 1) := fun k hk ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal ((hψ_eq_mem k).1.add (hH_int k).integrableOn)
        ((ae_restrict_mem hC_meas).mono fun z hzC ↦ hG_nn k z hzC)]
      dsimp only [G, Pi.add_apply]; rw [integral_add (hψ_eq_mem k).1 (hH_int k).integrableOn]
      have hFk : ∫ z in C, F k z ∂μ₂ ≤ B * ∫ x in Ω, |f x| ∂volume := by
        rw [(hψ_eq_mem k).2.2, ← integral_const_mul]
        exact integral_mono (hψ_eq_mem k).2.1 (hf.abs.const_mul B) fun x ↦ (le_abs_self _).trans
          ((abs_mul _ _).le.trans ((mul_le_mul_of_nonneg_left (hψ_bd k (u x))
            (abs_nonneg _)).trans_eq (mul_comm _ _)))
      exact ENNReal.ofReal_le_ofReal (add_le_add hFk (hK₁ k hk))
    refine ⟨hF₀_m.restrict, ?_⟩
    rw [HasFiniteIntegral, show (fun z ↦ ‖F₀ z‖ₑ) = fun z ↦ ENNReal.ofReal (F₀ z) from
      funext fun z ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hF₀_nn z)]]
    refine lt_of_le_of_lt ((lintegral_mono_ae ((ae_restrict_mem hC_meas).mono fun z hzC ↦ ?_)).trans
      ((lintegral_liminf_le' (μ := μ₂.restrict C) (u := (atTop : Filter ℕ))
        (f := fun k z ↦ ENNReal.ofReal (G k z)) fun k ↦ ((hψ_eq_mem k).1.aestronglyMeasurable.add
          (hH_int k).aestronglyMeasurable.restrict).aemeasurable.ennreal_ofReal).trans
        (Filter.liminf_le_of_frequently_le (Filter.eventually_atTop.mpr ⟨K₁, hG_bd⟩).frequently)))
      ENNReal.ofReal_lt_top
    obtain ⟨M, hM⟩ := hQ_ev z hzC; rw [Filter.liminf_eq_iSup_iInf]
    exact le_iSup₂_of_le (Set.Ici M) (Filter.mem_atTop M) (le_iInf₂ fun k hk ↦
      ENNReal.ofReal_le_ofReal (by
        dsimp only [G, Pi.add_apply]; rw [hF_on_Q k z (hM k hk)]; linarith [hH_nn k z]))
  have hRHS_tend : Tendsto (fun k ↦ ∫ x in Ω, f x * ψ k (u x) ∂volume) atTop
      (𝓝 (∫ x in Ω, f x * φ (u x) ∂volume)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ B * |f x|)
      (fun k ↦ (hψ_eq_mem k).2.1.aestronglyMeasurable) (hf.abs.const_mul B)
      (fun k ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hψ_bd k _) (abs_nonneg _))
      (Filter.Eventually.of_forall fun x ↦ by
        obtain ⟨M, hM⟩ := exists_nat_ge |u x|
        exact tendsto_atTop_of_eventually_const (i₀ := M) fun k hk ↦ by
          dsimp only [ψ]; rw [cutoffHat_eq_one_of_abs_le (hM.trans (by
            exact_mod_cast hk.trans (by omega))), one_mul])
  have hLHS_tend : Tendsto (fun k ↦ ∫ z in C, F k z ∂μ₂) atTop (𝓝 (∫ z in C, F₀ z ∂μ₂)) := by
    have hCQ_tend : Tendsto (fun k ↦ ∫ z in C, (C \ Q k).indicator F₀ z ∂μ₂) atTop (𝓝 0) := by
      rw [← integral_zero (G := ℝ) (μ := μ₂.restrict C)]
      refine tendsto_integral_of_dominated_convergence F₀ (fun k ↦ hF₀_m.restrict.indicator₀
          ((hC_meas.nullMeasurableSet.diff (hQ_null k)).mono_ac
            Measure.restrict_le_self.absolutelyContinuous)) hF₀_int
        (fun k ↦ Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ hF₀_nn _) z)]
          exact indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ hF₀_nn z) z)
        ((ae_restrict_mem hC_meas).mono fun z hzC ↦ by
          obtain ⟨M, hM⟩ := hQ_ev z hzC
          exact tendsto_atTop_of_eventually_const (i₀ := M) fun k hk ↦ by simp [hM k hk])
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa using hCQ_tend.add hH_tend) (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
    have hCQ_int : IntegrableOn ((C \ Q k).indicator F₀) C μ₂ :=
      ((hF₀_int.mono_set Set.sdiff_subset).integrable_indicator₀
        (hC_meas.nullMeasurableSet.diff (hQ_null k))).integrableOn
    rw [Real.norm_eq_abs, ← integral_sub (hψ_eq_mem k).1 hF₀_int]
    refine abs_integral_le_integral_abs.trans ((integral_mono_ae ((hψ_eq_mem k).1.sub hF₀_int).abs
      (hCQ_int.add (hH_int k).integrableOn) ((ae_restrict_mem hC_meas).mono fun z hzC ↦ by
        simp only [Pi.sub_apply, Pi.add_apply]; by_cases hzQ : z ∈ Q k
        · rw [hF_on_Q k z hzQ, sub_self, abs_zero, indicator_of_notMem
            (fun (h : z ∈ C \ Q k) ↦ h.2 hzQ), zero_add]; exact hH_nn k z
        · rw [indicator_of_mem (⟨hzC, hzQ⟩ : z ∈ C \ Q k)]
          exact (hH_ge k z ⟨hzC, hzQ⟩).2)).trans_eq
      (integral_add hCQ_int (hH_int k).integrableOn))
  exact ⟨hF₀_int, hRHS_int, tendsto_nhds_unique hLHS_tend
    (hRHS_tend.congr fun k ↦ ((hψ_eq_mem k).2.2).symm)⟩

end MonotoneComp

/-! ### 2. Truncation-Gap Tail Limit, Energy Bound, and Nonnegativity -/

section TruncationAndNonneg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma tendsto_setIntegral_indicator_lt_abs {Ω : Set E} {f u : E → ℝ}
    (hf : IntegrableOn f Ω volume) (hu : AEMeasurable u volume) :
    (∀ h : ℝ, IntegrableOn (({y : E | h < |u y|}).indicator (fun y ↦ |f y|)) Ω volume) ∧
      Tendsto (fun h : ℝ ↦ ∫ x in Ω, ({y : E | h < |u y|}).indicator (fun y ↦ |f y|) x ∂volume)
        atTop (𝓝 0) := by
  have hint : ∀ h : ℝ, IntegrableOn (({y : E | h < |u y|}).indicator (fun y ↦ |f y|)) Ω volume :=
    fun h ↦ hf.abs.mono' (hf.abs.aestronglyMeasurable.indicator₀
      ((hu.norm.nullMeasurableSet_preimage isOpen_Ioi.measurableSet).mono_ac
        Measure.restrict_le_self.absolutelyContinuous)) (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ abs_nonneg _) x)]
      exact indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ abs_nonneg _) x)
  have hnat : Tendsto (fun n : ℕ ↦
      ∫ x in Ω, ({y : E | (n : ℝ) < |u y|}).indicator (fun y ↦ |f y|) x ∂volume) atTop (𝓝 0) := by
    rw [← integral_zero (G := ℝ) (μ := volume.restrict Ω)]
    exact tendsto_integral_of_dominated_convergence (fun x ↦ |f x|)
      (fun n ↦ (hint (n : ℝ)).aestronglyMeasurable) hf.abs (fun n ↦ Filter.Eventually.of_forall
        fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ abs_nonneg _) x)]
          exact indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ abs_nonneg _) x)
      (Filter.Eventually.of_forall fun x ↦ by
        obtain ⟨N, hN⟩ := exists_nat_ge |u x|
        exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
          simp [not_lt.mpr (hN.trans (by exact_mod_cast hn : (N : ℝ) ≤ n))])
  refine ⟨hint, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hnat.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨(N : ℝ), fun _ ↦ Nat.le_floor⟩))
    (Filter.Eventually.of_forall fun h ↦ integral_nonneg fun x ↦
      indicator_nonneg (fun _ _ ↦ abs_nonneg _) x)
    ((eventually_ge_atTop (0 : ℝ)).mono fun h hh0 ↦ integral_mono (hint h) (hint _) fun x ↦ by
      by_cases hx : h < |u x|
      · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ {y : E | (Nat.floor h : ℝ) < |u y|}
          from (Nat.floor_le hh0).trans_lt hx)]
      · rw [indicator_of_notMem hx]; exact indicator_nonneg (fun _ _ ↦ abs_nonneg _) x)⟩

private lemma symmTruncGap_props {δ γ h : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hh : 0 ≤ h) :
    let S : ℝ → ℝ := fun t ↦ PDE.symmTrunc δ (γ * (t - PDE.symmTrunc h t))
    S 0 = 0 ∧ Monotone S ∧ LipschitzWith γ.toNNReal S ∧
      (∀ t, h + δ / γ ≤ t → S t = δ) ∧ (∀ t, t ≤ -(h + δ / γ) → S t = -δ) ∧
      (∀ t, S t = S (PDE.symmTrunc (h + δ / γ + 1) t)) := by
  intro S
  have hdiff_mono : Monotone (fun t : ℝ ↦ t - PDE.symmTrunc h t) :=
    fun _ _ hab ↦ by linarith [symmTrunc_sub_le_sub' h hab]
  have hS_hi : ∀ t, h + δ / γ ≤ t → S t = δ := fun t ht ↦ by
    dsimp only [S]; rw [PDE.symmTrunc_of_le hh (by linarith [div_nonneg hδ.le hγ.le])]
    exact PDE.symmTrunc_of_le hδ.le
      ((mul_div_cancel₀ δ hγ.ne').symm.le.trans (mul_le_mul_of_nonneg_left (by linarith) hγ.le))
  have hS_lo : ∀ t, t ≤ -(h + δ / γ) → S t = -δ := fun t ht ↦ by
    have hneg : S (-t) = -S t := by
      dsimp only [S]; rw [PDE.symmTrunc_neg hh, show γ * (-t - -PDE.symmTrunc h t) =
        -(γ * (t - PDE.symmTrunc h t)) by ring, PDE.symmTrunc_neg hδ.le]
    linarith [hS_hi (-t) (by linarith)]
  refine ⟨by simp [S, PDE.symmTrunc_zero_right hh, PDE.symmTrunc_zero_right hδ.le],
    fun _ _ hab ↦ PDE.symmTrunc_mono δ (mul_le_mul_of_nonneg_left (hdiff_mono hab) hγ.le),
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      wlog hba : b ≤ a generalizing a b
      · simpa only [dist_comm] using this b a (le_of_not_ge hba)
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal γ hγ.le]
      refine (abs_symmTrunc_sub_le' δ _ _).trans ?_
      rw [← mul_sub, abs_mul, abs_of_pos hγ, abs_of_nonneg (sub_nonneg.mpr (hdiff_mono hba)),
        abs_of_nonneg (sub_nonneg.mpr hba)]
      exact mul_le_mul_of_nonneg_left (by linarith [PDE.symmTrunc_mono h hba]) hγ.le,
    hS_hi, hS_lo, fun t ↦ ?_⟩
  set K := h + δ / γ + 1
  rcases le_or_gt |t| K with ht | ht
  · rw [PDE.symmTrunc_eq_self ht]
  · rcases le_or_gt 0 t with ht0 | ht0
    · rw [PDE.symmTrunc_of_le (by positivity) ((abs_of_nonneg ht0 ▸ ht).le),
        hS_hi t (by linarith [abs_of_nonneg ht0 ▸ ht]), hS_hi K (by linarith)]
    · rw [PDE.symmTrunc_of_le_neg (by positivity) (by linarith [abs_of_neg ht0 ▸ ht]),
        hS_lo t (by linarith [abs_of_neg ht0 ▸ ht]), hS_lo (-K) (by linarith)]

/-- **Truncation-Gap Tail Limit.** For a renormalized solution `u` on a bounded smooth domain `Ω`
(`1 < p`, `0 < s < 1`, `f ∈ L¹(Ω)`) and parameters `δ > 0`, `γ > 0`,
`S_{δ,γ,h}(u) := T_δ(γ (u - T_h u))` belongs to `W_0^{s,p}(Ω)`, satisfies the renormalized
identity for every `h ≥ 0`, and its nonlocal pairing tends to `0` as `h → ∞`. -/
theorem tendsto_integral_fracPLaplaceIntegrand_symmTrunc_gap [Nontrivial E]
    {p s : ℝ} (hp : 1 < p) (hs0 : 0 < s) (hs1 : s < 1) {Ω : Set E}
    (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω) {f u : E → ℝ}
    (hf : IntegrableOn f Ω volume) (hu : IsRenormalizedFracPLaplaceSol p s Ω f u)
    {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    (∀ h : ℝ, 0 ≤ h →
      MemWspZero p s Ω (fun x ↦ PDE.symmTrunc δ (γ * (u x - PDE.symmTrunc h (u x)))) ∧
      IntegrableOn (fracPLaplaceIntegrand p s u
        (fun x ↦ PDE.symmTrunc δ (γ * (u x - PDE.symmTrunc h (u x)))))
        (nonlocalComplement Ω) (volume.prod volume) ∧
      IntegrableOn (fun x ↦ f x * PDE.symmTrunc δ (γ * (u x - PDE.symmTrunc h (u x))))
        Ω volume ∧
      ∫ z in nonlocalComplement Ω, fracPLaplaceIntegrand p s u
          (fun x ↦ PDE.symmTrunc δ (γ * (u x - PDE.symmTrunc h (u x)))) z ∂(volume.prod volume) =
        ∫ x in Ω, f x * PDE.symmTrunc δ (γ * (u x - PDE.symmTrunc h (u x))) ∂volume) ∧
    Tendsto (fun h : ℝ ↦ ∫ z in nonlocalComplement Ω, fracPLaplaceIntegrand p s u
        (fun x ↦ PDE.symmTrunc δ (γ * (u x - PDE.symmTrunc h (u x)))) z ∂(volume.prod volume))
      atTop (𝓝 0) := by
  have hbound : ∀ h : ℝ, 0 ≤ h →
      MemWspZero p s Ω (fun x ↦ PDE.symmTrunc δ (γ * (u x - PDE.symmTrunc h (u x)))) ∧
      IntegrableOn (fracPLaplaceIntegrand p s u
        (fun x ↦ PDE.symmTrunc δ (γ * (u x - PDE.symmTrunc h (u x)))))
        (nonlocalComplement Ω) (volume.prod volume) ∧
      IntegrableOn (fun x ↦ f x * PDE.symmTrunc δ (γ * (u x - PDE.symmTrunc h (u x))))
        Ω volume ∧
      ∫ z in nonlocalComplement Ω, fracPLaplaceIntegrand p s u
          (fun x ↦ PDE.symmTrunc δ (γ * (u x - PDE.symmTrunc h (u x)))) z ∂(volume.prod volume) =
        ∫ x in Ω, f x * PDE.symmTrunc δ (γ * (u x - PDE.symmTrunc h (u x))) ∂volume :=
    fun h hh ↦ by
      obtain ⟨hS0, hS_mono, hS_lip, hS_hi, hS_lo, hS_trunc⟩ := symmTruncGap_props hδ hγ hh
      obtain ⟨h1, h2, h3⟩ := hu.integral_eq_comp_of_monotone hp hs0 hs1 hΩ hb hf hS_mono hS0 hS_lip
        (cLo := -δ) (cHi := δ) (R := h + δ / γ) (by linarith) hδ.le (by positivity)
        hS_hi hS_lo
      exact ⟨memWspZero_comp_symmTrunc (zero_le_one.trans hp.le)
        (hu.memWspZero_symmTrunc (k := h + δ / γ + 1) (by positivity)) hS0 hS_lip hS_trunc,
        h1, h2, h3⟩
  obtain ⟨hg_int, hg_tend⟩ := tendsto_setIntegral_indicator_lt_abs hf hu.aemeasurable
  refine ⟨hbound, tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa using (tendsto_const_nhds (x := δ)).mul hg_tend)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop (0 : ℝ)).mono fun h hh0 ↦ ?_))⟩
  obtain ⟨_, _, h2, heq⟩ := hbound h hh0; rw [sub_zero, Real.norm_eq_abs, heq]
  refine abs_integral_le_integral_abs.trans ((integral_mono h2.abs ((hg_int h).const_mul δ)
    fun x ↦ ?_).trans_eq (integral_const_mul _ _))
  rcases le_or_gt |u x| h with hx | hx
  · rw [PDE.symmTrunc_eq_self hx, sub_self, mul_zero, PDE.symmTrunc_zero_right hδ.le, mul_zero,
      abs_zero]
    exact mul_nonneg hδ.le (indicator_nonneg (fun _ _ ↦ abs_nonneg _) x)
  · rw [indicator_of_mem hx, abs_mul, mul_comm δ]
    exact mul_le_mul_of_nonneg_left (PDE.abs_symmTrunc_le hδ.le _) (abs_nonneg _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma fracPLaplaceIntegrand_comp_self_le {p s : ℝ} (hp : 1 < p) {g : ℝ → ℝ}
    (hg_mono : Monotone g) (hg_lip : LipschitzWith 1 g) (u : E → ℝ) (z : E × E) :
    fracPLaplaceIntegrand p s (fun x ↦ g (u x)) (fun x ↦ g (u x)) z ≤
      fracPLaplaceIntegrand p s u (fun x ↦ g (u x)) z := by
  rw [fracPLaplaceIntegrand_self_eq_rpow_div hp, fracPLaplaceIntegrand_eq_porosityPhi]
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
  have hpt : ∀ a b : ℝ, |g a - g b| ^ p ≤ PDE.porosityPhi (p - 1) (a - b) * (g a - g b) := by
    intro a b
    wlog hba : b ≤ a generalizing a b
    · simpa only [abs_sub_comm, show b - a = -(a - b) by ring,
        show g b - g a = -(g a - g b) by ring, abs_neg, PDE.porosityPhi_neg, neg_mul_neg] using
        this b a (le_of_not_ge hba)
    have h_nn : 0 ≤ g a - g b := sub_nonneg.mpr (hg_mono hba)
    have h_le : g a - g b ≤ a - b := by
      simpa [Real.dist_eq, abs_of_nonneg h_nn, abs_of_nonneg (sub_nonneg.mpr hba)] using
        hg_lip.dist_le_mul a b
    rw [abs_of_nonneg h_nn, PDE.porosityPhi_eq_rpow_of_nonneg (sub_pos.mpr hp) (sub_nonneg.mpr hba)]
    rcases h_nn.eq_or_lt with heq | hpos
    · rw [← heq, Real.zero_rpow (zero_lt_one.trans hp).ne', mul_zero]
    · calc (g a - g b) ^ p = (g a - g b) ^ (p - 1) * (g a - g b) := by
            rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
        _ ≤ (a - b) ^ (p - 1) * (g a - g b) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h_nn h_le (sub_pos.mpr hp).le) h_nn
  exact hpt (u z.1) (u z.2)

/-- **Uniform Truncation Energy Bound.** Every renormalized solution `u` on a bounded smooth
domain `Ω` (`1 < p`, `0 < s < 1`, `f ∈ L¹(Ω)`) satisfies `[T_k u]_{W^{s,p}}^p ≤ k ∫_Ω |f|` for
all `k > 0`. -/
theorem gagliardoSeminorm_rpow_symmTrunc_le_of_isRenormalizedFracPLaplaceSol [Nontrivial E]
    {p s : ℝ} (hp : 1 < p) (hs0 : 0 < s) (hs1 : s < 1) {Ω : Set E}
    (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω) {f u : E → ℝ}
    (hf : IntegrableOn f Ω volume) (hu : IsRenormalizedFracPLaplaceSol p s Ω f u)
    {k : ℝ} (hk : 0 < k) :
    (gagliardoSeminorm p s Set.univ (fun x ↦ PDE.symmTrunc k (u x))) ^ p ≤
      k * ∫ x in Ω, |f x| ∂volume := by
  have hlip : LipschitzWith 1 (PDE.symmTrunc k) := LipschitzWith.of_dist_le_mul fun a b ↦ by
    simpa [Real.dist_eq] using abs_symmTrunc_sub_le' k a b
  obtain ⟨hint_uv, hint_rhs, heq⟩ := hu.integral_eq_comp_of_monotone hp hs0 hs1 hΩ hb hf
    (PDE.symmTrunc_mono k) (PDE.symmTrunc_zero_right hk.le) hlip (cLo := -k) (cHi := k)
    (R := k) (by linarith) hk.le hk (fun _ ht ↦ PDE.symmTrunc_of_le hk.le ht)
    (fun _ ht ↦ PDE.symmTrunc_of_le_neg hk.le ht)
  let uT : E → ℝ := fun x ↦ PDE.symmTrunc k (u x); have huT := hu.memWspZero_symmTrunc hk
  have hmono_int : ∫ z in nonlocalComplement Ω, fracPLaplaceIntegrand p s uT uT z
      ∂(volume.prod volume) ≤ ∫ z in nonlocalComplement Ω, fracPLaplaceIntegrand p s u uT z
      ∂(volume.prod volume) :=
    integral_mono (integrable_fracPLaplaceIntegrand hp (memWspZero_aemeasurable huT)
      (memWspZero_aemeasurable huT) huT.memWsp_univ.gagliardoEnergy_ne_top
      huT.memWsp_univ.gagliardoEnergy_ne_top).integrableOn hint_uv
      (fracPLaplaceIntegrand_comp_self_le hp (PDE.symmTrunc_mono k) hlip u)
  calc (gagliardoSeminorm p s Set.univ uT) ^ p
      = ∫ z, fracPLaplaceIntegrand p s uT uT z ∂(volume.prod volume) :=
        (integral_fracPLaplaceIntegrand_self hp (memWspZero_aemeasurable huT)
          huT.memWsp_univ.gagliardoEnergy_ne_top).symm
    _ = ∫ z in nonlocalComplement Ω, fracPLaplaceIntegrand p s uT uT z ∂(volume.prod volume) :=
        (setIntegral_nonlocalComplement_fracPLaplaceIntegrand_eq_integral p s Ω uT
          huT.ae_eq_zero_compl).symm
    _ ≤ ∫ x in Ω, f x * uT x ∂volume := hmono_int.trans_eq heq
    _ ≤ ∫ x in Ω, k * |f x| ∂volume := integral_mono hint_rhs (hf.abs.const_mul k) fun x ↦
        (le_abs_self _).trans ((abs_mul _ _).le.trans ((mul_le_mul_of_nonneg_left
          (PDE.abs_symmTrunc_le hk.le _) (abs_nonneg _)).trans_eq (mul_comm _ _)))
    _ = k * ∫ x in Ω, |f x| ∂volume := integral_const_mul k _

/-- **Nonnegativity of Renormalized Solutions.** If `u` is a renormalized Dirichlet solution of
`(-Δ)_p^s u = f` on a bounded smooth domain `Ω ⊆ E` with `0 ≤ᵐ[volume.restrict Ω] f`, then
`0 ≤ᵐ[volume] u`. -/
theorem IsRenormalizedFracPLaplaceSol.ae_nonneg [Nontrivial E]
    {p s : ℝ} (hp : 1 < p) (hs0 : 0 < s) (hs1 : s < 1) {Ω : Set E}
    (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω) {f u : E → ℝ}
    (hf : IntegrableOn f Ω volume) (hf_nn : 0 ≤ᵐ[volume.restrict Ω] f)
    (hu : IsRenormalizedFracPLaplaceSol p s Ω f u) : 0 ≤ᵐ[volume] u := by
  let φ : ℝ → ℝ := fun t ↦ max (-1 : ℝ) (min 0 t)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ_mono : Monotone φ := fun a b hab ↦ max_le_max_left (-1) (min_le_min_left 0 hab)
  have hφ_lip : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun a b ↦ by
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, φ]
    rw [max_comm (-1), max_comm (-1) (min 0 b)]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [min_eq_neg_max_neg, min_eq_neg_max_neg, neg_sub_neg, abs_sub_comm]
    exact (abs_max_sub_max_le_abs _ _ _).trans (by rw [neg_sub_neg, abs_sub_comm])
  have hφ_hi : ∀ t : ℝ, 1 ≤ t → φ t = 0 := fun t ht ↦ by
    simp [φ, min_eq_left (zero_le_one.trans ht)]
  have hφ_lo : ∀ t : ℝ, t ≤ -1 → φ t = -1 := fun t ht ↦ by
    simp [φ, min_eq_right (ht.trans (by norm_num : (-1 : ℝ) ≤ 0)), max_eq_left ht]
  have hφ_np : ∀ t : ℝ, φ t ≤ 0 := fun t ↦ max_le (by norm_num) (min_le_left 0 t)
  have hφ_trunc : ∀ t : ℝ, φ t = φ (PDE.symmTrunc 2 t) := fun t ↦ by
    rcases le_or_gt |t| 2 with ht | ht
    · rw [PDE.symmTrunc_eq_self ht]
    · rcases le_or_gt 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0] at ht
        rw [PDE.symmTrunc_of_le (by norm_num) ht.le, hφ_hi t (by linarith), hφ_hi 2 (by norm_num)]
      · rw [abs_of_neg ht0] at ht
        rw [PDE.symmTrunc_of_le_neg (by norm_num) (by linarith), hφ_lo t (by linarith),
          hφ_lo (-2) (by norm_num)]
  let v : E → ℝ := fun x ↦ φ (u x)
  have hv : MemWspZero p s Ω v := memWspZero_comp_symmTrunc (zero_le_one.trans hp.le)
    (hu.memWspZero_symmTrunc (k := 2) (by norm_num)) hφ0 hφ_lip hφ_trunc
  obtain ⟨hint_uv, hint_fv, heq⟩ := hu.integral_eq_comp_of_monotone hp hs0 hs1 hΩ hb hf hφ_mono
    hφ0 hφ_lip (cLo := -1) (cHi := 0) (R := 1) (by norm_num) le_rfl zero_lt_one hφ_hi hφ_lo
  have h_semi_le : (gagliardoSeminorm p s Set.univ v) ^ p ≤ 0 := by
    calc (gagliardoSeminorm p s Set.univ v) ^ p
        = ∫ z, fracPLaplaceIntegrand p s v v z ∂(volume.prod volume) :=
          (integral_fracPLaplaceIntegrand_self hp (memWspZero_aemeasurable hv)
            hv.memWsp_univ.gagliardoEnergy_ne_top).symm
      _ = ∫ z in nonlocalComplement Ω, fracPLaplaceIntegrand p s v v z ∂(volume.prod volume) :=
          (setIntegral_nonlocalComplement_fracPLaplaceIntegrand_eq_integral p s Ω v
            hv.ae_eq_zero_compl).symm
      _ ≤ ∫ z in nonlocalComplement Ω, fracPLaplaceIntegrand p s u v z ∂(volume.prod volume) :=
          integral_mono (integrable_fracPLaplaceIntegrand hp (memWspZero_aemeasurable hv)
            (memWspZero_aemeasurable hv) hv.memWsp_univ.gagliardoEnergy_ne_top
            hv.memWsp_univ.gagliardoEnergy_ne_top).integrableOn hint_uv
            (fracPLaplaceIntegrand_comp_self_le hp hφ_mono hφ_lip u)
      _ = ∫ x in Ω, f x * v x ∂volume := heq
      _ ≤ 0 := (integral_mono_ae hint_fv integrableOn_zero (hf_nn.mono fun x hx ↦
          mul_nonpos_of_nonneg_of_nonpos hx (hφ_np (u x)))).trans_eq
          (integral_zero (G := ℝ) (μ := volume.restrict Ω))
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpoinc := integral_abs_rpow_le_gagliardoSeminorm_rpow_of_memWspZero hb hp.le hs0 hv
  have h_int_eq : ∫ x in Ω, |v x| ^ p ∂volume = 0 := le_antisymm
    (hpoinc.trans (mul_nonpos_of_nonneg_of_nonpos
      (Real.rpow_nonneg (fracPoincareConst_pos p s Ω).le p) h_semi_le))
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
  have hv_lp : MemLp v (ENNReal.ofReal p) volume := by simpa using hv.memWsp_univ.memLp
  have hv_int : Integrable (fun x : E ↦ |v x| ^ p) volume := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
      hv_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hv_on : ∀ᵐ x ∂volume.restrict Ω, v x = 0 := by
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      hv_int.integrableOn).mp h_int_eq
    exact hae0.mono fun x hx ↦ by_contra fun hne ↦
      (Real.rpow_pos_of_pos (abs_pos.mpr hne) p).ne' hx
  filter_upwards [ae_imp_of_ae_restrict hv_on, ae_imp_of_ae_restrict hv.ae_eq_zero_compl]
    with x h1 h2
  have hvx : v x = 0 := (Classical.em (x ∈ Ω)).elim h1 h2
  exact by_contra fun hlt ↦
    (max_lt (by norm_num) (min_lt_iff.mpr (Or.inr (not_le.mp hlt)))).ne hvx

end TruncationAndNonneg

end MeasureTheory
