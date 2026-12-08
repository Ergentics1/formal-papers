/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserZetaLog
public import TauCeti.Analysis.SpecialFunctions.Gamma.Log

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import TauCeti.Analysis.Contour.Argument.Rectangle.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Riemann–von Mangoldt Formula and Backlund Bounds for `N(T)`

This module establishes the explicit Riemann–von Mangoldt zero-counting formula and Backlund bounds
for `N(T) = #{ρ : 0 < Im ρ < T}` (counted with multiplicity) via the argument principle on the
symmetric rectangle `[-1, 2] × [-T, T]`, Stirling's approximation for `TauCeti.logGamma`, and
Jensen's formula applied to `G(z) = (ζ(z + i T) + ζ(z - i T)) / 2`.

## Main Results

* `Complex.zetaZeroCount` — number of nontrivial zeros of `riemannZeta` with `0 < Im ρ < T`.
* `Complex.riemannVonMangoldtMain` — main term `(T / (2π)) * log (T / (2π e)) + 7 / 8`.
* `Complex.backlundS` — argument-variation term `S(T)`.
* `Complex.abs_zetaZeroCount_sub_main_sub_backlundS_le` — `|N(T) - (main(T) + S(T))| ≤ 2 / T`
  for `T ≥ 9` avoiding zero ordinates.
* `Complex.abs_backlundS_lt_half_of_re_pos` — `|S(T)| < 1 / 2` whenever `Re ζ(σ + i T) > 0` on
  `[1 / 2, 2]`.
* `Complex.zetaZeroCount_eq_of_re_pos` — `N(T) = K` whenever `T ≥ 9`, `Re ζ(σ + i T) > 0` on
  `[1 / 2, 2]`, and `|main(T) - K| ≤ 1 / 2 - 2 / T`.
* `Complex.abs_zetaZeroCount_sub_main_le` — `|N(T) - main(T)| ≤ 5 * log T + 22` for all `T ≥ 10`.
-/

public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Interval

namespace Complex

/-! ### Zero Counting Function and Definitions -/

/-- Only finitely many nontrivial zeros have imaginary part in any bounded open interval. -/
theorem finite_zetaZeroIdx_im_mem_Ioo (a b : ℝ) :
    {i : ZetaZeroIdx | (zetaZeroVal i).im ∈ Set.Ioo a b}.Finite :=
  (finite_zetaZeroIdx_im_mem_Icc a b).subset fun _ hi ↦ ⟨hi.1.le, hi.2.le⟩

/-- Number of nontrivial zeros of `riemannZeta` (with multiplicity) with `0 < Im ρ < T`. -/
noncomputable def zetaZeroCount (T : ℝ) : ℕ :=
  (finite_zetaZeroIdx_im_mem_Ioo 0 T).toFinset.card

/-- Defining cardinality formula for `zetaZeroCount`. -/
theorem zetaZeroCount_eq_card (T : ℝ) :
    zetaZeroCount T = (finite_zetaZeroIdx_im_mem_Ioo 0 T).toFinset.card := by rfl

/-- For `T ≤ 0`, there are no zeros with `0 < Im ρ < T`. -/
@[simp] theorem zetaZeroCount_of_nonpos {T : ℝ} (hT : T ≤ 0) : zetaZeroCount T = 0 := by
  rw [zetaZeroCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Ioo] at hi
  linarith

/-- The zero-counting function `N(T)` is monotone in `T`. -/
theorem zetaZeroCount_mono : Monotone zetaZeroCount := by
  intro a b hab
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Ioo] at hi ⊢
  exact ⟨hi.1, hi.2.trans_le hab⟩

/-- Main term `(T / (2π)) * log (T / (2π e)) + 7 / 8` of the Riemann–von Mangoldt formula. -/
noncomputable def riemannVonMangoldtMain (T : ℝ) : ℝ :=
  (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8

/-- Explicit formula for `riemannVonMangoldtMain`. -/
theorem riemannVonMangoldtMain_eq (T : ℝ) :
    riemannVonMangoldtMain T =
      (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8 := by rfl

/-- Value of `riemannVonMangoldtMain` at `0`. -/
@[simp] theorem riemannVonMangoldtMain_zero : riemannVonMangoldtMain 0 = 7 / 8 := by
  simp [riemannVonMangoldtMain]

/-- Backlund's argument-variation term `S(T)` along the L-contour `2 → 2 + i T → 1/2 + i T`. -/
noncomputable def backlundS (T : ℝ) : ℝ :=
  (1 / Real.pi) *
    (I * (∫ t in (0 : ℝ)..T, logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) +
      ∫ σ in (2 : ℝ)..(1 / 2 : ℝ), logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im

/-! ### Helper Analyticity and Symmetry Lemmas -/

private lemma analyticAt_riemannZeta_of_ne_one {z : ℂ} (hz : z ≠ 1) :
    AnalyticAt ℂ riemannZeta z :=
  (DifferentiableOn.analyticOnNhd
    (fun _ hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt) isOpen_ne) z hz

private lemma continuousOn_logDeriv_riemannZeta_comp {g : ℝ → ℂ} {s : Set ℝ}
    (hg : Continuous g) (hne1 : ∀ x ∈ s, g x ≠ 1) (hnz : ∀ x ∈ s, riemannZeta (g x) ≠ 0) :
    ContinuousOn (fun x : ℝ ↦ logDeriv riemannZeta (g x)) s := by
  intro x hx
  have han := analyticAt_riemannZeta_of_ne_one (hne1 x hx)
  have hc : ContinuousAt (logDeriv riemannZeta) (g x) :=
    han.deriv.continuousAt.div han.continuousAt (hnz x hx)
  exact (hc.comp hg.continuousAt).continuousWithinAt

private lemma logDeriv_zetaEntireCompletion_one_sub (s : ℂ) :
    logDeriv TauCeti.LFunctions.zetaEntireCompletion (1 - s) =
      -logDeriv TauCeti.LFunctions.zetaEntireCompletion s := by
  have hcomp : HasDerivAt (fun z : ℂ ↦ TauCeti.LFunctions.zetaEntireCompletion (1 - z))
      (deriv TauCeti.LFunctions.zetaEntireCompletion (1 - s) * (-1)) s := by
    have h1 := (TauCeti.LFunctions.differentiable_zetaEntireCompletion (1 - s)).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ ↦ (1 : ℂ) - z) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (1 : ℂ)
    exact h1.comp s h2
  have heq : (fun z : ℂ ↦ TauCeti.LFunctions.zetaEntireCompletion (1 - z)) =
      TauCeti.LFunctions.zetaEntireCompletion :=
    funext TauCeti.LFunctions.zetaEntireCompletion_one_sub
  have hd : deriv TauCeti.LFunctions.zetaEntireCompletion s =
      -deriv TauCeti.LFunctions.zetaEntireCompletion (1 - s) := by
    have h := hcomp.deriv
    rw [heq] at h
    linear_combination h
  rw [logDeriv_apply, logDeriv_apply, TauCeti.LFunctions.zetaEntireCompletion_one_sub s, hd]
  ring

private lemma hasDerivAt_conj_of_conj_symm {f : ℂ → ℂ} {s : ℂ}
    (hf : DifferentiableAt ℂ f (starRingEnd ℂ s))
    (hsym : ∀ z : ℂ, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) :
    HasDerivAt f (starRingEnd ℂ (deriv f (starRingEnd ℂ s))) s := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h0 := hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt
  have hcomp := (Complex.continuous_conj.tendsto (deriv f (starRingEnd ℂ s))).comp h0
  have hmap : Tendsto (starRingEnd ℂ) (𝓝[≠] s) (𝓝[≠] (starRingEnd ℂ s)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_conj.tendsto s).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz h
    exact hz ((starRingEnd ℂ).injective h)
  refine (hcomp.comp hmap).congr fun z ↦ ?_
  simp only [Function.comp_apply, slope_def_field, hsym, ← map_sub, ← map_div₀,
    RingHomCompTriple.comp_apply, RingHom.id_apply]

private lemma logDeriv_zetaEntireCompletion_conj (s : ℂ) :
    logDeriv TauCeti.LFunctions.zetaEntireCompletion (starRingEnd ℂ s) =
      starRingEnd ℂ (logDeriv TauCeti.LFunctions.zetaEntireCompletion s) := by
  have hd : HasDerivAt TauCeti.LFunctions.zetaEntireCompletion
      (starRingEnd ℂ (deriv TauCeti.LFunctions.zetaEntireCompletion s)) (starRingEnd ℂ s) := by
    simpa using hasDerivAt_conj_of_conj_symm (s := starRingEnd ℂ s)
      (by simpa using TauCeti.LFunctions.differentiable_zetaEntireCompletion s)
      zetaEntireCompletion_conj
  rw [logDeriv_apply, logDeriv_apply, hd.deriv, zetaEntireCompletion_conj s, map_div₀]

private lemma zetaEntireCompletion_ne_zero_of_im_eq {T : ℝ}
    (havoid : ∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ T) {z : ℂ} (hz : z.im = T ∨ z.im = -T) :
    TauCeti.LFunctions.zetaEntireCompletion z ≠ 0 := by
  intro h0
  have hdiv : MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ z ≠ 0 :=
    (divisor_zetaEntireCompletion_ne_zero_iff z).mpr h0
  let ρ : ZetaZeroSupport := ⟨z, hdiv⟩
  let i : ZetaZeroIdx := ⟨ρ, ⟨0, zetaZeroMult_pos ρ⟩⟩
  have hval : zetaZeroVal i = z := zetaZeroVal_def i
  rcases hz with h | h
  · exact havoid i (by rw [hval, h])
  · exact havoid (zetaZeroConj i) (by rw [zetaZeroVal_zetaZeroConj, hval, conj_im, h, neg_neg])

/-! ### Argument Principle on `[-1, 2] × [-T, T]` -/

private lemma zetaZeroCount_eq_L_integral {T : ℝ} (hT : 0 < T)
    (havoid : ∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ T) :
    (zetaZeroCount T : ℝ) = (1 / Real.pi) *
      (I * (∫ t in (0 : ℝ)..T,
          logDeriv TauCeti.LFunctions.zetaEntireCompletion ((2 : ℂ) + (t : ℂ) * I)) +
        ∫ σ in (2 : ℝ)..(1 / 2 : ℝ),
          logDeriv TauCeti.LFunctions.zetaEntireCompletion ((σ : ℂ) + (T : ℂ) * I)).im := by
  classical
  let ξ := TauCeti.LFunctions.zetaEntireCompletion
  let z0 : ℂ := (-1 : ℂ) - (T : ℂ) * I
  let w0 : ℂ := (2 : ℂ) + (T : ℂ) * I
  have hz_re : z0.re = -1 := by simp [z0]
  have hz_im : z0.im = -T := by simp [z0]
  have hw_re : w0.re = 2 := by simp [w0]
  have hw_im : w0.im = T := by simp [w0]
  have hre : z0.re ≤ w0.re := by linarith
  have him : z0.im ≤ w0.im := by linarith
  let U : Set ℂ := Metric.ball 0 (T + 5)
  have hRU : Rectangle z0 w0 ⊆ U := by
    intro s hs
    simp only [U, Metric.mem_ball, dist_zero_right]
    rw [Rectangle, mem_reProdIm, uIcc_of_le hre, uIcc_of_le him, hz_re, hw_re, hz_im, hw_im] at hs
    have hsr : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1.1], hs.1.2⟩
    have hsi : |s.im| ≤ T := abs_le.mpr ⟨hs.2.1, hs.2.2⟩
    calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ ≤ 2 + T := add_le_add hsr hsi
      _ < T + 5 := by linarith
  let S : Finset ℂ := (finite_zetaZeroIdx_norm_le (T + 5)).toFinset.image zetaZeroVal
  have hzeros : ∀ x ∈ U, ξ x = 0 → x ∈ S := by
    intro x hxU hx0
    have hdiv : MeromorphicOn.divisor ξ Set.univ x ≠ 0 :=
      (divisor_zetaEntireCompletion_ne_zero_iff x).mpr hx0
    let ρ : ZetaZeroSupport := ⟨x, hdiv⟩
    let i : ZetaZeroIdx := ⟨ρ, ⟨0, zetaZeroMult_pos ρ⟩⟩
    have hi : i ∈ (finite_zetaZeroIdx_norm_le (T + 5)).toFinset := by
      rw [Finite.mem_toFinset, Set.mem_ofPred_eq, zetaZeroVal_def]
      exact (mem_ball_zero_iff.mp hxU).le
    exact Finset.mem_image.mpr ⟨i, hi, zetaZeroVal_def i⟩
  have hfr : ∀ x ∈ frontier (Rectangle z0 w0), ξ x ≠ 0 := by
    intro x hx
    rw [frontier_rectangle, hz_re, hw_re, hz_im, hw_im, mem_union, mem_reProdIm, mem_reProdIm] at hx
    rcases hx with ⟨_, himx⟩ | ⟨hrex, _⟩
    · simp only [mem_insert_iff, mem_singleton_iff] at himx
      exact zetaEntireCompletion_ne_zero_of_im_eq havoid himx.symm
    · simp only [mem_insert_iff, mem_singleton_iff] at hrex
      rcases hrex with h | h
      · exact zetaEntireCompletion_ne_zero_of_re_le_zero (by linarith)
      · exact zetaEntireCompletion_ne_zero_of_one_le_re (by linarith)
  have hξ_univ : AnalyticOnNhd ℂ ξ Set.univ := fun z _ ↦
    TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt z
  have harg := TauCeti.Contour.argumentPrinciple_rectBoundary_of_analyticOnNhd
    (f := ξ) (S := S) (U := U) hre him isOpen_ball hRU (hξ_univ.mono (subset_univ U)) hzeros hfr
  have hcount :
      (∑ s ∈ S with s ∈ Rectangle z0 w0, (analyticOrderNatAt ξ s : ℂ)) =
        (2 * (zetaZeroCount T : ℕ) : ℂ) := by
    let F_all := (finite_zetaZeroIdx_im_mem_Ioo (-T) T).toFinset
    let F_pos := (finite_zetaZeroIdx_im_mem_Ioo 0 T).toFinset
    let F_neg := (finite_zetaZeroIdx_im_mem_Ioo (-T) 0).toFinset
    have hdisj : Disjoint F_pos F_neg := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [F_pos, F_neg, Finite.mem_toFinset, Set.mem_ofPred_eq, mem_Ioo] at hi1 hi2
      linarith [hi1.1, hi2.2]
    have hunion : F_all = F_pos ∪ F_neg := by
      ext i
      simp only [F_all, F_pos, F_neg, Finset.mem_union, Finite.mem_toFinset, Set.mem_ofPred_eq,
        mem_Ioo]
      have hne0 := (zetaZeroVal_mem_criticalStrip i).2.2
      constructor
      · intro ⟨h1, h2⟩
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · exact Or.inr ⟨h1, hlt⟩
        · exact Or.inl ⟨hgt, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨by linarith, h2⟩
        · exact ⟨h1, by linarith⟩
    have hneg_card : F_neg.card = F_pos.card := by
      refine Finset.card_bij (fun i _ ↦ zetaZeroConj i) (fun i hi ↦ ?_)
        (fun i _ j _ hij ↦ zetaZeroConj.injective hij) (fun j hj ↦ ?_)
      · simp only [F_neg, F_pos, Finite.mem_toFinset, Set.mem_ofPred_eq, mem_Ioo,
          zetaZeroVal_zetaZeroConj, conj_im] at hi ⊢
        exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
      · refine ⟨zetaZeroConj.symm j, ?_, zetaZeroConj.apply_symm_apply j⟩
        have hval_symm : zetaZeroVal (zetaZeroConj.symm j) = starRingEnd ℂ (zetaZeroVal j) := by
          have h := zetaZeroVal_zetaZeroConj (zetaZeroConj.symm j)
          rw [zetaZeroConj.apply_symm_apply] at h
          have hc := congrArg (starRingEnd ℂ) h
          simpa using hc.symm
        simp only [F_neg, F_pos, Finite.mem_toFinset, Set.mem_ofPred_eq, mem_Ioo,
          hval_symm, conj_im] at hj ⊢
        exact ⟨by linarith [hj.2], by linarith [hj.1]⟩
    have hFall_card : F_all.card = 2 * zetaZeroCount T := by
      rw [hunion, Finset.card_union_of_disjoint hdisj, hneg_card, zetaZeroCount]
      ring
    let P : Finset ZetaZeroSupport := F_all.image Sigma.fst
    have hFall_eq : F_all = P.sigma (fun _ ↦ Finset.univ) := by
      ext ⟨ρ, k⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, and_true, P, Finset.mem_image]
      constructor
      · intro h; exact ⟨⟨ρ, k⟩, h, rfl⟩
      · rintro ⟨⟨ρ', k'⟩, h, rfl⟩
        simpa only [F_all, Finite.mem_toFinset, Set.mem_ofPred_eq, zetaZeroVal_def] using h
    have hFall_sum : F_all.card = ∑ ρ ∈ P, zetaZeroMult ρ := by
      rw [hFall_eq, Finset.card_sigma]
      exact Finset.sum_congr rfl fun ρ _ ↦ Finset.card_fin _
    have hfilt_eq : S.filter (fun s ↦ s ∈ Rectangle z0 w0) = P.image Subtype.val := by
      ext s
      simp only [Finset.mem_filter, S, Finset.mem_image, P, F_all, Finite.mem_toFinset,
        Set.mem_ofPred_eq, mem_Ioo]
      constructor
      · rintro ⟨⟨i, _, rfl⟩, hrect⟩
        have hnotfr : zetaZeroVal i ∉ frontier (Rectangle z0 w0) :=
          fun hf ↦ hfr _ hf (zetaEntireCompletion_zetaZeroVal i)
        have hioo := mem_Ioo_reProdIm_of_mem_rectangle hre him hrect hnotfr
        rw [mem_reProdIm, hz_im, hw_im] at hioo
        exact ⟨i.1, ⟨i, hioo.2, rfl⟩, (zetaZeroVal_def i).symm⟩
      · rintro ⟨ρ, ⟨i, hi, rfl⟩, rfl⟩
        have hstrip := zetaZeroVal_mem_criticalStrip i
        have hrect : zetaZeroVal i ∈ Rectangle z0 w0 := by
          rw [Rectangle, mem_reProdIm, uIcc_of_le hre, uIcc_of_le him, hz_re, hw_re, hz_im, hw_im]
          exact ⟨⟨by linarith [hstrip.1], by linarith [hstrip.2.1]⟩, ⟨hi.1.le, hi.2.le⟩⟩
        have hnorm : ‖zetaZeroVal i‖ ≤ T + 5 := (mem_ball_zero_iff.mp (hRU hrect)).le
        exact ⟨⟨i, hnorm, zetaZeroVal_def i⟩, by rwa [← zetaZeroVal_def i]⟩
    have hnat :
        (∑ s ∈ S with s ∈ Rectangle z0 w0, analyticOrderNatAt ξ s) = 2 * zetaZeroCount T := by
      rw [hfilt_eq, Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h), ← hFall_card, hFall_sum]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      have hdiv_eq :
          MeromorphicOn.divisor ξ Set.univ (ρ : ℂ) = (analyticOrderNatAt ξ (ρ : ℂ) : ℤ) := by
        have han := TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt (ρ : ℂ)
        rw [hξ_univ.meromorphicOn.divisor_apply (mem_univ _), han.meromorphicOrderAt_eq]
        have hne_top : analyticOrderAt ξ (ρ : ℂ) ≠ ⊤ :=
          hξ_univ.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 2)
            (mem_univ _) (by
              rw [(hξ_univ 2 (mem_univ _)).analyticOrderAt_eq_zero.mpr
                (zetaEntireCompletion_ne_zero_of_one_le_re (s := 2) (by norm_num))]
              simp)
        have hcast : (analyticOrderAt ξ (ρ : ℂ)).map (Nat.cast : ℕ → ℤ) =
            ((analyticOrderNatAt ξ (ρ : ℂ) : ℤ) : WithTop ℤ) := by
          rw [analyticOrderNatAt, ← ENat.natCast_toNat hne_top]; simp
        rw [hcast, WithTop.untop₀_coe]
      rw [zetaZeroMult_def, hdiv_eq, Int.toNat_natCast]
    exact_mod_cast hnat
  have hcont : ContinuousOn (logDeriv ξ) (frontier (Rectangle z0 w0)) := by
    intro s hs
    have hdiff := TauCeti.LFunctions.differentiable_zetaEntireCompletion s
    have hdiff' :=
      (TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt s).deriv.differentiableAt
    exact (hdiff'.continuousAt.div hdiff.continuousAt (hfr s hs)).continuousWithinAt
  have hsplit := Complex.integral_rectBoundary hcont
  rw [hz_re, hw_re, hz_im, hw_im] at hsplit
  rw [hsplit, hcount] at harg
  have hL_eq : -(I • ∫ y : ℝ in -T..T, logDeriv ξ ((-1 : ℝ) + y * I)) =
      I • ∫ y : ℝ in -T..T, logDeriv ξ ((2 : ℝ) + y * I) := by
    have hsub : (∫ y : ℝ in -T..T, logDeriv ξ ((-1 : ℝ) + y * I)) =
        -∫ y : ℝ in -T..T, logDeriv ξ ((2 : ℝ) + y * I) := by
      have h1 : (∫ y : ℝ in -T..T, logDeriv ξ ((-1 : ℝ) + y * I)) =
          ∫ y : ℝ in -T..T, -logDeriv ξ ((2 : ℝ) + ((-y : ℝ) : ℂ) * I) := by
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        have hpt : ((-1 : ℝ) : ℂ) + (y : ℂ) * I = 1 - (((2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) := by
          push_cast; ring
        rw [hpt, logDeriv_zetaEntireCompletion_one_sub]
      rw [h1, intervalIntegral.integral_neg,
        intervalIntegral.integral_comp_neg (f := fun y : ℝ ↦ logDeriv ξ ((2 : ℝ) + (y : ℂ) * I))]
      simp
    rw [hsub, smul_neg, neg_neg]
  have hB_eq : (∫ x : ℝ in (-1 : ℝ)..2, logDeriv ξ (x + ((-T : ℝ) : ℂ) * I)) =
      -(∫ x : ℝ in (-1 : ℝ)..2, logDeriv ξ (x + T * I)) := by
    have h1 : (∫ x : ℝ in (-1 : ℝ)..2, logDeriv ξ (x + ((-T : ℝ) : ℂ) * I)) =
        ∫ x : ℝ in (-1 : ℝ)..2, -logDeriv ξ (((1 - x : ℝ) : ℂ) + T * I) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hpt : (x : ℂ) + ((-T : ℝ) : ℂ) * I = 1 - (((1 - x : ℝ) : ℂ) + (T : ℂ) * I) := by
        push_cast; ring
      rw [hpt, logDeriv_zetaEntireCompletion_one_sub]
    rw [h1, intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ logDeriv ξ (x + T * I)) 1]
    norm_num
  have hcontR : ContinuousOn (fun y : ℝ ↦ logDeriv ξ ((2 : ℝ) + y * I)) (Icc (-T) T) := by
    refine hcont.comp (by fun_prop) fun y hy ↦ ?_
    rw [frontier_rectangle, hz_re, hw_re, hz_im, hw_im]
    exact Or.inr ⟨by simp, by simpa [uIcc_of_le (by linarith : -T ≤ T)] using hy⟩
  have hR_split : I • (∫ y : ℝ in -T..T, logDeriv ξ ((2 : ℝ) + y * I)) =
      2 * I * ((I * ∫ y : ℝ in (0 : ℝ)..T, logDeriv ξ ((2 : ℝ) + y * I)).im : ℂ) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := -T) (b := 0)
      (c := T)
      (hcontR.mono (uIcc_subset_Icc ⟨le_rfl, by linarith⟩ ⟨by linarith,
          by linarith⟩)).intervalIntegrable
      (hcontR.mono (uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith,
          le_rfl⟩)).intervalIntegrable
    rw [← hadd]
    have hneg_part : (∫ y : ℝ in -T..0, logDeriv ξ ((2 : ℝ) + y * I)) =
        starRingEnd ℂ (∫ y : ℝ in (0 : ℝ)..T, logDeriv ξ ((2 : ℝ) + y * I)) := by
      have h1 : (∫ y : ℝ in -T..0, logDeriv ξ ((2 : ℝ) + y * I)) =
          ∫ y : ℝ in (0 : ℝ)..T, logDeriv ξ ((2 : ℝ) + ((-y : ℝ) : ℂ) * I) := by
        rw [intervalIntegral.integral_comp_neg
          (f := fun y : ℝ ↦ logDeriv ξ ((2 : ℝ) + (y : ℂ) * I))]
        simp
      have h2 : (∫ y : ℝ in (0 : ℝ)..T, logDeriv ξ ((2 : ℝ) + ((-y : ℝ) : ℂ) * I)) =
          ∫ y : ℝ in (0 : ℝ)..T,
            Complex.conjLIE.toLinearIsometry (logDeriv ξ ((2 : ℝ) + (y : ℂ) * I)) := by
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        have hpt : ((2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I =
            starRingEnd ℂ (((2 : ℝ) : ℂ) + (y : ℂ) * I) := by
          apply Complex.ext <;> simp
        rw [hpt, logDeriv_zetaEntireCompletion_conj]
        rfl
      have h3 := Complex.conjLIE.toLinearIsometry.intervalIntegral_comp_comm (μ := volume)
        (f := fun y : ℝ ↦ logDeriv ξ ((2 : ℝ) + (y : ℂ) * I)) (a := (0 : ℝ)) (b := T)
      exact h1.trans (h2.trans h3)
    rw [hneg_part, smul_eq_mul]
    set J := ∫ y : ℝ in (0 : ℝ)..T, logDeriv ξ ((2 : ℝ) + y * I)
    apply Complex.ext
    · simp [J]
    · simp [J]; ring
  have hcontT : ContinuousOn (fun x : ℝ ↦ logDeriv ξ (x + T * I)) (Icc (-1) 2) := by
    refine hcont.comp (by fun_prop) fun x hx ↦ ?_
    rw [frontier_rectangle, hz_re, hw_re, hz_im, hw_im]
    exact Or.inl ⟨by simpa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 2)] using hx, by simp⟩
  have hT_split : -(∫ x : ℝ in (-1 : ℝ)..2, logDeriv ξ (x + T * I)) =
      2 * I * ((∫ x : ℝ in (2 : ℝ)..(1 / 2 : ℝ), logDeriv ξ (x + T * I)).im : ℂ) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := -1)
      (b := (1 / 2 : ℝ)) (c := 2)
      (hcontT.mono (uIcc_subset_Icc (by norm_num) (by norm_num))).intervalIntegrable
      (hcontT.mono (uIcc_subset_Icc (by norm_num) (by norm_num))).intervalIntegrable
    rw [← hadd]
    have hleft_part : (∫ x : ℝ in (-1 : ℝ)..(1 / 2 : ℝ), logDeriv ξ (x + T * I)) =
        starRingEnd ℂ (∫ x : ℝ in (2 : ℝ)..(1 / 2 : ℝ), logDeriv ξ (x + T * I)) := by
      have h1 : (∫ x : ℝ in (-1 : ℝ)..(1 / 2 : ℝ), logDeriv ξ (x + T * I)) =
          -(∫ x : ℝ in (1 / 2 : ℝ)..2, starRingEnd ℂ (logDeriv ξ (x + T * I))) := by
        have hsub := intervalIntegral.integral_comp_sub_left
          (fun x : ℝ ↦ starRingEnd ℂ (logDeriv ξ (x + T * I))) 1 (a := -1) (b := 1 / 2)
        norm_num at hsub
        rw [← hsub, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have hpt : (x : ℂ) + (T : ℂ) * I =
            1 - starRingEnd ℂ (((1 - x : ℝ) : ℂ) + (T : ℂ) * I) := by
          apply Complex.ext <;> simp
        rw [hpt, logDeriv_zetaEntireCompletion_one_sub, logDeriv_zetaEntireCompletion_conj]
        simp [ξ]
      have h2 := Complex.conjLIE.toLinearIsometry.intervalIntegral_comp_comm (μ := volume)
        (f := fun x : ℝ ↦ logDeriv ξ ((x : ℂ) + (T : ℂ) * I)) (a := (1 / 2 : ℝ)) (b := 2)
      have h2' : (∫ x : ℝ in (1 / 2 : ℝ)..2, starRingEnd ℂ (logDeriv ξ (x + T * I))) =
          starRingEnd ℂ (∫ x : ℝ in (1 / 2 : ℝ)..2, logDeriv ξ (x + T * I)) := h2
      rw [h1, h2', intervalIntegral.integral_symm 2 (1 / 2), map_neg, neg_neg]
    have hright_part : (∫ x : ℝ in (1 / 2 : ℝ)..2, logDeriv ξ (x + T * I)) =
        -(∫ x : ℝ in (2 : ℝ)..(1 / 2 : ℝ), logDeriv ξ (x + T * I)) :=
      intervalIntegral.integral_symm 2 (1 / 2)
    rw [hleft_part, hright_part]
    set K := ∫ x : ℝ in (2 : ℝ)..(1 / 2 : ℝ), logDeriv ξ (x + T * I)
    apply Complex.ext
    · simp [K]
    · simp [K]; ring
  have hcomb :
      4 * I * (((I * (∫ y : ℝ in (0 : ℝ)..T, logDeriv ξ ((2 : ℝ) + y * I))) +
          ∫ x : ℝ in (2 : ℝ)..(1 / 2 : ℝ), logDeriv ξ (x + T * I)).im : ℂ) =
        2 * (Real.pi : ℂ) * I * (2 * (zetaZeroCount T : ℕ) : ℂ) := by
    have hstep :
        (∫ x : ℝ in (-1 : ℝ)..2, logDeriv ξ (x + ((-T : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in (-1 : ℝ)..2, logDeriv ξ (x + T * I)) +
          I • (∫ y : ℝ in -T..T, logDeriv ξ ((2 : ℝ) + y * I)) -
          I • (∫ y : ℝ in -T..T, logDeriv ξ ((-1 : ℝ) + y * I)) =
        4 * I * (((I * (∫ y : ℝ in (0 : ℝ)..T, logDeriv ξ ((2 : ℝ) + y * I))) +
          ∫ x : ℝ in (2 : ℝ)..(1 / 2 : ℝ), logDeriv ξ (x + T * I)).im : ℂ) := by
      rw [Complex.add_im, Complex.ofReal_add]
      linear_combination hB_eq + hL_eq + 2 * hR_split + 2 * hT_split
    rw [← hstep]
    simpa [ξ] using harg
  have h4I : (4 : ℂ) * I ≠ 0 := by simp
  have hdiv : (((I * (∫ y : ℝ in (0 : ℝ)..T, logDeriv ξ ((2 : ℝ) + y * I))) +
      ∫ x : ℝ in (2 : ℝ)..(1 / 2 : ℝ), logDeriv ξ (x + T * I)).im : ℂ) =
      ((Real.pi * (zetaZeroCount T : ℝ) : ℝ) : ℂ) := by
    apply mul_left_cancel₀ h4I
    push_cast
    linear_combination hcomb
  have hreal := Complex.ofReal_injective hdiv
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hfin : (zetaZeroCount T : ℝ) = (1 / Real.pi) *
      ((I * (∫ y : ℝ in (0 : ℝ)..T, logDeriv ξ ((2 : ℝ) + y * I))) +
        ∫ x : ℝ in (2 : ℝ)..(1 / 2 : ℝ), logDeriv ξ (x + T * I)).im := by
    rw [hreal]
    field_simp
  simpa [ξ] using hfin

/-! ### Splitting the L-Integral and Stirling Approximation for `logGamma` -/

private lemma logDeriv_zetaEntireCompletion_eq_sum {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    logDeriv TauCeti.LFunctions.zetaEntireCompletion s =
      s⁻¹ + (s - 1)⁻¹ - (Real.log Real.pi : ℂ) / 2 + digamma (s / 2) / 2 +
        logDeriv riemannZeta s := by
  have hnp : ∀ n : ℕ, s ≠ -(2 * n) := fun n hn ↦ by
    have h := congrArg Complex.re hn
    simp only [neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero] at h
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hhad := neg_logDeriv_riemannZeta_eq_hadamard hnp hs1 hζ
  have hξ : TauCeti.LFunctions.zetaEntireCompletion s ≠ 0 :=
    (zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hs hs1).not.mpr hζ
  have hsum := logDeriv_zetaEntireCompletion_eq_half_tsum hξ
  linear_combination hsum + hhad

private lemma arg_half_add_arg_neg_half {T : ℝ} (hT : 0 < T) :
    ((1 / 2 : ℂ) + (T : ℂ) * I).arg + (-(1 / 2 : ℂ) + (T : ℂ) * I).arg = Real.pi := by
  set z : ℂ := (1 / 2 : ℂ) + (T : ℂ) * I
  have hz_im : 0 < z.im := by simp [z, hT]
  have hconj_im : (starRingEnd ℂ z).im < 0 := by simp [z, hT]
  have harg_ne_pi : z.arg ≠ Real.pi := fun h ↦ by
    have := (Complex.arg_eq_pi_iff.mp h).2; linarith
  have hneg_conj : -starRingEnd ℂ z = -(1 / 2 : ℂ) + (T : ℂ) * I := by
    apply Complex.ext <;> simp [z]
  rw [← hneg_conj, Complex.arg_neg_eq_arg_add_pi_of_im_neg hconj_im, Complex.arg_conj]
  simp only [harg_ne_pi, ↓reduceIte]
  ring

/-- Explicit Stirling bound for `Im(logGamma(1/4 + i T / 2))` for `T ≥ 9`. -/
theorem abs_im_logGamma_sub_main_le {T : ℝ} (hT : 9 ≤ T) :
    |(TauCeti.logGamma ((1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I)).im -
        ((T / 2) * Real.log (T / 2) - T / 2 - Real.pi / 8)| ≤ 5 / T := by
  set w : ℂ := (1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I
  have hw_re : w.re = 1 / 4 := by simp [w]
  have hw_im : w.im = T / 2 := by simp [w]
  have hw_ne0 : w ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp [hw_im] at this; linarith
  have hw_arg_le : |w.arg| ≤ Real.pi - Real.pi / 2 := by
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
    exact Complex.abs_arg_le_pi_div_two_iff.mpr (by rw [hw_re]; norm_num)
  have hst := TauCeti.norm_logGamma_sub_stirling_le (s := w) (δ := Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos]) hw_arg_le hw_ne0
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
  have hE_im : |(TauCeti.logGamma w).im -
      ((T / 2) * Real.log ‖w‖ - (1 / 4) * w.arg - T / 2)| ≤ 2 / ‖w‖ := by
    refine le_trans (le_of_eq ?_) ((Complex.abs_im_le_norm _).trans hst)
    congr 1
    simp only [sub_im, add_im, mul_im, Complex.log_re, Complex.log_im, ofReal_im, add_zero,
      sub_re, one_div, inv_re, re_ofNat, normSq_ofNat, inv_im, im_ofNat, neg_zero,
      zero_div, sub_zero, hw_re, hw_im]
    ring
  have hw_norm_ge : T / 2 ≤ ‖w‖ := by
    calc T / 2 = |w.im| := by rw [hw_im, abs_of_pos (by linarith)]
      _ ≤ ‖w‖ := Complex.abs_im_le_norm w
  have hw_norm_pos : 0 < ‖w‖ := by linarith
  have hE_bd : 2 / ‖w‖ ≤ 4 / T := by
    rw [div_le_div_iff₀ hw_norm_pos (by linarith)]; linarith
  have hlog_ge : 0 ≤ Real.log ‖w‖ - Real.log (T / 2) :=
    sub_nonneg.mpr (Real.log_le_log (by linarith) hw_norm_ge)
  have hlog_le : Real.log ‖w‖ - Real.log (T / 2) ≤ 1 / (8 * T ^ 2) := by
    have hsq : ‖w‖ ^ 2 = (1 / 4 : ℝ) ^ 2 + (T / 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hw_re, hw_im]; ring
    have hdiv : ‖w‖ ^ 2 / (T / 2) ^ 2 = 1 + 1 / (4 * T ^ 2) := by
      rw [hsq]; field_simp; ring
    have hlog_sq : Real.log (‖w‖ ^ 2 / (T / 2) ^ 2) ≤ 1 / (4 * T ^ 2) := by
      rw [hdiv]
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (4 * T ^ 2))]
    have hlog_exp : Real.log (‖w‖ ^ 2 / (T / 2) ^ 2) = 2 * (Real.log ‖w‖ - Real.log (T / 2)) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    have hhalf : 1 / (4 * T ^ 2) = 2 * (1 / (8 * T ^ 2)) := by ring
    linarith
  have hterm1 : |(T / 2) * (Real.log ‖w‖ - Real.log (T / 2))| ≤ 1 / (16 * T) := by
    rw [abs_of_nonneg (mul_nonneg (by linarith) hlog_ge)]
    calc (T / 2) * (Real.log ‖w‖ - Real.log (T / 2))
        ≤ (T / 2) * (1 / (8 * T ^ 2)) := mul_le_mul_of_nonneg_left hlog_le (by linarith)
      _ = 1 / (16 * T) := by field_simp; ring
  have harg_pos : 0 < w.arg := by
    have hnn : 0 ≤ w.arg := not_lt.mp (fun h ↦ by
      have := Complex.arg_neg_iff.mp h; linarith [hw_im])
    have hne : w.arg ≠ 0 := fun h ↦ by
      have := (Complex.arg_eq_zero_iff.mp h).2; linarith [hw_im]
    exact lt_of_le_of_ne hnn hne.symm
  have harg_lt : w.arg < Real.pi / 2 :=
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [hw_re]; norm_num)))).2
  set θ : ℝ := Real.pi / 2 - w.arg
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith
  have hθ_lt : θ < Real.pi / 2 := by dsimp [θ]; linarith
  have htan : Real.tan θ = 1 / (2 * T) := by
    rw [Real.tan_eq_sin_div_cos]
    dsimp [θ]
    rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, Complex.cos_arg hw_ne0, Complex.sin_arg,
      hw_re, hw_im]
    field_simp; ring
  have hθ_le : θ ≤ 1 / (2 * T) := by
    have hlt_tan : θ ≤ Real.tan θ := Real.le_tan hθ_pos.le hθ_lt
    linarith
  have hterm2 : |(1 / 4 : ℝ) * (Real.pi / 2 - w.arg)| ≤ 1 / (8 * T) := by
    rw [abs_of_nonneg (by dsimp [θ] at hθ_pos; linarith)]
    dsimp [θ] at hθ_le
    have h4 : (1 / 4 : ℝ) * (1 / (2 * T)) = 1 / (8 * T) := by ring
    linarith
  set a1 : ℝ := (TauCeti.logGamma w).im - ((T / 2) * Real.log ‖w‖ - (1 / 4) * w.arg - T / 2)
  set a2 : ℝ := (T / 2) * (Real.log ‖w‖ - Real.log (T / 2))
  set a3 : ℝ := (1 / 4) * (Real.pi / 2 - w.arg)
  have hdiff_id : (TauCeti.logGamma w).im - ((T / 2) * Real.log (T / 2) - T / 2 - Real.pi / 8) =
      a1 + a2 + a3 := by simp only [a1, a2, a3]; ring
  rw [hdiff_id]
  have htri : |a1 + a2 + a3| ≤ |a1| + |a2| + |a3| :=
    (abs_add_le (a1 + a2) a3).trans (add_le_add (abs_add_le a1 a2) le_rfl)
  have hsum_le : 4 / T + 1 / (16 * T) + 1 / (8 * T) ≤ 5 / T := by
    rw [show 4 / T + 1 / (16 * T) + 1 / (8 * T) = (67 / 16 : ℝ) / T by ring]
    exact div_le_div_of_nonneg_right (by norm_num : (67 / 16 : ℝ) ≤ 5) (by linarith)
  linarith

private lemma ftc_vertical_log {a b : ℝ} {f : ℂ → ℂ} {c : ℝ}
    (hf : ∀ t ∈ uIcc a b,
      HasDerivAt f (deriv f ((c : ℂ) + (t : ℂ) * I)) ((c : ℂ) + (t : ℂ) * I))
    (hslit : ∀ t ∈ uIcc a b, f ((c : ℂ) + (t : ℂ) * I) ∈ slitPlane)
    (hcont : ContinuousOn (fun t : ℝ ↦ logDeriv f ((c : ℂ) + (t : ℂ) * I)) (uIcc a b)) :
    I * (∫ t in a..b, logDeriv f ((c : ℂ) + (t : ℂ) * I)) =
      Complex.log (f ((c : ℂ) + (b : ℂ) * I)) - Complex.log (f ((c : ℂ) + (a : ℂ) * I)) := by
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun y : ℝ ↦ Complex.log (f ((c : ℂ) + (y : ℂ) * I)))
        (I * logDeriv f ((c : ℂ) + (t : ℂ) * I)) t := by
    intro t ht
    have hline : HasDerivAt (fun w : ℂ ↦ (c : ℂ) + w * I) I (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add (c : ℂ)
    have hcomp : HasDerivAt (fun y : ℝ ↦ f ((c : ℂ) + (y : ℂ) * I))
        (deriv f ((c : ℂ) + (t : ℂ) * I) * I) t :=
      ((hf t ht).comp (t : ℂ) hline).comp_ofReal
    have hlog := hcomp.clog_real (hslit t ht)
    rw [show deriv f ((c : ℂ) + (t : ℂ) * I) * I / f ((c : ℂ) + (t : ℂ) * I) =
        I * logDeriv f ((c : ℂ) + (t : ℂ) * I) by rw [logDeriv_apply]; ring] at hlog
    exact hlog
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuousOn_const.mul hcont).intervalIntegrable)

private lemma ftc_horizontal_log {a b : ℝ} {f : ℂ → ℂ} {T : ℝ}
    (hf : ∀ σ ∈ uIcc a b,
      HasDerivAt f (deriv f ((σ : ℂ) + (T : ℂ) * I)) ((σ : ℂ) + (T : ℂ) * I))
    (hslit : ∀ σ ∈ uIcc a b, f ((σ : ℂ) + (T : ℂ) * I) ∈ slitPlane)
    (hcont : ContinuousOn (fun σ : ℝ ↦ logDeriv f ((σ : ℂ) + (T : ℂ) * I)) (uIcc a b)) :
    ∫ σ in a..b, logDeriv f ((σ : ℂ) + (T : ℂ) * I) =
      Complex.log (f ((b : ℂ) + (T : ℂ) * I)) - Complex.log (f ((a : ℂ) + (T : ℂ) * I)) := by
  have hderiv : ∀ σ ∈ uIcc a b,
      HasDerivAt (fun x : ℝ ↦ Complex.log (f ((x : ℂ) + (T : ℂ) * I)))
        (logDeriv f ((σ : ℂ) + (T : ℂ) * I)) σ := by
    intro σ hσ
    have hline : HasDerivAt (fun w : ℂ ↦ w + (T : ℂ) * I) 1 (σ : ℂ) := by
      simpa using (hasDerivAt_id (σ : ℂ)).add_const ((T : ℂ) * I)
    have hcomp : HasDerivAt (fun x : ℝ ↦ f ((x : ℂ) + (T : ℂ) * I))
        (deriv f ((σ : ℂ) + (T : ℂ) * I) * 1) σ :=
      ((hf σ hσ).comp (σ : ℂ) hline).comp_ofReal
    have hlog := hcomp.clog_real (hslit σ hσ)
    have hld : deriv f ((σ : ℂ) + (T : ℂ) * I) * 1 / f ((σ : ℂ) + (T : ℂ) * I) =
        logDeriv f ((σ : ℂ) + (T : ℂ) * I) := by rw [logDeriv_apply, mul_one]
    rw [hld] at hlog
    exact hlog
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

/-- Explicit Riemann–von Mangoldt formula with Stirling remainder `≤ 2 / T` for `T ≥ 9` avoiding
all zero ordinates. -/
theorem abs_zetaZeroCount_sub_main_sub_backlundS_le {T : ℝ} (hT : 9 ≤ T)
    (havoid : ∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ T) :
    |(zetaZeroCount T : ℝ) - (riemannVonMangoldtMain T + backlundS T)| ≤ 2 / T := by
  have hT_pos : 0 < T := by linarith
  have hN := zetaZeroCount_eq_L_integral hT_pos havoid
  let ξ := TauCeti.LFunctions.zetaEntireCompletion
  have hζ_V : ∀ t ∈ uIcc (0 : ℝ) T, riemannZeta ((2 : ℂ) + (t : ℂ) * I) ≠ 0 := fun t _ h0 ↦ by
    have hre := re_riemannZeta_ge_one_third (s := (2 : ℂ) + (t : ℂ) * I) (by simp)
    rw [h0, zero_re] at hre; linarith
  have hζ_H : ∀ σ ∈ uIcc (2 : ℝ) (1 / 2 : ℝ), riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0 := by
    intro σ hσ h0
    rw [uIcc_comm, uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hσ
    have hre : 0 < ((σ : ℂ) + (T : ℂ) * I).re := by simp; linarith [hσ.1]
    have hne1 : (σ : ℂ) + (T : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    exact zetaEntireCompletion_ne_zero_of_im_eq havoid (Or.inl (by simp))
      ((zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hre hne1).mpr h0)
  have hV_eq : ∀ t ∈ uIcc (0 : ℝ) T,
      logDeriv ξ ((2 : ℂ) + (t : ℂ) * I) =
        (((2 : ℂ) + (t : ℂ) * I)⁻¹ + ((2 : ℂ) + (t : ℂ) * I - 1)⁻¹ -
          (Real.log Real.pi : ℂ) / 2 + digamma (((2 : ℂ) + (t : ℂ) * I) / 2) / 2) +
          logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I) := fun t ht ↦
    logDeriv_zetaEntireCompletion_eq_sum (by simp)
      (fun h ↦ by have := congrArg Complex.re h; simp at this) (hζ_V t ht)
  have hH_eq : ∀ σ ∈ uIcc (2 : ℝ) (1 / 2 : ℝ),
      logDeriv ξ ((σ : ℂ) + (T : ℂ) * I) =
        (((σ : ℂ) + (T : ℂ) * I)⁻¹ + ((σ : ℂ) + (T : ℂ) * I - 1)⁻¹ -
          (Real.log Real.pi : ℂ) / 2 + digamma (((σ : ℂ) + (T : ℂ) * I) / 2) / 2) +
          logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) := by
    intro σ hσ
    have hσ' : σ ∈ Icc (1 / 2 : ℝ) 2 := by
      rwa [uIcc_comm, uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hσ
    exact logDeriv_zetaEntireCompletion_eq_sum (by simp; linarith [hσ'.1])
      (fun h ↦ by have := congrArg Complex.im h; simp at this; linarith) (hζ_H σ hσ)
  have hcont_V_id : ContinuousOn (fun t : ℝ ↦ ((2 : ℂ) + (t : ℂ) * I)⁻¹) (uIcc 0 T) :=
    ContinuousOn.inv₀ (by fun_prop) fun t _ h ↦ by have := congrArg Complex.re h; simp at this
  have hcont_V_id1 : ContinuousOn (fun t : ℝ ↦ ((2 : ℂ) + (t : ℂ) * I - 1)⁻¹) (uIcc 0 T) :=
    ContinuousOn.inv₀ (by fun_prop) fun t _ h ↦ by
      have := congrArg Complex.re h; simp at this; norm_num at this
  have hcont_V_dig : ContinuousOn (fun t : ℝ ↦ digamma (((2 : ℂ) + (t : ℂ) * I) / 2) / 2)
      (uIcc 0 T) := by
    refine ((TauCeti.analyticOnNhd_logGamma.deriv.continuousOn.comp
      (f := fun t : ℝ ↦ ((2 : ℂ) + (t : ℂ) * I) / 2) (by fun_prop)
      fun t _ ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))).div_const 2).congr fun t _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [TauCeti.deriv_logGamma (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))]
  have hcont_V_ζ : ContinuousOn (fun t : ℝ ↦ logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I))
      (uIcc 0 T) :=
    continuousOn_logDeriv_riemannZeta_comp (by fun_prop)
      (fun t _ h ↦ by have := congrArg Complex.re h; simp at this) hζ_V
  have hcont_H_id : ContinuousOn (fun σ : ℝ ↦ ((σ : ℂ) + (T : ℂ) * I)⁻¹) (uIcc 2 (1 / 2)) :=
    ContinuousOn.inv₀ (by fun_prop) fun σ _ h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
  have hcont_H_id1 : ContinuousOn (fun σ : ℝ ↦ ((σ : ℂ) + (T : ℂ) * I - 1)⁻¹) (uIcc 2 (1 / 2)) :=
    ContinuousOn.inv₀ (by fun_prop) fun σ _ h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
  have hcont_H_dig : ContinuousOn (fun σ : ℝ ↦ digamma (((σ : ℂ) + (T : ℂ) * I) / 2) / 2)
      (uIcc 2 (1 / 2)) := by
    refine ((TauCeti.analyticOnNhd_logGamma.deriv.continuousOn.comp
      (f := fun σ : ℝ ↦ ((σ : ℂ) + (T : ℂ) * I) / 2) (by fun_prop)
      fun σ _ ↦ Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))).div_const 2).congr
      fun σ _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [TauCeti.deriv_logGamma (Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith)))]
  have hcont_H_ζ : ContinuousOn (fun σ : ℝ ↦ logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I))
      (uIcc 2 (1 / 2)) :=
    continuousOn_logDeriv_riemannZeta_comp (by fun_prop)
      (fun σ _ h ↦ by have := congrArg Complex.im h; simp at this; linarith) hζ_H
  have hint_s :
      I * (∫ t in (0 : ℝ)..T, ((2 : ℂ) + (t : ℂ) * I)⁻¹) +
        ∫ σ in (2 : ℝ)..(1 / 2 : ℝ), ((σ : ℂ) + (T : ℂ) * I)⁻¹ =
      Complex.log ((1 / 2 : ℂ) + (T : ℂ) * I) - Complex.log (2 : ℂ) := by
    have hld : ∀ z : ℂ, logDeriv id z = z⁻¹ := fun z ↦ by
      rw [logDeriv_apply, deriv_id, id_eq, one_div]
    have hV := ftc_vertical_log (a := 0) (b := T) (f := id) (c := 2)
      (fun t _ ↦ by simpa using hasDerivAt_id ((2 : ℂ) + (t : ℂ) * I))
      (fun t _ ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))
      (by simpa [hld] using hcont_V_id)
    have hH := ftc_horizontal_log (a := 2) (b := 1 / 2) (f := id) (T := T)
      (fun σ _ ↦ by simpa using hasDerivAt_id ((σ : ℂ) + (T : ℂ) * I))
      (fun σ _ ↦ Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith)))
      (by simpa [hld] using hcont_H_id)
    simp only [hld, id_eq, ofReal_zero, zero_mul, add_zero, ofReal_ofNat,
      ofReal_div, ofReal_one] at hV hH
    linear_combination hV + hH
  have hint_s1 :
      I * (∫ t in (0 : ℝ)..T, ((2 : ℂ) + (t : ℂ) * I - 1)⁻¹) +
        ∫ σ in (2 : ℝ)..(1 / 2 : ℝ), ((σ : ℂ) + (T : ℂ) * I - 1)⁻¹ =
      Complex.log (-(1 / 2 : ℂ) + (T : ℂ) * I) - Complex.log (1 : ℂ) := by
    have hld : ∀ z : ℂ, logDeriv (fun w : ℂ ↦ w - 1) z = (z - 1)⁻¹ := fun z ↦ by
      rw [logDeriv_apply, deriv_sub_const, deriv_id'', one_div]
    have hder : ∀ z : ℂ, HasDerivAt (fun w : ℂ ↦ w - 1) (deriv (fun w : ℂ ↦ w - 1) z) z :=
      fun z ↦ by
        rw [deriv_sub_const, deriv_id'']
        exact (hasDerivAt_id z).sub_const 1
    have hV := ftc_vertical_log (a := 0) (b := T) (f := fun w ↦ w - 1) (c := 2)
      (fun t _ ↦ hder _)
      (fun t _ ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))
      (by simpa [hld] using hcont_V_id1)
    have hH := ftc_horizontal_log (a := 2) (b := 1 / 2) (f := fun w ↦ w - 1) (T := T)
      (fun σ _ ↦ hder _)
      (fun σ _ ↦ Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith)))
      (by simpa [hld] using hcont_H_id1)
    simp only [hld, ofReal_zero, zero_mul, add_zero, ofReal_ofNat, ofReal_div, ofReal_one] at hV hH
    rw [show (2 : ℂ) - 1 = 1 by norm_num] at hV
    rw [show (1 / 2 : ℂ) + (T : ℂ) * I - 1 = -(1 / 2 : ℂ) + (T : ℂ) * I by ring] at hH
    linear_combination hV + hH
  have hint_pi :
      (I * (∫ _t in (0 : ℝ)..T, (Real.log Real.pi : ℂ) / 2) +
        ∫ _σ in (2 : ℝ)..(1 / 2 : ℝ), (Real.log Real.pi : ℂ) / 2).im =
      (T / 2) * Real.log Real.pi := by
    simp only [intervalIntegral.integral_const]
    simp [sub_zero]; ring
  have hint_dig :
      I * (∫ t in (0 : ℝ)..T, digamma (((2 : ℂ) + (t : ℂ) * I) / 2) / 2) +
        ∫ σ in (2 : ℝ)..(1 / 2 : ℝ), digamma (((σ : ℂ) + (T : ℂ) * I) / 2) / 2 =
      TauCeti.logGamma ((1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I) := by
    have hV : I * (∫ t in (0 : ℝ)..T, digamma (((2 : ℂ) + (t : ℂ) * I) / 2) / 2) =
        TauCeti.logGamma (((2 : ℂ) + (T : ℂ) * I) / 2) - TauCeti.logGamma 1 := by
      rw [← intervalIntegral.integral_const_mul]
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
          HasDerivAt (fun y : ℝ ↦ TauCeti.logGamma (((2 : ℂ) + (y : ℂ) * I) / 2))
            (I * (digamma (((2 : ℂ) + (t : ℂ) * I) / 2) / 2)) t := by
        intro t _
        have hslit : ((2 : ℂ) + (t : ℂ) * I) / 2 ∈ slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
        have hlg : HasDerivAt TauCeti.logGamma (digamma (((2 : ℂ) + (t : ℂ) * I) / 2))
            (((2 : ℂ) + (t : ℂ) * I) / 2) := by
          rw [← TauCeti.deriv_logGamma hslit]
          exact (TauCeti.differentiableOn_logGamma.differentiableAt
            (isOpen_slitPlane.mem_nhds hslit)).hasDerivAt
        have hline : HasDerivAt (fun w : ℂ ↦ ((2 : ℂ) + w * I) / 2) (I / 2) (t : ℂ) := by
          simpa using (((hasDerivAt_id (t : ℂ)).mul_const I).const_add (2 : ℂ)).div_const 2
        have hcomp := (hlg.comp (t : ℂ) hline).comp_ofReal
        rwa [show digamma (((2 : ℂ) + (t : ℂ) * I) / 2) * (I / 2) =
            I * (digamma (((2 : ℂ) + (t : ℂ) * I) / 2) / 2) by ring] at hcomp
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuousOn_const.mul hcont_V_dig).intervalIntegrable)
      have h0 : ((2 : ℂ) + ((0 : ℝ) : ℂ) * I) / 2 = 1 := by simp
      rwa [h0] at hsub
    have hH : (∫ σ in (2 : ℝ)..(1 / 2 : ℝ), digamma (((σ : ℂ) + (T : ℂ) * I) / 2) / 2) =
        TauCeti.logGamma ((1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I) -
          TauCeti.logGamma (((2 : ℂ) + (T : ℂ) * I) / 2) := by
      have hderiv : ∀ σ ∈ uIcc (2 : ℝ) (1 / 2 : ℝ),
          HasDerivAt (fun x : ℝ ↦ TauCeti.logGamma (((x : ℂ) + (T : ℂ) * I) / 2))
            (digamma (((σ : ℂ) + (T : ℂ) * I) / 2) / 2) σ := by
        intro σ _
        have hslit : ((σ : ℂ) + (T : ℂ) * I) / 2 ∈ slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
        have hlg : HasDerivAt TauCeti.logGamma (digamma (((σ : ℂ) + (T : ℂ) * I) / 2))
            (((σ : ℂ) + (T : ℂ) * I) / 2) := by
          rw [← TauCeti.deriv_logGamma hslit]
          exact (TauCeti.differentiableOn_logGamma.differentiableAt
            (isOpen_slitPlane.mem_nhds hslit)).hasDerivAt
        have hline : HasDerivAt (fun w : ℂ ↦ (w + (T : ℂ) * I) / 2) (1 / 2) (σ : ℂ) := by
          simpa using ((hasDerivAt_id (σ : ℂ)).add_const ((T : ℂ) * I)).div_const 2
        have hcomp := (hlg.comp (σ : ℂ) hline).comp_ofReal
        rwa [show digamma (((σ : ℂ) + (T : ℂ) * I) / 2) * (1 / 2) =
            digamma (((σ : ℂ) + (T : ℂ) * I) / 2) / 2 by ring] at hcomp
      have hpt : (((1 / 2 : ℝ) : ℂ) + (T : ℂ) * I) / 2 = (1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I := by
        push_cast; ring
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        hcont_H_dig.intervalIntegrable
      have h2 : (((2 : ℝ) : ℂ) + (T : ℂ) * I) / 2 = ((2 : ℂ) + (T : ℂ) * I) / 2 := by push_cast; rfl
      rwa [hpt, h2] at hsub
    rw [show TauCeti.logGamma 1 = 0 by simp,
      sub_zero] at hV
    linear_combination hV + hH
  have hV_split :
      ∫ t in (0 : ℝ)..T, logDeriv ξ ((2 : ℂ) + (t : ℂ) * I) =
        (∫ t in (0 : ℝ)..T, ((2 : ℂ) + (t : ℂ) * I)⁻¹) +
        (∫ t in (0 : ℝ)..T, ((2 : ℂ) + (t : ℂ) * I - 1)⁻¹) -
        (∫ _t in (0 : ℝ)..T, (Real.log Real.pi : ℂ) / 2) +
        (∫ t in (0 : ℝ)..T, digamma (((2 : ℂ) + (t : ℂ) * I) / 2) / 2) +
        (∫ t in (0 : ℝ)..T, logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) := by
    have hc1 : ContinuousOn (fun t : ℝ ↦ ((2 : ℂ) + (t : ℂ) * I)⁻¹ +
        ((2 : ℂ) + (t : ℂ) * I - 1)⁻¹) (uIcc 0 T) := hcont_V_id.add hcont_V_id1
    have hc2 : ContinuousOn (fun t : ℝ ↦ ((2 : ℂ) + (t : ℂ) * I)⁻¹ +
        ((2 : ℂ) + (t : ℂ) * I - 1)⁻¹ - (Real.log Real.pi : ℂ) / 2) (uIcc 0 T) :=
      hc1.sub continuousOn_const
    have hc3 : ContinuousOn (fun t : ℝ ↦ ((2 : ℂ) + (t : ℂ) * I)⁻¹ +
        ((2 : ℂ) + (t : ℂ) * I - 1)⁻¹ - (Real.log Real.pi : ℂ) / 2 +
        digamma (((2 : ℂ) + (t : ℂ) * I) / 2) / 2) (uIcc 0 T) := hc2.add hcont_V_dig
    rw [intervalIntegral.integral_congr hV_eq,
      intervalIntegral.integral_add hc3.intervalIntegrable hcont_V_ζ.intervalIntegrable,
      intervalIntegral.integral_add hc2.intervalIntegrable hcont_V_dig.intervalIntegrable,
      intervalIntegral.integral_sub hc1.intervalIntegrable continuousOn_const.intervalIntegrable,
      intervalIntegral.integral_add hcont_V_id.intervalIntegrable hcont_V_id1.intervalIntegrable]
  have hH_split :
      ∫ σ in (2 : ℝ)..(1 / 2 : ℝ), logDeriv ξ ((σ : ℂ) + (T : ℂ) * I) =
        (∫ σ in (2 : ℝ)..(1 / 2 : ℝ), ((σ : ℂ) + (T : ℂ) * I)⁻¹) +
        (∫ σ in (2 : ℝ)..(1 / 2 : ℝ), ((σ : ℂ) + (T : ℂ) * I - 1)⁻¹) -
        (∫ _σ in (2 : ℝ)..(1 / 2 : ℝ), (Real.log Real.pi : ℂ) / 2) +
        (∫ σ in (2 : ℝ)..(1 / 2 : ℝ), digamma (((σ : ℂ) + (T : ℂ) * I) / 2) / 2) +
        (∫ σ in (2 : ℝ)..(1 / 2 : ℝ), logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)) := by
    have hc1 : ContinuousOn (fun σ : ℝ ↦ ((σ : ℂ) + (T : ℂ) * I)⁻¹ +
        ((σ : ℂ) + (T : ℂ) * I - 1)⁻¹) (uIcc 2 (1 / 2)) := hcont_H_id.add hcont_H_id1
    have hc2 : ContinuousOn (fun σ : ℝ ↦ ((σ : ℂ) + (T : ℂ) * I)⁻¹ +
        ((σ : ℂ) + (T : ℂ) * I - 1)⁻¹ - (Real.log Real.pi : ℂ) / 2) (uIcc 2 (1 / 2)) :=
      hc1.sub continuousOn_const
    have hc3 : ContinuousOn (fun σ : ℝ ↦ ((σ : ℂ) + (T : ℂ) * I)⁻¹ +
        ((σ : ℂ) + (T : ℂ) * I - 1)⁻¹ - (Real.log Real.pi : ℂ) / 2 +
        digamma (((σ : ℂ) + (T : ℂ) * I) / 2) / 2) (uIcc 2 (1 / 2)) := hc2.add hcont_H_dig
    rw [intervalIntegral.integral_congr hH_eq,
      intervalIntegral.integral_add hc3.intervalIntegrable hcont_H_ζ.intervalIntegrable,
      intervalIntegral.integral_add hc2.intervalIntegrable hcont_H_dig.intervalIntegrable,
      intervalIntegral.integral_sub hc1.intervalIntegrable continuousOn_const.intervalIntegrable,
      intervalIntegral.integral_add hcont_H_id.intervalIntegrable hcont_H_id1.intervalIntegrable]
  have hL_im :
      (I * (∫ t in (0 : ℝ)..T, logDeriv ξ ((2 : ℂ) + (t : ℂ) * I)) +
        ∫ σ in (2 : ℝ)..(1 / 2 : ℝ), logDeriv ξ ((σ : ℂ) + (T : ℂ) * I)).im =
      Real.pi - (T / 2) * Real.log Real.pi +
        (TauCeti.logGamma ((1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I)).im +
        (I * (∫ t in (0 : ℝ)..T, logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) +
          ∫ σ in (2 : ℝ)..(1 / 2 : ℝ), logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im := by
    have hrearr :
        I * (∫ t in (0 : ℝ)..T, logDeriv ξ ((2 : ℂ) + (t : ℂ) * I)) +
          ∫ σ in (2 : ℝ)..(1 / 2 : ℝ), logDeriv ξ ((σ : ℂ) + (T : ℂ) * I) =
        (I * (∫ t in (0 : ℝ)..T, ((2 : ℂ) + (t : ℂ) * I)⁻¹) +
          ∫ σ in (2 : ℝ)..(1 / 2 : ℝ), ((σ : ℂ) + (T : ℂ) * I)⁻¹) +
        (I * (∫ t in (0 : ℝ)..T, ((2 : ℂ) + (t : ℂ) * I - 1)⁻¹) +
          ∫ σ in (2 : ℝ)..(1 / 2 : ℝ), ((σ : ℂ) + (T : ℂ) * I - 1)⁻¹) -
        (I * (∫ _t in (0 : ℝ)..T, (Real.log Real.pi : ℂ) / 2) +
          ∫ _σ in (2 : ℝ)..(1 / 2 : ℝ), (Real.log Real.pi : ℂ) / 2) +
        (I * (∫ t in (0 : ℝ)..T, digamma (((2 : ℂ) + (t : ℂ) * I) / 2) / 2) +
          ∫ σ in (2 : ℝ)..(1 / 2 : ℝ), digamma (((σ : ℂ) + (T : ℂ) * I) / 2) / 2) +
        (I * (∫ t in (0 : ℝ)..T, logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) +
          ∫ σ in (2 : ℝ)..(1 / 2 : ℝ), logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)) := by
      rw [hV_split, hH_split]; ring
    have harg2 : (2 : ℂ).arg = 0 := by simp
    rw [hrearr, hint_s, hint_s1, hint_dig]
    simp only [add_im, sub_im, hint_pi, Complex.log_im, harg2, Complex.arg_one, sub_zero]
    linarith [arg_half_add_arg_neg_half hT_pos]
  have hlog_id : Real.log (T / (2 * Real.pi * Real.exp 1)) =
      Real.log (T / 2) - Real.log Real.pi - 1 := by
    rw [show T / (2 * Real.pi * Real.exp 1) = (T / 2) / (Real.pi * Real.exp 1) by ring,
      Real.log_div (by positivity) (by positivity),
      Real.log_mul Real.pi_ne_zero (Real.exp_pos 1).ne', Real.log_exp]
    ring
  have hdiff :
      (zetaZeroCount T : ℝ) - (riemannVonMangoldtMain T + backlundS T) =
        ((TauCeti.logGamma ((1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I)).im -
          ((T / 2) * Real.log (T / 2) - T / 2 - Real.pi / 8)) / Real.pi := by
    rw [hN, hL_im, riemannVonMangoldtMain, backlundS, hlog_id]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; ring
  rw [hdiff, abs_div, abs_of_pos Real.pi_pos]
  calc |(TauCeti.logGamma ((1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I)).im -
          ((T / 2) * Real.log (T / 2) - T / 2 - Real.pi / 8)| / Real.pi
      ≤ (5 / T) / Real.pi := div_le_div_of_nonneg_right (abs_im_logGamma_sub_main_le hT)
        Real.pi_pos.le
    _ ≤ 2 / T := by
      rw [div_div, div_le_div_iff₀ (by positivity) hT_pos]
      nlinarith [Real.pi_gt_three]

/-! ### Top-Line Positivity Criterion for Exact Zero Counts -/

private lemma vertical_zeta_integral (T : ℝ) :
    I * (∫ t in (0 : ℝ)..T, logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) =
      Complex.log (riemannZeta ((2 : ℂ) + (T : ℂ) * I)) - Complex.log (riemannZeta 2) := by
  have hre_pos : ∀ t ∈ uIcc (0 : ℝ) T, 0 < (riemannZeta ((2 : ℂ) + (t : ℂ) * I)).re := fun t _ ↦
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 3) (re_riemannZeta_ge_one_third (by simp))
  have hne1 : ∀ t ∈ uIcc (0 : ℝ) T, (2 : ℂ) + (t : ℂ) * I ≠ 1 := fun t _ h ↦ by
    have := congrArg Complex.re h; simp at this
  have hcont := continuousOn_logDeriv_riemannZeta_comp (g := fun y : ℝ ↦ (2 : ℂ) + (y : ℂ) * I)
    (by fun_prop) hne1 fun t ht h ↦ by
      have := hre_pos t ht; rw [h, zero_re] at this; exact lt_irrefl 0 this
  simpa using ftc_vertical_log (a := 0) (b := T) (f := riemannZeta) (c := 2)
    (fun t ht ↦ (differentiableAt_riemannZeta (hne1 t ht)).hasDerivAt)
    (fun t ht ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (hre_pos t ht))) hcont

private lemma arg_riemannZeta_two : (riemannZeta 2).arg = 0 := by
  have hconj : starRingEnd ℂ (riemannZeta 2) = riemannZeta 2 := by
    have h := (riemannZeta_conj 2).symm
    rwa [map_ofNat] at h
  have him : (riemannZeta 2).im = 0 := by
    have := congrArg Complex.im hconj; simp at this; linarith
  have hre : 0 ≤ (riemannZeta 2).re :=
    le_trans (by norm_num) (re_riemannZeta_ge_one_third (by norm_num))
  exact Complex.arg_eq_zero_iff.mpr ⟨hre, him⟩

/-- If `Re ζ(σ + i T) > 0` everywhere on `[1 / 2, 2]`, then `|S(T)| < 1 / 2`. -/
theorem abs_backlundS_lt_half_of_re_pos {T : ℝ} (hT : 0 < T)
    (hpos : ∀ σ ∈ Icc (1 / 2 : ℝ) 2, 0 < (riemannZeta ((σ : ℂ) + (T : ℂ) * I)).re) :
    |backlundS T| < 1 / 2 := by
  have hV := vertical_zeta_integral T
  have hne1 : ∀ σ ∈ uIcc (2 : ℝ) (1 / 2 : ℝ), (σ : ℂ) + (T : ℂ) * I ≠ 1 := fun σ _ h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hpos_u : ∀ σ ∈ uIcc (2 : ℝ) (1 / 2 : ℝ), 0 < (riemannZeta ((σ : ℂ) + (T : ℂ) * I)).re := by
    intro σ hσ
    rw [uIcc_comm, uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hσ
    exact hpos σ hσ
  have hcont := continuousOn_logDeriv_riemannZeta_comp (g := fun x : ℝ ↦ (x : ℂ) + (T : ℂ) * I)
    (by fun_prop) hne1 fun σ hσ h ↦ by
      have := hpos_u σ hσ; rw [h, zero_re] at this; exact lt_irrefl 0 this
  have hH := ftc_horizontal_log (a := 2) (b := 1 / 2) (f := riemannZeta) (T := T)
    (fun σ hσ ↦ (differentiableAt_riemannZeta (hne1 σ hσ)).hasDerivAt)
    (fun σ hσ ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (hpos_u σ hσ))) hcont
  have hsum : I * (∫ t in (0 : ℝ)..T, logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) +
        ∫ σ in (2 : ℝ)..(1 / 2 : ℝ), logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) =
      Complex.log (riemannZeta (((1 / 2 : ℝ) : ℂ) + (T : ℂ) * I)) -
        Complex.log (riemannZeta 2) := by
    rw [hV, hH]; simp
  rw [backlundS, hsum]
  simp only [sub_im, Complex.log_im, arg_riemannZeta_two, sub_zero, one_div, abs_mul,
    abs_inv, abs_of_pos Real.pi_pos]
  have harg : |(riemannZeta (((1 / 2 : ℝ) : ℂ) + (T : ℂ) * I)).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hpos (1 / 2) ⟨le_rfl, by norm_num⟩))
  rw [inv_mul_lt_iff₀ Real.pi_pos]
  linarith

/-- If `Re ζ(σ + i T) > 0` on `[1 / 2, 2]` and `|riemannVonMangoldtMain T - K| ≤ 1 / 2 - 2 / T`,
then `zetaZeroCount T = K`. -/
theorem zetaZeroCount_eq_of_re_pos {T : ℝ} {K : ℕ} (hT : 9 ≤ T)
    (hpos : ∀ σ ∈ Icc (1 / 2 : ℝ) 2, 0 < (riemannZeta ((σ : ℂ) + (T : ℂ) * I)).re)
    (hmain : |riemannVonMangoldtMain T - (K : ℝ)| ≤ 1 / 2 - 2 / T) :
    zetaZeroCount T = K := by
  have havoid : ∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ T := by
    intro i him
    let j : ZetaZeroIdx := if (1 : ℝ) / 2 ≤ (zetaZeroVal i).re then i else zetaZeroOneSubConj i
    have hj_strip := zetaZeroVal_mem_criticalStrip j
    have hj_ge : (1 : ℝ) / 2 ≤ (zetaZeroVal j).re := by
      dsimp [j]; split_ifs with h
      · exact h
      · rw [zetaZeroVal_zetaZeroOneSubConj]; simp only [sub_re, one_re, conj_re]; linarith
    have hj_im : (zetaZeroVal j).im = T := by
      dsimp [j]; split_ifs
      · exact him
      · simp [zetaZeroVal_zetaZeroOneSubConj, him]
    have hpt : ((zetaZeroVal j).re : ℂ) + (T : ℂ) * I = zetaZeroVal j :=
      Complex.ext (by simp) (by simp [hj_im])
    have hζ0 : riemannZeta (zetaZeroVal j) = 0 :=
      (zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hj_strip.1
        (fun h ↦ by have := hj_strip.2.1; rw [h, one_re] at this; linarith)).mp
        (zetaEntireCompletion_zetaZeroVal j)
    have hgt := hpos (zetaZeroVal j).re ⟨hj_ge, by linarith [hj_strip.2.1]⟩
    rw [hpt, hζ0, zero_re] at hgt
    exact lt_irrefl 0 hgt
  have hmain_err := abs_zetaZeroCount_sub_main_sub_backlundS_le hT havoid
  have hS := abs_backlundS_lt_half_of_re_pos (by linarith) hpos
  have hdiff : |(zetaZeroCount T : ℝ) - (K : ℝ)| < 1 := by
    calc |(zetaZeroCount T : ℝ) - (K : ℝ)|
        = |((zetaZeroCount T : ℝ) - (riemannVonMangoldtMain T + backlundS T)) +
            (riemannVonMangoldtMain T - (K : ℝ)) + backlundS T| := by ring_nf
      _ ≤ |(zetaZeroCount T : ℝ) - (riemannVonMangoldtMain T + backlundS T)| +
            |riemannVonMangoldtMain T - (K : ℝ)| + |backlundS T| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ < 2 / T + (1 / 2 - 2 / T) + 1 / 2 := by linarith
      _ = 1 := by ring
  have hlt1 : ((zetaZeroCount T : ℤ) - (K : ℤ)) < 1 := by
    exact_mod_cast (by linarith [(abs_lt.mp hdiff).2] : (zetaZeroCount T : ℝ) - (K : ℝ) < 1)
  have hgt1 : (-1 : ℤ) < (zetaZeroCount T : ℤ) - (K : ℤ) := by
    exact_mod_cast (by linarith [(abs_lt.mp hdiff).1] : (-1 : ℝ) < (zetaZeroCount T : ℝ) - (K : ℝ))
  omega

/-! ### General Backlund Bound on `S(T)` and `N(T)` for All `T ≥ 10` -/

private lemma abs_im_integral_logDeriv_le_pi_of_re_nonneg {F F' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ x ∈ Icc a b, HasDerivAt F (F' x) x) (hcont : ContinuousOn F' (Icc a b))
    (hnz : ∀ x ∈ Icc a b, F x ≠ 0) (hnn : ∀ x ∈ Icc a b, 0 ≤ (F x).re) :
    |(∫ x in a..b, F' x / F x).im| ≤ Real.pi := by
  have hF_cont : ContinuousOn F (Icc a b) := fun x hx ↦
    (hderiv x hx).continuousAt.continuousWithinAt
  have hcont_div : ContinuousOn (fun x ↦ F' x / F x) (Icc a b) :=
    hcont.div hF_cont fun x hx ↦ hnz x hx
  have hslit : ∀ x ∈ uIcc a b, F x ∈ slitPlane := fun x hx ↦ by
    rw [uIcc_of_le hab] at hx
    rw [Complex.mem_slitPlane_iff]
    rcases eq_or_lt_of_le (hnn x hx) with h0 | hgt
    · exact Or.inr fun him0 ↦ hnz x hx (Complex.ext h0.symm him0)
    · exact Or.inl hgt
  have hint : ∫ x in a..b, F' x / F x = Complex.log (F b) - Complex.log (F a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ (hderiv x (uIcc_of_le hab ▸ hx)).clog_real (hslit x hx))
      (by rw [← uIcc_of_le hab] at hcont_div; exact hcont_div.intervalIntegrable)
  rw [hint, sub_im, Complex.log_im, Complex.log_im]
  have ha_arg : |(F a).arg| ≤ Real.pi / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.mpr (hnn a ⟨le_rfl, hab⟩)
  have hb_arg : |(F b).arg| ≤ Real.pi / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.mpr (hnn b ⟨hab, le_rfl⟩)
  calc |(F b).arg - (F a).arg| ≤ |(F b).arg| + |(F a).arg| := abs_sub _ _
    _ ≤ Real.pi / 2 + Real.pi / 2 := add_le_add hb_arg ha_arg
    _ = Real.pi := by ring

private lemma nonneg_on_Icc_of_pos_on_Ioo {g : ℝ → ℝ} {a b : ℝ} (hlt : a < b)
    (hg : ContinuousOn g (Icc a b)) (hpos : ∀ x ∈ Ioo a b, 0 < g x) :
    ∀ x ∈ Icc a b, 0 ≤ g x := by
  intro x hx
  by_contra hlt0
  push Not at hlt0
  have hnhds : ∀ᶠ y in 𝓝[Ioo a b] x, g y < 0 :=
    ((hg x hx).eventually (Iio_mem_nhds hlt0)).filter_mono (nhdsWithin_mono x Ioo_subset_Icc_self)
  have hne : (𝓝[Ioo a b] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hlt.ne]; exact hx)
  obtain ⟨y, hy_lt, hy_mem⟩ := (hnhds.and self_mem_nhdsWithin).exists
  exact lt_asymm hy_lt (hpos y hy_mem)

private lemma abs_im_integral_logDeriv_le_of_finset_re_zeros {F F' : ℝ → ℂ} {Z : Finset ℝ}
    {n : ℕ} :
    ∀ {a b : ℝ}, a ≤ b →
      (∀ x ∈ Icc a b, HasDerivAt F (F' x) x) →
      ContinuousOn F' (Icc a b) →
      (∀ x ∈ Icc a b, F x ≠ 0) →
      (∀ x ∈ Ioo a b, (F x).re = 0 → x ∈ Z) →
      (Z.filter (fun x ↦ x ∈ Ioo a b)).card ≤ n →
      |(∫ x in a..b, F' x / F x).im| ≤
        ((Z.filter (fun x ↦ x ∈ Ioo a b)).card + 1 : ℝ) * Real.pi := by
  induction n with
  | zero =>
    intro a b hab hderiv hcont hnz hZ hcard
    have hcard0 : (Z.filter (fun x ↦ x ∈ Ioo a b)).card = 0 := Nat.eq_zero_of_le_zero hcard
    rw [hcard0, Nat.cast_zero, zero_add, one_mul]
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp [Real.pi_pos.le]
    have hnozero : ∀ x ∈ Ioo a b, (F x).re ≠ 0 := by
      intro x hx h0
      have hpos : 0 < (Z.filter (fun x ↦ x ∈ Ioo a b)).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hZ x hx h0, hx⟩⟩
      omega
    have hF_cont : ContinuousOn F (Icc a b) := fun x hx ↦
      (hderiv x hx).continuousAt.continuousWithinAt
    have hre_cont : ContinuousOn (fun x ↦ (F x).re) (Icc a b) :=
      Complex.continuous_re.comp_continuousOn hF_cont
    have hsign : (∀ x ∈ Ioo a b, 0 < (F x).re) ∨ (∀ x ∈ Ioo a b, (F x).re < 0) := by
      set m := (a + b) / 2
      have hm : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      rcases lt_or_gt_of_ne (hnozero m hm) with hneg | hpos
      · right
        intro x hx
        by_contra hge; push Not at hge
        have hxpos : 0 < (F x).re := lt_of_le_of_ne hge (hnozero x hx).symm
        have hsub : uIcc m x ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset hm hx
        obtain ⟨y, hy, hy0⟩ := intermediate_value_uIcc
          (hre_cont.mono (hsub.trans Ioo_subset_Icc_self))
          (by rw [uIcc_of_le (by linarith : (F m).re ≤ (F x).re)]; exact ⟨hneg.le, hxpos.le⟩)
        exact hnozero y (hsub hy) hy0
      · left
        intro x hx
        by_contra hle; push Not at hle
        have hxneg : (F x).re < 0 := lt_of_le_of_ne hle (hnozero x hx)
        have hsub : uIcc x m ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset hx hm
        obtain ⟨y, hy, hy0⟩ := intermediate_value_uIcc
          (hre_cont.mono (hsub.trans Ioo_subset_Icc_self))
          (by rw [uIcc_of_le (by linarith : (F x).re ≤ (F m).re)]; exact ⟨hxneg.le, hpos.le⟩)
        exact hnozero y (hsub hy) hy0
    rcases hsign with hpos | hneg
    · exact abs_im_integral_logDeriv_le_pi_of_re_nonneg hab hderiv hcont hnz
        (nonneg_on_Icc_of_pos_on_Ioo hlt hre_cont hpos)
    · have hnn := nonneg_on_Icc_of_pos_on_Ioo hlt hre_cont.neg
        (fun x hx ↦ neg_pos.mpr (hneg x hx))
      have hbd := abs_im_integral_logDeriv_le_pi_of_re_nonneg (F := fun x ↦ -F x)
        (F' := fun x ↦ -F' x) hab (fun x hx ↦ (hderiv x hx).neg) hcont.neg
        (fun x hx ↦ neg_ne_zero.mpr (hnz x hx)) (fun x hx ↦ by simpa using hnn x hx)
      simpa [neg_div_neg_eq] using hbd
  | succ n ih =>
    intro a b hab hderiv hcont hnz hZ hcard
    set Z0 := Z.filter (fun x ↦ x ∈ Ioo a b)
    rcases Z0.eq_empty_or_nonempty with hemp | ⟨c, hc⟩
    · have h0 : Z0.card = 0 := Finset.card_eq_zero.mpr hemp
      exact ih hab hderiv hcont hnz hZ
        (by rw [show Z.filter (fun x ↦ x ∈ Ioo a b) = Z0 from rfl, h0]; omega)
    · have hc_ioo : c ∈ Ioo a b := (Finset.mem_filter.mp hc).2
      have hac : a ≤ c := hc_ioo.1.le
      have hcb : c ≤ b := hc_ioo.2.le
      set Z1 := Z.filter (fun x ↦ x ∈ Ioo a c)
      set Z2 := Z.filter (fun x ↦ x ∈ Ioo c b)
      have hdisj : Disjoint Z1 Z2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        linarith [(Finset.mem_filter.mp hx1).2.2, (Finset.mem_filter.mp hx2).2.1]
      have hsub : Z1 ∪ Z2 ⊆ Z0.erase c := by
        intro x hx
        rw [Finset.mem_erase]
        rcases Finset.mem_union.mp hx with h1 | h2
        · obtain ⟨hxZ, hxI⟩ := Finset.mem_filter.mp h1
          exact ⟨hxI.2.ne, Finset.mem_filter.mpr ⟨hxZ, hxI.1, hxI.2.trans hc_ioo.2⟩⟩
        · obtain ⟨hxZ, hxI⟩ := Finset.mem_filter.mp h2
          exact ⟨hxI.1.ne', Finset.mem_filter.mpr ⟨hxZ, hc_ioo.1.trans hxI.1, hxI.2⟩⟩
      have hcard_sum : Z1.card + Z2.card + 1 ≤ Z0.card := by
        have h1 : (Z1 ∪ Z2).card ≤ (Z0.erase c).card := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hc] at h1
        have hpos : 0 < Z0.card := Finset.card_pos.mpr ⟨c, hc⟩
        omega
      have hZ0_le : Z0.card ≤ n + 1 := hcard
      have hZ1_le : Z1.card ≤ n := by omega
      have hZ2_le : Z2.card ≤ n := by omega
      have hsub1 : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hcb
      have hsub2 : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hac
      have hbd1 := ih hac (fun x hx ↦ hderiv x (hsub1 hx)) (hcont.mono hsub1)
        (fun x hx ↦ hnz x (hsub1 hx))
        (fun x hx h0 ↦ hZ x ⟨hx.1, hx.2.trans hc_ioo.2⟩ h0) hZ1_le
      have hbd2 := ih hcb (fun x hx ↦ hderiv x (hsub2 hx)) (hcont.mono hsub2)
        (fun x hx ↦ hnz x (hsub2 hx))
        (fun x hx h0 ↦ hZ x ⟨hc_ioo.1.trans hx.1, hx.2⟩ h0) hZ2_le
      have hcont_div : ContinuousOn (fun x ↦ F' x / F x) (Icc a b) :=
        hcont.div (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt) fun x hx ↦ hnz x hx
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := a) (b := c)
        (c := b)
        (hcont_div.mono (by rw [uIcc_of_le hac]; exact hsub1)).intervalIntegrable
        (hcont_div.mono (by rw [uIcc_of_le hcb]; exact hsub2)).intervalIntegrable
      rw [← hadd, add_im]
      have hcard_real : ((Z1.card + 1 : ℝ) + (Z2.card + 1 : ℝ)) ≤ (Z0.card + 1 : ℝ) := by
        exact_mod_cast (show Z1.card + 1 + (Z2.card + 1) ≤ Z0.card + 1 by omega)
      calc |(∫ x in a..c, F' x / F x).im + (∫ x in c..b, F' x / F x).im|
          ≤ |(∫ x in a..c, F' x / F x).im| + |(∫ x in c..b, F' x / F x).im| := abs_add_le _ _
        _ ≤ ((Z1.card + 1 : ℝ) + (Z2.card + 1 : ℝ)) * Real.pi := by linarith
        _ ≤ (Z0.card + 1 : ℝ) * Real.pi :=
          mul_le_mul_of_nonneg_right hcard_real Real.pi_pos.le

private lemma norm_riemannZeta_add_im_le {z : ℂ} {t : ℝ}
    (hz : z ∈ sphere (2 : ℂ) (19 / 10)) (ht : 9 ≤ |t|) :
    ‖riemannZeta (z + (t : ℂ) * I)‖ ≤ 12 * (|t| + 7) := by
  rw [mem_sphere_iff_norm] at hz
  have hre_diff : |z.re - 2| ≤ 19 / 10 := by
    have h := Complex.abs_re_le_norm (z - 2)
    simpa using h.trans hz.le
  have him_diff : |z.im| ≤ 19 / 10 := by
    have h := Complex.abs_im_le_norm (z - 2)
    simpa using h.trans hz.le
  have hz_norm : ‖z‖ ≤ 4 := by
    calc ‖z‖ = ‖(z - 2) + 2‖ := by ring_nf
      _ ≤ ‖z - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ ≤ 19 / 10 + 2 := by rw [hz]; norm_num
      _ ≤ 4 := by norm_num
  have hre : (1 : ℝ) / 10 ≤ (z + (t : ℂ) * I).re := by
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    linarith [(abs_le.mp hre_diff).1]
  have hne : (1 : ℝ) / 2 ≤ ‖(z + (t : ℂ) * I) - 1‖ := by
    have h := Complex.abs_im_le_norm ((z + (t : ℂ) * I) - 1)
    have him1 : ((z + (t : ℂ) * I) - 1).im = z.im + t := by simp
    rw [him1] at h
    have habs : |t| - |z.im| ≤ |z.im + t| := by
      have := abs_sub_abs_le_abs_sub t (-z.im)
      simpa [abs_neg, add_comm] using this
    linarith
  have hn : ‖z + (t : ℂ) * I‖ ≤ |t| + 5 := by
    calc ‖z + (t : ℂ) * I‖ ≤ ‖z‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = ‖z‖ + |t| := by simp
      _ ≤ |t| + 5 := by linarith
  exact (norm_riemannZeta_le_twelve_mul hre hne).trans (by linarith)

private lemma abs_backlundS_le_of_avoid {T : ℝ} (hT : 9 ≤ T)
    (havoid : ∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ T) :
    |backlundS T| ≤ (19 / 4 : ℝ) * Real.log (36 * (T + 7)) + 3 / 2 := by
  classical
  have hT_pos : 0 < T := by linarith
  let G : ℂ → ℂ := fun z ↦ (riemannZeta (z + (T : ℂ) * I) + riemannZeta (z - (T : ℂ) * I)) / 2
  let c : ℂ := 2
  let r : ℝ := 3 / 2
  let R : ℝ := 19 / 10
  have hball_ne1 : ∀ z ∈ closedBall c R, z + (T : ℂ) * I ≠ 1 ∧ z - (T : ℂ) * I ≠ 1 := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have him : |z.im| ≤ 19 / 10 := by
      have h := Complex.abs_im_le_norm (z - c)
      simpa [c, R] using h.trans hz
    constructor <;> intro h <;> have h1 := congrArg Complex.im h <;> simp at h1 <;>
      linarith [(abs_le.mp him).1, (abs_le.mp him).2]
  have hG_an : AnalyticOnNhd ℂ G (closedBall c R) := by
    intro z hz
    have h1 := AnalyticAt.comp (g := riemannZeta) (f := fun w : ℂ ↦ w + (T : ℂ) * I)
      (analyticAt_riemannZeta_of_ne_one (hball_ne1 z hz).1)
      (analyticAt_id.add analyticAt_const)
    have h2 := AnalyticAt.comp (g := riemannZeta) (f := fun w : ℂ ↦ w - (T : ℂ) * I)
      (analyticAt_riemannZeta_of_ne_one (hball_ne1 z hz).2)
      (analyticAt_id.sub analyticAt_const)
    exact (h1.add h2).div analyticAt_const (by norm_num)
  have hG_real : ∀ σ : ℝ, G (σ : ℂ) = ((riemannZeta ((σ : ℂ) + (T : ℂ) * I)).re : ℂ) := by
    intro σ
    have hpt : (σ : ℂ) - (T : ℂ) * I = starRingEnd ℂ ((σ : ℂ) + (T : ℂ) * I) :=
      Complex.ext (by simp) (by simp)
    dsimp [G]
    rw [hpt, riemannZeta_conj]
    exact Complex.ext (by simp) (by simp)
  have hGc_ge : (1 : ℝ) / 3 ≤ ‖G c‖ := by
    have h2 : G c = ((riemannZeta ((2 : ℂ) + (T : ℂ) * I)).re : ℂ) := by
      simpa [c] using hG_real 2
    rw [h2, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (le_trans (by norm_num) (re_riemannZeta_ge_one_third (by simp)))]
    exact re_riemannZeta_ge_one_third (by simp)
  have hGc_ne : G c ≠ 0 := norm_pos_iff.mp (by linarith)
  have hM_bd : ∀ z ∈ sphere c R, ‖G z‖ ≤ 12 * (T + 7) := by
    intro z hz
    have hplus : ‖riemannZeta (z + (T : ℂ) * I)‖ ≤ 12 * (T + 7) := by
      have h := norm_riemannZeta_add_im_le hz (by rwa [abs_of_pos hT_pos])
      rwa [abs_of_pos hT_pos] at h
    have hminus : ‖riemannZeta (z - (T : ℂ) * I)‖ ≤ 12 * (T + 7) := by
      have h := norm_riemannZeta_add_im_le (t := -T) hz
        (by rw [abs_neg, abs_of_pos hT_pos]; exact hT)
      rw [abs_neg, abs_of_pos hT_pos] at h
      simpa [sub_eq_add_neg] using h
    dsimp [G]
    rw [norm_div, Complex.norm_ofNat]
    linarith [norm_add_le (riemannZeta (z + (T : ℂ) * I)) (riemannZeta (z - (T : ℂ) * I))]
  have hsupp_fin : (MeromorphicOn.divisor G (closedBall c R)).support.Finite :=
    (MeromorphicOn.divisor G (closedBall c R)).finiteSupport (isCompact_closedBall c R)
  have hmem_supp : ∀ x ∈ Icc (1 / 2 : ℝ) 2, (riemannZeta ((x : ℂ) + (T : ℂ) * I)).re = 0 →
      (x : ℂ) ∈ (MeromorphicOn.divisor G (closedBall c R)).support := by
    intro x hx h0
    have hx_r : (x : ℂ) ∈ closedBall c r := by
      rw [mem_closedBall, dist_eq_norm,
        show (x : ℂ) - c = ((x - 2 : ℝ) : ℂ) by dsimp [c]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_le]
      dsimp [r]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx_R : (x : ℂ) ∈ closedBall c R :=
      closedBall_subset_closedBall (by dsimp [r, R]; norm_num) hx_r
    have hGx : G (x : ℂ) = 0 := by rw [hG_real, h0, ofReal_zero]
    have hc_R : c ∈ closedBall c R := mem_closedBall_self (by dsimp [R]; norm_num)
    have hne_top : analyticOrderAt G (x : ℂ) ≠ ⊤ :=
      hG_an.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c R).isPreconnected
        hc_R hx_R (by rw [(hG_an c hc_R).analyticOrderAt_eq_zero.mpr hGc_ne]; simp)
    have hord_pos : 0 < analyticOrderNatAt G (x : ℂ) := by
      by_contra hle
      have hord0 : analyticOrderAt G (x : ℂ) = 0 := by
        rw [← ENat.natCast_toNat hne_top]
        exact_mod_cast Nat.eq_zero_of_not_pos hle
      exact ((hG_an (x : ℂ) hx_R).analyticOrderAt_eq_zero.mp hord0) hGx
    have hdiv_eq : MeromorphicOn.divisor G (closedBall c R) (x : ℂ) =
        (analyticOrderNatAt G (x : ℂ) : ℤ) := by
      rw [hG_an.meromorphicOn.divisor_apply hx_R, (hG_an (x : ℂ) hx_R).meromorphicOrderAt_eq]
      have hcast : (analyticOrderAt G (x : ℂ)).map (Nat.cast : ℕ → ℤ) =
          ((analyticOrderNatAt G (x : ℂ) : ℤ) : WithTop ℤ) := by
        rw [analyticOrderNatAt, ← ENat.natCast_toNat hne_top]; simp
      rw [hcast, WithTop.untop₀_coe]
    rw [Function.mem_support, hdiv_eq]
    exact_mod_cast hord_pos.ne'
  let ZC : Finset ℂ := hsupp_fin.toFinset
  let Z : Finset ℝ :=
    (ZC.filter (fun w ↦ w.im = 0 ∧ w.re ∈ Ioo (1 / 2 : ℝ) 2)).image Complex.re
  have hZ_sub : ∀ x ∈ Ioo (1 / 2 : ℝ) 2, (riemannZeta ((x : ℂ) + (T : ℂ) * I)).re = 0 → x ∈ Z := by
    intro x hx h0
    refine Finset.mem_image.mpr ⟨(x : ℂ), Finset.mem_filter.mpr ⟨?_, by simp, by simpa using hx⟩,
      by simp⟩
    exact hsupp_fin.mem_toFinset.mpr (hmem_supp x (Ioo_subset_Icc_self hx) h0)
  have hZ_card_le : Z.card ≤ TauCeti.zeroCount G (closedBall c R) (closedBall c r) := by
    let Z_embed : Finset ℂ := Z.image (fun x : ℝ ↦ (x : ℂ))
    rw [(Finset.card_image_of_injective Z Complex.ofReal_injective).symm, TauCeti.zeroCount_def]
    have hfin_supp : (closedBall c r ∩ Function.support
        (fun z ↦ (MeromorphicOn.divisor G (closedBall c R) z).toNat)).Finite :=
      TauCeti.zeroCount_support_finite (hsupp_fin.subset inter_subset_right)
    rw [finsum_mem_eq_sum _ hfin_supp]
    have hsub_fin : Z_embed ⊆ hfin_supp.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hxZ, rfl⟩
      rcases Finset.mem_image.mp hxZ with ⟨w, hw_filt, rfl⟩
      obtain ⟨hwZC, hw_im, hw_ioo⟩ := Finset.mem_filter.mp hw_filt
      have hw_eq : (w.re : ℂ) = w := Complex.ext rfl (by simp [hw_im])
      rw [hfin_supp.mem_toFinset, mem_inter_iff, Function.mem_support, hw_eq]
      have hw_r : w ∈ closedBall c r := by
        rw [mem_closedBall, dist_eq_norm, ← hw_eq,
          show (w.re : ℂ) - c = ((w.re - 2 : ℝ) : ℂ) by dsimp [c]; push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_le]
        dsimp [r]; exact ⟨by linarith [hw_ioo.1], by linarith [hw_ioo.2]⟩
      have hdiv_ne : MeromorphicOn.divisor G (closedBall c R) w ≠ 0 :=
        hsupp_fin.mem_toFinset.mp hwZC
      have hdiv_nn : 0 ≤ MeromorphicOn.divisor G (closedBall c R) w :=
        MeromorphicOn.AnalyticOnNhd.divisor_nonneg hG_an w
      exact ⟨hw_r, by omega⟩
    rw [show Z_embed.card = ∑ _z ∈ Z_embed, (1 : ℕ) by simp]
    refine (Finset.sum_le_sum fun z hz ↦ ?_).trans (Finset.sum_le_sum_of_subset hsub_fin)
    have hne0 : (MeromorphicOn.divisor G (closedBall c R) z).toNat ≠ 0 :=
      (hfin_supp.mem_toFinset.mp (hsub_fin hz)).2
    omega
  have hjensen := hG_an.zeroCount_le (by dsimp [r]; norm_num : (0 : ℝ) < r)
    (by dsimp [r, R]; norm_num : r < R) (by linarith : (1 : ℝ) ≤ 12 * (T + 7))
    hGc_ne hM_bd (closedBall c R) subset_rfl
  have hnum : Real.log (12 * (T + 7) / ‖G c‖) ≤ Real.log (36 * (T + 7)) := by
    refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hden : (4 : ℝ) / 19 ≤ Real.log (R / r) := by
    rw [show R / r = 19 / 15 by dsimp [R, r]; norm_num]
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 19 / 15)]
  have hlog_pos : 0 < Real.log (36 * (T + 7)) := Real.log_pos (by linarith)
  have hZ_bd : (Z.card : ℝ) ≤ (19 / 4 : ℝ) * Real.log (36 * (T + 7)) := by
    calc (Z.card : ℝ) ≤ (TauCeti.zeroCount G (closedBall c R) (closedBall c r) : ℝ) := by
          exact_mod_cast hZ_card_le
      _ ≤ Real.log (12 * (T + 7) / ‖G c‖) / Real.log (R / r) := hjensen
      _ ≤ Real.log (36 * (T + 7)) / (4 / 19) :=
          div_le_div₀ hlog_pos.le hnum (by norm_num) hden
      _ = (19 / 4 : ℝ) * Real.log (36 * (T + 7)) := by ring
  have hH_nz : ∀ x ∈ Icc (1 / 2 : ℝ) 2, riemannZeta ((x : ℂ) + (T : ℂ) * I) ≠ 0 := by
    intro x hx h0
    have hre : 0 < ((x : ℂ) + (T : ℂ) * I).re := by simp; linarith [hx.1]
    have hne1 : (x : ℂ) + (T : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    exact zetaEntireCompletion_ne_zero_of_im_eq havoid (Or.inl (by simp))
      ((zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hre hne1).mpr h0)
  have hH_deriv : ∀ x ∈ Icc (1 / 2 : ℝ) 2,
      HasDerivAt (fun σ : ℝ ↦ riemannZeta ((σ : ℂ) + (T : ℂ) * I))
        (deriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) x := by
    intro x _
    have hne1 : (x : ℂ) + (T : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    have hline : HasDerivAt (fun w : ℂ ↦ w + (T : ℂ) * I) 1 (x : ℂ) := by
      simpa using (hasDerivAt_id (x : ℂ)).add_const ((T : ℂ) * I)
    have hcomp := ((differentiableAt_riemannZeta hne1).hasDerivAt.comp (x : ℂ) hline).comp_ofReal
    rwa [mul_one] at hcomp
  have hH_cont' : ContinuousOn (fun σ : ℝ ↦ deriv riemannZeta ((σ : ℂ) + (T : ℂ) * I))
      (Icc (1 / 2 : ℝ) 2) := fun x _ ↦
    ((analyticAt_riemannZeta_of_ne_one (fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith)).deriv.continuousAt.comp
      (by fun_prop : ContinuousAt (fun σ : ℝ ↦ (σ : ℂ) + (T : ℂ) * I) x)).continuousWithinAt
  have hH_bd := abs_im_integral_logDeriv_le_of_finset_re_zeros (n := Z.card)
    (a := 1 / 2) (b := 2) (by norm_num) hH_deriv hH_cont' hH_nz hZ_sub
    (Finset.card_filter_le _ _)
  have hfilt_le : ((Z.filter (fun x ↦ x ∈ Ioo (1 / 2 : ℝ) 2)).card : ℝ) ≤ (Z.card : ℝ) := by
    exact_mod_cast Finset.card_filter_le Z _
  have hH_im : |(∫ σ in (2 : ℝ)..(1 / 2 : ℝ), logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im| ≤
      ((Z.card : ℝ) + 1) * Real.pi := by
    rw [intervalIntegral.integral_symm (1 / 2) 2, neg_im, abs_neg]
    exact hH_bd.trans (mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le)
  have hV_im : |(I * ∫ t in (0 : ℝ)..T, logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)).im| ≤
      Real.pi / 2 := by
    rw [vertical_zeta_integral T, sub_im, Complex.log_im, Complex.log_im,
      arg_riemannZeta_two, sub_zero]
    exact Complex.abs_arg_le_pi_div_two_iff.mpr
      (le_trans (by norm_num) (re_riemannZeta_ge_one_third (by simp)))
  rw [backlundS, one_div, abs_mul, abs_inv, abs_of_pos Real.pi_pos, add_im]
  have htot : |(I * ∫ t in (0 : ℝ)..T, logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)).im +
        (∫ σ in (2 : ℝ)..(1 / 2 : ℝ), logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im| ≤
      ((Z.card : ℝ) + 3 / 2) * Real.pi := by
    calc _ ≤ |(I * ∫ t in (0 : ℝ)..T, logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)).im| +
            |(∫ σ in (2 : ℝ)..(1 / 2 : ℝ), logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im| :=
          abs_add_le _ _
      _ ≤ Real.pi / 2 + ((Z.card : ℝ) + 1) * Real.pi := add_le_add hV_im hH_im
      _ = ((Z.card : ℝ) + 3 / 2) * Real.pi := by ring
  calc Real.pi⁻¹ * _ ≤ Real.pi⁻¹ * (((Z.card : ℝ) + 3 / 2) * Real.pi) :=
        mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr Real.pi_pos.le)
    _ = (Z.card : ℝ) + 3 / 2 := by field_simp
    _ ≤ (19 / 4 : ℝ) * Real.log (36 * (T + 7)) + 3 / 2 := by linarith

private lemma abs_zetaZeroCount_sub_main_le_of_avoid {T : ℝ} (hT : 9 ≤ T)
    (havoid : ∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ T) :
    |(zetaZeroCount T : ℝ) - riemannVonMangoldtMain T| ≤ 5 * Real.log T + 22 := by
  have h1 := abs_zetaZeroCount_sub_main_sub_backlundS_le hT havoid
  have h2 := abs_backlundS_le_of_avoid hT havoid
  have hlog2 : Real.log 2 ≤ 7 / 10 := by
    have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hpow : (2 : ℝ) ^ (10 : ℕ) < Real.exp 7 := by
      calc (2 : ℝ) ^ (10 : ℕ) < (2.7182818283 : ℝ) ^ (7 : ℕ) := by norm_num
        _ < (Real.exp 1) ^ (7 : ℕ) := pow_lt_pow_left₀ he (by positivity) (by norm_num)
        _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_exp] at hlog
    push_cast at hlog; linarith
  have hlog_T : Real.log (36 * (T + 7)) ≤ Real.log T + 21 / 5 := by
    have h64 : 36 * (T + 7) ≤ 64 * T := by linarith
    calc Real.log (36 * (T + 7)) ≤ Real.log (64 * T) := Real.log_le_log (by linarith) h64
      _ = Real.log 64 + Real.log T := Real.log_mul (by norm_num) (by linarith)
      _ = 6 * Real.log 2 + Real.log T := by
          rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]; norm_num
      _ ≤ Real.log T + 21 / 5 := by linarith
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have h2T : 2 / T ≤ 2 / 9 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have htri : |(zetaZeroCount T : ℝ) - riemannVonMangoldtMain T| ≤
      |(zetaZeroCount T : ℝ) - (riemannVonMangoldtMain T + backlundS T)| + |backlundS T| := by
    rw [show (zetaZeroCount T : ℝ) - riemannVonMangoldtMain T =
        ((zetaZeroCount T : ℝ) - (riemannVonMangoldtMain T + backlundS T)) + backlundS T by ring]
    exact abs_add_le _ _
  linarith

/-- Explicit Backlund bound on the Riemann–von Mangoldt remainder for ALL `T ≥ 10` (with no
hypothesis that `T` avoids zero ordinates). -/
theorem abs_zetaZeroCount_sub_main_le {T : ℝ} (hT : 10 ≤ T) :
    |(zetaZeroCount T : ℝ) - riemannVonMangoldtMain T| ≤ 5 * Real.log T + 22 := by
  let F : Finset ZetaZeroIdx := (finite_zetaZeroIdx_im_mem_Ioo 0 T).toFinset
  let m : ℝ := if h : F.Nonempty then max 9 (F.sup' h (fun i ↦ (zetaZeroVal i).im)) else 9
  have hm_ge : 9 ≤ m := by dsimp [m]; split_ifs with h <;> [exact le_max_left _ _; exact le_rfl]
  have hm_lt : m < T := by
    dsimp [m]
    split_ifs with h
    · refine max_lt (by linarith) ((Finset.sup'_lt_iff h).mpr fun i hi ↦ ?_)
      exact ((finite_zetaZeroIdx_im_mem_Ioo 0 T).mem_toFinset.mp hi).2
    · linarith
  have hconst_avoid : ∀ t ∈ Ioo m T,
      zetaZeroCount t = zetaZeroCount T ∧ ∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ t := by
    intro t ht
    have hno_between : ∀ i : ZetaZeroIdx, ¬(t ≤ (zetaZeroVal i).im ∧ (zetaZeroVal i).im < T) := by
      intro i ⟨h1, h2⟩
      have hiF : i ∈ F := (finite_zetaZeroIdx_im_mem_Ioo 0 T).mem_toFinset.mpr
        ⟨by linarith [ht.1], h2⟩
      have hle_m : (zetaZeroVal i).im ≤ m := by
        have hneF : F.Nonempty := ⟨i, hiF⟩
        dsimp [m]
        simp only [hneF, ↓reduceDIte]
        exact le_trans (Finset.le_sup' (fun j ↦ (zetaZeroVal j).im) hiF) (le_max_right _ _)
      linarith [ht.1]
    refine ⟨?_, fun i him ↦ hno_between i ⟨him.ge, him.trans_lt ht.2⟩⟩
    dsimp only [zetaZeroCount]
    congr 1; ext i
    simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans ht.2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_not_ge fun hge ↦ hno_between i ⟨hge, h2⟩⟩⟩
  have hle_on : ∀ t ∈ Ioo m T,
      |(zetaZeroCount T : ℝ) - riemannVonMangoldtMain t| ≤ 5 * Real.log t + 22 := by
    intro t ht
    obtain ⟨hcnt, havoid⟩ := hconst_avoid t ht
    rw [← hcnt]
    exact abs_zetaZeroCount_sub_main_le_of_avoid (by linarith [ht.1]) havoid
  have hne : (𝓝[Ioo m T] T).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hm_lt.ne]; exact ⟨hm_lt.le, le_rfl⟩)
  have hcont_main : ContinuousAt riemannVonMangoldtMain T := by
    change ContinuousAt
      (fun t : ℝ ↦ t / (2 * Real.pi) * Real.log (t / (2 * Real.pi * Real.exp 1)) + 7 / 8) T
    have hpos : T / (2 * Real.pi * Real.exp 1) ≠ 0 := by positivity
    exact ((continuousAt_id.div_const _).mul
      (ContinuousAt.comp (g := Real.log) (f := fun t : ℝ ↦ t / (2 * Real.pi * Real.exp 1))
        (Real.continuousAt_log hpos) (continuousAt_id.div_const _))).add continuousAt_const
  exact le_of_tendsto_of_tendsto
    (((continuousAt_const.sub hcont_main).abs).tendsto.mono_left nhdsWithin_le_nhds)
    (((continuousAt_const.mul (Real.continuousAt_log (by linarith))).add
      continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall hle_on)

end Complex
