module

public import PaperLib.Analysis.NonlinearParabolicRegularity.BoundaryCharts

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Chart Back-Transfer of Parabolic Hölder and Higher-Order Bounds

This module transfers parabolic `C^{2,β}` and all-order `iteratedFDeriv` bounds from flattened
half-space boundary charts back to original coordinates on a smooth bounded domain `Q ⊂ ℝⁿ`.

## Main declarations

* `TauCeti.PDE.memParabolicHolderC2Beta_of_chart`: quantitative back-transfer of parabolic
  `C^{2,β}` bounds from a `BoundaryChart`.
* `TauCeti.PDE.norm_iteratedFDeriv_of_chart`: quantitative back-transfer of all-order
  `iteratedFDeriv` bounds from a `BoundaryChart`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology
open PaperLib.Analysis.NonlinearParabolicRegularity
open scoped ContDiff

variable {n : ℕ}

private lemma basis_decomp (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ k : Fin n, v k • EuclideanSpace.single k (1 : ℝ) := by
  ext i
  change v.ofLp i = (EuclideanSpace.proj (𝕜 := ℝ) i)
    (∑ k : Fin n, v k • EuclideanSpace.single k (1 : ℝ))
  rw [map_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma contDiffAt_space_of_uncurry {k : WithTop ℕ∞}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hu : ContDiffAt ℝ k (uncurry u) (x, t)) : ContDiffAt ℝ k (fun y ↦ u y t) x :=
  hu.comp x (contDiffAt_id.prodMk contDiffAt_const)

private lemma gradient_coord_eq_fderiv (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  have h1 : inner ℝ (gradient f x) (EuclideanSpace.single i 1) =
      fderiv ℝ f x (EuclideanSpace.single i 1) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [← h1, EuclideanSpace.inner_single_right]
  simp

/-! ### Back-transfer of parabolic `C^{2,β}` and `iteratedFDeriv` bounds -/

section ChartBackTransfer

private lemma holder_of_bound_lip {β B L d : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hd : 0 ≤ d) {v : ℝ} (hvB : v ≤ 2 * B) (hvL : v ≤ L * d) :
    v ≤ max (2 * B) L * d ^ β := by
  by_cases hd1 : d ≤ 1
  · by_cases hd0 : d = 0
    · subst hd0
      have hv0 : v ≤ 0 := by simpa using hvL
      exact hv0.trans (mul_nonneg (hL.trans (le_max_right _ _)) (Real.rpow_nonneg le_rfl _))
    · have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
      have hpow : d ≤ d ^ β := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd_pos hd1 hβ1.le
      calc v ≤ L * d := hvL
        _ ≤ L * d ^ β := mul_le_mul_of_nonneg_left hpow hL
        _ ≤ max (2 * B) L * d ^ β :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hd _)
  · push Not at hd1
    have hpow : 1 ≤ d ^ β := Real.one_le_rpow hd1.le hβ0.le
    calc v ≤ 2 * B := hvB
      _ ≤ 2 * B * d ^ β := le_mul_of_one_le_right (by linarith) hpow
      _ ≤ max (2 * B) L * d ^ β :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd _)

private lemma prod_holder_bound {β d B₁ H₁ B₂ H₂ a₁ a₂ b₁ b₂ : ℝ}
    (hB₁ : 0 ≤ B₁) (ha₁ : |a₁| ≤ B₁) (hb₂ : |b₂| ≤ B₂)
    (hda : |a₁ - a₂| ≤ H₁ * d ^ β) (hdb : |b₁ - b₂| ≤ H₂ * d ^ β) :
    |a₁ * b₁ - a₂ * b₂| ≤ (B₁ * H₂ + H₁ * B₂) * d ^ β := by
  have hsplit : a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ := by ring
  rw [hsplit]
  calc |a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂|
      ≤ |a₁ * (b₁ - b₂)| + |(a₁ - a₂) * b₂| := abs_add_le _ _
    _ = |a₁| * |b₁ - b₂| + |a₁ - a₂| * |b₂| := by rw [abs_mul, abs_mul]
    _ ≤ B₁ * (H₂ * d ^ β) + (H₁ * d ^ β) * B₂ := add_le_add
        (mul_le_mul ha₁ hdb (abs_nonneg _) hB₁)
        (mul_le_mul hda hb₂ (abs_nonneg _) (by
          have := (abs_nonneg (a₁ - a₂)).trans hda; exact this))
    _ = (B₁ * H₂ + H₁ * B₂) * d ^ β := by ring

private lemma grad_holder_of_memC2Beta (hn : 0 < n) {r β C_w : ℝ} {I : Set ℝ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_cd : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩
        {y | 0 ≤ y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ I,
      ContDiffAt ℝ 2 (fun y ↦ w y z.2) z.1)
    (hw_c2 : MemParabolicHolderC2Beta β C_w
      ((closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩
        {y | 0 ≤ y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ I) w) :
    ∀ k : Fin n,
      ∀ z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩
          {y | 0 ≤ y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ I,
      ∀ z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩
          {y | 0 ≤ y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ I,
      |gradient (fun y ↦ w y z₁.2) z₁.1 k - gradient (fun y ↦ w y z₂.2) z₂.1 k| ≤
        (max 2 (n : ℝ) + 2) * C_w * parabolicDist z₁ z₂ ^ β := by
  let S_y : Set (EuclideanSpace ℝ (Fin n)) :=
    closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩ {y | 0 ≤ y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}
  obtain ⟨hβ0, hβ1, hCw, hpt, _, _, hgt, _⟩ := memParabolicHolderC2Beta_iff.mp hw_c2
  have hS_conv : Convex ℝ S_y :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) r).inter
      (convex_halfSpace_ge
        (EuclideanSpace.proj (𝕜 := ℝ) (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n)).isLinear 0)
  intro k z₁ hz₁ z₂ hz₂
  have hd_nn : 0 ≤ parabolicDist z₁ z₂ := parabolicDist_nonneg z₁ z₂
  have h12_mem : (z₂.1, z₁.2) ∈ S_y ×ˢ I := ⟨hz₂.1, hz₁.2⟩
  have hcoord_le : ∀ z ∈ S_y ×ˢ I, |gradient (fun y ↦ w y z.2) z.1 k| ≤ C_w := fun z hz ↦ by
    have := PiLp.norm_apply_le (gradient (fun y ↦ w y z.2) z.1) k
    rw [Real.norm_eq_abs] at this
    exact this.trans (hpt z hz).2.1
  have hspace_lip : |gradient (fun y ↦ w y z₁.2) z₁.1 k - gradient (fun y ↦ w y z₁.2) z₂.1 k| ≤
      (n : ℝ) * C_w * ‖z₁.1 - z₂.1‖ := by
    have hdiff : ∀ y ∈ S_y, DifferentiableAt ℝ (fun y' ↦ gradient (fun q ↦ w q z₁.2) y' k) y := by
      intro y hy
      have hcd := hw_cd (y, z₁.2) ⟨hy, hz₁.2⟩
      have h1 : (fun y' ↦ gradient (fun q ↦ w q z₁.2) y' k) =
          fun y' ↦ fderiv ℝ (fun q ↦ w q z₁.2) y' (EuclideanSpace.single k 1) := by
        ext y'; exact gradient_coord_eq_fderiv _ _ _
      rw [h1]
      exact ((hcd.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const _)
    have hfd_bd : ∀ y ∈ S_y,
        ‖fderiv ℝ (fun y' ↦ gradient (fun q ↦ w q z₁.2) y' k) y‖ ≤ (n : ℝ) * C_w := by
      intro y hy
      have hcd := hw_cd (y, z₁.2) ⟨hy, hz₁.2⟩
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have h1 : (fun y' ↦ gradient (fun q ↦ w q z₁.2) y' k) =
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)) ∘
            (fderiv ℝ (fun q ↦ w q z₁.2)) := by
        ext y'; exact gradient_coord_eq_fderiv _ _ _
      have hfd_eq : fderiv ℝ (fun y' ↦ gradient (fun q ↦ w q z₁.2) y' k) y v =
          ∑ i : Fin n, v i * hessianMatrix (fun q ↦ w q z₁.2) y i k := by
        conv_lhs => rw [basis_decomp v]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul]
        congr 1
        rw [h1, hessianMatrix_apply]
        have hclm := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).hasFDerivAt.comp y
          ((hcd.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
        rw [hclm.fderiv]; rfl
      rw [hfd_eq, Real.norm_eq_abs]
      calc |∑ i : Fin n, v i * hessianMatrix (fun q ↦ w q z₁.2) y i k|
          ≤ ∑ i : Fin n, |v i * hessianMatrix (fun q ↦ w q z₁.2) y i k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, ‖v‖ * C_w := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          have hvi : |v i| ≤ ‖v‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
          exact mul_le_mul hvi ((hpt (y, z₁.2) ⟨hy, hz₁.2⟩).2.2.2 i k)
            (abs_nonneg _) (norm_nonneg _)
        _ = (n : ℝ) * C_w * ‖v‖ := by simp [Finset.sum_const]; ring
    have hmvt := hS_conv.norm_image_sub_le_of_norm_fderiv_le hdiff hfd_bd hz₂.1 hz₁.1
    simpa only [Real.norm_eq_abs] using hmvt
  have hspace : |gradient (fun y ↦ w y z₁.2) z₁.1 k - gradient (fun y ↦ w y z₁.2) z₂.1 k| ≤
      max 2 (n : ℝ) * C_w * parabolicDist z₁ z₂ ^ β := by
    have h1 := holder_of_bound_lip hβ0 hβ1 hCw (by positivity : 0 ≤ (n : ℝ) * C_w) hd_nn
      (by
        calc |gradient (fun y ↦ w y z₁.2) z₁.1 k - gradient (fun y ↦ w y z₁.2) z₂.1 k|
            ≤ |gradient (fun y ↦ w y z₁.2) z₁.1 k| + |gradient (fun y ↦ w y z₁.2) z₂.1 k| :=
              abs_sub _ _
          _ ≤ C_w + C_w := add_le_add (hcoord_le z₁ hz₁) (hcoord_le (z₂.1, z₁.2) h12_mem)
          _ = 2 * C_w := by ring)
      (hspace_lip.trans (mul_le_mul_of_nonneg_left
        (by rw [parabolicDist_def]; linarith [Real.sqrt_nonneg |z₁.2 - z₂.2|])
        (by positivity)))
    have hmax : max (2 * C_w) ((n : ℝ) * C_w) = max 2 (n : ℝ) * C_w :=
      (max_mul_of_nonneg 2 (n : ℝ) hCw).symm
    rwa [hmax] at h1
  have htime : |gradient (fun y ↦ w y z₁.2) z₂.1 k - gradient (fun y ↦ w y z₂.2) z₂.1 k| ≤
      2 * C_w * parabolicDist z₁ z₂ ^ β := by
    have ht1 : |gradient (fun y ↦ w y z₁.2) z₂.1 k - gradient (fun y ↦ w y z₂.2) z₂.1 k| ≤
        C_w * |z₁.2 - z₂.2| ^ ((1 + β) / 2) := by
      have hcoord : |gradient (fun y ↦ w y z₁.2) z₂.1 k - gradient (fun y ↦ w y z₂.2) z₂.1 k| ≤
          ‖gradient (fun y ↦ w y z₁.2) z₂.1 - gradient (fun y ↦ w y z₂.2) z₂.1‖ := by
        simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
          PiLp.norm_apply_le (gradient (fun y ↦ w y z₁.2) z₂.1 - gradient (fun y ↦ w y z₂.2) z₂.1) k
      exact hcoord.trans (hgt z₂.1 z₁.2 z₂.2 h12_mem hz₂)
    have hsqrt_le : Real.sqrt |z₁.2 - z₂.2| ≤ parabolicDist z₁ z₂ := by
      rw [parabolicDist_def]; linarith [norm_nonneg (z₁.1 - z₂.1)]
    have hrpow_eq : |z₁.2 - z₂.2| ^ ((1 + β) / 2) = (Real.sqrt |z₁.2 - z₂.2|) ^ (1 + β) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; ring
    by_cases hd1 : parabolicDist z₁ z₂ ≤ 1
    · have hpow1 : (Real.sqrt |z₁.2 - z₂.2|) ^ (1 + β) ≤ parabolicDist z₁ z₂ ^ (1 + β) :=
        Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt_le (by linarith)
      have hpow2 : parabolicDist z₁ z₂ ^ (1 + β) ≤ parabolicDist z₁ z₂ ^ β := by
        by_cases hd0 : parabolicDist z₁ z₂ = 0
        · rw [hd0, Real.zero_rpow (by linarith), Real.zero_rpow hβ0.ne']
        · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hd_nn (Ne.symm hd0)) hd1
            (by linarith)
      calc |gradient (fun y ↦ w y z₁.2) z₂.1 k - gradient (fun y ↦ w y z₂.2) z₂.1 k|
          ≤ C_w * (Real.sqrt |z₁.2 - z₂.2|) ^ (1 + β) := hrpow_eq ▸ ht1
        _ ≤ C_w * parabolicDist z₁ z₂ ^ β := mul_le_mul_of_nonneg_left (hpow1.trans hpow2) hCw
        _ ≤ 2 * C_w * parabolicDist z₁ z₂ ^ β := by
          nlinarith [Real.rpow_nonneg hd_nn β]
    · push Not at hd1
      have hpow : 1 ≤ parabolicDist z₁ z₂ ^ β := Real.one_le_rpow hd1.le hβ0.le
      calc |gradient (fun y ↦ w y z₁.2) z₂.1 k - gradient (fun y ↦ w y z₂.2) z₂.1 k|
          ≤ |gradient (fun y ↦ w y z₁.2) z₂.1 k| + |gradient (fun y ↦ w y z₂.2) z₂.1 k| :=
            abs_sub _ _
        _ ≤ C_w + C_w := add_le_add (hcoord_le (z₂.1, z₁.2) h12_mem) (hcoord_le z₂ hz₂)
        _ = 2 * C_w := by ring
        _ ≤ 2 * C_w * parabolicDist z₁ z₂ ^ β := le_mul_of_one_le_right (by linarith) hpow
  calc |gradient (fun y ↦ w y z₁.2) z₁.1 k - gradient (fun y ↦ w y z₂.2) z₂.1 k|
      ≤ |gradient (fun y ↦ w y z₁.2) z₁.1 k - gradient (fun y ↦ w y z₁.2) z₂.1 k| +
        |gradient (fun y ↦ w y z₁.2) z₂.1 k - gradient (fun y ↦ w y z₂.2) z₂.1 k| :=
        abs_sub_le _ _ _
    _ ≤ max 2 (n : ℝ) * C_w * parabolicDist z₁ z₂ ^ β + 2 * C_w * parabolicDist z₁ z₂ ^ β :=
      add_le_add hspace htime
    _ = (max 2 (n : ℝ) + 2) * C_w * parabolicDist z₁ z₂ ^ β := by ring

private lemma chart_c2beta_geom_bounds (hn : 0 < n)
    {Q U_collar : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (C : BoundaryChart hn Q U_collar x₀) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ g x) :
    ∃ (L_Φ B_g B_dg B_J B_H B_d2g : ℝ),
      1 ≤ L_Φ ∧ 0 ≤ B_g ∧ 0 ≤ B_dg ∧ 1 ≤ B_J ∧ 0 ≤ B_H ∧ 0 ≤ B_d2g ∧
      (∀ y₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R,
        ∀ y₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R,
          ‖y₁ - y₂‖ ≤ L_Φ * ‖C.e.symm y₁ - C.e.symm y₂‖) ∧
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R, |chartG C g y| ≤ B_g ∧
        ∀ y' ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R,
          |chartG C g y - chartG C g y'| ≤ B_g * ‖y - y'‖) ∧
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R, ‖chartGradG C g y‖ ≤ B_dg) ∧
      (∀ k i : Fin n, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R,
        |chartJ C y k i| ≤ B_J ∧ ∀ y' ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R,
          |chartJ C y k i - chartJ C y' k i| ≤ B_J * ‖y - y'‖) ∧
      (∀ k i j : Fin n, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R,
        |chartH C y k i j| ≤ B_H ∧ ∀ y' ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R,
          |chartH C y k i j - chartH C y' k i j| ≤ B_H * ‖y - y'‖) ∧
      (∀ i j : Fin n, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R,
        |chartHessG C g i j y| ≤ B_d2g ∧ ∀ y' ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R,
          |chartHessG C g i j y - chartHessG C g i j y'| ≤ B_d2g * ‖y - y'‖) := by
  have hball_comp : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R) :=
    isCompact_closedBall 0 C.R
  have himg_comp : IsCompact (C.e.symm '' closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R) :=
    hball_comp.image_of_continuousOn fun y hy ↦
      (C.symm_cd y (C.closedBall_sub_ball le_rfl hy)).continuousAt.continuousWithinAt
  obtain ⟨R_K, hRK_sub⟩ := himg_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  obtain ⟨B_Φ, hBΦ⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R_K)
    |>.exists_bound_of_continuousOn (C.toFun_cd.continuous_fderiv (by simp)).continuousOn
  have hLΦ_ge : 1 ≤ max 1 B_Φ := le_max_left _ _
  have hLΦ_y : ∀ y₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R,
      ∀ y₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R,
        ‖y₁ - y₂‖ ≤ max 1 B_Φ * ‖C.e.symm y₁ - C.e.symm y₂‖ := fun y₁ hy₁ y₂ hy₂ ↦ by
    have hmvt := (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) R_K)
      |>.norm_image_sub_le_of_norm_fderiv_le (C := max 1 B_Φ)
      (fun x _ ↦ C.toFun_cd.differentiable (by simp) x)
      (fun x hx ↦ (hBΦ x hx).trans (le_max_right _ _))
      (hRK_sub ⟨y₂, hy₂, rfl⟩) (hRK_sub ⟨y₁, hy₁, rfl⟩)
    rwa [C.toFun_symm (C.closedBall_sub_ball le_rfl hy₁),
      C.toFun_symm (C.closedBall_sub_ball le_rfl hy₂)] at hmvt
  have hgeom_ex : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ ∞ f →
      ∃ B ≥ 0, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R, |f y| ≤ B ∧
        ∀ y' ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R,
          |f y - f y'| ≤ B * ‖y - y'‖ := fun f hf ↦ by
    obtain ⟨B₀, hB₀⟩ := hball_comp.exists_bound_of_continuousOn hf.continuous.continuousOn
    obtain ⟨B₁, hB₁⟩ := hball_comp.exists_bound_of_continuousOn
      (hf.continuous_fderiv (by simp)).continuousOn
    let B : ℝ := max 0 (max B₀ B₁)
    refine ⟨B, le_max_left _ _, fun y hy ↦ ⟨?_, fun y' hy' ↦ ?_⟩⟩
    · have h1 := hB₀ y hy
      rw [Real.norm_eq_abs] at h1
      exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hmvt := (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R)
        |>.norm_image_sub_le_of_norm_fderiv_le (C := B) (fun z _ ↦ hf.differentiable (by simp) z)
        (fun z hz ↦ (hB₁ z hz).trans ((le_max_right _ _).trans (le_max_right _ _))) hy' hy
      simpa only [Real.norm_eq_abs] using hmvt
  obtain ⟨B_g, hBg_nn, hBg⟩ := hgeom_ex (chartG C g) (contDiff_chartG C hg)
  obtain ⟨B_dg0, hBdg0⟩ := hball_comp.exists_bound_of_continuousOn
    (contDiff_chartGradG C hg).continuous.continuousOn
  choose B_ki hBki_nn hBki using fun p : Fin n × Fin n ↦
    hgeom_ex (fun y ↦ chartJ C y p.1 p.2) (contDiff_chartJ C p.1 p.2)
  choose B_kij hBkij_nn hBkij using fun p : Fin n × Fin n × Fin n ↦
    hgeom_ex (fun y ↦ chartH C y p.1 p.2.1 p.2.2) (contDiff_chartH C p.1 p.2.1 p.2.2)
  choose B_ij hBij_nn hBij using fun p : Fin n × Fin n ↦
    hgeom_ex (chartHessG C g p.1 p.2) (contDiff_chartHessG C hg p.1 p.2)
  refine ⟨max 1 B_Φ, B_g, max 0 B_dg0, 1 + ∑ p, B_ki p, ∑ p, B_kij p, ∑ p, B_ij p,
    hLΦ_ge, hBg_nn, le_max_left _ _, ?_, Finset.sum_nonneg fun p _ ↦ hBkij_nn p,
    Finset.sum_nonneg fun p _ ↦ hBij_nn p, hLΦ_y, hBg,
    fun y hy ↦ (hBdg0 y hy).trans (le_max_right _ _), ?_, ?_, ?_⟩
  · have hsum : 0 ≤ ∑ p : Fin n × Fin n, B_ki p := Finset.sum_nonneg fun p _ ↦ hBki_nn p
    linarith
  · intro k i y hy
    have hle : B_ki (k, i) ≤ 1 + ∑ p, B_ki p := by
      have := Finset.single_le_sum (f := B_ki) (fun p _ ↦ hBki_nn p) (Finset.mem_univ (k, i))
      linarith
    exact ⟨(hBki (k, i) y hy).1.trans hle, fun y' hy' ↦
      (hBki (k, i) y hy).2 y' hy' |>.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩
  · intro k i j y hy
    have hle : B_kij (k, i, j) ≤ ∑ p, B_kij p :=
      Finset.single_le_sum (f := B_kij) (fun p _ ↦ hBkij_nn p) (Finset.mem_univ (k, i, j))
    exact ⟨(hBkij (k, i, j) y hy).1.trans hle, fun y' hy' ↦
      (hBkij (k, i, j) y hy).2 y' hy' |>.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩
  · intro i j y hy
    have hle : B_ij (i, j) ≤ ∑ p, B_ij p :=
      Finset.single_le_sum (f := B_ij) (fun p _ ↦ hBij_nn p) (Finset.mem_univ (i, j))
    exact ⟨(hBij (i, j) y hy).1.trans hle, fun y' hy' ↦
      (hBij (i, j) y hy).2 y' hy' |>.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩

private lemma chart_c2beta_pt_aux (hn : 0 < n)
    {Q U_collar : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (C : BoundaryChart hn Q U_collar x₀) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ g x)
    {B_g B_dg B_J B_H B_d2g C_w K_u : ℝ}
    (hBg_nn : 0 ≤ B_g) (hBJ_ge : 1 ≤ B_J) (hBH_nn : 0 ≤ B_H) (hCw_nn : 0 ≤ C_w)
    (hK1 : 1 + B_g ≤ K_u) (hK2 : (n : ℝ) ^ 2 * B_J + B_dg ≤ K_u)
    (hK4 : (n : ℝ) ^ 2 * B_J ^ 2 + (n : ℝ) * B_H + B_d2g ≤ K_u)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {y : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hyR : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R)
    (hu2 : ContDiffAt ℝ 2 (fun x ↦ u x t) (C.e.symm y))
    (hBg : |chartG C g y| ≤ B_g) (hBdg : ‖chartGradG C g y‖ ≤ B_dg)
    (hBJ : ∀ k i : Fin n, |chartJ C y k i| ≤ B_J)
    (hBH : ∀ k i j : Fin n, |chartH C y k i j| ≤ B_H)
    (hBd2g : ∀ i j : Fin n, |chartHessG C g i j y| ≤ B_d2g)
    (hpt : |u (C.e.symm y) t - g (C.e.symm y)| ≤ C_w ∧
      ‖gradient (fun y' ↦ u (C.e.symm y') t - g (C.e.symm y')) y‖ ≤ C_w ∧
      |deriv (fun s ↦ u (C.e.symm y) s - g (C.e.symm y)) t| ≤ C_w ∧
      ∀ k l : Fin n, |hessianMatrix (fun y' ↦ u (C.e.symm y') t - g (C.e.symm y')) y k l| ≤ C_w) :
    |u (C.e.symm y) t| ≤ K_u * (C_w + 1) ∧
      ‖gradient (fun x ↦ u x t) (C.e.symm y)‖ ≤ K_u * (C_w + 1) ∧
      |deriv (u (C.e.symm y)) t| ≤ K_u * (C_w + 1) ∧
      ∀ i j : Fin n, |hessianMatrix (fun x ↦ u x t) (C.e.symm y) i j| ≤ K_u * (C_w + 1) := by
  let w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y' s ↦ u (C.e.symm y') s - g (C.e.symm y')
  have hcoord : ∀ k : Fin n, |gradient (fun y' ↦ w y' t) y k| ≤ C_w := fun k ↦ by
    have := PiLp.norm_apply_le (gradient (fun y' ↦ w y' t) y) k
    rw [Real.norm_eq_abs] at this
    exact this.trans hpt.2.1
  have hBdg_nn : 0 ≤ B_dg := (norm_nonneg _).trans hBdg
  have hBd2g_nn : 0 ≤ B_d2g := (abs_nonneg _).trans (hBd2g ⟨0, hn⟩ ⟨0, hn⟩)
  refine ⟨?_, ?_, ?_, fun i j ↦ ?_⟩
  · have hu_eq : u (C.e.symm y) t = w y t + chartG C g y := by
      rw [chartG_eq_of_mem_closedBall C g hyR]; dsimp only [w]; ring
    rw [hu_eq]
    calc |w y t + chartG C g y| ≤ |w y t| + |chartG C g y| := abs_add_le _ _
      _ ≤ C_w + B_g := add_le_add hpt.1 hBg
      _ ≤ (1 + B_g) * (C_w + 1) := by nlinarith
      _ ≤ K_u * (C_w + 1) := mul_le_mul_of_nonneg_right hK1 (by linarith)
  · rw [chart_grad_eq C hg hyR (hu2.of_le (by decide))]
    have hP : chartP C g y (gradient (fun y' ↦ w y' t) y) =
        (∑ i : Fin n, (∑ k : Fin n, chartJ C y k i * gradient (fun y' ↦ w y' t) y k) •
          EuclideanSpace.single i (1 : ℝ)) + chartGradG C g y := rfl
    rw [hP]
    calc ‖(∑ i : Fin n, (∑ k : Fin n, chartJ C y k i * gradient (fun y' ↦ w y' t) y k) •
            EuclideanSpace.single i (1 : ℝ)) + chartGradG C g y‖
        ≤ ‖∑ i : Fin n, (∑ k : Fin n, chartJ C y k i * gradient (fun y' ↦ w y' t) y k) •
            EuclideanSpace.single i (1 : ℝ)‖ + ‖chartGradG C g y‖ := norm_add_le _ _
      _ ≤ (∑ i : Fin n, ‖(∑ k : Fin n, chartJ C y k i * gradient (fun y' ↦ w y' t) y k) •
            EuclideanSpace.single i (1 : ℝ)‖) + B_dg :=
          add_le_add (norm_sum_le _ _) hBdg
      _ ≤ (∑ _i : Fin n, (n : ℝ) * (B_J * C_w)) + B_dg := by
        refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) le_rfl
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
        calc |∑ k : Fin n, chartJ C y k i * gradient (fun y' ↦ w y' t) y k|
            ≤ ∑ k : Fin n, |chartJ C y k i * gradient (fun y' ↦ w y' t) y k| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : Fin n, B_J * C_w := Finset.sum_le_sum fun k _ ↦ by
              rw [abs_mul]
              exact mul_le_mul (hBJ k i) (hcoord k) (abs_nonneg _) (by linarith)
          _ = (n : ℝ) * (B_J * C_w) := by simp [Finset.sum_const]
      _ = (n : ℝ) ^ 2 * B_J * C_w + B_dg := by simp [Finset.sum_const]; ring
      _ ≤ ((n : ℝ) ^ 2 * B_J + B_dg) * (C_w + 1) := by nlinarith [sq_nonneg (n : ℝ)]
      _ ≤ K_u * (C_w + 1) := mul_le_mul_of_nonneg_right hK2 (by linarith)
  · have hdt_eq : deriv (u (C.e.symm y)) t = deriv (w y) t := by
      have : w y = fun s ↦ u (C.e.symm y) s - g (C.e.symm y) := rfl
      rw [this, deriv_sub_const]
    rw [hdt_eq]
    calc |deriv (w y) t| ≤ C_w := hpt.2.2.1
      _ ≤ (1 + B_g) * (C_w + 1) := by nlinarith
      _ ≤ K_u * (C_w + 1) := mul_le_mul_of_nonneg_right hK1 (by linarith)
  · rw [chart_hess_eq C hg hyR hu2 i j]
    have h1 : |∑ k : Fin n, ∑ l : Fin n,
        chartJ C y k i * chartJ C y l j * hessianMatrix (fun y' ↦ w y' t) y k l| ≤
        (n : ℝ) ^ 2 * B_J ^ 2 * C_w := by
      calc _ ≤ ∑ k : Fin n, ∑ l : Fin n,
            |chartJ C y k i * chartJ C y l j * hessianMatrix (fun y' ↦ w y' t) y k l| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _k : Fin n, ∑ _l : Fin n, B_J ^ 2 * C_w :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ by
            rw [abs_mul, abs_mul, sq]
            exact mul_le_mul
              (mul_le_mul (hBJ k i) (hBJ l j) (abs_nonneg _) (by linarith))
              (hpt.2.2.2 k l) (abs_nonneg _) (by positivity)
        _ = (n : ℝ) ^ 2 * B_J ^ 2 * C_w := by simp [Finset.sum_const]; ring
    have h2 : |∑ k : Fin n, chartH C y k i j * gradient (fun y' ↦ w y' t) y k| ≤
        (n : ℝ) * B_H * C_w := by
      calc _ ≤ ∑ k : Fin n, |chartH C y k i j * gradient (fun y' ↦ w y' t) y k| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin n, B_H * C_w := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (hBH k i j) (hcoord k) (abs_nonneg _) hBH_nn
        _ = (n : ℝ) * B_H * C_w := by simp [Finset.sum_const]; ring
    calc |(_ + _) + _|
        ≤ |∑ k, ∑ l, chartJ C y k i * chartJ C y l j * hessianMatrix (fun y' ↦ w y' t) y k l| +
          |∑ k, chartH C y k i j * gradient (fun y' ↦ w y' t) y k| +
          |chartHessG C g i j y| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (n : ℝ) ^ 2 * B_J ^ 2 * C_w + (n : ℝ) * B_H * C_w + B_d2g :=
        add_le_add (add_le_add h1 h2) (hBd2g i j)
      _ ≤ ((n : ℝ) ^ 2 * B_J ^ 2 + (n : ℝ) * B_H + B_d2g) * (C_w + 1) := by
        nlinarith [sq_nonneg (n : ℝ), sq_nonneg B_J, Nat.cast_nonneg (α := ℝ) n]
      _ ≤ K_u * (C_w + 1) := mul_le_mul_of_nonneg_right hK4 (by linarith)

private lemma chart_c2beta_hess_holder_aux (hn : 0 < n)
    {Q U_collar : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (C : BoundaryChart hn Q U_collar x₀) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ g x)
    {β L_Φ L_β G_p B_J B_H B_d2g C_w K_u : ℝ}
    (hLΦ_ge : 1 ≤ L_Φ) (hLβ_nn : 0 ≤ L_β) (hGp_nn : 0 ≤ G_p)
    (hBJ_ge : 1 ≤ B_J) (hBH_nn : 0 ≤ B_H) (hBd2g_nn : 0 ≤ B_d2g) (hCw_nn : 0 ≤ C_w)
    (hK5 : (n : ℝ) ^ 2 * (B_J ^ 2 * L_β + 2 * B_J * (2 * B_J * L_Φ)) +
        (n : ℝ) * (B_H * G_p + 2 * B_H * L_Φ) + 2 * B_d2g * L_Φ ≤ K_u)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {y₁ y₂ : EuclideanSpace ℝ (Fin n)} {t₁ t₂ : ℝ}
    (hy1R : y₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R)
    (hy2R : y₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R)
    (hu1 : ContDiffAt ℝ 2 (fun x ↦ u x t₁) (C.e.symm y₁))
    (hu2 : ContDiffAt ℝ 2 (fun x ↦ u x t₂) (C.e.symm y₂))
    (hBJ1 : ∀ k i : Fin n, |chartJ C y₁ k i| ≤ B_J)
    (hBJ2 : ∀ k i : Fin n, |chartJ C y₂ k i| ≤ B_J)
    (hBJ_h : ∀ k i : Fin n, |chartJ C y₁ k i - chartJ C y₂ k i| ≤
      2 * B_J * L_Φ * parabolicDist (C.e.symm y₁, t₁) (C.e.symm y₂, t₂) ^ β)
    (hBH1 : ∀ k i j : Fin n, |chartH C y₁ k i j| ≤ B_H)
    (hBH_h : ∀ k i j : Fin n, |chartH C y₁ k i j - chartH C y₂ k i j| ≤
      2 * B_H * L_Φ * parabolicDist (C.e.symm y₁, t₁) (C.e.symm y₂, t₂) ^ β)
    (hBd2g_h : ∀ i j : Fin n, |chartHessG C g i j y₁ - chartHessG C g i j y₂| ≤
      2 * B_d2g * L_Φ * parabolicDist (C.e.symm y₁, t₁) (C.e.symm y₂, t₂) ^ β)
    (hw_d2_bd : ∀ k l : Fin n,
      |hessianMatrix (fun y' ↦ u (C.e.symm y') t₂ - g (C.e.symm y')) y₂ k l| ≤ C_w)
    (hw_d2_h : ∀ k l : Fin n,
      |hessianMatrix (fun y' ↦ u (C.e.symm y') t₁ - g (C.e.symm y')) y₁ k l -
        hessianMatrix (fun y' ↦ u (C.e.symm y') t₂ - g (C.e.symm y')) y₂ k l| ≤
        (C_w * L_β) * parabolicDist (C.e.symm y₁, t₁) (C.e.symm y₂, t₂) ^ β)
    (hw_g_bd : ∀ k : Fin n,
      |gradient (fun y' ↦ u (C.e.symm y') t₂ - g (C.e.symm y')) y₂ k| ≤ C_w)
    (hw_g_h : ∀ k : Fin n,
      |gradient (fun y' ↦ u (C.e.symm y') t₁ - g (C.e.symm y')) y₁ k -
        gradient (fun y' ↦ u (C.e.symm y') t₂ - g (C.e.symm y')) y₂ k| ≤
        (G_p * C_w) * parabolicDist (C.e.symm y₁, t₁) (C.e.symm y₂, t₂) ^ β) (i j : Fin n) :
    |hessianMatrix (fun x ↦ u x t₁) (C.e.symm y₁) i j -
      hessianMatrix (fun x ↦ u x t₂) (C.e.symm y₂) i j| ≤
      K_u * (C_w + 1) * parabolicDist (C.e.symm y₁, t₁) (C.e.symm y₂, t₂) ^ β := by
  let w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y' s ↦ u (C.e.symm y') s - g (C.e.symm y')
  set d := parabolicDist (C.e.symm y₁, t₁) (C.e.symm y₂, t₂)
  have hd_nn : 0 ≤ d := parabolicDist_nonneg _ _
  have hH_J2_nn : 0 ≤ 2 * B_J * (2 * B_J * L_Φ) := by positivity
  rw [chart_hess_eq C hg hy1R hu1 i j, chart_hess_eq C hg hy2R hu2 i j]
  have hsplit : ∀ A₁ B₁ C₁ A₂ B₂ C₂ : ℝ,
      (A₁ + B₁ + C₁) - (A₂ + B₂ + C₂) = (A₁ - A₂) + (B₁ - B₂) + (C₁ - C₂) := by intros; ring
  rw [hsplit]
  have hterm1 : |(∑ k : Fin n, ∑ l : Fin n,
        chartJ C y₁ k i * chartJ C y₁ l j * hessianMatrix (fun y' ↦ w y' t₁) y₁ k l) -
      (∑ k : Fin n, ∑ l : Fin n,
        chartJ C y₂ k i * chartJ C y₂ l j * hessianMatrix (fun y' ↦ w y' t₂) y₂ k l)| ≤
      (n : ℝ) ^ 2 * (B_J ^ 2 * L_β + 2 * B_J * (2 * B_J * L_Φ)) * C_w * d ^ β := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ k : Fin n, ∑ l : Fin n,
          |chartJ C y₁ k i * chartJ C y₁ l j * hessianMatrix (fun y' ↦ w y' t₁) y₁ k l -
            chartJ C y₂ k i * chartJ C y₂ l j * hessianMatrix (fun y' ↦ w y' t₂) y₂ k l| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, ∑ _l : Fin n,
            (B_J ^ 2 * L_β + 2 * B_J * (2 * B_J * L_Φ)) * C_w * d ^ β := by
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
        have hJJ_bd : |chartJ C y₁ k i * chartJ C y₁ l j| ≤ B_J ^ 2 := by
          rw [abs_mul, sq]
          exact mul_le_mul (hBJ1 k i) (hBJ1 l j) (abs_nonneg _) (by linarith)
        have hJJ_h : |chartJ C y₁ k i * chartJ C y₁ l j - chartJ C y₂ k i * chartJ C y₂ l j| ≤
            2 * B_J * (2 * B_J * L_Φ) * d ^ β := by
          have := prod_holder_bound (by linarith : 0 ≤ B_J) (hBJ1 k i) (hBJ2 l j)
            (hBJ_h k i) (hBJ_h l j)
          have hcoef : B_J * (2 * B_J * L_Φ) + 2 * B_J * L_Φ * B_J =
              2 * B_J * (2 * B_J * L_Φ) := by ring
          rwa [hcoef] at this
        have hpr2 := prod_holder_bound (by positivity : 0 ≤ B_J ^ 2)
          hJJ_bd (hw_d2_bd k l) hJJ_h (hw_d2_h k l)
        have hcoef : B_J ^ 2 * (C_w * L_β) + 2 * B_J * (2 * B_J * L_Φ) * C_w =
            (B_J ^ 2 * L_β + 2 * B_J * (2 * B_J * L_Φ)) * C_w := by ring
        rwa [hcoef] at hpr2
      _ = (n : ℝ) ^ 2 * (B_J ^ 2 * L_β + 2 * B_J * (2 * B_J * L_Φ)) * C_w * d ^ β := by
        simp [Finset.sum_const]; ring
  have hterm2 : |(∑ k : Fin n, chartH C y₁ k i j * gradient (fun y' ↦ w y' t₁) y₁ k) -
      (∑ k : Fin n, chartH C y₂ k i j * gradient (fun y' ↦ w y' t₂) y₂ k)| ≤
      (n : ℝ) * (B_H * G_p + 2 * B_H * L_Φ) * C_w * d ^ β := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ k : Fin n, |chartH C y₁ k i j * gradient (fun y' ↦ w y' t₁) y₁ k -
          chartH C y₂ k i j * gradient (fun y' ↦ w y' t₂) y₂ k| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, (B_H * G_p + 2 * B_H * L_Φ) * C_w * d ^ β :=
        Finset.sum_le_sum fun k _ ↦ by
          have hpr := prod_holder_bound hBH_nn (hBH1 k i j) (hw_g_bd k) (hBH_h k i j) (hw_g_h k)
          have hcoef : B_H * (G_p * C_w) + 2 * B_H * L_Φ * C_w =
              (B_H * G_p + 2 * B_H * L_Φ) * C_w := by ring
          rwa [hcoef] at hpr
      _ = (n : ℝ) * (B_H * G_p + 2 * B_H * L_Φ) * C_w * d ^ β := by
        simp [Finset.sum_const]; ring
  calc |_ + _ + _|
      ≤ |(_ - _)| + |(_ - _)| + |chartHessG C g i j y₁ - chartHessG C g i j y₂| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (n : ℝ) ^ 2 * (B_J ^ 2 * L_β + 2 * B_J * (2 * B_J * L_Φ)) * C_w * d ^ β +
        (n : ℝ) * (B_H * G_p + 2 * B_H * L_Φ) * C_w * d ^ β + 2 * B_d2g * L_Φ * d ^ β :=
        add_le_add (add_le_add hterm1 hterm2) (hBd2g_h i j)
    _ ≤ ((n : ℝ) ^ 2 * (B_J ^ 2 * L_β + 2 * B_J * (2 * B_J * L_Φ)) +
          (n : ℝ) * (B_H * G_p + 2 * B_H * L_Φ) + 2 * B_d2g * L_Φ) * (C_w + 1) * d ^ β := by
      have ha : 0 ≤ (n : ℝ) ^ 2 * (B_J ^ 2 * L_β + 2 * B_J * (2 * B_J * L_Φ)) := by positivity
      have hb : 0 ≤ (n : ℝ) * (B_H * G_p + 2 * B_H * L_Φ) := by positivity
      have hc : 0 ≤ 2 * B_d2g * L_Φ := by positivity
      have hsum :
          (n : ℝ) ^ 2 * (B_J ^ 2 * L_β + 2 * B_J * (2 * B_J * L_Φ)) * C_w +
          (n : ℝ) * (B_H * G_p + 2 * B_H * L_Φ) * C_w + 2 * B_d2g * L_Φ ≤
          ((n : ℝ) ^ 2 * (B_J ^ 2 * L_β + 2 * B_J * (2 * B_J * L_Φ)) +
            (n : ℝ) * (B_H * G_p + 2 * B_H * L_Φ) + 2 * B_d2g * L_Φ) * (C_w + 1) := by nlinarith
      have := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hd_nn β)
      linarith
    _ ≤ K_u * (C_w + 1) * d ^ β :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK5 (by linarith))
          (Real.rpow_nonneg hd_nn β)

/-- Back-transfer of parabolic `C^{2,β}` bounds from flattened coordinates to original coordinates.
-/
theorem memParabolicHolderC2Beta_of_chart (hn : 0 < n)
    {Q U_collar : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (C : BoundaryChart hn Q U_collar x₀) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ g x) {r β : ℝ}
    (hrR : r ≤ C.R) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ K_u ≥ 0, ∀ (I : Set ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (C_w : ℝ),
      let w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ u (C.e.symm y) s - g (C.e.symm y)
      let S_y : Set (EuclideanSpace ℝ (Fin n)) :=
        closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩
          {y | 0 ≤ y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}
      (∀ z ∈ (C.e.symm '' S_y) ×ˢ I, ContDiffAt ℝ 3 (uncurry u) z) →
      MemParabolicHolderC2Beta β C_w (S_y ×ˢ I) w →
      MemParabolicHolderC2Beta β (K_u * (C_w + 1)) ((C.e.symm '' S_y) ×ˢ I) u := by
  obtain ⟨L_Φ, B_g, B_dg, B_J, B_H, B_d2g, hLΦ_ge, hBg_nn, hBdg_nn, hBJ_ge, hBH_nn, hBd2g_nn,
    hLΦ_y, hBg, hBdg, hBJ, hBH, hBd2g⟩ := chart_c2beta_geom_bounds hn C hg
  set L_β : ℝ := L_Φ ^ β
  have hLβ_ge : 1 ≤ L_β := Real.one_le_rpow hLΦ_ge hβ0.le
  set G_p : ℝ := (max 2 (n : ℝ) + 2) * L_β
  set K_u : ℝ := max (1 + B_g) (max ((n : ℝ) ^ 2 * B_J + B_dg)
    (max L_β (max ((n : ℝ) ^ 2 * B_J ^ 2 + (n : ℝ) * B_H + B_d2g)
      ((n : ℝ) ^ 2 * (B_J ^ 2 * L_β + 2 * B_J * (2 * B_J * L_Φ)) +
        (n : ℝ) * (B_H * G_p + 2 * B_H * L_Φ) + 2 * B_d2g * L_Φ))))
  have hK1 : 1 + B_g ≤ K_u := le_max_left _ _
  have hK2 : (n : ℝ) ^ 2 * B_J + B_dg ≤ K_u := (le_max_left _ _).trans (le_max_right _ _)
  have hK3 : L_β ≤ K_u := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hK4 : (n : ℝ) ^ 2 * B_J ^ 2 + (n : ℝ) * B_H + B_d2g ≤ K_u :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hK5 : (n : ℝ) ^ 2 * (B_J ^ 2 * L_β + 2 * B_J * (2 * B_J * L_Φ)) +
      (n : ℝ) * (B_H * G_p + 2 * B_H * L_Φ) + 2 * B_d2g * L_Φ ≤ K_u :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hKu_nn : 0 ≤ K_u := (by linarith : (0 : ℝ) ≤ 1 + B_g).trans hK1
  refine ⟨K_u, hKu_nn, fun I u C_w hu_cd hw_c2 ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ u (C.e.symm y) s - g (C.e.symm y)
  let S_y' : Set (EuclideanSpace ℝ (Fin n)) :=
    closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩
      {y | 0 ≤ y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}
  obtain ⟨_, _, hCw_nn, hpt, hdt_h, hhess_h, hgt_h, _⟩ := memParabolicHolderC2Beta_iff.mp hw_c2
  have hSy_R : ∀ y ∈ S_y', y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R := fun y hy ↦
    closedBall_subset_closedBall hrR hy.1
  have hpar_dist_le : ∀ y₁ ∈ S_y', ∀ y₂ ∈ S_y', ∀ t₁ t₂ : ℝ,
      parabolicDist (y₁, t₁) (y₂, t₂) ≤
        L_Φ * parabolicDist (C.e.symm y₁, t₁) (C.e.symm y₂, t₂) := fun y₁ hy₁ y₂ hy₂ t₁ t₂ ↦ by
    have hnorm := hLΦ_y y₁ (hSy_R y₁ hy₁) y₂ (hSy_R y₂ hy₂)
    rw [parabolicDist_def, parabolicDist_def]
    nlinarith [Real.sqrt_nonneg |t₁ - t₂|]
  have hpar_rpow_le : ∀ y₁ ∈ S_y', ∀ y₂ ∈ S_y', ∀ t₁ t₂ : ℝ,
      parabolicDist (y₁, t₁) (y₂, t₂) ^ β ≤
        L_β * parabolicDist (C.e.symm y₁, t₁) (C.e.symm y₂, t₂) ^ β := fun y₁ hy₁ y₂ hy₂ t₁ t₂ ↦ by
    have h1 := Real.rpow_le_rpow (parabolicDist_nonneg _ _)
      (hpar_dist_le y₁ hy₁ y₂ hy₂ t₁ t₂) hβ0.le
    rwa [Real.mul_rpow (by linarith) (parabolicDist_nonneg _ _)] at h1
  have hlip_to_holder : ∀ {B : ℝ}, 0 ≤ B → ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ},
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R,
        |f y| ≤ B ∧ ∀ y' ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R,
          |f y - f y'| ≤ B * ‖y - y'‖) →
      ∀ y₁ ∈ S_y', ∀ y₂ ∈ S_y', ∀ t₁ t₂ : ℝ,
        |f y₁ - f y₂| ≤ (2 * B * L_Φ) *
          parabolicDist (C.e.symm y₁, t₁) (C.e.symm y₂, t₂) ^ β := by
    intro B hB f hf y₁ hy₁ y₂ hy₂ t₁ t₂
    have hy1R := hSy_R y₁ hy₁
    have hy2R := hSy_R y₂ hy₂
    have hdist_y : ‖y₁ - y₂‖ ≤ L_Φ * parabolicDist (C.e.symm y₁, t₁) (C.e.symm y₂, t₂) := by
      have h1 := hpar_dist_le y₁ hy₁ y₂ hy₂ t₁ t₂
      rw [parabolicDist_def] at h1
      linarith [Real.sqrt_nonneg |t₁ - t₂|]
    have h1 := holder_of_bound_lip hβ0 hβ1 hB (by positivity : 0 ≤ B * L_Φ)
      (parabolicDist_nonneg _ _)
      ((abs_sub _ _).trans (by linarith [(hf y₁ hy1R).1, (hf y₂ hy2R).1]))
      (((hf y₁ hy1R).2 y₂ hy2R).trans (by
        calc B * ‖y₁ - y₂‖ ≤ B * (L_Φ * parabolicDist (C.e.symm y₁, t₁) (C.e.symm y₂, t₂)) :=
              mul_le_mul_of_nonneg_left hdist_y hB
          _ = B * L_Φ * parabolicDist (C.e.symm y₁, t₁) (C.e.symm y₂, t₂) := by ring))
    have hmax : max (2 * B) (B * L_Φ) ≤ 2 * B * L_Φ := max_le (by nlinarith) (by nlinarith)
    exact h1.trans (mul_le_mul_of_nonneg_right hmax (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
  have hgrad_y_cd : ∀ y ∈ S_y', ∀ t ∈ I,
      ContDiffAt ℝ 2 (fun x ↦ u x t) (C.e.symm y) := fun y hy t ht ↦
    (contDiffAt_space_of_uncurry (hu_cd (C.e.symm y, t) ⟨⟨y, hy, rfl⟩, ht⟩)).of_le (by decide)
  have hgrad_h := grad_holder_of_memC2Beta hn (r := r) (I := I)
    (fun z hz ↦ by
      have hzb := C.closedBall_sub_ball le_rfl (hSy_R z.1 hz.1)
      exact ((hgrad_y_cd z.1 hz.1 z.2 hz.2).comp z.1 ((C.symm_cd z.1 hzb).of_le (by simp))).sub
        (((hg _ (C.symm_maps_U hzb)).of_le (by simp)).comp z.1
          ((C.symm_cd z.1 hzb).of_le (by simp))))
    hw_c2
  have hcoord_grad : ∀ y ∈ S_y', ∀ t ∈ I, ∀ k : Fin n,
      |gradient (fun y' ↦ w y' t) y k| ≤ C_w := fun y hy t ht k ↦ by
    have := PiLp.norm_apply_le (gradient (fun y' ↦ w y' t) y) k
    rw [Real.norm_eq_abs] at this
    exact this.trans (hpt (y, t) ⟨hy, ht⟩).2.1
  refine memParabolicHolderC2Beta_iff.mpr ⟨hβ0, hβ1, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, t⟩ ⟨⟨y, hy, rfl⟩, ht⟩
    have hyR := hSy_R y hy
    exact chart_c2beta_pt_aux hn C hg hBg_nn hBJ_ge hBH_nn hCw_nn hK1 hK2 hK4 hyR
      (hgrad_y_cd y hy t ht) (hBg y hyR).1 (hBdg y hyR) (fun k i ↦ (hBJ k i y hyR).1)
      (fun k i j ↦ (hBH k i j y hyR).1) (fun i j ↦ (hBd2g i j y hyR).1) (hpt (y, t) ⟨hy, ht⟩)
  · rintro ⟨x₁, t₁⟩ ⟨⟨y₁, hy₁, rfl⟩, ht₁⟩ ⟨x₂, t₂⟩ ⟨⟨y₂, hy₂, rfl⟩, ht₂⟩
    have hdt1 : deriv (u (C.e.symm y₁)) t₁ = deriv (w y₁) t₁ := by
      have : w y₁ = fun s ↦ u (C.e.symm y₁) s - g (C.e.symm y₁) := rfl
      rw [this, deriv_sub_const]
    have hdt2 : deriv (u (C.e.symm y₂)) t₂ = deriv (w y₂) t₂ := by
      have : w y₂ = fun s ↦ u (C.e.symm y₂) s - g (C.e.symm y₂) := rfl
      rw [this, deriv_sub_const]
    rw [hdt1, hdt2]
    calc |deriv (w y₁) t₁ - deriv (w y₂) t₂|
        ≤ C_w * parabolicDist (y₁, t₁) (y₂, t₂) ^ β :=
          hdt_h (y₁, t₁) ⟨hy₁, ht₁⟩ (y₂, t₂) ⟨hy₂, ht₂⟩
      _ ≤ C_w * (L_β * parabolicDist (C.e.symm y₁, t₁) (C.e.symm y₂, t₂) ^ β) :=
          mul_le_mul_of_nonneg_left (hpar_rpow_le y₁ hy₁ y₂ hy₂ t₁ t₂) hCw_nn
      _ = L_β * C_w * parabolicDist (C.e.symm y₁, t₁) (C.e.symm y₂, t₂) ^ β := by ring
      _ ≤ K_u * (C_w + 1) * parabolicDist (C.e.symm y₁, t₁) (C.e.symm y₂, t₂) ^ β :=
          mul_le_mul_of_nonneg_right (by nlinarith)
            (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)
  · rintro ⟨x₁, t₁⟩ ⟨⟨y₁, hy₁, rfl⟩, ht₁⟩ ⟨x₂, t₂⟩ ⟨⟨y₂, hy₂, rfl⟩, ht₂⟩ i j
    have hy1R := hSy_R y₁ hy₁
    have hy2R := hSy_R y₂ hy₂
    exact chart_c2beta_hess_holder_aux hn C hg hLΦ_ge (by linarith) (by positivity)
      hBJ_ge hBH_nn hBd2g_nn hCw_nn hK5 hy1R hy2R
      (hgrad_y_cd y₁ hy₁ t₁ ht₁) (hgrad_y_cd y₂ hy₂ t₂ ht₂)
      (fun k i ↦ (hBJ k i y₁ hy1R).1) (fun k i ↦ (hBJ k i y₂ hy2R).1)
      (fun k i ↦ hlip_to_holder (by linarith) (hBJ k i) y₁ hy₁ y₂ hy₂ t₁ t₂)
      (fun k i j ↦ (hBH k i j y₁ hy1R).1)
      (fun k i j ↦ hlip_to_holder hBH_nn (hBH k i j) y₁ hy₁ y₂ hy₂ t₁ t₂)
      (fun i j ↦ hlip_to_holder hBd2g_nn (hBd2g i j) y₁ hy₁ y₂ hy₂ t₁ t₂)
      (fun k l ↦ (hpt (y₂, t₂) ⟨hy₂, ht₂⟩).2.2.2 k l)
      (fun k l ↦ by
        calc _ ≤ C_w * parabolicDist (y₁, t₁) (y₂, t₂) ^ β :=
              hhess_h (y₁, t₁) ⟨hy₁, ht₁⟩ (y₂, t₂) ⟨hy₂, ht₂⟩ k l
          _ ≤ C_w * (L_β * parabolicDist (C.e.symm y₁, t₁) (C.e.symm y₂, t₂) ^ β) :=
              mul_le_mul_of_nonneg_left (hpar_rpow_le y₁ hy₁ y₂ hy₂ t₁ t₂) hCw_nn
          _ = C_w * L_β * parabolicDist (C.e.symm y₁, t₁) (C.e.symm y₂, t₂) ^ β := by ring)
      (fun k ↦ hcoord_grad y₂ hy₂ t₂ ht₂ k)
      (fun k ↦ by
        calc _ ≤ (max 2 (n : ℝ) + 2) * C_w * parabolicDist (y₁, t₁) (y₂, t₂) ^ β :=
              hgrad_h k (y₁, t₁) ⟨hy₁, ht₁⟩ (y₂, t₂) ⟨hy₂, ht₂⟩
          _ ≤ (max 2 (n : ℝ) + 2) * C_w *
                (L_β * parabolicDist (C.e.symm y₁, t₁) (C.e.symm y₂, t₂) ^ β) :=
              mul_le_mul_of_nonneg_left (hpar_rpow_le y₁ hy₁ y₂ hy₂ t₁ t₂) (by positivity)
          _ = G_p * C_w * parabolicDist (C.e.symm y₁, t₁) (C.e.symm y₂, t₂) ^ β := by ring)
      i j
  · rintro x t₁ t₂ ⟨⟨y, hy, rfl⟩, ht₁⟩ ⟨⟨y', hy', hy_eq⟩, ht₂⟩
    have hyR := hSy_R y hy
    have hy'R := hSy_R y' hy'
    have hy_same : y' = y := by
      have h1 := congr_arg C.e hy_eq
      rw [C.toFun_symm (C.closedBall_sub_ball le_rfl hyR),
        C.toFun_symm (C.closedBall_sub_ball le_rfl hy'R)] at h1
      exact h1
    subst y'
    rw [chart_grad_eq C hg hyR ((hgrad_y_cd y hy t₁ ht₁).of_le (by decide)),
      chart_grad_eq C hg hyR ((hgrad_y_cd y hy t₂ ht₂).of_le (by decide))]
    have hP (s : ℝ) : chartP C g y (gradient (fun y' ↦ w y' s) y) =
        (∑ i : Fin n, (∑ k : Fin n, chartJ C y k i * gradient (fun y' ↦ w y' s) y k) •
          EuclideanSpace.single i (1 : ℝ)) + chartGradG C g y := rfl
    rw [hP t₁, hP t₂, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    calc ‖∑ i : Fin n,
          ((∑ k : Fin n, chartJ C y k i * gradient (fun y' ↦ w y' t₁) y k) •
              EuclideanSpace.single i (1 : ℝ) -
            (∑ k : Fin n, chartJ C y k i * gradient (fun y' ↦ w y' t₂) y k) •
              EuclideanSpace.single i (1 : ℝ))‖
        ≤ ∑ i : Fin n,
          ‖(∑ k : Fin n, chartJ C y k i *
              (gradient (fun y' ↦ w y' t₁) y k - gradient (fun y' ↦ w y' t₂) y k)) •
            EuclideanSpace.single i (1 : ℝ)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [← sub_smul, ← Finset.sum_sub_distrib]
          simp_rw [← mul_sub]; exact le_rfl
      _ ≤ ∑ _i : Fin n, (n : ℝ) * (B_J * (C_w * |t₁ - t₂| ^ ((1 + β) / 2))) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
        calc |∑ k : Fin n, chartJ C y k i *
              (gradient (fun y' ↦ w y' t₁) y k - gradient (fun y' ↦ w y' t₂) y k)|
            ≤ ∑ k : Fin n, |chartJ C y k i| *
              |gradient (fun y' ↦ w y' t₁) y k - gradient (fun y' ↦ w y' t₂) y k| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
              rw [abs_mul]
          _ ≤ ∑ _k : Fin n, B_J * (C_w * |t₁ - t₂| ^ ((1 + β) / 2)) :=
            Finset.sum_le_sum fun k _ ↦ by
              have hkd : |gradient (fun y' ↦ w y' t₁) y k - gradient (fun y' ↦ w y' t₂) y k| ≤
                  C_w * |t₁ - t₂| ^ ((1 + β) / 2) := by
                have hc : |gradient (fun y' ↦ w y' t₁) y k - gradient (fun y' ↦ w y' t₂) y k| ≤
                    ‖gradient (fun y' ↦ w y' t₁) y - gradient (fun y' ↦ w y' t₂) y‖ := by
                  simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
                    PiLp.norm_apply_le (gradient (fun y' ↦ w y' t₁) y -
                      gradient (fun y' ↦ w y' t₂) y) k
                exact hc.trans (hgt_h y t₁ t₂ ⟨hy, ht₁⟩ ⟨hy, ht₂⟩)
              exact mul_le_mul (hBJ k i y hyR).1 hkd (abs_nonneg _) (by linarith)
          _ = (n : ℝ) * (B_J * (C_w * |t₁ - t₂| ^ ((1 + β) / 2))) := by simp [Finset.sum_const]
      _ = (n : ℝ) ^ 2 * B_J * C_w * |t₁ - t₂| ^ ((1 + β) / 2) := by simp [Finset.sum_const]; ring
      _ ≤ K_u * (C_w + 1) * |t₁ - t₂| ^ ((1 + β) / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
        have h1 : (n : ℝ) ^ 2 * B_J * C_w ≤ ((n : ℝ) ^ 2 * B_J + B_dg) * (C_w + 1) := by
          have hnn : 0 ≤ (n : ℝ) ^ 2 * B_J := by positivity
          nlinarith
        exact h1.trans (mul_le_mul_of_nonneg_right hK2 (by linarith))
  · rintro ⟨x, t⟩ ⟨⟨y, hy, rfl⟩, ht⟩
    exact ⟨(hu_cd (C.e.symm y, t) ⟨⟨y, hy, rfl⟩, ht⟩).of_le (by decide), hgrad_y_cd y hy t ht⟩

private lemma iteratedFDeriv_map_fst_time_shift {Φ : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n)} (hΦ : ContDiff ℝ ∞ Φ) {i : ℕ} (hi : 1 ≤ i)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    iteratedFDeriv ℝ i (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ (Φ z.1, z.2)) (x, t) =
      iteratedFDeriv ℝ i (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ (Φ z.1, z.2)) (x, 0) := by
  let F : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ := fun z ↦ (Φ z.1, z.2)
  have hF_cd : ContDiff ℝ ∞ F := (hΦ.comp contDiff_fst).prodMk contDiff_snd
  have hshift : (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ F (z + (0, t))) =
      F + fun _ ↦ (0, t) := by
    ext z <;> simp [F]
  have h1 : iteratedFDeriv ℝ i F (x, t) =
      iteratedFDeriv ℝ i (fun z ↦ F (z + (0, t))) (x, 0) := by
    have := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := F) i (0, t) (x, 0)
    simpa using this.symm
  rw [h1, hshift, iteratedFDeriv_add_apply (hF_cd.contDiffAt.of_le (by simp)) contDiffAt_const,
    iteratedFDeriv_const_of_ne (by omega : i ≠ 0), Pi.zero_apply, add_zero]

/-- Back-transfer of all-order `iteratedFDeriv` bounds from flattened coordinates to original
coordinates, with constants independent of `u` and `t`. -/
theorem norm_iteratedFDeriv_of_chart (hn : 0 < n)
    {Q U_collar : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (C : BoundaryChart hn Q U_collar x₀) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ g x) {r : ℝ} (hrR : r ≤ C.R) (m : ℕ) :
    ∃ A_m B_m : ℝ, 0 ≤ A_m ∧ 0 ≤ B_m ∧
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (C_w : ℝ), 0 ≤ C_w →
        let w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ u (C.e.symm y) s - g (C.e.symm y)
        ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r, ∀ t : ℝ,
          ContDiffAt ℝ m (uncurry u) (C.e.symm y, t) →
          (∀ i ≤ m, ‖iteratedFDeriv ℝ i (uncurry w) (y, t)‖ ≤ C_w) →
          ‖iteratedFDeriv ℝ m (uncurry u) (C.e.symm y, t)‖ ≤ A_m * C_w + B_m := by
  let Φ_st : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ := fun z ↦ (C.e z.1, z.2)
  have hΦ_st_cd : ContDiff ℝ ∞ Φ_st := (C.toFun_cd.comp contDiff_fst).prodMk contDiff_snd
  have hcomp_y : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
    isCompact_closedBall 0 r
  have hcomp_x : IsCompact (C.e.symm '' closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
    hcomp_y.image_of_continuousOn fun y hy ↦
      (C.symm_cd y (C.closedBall_sub_ball hrR hy)).continuousAt.continuousWithinAt
  have hD_ex : ∃ D ≥ 1, ∀ i : ℕ, 1 ≤ i → i ≤ m →
      ∀ x ∈ C.e.symm '' closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
        ‖iteratedFDeriv ℝ i Φ_st (x, 0)‖ ≤ D := by
    have hper : ∀ i : ℕ, ∃ B_i ≥ 0,
        ∀ x ∈ C.e.symm '' closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
          ‖iteratedFDeriv ℝ i Φ_st (x, 0)‖ ≤ B_i := fun i ↦ by
      have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ iteratedFDeriv ℝ i Φ_st (x, 0)) :=
        (hΦ_st_cd.continuous_iteratedFDeriv (by simp : (i : WithTop ℕ∞) ≤ ∞)).comp
          (continuous_id.prodMk continuous_const)
      obtain ⟨B, hB⟩ := hcomp_x.exists_bound_of_continuousOn hcont.continuousOn
      exact ⟨max 0 B, le_max_left _ _, fun x hx ↦ (hB x hx).trans (le_max_right _ _)⟩
    choose B_i hBi_nn hBi using hper
    let D : ℝ := 1 + ∑ i ∈ Finset.range (m + 1), B_i i
    have hD_ge1 : 1 ≤ D := by
      dsimp only [D]
      have hsum : 0 ≤ ∑ i ∈ Finset.range (m + 1), B_i i :=
        Finset.sum_nonneg fun i _ ↦ hBi_nn i
      linarith
    refine ⟨D, hD_ge1, fun i _ him x hx ↦ ?_⟩
    have hle : B_i i ≤ D := by
      dsimp only [D]
      have := Finset.single_le_sum (f := B_i) (fun j _ ↦ hBi_nn j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le him))
      linarith
    exact (hBi i x hx).trans hle
  obtain ⟨D, hD_ge, hD⟩ := hD_ex
  have hBg_ex : ∃ B_m ≥ 0, ∀ x ∈ C.e.symm '' closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
      ‖iteratedFDeriv ℝ m g x‖ ≤ B_m := by
    have hcont : ContinuousOn (iteratedFDeriv ℝ m g)
        (C.e.symm '' closedBall (0 : EuclideanSpace ℝ (Fin n)) r) := by
      rintro x ⟨y, hy, rfl⟩
      have hg_cd := hg _ (C.symm_maps_U (C.closedBall_sub_ball hrR hy))
      exact (hg_cd.iteratedFDeriv_right (m := 0) (i := m) (by simp)).continuousAt.continuousWithinAt
    obtain ⟨B, hB⟩ := hcomp_x.exists_bound_of_continuousOn hcont
    exact ⟨max 0 B, le_max_left _ _, fun x hx ↦ (hB x hx).trans (le_max_right _ _)⟩
  obtain ⟨B_m, hBm_nn, hBm⟩ := hBg_ex
  let A_m : ℝ := (m.factorial : ℝ) * D ^ m
  refine ⟨A_m, B_m, by positivity, hBm_nn, fun u C_w hCw y hy t hu_cd hw_bd ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y' s ↦ u (C.e.symm y') s - g (C.e.symm y')
  have hyb := C.closedBall_sub_ball hrR hy
  set x := C.e.symm y
  have hx_src : x ∈ C.e.source := C.symm_mem_source hyb
  have hΦx : C.e x = y := C.toFun_symm hyb
  have hg_cd : ContDiffAt ℝ ∞ g x := hg x (C.symm_maps_U hyb)
  have hev_u : uncurry u =ᶠ[𝓝 (x, t)] (uncurry w ∘ Φ_st) + (g ∘ Prod.fst) := by
    filter_upwards [(C.e.open_source.prod isOpen_univ).mem_nhds ⟨hx_src, mem_univ t⟩] with z hz
    simp only [uncurry, Pi.add_apply, Function.comp_apply, Φ_st, w, C.e.left_inv hz.1,
      sub_add_cancel]
  have hw_cd : ContDiffAt ℝ m (uncurry w) (y, t) := by
    have hψ_st : ContDiffAt ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ (C.e.symm z.1, z.2)) (y, t) :=
      ((C.symm_cd y hyb).comp (y, t) contDiffAt_fst).prodMk contDiffAt_snd
    exact (hu_cd.comp (y, t) (hψ_st.of_le (by simp))).sub
      (((hg_cd.of_le (by simp)).comp y ((C.symm_cd y hyb).of_le (by simp))).comp (y, t)
        contDiffAt_fst)
  have hcomp_cd : ContDiffAt ℝ m (uncurry w ∘ Φ_st) (x, t) :=
    (show ContDiffAt ℝ m (uncurry w) (C.e x, t) by rw [hΦx]; exact hw_cd).comp (x, t)
      (hΦ_st_cd.contDiffAt.of_le (by simp))
  have hgfst_cd : ContDiffAt ℝ m (g ∘ Prod.fst) (x, t) :=
    (hg_cd.of_le (by simp)).comp (x, t) contDiffAt_fst
  rw [hev_u.iteratedFDeriv ℝ m |>.eq_of_nhds, iteratedFDeriv_add_apply hcomp_cd hgfst_cd]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · obtain ⟨s, hs_nhds, hs_cd⟩ := hw_cd.contDiffOn (m := (m : ℕ)) (by simp) (by simp)
    obtain ⟨O_w, hOw_s, hOw_open, hyt_Ow⟩ := _root_.mem_nhds_iff.mp hs_nhds
    let O_u := Φ_st ⁻¹' O_w
    have hOu_open : IsOpen O_u := hOw_open.preimage hΦ_st_cd.continuous
    have hxt_Ou : (x, t) ∈ O_u := by
      change (C.e x, t) ∈ O_w; rw [hΦx]; exact hyt_Ow
    have hΦ_eq : Φ_st (x, t) = (y, t) := Prod.ext hΦx rfl
    have hcomp_bd := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ)
      (hs_cd.mono hOw_s) (hΦ_st_cd.contDiffOn.of_le (by simp)) le_rfl
      hOw_open.uniqueDiffOn hOu_open.uniqueDiffOn (mapsTo_preimage Φ_st O_w) hxt_Ou
      (C := C_w) (D := D)
      (fun i hi ↦ by
        rw [hΦ_eq, iteratedFDerivWithin_of_isOpen i hOw_open hyt_Ow]
        exact hw_bd i hi)
      (fun i hi1 him ↦ by
        rw [iteratedFDerivWithin_of_isOpen i hOu_open hxt_Ou,
          iteratedFDeriv_map_fst_time_shift C.toFun_cd hi1 x t]
        have hD_pow : D ≤ D ^ i := le_self_pow₀ hD_ge (by omega)
        exact (hD i hi1 him x ⟨y, hy, rfl⟩).trans hD_pow)
    rw [iteratedFDerivWithin_of_isOpen m hOu_open hxt_Ou] at hcomp_bd
    simpa only [A_m, mul_assoc, mul_comm, mul_left_comm] using hcomp_bd
  · have hgfst_eq : iteratedFDeriv ℝ m (g ∘ Prod.fst) (x, t) =
        (iteratedFDeriv ℝ m g x).compContinuousLinearMap
          (fun _ ↦ ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) := by
      obtain ⟨s, hs_nhds, hs_cd⟩ := hg_cd.contDiffOn (m := (m : ℕ)) (by simp) (by simp)
      obtain ⟨U, hUs, hUopen, hxU⟩ := _root_.mem_nhds_iff.mp hs_nhds
      let pFst := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ
      have hpre_open : IsOpen (pFst ⁻¹' U) := hUopen.preimage continuous_fst
      have hmem : (x, t) ∈ pFst ⁻¹' U := hxU
      have hw := pFst.iteratedFDerivWithin_comp_right
        (hs_cd.mono hUs) hUopen.uniqueDiffOn hpre_open.uniqueDiffOn (x := (x, t)) hmem (i := m)
        le_rfl
      have hp : pFst (x, t) = x := rfl
      rw [iteratedFDerivWithin_of_isOpen m hpre_open hmem, hp,
        iteratedFDerivWithin_of_isOpen m hUopen hxU] at hw
      exact hw
    rw [hgfst_eq]
    have hnorm := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ m g x) (fun _ ↦ ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
    have hfst_le : ‖ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        rw [one_mul]; exact le_max_left _ _
    have hprod_le :
        (∏ _i : Fin m, ‖ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ‖) ≤ 1 := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hfst_le
    calc ‖(iteratedFDeriv ℝ m g x).compContinuousLinearMap _‖
        ≤ ‖iteratedFDeriv ℝ m g x‖ *
          ∏ _i : Fin m, ‖ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ‖ := hnorm
      _ ≤ ‖iteratedFDeriv ℝ m g x‖ * 1 :=
          mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ m g x‖ := mul_one _
      _ ≤ B_m := hBm x ⟨y, hy, rfl⟩

end ChartBackTransfer

end TauCeti.PDE
