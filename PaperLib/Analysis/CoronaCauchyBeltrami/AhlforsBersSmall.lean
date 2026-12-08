module

public import PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersFactor

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Small-Dilatation Linear Estimate, Arzelà–Ascoli, and Spherical Chordal Bounds

This module proves three core ingredients for the pure-proof under standard Lean axioms of
`Complex.ahlforsBers_beltrami_continuity`:

1. `exists_linear_bound_smoothBeltrami_small`: for any `S ≥ 0`, there is a constant `C > 0` such
   that every smooth compactly supported `(1/2)`-Beltrami coefficient `μ` with `‖μ z‖ ≤ ε`
   everywhere satisfies `‖w^μ z - z‖ ≤ C * ε` on `closedBall 0 S`, independently of the support
   radius `R` of `μ`.
2. `exists_subseq_tendstoUniformlyOn_closedBall` and `exists_subseq_tendstoUniformlyOn_compact`:
   Arzelà–Ascoli subsequence extraction and diagonalization on `ℂ`.
3. `sphericalChordalDist_coe_le` and `sphericalChordalDist_inv_coe`: elementary spherical chordal
   distance estimates comparing `OnePoint.homeomorphSphere` with the Euclidean norm and inversion
   `z ↦ z⁻¹`.
-/

namespace Complex.AhlforsBers

open MeasureTheory Set Filter Metric Topology Function
open scoped ENNReal NNReal ContDiff ComplexConjugate BoundedContinuousFunction

public section

/-! ### 1. Linear Small-Dilatation Estimate -/

/-- **Uniform linear bound for small smooth compactly supported Beltrami coefficients**: for any
`S ≥ 0`, there exists `C > 0` (independent of the support radius `R` of `μ`) such that every smooth
compactly supported `(1/2)`-Beltrami coefficient `μ` with `‖μ z‖ ≤ ε` everywhere satisfies
`‖w^μ z - z‖ ≤ C * ε` on `closedBall 0 S`. -/
theorem exists_linear_bound_smoothBeltrami_small {S : ℝ} (_hS : 0 ≤ S) :
    ∃ C > 0, ∀ {p : ℝ≥0} (hp2 : (2 : ℝ≥0) < p) [Fact (1 ≤ (p : ℝ≥0∞))]
      (hcontr : (1 / 2 : ℝ) * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
        (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1)
      {μ : ℂ → ℂ} {R ε : ℝ} (hR : 0 ≤ R) (_ : 0 ≤ ε)
      (hμ : IsGlobalBeltramiCoeff (1 / 2) μ) (_ : ContDiff ℝ ∞ μ)
      (hsupp : support μ ⊆ closedBall 0 R) (_ : ∀ z, ‖μ z‖ ≤ ε),
      ∀ z ∈ closedBall (0 : ℂ) S,
        ‖normalizedBeltramiHomeomorph hp2 hR hμ hsupp hcontr z - z‖ ≤ C * ε := by
  have hk : IsBeltramiCoeff (1 / 2 : ℝ) := ⟨by norm_num, by norm_num⟩
  obtain ⟨p₀, hp₀2, _, hcontr₀_all⟩ := exists_beurlingLp_exponent_mul_norm_lt_one hk
  have : Fact (1 ≤ (p₀ : ℝ≥0∞)) := fact_one_le_of_two_lt hp₀2
  have hcontr₀ := hcontr₀_all
  have hp₀1 : (1 : ℝ≥0∞) < (p₀ : ℝ≥0∞) := one_lt_coe_of_two_lt hp₀2
  have hp₀_pos : (0 : ℝ) < (p₀ : ℝ) := by exact_mod_cast (zero_lt_two.trans hp₀2)
  have hp₀_gt2 : (2 : ℝ) < (p₀ : ℝ) := by exact_mod_cast hp₀2
  let α : ℝ := 1 - 2 / (p₀ : ℝ)
  have hα_pos : 0 < α := by
    simp only [α]
    have : 2 / (p₀ : ℝ) < 1 := (div_lt_one hp₀_pos).2 hp₀_gt2
    linarith
  have hα_le : α ≤ 1 := by
    simp only [α]
    have : 0 ≤ 2 / (p₀ : ℝ) := by positivity
    linarith
  obtain ⟨C_up2, C_lo2, M_2, R_in, hCup2, hClo2, hM2, hR_in, hfac⟩ :=
    exists_cutoff_factorization (p := p₀) hp₀2 hk hcontr₀
  obtain ⟨_, _, C_lo_in, hClo_in, _, _, hbi_in⟩ :=
    exists_biHolder_principalBeltramiMap (p := p₀) hp₀2 hk hR_in.le hcontr₀
  let D_lo : ℝ := min 1 (((1 + C_up2)⁻¹ / (1 + C_lo_in)) ^ α⁻¹)
  have hD_lo_pos : 0 < D_lo := by
    refine lt_min one_pos (Real.rpow_pos_of_pos ?_ _)
    have h1 : 0 < 1 + C_up2 := by linarith
    have h2 : 0 < 1 + C_lo_in := by linarith
    positivity
  let S₁ : ℝ := max S 1
  have hS₁_ge1 : 1 ≤ S₁ := le_max_right S 1
  have hS₁_pos : 0 < S₁ := lt_of_lt_of_le one_pos hS₁_ge1
  obtain ⟨⟨R_H, hRH_pos, hRH⟩, _⟩ :=
    invertHomeomorphAtZero_bound_and_equicont (S := S₁) hα_pos hα_le
      (by positivity : 0 < 2 * M_2) hCup2 hClo2
  obtain ⟨M_sup2, hMsup2, hsup2⟩ :=
    exists_sup_bound_cauchyTransform hp₀2 (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨M_sup_in, hMsup_in, hsup_in⟩ :=
    exists_sup_bound_cauchyTransform hp₀2 hR_in.le
  let invB : ℝ := (1 - (1 / 2 : ℝ) * ‖TauCeti.beurlingLp (F := ℂ) (p₀ : ℝ≥0∞)
    hp₀1 ENNReal.coe_ne_top‖)⁻¹
  have hinvB_pos : 0 < invB := inv_pos.2 (sub_pos.2 hcontr₀)
  let V_2 : ℝ := ((volume (closedBall (0 : ℂ) 2)) ^ ((p₀ : ℝ≥0∞)⁻¹.toReal)).toReal
  let V_in : ℝ := ((volume (closedBall (0 : ℂ) R_in)) ^ ((p₀ : ℝ≥0∞)⁻¹.toReal)).toReal
  let K_out : ℝ := M_sup2 * (invB * V_2)
  let K_in : ℝ := M_sup_in * (invB * V_in)
  have hK_out_nn : 0 ≤ K_out := by
    have hV2 : 0 ≤ V_2 := ENNReal.toReal_nonneg
    positivity
  have hK_in_nn : 0 ≤ K_in := by
    have hVin : 0 ≤ V_in := ENNReal.toReal_nonneg
    positivity
  let C_N : ℝ := 2 * K_in + 2 * K_out * R_H * S₁
  have hC_N_nn : 0 ≤ C_N := by positivity
  let C : ℝ := max ((1 + S₁) * C_N / D_lo) 1
  refine ⟨C, lt_max_of_lt_right one_pos, ?_⟩
  intro p hp2 _ hcontr μ R ε hR hε hμ hμ_sm hsupp hμ_le z hz
  -- First identify `normalizedBeltramiHomeomorph` for `p` with the one for our fixed `p₀`.
  let w := normalizedBeltramiHomeomorph hp2 hR hμ hsupp hcontr
  let w₀ := normalizedBeltramiHomeomorph hp₀2 hR hμ hsupp hcontr₀
  have hw_eq : w = w₀ := by
    obtain ⟨a, _, ha, hw_cd, _, hw_deriv, _⟩ :=
      smooth_normalizedBeltramiHomeomorph_c1 hp2 hR hμ hμ_sm hsupp hcontr
    obtain ⟨a₀, _, ha₀, hw₀_cd, _, hw₀_deriv, _⟩ :=
      smooth_normalizedBeltramiHomeomorph_c1 hp₀2 hR hμ hμ_sm hsupp hcontr₀
    have hμ_lt1 : ∀ x, ‖μ x‖ < 1 := fun x ↦
      (norm_le_of_continuous_isGlobalBeltramiCoeff hμ_sm.continuous hμ x).trans_lt hk.lt_one
    exact c1_beltrami_eq_of_zero_one hw₀_cd ha₀ hμ_lt1 hw_deriv hw₀_deriv
      (normalizeHomeomorphZeroOne_zero _) (normalizeHomeomorphZeroOne_one _)
      (normalizeHomeomorphZeroOne_zero _) (normalizeHomeomorphZeroOne_one _)
  change ‖w z - z‖ ≤ C * ε
  rw [hw_eq]
  -- Extract the cutoff factorization at `p₀`.
  obtain ⟨μ_tilde, hμt, hsupp_t, lam, hlam, hsupp_lam, _, hμt_norm, hlam_norm,
    hF_out_disp, hF_out_up, hF_out_lo, ⟨hH1_lo, _⟩, hfwd, _⟩ := hfac hR hμ hμ_sm hsupp
  let F_out := principalBeltramiHomeomorph (p := p₀) hp₀2 (by norm_num : (0 : ℝ) ≤ 2)
    hμt hsupp_t hcontr₀
  let G_out : ℂ ≃ₜ ℂ := F_out.trans (Homeomorph.addRight (-F_out 0))
  have hG0 : G_out 0 = 0 := by simp [G_out]
  let H_out := invertHomeomorphAtZero G_out hG0
  let F_in := principalBeltramiHomeomorph (p := p₀) hp₀2 hR_in.le hlam hsupp_lam hcontr₀
  -- Step 1: Linear displacement bounds for `F_out`, `G_out`, and `F_in`.
  have hμt_le : ∀ᵐ ζ ∂volume, ‖μ_tilde ζ‖ ≤ ε := Eventually.of_forall fun ζ ↦ by
    have h1 := hμt_norm ζ
    by_cases hζ : ζ = 0
    · subst hζ; simp only [↓reduceIte] at h1; exact h1.trans hε
    · simp only [hζ, ↓reduceIte] at h1; exact h1.trans (hμ_le ζ⁻¹)
  have hF_out_lin : ∀ ζ, ‖F_out ζ - ζ‖ ≤ K_out * ε := fun ζ ↦ by
    have heq : F_out ζ - ζ =
        TauCeti.cauchyTransform
          (beltramiDensity hp₀1 ENNReal.coe_ne_top hμt hsupp_t hcontr₀) ζ := by
      change (ζ + TauCeti.cauchyTransform _ ζ) - ζ = _
      rw [add_sub_cancel_left]
    rw [heq]
    have h1 := hsup2 _ (memLp_beltramiDensity hp₀1 ENNReal.coe_ne_top hμt hsupp_t hcontr₀)
      (support_beltramiDensity_subset hp₀1 ENNReal.coe_ne_top hμt hsupp_t hcontr₀) ζ
    have h2 := eLpNorm_beltramiDensity_le hp₀1 ENNReal.coe_ne_top hμt hsupp_t hcontr₀ hε hμt_le
    calc ‖TauCeti.cauchyTransform _ ζ‖
        ≤ M_sup2 * (eLpNorm _ (p₀ : ℝ≥0∞) volume).toReal := h1
      _ ≤ M_sup2 * (invB * (ε * V_2)) := mul_le_mul_of_nonneg_left h2 hMsup2.le
      _ = K_out * ε := by simp only [K_out]; ring
  have hG_out_lin : ∀ ζ, ‖G_out ζ - ζ‖ ≤ 2 * K_out * ε := fun ζ ↦ by
    have heq : G_out ζ - ζ = (F_out ζ - ζ) - (F_out 0 - 0) := by
      simp [G_out, sub_eq_add_neg]; ring
    rw [heq]
    linarith [norm_sub_le (F_out ζ - ζ) (F_out 0 - 0), hF_out_lin ζ, hF_out_lin 0]
  have hlam_le : ∀ᵐ η ∂volume, ‖lam η‖ ≤ ε :=
    Eventually.of_forall fun η ↦ (hlam_norm η).trans (hμ_le _)
  have hF_in_lin : ∀ η, ‖F_in η - η‖ ≤ K_in * ε := fun η ↦ by
    have heq : F_in η - η =
        TauCeti.cauchyTransform
          (beltramiDensity hp₀1 ENNReal.coe_ne_top hlam hsupp_lam hcontr₀) η := by
      change (η + TauCeti.cauchyTransform _ η) - η = _
      rw [add_sub_cancel_left]
    rw [heq]
    have h1 := hsup_in _ (memLp_beltramiDensity hp₀1 ENNReal.coe_ne_top hlam hsupp_lam hcontr₀)
      (support_beltramiDensity_subset hp₀1 ENNReal.coe_ne_top hlam hsupp_lam hcontr₀) η
    have h2 := eLpNorm_beltramiDensity_le hp₀1 ENNReal.coe_ne_top hlam hsupp_lam hcontr₀ hε hlam_le
    calc ‖TauCeti.cauchyTransform _ η‖
        ≤ M_sup_in * (eLpNorm _ (p₀ : ℝ≥0∞) volume).toReal := h1
      _ ≤ M_sup_in * (invB * (ε * V_in)) := mul_le_mul_of_nonneg_left h2 hMsup_in.le
      _ = K_in * ε := by simp only [K_in]; ring
  -- Step 2: Uniform bound `‖H_out x‖ ≤ R_H` on `closedBall 0 S₁`.
  have hG_disp : ∀ ζ, ‖G_out ζ - ζ‖ ≤ 2 * M_2 := fun ζ ↦ by
    have heq : G_out ζ - ζ = (F_out ζ - ζ) - (F_out 0 - 0) := by
      simp [G_out, sub_eq_add_neg]; ring
    rw [heq]
    linarith [norm_sub_le (F_out ζ - ζ) (F_out 0 - 0), hF_out_disp ζ, hF_out_disp 0]
  have hG_sub : ∀ ζ₁ ζ₂, G_out ζ₁ - G_out ζ₂ = F_out ζ₁ - F_out ζ₂ := fun ζ₁ ζ₂ ↦ by
    simp [G_out, sub_eq_add_neg]
  have hH_bound : ∀ x ∈ closedBall (0 : ℂ) S₁, ‖H_out x‖ ≤ R_H := fun x hx ↦
    hRH G_out hG0 hG_disp (fun ζ₁ ζ₂ ↦ by rw [hG_sub]; exact hF_out_up ζ₁ ζ₂)
      (fun ζ₁ ζ₂ ↦ by rw [hG_sub]; exact hF_out_lo ζ₁ ζ₂) x hx
  -- Step 3: Linear bound `‖H_out x - x‖ ≤ (2 * K_out * R_H * S₁) * ε` on `closedBall 0 S₁`.
  have hH_lin : ∀ x ∈ closedBall (0 : ℂ) S₁, ‖H_out x - x‖ ≤ 2 * K_out * R_H * S₁ * ε := by
    intro x hx
    have hx_le : ‖x‖ ≤ S₁ := by simpa [mem_closedBall, dist_zero_right] using hx
    by_cases hx0 : x = 0
    · subst hx0
      have h0 : H_out 0 = 0 := invertHomeomorphAtZero_zero G_out hG0
      rw [h0, sub_self, norm_zero]
      positivity
    · have hHx_eq : H_out x = (G_out x⁻¹)⁻¹ := invertHomeomorphAtZero_of_ne_zero G_out hG0 hx0
      have hGx_ne : G_out x⁻¹ ≠ 0 := by
        intro h0
        have : x⁻¹ = 0 := G_out.injective (h0.trans hG0.symm)
        exact inv_ne_zero hx0 this
      have halg : H_out x - x = (x⁻¹ - G_out x⁻¹) * H_out x * x := by
        rw [hHx_eq]
        field_simp [hx0, hGx_ne]
      rw [halg, norm_mul, norm_mul, norm_sub_rev]
      have h1 : ‖G_out x⁻¹ - x⁻¹‖ ≤ 2 * K_out * ε := hG_out_lin x⁻¹
      have h2 : ‖H_out x‖ ≤ R_H := hH_bound x hx
      have h12 : ‖G_out x⁻¹ - x⁻¹‖ * ‖H_out x‖ ≤ (2 * K_out * ε) * R_H :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      calc ‖G_out x⁻¹ - x⁻¹‖ * ‖H_out x‖ * ‖x‖
          ≤ (2 * K_out * ε * R_H) * S₁ :=
            mul_le_mul h12 hx_le (norm_nonneg _) (by positivity)
        _ = 2 * K_out * R_H * S₁ * ε := by ring
  -- Step 4: Linear bound on `N x := F_in (H_out x) - F_in 0` on `closedBall 0 S₁`.
  let N : ℂ → ℂ := fun x ↦ F_in (H_out x) - F_in 0
  have hN_lin : ∀ x ∈ closedBall (0 : ℂ) S₁, ‖N x - x‖ ≤ C_N * ε := by
    intro x hx
    have heq : N x - x = (F_in (H_out x) - H_out x) - (F_in 0 - 0) + (H_out x - x) := by
      simp only [N]; ring
    rw [heq]
    have htri :=
      (norm_add_le ((F_in (H_out x) - H_out x) - (F_in 0 - 0)) (H_out x - x)).trans
        (add_le_add (norm_sub_le (F_in (H_out x) - H_out x) (F_in 0 - 0)) le_rfl)
    have h1 := hF_in_lin (H_out x)
    have h2 := hF_in_lin 0
    have h3 := hH_lin x hx
    calc ‖(F_in (H_out x) - H_out x) - (F_in 0 - 0) + (H_out x - x)‖
        ≤ ‖F_in (H_out x) - H_out x‖ + ‖F_in 0 - 0‖ + ‖H_out x - x‖ := htri
      _ ≤ K_in * ε + K_in * ε + 2 * K_out * R_H * S₁ * ε := by linarith
      _ = C_N * ε := by simp only [C_N]; ring
  -- Step 5: Uniform lower bound `D_lo ≤ ‖N 1‖` and final quotient bound.
  have hD_ge : D_lo ≤ ‖N 1‖ := by
    have hbi := (hbi_in hlam hsupp_lam).2.2 (H_out 1) 0
    have h1 : ‖H_out 1‖ ≤ ‖N 1‖ + C_lo_in * ‖N 1‖ ^ α := by
      simpa [N, F_in, principalBeltramiHomeomorph_apply] using hbi
    exact min_rpow_le_of_le_add_rpow hα_pos hα_le hClo_in.le
      (inv_pos.2 (by linarith)) (norm_nonneg _) (hH1_lo.trans h1)
  have hD_ne : N 1 ≠ 0 := norm_pos_iff.1 (hD_lo_pos.trans_le hD_ge)
  have hz₁ : z ∈ closedBall (0 : ℂ) S₁ :=
    closedBall_subset_closedBall (le_max_left S 1) hz
  have h1_mem : (1 : ℂ) ∈ closedBall (0 : ℂ) S₁ := by
    simpa [mem_closedBall, dist_zero_right] using hS₁_ge1
  have hz_le : ‖z‖ ≤ S₁ := by simpa [mem_closedBall, dist_zero_right] using hz₁
  have hquot : w₀ z - z = ((N z - z) + z * (1 - N 1)) / N 1 := by
    have hwz : w₀ z = N z / N 1 := hfwd z
    rw [hwz]
    field_simp [hD_ne]
    ring
  rw [hquot, norm_div]
  have hnum : ‖(N z - z) + z * (1 - N 1)‖ ≤ (1 + S₁) * C_N * ε := by
    have htri := (norm_add_le (N z - z) (z * (1 - N 1)))
    rw [norm_mul, norm_sub_rev (1 : ℂ) (N 1)] at htri
    have hNz := hN_lin z hz₁
    have hN1 := hN_lin 1 h1_mem
    have hmul : ‖z‖ * ‖N 1 - 1‖ ≤ S₁ * (C_N * ε) :=
      mul_le_mul hz_le hN1 (norm_nonneg _) hS₁_pos.le
    calc ‖(N z - z) + z * (1 - N 1)‖
        ≤ ‖N z - z‖ + ‖z‖ * ‖N 1 - 1‖ := htri
      _ ≤ C_N * ε + S₁ * (C_N * ε) := add_le_add hNz hmul
      _ = (1 + S₁) * C_N * ε := by ring
  calc ‖(N z - z) + z * (1 - N 1)‖ / ‖N 1‖
      ≤ ((1 + S₁) * C_N * ε) / D_lo :=
        div_le_div₀ (by positivity) hnum hD_lo_pos hD_ge
    _ = ((1 + S₁) * C_N / D_lo) * ε := by ring
    _ ≤ C * ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hε

/-! ### 2. Arzelà–Ascoli Subsequence Extraction and Diagonalization -/

/-- Arzelà–Ascoli subsequence extraction on a closed ball `closedBall 0 R ⊆ ℂ`. -/
theorem exists_subseq_tendstoUniformlyOn_closedBall {R : ℝ} (f : ℕ → ℂ → ℂ)
    (hf_cont : ∀ n, Continuous (f n)) {M : ℝ} (_hM : 0 < M)
    (hbound : ∀ n, ∀ z ∈ closedBall (0 : ℂ) R, ‖f n z‖ ≤ M)
    (hequicont : ∀ ε > 0, ∃ δ > 0, ∀ n,
      ∀ z₁ ∈ closedBall (0 : ℂ) R, ∀ z₂ ∈ closedBall (0 : ℂ) R,
        ‖z₁ - z₂‖ < δ → ‖f n z₁ - f n z₂‖ < ε) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧
      TendstoUniformlyOn (fun k ↦ f (φ k)) g atTop (closedBall (0 : ℂ) R) := by
  let K : Set ℂ := closedBall (0 : ℂ) R
  let F : ℕ → (K →ᵇ ℂ) := fun n ↦
    BoundedContinuousFunction.mkOfBound
      ⟨fun x : K ↦ f n x.1, (hf_cont n).comp continuous_subtype_val⟩
      (2 * M) (fun x y ↦ by
        change dist (f n x.1) (f n y.1) ≤ 2 * M
        rw [dist_eq_norm]
        linarith [norm_sub_le (f n x.1) (f n y.1), hbound n x.1 x.2, hbound n y.1 y.2])
  let A : Set (K →ᵇ ℂ) := range F
  have hcomp : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) M)
      (isCompact_closedBall 0 M) A ?_ ?_
    · rintro _ x ⟨n, rfl⟩
      simpa [F, mem_closedBall, dist_zero_right] using hbound n x.1 x.2
    · intro x₀
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hmod⟩ := hequicont ε hε
      refine ⟨δ, hδ, fun x hx ⟨_, n, rfl⟩ ↦ ?_⟩
      have hdist : ‖x₀.1 - x.1‖ < δ := by
        rw [← dist_eq_norm, dist_comm]
        exact hx
      simpa [F, dist_eq_norm] using hmod n x₀.1 x₀.2 x.1 x.2 hdist
  obtain ⟨g₀, _, φ, hφ, hlim⟩ := hcomp.tendsto_subseq fun n ↦ subset_closure ⟨n, rfl⟩
  have hunif : TendstoUniformly (fun k ↦ (F (φ k) : K → ℂ)) (g₀ : K → ℂ) atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hlim
  let g : ℂ → ℂ := Function.extend Subtype.val (fun x : K ↦ g₀ x) (fun _ ↦ 0)
  refine ⟨φ, g, hφ, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  rw [Metric.tendstoUniformly_iff] at hunif
  intro ε hε
  filter_upwards [hunif ε hε] with k hk z hz
  have hkz := hk ⟨z, hz⟩
  have hgz : g z = g₀ ⟨z, hz⟩ := Subtype.val_injective.extend_apply (fun x : K ↦ g₀ x) _ ⟨z, hz⟩
  simpa [hgz, F] using hkz

/-- Diagonal Arzelà–Ascoli extraction on `ℂ`: a sequence of continuous maps uniformly bounded and
equicontinuous on every closed ball has a subsequence converging uniformly on every compact subset
of `ℂ` to a continuous limit. -/
theorem exists_subseq_tendstoUniformlyOn_compact (f : ℕ → ℂ → ℂ)
    (hf_cont : ∀ n, Continuous (f n))
    (hbound : ∀ R : ℝ, 0 ≤ R → ∃ M > 0, ∀ n, ∀ z ∈ closedBall (0 : ℂ) R, ‖f n z‖ ≤ M)
    (hequicont : ∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∃ δ > 0, ∀ n,
      ∀ z₁ ∈ closedBall (0 : ℂ) R, ∀ z₂ ∈ closedBall (0 : ℂ) R,
        ‖z₁ - z₂‖ < δ → ‖f n z₁ - f n z₂‖ < ε) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ Continuous g ∧
      ∀ K : Set ℂ, IsCompact K → TendstoUniformlyOn (fun k ↦ f (φ k)) g atTop K := by
  -- Step 1: Nested strictly monotone subsequences converging uniformly on `closedBall 0 (N + 1)`.
  have hextract : ∀ (N : ℕ) (ψ : ℕ → ℕ),
      ∃ (σ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono σ ∧
        TendstoUniformlyOn (fun k ↦ f (ψ (σ k))) g atTop (closedBall (0 : ℂ) ((N : ℝ) + 1)) := by
    intro N ψ
    have hR : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
    obtain ⟨M, hM, hb⟩ := hbound ((N : ℝ) + 1) hR
    refine exists_subseq_tendstoUniformlyOn_closedBall (fun k ↦ f (ψ k))
      (fun k ↦ hf_cont (ψ k)) hM (fun k z hz ↦ hb (ψ k) z hz) fun ε hε ↦ ?_
    obtain ⟨δ, hδ, heq⟩ := hequicont ((N : ℝ) + 1) hR ε hε
    exact ⟨δ, hδ, fun k z₁ hz₁ z₂ hz₂ hlt ↦ heq (ψ k) z₁ hz₁ z₂ hz₂ hlt⟩
  -- Track `(ψ, g, StrictMono ψ, TendstoUniformlyOn ...)` inductively over `N`.
  let data : ∀ (N : ℕ), { p : (ℕ → ℕ) × (ℂ → ℂ) // StrictMono p.1 ∧
      TendstoUniformlyOn (fun k ↦ f (p.1 k)) p.2 atTop (closedBall (0 : ℂ) ((N : ℝ) + 1)) } :=
    Nat.rec
      (let h := hextract 0 id
       ⟨(Classical.choose h, Classical.choose (Classical.choose_spec h)),
        (Classical.choose_spec (Classical.choose_spec h)).1,
        (Classical.choose_spec (Classical.choose_spec h)).2⟩)
      (fun N prev ↦
        let h := hextract (N + 1) prev.1.1
        ⟨(prev.1.1 ∘ Classical.choose h, Classical.choose (Classical.choose_spec h)),
         prev.2.1.comp (Classical.choose_spec (Classical.choose_spec h)).1,
         (Classical.choose_spec (Classical.choose_spec h)).2⟩)
  let ψ : ℕ → ℕ → ℕ := fun N ↦ (data N).1.1
  let gN : ℕ → ℂ → ℂ := fun N ↦ (data N).1.2
  have hψ_mono : ∀ N, StrictMono (ψ N) := fun N ↦ (data N).2.1
  have hψ_lim : ∀ N, TendstoUniformlyOn (fun k ↦ f (ψ N k)) (gN N) atTop
      (closedBall (0 : ℂ) ((N : ℝ) + 1)) := fun N ↦ (data N).2.2
  have hψ_step : ∀ N, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k, ψ (N + 1) k = ψ N (σ k) := fun N ↦ by
    let h := hextract (N + 1) (data N).1.1
    exact ⟨Classical.choose h, (Classical.choose_spec (Classical.choose_spec h)).1, fun k ↦ rfl⟩
  -- Step 2: Diagonal sequence `φ n := ψ n n`.
  let φ : ℕ → ℕ := fun n ↦ ψ n n
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    obtain ⟨σ, hσ, heq⟩ := hψ_step n
    have hlt : n < σ (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n) (hσ.id_le (n + 1))
    change ψ n n < ψ (n + 1) (n + 1)
    rw [heq (n + 1)]
    exact hψ_mono n hlt
  -- Step 3: For every `N` and `k ≥ N`, `φ k = ψ N m` for some `m ≥ k`.
  have hsub_index : ∀ N d, ∃ ρ : ℕ → ℕ, (∀ j, j ≤ ρ j) ∧ ∀ j, ψ (N + d) j = ψ N (ρ j) := by
    intro N d
    induction d with
    | zero => exact ⟨id, fun _ ↦ le_rfl, fun _ ↦ rfl⟩
    | succ d ih =>
      obtain ⟨ρ, hρ_le, hρ_eq⟩ := ih
      obtain ⟨σ, hσ, hσ_eq⟩ := hψ_step (N + d)
      refine ⟨fun j ↦ ρ (σ j), fun j ↦ (hσ.id_le j).trans (hρ_le (σ j)), fun j ↦ ?_⟩
      rw [← Nat.add_assoc, hσ_eq j, hρ_eq (σ j)]
  have hφ_lim_ball : ∀ N, TendstoUniformlyOn (fun k ↦ f (φ k)) (gN N) atTop
      (closedBall (0 : ℂ) ((N : ℝ) + 1)) := by
    intro N
    rw [Metric.tendstoUniformlyOn_iff]
    have hlim := Metric.tendstoUniformlyOn_iff.1 (hψ_lim N)
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1 (hlim ε hε)
    refine Filter.eventually_atTop.2 ⟨max N K₀, fun k hk z hz ↦ ?_⟩
    have hNk : N ≤ k := (le_max_left N K₀).trans hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNk
    obtain ⟨ρ, hρ_le, hρ_eq⟩ := hsub_index N d
    have hm : K₀ ≤ ρ (N + d) := ((le_max_right N K₀).trans hk).trans (hρ_le (N + d))
    simpa only [φ, hρ_eq (N + d)] using hK₀ (ρ (N + d)) hm z hz
  -- Step 4: Patch limits `gN N` into a global continuous limit `g`.
  have hgN_agree : ∀ (N M : ℕ) (z : ℂ), z ∈ closedBall (0 : ℂ) ((N : ℝ) + 1) →
      z ∈ closedBall (0 : ℂ) ((M : ℝ) + 1) → gN N z = gN M z := fun N M z hzN hzM ↦
    tendsto_nhds_unique ((hφ_lim_ball N).tendsto_at hzN) ((hφ_lim_ball M).tendsto_at hzM)
  let g : ℂ → ℂ := fun z ↦ gN (Nat.floor ‖z‖) z
  have hφ_lim_g : ∀ (N : ℕ), TendstoUniformlyOn (fun k ↦ f (φ k)) g atTop
      (closedBall (0 : ℂ) ((N : ℝ) + 1)) := by
    intro N
    refine (hφ_lim_ball N).congr_right fun z hz ↦ ?_
    have hz_floor : z ∈ closedBall (0 : ℂ) ((Nat.floor ‖z‖ : ℝ) + 1) := by
      simp only [mem_closedBall, dist_zero_right]
      exact (Nat.lt_floor_add_one ‖z‖).le
    exact hgN_agree N (Nat.floor ‖z‖) z hz hz_floor
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro z
    let N : ℕ := Nat.floor ‖z‖
    have hcontOn : ContinuousOn g (closedBall (0 : ℂ) ((N : ℝ) + 1)) :=
      (hφ_lim_g N).continuousOn
        (Eventually.of_forall fun k ↦ (hf_cont (φ k)).continuousOn).frequently
    have hmem : z ∈ ball (0 : ℂ) ((N : ℝ) + 1) := by
      simp only [mem_ball, dist_zero_right]
      exact Nat.lt_floor_add_one ‖z‖
    exact hcontOn.continuousAt (Filter.mem_of_superset (isOpen_ball.mem_nhds hmem)
      ball_subset_closedBall)
  refine ⟨φ, g, hφ_mono, hg_cont, fun K hK ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let N : ℕ := Nat.floor (max R 0)
  have hsub : K ⊆ closedBall (0 : ℂ) ((N : ℝ) + 1) :=
    hR.trans (closedBall_subset_closedBall ((le_max_left R 0).trans (Nat.lt_floor_add_one _).le))
  exact (hφ_lim_g N).mono hsub

/-! ### 3. Spherical Chordal Distance Bounds -/

/-- The spherical chordal distance on finite points `ℂ ⊆ OnePoint ℂ` is controlled by twice the
Euclidean distance: `sphericalChordalDist w₁ w₂ ≤ 2 * ‖w₁ - w₂‖`. -/
theorem sphericalChordalDist_coe_le (w₁ w₂ : ℂ) :
    sphericalChordalDist (w₁ : OnePoint ℂ) (w₂ : OnePoint ℂ) ≤ 2 * ‖w₁ - w₂‖ := by
  rw [sphericalChordalDist_apply, Subtype.dist_eq, OnePoint.coe_homeomorphSphere,
    OnePoint.coe_homeomorphSphere, EuclideanSpace.dist_eq]
  have hs₁ : 0 < 1 + Complex.normSq w₁ := by linarith [Complex.normSq_nonneg w₁]
  have hs₂ : 0 < 1 + Complex.normSq w₂ := by linarith [Complex.normSq_nonneg w₂]
  have hsum : ∑ i : Fin 3, dist ((WithLp.toLp 2 (OnePoint.sphereCoords (w₁ : OnePoint ℂ))) i)
      ((WithLp.toLp 2 (OnePoint.sphereCoords (w₂ : OnePoint ℂ))) i) ^ 2 =
      4 * ‖w₁ - w₂‖ ^ 2 / ((1 + Complex.normSq w₁) * (1 + Complex.normSq w₂)) := by
    simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs,
      OnePoint.sphereCoords_coe, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hns₁ : Complex.normSq w₁ = w₁.re * w₁.re + w₁.im * w₁.im := rfl
    have hns₂ : Complex.normSq w₂ = w₂.re * w₂.re + w₂.im * w₂.im := rfl
    have hdiff : ‖w₁ - w₂‖ ^ 2 = (w₁.re - w₂.re) ^ 2 + (w₁.im - w₂.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    rw [hdiff]
    rw [hns₁] at hs₁ ⊢
    rw [hns₂] at hs₂ ⊢
    field_simp [hs₁.ne', hs₂.ne']
    ring
  rw [hsum]
  have hprod_ge : 1 ≤ (1 + Complex.normSq w₁) * (1 + Complex.normSq w₂) := by
    have h1 : 1 ≤ 1 + Complex.normSq w₁ := by linarith [Complex.normSq_nonneg w₁]
    have h2 : 1 ≤ 1 + Complex.normSq w₂ := by linarith [Complex.normSq_nonneg w₂]
    nlinarith
  have hle : 4 * ‖w₁ - w₂‖ ^ 2 / ((1 + Complex.normSq w₁) * (1 + Complex.normSq w₂)) ≤
      (2 * ‖w₁ - w₂‖) ^ 2 := by
    have h1 : 4 * ‖w₁ - w₂‖ ^ 2 / ((1 + Complex.normSq w₁) * (1 + Complex.normSq w₂)) ≤
        4 * ‖w₁ - w₂‖ ^ 2 / 1 :=
      div_le_div_of_nonneg_left (by positivity) one_pos hprod_ge
    linarith
  calc √(4 * ‖w₁ - w₂‖ ^ 2 / ((1 + Complex.normSq w₁) * (1 + Complex.normSq w₂)))
      ≤ √((2 * ‖w₁ - w₂‖) ^ 2) := Real.sqrt_le_sqrt hle
    _ = 2 * ‖w₁ - w₂‖ := Real.sqrt_sq (by positivity)

/-- Inversion `z ↦ z⁻¹` is an isometry of the spherical chordal metric on `ℂ \ {0}`. -/
theorem sphericalChordalDist_inv_coe {w₁ w₂ : ℂ} (h₁ : w₁ ≠ 0) (h₂ : w₂ ≠ 0) :
    sphericalChordalDist ((w₁⁻¹ : ℂ) : OnePoint ℂ) ((w₂⁻¹ : ℂ) : OnePoint ℂ) =
      sphericalChordalDist (w₁ : OnePoint ℂ) (w₂ : OnePoint ℂ) := by
  have hinv_coords : ∀ {w : ℂ}, w ≠ 0 →
      OnePoint.sphereCoords ((w⁻¹ : ℂ) : OnePoint ℂ) 0 =
        OnePoint.sphereCoords (w : OnePoint ℂ) 0 ∧
      OnePoint.sphereCoords ((w⁻¹ : ℂ) : OnePoint ℂ) 1 =
        -OnePoint.sphereCoords (w : OnePoint ℂ) 1 ∧
      OnePoint.sphereCoords ((w⁻¹ : ℂ) : OnePoint ℂ) 2 =
        -OnePoint.sphereCoords (w : OnePoint ℂ) 2 := by
    intro w hw
    have hns_pos : 0 < Complex.normSq w := Complex.normSq_pos.2 hw
    have h1_pos : 0 < 1 + Complex.normSq w := by linarith
    have h1i_pos : 0 < 1 + (Complex.normSq w)⁻¹ := by positivity
    simp only [OnePoint.sphereCoords_coe, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Complex.inv_re, Complex.inv_im, Complex.normSq_inv]
    refine ⟨?_, ?_, ?_⟩ <;> (field_simp [hns_pos.ne', h1_pos.ne', h1i_pos.ne']; ring)
  obtain ⟨hc10, hc11, hc12⟩ := hinv_coords h₁
  obtain ⟨hc20, hc21, hc22⟩ := hinv_coords h₂
  rw [sphericalChordalDist_apply, sphericalChordalDist_apply, Subtype.dist_eq, Subtype.dist_eq,
    OnePoint.coe_homeomorphSphere, OnePoint.coe_homeomorphSphere,
    OnePoint.coe_homeomorphSphere, OnePoint.coe_homeomorphSphere,
    EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs,
    hc10, hc11, hc12, hc20, hc21, hc22]
  ring

end

end Complex.AhlforsBers
