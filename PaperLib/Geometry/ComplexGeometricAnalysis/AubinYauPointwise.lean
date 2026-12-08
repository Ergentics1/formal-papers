/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerNormal
import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicciFormula
import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerCharts
import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerCoords

/-!
# Pointwise Aubin–Yau Laplacian Inequality

This file proves the pointwise Aubin–Yau second-order Laplacian inequality for smooth solutions `φ`
of the continuity-method complex Monge–Ampère equation
`log (mongeAmpereRatio hσ hτ x) = φ x + t * f x` (`t ∈ [0, 1]`, `τ = σ.perturbedForm φ`):
in simultaneously diagonalized coordinates (`G(z₀) = I`, `H(z₀) = diag(μ)`),
`(1/4) Δ_{g_τ} (log S)(x₀) ≥ -C₁ - C₂ ∑_k μ_k⁻¹`,
where `S = n + (1/2) Δ_{g_σ} φ = tr_{g_σ} g_τ`.

## Main results

- `TauCeti.SmoothTwoForm.IsKahler.aubinYau_pointwise_laplacian_logS`:
  the pointwise Aubin–Yau differential inequality for `log (n + (1/2) Δ_{g_σ} φ)`.
-/

public section
noncomputable section

open Filter Manifold Matrix Module Set Topology
open scoped ContDiff ComplexOrder Matrix TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm.IsKahler

section PointwiseLaplacian

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **Pointwise Aubin–Yau Laplacian inequality** at `x₀ ∈ M` in a simultaneously diagonalized
complex basis `b'`: given uniform bounds on `∂_{\bar k} ∂_k G̃_{i i}(0)`, `|Δ_{g_σ} f|`, and
`S ≥ S_min`, `(1/4) Δ_{g_τ} (log S)(x₀) ≥ -C₁ - C₂ ∑_k μ_k⁻¹`. -/
theorem aubinYau_pointwise_laplacian_logS
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E)
    (φ f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hτ_eq : τ = σ.perturbedForm φ)
    (hpde : ∀ x : M, Real.log (mongeAmpereRatio hσ hτ x) = φ x + t * f x)
    (b' : Basis (Fin (m + 1)) ℂ E) (x_c x₀ : M)
    (hx₀ : x₀ ∈ (extChartAt 𝓘(ℝ, E) x_c).source)
    {μ : Fin (m + 1) → ℝ}
    (hG0 : chartHerm b' σ x_c (extChartAt 𝓘(ℝ, E) x_c x₀) = 1)
    (hH0 : chartHerm b' τ x_c (extChartAt 𝓘(ℝ, E) x_c x₀) = Matrix.diagonal fun i ↦ (μ i : ℂ))
    {C_G M_Δf S_min : ℝ} (hC_G : 0 ≤ C_G) (hM_Δf : 0 ≤ M_Δf) (hS_min : 0 < S_min)
    (hΔf : |hσ.kahlerLaplacian f x₀| ≤ M_Δf)
    (hG_curv : ∀ k i : Fin (m + 1),
      let z₀ := extChartAt 𝓘(ℝ, E) x_c x₀
      let G := chartHerm b' σ x_c
      let c := fun p q r ↦ wirtingerDel b' p (fun y ↦ G y q r) z₀
      ‖wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ normalPullHerm b' z₀ c G w i i)) 0‖ ≤ C_G)
    (hS_ge : S_min ≤ (m + 1 : ℝ) + (2⁻¹ : ℝ) * hσ.kahlerLaplacian φ x₀) :
    let S : M → ℝ := fun x ↦ (m + 1 : ℝ) + (2⁻¹ : ℝ) * hσ.kahlerLaplacian φ x
    (∀ i : Fin (m + 1), 0 < μ i) ∧
    S x₀ = ∑ i : Fin (m + 1), μ i ∧
    ∏ i : Fin (m + 1), μ i = Real.exp (φ x₀ + t * f x₀) ∧
    (4⁻¹ : ℝ) * hτ.kahlerLaplacian φ x₀ = (2⁻¹ : ℝ) * ((m + 1 : ℝ) - ∑ i : Fin (m + 1), (μ i)⁻¹) ∧
    -((m + 1 : ℝ) / 2 + M_Δf / 4 + ((m + 1 : ℝ) ^ 2) * C_G) * S_min⁻¹ -
      (C_G + 2 * (m + 1 : ℝ) * C_G * S_min⁻¹) * ∑ k : Fin (m + 1), (μ k)⁻¹ ≤
      (4⁻¹ : ℝ) * hτ.kahlerLaplacian (fun x ↦ Real.log (S x)) x₀ := by
  intro S
  let n : ℕ := m + 1
  let e := extChartAt 𝓘(ℝ, E) x_c
  let z₀ : E := e x₀
  have hz₀ : z₀ ∈ e.target := e.map_source hx₀
  have hz₀_nhds : e.target ∈ 𝓝 z₀ := (isOpen_extChartAt_target x_c).mem_nhds hz₀
  let G : E → Matrix (Fin n) (Fin n) ℂ := chartHerm b' σ x_c
  let H : E → Matrix (Fin n) (Fin n) ℂ := chartHerm b' τ x_c
  have hGz0 : G z₀ = 1 := hG0
  have hHz0 : H z₀ = Matrix.diagonal fun i ↦ (μ i : ℂ) := hH0
  have hμ_pos (i : Fin n) : 0 < μ i := by
    have hpd : (H z₀).PosDef := chartHerm_posDef b' hτ x_c hz₀
    have hpos := hpd.re_dotProduct_pos (pi_single_one_ne_zero i)
    rw [hHz0] at hpos
    simpa [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply] using hpos
  have hH0_inv : (H z₀)⁻¹ = Matrix.diagonal fun i ↦ ((μ i)⁻¹ : ℂ) := by
    rw [hHz0]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp [mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (hμ_pos i).ne')]
    · simp [Matrix.diagonal, h]
  have hτ_add : τ = σ + realIDelDelBar E φ := by rw [hτ_eq, SmoothTwoForm.perturbedForm_def]
  have hφ_c_cd : ContDiffOn ℝ ∞ (fun y : E ↦ φ (e.symm y)) e.target := by
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target := contMDiffOn_extChartAt_symm x_c
    exact contMDiffOn_iff_contDiffOn.mp (φ.contMDiff.comp_contMDiffOn h1)
  have hf_c_cd : ContDiffOn ℝ ∞ (fun y : E ↦ f (e.symm y)) e.target := by
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target := contMDiffOn_extChartAt_symm x_c
    exact contMDiffOn_iff_contDiffOn.mp (f.contMDiff.comp_contMDiffOn h1)
  have hH_sub_G (y : E) (hy : y ∈ e.target) (α β : Fin n) :
      H y α β - G y α β =
        2 * wirtingerDel b' α (wirtingerDelBar b' β (fun w ↦ (φ (e.symm w) : ℂ))) y := by
    have hadd : H y = G y + chartHerm b' (realIDelDelBar E φ) x_c y := by
      simp only [H, G, hτ_add, chartHerm_add]
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M α β) hadd
    simp only [Matrix.add_apply] at hij
    rw [hij, add_sub_cancel_left, chartHerm_realIDelDelBar b' φ x_c hy α β]
  have hS_inChart (y : E) (hy : y ∈ e.target) :
      S (e.symm y) = (∑ i : Fin n, ∑ j : Fin n, (G y)⁻¹ j i * H y i j).re := by
    have hy_src : e.symm y ∈ e.source := e.map_target hy
    have hlap := kahlerLaplacian_inChart b' hσ x_c hy_src
      (φ.contMDiff.contMDiffAt.of_le (by norm_num))
    have hinv_id : e (e.symm y) = y := e.right_inv hy
    dsimp only at hlap
    rw [hinv_id] at hlap
    have hG_det : IsUnit (G y).det := posDef_isUnit_det (chartHerm_posDef b' hσ x_c hy)
    have htr1 : (∑ i : Fin n, ∑ j : Fin n, (G y)⁻¹ j i * G y i j).re = (n : ℝ) := by
      have hsum : ∑ i : Fin n, ∑ j : Fin n, (G y)⁻¹ j i * G y i j =
          ∑ j : Fin n, ∑ i : Fin n, (G y)⁻¹ j i * G y i j := Finset.sum_comm
      rw [hsum]
      have hmul : ∀ j : Fin n, ∑ i : Fin n, (G y)⁻¹ j i * G y i j = 1 := fun j ↦ by
        have hm := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M j j)
          (Matrix.nonsing_inv_mul (G y) hG_det)
        simpa [Matrix.mul_apply] using hm
      simp [hmul]
    simp only [S, hlap, Complex.re_sum]
    have h2 : (n : ℝ) + 2⁻¹ * (4 * ∑ α : Fin n, ∑ β : Fin n,
          ((G y)⁻¹ β α * wirtingerDel b' α
            (wirtingerDelBar b' β (fun w ↦ (φ (e.symm w) : ℂ))) y).re) =
        (∑ i : Fin n, ∑ j : Fin n, ((G y)⁻¹ j i * G y i j).re) +
          ∑ i : Fin n, ∑ j : Fin n, ((G y)⁻¹ j i * (H y i j - G y i j)).re := by
      have htr1' : ∑ i : Fin n, ∑ j : Fin n, ((G y)⁻¹ j i * G y i j).re = (n : ℝ) := by
        simpa [Complex.re_sum] using htr1
      rw [htr1']
      have h42 : (2⁻¹ : ℝ) * (4 * ∑ α : Fin n, ∑ β : Fin n,
          ((G y)⁻¹ β α * wirtingerDel b' α
            (wirtingerDelBar b' β (fun w ↦ (φ (e.symm w) : ℂ))) y).re) =
          ∑ α : Fin n, ∑ β : Fin n,
            ((G y)⁻¹ β α * (2 * wirtingerDel b' α
              (wirtingerDelBar b' β (fun w ↦ (φ (e.symm w) : ℂ))) y)).re := by
        rw [← mul_assoc, show (2⁻¹ : ℝ) * 4 = 2 by norm_num]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        have hre : ((G y)⁻¹ β α * (2 * wirtingerDel b' α
            (wirtingerDelBar b' β (fun w ↦ (φ (e.symm w) : ℂ))) y)).re =
            2 * ((G y)⁻¹ β α * wirtingerDel b' α
              (wirtingerDelBar b' β (fun w ↦ (φ (e.symm w) : ℂ))) y).re := by
          have : (G y)⁻¹ β α * (2 * wirtingerDel b' α
              (wirtingerDelBar b' β (fun w ↦ (φ (e.symm w) : ℂ))) y) =
              ((2 : ℝ) : ℂ) * ((G y)⁻¹ β α * wirtingerDel b' α
                (wirtingerDelBar b' β (fun w ↦ (φ (e.symm w) : ℂ))) y) := by push_cast; ring
          rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact hre.symm
      rw [h42]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hH_sub_G y hy i j]
    have hcast_n : ((m : ℝ) + 1) = (n : ℝ) := by simp [n]
    rw [hcast_n]
    change (n : ℝ) + 2⁻¹ * (4 * ∑ α : Fin n, ∑ β : Fin n,
          ((G y)⁻¹ β α * wirtingerDel b' α
            (wirtingerDelBar b' β (fun w ↦ (φ (e.symm w) : ℂ))) y).re) = _
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.add_re]; congr 1; ring
  have hS_x₀ : S x₀ = ∑ i : Fin n, μ i := by
    have h := hS_inChart z₀ hz₀
    rw [e.left_inv hx₀, hGz0, inv_one, hHz0] at h
    rw [h, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.one_apply, Matrix.diagonal]
  have hprod_μ : ∏ i : Fin n, μ i = Real.exp (φ x₀ + t * f x₀) := by
    have hm := mongeAmpereRatio_inChart b' hσ hτ x_c hz₀
    rw [e.left_inv hx₀] at hm
    have hexp : mongeAmpereRatio hσ hτ x₀ = Real.exp (φ x₀ + t * f x₀) := by
      rw [← hpde x₀, Real.exp_log (mongeAmpereRatio_pos hσ hτ x₀)]
    rw [← hexp, hm]
    symm
    change (((G z₀)⁻¹ * H z₀).det).re = _
    rw [hGz0, inv_one, one_mul, hHz0, Matrix.det_diagonal]
    have hcast : (∏ i : Fin n, (μ i : ℂ)) = ((∏ i : Fin n, μ i : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  have hlap_φ : (4⁻¹ : ℝ) * hτ.kahlerLaplacian φ x₀ =
      (2⁻¹ : ℝ) * ((n : ℝ) - ∑ i : Fin n, (μ i)⁻¹) := by
    have hlap := kahlerLaplacian_inChart b' hτ x_c hx₀
      (φ.contMDiff.contMDiffAt.of_le (by norm_num))
    dsimp only at hlap
    change hτ.kahlerLaplacian φ x₀ =
      4 * ∑ α : Fin n, ∑ β : Fin n, ((H z₀)⁻¹ β α *
        wirtingerDel b' α (wirtingerDelBar b' β (fun w ↦ (φ (e.symm w) : ℂ))) z₀).re at hlap
    rw [hlap, ← mul_assoc, show (4⁻¹ : ℝ) * 4 = 1 by norm_num, one_mul, hH0_inv]
    have hdiag : ∑ α : Fin n, ∑ β : Fin n,
        ((Matrix.diagonal (fun i : Fin n ↦ ((μ i)⁻¹ : ℂ))) β α *
          wirtingerDel b' α (wirtingerDelBar b' β (fun w ↦ (φ (e.symm w) : ℂ))) z₀).re =
        ∑ i : Fin n, (2⁻¹ : ℝ) * ((μ i)⁻¹ * (μ i - 1)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.diagonal_apply_eq]
        have hsub := hH_sub_G z₀ hz₀ i i
        rw [hHz0, hGz0] at hsub
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hsub
        have hw : wirtingerDel b' i (wirtingerDelBar b' i (fun w ↦ (φ (e.symm w) : ℂ))) z₀ =
            ((2⁻¹ * (μ i - 1) : ℝ) : ℂ) := by
          have : (2 : ℂ) * wirtingerDel b' i
              (wirtingerDelBar b' i (fun w ↦ (φ (e.symm w) : ℂ))) z₀ =
              ((μ i - 1 : ℝ) : ℂ) := by push_cast; exact hsub.symm
          have h2ne : (2 : ℂ) ≠ 0 := by norm_num
          apply mul_left_cancel₀ h2ne
          rw [this]; push_cast; ring
        rw [hw, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
      · intro j _ hji; simp [Matrix.diagonal_apply_ne _ hji]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hdiag, ← Finset.mul_sum]
    congr 1
    have hsplit : ∑ i : Fin n, (μ i)⁻¹ * (μ i - 1) = ∑ i : Fin n, (1 - (μ i)⁻¹) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_sub, inv_mul_cancel₀ (hμ_pos i).ne', mul_one]
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  refine ⟨hμ_pos, hS_x₀, hprod_μ, by simpa [n] using hlap_φ, ?_⟩
  -- Holomorphic normal coordinates at `z₀`.
  let c : Fin n → Fin n → Fin n → ℂ := fun p q r ↦ wirtingerDel b' p (fun y ↦ G y q r) z₀
  have hc_symm (p q r : Fin n) : c p q r = c q p r :=
    wirtingerDel_chartHerm_symm b' hσ x_c hz₀ p q r
  let Φ : E → E := holoNormalMap b' z₀ c
  let J : E → Matrix (Fin n) (Fin n) ℂ := holoNormalJac b' c
  let Gt : E → Matrix (Fin n) (Fin n) ℂ := normalPullHerm b' z₀ c G
  let Ht : E → Matrix (Fin n) (Fin n) ℂ := normalPullHerm b' z₀ c H
  have hΦ0 : Φ 0 = z₀ := holoNormalMap_zero b' z₀ c
  have hΦ_cont : ContinuousAt Φ 0 := (contDiff_holoNormalMap b' z₀ c).continuous.continuousAt
  have hΦ_tgt : ∀ᶠ w in 𝓝 (0 : E), Φ w ∈ e.target := hΦ_cont.eventually (hΦ0.symm ▸ hz₀_nhds)
  have hJ_det_ev : ∀ᶠ w in 𝓝 (0 : E), IsUnit (J w).det := by
    have hcd : ContDiffAt ℝ 1 (fun w ↦ (J w).det) 0 :=
      contDiffAt_matrix_det_at fun r α ↦
        ((contDiff_holoNormalJac_entry b' c r α).contDiffAt).of_le (by norm_num)
    have hdet0 : (J 0).det = 1 := by simp [J, holoNormalJac_zero]
    filter_upwards [hcd.continuousAt.eventually_ne (by rw [hdet0]; exact one_ne_zero)] with w hw
    exact isUnit_iff_ne_zero.2 hw
  have hGt0 : Gt 0 = 1 := by dsimp only [Gt]; rw [normalPullHerm_zero, hGz0]
  have hHt0 : Ht 0 = Matrix.diagonal fun i ↦ (μ i : ℂ) := by
    dsimp only [Ht]; rw [normalPullHerm_zero, hHz0]
  have hHt0_inv : (Ht 0)⁻¹ = Matrix.diagonal fun i ↦ ((μ i)⁻¹ : ℂ) := by
    rw [hHt0, ← hHz0, hH0_inv]
  have hGt_cd (i j : Fin n) : ContDiffAt ℝ 4 (fun w ↦ Gt w i j) 0 := by
    have heq : (fun w ↦ Gt w i j) =
        fun w ↦ ∑ r : Fin n, ∑ s : Fin n, J w r i * G (Φ w) r s * star (J w s j) :=
      funext fun w ↦ normalPullHerm_apply b' z₀ c G w i j
    rw [heq]
    refine ContDiffAt.sum fun r _ ↦ ContDiffAt.sum fun s _ ↦ ?_
    have h1 : ContDiffAt ℝ 4 (fun w ↦ J w r i) 0 :=
      (contDiff_holoNormalJac_entry b' c r i).contDiffAt.of_le (by norm_num)
    have h2 : ContDiffAt ℝ 4 (fun w ↦ G (Φ w) r s) 0 := by
      have hg : ContDiffAt ℝ 4 (fun y ↦ G y r s) (Φ 0) := by
        rw [hΦ0]
        exact ((contDiffOn_chartHerm_entry b' σ x_c r s z₀ hz₀).contDiffAt hz₀_nhds).of_le
          (by norm_num)
      exact hg.comp 0 ((contDiff_holoNormalMap b' z₀ c).contDiffAt.of_le (by norm_num))
    have h3 : ContDiffAt ℝ 4 (fun w ↦ star (J w s j)) 0 :=
      Complex.conjCLE.contDiff.contDiffAt.comp 0
        ((contDiff_holoNormalJac_entry b' c s j).contDiffAt.of_le (by norm_num))
    exact (h1.mul h2).mul h3
  have hHt_cd (i j : Fin n) : ContDiffAt ℝ 4 (fun w ↦ Ht w i j) 0 := by
    have heq : (fun w ↦ Ht w i j) =
        fun w ↦ ∑ r : Fin n, ∑ s : Fin n, J w r i * H (Φ w) r s * star (J w s j) :=
      funext fun w ↦ normalPullHerm_apply b' z₀ c H w i j
    rw [heq]
    refine ContDiffAt.sum fun r _ ↦ ContDiffAt.sum fun s _ ↦ ?_
    have h1 : ContDiffAt ℝ 4 (fun w ↦ J w r i) 0 :=
      (contDiff_holoNormalJac_entry b' c r i).contDiffAt.of_le (by norm_num)
    have h2 : ContDiffAt ℝ 4 (fun w ↦ H (Φ w) r s) 0 := by
      have hh : ContDiffAt ℝ 4 (fun y ↦ H y r s) (Φ 0) := by
        rw [hΦ0]
        exact ((contDiffOn_chartHerm_entry b' τ x_c r s z₀ hz₀).contDiffAt hz₀_nhds).of_le
          (by norm_num)
      exact hh.comp 0 ((contDiff_holoNormalMap b' z₀ c).contDiffAt.of_le (by norm_num))
    have h3 : ContDiffAt ℝ 4 (fun w ↦ star (J w s j)) 0 :=
      Complex.conjCLE.contDiff.contDiffAt.comp 0
        ((contDiff_holoNormalJac_entry b' c s j).contDiffAt.of_le (by norm_num))
    exact (h1.mul h2).mul h3
  have hGt_inv_cd (i j : Fin n) : ContDiffAt ℝ 2 (fun w ↦ (Gt w)⁻¹ i j) 0 :=
    contDiffAt_matrix_inv_entry_at (fun p q ↦ (hGt_cd p q).of_le (by norm_num))
      (by rw [hGt0, Matrix.det_one]; exact one_ne_zero) i j
  have hHt_inv_cd (i j : Fin n) : ContDiffAt ℝ 2 (fun w ↦ (Ht w)⁻¹ i j) 0 :=
    contDiffAt_matrix_inv_entry_at (fun p q ↦ (hHt_cd p q).of_le (by norm_num))
      (by
        rw [hHt0, Matrix.det_diagonal]
        exact Finset.prod_ne_zero_iff.2 fun a _ ↦ Complex.ofReal_ne_zero.2 (hμ_pos a).ne') i j
  have hGt_herm_ev : ∀ᶠ w in 𝓝 (0 : E), (Gt w).IsHermitian := by
    filter_upwards [hΦ_tgt] with w hw
    have hGh : (G (Φ w)).IsHermitian := chartHerm_isHermitian b' hσ.invariant x_c hw
    change (Gt w)ᴴ = Gt w
    have hJ1 : ((J w).map star)ᴴ = (J w)ᵀ := by
      ext p q; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply]
    have hJ2 : (J w)ᵀ.conjTranspose = (J w).map star := by
      ext p q; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply]
    dsimp only [Gt]
    rw [normalPullHerm_def]
    change ((J w)ᵀ * G (Φ w) * (J w).map star)ᴴ = (J w)ᵀ * G (Φ w) * (J w).map star
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hJ1, hJ2, hGh.eq, Matrix.mul_assoc]
  have hHt_herm_ev : ∀ᶠ w in 𝓝 (0 : E), (Ht w).IsHermitian := by
    filter_upwards [hΦ_tgt] with w hw
    have hHh : (H (Φ w)).IsHermitian := chartHerm_isHermitian b' hτ.invariant x_c hw
    change (Ht w)ᴴ = Ht w
    have hJ1 : ((J w).map star)ᴴ = (J w)ᵀ := by
      ext p q; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply]
    have hJ2 : (J w)ᵀ.conjTranspose = (J w).map star := by
      ext p q; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply]
    dsimp only [Ht]
    rw [normalPullHerm_def]
    change ((J w)ᵀ * H (Φ w) * (J w).map star)ᴴ = (J w)ᵀ * H (Φ w) * (J w).map star
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hJ1, hJ2, hHh.eq, Matrix.mul_assoc]
  -- Vanishing first derivatives of `G̃` at `0` and Kähler symmetry of `H̃` at `0`.
  have hdel_Gt0 (γ i j : Fin n) : wirtingerDel b' γ (fun w ↦ Gt w i j) 0 = 0 := by
    dsimp only [Gt]
    rw [wirtingerDel_normalPullHerm_zero b' z₀ hc_symm
      (fun r s ↦ ((contDiffOn_chartHerm_entry b' σ x_c r s z₀ hz₀).contDiffAt
        hz₀_nhds).differentiableAt (by simp))]
    rw [hG0]
    simp [c, G, Matrix.one_apply]
  have hdelBar_Gt0 (γ i j : Fin n) : wirtingerDelBar b' γ (fun w ↦ Gt w i j) 0 = 0 := by
    have hh : (fun w ↦ Gt w i j) =ᶠ[𝓝 (0 : E)] fun w ↦ star (Gt w j i) := by
      filter_upwards [hGt_herm_ev] with w hw
      simpa [Matrix.conjTranspose_apply] using
        (congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) hw.eq).symm
    rw [wirtingerDelBar_congr_of_eventuallyEq b' γ hh,
      ← star_wirtingerDel b' γ ((hGt_cd j i).differentiableAt (by simp)), hdel_Gt0, star_zero]
  have hdelBar_GtInv0 (γ i j : Fin n) : wirtingerDelBar b' γ (fun w ↦ (Gt w)⁻¹ i j) 0 = 0 := by
    rw [wirtingerDelBar_matrix_inv b' γ
      (fun p q ↦ (hGt_cd p q).differentiableAt (by simp))
      (fun p q ↦ (hGt_inv_cd p q).differentiableAt (by simp))
      (by rw [hGt0, Matrix.det_one]; exact isUnit_one)]
    simp [hdelBar_Gt0]
  have hdel_Ht0_symm (k i j : Fin n) :
      wirtingerDel b' k (fun w ↦ Ht w i j) 0 = wirtingerDel b' i (fun w ↦ Ht w k j) 0 := by
    have hdH (r s : Fin n) : DifferentiableAt ℝ (fun y ↦ H y r s) z₀ :=
      ((contDiffOn_chartHerm_entry b' τ x_c r s z₀ hz₀).contDiffAt hz₀_nhds).differentiableAt
        (by simp)
    dsimp only [Ht]
    rw [wirtingerDel_normalPullHerm_zero b' z₀ hc_symm hdH k i j,
      wirtingerDel_normalPullHerm_zero b' z₀ hc_symm hdH i k j,
      wirtingerDel_chartHerm_symm b' hτ x_c hz₀ k i j]
    congr 2
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hc_symm k i r]
  have hdelBar_Ht0_star (γ p q : Fin n) :
      wirtingerDelBar b' γ (fun w ↦ Ht w p q) 0 =
        star (wirtingerDel b' γ (fun w ↦ Ht w q p) 0) := by
    have hh : (fun w ↦ Ht w p q) =ᶠ[𝓝 (0 : E)] fun w ↦ star (Ht w q p) := by
      filter_upwards [hHt_herm_ev] with w hw
      simpa [Matrix.conjTranspose_apply] using
        (congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M p q) hw.eq).symm
    rw [wirtingerDelBar_congr_of_eventuallyEq b' γ hh,
      ← star_wirtingerDel b' γ ((hHt_cd q p).differentiableAt (by simp))]
  -- Fourth-order commutation:
  -- `∂_{\bar k} ∂_k (H̃_{i i} - G̃_{i i})(0) = ∂_{\bar i} ∂_i (H̃_{k k} - G̃_{k k})(0)`.
  have hfourth (k i : Fin n) :
      wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ Ht w i i)) 0 -
        wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ Gt w i i)) 0 =
      wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ Ht w k k)) 0 -
        wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ Gt w k k)) 0 := by
    let ψ : E → ℂ := fun w ↦ (φ (e.symm (Φ w)) : ℂ)
    have hψ_cd : ContDiffAt ℝ 4 ψ 0 := by
      have h1 : ContDiffAt ℝ 4 (fun y ↦ (φ (e.symm y) : ℂ)) (Φ 0) := by
        rw [hΦ0]
        exact Complex.ofRealCLM.contDiff.contDiffAt.comp z₀
          (((hφ_c_cd z₀ hz₀).contDiffAt hz₀_nhds).of_le (by norm_num))
      exact h1.comp 0 ((contDiff_holoNormalMap b' z₀ c).contDiffAt.of_le (by norm_num))
    have hdiff_ev (a : Fin n) : (fun w ↦ Ht w a a - Gt w a a) =ᶠ[𝓝 (0 : E)]
        fun w ↦ 2 * wirtingerDel b' a (wirtingerDelBar b' a ψ) w := by
      filter_upwards [hΦ_tgt] with w hw
      have hsub := normalPullHerm_apply b' z₀ c H w a a
      have hsubG := normalPullHerm_apply b' z₀ c G w a a
      have hcd2 : ContDiffAt ℝ 2 (fun y ↦ (φ (e.symm y) : ℂ)) (Φ w) :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp (Φ w)
          (((hφ_c_cd (Φ w) hw).contDiffAt ((isOpen_extChartAt_target x_c).mem_nhds hw)).of_le
            (by norm_num))
      have hcomp := wirtingerDel_wirtingerDelBar_comp_holoNormal b' z₀ hc_symm hcd2 a a
      change normalPullHerm b' z₀ c H w a a - normalPullHerm b' z₀ c G w a a =
        2 * wirtingerDel b' a (wirtingerDelBar b' a
          ((fun y ↦ (φ (e.symm y) : ℂ)) ∘ holoNormalMap b' z₀ c)) w
      rw [hsub, hsubG, hcomp, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hHG := hH_sub_G (Φ w) hw r s
      calc J w r a * H (Φ w) r s * star (J w s a) - J w r a * G (Φ w) r s * star (J w s a)
          = J w r a * star (J w s a) * (H (Φ w) r s - G (Φ w) r s) := by ring
        _ = 2 * (J w r a * star (J w s a) *
              wirtingerDel b' r (wirtingerDelBar b' s (fun y ↦ (φ (e.symm y) : ℂ))) (Φ w)) := by
            rw [hHG]; ring
    have hstep (a b : Fin n) :
        wirtingerDelBar b' a (wirtingerDel b' a (fun w ↦ Ht w b b)) 0 -
          wirtingerDelBar b' a (wirtingerDel b' a (fun w ↦ Gt w b b)) 0 =
        2 * wirtingerDelBar b' a (wirtingerDel b' a
          (wirtingerDel b' b (wirtingerDelBar b' b ψ))) 0 := by
      have hdel_sub : (fun w ↦ wirtingerDel b' a (fun y ↦ Ht y b b) w -
            wirtingerDel b' a (fun y ↦ Gt y b b) w) =ᶠ[𝓝 (0 : E)]
          fun w ↦ 2 * wirtingerDel b' a (wirtingerDel b' b (wirtingerDelBar b' b ψ)) w := by
        have hcdH := (hHt_cd b b).eventually (by simp : (4 : WithTop ℕ∞) ≠ ∞)
        have hcdG := (hGt_cd b b).eventually (by simp : (4 : WithTop ℕ∞) ≠ ∞)
        have hcdψ := hψ_cd.eventually (by simp : (4 : WithTop ℕ∞) ≠ ∞)
        filter_upwards [(hdiff_ev b).eventuallyEq_nhds, hcdH, hcdG, hcdψ] with w hw hHw hGw hψw
        rw [← wirtingerDel_sub b' a (hHw.differentiableAt (by simp))
          (hGw.differentiableAt (by simp)), wirtingerDel_congr_of_eventuallyEq b' a hw]
        have hd_dd : DifferentiableAt ℝ (wirtingerDel b' b (wirtingerDelBar b' b ψ)) w :=
          (contDiffAt_wirtingerDel b' b (n := 2) (by norm_num)
            (contDiffAt_wirtingerDelBar b' b (n := 3) (by norm_num) hψw)).differentiableAt
            (by simp)
        exact wirtingerDel_const_mul b' a 2 hd_dd
      have hd1 : DifferentiableAt ℝ (wirtingerDel b' a (fun y ↦ Ht y b b)) 0 :=
        (contDiffAt_wirtingerDel b' a (n := 3) (by norm_num) (hHt_cd b b)).differentiableAt
          (by simp)
      have hd2 : DifferentiableAt ℝ (wirtingerDel b' a (fun y ↦ Gt y b b)) 0 :=
        (contDiffAt_wirtingerDel b' a (n := 3) (by norm_num) (hGt_cd b b)).differentiableAt
          (by simp)
      have hd3 : DifferentiableAt ℝ
          (wirtingerDel b' a (wirtingerDel b' b (wirtingerDelBar b' b ψ))) 0 :=
        (contDiffAt_wirtingerDel b' a (n := 1) (by norm_num)
          (contDiffAt_wirtingerDel b' b (n := 2) (by norm_num)
            (contDiffAt_wirtingerDelBar b' b (n := 3) (by norm_num) hψ_cd))).differentiableAt
          one_ne_zero
      rw [← wirtingerDelBar_sub b' a hd1 hd2, wirtingerDelBar_congr_of_eventuallyEq b' a hdel_sub,
        wirtingerDelBar_const_mul b' a 2 hd3]
    rw [hstep k i, hstep i k, wirtinger_fourth_comm b' k i hψ_cd]
  -- Pull back `u(w) = S(e.symm (Φ w))` and compute `∂_k u(0)` and `∂_{\bar k} ∂_k u(0)`.
  let u : E → ℝ := fun w ↦ S (e.symm (Φ w))
  have hu_eq : (fun w ↦ (u w : ℂ)) =ᶠ[𝓝 (0 : E)]
      fun w ↦ ∑ i : Fin n, ∑ j : Fin n, (Gt w)⁻¹ j i * Ht w i j := by
    filter_upwards [hΦ_tgt, hJ_det_ev, hGt_herm_ev, hHt_herm_ev] with w hw hJw hGth hHth
    have hG_u : IsUnit (G (Φ w)).det := posDef_isUnit_det (chartHerm_posDef b' hσ x_c hw)
    have hJt_u : IsUnit (J w)ᵀ.det := by rwa [Matrix.det_transpose]
    have hJs_u : IsUnit ((J w).map star).det := by
      have h1 : ((J w).map star).det = star (J w).det :=
        (RingHom.map_det (starRingEnd ℂ) (J w)).symm
      rw [h1]; exact isUnit_iff_ne_zero.2 (star_ne_zero.2 hJw.ne_zero)
    have hGt_inv : (Gt w)⁻¹ = ((J w).map star)⁻¹ * (G (Φ w))⁻¹ * ((J w)ᵀ)⁻¹ := by
      apply Matrix.inv_eq_right_inv
      have hGt_def : Gt w = (J w)ᵀ * G (Φ w) * (J w).map star := rfl
      rw [hGt_def]
      calc (J w)ᵀ * G (Φ w) * (J w).map star * (((J w).map star)⁻¹ * (G (Φ w))⁻¹ * ((J w)ᵀ)⁻¹)
          = (J w)ᵀ * (G (Φ w) * (((J w).map star * ((J w).map star)⁻¹) * (G (Φ w))⁻¹)) *
              ((J w)ᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = (J w)ᵀ * (G (Φ w) * (G (Φ w))⁻¹) * ((J w)ᵀ)⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hJs_u, one_mul]
        _ = (J w)ᵀ * ((J w)ᵀ)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hG_u, mul_one]
        _ = 1 := Matrix.mul_nonsing_inv _ hJt_u
    have htr : ((Gt w)⁻¹ * Ht w).trace = ((G (Φ w))⁻¹ * H (Φ w)).trace := by
      have hHt_def : Ht w = (J w)ᵀ * H (Φ w) * (J w).map star := rfl
      calc ((Gt w)⁻¹ * Ht w).trace
          = (((J w).map star)⁻¹ * ((G (Φ w))⁻¹ * ((J w)ᵀ)⁻¹ * (J w)ᵀ * H (Φ w) *
              (J w).map star)).trace := by
            rw [hGt_inv, hHt_def]; simp only [Matrix.mul_assoc]
        _ = (((J w).map star)⁻¹ * ((G (Φ w))⁻¹ * H (Φ w) * (J w).map star)).trace := by
            have h1 : (G (Φ w))⁻¹ * ((J w)ᵀ)⁻¹ * (J w)ᵀ * H (Φ w) =
                (G (Φ w))⁻¹ * H (Φ w) := by
              rw [Matrix.mul_assoc (G (Φ w))⁻¹ ((J w)ᵀ)⁻¹ (J w)ᵀ, Matrix.nonsing_inv_mul _ hJt_u,
                mul_one]
            rw [h1]
        _ = ((G (Φ w))⁻¹ * H (Φ w) * (J w).map star * ((J w).map star)⁻¹).trace := by
            rw [Matrix.trace_mul_comm]
        _ = ((G (Φ w))⁻¹ * H (Φ w)).trace := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hJs_u, mul_one]
    have hsum_eq : ∑ i : Fin n, ∑ j : Fin n, (Gt w)⁻¹ j i * Ht w i j =
        ((Gt w)⁻¹ * Ht w).trace := by
      rw [Finset.sum_comm, Matrix.trace]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.diag, Matrix.mul_apply]
    have hsum_eq' : ∑ i : Fin n, ∑ j : Fin n, (G (Φ w))⁻¹ j i * H (Φ w) i j =
        ((G (Φ w))⁻¹ * H (Φ w)).trace := by
      rw [Finset.sum_comm, Matrix.trace]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.diag, Matrix.mul_apply]
    have hGt_inv_h : ((Gt w)⁻¹).IsHermitian := hGth.inv
    have him := sum_herm_inv_mul_im_zero hGt_inv_h hHth
    apply Complex.ext
    · simp only [Complex.ofReal_re, u, hS_inChart (Φ w) hw, hsum_eq', ← htr, ← hsum_eq]
    · simp only [Complex.ofReal_im, him]
  have hdel_u_ev (k : Fin n) : wirtingerDel b' k (fun w ↦ (u w : ℂ)) =ᶠ[𝓝 (0 : E)]
      fun w ↦ ∑ i : Fin n, ∑ j : Fin n,
        ((Gt w)⁻¹ j i * wirtingerDel b' k (fun y ↦ Ht y i j) w -
          (∑ p : Fin n, ∑ q : Fin n,
            (Gt w)⁻¹ j p * wirtingerDel b' k (fun y ↦ Gt y p q) w * (Gt w)⁻¹ q i) *
            Ht w i j) := by
    have hGt_ev := Filter.eventually_all.2 fun p : Fin n ↦ Filter.eventually_all.2 fun q : Fin n ↦
      (hGt_cd p q).eventually (by simp : (4 : WithTop ℕ∞) ≠ ∞)
    have hHt_ev := Filter.eventually_all.2 fun p : Fin n ↦ Filter.eventually_all.2 fun q : Fin n ↦
      (hHt_cd p q).eventually (by simp : (4 : WithTop ℕ∞) ≠ ∞)
    have hGi_ev := Filter.eventually_all.2 fun p : Fin n ↦ Filter.eventually_all.2 fun q : Fin n ↦
      (hGt_inv_cd p q).eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)
    have hGt_det_ev : ∀ᶠ w in 𝓝 (0 : E), IsUnit (Gt w).det := by
      have hdet_c := (contDiffAt_matrix_det_at hGt_cd).continuousAt
      filter_upwards [hdet_c.eventually_ne (by rw [hGt0, Matrix.det_one]; exact one_ne_zero)]
        with w hw
      exact isUnit_iff_ne_zero.2 hw
    filter_upwards [hu_eq.eventuallyEq_nhds, hGt_ev, hHt_ev, hGi_ev, hGt_det_ev]
      with w hw hGw hHw hGiw hdetw
    rw [wirtingerDel_congr_of_eventuallyEq b' k hw]
    have hdG (p q : Fin n) : DifferentiableAt ℝ (fun y ↦ Gt y p q) w :=
      (hGw p q).differentiableAt (by simp)
    have hdH (p q : Fin n) : DifferentiableAt ℝ (fun y ↦ Ht y p q) w :=
      (hHw p q).differentiableAt (by simp)
    have hdGi (p q : Fin n) : DifferentiableAt ℝ (fun y ↦ (Gt y)⁻¹ p q) w :=
      (hGiw p q).differentiableAt (by simp)
    rw [wirtingerDel_sum b' k _ fun i _ ↦
      DifferentiableAt.fun_sum fun j _ ↦ (hdGi j i).fun_mul (hdH i j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [wirtingerDel_sum b' k _ fun j _ ↦ (hdGi j i).fun_mul (hdH i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [wirtingerDel_mul b' k (hdGi j i) (hdH i j),
      wirtingerDel_matrix_inv b' k hdG hdGi hdetw j i]
    ring
  have hdel_u0 (k : Fin n) : wirtingerDel b' k (fun w ↦ (u w : ℂ)) 0 =
      ∑ i : Fin n, wirtingerDel b' k (fun y ↦ Ht y i i) 0 := by
    rw [(hdel_u_ev k).self_of_nhds]
    simp [hGt0, hdel_Gt0, Matrix.one_apply]
  have hdelBar_del_u0 (k : Fin n) :
      wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ (u w : ℂ))) 0 =
        ∑ i : Fin n, wirtingerDelBar b' k (wirtingerDel b' k (fun y ↦ Ht y i i)) 0 -
          ∑ i : Fin n, (μ i : ℂ) *
            wirtingerDelBar b' k (wirtingerDel b' k (fun y ↦ Gt y i i)) 0 := by
    rw [wirtingerDelBar_congr_of_eventuallyEq b' k (hdel_u_ev k)]
    have hdGi (p q : Fin n) : DifferentiableAt ℝ (fun w ↦ (Gt w)⁻¹ p q) 0 :=
      (hGt_inv_cd p q).differentiableAt (by simp)
    have hdH (p q : Fin n) : DifferentiableAt ℝ (fun w ↦ Ht w p q) 0 :=
      (hHt_cd p q).differentiableAt (by simp)
    have hd_delH (p q : Fin n) : DifferentiableAt ℝ (wirtingerDel b' k (fun y ↦ Ht y p q)) 0 :=
      (contDiffAt_wirtingerDel b' k (n := 3) (by norm_num) (hHt_cd p q)).differentiableAt (by simp)
    have hd_delG (p q : Fin n) : DifferentiableAt ℝ (wirtingerDel b' k (fun y ↦ Gt y p q)) 0 :=
      (contDiffAt_wirtingerDel b' k (n := 3) (by norm_num) (hGt_cd p q)).differentiableAt (by simp)
    have hd_T1 (i j : Fin n) : DifferentiableAt ℝ
        (fun w ↦ (Gt w)⁻¹ j i * wirtingerDel b' k (fun y ↦ Ht y i j) w) 0 :=
      (hdGi j i).fun_mul (hd_delH i j)
    have hd_T2 (i j : Fin n) : DifferentiableAt ℝ
        (fun w ↦ (∑ p : Fin n, ∑ q : Fin n,
          (Gt w)⁻¹ j p * wirtingerDel b' k (fun y ↦ Gt y p q) w * (Gt w)⁻¹ q i) * Ht w i j) 0 :=
      (DifferentiableAt.fun_sum fun p _ ↦ DifferentiableAt.fun_sum fun q _ ↦
        ((hdGi j p).fun_mul (hd_delG p q)).fun_mul (hdGi q i)).fun_mul (hdH i j)
    rw [wirtingerDelBar_sum b' k _ fun i _ ↦
      DifferentiableAt.fun_sum fun j _ ↦ (hd_T1 i j).fun_sub (hd_T2 i j),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [wirtingerDelBar_sum b' k _ fun j _ ↦ (hd_T1 i j).fun_sub (hd_T2 i j)]
    have hterm (j : Fin n) :
        wirtingerDelBar b' k (fun w ↦
          (Gt w)⁻¹ j i * wirtingerDel b' k (fun y ↦ Ht y i j) w -
            (∑ p : Fin n, ∑ q : Fin n,
              (Gt w)⁻¹ j p * wirtingerDel b' k (fun y ↦ Gt y p q) w * (Gt w)⁻¹ q i) *
              Ht w i j) 0 =
        (1 : Matrix (Fin n) (Fin n) ℂ) j i *
            wirtingerDelBar b' k (wirtingerDel b' k (fun y ↦ Ht y i j)) 0 -
          wirtingerDelBar b' k (wirtingerDel b' k (fun y ↦ Gt y j i)) 0 * Ht 0 i j := by
      rw [wirtingerDelBar_sub b' k (hd_T1 i j) (hd_T2 i j),
        wirtingerDelBar_mul b' k (hdGi j i) (hd_delH i j),
        hdelBar_GtInv0 k j i, zero_mul, zero_add, hGt0, inv_one]
      congr 1
      rw [wirtingerDelBar_mul b' k
        (DifferentiableAt.fun_sum fun p _ ↦ DifferentiableAt.fun_sum fun q _ ↦
          ((hdGi j p).fun_mul (hd_delG p q)).fun_mul (hdGi q i)) (hdH i j)]
      have h0sum : (∑ p : Fin n, ∑ q : Fin n,
          (Gt 0)⁻¹ j p * wirtingerDel b' k (fun y ↦ Gt y p q) 0 * (Gt 0)⁻¹ q i) = 0 := by
        simp [hdel_Gt0]
      rw [h0sum, zero_mul, add_zero]
      congr 1
      rw [wirtingerDelBar_sum b' k _ fun p _ ↦ DifferentiableAt.fun_sum fun q _ ↦
        ((hdGi j p).fun_mul (hd_delG p q)).fun_mul (hdGi q i)]
      have hinner (p : Fin n) :
          wirtingerDelBar b' k (fun w ↦ ∑ q : Fin n,
            (Gt w)⁻¹ j p * wirtingerDel b' k (fun y ↦ Gt y p q) w * (Gt w)⁻¹ q i) 0 =
          (1 : Matrix (Fin n) (Fin n) ℂ) j p *
            wirtingerDelBar b' k (wirtingerDel b' k (fun y ↦ Gt y p i)) 0 := by
        rw [wirtingerDelBar_sum b' k _ fun q _ ↦
          ((hdGi j p).fun_mul (hd_delG p q)).fun_mul (hdGi q i)]
        have hq (q : Fin n) :
            wirtingerDelBar b' k (fun w ↦ (Gt w)⁻¹ j p *
              wirtingerDel b' k (fun y ↦ Gt y p q) w * (Gt w)⁻¹ q i) 0 =
            (1 : Matrix (Fin n) (Fin n) ℂ) j p *
              wirtingerDelBar b' k (wirtingerDel b' k (fun y ↦ Gt y p q)) 0 *
                (1 : Matrix (Fin n) (Fin n) ℂ) q i := by
          rw [wirtingerDelBar_mul b' k ((hdGi j p).fun_mul (hd_delG p q)) (hdGi q i),
            hdel_Gt0, mul_zero, zero_mul, add_zero,
            wirtingerDelBar_mul b' k (hdGi j p) (hd_delG p q),
            hdelBar_GtInv0, zero_mul, zero_add, hGt0, inv_one]
        simp_rw [hq]
        simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      simp_rw [hinner]
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib, hHt0, Matrix.one_apply, Matrix.diagonal_apply,
      ite_mul, mul_ite, one_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  -- Pull back `F(w) = (φ + t f)(e.symm (Φ w)) = log det H̃(w) - log det G̃(w)`.
  let F : E → ℝ := fun w ↦ φ (e.symm (Φ w)) + t * f (e.symm (Φ w))
  have hF_eq : (fun w ↦ (F w : ℂ)) =ᶠ[𝓝 (0 : E)]
      fun w ↦ (Real.log (Ht w).det.re : ℂ) - (Real.log (Gt w).det.re : ℂ) := by
    filter_upwards [hΦ_tgt, hJ_det_ev] with w hw hJw
    have hGt_det : (Gt w).det = ((‖(J w).det‖ ^ 2 : ℝ) : ℂ) * (G (Φ w)).det := by
      have h1 : ((J w).map star).det = star (J w).det :=
        (RingHom.map_det (starRingEnd ℂ) (J w)).symm
      have hGt_def : Gt w = (J w)ᵀ * G (Φ w) * (J w).map star := rfl
      rw [hGt_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h1]
      have hnorm : (J w).det * star (J w).det = ((‖(J w).det‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc (J w).det * (G (Φ w)).det * star (J w).det
          = ((J w).det * star (J w).det) * (G (Φ w)).det := by ring
        _ = ((‖(J w).det‖ ^ 2 : ℝ) : ℂ) * (G (Φ w)).det := by rw [hnorm]
    have hHt_det : (Ht w).det = ((‖(J w).det‖ ^ 2 : ℝ) : ℂ) * (H (Φ w)).det := by
      have h1 : ((J w).map star).det = star (J w).det :=
        (RingHom.map_det (starRingEnd ℂ) (J w)).symm
      have hHt_def : Ht w = (J w)ᵀ * H (Φ w) * (J w).map star := rfl
      rw [hHt_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h1]
      have hnorm : (J w).det * star (J w).det = ((‖(J w).det‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc (J w).det * (H (Φ w)).det * star (J w).det
          = ((J w).det * star (J w).det) * (H (Φ w)).det := by ring
        _ = ((‖(J w).det‖ ^ 2 : ℝ) : ℂ) * (H (Φ w)).det := by rw [hnorm]
    have hG_pos : 0 < (G (Φ w)).det.re := posDef_det_re_pos (chartHerm_posDef b' hσ x_c hw)
    have hH_pos : 0 < (H (Φ w)).det.re := posDef_det_re_pos (chartHerm_posDef b' hτ x_c hw)
    have hG_im : (G (Φ w)).det.im = 0 :=
      isHermitian_det_im_zero (chartHerm_posDef b' hσ x_c hw).isHermitian
    have hH_im : (H (Φ w)).det.im = 0 :=
      isHermitian_det_im_zero (chartHerm_posDef b' hτ x_c hw).isHermitian
    have hJ_pos : 0 < ‖(J w).det‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hJw.ne_zero)
    have hGt_re : (Gt w).det.re = ‖(J w).det‖ ^ 2 * (G (Φ w)).det.re := by
      rw [hGt_det, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hHt_re : (Ht w).det.re = ‖(J w).det‖ ^ 2 * (H (Φ w)).det.re := by
      rw [hHt_det, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hma := mongeAmpereRatio_inChart b' hσ hτ x_c hw
    have hrat : (((G (Φ w))⁻¹ * H (Φ w)).det).re = (H (Φ w)).det.re / (G (Φ w)).det.re := by
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      have hGc : (G (Φ w)).det = ((G (Φ w)).det.re : ℂ) := Complex.ext rfl hG_im
      have hHc : (H (Φ w)).det = ((H (Φ w)).det.re : ℂ) := Complex.ext rfl hH_im
      conv_lhs => rw [hGc, hHc]
      have : (((G (Φ w)).det.re : ℂ)⁻¹ * ((H (Φ w)).det.re : ℂ)) =
          (((H (Φ w)).det.re / (G (Φ w)).det.re : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    have hF_real : F w = Real.log (Ht w).det.re - Real.log (Gt w).det.re := by
      have h1 := hpde (e.symm (Φ w))
      rw [hma, hrat] at h1
      change φ (e.symm (Φ w)) + t * f (e.symm (Φ w)) = _
      rw [← h1, hHt_re, hGt_re, Real.log_mul hJ_pos.ne' hH_pos.ne',
        Real.log_mul hJ_pos.ne' hG_pos.ne', Real.log_div hH_pos.ne' hG_pos.ne']
      ring
    rw [hF_real]; push_cast; rfl
  have hGt_det_im : ∀ᶠ w in 𝓝 (0 : E), (Gt w).det.im = 0 := by
    filter_upwards [hGt_herm_ev] with w hw; exact isHermitian_det_im_zero hw
  have hHt_det_im : ∀ᶠ w in 𝓝 (0 : E), (Ht w).det.im = 0 := by
    filter_upwards [hHt_herm_ev] with w hw; exact isHermitian_det_im_zero hw
  have hGt_det_pos : 0 < (Gt 0).det.re := by rw [hGt0, Matrix.det_one]; simp
  have hHt_det_pos : 0 < (Ht 0).det.re := by
    rw [hHt0, Matrix.det_diagonal]
    have hcast : (∏ i : Fin n, (μ i : ℂ)) = ((∏ i : Fin n, μ i : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re]
    exact Finset.prod_pos fun i _ ↦ hμ_pos i
  have hdelBar_del_F0 (i : Fin n) :
      wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ (F w : ℂ))) 0 =
        (∑ k : Fin n, ((μ k)⁻¹ : ℂ) *
            wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ Ht w k k)) 0) -
          (∑ k : Fin n, ∑ l : Fin n,
            (((μ k * μ l)⁻¹ * ‖wirtingerDel b' i (fun w ↦ Ht w k l) 0‖ ^ 2 : ℝ) : ℂ)) -
          ∑ k : Fin n, wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ Gt w k k)) 0 := by
    have hH_det_cd : ContDiffAt ℝ 2 (fun w ↦ (Ht w).det.re) 0 :=
      Complex.reCLM.contDiff.contDiffAt.comp 0
        (contDiffAt_matrix_det_at fun p q ↦ (hHt_cd p q).of_le (by norm_num))
    have hG_det_cd : ContDiffAt ℝ 2 (fun w ↦ (Gt w).det.re) 0 :=
      Complex.reCLM.contDiff.contDiffAt.comp 0
        (contDiffAt_matrix_det_at fun p q ↦ (hGt_cd p q).of_le (by norm_num))
    have hlogH_cd : ContDiffAt ℝ 2 (fun w ↦ (Real.log (Ht w).det.re : ℂ)) 0 :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp 0 (hH_det_cd.log hHt_det_pos.ne')
    have hlogG_cd : ContDiffAt ℝ 2 (fun w ↦ (Real.log (Gt w).det.re : ℂ)) 0 :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp 0 (hG_det_cd.log hGt_det_pos.ne')
    have hdel_F_ev : wirtingerDel b' i (fun w ↦ (F w : ℂ)) =ᶠ[𝓝 (0 : E)]
        fun w ↦ wirtingerDel b' i (fun y ↦ (Real.log (Ht y).det.re : ℂ)) w -
          wirtingerDel b' i (fun y ↦ (Real.log (Gt y).det.re : ℂ)) w := by
      filter_upwards [hF_eq.eventuallyEq_nhds,
        hlogH_cd.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞),
        hlogG_cd.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)] with w hw hHw hGw
      rw [wirtingerDel_congr_of_eventuallyEq b' i hw,
        wirtingerDel_sub b' i (hHw.differentiableAt (by simp)) (hGw.differentiableAt (by simp))]
    rw [wirtingerDelBar_congr_of_eventuallyEq b' i hdel_F_ev,
      wirtingerDelBar_sub b' i
        ((contDiffAt_wirtingerDel b' i (n := 1) (by norm_num) hlogH_cd).differentiableAt
          one_ne_zero)
        ((contDiffAt_wirtingerDel b' i (n := 1) (by norm_num) hlogG_cd).differentiableAt
          one_ne_zero),
      wirtingerDelBar_wirtingerDel_log_det_re b' i
        (fun p q ↦ (hHt_cd p q).of_le (by norm_num))
        (fun p q ↦ (hHt_inv_cd p q).of_le (by norm_num)) hHt_det_im hHt_det_pos,
      wirtingerDelBar_wirtingerDel_log_det_re b' i
        (fun p q ↦ (hGt_cd p q).of_le (by norm_num))
        (fun p q ↦ (hGt_inv_cd p q).of_le (by norm_num)) hGt_det_im hGt_det_pos]
    rw [hHt0_inv, hGt0, inv_one]
    have hG_zero : ∑ α : Fin n, ∑ β : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        (1 : Matrix (Fin n) (Fin n) ℂ) β p * wirtingerDelBar b' i (fun w ↦ Gt w p q) 0 *
          (1 : Matrix (Fin n) (Fin n) ℂ) q α * wirtingerDel b' i (fun w ↦ Gt w α β) 0 = 0 := by
      simp [hdel_Gt0]
    have hG_first : ∑ α : Fin n, ∑ β : Fin n, (1 : Matrix (Fin n) (Fin n) ℂ) β α *
        wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ Gt w α β)) 0 =
        ∑ k : Fin n, wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ Gt w k k)) 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.one_apply]
    have hH_first : ∑ α : Fin n, ∑ β : Fin n,
        Matrix.diagonal (fun a : Fin n ↦ ((μ a)⁻¹ : ℂ)) β α *
          wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ Ht w α β)) 0 =
        ∑ k : Fin n, ((μ k)⁻¹ : ℂ) *
          wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ Ht w k k)) 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.sum_eq_single k]
        · simp [Matrix.diagonal]
        · intro β _ hβ; simp [Matrix.diagonal_apply_ne _ hβ]
        · intro h; exact (h (Finset.mem_univ k)).elim
    have hH_grad : ∑ α : Fin n, ∑ β : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        Matrix.diagonal (fun a : Fin n ↦ ((μ a)⁻¹ : ℂ)) β p *
          wirtingerDelBar b' i (fun w ↦ Ht w p q) 0 *
          Matrix.diagonal (fun a : Fin n ↦ ((μ a)⁻¹ : ℂ)) q α *
          wirtingerDel b' i (fun w ↦ Ht w α β) 0 =
        ∑ k : Fin n, ∑ l : Fin n,
          (((μ k * μ l)⁻¹ * ‖wirtingerDel b' i (fun w ↦ Ht w k l) 0‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_eq_single l]
      · rw [Finset.sum_eq_single k]
        · simp only [Matrix.diagonal_apply_eq, hdelBar_Ht0_star i l k]
          have hst : star (wirtingerDel b' i (fun w ↦ Ht w k l) 0) *
              wirtingerDel b' i (fun w ↦ Ht w k l) 0 =
              ((‖wirtingerDel b' i (fun w ↦ Ht w k l) 0‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc ((μ l)⁻¹ : ℂ) * star (wirtingerDel b' i (fun w ↦ Ht w k l) 0) * ((μ k)⁻¹ : ℂ) *
                wirtingerDel b' i (fun w ↦ Ht w k l) 0
              = (((μ k)⁻¹ : ℂ) * ((μ l)⁻¹ : ℂ)) *
                  (star (wirtingerDel b' i (fun w ↦ Ht w k l) 0) *
                    wirtingerDel b' i (fun w ↦ Ht w k l) 0) := by ring
            _ = (((μ k * μ l)⁻¹ * ‖wirtingerDel b' i (fun w ↦ Ht w k l) 0‖ ^ 2 : ℝ) : ℂ) := by
                rw [hst]; push_cast; rw [mul_inv]
        · intro q _ hq; simp [Matrix.diagonal_apply_ne _ hq]
        · intro h; exact (h (Finset.mem_univ k)).elim
      · intro p _ hp; simp [Matrix.diagonal_apply_ne _ hp.symm]
      · intro h; exact (h (Finset.mem_univ l)).elim
    rw [hG_zero, sub_zero, hG_first, hH_first, hH_grad]
  -- Relate `Δ_{g_σ} (φ + t f)(x₀)` to `∑ i, (∂_{\bar i} ∂_i F(0)).re`.
  have hsum_F_re :
      (∑ i : Fin n, wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ (F w : ℂ))) 0).re =
      (2⁻¹ : ℝ) * (S x₀ - (n : ℝ)) + t * ((4⁻¹ : ℝ) * hσ.kahlerLaplacian f x₀) := by
    have hF_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x : M ↦ φ x + t * f x) :=
      φ.contMDiff.add (contMDiff_const.mul f.contMDiff)
    have hlap_F := kahlerLaplacian_inChart b' hσ x_c hx₀
      (hF_smooth.contMDiffAt.of_le (by norm_num))
    dsimp only at hlap_F
    have hcast_F : (fun w ↦ (((fun x ↦ φ x + t * f x) ∘ e.symm) w : ℂ)) =
        fun w ↦ (φ (e.symm w) : ℂ) + (t : ℂ) * (f (e.symm w) : ℂ) :=
      funext fun w ↦ by simp
    change hσ.kahlerLaplacian (fun x ↦ φ x + t * f x) x₀ =
      4 * ∑ α : Fin n, ∑ β : Fin n, ((G z₀)⁻¹ β α *
        wirtingerDel b' α (wirtingerDelBar b' β
          (fun w ↦ (((fun x ↦ φ x + t * f x) ∘ e.symm) w : ℂ))) z₀).re at hlap_F
    rw [hcast_F] at hlap_F
    have hF_lin : hσ.kahlerLaplacian (fun x ↦ φ x + t * f x) x₀ =
        hσ.kahlerLaplacian φ x₀ + t * hσ.kahlerLaplacian f x₀ := by
      have h1 := kahlerLaplacian_inChart b' hσ x_c hx₀
        (φ.contMDiff.contMDiffAt.of_le (by norm_num))
      have h2 := kahlerLaplacian_inChart b' hσ x_c hx₀
        (f.contMDiff.contMDiffAt.of_le (by norm_num))
      dsimp only at h1 h2
      rw [hlap_F, h1, h2]
      have hpt (α β : Fin n) :
          wirtingerDel b' α (wirtingerDelBar b' β
              (fun w ↦ (φ (e.symm w) : ℂ) + (t : ℂ) * (f (e.symm w) : ℂ))) z₀ =
          wirtingerDel b' α (wirtingerDelBar b' β (fun w ↦ (φ (e.symm w) : ℂ))) z₀ +
            (t : ℂ) * wirtingerDel b' α (wirtingerDelBar b' β
              (fun w ↦ (f (e.symm w) : ℂ))) z₀ := by
        have hcdφ : ContDiffAt ℝ 2 (fun w ↦ (φ (e.symm w) : ℂ)) z₀ :=
          Complex.ofRealCLM.contDiff.contDiffAt.comp z₀
            (((hφ_c_cd z₀ hz₀).contDiffAt hz₀_nhds).of_le (by norm_num))
        have hcdf : ContDiffAt ℝ 2 (fun w ↦ (f (e.symm w) : ℂ)) z₀ :=
          Complex.ofRealCLM.contDiff.contDiffAt.comp z₀
            (((hf_c_cd z₀ hz₀).contDiffAt hz₀_nhds).of_le (by norm_num))
        have hev : wirtingerDelBar b' β
              (fun w ↦ (φ (e.symm w) : ℂ) + (t : ℂ) * (f (e.symm w) : ℂ)) =ᶠ[𝓝 z₀]
            fun w ↦ wirtingerDelBar b' β (fun y ↦ (φ (e.symm y) : ℂ)) w +
              (t : ℂ) * wirtingerDelBar b' β (fun y ↦ (f (e.symm y) : ℂ)) w := by
          filter_upwards [hcdφ.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞),
            hcdf.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)] with w hφw hfw
          rw [wirtingerDelBar_add b' β (hφw.differentiableAt (by simp))
            ((hfw.differentiableAt (by simp)).const_mul _),
            wirtingerDelBar_const_mul b' β _ (hfw.differentiableAt (by simp))]
        rw [wirtingerDel_congr_of_eventuallyEq b' α hev,
          wirtingerDel_add b' α
            ((contDiffAt_wirtingerDelBar b' β (n := 1) (by norm_num) hcdφ).differentiableAt
              one_ne_zero)
            (((contDiffAt_wirtingerDelBar b' β (n := 1) (by norm_num) hcdf).differentiableAt
              one_ne_zero).const_mul _),
          wirtingerDel_const_mul b' α _
            ((contDiffAt_wirtingerDelBar b' β (n := 1) (by norm_num) hcdf).differentiableAt
              one_ne_zero)]
      have hsum_add : ∑ α : Fin n, ∑ β : Fin n, ((G z₀)⁻¹ β α *
            wirtingerDel b' α (wirtingerDelBar b' β
              (fun w ↦ (φ (e.symm w) : ℂ) + (t : ℂ) * (f (e.symm w) : ℂ))) z₀).re =
          (∑ α : Fin n, ∑ β : Fin n, ((G z₀)⁻¹ β α *
            wirtingerDel b' α (wirtingerDelBar b' β (fun w ↦ (φ (e.symm w) : ℂ))) z₀).re) +
          t * ∑ α : Fin n, ∑ β : Fin n, ((G z₀)⁻¹ β α *
            wirtingerDel b' α (wirtingerDelBar b' β (fun w ↦ (f (e.symm w) : ℂ))) z₀).re := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [hpt α β, mul_add, Complex.add_re]
        congr 1
        have : (G z₀)⁻¹ β α * ((t : ℂ) *
            wirtingerDel b' α (wirtingerDelBar b' β (fun w ↦ (f (e.symm w) : ℂ))) z₀) =
            (t : ℂ) * ((G z₀)⁻¹ β α *
              wirtingerDel b' α (wirtingerDelBar b' β (fun w ↦ (f (e.symm w) : ℂ))) z₀) := by ring
        rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      change 4 * _ = 4 * ∑ α : Fin n, ∑ β : Fin n, ((G z₀)⁻¹ β α *
            wirtingerDel b' α (wirtingerDelBar b' β (fun w ↦ (φ (e.symm w) : ℂ))) z₀).re +
          t * (4 * ∑ α : Fin n, ∑ β : Fin n, ((G z₀)⁻¹ β α *
            wirtingerDel b' α (wirtingerDelBar b' β (fun w ↦ (f (e.symm w) : ℂ))) z₀).re)
      rw [hsum_add]; ring
    have hdiag_F : ∑ α : Fin n, ∑ β : Fin n, ((G z₀)⁻¹ β α *
          wirtingerDel b' α (wirtingerDelBar b' β
            (fun w ↦ (φ (e.symm w) : ℂ) + (t : ℂ) * (f (e.symm w) : ℂ))) z₀).re =
        (∑ i : Fin n, wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ (F w : ℂ))) 0).re := by
      rw [hGz0, inv_one, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, apply_ite Complex.re,
        Complex.zero_re, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      congr 1
      have hcd2 : ContDiffAt ℝ 2
          (fun y ↦ (φ (e.symm y) : ℂ) + (t : ℂ) * (f (e.symm y) : ℂ)) (Φ 0) := by
        rw [hΦ0]
        exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z₀
          (((hφ_c_cd z₀ hz₀).contDiffAt hz₀_nhds).of_le (by norm_num))).add
          (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z₀
            (((hf_c_cd z₀ hz₀).contDiffAt hz₀_nhds).of_le (by norm_num))))
      have hcomp := wirtingerDel_wirtingerDelBar_comp_holoNormal b' z₀ hc_symm hcd2 i i
      have hcomm := wirtingerDel_wirtingerDelBar_comm b' i i
        (hcd2.comp 0 ((contDiff_holoNormalMap b' z₀ c).contDiffAt.of_le (by norm_num)))
      have hfn : (fun w ↦ (F w : ℂ)) =
          (fun y ↦ (φ (e.symm y) : ℂ) + (t : ℂ) * (f (e.symm y) : ℂ)) ∘ Φ := by
        funext w; simp [F]
      rw [hfn, ← hcomm, hcomp, holoNormalJac_zero, holoNormalMap_zero]
      simp [Matrix.one_apply]
    rw [hdiag_F] at hlap_F
    rw [hF_lin] at hlap_F
    have hS_lap : hσ.kahlerLaplacian φ x₀ = 2 * (S x₀ - (n : ℝ)) := by
      simp only [S, n]; push_cast; ring
    linarith
  -- Compute `(1/4) Δ_{g_τ} (log S)(x₀)` via `u = S ∘ e.symm ∘ Φ`.
  have hS_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ S :=
    contMDiff_const.add (contMDiff_const.mul (kahlerLaplacian_contMDiff hσ φ))
  have hS_pos : 0 < S x₀ := hS_min.trans_le hS_ge
  have hlogS_cd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (fun x ↦ Real.log (S x)) x₀ :=
    (Real.contDiffAt_log.mpr hS_pos.ne').contMDiffAt.comp x₀
      (hS_smooth.contMDiffAt.of_le (by norm_num))
  have hu_cd : ContDiffAt ℝ 2 (fun w ↦ (u w : ℂ)) 0 := by
    have h1 : ContDiffAt ℝ 2 (fun y ↦ (S (e.symm y) : ℂ)) (Φ 0) := by
      rw [hΦ0]
      have hsymm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 e.symm z₀ :=
        (contMDiffOn_extChartAt_symm (n := (2 : ℕ∞)) x_c).contMDiffAt hz₀_nhds
      have hS_e : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 S (e.symm z₀) := by
        rw [e.left_inv hx₀]; exact hS_smooth.contMDiffAt.of_le (by norm_num)
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp z₀
        (contMDiffAt_iff_contDiffAt.mp (hS_e.comp z₀ hsymm))
    exact h1.comp 0 ((contDiff_holoNormalMap b' z₀ c).contDiffAt.of_le (by norm_num))
  have hu_real_cd : ContDiffAt ℝ 2 u 0 := Complex.reCLM.contDiff.contDiffAt.comp 0 hu_cd
  have hu0 : u 0 = S x₀ := by
    change S (e.symm (Φ 0)) = S x₀
    rw [hΦ0, show z₀ = e x₀ from rfl, e.left_inv hx₀]
  have hlap_logS : (4⁻¹ : ℝ) * hτ.kahlerLaplacian (fun x ↦ Real.log (S x)) x₀ =
      (S x₀)⁻¹ * (∑ k : Fin n, ((μ k)⁻¹ : ℂ) *
        wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ (u w : ℂ))) 0).re -
      ((S x₀) ^ 2)⁻¹ * ∑ k : Fin n, (μ k)⁻¹ * ‖wirtingerDel b' k (fun w ↦ (u w : ℂ)) 0‖ ^ 2 := by
    have hlap := kahlerLaplacian_inChart b' hτ x_c hx₀ hlogS_cd
    dsimp only at hlap
    change hτ.kahlerLaplacian (fun x ↦ Real.log (S x)) x₀ =
      4 * ∑ α : Fin n, ∑ β : Fin n, ((H z₀)⁻¹ β α *
        wirtingerDel b' α (wirtingerDelBar b' β
          (fun w ↦ (Real.log (S (e.symm w)) : ℂ))) z₀).re at hlap
    have hH0_inv' : (H z₀)⁻¹ = Matrix.diagonal (fun i : Fin n ↦ ((μ i)⁻¹ : ℂ)) := hH0_inv
    rw [hlap, ← mul_assoc, show (4⁻¹ : ℝ) * 4 = 1 by norm_num, one_mul, hH0_inv']
    have hdiag (k : Fin n) :
        ∑ β : Fin n, (Matrix.diagonal (fun i : Fin n ↦ ((μ i)⁻¹ : ℂ)) β k *
          wirtingerDel b' k (wirtingerDelBar b' β
            (fun w ↦ (Real.log (S (e.symm w)) : ℂ))) z₀).re =
        (S x₀)⁻¹ * (((μ k)⁻¹ : ℂ) *
          wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ (u w : ℂ))) 0).re -
        ((S x₀) ^ 2)⁻¹ * ((μ k)⁻¹ * ‖wirtingerDel b' k (fun w ↦ (u w : ℂ)) 0‖ ^ 2) := by
      rw [Finset.sum_eq_single k]
      · simp only [Matrix.diagonal_apply_eq]
        have hcd_log_y : ContDiffAt ℝ 2 (fun y ↦ (Real.log (S (e.symm y)) : ℂ)) (Φ 0) := by
          rw [hΦ0]
          have hsymm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 e.symm z₀ :=
            (contMDiffOn_extChartAt_symm (n := (2 : ℕ∞)) x_c).contMDiffAt hz₀_nhds
          have hcomp_md : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (fun y ↦ Real.log (S (e.symm y))) z₀ := by
            have hl : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (fun x ↦ Real.log (S x)) (e.symm z₀) := by
              rwa [e.left_inv hx₀]
            exact hl.comp z₀ hsymm
          exact Complex.ofRealCLM.contDiff.contDiffAt.comp z₀
            (contMDiffAt_iff_contDiffAt.mp hcomp_md)
        have hcomp := wirtingerDel_wirtingerDelBar_comp_holoNormal b' z₀ hc_symm hcd_log_y k k
        have hfn : (fun w ↦ (Real.log (u w) : ℂ)) =
            (fun y ↦ (Real.log (S (e.symm y)) : ℂ)) ∘ Φ := rfl
        have hcomm := wirtingerDel_wirtingerDelBar_comm b' k k
          (hcd_log_y.comp 0 ((contDiff_holoNormalMap b' z₀ c).contDiffAt.of_le (by norm_num)))
        have hdd_eq : wirtingerDel b' k (wirtingerDelBar b' k
            (fun w ↦ (Real.log (S (e.symm w)) : ℂ))) z₀ =
            wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ (Real.log (u w) : ℂ))) 0 := by
          rw [hfn, ← hcomm, hcomp, holoNormalJac_zero, holoNormalMap_zero]
          simp [Matrix.one_apply]
        rw [hdd_eq]
        have hdel_log : wirtingerDel b' k (fun w ↦ (Real.log (u w) : ℂ)) =ᶠ[𝓝 (0 : E)]
            fun w ↦ ((u w)⁻¹ : ℂ) * wirtingerDel b' k (fun y ↦ (u y : ℂ)) w := by
          filter_upwards [hu_real_cd.continuousAt.eventually (Ioi_mem_nhds (hu0.symm ▸ hS_pos)),
            hu_real_cd.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)] with w hposw hcdw
          have hd_u : DifferentiableAt ℝ u w := hcdw.differentiableAt (by simp)
          have hf1 : HasFDerivAt (fun y ↦ (Real.log (u y) : ℂ))
              (Complex.ofRealCLM.comp (((u w)⁻¹ : ℝ) • fderiv ℝ u w)) w :=
            Complex.ofRealCLM.hasFDerivAt.comp w
              ((Real.hasDerivAt_log hposw.ne').comp_hasFDerivAt w hd_u.hasFDerivAt)
          have hf2 : HasFDerivAt (fun y ↦ (u y : ℂ))
              (Complex.ofRealCLM.comp (fderiv ℝ u w)) w :=
            Complex.ofRealCLM.hasFDerivAt.comp w hd_u.hasFDerivAt
          rw [wirtingerDel_def, wirtingerDel_def, hf1.fderiv, hf2.fderiv]
          simp only [ContinuousLinearMap.comp_apply, smul_apply,
            Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]
          ring
        have hinv_eq : (fun w ↦ ((u w : ℂ))⁻¹) = fun w ↦ (((u w)⁻¹ : ℝ) : ℂ) :=
          funext fun w ↦ (Complex.ofReal_inv (u w)).symm
        have hd_uinv : DifferentiableAt ℝ (fun w ↦ ((u w)⁻¹ : ℂ)) 0 := by
          rw [hinv_eq]
          exact Complex.ofRealCLM.differentiableAt.comp 0
            ((hu_real_cd.differentiableAt (by simp)).inv (hu0.symm ▸ hS_pos.ne'))
        have hd_delu : DifferentiableAt ℝ (wirtingerDel b' k (fun y ↦ (u y : ℂ))) 0 :=
          (contDiffAt_wirtingerDel b' k (n := 1) (by norm_num) hu_cd).differentiableAt one_ne_zero
        have hdelBar_uinv : wirtingerDelBar b' k (fun w ↦ ((u w)⁻¹ : ℂ)) 0 =
            -(((S x₀) ^ 2)⁻¹ : ℂ) * star (wirtingerDel b' k (fun y ↦ (u y : ℂ)) 0) := by
          have hd_u0 : DifferentiableAt ℝ u 0 := hu_real_cd.differentiableAt (by simp)
          have hf1 : HasFDerivAt (fun y ↦ ((u y)⁻¹ : ℂ))
              (Complex.ofRealCLM.comp ((-((u 0) ^ 2)⁻¹ : ℝ) • fderiv ℝ u 0)) 0 := by
            rw [hinv_eq]
            exact Complex.ofRealCLM.hasFDerivAt.comp 0
              ((hasDerivAt_inv (hu0.symm ▸ hS_pos.ne')).comp_hasFDerivAt 0 hd_u0.hasFDerivAt)
          have hf2 : HasFDerivAt (fun y ↦ (u y : ℂ))
              (Complex.ofRealCLM.comp (fderiv ℝ u 0)) 0 :=
            Complex.ofRealCLM.hasFDerivAt.comp 0 hd_u0.hasFDerivAt
          rw [star_wirtingerDel_ofReal b' k hd_u0]
          rw [wirtingerDelBar_def, wirtingerDelBar_def, hf1.fderiv, hf2.fderiv, hu0]
          simp only [ContinuousLinearMap.comp_apply, smul_apply,
            Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_inv,
            Complex.ofReal_pow, Complex.ofReal_mul]
          ring
        rw [wirtingerDelBar_congr_of_eventuallyEq b' k hdel_log,
          wirtingerDelBar_mul b' k hd_uinv hd_delu, hdelBar_uinv, hu0]
        have hst : star (wirtingerDel b' k (fun y ↦ (u y : ℂ)) 0) *
            wirtingerDel b' k (fun y ↦ (u y : ℂ)) 0 =
            ((‖wirtingerDel b' k (fun y ↦ (u y : ℂ)) 0‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hrew : ((μ k)⁻¹ : ℂ) * (-(((S x₀) ^ 2)⁻¹ : ℂ) *
              star (wirtingerDel b' k (fun y ↦ (u y : ℂ)) 0) *
              wirtingerDel b' k (fun y ↦ (u y : ℂ)) 0 +
              ((S x₀)⁻¹ : ℂ) * wirtingerDelBar b' k (wirtingerDel b' k (fun y ↦ (u y : ℂ))) 0) =
            (((S x₀)⁻¹ : ℝ) : ℂ) * (((μ k)⁻¹ : ℂ) *
              wirtingerDelBar b' k (wirtingerDel b' k (fun y ↦ (u y : ℂ))) 0) -
            ((((S x₀) ^ 2)⁻¹ * ((μ k)⁻¹ *
              ‖wirtingerDel b' k (fun y ↦ (u y : ℂ)) 0‖ ^ 2) : ℝ) : ℂ) := by
          calc _ = ((S x₀)⁻¹ : ℂ) * (((μ k)⁻¹ : ℂ) *
                  wirtingerDelBar b' k (wirtingerDel b' k (fun y ↦ (u y : ℂ))) 0) -
                (((S x₀) ^ 2)⁻¹ : ℂ) * ((μ k)⁻¹ : ℂ) *
                  (star (wirtingerDel b' k (fun y ↦ (u y : ℂ)) 0) *
                    wirtingerDel b' k (fun y ↦ (u y : ℂ)) 0) := by ring
            _ = _ := by rw [hst]; push_cast; ring
        rw [hrew, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      · intro β _ hβ; simp [Matrix.diagonal_apply_ne _ hβ]
      · intro h; exact (h (Finset.mem_univ k)).elim
    simp_rw [hdiag, Finset.sum_sub_distrib, ← Finset.mul_sum, Complex.re_sum]
  -- Combine all algebraic identities and Cauchy–Schwarz!
  have halg : (∑ k : Fin n, ((μ k)⁻¹ : ℂ) *
        wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ (u w : ℂ))) 0) =
      (∑ i : Fin n, wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ (F w : ℂ))) 0) +
      (∑ i : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (((μ k * μ l)⁻¹ * ‖wirtingerDel b' i (fun w ↦ Ht w k l) 0‖ ^ 2 : ℝ) : ℂ)) +
      (∑ k : Fin n, ∑ i : Fin n,
        ((1 + (μ k)⁻¹ - μ i * (μ k)⁻¹ : ℝ) : ℂ) *
          wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ Gt w i i)) 0) -
      (∑ k : Fin n, ∑ i : Fin n, ((μ k)⁻¹ : ℂ) *
        wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ Gt w k k)) 0) := by
    have hstep1 : ∑ k : Fin n, ((μ k)⁻¹ : ℂ) *
          wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ (u w : ℂ))) 0 =
        (∑ k : Fin n, ∑ i : Fin n, ((μ k)⁻¹ : ℂ) *
            wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ Ht w k k)) 0) +
        (∑ k : Fin n, ∑ i : Fin n, (((μ k)⁻¹ - μ i * (μ k)⁻¹ : ℝ) : ℂ) *
            wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ Gt w i i)) 0) -
        (∑ k : Fin n, ∑ i : Fin n, ((μ k)⁻¹ : ℂ) *
            wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ Gt w k k)) 0) := by
      simp_rw [hdelBar_del_u0, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
      have hrew (k i : Fin n) :
          ((μ k)⁻¹ : ℂ) * wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ Ht w i i)) 0 -
            ((μ k)⁻¹ : ℂ) * ((μ i : ℂ) *
              wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ Gt w i i)) 0) =
          ((μ k)⁻¹ : ℂ) * wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ Ht w k k)) 0 +
            (((μ k)⁻¹ - μ i * (μ k)⁻¹ : ℝ) : ℂ) *
              wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ Gt w i i)) 0 -
            ((μ k)⁻¹ : ℂ) * wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ Gt w k k)) 0 := by
        have hf4 := hfourth k i
        have hHt_eq : wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ Ht w i i)) 0 =
            wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ Ht w k k)) 0 +
              wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ Gt w i i)) 0 -
              wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ Gt w k k)) 0 := by
          linear_combination hf4
        rw [hHt_eq]; push_cast; ring
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hrew k i
    have hstep2 : ∑ k : Fin n, ∑ i : Fin n, ((μ k)⁻¹ : ℂ) *
          wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ Ht w k k)) 0 =
        (∑ i : Fin n, wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ (F w : ℂ))) 0) +
        (∑ i : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (((μ k * μ l)⁻¹ * ‖wirtingerDel b' i (fun w ↦ Ht w k l) 0‖ ^ 2 : ℝ) : ℂ)) +
        (∑ k : Fin n, ∑ i : Fin n,
          wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ Gt w i i)) 0) := by
      rw [Finset.sum_comm]
      have hGswap : ∑ k : Fin n, ∑ i : Fin n,
          wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ Gt w i i)) 0 =
          ∑ i : Fin n, ∑ k : Fin n,
            wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ Gt w k k)) 0 := by
        rw [Finset.sum_comm]
      rw [hGswap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hdelBar_del_F0 i]; ring
    rw [hstep1, hstep2]
    have hcomb : (∑ k : Fin n, ∑ i : Fin n,
          wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ Gt w i i)) 0) +
        (∑ k : Fin n, ∑ i : Fin n, (((μ k)⁻¹ - μ i * (μ k)⁻¹ : ℝ) : ℂ) *
          wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ Gt w i i)) 0) =
        ∑ k : Fin n, ∑ i : Fin n, ((1 + (μ k)⁻¹ - μ i * (μ k)⁻¹ : ℝ) : ℂ) *
          wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ Gt w i i)) 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast; ring
    linear_combination hcomb
  -- Gradient cancellation via Cauchy–Schwarz + Kähler symmetry `∂_k H̃_{i i}(0) = ∂_i H̃_{k i}(0)`.
  have hgrad_cancel :
      ((S x₀) ^ 2)⁻¹ * ∑ k : Fin n, (μ k)⁻¹ * ‖wirtingerDel b' k (fun w ↦ (u w : ℂ)) 0‖ ^ 2 ≤
      (S x₀)⁻¹ * ∑ i : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (μ k * μ l)⁻¹ * ‖wirtingerDel b' i (fun w ↦ Ht w k l) 0‖ ^ 2 := by
    have hcs := cauchy_schwarz_aubinYau hμ_pos
      (fun i k : Fin n ↦ wirtingerDel b' i (fun w ↦ Ht w k i) 0)
    rw [← hS_x₀] at hcs
    have hu_sum (k : Fin n) : wirtingerDel b' k (fun w ↦ (u w : ℂ)) 0 =
        ∑ i : Fin n, wirtingerDel b' i (fun w ↦ Ht w k i) 0 := by
      rw [hdel_u0 k]
      exact Finset.sum_congr rfl fun i _ ↦ hdel_Ht0_symm k i i
    simp_rw [hu_sum]
    have h1 : ((S x₀) ^ 2)⁻¹ * ∑ k : Fin n, (μ k)⁻¹ *
          ‖∑ i : Fin n, wirtingerDel b' i (fun w ↦ Ht w k i) 0‖ ^ 2 ≤
        (S x₀)⁻¹ * ∑ k : Fin n, ∑ i : Fin n,
          (μ k * μ i)⁻¹ * ‖wirtingerDel b' i (fun w ↦ Ht w k i) 0‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hcs (inv_nonneg.2 (sq_nonneg (S x₀)))
      have hsimp : ((S x₀) ^ 2)⁻¹ * (S x₀ * ∑ k : Fin n, ∑ i : Fin n,
            (μ k * μ i)⁻¹ * ‖wirtingerDel b' i (fun w ↦ Ht w k i) 0‖ ^ 2) =
          (S x₀)⁻¹ * ∑ k : Fin n, ∑ i : Fin n,
            (μ k * μ i)⁻¹ * ‖wirtingerDel b' i (fun w ↦ Ht w k i) 0‖ ^ 2 := by
        field_simp [hS_pos.ne']
      rwa [hsimp] at hmul
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hS_pos.le))
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    exact Finset.single_le_sum
      (f := fun l : Fin n ↦ (μ k * μ l)⁻¹ * ‖wirtingerDel b' i (fun w ↦ Ht w k l) 0‖ ^ 2)
      (fun l _ ↦ mul_nonneg (inv_nonneg.2 (mul_pos (hμ_pos k) (hμ_pos l)).le) (sq_nonneg _))
      (Finset.mem_univ i)
  -- Bound the curvature terms and `F` term.
  let T : ℝ := ∑ k : Fin n, (μ k)⁻¹
  have hT_nonneg : 0 ≤ T := Finset.sum_nonneg fun k _ ↦ inv_nonneg.2 (hμ_pos k).le
  have hS_inv_le : (S x₀)⁻¹ ≤ S_min⁻¹ := inv_anti₀ hS_min hS_ge
  have hcurv1 :
      -((n : ℝ) ^ 2 * C_G + (n : ℝ) * C_G * T + S x₀ * C_G * T) ≤
      (∑ k : Fin n, ∑ i : Fin n, ((1 + (μ k)⁻¹ - μ i * (μ k)⁻¹ : ℝ) : ℂ) *
        wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ Gt w i i)) 0).re := by
    rw [Complex.re_sum]
    have hpt (k i : Fin n) :
        -(C_G + (μ k)⁻¹ * C_G + μ i * (μ k)⁻¹ * C_G) ≤
        (((1 + (μ k)⁻¹ - μ i * (μ k)⁻¹ : ℝ) : ℂ) *
          wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ Gt w i i)) 0).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hre_le : |(wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ Gt w i i)) 0).re| ≤ C_G :=
        (Complex.abs_re_le_norm _).trans (hG_curv k i)
      have habs : |(1 + (μ k)⁻¹ - μ i * (μ k)⁻¹) *
          (wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ Gt w i i)) 0).re| ≤
          (1 + (μ k)⁻¹ + μ i * (μ k)⁻¹) * C_G := by
        rw [abs_mul]
        have h1 : |1 + (μ k)⁻¹ - μ i * (μ k)⁻¹| ≤ 1 + (μ k)⁻¹ + μ i * (μ k)⁻¹ := by
          have ha : 0 ≤ (μ k)⁻¹ := inv_nonneg.2 (hμ_pos k).le
          have hb : 0 ≤ μ i * (μ k)⁻¹ := mul_nonneg (hμ_pos i).le ha
          rw [abs_le]; constructor <;> linarith
        have hpos_i := hμ_pos i
        have hpos_k := hμ_pos k
        exact mul_le_mul h1 hre_le (abs_nonneg _) (by positivity)
      linarith [(abs_le.1 habs).1]
    calc -((n : ℝ) ^ 2 * C_G + (n : ℝ) * C_G * T + S x₀ * C_G * T)
        = ∑ k : Fin n, ∑ i : Fin n, -(C_G + (μ k)⁻¹ * C_G + μ i * (μ k)⁻¹ * C_G) := by
          simp_rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum,
            ← hS_x₀]
          simp_rw [← Finset.sum_mul]
          dsimp only [T]
          ring
      _ ≤ ∑ k : Fin n, ∑ i : Fin n, (((1 + (μ k)⁻¹ - μ i * (μ k)⁻¹ : ℝ) : ℂ) *
            wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ Gt w i i)) 0).re :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ hpt k i
      _ = ∑ k : Fin n, (∑ i : Fin n, ((1 + (μ k)⁻¹ - μ i * (μ k)⁻¹ : ℝ) : ℂ) *
            wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ Gt w i i)) 0).re :=
          Finset.sum_congr rfl fun k _ ↦ (Complex.re_sum _ _).symm
  have hcurv2 :
      -((n : ℝ) * C_G * T) ≤
      -(∑ k : Fin n, ∑ i : Fin n, ((μ k)⁻¹ : ℂ) *
        wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ Gt w k k)) 0).re := by
    rw [Complex.re_sum]
    have hpt (k i : Fin n) :
        (((μ k)⁻¹ : ℂ) * wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ Gt w k k)) 0).re ≤
          (μ k)⁻¹ * C_G := by
      rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      exact mul_le_mul_of_nonneg_left
        ((Complex.re_le_norm _).trans (hG_curv i k)) (inv_nonneg.2 (hμ_pos k).le)
    have hsum_le : ∑ k : Fin n, (∑ i : Fin n, ((μ k)⁻¹ : ℂ) *
          wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ Gt w k k)) 0).re ≤
        (n : ℝ) * C_G * T := by
      calc ∑ k : Fin n, (∑ i : Fin n, ((μ k)⁻¹ : ℂ) *
              wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ Gt w k k)) 0).re
          = ∑ k : Fin n, ∑ i : Fin n, (((μ k)⁻¹ : ℂ) *
              wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ Gt w k k)) 0).re :=
            Finset.sum_congr rfl fun k _ ↦ Complex.re_sum _ _
        _ ≤ ∑ k : Fin n, ∑ _i : Fin n, (μ k)⁻¹ * C_G :=
            Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ hpt k i
        _ = (n : ℝ) * C_G * T := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.sum_mul, ← Finset.mul_sum]
            change (n : ℝ) * (T * C_G) = (n : ℝ) * C_G * T; ring
    linarith
  have hF_low : -((n : ℝ) / 2 + M_Δf / 4) ≤
      (∑ i : Fin n, wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ (F w : ℂ))) 0).re := by
    rw [hsum_F_re]
    have htf : -(M_Δf / 4) ≤ t * ((4⁻¹ : ℝ) * hσ.kahlerLaplacian f x₀) := by
      have habs : |t * ((4⁻¹ : ℝ) * hσ.kahlerLaplacian f x₀)| ≤ M_Δf / 4 := by
        rw [abs_mul, abs_of_nonneg ht.1, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4⁻¹)]
        calc t * (4⁻¹ * |hσ.kahlerLaplacian f x₀|) ≤ 1 * (4⁻¹ * M_Δf) :=
              mul_le_mul ht.2 (mul_le_mul_of_nonneg_left hΔf (by positivity)) (by positivity)
                zero_le_one
          _ = M_Δf / 4 := by ring
      exact (abs_le.1 habs).1
    linarith [hS_pos]
  -- Put everything together into `hlap_logS`.
  rw [hlap_logS, halg, Complex.sub_re, Complex.add_re, Complex.add_re]
  have hgrad_re : (∑ i : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (((μ k * μ l)⁻¹ * ‖wirtingerDel b' i (fun w ↦ Ht w k l) 0‖ ^ 2 : ℝ) : ℂ)).re =
      ∑ i : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (μ k * μ l)⁻¹ * ‖wirtingerDel b' i (fun w ↦ Ht w k l) 0‖ ^ 2 := by
    simp only [Complex.re_sum, Complex.ofReal_re]
  rw [hgrad_re]
  have hcombine :
      (S x₀)⁻¹ * (-((n : ℝ) / 2 + M_Δf / 4 + (n : ℝ) ^ 2 * C_G) -
        (2 * (n : ℝ) * C_G + S x₀ * C_G) * T) ≤
      (S x₀)⁻¹ * ((∑ i : Fin n, wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ (F w : ℂ))) 0).re +
        (∑ i : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (μ k * μ l)⁻¹ * ‖wirtingerDel b' i (fun w ↦ Ht w k l) 0‖ ^ 2) +
        (∑ k : Fin n, ∑ i : Fin n, ((1 + (μ k)⁻¹ - μ i * (μ k)⁻¹ : ℝ) : ℂ) *
          wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ Gt w i i)) 0).re -
        (∑ k : Fin n, ∑ i : Fin n, ((μ k)⁻¹ : ℂ) *
          wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ Gt w k k)) 0).re) -
      ((S x₀) ^ 2)⁻¹ * ∑ k : Fin n, (μ k)⁻¹ * ‖wirtingerDel b' k (fun w ↦ (u w : ℂ)) 0‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (show
      -((n : ℝ) / 2 + M_Δf / 4 + (n : ℝ) ^ 2 * C_G) - (2 * (n : ℝ) * C_G + S x₀ * C_G) * T ≤
      (∑ i : Fin n, wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ (F w : ℂ))) 0).re +
        (∑ k : Fin n, ∑ i : Fin n, ((1 + (μ k)⁻¹ - μ i * (μ k)⁻¹ : ℝ) : ℂ) *
          wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ Gt w i i)) 0).re -
        (∑ k : Fin n, ∑ i : Fin n, ((μ k)⁻¹ : ℂ) *
          wirtingerDelBar b' i (wirtingerDel b' i (fun w ↦ Gt w k k)) 0).re by linarith)
      (inv_nonneg.2 hS_pos.le)
    linarith [hgrad_cancel]
  refine le_trans ?_ hcombine
  have h1_nonneg : 0 ≤ (n : ℝ) / 2 + M_Δf / 4 + (n : ℝ) ^ 2 * C_G := by positivity
  have h2_nonneg : 0 ≤ 2 * (n : ℝ) * C_G * T := by positivity
  have hS_inv_mul : (S x₀)⁻¹ * (S x₀ * C_G * T) = C_G * T := by
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul]
  have hbound1 : ((n : ℝ) / 2 + M_Δf / 4 + (n : ℝ) ^ 2 * C_G) * (S x₀)⁻¹ ≤
      ((n : ℝ) / 2 + M_Δf / 4 + (n : ℝ) ^ 2 * C_G) * S_min⁻¹ :=
    mul_le_mul_of_nonneg_left hS_inv_le h1_nonneg
  have hbound2 : 2 * (n : ℝ) * C_G * T * (S x₀)⁻¹ ≤ 2 * (n : ℝ) * C_G * T * S_min⁻¹ :=
    mul_le_mul_of_nonneg_left hS_inv_le h2_nonneg
  have hexpand : (S x₀)⁻¹ * (-((n : ℝ) / 2 + M_Δf / 4 + (n : ℝ) ^ 2 * C_G) -
        (2 * (n : ℝ) * C_G + S x₀ * C_G) * T) =
      -((n : ℝ) / 2 + M_Δf / 4 + (n : ℝ) ^ 2 * C_G) * (S x₀)⁻¹ -
        2 * (n : ℝ) * C_G * T * (S x₀)⁻¹ - C_G * T := by
    calc _ = -((n : ℝ) / 2 + M_Δf / 4 + (n : ℝ) ^ 2 * C_G) * (S x₀)⁻¹ -
            2 * (n : ℝ) * C_G * T * (S x₀)⁻¹ - (S x₀)⁻¹ * (S x₀ * C_G * T) := by ring
      _ = _ := by rw [hS_inv_mul]
  rw [hexpand]
  have hcast_n : ((m : ℝ) + 1) = (n : ℝ) := by simp [n]
  rw [hcast_n]
  change -((n : ℝ) / 2 + M_Δf / 4 + (n : ℝ) ^ 2 * C_G) * S_min⁻¹ -
      (C_G + 2 * (n : ℝ) * C_G * S_min⁻¹) * T ≤ _
  have hgoal_rew : -((n : ℝ) / 2 + M_Δf / 4 + (n : ℝ) ^ 2 * C_G) * S_min⁻¹ -
        (C_G + 2 * (n : ℝ) * C_G * S_min⁻¹) * T =
      -((n : ℝ) / 2 + M_Δf / 4 + (n : ℝ) ^ 2 * C_G) * S_min⁻¹ -
        2 * (n : ℝ) * C_G * T * S_min⁻¹ - C_G * T := by ring
  rw [hgoal_rew]
  linarith

end PointwiseLaplacian

end TauCeti.SmoothTwoForm.IsKahler
