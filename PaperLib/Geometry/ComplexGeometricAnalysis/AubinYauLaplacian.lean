/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerAtlas
public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerLinearPde
import PaperLib.Geometry.ComplexGeometricAnalysis.AubinYauPointwise
import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerNormal
import PaperLib.Geometry.ComplexGeometricAnalysis.AubinYauWirt
import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerCharts
import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerCoords

/-!
# Aubin–Yau `C⁰` and `C²` (Laplacian) A Priori Estimates

This file establishes the uniform `C⁰` and Aubin–Yau `C²` (Laplacian) a priori estimates for
smooth solutions `φ` of the continuity-method complex Monge–Ampère equation
`log (mongeAmpereRatio hσ hτ x) = φ x + t * f x` (`t ∈ [0, 1]`, `τ = σ.perturbedForm φ`)
on a compact connected Kähler manifold `(M, σ)`.

## Main results

- `TauCeti.SmoothTwoForm.IsKahler.abs_le_of_mongeAmpere`:
  uniform `C⁰` bound `|φ x| ≤ Mf` from the Monge–Ampère maximum principle.
- `TauCeti.SmoothTwoForm.IsKahler.exists_uniform_chartHerm_bounds_of_mongeAmpere`:
  uniform two-sided Hermitian bounds `lam₀ I ≤ chartHerm b τ ≤ Lam₀ I` and uniform ellipticity
  `UniformlyEllipticOn (ball (𝒜.center k) (7 * 𝒜.rad k / 8)) (chartInvRealCoeff 𝒜 τ k) lam_e Lam_e`
  depending only on `(M, σ, 𝒜, f)`.
-/

public section
noncomputable section

open Filter Manifold Matrix Metric Module Set Topology TauCeti.PDE
open scoped ContDiff ComplexOrder Matrix NNReal TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm.IsKahler

/-! ### Section 1: Uniform `C⁰` Maximum Principle -/

section C0Bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **Uniform `C⁰` estimate** for the continuity-method Monge–Ampère equation
`log(τ^n / σ^n) = φ + t f` with `t ∈ [0, 1]`: `|φ x| ≤ Mf` whenever `|f| ≤ Mf`. -/
theorem abs_le_of_mongeAmpere [CompactSpace M]
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E)
    (φ f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {t Mf : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hτ_eq : τ = σ.perturbedForm φ)
    (hpde : ∀ x : M, Real.log (mongeAmpereRatio hσ hτ x) = φ x + t * f x)
    (hMf : ∀ x : M, |f x| ≤ Mf) (x : M) : |φ x| ≤ Mf := by
  have hτ_add : τ = σ + realIDelDelBar E φ := by
    rw [hτ_eq, SmoothTwoForm.perturbedForm_def]
  obtain ⟨xmax, -, hxmax⟩ :=
    isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩ φ.contMDiff.continuous.continuousOn
  obtain ⟨xmin, -, hxmin⟩ :=
    isCompact_univ.exists_isMinOn ⟨x, mem_univ x⟩ φ.contMDiff.continuous.continuousOn
  have hmax_le : φ xmax + t * f xmax ≤ 0 := by
    rw [← hpde xmax]
    exact Real.log_nonpos (mongeAmpereRatio_pos hσ hτ xmax).le
      (mongeAmpereRatio_le_one_of_isLocalMax hσ hτ φ hτ_add (hxmax.isLocalMax univ_mem))
  have hmin_ge : 0 ≤ φ xmin + t * f xmin := by
    rw [← hpde xmin]
    exact Real.log_nonneg
      (mongeAmpereRatio_ge_one_of_isLocalMin hσ hτ φ hτ_add (hxmin.isLocalMin univ_mem))
  have htf (y : M) : |t * f y| ≤ Mf := by
    rw [abs_mul, abs_of_nonneg ht.1]
    calc t * |f y| ≤ 1 * Mf := mul_le_mul ht.2 (hMf y) (abs_nonneg _) zero_le_one
      _ = Mf := one_mul Mf
  have hupper : φ x ≤ Mf := by
    have h1 := (abs_le.1 (htf xmax)).1
    have h2 : φ x ≤ φ xmax := hxmax (mem_univ x)
    linarith
  have hlower : -Mf ≤ φ x := by
    have h1 := (abs_le.1 (htf xmin)).2
    have h2 : φ xmin ≤ φ x := hxmin (mem_univ x)
    linarith
  exact abs_le.2 ⟨hlower, hupper⟩

end C0Bound

/-! ### Section 2: Uniform `C²` and Ellipticity A Priori Bounds -/

section UniformC2Bound

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {b : Basis (Fin (m + 1)) ℂ E}

private lemma continuousOn_sum {X : Type*} [TopologicalSpace X] {κ : Type}
    (s : Finset κ) {g : κ → X → ℝ} {S : Set X}
    (hg : ∀ i ∈ s, ContinuousOn (g i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, g i x) S := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using continuousOn_const
  | cons a t ha ih =>
    have hadd : (fun x ↦ ∑ i ∈ Finset.cons a t ha, g i x) =
        fun x ↦ g a x + ∑ i ∈ t, g i x := funext fun x ↦ Finset.sum_cons ha
    rw [hadd]
    exact (hg a (Finset.mem_cons_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private lemma exists_sigma_chart_bounds [Nonempty M]
    (𝒜 : FiniteHolomorphicAtlas b M) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) :
    ∃ lam_σ Lam_σ M₁ M₂ : ℝ,
      0 < lam_σ ∧ lam_σ ≤ Lam_σ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      ∀ k : Fin 𝒜.N, ∀ ξ ∈ closedBall (𝒜.center k) (7 * 𝒜.rad k / 8),
        (∀ v : Fin (m + 1) → ℂ,
          lam_σ * ∑ i, ‖v i‖ ^ 2 ≤
            (star v ⬝ᵥ chartHerm b σ (𝒜.pt k) ((realCoordEquiv b).symm ξ) *ᵥ v).re ∧
          (star v ⬝ᵥ chartHerm b σ (𝒜.pt k) ((realCoordEquiv b).symm ξ) *ᵥ v).re ≤
            Lam_σ * ∑ i, ‖v i‖ ^ 2) ∧
        (∀ p q : Fin (m + 1),
          ‖fderiv ℝ (fun w ↦ chartHerm b σ (𝒜.pt k) w p q) ((realCoordEquiv b).symm ξ)‖ ≤ M₁) ∧
        (∀ p q : Fin (m + 1),
          ‖fderiv ℝ (fderiv ℝ (fun w ↦ chartHerm b σ (𝒜.pt k) w p q))
            ((realCoordEquiv b).symm ξ)‖ ≤ M₂) := by
  have hchart (k : Fin 𝒜.N) :
      ∃ lam_σ Lam_σ M₁ M₂ : ℝ,
        0 < lam_σ ∧ lam_σ ≤ Lam_σ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
        ∀ ξ ∈ closedBall (𝒜.center k) (7 * 𝒜.rad k / 8),
          (∀ v : Fin (m + 1) → ℂ,
            lam_σ * ∑ i, ‖v i‖ ^ 2 ≤
              (star v ⬝ᵥ chartHerm b σ (𝒜.pt k) ((realCoordEquiv b).symm ξ) *ᵥ v).re ∧
            (star v ⬝ᵥ chartHerm b σ (𝒜.pt k) ((realCoordEquiv b).symm ξ) *ᵥ v).re ≤
              Lam_σ * ∑ i, ‖v i‖ ^ 2) ∧
          (∀ p q : Fin (m + 1),
            ‖fderiv ℝ (fun w ↦ chartHerm b σ (𝒜.pt k) w p q) ((realCoordEquiv b).symm ξ)‖ ≤ M₁) ∧
          (∀ p q : Fin (m + 1),
            ‖fderiv ℝ (fderiv ℝ (fun w ↦ chartHerm b σ (𝒜.pt k) w p q))
              ((realCoordEquiv b).symm ξ)‖ ≤ M₂) := by
    let Scl := closedBall (𝒜.center k) (7 * 𝒜.rad k / 8)
    have hScl_cpt : IsCompact Scl := isCompact_closedBall _ _
    have hScl_tgt : ∀ ξ ∈ Scl, (realCoordEquiv b).symm ξ ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).target :=
      fun ξ hξ ↦ 𝒜.symm_mem_target k (closedBall_subset_closedBall (by linarith [𝒜.rad_pos k]) hξ)
    let Sph : Set (EuclideanSpace ℂ (Fin (m + 1))) := sphere 0 1
    have hSph_cpt : IsCompact Sph := isCompact_sphere 0 1
    have hSph_ne : Sph.Nonempty := by
      refine ⟨WithLp.toLp 2 (Pi.single 0 (1 : ℂ)), ?_⟩
      simp [Sph]
    let Q : RealModel m × EuclideanSpace ℂ (Fin (m + 1)) → ℝ :=
      fun p ↦ (star p.2.ofLp ⬝ᵥ chartHerm b σ (𝒜.pt k) ((realCoordEquiv b).symm p.1) *ᵥ p.2.ofLp).re
    have hQ_cont : ContinuousOn Q (Scl ×ˢ Sph) := by
      have hsum : Q = fun p ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (star (p.2.ofLp i) * (chartHerm b σ (𝒜.pt k) ((realCoordEquiv b).symm p.1) i j *
            p.2.ofLp j)).re := by
        ext p
        simp only [Q, dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum, Pi.star_apply]
      rw [hsum]
      refine continuousOn_sum Finset.univ fun i _ ↦ continuousOn_sum Finset.univ fun j _ ↦ ?_
      have hc1 : ContinuousOn (fun p : RealModel m × EuclideanSpace ℂ (Fin (m + 1)) ↦
          star (p.2.ofLp i)) (Scl ×ˢ Sph) :=
        ((EuclideanSpace.proj i).continuous.comp continuous_snd).star.continuousOn
      have hc2 : ContinuousOn (fun p : RealModel m × EuclideanSpace ℂ (Fin (m + 1)) ↦
          chartHerm b σ (𝒜.pt k) ((realCoordEquiv b).symm p.1) i j) (Scl ×ˢ Sph) :=
        (contDiffOn_chartHerm_entry b σ (𝒜.pt k) i j).continuousOn.comp
          ((realCoordEquiv b).symm.continuous.comp continuous_fst).continuousOn
          fun p hp ↦ hScl_tgt p.1 hp.1
      have hc3 : ContinuousOn (fun p : RealModel m × EuclideanSpace ℂ (Fin (m + 1)) ↦
          p.2.ofLp j) (Scl ×ˢ Sph) :=
        ((EuclideanSpace.proj j).continuous.comp continuous_snd).continuousOn
      exact Complex.continuous_re.comp_continuousOn (hc1.mul (hc2.mul hc3))
    have hprod_ne : (Scl ×ˢ Sph).Nonempty :=
      ⟨(𝒜.center k, hSph_ne.some), mem_closedBall_self (by linarith [𝒜.rad_pos k]),
        hSph_ne.some_mem⟩
    obtain ⟨pmin, hpmin, hmin⟩ := (hScl_cpt.prod hSph_cpt).exists_isMinOn hprod_ne hQ_cont
    obtain ⟨pmax, hpmax, hmax⟩ := (hScl_cpt.prod hSph_cpt).exists_isMaxOn hprod_ne hQ_cont
    have hlam_pos : 0 < Q pmin := by
      have hpmin_ne : pmin.2.ofLp ≠ 0 := by
        intro h0
        have hn : ‖pmin.2‖ = 1 := by simpa [Sph, mem_sphere_zero_iff_norm] using hpmin.2
        have : pmin.2 = 0 := WithLp.ofLp_injective 2 h0
        rw [this, norm_zero] at hn; norm_num at hn
      exact (chartHerm_posDef b hσ (𝒜.pt k) (hScl_tgt pmin.1 hpmin.1)).re_dotProduct_pos hpmin_ne
    have hderiv (p q : Fin (m + 1)) :
        ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧ ∀ ξ ∈ Scl,
          ‖fderiv ℝ (fun w ↦ chartHerm b σ (𝒜.pt k) w p q) ((realCoordEquiv b).symm ξ)‖ ≤ C1 ∧
          ‖fderiv ℝ (fderiv ℝ (fun w ↦ chartHerm b σ (𝒜.pt k) w p q))
            ((realCoordEquiv b).symm ξ)‖ ≤ C2 := by
      let U := (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).target
      have hU_open : IsOpen U := isOpen_extChartAt_target (𝒜.pt k)
      have hcd : ContDiffOn ℝ ∞ (fun w ↦ chartHerm b σ (𝒜.pt k) w p q) U :=
        contDiffOn_chartHerm_entry b σ (𝒜.pt k) p q
      have hfd1_cd : ContDiffOn ℝ ∞ (fderiv ℝ (fun w ↦ chartHerm b σ (𝒜.pt k) w p q)) U :=
        (hcd.fderivWithin hU_open.uniqueDiffOn (m := ∞) (by simp)).congr fun w hw ↦
          (fderivWithin_of_isOpen hU_open hw).symm
      have hfd2_cd : ContDiffOn ℝ ∞
          (fderiv ℝ (fderiv ℝ (fun w ↦ chartHerm b σ (𝒜.pt k) w p q))) U :=
        (hfd1_cd.fderivWithin hU_open.uniqueDiffOn (m := ∞) (by simp)).congr fun w hw ↦
          (fderivWithin_of_isOpen hU_open hw).symm
      obtain ⟨C1, hC1⟩ := hScl_cpt.exists_bound_of_continuousOn
        (hfd1_cd.continuousOn.comp (realCoordEquiv b).symm.continuous.continuousOn hScl_tgt)
      obtain ⟨C2, hC2⟩ := hScl_cpt.exists_bound_of_continuousOn
        (hfd2_cd.continuousOn.comp (realCoordEquiv b).symm.continuous.continuousOn hScl_tgt)
      refine ⟨max 0 C1, max 0 C2, le_max_left _ _, le_max_left _ _, fun ξ hξ ↦
        ⟨(hC1 ξ hξ).trans (le_max_right _ _), (hC2 ξ hξ).trans (le_max_right _ _)⟩⟩
    choose C1 C2 hC1_nn hC2_nn hC12 using hderiv
    let M1 : ℝ := ∑ p : Fin (m + 1), ∑ q : Fin (m + 1), C1 p q
    let M2 : ℝ := ∑ p : Fin (m + 1), ∑ q : Fin (m + 1), C2 p q
    refine ⟨Q pmin, Q pmax, M1, M2, hlam_pos, hmin hpmax,
      Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hC1_nn p q,
      Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hC2_nn p q,
      fun ξ hξ ↦ ⟨fun v ↦ ?_, fun p q ↦ ?_, fun p q ↦ ?_⟩⟩
    · let w : EuclideanSpace ℂ (Fin (m + 1)) := WithLp.toLp 2 v
      have hw_sq : ‖w‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := EuclideanSpace.norm_sq_eq w
      by_cases hw0 : w = 0
      · have hv0 : v = 0 := by ext i; exact congrArg (fun x : EuclideanSpace ℂ _ ↦ x.ofLp i) hw0
        simp [hv0]
      · have hn_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
        let u : EuclideanSpace ℂ (Fin (m + 1)) := (‖w‖⁻¹ : ℝ) • w
        have hu_mem : u ∈ Sph := by simp [Sph, u, norm_smul, hn_pos.ne']
        have hscale : (star v ⬝ᵥ chartHerm b σ (𝒜.pt k) ((realCoordEquiv b).symm ξ) *ᵥ v).re =
            ‖w‖ ^ 2 * Q (ξ, u) := by
          have hv_eq : v = ((‖w‖ : ℂ)) • u.ofLp := by
            ext i
            simp only [u, w, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_smul, Complex.real_smul]
            rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hn_pos.ne', Complex.ofReal_one,
              one_mul]
          have hstar_v : star (((‖w‖ : ℂ)) • u.ofLp) = ((‖w‖ : ℂ)) • star u.ofLp := by
            ext i; simp [Complex.conj_ofReal]
          rw [hv_eq, Matrix.mulVec_smul, dotProduct_smul, hstar_v, smul_dotProduct]
          simp only [smul_eq_mul]
          have : (‖w‖ : ℂ) * ((‖w‖ : ℂ) * (star u.ofLp ⬝ᵥ
              chartHerm b σ (𝒜.pt k) ((realCoordEquiv b).symm ξ) *ᵥ u.ofLp)) =
              ((‖w‖ ^ 2 : ℝ) : ℂ) * (star u.ofLp ⬝ᵥ
                chartHerm b σ (𝒜.pt k) ((realCoordEquiv b).symm ξ) *ᵥ u.ofLp) := by
            push_cast; ring
          rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hscale, ← hw_sq]
        have hmem : (ξ, u) ∈ Scl ×ˢ Sph := ⟨hξ, hu_mem⟩
        exact ⟨by rw [mul_comm (Q pmin)]; exact mul_le_mul_of_nonneg_left (hmin hmem) (sq_nonneg _),
          by rw [mul_comm (Q pmax)]; exact mul_le_mul_of_nonneg_left (hmax hmem) (sq_nonneg _)⟩
    · refine (hC12 p q ξ hξ).1.trans ?_
      exact (Finset.single_le_sum (fun q' _ ↦ hC1_nn p q') (Finset.mem_univ q)).trans
        (Finset.single_le_sum (fun p' _ ↦ Finset.sum_nonneg fun q' _ ↦ hC1_nn p' q')
          (Finset.mem_univ p))
    · refine (hC12 p q ξ hξ).2.trans ?_
      exact (Finset.single_le_sum (fun q' _ ↦ hC2_nn p q') (Finset.mem_univ q)).trans
        (Finset.single_le_sum (fun p' _ ↦ Finset.sum_nonneg fun q' _ ↦ hC2_nn p' q')
          (Finset.mem_univ p))
  choose lam Lam M1 M2 hlam_pos hlam_le hM1_nn hM2_nn hbound using hchart
  obtain ⟨k₀, -⟩ := 𝒜.cover_quarter (Classical.arbitrary M)
  have hne : (Finset.univ : Finset (Fin 𝒜.N)).Nonempty := ⟨k₀, Finset.mem_univ k₀⟩
  let lam_σ := Finset.univ.inf' hne lam
  let Lam_σ := Finset.univ.sup' hne Lam
  let M₁ := Finset.univ.sup' hne M1
  let M₂ := Finset.univ.sup' hne M2
  have hlam_σ_pos : 0 < lam_σ := (Finset.lt_inf'_iff hne).2 fun k _ ↦ hlam_pos k
  have hlam_σ_le : lam_σ ≤ Lam_σ :=
    (Finset.inf'_le lam (Finset.mem_univ k₀)).trans
      ((hlam_le k₀).trans (Finset.le_sup' Lam (Finset.mem_univ k₀)))
  refine ⟨lam_σ, Lam_σ, M₁, M₂, hlam_σ_pos, hlam_σ_le,
    (hM1_nn k₀).trans (Finset.le_sup' M1 (Finset.mem_univ k₀)),
    (hM2_nn k₀).trans (Finset.le_sup' M2 (Finset.mem_univ k₀)),
    fun k ξ hξ ↦ ⟨fun v ↦ ?_, fun p q ↦ ?_, fun p q ↦ ?_⟩⟩
  · have hsum_nn : 0 ≤ ∑ i : Fin (m + 1), ‖v i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    exact ⟨(mul_le_mul_of_nonneg_right (Finset.inf'_le lam (Finset.mem_univ k)) hsum_nn).trans
        ((hbound k ξ hξ).1 v).1,
      ((hbound k ξ hξ).1 v).2.trans
        (mul_le_mul_of_nonneg_right (Finset.le_sup' Lam (Finset.mem_univ k)) hsum_nn)⟩
  · exact ((hbound k ξ hξ).2.1 p q).trans (Finset.le_sup' M1 (Finset.mem_univ k))
  · exact ((hbound k ξ hξ).2.2 p q).trans (Finset.le_sup' M2 (Finset.mem_univ k))

private lemma herm_quad_bounds_of_simultaneous_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H₁ H₂ P : Matrix ι ι ℂ} {μ : ι → ℝ} {c_low c_high : ℝ}
    (hP : IsUnit P) (hc_low : 0 < c_low)
    (h1 : Pᵀ * H₁ * P.map star = 1)
    (h2 : Pᵀ * H₂ * P.map star = Matrix.diagonal fun i ↦ (μ i : ℂ))
    (hμ : ∀ i, c_low ≤ μ i ∧ μ i ≤ c_high) :
    (∀ v : ι → ℂ,
      c_low * (star v ⬝ᵥ H₁ *ᵥ v).re ≤ (star v ⬝ᵥ H₂ *ᵥ v).re ∧
      (star v ⬝ᵥ H₂ *ᵥ v).re ≤ c_high * (star v ⬝ᵥ H₁ *ᵥ v).re) ∧
    (∀ w : ι → ℂ,
      c_high⁻¹ * (star w ⬝ᵥ H₁⁻¹ *ᵥ w).re ≤ (star w ⬝ᵥ H₂⁻¹ *ᵥ w).re ∧
      (star w ⬝ᵥ H₂⁻¹ *ᵥ w).re ≤ c_low⁻¹ * (star w ⬝ᵥ H₁⁻¹ *ᵥ w).re) := by
  let Q : Matrix ι ι ℂ := P.map star
  have hQ_conjT : Qᴴ = Pᵀ := by
    ext i j; simp [Q, Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply]
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hQ_det : IsUnit Q.det := by
    have hd : Q.det = star P.det := (RingHom.map_det (starRingEnd ℂ) P).symm
    rw [hd]; exact isUnit_iff_ne_zero.2 (star_ne_zero.2 hP_det.ne_zero)
  have hQh_det : IsUnit Qᴴ.det := by rw [hQ_conjT, Matrix.det_transpose]; exact hP_det
  have hstar_adj (M : Matrix ι ι ℂ) (u v : ι → ℂ) :
      star (M *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ Mᴴ *ᵥ v := by
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
      star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hquad_pull (M A : Matrix ι ι ℂ) (u : ι → ℂ) :
      star (M *ᵥ u) ⬝ᵥ A *ᵥ (M *ᵥ u) = star u ⬝ᵥ (Mᴴ * A * M) *ᵥ u := by
    rw [hstar_adj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hdiag_re (d : ι → ℝ) (u : ι → ℂ) :
      (star u ⬝ᵥ Matrix.diagonal (fun i ↦ (d i : ℂ)) *ᵥ u).re = ∑ i : ι, d i * ‖u i‖ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hst : star (u i) * ((d i : ℂ) * u i) = ((d i * ‖u i‖ ^ 2 : ℝ) : ℂ) := by
      have : star (u i) * u i = ((‖u i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc star (u i) * ((d i : ℂ) * u i) = (d i : ℂ) * (star (u i) * u i) := by ring
        _ = ((d i * ‖u i‖ ^ 2 : ℝ) : ℂ) := by rw [this]; push_cast; rfl
    rw [hst, Complex.ofReal_re]
  have hone_re (u : ι → ℂ) : (star u ⬝ᵥ (1 : Matrix ι ι ℂ) *ᵥ u).re = ∑ i : ι, ‖u i‖ ^ 2 := by
    have h := hdiag_re (fun _ ↦ 1) u
    have h1 : (Matrix.diagonal (fun _ : ι ↦ ((1 : ℝ) : ℂ))) = 1 := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, Matrix.one_apply, hij]
    rw [h1] at h
    simpa using h
  constructor
  · intro v
    let u : ι → ℂ := Q⁻¹ *ᵥ v
    have hv : v = Q *ᵥ u := by
      simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hQ_det, Matrix.one_mulVec]
    rw [hv, hquad_pull Q H₁ u, hquad_pull Q H₂ u, hQ_conjT, h1, h2, hone_re u, hdiag_re μ u,
      Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hμ i).1 (sq_nonneg _),
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hμ i).2 (sq_nonneg _)⟩
  · intro w
    have hH1_inv : H₁⁻¹ = Q * Qᴴ := by
      apply Matrix.inv_eq_right_inv
      have hmul : Qᴴ * (H₁ * (Q * Qᴴ)) = Qᴴ := by
        calc Qᴴ * (H₁ * (Q * Qᴴ)) = (Qᴴ * H₁ * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
          _ = 1 * Qᴴ := by rw [hQ_conjT, h1]
          _ = Qᴴ := one_mul _
      calc H₁ * (Q * Qᴴ) = ((Qᴴ)⁻¹ * Qᴴ) * (H₁ * (Q * Qᴴ)) := by
            rw [Matrix.nonsing_inv_mul _ hQh_det, one_mul]
        _ = (Qᴴ)⁻¹ * (Qᴴ * (H₁ * (Q * Qᴴ))) := Matrix.mul_assoc _ _ _
        _ = (Qᴴ)⁻¹ * Qᴴ := by rw [hmul]
        _ = 1 := Matrix.nonsing_inv_mul _ hQh_det
    have hH2_inv : H₂⁻¹ = Q * Matrix.diagonal (fun i ↦ (((μ i)⁻¹ : ℝ) : ℂ)) * Qᴴ := by
      apply Matrix.inv_eq_right_inv
      have hdd : Matrix.diagonal (fun i : ι ↦ (μ i : ℂ)) *
          Matrix.diagonal (fun i : ι ↦ (((μ i)⁻¹ : ℝ) : ℂ)) = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij
          have hpos : 0 < μ i := hc_low.trans_le (hμ i).1
          simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul,
            mul_inv_cancel₀ hpos.ne', Complex.ofReal_one]
        · simp [Matrix.diagonal, hij]
      have hmul : Qᴴ * (H₂ * (Q * Matrix.diagonal (fun i ↦ (((μ i)⁻¹ : ℝ) : ℂ)) * Qᴴ)) = Qᴴ := by
        calc Qᴴ * (H₂ * (Q * Matrix.diagonal (fun i ↦ (((μ i)⁻¹ : ℝ) : ℂ)) * Qᴴ))
            = (Qᴴ * H₂ * Q) * Matrix.diagonal (fun i ↦ (((μ i)⁻¹ : ℝ) : ℂ)) * Qᴴ := by
              simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal (fun i ↦ (μ i : ℂ)) *
                Matrix.diagonal (fun i ↦ (((μ i)⁻¹ : ℝ) : ℂ))) * Qᴴ := by
              rw [hQ_conjT, h2]
          _ = Qᴴ := by rw [hdd, one_mul]
      calc H₂ * (Q * Matrix.diagonal (fun i ↦ (((μ i)⁻¹ : ℝ) : ℂ)) * Qᴴ)
          = ((Qᴴ)⁻¹ * Qᴴ) * (H₂ * (Q * Matrix.diagonal (fun i ↦ (((μ i)⁻¹ : ℝ) : ℂ)) * Qᴴ)) := by
            rw [Matrix.nonsing_inv_mul _ hQh_det, one_mul]
        _ = (Qᴴ)⁻¹ * (Qᴴ * (H₂ * (Q * Matrix.diagonal (fun i ↦ (((μ i)⁻¹ : ℝ) : ℂ)) * Qᴴ))) :=
            Matrix.mul_assoc _ _ _
        _ = (Qᴴ)⁻¹ * Qᴴ := by rw [hmul]
        _ = 1 := Matrix.nonsing_inv_mul _ hQh_det
    have hpull_inv (D : Matrix ι ι ℂ) :
        star w ⬝ᵥ (Q * D * Qᴴ) *ᵥ w = star (Qᴴ *ᵥ w) ⬝ᵥ D *ᵥ (Qᴴ *ᵥ w) := by
      have h := hquad_pull Qᴴ D w
      rw [Matrix.conjTranspose_conjTranspose] at h
      exact h.symm
    have hQ1 : Q * Qᴴ = Q * 1 * Qᴴ := by rw [Matrix.mul_one]
    rw [hH1_inv, hH2_inv, hQ1, hpull_inv 1, hpull_inv _, hone_re (Qᴴ *ᵥ w),
      hdiag_re (fun i ↦ (μ i)⁻¹) (Qᴴ *ᵥ w), Finset.mul_sum, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _),
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)⟩
    · exact inv_anti₀ (hc_low.trans_le (hμ i).1) (hμ i).2
    · exact inv_anti₀ hc_low (hμ i).1

/-- If a Hermitian matrix `H` satisfies `lam * ∑ ‖v i‖² ≤ (v* H v).re ≤ Lam * ∑ ‖v i‖²` with
`0 < lam`, then `H⁻¹` satisfies `Lam⁻¹ * ∑ ‖w i‖² ≤ (w* H⁻¹ w).re ≤ lam⁻¹ * ∑ ‖w i‖²`. -/
theorem herm_inv_quad_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {lam Lam : ℝ} (hlam : 0 < lam)
    (hbd : ∀ v : ι → ℂ,
      lam * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ H *ᵥ v).re ∧
      (star v ⬝ᵥ H *ᵥ v).re ≤ Lam * ∑ i, ‖v i‖ ^ 2) (w : ι → ℂ) :
    Lam⁻¹ * ∑ i, ‖w i‖ ^ 2 ≤ (star w ⬝ᵥ H⁻¹ *ᵥ w).re ∧
    (star w ⬝ᵥ H⁻¹ *ᵥ w).re ≤ lam⁻¹ * ∑ i, ‖w i‖ ^ 2 := by
  obtain ⟨P, μ, hP, h1, h2⟩ := exists_simultaneous_diag (Matrix.PosDef.one (n := ι)) hH
  have h1_re (u : ι → ℂ) : (star u ⬝ᵥ (1 : Matrix ι ι ℂ) *ᵥ u).re = ∑ i, ‖u i‖ ^ 2 := by
    simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : star (u i) * u i = ((‖u i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [this, Complex.ofReal_re]
  have hμ_bd (i : ι) : lam ≤ μ i ∧ μ i ≤ Lam := by
    let v : ι → ℂ := fun a ↦ star (P a i)
    have hv_sum : ∑ a : ι, ‖v a‖ ^ 2 = 1 := by
      have h11 := congrArg (fun M : Matrix ι ι ℂ ↦ M i i) h1
      simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
        Matrix.one_apply_eq] at h11
      have hquad : star v ⬝ᵥ (1 : Matrix ι ι ℂ) *ᵥ v = 1 := by
        rw [← h11]
        simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, v, star_star]
      have hre := congrArg Complex.re hquad
      rw [h1_re v, Complex.one_re] at hre
      exact hre
    have hv_H : (star v ⬝ᵥ H *ᵥ v).re = μ i := by
      have h22 := congrArg (fun M : Matrix ι ι ℂ ↦ M i i) h2
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
        Matrix.diagonal_apply_eq, Finset.sum_mul] at h22
      have hquad : star v ⬝ᵥ H *ᵥ v = (μ i : ℂ) := by
        rw [← h22, Finset.sum_comm]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v, star_star, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hquad, Complex.ofReal_re]
    simpa [hv_sum, hv_H] using hbd v
  have hinv := (herm_quad_bounds_of_simultaneous_diag hP hlam h1 h2 hμ_bd).2 w
  rwa [inv_one, h1_re w] at hinv

private lemma exists_simultaneous_diag_with_curv_bound
    (𝒜 : FiniteHolomorphicAtlas b M)
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E)
    {lam_σ M₁ M₂ : ℝ} (hlam_σ_pos : 0 < lam_σ) (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂)
    (k : Fin 𝒜.N) {ξ : RealModel m} (hξ : ξ ∈ closedBall (𝒜.center k) (7 * 𝒜.rad k / 8))
    (hσ_quad : ∀ v : Fin (m + 1) → ℂ,
      lam_σ * ∑ i, ‖v i‖ ^ 2 ≤
        (star v ⬝ᵥ chartHerm b σ (𝒜.pt k) ((realCoordEquiv b).symm ξ) *ᵥ v).re)
    (hσ_d1 : ∀ p q : Fin (m + 1),
      ‖fderiv ℝ (fun w ↦ chartHerm b σ (𝒜.pt k) w p q) ((realCoordEquiv b).symm ξ)‖ ≤ M₁)
    (hσ_d2 : ∀ p q : Fin (m + 1),
      ‖fderiv ℝ (fderiv ℝ (fun w ↦ chartHerm b σ (𝒜.pt k) w p q))
        ((realCoordEquiv b).symm ξ)‖ ≤ M₂) :
    let n : ℕ := m + 1
    let C_P : ℝ := Real.sqrt (lam_σ⁻¹)
    let C_b : ℝ := C_P * ∑ r : Fin n, ‖b r‖
    let C_1 : ℝ := (n : ℝ) ^ 2 * C_P ^ 2 * M₁ * C_b
    let C_G : ℝ := (n : ℝ) ^ 2 * C_P ^ 2 * M₂ * C_b ^ 2 + (n : ℝ) * C_1 ^ 2
    let x₀ := 𝒜.chartInv k ξ
    let z₀ := extChartAt 𝓘(ℝ, E) (𝒜.pt k) x₀
    ∃ (P : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℝ) (hP : IsUnit P),
      let b' := b.map (basisChangeEquiv b hP)
      let G := chartHerm b' σ (𝒜.pt k)
      let c := fun p q r ↦ wirtingerDel b' p (fun y ↦ G y q r) z₀
      x₀ ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source ∧
      z₀ = (realCoordEquiv b).symm ξ ∧
      Pᵀ * chartHerm b σ (𝒜.pt k) z₀ * P.map star = 1 ∧
      Pᵀ * chartHerm b τ (𝒜.pt k) z₀ * P.map star = Matrix.diagonal (fun i ↦ (μ i : ℂ)) ∧
      chartHerm b' σ (𝒜.pt k) z₀ = 1 ∧
      chartHerm b' τ (𝒜.pt k) z₀ = Matrix.diagonal (fun i ↦ (μ i : ℂ)) ∧
      (∀ a i : Fin n,
        ‖wirtingerDelBar b' a (wirtingerDel b' a (fun w ↦ normalPullHerm b' z₀ c G w i i)) 0‖ ≤
          C_G) := by
  intro n C_P C_b C_1 C_G x₀ z₀
  have hC_P_nn : 0 ≤ C_P := Real.sqrt_nonneg _
  have hC_b_nn : 0 ≤ C_b := mul_nonneg hC_P_nn (Finset.sum_nonneg fun r _ ↦ norm_nonneg _)
  have hξ_r : ξ ∈ closedBall (𝒜.center k) (𝒜.rad k) :=
    closedBall_subset_closedBall (by linarith [𝒜.rad_pos k]) hξ
  have hx₀_src : x₀ ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source := 𝒜.chartInv_mem_source k hξ_r
  have hz₀_tgt : (realCoordEquiv b).symm ξ ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).target :=
    𝒜.symm_mem_target k hξ_r
  have hz₀_eq : z₀ = (realCoordEquiv b).symm ξ := by
    simp only [z₀, x₀, FiniteHolomorphicAtlas.chartInv_def]
    exact (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).right_inv hz₀_tgt
  have hz₀_mem : z₀ ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).target := hz₀_eq.symm ▸ hz₀_tgt
  have hz₀_nhds : (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).target ∈ 𝓝 z₀ :=
    (isOpen_extChartAt_target (𝒜.pt k)).mem_nhds hz₀_mem
  obtain ⟨P, μ, hP, hP1, hP2⟩ := exists_simultaneous_diag
    (chartHerm_posDef b hσ (𝒜.pt k) hz₀_mem)
    (chartHerm_isHermitian b hτ.invariant (𝒜.pt k) hz₀_mem)
  let b' := b.map (basisChangeEquiv b hP)
  have hG0 : chartHerm b' σ (𝒜.pt k) z₀ = 1 := by
    rw [chartHerm_map_basis b hP hσ.invariant (𝒜.pt k) hz₀_mem, hP1]
  have hH0 : chartHerm b' τ (𝒜.pt k) z₀ = Matrix.diagonal (fun i ↦ (μ i : ℂ)) := by
    rw [chartHerm_map_basis b hP hτ.invariant (𝒜.pt k) hz₀_mem, hP2]
  have hP_bd (r i : Fin n) : ‖P r i‖ ≤ C_P := by
    let v : Fin n → ℂ := fun a ↦ star (P a i)
    have hquad : (star v ⬝ᵥ chartHerm b σ (𝒜.pt k) z₀ *ᵥ v).re = 1 := by
      have h11 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i i) hP1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
        Matrix.one_apply_eq, Finset.sum_mul] at h11
      have heq : star v ⬝ᵥ chartHerm b σ (𝒜.pt k) z₀ *ᵥ v = 1 := by
        rw [← h11, Finset.sum_comm]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v, star_star, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
      rw [heq, Complex.one_re]
    have hlow := hσ_quad v
    rw [← hz₀_eq, hquad] at hlow
    have hsq : ‖P r i‖ ^ 2 ≤ lam_σ⁻¹ := by
      have hle : ‖P r i‖ ^ 2 ≤ ∑ a : Fin n, ‖v a‖ ^ 2 := by
        have : ‖P r i‖ ^ 2 = ‖v r‖ ^ 2 := by simp [v]
        rw [this]
        exact Finset.single_le_sum (f := fun a : Fin n ↦ ‖v a‖ ^ 2)
          (fun a _ ↦ sq_nonneg _) (Finset.mem_univ r)
      have hmul : lam_σ * ‖P r i‖ ^ 2 ≤ 1 :=
        (mul_le_mul_of_nonneg_left hle hlam_σ_pos.le).trans hlow
      have hmul1 : ‖P r i‖ ^ 2 ≤ lam_σ⁻¹ * 1 := (le_inv_mul_iff₀ hlam_σ_pos).2 (by linarith)
      linarith
    calc ‖P r i‖ = Real.sqrt (‖P r i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (lam_σ⁻¹) := Real.sqrt_le_sqrt hsq
  have hb'_bd (p : Fin n) : ‖b' p‖ ≤ C_b := by
    have hbp : b' p = ∑ r : Fin n, P r p • b r := by
      simp only [b', Basis.map_apply]
      exact basisChangeEquiv_apply_basis b hP p
    rw [hbp]
    calc ‖∑ r : Fin n, P r p • b r‖ ≤ ∑ r : Fin n, ‖P r p • b r‖ := norm_sum_le _ _
      _ = ∑ r : Fin n, ‖P r p‖ * ‖b r‖ := Finset.sum_congr rfl fun r _ ↦ norm_smul _ _
      _ ≤ ∑ r : Fin n, C_P * ‖b r‖ :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hP_bd r p) (norm_nonneg _)
      _ = C_b := (Finset.mul_sum _ _ _).symm
  have hmap_ev (p q : Fin n) : (fun w ↦ chartHerm b' σ (𝒜.pt k) w p q) =ᶠ[𝓝 z₀]
      fun w ↦ ∑ r : Fin n, ∑ s : Fin n,
        (P r p * star (P s q)) * chartHerm b σ (𝒜.pt k) w r s := by
    filter_upwards [hz₀_nhds] with w hw
    have hm := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M p q)
      (chartHerm_map_basis b hP hσ.invariant (𝒜.pt k) hw)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul] at hm
    rw [hm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  have hc_bd (p q r : Fin n) :
      ‖wirtingerDel b' p (fun y ↦ chartHerm b' σ (𝒜.pt k) y q r) z₀‖ ≤ C_1 := by
    have hd_entry (a c' : Fin n) :
        DifferentiableAt ℝ (fun y ↦ chartHerm b σ (𝒜.pt k) y a c') z₀ :=
      ((contDiffOn_chartHerm_entry b σ (𝒜.pt k) a c' z₀ hz₀_mem).contDiffAt
        hz₀_nhds).differentiableAt (by simp)
    rw [wirtingerDel_congr_of_eventuallyEq b' p (hmap_ev q r),
      wirtingerDel_sum b' p _ fun a _ ↦ DifferentiableAt.fun_sum fun c' _ ↦
        (hd_entry a c').const_mul _]
    calc ‖∑ a : Fin n, wirtingerDel b' p (fun y ↦ ∑ c' : Fin n,
            (P a q * star (P c' r)) * chartHerm b σ (𝒜.pt k) y a c') z₀‖
        ≤ ∑ a : Fin n, ‖wirtingerDel b' p (fun y ↦ ∑ c' : Fin n,
            (P a q * star (P c' r)) * chartHerm b σ (𝒜.pt k) y a c') z₀‖ := norm_sum_le _ _
      _ ≤ ∑ a : Fin n, ∑ c' : Fin n, C_P ^ 2 * M₁ * C_b := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [wirtingerDel_sum b' p _ fun c' _ ↦ (hd_entry a c').const_mul _]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c' _ ↦ ?_)
          rw [wirtingerDel_const_mul b' p _ (hd_entry a c'), norm_mul, norm_mul, norm_star]
          have h1 : ‖P a q‖ * ‖P c' r‖ ≤ C_P ^ 2 := by
            rw [sq]; exact mul_le_mul (hP_bd a q) (hP_bd c' r) (norm_nonneg _) hC_P_nn
          have h2 : ‖wirtingerDel b' p (fun y ↦ chartHerm b σ (𝒜.pt k) y a c') z₀‖ ≤ M₁ * C_b :=
            (norm_wirtingerDel_le b' p).trans
              (mul_le_mul (hz₀_eq.symm ▸ hσ_d1 a c') (hb'_bd p) (norm_nonneg _) hM₁_nn)
          calc ‖P a q‖ * ‖P c' r‖ *
                ‖wirtingerDel b' p (fun y ↦ chartHerm b σ (𝒜.pt k) y a c') z₀‖
              ≤ C_P ^ 2 * (M₁ * C_b) := mul_le_mul h1 h2 (norm_nonneg _) (sq_nonneg _)
            _ = C_P ^ 2 * M₁ * C_b := by ring
      _ = C_1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C_1]
          ring
  have hcurv_bd (a i : Fin n) :
      let G := chartHerm b' σ (𝒜.pt k)
      let c := fun p q r ↦ wirtingerDel b' p (fun y ↦ G y q r) z₀
      ‖wirtingerDelBar b' a (wirtingerDel b' a (fun w ↦ normalPullHerm b' z₀ c G w i i)) 0‖ ≤
        C_G := by
    dsimp only
    have hG_cd (r s : Fin n) : ContDiffAt ℝ 2 (fun y ↦ chartHerm b' σ (𝒜.pt k) y r s) z₀ :=
      ((contDiffOn_chartHerm_entry b' σ (𝒜.pt k) r s z₀ hz₀_mem).contDiffAt hz₀_nhds).of_le
        (by norm_num)
    have hG_herm : ∀ᶠ y in 𝓝 z₀, (chartHerm b' σ (𝒜.pt k) y).IsHermitian := by
      filter_upwards [hz₀_nhds] with y hy
      exact chartHerm_isHermitian b' hσ.invariant (𝒜.pt k) hy
    rw [wirtingerDelBar_wirtingerDel_normalPullHerm_ref_zero b' z₀ hG_cd hG0 hG_herm
      (fun p q r ↦ wirtingerDel_chartHerm_symm b' hσ (𝒜.pt k) hz₀_mem p q r) a i i]
    have h2nd : ‖wirtingerDelBar b' a (wirtingerDel b' a
          (fun y ↦ chartHerm b' σ (𝒜.pt k) y i i)) z₀‖ ≤
        (n : ℝ) ^ 2 * C_P ^ 2 * M₂ * C_b ^ 2 := by
      have hcd_b (r s : Fin n) : ContDiffAt ℝ 2 (fun y ↦ chartHerm b σ (𝒜.pt k) y r s) z₀ :=
        ((contDiffOn_chartHerm_entry b σ (𝒜.pt k) r s z₀ hz₀_mem).contDiffAt hz₀_nhds).of_le
          (by norm_num)
      have hdel_ev : wirtingerDel b' a (fun y ↦ chartHerm b' σ (𝒜.pt k) y i i) =ᶠ[𝓝 z₀]
          fun y ↦ ∑ r : Fin n, ∑ s : Fin n,
            (P r i * star (P s i)) *
              wirtingerDel b' a (fun w ↦ chartHerm b σ (𝒜.pt k) w r s) y := by
        have hall := Filter.eventually_all.2 fun r : Fin n ↦
          Filter.eventually_all.2 fun s : Fin n ↦
            (hcd_b r s).eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)
        filter_upwards [(hmap_ev i i).eventuallyEq_nhds, hall] with y hy hcdy
        rw [wirtingerDel_congr_of_eventuallyEq b' a hy,
          wirtingerDel_sum b' a _ fun r _ ↦ DifferentiableAt.fun_sum fun s _ ↦
            ((hcdy r s).differentiableAt (by simp)).const_mul _]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [wirtingerDel_sum b' a _ fun s _ ↦ ((hcdy r s).differentiableAt (by simp)).const_mul _]
        exact Finset.sum_congr rfl fun s _ ↦
          wirtingerDel_const_mul b' a _ ((hcdy r s).differentiableAt (by simp))
      have hd_del (r s : Fin n) :
          DifferentiableAt ℝ (wirtingerDel b' a (fun w ↦ chartHerm b σ (𝒜.pt k) w r s)) z₀ :=
        (contDiffAt_wirtingerDel b' a (n := 1) (by norm_num) (hcd_b r s)).differentiableAt
          one_ne_zero
      rw [wirtingerDelBar_congr_of_eventuallyEq b' a hdel_ev,
        wirtingerDelBar_sum b' a _ fun r _ ↦ DifferentiableAt.fun_sum fun s _ ↦
          (hd_del r s).const_mul _]
      calc ‖∑ r : Fin n, wirtingerDelBar b' a (fun y ↦ ∑ s : Fin n,
              (P r i * star (P s i)) *
                wirtingerDel b' a (fun w ↦ chartHerm b σ (𝒜.pt k) w r s) y) z₀‖
          ≤ ∑ r : Fin n, ‖wirtingerDelBar b' a (fun y ↦ ∑ s : Fin n,
              (P r i * star (P s i)) *
                wirtingerDel b' a (fun w ↦ chartHerm b σ (𝒜.pt k) w r s) y) z₀‖ :=
            norm_sum_le _ _
        _ ≤ ∑ r : Fin n, ∑ s : Fin n, C_P ^ 2 * M₂ * C_b ^ 2 := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            rw [wirtingerDelBar_sum b' a _ fun s _ ↦ (hd_del r s).const_mul _]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
            rw [wirtingerDelBar_const_mul b' a _ (hd_del r s), norm_mul, norm_mul, norm_star]
            have h1 : ‖P r i‖ * ‖P s i‖ ≤ C_P ^ 2 := by
              rw [sq]; exact mul_le_mul (hP_bd r i) (hP_bd s i) (norm_nonneg _) hC_P_nn
            have h2 : ‖wirtingerDelBar b' a (wirtingerDel b' a
                  (fun w ↦ chartHerm b σ (𝒜.pt k) w r s)) z₀‖ ≤ M₂ * C_b ^ 2 :=
              (norm_wirtingerDelBar_wirtingerDel_le b' a (hcd_b r s)).trans
                (mul_le_mul (hz₀_eq.symm ▸ hσ_d2 r s)
                  (pow_le_pow_left₀ (norm_nonneg _) (hb'_bd a) 2) (sq_nonneg _) hM₂_nn)
            calc ‖P r i‖ * ‖P s i‖ * ‖wirtingerDelBar b' a (wirtingerDel b' a
                    (fun w ↦ chartHerm b σ (𝒜.pt k) w r s)) z₀‖
                ≤ C_P ^ 2 * (M₂ * C_b ^ 2) := mul_le_mul h1 h2 (norm_nonneg _) (sq_nonneg _)
              _ = C_P ^ 2 * M₂ * C_b ^ 2 := by ring
        _ = (n : ℝ) ^ 2 * C_P ^ 2 * M₂ * C_b ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hquad_c : ‖∑ r : Fin n, wirtingerDel b' a (fun y ↦ chartHerm b' σ (𝒜.pt k) y i r) z₀ *
          star (wirtingerDel b' a (fun y ↦ chartHerm b' σ (𝒜.pt k) y i r) z₀)‖ ≤
        (n : ℝ) * C_1 ^ 2 := by
      calc _ ≤ ∑ r : Fin n, ‖wirtingerDel b' a (fun y ↦ chartHerm b' σ (𝒜.pt k) y i r) z₀ *
            star (wirtingerDel b' a (fun y ↦ chartHerm b' σ (𝒜.pt k) y i r) z₀)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _r : Fin n, C_1 ^ 2 := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            rw [norm_mul, norm_star, ← sq]
            exact pow_le_pow_left₀ (norm_nonneg _) (hc_bd a i r) 2
        _ = (n : ℝ) * C_1 ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (norm_sub_le _ _).trans (add_le_add h2nd hquad_c)
  exact ⟨P, μ, hP, hx₀_src, hz₀_eq, hP1, hP2, hG0, hH0, hcurv_bd⟩

/-- **Aubin–Yau uniform `C⁰`, `C²` (Laplacian), and metric-equivalence a priori estimates** for
all smooth solutions of the continuity-method Monge–Ampère equation
`log (mongeAmpereRatio hσ hτ x) = φ x + t * f x` (`t ∈ [0, 1]`, `τ = σ.perturbedForm φ`). -/
theorem exists_uniform_chartHerm_bounds_of_mongeAmpere
    [CompactSpace M] [Nonempty M]
    (𝒜 : FiniteHolomorphicAtlas b M)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ∃ (M₀ C_Δ lam₀ Lam₀ lam_e Lam_e : ℝ),
      0 ≤ M₀ ∧ 0 ≤ C_Δ ∧ 0 < lam₀ ∧ lam₀ ≤ Lam₀ ∧ 0 < lam_e ∧ lam_e ≤ Lam_e ∧
      ∀ (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        ∀ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E),
          τ = σ.perturbedForm φ →
          (∀ x : M, Real.log (mongeAmpereRatio hσ hτ x) = φ x + t * f x) →
          (∀ x : M, |φ x| ≤ M₀) ∧
          (∀ x : M, |hσ.kahlerLaplacian φ x| ≤ C_Δ) ∧
          (∀ k : Fin 𝒜.N, ∀ ξ ∈ closedBall (𝒜.center k) (7 * 𝒜.rad k / 8),
            ∀ v : Fin (m + 1) → ℂ,
              lam₀ * ∑ i, ‖v i‖ ^ 2 ≤
                (star v ⬝ᵥ chartHerm b τ (𝒜.pt k) ((realCoordEquiv b).symm ξ) *ᵥ v).re ∧
              (star v ⬝ᵥ chartHerm b τ (𝒜.pt k) ((realCoordEquiv b).symm ξ) *ᵥ v).re ≤
                Lam₀ * ∑ i, ‖v i‖ ^ 2) ∧
          (∀ k : Fin 𝒜.N,
            UniformlyEllipticOn (ball (𝒜.center k) (7 * 𝒜.rad k / 8))
              (chartInvRealCoeff 𝒜 τ k) lam_e Lam_e) := by
  let n : ℕ := m + 1
  let nr : ℝ := (m : ℝ) + 1
  have hnr_eq : (n : ℝ) = nr := by simp [n, nr]
  have hnr_pos : 0 < nr := by positivity
  obtain ⟨lam_σ, Lam_σ, M₁, M₂, hlam_σ_pos, hlam_σ_le, hM₁_nn, hM₂_nn, hσ_bd⟩ :=
    exists_sigma_chart_bounds 𝒜 hσ
  obtain ⟨Mf0, hMf0⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := (f : M → ℝ)) f.contMDiff.continuous.continuousOn
  let Mf : ℝ := max 0 Mf0
  have hMf_nn : 0 ≤ Mf := le_max_left _ _
  have hMf_bd (x : M) : |f x| ≤ Mf := by
    have h1 : |f x| ≤ Mf0 := by simpa only [Real.norm_eq_abs] using hMf0 x (mem_univ x)
    exact h1.trans (le_max_right 0 Mf0)
  obtain ⟨MΔ0, hMΔ0⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun x : M ↦ hσ.kahlerLaplacian f x)
    (kahlerLaplacian_contMDiff hσ f).continuous.continuousOn
  let M_Δf : ℝ := max 0 MΔ0
  have hM_Δf_nn : 0 ≤ M_Δf := le_max_left _ _
  have hM_Δf_bd (x : M) : |hσ.kahlerLaplacian f x| ≤ M_Δf := by
    have h1 : |hσ.kahlerLaplacian f x| ≤ MΔ0 := by
      simpa only [Real.norm_eq_abs] using hMΔ0 x (mem_univ x)
    exact h1.trans (le_max_right 0 MΔ0)
  let C_P : ℝ := Real.sqrt (lam_σ⁻¹)
  have hC_P_nn : 0 ≤ C_P := Real.sqrt_nonneg _
  let C_b : ℝ := C_P * ∑ r : Fin n, ‖b r‖
  have hC_b_nn : 0 ≤ C_b := mul_nonneg hC_P_nn (Finset.sum_nonneg fun r _ ↦ norm_nonneg _)
  let C_1 : ℝ := (n : ℝ) ^ 2 * C_P ^ 2 * M₁ * C_b
  have hC_1_nn : 0 ≤ C_1 := by positivity
  let C_G : ℝ := (n : ℝ) ^ 2 * C_P ^ 2 * M₂ * C_b ^ 2 + (n : ℝ) * C_1 ^ 2
  have hC_G_nn : 0 ≤ C_G := by positivity
  let S_min : ℝ := Real.exp (-(2 * Mf) / nr)
  have hS_min_pos : 0 < S_min := Real.exp_pos _
  let C₁ : ℝ := (nr / 2 + M_Δf / 4 + nr ^ 2 * C_G) * S_min⁻¹
  let C₂ : ℝ := C_G + 2 * nr * C_G * S_min⁻¹
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  let A : ℝ := 2 * (C₂ + 1)
  have hA_nn : 0 ≤ A := by positivity
  let C_T : ℝ := C₁ + A * nr / 2
  have hC_T_nn : 0 ≤ C_T := by positivity
  let C_S : ℝ := max 1 (nr * Real.exp ((2 * A + 2) * Mf) * C_T ^ m)
  have hC_S_ge1 : 1 ≤ C_S := le_max_left _ _
  have hC_S_pos : 0 < C_S := lt_of_lt_of_le zero_lt_one hC_S_ge1
  let c_low : ℝ := (Real.exp (2 * Mf) * C_S ^ m)⁻¹
  have hc_low_pos : 0 < c_low := inv_pos.2 (mul_pos (Real.exp_pos _) (pow_pos hC_S_pos m))
  have hc_low_le : c_low ≤ C_S := by
    have h1 : 1 ≤ Real.exp (2 * Mf) * C_S ^ m :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (one_le_pow₀ hC_S_ge1)
    exact (inv_le_one_of_one_le₀ h1).trans hC_S_ge1
  let lam₀ : ℝ := c_low * lam_σ
  let Lam₀ : ℝ := C_S * Lam_σ
  let lam_e : ℝ := Lam₀⁻¹
  let Lam_e : ℝ := lam₀⁻¹
  let C_Δ : ℝ := 2 * (C_S + nr)
  have hlam₀_pos : 0 < lam₀ := mul_pos hc_low_pos hlam_σ_pos
  have hlam₀_le : lam₀ ≤ Lam₀ := mul_le_mul hc_low_le hlam_σ_le hlam_σ_pos.le hC_S_pos.le
  have hlam_e_pos : 0 < lam_e := inv_pos.2 (hlam₀_pos.trans_le hlam₀_le)
  have hlam_e_le : lam_e ≤ Lam_e := inv_anti₀ hlam₀_pos hlam₀_le
  refine ⟨Mf, C_Δ, lam₀, Lam₀, lam_e, Lam_e, hMf_nn, by positivity,
    hlam₀_pos, hlam₀_le, hlam_e_pos, hlam_e_le, ?_⟩
  intro t ht φ τ hτ hτ_eq hpde
  have hφ_bd : ∀ x : M, |φ x| ≤ Mf :=
    abs_le_of_mongeAmpere hσ hτ φ f ht hτ_eq hpde hMf_bd
  let S : M → ℝ := fun x ↦ nr + (2⁻¹ : ℝ) * hσ.kahlerLaplacian φ x
  have hS_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ S :=
    contMDiff_const.add (contMDiff_const.mul (kahlerLaplacian_contMDiff hσ φ))
  have htf_bd (x : M) : |t * f x| ≤ Mf := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_mul ht.2 (hMf_bd x) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  -- Global lower bound `S_min ≤ S x` at every `x ∈ M`.
  have hS_ge_min (x : M) : S_min ≤ S x := by
    obtain ⟨k, hx_pre⟩ := 𝒜.cover_quarter x
    let ξ := 𝒜.chartMap k x
    have hξ : ξ ∈ closedBall (𝒜.center k) (7 * 𝒜.rad k / 8) :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [𝒜.rad_pos k])))
        (𝒜.chartMap_mem_ball_of_mem_chartPreimage k hx_pre)
    have hx_inv : 𝒜.chartInv k ξ = x :=
      𝒜.chartInv_chartMap k (𝒜.mem_source_of_mem_chartPreimage k hx_pre)
    obtain ⟨P, μ, hP, hx_src, _, _, _, hG0, hH0, hcurv⟩ :=
      exists_simultaneous_diag_with_curv_bound 𝒜 hσ hτ hlam_σ_pos hM₁_nn hM₂_nn k hξ
        (fun v ↦ ((hσ_bd k ξ hξ).1 v).1) (hσ_bd k ξ hξ).2.1 (hσ_bd k ξ hξ).2.2
    rw [hx_inv] at hx_src hG0 hH0 hcurv
    have hSx_pos : 0 < S x := by
      let b' := b.map (basisChangeEquiv b hP)
      have hpd := chartHerm_posDef b' hτ (𝒜.pt k)
        ((extChartAt 𝓘(ℝ, E) (𝒜.pt k)).map_source hx_src)
      have hμp (i : Fin n) : 0 < μ i := by
        have hp := hpd.re_dotProduct_pos (pi_single_one_ne_zero i)
        rw [hH0] at hp
        simpa [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply] using hp
      have h1 := kahlerLaplacian_inChart b' hσ (𝒜.pt k) hx_src
        (φ.contMDiff.contMDiffAt.of_le (by norm_num))
      dsimp only at h1
      have hadd : chartHerm b' τ (𝒜.pt k) (extChartAt 𝓘(ℝ, E) (𝒜.pt k) x) =
          chartHerm b' σ (𝒜.pt k) (extChartAt 𝓘(ℝ, E) (𝒜.pt k) x) +
          chartHerm b' (realIDelDelBar E φ) (𝒜.pt k) (extChartAt 𝓘(ℝ, E) (𝒜.pt k) x) := by
        rw [hτ_eq, SmoothTwoForm.perturbedForm_def, chartHerm_add]
      rw [hH0, hG0] at hadd
      have hsum_d : 4 * ∑ α : Fin n, ∑ β : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) β α *
          wirtingerDel b' α (wirtingerDelBar b' β
            (fun w ↦ (((φ : M → ℝ) ∘ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm) w : ℂ)))
            (extChartAt 𝓘(ℝ, E) (𝒜.pt k) x)).re =
          2 * ∑ i : Fin n, (μ i - 1) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hinner : ∑ β : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) β i *
            wirtingerDel b' i (wirtingerDelBar b' β
              (fun w ↦ (((φ : M → ℝ) ∘ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm) w : ℂ)))
              (extChartAt 𝓘(ℝ, E) (𝒜.pt k) x)).re =
            (wirtingerDel b' i (wirtingerDelBar b' i
              (fun w ↦ (((φ : M → ℝ) ∘ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm) w : ℂ)))
              (extChartAt 𝓘(ℝ, E) (𝒜.pt k) x)).re := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro β _ hβi
            rw [Matrix.one_apply_ne hβi, zero_mul, Complex.zero_re]
          · intro hni; exact absurd (Finset.mem_univ i) hni
        rw [hinner]
        have hii := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i i) hadd
        simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
          chartHerm_realIDelDelBar b' φ (𝒜.pt k)
            ((extChartAt 𝓘(ℝ, E) (𝒜.pt k)).map_source hx_src) i i] at hii
        have hre := congrArg Complex.re hii
        simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.mul_re,
          Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hre
        have hfun_eq : (fun w ↦ (((φ : M → ℝ) ∘ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm) w : ℂ)) =
            fun y ↦ (φ ((extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm y) : ℂ) := rfl
        rw [hfun_eq]
        linarith
      have hlap_eq : hσ.kahlerLaplacian φ x = 2 * ∑ i : Fin n, (μ i - 1) := by
        rw [h1, hG0, inv_one, hsum_d]
      have hSx : S x = ∑ i : Fin n, μ i := by
        simp only [S, hlap_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, hnr_eq]
        ring
      rw [hSx]; exact Finset.sum_pos (fun i _ ↦ hμp i) Finset.univ_nonempty
    obtain ⟨hμ_pos, hSx_eq, hprod_eq, -, -⟩ :=
      aubinYau_pointwise_laplacian_logS hσ hτ φ f ht hτ_eq hpde
        (b.map (basisChangeEquiv b hP)) (𝒜.pt k) x hx_src hG0 hH0 hC_G_nn hM_Δf_nn
        (half_pos hSx_pos) (hM_Δf_bd x) hcurv (by change S x / 2 ≤ S x; linarith)
    have hpow : S_min ^ n ≤ (S x) ^ n := by
      have hSmin_pow : S_min ^ n = Real.exp (-(2 * Mf)) := by
        simp only [S_min, ← Real.exp_nat_mul, hnr_eq]
        congr 1; field_simp
      have hexp_le : Real.exp (-(2 * Mf)) ≤ Real.exp (φ x + t * f x) := by
        apply Real.exp_le_exp.2
        have h1 := (abs_le.1 (hφ_bd x)).1
        have h2 := (abs_le.1 (htf_bd x)).1
        linarith
      calc S_min ^ n = Real.exp (-(2 * Mf)) := hSmin_pow
        _ ≤ Real.exp (φ x + t * f x) := hexp_le
        _ = ∏ i : Fin n, μ i := hprod_eq.symm
        _ ≤ ∏ _i : Fin n, S x := Finset.prod_le_prod₀ (fun i _ ↦ (hμ_pos i).le) fun i _ ↦ by
            have hSx' : S x = ∑ j : Fin n, μ j := hSx_eq
            rw [hSx']; exact Finset.single_le_sum (fun j _ ↦ (hμ_pos j).le) (Finset.mem_univ i)
        _ = (S x) ^ n := by simp
    by_contra hlt
    push Not at hlt
    have hlt_pow : (S x) ^ n < S_min ^ n :=
      pow_lt_pow_left₀ hlt hSx_pos.le (Nat.succ_ne_zero m)
    linarith
  -- Global maximum principle on `Q x = log (S x) - A * φ x`.
  let Q : M → ℝ := fun x ↦ Real.log (S x) - A * φ x
  have hQ_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ Q := by
    intro x
    exact ((Real.contDiffAt_log.2 (hS_min_pos.trans_le (hS_ge_min x)).ne').contMDiffAt.comp x
      hS_smooth.contMDiffAt).sub (contMDiffAt_const.mul φ.contMDiff.contMDiffAt)
  obtain ⟨xmax, -, hxmax⟩ :=
    isCompact_univ.exists_isMaxOn ⟨Classical.arbitrary M, mem_univ _⟩
      hQ_smooth.continuous.continuousOn
  obtain ⟨kmax, hxmax_pre⟩ := 𝒜.cover_quarter xmax
  let ξmax := 𝒜.chartMap kmax xmax
  have hξmax : ξmax ∈ closedBall (𝒜.center kmax) (7 * 𝒜.rad kmax / 8) :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [𝒜.rad_pos kmax])))
      (𝒜.chartMap_mem_ball_of_mem_chartPreimage kmax hxmax_pre)
  have hxmax_inv : 𝒜.chartInv kmax ξmax = xmax :=
    𝒜.chartInv_chartMap kmax (𝒜.mem_source_of_mem_chartPreimage kmax hxmax_pre)
  obtain ⟨Pmax, μmax, hPmax, hxmax_src, _, _, _, hG0_m, hH0_m, hcurv_m⟩ :=
    exists_simultaneous_diag_with_curv_bound 𝒜 hσ hτ hlam_σ_pos hM₁_nn hM₂_nn kmax hξmax
      (fun v ↦ ((hσ_bd kmax ξmax hξmax).1 v).1) (hσ_bd kmax ξmax hξmax).2.1
      (hσ_bd kmax ξmax hξmax).2.2
  rw [hxmax_inv] at hxmax_src hG0_m hH0_m hcurv_m
  obtain ⟨hμm_pos, hSm_eq, hprodm_eq, hlapφ_m, hlaplogS_m⟩ :=
    aubinYau_pointwise_laplacian_logS hσ hτ φ f ht hτ_eq hpde
      (b.map (basisChangeEquiv b hPmax)) (𝒜.pt kmax) xmax hxmax_src hG0_m hH0_m
      hC_G_nn hM_Δf_nn hS_min_pos (hM_Δf_bd xmax) hcurv_m (hS_ge_min xmax)
  have hQ_lap_nonpos : hτ.kahlerLaplacian Q xmax ≤ 0 :=
    kahlerLaplacian_nonpos_of_isLocalMax hτ (hQ_smooth.contMDiffAt.of_le (by norm_num))
      (hxmax.isLocalMax univ_mem)
  have hQ_lap_split : hτ.kahlerLaplacian Q xmax =
      hτ.kahlerLaplacian (fun x ↦ Real.log (S x)) xmax - A * hτ.kahlerLaplacian φ xmax :=
    kahlerLaplacian_sub_const_mul hτ A
      (((Real.contDiffAt_log.2 (hS_min_pos.trans_le (hS_ge_min xmax)).ne').contMDiffAt.comp xmax
        hS_smooth.contMDiffAt).of_le (by norm_num))
      (φ.contMDiff.contMDiffAt.of_le (by norm_num))
  have hT_max_le : ∑ i : Fin n, (μmax i)⁻¹ ≤ C_T := by
    have h4 : (4⁻¹ : ℝ) * hτ.kahlerLaplacian (fun x ↦ Real.log (S x)) xmax -
        A * ((4⁻¹ : ℝ) * hτ.kahlerLaplacian φ xmax) ≤ 0 := by
      rw [hQ_lap_split] at hQ_lap_nonpos; linarith
    rw [hlapφ_m] at h4
    have hbound : -C₁ - C₂ * ∑ i : Fin n, (μmax i)⁻¹ ≤
        (4⁻¹ : ℝ) * hτ.kahlerLaplacian (fun x ↦ Real.log (S x)) xmax := by
      simpa only [C₁, C₂, nr, S, neg_mul] using hlaplogS_m
    have hsum_le : (A * (2⁻¹ : ℝ) - C₂) * ∑ i : Fin n, (μmax i)⁻¹ ≤ C₁ + A * nr / 2 := by
      linarith
    have hA_eq : A * (2⁻¹ : ℝ) - C₂ = 1 := by simp only [A]; ring
    rw [hA_eq, one_mul] at hsum_le
    exact hsum_le
  have hSm_le : S xmax ≤ nr * Real.exp (2 * Mf) * C_T ^ m := by
    have hμ_le (i : Fin n) : μmax i ≤ Real.exp (2 * Mf) * C_T ^ m := by
      have hprod_split : ∏ j : Fin n, μmax j = μmax i * ∏ j ∈ Finset.univ.erase i, μmax j :=
        (Finset.mul_prod_erase Finset.univ μmax (Finset.mem_univ i)).symm
      have hμ_eq : μmax i = (∏ j : Fin n, μmax j) * ∏ j ∈ Finset.univ.erase i, (μmax j)⁻¹ := by
        rw [hprod_split, mul_assoc, ← Finset.prod_mul_distrib]
        have h1 : ∏ j ∈ Finset.univ.erase i, μmax j * (μmax j)⁻¹ = 1 :=
          Finset.prod_eq_one fun j _ ↦ mul_inv_cancel₀ (hμm_pos j).ne'
        rw [h1, mul_one]
      have hexp_up : ∏ j : Fin n, μmax j ≤ Real.exp (2 * Mf) := by
        rw [hprodm_eq]
        apply Real.exp_le_exp.2
        have h1 := (abs_le.1 (hφ_bd xmax)).2
        have h2 := (abs_le.1 (htf_bd xmax)).2
        linarith
      have hinv_prod : ∏ j ∈ Finset.univ.erase i, (μmax j)⁻¹ ≤ C_T ^ m := by
        have hcard : (Finset.univ.erase i : Finset (Fin n)).card = m := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega
        calc ∏ j ∈ Finset.univ.erase i, (μmax j)⁻¹
            ≤ ∏ _j ∈ Finset.univ.erase i, C_T :=
              Finset.prod_le_prod₀ (fun j _ ↦ inv_nonneg.2 (hμm_pos j).le) fun j _ ↦
                (Finset.single_le_sum (fun a _ ↦ inv_nonneg.2 (hμm_pos a).le)
                  (Finset.mem_univ j)).trans hT_max_le
          _ = C_T ^ m := by rw [Finset.prod_const, hcard]
      rw [hμ_eq]
      exact mul_le_mul hexp_up hinv_prod
        (Finset.prod_nonneg fun j _ ↦ inv_nonneg.2 (hμm_pos j).le) (Real.exp_pos _).le
    have hSm_eq' : S xmax = ∑ i : Fin n, μmax i := hSm_eq
    rw [hSm_eq']
    calc ∑ i : Fin n, μmax i ≤ ∑ _i : Fin n, Real.exp (2 * Mf) * C_T ^ m :=
          Finset.sum_le_sum fun i _ ↦ hμ_le i
      _ = nr * Real.exp (2 * Mf) * C_T ^ m := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hnr_eq]
          ring
  have hS_le_CS (x : M) : S x ≤ C_S := by
    have hQx : Q x ≤ Q xmax := hxmax (mem_univ x)
    have hlog_le : Real.log (S x) ≤ Real.log (S xmax) + 2 * A * Mf := by
      have h1 := (abs_le.1 (hφ_bd x)).2
      have h2 := (abs_le.1 (hφ_bd xmax)).1
      have hdiff : φ x - φ xmax ≤ 2 * Mf := by linarith
      have h3 : A * (φ x - φ xmax) ≤ A * (2 * Mf) := mul_le_mul_of_nonneg_left hdiff hA_nn
      simp only [Q] at hQx; linarith
    have hSx_pos : 0 < S x := hS_min_pos.trans_le (hS_ge_min x)
    have hSm_pos : 0 < S xmax := hS_min_pos.trans_le (hS_ge_min xmax)
    have hexp := Real.exp_le_exp.2 hlog_le
    rw [Real.exp_log hSx_pos, Real.exp_add, Real.exp_log hSm_pos] at hexp
    calc S x ≤ S xmax * Real.exp (2 * A * Mf) := hexp
      _ ≤ (nr * Real.exp (2 * Mf) * C_T ^ m) * Real.exp (2 * A * Mf) :=
          mul_le_mul_of_nonneg_right hSm_le (Real.exp_pos _).le
      _ = nr * Real.exp ((2 * A + 2) * Mf) * C_T ^ m := by
          have : Real.exp (2 * Mf) * Real.exp (2 * A * Mf) = Real.exp ((2 * A + 2) * Mf) := by
            rw [← Real.exp_add]; congr 1; ring
          calc (nr * Real.exp (2 * Mf) * C_T ^ m) * Real.exp (2 * A * Mf)
              = nr * (Real.exp (2 * Mf) * Real.exp (2 * A * Mf)) * C_T ^ m := by ring
            _ = _ := by rw [this]
      _ ≤ C_S := le_max_right _ _
  -- Deduce `|Δ_σ φ| ≤ C_Δ`, two-sided `chartHerm b τ` bounds, and uniform ellipticity!
  have hΔφ_bd (x : M) : |hσ.kahlerLaplacian φ x| ≤ C_Δ := by
    have hSx_pos : 0 < S x := hS_min_pos.trans_le (hS_ge_min x)
    have hSx_le : S x ≤ C_S := hS_le_CS x
    have heq : hσ.kahlerLaplacian φ x = 2 * (S x - nr) := by simp only [S]; ring
    rw [heq, abs_le]; constructor <;> linarith
  have hchart_quad (k : Fin 𝒜.N) (ξ : RealModel m)
      (hξ : ξ ∈ closedBall (𝒜.center k) (7 * 𝒜.rad k / 8)) (v : Fin n → ℂ) :
      lam₀ * ∑ i, ‖v i‖ ^ 2 ≤
        (star v ⬝ᵥ chartHerm b τ (𝒜.pt k) ((realCoordEquiv b).symm ξ) *ᵥ v).re ∧
      (star v ⬝ᵥ chartHerm b τ (𝒜.pt k) ((realCoordEquiv b).symm ξ) *ᵥ v).re ≤
        Lam₀ * ∑ i, ‖v i‖ ^ 2 := by
    obtain ⟨P, μ, hP, hx_src, hz_eq, hP1, hP2, hG0, hH0, hcurv⟩ :=
      exists_simultaneous_diag_with_curv_bound 𝒜 hσ hτ hlam_σ_pos hM₁_nn hM₂_nn k hξ
        (fun w ↦ ((hσ_bd k ξ hξ).1 w).1) (hσ_bd k ξ hξ).2.1 (hσ_bd k ξ hξ).2.2
    let x₀ := 𝒜.chartInv k ξ
    obtain ⟨hμ_pos, hSx_eq, hprod_eq, -, -⟩ :=
      aubinYau_pointwise_laplacian_logS hσ hτ φ f ht hτ_eq hpde
        (b.map (basisChangeEquiv b hP)) (𝒜.pt k) x₀ hx_src hG0 hH0
        hC_G_nn hM_Δf_nn hS_min_pos (hM_Δf_bd x₀) hcurv (hS_ge_min x₀)
    have hμ_bd (i : Fin n) : c_low ≤ μ i ∧ μ i ≤ C_S := by
      have hup (j : Fin n) : μ j ≤ C_S :=
        (Finset.single_le_sum (fun a _ ↦ (hμ_pos a).le) (Finset.mem_univ j)).trans
          (hSx_eq.symm.trans_le (hS_le_CS x₀))
      refine ⟨?_, hup i⟩
      have hexp_low : Real.exp (-(2 * Mf)) ≤ ∏ j : Fin n, μ j := by
        rw [hprod_eq]
        apply Real.exp_le_exp.2
        have h1 := (abs_le.1 (hφ_bd x₀)).1
        have h2 := (abs_le.1 (htf_bd x₀)).1
        linarith
      have hprod_split : ∏ j : Fin n, μ j = μ i * ∏ j ∈ Finset.univ.erase i, μ j :=
        (Finset.mul_prod_erase Finset.univ μ (Finset.mem_univ i)).symm
      have hprod_up : ∏ j ∈ Finset.univ.erase i, μ j ≤ C_S ^ m := by
        have hcard : (Finset.univ.erase i : Finset (Fin n)).card = m := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega
        calc ∏ j ∈ Finset.univ.erase i, μ j ≤ ∏ _j ∈ Finset.univ.erase i, C_S :=
              Finset.prod_le_prod₀ (fun j _ ↦ (hμ_pos j).le) fun j _ ↦ hup j
          _ = C_S ^ m := by rw [Finset.prod_const, hcard]
      have hmul_low : Real.exp (-(2 * Mf)) ≤ μ i * C_S ^ m :=
        hexp_low.trans (hprod_split.trans_le (mul_le_mul_of_nonneg_left hprod_up (hμ_pos i).le))
      have hc_eq : c_low = Real.exp (-(2 * Mf)) / C_S ^ m := by
        simp only [c_low, mul_inv, Real.exp_neg, div_eq_mul_inv]
      rw [hc_eq]
      exact (div_le_iff₀ (pow_pos hC_S_pos m)).2 hmul_low
    rw [hz_eq] at hP1 hP2
    have h1 := (herm_quad_bounds_of_simultaneous_diag hP hc_low_pos hP1 hP2 hμ_bd).1 v
    have h2 := (hσ_bd k ξ hξ).1 v
    exact ⟨by calc lam₀ * ∑ i, ‖v i‖ ^ 2 = c_low * (lam_σ * ∑ i, ‖v i‖ ^ 2) := by ring
        _ ≤ c_low * (star v ⬝ᵥ chartHerm b σ (𝒜.pt k) ((realCoordEquiv b).symm ξ) *ᵥ v).re :=
            mul_le_mul_of_nonneg_left h2.1 hc_low_pos.le
        _ ≤ _ := h1.1,
      h1.2.trans (by
        calc C_S * (star v ⬝ᵥ chartHerm b σ (𝒜.pt k) ((realCoordEquiv b).symm ξ) *ᵥ v).re
            ≤ C_S * (Lam_σ * ∑ i, ‖v i‖ ^ 2) := mul_le_mul_of_nonneg_left h2.2 hC_S_pos.le
          _ = Lam₀ * ∑ i, ‖v i‖ ^ 2 := by ring)⟩
  refine ⟨hφ_bd, hΔφ_bd, hchart_quad, fun k ↦ ?_⟩
  have hpd_k (ξ : RealModel m) (hξ : ξ ∈ ball (𝒜.center k) (7 * 𝒜.rad k / 8)) :=
    chartHerm_posDef b hτ (𝒜.pt k)
      (𝒜.symm_mem_target k (closedBall_subset_closedBall (by linarith [𝒜.rad_pos k])
        (ball_subset_closedBall hξ)))
  have hfn_eq : chartInvRealCoeff 𝒜 τ k =
      fun ξ ↦ realifyHerm (chartHerm b τ (𝒜.pt k) ((realCoordEquiv b).symm ξ))⁻¹ :=
    funext fun ξ ↦ chartInvRealCoeff_eq 𝒜 τ k ξ
  rw [hfn_eq]
  exact uniformlyEllipticOn_realifyHerm hlam_e_pos hlam_e_le
    (fun ξ hξ ↦ (hpd_k ξ hξ).inv.isHermitian)
    (fun ξ hξ v ↦ (herm_inv_quad_bounds (hpd_k ξ hξ).isHermitian hlam₀_pos
      (hchart_quad k ξ (ball_subset_closedBall hξ)) v).1)
    (fun ξ hξ v ↦ (herm_inv_quad_bounds (hpd_k ξ hξ).isHermitian hlam₀_pos
      (hchart_quad k ξ (ball_subset_closedBall hξ)) v).2)

end UniformC2Bound

end TauCeti.SmoothTwoForm.IsKahler
