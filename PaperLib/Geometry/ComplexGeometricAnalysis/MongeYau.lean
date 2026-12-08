/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeCharts

import PaperLib.Analysis.Matrix.HermitianQuadForm
import PaperLib.Geometry.ComplexGeometricAnalysis.MongeNormal

/-!
# Global Yau `C²` A Priori Estimate over a Finite Holomorphic Atlas

Assembles the global Yau `C²` a priori estimate for the complex Monge–Ampère equation
`(σ + i∂∂̄ φ)^n = e^{lam φ + F} σ^n` (`lam > 0`) on a compact Kähler manifold `(M, σ)` over a
finite holomorphic atlas `(p, r, R)` with `r_a ≤ R_a`, yielding uniform trace bounds, two-sided
uniform ellipticity for both `M_a` and `M_a⁻¹`, and a uniform Euclidean Laplacian bound on every
chart ball `closedBall 0 (R a)`.

All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.Geometry.ComplexGeometricAnalysis.contDiffOn_comp_chartPoint`: smoothness of chart
  pullbacks `f ∘ chartPoint b p` on `chartCenter b p ⁻¹' (chartAt E p).target`.
- `PaperLib.Geometry.ComplexGeometricAnalysis.exists_uniform_background_bounds`: uniform
  ellipticity and `C¹`/`C²` bounds for the background Kähler metric and an auxiliary function
  across finitely many closed chart balls.
- `PaperLib.Geometry.ComplexGeometricAnalysis.yau_c2_a_priori_estimate`: global Yau `C²` trace,
  uniform ellipticity, and Euclidean chart Laplacian a priori estimate depending only on
  `(σ, lam, b, p, r, R, M_φ, M_exp, B_F2)`.

## References

- S.-T. Yau, *On the Ricci curvature of a compact Kähler manifold and the complex Monge–Ampère
  equation, I*, Comm. Pure Appl. Math. **31** (1978), 339–411,
  doi:10.1002/cpa.3160310304.
- T. Aubin, *Nonlinear Analysis on Manifolds. Monge–Ampère Equations*, Springer, 1982,
  doi:10.1007/978-1-4612-5734-9.
- L. Caffarelli, J. J. Kohn, L. Nirenberg, and J. Spruck, *The Dirichlet problem for nonlinear
  second-order elliptic equations. II. Complex Monge–Ampère, and uniformly elliptic, equations*,
  Comm. Pure Appl. Math. **38** (1985), 209–252, doi:10.1002/cpa.3160380206.
-/

noncomputable section

open Complex ContinuousLinearMap Filter Matrix Metric Set TauCeti TauCeti.MongeAmpere
open PaperLib.Matrix (posDef_inv_quadForm_bounds)
open scoped ComplexConjugate ComplexOrder ContDiff Manifold MatrixOrder
  RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace PaperLib.Geometry.ComplexGeometricAnalysis

section GlobalYauEstimate

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Any smooth function `f : C^∞(M, ℝ)` is smooth on `chartCenter b p ⁻¹' (chartAt E p).target`
after pulling back by `chartPoint b p`. -/
public theorem contDiffOn_comp_chartPoint {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (p : M) :
    ContDiffOn ℝ ∞ (f ∘ chartPoint b p) (chartCenter b p ⁻¹' (chartAt E p).target) := by
  intro w hw
  have hmem : chartAt E p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M :=
    IsManifold.chart_mem_maximalAtlas p
  have hx : chartPoint b p w ∈ (chartAt E p).source := by
    rw [chartPoint_def]; exact (chartAt E p).map_target hw
  have hcomp : ContDiffAt ℝ ∞ (f ∘ (chartAt E p).symm) (chartCenter b p w) := by
    have h1 := (contMDiffAt_iff_contDiffAt_comp_extend_symm
      (IsManifold.maximalAtlas_subset_restrictScalars ℝ hmem) hx).mp
      (f.contMDiff (chartPoint b p w))
    simpa [chartPoint_def, (chartAt E p).right_inv hw] using h1
  have heq : f ∘ chartPoint b p = (f ∘ (chartAt E p).symm) ∘ chartCenter b p := by
    funext z; simp only [Function.comp_apply, chartPoint_def]
  rw [heq]
  exact (hcomp.comp w (contDiff_chartCenter_real b p).contDiffAt).contDiffWithinAt

/-- Uniform background metric and RHS bounds across a finite collection of chart balls. -/
public theorem exists_uniform_background_bounds [FiniteDimensional ℂ E]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) {n N : ℕ}
    (b : Module.Basis (Fin n) ℂ E) (hn1 : 1 ≤ n)
    (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (p : Fin N → M) (R : Fin N → ℝ)
    (hR : ∀ a, 0 ≤ R a)
    (hmem : ∀ a, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (R a),
      chartCenter b (p a) ((realifyComplex n).symm x) ∈ (chartAt E (p a)).target) :
    ∃ lamG LamG B₁ B₂ B_F2 : ℝ,
      0 < lamG ∧ lamG ≤ LamG ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 ≤ B_F2 ∧
      ∀ a : Fin N, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (R a),
        let w := (realifyComplex n).symm x
        (∀ v : Fin n → ℂ,
          lamG * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (chartHermitian b σ (p a) w *ᵥ v)).re ∧
            (star v ⬝ᵥ (chartHermitian b σ (p a) w *ᵥ v)).re ≤ LamG * (star v ⬝ᵥ v).re) ∧
        (∀ c d : Fin n,
          ‖fderiv ℝ (fun z ↦ chartHermitian b σ (p a) z c d) w‖ ≤ B₁ ∧
          ‖fderiv ℝ (fderiv ℝ (fun z ↦ chartHermitian b σ (p a) z c d)) w‖ ≤ B₂) ∧
        ‖fderiv ℝ (fderiv ℝ (F ∘ chartPoint b (p a))) w‖ ≤ B_F2 := by
  have hchart (a : Fin N) :
      ∃ lama Lama B₁_a B₂_a BF_a : ℝ,
        0 < lama ∧ lama ≤ Lama ∧ 0 ≤ B₁_a ∧ 0 ≤ B₂_a ∧ 0 ≤ BF_a ∧
        ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (R a),
          let w := (realifyComplex n).symm x
          (∀ v : Fin n → ℂ,
            lama * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (chartHermitian b σ (p a) w *ᵥ v)).re ∧
              (star v ⬝ᵥ (chartHermitian b σ (p a) w *ᵥ v)).re ≤ Lama * (star v ⬝ᵥ v).re) ∧
          (∀ c d : Fin n,
            ‖fderiv ℝ (fun z ↦ chartHermitian b σ (p a) z c d) w‖ ≤ B₁_a ∧
            ‖fderiv ℝ (fderiv ℝ (fun z ↦ chartHermitian b σ (p a) z c d)) w‖ ≤ B₂_a) ∧
          ‖fderiv ℝ (fderiv ℝ (F ∘ chartPoint b (p a))) w‖ ≤ BF_a := by
    let U : Set (Fin n → ℂ) := chartCenter b (p a) ⁻¹' (chartAt E (p a)).target
    have hU_open : IsOpen U :=
      (chartAt E (p a)).open_target.preimage (contDiff_chartCenter_real b (p a)).continuous
    let K_euc : Set (EuclideanSpace ℝ (Fin (2 * n))) := closedBall 0 (R a)
    let K : Set (Fin n → ℂ) := (realifyComplex n).symm '' K_euc
    have hK_cpt : IsCompact K :=
      (isCompact_closedBall _ _).image (realifyComplex n).symm.continuous
    have hK_sub : K ⊆ U := by
      rintro w ⟨x, hx, rfl⟩; exact hmem a x hx
    have hK_ne : K.Nonempty := ⟨0, 0, Metric.mem_closedBall_self (hR a), map_zero _⟩
    -- Ellipticity bounds via compactness of `K × sphere 0 1`
    let S : Set (EuclideanSpace ℝ (Fin (2 * n))) := Metric.sphere 0 1
    have hS_cpt : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := by
      let i0 : Fin (2 * n) := ⟨0, by omega⟩
      refine ⟨EuclideanSpace.basisFun (Fin (2 * n)) ℝ i0, ?_⟩
      simp only [S, Metric.mem_sphere, dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (2 * n)) ℝ).orthonormal.1 i0
    let qfun : (Fin n → ℂ) × EuclideanSpace ℝ (Fin (2 * n)) → ℝ :=
      fun z ↦ (realifyHermitian (chartHermitian b σ (p a) z.1)).toQuadraticForm' z.2
    have hq_cont : ContinuousOn qfun (K ×ˢ S) := by
      have hG_cont (c d : Fin n) : ContinuousOn (fun w ↦ chartHermitian b σ (p a) w c d) K :=
        ((contDiffOn_chartHermitian b σ (p a) c d).continuousOn).mono hK_sub
      have hR_cont (k l : Fin (2 * n)) :
          ContinuousOn (fun w ↦ realifyHermitian (chartHermitian b σ (p a) w) k l) K := by
        simp only [realifyHermitian_apply]
        by_cases hk : k.1 < n <;> by_cases hl : l.1 < n
        · simp only [hk, hl, ↓reduceDIte]
          exact Complex.continuous_re.comp_continuousOn (hG_cont _ _)
        · simp only [hk, hl, ↓reduceDIte]
          exact (Complex.continuous_im.comp_continuousOn (hG_cont _ _)).neg
        · simp only [hk, hl, ↓reduceDIte]
          exact Complex.continuous_im.comp_continuousOn (hG_cont _ _)
        · simp only [hk, hl, ↓reduceDIte]
          exact Complex.continuous_re.comp_continuousOn (hG_cont _ _)
      have hq_eq : qfun = fun z ↦ ∑ k : Fin (2 * n), ∑ l : Fin (2 * n),
          z.2.ofLp k * realifyHermitian (chartHermitian b σ (p a) z.1) k l * z.2.ofLp l := by
        funext z
        simp only [qfun, Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hq_eq]
      refine continuousOn_finsetSum _ fun k _ ↦ continuousOn_finsetSum _ fun l _ ↦ ?_
      have hz1 : ContinuousOn (fun z : (Fin n → ℂ) × EuclideanSpace ℝ (Fin (2 * n)) ↦
          z.2.ofLp k) (K ×ˢ S) :=
        ((PiLp.continuous_apply 2 _ k).comp continuous_snd).continuousOn
      have hz2 : ContinuousOn (fun z : (Fin n → ℂ) × EuclideanSpace ℝ (Fin (2 * n)) ↦
          z.2.ofLp l) (K ×ˢ S) :=
        ((PiLp.continuous_apply 2 _ l).comp continuous_snd).continuousOn
      have hM : ContinuousOn (fun z : (Fin n → ℂ) × EuclideanSpace ℝ (Fin (2 * n)) ↦
          realifyHermitian (chartHermitian b σ (p a) z.1) k l) (K ×ˢ S) :=
        (hR_cont k l).comp continuousOn_fst fun z hz ↦ hz.1
      exact (hz1.mul hM).mul hz2
    obtain ⟨zmin, hzmin_mem, hzmin⟩ :=
      (hK_cpt.prod hS_cpt).exists_isMinOn (hK_ne.prod hS_ne) hq_cont
    obtain ⟨zmax, hzmax_mem, hzmax⟩ :=
      (hK_cpt.prod hS_cpt).exists_isMaxOn (hK_ne.prod hS_ne) hq_cont
    have hlam_pos : 0 < qfun zmin := by
      have hpos := posDef_chartHermitian b hσ (p a) (hK_sub hzmin_mem.1)
      let v : Fin n → ℂ := (realifyComplex n).symm zmin.2
      have hv_ne : v ≠ 0 := by
        intro h0
        have h2 : zmin.2 = 0 := by
          simpa [v] using congrArg (realifyComplex n) h0
        have hn1' : ‖zmin.2‖ = 1 := by simpa [S] using hzmin_mem.2
        rw [h2, norm_zero] at hn1'
        norm_num at hn1'
      have hq : qfun zmin = (star v ⬝ᵥ (chartHermitian b σ (p a) zmin.1 *ᵥ v)).re := by
        dsimp only [qfun]
        have h := toQuadraticForm'_realifyHermitian (chartHermitian b σ (p a) zmin.1) v
        simpa [v] using h
      rw [hq]
      exact (Complex.pos_iff.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hpos).2 hv_ne)).1
    have hlam_le_Lam : qfun zmin ≤ qfun zmax := hzmin hzmax_mem
    have hquad_a (w : Fin n → ℂ) (hw : w ∈ K) (v : Fin n → ℂ) :
        qfun zmin * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (chartHermitian b σ (p a) w *ᵥ v)).re ∧
          (star v ⬝ᵥ (chartHermitian b σ (p a) w *ᵥ v)).re ≤ qfun zmax * (star v ⬝ᵥ v).re := by
      by_cases hv : v = 0
      · subst hv; simp
      · let ξ := realifyComplex n v
        have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr (by
          intro h0; exact hv ((realifyComplex n).map_eq_zero_iff.mp h0))
        let u := ‖ξ‖⁻¹ • ξ
        have hu_mem : u ∈ S := by
          simp [S, u, norm_smul, inv_mul_cancel₀ hξ_pos.ne']
        have hscale : (star v ⬝ᵥ (chartHermitian b σ (p a) w *ᵥ v)).re =
            ‖ξ‖ ^ 2 * qfun (w, u) := by
          rw [← toQuadraticForm'_realifyHermitian]
          change (realifyHermitian (chartHermitian b σ (p a) w)).toQuadraticForm' ξ =
            ‖ξ‖ ^ 2 * (realifyHermitian (chartHermitian b σ (p a) w)).toQuadraticForm'
              (‖ξ‖⁻¹ • ξ)
          simp only [Matrix.toQuadraticForm'_apply, Matrix.mulVec_smul, dotProduct_smul,
            smul_dotProduct, smul_eq_mul]
          have : ‖ξ‖ ^ 2 * (‖ξ‖⁻¹ * (‖ξ‖⁻¹ *
              (ξ.ofLp ⬝ᵥ (realifyHermitian (chartHermitian b σ (p a) w) *ᵥ ξ.ofLp)))) =
              (‖ξ‖ * ‖ξ‖⁻¹) * (‖ξ‖ * ‖ξ‖⁻¹) *
                (ξ.ofLp ⬝ᵥ (realifyHermitian (chartHermitian b σ (p a) w) *ᵥ ξ.ofLp)) := by ring
          rw [this, mul_inv_cancel₀ hξ_pos.ne', one_mul, one_mul]
        have hnorm_v : (star v ⬝ᵥ v).re = ‖ξ‖ ^ 2 := dotProduct_star_self_re_eq_norm_sq v
        have hmin : qfun zmin ≤ qfun (w, u) := hzmin (Set.mk_mem_prod hw hu_mem)
        have hmax : qfun (w, u) ≤ qfun zmax := hzmax (Set.mk_mem_prod hw hu_mem)
        rw [hnorm_v, hscale]
        exact ⟨by nlinarith [sq_nonneg ‖ξ‖], by nlinarith [sq_nonneg ‖ξ‖]⟩
    -- Derivative bounds on compact `K`
    have hd1_entry (c d : Fin n) : ∃ B : ℝ, 0 ≤ B ∧
        ∀ w ∈ K, ‖fderiv ℝ (fun z ↦ chartHermitian b σ (p a) z c d) w‖ ≤ B := by
      have hcd := contDiffOn_chartHermitian b σ (p a) c d
      have hcont : ContinuousOn
          (fun w ↦ ‖fderiv ℝ (fun z ↦ chartHermitian b σ (p a) z c d) w‖) K :=
        (hcd.continuousOn_fderiv_of_isOpen hU_open (by simp)).mono hK_sub |>.norm
      obtain ⟨w₀, hw₀, hmax⟩ := hK_cpt.exists_isMaxOn hK_ne hcont
      exact ⟨‖fderiv ℝ (fun z ↦ chartHermitian b σ (p a) z c d) w₀‖, norm_nonneg _,
        fun w hw ↦ hmax hw⟩
    have hd2_entry (c d : Fin n) : ∃ B : ℝ, 0 ≤ B ∧
        ∀ w ∈ K, ‖fderiv ℝ (fderiv ℝ (fun z ↦ chartHermitian b σ (p a) z c d)) w‖ ≤ B := by
      have hcd := contDiffOn_chartHermitian b σ (p a) c d
      have hcd1 : ContDiffOn ℝ ∞ (fderiv ℝ (fun z ↦ chartHermitian b σ (p a) z c d)) U :=
        hcd.fderiv_of_isOpen hU_open (by simp)
      have hcont : ContinuousOn
          (fun w ↦ ‖fderiv ℝ (fderiv ℝ (fun z ↦ chartHermitian b σ (p a) z c d)) w‖) K :=
        (hcd1.continuousOn_fderiv_of_isOpen hU_open (by simp)).mono hK_sub |>.norm
      obtain ⟨w₀, hw₀, hmax⟩ := hK_cpt.exists_isMaxOn hK_ne hcont
      exact ⟨‖fderiv ℝ (fderiv ℝ (fun z ↦ chartHermitian b σ (p a) z c d)) w₀‖, norm_nonneg _,
        fun w hw ↦ hmax hw⟩
    choose b1 hb1_nn hb1 using hd1_entry
    choose b2 hb2_nn hb2 using hd2_entry
    let B₁_a : ℝ := ∑ c : Fin n, ∑ d : Fin n, b1 c d
    let B₂_a : ℝ := ∑ c : Fin n, ∑ d : Fin n, b2 c d
    have hF_cd : ContDiffOn ℝ ∞ (F ∘ chartPoint b (p a)) U :=
      contDiffOn_comp_chartPoint b F (p a)
    have hF_cd1 : ContDiffOn ℝ ∞ (fderiv ℝ (F ∘ chartPoint b (p a))) U :=
      hF_cd.fderiv_of_isOpen hU_open (by simp)
    have hF_cont : ContinuousOn
        (fun w ↦ ‖fderiv ℝ (fderiv ℝ (F ∘ chartPoint b (p a))) w‖) K :=
      (hF_cd1.continuousOn_fderiv_of_isOpen hU_open (by simp)).mono hK_sub |>.norm
    obtain ⟨wF, -, hwF⟩ := hK_cpt.exists_isMaxOn hK_ne hF_cont
    refine ⟨qfun zmin, qfun zmax, B₁_a, B₂_a,
      ‖fderiv ℝ (fderiv ℝ (F ∘ chartPoint b (p a))) wF‖,
      hlam_pos, hlam_le_Lam,
      Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun d _ ↦ hb1_nn c d,
      Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun d _ ↦ hb2_nn c d,
      norm_nonneg _, fun x hx ↦ ?_⟩
    have hwK : (realifyComplex n).symm x ∈ K := ⟨x, hx, rfl⟩
    refine ⟨hquad_a _ hwK, fun c d ↦ ⟨?_, ?_⟩, hwF hwK⟩
    · exact (hb1 c d _ hwK).trans
        ((Finset.single_le_sum (fun d' _ ↦ hb1_nn c d') (Finset.mem_univ d)).trans
          (Finset.single_le_sum
            (fun c' _ ↦ Finset.sum_nonneg fun d' _ ↦ hb1_nn c' d') (Finset.mem_univ c)))
    · exact (hb2 c d _ hwK).trans
        ((Finset.single_le_sum (fun d' _ ↦ hb2_nn c d') (Finset.mem_univ d)).trans
          (Finset.single_le_sum
            (fun c' _ ↦ Finset.sum_nonneg fun d' _ ↦ hb2_nn c' d') (Finset.mem_univ c)))
  choose lama Lama B1a B2a BFa hlama hlamLama hB1a hB2a hBFa hall using hchart
  by_cases hN : N = 0
  · subst hN
    exact ⟨1, 1, 0, 0, 0, zero_lt_one, le_rfl, le_rfl, le_rfl, le_rfl, fun a ↦ Fin.elim0 a⟩
  · have hN_ne : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hN⟩, Finset.mem_univ _⟩
    let lamG := Finset.univ.inf' hN_ne lama
    let LamG := Finset.univ.sup' hN_ne Lama
    let B₁ := Finset.univ.sup' hN_ne B1a
    let B₂ := Finset.univ.sup' hN_ne B2a
    let B_F2 := Finset.univ.sup' hN_ne BFa
    have hlamG_pos : 0 < lamG := (Finset.lt_inf'_iff hN_ne).mpr fun a _ ↦ hlama a
    obtain ⟨a₀, _⟩ := hN_ne
    have hlamLam : lamG ≤ LamG :=
      (Finset.inf'_le lama (Finset.mem_univ a₀)).trans
        ((hlamLama a₀).trans (Finset.le_sup' Lama (Finset.mem_univ a₀)))
    refine ⟨lamG, LamG, B₁, B₂, B_F2, hlamG_pos, hlamLam,
      (hB1a a₀).trans (Finset.le_sup' B1a (Finset.mem_univ a₀)),
      (hB2a a₀).trans (Finset.le_sup' B2a (Finset.mem_univ a₀)),
      (hBFa a₀).trans (Finset.le_sup' BFa (Finset.mem_univ a₀)), fun a x hx ↦ ?_⟩
    have h := hall a x hx
    refine ⟨fun v ↦ ?_, fun c d ↦ ?_, h.2.2.trans (Finset.le_sup' BFa (Finset.mem_univ a))⟩
    · have hnn : 0 ≤ (star v ⬝ᵥ v).re := by
        rw [dotProduct_star_self_re_eq_norm_sq]; positivity
      exact ⟨(mul_le_mul_of_nonneg_right (Finset.inf'_le lama (Finset.mem_univ a)) hnn).trans
        (h.1 v).1,
        (h.1 v).2.trans
          (mul_le_mul_of_nonneg_right (Finset.le_sup' Lama (Finset.mem_univ a)) hnn)⟩
    · exact ⟨(h.2.1 c d).1.trans (Finset.le_sup' B1a (Finset.mem_univ a)),
        (h.2.1 c d).2.trans (Finset.le_sup' B2a (Finset.mem_univ a))⟩

private theorem yau_Hfun_continuous [FiniteDimensional ℂ E]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n N : ℕ} (b : Module.Basis (Fin n) ℂ E)
    (p : Fin N → M) (r R : Fin N → ℝ) (hrR : ∀ a, r a ≤ R a)
    (hmem : ∀ a, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (R a),
      chartCenter b (p a) ((realifyComplex n).symm x) ∈ (chartAt E (p a)).target)
    (hcov : ∀ x : M, ∃ a : Fin N, ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (r a),
      chartPoint b (p a) ((realifyComplex n).symm y) = x)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials) :
    Continuous (fun x : M ↦
      (((twoFormMatrix b (smoothTwoFormAt σ x))⁻¹ *
        twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) x)).trace).re) := by
  let _ : FiniteDimensional ℂ E := Module.Finite.of_basis b
  have hσφ : (σ.perturbedForm φ).IsKahlerForm E := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨a, y, hy, hxy⟩ := hcov x
  let w : Fin n → ℂ := (realifyComplex n).symm y
  have hy_cl : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (R a) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (hrR a) hy)
  have hw_tgt : chartCenter b (p a) w ∈ (chartAt E (p a)).target := hmem a y hy_cl
  have hx_src : x ∈ (chartAt E (p a)).source := by
    rw [← hxy, chartPoint_def]
    exact (chartAt E (p a)).map_target hw_tgt
  let U_M : Set M := (chartAt E (p a)).source
  let ψ : M → (Fin n → ℂ) :=
    fun q ↦ b.equivFun (chartAt E (p a) q - chartAt E (p a) (p a))
  have hψ_cont : ContinuousAt ψ x := by
    have hc1 : ContinuousAt (fun q ↦ chartAt E (p a) q - chartAt E (p a) (p a)) x :=
      ((chartAt E (p a)).continuousOn_toFun.continuousAt
        ((chartAt E (p a)).open_source.mem_nhds hx_src)).sub continuousAt_const
    exact b.equivFun.toContinuousLinearEquiv.continuous.continuousAt.comp hc1
  have hψ_chart (q : M) (_hq : q ∈ U_M) :
      chartCenter b (p a) (ψ q) = chartAt E (p a) q := by
    simp only [chartCenter_def, ψ]
    rw [b.equivFun.symm_apply_apply]
    abel
  have hψ_pt (q : M) (hq : q ∈ U_M) : chartPoint b (p a) (ψ q) = q := by
    simp [chartPoint_def, hψ_chart q hq, (chartAt E (p a)).left_inv hq]
  have hψ_x : ψ x = w := by
    have h1 : chartCenter b (p a) (ψ x) = chartCenter b (p a) w := by
      rw [hψ_chart x hx_src, ← hxy, chartPoint_def]
      exact (chartAt E (p a)).right_inv hw_tgt
    have h2 : b.equivFun.symm (ψ x) = b.equivFun.symm w := by
      simpa [chartCenter_def] using h1
    exact b.equivFun.symm.injective h2
  have hev : (fun q : M ↦
        (((twoFormMatrix b (smoothTwoFormAt σ q))⁻¹ *
          twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) q)).trace).re) =ᶠ[𝓝 x]
      fun q ↦
        (((chartHermitian b σ (p a) (ψ q))⁻¹ *
          chartHermitian b (σ.perturbedForm φ) (p a) (ψ q)).trace).re := by
    filter_upwards [(chartAt E (p a)).open_source.mem_nhds hx_src] with q hq
    have hqt : chartCenter b (p a) (ψ q) ∈ (chartAt E (p a)).target := by
      rw [hψ_chart q hq]
      exact (chartAt E (p a)).map_source hq
    have htr := chartHermitian_inv_mul_trace_eq b hσ hσφ.invariant (p a) hqt
    rw [hψ_pt q hq] at htr
    exact congrArg Complex.re htr.symm
  refine ContinuousAt.congr ?_ hev.symm
  let U_w : Set (Fin n → ℂ) := chartCenter b (p a) ⁻¹' (chartAt E (p a)).target
  have hUw_open : IsOpen U_w :=
    (chartAt E (p a)).open_target.preimage (contDiff_chartCenter_real b (p a)).continuous
  have hG_cont : ContinuousAt (fun z ↦ chartHermitian b σ (p a) z) w :=
    continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
      ((contDiffOn_chartHermitian b σ (p a) i j).contDiffAt
        (hUw_open.mem_nhds hw_tgt)).continuousAt
  have hM_cont : ContinuousAt (fun z ↦ chartHermitian b (σ.perturbedForm φ) (p a) z) w :=
    continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
      ((contDiffOn_chartHermitian b (σ.perturbedForm φ) (p a) i j).contDiffAt
        (hUw_open.mem_nhds hw_tgt)).continuousAt
  have hGinv_cont : ContinuousAt (fun z ↦ (chartHermitian b σ (p a) z)⁻¹) w := by
    have hdet_ne : (chartHermitian b σ (p a) w).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
        (posDef_chartHermitian b hσ (p a) hw_tgt).isUnit)
    have hinv_eq : (fun z ↦ (chartHermitian b σ (p a) z)⁻¹) =
        fun z ↦ (chartHermitian b σ (p a) z).det⁻¹ •
          (chartHermitian b σ (p a) z).adjugate := by
      funext z
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hinv_eq]
    exact (ContinuousAt.inv₀ (continuous_id.matrix_det.continuousAt.comp hG_cont) hdet_ne).smul
      (continuous_id.matrix_adjugate.continuousAt.comp hG_cont)
  have htr_cont : ContinuousAt (fun z ↦
      (((chartHermitian b σ (p a) z)⁻¹ *
        chartHermitian b (σ.perturbedForm φ) (p a) z).trace).re) (ψ x) := by
    rw [hψ_x]
    exact Complex.continuous_re.continuousAt.comp
      (continuous_id.matrix_trace.continuousAt.comp (hGinv_cont.mul hM_cont))
  exact htr_cont.comp hψ_cont

private theorem yau_max_point_trace_le [FiniteDimensional ℂ E]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n N : ℕ} (b : Module.Basis (Fin n) ℂ E) (hn1 : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam)
    (p : Fin N → M) (r R : Fin N → ℝ) (hrR : ∀ a, r a ≤ R a)
    (hmem : ∀ a, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (R a),
      chartCenter b (p a) ((realifyComplex n).symm x) ∈ (chartAt E (p a)).target)
    (hcov : ∀ x : M, ∃ a : Fin N, ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (r a),
      chartPoint b (p a) ((realifyComplex n).symm y) = x)
    {lamG B₁ B₂ B_F2 M_exp : ℝ}
    (hlamG : 0 < lamG) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hBF2 : 0 ≤ B_F2)
    (hbg : ∀ a : Fin N, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (R a),
      let w := (realifyComplex n).symm x
      (∀ v : Fin n → ℂ,
        lamG * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (chartHermitian b σ (p a) w *ᵥ v)).re) ∧
      (∀ c d : Fin n,
        ‖fderiv ℝ (fun z ↦ chartHermitian b σ (p a) z c d) w‖ ≤ B₁ ∧
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ chartHermitian b σ (p a) z c d)) w‖ ≤ B₂))
    {φ F G : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    (hG_eq : ∀ x : M, G x = Real.exp (lam * φ x + F x))
    (hMA : (σ.perturbedForm φ).wedgePow n = SmoothForm.funSMulₗ G (σ.wedgePow n))
    (hexp_arg : ∀ x : M, |lam * φ x + F x| ≤ M_exp)
    (hF_d2 : ∀ a : Fin N, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (R a),
      ‖fderiv ℝ (fderiv ℝ (F ∘ chartPoint b (p a))) ((realifyComplex n).symm x)‖ ≤ B_F2)
    {x₀ : M}
    (hHfun_ge : (n : ℝ) * Real.exp (-M_exp / (n : ℝ)) ≤
      (((twoFormMatrix b (smoothTwoFormAt σ x₀))⁻¹ *
        twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) x₀)).trace).re)
    (hx₀_max :
      let C_P : ℝ := (Real.sqrt lamG)⁻¹
      let K_G : ℝ := 2 * (n : ℝ) ^ 2 * C_P ^ 4 * B₂ +
        4 * (n : ℝ) * ((n : ℝ) ^ 2 * C_P ^ 3 * B₁) ^ 2
      let c₀ : ℝ := Real.exp (-M_exp / (n : ℝ))
      let A : ℝ := K_G / 2 + K_G / c₀ + 1
      let Hfun : M → ℝ := fun q ↦
        (((twoFormMatrix b (smoothTwoFormAt σ q))⁻¹ *
          twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) q)).trace).re
      ∀ q : M, Real.log (Hfun q) - A * φ q ≤ Real.log (Hfun x₀) - A * φ x₀) :
    let C_P : ℝ := (Real.sqrt lamG)⁻¹
    let K_G : ℝ := 2 * (n : ℝ) ^ 2 * C_P ^ 4 * B₂ +
      4 * (n : ℝ) * ((n : ℝ) ^ 2 * C_P ^ 3 * B₁) ^ 2
    let C_F : ℝ := 2 * (n : ℝ) * B_F2 * C_P ^ 2
    let c₀ : ℝ := Real.exp (-M_exp / (n : ℝ))
    let A : ℝ := K_G / 2 + K_G / c₀ + 1
    let C_S : ℝ := A * (n : ℝ) + ((n : ℝ) * K_G + 2 * lam) / (2 * c₀) +
      C_F / (2 * (n : ℝ) * c₀)
    (((twoFormMatrix b (smoothTwoFormAt σ x₀))⁻¹ *
      twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) x₀)).trace).re ≤
      (n : ℝ) * Real.exp M_exp * C_S ^ (n - 1) := by
  intro C_P K_G C_F c₀ A C_S
  let _ : FiniteDimensional ℂ E := Module.Finite.of_basis b
  have hσφ : (σ.perturbedForm φ).IsKahlerForm E := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hCP_nn : 0 ≤ C_P := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hKG_nn : 0 ≤ K_G := by positivity
  have hc0_pos : 0 < c₀ := Real.exp_pos _
  let Hfun : M → ℝ := fun q ↦
    (((twoFormMatrix b (smoothTwoFormAt σ q))⁻¹ *
      twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) q)).trace).re
  let Qfun : M → ℝ := fun q ↦ Real.log (Hfun q) - A * φ q
  -- Pick covering chart at maximizer `x₀`
  obtain ⟨a, y₀, hy₀, hx₀_eq⟩ := hcov x₀
  let w₀ : Fin n → ℂ := (realifyComplex n).symm y₀
  have hy₀_cl : y₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (R a) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (hrR a) hy₀)
  have hw₀_tgt : chartCenter b (p a) w₀ ∈ (chartAt E (p a)).target := hmem a y₀ hy₀_cl
  let U_w : Set (Fin n → ℂ) := chartCenter b (p a) ⁻¹' (chartAt E (p a)).target
  have hUw_open : IsOpen U_w :=
    (chartAt E (p a)).open_target.preimage (contDiff_chartCenter_real b (p a)).continuous
  let G₀ : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ :=
    fun z ↦ chartHermitian b σ (p a) (w₀ + z)
  let M₀ : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ :=
    fun z ↦ chartHermitian b (σ.perturbedForm φ) (p a) (w₀ + z)
  have hG₀_pos0 : (G₀ 0).PosDef := by simpa [G₀] using posDef_chartHermitian b hσ (p a) hw₀_tgt
  have hM₀_pos0 : (M₀ 0).PosDef := by simpa [M₀] using posDef_chartHermitian b hσφ (p a) hw₀_tgt
  obtain ⟨P, μ, hP, hμ, hPG, hPM⟩ :=
    exists_unit_conjTranspose_mul_eq_one_diagonal hG₀_pos0 hM₀_pos0
  let A_mat : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun w ↦ Pᴴ * G₀ (P *ᵥ w) * P
  let Γ := christoffel A_mat
  let Ψ : (Fin n → ℂ) → (Fin n → ℂ) := fun w ↦ w₀ + P *ᵥ quadCoord Γ w
  have hΨ0 : Ψ 0 = w₀ := by simp [Ψ]
  have hΨ_cont : Continuous Ψ :=
    continuous_const.add
      ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin P)).continuous.comp
        ((contDiff_quadCoord Γ).restrict_scalars ℝ).continuous)
  have hΨ_cd : ContDiff ℝ ∞ Ψ :=
    contDiff_const.add
      ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin P)).contDiff.restrict_scalars ℝ |>.comp
        ((contDiff_quadCoord Γ).restrict_scalars ℝ))
  have hΨ_in : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), Ψ w ∈ U_w :=
    hΨ_cont.continuousAt.tendsto (by rw [hΨ0]; exact hUw_open.mem_nhds hw₀_tgt)
  have hG₀_cd (i j : Fin n) : ContDiffAt ℝ 2 (fun z ↦ G₀ z i j) 0 := by
    have h1 : ContDiffAt ℝ 2 (fun z ↦ chartHermitian b σ (p a) z i j) w₀ :=
      ((contDiffOn_chartHermitian b σ (p a) i j).contDiffAt
        (hUw_open.mem_nhds hw₀_tgt)).of_le (by simp)
    have h2 : ContDiffAt ℝ 2 (fun z : Fin n → ℂ ↦ w₀ + z) 0 :=
      contDiffAt_const.add contDiffAt_id
    exact (by simpa using h1 : ContDiffAt ℝ 2 _ (w₀ + 0)).comp 0 h2
  have hG₀_herm : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), (G₀ z).IsHermitian := by
    have hnhds : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), w₀ + z ∈ U_w :=
      (continuous_const.add continuous_id).continuousAt.tendsto
        (by simpa using hUw_open.mem_nhds hw₀_tgt)
    exact hnhds.mono fun z hz ↦ (posDef_chartHermitian b hσ (p a) hz).isHermitian
  -- Kähler symmetry of `G₀` at `0` gives symmetry of `Γ`
  have hΓ_symm : ∀ k i j, Γ k i j = Γ k j i := by
    refine christoffel_symm_of_kahler_symm P
      (fun i j ↦ (hG₀_cd i j).differentiableAt (by norm_num)) fun k i j ↦ ?_
    have hshift (r s : Fin n) (v : Fin n → ℂ) :
        dirDeriv v (fun z ↦ G₀ z r s) 0 =
          fderiv ℝ (fun z ↦ chartHermitian b σ (p a) z r s) w₀ v := by
      have h1 : HasFDerivAt (fun z : Fin n → ℂ ↦ w₀ + z)
          (ContinuousLinearMap.id ℝ (Fin n → ℂ)) 0 :=
        (hasFDerivAt_id (0 : Fin n → ℂ)).const_add w₀
      have h2 : DifferentiableAt ℝ (fun z ↦ chartHermitian b σ (p a) z r s) (w₀ + 0) := by
        simpa using ((contDiffOn_chartHermitian b σ (p a) r s).contDiffAt
          (hUw_open.mem_nhds hw₀_tgt)).differentiableAt (by simp)
      have hc := (h2.hasFDerivAt.comp 0 h1).fderiv
      simpa [dirDeriv_def, G₀, Function.comp_def] using
        congrArg (fun L : (Fin n → ℂ) →L[ℝ] ℂ ↦ L v) hc
    rw [hshift k j (eReal i), hshift k j (eImag i), hshift k i (eReal j), hshift k i (eImag j),
      ← smul_eReal_I, ← smul_eReal_I]
    simp only [eReal_def]
    exact kahler_symmetry_chartHermitian b hσ.isClosed hσ.invariant (p a) hw₀_tgt k i j
  let Gn : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ :=
    fun w ↦ (P * quadJac Γ w)ᴴ * chartHermitian b σ (p a) (Ψ w) * (P * quadJac Γ w)
  let Mn : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ :=
    fun w ↦ (P * quadJac Γ w)ᴴ * chartHermitian b (σ.perturbedForm φ) (p a) (Ψ w) *
      (P * quadJac Γ w)
  let un : (Fin n → ℂ) → ℝ := fun w ↦ φ (chartPoint b (p a) (Ψ w))
  let fn : (Fin n → ℂ) → ℝ := fun w ↦ F (chartPoint b (p a) (Ψ w))
  have hGn_app (w : Fin n → ℂ) :
      Gn w = (quadJac Γ w)ᴴ * A_mat (quadCoord Γ w) * quadJac Γ w := by
    simp only [Gn, A_mat, G₀, Ψ, conjTranspose_mul, Matrix.mul_assoc]
  have hPJ_unit : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), IsUnit (P * quadJac Γ w) := by
    have hcont_mat : Continuous (fun w ↦ P * quadJac Γ w) :=
      continuous_const.mul (continuous_pi fun i ↦ continuous_pi fun j ↦
        (contDiff_quadJac_entry Γ i j).continuous)
    have hcont : Continuous (fun w ↦ (P * quadJac Γ w).det) := hcont_mat.matrix_det
    have hne0 : (P * quadJac Γ 0).det ≠ 0 := by
      simpa using isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det P).mp hP)
    exact (hcont.continuousAt.eventually_ne hne0).mono fun w hw ↦
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hw)
  have hbg_y0 := hbg a y₀ hy₀_cl
  have hG₀_d1 (c d : Fin n) : ‖fderiv ℝ (fun z ↦ G₀ z c d) 0‖ ≤ B₁ := by
    have h1 : fderiv ℝ (fun z ↦ G₀ z c d) 0 =
        fderiv ℝ (fun z ↦ chartHermitian b σ (p a) z c d) w₀ := by
      have ha : HasFDerivAt (fun z : Fin n → ℂ ↦ w₀ + z)
          (ContinuousLinearMap.id ℝ (Fin n → ℂ)) 0 := (hasFDerivAt_id _).const_add w₀
      have hd : DifferentiableAt ℝ (fun z ↦ chartHermitian b σ (p a) z c d) (w₀ + 0) := by
        simpa using ((contDiffOn_chartHermitian b σ (p a) c d).contDiffAt
          (hUw_open.mem_nhds hw₀_tgt)).differentiableAt (by simp)
      simpa [G₀, Function.comp_def] using (hd.hasFDerivAt.comp 0 ha).fderiv
    rw [h1]
    exact (hbg_y0.2 c d).1
  have hG₀_d2 (c d : Fin n) : ‖fderiv ℝ (fderiv ℝ (fun z ↦ G₀ z c d)) 0‖ ≤ B₂ := by
    have h1 : fderiv ℝ (fderiv ℝ (fun z ↦ G₀ z c d)) 0 =
        fderiv ℝ (fderiv ℝ (fun z ↦ chartHermitian b σ (p a) z c d)) w₀ := by
      have hev : fderiv ℝ (fun z ↦ G₀ z c d) =ᶠ[𝓝 (0 : Fin n → ℂ)]
          fun z ↦ fderiv ℝ (fun y ↦ chartHermitian b σ (p a) y c d) (w₀ + z) := by
        have hnhds : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), w₀ + z ∈ U_w :=
          (continuous_const.add continuous_id).continuousAt.tendsto
            (by simpa using hUw_open.mem_nhds hw₀_tgt)
        refine hnhds.mono fun z hz ↦ ?_
        have ha : HasFDerivAt (fun y : Fin n → ℂ ↦ w₀ + y)
            (ContinuousLinearMap.id ℝ (Fin n → ℂ)) z := (hasFDerivAt_id _).const_add w₀
        have hd := ((contDiffOn_chartHermitian b σ (p a) c d).contDiffAt
          (hUw_open.mem_nhds hz)).differentiableAt (by simp)
        simpa [G₀, Function.comp_def] using (hd.hasFDerivAt.comp z ha).fderiv
      rw [hev.fderiv_eq]
      have ha : HasFDerivAt (fun y : Fin n → ℂ ↦ w₀ + y)
          (ContinuousLinearMap.id ℝ (Fin n → ℂ)) 0 := (hasFDerivAt_id _).const_add w₀
      have hcd1 : ContDiffOn ℝ ∞ (fderiv ℝ (fun y ↦ chartHermitian b σ (p a) y c d)) U_w :=
        (contDiffOn_chartHermitian b σ (p a) c d).fderiv_of_isOpen hUw_open (by simp)
      have hd : DifferentiableAt ℝ
          (fderiv ℝ (fun y ↦ chartHermitian b σ (p a) y c d)) (w₀ + 0) := by
        simpa using (hcd1.contDiffAt (hUw_open.mem_nhds hw₀_tgt)).differentiableAt (by simp)
      simpa [Function.comp_def] using (hd.hasFDerivAt.comp 0 ha).fderiv
    rw [h1]
    exact (hbg_y0.2 c d).2
  have hcurv := quadNormal_curvature_bound hlamG hB₁ hB₂ hG₀_cd hG₀_herm
    (fun v ↦ by simpa [G₀] using hbg_y0.1 v) hPG hG₀_d1 hG₀_d2
  have hA_cd (r s : Fin n) : ContDiffAt ℝ 2 (fun w ↦ A_mat w r s) 0 := by
    let L_P : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin P)).restrictScalars ℝ
    have hfun : (fun w ↦ A_mat w r s) =
        fun w ↦ ∑ c : Fin n, ∑ d : Fin n, conj (P c r) * P d s * G₀ (L_P w) c d := by
      funext w
      simp only [A_mat, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
        Finset.sum_mul, L_P, LinearMap.coe_toContinuousLinearMap',
        ContinuousLinearMap.coe_restrictScalars', Matrix.mulVecLin_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hfun]
    refine ContDiffAt.sum fun c _ ↦ ContDiffAt.sum fun d _ ↦ contDiffAt_const.mul ?_
    have h0 : ContDiffAt ℝ 2 (fun w ↦ G₀ w c d) (L_P 0) := by simpa using hG₀_cd c d
    exact h0.comp 0 L_P.contDiff.contDiffAt
  have hA_herm : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), (A_mat w).IsHermitian := by
    let L_P : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin P)).restrictScalars ℝ
    have hG₀_herm' : ∀ᶠ w in 𝓝 (L_P 0), (G₀ w).IsHermitian := by rwa [map_zero]
    have hnhds : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), (G₀ (L_P w)).IsHermitian :=
      L_P.continuous.continuousAt.tendsto hG₀_herm'
    exact hnhds.mono fun w hw ↦ by
      have hw' : (G₀ (P *ᵥ w)).IsHermitian := hw
      unfold Matrix.IsHermitian
      simp only [A_mat, conjTranspose_mul, conjTranspose_conjTranspose, hw'.eq, Matrix.mul_assoc]
  have hA0 : A_mat 0 = 1 := by simp [A_mat, hPG]
  have hnorm := quadNormal_deriv_and_laplacian hA_cd hA_herm hA0
  -- Smoothness of `Gn`, `Mn`, `un`, `fn` at `0`
  have hmat_cd (τ : SmoothTwoForm 𝓘(ℝ, E) M) (i j : Fin n) :
      ContDiffAt ℝ 2 (fun w ↦
        ((P * quadJac Γ w)ᴴ * chartHermitian b τ (p a) (Ψ w) *
          (P * quadJac Γ w)) i j) 0 := by
    have hPJ_cd (r s : Fin n) : ContDiffAt ℝ 2 (fun w ↦ (P * quadJac Γ w) r s) 0 := by
      have h : (fun w ↦ (P * quadJac Γ w) r s) =
          fun w ↦ ∑ k : Fin n, P r k * quadJac Γ w k s := by
        funext w
        simp [Matrix.mul_apply]
      rw [h]
      exact ContDiffAt.sum fun k _ ↦
        contDiffAt_const.mul (((contDiff_quadJac_entry Γ k s).of_le (by simp)).contDiffAt)
    have hfun : (fun w ↦
          ((P * quadJac Γ w)ᴴ * chartHermitian b τ (p a) (Ψ w) *
            (P * quadJac Γ w)) i j) =
        fun w ↦ ∑ r : Fin n, ∑ s : Fin n,
          conj ((P * quadJac Γ w) r i) * chartHermitian b τ (p a) (Ψ w) r s *
            (P * quadJac Γ w) s j := by
      funext w
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hfun]
    refine ContDiffAt.sum fun r _ ↦ ContDiffAt.sum fun s _ ↦ ?_
    have hτ0 : ContDiffAt ℝ 2 (fun z ↦ chartHermitian b τ (p a) z r s) (Ψ 0) := by
      rw [hΨ0]
      exact ((contDiffOn_chartHermitian b τ (p a) r s).contDiffAt
        (hUw_open.mem_nhds hw₀_tgt)).of_le (by simp)
    exact ((Complex.conjCLE.contDiff.contDiffAt.comp _ (hPJ_cd r i)).mul
      (hτ0.comp 0 ((hΨ_cd.of_le (by simp)).contDiffAt))).mul (hPJ_cd s j)
  have hun_cd : ContDiffAt ℝ 4 un 0 := by
    have h0 : ContDiffAt ℝ 4 (φ ∘ chartPoint b (p a)) (Ψ 0) := by
      rw [hΨ0]
      exact ((contDiffOn_comp_chartPoint b φ (p a)).contDiffAt
        (hUw_open.mem_nhds hw₀_tgt)).of_le (by simp)
    exact h0.comp 0 ((hΨ_cd.of_le (by simp)).contDiffAt)
  have hfn_cd : ContDiffAt ℝ 2 fn 0 := by
    have h0 : ContDiffAt ℝ 2 (F ∘ chartPoint b (p a)) (Ψ 0) := by
      rw [hΨ0]
      exact ((contDiffOn_comp_chartPoint b F (p a)).contDiffAt
        (hUw_open.mem_nhds hw₀_tgt)).of_le (by simp)
    exact h0.comp 0 ((hΨ_cd.of_le (by simp)).contDiffAt)
  -- PosDef of `Gn`, `Mn` near `0`
  have hconj_pos {Q X : Matrix (Fin n) (Fin n) ℂ} (hQ : IsUnit Q) (hX : X.PosDef) :
      (Qᴴ * X * Q).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by unfold Matrix.IsHermitian
               rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
                 hX.isHermitian.eq, Matrix.mul_assoc], fun v hv ↦ ?_⟩
    have hQv : Q *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
      obtain ⟨R, hRQ⟩ := isUnit_iff_exists_inv'.mp hQ
      calc v = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
        _ = (R * Q) *ᵥ v := by rw [hRQ]
        _ = R *ᵥ (Q *ᵥ v) := (Matrix.mulVec_mulVec v R Q).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hq : star v ⬝ᵥ ((Qᴴ * X * Q) *ᵥ v) = star (Q *ᵥ v) ⬝ᵥ (X *ᵥ (Q *ᵥ v)) := by
      calc star v ⬝ᵥ ((Qᴴ * X * Q) *ᵥ v)
          = star v ⬝ᵥ (Qᴴ *ᵥ (X *ᵥ (Q *ᵥ v))) := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (star v ᵥ* Qᴴ) ⬝ᵥ (X *ᵥ (Q *ᵥ v)) := Matrix.dotProduct_mulVec _ _ _
        _ = star (Q *ᵥ v) ⬝ᵥ (X *ᵥ (Q *ᵥ v)) := by rw [Matrix.star_mulVec]
    rw [hq]
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hX).2 hQv
  have hGn_pos : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), (Gn w).PosDef :=
    (hPJ_unit.and hΨ_in).mono fun w ⟨hQ, hw⟩ ↦ hconj_pos hQ (posDef_chartHermitian b hσ (p a) hw)
  have hMn_pos : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), (Mn w).PosDef :=
    (hPJ_unit.and hΨ_in).mono fun w ⟨hQ, hw⟩ ↦ hconj_pos hQ (posDef_chartHermitian b hσφ (p a) hw)
  have hpert : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ),
      Mn w = Gn w + (2 : ℂ) • leviMatrix (Pi.basisFun ℂ (Fin n)) un w := by
    refine hΨ_in.mono fun w hw ↦ ?_
    have hφ_cd_w : ContDiffAt ℝ 2 (φ ∘ chartPoint b (p a)) (Ψ w) :=
      ((contDiffOn_comp_chartPoint b φ (p a)).contDiffAt (hUw_open.mem_nhds hw)).of_le (by simp)
    have hL := leviMatrix_comp_mulVec_quadCoord hΓ_symm w₀ P hφ_cd_w
    have hch := chartHermitian_perturbedForm b σ φ (p a) hw
    dsimp only [Mn, Gn]
    rw [hch, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    exact hL.symm
  have htr_inv (w : Fin n → ℂ) (hQ : IsUnit (P * quadJac Γ w)) (hw : Ψ w ∈ U_w) :
      ((Gn w)⁻¹ * Mn w).trace =
        ((twoFormMatrix b (smoothTwoFormAt σ (chartPoint b (p a) (Ψ w))))⁻¹ *
          twoFormMatrix b
            (smoothTwoFormAt (σ.perturbedForm φ) (chartPoint b (p a) (Ψ w)))).trace := by
    let Q := P * quadJac Γ w
    let X := chartHermitian b σ (p a) (Ψ w)
    let Y := chartHermitian b (σ.perturbedForm φ) (p a) (Ψ w)
    have hQh : IsUnit Qᴴ := by
      obtain ⟨R, hRQ⟩ := isUnit_iff_exists_inv'.mp hQ
      exact isUnit_iff_exists_inv.mpr ⟨Rᴴ, by rw [← conjTranspose_mul, hRQ, conjTranspose_one]⟩
    have hinv : (Qᴴ * X * Q)⁻¹ = Q⁻¹ * X⁻¹ * (Qᴴ)⁻¹ := by
      rw [Matrix.mul_inv_rev (Qᴴ * X) Q, Matrix.mul_inv_rev Qᴴ X, ← Matrix.mul_assoc]
    have hQh_cancel : (Qᴴ)⁻¹ * Qᴴ = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hQh)
    have hQ_cancel : Q * Q⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ)
    change ((Qᴴ * X * Q)⁻¹ * (Qᴴ * Y * Q)).trace = _
    rw [hinv]
    have hmul : Q⁻¹ * X⁻¹ * (Qᴴ)⁻¹ * (Qᴴ * Y * Q) = Q⁻¹ * (X⁻¹ * Y) * Q := by
      calc Q⁻¹ * X⁻¹ * (Qᴴ)⁻¹ * (Qᴴ * Y * Q)
          = Q⁻¹ * X⁻¹ * ((Qᴴ)⁻¹ * Qᴴ) * Y * Q := by simp only [Matrix.mul_assoc]
        _ = Q⁻¹ * (X⁻¹ * Y) * Q := by
            rw [hQh_cancel, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_cycle, hQ_cancel, Matrix.one_mul]
    exact chartHermitian_inv_mul_trace_eq b hσ hσφ.invariant (p a) hw
  have hMA_loc : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ),
      Real.log (Mn w).det.re - Real.log (Gn w).det.re = lam * un w + fn w := by
    refine (hPJ_unit.and hΨ_in).mono fun w ⟨hQ, hw⟩ ↦ ?_
    let Q := P * quadJac Γ w
    have hQdet_pos : 0 < Complex.normSq Q.det :=
      Complex.normSq_pos.mpr (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det Q).mp hQ))
    have hmul_det (X : Matrix (Fin n) (Fin n) ℂ) :
        (Qᴴ * X * Q).det.re = Complex.normSq Q.det * X.det.re := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, mul_right_comm,
        RCLike.star_def, ← Complex.normSq_eq_conj_mul_self]
      simp [Complex.mul_re]
    have hGn_dpos : 0 < (Gn w).det.re :=
      det_re_pos_of_posDef (hconj_pos hQ (posDef_chartHermitian b hσ (p a) hw))
    have hMn_dpos : 0 < (Mn w).det.re :=
      det_re_pos_of_posDef (hconj_pos hQ (posDef_chartHermitian b hσφ (p a) hw))
    have hrat : (Mn w).det.re / (Gn w).det.re = Real.exp (lam * un w + fn w) := by
      change (Qᴴ * chartHermitian b (σ.perturbedForm φ) (p a) (Ψ w) * Q).det.re /
          (Qᴴ * chartHermitian b σ (p a) (Ψ w) * Q).det.re = _
      rw [hmul_det, hmul_det, mul_div_mul_left _ _ hQdet_pos.ne',
        chartHermitian_det_ratio_eq b hσ hσφ.invariant (p a) hw]
      let xw := chartPoint b (p a) (Ψ w)
      have hdet := (mongeAmpere_eq_iff_det b hσ φ G).mp hMA xw
      rw [hdet, mul_div_cancel_right₀ _
        (det_re_pos_of_posDef (posDef_twoFormMatrix_of_isKahler b hσ xw)).ne', hG_eq xw]
    rw [← Real.log_div hMn_dpos.ne' hGn_dpos.ne', hrat, Real.log_exp]
  have hΨ0_in : Ψ 0 ∈ U_w := by rw [hΨ0]; exact hw₀_tgt
  have hmax_loc : IsLocalMax (fun w ↦ Real.log (((Gn w)⁻¹ * Mn w).trace).re - A * un w) 0 := by
    refine (hPJ_unit.and hΨ_in).mono fun w ⟨hQ, hw⟩ ↦ ?_
    have htr_w := congrArg Complex.re (htr_inv w hQ hw)
    have htr_0 := congrArg Complex.re (htr_inv 0 (by simpa using hP) hΨ0_in)
    dsimp only
    rw [htr_w, htr_0]
    have h0_pt : chartPoint b (p a) (Ψ 0) = x₀ := by rw [hΨ0]; exact hx₀_eq
    change Qfun (chartPoint b (p a) (Ψ w)) ≤ Qfun (chartPoint b (p a) (Ψ 0))
    rw [h0_pt]
    exact hx₀_max _
  -- Bound on `|∑ i, dirLap i fn 0|`
  have hfn_lap_le : |∑ i : Fin n, dirLap i fn 0| ≤ C_F := by
    have hF_cd0 : ContDiffAt ℝ 2 (F ∘ chartPoint b (p a)) w₀ :=
      ((contDiffOn_comp_chartPoint b F (p a)).contDiffAt
        (hUw_open.mem_nhds hw₀_tgt)).of_le (by simp)
    have hterm (i : Fin n) : |dirLap i fn 0| ≤ 2 * B_F2 * C_P ^ 2 := by
      have h2 : dirLap i fn 0 =
          fderiv ℝ (fderiv ℝ (F ∘ chartPoint b (p a))) w₀ (P *ᵥ eReal i) (P *ᵥ eReal i) +
          fderiv ℝ (fderiv ℝ (F ∘ chartPoint b (p a))) w₀ (P *ᵥ eImag i) (P *ᵥ eImag i) := by
        rw [dirLap_eq_four_leviMatrix_re i]
        have hΨ_cd_c : ContDiffAt ℂ 2 Ψ 0 := by
          have h : ContDiff ℂ ∞ Ψ :=
            contDiff_const.add
              ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin P)).contDiff.comp
                (contDiff_quadCoord Γ))
          exact h.contDiffAt.of_le (by simp)
        have hcomp := TauCeti.leviForm_comp_apply (f := F ∘ chartPoint b (p a)) (g := Ψ)
          (by rwa [hΨ0]) hΨ_cd_c (Pi.basisFun ℂ (Fin n) i) (Pi.basisFun ℂ (Fin n) i)
        have hDf : fderiv ℂ Ψ 0 (Pi.basisFun ℂ (Fin n) i) = P *ᵥ eReal i := by
          rw [Pi.basisFun_apply]
          simpa [Ψ, eReal_def] using fderiv_mulVec_quadCoord_apply hΓ_symm w₀ P 0 (eReal i)
        rw [leviMatrix_apply]
        change 4 * (leviForm ((F ∘ chartPoint b (p a)) ∘ Ψ) 0
          (Pi.basisFun ℂ (Fin n) i) (Pi.basisFun ℂ (Fin n) i)).re = _
        rw [hcomp, hΨ0, hDf, TauCeti.re_leviForm_apply]
        have hI : Complex.I • (P *ᵥ eReal i) = P *ᵥ eImag i := by
          rw [← Matrix.mulVec_smul, smul_eReal_I]
        rw [hI]
        ring
      have hnorm_v (v : Fin n → ℂ) (hv : ‖v‖ ≤ C_P) :
          |fderiv ℝ (fderiv ℝ (F ∘ chartPoint b (p a))) w₀ v v| ≤ B_F2 * C_P ^ 2 := by
        rw [← Real.norm_eq_abs]
        have ha := ContinuousLinearMap.le_opNorm
          (fderiv ℝ (fderiv ℝ (F ∘ chartPoint b (p a))) w₀ v) v
        have hb := ContinuousLinearMap.le_opNorm
          (fderiv ℝ (fderiv ℝ (F ∘ chartPoint b (p a))) w₀) v
        have hc := ha.trans (mul_le_mul
          (hb.trans (mul_le_mul (hF_d2 a y₀ hy₀_cl) hv (norm_nonneg _) hBF2))
          hv (norm_nonneg _) (mul_nonneg hBF2 hCP_nn))
        linarith [sq C_P]
      have habs_add : |fderiv ℝ (fderiv ℝ (F ∘ chartPoint b (p a))) w₀
            (P *ᵥ eReal i) (P *ᵥ eReal i) +
          fderiv ℝ (fderiv ℝ (F ∘ chartPoint b (p a))) w₀ (P *ᵥ eImag i) (P *ᵥ eImag i)| ≤
          2 * B_F2 * C_P ^ 2 :=
        (abs_add_le _ _).trans (by
          have h3 := hnorm_v (P *ᵥ eReal i) (hcurv.2.1 i).1
          have h4 := hnorm_v (P *ᵥ eImag i) (hcurv.2.1 i).2
          linarith)
      rw [h2]
      exact habs_add
    calc |∑ i : Fin n, dirLap i fn 0|
        ≤ ∑ i : Fin n, |dirLap i fn 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (2 * B_F2 * C_P ^ 2) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = C_F := by simp [C_F, Finset.sum_const, nsmul_eq_mul]; ring
  have hGn0 : Gn 0 = 1 := by
    simp only [Gn, hΨ0, quadJac_zero, Matrix.mul_one]
    simpa [G₀] using hPG
  have hMn0 : Mn 0 = Matrix.diagonal (fun i ↦ (μ i : ℂ)) := by
    simp only [Mn, hΨ0, quadJac_zero, Matrix.mul_one]
    simpa [M₀] using hPM
  have hH0_eq : ∑ i : Fin n, μ i = Hfun x₀ := by
    have htr0 := congrArg Complex.re (htr_inv 0 (by simpa using hP) hΨ0_in)
    have h0_pt : chartPoint b (p a) (Ψ 0) = x₀ := by rw [hΨ0]; exact hx₀_eq
    rw [h0_pt] at htr0
    have hinv1 : (1 : Matrix (Fin n) (Fin n) ℂ)⁻¹ = 1 :=
      Matrix.inv_eq_right_inv (Matrix.one_mul 1)
    rw [hGn0, hMn0, hinv1, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum] at htr0
    simpa only [Complex.ofReal_re] using htr0
  have hGn_entry_eq (r s : Fin n) :
      (fun w ↦ Gn w r s) =
        fun w ↦ ((quadJac Γ w)ᴴ * A_mat (quadCoord Γ w) * quadJac Γ w) r s :=
    funext fun w ↦ congrFun (congrFun (hGn_app w) r) s
  have hGn_re_eq (c : Fin n) :
      (fun w ↦ (Gn w c c).re) =
        fun w ↦ (((quadJac Γ w)ᴴ * A_mat (quadCoord Γ w) * quadJac Γ w) c c).re :=
    funext fun w ↦ congrArg Complex.re (congrFun (congrFun (hGn_app w) c) c)
  have hlocal := local_yau_trace_bound hn1 hlam hKG_nn hc0_pos hμ
    (hmat_cd σ) (hmat_cd (σ.perturbedForm φ)) hun_cd hfn_cd hGn_pos hMn_pos
    hGn0 (fun i j v ↦ by rw [hGn_entry_eq i j]; exact hnorm.2.1 i j v)
    hMn0 hpert hMA_loc hmax_loc
    (by rw [hH0_eq]; exact hHfun_ge)
    (fun i c ↦ by rw [hGn_re_eq c]; exact hcurv.2.2 i c)
    hfn_lap_le rfl
  have hS_le : ∑ i : Fin n, (μ i)⁻¹ ≤ C_S := by
    have hdiv : 2 * C_S =
        2 * A * (n : ℝ) + ((n : ℝ) * K_G + 2 * lam) / c₀ + C_F / ((n : ℝ) * c₀) := by
      dsimp only [C_S]
      field_simp [hc0_pos.ne', hn_pos.ne']
    linarith
  have hGpos := posDef_twoFormMatrix_of_isKahler b hσ x₀
  have hMpos := posDef_twoFormMatrix_of_isKahler b hσφ x₀
  have hflip := trace_inv_mul_le_det_mul_trace_pow hGpos hMpos
  have hdet := (mongeAmpere_eq_iff_det b hσ φ G).mp hMA x₀
  have hrat : (twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) x₀)).det.re /
      (twoFormMatrix b (smoothTwoFormAt σ x₀)).det.re = Real.exp (lam * φ x₀ + F x₀) := by
    rw [hdet, mul_div_cancel_right₀ _ (det_re_pos_of_posDef hGpos).ne', hG_eq x₀]
  have hinv_tr : (((twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) x₀))⁻¹ *
      twoFormMatrix b (smoothTwoFormAt σ x₀)).trace).re = ∑ i : Fin n, (μ i)⁻¹ := by
    have htr_ch := congrArg Complex.re
      (chartHermitian_inv_mul_trace_eq b hσφ hσ.invariant (p a) hw₀_tgt)
    rw [hx₀_eq] at htr_ch
    rw [← htr_ch]
    have hdiag := det_trace_eq_of_simultaneous_diag hG₀_pos0 hM₀_pos0 hP hμ hPG hPM
    simpa [G₀, M₀] using hdiag.2.2
  rw [hrat, hinv_tr] at hflip
  have hexp_le : Real.exp (lam * φ x₀ + F x₀) ≤ Real.exp M_exp :=
    Real.exp_le_exp.mpr (abs_le.mp (hexp_arg x₀)).2
  have hpow_le : (∑ i : Fin n, (μ i)⁻¹) ^ (n - 1) ≤ C_S ^ (n - 1) :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (hμ i).le) hS_le (n - 1)
  have h1 : (n : ℝ) * Real.exp (lam * φ x₀ + F x₀) * (∑ i : Fin n, (μ i)⁻¹) ^ (n - 1) ≤
      (n : ℝ) * Real.exp M_exp * C_S ^ (n - 1) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hn_pos.le) hpow_le
      (pow_nonneg (Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (hμ i).le) _)
      (mul_nonneg hn_pos.le (Real.exp_pos _).le)
  exact hflip.trans h1

private theorem yau_chart_ellipticity_and_laplacian [FiniteDimensional ℂ E]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    (pa : M) (Ra : ℝ)
    (hmem_a : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) Ra,
      chartCenter b pa ((realifyComplex n).symm x) ∈ (chartAt E pa).target)
    {lamG LamG C_tr : ℝ} (hlamG : 0 < lamG) (hlamLamG : lamG ≤ LamG) (hCtr_ge1 : 1 ≤ C_tr)
    (hbg_a : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) Ra,
      let w := (realifyComplex n).symm x
      ∀ v : Fin n → ℂ,
        lamG * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (chartHermitian b σ pa w *ᵥ v)).re ∧
        (star v ⬝ᵥ (chartHermitian b σ pa w *ᵥ v)).re ≤ LamG * (star v ⬝ᵥ v).re)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    (htrace_global : ∀ x : M,
      (((twoFormMatrix b (smoothTwoFormAt σ x))⁻¹ *
        twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) x)).trace).re ≤ C_tr ∧
      (((twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) x))⁻¹ *
        twoFormMatrix b (smoothTwoFormAt σ x)).trace).re ≤ C_tr) :
    let lam₀ : ℝ := lamG / C_tr
    let Lam₀ : ℝ := C_tr * LamG
    let C_lap : ℝ := 2 * (n : ℝ) * (Lam₀ + LamG)
    TauCeti.PDE.UniformlyEllipticOn
      (closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) Ra)
      (fun x ↦ realifyHermitian
        (chartHermitian b (σ.perturbedForm φ) pa ((realifyComplex n).symm x)))
      lam₀ Lam₀ ∧
    TauCeti.PDE.UniformlyEllipticOn
      (closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) Ra)
      (fun x ↦ realifyHermitian
        (chartHermitian b (σ.perturbedForm φ) pa ((realifyComplex n).symm x))⁻¹)
      Lam₀⁻¹ lam₀⁻¹ ∧
    ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) Ra,
      |∑ k : Fin (2 * n),
        fderiv ℝ (fderiv ℝ (fun y ↦ φ (chartPoint b pa ((realifyComplex n).symm y))))
          x (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)| ≤ C_lap := by
  intro lam₀ Lam₀ C_lap
  let _ : FiniteDimensional ℂ E := Module.Finite.of_basis b
  have hσφ : (σ.perturbedForm φ).IsKahlerForm E := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
  have hCtr_pos : 0 < C_tr := lt_of_lt_of_le zero_lt_one hCtr_ge1
  have hlam0_pos : 0 < lam₀ := div_pos hlamG hCtr_pos
  have hlam0_le_Lam0 : lam₀ ≤ Lam₀ := by
    have h2 : lamG / C_tr ≤ lamG := div_le_self hlamG.le hCtr_ge1
    have h3 : lamG ≤ C_tr * LamG := by nlinarith
    linarith
  have hM_quad (x : EuclideanSpace ℝ (Fin (2 * n)))
      (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) Ra) (v : Fin n → ℂ) :
      lam₀ * (star v ⬝ᵥ v).re ≤
        (star v ⬝ᵥ
          (chartHermitian b (σ.perturbedForm φ) pa ((realifyComplex n).symm x) *ᵥ v)).re ∧
      (star v ⬝ᵥ
          (chartHermitian b (σ.perturbedForm φ) pa ((realifyComplex n).symm x) *ᵥ v)).re ≤
        Lam₀ * (star v ⬝ᵥ v).re := by
    let w := (realifyComplex n).symm x
    have hw : chartCenter b pa w ∈ (chartAt E pa).target := hmem_a x hx
    have hGpos := posDef_chartHermitian b hσ pa hw
    have hMpos := posDef_chartHermitian b hσφ pa hw
    have hq := quadForm_bounds_of_trace hGpos hMpos v
    have htr1 : (((chartHermitian b σ pa w)⁻¹ *
        chartHermitian b (σ.perturbedForm φ) pa w).trace).re ≤ C_tr := by
      rw [congrArg Complex.re (chartHermitian_inv_mul_trace_eq b hσ hσφ.invariant pa hw)]
      exact (htrace_global (chartPoint b pa w)).1
    have htr2 : (((chartHermitian b (σ.perturbedForm φ) pa w)⁻¹ *
        chartHermitian b σ pa w).trace).re ≤ C_tr := by
      rw [congrArg Complex.re (chartHermitian_inv_mul_trace_eq b hσφ hσ.invariant pa hw)]
      exact (htrace_global (chartPoint b pa w)).2
    have hbg_x := hbg_a x hx v
    have hv_nn : 0 ≤ (star v ⬝ᵥ v).re := by
      rw [dotProduct_star_self_re_eq_norm_sq]; positivity
    have hM_nn : 0 ≤ (star v ⬝ᵥ (chartHermitian b (σ.perturbedForm φ) pa w *ᵥ v)).re := by
      by_cases hv0 : v = 0
      · subst hv0; simp
      · exact (Complex.pos_iff.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hMpos).2 hv0)).1.le
    have hG_nn : 0 ≤ (star v ⬝ᵥ (chartHermitian b σ pa w *ᵥ v)).re :=
      le_trans (mul_nonneg hlamG.le hv_nn) hbg_x.1
    constructor
    · have h1 : lamG * (star v ⬝ᵥ v).re ≤
          C_tr * (star v ⬝ᵥ (chartHermitian b (σ.perturbedForm φ) pa w *ᵥ v)).re :=
        hbg_x.1.trans (hq.2.trans (mul_le_mul_of_nonneg_right htr2 hM_nn))
      have h2 := (div_le_iff₀' hCtr_pos).mpr h1
      have hEq : lamG * (star v ⬝ᵥ v).re / C_tr = lam₀ * (star v ⬝ᵥ v).re := by
        dsimp only [lam₀]; ring
      linarith
    · exact hq.1.trans ((mul_le_mul_of_nonneg_right htr1 hG_nn).trans
        (by dsimp only [Lam₀]; nlinarith [hCtr_pos, hbg_x.2]))
  have hUE_M : TauCeti.PDE.UniformlyEllipticOn
      (closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) Ra)
      (fun x ↦ realifyHermitian
        (chartHermitian b (σ.perturbedForm φ) pa ((realifyComplex n).symm x)))
      lam₀ Lam₀ :=
    uniformlyEllipticOn_realifyHermitian hlam0_pos hlam0_le_Lam0
      (fun x hx ↦ (posDef_chartHermitian b hσφ pa (hmem_a x hx)).isHermitian)
      hM_quad
  have hUE_Minv : TauCeti.PDE.UniformlyEllipticOn
      (closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) Ra)
      (fun x ↦ realifyHermitian
        (chartHermitian b (σ.perturbedForm φ) pa ((realifyComplex n).symm x))⁻¹)
      Lam₀⁻¹ lam₀⁻¹ := by
    have hLam0_pos : 0 < Lam₀ := lt_of_lt_of_le hlam0_pos hlam0_le_Lam0
    refine uniformlyEllipticOn_realifyHermitian (inv_pos.mpr hLam0_pos)
      (inv_anti₀ hlam0_pos hlam0_le_Lam0) ?_ ?_
    · intro x hx
      exact (posDef_inv_quadForm_bounds hlam0_pos
        (posDef_chartHermitian b hσφ pa (hmem_a x hx)) (hM_quad x hx)).1.isHermitian
    · intro x hx v
      exact (posDef_inv_quadForm_bounds hlam0_pos
        (posDef_chartHermitian b hσφ pa (hmem_a x hx)) (hM_quad x hx)).2 v
  refine ⟨hUE_M, hUE_Minv, fun x hx ↦ ?_⟩
  let w := (realifyComplex n).symm x
  have hw : chartCenter b pa w ∈ (chartAt E pa).target := hmem_a x hx
  have hU_open : IsOpen (chartCenter b pa ⁻¹' (chartAt E pa).target) :=
    (chartAt E pa).open_target.preimage (contDiff_chartCenter_real b pa).continuous
  have hφ_cd : ContDiffAt ℝ 2 (φ ∘ chartPoint b pa) w :=
    ((contDiffOn_comp_chartPoint b φ pa).contDiffAt (hU_open.mem_nhds hw)).of_le (by simp)
  have hlap := sum_fderiv_fderiv_diag_eq_four_trace_leviMatrix hφ_cd
  have hlap' : ∑ k : Fin (2 * n),
      fderiv ℝ (fderiv ℝ (fun y ↦ φ (chartPoint b pa ((realifyComplex n).symm y))))
        x (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) =
      4 * (leviMatrix (Pi.basisFun ℂ (Fin n)) (φ ∘ chartPoint b pa) w).trace.re := by
    simpa [w, Function.comp_def] using hlap
  rw [hlap']
  have hpert_w := chartHermitian_perturbedForm b σ φ pa hw
  have htr_eq : 4 * (leviMatrix (Pi.basisFun ℂ (Fin n)) (φ ∘ chartPoint b pa) w).trace.re =
      2 * ((chartHermitian b (σ.perturbedForm φ) pa w).trace.re -
        (chartHermitian b σ pa w).trace.re) := by
    have htr := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ ↦ X.trace.re) hpert_w
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at htr
    linarith
  rw [htr_eq]
  have hdiag_M (i : Fin n) :
      0 ≤ (chartHermitian b (σ.perturbedForm φ) pa w i i).re ∧
        (chartHermitian b (σ.perturbedForm φ) pa w i i).re ≤ Lam₀ := by
    have hq := hM_quad x hx (eReal i)
    have h1 : (star (eReal i) ⬝ᵥ eReal i).re = 1 := dotProduct_star_eReal_self_re i
    have h2 : (star (eReal i) ⬝ᵥ
        (chartHermitian b (σ.perturbedForm φ) pa w *ᵥ eReal i)).re =
        (chartHermitian b (σ.perturbedForm φ) pa w i i).re :=
      dotProduct_star_eReal_mulVec_eReal_re _ i
    rw [h1, h2, mul_one, mul_one] at hq
    exact ⟨le_trans hlam0_pos.le hq.1, hq.2⟩
  have hdiag_G (i : Fin n) :
      0 ≤ (chartHermitian b σ pa w i i).re ∧
        (chartHermitian b σ pa w i i).re ≤ LamG := by
    have hq := hbg_a x hx (eReal i)
    have h1 : (star (eReal i) ⬝ᵥ eReal i).re = 1 := dotProduct_star_eReal_self_re i
    have h2 : (star (eReal i) ⬝ᵥ (chartHermitian b σ pa w *ᵥ eReal i)).re =
        (chartHermitian b σ pa w i i).re :=
      dotProduct_star_eReal_mulVec_eReal_re _ i
    rw [h1, h2, mul_one, mul_one] at hq
    exact ⟨le_trans hlamG.le hq.1, hq.2⟩
  have htrM : 0 ≤ (chartHermitian b (σ.perturbedForm φ) pa w).trace.re ∧
      (chartHermitian b (σ.perturbedForm φ) pa w).trace.re ≤ (n : ℝ) * Lam₀ := by
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    exact ⟨Finset.sum_nonneg fun i _ ↦ (hdiag_M i).1,
      (Finset.sum_le_sum fun i _ ↦ (hdiag_M i).2).trans (by simp)⟩
  have htrG : 0 ≤ (chartHermitian b σ pa w).trace.re ∧
      (chartHermitian b σ pa w).trace.re ≤ (n : ℝ) * LamG := by
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    exact ⟨Finset.sum_nonneg fun i _ ↦ (hdiag_G i).1,
      (Finset.sum_le_sum fun i _ ↦ (hdiag_G i).2).trans (by simp)⟩
  rw [abs_le]
  dsimp only [C_lap]
  exact ⟨by linarith, by linarith⟩

/-- **Global Yau `C²` A Priori Estimate**:
for a finite holomorphic atlas `(p, r, R)` with `r_a ≤ R_a` on compact Kähler `(M, σ)`, `lam > 0`,
and explicit bounds `(M_φ, M_exp, B_F2)` with `0 ≤ B_F2`, there exist uniform constants
`0 < lam₀ ≤ Lam₀`, `0 < C_tr`, and `0 ≤ C_lap` such that every smooth solution `φ` to
`(σ + i∂∂̄ φ)^n = exp(lam φ + F) σ^n` satisfying `|φ| ≤ M_φ`, `|lam φ + F| ≤ M_exp`, and
`‖D²(F ∘ chartPoint b (p a))‖ ≤ B_F2` on `closedBall 0 (R a)` satisfies:
1. global trace bounds `Re tr(M_σ⁻¹ M_{σ_φ}) ≤ C_tr` and `Re tr(M_{σ_φ}⁻¹ M_σ) ≤ C_tr`;
2. on every chart ball `closedBall 0 (R a)`, both
   `realifyHermitian (chartHermitian b (σ_φ) (p a))` and its inverse are uniformly elliptic with
   constants `(lam₀, Lam₀)` and `(Lam₀⁻¹, lam₀⁻¹)`;
3. uniform bound `|Δ (φ ∘ chartPoint b (p a) ∘ realifyComplex.symm) x| ≤ C_lap`. -/
public theorem yau_c2_a_priori_estimate [FiniteDimensional ℂ E] [CompactSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n N : ℕ} (b : Module.Basis (Fin n) ℂ E) (hn1 : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam)
    (p : Fin N → M) (r R : Fin N → ℝ)
    (hR : ∀ a, 0 ≤ R a) (hrR : ∀ a, r a ≤ R a)
    (hmem : ∀ a, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (R a),
      chartCenter b (p a) ((realifyComplex n).symm x) ∈ (chartAt E (p a)).target)
    (hcov : ∀ x : M, ∃ a : Fin N, ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (r a),
      chartPoint b (p a) ((realifyComplex n).symm y) = x)
    (M_φ M_exp B_F2 : ℝ) (hBF2 : 0 ≤ B_F2) :
    ∃ lam₀ Lam₀ C_tr C_lap : ℝ,
      0 < lam₀ ∧ lam₀ ≤ Lam₀ ∧ 0 < C_tr ∧ 0 ≤ C_lap ∧
      ∀ (φ F G : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
        φ ∈ σ.kahlerPotentials →
        (∀ x : M, |φ x| ≤ M_φ) →
        (∀ x : M, G x = Real.exp (lam * φ x + F x)) →
        (∀ x : M, |lam * φ x + F x| ≤ M_exp) →
        (∀ a : Fin N, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (R a),
          ‖fderiv ℝ (fderiv ℝ (F ∘ chartPoint b (p a))) ((realifyComplex n).symm x)‖ ≤ B_F2) →
        (σ.perturbedForm φ).wedgePow n = SmoothForm.funSMulₗ G (σ.wedgePow n) →
        (∀ x : M,
          (((twoFormMatrix b (smoothTwoFormAt σ x))⁻¹ *
              twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) x)).trace).re ≤ C_tr ∧
          (((twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) x))⁻¹ *
              twoFormMatrix b (smoothTwoFormAt σ x)).trace).re ≤ C_tr) ∧
        (∀ a : Fin N,
          TauCeti.PDE.UniformlyEllipticOn
            (closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (R a))
            (fun x ↦ realifyHermitian
              (chartHermitian b (σ.perturbedForm φ) (p a) ((realifyComplex n).symm x)))
            lam₀ Lam₀ ∧
          TauCeti.PDE.UniformlyEllipticOn
            (closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (R a))
            (fun x ↦ realifyHermitian
              (chartHermitian b (σ.perturbedForm φ) (p a) ((realifyComplex n).symm x))⁻¹)
            Lam₀⁻¹ lam₀⁻¹ ∧
          ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (R a),
            |∑ k : Fin (2 * n),
              fderiv ℝ (fderiv ℝ (fun y ↦ φ (chartPoint b (p a) ((realifyComplex n).symm y))))
                x (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)| ≤ C_lap) := by
  let _ : FiniteDimensional ℂ E := Module.Finite.of_basis b
  obtain ⟨lamG, LamG, B₁, B₂, _, hlamG, hlamLamG, hB₁, hB₂, _, hbg⟩ :=
    exists_uniform_background_bounds hσ b hn1 (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) p R hR hmem
  -- Explicit Yau constants depending ONLY on `(n, lam, lamG, LamG, B₁, B₂, M_φ, M_exp, B_F2)`
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let C_P : ℝ := (Real.sqrt lamG)⁻¹
  have hCP_nn : 0 ≤ C_P := inv_nonneg.mpr (Real.sqrt_nonneg _)
  let K_G : ℝ := 2 * (n : ℝ) ^ 2 * C_P ^ 4 * B₂ +
    4 * (n : ℝ) * ((n : ℝ) ^ 2 * C_P ^ 3 * B₁) ^ 2
  have hKG_nn : 0 ≤ K_G := by positivity
  let C_F : ℝ := 2 * (n : ℝ) * B_F2 * C_P ^ 2
  have hCF_nn : 0 ≤ C_F := by positivity
  let c₀ : ℝ := Real.exp (-M_exp / (n : ℝ))
  have hc0_pos : 0 < c₀ := Real.exp_pos _
  let A : ℝ := K_G / 2 + K_G / c₀ + 1
  have hA_pos : 0 < A := by positivity
  let C_S : ℝ := A * (n : ℝ) + ((n : ℝ) * K_G + 2 * lam) / (2 * c₀) +
    C_F / (2 * (n : ℝ) * c₀)
  have hCS_pos : 0 < C_S := by positivity
  let C_H0 : ℝ := (n : ℝ) * Real.exp M_exp * C_S ^ (n - 1)
  have hCH0_pos : 0 < C_H0 := by positivity
  let C_H : ℝ := C_H0 * Real.exp (2 * A * M_φ)
  have hCH_pos : 0 < C_H := by positivity
  let C_inv : ℝ := (n : ℝ) * Real.exp M_exp * C_H ^ (n - 1)
  have hCinv_pos : 0 < C_inv := by positivity
  let C_tr : ℝ := max (max C_H C_inv) 1
  have hCtr_ge1 : 1 ≤ C_tr := le_max_right _ _
  have hCtr_pos : 0 < C_tr := lt_of_lt_of_le zero_lt_one hCtr_ge1
  have hCH_le : C_H ≤ C_tr := (le_max_left _ _).trans (le_max_left _ _)
  have hCinv_le : C_inv ≤ C_tr := (le_max_right _ _).trans (le_max_left _ _)
  let lam₀ : ℝ := lamG / C_tr
  let Lam₀ : ℝ := C_tr * LamG
  have hlam0_pos : 0 < lam₀ := div_pos hlamG hCtr_pos
  have hLamG_pos : 0 < LamG := lt_of_lt_of_le hlamG hlamLamG
  have hlam0_le_Lam0 : lam₀ ≤ Lam₀ := by
    have h2 : lamG / C_tr ≤ lamG := div_le_self hlamG.le hCtr_ge1
    have h3 : lamG ≤ C_tr * LamG := by nlinarith
    linarith
  have hLam0_pos : 0 < Lam₀ := lt_of_lt_of_le hlam0_pos hlam0_le_Lam0
  let C_lap : ℝ := 2 * (n : ℝ) * (Lam₀ + LamG)
  have hClap_nn : 0 ≤ C_lap := by positivity
  refine ⟨lam₀, Lam₀, C_tr, C_lap, hlam0_pos, hlam0_le_Lam0, hCtr_pos, hClap_nn,
    fun φ F G hφ hφ_c0 hG_eq hexp_arg hF_d2 hMA ↦ ?_⟩
  have hσφ : (σ.perturbedForm φ).IsKahlerForm E := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
  let Hfun : M → ℝ := fun x ↦
    (((twoFormMatrix b (smoothTwoFormAt σ x))⁻¹ *
      twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) x)).trace).re
  have hHfun_ge (x : M) : (n : ℝ) * c₀ ≤ Hfun x := by
    have hGpos := posDef_twoFormMatrix_of_isKahler b hσ x
    have hMpos := posDef_twoFormMatrix_of_isKahler b hσφ x
    have hdet := (mongeAmpere_eq_iff_det b hσ φ G).mp hMA x
    have hamgm := am_gm_trace_inv_mul hn1 hGpos hMpos
    have hrat : (twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) x)).det.re /
        (twoFormMatrix b (smoothTwoFormAt σ x)).det.re = Real.exp (lam * φ x + F x) := by
      rw [hdet, mul_div_cancel_right₀ _ (det_re_pos_of_posDef hGpos).ne', hG_eq x]
    rw [hrat, ← Real.exp_mul] at hamgm
    refine le_trans ?_ hamgm
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hn_pos.le
    have h1 := (abs_le.mp (hexp_arg x)).1
    have : -M_exp / (n : ℝ) = -M_exp * (n : ℝ)⁻¹ := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hn_pos.le)
  have hHfun_pos (x : M) : 0 < Hfun x := lt_of_lt_of_le (mul_pos hn_pos hc0_pos) (hHfun_ge x)
  have hHfun_cont : Continuous Hfun := yau_Hfun_continuous hσ b p r R hrR hmem hcov hφ
  have htrace_global (x : M) :
      Hfun x ≤ C_tr ∧
        (((twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) x))⁻¹ *
          twoFormMatrix b (smoothTwoFormAt σ x)).trace).re ≤ C_tr := by
    let Qfun : M → ℝ := fun q ↦ Real.log (Hfun q) - A * φ q
    have hQ_cont : Continuous Qfun :=
      (hHfun_cont.log fun q ↦ (hHfun_pos q).ne').sub (continuous_const.mul φ.contMDiff.continuous)
    obtain ⟨x₀, -, hx₀_max⟩ :=
      isCompact_univ.exists_isMaxOn ⟨x, Set.mem_univ x⟩ hQ_cont.continuousOn
    have hHx₀_le : Hfun x₀ ≤ C_H0 :=
      yau_max_point_trace_le hσ b hn1 hlam p r R hrR hmem hcov hlamG hB₁ hB₂ hBF2
        (fun a y hy ↦ ⟨fun v ↦ ((hbg a y hy).1 v).1, (hbg a y hy).2.1⟩)
        hφ hG_eq hMA hexp_arg hF_d2 (hHfun_ge x₀) (fun q ↦ hx₀_max (Set.mem_univ q))
    have hHx_le : Hfun x ≤ C_H := by
      have hQle : Real.log (Hfun x) - A * φ x ≤ Real.log (Hfun x₀) - A * φ x₀ :=
        hx₀_max (Set.mem_univ x)
      have hφ_diff : φ x - φ x₀ ≤ 2 * M_φ := by
        have h1 := abs_le.mp (hφ_c0 x)
        have h2 := abs_le.mp (hφ_c0 x₀)
        linarith
      have hlog_le : Real.log (Hfun x) ≤ Real.log C_H0 + 2 * A * M_φ := by
        have hlog0 : Real.log (Hfun x₀) ≤ Real.log C_H0 :=
          Real.log_le_log (hHfun_pos x₀) hHx₀_le
        have hA_diff : A * (φ x - φ x₀) ≤ 2 * A * M_φ := by
          have := mul_le_mul_of_nonneg_left hφ_diff hA_pos.le
          linarith
        linarith
      calc Hfun x = Real.exp (Real.log (Hfun x)) := (Real.exp_log (hHfun_pos x)).symm
        _ ≤ Real.exp (Real.log C_H0 + 2 * A * M_φ) := Real.exp_le_exp.mpr hlog_le
        _ = C_H := by rw [Real.exp_add, Real.exp_log hCH0_pos]
    have hinv_le : (((twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) x))⁻¹ *
        twoFormMatrix b (smoothTwoFormAt σ x)).trace).re ≤ C_inv := by
      have hGpos := posDef_twoFormMatrix_of_isKahler b hσ x
      have hMpos := posDef_twoFormMatrix_of_isKahler b hσφ x
      have hflip := trace_inv_mul_le_det_mul_trace_pow hMpos hGpos
      have hdet := (mongeAmpere_eq_iff_det b hσ φ G).mp hMA x
      have hrat : (twoFormMatrix b (smoothTwoFormAt σ x)).det.re /
          (twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) x)).det.re =
            Real.exp (-(lam * φ x + F x)) := by
        rw [hdet, hG_eq x, Real.exp_neg]
        have hGd : (twoFormMatrix b (smoothTwoFormAt σ x)).det.re ≠ 0 :=
          (det_re_pos_of_posDef hGpos).ne'
        field_simp [hGd, (Real.exp_pos _).ne']
      rw [hrat] at hflip
      have hexp_le : Real.exp (-(lam * φ x + F x)) ≤ Real.exp M_exp :=
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hexp_arg x)).1])
      have hpow_le : (Hfun x) ^ (n - 1) ≤ C_H ^ (n - 1) :=
        pow_le_pow_left₀ (hHfun_pos x).le hHx_le (n - 1)
      exact hflip.trans (mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hn_pos.le) hpow_le
        (pow_nonneg (hHfun_pos x).le _) (mul_nonneg hn_pos.le (Real.exp_pos _).le))
    exact ⟨hHx_le.trans hCH_le, hinv_le.trans hCinv_le⟩
  refine ⟨htrace_global, fun a ↦ ?_⟩
  exact yau_chart_ellipticity_and_laplacian hσ b (p a) (R a) (hmem a)
    hlamG hlamLamG hCtr_ge1 (fun x hx ↦ (hbg a x hx).1) hφ htrace_global

end GlobalYauEstimate

end PaperLib.Geometry.ComplexGeometricAnalysis

end
