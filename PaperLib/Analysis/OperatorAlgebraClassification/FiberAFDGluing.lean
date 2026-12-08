/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.FiberFactorization
public import PaperLib.Analysis.VonNeumannAlgebra.KaplanskyDensity

import TauCeti.Analysis.VonNeumannAlgebra.Adjoin
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Fiber Central Witnesses and Cantor Spectral Projections

This module provides two ingredients for analyzing the center of measurable fiber von Neumann
algebras `fiberAlg sk x`:

- `exists_isFiberCentralMatrix_of_not_isFactor`: on any good fiber where `fiberAlg sk x` is not a
  factor, constructs a central witness matrix satisfying `IsFiberCentralMatrix` via Kaplansky
  density.
- `cantorProj`: constructs central spectral projections in `N` supported on measurable subsets of
  `CantorSpace`, and establishes their membership (`cantorProj_mem`), centrality
  (`cantorProj_comm_N`), multiplicativity (`cantorProj_mul`), star-projection property
  (`cantorProj_isStarProjection`), and norm formula (`norm_sq_cantorProj`).
-/

@[expose] public section

open scoped CompactlySupported ENNReal InnerProductSpace Topology
open Filter MeasureTheory TopologicalSpace

namespace VonNeumannAlgebra

section FiberCentralWitness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

private lemma fiberOp_norm_approx_starSubalgebra {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {A : fiberSubspace sk x →L[ℂ] fiberSubspace sk x}
    (hA : A ∈ StarAlgebra.adjoin ℂ (Set.range (fiberOp sk x hgood)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℕ, ‖fiberOp sk x hgood a - A‖ < δ := by
  let P : (fiberSubspace sk x →L[ℂ] fiberSubspace sk x) → Prop := fun T ↦
    ∀ ε : ℝ, 0 < ε → ∃ a : ℕ, ‖fiberOp sk x hgood a - T‖ < ε
  suffices hP : P A from hP δ hδ
  refine StarAlgebra.adjoin_induction (p := fun T _ ↦ P T) ?_ ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨a, rfl⟩ ε hε
    exact ⟨a, by simpa using hε⟩
  · intro c ε hε
    obtain ⟨q, hq⟩ := complexRat_dense c hε
    refine ⟨sk.smulAIdx q sk.oneIdx, ?_⟩
    rw [fiberOp_smul hgood, fiberOp_one hgood]
    have hnorm1 : ‖(1 : fiberSubspace sk x →L[ℂ] fiberSubspace sk x)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
    have hsub : (complexRat q • (1 : fiberSubspace sk x →L[ℂ] fiberSubspace sk x)) -
        algebraMap ℂ (fiberSubspace sk x →L[ℂ] fiberSubspace sk x) c =
        (complexRat q - c) • (1 : fiberSubspace sk x →L[ℂ] fiberSubspace sk x) := by
      rw [Algebra.algebraMap_eq_smul_one, sub_smul]
    rw [hsub, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hnorm1).trans_lt hq
  · intro S T _ _ hS hT ε hε
    obtain ⟨a, ha⟩ := hS (ε / 2) (by positivity)
    obtain ⟨b, hb⟩ := hT (ε / 2) (by positivity)
    refine ⟨sk.addAIdx a b, ?_⟩
    rw [fiberOp_add hgood]
    calc ‖(fiberOp sk x hgood a + fiberOp sk x hgood b) - (S + T)‖
        = ‖(fiberOp sk x hgood a - S) + (fiberOp sk x hgood b - T)‖ := by
          congr 1; abel
      _ ≤ ‖fiberOp sk x hgood a - S‖ + ‖fiberOp sk x hgood b - T‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add ha hb
      _ = ε := add_halves ε
  · intro S T _ _ hS hT ε hε
    let B := max (‖S‖ + ‖T‖ + 1) 1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨a, ha⟩ := hS (min (ε / (3 * B)) 1) (by positivity)
    obtain ⟨b, hb⟩ := hT (min (ε / (3 * B)) 1) (by positivity)
    refine ⟨sk.mulAIdx a b, ?_⟩
    rw [fiberOp_mul hgood]
    have ha_lt : ‖fiberOp sk x hgood a - S‖ < ε / (3 * B) :=
      ha.trans_le (min_le_left _ _)
    have hb_lt : ‖fiberOp sk x hgood b - T‖ < ε / (3 * B) :=
      hb.trans_le (min_le_left _ _)
    have ha_1 : ‖fiberOp sk x hgood a‖ ≤ ‖S‖ + 1 := by
      have h1 : ‖fiberOp sk x hgood a - S‖ ≤ 1 := ha.le.trans (min_le_right _ _)
      have h2 := norm_le_norm_add_norm_sub' (fiberOp sk x hgood a) S
      linarith
    have hS_B : ‖S‖ ≤ B :=
      (by linarith [norm_nonneg T] : ‖S‖ ≤ ‖S‖ + ‖T‖ + 1).trans (le_max_left _ _)
    have hT_B : ‖T‖ ≤ B :=
      (by linarith [norm_nonneg S] : ‖T‖ ≤ ‖S‖ + ‖T‖ + 1).trans (le_max_left _ _)
    have haB : ‖fiberOp sk x hgood a‖ ≤ B := by
      calc ‖fiberOp sk x hgood a‖ ≤ ‖S‖ + 1 := ha_1
        _ ≤ ‖S‖ + ‖T‖ + 1 := by linarith [norm_nonneg T]
        _ ≤ B := le_max_left _ _
    have hsplit : fiberOp sk x hgood a * fiberOp sk x hgood b - S * T =
        fiberOp sk x hgood a * (fiberOp sk x hgood b - T) +
          (fiberOp sk x hgood a - S) * T := by
      rw [mul_sub, sub_mul]; abel
    rw [hsplit]
    have h1 : ‖fiberOp sk x hgood a * (fiberOp sk x hgood b - T)‖ < ε / 3 := by
      calc ‖fiberOp sk x hgood a * (fiberOp sk x hgood b - T)‖
          ≤ ‖fiberOp sk x hgood a‖ * ‖fiberOp sk x hgood b - T‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ B * ‖fiberOp sk x hgood b - T‖ :=
            mul_le_mul_of_nonneg_right haB (norm_nonneg _)
        _ < B * (ε / (3 * B)) := mul_lt_mul_of_pos_left hb_lt hB_pos
        _ = ε / 3 := by field_simp [hB_pos.ne']
    have h2 : ‖(fiberOp sk x hgood a - S) * T‖ < ε / 3 := by
      calc ‖(fiberOp sk x hgood a - S) * T‖
          ≤ ‖fiberOp sk x hgood a - S‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fiberOp sk x hgood a - S‖ * B :=
            mul_le_mul_of_nonneg_left hT_B (norm_nonneg _)
        _ < (ε / (3 * B)) * B := mul_lt_mul_of_pos_right ha_lt hB_pos
        _ = ε / 3 := by field_simp [hB_pos.ne']
    calc ‖fiberOp sk x hgood a * (fiberOp sk x hgood b - T) +
            (fiberOp sk x hgood a - S) * T‖
        ≤ ‖fiberOp sk x hgood a * (fiberOp sk x hgood b - T)‖ +
            ‖(fiberOp sk x hgood a - S) * T‖ := norm_add_le _ _
      _ < ε / 3 + ε / 3 := add_lt_add h1 h2
      _ < ε := by linarith
  · intro S _ hS ε hε
    obtain ⟨a, ha⟩ := hS ε hε
    refine ⟨sk.starIdx a, ?_⟩
    rw [← fiberOp_adjoint hgood a]
    have hstar : star (fiberOp sk x hgood a) - star S =
        star (fiberOp sk x hgood a - S) := by
      rw [star_sub]
    rw [hstar, norm_star]
    exact ha

private lemma fiberCentral_norm_apply {sk : CountableSkeleton H N} {x : CantorSpace}
    (Q : fiberSubspace sk x →L[ℂ] fiberSubspace sk x)
    (hQ_sa : star Q = Q) (hQ_idem : Q * Q = Q) (w : fiberSubspace sk x) :
    ‖Q w‖ ≤ ‖w‖ := by
  have hsq : ‖Q w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have h1 : (‖Q w‖ : ℂ) ^ 2 = ⟪Q w, Q w⟫_ℂ :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Q w)).symm
    have h2 : ⟪Q w, Q w⟫_ℂ = ⟪w, Q w⟫_ℂ := by
      calc ⟪Q w, Q w⟫_ℂ = ⟪w, ContinuousLinearMap.adjoint Q (Q w)⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_right Q w (Q w)).symm
        _ = ⟪w, (star Q * Q) w⟫_ℂ := rfl
        _ = ⟪w, Q w⟫_ℂ := by rw [hQ_sa, hQ_idem]
    have h3 : ‖Q w‖ ^ 2 ≤ ‖w‖ * ‖Q w‖ := by
      have hre : (‖Q w‖ : ℝ) ^ 2 = (⟪w, Q w⟫_ℂ).re := by
        have hc := congrArg Complex.re (h1.trans h2)
        simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using hc
      rw [hre]
      exact (Complex.re_le_norm ⟪w, Q w⟫_ℂ).trans (norm_inner_le_norm w (Q w))
    nlinarith [norm_nonneg (Q w), norm_nonneg w]
  exact le_of_sq_le_sq hsq (norm_nonneg w)

private lemma fiberCentral_gf {sk : CountableSkeleton H N} {x : CantorSpace}
    (Q : fiberSubspace sk x →L[ℂ] fiberSubspace sk x) (f g : ℕ →₀ ℂ) :
    gramForm (fun m n ↦ ⟪Q (fiberSpanVec sk x (Finsupp.single m 1)),
        fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ) f g =
      ⟪Q (fiberSpanVec sk x f), fiberSpanVec sk x g⟫_ℂ := by
  rw [gramForm_def]
  rw [fiberSpanVec_eq_sum f, fiberSpanVec_eq_sum g, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, inner_smul_left, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_right]
  simp only [starRingEnd_apply]; ring

private lemma fiberCentral_cond5 {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) (q : fiberAlg (sk := sk) x)
    (hQ_sa : star (q : fiberSubspace sk x →L[ℂ] fiberSubspace sk x) = q)
    (hQ_idem : (q : fiberSubspace sk x →L[ℂ] fiberSubspace sk x) * q = q)
    (hQ_norm : ‖(q : fiberSubspace sk x →L[ℂ] fiberSubspace sk x)‖ ≤ 1) :
    ∀ M r : ℕ, ∃ a : ℕ,
      (∀ f : ℕ →₀ ℚ × ℚ,
        (gramForm (fiberKernel sk x)
          ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))
          ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))).re ≤
          4 * (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
            (ratToComplexFinsupp f)).re) ∧
      (∀ m < M,
        (fiberKernel sk x (sk.actIdx a m) (sk.actIdx a m)).re -
          2 * (⟪(q : fiberSubspace sk x →L[ℂ] fiberSubspace sk x)
            (fiberSpanVec sk x (Finsupp.single (sk.actIdx a m) 1)),
            fiberSpanVec sk x (Finsupp.single m 1)⟫_ℂ).re +
          (⟪(q : fiberSubspace sk x →L[ℂ] fiberSubspace sk x)
            (fiberSpanVec sk x (Finsupp.single m 1)),
            fiberSpanVec sk x (Finsupp.single m 1)⟫_ℂ).re < (r + 1 : ℝ)⁻¹) := by
  intro M r
  let Q : fiberSubspace sk x →L[ℂ] fiberSubspace sk x := q.1
  let v : ℕ → fiberSubspace sk x := fun n ↦ fiberSpanVec sk x (Finsupp.single n 1)
  let S : StarSubalgebra ℂ (fiberSubspace sk x →L[ℂ] fiberSubspace sk x) :=
    StarAlgebra.adjoin ℂ (Set.range (fiberOp sk x hgood))
  have hQ_S : Q ∈
      (S : Set (fiberSubspace sk x →L[ℂ] fiberSubspace sk x)).centralizer.centralizer := by
    have hq' : Q ∈ VonNeumannAlgebra.adjoin (Set.range (fiberOp sk x hgood)) := by
      have hq_mem := Eq.mp (congrArg (Q ∈ ·) (fiberAlg_def (sk := sk) x)) q.2
      simp only [hgood, ↓reduceDIte] at hq_mem
      exact hq_mem
    rw [← adjoin_starAlgebraAdjoin] at hq'
    rw [← SetLike.mem_coe, coe_adjoin_of_star_subset (StarMemClass.star_coe_eq _).subset] at hq'
    exact hq'
  let D := Finset.sum (Finset.range M) (fun m ↦ ‖v m‖ ^ 2) + 1
  have hD_pos : 0 < D := by positivity
  let η := Real.sqrt ((r + 1 : ℝ)⁻¹ / D)
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  let qCLM := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
    (fiberSubspace sk x) (fiberSubspace sk x)
  have hcl : qCLM Q ∈ closure (qCLM '' ((S : Set _) ∩ Metric.closedBall 0 1)) := by
    rw [S.closure_image_toPointwiseConvergenceCLM_inter_closedBall]
    exact ⟨Q, ⟨hQ_S, by rw [Metric.mem_closedBall, dist_zero_right]; exact hQ_norm⟩, rfl⟩
  let U : Set (fiberSubspace sk x →Lₚₜ[ℂ] fiberSubspace sk x) :=
    ⋂ m : Fin M, {F | ‖F (v m.1) - Q (v m.1)‖ < η / 2}
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun m ↦
      isOpen_lt ((continuous_eval_const (v m.1)).sub continuous_const).norm continuous_const
  have hQU : qCLM Q ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq]
    intro m; change ‖Q (v m.1) - Q (v m.1)‖ < η / 2; simpa using half_pos hη_pos
  obtain ⟨_, hAU, A, ⟨hAS, hAball⟩, rfl⟩ := mem_closure_iff.mp hcl U hU_open hQU
  rw [Metric.mem_closedBall, dist_zero_right] at hAball
  let V : ℝ := ∑ m ∈ Finset.range M, ‖v m‖ + 1
  have hV_pos : 0 < V := by
    have hs : 0 ≤ ∑ m ∈ Finset.range M, ‖v m‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  let δ := min 1 ((η / 2) / V)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨a, ha⟩ := fiberOp_norm_approx_starSubalgebra hgood hAS hδ_pos
  refine ⟨a, fun f ↦ ?_, fun m hm ↦ ?_⟩
  · have ha_norm : ‖fiberOp sk x hgood a‖ ≤ 2 := by
      have h1 : ‖fiberOp sk x hgood a‖ ≤ ‖A‖ + ‖fiberOp sk x hgood a - A‖ :=
        norm_le_norm_add_norm_sub' _ _
      have h2 : ‖fiberOp sk x hgood a - A‖ ≤ 1 := ha.le.trans (min_le_left _ _)
      linarith
    have hact : (gramForm (fiberKernel sk x)
        ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))
        ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))).re =
        ‖fiberOp sk x hgood a (fiberSpanVec sk x (ratToComplexFinsupp f))‖ ^ 2 := by
      rw [fiberOp_apply_spanVec hgood a]
      change _ = ‖fiberSpanMap sk x ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))‖ ^ 2
      exact (norm_sq_fiberSpanMap hgood _).symm
    rw [hact]
    have hself : (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
        (ratToComplexFinsupp f)).re =
        ‖fiberSpanVec sk x (ratToComplexFinsupp f)‖ ^ 2 := by
      change _ = ‖fiberSpanMap sk x (ratToComplexFinsupp f)‖ ^ 2
      exact (norm_sq_fiberSpanMap hgood _).symm
    rw [hself]
    have hle := (fiberOp sk x hgood a).le_opNorm (fiberSpanVec sk x (ratToComplexFinsupp f))
    have hle2 : ‖fiberOp sk x hgood a (fiberSpanVec sk x (ratToComplexFinsupp f))‖ ≤
        2 * ‖fiberSpanVec sk x (ratToComplexFinsupp f)‖ :=
      hle.trans (mul_le_mul_of_nonneg_right ha_norm (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle2 2
    simpa [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq
  · have hA_m : ‖A (v m) - Q (v m)‖ < η / 2 := Set.mem_iInter.mp hAU ⟨m, hm⟩
    have ha_m : ‖fiberOp sk x hgood a (v m) - A (v m)‖ < η / 2 := by
      have hv_le : ‖v m‖ < V := by
        have h1 : ‖v m‖ ≤ ∑ k ∈ Finset.range M, ‖v k‖ :=
          Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hm)
        dsimp only [V]; linarith
      have hle := (fiberOp sk x hgood a - A).le_opNorm (v m)
      have hd : ‖fiberOp sk x hgood a - A‖ < (η / 2) / V := ha.trans_le (min_le_right _ _)
      calc ‖fiberOp sk x hgood a (v m) - A (v m)‖
          = ‖(fiberOp sk x hgood a - A) (v m)‖ := rfl
        _ ≤ ‖fiberOp sk x hgood a - A‖ * ‖v m‖ := hle
        _ ≤ ‖fiberOp sk x hgood a - A‖ * V :=
            mul_le_mul_of_nonneg_left hv_le.le (norm_nonneg _)
        _ < ((η / 2) / V) * V := mul_lt_mul_of_pos_right hd hV_pos
        _ = η / 2 := div_mul_cancel₀ _ hV_pos.ne'
    have hdist_m : ‖fiberOp sk x hgood a (v m) - Q (v m)‖ < η := by
      calc ‖fiberOp sk x hgood a (v m) - Q (v m)‖
          = ‖(fiberOp sk x hgood a (v m) - A (v m)) + (A (v m) - Q (v m))‖ := by
            congr 1; abel
        _ ≤ ‖fiberOp sk x hgood a (v m) - A (v m)‖ +
            ‖A (v m) - Q (v m)‖ := norm_add_le _ _
        _ < η / 2 + η / 2 := add_lt_add ha_m hA_m
        _ = η := add_halves η
    have hsq : ‖fiberOp sk x hgood a (v m) - Q (v m)‖ ^ 2 < (r + 1 : ℝ)⁻¹ := by
      have h1 : ‖fiberOp sk x hgood a (v m) - Q (v m)‖ ^ 2 < η ^ 2 :=
        pow_lt_pow_left₀ hdist_m (norm_nonneg _) two_ne_zero
      have hη2 : η ^ 2 = (r + 1 : ℝ)⁻¹ / D := Real.sq_sqrt (by positivity)
      have hD1 : 1 ≤ D := by
        dsimp only [D]
        linarith [Finset.sum_nonneg (s := Finset.range M)
          (f := fun k ↦ ‖v k‖ ^ 2) (fun _ _ ↦ sq_nonneg _)]
      have hdiv : (r + 1 : ℝ)⁻¹ / D ≤ (r + 1 : ℝ)⁻¹ := div_le_self (by positivity) hD1
      linarith
    have hnorm_id : ‖fiberOp sk x hgood a (v m) - Q (v m)‖ ^ 2 =
        (fiberKernel sk x (sk.actIdx a m) (sk.actIdx a m)).re -
          2 * (⟪Q (v (sk.actIdx a m)), v m⟫_ℂ).re + (⟪Q (v m), v m⟫_ℂ).re := by
      have heq_in :
          (‖fiberOp sk x hgood a (v m) - Q (v m)‖ ^ 2 : ℝ) =
            (⟪fiberOp sk x hgood a (v m) - Q (v m),
              fiberOp sk x hgood a (v m) - Q (v m)⟫_ℂ).re := by
        simpa using (inner_self_eq_norm_sq (𝕜 := ℂ)
          (fiberOp sk x hgood a (v m) - Q (v m))).symm
      rw [heq_in, inner_sub_left, inner_sub_right, inner_sub_right]
      have h11 : (⟪fiberOp sk x hgood a (v m), fiberOp sk x hgood a (v m)⟫_ℂ).re =
          (fiberKernel sk x (sk.actIdx a m) (sk.actIdx a m)).re := by
        dsimp only [v]
        rw [fiberOp_apply_single hgood a m, inner_fiberSpanVec_eq_kernel hgood]
      have h22 : (⟪Q (v m), Q (v m)⟫_ℂ).re = (⟪Q (v m), v m⟫_ℂ).re := by
        have hqq : ⟪Q (v m), Q (v m)⟫_ℂ = ⟪Q (v m), v m⟫_ℂ := by
          calc ⟪Q (v m), Q (v m)⟫_ℂ = ⟪v m, (star Q * Q) (v m)⟫_ℂ := by
                rw [← ContinuousLinearMap.adjoint_inner_right,
                  ← ContinuousLinearMap.star_eq_adjoint]; rfl
            _ = ⟪v m, Q (v m)⟫_ℂ := by rw [hQ_sa, hQ_idem]
            _ = ⟪Q (v m), v m⟫_ℂ := by
                rw [← ContinuousLinearMap.adjoint_inner_left,
                  ← ContinuousLinearMap.star_eq_adjoint, hQ_sa]
        rw [hqq]
      have h12 : (⟪fiberOp sk x hgood a (v m), Q (v m)⟫_ℂ).re =
          (⟪Q (v (sk.actIdx a m)), v m⟫_ℂ).re := by
        dsimp only [v]
        rw [fiberOp_apply_single hgood a m, ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint, hQ_sa]
      have h21 : (⟪Q (v m), fiberOp sk x hgood a (v m)⟫_ℂ).re =
          (⟪Q (v (sk.actIdx a m)), v m⟫_ℂ).re := by
        rw [← inner_conj_symm]
        have hc_eq : ⟪fiberOp sk x hgood a (v m), Q (v m)⟫_ℂ =
            ⟪Q (v (sk.actIdx a m)), v m⟫_ℂ := by
          dsimp only [v]
          rw [fiberOp_apply_single hgood a m, ← ContinuousLinearMap.adjoint_inner_left,
            ← ContinuousLinearMap.star_eq_adjoint, hQ_sa]
        rw [hc_eq, Complex.conj_re]
      simp only [Complex.sub_re, h11, h12, h21, h22]
      ring
    rw [← hnorm_id]
    exact hsq

end FiberCentralWitness

section

private lemma fiberCentral_one_sub_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Q : H →L[ℂ] H)
    (hQ_sa : star Q = Q) (hQ_idem : Q * Q = Q) (w : H) :
    ⟪(1 - Q) w, (1 - Q) w⟫_ℂ = ⟪w, w⟫_ℂ - ⟪Q w, w⟫_ℂ := by
  have h1 : (1 - Q) w = w - Q w := by simp
  have hqq : ⟪Q w, Q w⟫_ℂ = ⟪Q w, w⟫_ℂ := by
    calc ⟪Q w, Q w⟫_ℂ = ⟪w, (star Q * Q) w⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right,
            ← ContinuousLinearMap.star_eq_adjoint]
          rfl
      _ = ⟪w, Q w⟫_ℂ := by rw [hQ_sa, hQ_idem]
      _ = ⟪Q w, w⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            hQ_sa]
  have hwu : ⟪w, Q w⟫_ℂ = ⟪Q w, w⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hQ_sa]
  rw [h1, inner_sub_left, inner_sub_right, inner_sub_right, hqq, hwu]
  ring


end

section FiberCentralWitness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

private lemma fiberCentral_cond1 {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) (Q : fiberSubspace sk x →L[ℂ] fiberSubspace sk x)
    (hQ_norm_apply : ∀ w : fiberSubspace sk x, ‖Q w‖ ≤ ‖w‖) :
    ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm (fun m n ↦ ⟪Q (fiberSpanVec sk x (Finsupp.single m 1)),
          fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ)
          (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re := by
  intro f g
  rw [fiberCentral_gf Q]
  have hcs : ‖⟪Q (fiberSpanVec sk x (ratToComplexFinsupp f)),
      fiberSpanVec sk x (ratToComplexFinsupp g)⟫_ℂ‖ ≤
      ‖Q (fiberSpanVec sk x (ratToComplexFinsupp f))‖ *
        ‖fiberSpanVec sk x (ratToComplexFinsupp g)‖ :=
    norm_inner_le_norm _ _
  have hle : ‖Q (fiberSpanVec sk x (ratToComplexFinsupp f))‖ *
      ‖fiberSpanVec sk x (ratToComplexFinsupp g)‖ ≤
      ‖fiberSpanVec sk x (ratToComplexFinsupp f)‖ *
      ‖fiberSpanVec sk x (ratToComplexFinsupp g)‖ :=
    mul_le_mul_of_nonneg_right (hQ_norm_apply _) (norm_nonneg _)
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) (hcs.trans hle) 2).trans_eq (mul_pow _ _ 2)
  have hf_norm : ‖fiberSpanVec sk x (ratToComplexFinsupp f)‖ ^ 2 =
      (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
        (ratToComplexFinsupp f)).re := by
    change ‖fiberSpanMap sk x (ratToComplexFinsupp f)‖ ^ 2 = _
    exact norm_sq_fiberSpanMap hgood _
  have hg_norm : ‖fiberSpanVec sk x (ratToComplexFinsupp g)‖ ^ 2 =
      (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
        (ratToComplexFinsupp g)).re := by
    change ‖fiberSpanMap sk x (ratToComplexFinsupp g)‖ ^ 2 = _
    exact norm_sq_fiberSpanMap hgood _
  rwa [hf_norm, hg_norm] at hsq

private lemma fiberCentral_cond2 {sk : CountableSkeleton H N} {x : CantorSpace}
    (Q : fiberSubspace sk x →L[ℂ] fiberSubspace sk x) (hQ_sa : star Q = Q) (m n : ℕ) :
    ⟪Q (fiberSpanVec sk x (Finsupp.single m 1)),
        fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ =
      star ⟪Q (fiberSpanVec sk x (Finsupp.single n 1)),
        fiberSpanVec sk x (Finsupp.single m 1)⟫_ℂ := by
  have hadj : ⟪Q (fiberSpanVec sk x (Finsupp.single m 1)),
        fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ =
      ⟪fiberSpanVec sk x (Finsupp.single m 1),
        Q (fiberSpanVec sk x (Finsupp.single n 1))⟫_ℂ := by
    have h := (ContinuousLinearMap.adjoint_inner_right Q
      (fiberSpanVec sk x (Finsupp.single m 1))
      (fiberSpanVec sk x (Finsupp.single n 1))).symm
    rwa [← ContinuousLinearMap.star_eq_adjoint, hQ_sa] at h
  rw [hadj, ← inner_conj_symm]
  rfl

private lemma fiberCentral_cond3 {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) (q : fiberAlg (sk := sk) x)
    (hq_cent :
      (q : fiberSubspace sk x →L[ℂ] fiberSubspace sk x) ∈ (fiberAlg (sk := sk) x).center)
    (a m n : ℕ) :
    ⟪q.1 (fiberSpanVec sk x (Finsupp.single (sk.actIdx (sk.starIdx a) m) 1)),
        fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ =
      ⟪q.1 (fiberSpanVec sk x (Finsupp.single m 1)),
        fiberSpanVec sk x (Finsupp.single (sk.actIdx a n) 1)⟫_ℂ := by
  have ha_mem : fiberOp sk x hgood a ∈ fiberAlg (sk := sk) x := by
    rw [fiberAlg_def]
    simp only [hgood, ↓reduceDIte]
    exact subset_adjoin _ ⟨a, rfl⟩
  have hcomm_adj : q.1 * fiberOp sk x hgood (sk.starIdx a) =
      fiberOp sk x hgood (sk.starIdx a) * q.1 := by
    rw [← fiberOp_adjoint hgood a]
    exact ((mem_commutant_iff.mp (mem_center_iff.mp hq_cent).2) _ (star_mem ha_mem)).symm
  have hadj_a : ContinuousLinearMap.adjoint (fiberOp sk x hgood (sk.starIdx a)) =
      fiberOp sk x hgood a := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← fiberOp_adjoint hgood a, star_star]
  rw [← fiberOp_apply_single hgood (sk.starIdx a) m, ← fiberOp_apply_single hgood a n]
  have hcom_app : q.1 (fiberOp sk x hgood (sk.starIdx a)
        (fiberSpanVec sk x (Finsupp.single m 1))) =
      fiberOp sk x hgood (sk.starIdx a) (q.1 (fiberSpanVec sk x (Finsupp.single m 1))) :=
    congrArg (fun T : fiberSubspace sk x →L[ℂ] fiberSubspace sk x ↦
      T (fiberSpanVec sk x (Finsupp.single m 1))) hcomm_adj
  rw [hcom_app, ← ContinuousLinearMap.adjoint_inner_right, hadj_a]

private lemma fiberCentral_cond4 {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) (Q : fiberSubspace sk x →L[ℂ] fiberSubspace sk x)
    (hQ_sa : star Q = Q) (hQ_idem : Q * Q = Q) (m n r : ℕ) :
    ∃ K : ℕ, ∀ K' ≥ K,
      ‖(∑ k ∈ Finset.range K',
          star (gramForm (fun i j ↦ ⟪Q (fiberSpanVec sk x (Finsupp.single i 1)),
              fiberSpanVec sk x (Finsupp.single j 1)⟫_ℂ)
              (gramBasis (fiberKernel sk x) k) (Finsupp.single m 1)) *
          gramForm (fun i j ↦ ⟪Q (fiberSpanVec sk x (Finsupp.single i 1)),
              fiberSpanVec sk x (Finsupp.single j 1)⟫_ℂ)
              (gramBasis (fiberKernel sk x) k) (Finsupp.single n 1)) -
          ⟪Q (fiberSpanVec sk x (Finsupp.single m 1)),
            fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ‖ < (r + 1 : ℝ)⁻¹ := by
  have hparseval := parseval_fiberOrthoSeq hgood
    (Q (fiberSpanVec sk x (Finsupp.single m 1)))
    (Q (fiberSpanVec sk x (Finsupp.single n 1)))
  have hlim : ⟪Q (fiberSpanVec sk x (Finsupp.single m 1)),
        Q (fiberSpanVec sk x (Finsupp.single n 1))⟫_ℂ =
      ⟪Q (fiberSpanVec sk x (Finsupp.single m 1)),
        fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ := by
    have h1 := (ContinuousLinearMap.adjoint_inner_right Q
      (Q (fiberSpanVec sk x (Finsupp.single m 1)))
      (fiberSpanVec sk x (Finsupp.single n 1))).symm
    rw [← ContinuousLinearMap.star_eq_adjoint, hQ_sa] at h1
    have hQ2 : Q (Q (fiberSpanVec sk x (Finsupp.single m 1))) =
        Q (fiberSpanVec sk x (Finsupp.single m 1)) :=
      congrArg (fun T : fiberSubspace sk x →L[ℂ] fiberSubspace sk x ↦
        T (fiberSpanVec sk x (Finsupp.single m 1))) hQ_idem
    exact h1.symm.trans (by rw [hQ2])
  have hterm_eq : ∀ k : ℕ,
      ⟪Q (fiberSpanVec sk x (Finsupp.single m 1)), fiberOrthoSeq sk x k⟫_ℂ *
        ⟪fiberOrthoSeq sk x k, Q (fiberSpanVec sk x (Finsupp.single n 1))⟫_ℂ =
      star (gramForm (fun i j ↦ ⟪Q (fiberSpanVec sk x (Finsupp.single i 1)),
          fiberSpanVec sk x (Finsupp.single j 1)⟫_ℂ)
          (gramBasis (fiberKernel sk x) k) (Finsupp.single m 1)) *
        gramForm (fun i j ↦ ⟪Q (fiberSpanVec sk x (Finsupp.single i 1)),
          fiberSpanVec sk x (Finsupp.single j 1)⟫_ℂ)
          (gramBasis (fiberKernel sk x) k) (Finsupp.single n 1) := fun k ↦ by
    have hk1 : ⟪fiberOrthoSeq sk x k, Q (fiberSpanVec sk x (Finsupp.single n 1))⟫_ℂ =
        gramForm (fun i j ↦ ⟪Q (fiberSpanVec sk x (Finsupp.single i 1)),
            fiberSpanVec sk x (Finsupp.single j 1)⟫_ℂ)
          (gramBasis (fiberKernel sk x) k) (Finsupp.single n 1) := by
      rw [fiberCentral_gf Q, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, hQ_sa]
      rfl
    have hk2 : ⟪Q (fiberSpanVec sk x (Finsupp.single m 1)), fiberOrthoSeq sk x k⟫_ℂ =
        star (gramForm (fun i j ↦ ⟪Q (fiberSpanVec sk x (Finsupp.single i 1)),
            fiberSpanVec sk x (Finsupp.single j 1)⟫_ℂ)
          (gramBasis (fiberKernel sk x) k) (Finsupp.single m 1)) := by
      rw [← inner_conj_symm, fiberCentral_gf Q, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, hQ_sa]
      rfl
    rw [hk1, hk2]
  rw [hlim] at hparseval
  simp_rw [hterm_eq] at hparseval
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hparseval (r + 1 : ℝ)⁻¹ (by positivity)
  exact ⟨K, fun K' hK' ↦ by simpa [dist_eq_norm] using hK K' hK'⟩

lemma exists_isFiberCentralMatrix_of_not_isFactor {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) (hnot : ¬ (fiberAlg (sk := sk) x).IsFactor) :
    ∃ c : ℕ → ℕ → ℂ, IsFiberCentralMatrix sk x c := by
  obtain ⟨q, hq_proj, hq_cent, hq0, hq1⟩ :=
    exists_isStarProjection_center_of_not_isFactor hnot
  have hQ_sa : star (q : fiberSubspace sk x →L[ℂ] fiberSubspace sk x) = q :=
    congrArg Subtype.val hq_proj.isSelfAdjoint.star_eq
  have hQ_idem : (q : fiberSubspace sk x →L[ℂ] fiberSubspace sk x) * q = q :=
    congrArg Subtype.val hq_proj.isIdempotentElem.eq
  have hQ_norm_apply : ∀ w : fiberSubspace sk x, ‖q.1 w‖ ≤ ‖w‖ :=
    fiberCentral_norm_apply q.1 hQ_sa hQ_idem
  have hQ_norm : ‖(q : fiberSubspace sk x →L[ℂ] fiberSubspace sk x)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound q.1 zero_le_one fun w ↦ by simpa using hQ_norm_apply w
  refine ⟨fun m n ↦ ⟪q.1 (fiberSpanVec sk x (Finsupp.single m 1)),
    fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ,
    fiberCentral_cond1 hgood q.1 hQ_norm_apply,
    fiberCentral_cond2 q.1 hQ_sa,
    fiberCentral_cond3 hgood q hq_cent,
    fiberCentral_cond4 hgood q.1 hQ_sa hQ_idem,
    fiberCentral_cond5 hgood q hQ_sa hQ_idem hQ_norm, ?_, ?_⟩
  · by_contra hall0
    push Not at hall0
    have hQv : ∀ m : ℕ, q.1 (fiberSpanVec sk x (Finsupp.single m 1)) = 0 := fun m ↦ by
      rw [← inner_self_eq_zero (𝕜 := ℂ)]
      have h1 := ContinuousLinearMap.adjoint_inner_right q.1
        (q.1 (fiberSpanVec sk x (Finsupp.single m 1)))
        (fiberSpanVec sk x (Finsupp.single m 1))
      rw [← ContinuousLinearMap.star_eq_adjoint, hQ_sa] at h1
      have hQ2 : q.1 (q.1 (fiberSpanVec sk x (Finsupp.single m 1))) =
          q.1 (fiberSpanVec sk x (Finsupp.single m 1)) :=
        congrArg (fun T : fiberSubspace sk x →L[ℂ] fiberSubspace sk x ↦
          T (fiberSpanVec sk x (Finsupp.single m 1))) hQ_idem
      rw [h1, hQ2]
      exact hall0 m
    exact hq0 (Subtype.ext (fiberOp_ext_single fun m n ↦ by rw [hQv m]; simp))
  · by_contra halleq
    push Not at halleq
    have hQv : ∀ m : ℕ, (1 - q.1) (fiberSpanVec sk x (Finsupp.single m 1)) = 0 := fun m ↦ by
      rw [← inner_self_eq_zero (𝕜 := ℂ), fiberCentral_one_sub_norm_sq q.1 hQ_sa hQ_idem,
        inner_fiberSpanVec_eq_kernel hgood]
      exact sub_eq_zero.mpr (halleq m).symm
    have h1Q0 : (1 : fiberSubspace sk x →L[ℂ] fiberSubspace sk x) - q.1 = 0 :=
      fiberOp_ext_single fun m n ↦ by rw [hQv m]; simp
    exact hq1 (Subtype.ext (sub_eq_zero.mp h1Q0).symm)

end FiberCentralWitness

section CantorProjections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

lemma integral_indicator_fiberDensity_norm_le (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (_hE : MeasurableSet E) (u v : H) :
    ‖∫ x in E,
        fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) u v x ∂skMeasure sk‖ ≤
      ‖u‖ * ‖v‖ := by
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have hu := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u
  have hv := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v
  have hint := integrable_fiberDensity sk.z sk.hz_proj sk.hz_comm hu hv
  rw [skMeasure_def]
  calc ‖∫ x in E,
          fiberDensity sk.z sk.hz_proj sk.hz_comm (domMeasure sk.z sk.hz_proj sk.hz_comm) u v x
            ∂domMeasure sk.z sk.hz_proj sk.hz_comm‖
      ≤ ∫ x in E,
          ‖fiberDensity sk.z sk.hz_proj sk.hz_comm
            (domMeasure sk.z sk.hz_proj sk.hz_comm) u v x‖
            ∂domMeasure sk.z sk.hz_proj sk.hz_comm :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x,
          ‖fiberDensity sk.z sk.hz_proj sk.hz_comm
            (domMeasure sk.z sk.hz_proj sk.hz_comm) u v x‖
            ∂domMeasure sk.z sk.hz_proj sk.hz_comm :=
        setIntegral_le_integral hint.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
    _ ≤ ‖u‖ * ‖v‖ := integral_norm_fiberDensity_le sk.z sk.hz_proj sk.hz_comm hu hv

/-- Bounded linear functional integrating `fiberDensity` over a measurable set `E`. -/
noncomputable def cantorProjVecFun (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E) (u : H) : StrongDual ℂ H :=
  let φ : H →ₗ[ℂ] ℂ :=
    { toFun := fun v ↦
        ∫ x in E, fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) u v x ∂skMeasure sk
      map_add' := fun v₁ v₂ ↦ by
        rw [skMeasure_def]
        have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) :=
          isFiniteMeasure_skMeasure sk
        have hu := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u
        have hv1 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v₁
        have hv2 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v₂
        have hae := fiberDensity_add_right sk.z sk.hz_proj sk.hz_comm hu hv1 hv2
        rw [setIntegral_congr_ae hE (hae.mono fun _ hx _ ↦ hx),
          integral_add (integrable_fiberDensity sk.z sk.hz_proj sk.hz_comm hu hv1).integrableOn
            (integrable_fiberDensity sk.z sk.hz_proj sk.hz_comm hu hv2).integrableOn]
      map_smul' := fun c v ↦ by
        rw [skMeasure_def]
        have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) :=
          isFiniteMeasure_skMeasure sk
        have hu := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u
        have hv := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v
        have hae := fiberDensity_smul_right sk.z sk.hz_proj sk.hz_comm c hu hv
        rw [setIntegral_congr_ae hE (hae.mono fun _ hx _ ↦ hx), integral_const_mul]
        rfl }
  φ.mkContinuous ‖u‖ fun v ↦ integral_indicator_fiberDensity_norm_le sk hE u v

/-- Central spectral projection in `N` supported on a measurable subset `E ⊆ CantorSpace`. -/
noncomputable def cantorProj (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E) : H →L[ℂ] H :=
  let L : H →ₗ[ℂ] H :=
    { toFun := fun u ↦ (InnerProductSpace.toDual ℂ H).symm (cantorProjVecFun sk hE u)
      map_add' := fun u₁ u₂ ↦ by
        apply (InnerProductSpace.toDual ℂ H).injective
        ext v
        simp only [LinearIsometryEquiv.apply_symm_apply, map_add, add_apply]
        change ∫ x in E,
            fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (u₁ + u₂) v x
              ∂skMeasure sk =
          (∫ x in E,
            fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) u₁ v x ∂skMeasure sk) +
          (∫ x in E,
            fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) u₂ v x ∂skMeasure sk)
        rw [skMeasure_def]
        have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) :=
          isFiniteMeasure_skMeasure sk
        have hu1 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u₁
        have hu2 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u₂
        have hv := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v
        have hae := fiberDensity_add_left sk.z sk.hz_proj sk.hz_comm hu1 hu2 hv
        rw [setIntegral_congr_ae hE (hae.mono fun _ hx _ ↦ hx),
          integral_add (integrable_fiberDensity sk.z sk.hz_proj sk.hz_comm hu1 hv).integrableOn
            (integrable_fiberDensity sk.z sk.hz_proj sk.hz_comm hu2 hv).integrableOn]
      map_smul' := fun c u ↦ by
        apply (InnerProductSpace.toDual ℂ H).injective
        ext v
        simp only [LinearIsometryEquiv.apply_symm_apply, RingHom.id_apply]
        have hsymm : (InnerProductSpace.toDual ℂ H)
            (c • (InnerProductSpace.toDual ℂ H).symm (cantorProjVecFun sk hE u)) v =
            star c * (cantorProjVecFun sk hE u) v := by
          change ⟪c • (InnerProductSpace.toDual ℂ H).symm
            (cantorProjVecFun sk hE u), v⟫_ℂ = _
          rw [inner_smul_left, InnerProductSpace.toDual_symm_apply]
          rfl
        rw [hsymm]
        change ∫ x in E,
            fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (c • u) v x ∂skMeasure sk =
          star c * ∫ x in E,
            fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) u v x ∂skMeasure sk
        rw [skMeasure_def]
        have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) :=
          isFiniteMeasure_skMeasure sk
        have hu := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u
        have hv := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v
        have hae := fiberDensity_smul_left sk.z sk.hz_proj sk.hz_comm c hu hv
        rw [setIntegral_congr_ae hE (hae.mono fun _ hx _ ↦ hx), integral_const_mul] }
  L.mkContinuous 1 fun u ↦ by
    rw [one_mul]
    change ‖(InnerProductSpace.toDual ℂ H).symm (cantorProjVecFun sk hE u)‖ ≤ ‖u‖
    rw [LinearIsometryEquiv.norm_map]
    dsimp only [cantorProjVecFun]
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg u) _

lemma inner_cantorProj_eq (sk : CountableSkeleton H N) {E : Set CantorSpace}
    (hE : MeasurableSet E) (u v : H) :
    ⟪cantorProj sk hE u, v⟫_ℂ =
      ∫ x in E, fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) u v x ∂skMeasure sk := by
  change ⟪(InnerProductSpace.toDual ℂ H).symm (cantorProjVecFun sk hE u), v⟫_ℂ = _
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

lemma cantorProj_congr (sk : CountableSkeleton H N) {A B : Set CantorSpace}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A = B) :
    cantorProj sk hA = cantorProj sk hB := by
  subst hAB; rfl

lemma norm_cantorProj_le (sk : CountableSkeleton H N) {E : Set CantorSpace}
    (hE : MeasurableSet E) :
    ‖cantorProj sk hE‖ ≤ 1 := by
  dsimp only [cantorProj]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma cantorProj_star (sk : CountableSkeleton H N) {E : Set CantorSpace}
    (hE : MeasurableSet E) :
    star (cantorProj sk hE) = cantorProj sk hE := by
  ext u
  refine ext_inner_right ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    inner_cantorProj_eq sk hE, ← inner_conj_symm, inner_cantorProj_eq sk hE]
  rw [skMeasure_def]
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have hu := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u
  have hv := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v
  have hae := fiberDensity_conj sk.z sk.hz_proj sk.hz_comm hu hv
  rw [setIntegral_congr_ae hE (hae.mono fun _ hx _ ↦ hx)]
  have hcomp := ContinuousLinearMap.integral_comp_comm (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    ((integrable_fiberDensity sk.z sk.hz_proj sk.hz_comm hv hu).integrableOn (s := E))
  simpa [Complex.conjCLE_apply] using hcomp.symm

lemma cantorProj_comm_of_comm_z (sk : CountableSkeleton H N) {E : Set CantorSpace}
    (hE : MeasurableSet E) (a : H →L[ℂ] H) (ha : ∀ n, a * sk.z n = sk.z n * a) :
    a * cantorProj sk hE = cantorProj sk hE * a := by
  ext u
  refine ext_inner_right ℂ fun v ↦ ?_
  change ⟪a (cantorProj sk hE u), v⟫_ℂ = ⟪cantorProj sk hE (a u), v⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right, inner_cantorProj_eq sk hE,
    inner_cantorProj_eq sk hE]
  rw [skMeasure_def]
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have hu := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u
  have hv := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v
  have hae := fiberDensity_comm_op sk.z sk.hz_proj sk.hz_comm hu hv a ha
  exact (setIntegral_congr_ae hE (hae.mono fun _ hx _ ↦ hx)).symm

lemma cantorProj_mem (sk : CountableSkeleton H N) {E : Set CantorSpace}
    (hE : MeasurableSet E) :
    cantorProj sk hE ∈ N := by
  rw [← SetLike.mem_coe, ← N.centralizer_centralizer]
  intro y hy
  refine cantorProj_comm_of_comm_z sk hE y fun n ↦ ?_
  exact (hy (sk.z n) (sk.hz_mem n)).symm

lemma cantorProj_comm_N (sk : CountableSkeleton H N) {E : Set CantorSpace}
    (hE : MeasurableSet E) {a : H →L[ℂ] H} (ha : a ∈ N) :
    cantorProj sk hE * a = a * cantorProj sk hE :=
  (cantorProj_comm_of_comm_z sk hE a fun n ↦ (sk.hz_cent n a ha).symm).symm

lemma fiberDensity_cylProj (sk : CountableSkeleton H N) (u v : H) :
    ∀ (m : ℕ) (b : Fin m → Bool),
      fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (cylProj sk.z m b u) v =ᵐ[
          skMeasure sk] fun x ↦ Set.indicator (cantorCyl m b) (fun _ ↦ (1 : ℂ)) x *
            fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) u v x := by
  rw [skMeasure_def]
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  intro m
  induction m with
  | zero =>
      intro b
      rw [cylProj_zero]
      have huniv : cantorCyl 0 b = Set.univ := cantorCyl_zero b
      filter_upwards with x
      simp [huniv]
  | succ m ih =>
      intro b
      have hsplit : cylProj sk.z (m + 1) b u =
          (if b (Fin.last m) then sk.z m else 1 - sk.z m)
            (cylProj sk.z m (Fin.init b) u) := by
        change (cylProj sk.z m (Fin.init b) *
          (if b (Fin.last m) then sk.z m else 1 - sk.z m)) u = _
        have hcomm : cylProj sk.z m (Fin.init b) *
            (if b (Fin.last m) then sk.z m else 1 - sk.z m) =
            (if b (Fin.last m) then sk.z m else 1 - sk.z m) *
              cylProj sk.z m (Fin.init b) := by
          have hc :=
            (cylProj_comm_op sk.z (sk.z m) (fun k ↦ (sk.hz_comm k m).symm) m (Fin.init b)).symm
          cases hbm : b (Fin.last m) <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · rw [mul_sub, mul_one, sub_mul, one_mul, hc]
          · exact hc
        rw [hcomm]; rfl
      rw [hsplit]
      have hw_ac :
          cantorMeasure sk.z sk.hz_proj sk.hz_comm (cylProj sk.z m (Fin.init b) u) ≪
            domMeasure sk.z sk.hz_proj sk.hz_comm :=
        cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm _
      have hv_ac :
          cantorMeasure sk.z sk.hz_proj sk.hz_comm v ≪ domMeasure sk.z sk.hz_proj sk.hz_comm :=
        cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v
      have hbit := fiberDensity_cyl_bit sk.z sk.hz_proj sk.hz_comm
        (cylProj sk.z m (Fin.init b) u) v hw_ac hv_ac m
      have hcyl_eq : cantorCyl (m + 1) b =
          cantorCyl m (Fin.init b) ∩ {x : CantorSpace | x m = b (Fin.last m)} := by
        ext x
        simp only [mem_cantorCyl, Set.mem_inter_iff]
        constructor
        · intro hx
          exact ⟨fun j ↦ hx j.castSucc, hx (Fin.last m)⟩
        · rintro ⟨h1, h2⟩ i
          refine Fin.lastCases h2 (fun j ↦ h1 j) i
      cases hbm : b (Fin.last m)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hsub : (1 - sk.z m) (cylProj sk.z m (Fin.init b) u) =
            cylProj sk.z m (Fin.init b) u + -(sk.z m (cylProj sk.z m (Fin.init b) u)) := by
          simp [sub_eq_add_neg]
        rw [hsub]
        have hz_ac : cantorMeasure sk.z sk.hz_proj sk.hz_comm
            (sk.z m (cylProj sk.z m (Fin.init b) u)) ≪ domMeasure sk.z sk.hz_proj sk.hz_comm :=
          cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm _
        have hnz_ac : cantorMeasure sk.z sk.hz_proj sk.hz_comm
            (-(sk.z m (cylProj sk.z m (Fin.init b) u))) ≪
              domMeasure sk.z sk.hz_proj sk.hz_comm := by
          simpa using cantorMeasure_ac_smul sk.z sk.hz_proj sk.hz_comm (-1 : ℂ) hz_ac
        filter_upwards [fiberDensity_add_left sk.z sk.hz_proj sk.hz_comm hw_ac hnz_ac hv_ac,
          fiberDensity_smul_left sk.z sk.hz_proj sk.hz_comm (-1 : ℂ) hz_ac hv_ac,
          hbit, ih (Fin.init b)] with x hadd hsmul hb hprev
        have hneg_s : (-1 : ℂ) • sk.z m (cylProj sk.z m (Fin.init b) u) =
            -(sk.z m (cylProj sk.z m (Fin.init b) u)) := by simp
        rw [hneg_s] at hsmul
        rw [hadd, hsmul, hb, hprev, hcyl_eq]
        cases hxm : x m <;> by_cases hx0 : x ∈ cantorCyl m (Fin.init b) <;>
          simp [hbm, hxm, hx0]
      · simp only [↓reduceIte]
        filter_upwards [hbit, ih (Fin.init b)] with x hb hprev
        rw [hb, hprev, hcyl_eq]
        cases hxm : x m <;> by_cases hx0 : x ∈ cantorCyl m (Fin.init b) <;>
          simp [hbm, hxm, hx0]

lemma fiberDensity_cantorProj_left (sk : CountableSkeleton H N) {E : Set CantorSpace}
    (hE : MeasurableSet E) (u v : H) :
    fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (cantorProj sk hE u) v =ᵐ[
        skMeasure sk] fun x ↦ Set.indicator E (fun _ ↦ (1 : ℂ)) x *
          fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) u v x := by
  rw [skMeasure_def]
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have hpu := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (cantorProj sk hE u)
  have hu := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u
  have hv := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v
  have hint_rhs : Integrable
      (fun x ↦ Set.indicator E (fun _ ↦ (1 : ℂ)) x *
        fiberDensity sk.z sk.hz_proj sk.hz_comm (domMeasure sk.z sk.hz_proj sk.hz_comm) u v x)
      (domMeasure sk.z sk.hz_proj sk.hz_comm) := by
    have hE_ind : Measurable (fun x : CantorSpace ↦ Set.indicator E (fun _ ↦ (1 : ℂ)) x) :=
      measurable_const.indicator hE
    exact (integrable_fiberDensity sk.z sk.hz_proj sk.hz_comm hu hv).bdd_mul (c := 1)
      (hE_ind.aestronglyMeasurable (μ := domMeasure sk.z sk.hz_proj sk.hz_comm))
      (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ E <;> simp [hx])
  refine ae_eq_of_forall_cantorCyl_setIntegral_eq
    (integrable_fiberDensity sk.z sk.hz_proj sk.hz_comm hpu hv) hint_rhs fun m b ↦ ?_
  rw [setIntegral_fiberDensity_cyl sk.z sk.hz_proj sk.hz_comm hpu hv m b]
  have hcomm_cyl : ∀ n, cylProj sk.z m b * sk.z n = sk.z n * cylProj sk.z m b := fun n ↦
    (cylProj_comm_op sk.z (sk.z n) (fun k ↦ (sk.hz_comm k n).symm) m b).symm
  have hcomm_cp := cantorProj_comm_of_comm_z sk hE (cylProj sk.z m b) hcomm_cyl
  have h1 : ⟪cylProj sk.z m b (cantorProj sk hE u), cylProj sk.z m b v⟫_ℂ =
      ⟪cantorProj sk hE (cylProj sk.z m b u), cylProj sk.z m b v⟫_ℂ := by
    change ⟪(cylProj sk.z m b * cantorProj sk hE) u, _⟫_ℂ = _
    rw [hcomm_cp]; rfl
  rw [h1, inner_cantorProj_eq sk hE]
  rw [skMeasure_def]
  have hc_ac :
      cantorMeasure sk.z sk.hz_proj sk.hz_comm (cylProj sk.z m b u) ≪
        domMeasure sk.z sk.hz_proj sk.hz_comm :=
    cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm _
  have hvc_ac :
      cantorMeasure sk.z sk.hz_proj sk.hz_comm (cylProj sk.z m b v) ≪
        domMeasure sk.z sk.hz_proj sk.hz_comm :=
    cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm _
  have hsym1 := fiberDensity_conj sk.z sk.hz_proj sk.hz_comm hc_ac hvc_ac
  have hcyl_v : fiberDensity sk.z sk.hz_proj sk.hz_comm (domMeasure sk.z sk.hz_proj sk.hz_comm)
      (cylProj sk.z m b v) (cylProj sk.z m b u) =ᵐ[domMeasure sk.z sk.hz_proj sk.hz_comm]
      fun x ↦ Set.indicator (cantorCyl m b) (fun _ ↦ (1 : ℂ)) x *
        fiberDensity sk.z sk.hz_proj sk.hz_comm (domMeasure sk.z sk.hz_proj sk.hz_comm)
          v (cylProj sk.z m b u) x :=
    fiberDensity_cylProj sk v (cylProj sk.z m b u) m b
  have hsym2 := fiberDensity_conj sk.z sk.hz_proj sk.hz_comm hc_ac hv
  have hcyl_u : fiberDensity sk.z sk.hz_proj sk.hz_comm (domMeasure sk.z sk.hz_proj sk.hz_comm)
      (cylProj sk.z m b u) v =ᵐ[domMeasure sk.z sk.hz_proj sk.hz_comm]
      fun x ↦ Set.indicator (cantorCyl m b) (fun _ ↦ (1 : ℂ)) x *
        fiberDensity sk.z sk.hz_proj sk.hz_comm (domMeasure sk.z sk.hz_proj sk.hz_comm) u v x :=
    fiberDensity_cylProj sk u v m b
  have hae_integrand :
      (fun x ↦ fiberDensity sk.z sk.hz_proj sk.hz_comm (domMeasure sk.z sk.hz_proj sk.hz_comm)
        (cylProj sk.z m b u) (cylProj sk.z m b v) x) =ᵐ[domMeasure sk.z sk.hz_proj sk.hz_comm]
      fun x ↦ Set.indicator (cantorCyl m b) (fun _ ↦ (1 : ℂ)) x *
        fiberDensity sk.z sk.hz_proj sk.hz_comm (domMeasure sk.z sk.hz_proj sk.hz_comm) u v x := by
    filter_upwards [hsym1, hcyl_v, hsym2, hcyl_u] with x h1 h2 h3 h4
    rw [h1, h2]
    by_cases hx : x ∈ cantorCyl m b
    · simp [hx, h3.symm.trans h4]
    · simp [hx]
  rw [setIntegral_congr_ae hE (hae_integrand.mono fun _ hx _ ↦ hx)]
  rw [← integral_indicator hE, ← integral_indicator (isClopen_cantorCyl m b).2.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hxE : x ∈ E <;> by_cases hxC : x ∈ cantorCyl m b <;> simp [hxE, hxC]

lemma cantorProj_mul (sk : CountableSkeleton H N) {A B : Set CantorSpace}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    cantorProj sk hA * cantorProj sk hB = cantorProj sk (hA.inter hB) := by
  ext u
  refine ext_inner_right ℂ fun v ↦ ?_
  change ⟪cantorProj sk hA (cantorProj sk hB u), v⟫_ℂ =
    ⟪cantorProj sk (hA.inter hB) u, v⟫_ℂ
  rw [inner_cantorProj_eq sk hA, inner_cantorProj_eq sk (hA.inter hB)]
  rw [skMeasure_def]
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have hae : fiberDensity sk.z sk.hz_proj sk.hz_comm (domMeasure sk.z sk.hz_proj sk.hz_comm)
      (cantorProj sk hB u) v =ᵐ[domMeasure sk.z sk.hz_proj sk.hz_comm]
      fun x ↦ Set.indicator B (fun _ ↦ (1 : ℂ)) x *
        fiberDensity sk.z sk.hz_proj sk.hz_comm (domMeasure sk.z sk.hz_proj sk.hz_comm) u v x :=
    fiberDensity_cantorProj_left sk hB u v
  rw [setIntegral_congr_ae hA (hae.mono fun _ hx _ ↦ hx)]
  rw [← integral_indicator hA, ← integral_indicator (hA.inter hB)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]

lemma cantorProj_isStarProjection (sk : CountableSkeleton H N) {E : Set CantorSpace}
    (hE : MeasurableSet E) : IsStarProjection (cantorProj sk hE) :=
  ⟨by rw [IsIdempotentElem, cantorProj_mul sk hE hE,
     cantorProj_congr sk (hE.inter hE) hE (Set.inter_self E)],
   cantorProj_star sk hE⟩

lemma norm_sq_cantorProj (sk : CountableSkeleton H N) {E : Set CantorSpace}
    (hE : MeasurableSet E) (u : H) :
    ‖cantorProj sk hE u‖ ^ 2 =
      ∫ x in E,
        cantorRealDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) u x ∂skMeasure sk := by
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have hu := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u
  have h1 : ((‖cantorProj sk hE u‖ ^ 2 : ℝ) : ℂ) =
      ⟪cantorProj sk hE u, cantorProj sk hE u⟫_ℂ := by
    simp
  have h2 : ⟪cantorProj sk hE u, cantorProj sk hE u⟫_ℂ = ⟪cantorProj sk hE u, u⟫_ℂ := by
    calc ⟪cantorProj sk hE u, cantorProj sk hE u⟫_ℂ
        = ⟪u, (star (cantorProj sk hE) * cantorProj sk hE) u⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
          rfl
      _ = ⟪u, cantorProj sk hE u⟫_ℂ := by
          rw [cantorProj_star sk hE, cantorProj_mul sk hE hE,
            cantorProj_congr sk (hE.inter hE) hE (Set.inter_self E)]
      _ = ⟪cantorProj sk hE u, u⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            cantorProj_star sk hE]
  have h3 : ⟪cantorProj sk hE u, u⟫_ℂ =
      ((∫ x in E,
        cantorRealDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) u x ∂skMeasure sk : ℝ) :
        ℂ) := by
    rw [inner_cantorProj_eq sk hE]
    rw [skMeasure_def]
    have hae := fiberDensity_self_eq sk.z sk.hz_proj sk.hz_comm hu
    rw [setIntegral_congr_ae hE (hae.mono fun _ hx _ ↦ hx), integral_complex_ofReal]
  exact Complex.ofReal_inj.mp (h1.trans (h2.trans h3))

end CantorProjections

end VonNeumannAlgebra
