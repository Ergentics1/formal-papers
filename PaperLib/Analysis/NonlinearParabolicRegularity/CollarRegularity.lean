module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CollarBoundaryBounds

import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Global Collar Regularity for Smooth Compatible Quasilinear Parabolic Solutions

This module glues the local interior and boundary-chart regularity estimates from
`CollarInteriorBounds` and `CollarBoundaryBounds` over the compact collar closure
`K = closure U'_collar ∩ closure Q ⊆ U_collar` via finite subcovers and the Lebesgue number lemma.

## Main declarations

* `TauCeti.PDE.lsu_quasilinear_boundary_regularity_proof`: horizon-independent parabolic `C^{2,β}`
  and all-order `iteratedFDeriv` bounds on `(U'_collar ∩ closure Q) × [0, T]` for smooth compatible
  quasilinear collar solutions.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology
open scoped ContDiff

variable {n : ℕ}

section CollarGluing

private lemma holder_downgrade_of_bound {β β' B d x : ℝ}
    (hβ0 : 0 < β) (hβ_le : β ≤ β') (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hx_hol : x ≤ B * d ^ β') (hx_abs : x ≤ 2 * B) :
    x ≤ (2 * B) * d ^ β := by
  by_cases hd1 : d ≤ 1
  · rcases eq_or_lt_of_le hd with rfl | hd_pos
    · have hβ'_ne : β' ≠ 0 := (hβ0.trans_le hβ_le).ne'
      rw [Real.zero_rpow hβ'_ne, mul_zero] at hx_hol
      rw [Real.zero_rpow hβ0.ne', mul_zero]
      exact hx_hol
    · have hpow : d ^ β' ≤ d ^ β := Real.rpow_le_rpow_of_exponent_ge hd_pos hd1 hβ_le
      have hpow_nn : 0 ≤ d ^ β := Real.rpow_nonneg hd β
      calc x ≤ B * d ^ β' := hx_hol
        _ ≤ B * d ^ β := mul_le_mul_of_nonneg_left hpow hB
        _ ≤ (2 * B) * d ^ β := mul_le_mul_of_nonneg_right (by linarith) hpow_nn
  · push Not at hd1
    have h1 : (1 : ℝ) ≤ d ^ β := Real.one_le_rpow hd1.le hβ0.le
    calc x ≤ 2 * B := hx_abs
      _ = (2 * B) * 1 := (mul_one _).symm
      _ ≤ (2 * B) * d ^ β := mul_le_mul_of_nonneg_left h1 (by linarith)

private lemma holder_large_of_bound {β ρ B d x : ℝ}
    (hβ0 : 0 < β) (hρ : 0 < ρ) (hB : 0 ≤ B) (hρd : ρ ≤ d) (hx_abs : x ≤ 2 * B) :
    x ≤ (2 * B / ρ ^ β) * d ^ β := by
  have hρp : 0 < ρ ^ β := Real.rpow_pos_of_pos hρ β
  have hpow : ρ ^ β ≤ d ^ β := Real.rpow_le_rpow hρ.le hρd hβ0.le
  calc x ≤ 2 * B := hx_abs
    _ = (2 * B / ρ ^ β) * ρ ^ β := (div_mul_cancel₀ (2 * B) hρp.ne').symm
    _ ≤ (2 * B / ρ ^ β) * d ^ β := mul_le_mul_of_nonneg_left hpow (div_nonneg (by linarith) hρp.le)

private lemma sub_le_of_max_time {t₁ t₂ R : ℝ} (habs : |t₁ - t₂| ≤ R) :
    max t₁ t₂ - R ≤ t₁ ∧ t₁ ≤ max t₁ t₂ ∧ max t₁ t₂ - R ≤ t₂ ∧ t₂ ≤ max t₁ t₂ := by
  have h1 : t₁ - t₂ ≤ R := (le_abs_self _).trans habs
  have h2 : t₂ - t₁ ≤ R := by
    have := neg_le_abs (t₁ - t₂)
    linarith
  rcases le_total t₁ t₂ with h | h
  · rw [max_eq_right h]; exact ⟨by linarith, h, by linarith [abs_nonneg (t₁ - t₂)], le_rfl⟩
  · rw [max_eq_left h]; exact ⟨by linarith [abs_nonneg (t₁ - t₂)], le_rfl, by linarith, h⟩

private lemma collar_c2beta_gluing
    {Q U_collar U'_collar : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {lam₀ Lam₀ M₁ : ℝ}
    (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q) (hU : IsOpen U_collar)
    (hsub : closure U'_collar ∩ closure Q ⊆ U_collar)
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (ha_symm : ∀ x z p, (a x z p).IsSymm)
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b_ql q.1 q.2.1 q.2.2))
    (hg_sm : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ g x)
    (hu₀_sm : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ u₀ x)
    (hcompat : SatisfiesNonlinearParabolicCompatibility Q U_collar
      (fun x z p r ↦ (∑ i, ∑ j, a x z p i j * r i j) + b_ql x z p) g u₀)
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₁ : 0 ≤ M₁)
    (hpar₀ : ∀ x ∈ U_collar ∩ closure Q,
      IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u₀ x) (gradient u₀ x))) :
    ∃ β C₂ : ℝ, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧
      ∀ T > 0, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        (∀ z ∈ (U_collar ∩ closure Q) ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ U_collar ∩ Q, ∀ t ∈ Ioc 0 T, deriv (u x) t = qlOp a b_ql u x t) →
        (∀ x ∈ U_collar ∩ closure Q, u x 0 = u₀ x) →
        (∀ x ∈ U_collar ∩ frontier Q, ∀ t ∈ Icc 0 T, u x t = g x) →
        (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
          IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u x t) (gradient (fun y ↦ u y t) x))) →
        (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
          |u x t| + ‖gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| ≤ M₁) →
        MemParabolicHolderC2Beta β C₂ ((U'_collar ∩ closure Q) ×ˢ Icc 0 T) u := by
  have hQ_open : IsOpen Q := (isSmoothBoundedDomain_iff.mp hQ).1
  have hQ_bdd : Bornology.IsBounded Q := (isSmoothBoundedDomain_iff.mp hQ).2.1
  let K_comp : Set (EuclideanSpace ℝ (Fin n)) := closure U'_collar ∩ closure Q
  have hK_comp : IsCompact K_comp :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_closure.inter isClosed_closure)
      (hQ_bdd.closure.subset inter_subset_right)
  by_cases hKne : K_comp.Nonempty
  · have hloc : ∀ p : K_comp, ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (r β C₂ : ℝ),
        IsOpen W ∧ p.1 ∈ W ∧ 0 < r ∧ 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧
        ∀ T > 0, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
          (∀ z ∈ (U_collar ∩ closure Q) ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
          (∀ x ∈ U_collar ∩ Q, ∀ t ∈ Ioc 0 T, deriv (u x) t = qlOp a b_ql u x t) →
          (∀ x ∈ U_collar ∩ closure Q, u x 0 = u₀ x) →
          (∀ x ∈ U_collar ∩ frontier Q, ∀ t ∈ Icc 0 T, u x t = g x) →
          (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
            IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u x t) (gradient (fun y ↦ u y t) x))) →
          (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
            |u x t| + ‖gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| ≤ M₁) →
          ∀ t₀ ∈ Icc 0 T,
            MemParabolicHolderC2Beta β C₂
              ((W ∩ closure Q) ×ˢ (Icc 0 T ∩ Icc (t₀ - r ^ 2) t₀)) u := by
      intro p
      by_cases hpQ : p.1 ∈ Q
      · obtain ⟨W, r, β, C₂, hWo, hpW, hr, hβ0, hβ1, hC, hbd⟩ :=
          exists_interior_point_c2beta_bound hn hQ_open hU ha_sm ha_symm hb_sm hu₀_sm
            hlam hLam hM₁ hpar₀ ⟨hsub p.2, hpQ⟩
        exact ⟨W, r, β, C₂, hWo, hpW, hr, hβ0, hβ1, hC,
          fun T hT u h1 h2 h3 _ h5 h6 t₀ ht₀ ↦ hbd T hT u h1 h2 h3 h5 h6 t₀ ht₀⟩
      · have hp_fr : p.1 ∈ frontier Q := ⟨p.2.2, by rwa [hQ_open.interior_eq]⟩
        exact exists_boundary_point_c2beta_bound hn hQ hU ha_sm ha_symm hb_sm hg_sm hu₀_sm
          hcompat hlam hLam hM₁ hpar₀ ⟨hsub p.2, hp_fr⟩
    choose W r_loc β_loc C_loc hW_open hp_W hr_loc hβ_pos hβ_lt hC_nn hbd_loc using hloc
    obtain ⟨s, hs_cov⟩ := hK_comp.elim_finite_subcover W hW_open fun x hx ↦
      mem_iUnion.mpr ⟨⟨x, hx⟩, hp_W ⟨x, hx⟩⟩
    have hs_ne : s.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hKne
      obtain ⟨p, hp_s, _⟩ := mem_iUnion₂.mp (hs_cov hx₀)
      exact ⟨p, hp_s⟩
    let β : ℝ := s.inf' hs_ne β_loc
    let r_min : ℝ := s.inf' hs_ne r_loc
    let B : ℝ := s.sup' hs_ne C_loc
    have hβ_gt0 : 0 < β := (Finset.lt_inf'_iff hs_ne).mpr fun p _ ↦ hβ_pos p
    have hβ_le : ∀ p ∈ s, β ≤ β_loc p := fun p hp ↦ Finset.inf'_le β_loc hp
    have hβ_lt1 : β < 1 := by
      obtain ⟨p₀, hp₀⟩ := hs_ne
      exact (hβ_le p₀ hp₀).trans_lt (hβ_lt p₀)
    have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff hs_ne).mpr fun p _ ↦ hr_loc p
    have hr_min_le : ∀ p ∈ s, r_min ≤ r_loc p := fun p hp ↦ Finset.inf'_le r_loc hp
    have hB_nn : 0 ≤ B := by
      obtain ⟨p₀, hp₀⟩ := hs_ne
      exact (hC_nn p₀).trans (Finset.le_sup' C_loc hp₀)
    have hC_le_B : ∀ p ∈ s, C_loc p ≤ B := fun p hp ↦ Finset.le_sup' C_loc hp
    have hs_cov_sub : K_comp ⊆ ⋃ q : {p // p ∈ s}, W q.1 := by
      intro x hx
      obtain ⟨p, hp_s, hxW⟩ := mem_iUnion₂.mp (hs_cov hx)
      exact mem_iUnion.mpr ⟨⟨p, hp_s⟩, hxW⟩
    obtain ⟨δ_leb, hδ_leb, hleb⟩ :=
      lebesgue_number_lemma_of_metric hK_comp (fun q : {p // p ∈ s} ↦ hW_open q.1) hs_cov_sub
    let ρ : ℝ := min δ_leb r_min
    have hρ_pos : 0 < ρ := lt_min hδ_leb hr_min_pos
    let C₂ : ℝ := max (2 * B) (max (2 * B / ρ ^ β) (2 * B / (r_min ^ 2) ^ ((1 + β) / 2)))
    have h2B_le : 2 * B ≤ C₂ := le_max_left _ _
    have hC₂_nn : 0 ≤ C₂ := (by linarith : (0 : ℝ) ≤ 2 * B).trans h2B_le
    have hlarge_ρ : 2 * B / ρ ^ β ≤ C₂ := (le_max_left _ _).trans (le_max_right _ _)
    have hlarge_r : 2 * B / (r_min ^ 2) ^ ((1 + β) / 2) ≤ C₂ :=
      (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨β, C₂, hβ_gt0, hβ_lt1, hC₂_nn,
      fun T hT u h1 h2 h3 h4 h5 h6 ↦ ?_⟩
    have hU'_sub_K : U'_collar ∩ closure Q ⊆ K_comp :=
      fun x hx ↦ ⟨subset_closure hx.1, hx.2⟩
    have hpt_B : ∀ z ∈ (U'_collar ∩ closure Q) ×ˢ Icc 0 T,
        |u z.1 z.2| ≤ B ∧ ‖gradient (fun y ↦ u y z.2) z.1‖ ≤ B ∧ |deriv (u z.1) z.2| ≤ B ∧
          ∀ i j, |hessianMatrix (fun y ↦ u y z.2) z.1 i j| ≤ B := by
      intro z hz
      obtain ⟨p, hp_s, hzW⟩ := mem_iUnion₂.mp (hs_cov (hU'_sub_K hz.1))
      have hloc_p := memParabolicHolderC2Beta_iff.mp
        (hbd_loc p T hT u h1 h2 h3 h4 h5 h6 z.2 hz.2)
      have hz_mem : z ∈ (W p ∩ closure Q) ×ˢ (Icc 0 T ∩ Icc (z.2 - r_loc p ^ 2) z.2) :=
        ⟨⟨hzW, hz.1.2⟩, ⟨hz.2, ⟨by linarith [sq_nonneg (r_loc p)], le_rfl⟩⟩⟩
      obtain ⟨ha, hb, hc, hd⟩ := hloc_p.2.2.2.1 z hz_mem
      have hCp := hC_le_B p hp_s
      exact ⟨ha.trans hCp, hb.trans hCp, hc.trans hCp, fun i j ↦ (hd i j).trans hCp⟩
    refine memParabolicHolderC2Beta_iff.mpr ⟨hβ_gt0, hβ_lt1, hC₂_nn, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨ha, hb, hc, hd⟩ := hpt_B z hz
      have hBC : B ≤ C₂ := (by linarith : B ≤ 2 * B).trans h2B_le
      exact ⟨ha.trans hBC, hb.trans hBC, hc.trans hBC, fun i j ↦ (hd i j).trans hBC⟩
    · intro z₁ hz₁ z₂ hz₂
      have habs_2B : |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤ 2 * B := by
        have h1d := (hpt_B z₁ hz₁).2.2.1
        have h2d := (hpt_B z₂ hz₂).2.2.1
        linarith [abs_sub (deriv (u z₁.1) z₁.2) (deriv (u z₂.1) z₂.2)]
      by_cases hd_lt : parabolicDist z₁ z₂ < ρ
      · obtain ⟨⟨p, hp_s⟩, hball_p⟩ := hleb z₁.1 (hU'_sub_K hz₁.1)
        have hz₁W : z₁.1 ∈ W p := hball_p (mem_ball_self hδ_leb)
        have hz₂W : z₂.1 ∈ W p := by
          apply hball_p
          rw [mem_ball, dist_eq_norm, norm_sub_rev]
          have hx_le : ‖z₁.1 - z₂.1‖ ≤ parabolicDist z₁ z₂ := by
            rw [parabolicDist_def]
            linarith [Real.sqrt_nonneg |z₁.2 - z₂.2|]
          exact hx_le.trans_lt (hd_lt.trans_le (min_le_left _ _))
        have ht_le : |z₁.2 - z₂.2| ≤ r_loc p ^ 2 := by
          have hsq : Real.sqrt |z₁.2 - z₂.2| ≤ r_loc p := by
            have h1s : Real.sqrt |z₁.2 - z₂.2| ≤ parabolicDist z₁ z₂ := by
              rw [parabolicDist_def]
              linarith [norm_nonneg (z₁.1 - z₂.1)]
            exact h1s.trans (hd_lt.le.trans ((min_le_right _ _).trans (hr_min_le p hp_s)))
          have hsq2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
          rwa [Real.sq_sqrt (abs_nonneg _)] at hsq2
        let t_hi : ℝ := max z₁.2 z₂.2
        have ht_hi : t_hi ∈ Icc 0 T :=
          ⟨hz₁.2.1.trans (le_max_left _ _), max_le hz₁.2.2 hz₂.2.2⟩
        obtain ⟨ht1a, ht1b, ht2a, ht2b⟩ := sub_le_of_max_time ht_le
        have hloc_p := memParabolicHolderC2Beta_iff.mp
          (hbd_loc p T hT u h1 h2 h3 h4 h5 h6 t_hi ht_hi)
        have hz₁m : z₁ ∈ (W p ∩ closure Q) ×ˢ (Icc 0 T ∩ Icc (t_hi - r_loc p ^ 2) t_hi) :=
          ⟨⟨hz₁W, hz₁.1.2⟩, ⟨hz₁.2, ⟨ht1a, ht1b⟩⟩⟩
        have hz₂m : z₂ ∈ (W p ∩ closure Q) ×ˢ (Icc 0 T ∩ Icc (t_hi - r_loc p ^ 2) t_hi) :=
          ⟨⟨hz₂W, hz₂.1.2⟩, ⟨hz₂.2, ⟨ht2a, ht2b⟩⟩⟩
        have hhol_B : |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤
            B * parabolicDist z₁ z₂ ^ β_loc p :=
          (hloc_p.2.2.2.2.1 z₁ hz₁m z₂ hz₂m).trans
            (mul_le_mul_of_nonneg_right (hC_le_B p hp_s)
              (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
        exact (holder_downgrade_of_bound hβ_gt0 (hβ_le p hp_s) hB_nn
          (parabolicDist_nonneg _ _) hhol_B habs_2B).trans
          (mul_le_mul_of_nonneg_right h2B_le (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
      · push Not at hd_lt
        exact (holder_large_of_bound hβ_gt0 hρ_pos hB_nn hd_lt habs_2B).trans
          (mul_le_mul_of_nonneg_right hlarge_ρ (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
    · intro z₁ hz₁ z₂ hz₂ i j
      have habs_2B : |hessianMatrix (fun y ↦ u y z₁.2) z₁.1 i j -
          hessianMatrix (fun y ↦ u y z₂.2) z₂.1 i j| ≤ 2 * B := by
        have h1h := (hpt_B z₁ hz₁).2.2.2 i j
        have h2h := (hpt_B z₂ hz₂).2.2.2 i j
        linarith [abs_sub (hessianMatrix (fun y ↦ u y z₁.2) z₁.1 i j)
          (hessianMatrix (fun y ↦ u y z₂.2) z₂.1 i j)]
      by_cases hd_lt : parabolicDist z₁ z₂ < ρ
      · obtain ⟨⟨p, hp_s⟩, hball_p⟩ := hleb z₁.1 (hU'_sub_K hz₁.1)
        have hz₁W : z₁.1 ∈ W p := hball_p (mem_ball_self hδ_leb)
        have hz₂W : z₂.1 ∈ W p := by
          apply hball_p
          rw [mem_ball, dist_eq_norm, norm_sub_rev]
          have hx_le : ‖z₁.1 - z₂.1‖ ≤ parabolicDist z₁ z₂ := by
            rw [parabolicDist_def]
            linarith [Real.sqrt_nonneg |z₁.2 - z₂.2|]
          exact hx_le.trans_lt (hd_lt.trans_le (min_le_left _ _))
        have ht_le : |z₁.2 - z₂.2| ≤ r_loc p ^ 2 := by
          have hsq : Real.sqrt |z₁.2 - z₂.2| ≤ r_loc p := by
            have h1s : Real.sqrt |z₁.2 - z₂.2| ≤ parabolicDist z₁ z₂ := by
              rw [parabolicDist_def]
              linarith [norm_nonneg (z₁.1 - z₂.1)]
            exact h1s.trans (hd_lt.le.trans ((min_le_right _ _).trans (hr_min_le p hp_s)))
          have hsq2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
          rwa [Real.sq_sqrt (abs_nonneg _)] at hsq2
        let t_hi : ℝ := max z₁.2 z₂.2
        have ht_hi : t_hi ∈ Icc 0 T :=
          ⟨hz₁.2.1.trans (le_max_left _ _), max_le hz₁.2.2 hz₂.2.2⟩
        obtain ⟨ht1a, ht1b, ht2a, ht2b⟩ := sub_le_of_max_time ht_le
        have hloc_p := memParabolicHolderC2Beta_iff.mp
          (hbd_loc p T hT u h1 h2 h3 h4 h5 h6 t_hi ht_hi)
        have hz₁m : z₁ ∈ (W p ∩ closure Q) ×ˢ (Icc 0 T ∩ Icc (t_hi - r_loc p ^ 2) t_hi) :=
          ⟨⟨hz₁W, hz₁.1.2⟩, ⟨hz₁.2, ⟨ht1a, ht1b⟩⟩⟩
        have hz₂m : z₂ ∈ (W p ∩ closure Q) ×ˢ (Icc 0 T ∩ Icc (t_hi - r_loc p ^ 2) t_hi) :=
          ⟨⟨hz₂W, hz₂.1.2⟩, ⟨hz₂.2, ⟨ht2a, ht2b⟩⟩⟩
        have hhol_B : |hessianMatrix (fun y ↦ u y z₁.2) z₁.1 i j -
            hessianMatrix (fun y ↦ u y z₂.2) z₂.1 i j| ≤ B * parabolicDist z₁ z₂ ^ β_loc p :=
          (hloc_p.2.2.2.2.2.1 z₁ hz₁m z₂ hz₂m i j).trans
            (mul_le_mul_of_nonneg_right (hC_le_B p hp_s)
              (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
        exact (holder_downgrade_of_bound hβ_gt0 (hβ_le p hp_s) hB_nn
          (parabolicDist_nonneg _ _) hhol_B habs_2B).trans
          (mul_le_mul_of_nonneg_right h2B_le (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
      · push Not at hd_lt
        exact (holder_large_of_bound hβ_gt0 hρ_pos hB_nn hd_lt habs_2B).trans
          (mul_le_mul_of_nonneg_right hlarge_ρ (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
    · intro x t₁ t₂ h1m h2m
      have habs_2B : ‖gradient (fun y ↦ u y t₁) x - gradient (fun y ↦ u y t₂) x‖ ≤ 2 * B := by
        have h1g := (hpt_B (x, t₁) h1m).2.1
        have h2g := (hpt_B (x, t₂) h2m).2.1
        linarith [norm_sub_le (gradient (fun y ↦ u y t₁) x) (gradient (fun y ↦ u y t₂) x)]
      have hβhalf_pos : 0 < (1 + β) / 2 := by linarith
      by_cases ht_lt : |t₁ - t₂| < r_min ^ 2
      · obtain ⟨p, hp_s, hxW⟩ := mem_iUnion₂.mp (hs_cov (hU'_sub_K h1m.1))
        have ht_le : |t₁ - t₂| ≤ r_loc p ^ 2 :=
          ht_lt.le.trans (pow_le_pow_left₀ hr_min_pos.le (hr_min_le p hp_s) 2)
        let t_hi : ℝ := max t₁ t₂
        have ht_hi : t_hi ∈ Icc 0 T :=
          ⟨h1m.2.1.trans (le_max_left _ _), max_le h1m.2.2 h2m.2.2⟩
        obtain ⟨ht1a, ht1b, ht2a, ht2b⟩ := sub_le_of_max_time ht_le
        have hloc_p := memParabolicHolderC2Beta_iff.mp
          (hbd_loc p T hT u h1 h2 h3 h4 h5 h6 t_hi ht_hi)
        have h1p : (x, t₁) ∈ (W p ∩ closure Q) ×ˢ (Icc 0 T ∩ Icc (t_hi - r_loc p ^ 2) t_hi) :=
          ⟨⟨hxW, h1m.1.2⟩, ⟨h1m.2, ⟨ht1a, ht1b⟩⟩⟩
        have h2p : (x, t₂) ∈ (W p ∩ closure Q) ×ˢ (Icc 0 T ∩ Icc (t_hi - r_loc p ^ 2) t_hi) :=
          ⟨⟨hxW, h2m.1.2⟩, ⟨h2m.2, ⟨ht2a, ht2b⟩⟩⟩
        have hhol_B : ‖gradient (fun y ↦ u y t₁) x - gradient (fun y ↦ u y t₂) x‖ ≤
            B * |t₁ - t₂| ^ ((1 + β_loc p) / 2) :=
          (hloc_p.2.2.2.2.2.2.1 x t₁ t₂ h1p h2p).trans
            (mul_le_mul_of_nonneg_right (hC_le_B p hp_s)
              (Real.rpow_nonneg (abs_nonneg _) _))
        exact (holder_downgrade_of_bound hβhalf_pos (by linarith [hβ_le p hp_s]) hB_nn
          (abs_nonneg _) hhol_B habs_2B).trans
          (mul_le_mul_of_nonneg_right h2B_le (Real.rpow_nonneg (abs_nonneg _) _))
      · push Not at ht_lt
        exact (holder_large_of_bound hβhalf_pos (sq_pos_of_pos hr_min_pos) hB_nn
          ht_lt habs_2B).trans
          (mul_le_mul_of_nonneg_right hlarge_r (Real.rpow_nonneg (abs_nonneg _) _))
    · intro z hz
      obtain ⟨p, _, hzW⟩ := mem_iUnion₂.mp (hs_cov (hU'_sub_K hz.1))
      have hloc_p := hbd_loc p T hT u h1 h2 h3 h4 h5 h6 z.2 hz.2
      have hz_mem : z ∈ (W p ∩ closure Q) ×ˢ (Icc 0 T ∩ Icc (z.2 - r_loc p ^ 2) z.2) :=
        ⟨⟨hzW, hz.1.2⟩, ⟨hz.2, ⟨by linarith [sq_nonneg (r_loc p)], le_rfl⟩⟩⟩
      exact ⟨hloc_p.contDiffAt_one hz_mem, hloc_p.contDiffAt_two_space hz_mem⟩
  · refine ⟨1 / 2, 0, by norm_num, by norm_num, le_rfl, fun T _ u _ _ _ _ _ _ ↦ ?_⟩
    have hempty : ((U'_collar ∩ closure Q) ×ˢ Icc 0 T) = ∅ := by
      ext z; simp only [mem_empty_iff_false, iff_false]
      intro hz; exact hKne ⟨z.1, subset_closure hz.1.1, hz.1.2⟩
    rw [hempty]
    exact memParabolicHolderC2Beta_empty (by norm_num) (by norm_num) le_rfl u

private lemma collar_iteratedFDeriv_gluing
    {Q U_collar U'_collar : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {lam₀ Lam₀ M₁ : ℝ}
    (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q) (hU : IsOpen U_collar)
    (hsub : closure U'_collar ∩ closure Q ⊆ U_collar)
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (ha_symm : ∀ x z p, (a x z p).IsSymm)
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b_ql q.1 q.2.1 q.2.2))
    (hg_sm : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ g x)
    (hu₀_sm : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ u₀ x)
    (hcompat : SatisfiesNonlinearParabolicCompatibility Q U_collar
      (fun x z p r ↦ (∑ i, ∑ j, a x z p i j * r i j) + b_ql x z p) g u₀)
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₁ : 0 ≤ M₁)
    (hpar₀ : ∀ x ∈ U_collar ∩ closure Q,
      IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u₀ x) (gradient u₀ x))) (m : ℕ) :
    ∃ C_m ≥ 0, ∀ T > 0, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ z ∈ (U_collar ∩ closure Q) ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
      (∀ x ∈ U_collar ∩ Q, ∀ t ∈ Ioc 0 T, deriv (u x) t = qlOp a b_ql u x t) →
      (∀ x ∈ U_collar ∩ closure Q, u x 0 = u₀ x) →
      (∀ x ∈ U_collar ∩ frontier Q, ∀ t ∈ Icc 0 T, u x t = g x) →
      (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
        IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u x t) (gradient (fun y ↦ u y t) x))) →
      (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
        |u x t| + ‖gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| ≤ M₁) →
      ∀ z ∈ (U'_collar ∩ closure Q) ×ˢ Icc 0 T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m := by
  have hQ_open : IsOpen Q := (isSmoothBoundedDomain_iff.mp hQ).1
  have hQ_bdd : Bornology.IsBounded Q := (isSmoothBoundedDomain_iff.mp hQ).2.1
  let K_comp : Set (EuclideanSpace ℝ (Fin n)) := closure U'_collar ∩ closure Q
  have hK_comp : IsCompact K_comp :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_closure.inter isClosed_closure)
      (hQ_bdd.closure.subset inter_subset_right)
  have hloc : ∀ p : K_comp, ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (C_m : ℝ),
      IsOpen W ∧ p.1 ∈ W ∧ 0 ≤ C_m ∧
      ∀ T > 0, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        (∀ z ∈ (U_collar ∩ closure Q) ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ U_collar ∩ Q, ∀ t ∈ Ioc 0 T, deriv (u x) t = qlOp a b_ql u x t) →
        (∀ x ∈ U_collar ∩ closure Q, u x 0 = u₀ x) →
        (∀ x ∈ U_collar ∩ frontier Q, ∀ t ∈ Icc 0 T, u x t = g x) →
        (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
          IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u x t) (gradient (fun y ↦ u y t) x))) →
        (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
          |u x t| + ‖gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| ≤ M₁) →
        ∀ z ∈ (W ∩ closure Q) ×ˢ Icc 0 T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m := by
    intro p
    by_cases hpQ : p.1 ∈ Q
    · obtain ⟨W, C_m, hWo, hpW, hC, hbd⟩ :=
        exists_interior_point_iteratedFDeriv_bound hn hQ_open hU ha_sm ha_symm hb_sm hu₀_sm
          hlam hLam hM₁ hpar₀ ⟨hsub p.2, hpQ⟩ m
      exact ⟨W, C_m, hWo, hpW, hC,
        fun T hT u h1 h2 h3 _ h5 h6 z hz ↦ hbd T hT u h1 h2 h3 h5 h6 z hz⟩
    · have hp_fr : p.1 ∈ frontier Q := ⟨p.2.2, by rwa [hQ_open.interior_eq]⟩
      exact exists_boundary_point_iteratedFDeriv_bound hn hQ hU ha_sm ha_symm hb_sm hg_sm hu₀_sm
        hcompat hlam hLam hM₁ hpar₀ ⟨hsub p.2, hp_fr⟩ m
  choose W C_loc hW_open hp_W hC_nn hbd_loc using hloc
  obtain ⟨s, hs_cov⟩ := hK_comp.elim_finite_subcover W hW_open fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, hp_W ⟨x, hx⟩⟩
  refine ⟨∑ p ∈ s, C_loc p, Finset.sum_nonneg fun p _ ↦ hC_nn p,
    fun T hT u h1 h2 h3 h4 h5 h6 z hz ↦ ?_⟩
  obtain ⟨p, hp_s, hzW⟩ := mem_iUnion₂.mp (hs_cov ⟨subset_closure hz.1.1, hz.1.2⟩)
  exact (hbd_loc p T hT u h1 h2 h3 h4 h5 h6 z ⟨⟨hzW, hz.1.2⟩, hz.2⟩).trans
    (Finset.single_le_sum (f := C_loc) (fun q _ ↦ hC_nn q) hp_s)

/-- **Ladyzhenskaya–Solonnikov–Ural'ceva quasilinear boundary-collar regularity** (unpacked proof
backend): horizon-independent parabolic `C^{2,β}` and all-order `iteratedFDeriv` bounds on
`(U'_collar ∩ closure Q) × [0, T]` for smooth compatible quasilinear collar solutions. -/
theorem lsu_quasilinear_boundary_regularity_proof
    {Q U_collar U'_collar : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {lam₀ Lam₀ M₁ : ℝ}
    (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q) (hU : IsOpen U_collar)
    (hsub : closure U'_collar ∩ closure Q ⊆ U_collar)
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (ha_symm : ∀ x z p, (a x z p).IsSymm)
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b_ql q.1 q.2.1 q.2.2))
    (hg_sm : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ g x)
    (hu₀_sm : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ u₀ x)
    (hcompat : SatisfiesNonlinearParabolicCompatibility Q U_collar
      (fun x z p r ↦ (∑ i, ∑ j, a x z p i j * r i j) + b_ql x z p) g u₀)
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₁ : 0 ≤ M₁) :
    (∃ β C₂ : ℝ, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧
      ∀ T > 0, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        (∀ z ∈ (U_collar ∩ closure Q) ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ U_collar ∩ Q, ∀ t ∈ Ioc 0 T, deriv (u x) t = qlOp a b_ql u x t) →
        (∀ x ∈ U_collar ∩ closure Q, u x 0 = u₀ x) →
        (∀ x ∈ U_collar ∩ frontier Q, ∀ t ∈ Icc 0 T, u x t = g x) →
        (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
          IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u x t) (gradient (fun y ↦ u y t) x))) →
        (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
          |u x t| + ‖gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| ≤ M₁) →
        MemParabolicHolderC2Beta β C₂ ((U'_collar ∩ closure Q) ×ˢ Icc 0 T) u) ∧
    ∀ m, ∃ C_m ≥ 0, ∀ T > 0, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ z ∈ (U_collar ∩ closure Q) ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
      (∀ x ∈ U_collar ∩ Q, ∀ t ∈ Ioc 0 T, deriv (u x) t = qlOp a b_ql u x t) →
      (∀ x ∈ U_collar ∩ closure Q, u x 0 = u₀ x) →
      (∀ x ∈ U_collar ∩ frontier Q, ∀ t ∈ Icc 0 T, u x t = g x) →
      (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
        IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u x t) (gradient (fun y ↦ u y t) x))) →
      (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
        |u x t| + ‖gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| ≤ M₁) →
      ∀ z ∈ (U'_collar ∩ closure Q) ×ˢ Icc 0 T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m := by
  by_cases hex : ∃ T > 0, ∃ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ z ∈ (U_collar ∩ closure Q) ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) ∧
      (∀ x ∈ U_collar ∩ Q, ∀ t ∈ Ioc 0 T, deriv (u x) t = qlOp a b_ql u x t) ∧
      (∀ x ∈ U_collar ∩ closure Q, u x 0 = u₀ x) ∧
      (∀ x ∈ U_collar ∩ frontier Q, ∀ t ∈ Icc 0 T, u x t = g x) ∧
      (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
        IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u x t) (gradient (fun y ↦ u y t) x))) ∧
      (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
        |u x t| + ‖gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| ≤ M₁)
  · obtain ⟨T_w, hT_w, u_w, hw1, _, hw3, _, hw5, _⟩ := hex
    have hQ_open : IsOpen Q := (isSmoothBoundedDomain_iff.mp hQ).1
    have hgrad0 := gradient_eq_init_on_collar hQ_open hU hu₀_sm hT_w hw1 hw3
    have hpar₀ : ∀ x ∈ U_collar ∩ closure Q,
        IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u₀ x) (gradient u₀ x)) := by
      intro x hx
      have hp := hw5 x hx 0 ⟨le_rfl, hT_w.le⟩
      rwa [hw3 x hx, hgrad0 x hx] at hp
    exact ⟨collar_c2beta_gluing hn hQ hU hsub ha_sm ha_symm hb_sm hg_sm hu₀_sm
        hcompat hlam hLam hM₁ hpar₀,
      fun m ↦ collar_iteratedFDeriv_gluing hn hQ hU hsub ha_sm ha_symm hb_sm hg_sm hu₀_sm
        hcompat hlam hLam hM₁ hpar₀ m⟩
  · refine ⟨⟨1 / 2, 0, by norm_num, by norm_num, le_rfl,
        fun T hT u h1 h2 h3 h4 h5 h6 ↦ (hex ⟨T, hT, u, h1, h2, h3, h4, h5, h6⟩).elim⟩,
      fun _ ↦ ⟨0, le_rfl,
        fun T hT u h1 h2 h3 h4 h5 h6 ↦ (hex ⟨T, hT, u, h1, h2, h3, h4, h5, h6⟩).elim⟩⟩

end CollarGluing

end TauCeti.PDE
