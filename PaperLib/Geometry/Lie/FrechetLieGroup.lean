/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.FrechetManifold
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-!
# Fréchet Path Spaces, Interval Integration, and Regular Fréchet Lie Groups

Fréchet topologies on compact-domain path spaces `C(α, L)`, Riemann–Bochner interval integration
`frechetIntervalIntegral` into real Fréchet spaces via local Banach completions (with fundamental
theorem of calculus and continuous linear unit-interval integration `frechetUnitIntegralCLM`),
right evolution curves, Omori–Milnor–Schmeding regular Fréchet Lie groups, the global abelian
regularity theorem, $C^1$-curve chart compatibility, and infinite-dimensional / sharpness
witnesses, proved under standard Lean axioms.

## Main declarations

- `FrechetLie.isFrechetSpace_continuousMap_compact`, `FrechetLie.frechetIntervalIntegral`,
  `FrechetLie.toLocalCompletion_frechetIntervalIntegral`,
  `FrechetLie.eq_frechetIntervalIntegral_of_toLocalCompletion`,
  `FrechetLie.frechetIntervalIntegral_zero`, `FrechetLie.frechetIntervalIntegral_add`,
  `FrechetLie.frechetIntervalIntegral_smul`, `FrechetLie.frechetIntervalIntegral_const`,
  `FrechetLie.hasDerivAt_frechetIntervalIntegral`, `FrechetLie.extendUnitInterval`,
  `FrechetLie.extendUnitInterval_apply_mem`, `FrechetLie.frechetUnitIntegralCLM`,
  `FrechetLie.frechetUnitIntegralCLM_apply`.
- `FrechetLie.IsRightEvolutionCurve`, `FrechetLie.isRightEvolutionCurve_def`,
  `FrechetLie.isRightEvolutionCurve_iff`, `FrechetLie.contDiff_one_curve_iff_chart`,
  `FrechetLie.IsRegularFrechetLieGroup`, `FrechetLie.IsInfiniteDimRegularFrechetLieGroup`,
  `FrechetLie.isInfiniteDimRegularFrechetLieGroup_def`,
  `FrechetLie.isInfiniteDimRegularFrechetLieGroup_iff`,
  `FrechetLie.IsRegularFrechetLieGroup.isLieAbelian_of_comm`,
  `FrechetLie.IsRegularFrechetLieGroup.exists_continuousLieEquiv`,
  `FrechetLie.isRegularFrechetLieGroup_of_globalLogEquiv`.
- `FrechetLie.isInfiniteDimRegularFrechetLieGroup_natPi_multiplicative`,
  `FrechetLie.not_isRightEvolutionCurve_shifted_natPi`.
-/

public section

open Filter MeasureTheory Set Topology OpenPartialHomeomorph
open scoped Manifold unitInterval Uniformity UniformConvergence

namespace FrechetLie

/-! ### Fréchet path space `C(α, L)` and interval integration in Fréchet spaces -/

section SupSeminormCompact

variable {L : Type*} [AddCommGroup L] [Module ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L]

private noncomputable def supSeminormCompact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    (q : Seminorm ℝ L) (hq : Continuous q) : Seminorm ℝ C(α, L) where
  toFun u := sSup (range fun x : α ↦ q (u x))
  map_zero' := by
    by_cases hα : IsEmpty α
    · simp [range_eq_empty_iff.mpr hα]
    · rw [not_isEmpty_iff] at hα
      have h0 : range (fun x : α ↦ q ((0 : C(α, L)) x)) = {0} := by ext r; simp
      rw [h0, csSup_singleton]
  add_le' u v := by
    by_cases hα : IsEmpty α
    · simp [range_eq_empty_iff.mpr hα]
    · rw [not_isEmpty_iff] at hα
      have hbdd_u : BddAbove (range fun x : α ↦ q (u x)) :=
        (isCompact_range (hq.comp u.continuous)).bddAbove
      have hbdd_v : BddAbove (range fun x : α ↦ q (v x)) :=
        (isCompact_range (hq.comp v.continuous)).bddAbove
      refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      exact (map_add_le_add q (u x) (v x)).trans
        (add_le_add (le_csSup hbdd_u ⟨x, rfl⟩) (le_csSup hbdd_v ⟨x, rfl⟩))
  neg' u := by congr 1; ext r; simp [map_neg_eq_map]
  smul' r u := by
    by_cases hα : IsEmpty α
    · simp [range_eq_empty_iff.mpr hα]
    · rw [not_isEmpty_iff] at hα
      have hbdd_u : BddAbove (range fun x : α ↦ q (u x)) :=
        (isCompact_range (hq.comp u.continuous)).bddAbove
      have hbdd_ru : BddAbove (range fun x : α ↦ q ((r • u) x)) :=
        (isCompact_range (hq.comp (r • u).continuous)).bddAbove
      refine le_antisymm (csSup_le (range_nonempty _) fun _ ⟨x, hx⟩ ↦ ?_) ?_
      · rw [← hx]; dsimp only
        rw [ContinuousMap.smul_apply, map_smul_eq_mul q r (u x)]
        exact mul_le_mul_of_nonneg_left (le_csSup hbdd_u ⟨x, rfl⟩) (norm_nonneg r)
      · rcases eq_or_lt_of_le (norm_nonneg r) with hr0 | hrpos
        · rw [← hr0, zero_mul]; obtain ⟨x₀⟩ := hα
          exact (apply_nonneg q _).trans (le_csSup hbdd_ru ⟨x₀, rfl⟩)
        · rw [← le_div_iff₀' hrpos]
          refine csSup_le (range_nonempty _) fun _ ⟨x, hx⟩ ↦ ?_
          rw [← hx, le_div_iff₀' hrpos]; dsimp only
          rw [← map_smul_eq_mul q r (u x)]
          change q ((r • u) x) ≤ _
          exact le_csSup hbdd_ru ⟨x, rfl⟩

private theorem le_supSeminormCompact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    {q : Seminorm ℝ L} (hq : Continuous q) (u : C(α, L)) (x : α) :
    q (u x) ≤ supSeminormCompact q hq u :=
  le_csSup (isCompact_range (hq.comp u.continuous)).bddAbove ⟨x, rfl⟩

private theorem supSeminormCompact_le_iff {α : Type*} [TopologicalSpace α] [CompactSpace α]
    {q : Seminorm ℝ L} (hq : Continuous q) {u : C(α, L)} {c : ℝ} (hc : 0 ≤ c) :
    supSeminormCompact q hq u ≤ c ↔ ∀ x : α, q (u x) ≤ c := by
  refine ⟨fun h x ↦ (le_supSeminormCompact hq u x).trans h, fun h ↦ ?_⟩
  by_cases hα : IsEmpty α
  · change sSup (range fun x : α ↦ q (u x)) ≤ c
    rw [range_eq_empty_iff.mpr hα, Real.sSup_empty]
    exact hc
  · rw [not_isEmpty_iff] at hα
    exact csSup_le (range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact h x)

private theorem supSeminormCompact_lt_of_forall_lt {α : Type*} [TopologicalSpace α] [CompactSpace α]
    {q : Seminorm ℝ L} (hq : Continuous q) {u : C(α, L)} {c : ℝ} (hc : 0 < c)
    (h : ∀ x : α, q (u x) < c) :
    supSeminormCompact q hq u < c := by
  by_cases hα : IsEmpty α
  · change sSup (range fun x : α ↦ q (u x)) < c
    rw [range_eq_empty_iff.mpr hα, Real.sSup_empty]
    exact hc
  · rw [not_isEmpty_iff] at hα
    obtain ⟨x₀, _, hx₀⟩ :=
      isCompact_univ.exists_isMaxOn univ_nonempty (hq.comp u.continuous).continuousOn
    have hsup_le : supSeminormCompact q hq u ≤ q (u x₀) :=
      (supSeminormCompact_le_iff hq (apply_nonneg q _)).mpr fun x ↦ hx₀ (mem_univ x)
    exact hsup_le.trans_lt (h x₀)

end SupSeminormCompact

section FrechetIntervalIntegral

variable {L : Type*} [AddCommGroup L] [Module ℝ L] [UniformSpace L] [hL : IsFrechetSpace ℝ L]

/-- On any compact space `α`, the space `C(α, L)` of continuous maps into a real Fréchet space `L`
(equipped with the compact-open / uniform-convergence Fréchet structure) is a real Fréchet space. -/
theorem isFrechetSpace_continuousMap_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [IsUniformAddGroup L] : IsFrechetSpace ℝ C(α, L) := by
  have := hL.t2Space; have := hL.completeSpace; have := hL.firstCountableTopology
  obtain ⟨p, hp_mono, hp⟩ := hL.exists_monotone_nat
  have huag_C : IsUniformAddGroup C(α, L) := by
    refine ⟨?_⟩
    have hsub : UniformContinuous (fun pair : (α →ᵤ L) × (α →ᵤ L) ↦
        UniformFun.ofFun (fun x ↦ UniformFun.toFun pair.1 x - UniformFun.toFun pair.2 x)) := by
      rw [((UniformFun.hasBasis_uniformity α L).uniformity_prod
          (UniformFun.hasBasis_uniformity α L)).uniformContinuous_iff
        (UniformFun.hasBasis_uniformity α L)]
      intro U hU
      have hU' := uniformContinuous_sub hU
      rw [uniformity_prod_eq_prod, Filter.mem_map] at hU'
      obtain ⟨V₁, hV₁, V₂, hV₂, hVsub⟩ := Filter.mem_prod_iff.mp hU'
      refine ⟨(V₁, V₂), ⟨hV₁, hV₂⟩, ?_⟩
      rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨h1, h2⟩ x
      exact hVsub (Set.mk_mem_prod (h1 x) (h2 x))
    have hEmb := ContinuousMap.isUniformEmbedding_uniformFunOfFun (α := α) (β := L)
    rw [hEmb.isUniformInducing.uniformContinuous_iff]
    exact hsub.comp (hEmb.uniformContinuous.prodMap hEmb.uniformContinuous)
  let q : SeminormFamily ℝ C(α, L) ℕ := fun n ↦ supSeminormCompact (p n) (hp.continuous_seminorm n)
  have hq : WithSeminorms q := by
    rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
    have hL_basis : (𝓤 L).HasBasis (fun i : ℕ × ℝ ↦ 0 < i.2)
        (fun i ↦ {ab : L × L | p i.1 (ab.2 - ab.1) < i.2}) := by
      rw [uniformity_eq_comap_nhds_zero L]
      refine (hp.hasBasis_zero_ball.comap _).to_hasBasis ?_ ?_
      · rintro ⟨s, r⟩ (hr : 0 < r)
        by_cases hs : s.Nonempty
        · refine ⟨(s.max' hs, r), hr, fun ab hab ↦ ?_⟩
          rw [Set.mem_preimage, Seminorm.mem_ball_zero]
          have hle : s.sup p ≤ p (s.max' hs) :=
            Finset.sup_le fun k hk ↦ hp_mono (s.le_max' k hk)
          exact (hle (ab.2 - ab.1)).trans_lt hab
        · refine ⟨(0, r), hr, fun ab _ ↦ ?_⟩
          rw [Set.mem_preimage, Seminorm.mem_ball_zero, Finset.not_nonempty_iff_eq_empty.mp hs,
            Finset.sup_empty, Seminorm.bot_eq_zero, zero_apply]
          exact hr
      · rintro ⟨n, r⟩ hr
        refine ⟨({n}, r), hr, fun ab hab ↦ ?_⟩
        rw [Set.mem_preimage, Seminorm.mem_ball_zero, Finset.sup_singleton] at hab
        exact hab
    have hC_nhds0 : (𝓝 (0 : C(α, L))).HasBasis (fun i : ℕ × ℝ ↦ 0 < i.2)
        (fun i ↦ {u : C(α, L) | ∀ x : α, p i.1 (u x) < i.2}) := by
      have h := nhds_basis_uniformity' (hL_basis.compactConvergenceUniformity_of_compact (α := α))
        (x := (0 : C(α, L)))
      refine h.to_hasBasis (fun i hi ↦ ⟨i, hi, fun u hu ↦ ?_⟩)
        (fun i hi ↦ ⟨i, hi, fun u hu x ↦ ?_⟩)
      · rw [SetRel.mem_ball, SetRel.mem_inv]
        intro x
        simpa only [Set.mem_ofPred_eq, ContinuousMap.zero_apply, sub_zero] using hu x
      · rw [SetRel.mem_ball, SetRel.mem_inv] at hu
        simpa only [Set.mem_ofPred_eq, ContinuousMap.zero_apply, sub_zero] using hu x
    have hC_q_nhds0 : (⨅ n : ℕ, (𝓝 (0 : ℝ)).comap (q n)).HasBasis (fun i : ℕ × ℝ ↦ 0 < i.2)
        (fun i ↦ {u : C(α, L) | q i.1 u < i.2}) := by
      have hmono_q : Monotone q := fun m n hmn u ↦
        (supSeminormCompact_le_iff (hp.continuous_seminorm m) (apply_nonneg (q n) u)).mpr
          fun x ↦ (hp_mono hmn (u x)).trans (le_supSeminormCompact (hp.continuous_seminorm n) u x)
      have h_i : ∀ n : ℕ, ((𝓝 (0 : ℝ)).comap (q n)).HasBasis (fun r : ℝ ↦ 0 < r)
          (fun r ↦ {u : C(α, L) | q n u < r}) := fun n ↦
        (Metric.nhds_basis_ball.comap (q n)).to_hasBasis
          (fun r hr ↦ ⟨r, hr, fun u hu ↦ by
            simp only [Set.mem_ofPred_eq, mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
              abs_of_nonneg (apply_nonneg (q n) u)] at hu ⊢
            exact hu⟩)
          (fun r hr ↦ ⟨r, hr, fun u hu ↦ by
            simp only [Set.mem_ofPred_eq, mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
              abs_of_nonneg (apply_nonneg (q n) u)] at hu ⊢
            exact hu⟩)
      refine (Filter.hasBasis_iInf_of_directed (fun n r ↦ {u : C(α, L) | q n u < r})
        (fun _ r ↦ 0 < r) h_i (fun m n ↦ ⟨max m n, ?_, ?_⟩)).to_hasBasis
        (fun ⟨n, r⟩ hr ↦ ⟨(n, r), hr, Subset.rfl⟩) (fun ⟨n, r⟩ hr ↦ ⟨(n, r), hr, Subset.rfl⟩)
      · exact (h_i m).ge_iff.mpr fun r hr ↦ (h_i (max m n)).mem_iff.mpr
          ⟨r, hr, fun u hu ↦ (hmono_q (le_max_left m n) u).trans_lt hu⟩
      · exact (h_i n).ge_iff.mpr fun r hr ↦ (h_i (max m n)).mem_iff.mpr
          ⟨r, hr, fun u hu ↦ (hmono_q (le_max_right m n) u).trans_lt hu⟩
    refine hC_nhds0.eq_of_same_basis (hC_q_nhds0.to_hasBasis ?_ ?_)
    · rintro ⟨n, r⟩ hr
      exact ⟨(n, r), hr, fun u hu ↦
        supSeminormCompact_lt_of_forall_lt (hp.continuous_seminorm n) hr hu⟩
    · rintro ⟨n, r⟩ hr
      exact ⟨(n, r), hr, fun u hu x ↦
        (le_supSeminormCompact (hp.continuous_seminorm n) u x).trans_lt hu⟩
  exact IsFrechetSpace.of_withSeminorms hq

/-- Dyadic Riemann sum approximation of $\int_0^t u(s)\,ds$ inside a real Fréchet space `L`. -/
private noncomputable def riemannSum (u : C(ℝ, L)) (t : ℝ) (N : ℕ) : L :=
  ∑ k ∈ Finset.range (2 ^ N), (t / (2 : ℝ) ^ N) • u ((k : ℝ) * t / (2 : ℝ) ^ N)

omit hL in
private theorem toLocalCompletion_riemannSum (q : Seminorm ℝ L) (u : C(ℝ, L)) (t : ℝ) (N : ℕ) :
    q.toLocalCompletion (riemannSum u t N) =
      ∑ k ∈ Finset.range (2 ^ N),
        (t / (2 : ℝ) ^ N) • q.toLocalCompletion (u ((k : ℝ) * t / (2 : ℝ) ^ N)) := by
  simp [riemannSum, map_sum, map_smul]

private theorem tendsto_toLocalCompletion_riemannSum (q : Seminorm ℝ L) (hq : Continuous q)
    (u : C(ℝ, L)) (t : ℝ) :
    Tendsto (fun N : ℕ ↦ q.toLocalCompletion (riemannSum u t N)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, q.toLocalCompletion (u s))) := by
  have := hL.isUniformAddGroup
  let g : ℝ → q.LocalCompletion := fun s ↦ q.toLocalCompletion (u s)
  have hg_cont : Continuous g := (q.continuous_toLocalCompletion hq).comp u.continuous
  rw [Metric.tendsto_atTop]; intro ε hε
  by_cases ht0 : t = 0
  · refine ⟨0, fun N _ ↦ ?_⟩; subst ht0; simp [riemannSum, hε]
  · have ht_pos : 0 < |t| := abs_pos.mpr ht0
    have huc : UniformContinuousOn g (uIcc (0 : ℝ) t) :=
      isCompact_uIcc.uniformContinuousOn_of_continuous hg_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * |t|)) (div_pos hε (by positivity))
    obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos ht_pos)
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hstep_lt : |t| / (2 : ℝ) ^ N < δ := by
      have hpow : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ N₀ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
      have hlt : (1 / 2 : ℝ) ^ N < δ / |t| := hpow.trans_lt hN₀
      rw [one_div, inv_pow, lt_div_iff₀ ht_pos] at hlt
      simpa [div_eq_mul_inv, mul_comm] using hlt
    let a : ℕ → ℝ := fun k ↦ (k : ℝ) * t / (2 : ℝ) ^ N
    have hsum_int : (∫ s in (0 : ℝ)..t, g s) =
        ∑ k ∈ Finset.range (2 ^ N), ∫ s in a k..a (k + 1), g s := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := g) (a := a)
        (n := 2 ^ N) fun k _ ↦ hg_cont.intervalIntegrable _ _
      have ha0 : a 0 = 0 := by simp [a]
      have haN : a (2 ^ N) = t := by
        simp only [a, Nat.cast_pow, Nat.cast_ofNat]
        exact mul_div_cancel_left₀ t (pow_ne_zero N (by norm_num))
      rw [ha0, haN] at h; exact h.symm
    have hsum_riem : q.toLocalCompletion (riemannSum u t N) =
        ∑ k ∈ Finset.range (2 ^ N), ∫ _ in a k..a (k + 1), g (a k) := by
      rw [toLocalCompletion_riemannSum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const]
      have hsub : a (k + 1) - a k = t / (2 : ℝ) ^ N := by
        simp only [a, Nat.cast_add, Nat.cast_one]; ring
      rw [hsub]
    rw [dist_eq_norm, hsum_riem, hsum_int, ← Finset.sum_sub_distrib]
    have hnorm_le : ‖∑ k ∈ Finset.range (2 ^ N),
        ((∫ _ in a k..a (k + 1), g (a k)) - ∫ s in a k..a (k + 1), g s)‖ ≤
        ∑ k ∈ Finset.range (2 ^ N), (ε / (2 * |t|)) * (|t| / (2 : ℝ) ^ N) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      rw [← intervalIntegral.integral_sub (μ := volume)
        (intervalIntegrable_const (μ := volume)) (hg_cont.intervalIntegrable _ _)]
      have h2N : (0 : ℝ) < (2 : ℝ) ^ N := pow_pos (by norm_num) N
      have hsub_len : |a (k + 1) - a k| = |t| / (2 : ℝ) ^ N := by
        have hsub : a (k + 1) - a k = t / (2 : ℝ) ^ N := by
          simp only [a, Nat.cast_add, Nat.cast_one]; ring
        rw [hsub, abs_div, abs_of_pos h2N]
      rw [← hsub_len]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      have hk_lt : k < 2 ^ N := Finset.mem_range.mp hk
      have hk_le : (k : ℝ) / (2 : ℝ) ^ N ≤ 1 :=
        (div_le_one h2N).mpr (by exact_mod_cast hk_lt.le)
      have hk1_le : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N ≤ 1 :=
        (div_le_one h2N).mpr (by exact_mod_cast Nat.succ_le_of_lt hk_lt)
      have hak_mem : a k ∈ uIcc (0 : ℝ) t := by
        have h0 : (0 : ℝ) ≤ (k : ℝ) / (2 : ℝ) ^ N := div_nonneg (Nat.cast_nonneg k) h2N.le
        rcases le_total 0 t with ht | ht
        · rw [uIcc_of_le ht]
          exact ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg k) ht) h2N.le,
            by simpa [a, mul_div_assoc, mul_comm] using mul_le_of_le_one_left ht hk_le⟩
        · rw [uIcc_of_ge ht]
          exact ⟨by simpa [a, mul_div_right_comm] using mul_le_mul_of_nonpos_right hk_le ht,
            div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) ht)
              h2N.le⟩
      have hak1_mem : a (k + 1) ∈ uIcc (0 : ℝ) t := by
        have h0 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N :=
          div_nonneg (Nat.cast_nonneg (k + 1)) h2N.le
        rcases le_total 0 t with ht | ht
        · rw [uIcc_of_le ht]
          exact ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg (k + 1)) ht) h2N.le,
            by simpa [a, mul_div_assoc, mul_comm] using mul_le_of_le_one_left ht hk1_le⟩
        · rw [uIcc_of_ge ht]
          exact ⟨by simpa [a, mul_div_right_comm] using mul_le_mul_of_nonpos_right hk1_le ht,
            div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (k + 1)) ht) h2N.le⟩
      have hs_uIcc : s ∈ uIcc (a k) (a (k + 1)) := uIoc_subset_uIcc hs
      have hs_mem : s ∈ uIcc (0 : ℝ) t := Set.uIcc_subset_uIcc hak_mem hak1_mem hs_uIcc
      have hdist_le : dist (a k) s ≤ |a (k + 1) - a k| := by
        rw [Real.dist_eq, abs_sub_comm]
        rcases le_total (a k) (a (k + 1)) with hle | hle
        · rw [uIcc_of_le hle] at hs_uIcc
          rw [abs_of_nonneg (sub_nonneg.mpr hs_uIcc.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hs_uIcc.2]
        · rw [uIcc_of_ge hle] at hs_uIcc
          rw [abs_of_nonpos (sub_nonpos.mpr hs_uIcc.2), abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith [hs_uIcc.1]
      exact (dist_eq_norm (g (a k)) (g s) ▸
        hδ (a k) hak_mem s hs_mem (hdist_le.trans_lt (hsub_len ▸ hstep_lt))).le
    have hsum_val :
        (∑ _k ∈ Finset.range (2 ^ N), (ε / (2 * |t|)) * (|t| / (2 : ℝ) ^ N)) = ε / 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [ht_pos.ne']
    exact (hnorm_le.trans_eq hsum_val).trans_lt (half_lt_self hε)

private theorem exists_limit_riemannSum (u : C(ℝ, L)) (t : ℝ) :
    ∃ val : L, Tendsto (fun N : ℕ ↦ riemannSum u t N) atTop (𝓝 val) := by
  have := hL.isUniformAddGroup; have := hL.completeSpace
  refine cauchySeq_tendsto_of_complete ?_
  rw [cauchySeq_iff]; intro U hU
  rw [uniformity_eq_comap_nhds_zero L] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨q, hq, hqV⟩ := (PolynormableSpace.hasBasis_zero_ball ℝ L).mem_iff.mp hV
  have hcauchy := Metric.cauchySeq_iff.mp
    (tendsto_toLocalCompletion_riemannSum q hq u t).cauchySeq
  obtain ⟨N, hN⟩ := hcauchy 1 one_pos
  refine ⟨N, fun m hm n hn ↦ hVU (hqV ?_)⟩
  dsimp only
  rw [Seminorm.mem_ball_zero, ← q.norm_toLocalCompletion, map_sub]
  simpa only [dist_eq_norm] using hN n hn m hm

/-- The **Fréchet-valued Riemann–Bochner interval integral** $\int_0^t u(s)\,ds \in L$ of a
continuous curve `u : C(ℝ, L)` in a real Fréchet space `L`, constructed as the unique limit of
dyadic Riemann sums via completeness of `L` and local Banach completions. -/
noncomputable def frechetIntervalIntegral (u : C(ℝ, L)) (t : ℝ) : L :=
  (exists_limit_riemannSum u t).choose

/-- Every continuous seminorm completion projection `q.toLocalCompletion` intertwines
`frechetIntervalIntegral u t` with Mathlib's Banach Bochner interval integral
`∫ s in 0..t, q.toLocalCompletion (u s)`. -/
theorem toLocalCompletion_frechetIntervalIntegral (q : Seminorm ℝ L) (hq : Continuous q)
    (u : C(ℝ, L)) (t : ℝ) :
    q.toLocalCompletion (frechetIntervalIntegral u t) =
      ∫ s in (0 : ℝ)..t, q.toLocalCompletion (u s) := by
  have := hL.isUniformAddGroup
  have hlim1 : Tendsto (fun N ↦ q.toLocalCompletion (riemannSum u t N)) atTop
      (𝓝 (q.toLocalCompletion (frechetIntervalIntegral u t))) :=
    ((q.continuous_toLocalCompletion hq).tendsto _).comp (exists_limit_riemannSum u t).choose_spec
  exact tendsto_nhds_unique hlim1 (tendsto_toLocalCompletion_riemannSum q hq u t)

/-- Uniqueness characterization of `frechetIntervalIntegral` by its local Banach projections. -/
theorem eq_frechetIntervalIntegral_of_toLocalCompletion {u : C(ℝ, L)} {t : ℝ} {val : L}
    (hI : ∀ q : Seminorm ℝ L, Continuous q →
      q.toLocalCompletion val = ∫ s in (0 : ℝ)..t, q.toLocalCompletion (u s)) :
    val = frechetIntervalIntegral u t := by
  have := hL.isUniformAddGroup; have := hL.t2Space
  by_contra hne
  have hsub : val - frechetIntervalIntegral u t ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨⟨q, hq⟩, hne_q⟩ :=
    (PolynormableSpace.withSeminorms ℝ L).separating_of_T1 _ hsub
  apply hne_q
  rw [← q.norm_toLocalCompletion, map_sub, hI q hq,
    toLocalCompletion_frechetIntervalIntegral q hq u t, sub_self, norm_zero]

/-- Zero-length Fréchet interval integral vanishes. -/
@[simp]
theorem frechetIntervalIntegral_zero (u : C(ℝ, L)) : frechetIntervalIntegral u 0 = 0 :=
  (eq_frechetIntervalIntegral_of_toLocalCompletion fun _ _ ↦ by simp).symm

/-- Additivity of `frechetIntervalIntegral` in the integrand. -/
theorem frechetIntervalIntegral_add [IsUniformAddGroup L] (u v : C(ℝ, L)) (t : ℝ) :
    frechetIntervalIntegral (u + v) t =
      frechetIntervalIntegral u t + frechetIntervalIntegral v t := by
  refine (eq_frechetIntervalIntegral_of_toLocalCompletion fun q hq ↦ ?_).symm
  have hint := (intervalIntegral.integral_add (μ := volume)
    (hf := ((q.continuous_toLocalCompletion hq).comp u.continuous).intervalIntegrable 0 t)
    (hg := ((q.continuous_toLocalCompletion hq).comp v.continuous).intervalIntegrable 0 t)).symm
  dsimp only [Function.comp_def] at hint
  rw [map_add, toLocalCompletion_frechetIntervalIntegral q hq u t,
    toLocalCompletion_frechetIntervalIntegral q hq v t, hint]
  exact intervalIntegral.integral_congr fun s _ ↦ by simp [map_add]

/-- Scalar homogeneity of `frechetIntervalIntegral` in the integrand. -/
theorem frechetIntervalIntegral_smul (r : ℝ) (u : C(ℝ, L)) (t : ℝ) :
    frechetIntervalIntegral (r • u) t = r • frechetIntervalIntegral u t := by
  refine (eq_frechetIntervalIntegral_of_toLocalCompletion fun q hq ↦ ?_).symm
  rw [map_smul, toLocalCompletion_frechetIntervalIntegral q hq u t,
    ← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr fun s _ ↦ (map_smul q.toLocalCompletion r (u s)).symm

/-- Integral of a constant curve `t ↦ v` over `[0, t]` equals `t • v`. -/
@[simp]
theorem frechetIntervalIntegral_const (v : L) (t : ℝ) :
    frechetIntervalIntegral (ContinuousMap.const ℝ v) t = t • v := by
  refine (eq_frechetIntervalIntegral_of_toLocalCompletion fun q _ ↦ ?_).symm
  simp [map_smul]

/-- **Fundamental theorem of calculus in Fréchet spaces**: for every continuous curve
`u : C(ℝ, L)` and every `t₀ : ℝ`, `t ↦ frechetIntervalIntegral u t` has derivative `u t₀` at
`t₀`. -/
theorem hasDerivAt_frechetIntervalIntegral (u : C(ℝ, L)) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ frechetIntervalIntegral u t) (u t₀) t₀ := by
  have := hL.isUniformAddGroup
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS]
  have hzero : ∀ᶠ t : ℝ in 𝓝 t₀, t - t₀ = 0 →
      frechetIntervalIntegral u t - frechetIntervalIntegral u t₀ -
        ContinuousLinearMap.toSpanSingleton ℝ (u t₀) (t - t₀) = 0 :=
    Filter.Eventually.of_forall fun t ht ↦ by simp [sub_eq_zero.mp ht]
  rw [Asymptotics.isLittleOTVS_iff_tendsto_inv_smul hzero,
    (PolynormableSpace.hasBasis_zero_ball ℝ L).tendsto_right_iff]
  intro q hq
  let g : ℝ → q.LocalCompletion := fun s ↦ q.toLocalCompletion (u s)
  have hg_cont : Continuous g := (q.continuous_toLocalCompletion hq).comp u.continuous
  have hderiv_q : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g s) (g t₀) t₀ :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t₀)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t₀)) hg_cont.continuousAt
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS] at hderiv_q
  have hzero_q : ∀ᶠ t : ℝ in 𝓝 t₀, t - t₀ = 0 →
      (∫ s in (0 : ℝ)..t, g s) - (∫ s in (0 : ℝ)..t₀, g s) -
        ContinuousLinearMap.toSpanSingleton ℝ (g t₀) (t - t₀) = 0 :=
    Filter.Eventually.of_forall fun t ht ↦ by simp [sub_eq_zero.mp ht]
  have htend_q := (Asymptotics.isLittleOTVS_iff_tendsto_inv_smul hzero_q).mp hderiv_q
  filter_upwards [htend_q (Metric.ball_mem_nhds (0 : q.LocalCompletion) one_pos)] with t ht
  rw [Seminorm.mem_ball_zero, ← q.norm_toLocalCompletion]
  rw [mem_preimage, Metric.mem_ball, dist_zero_right] at ht
  have heq : q.toLocalCompletion ((t - t₀)⁻¹ • (frechetIntervalIntegral u t -
      frechetIntervalIntegral u t₀ - ContinuousLinearMap.toSpanSingleton ℝ (u t₀) (t - t₀))) =
      (t - t₀)⁻¹ • ((∫ s in (0 : ℝ)..t, g s) - (∫ s in (0 : ℝ)..t₀, g s) -
        ContinuousLinearMap.toSpanSingleton ℝ (g t₀) (t - t₀)) := by
    simp only [map_smul, map_sub, toLocalCompletion_frechetIntervalIntegral q hq u,
      ContinuousLinearMap.toSpanSingleton_apply, g]
  rw [heq]; exact ht

end FrechetIntervalIntegral

section ExtendUnitInterval

/-- Extending a curve `u : C(I, L)` on the unit interval `I = [0, 1]` constantly outside `[0, 1]`
gives a continuous curve `C(ℝ, L)`. -/
noncomputable def extendUnitInterval {L : Type*} [TopologicalSpace L] (u : C(I, L)) : C(ℝ, L) :=
  ⟨Set.IccExtend zero_le_one u, u.continuous.comp continuous_projIcc⟩

/-- `extendUnitInterval u` agrees with `u` on `I = [0, 1]`. -/
@[simp]
theorem extendUnitInterval_apply_mem {L : Type*} [TopologicalSpace L] (u : C(I, L)) {t : ℝ}
    (ht : t ∈ I) : extendUnitInterval u t = u ⟨t, ht⟩ :=
  Set.IccExtend_of_mem zero_le_one u ht

end ExtendUnitInterval

section UnitIntegralCLM

variable {L : Type*} [AddCommGroup L] [Module ℝ L] [UniformSpace L] [hL : IsFrechetSpace ℝ L]

/-- The unit-interval integration operator `u ↦ ∫_0^1 u(s) ds` as a continuous linear map
`C(I, L) →L[ℝ] L` (hence automatically `BastianiDiff.ContDiff ⊤`). -/
@[expose]
noncomputable def frechetUnitIntegralCLM [IsUniformAddGroup L] : C(I, L) →L[ℝ] L where
  toFun u := frechetIntervalIntegral (extendUnitInterval u) 1
  map_add' u v := by
    have heq : extendUnitInterval (u + v) = extendUnitInterval u + extendUnitInterval v := by
      ext t; rfl
    rw [heq, frechetIntervalIntegral_add]
  map_smul' r u := by
    have heq : extendUnitInterval (r • u) = r • extendUnitInterval u := by ext t; rfl
    rw [heq, frechetIntervalIntegral_smul]; rfl
  cont := by
    have hF_C : IsFrechetSpace ℝ C(I, L) := isFrechetSpace_continuousMap_compact
    have := hF_C.isUniformAddGroup
    refine continuous_of_continuousAt_zero (f := ({
      toFun := fun u : C(I, L) ↦ frechetIntervalIntegral (extendUnitInterval u) 1
      map_add' := fun u v ↦ by
        have heq : extendUnitInterval (u + v) = extendUnitInterval u + extendUnitInterval v := by
          ext t; rfl
        rw [heq, frechetIntervalIntegral_add]
      map_smul' := fun r u ↦ by
        have heq : extendUnitInterval (r • u) = r • extendUnitInterval u := by ext t; rfl
        rw [heq, frechetIntervalIntegral_smul]; rfl } : C(I, L) →ₗ[ℝ] L)) ?_
    rw [ContinuousAt, LinearMap.map_zero,
      (PolynormableSpace.hasBasis_zero_ball ℝ L).tendsto_right_iff]
    intro q hq
    have hq_unif : {u : C(I, L) | ∀ s : I, q (u s) < 1 / 2} ∈ 𝓝 (0 : C(I, L)) := by
      have hV : {ab : L × L | q (ab.2 - ab.1) < 1 / 2} ∈ 𝓤 L := by
        rw [uniformity_eq_comap_nhds_zero L]
        have hball : {x : L | q x < 1 / 2} ∈ 𝓝 (0 : L) :=
          (hq.isOpen_preimage _ isOpen_Iio).mem_nhds (by simp [map_zero])
        exact ⟨{x : L | q x < 1 / 2}, hball, fun ab hab ↦ hab⟩
      have hnb := ContinuousMap.hasBasis_compactConvergenceUniformity_of_compact (α := I) (β := L)
      have hmem := (nhds_basis_uniformity' hnb (x := (0 : C(I, L)))).mem_of_mem hV
      filter_upwards [hmem] with u hu s
      rw [SetRel.mem_ball, SetRel.mem_inv] at hu
      have hs := hu s
      simpa only [Set.mem_ofPred_eq, ContinuousMap.zero_apply, sub_zero] using hs
    filter_upwards [hq_unif] with u hu
    rw [Seminorm.mem_ball_zero, ← q.norm_toLocalCompletion]
    change ‖q.toLocalCompletion (frechetIntervalIntegral (extendUnitInterval u) 1)‖ < 1
    rw [toLocalCompletion_frechetIntervalIntegral q hq (extendUnitInterval u) 1]
    have hle : ‖∫ s in (0 : ℝ)..1, q.toLocalCompletion (extendUnitInterval u s)‖ ≤
        (1 / 2 : ℝ) * |(1 : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [uIoc_of_le zero_le_one] at hs
      have hsI : s ∈ I := ⟨hs.1.le, hs.2⟩
      rw [extendUnitInterval_apply_mem u hsI, q.norm_toLocalCompletion]
      exact (hu ⟨s, hsI⟩).le
    linarith [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 0)]

/-- Definitional evaluation of `frechetUnitIntegralCLM`. -/
@[simp, grind =]
theorem frechetUnitIntegralCLM_apply [IsUniformAddGroup L] (u : C(I, L)) :
    frechetUnitIntegralCLM u = frechetIntervalIntegral (extendUnitInterval u) 1 := rfl

end UnitIntegralCLM

/-! ### Right evolution curves, Omori–Milnor–Schmeding regularity, and global abelian theorem -/

section TVSCalculators

private theorem continuousAt_of_hasDerivAt {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F]
    {f : ℝ → F} {w : F} {t₀ : ℝ} (hf : HasDerivAt f w t₀) : ContinuousAt f t₀ := by
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS] at hf
  have hzero : ∀ᶠ t : ℝ in 𝓝 t₀, t - t₀ = 0 →
      f t - f t₀ - ContinuousLinearMap.toSpanSingleton ℝ w (t - t₀) = 0 :=
    Filter.Eventually.of_forall fun t ht ↦ by simp [sub_eq_zero.mp ht]
  have htend := (Asymptotics.isLittleOTVS_iff_tendsto_inv_smul hzero).mp hf
  have hmul : Tendsto (fun t : ℝ ↦ (t - t₀) • ((t - t₀)⁻¹ •
      (f t - f t₀ - ContinuousLinearMap.toSpanSingleton ℝ w (t - t₀)))) (𝓝 t₀) (𝓝 0) := by
    simpa using ((continuous_id.sub continuous_const).tendsto' t₀ 0 (by simp)).smul htend
  have hrem : Tendsto (fun t : ℝ ↦ f t - f t₀ - (t - t₀) • w) (𝓝 t₀) (𝓝 0) := by
    refine hmul.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t - t₀ = 0
    · simp [sub_eq_zero.mp ht]
    · simp [smul_inv_smul₀ ht]
  have hlin : Tendsto (fun t : ℝ ↦ (t - t₀) • w) (𝓝 t₀) (𝓝 0) :=
    ((continuous_id.sub continuous_const).smul continuous_const).tendsto' t₀ 0 (by simp)
  have hdiff : Tendsto (fun t : ℝ ↦ f t - f t₀) (𝓝 t₀) (𝓝 0) := by
    simpa [sub_add_cancel] using hrem.add hlin
  rw [ContinuousAt]
  simpa using hdiff.add (tendsto_const_nhds (x := f t₀))

private theorem hasDerivAt_comp_real_tvs {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F]
    {ψ : ℝ → F} {w : F} {f : ℝ → ℝ} {a t₀ : ℝ}
    (hψ : HasDerivAt ψ w (f t₀)) (hf : HasDerivAt f a t₀) :
    HasDerivAt (ψ ∘ f) (a • w) t₀ := by
  have h1 := (hasDerivAt_iff_hasFDerivAt.mp hψ).comp t₀ (hasDerivAt_iff_hasFDerivAt.mp hf)
  rw [hasDerivAt_iff_hasFDerivAt]
  convert h1 using 1
  ext; simp [smul_smul, mul_comm]

private theorem hasDerivAt_add_tvs {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F]
    {f g : ℝ → F} {f' g' : F} {t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) (hg : HasDerivAt g g' t₀) :
    HasDerivAt (fun t ↦ f t + g t) (f' + g') t₀ := by
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS] at hf hg ⊢
  refine (hf.add hg).congr_left fun t ↦ ?_
  simp only [Pi.add_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_add]
  abel

private theorem hasDerivAt_neg_tvs {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {f : ℝ → F} {f' : F} {t₀ : ℝ} (hf : HasDerivAt f f' t₀) :
    HasDerivAt (fun t ↦ -f t) (-f') t₀ := by
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS] at hf ⊢
  have hz1 : ∀ᶠ t : ℝ in 𝓝 t₀, t - t₀ = 0 →
      f t - f t₀ - ContinuousLinearMap.toSpanSingleton ℝ f' (t - t₀) = 0 :=
    Filter.Eventually.of_forall fun t ht ↦ by simp [sub_eq_zero.mp ht]
  have hz2 : ∀ᶠ t : ℝ in 𝓝 t₀, t - t₀ = 0 →
      -f t - -f t₀ - ContinuousLinearMap.toSpanSingleton ℝ (-f') (t - t₀) = 0 :=
    Filter.Eventually.of_forall fun t ht ↦ by simp [sub_eq_zero.mp ht]
  rw [Asymptotics.isLittleOTVS_iff_tendsto_inv_smul hz1] at hf
  rw [Asymptotics.isLittleOTVS_iff_tendsto_inv_smul hz2]
  have hneg := (continuous_neg.tendsto' (0 : F) 0 neg_zero).comp hf
  refine hneg.congr fun t ↦ ?_
  simp only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_neg, smul_sub,
    neg_sub]
  abel

private theorem hasDerivAt_sub_tvs {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {f g : ℝ → F} {f' g' : F} {t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) (hg : HasDerivAt g g' t₀) :
    HasDerivAt (fun t ↦ f t - g t) (f' - g') t₀ := by
  simpa only [sub_eq_add_neg] using hasDerivAt_add_tvs hf (hasDerivAt_neg_tvs hg)

private theorem hasDerivAt_const_tvs {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousSMul ℝ F] (c : F) (t₀ : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ c) 0 t₀ := by
  simpa [hasDerivAt_iff_hasFDerivAt] using hasFDerivAt_const (𝕜 := ℝ) c t₀

private theorem hasDerivAt_add_const_tvs {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F]
    {f : ℝ → F} {f' : F} {t₀ : ℝ} (c : F) (hf : HasDerivAt f f' t₀) :
    HasDerivAt (fun t ↦ f t + c) f' t₀ := by
  simpa using hasDerivAt_add_tvs hf (hasDerivAt_const_tvs c t₀)

private theorem hasDerivAt_sub_const_tvs {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {f : ℝ → F} {f' : F} {t₀ : ℝ} (c : F) (hf : HasDerivAt f f' t₀) :
    HasDerivAt (fun t ↦ f t - c) f' t₀ := by
  simpa using hasDerivAt_sub_tvs hf (hasDerivAt_const_tvs c t₀)

end TVSCalculators

section RegularFrechetLieGroup

/-- A curve `γ : ℝ → G` is a **right evolution curve** for a continuous Lie-algebra curve
`u : C(ℝ, L)` (relative to `tangentEquiv : L ≃L[ℝ] E` and the preferred identity chart
`chartAt E (1 : G)`) if `γ` is continuous, `γ 0 = 1`, and for every `t₀ : ℝ` the right-translated
curve `t ↦ chartAt E (1 : G) (γ t * (γ t₀)⁻¹)` has derivative `tangentEquiv (u t₀)` at `t₀`. -/
def IsRightEvolutionCurve {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {L : Type*} [AddCommMonoid L] [Module ℝ L] [TopologicalSpace L]
    (tangentEquiv : L ≃L[ℝ] E) (u : C(ℝ, L)) (γ : ℝ → G) : Prop :=
  Continuous γ ∧ γ 0 = 1 ∧
    ∀ t₀ : ℝ, HasDerivAt (fun t : ℝ ↦ chartAt E (1 : G) (γ t * (γ t₀)⁻¹))
      (tangentEquiv (u t₀)) t₀

/-- Definitional characterization of `FrechetLie.IsRightEvolutionCurve`. -/
theorem isRightEvolutionCurve_def {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {L : Type*} [AddCommMonoid L] [Module ℝ L] [TopologicalSpace L]
    (tangentEquiv : L ≃L[ℝ] E) (u : C(ℝ, L)) (γ : ℝ → G) :
    IsRightEvolutionCurve tangentEquiv u γ = (Continuous γ ∧ γ 0 = 1 ∧
      ∀ t₀ : ℝ, HasDerivAt (fun t : ℝ ↦ chartAt E (1 : G) (γ t * (γ t₀)⁻¹))
        (tangentEquiv (u t₀)) t₀) :=
  propext Iff.rfl

/-- Equivalence characterization of `FrechetLie.IsRightEvolutionCurve`. -/
@[simp, grind =]
theorem isRightEvolutionCurve_iff {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {L : Type*} [AddCommMonoid L] [Module ℝ L] [TopologicalSpace L]
    {tangentEquiv : L ≃L[ℝ] E} {u : C(ℝ, L)} {γ : ℝ → G} :
    IsRightEvolutionCurve tangentEquiv u γ ↔ Continuous γ ∧ γ 0 = 1 ∧
      ∀ t₀ : ℝ, HasDerivAt (fun t : ℝ ↦ chartAt E (1 : G) (γ t * (γ t₀)⁻¹))
        (tangentEquiv (u t₀)) t₀ :=
  Iff.rfl

/-- Compatibility of $C^1$ curves into a manifold modeled on `E` with a global homeomorphic chart
`chart : G ≃ₜ E`: global Bastiani $C^1$ regularity of `chart ∘ γ` is equivalent to continuity of
`γ` together with everywhere differentiability of `t ↦ chart (γ t)` and continuity of its
velocity curve `dγ : ℝ → E`. -/
theorem contDiff_one_curve_iff_chart {E G : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    [TopologicalSpace G] (chart : G ≃ₜ E) (γ : ℝ → G) :
    BastianiDiff.ContDiff 1 (chart ∘ γ) ↔
      Continuous γ ∧ ∃ dγ : ℝ → E,
        (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ chart (γ s)) (dγ t) t) ∧ Continuous dγ := by
  constructor
  · intro hcd
    have hcont_chart : Continuous (chart ∘ γ) := hcd.continuous
    have hγ_cont : Continuous γ := by
      have hfn : γ = chart.symm ∘ (chart ∘ γ) := funext fun t ↦ (chart.symm_apply_apply (γ t)).symm
      rw [hfn]; exact chart.symm.continuous.comp hcont_chart
    obtain ⟨_, df, hdf_dir, hdf_cont⟩ :=
      BastianiDiff.contDiffOn_one_iff.mp (BastianiDiff.contDiff_iff_contDiffOn_univ.mp hcd)
    refine ⟨hγ_cont, fun t ↦ df t 1, fun t ↦ ?_, ?_⟩
    · have h0 : HasDerivAt (fun τ : ℝ ↦ chart (γ (t + τ))) (df t 1) 0 := by
        simpa [smul_eq_mul, mul_one] using (hdf_dir t trivial).hasDerivAt 1
      have hsub : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
      have hcomp := hasDerivAt_comp_real_tvs (f := fun s : ℝ ↦ s - t) (a := 1)
        (by simpa [sub_self] using h0) hsub
      simpa [Function.comp_def, one_smul, add_sub_cancel] using hcomp
    · exact hdf_cont.comp_continuous (continuous_id.prodMk continuous_const)
        fun _ ↦ ⟨trivial, trivial⟩
  · rintro ⟨hγ_cont, dγ, hdγ_deriv, hdγ_cont⟩
    rw [BastianiDiff.contDiff_iff_contDiffOn_univ, BastianiDiff.contDiffOn_one_iff]
    refine ⟨(chart.continuous.comp hγ_cont).continuousOn,
      fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (dγ t), fun t _ ↦ ?_, ?_⟩
    · rw [BastianiDiff.hasDirectionalDerivAt_iff]; intro v
      have haff : HasDerivAt (fun τ : ℝ ↦ t + τ * v) v 0 := by
        simpa [add_comm, smul_eq_mul] using hasDerivAt_add_const_tvs t
          (hasDerivAt_iff_hasFDerivAt.mpr
            ((ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt (x := (0 : ℝ))))
      have hcomp := hasDerivAt_comp_real_tvs (f := fun τ : ℝ ↦ t + τ * v) (a := v)
        (by simpa using hdγ_deriv t) haff
      simpa [Function.comp_def, smul_eq_mul, ContinuousLinearMap.toSpanSingleton_apply] using hcomp
    · exact (continuous_snd.smul (hdγ_cont.comp continuous_fst)).continuousOn

/-- A **regular Fréchet Lie group** (Omori, Milnor, Schmeding) modeled on `E` with Fréchet Lie
algebra `L` carries a centered identity chart `chartAt E 1 1 = 0`, a tangent identification
`tangentEquiv : L ≃L[ℝ] E`, a Bastiani-smooth exponential map `exp : L → G` generating
one-parameter subgroups with velocity `tangentEquiv v`, unique $C^0$-regular right evolution
`evol : C(ℝ, L) → ℝ → G` whose time-$1$ endpoint `evol₁ : C(I, L) → G` is Bastiani-smooth on the
Fréchet path space `C(I, L)`, and adjoint bracket compatibility tying `L`'s Lie bracket to group
conjugation via
$\left.\frac{d}{ds}\right|_{s=0}\left.\frac{d}{dt}\right|_{t=0}
\varphi_1(\exp(s u)\exp(t v)\exp(s u)^{-1}) = \mathrm{tangentEquiv}(\llbracket u, v \rrbracket)$. -/
class IsRegularFrechetLieGroup (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsFrechetSpace ℝ E] (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G]
    (L : Type*) [LieRing L] [LieAlgebra ℝ L] [UniformSpace L] [IsUniformAddGroup L] : Prop extends
    IsFrechetLieGroup E G, IsFrechetLieAlgebra L where
  /-- The preferred identity chart sends `1 : G` to `0 : E`. -/
  chartAt_one_one : chartAt E (1 : G) 1 = 0
  /-- Existence of tangent identification, smooth exponential, smooth $C^0$-regular evolution,
  and adjoint Lie bracket compatibility with group conjugation. -/
  exists_regular_structure :
    ∃ (tangentEquiv : L ≃L[ℝ] E) (exp : L → G) (evol : C(ℝ, L) → ℝ → G) (evol₁ : C(I, L) → G),
      IsSmooth L E exp ∧ exp 0 = 1 ∧
        (∀ (s t : ℝ) (v : L), exp ((s + t) • v) = exp (s • v) * exp (t • v)) ∧
        (∀ v : L, HasDerivAt (fun t : ℝ ↦ chartAt E (1 : G) (exp (t • v))) (tangentEquiv v) 0) ∧
        (∀ u : C(ℝ, L), IsRightEvolutionCurve tangentEquiv u (evol u) ∧
          ∀ γ : ℝ → G, IsRightEvolutionCurve tangentEquiv u γ → γ = evol u) ∧
        (∀ v : L, evol (ContinuousMap.const ℝ v) 1 = exp v) ∧
        (∀ u : C(I, L), evol₁ u = evol (extendUnitInterval u) 1) ∧
        IsSmooth C(I, L) E evol₁ ∧
        (∀ u v : L, ∃ c : ℝ → E,
          (∀ s : ℝ, HasDerivAt
            (fun t : ℝ ↦ chartAt E (1 : G) (exp (s • u) * exp (t • v) * (exp (s • u))⁻¹))
            (c s) 0) ∧
          HasDerivAt c (tangentEquiv ⁅u, v⁆) 0)

/-- An **infinite-dimensional regular Fréchet Lie group** is a regular Fréchet Lie group whose
Fréchet model space `E` is infinite-dimensional (`¬ Module.Finite ℝ E`). -/
def IsInfiniteDimRegularFrechetLieGroup (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsFrechetSpace ℝ E] (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G]
    (L : Type*) [LieRing L] [LieAlgebra ℝ L] [UniformSpace L] [IsUniformAddGroup L] : Prop :=
  IsRegularFrechetLieGroup E G L ∧ ¬ Module.Finite ℝ E

/-- Definitional characterization of `IsInfiniteDimRegularFrechetLieGroup`. -/
theorem isInfiniteDimRegularFrechetLieGroup_def (E : Type*) [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [IsFrechetSpace ℝ E] (G : Type*) [Group G] [TopologicalSpace G]
    [ChartedSpace E G] (L : Type*) [LieRing L] [LieAlgebra ℝ L] [UniformSpace L]
    [IsUniformAddGroup L] :
    IsInfiniteDimRegularFrechetLieGroup E G L =
      (IsRegularFrechetLieGroup E G L ∧ ¬ Module.Finite ℝ E) :=
  propext Iff.rfl

/-- Equivalence characterization of `IsInfiniteDimRegularFrechetLieGroup`. -/
@[simp, grind =]
theorem isInfiniteDimRegularFrechetLieGroup_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [IsFrechetSpace ℝ E] {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace E G] {L : Type*} [LieRing L] [LieAlgebra ℝ L] [UniformSpace L]
    [IsUniformAddGroup L] :
    IsInfiniteDimRegularFrechetLieGroup E G L ↔
      IsRegularFrechetLieGroup E G L ∧ ¬ Module.Finite ℝ E :=
  Iff.rfl

private theorem hasDerivAt_unique_zero_tvs {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F]
    {g : ℝ → F} {w₁ w₂ : F} (h₁ : HasDerivAt g w₁ 0) (h₂ : HasDerivAt g w₂ 0) :
    w₁ = w₂ := by
  have hdir : ∀ {w : F}, HasDerivAt g w 0 →
      BastianiDiff.HasDirectionalDerivAt g (ContinuousLinearMap.toSpanSingleton ℝ w) 0 := by
    intro w hw
    rw [BastianiDiff.hasDirectionalDerivAt_iff]; intro v
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ • v) v 0 :=
      hasDerivAt_iff_hasFDerivAt.mpr
        ((ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt (x := (0 : ℝ)))
    have hcomp := hasDerivAt_comp_real_tvs (f := fun τ : ℝ ↦ τ • v) (a := v)
      (by simpa using hw) hlin
    simpa [Function.comp_def, zero_add, ContinuousLinearMap.toSpanSingleton_apply] using hcomp
  simpa using DFunLike.congr_fun ((hdir h₁).unique (hdir h₂)) 1

/-- If a regular Fréchet Lie group `G` is commutative (`∀ a b : G, a * b = b * a`), then its
Fréchet Lie algebra `L` is necessarily abelian (`IsLieAbelian L`). -/
theorem IsRegularFrechetLieGroup.isLieAbelian_of_comm {E : Type*} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [hE : IsFrechetSpace ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [UniformSpace L] [IsUniformAddGroup L]
    [hReg : IsRegularFrechetLieGroup E G L] (hcomm : ∀ a b : G, a * b = b * a) :
    IsLieAbelian L := by
  have := hE.t2Space; have := hE.isUniformAddGroup
  obtain ⟨tangentEquiv, exp, _, _, _, _, _, hexp_deriv, _, _, _, _, hbracket⟩ :=
    hReg.exists_regular_structure
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨c, hc_conj, hc_deriv⟩ := hbracket u v
  have hc_const : c = fun _ : ℝ ↦ tangentEquiv v := by
    funext s
    have hconj : (fun t : ℝ ↦ chartAt E (1 : G) (exp (s • u) * exp (t • v) * (exp (s • u))⁻¹)) =
        fun t : ℝ ↦ chartAt E (1 : G) (exp (t • v)) := by
      funext t
      rw [hcomm (exp (s • u)) (exp (t • v)), mul_inv_cancel_right]
    have hs := hc_conj s
    rw [hconj] at hs
    exact hasDerivAt_unique_zero_tvs hs (hexp_deriv v)
  rw [hc_const] at hc_deriv
  have hzero : tangentEquiv ⁅u, v⁆ = 0 :=
    hasDerivAt_unique_zero_tvs hc_deriv (hasDerivAt_const_tvs (tangentEquiv v) 0)
  exact tangentEquiv.injective (hzero.trans (map_zero tangentEquiv).symm)

/-- **Uniqueness of the Lie algebra up to continuous Lie algebra isomorphism**: if a Fréchet Lie
group `G` is regular with respect to two Fréchet Lie algebras `L₁` and `L₂`, then there exists a
continuous linear equivalence `ψ : L₁ ≃L[ℝ] L₂` preserving the Lie bracket. -/
theorem IsRegularFrechetLieGroup.exists_continuousLieEquiv {E : Type*} [AddCommGroup E]
    [Module ℝ E] [UniformSpace E] [hE : IsFrechetSpace ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {L₁ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁] [UniformSpace L₁] [IsUniformAddGroup L₁]
    {L₂ : Type*} [LieRing L₂] [LieAlgebra ℝ L₂] [UniformSpace L₂] [IsUniformAddGroup L₂]
    [hReg₁ : IsRegularFrechetLieGroup E G L₁] [hReg₂ : IsRegularFrechetLieGroup E G L₂] :
    ∃ ψ : L₁ ≃L[ℝ] L₂, ∀ u v : L₁, ψ ⁅u, v⁆ = ⁅ψ u, ψ v⁆ := by
  have := hE.t2Space; have := hE.isUniformAddGroup
  obtain ⟨ι₁, exp₁, _, _, hexp₁_sm, hexp₁_zero, hexp₁_add, hexp₁_deriv, _, _, _, _, hbracket₁⟩ :=
    hReg₁.exists_regular_structure
  obtain ⟨ι₂, exp₂, evol₂, _, hexp₂_sm, hexp₂_zero, hexp₂_add, hexp₂_deriv, hevol₂_spec, _, _, _,
    hbracket₂⟩ := hReg₂.exists_regular_structure
  let ψ : L₁ ≃L[ℝ] L₂ := ι₁.trans ι₂.symm
  have hι_ψ : ∀ v : L₁, ι₂ (ψ v) = ι₁ v := fun v ↦ ι₂.apply_symm_apply (ι₁ v)
  have hexp_eq : ∀ (v : L₁) (t : ℝ), exp₁ (t • v) = exp₂ (t • ψ v) := by
    intro v
    have hcurve₁ : IsRightEvolutionCurve ι₂ (ContinuousMap.const ℝ (ψ v))
        (fun t : ℝ ↦ exp₁ (t • v)) := by
      refine isRightEvolutionCurve_iff.mpr
        ⟨hexp₁_sm.continuous.comp (continuous_id.smul continuous_const),
          by simp [hexp₁_zero], fun t₀ ↦ ?_⟩
      have hfn : (fun t : ℝ ↦ chartAt E (1 : G) (exp₁ (t • v) * (exp₁ (t₀ • v))⁻¹)) =
          fun t : ℝ ↦ chartAt E (1 : G) (exp₁ ((t - t₀) • v)) := by
        funext t
        have hinv : (exp₁ (t₀ • v))⁻¹ = exp₁ ((-t₀) • v) :=
          (eq_inv_iff_mul_eq_one.mpr (by rw [← hexp₁_add, neg_add_cancel, zero_smul,
            hexp₁_zero])).symm
        rw [hinv, ← hexp₁_add, sub_eq_add_neg]
      rw [hfn]
      have hsub : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
      have hcomp := hasDerivAt_comp_real_tvs (f := fun t : ℝ ↦ t - t₀) (a := 1)
        (by simpa [sub_self] using hexp₁_deriv v) hsub
      simpa [Function.comp_def, one_smul, ContinuousMap.const_apply, hι_ψ] using hcomp
    have hcurve₂ : IsRightEvolutionCurve ι₂ (ContinuousMap.const ℝ (ψ v))
        (fun t : ℝ ↦ exp₂ (t • ψ v)) := by
      refine isRightEvolutionCurve_iff.mpr
        ⟨hexp₂_sm.continuous.comp (continuous_id.smul continuous_const),
          by simp [hexp₂_zero], fun t₀ ↦ ?_⟩
      have hfn : (fun t : ℝ ↦ chartAt E (1 : G) (exp₂ (t • ψ v) * (exp₂ (t₀ • ψ v))⁻¹)) =
          fun t : ℝ ↦ chartAt E (1 : G) (exp₂ ((t - t₀) • ψ v)) := by
        funext t
        have hinv : (exp₂ (t₀ • ψ v))⁻¹ = exp₂ ((-t₀) • ψ v) :=
          (eq_inv_iff_mul_eq_one.mpr (by rw [← hexp₂_add, neg_add_cancel, zero_smul,
            hexp₂_zero])).symm
        rw [hinv, ← hexp₂_add, sub_eq_add_neg]
      rw [hfn]
      have hsub : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
      have hcomp := hasDerivAt_comp_real_tvs (f := fun t : ℝ ↦ t - t₀) (a := 1)
        (by simpa [sub_self] using hexp₂_deriv (ψ v)) hsub
      simpa [Function.comp_def, one_smul, ContinuousMap.const_apply] using hcomp
    have h1 := (hevol₂_spec (ContinuousMap.const ℝ (ψ v))).2 _ hcurve₁
    have h2 := (hevol₂_spec (ContinuousMap.const ℝ (ψ v))).2 _ hcurve₂
    exact fun t ↦ congrFun (h1.trans h2.symm) t
  refine ⟨ψ, fun u v ↦ ?_⟩
  obtain ⟨c₁, hc₁_conj, hc₁_deriv⟩ := hbracket₁ u v
  obtain ⟨c₂, hc₂_conj, hc₂_deriv⟩ := hbracket₂ (ψ u) (ψ v)
  have hc_eq : c₁ = c₂ := by
    funext s
    have hfun : (fun t : ℝ ↦ chartAt E (1 : G) (exp₁ (s • u) * exp₁ (t • v) * (exp₁ (s • u))⁻¹)) =
        fun t : ℝ ↦ chartAt E (1 : G)
          (exp₂ (s • ψ u) * exp₂ (t • ψ v) * (exp₂ (s • ψ u))⁻¹) := by
      funext t; rw [hexp_eq u s, hexp_eq v t]
    have hs := hc₁_conj s
    rw [hfun] at hs
    exact hasDerivAt_unique_zero_tvs hs (hc₂_conj s)
  rw [hc_eq] at hc₁_deriv
  have hlie_E : ι₁ ⁅u, v⁆ = ι₂ ⁅ψ u, ψ v⁆ := hasDerivAt_unique_zero_tvs hc₁_deriv hc₂_deriv
  exact ι₂.injective ((hι_ψ ⁅u, v⁆).trans hlie_E)

private theorem eq_const_of_hasDerivAt_zero_frechet {L : Type*} [AddCommGroup L] [Module ℝ L]
    [UniformSpace L] [hL : IsFrechetSpace ℝ L] {φ : ℝ → L}
    (hφ : ∀ t : ℝ, HasDerivAt φ 0 t) (t : ℝ) : φ t = φ 0 := by
  have := hL.isUniformAddGroup; have := hL.t2Space
  by_contra hne
  have hsub : φ t - φ 0 ≠ 0 := sub_ne_zero.mpr hne
  have h0 : ∀ q : Seminorm ℝ L, Continuous q → q (φ t - φ 0) = 0 := fun q hq ↦ by
    rw [← q.norm_toLocalCompletion, map_sub]
    let π : L →L[ℝ] q.LocalCompletion := ⟨q.toLocalCompletion, q.continuous_toLocalCompletion hq⟩
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun r ↦ π (φ r)) 0 s := fun s _ ↦ by
      have hs := hφ s
      rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS] at hs ⊢
      have hz : ∀ᶠ r : ℝ in 𝓝 s, r - s = 0 →
          φ r - φ s - ContinuousLinearMap.toSpanSingleton ℝ (0 : L) (r - s) = 0 :=
        Filter.Eventually.of_forall fun r hr ↦ by simp [sub_eq_zero.mp hr]
      have hz' : ∀ᶠ r : ℝ in 𝓝 s, r - s = 0 →
          π (φ r) - π (φ s) -
            ContinuousLinearMap.toSpanSingleton ℝ (0 : q.LocalCompletion) (r - s) = 0 :=
        Filter.Eventually.of_forall fun r hr ↦ by simp [sub_eq_zero.mp hr]
      rw [Asymptotics.isLittleOTVS_iff_tendsto_inv_smul hz] at hs
      rw [Asymptotics.isLittleOTVS_iff_tendsto_inv_smul hz']
      exact ((π.continuous.tendsto' 0 0 (map_zero π)).comp hs).congr fun r ↦ by
        simp [map_smul, map_sub]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (intervalIntegrable_const (μ := volume))
    rw [intervalIntegral.integral_zero] at hftc
    simpa [π, sub_eq_zero, norm_eq_zero] using hftc.symm
  obtain ⟨⟨q, hq⟩, hne_q⟩ :=
    (PolynormableSpace.withSeminorms ℝ L).separating_of_T1 _ hsub
  exact hne_q (h0 q hq)

/-- **Global abelian regularity theorem**: if `G` carries a global homeomorphic chart
`chart : G ≃ₜ E` sending `1 ↦ 0` into a real Fréchet space `E`, `L` is an abelian Fréchet Lie
algebra (`IsLieAbelian L`), and mutually inverse bijections `exp : L → G` and `log : G → L`
satisfy `exp (u + v) = exp u * exp v`, Bastiani smoothness in the chart `chart`, and
`tangentEquiv : L ≃L[ℝ] E` as derivative of `chart ∘ exp` at `0`, then `G` is a **regular
Fréchet Lie group** (`IsRegularFrechetLieGroup E G L`) with explicit evolution
`evol u t = exp (frechetIntervalIntegral u t)`. -/
theorem isRegularFrechetLieGroup_of_globalLogEquiv {E G L : Type*}
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [hE : IsFrechetSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [LieRing L] [LieAlgebra ℝ L] [UniformSpace L] [IsUniformAddGroup L] [hL : IsFrechetLieAlgebra L]
    [IsLieAbelian L]
    (chart : G ≃ₜ E) (hchart_atlas : atlas E G = {chart.toOpenPartialHomeomorph})
    (hchart_at : ∀ g : G, chartAt E g = chart.toOpenPartialHomeomorph) (hchart_one : chart 1 = 0)
    (exp : L → G) (log : G → L) (hlog_exp : ∀ v : L, log (exp v) = v)
    (hexp_log : ∀ g : G, exp (log g) = g) (hexp_add : ∀ u v : L, exp (u + v) = exp u * exp v)
    (hexp_smooth : BastianiDiff.ContDiff ⊤ (fun v : L ↦ chart (exp v)))
    (hlog_smooth : BastianiDiff.ContDiff ⊤ (fun x : E ↦ log (chart.symm x)))
    (tangentEquiv : L ≃L[ℝ] E)
    (htangent : BastianiDiff.HasDirectionalDerivAt (fun v : L ↦ chart (exp v))
      tangentEquiv.toContinuousLinearMap 0) :
    IsRegularFrechetLieGroup E G L := by
  have := hE.isUniformAddGroup; have := hE.t2Space
  have := hL.isUniformAddGroup; have := hL.t2Space
  have hexp_zero : exp 0 = 1 := by
    have h0 := hexp_add 0 0; rw [add_zero] at h0
    exact mul_left_cancel (a := exp 0) (by rw [← h0, mul_one])
  have hlog_one : log 1 = 0 := by rw [← hexp_zero, hlog_exp]
  have hlog_mul : ∀ a b : G, log (a * b) = log a + log b := fun a b ↦ by
    rw [← hexp_log a, ← hexp_log b, ← hexp_add, hlog_exp, hlog_exp, hlog_exp]
  have hlog_inv : ∀ a : G, log a⁻¹ = -log a := fun a ↦ by
    have h := hlog_mul a a⁻¹; rw [mul_inv_cancel, hlog_one] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have hlog_div : ∀ a b : G, log (a * b⁻¹) = log a - log b := fun a b ↦ by
    rw [hlog_mul, hlog_inv, sub_eq_add_neg]
  have hmfld : IsSmoothFrechetManifold E G := by
    refine ⟨⟨fun {e e'} he he' ↦ ?_⟩⟩
    rw [hchart_atlas, mem_singleton_iff] at he he'; subst he; subst he'
    rw [mem_bastianiSmoothGroupoid_iff]
    have hsrc : (chart.toOpenPartialHomeomorph.symm ≫ₕ chart.toOpenPartialHomeomorph).source =
        Set.univ := by simp
    have htgt : (chart.toOpenPartialHomeomorph.symm ≫ₕ chart.toOpenPartialHomeomorph).target =
        Set.univ := by simp
    have heq_id : (chart.toOpenPartialHomeomorph.symm ≫ₕ chart.toOpenPartialHomeomorph : E → E) =
        id := funext fun x ↦ chart.apply_symm_apply x
    have hsymm_id :
        ((chart.toOpenPartialHomeomorph.symm ≫ₕ chart.toOpenPartialHomeomorph).symm : E → E) =
          id := funext fun x ↦ chart.apply_symm_apply x
    rw [hsrc, htgt, heq_id, hsymm_id]
    exact ⟨BastianiDiff.ContDiff.id.contDiffOn, BastianiDiff.ContDiff.id.contDiffOn⟩
  have hlie_grp : IsFrechetLieGroup E G := by
    refine { toIsSmoothFrechetManifold := hmfld, isSmooth_div := ?_ }
    let instCS : ChartedSpace (E × E) (G × G) := prodChartedSpaceDirect (E := E) (F := E) G G
    rw [isSmooth_iff]; intro p
    have hdiv_coord : (fun xy : E × E ↦ chart (chart.symm xy.1 * (chart.symm xy.2)⁻¹)) =
        (fun v : L ↦ chart (exp v)) ∘
          (fun xy : E × E ↦ log (chart.symm xy.1) - log (chart.symm xy.2)) := by
      funext xy; dsimp only [Function.comp_def]; rw [← hlog_div, hexp_log]
    have hsub_smooth : BastianiDiff.ContDiff ⊤
        (fun xy : E × E ↦ log (chart.symm xy.1) - log (chart.symm xy.2)) :=
      BastianiDiff.contDiff_iff_contDiffOn_univ.mpr
        (((BastianiDiff.contDiff_iff_contDiffOn_univ.mp hlog_smooth).comp_clm
            (ContinuousLinearMap.fst ℝ E E) (mapsTo_univ _ _)).sub
          ((BastianiDiff.contDiff_iff_contDiffOn_univ.mp hlog_smooth).comp_clm
            (ContinuousLinearMap.snd ℝ E E) (mapsTo_univ _ _)))
    have hdiv_smooth : BastianiDiff.ContDiff ⊤
        (fun xy : E × E ↦ chart (chart.symm xy.1 * (chart.symm xy.2)⁻¹)) := by
      rw [hdiv_coord]; exact hexp_smooth.comp hsub_smooth
    have hdiv_cont : Continuous (fun q : G × G ↦ q.1 * q.2⁻¹) := by
      have hfn : (fun q : G × G ↦ q.1 * q.2⁻¹) =
          fun q ↦ chart.symm (chart (chart.symm (chart q.1) * (chart.symm (chart q.2))⁻¹)) := by
        funext q; simp
      rw [hfn]
      exact chart.symm.continuous.comp
        (hdiv_smooth.continuous.comp (chart.continuous.prodMap chart.continuous))
    refine ⟨hdiv_cont.continuousAt, Set.univ, isOpen_univ, trivial,
      by simp [prodChartedSpaceDirect_chartAt, hchart_at], ?_⟩
    have himg : (@chartAt (E × E) _ (G × G) _ instCS p) '' Set.univ = Set.univ := by
      rw [prodChartedSpaceDirect_chartAt, hchart_at, hchart_at]
      ext ⟨a, b⟩; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(chart.symm a, chart.symm b), trivial, by simp⟩⟩
    rw [himg]
    have hfun_eq : (chartAt E (p.1 * p.2⁻¹) ∘ (fun q : G × G ↦ q.1 * q.2⁻¹) ∘
        (@chartAt (E × E) _ (G × G) _ instCS p).symm) =
        fun xy : E × E ↦ chart (chart.symm xy.1 * (chart.symm xy.2)⁻¹) := by
      rw [prodChartedSpaceDirect_chartAt, hchart_at, hchart_at, hchart_at]; funext xy; simp
    rw [hfun_eq]; exact BastianiDiff.contDiff_iff_contDiffOn_univ.mp hdiv_smooth
  have hexp_cont : Continuous exp := by
    have hfn : exp = chart.symm ∘ (fun v : L ↦ chart (exp v)) :=
      funext fun v ↦ (chart.symm_apply_apply _).symm
    rw [hfn]; exact chart.symm.continuous.comp hexp_smooth.continuous
  have hexp_isSmooth : IsSmooth L E exp := by
    rw [isSmooth_iff]; intro v
    refine ⟨hexp_cont.continuousAt, Set.univ, isOpen_univ, trivial,
      by simp [chartAt_self_eq, hchart_at], ?_⟩
    rw [BastianiDiff.contDiff_iff_contDiffOn_univ] at hexp_smooth
    simpa [chartAt_self_eq, hchart_at, Function.comp_def] using hexp_smooth
  let evol : C(ℝ, L) → ℝ → G := fun u t ↦ exp (frechetIntervalIntegral u t)
  let evol₁ : C(I, L) → G := fun u ↦ exp (frechetUnitIntegralCLM u)
  have hevol_cont : ∀ u : C(ℝ, L), Continuous (evol u) := fun u ↦
    hexp_cont.comp (continuous_iff_continuousAt.mpr
      fun t₀ ↦ continuousAt_of_hasDerivAt (hasDerivAt_frechetIntervalIntegral u t₀))
  have hchain_chart_exp : ∀ {ψ : ℝ → L} {w : L} {t₀ : ℝ},
      ψ t₀ = 0 → HasDerivAt ψ w t₀ →
        HasDerivAt (fun t : ℝ ↦ chart (exp (ψ t))) (tangentEquiv w) t₀ := by
    intro ψ w t₀ hψ0 hψ
    have hcd1 : BastianiDiff.ContDiffOn 1 (fun v : L ↦ chart (exp v)) Set.univ :=
      (BastianiDiff.contDiff_iff_contDiffOn_univ.mp hexp_smooth).of_le le_top
    obtain ⟨_, dce, hdce_deriv, hdce_cont⟩ := BastianiDiff.contDiffOn_one_iff.mp hcd1
    have hdce0 : dce 0 = tangentEquiv.toContinuousLinearMap :=
      (hdce_deriv 0 trivial).unique htangent
    have hψ_dir : BastianiDiff.HasDirectionalDerivAt ψ
        (ContinuousLinearMap.toSpanSingleton ℝ w) t₀ := by
      rw [BastianiDiff.hasDirectionalDerivAt_iff]; intro s
      have haff : HasDerivAt (fun τ : ℝ ↦ t₀ + τ * s) s 0 := by
        simpa [add_comm, smul_eq_mul] using hasDerivAt_add_const_tvs t₀
          (hasDerivAt_iff_hasFDerivAt.mpr
            ((ContinuousLinearMap.toSpanSingleton ℝ s).hasFDerivAt (x := (0 : ℝ))))
      have hcomp := hasDerivAt_comp_real_tvs (f := fun τ : ℝ ↦ t₀ + τ * s) (a := s)
        (by simpa using hψ) haff
      simpa [Function.comp_def, smul_eq_mul, ContinuousLinearMap.toSpanSingleton_apply] using hcomp
    have h1 := (hψ_dir.comp univ_mem hdce_deriv hdce_cont).hasDerivAt 1
    rw [hψ0, hdce0] at h1
    have hsub : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
    have hshift := hasDerivAt_comp_real_tvs (f := fun t : ℝ ↦ t - t₀) (a := 1)
      (by simpa [sub_self] using h1) hsub
    simpa [Function.comp_def, one_smul, add_sub_cancel] using hshift
  have hchain_log_chart : ∀ {η : ℝ → E} {y : E} {t₀ : ℝ},
      η t₀ = 0 → HasDerivAt η y t₀ →
        HasDerivAt (fun t : ℝ ↦ log (chart.symm (η t))) (tangentEquiv.symm y) t₀ := by
    intro η y t₀ hη0 hη
    have hcd1 : BastianiDiff.ContDiffOn 1 (fun x : E ↦ log (chart.symm x)) Set.univ :=
      (BastianiDiff.contDiff_iff_contDiffOn_univ.mp hlog_smooth).of_le le_top
    obtain ⟨_, dlog, hdlog_deriv, hdlog_cont⟩ := BastianiDiff.contDiffOn_one_iff.mp hcd1
    have hid_comp : BastianiDiff.HasDirectionalDerivAt
        ((fun x : E ↦ log (chart.symm x)) ∘ (fun v : L ↦ chart (exp v)))
        ((dlog 0).comp tangentEquiv.toContinuousLinearMap) 0 := by
      have h0 : chart (exp 0) = 0 := by rw [hexp_zero, hchart_one]
      simpa only [h0] using htangent.comp univ_mem hdlog_deriv hdlog_cont
    have hid_fn : ((fun x : E ↦ log (chart.symm x)) ∘ (fun v : L ↦ chart (exp v))) = id := by
      funext v; simp [hlog_exp]
    rw [hid_fn] at hid_comp
    have hcomp_eq : (dlog 0).comp tangentEquiv.toContinuousLinearMap = ContinuousLinearMap.id ℝ L :=
      hid_comp.unique (BastianiDiff.HasDirectionalDerivAt.id 0)
    have hdlog0 : dlog 0 = tangentEquiv.symm.toContinuousLinearMap := by
      ext z; simpa using DFunLike.congr_fun hcomp_eq (tangentEquiv.symm z)
    have hη_dir : BastianiDiff.HasDirectionalDerivAt η
        (ContinuousLinearMap.toSpanSingleton ℝ y) t₀ := by
      rw [BastianiDiff.hasDirectionalDerivAt_iff]; intro s
      have haff : HasDerivAt (fun τ : ℝ ↦ t₀ + τ * s) s 0 := by
        simpa [add_comm, smul_eq_mul] using hasDerivAt_add_const_tvs t₀
          (hasDerivAt_iff_hasFDerivAt.mpr
            ((ContinuousLinearMap.toSpanSingleton ℝ s).hasFDerivAt (x := (0 : ℝ))))
      have hcomp := hasDerivAt_comp_real_tvs (f := fun τ : ℝ ↦ t₀ + τ * s) (a := s)
        (by simpa using hη) haff
      simpa [Function.comp_def, smul_eq_mul, ContinuousLinearMap.toSpanSingleton_apply] using hcomp
    have h1 := (hη_dir.comp univ_mem hdlog_deriv hdlog_cont).hasDerivAt 1
    rw [hη0, hdlog0] at h1
    have hsub : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
    have hshift := hasDerivAt_comp_real_tvs (f := fun t : ℝ ↦ t - t₀) (a := 1)
      (by simpa [sub_self] using h1) hsub
    simpa [Function.comp_def, one_smul, add_sub_cancel] using hshift
  refine ⟨by simp [hchart_at, hchart_one],
    ⟨tangentEquiv, exp, evol, evol₁, hexp_isSmooth, hexp_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s t v; rw [add_smul, hexp_add]
  · intro v
    have hd := htangent.hasDerivAt v
    simp only [zero_add, ContinuousLinearEquiv.coe_coe] at hd
    simpa only [hchart_at, Homeomorph.toOpenPartialHomeomorph_apply] using hd
  · intro u
    refine ⟨⟨hevol_cont u, by simp [evol, hexp_zero], fun t₀ ↦ ?_⟩, fun γ hγ ↦ ?_⟩
    · have hfn : (fun t : ℝ ↦ chartAt E (1 : G) (evol u t * (evol u t₀)⁻¹)) =
          fun t : ℝ ↦
            chart (exp (frechetIntervalIntegral u t - frechetIntervalIntegral u t₀)) := by
        funext t; simp only [hchart_at, Homeomorph.toOpenPartialHomeomorph_apply, evol]
        have hinv :
            (exp (frechetIntervalIntegral u t₀))⁻¹ = exp (-frechetIntervalIntegral u t₀) :=
          (eq_inv_iff_mul_eq_one.mpr (by rw [← hexp_add, neg_add_cancel, hexp_zero])).symm
        rw [hinv, ← hexp_add, sub_eq_add_neg]
      rw [hfn]
      exact hchain_chart_exp (sub_self _)
        (hasDerivAt_sub_const_tvs (frechetIntervalIntegral u t₀)
          (hasDerivAt_frechetIntervalIntegral u t₀))
    · funext t
      let φ : ℝ → L := fun s ↦ log (γ s) - frechetIntervalIntegral u s
      have hφ_deriv : ∀ t₀ : ℝ, HasDerivAt φ 0 t₀ := fun t₀ ↦ by
        have hγ_t₀ := hγ.2.2 t₀
        simp only [hchart_at, Homeomorph.toOpenPartialHomeomorph_apply] at hγ_t₀
        have hη0 : chart (γ t₀ * (γ t₀)⁻¹) = 0 := by rw [mul_inv_cancel, hchart_one]
        have hlog_diff := hchain_log_chart hη0 hγ_t₀
        simp only [chart.symm_apply_apply, hlog_div,
          ContinuousLinearEquiv.symm_apply_apply] at hlog_diff
        have hlog_γ : HasDerivAt (fun s : ℝ ↦ log (γ s)) (u t₀) t₀ := by
          simpa [sub_add_cancel] using hasDerivAt_add_const_tvs (log (γ t₀)) hlog_diff
        simpa [φ, sub_self] using
          hasDerivAt_sub_tvs hlog_γ (hasDerivAt_frechetIntervalIntegral u t₀)
      have hφ_eq := eq_const_of_hasDerivAt_zero_frechet hφ_deriv t
      have hφ0 : φ 0 = 0 := by simp [φ, hγ.2.1, hlog_one]
      have hlog_eq : log (γ t) = frechetIntervalIntegral u t := sub_eq_zero.mp (hφ_eq.trans hφ0)
      rw [← hexp_log (γ t), hlog_eq]
  · intro v; simp [evol]
  · intro u; simp [evol, evol₁, frechetUnitIntegralCLM_apply]
  · have hF_C : IsFrechetSpace ℝ C(I, L) := isFrechetSpace_continuousMap_compact
    have := hF_C.isUniformAddGroup
    have hcd : BastianiDiff.ContDiff ⊤ (frechetUnitIntegralCLM (L := L)) :=
      BastianiDiff.ContDiff.clm (frechetUnitIntegralCLM (L := L))
    have hclm : IsSmooth C(I, L) L (frechetUnitIntegralCLM : C(I, L) → L) :=
      isSmooth_vectorSpace_iff.mpr hcd
    exact hexp_isSmooth.comp hclm
  · intro u v
    refine ⟨fun _ ↦ tangentEquiv v, fun s ↦ ?_, ?_⟩
    · have hfn : (fun t : ℝ ↦ chartAt E (1 : G) (exp (s • u) * exp (t • v) * (exp (s • u))⁻¹)) =
          fun t : ℝ ↦ chart (exp (t • v)) := by
        funext t
        simp only [hchart_at, Homeomorph.toOpenPartialHomeomorph_apply]
        rw [← hexp_add, add_comm, hexp_add, mul_inv_cancel_right]
      rw [hfn]
      have hd := htangent.hasDerivAt v
      simpa only [zero_add, ContinuousLinearEquiv.coe_coe] using hd
    · rw [trivial_lie_zero, map_zero]
      exact hasDerivAt_const_tvs (tangentEquiv v) 0

end RegularFrechetLieGroup

/-! ### Non-degenerate infinite-dimensional witness and sharpness counterexample -/

section Witnesses

/-- Infinite-dimensional non-normed positive witness: the multiplicative group
`Multiplicative (ℕ → ℝ)` (equipped with the product Fréchet topology via `Multiplicative.toAdd`)
is an **infinite-dimensional regular Fréchet Lie group** modeled on `ℕ → ℝ` with abelian Fréchet
Lie algebra `AbelianFrechetLie (ℕ → ℝ)`. -/
theorem isInfiniteDimRegularFrechetLieGroup_natPi_multiplicative :
    let tG : TopologicalSpace (Multiplicative (ℕ → ℝ)) :=
      TopologicalSpace.induced Multiplicative.toAdd inferInstance
    let chart : @Homeomorph (Multiplicative (ℕ → ℝ)) (ℕ → ℝ) tG _ :=
      { toFun := Multiplicative.toAdd, invFun := Multiplicative.ofAdd,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        continuous_toFun := continuous_induced_dom,
        continuous_invFun := continuous_induced_rng.mpr continuous_id }
    let csG : @ChartedSpace (ℕ → ℝ) _ (Multiplicative (ℕ → ℝ)) tG :=
      chart.toOpenPartialHomeomorph.singletonChartedSpace rfl
    have : IsFrechetSpace ℝ ℝ := IsFrechetSpace.of_normed
    have hNat : IsFrechetSpace ℝ (ℕ → ℝ) := IsFrechetSpace.pi (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ)
    have huagL : IsUniformAddGroup (AbelianFrechetLie (ℕ → ℝ)) :=
      (AbelianFrechetLie.instIsFrechetLieAlgebra (E := ℕ → ℝ)).isUniformAddGroup
    @IsInfiniteDimRegularFrechetLieGroup (ℕ → ℝ) _ _ _ hNat (Multiplicative (ℕ → ℝ)) _ tG csG
      (AbelianFrechetLie (ℕ → ℝ)) _ _ _ huagL := by
  let tG : TopologicalSpace (Multiplicative (ℕ → ℝ)) :=
    TopologicalSpace.induced Multiplicative.toAdd inferInstance
  let chart : @Homeomorph (Multiplicative (ℕ → ℝ)) (ℕ → ℝ) tG _ :=
    { toFun := Multiplicative.toAdd, invFun := Multiplicative.ofAdd,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      continuous_toFun := continuous_induced_dom,
      continuous_invFun := continuous_induced_rng.mpr continuous_id }
  let csG : @ChartedSpace (ℕ → ℝ) _ (Multiplicative (ℕ → ℝ)) tG :=
    chart.toOpenPartialHomeomorph.singletonChartedSpace rfl
  have : IsFrechetSpace ℝ ℝ := IsFrechetSpace.of_normed
  have hNat : IsFrechetSpace ℝ (ℕ → ℝ) := IsFrechetSpace.pi (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ)
  have huagL : IsUniformAddGroup (AbelianFrechetLie (ℕ → ℝ)) :=
    (AbelianFrechetLie.instIsFrechetLieAlgebra (E := ℕ → ℝ)).isUniformAddGroup
  refine ⟨?_, fun _ ↦ ?_⟩
  · exact @isRegularFrechetLieGroup_of_globalLogEquiv (ℕ → ℝ) (Multiplicative (ℕ → ℝ))
      (AbelianFrechetLie (ℕ → ℝ)) _ _ _ hNat _ tG csG _ _ _ huagL _ _ chart rfl (fun _ ↦ rfl) rfl
      (fun v ↦ Multiplicative.ofAdd v.toVec) (fun g ↦ ⟨Multiplicative.toAdd g⟩)
      (fun ⟨_⟩ ↦ rfl) (fun _ ↦ rfl)
      (fun _ _ ↦ rfl)
      (BastianiDiff.ContDiff.clm (AbelianFrechetLie.toVecCLE (ℕ → ℝ)).toContinuousLinearMap)
      (BastianiDiff.ContDiff.clm (AbelianFrechetLie.toVecCLE (ℕ → ℝ)).symm.toContinuousLinearMap)
      (AbelianFrechetLie.toVecCLE (ℕ → ℝ))
      (BastianiDiff.HasDirectionalDerivAt.clm
        (AbelianFrechetLie.toVecCLE (ℕ → ℝ)).toContinuousLinearMap 0)
  · exact Module.Finite.not_linearIndependent_of_infinite _ (Pi.linearIndependent_single_one ℕ ℝ)

/-- Sharpness separation for `IsRightEvolutionCurve`: on `Multiplicative (ℕ → ℝ)`, the shifted
curve `γ(t) = exp ((1 + t) • v)` for `v ≠ 0` is continuous and satisfies the right-evolution ODE
`d/dt|_{t=t₀} chart(γ(t) γ(t₀)⁻¹) = tangentEquiv (u t₀)` everywhere, yet violates `γ 0 = 1` and
hence is not a right evolution curve. -/
theorem not_isRightEvolutionCurve_shifted_natPi :
    let tG : TopologicalSpace (Multiplicative (ℕ → ℝ)) :=
      TopologicalSpace.induced Multiplicative.toAdd inferInstance
    let chart : @Homeomorph (Multiplicative (ℕ → ℝ)) (ℕ → ℝ) tG _ :=
      { toFun := Multiplicative.toAdd, invFun := Multiplicative.ofAdd,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        continuous_toFun := continuous_induced_dom,
        continuous_invFun := continuous_induced_rng.mpr continuous_id }
    let csG : @ChartedSpace (ℕ → ℝ) _ (Multiplicative (ℕ → ℝ)) tG :=
      chart.toOpenPartialHomeomorph.singletonChartedSpace rfl
    let v : AbelianFrechetLie (ℕ → ℝ) := ⟨fun _ ↦ 1⟩
    let u : C(ℝ, AbelianFrechetLie (ℕ → ℝ)) := ContinuousMap.const ℝ v
    let γ : ℝ → Multiplicative (ℕ → ℝ) := fun t ↦ Multiplicative.ofAdd ((1 + t) • v.toVec)
    @Continuous ℝ (Multiplicative (ℕ → ℝ)) _ tG γ ∧
      (∀ t₀ : ℝ, HasDerivAt
        (fun t : ℝ ↦ @chartAt (ℕ → ℝ) _ (Multiplicative (ℕ → ℝ)) tG csG 1 (γ t * (γ t₀)⁻¹))
        (AbelianFrechetLie.toVecCLE (ℕ → ℝ) (u t₀)) t₀) ∧
      ¬ @IsRightEvolutionCurve (ℕ → ℝ) _ _ _ _ (Multiplicative (ℕ → ℝ)) _ tG csG
        (AbelianFrechetLie (ℕ → ℝ)) _ _ _ (AbelianFrechetLie.toVecCLE (ℕ → ℝ)) u γ := by
  let tG : TopologicalSpace (Multiplicative (ℕ → ℝ)) :=
    TopologicalSpace.induced Multiplicative.toAdd inferInstance
  let chart : @Homeomorph (Multiplicative (ℕ → ℝ)) (ℕ → ℝ) tG _ :=
    { toFun := Multiplicative.toAdd, invFun := Multiplicative.ofAdd,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      continuous_toFun := continuous_induced_dom,
      continuous_invFun := continuous_induced_rng.mpr continuous_id }
  let csG : @ChartedSpace (ℕ → ℝ) _ (Multiplicative (ℕ → ℝ)) tG :=
    chart.toOpenPartialHomeomorph.singletonChartedSpace rfl
  let v : AbelianFrechetLie (ℕ → ℝ) := ⟨fun _ ↦ 1⟩
  let u : C(ℝ, AbelianFrechetLie (ℕ → ℝ)) := ContinuousMap.const ℝ v
  let γ : ℝ → Multiplicative (ℕ → ℝ) := fun t ↦ Multiplicative.ofAdd ((1 + t) • v.toVec)
  have hcont : @Continuous ℝ (Multiplicative (ℕ → ℝ)) _ tG γ := by
    change @Continuous ℝ (Multiplicative (ℕ → ℝ)) _
      (TopologicalSpace.induced Multiplicative.toAdd inferInstance) γ
    rw [continuous_induced_rng]
    exact (continuous_const.add continuous_id).smul continuous_const
  have hode : ∀ t₀ : ℝ, HasDerivAt
      (fun t : ℝ ↦ @chartAt (ℕ → ℝ) _ (Multiplicative (ℕ → ℝ)) tG csG 1 (γ t * (γ t₀)⁻¹))
      (AbelianFrechetLie.toVecCLE (ℕ → ℝ) (u t₀)) t₀ := fun t₀ ↦ by
    have hfn : (fun t : ℝ ↦ @chartAt (ℕ → ℝ) _ (Multiplicative (ℕ → ℝ)) tG csG 1
          (γ t * (γ t₀)⁻¹)) = fun t : ℝ ↦ (t - t₀) • v.toVec := by
      funext t
      change Multiplicative.toAdd (γ t * (γ t₀)⁻¹) = (t - t₀) • v.toVec
      change (1 + t) • v.toVec - (1 + t₀) • v.toVec = (t - t₀) • v.toVec
      rw [← sub_smul]; congr 1; ring
    rw [hfn]
    have hderiv_id : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
    have hline : HasDerivAt (fun r : ℝ ↦ r • v.toVec) v.toVec (t₀ - t₀) := by
      rw [hasDerivAt_iff_hasFDerivAt]
      exact (ContinuousLinearMap.toSpanSingleton ℝ v.toVec).hasFDerivAt
    simpa [Function.comp_def, one_smul, u, v] using
      hasDerivAt_comp_real_tvs (f := fun t : ℝ ↦ t - t₀) (a := 1) hline hderiv_id
  refine ⟨hcont, hode, fun h ↦ ?_⟩
  have h0 := congrArg (fun g : Multiplicative (ℕ → ℝ) ↦ Multiplicative.toAdd g 0) h.2.1
  simp at h0

end Witnesses

end FrechetLie
