module

public import PaperLib.Analysis.ErgodicDualityPrinciple.OrderUnit
public import PaperLib.Analysis.Normed.BanachLattice.ContinuousMap
public import PaperLib.Analysis.Normed.BanachLattice.LpOrder
public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone
public import Mathlib.Topology.ContinuousMap.Compact

import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Decreasing Operators on Cones and Order Intervals (`Precup`'s Fixed-Point Theorem)

This module develops fixed-point existence and uniqueness for decreasing (antitone) compact
operators on order intervals of ordered real normed vector spaces with normal cones, together with
sequential characterizations of cone normality, boundedness of order intervals, order-cone and
normal-cone infrastructure on `BoundedContinuousFunction` and compact `ContinuousMap` spaces, and
positive and sharpness witnesses.

## Main declarations

- `isNormalCone_iff_seq_tendsto_zero`: sequential sandwich characterization of `IsNormalCone`
  (`0 ≤ w_k ≤ v_k` and `v_k → 0` implies `w_k → 0`).
- `IsNormalCone.isBounded_Icc`: every order interval `Set.Icc u₀ v₀` in a seminormed ordered group
  with a normal cone is norm-bounded.
- `eq_of_isFixedPt_antitoneOn_Icc`: uniqueness of fixed points in `Set.Icc u₀ v₀` for decreasing
  operators satisfying `T (c • v) ≤ χ c • T v` with `0 < χ c < 1 / c` on `(0, 1)`.
- `existsUnique_fixedPoint_antitoneOn_Icc`,
  `existsUnique_fixedPoint_antitoneOn_Icc_of_isNormalCone`,
  `existsUnique_fixedPoint_antitoneOn_Icc_of_le`: Precup's fixed-point theorem for decreasing
  compact operators on order intervals in ordered normed spaces with normal cones.
- `BoundedContinuousFunction.isNormalCone`, `ContinuousMap.instOrderClosedTopology`,
  `ContinuousMap.isNormalCone`: ordered normed cone and normal-cone infrastructure on continuous
  function spaces (reusing `BoundedContinuousFunction.instPosSMulMono` and
  `BoundedContinuousFunction.instSMulPosMono` from `LpOrder`, `ContinuousMap.instHasSolidNorm` from
  `ContinuousMap`, and `ContinuousMap.instPosSMulMono` and `ContinuousMap.instSMulPosMono` from
  `OrderUnit`).
- `existsUnique_fixedPoint_antitoneOn_Icc_real_witness`,
  `exists_not_unique_fixedPoint_antitoneOn_Icc_strict_chi`: one-dimensional active witness and
  planar sharpness counterexample showing strict inequality `χ c < 1 / c` is essential.
-/

@[expose] public section

open Bornology Filter Metric Set Topology
open scoped BoundedContinuousFunction

/-! ### 1. Sequential Normality and Boundedness of Order Intervals -/

section NormalConeProperties

private lemma smul_le_smul_of_nonneg_right' {E : Type*} [AddCommGroup E] [Module ℝ E]
    [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] {a b : ℝ} {v : E}
    (hab : a ≤ b) (hv : 0 ≤ v) : a • v ≤ b • v := by
  have hdiff : 0 ≤ (b - a) • v := smul_nonneg (sub_nonneg.mpr hab) hv
  rw [sub_smul, sub_nonneg] at hdiff
  exact hdiff

/-- In an ordered real seminormed space, the positive cone is normal (`IsNormalCone E`) if and
only if every sandwiched sequence `0 ≤ w k ≤ v k` with `v k → 0` satisfies `w k → 0`. -/
theorem isNormalCone_iff_seq_tendsto_zero (E : Type*) [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [PartialOrder E] [PosSMulMono ℝ E] :
    IsNormalCone E ↔
      ∀ w v : ℕ → E, (∀ k : ℕ, 0 ≤ w k ∧ w k ≤ v k) →
        Tendsto v atTop (𝓝 0) → Tendsto w atTop (𝓝 0) := by
  refine ⟨fun ⟨C, hC, h⟩ w v hord hv ↦ ?_, fun hseq ↦ ?_⟩
  · have hv_norm : Tendsto (fun k : ℕ ↦ ‖v k‖) atTop (𝓝 0) := by
      simpa using hv.norm
    have hbd : Tendsto (fun k : ℕ ↦ C * ‖v k‖) atTop (𝓝 0) := by
      simpa using hv_norm.const_mul C
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbd
      (fun k ↦ norm_nonneg (w k)) fun k ↦ h (w k) (v k) (hord k).1 (hord k).2
  · by_contra hnot
    have hfail : ∀ n : ℕ, ∃ x y : E, 0 ≤ x ∧ x ≤ y ∧ ((n : ℝ) + 1) * ‖y‖ < ‖x‖ := by
      intro n
      by_contra hnone
      push Not at hnone
      exact hnot ⟨(n : ℝ) + 1, by positivity, hnone⟩
    choose x y hx0 hxy hlt using hfail
    let t : ℕ → ℝ := fun n ↦ (‖x n‖)⁻¹
    let w : ℕ → E := fun n ↦ t n • x n
    let v : ℕ → E := fun n ↦ t n • y n
    have hx_pos : ∀ n : ℕ, 0 < ‖x n‖ := fun n ↦
      lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg (y n))) (hlt n)
    have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ inv_pos.mpr (hx_pos n)
    have hord : ∀ k : ℕ, 0 ≤ w k ∧ w k ≤ v k := fun k ↦
      ⟨smul_nonneg (ht_pos k).le (hx0 k), smul_le_smul_of_nonneg_left (hxy k) (ht_pos k).le⟩
    have hv_norm : ∀ k : ℕ, ‖v k‖ ≤ ((k : ℝ) + 1)⁻¹ := fun k ↦ by
      have hk : 0 < (k : ℝ) + 1 := by positivity
      have hle_one : ((k : ℝ) + 1) * ‖v k‖ < 1 := by
        calc
          ((k : ℝ) + 1) * ‖v k‖ = ((k : ℝ) + 1) * (t k * ‖y k‖) := by
            rw [norm_smul, Real.norm_of_nonneg (ht_pos k).le]
          _ = t k * (((k : ℝ) + 1) * ‖y k‖) := by ring
          _ < t k * ‖x k‖ := mul_lt_mul_of_pos_left (hlt k) (ht_pos k)
          _ = 1 := inv_mul_cancel₀ (hx_pos k).ne'
      have hmul : ((k : ℝ) + 1) * ‖v k‖ ≤ 1 := hle_one.le
      rw [inv_eq_one_div]
      exact (le_div_iff₀ hk).mpr (by simpa [mul_comm] using hmul)
    have hv_tendsto : Tendsto v atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun k ↦ norm_nonneg (v k))
        fun k ↦ by simpa [one_div] using hv_norm k
    have hw_tendsto : Tendsto (fun k : ℕ ↦ ‖w k‖) atTop (𝓝 0) := by
      simpa using (hseq w v hord hv_tendsto).norm
    have hw_eq_one : ∀ k : ℕ, ‖w k‖ = 1 := fun k ↦ by
      rw [norm_smul, Real.norm_of_nonneg (ht_pos k).le]
      exact inv_mul_cancel₀ (hx_pos k).ne'
    have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique (by simp [hw_eq_one]) hw_tendsto
    exact one_ne_zero h01

/-- In a seminormed ordered additive group with a normal cone, every order interval `Set.Icc u₀ v₀`
is norm-bounded. -/
theorem IsNormalCone.isBounded_Icc {E : Type*} [SeminormedAddCommGroup E] [Preorder E]
    [IsOrderedAddMonoid E] (hnorm : IsNormalCone E) (u₀ v₀ : E) :
    Bornology.IsBounded (Set.Icc u₀ v₀) := by
  obtain ⟨M, _, hM⟩ := hnorm.norm_le_of_le_of_le
  exact isBounded_iff_forall_norm_le.mpr
    ⟨M * (‖u₀‖ + ‖v₀‖), fun y hy ↦ hM u₀ y v₀ hy.1 hy.2⟩

end NormalConeProperties

/-! ### 2. Precup's Fixed-Point Theorem for Decreasing Operators on Order Intervals -/

section DecreasingConeFixedPoint

/-- Any decreasing operator `T` on `[0, v₀]` satisfying `T (c • v) ≤ χ c • T v` with
`0 < χ c < 1 / c` for all `c ∈ (0, 1)` and `v ∈ [u₀, v₀]`, where `0 ≤ u₀ ≤ v₀` and `c₀ • v₀ ≤ u₀`
for some `c₀ > 0`, has at most one fixed point in `[u₀, v₀]`. -/
theorem eq_of_isFixedPt_antitoneOn_Icc {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] [ContinuousSMul ℝ E] [PartialOrder E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [OrderClosedTopology E]
    {T : E → E} {u₀ v₀ : E} {χ : ℝ → ℝ}
    (hu₀ : 0 ≤ u₀) (huv : u₀ ≤ v₀)
    (hcone : ∃ c : ℝ, 0 < c ∧ c • v₀ ≤ u₀)
    (hanti : AntitoneOn T (Set.Icc 0 v₀))
    (hχ : ∀ c ∈ Set.Ioo (0 : ℝ) 1, 0 < χ c ∧ χ c < 1 / c ∧
      ∀ v ∈ Set.Icc u₀ v₀, T (c • v) ≤ χ c • T v)
    {u w : E} (hu_mem : u ∈ Set.Icc u₀ v₀) (hw_mem : w ∈ Set.Icc u₀ v₀)
    (hu_fp : Function.IsFixedPt T u) (hw_fp : Function.IsFixedPt T w) :
    u = w := by
  let S : Set ℝ := {c : ℝ | c ≤ 1 ∧ c • w ≤ u ∧ c • u ≤ w}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed (Set.Iic (1 : ℝ)) := isClosed_Iic
    have h2 : IsClosed {c : ℝ | c • w ≤ u} :=
      isClosed_le (continuous_id.smul continuous_const) continuous_const
    have h3 : IsClosed {c : ℝ | c • u ≤ w} :=
      isClosed_le (continuous_id.smul continuous_const) continuous_const
    have hS_eq : S = Set.Iic (1 : ℝ) ∩ ({c : ℝ | c • w ≤ u} ∩ {c : ℝ | c • u ≤ w}) := by
      ext c
      simp [S]
    rw [hS_eq]
    exact h1.inter (h2.inter h3)
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := hcone
  have hv₀_nonneg : 0 ≤ v₀ := hu₀.trans huv
  have hc₀'_mem : min c₀ 1 ∈ S := by
    refine ⟨min_le_right _ _, ?_, ?_⟩
    · calc
        min c₀ 1 • w ≤ min c₀ 1 • v₀ :=
          smul_le_smul_of_nonneg_left hw_mem.2 (le_min hc₀_pos.le zero_le_one)
        _ ≤ c₀ • v₀ := smul_le_smul_of_nonneg_right' (min_le_left _ _) hv₀_nonneg
        _ ≤ u₀ := hc₀_le
        _ ≤ u := hu_mem.1
    · calc
        min c₀ 1 • u ≤ min c₀ 1 • v₀ :=
          smul_le_smul_of_nonneg_left hu_mem.2 (le_min hc₀_pos.le zero_le_one)
        _ ≤ c₀ • v₀ := smul_le_smul_of_nonneg_right' (min_le_left _ _) hv₀_nonneg
        _ ≤ u₀ := hc₀_le
        _ ≤ w := hw_mem.1
  have hS_ne : S.Nonempty := ⟨min c₀ 1, hc₀'_mem⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ hc ↦ hc.1⟩
  let μ : ℝ := sSup S
  have hμ_mem : μ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hμ_pos : 0 < μ := lt_of_lt_of_le (lt_min hc₀_pos zero_lt_one) (le_csSup hS_bdd hc₀'_mem)
  rcases eq_or_lt_of_le hμ_mem.1 with hμ_eq_one | hμ_lt_one
  · have h1 := hμ_mem.2.1
    have h2 := hμ_mem.2.2
    rw [hμ_eq_one, one_smul] at h1 h2
    exact le_antisymm h2 h1
  · exfalso
    have hμ_Ioo : μ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hμ_pos, hμ_lt_one⟩
    obtain ⟨hχ_pos, hχ_lt, hχ_ineq⟩ := hχ μ hμ_Ioo
    have hu0 : 0 ≤ u := hu₀.trans hu_mem.1
    have hw0 : 0 ≤ w := hu₀.trans hw_mem.1
    have hμw_mem : μ • w ∈ Set.Icc 0 v₀ :=
      ⟨smul_nonneg hμ_pos.le hw0, hμ_mem.2.1.trans hu_mem.2⟩
    have hμu_mem : μ • u ∈ Set.Icc 0 v₀ :=
      ⟨smul_nonneg hμ_pos.le hu0, hμ_mem.2.2.trans hw_mem.2⟩
    have hu_Icc0 : u ∈ Set.Icc 0 v₀ := ⟨hu0, hu_mem.2⟩
    have hw_Icc0 : w ∈ Set.Icc 0 v₀ := ⟨hw0, hw_mem.2⟩
    have hu_le_χw : u ≤ χ μ • w := by
      calc
        u = T u := hu_fp.symm
        _ ≤ T (μ • w) := hanti hμw_mem hu_Icc0 hμ_mem.2.1
        _ ≤ χ μ • T w := hχ_ineq w hw_mem
        _ = χ μ • w := by rw [hw_fp]
    have hw_le_χu : w ≤ χ μ • u := by
      calc
        w = T w := hw_fp.symm
        _ ≤ T (μ • u) := hanti hμu_mem hw_Icc0 hμ_mem.2.2
        _ ≤ χ μ • T u := hχ_ineq u hu_mem
        _ = χ μ • u := by rw [hu_fp]
    have hinv_u : (χ μ)⁻¹ • u ≤ w := by
      have h1 := smul_le_smul_of_nonneg_left hu_le_χw (inv_pos.mpr hχ_pos).le
      rwa [inv_smul_smul₀ hχ_pos.ne'] at h1
    have hinv_w : (χ μ)⁻¹ • w ≤ u := by
      have h1 := smul_le_smul_of_nonneg_left hw_le_χu (inv_pos.mpr hχ_pos).le
      rwa [inv_smul_smul₀ hχ_pos.ne'] at h1
    let μ' : ℝ := min 1 (χ μ)⁻¹
    have hμ_lt_inv : μ < (χ μ)⁻¹ := by
      have hmul : χ μ * μ < 1 := (lt_div_iff₀ hμ_pos).mp hχ_lt
      rw [inv_eq_one_div]
      exact (lt_div_iff₀ hχ_pos).mpr (by simpa [mul_comm] using hmul)
    have hμ_lt_μ' : μ < μ' := lt_min hμ_lt_one hμ_lt_inv
    have hμ'_mem : μ' ∈ S := by
      refine ⟨min_le_left _ _, ?_, ?_⟩
      · exact (smul_le_smul_of_nonneg_right' (min_le_right _ _) hw0).trans hinv_w
      · exact (smul_le_smul_of_nonneg_right' (min_le_right _ _) hu0).trans hinv_u
    exact not_lt_of_ge (le_csSup hS_bdd hμ'_mem) hμ_lt_μ'

/-- An antitone map `T` on `[0, v₀]` satisfying the endpoint inequalities `u₀ ≤ T v₀` and
`T u₀ ≤ v₀` with `0 ≤ u₀` maps the order interval `Set.Icc u₀ v₀` into itself. -/
theorem mapsTo_Icc_of_antitoneOn {E : Type*} [Preorder E] [Zero E] {T : E → E} {u₀ v₀ : E}
    (hu₀ : 0 ≤ u₀) (hanti : AntitoneOn T (Set.Icc 0 v₀))
    (hlo : u₀ ≤ T v₀) (hhi : T u₀ ≤ v₀) :
    Set.MapsTo T (Set.Icc u₀ v₀) (Set.Icc u₀ v₀) := by
  intro v hv
  have hv0 : v ∈ Set.Icc 0 v₀ := ⟨hu₀.trans hv.1, hv.2⟩
  have hu0' : u₀ ∈ Set.Icc 0 v₀ := ⟨hu₀, hv.1.trans hv.2⟩
  have hv0' : v₀ ∈ Set.Icc 0 v₀ := ⟨hu₀.trans (hv.1.trans hv.2), le_rfl⟩
  exact ⟨hlo.trans (hanti hv0 hv0' hv.2), (hanti hu0' hv0 hv.1).trans hhi⟩

/-- **Precup's fixed-point theorem** (direct compact-closure version) on an order interval
`Set.Icc u₀ v₀` of an ordered real normed space with `OrderClosedTopology`. -/
theorem existsUnique_fixedPoint_antitoneOn_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    [OrderClosedTopology E]
    {T : E → E} {u₀ v₀ : E} {χ : ℝ → ℝ}
    (hu₀ : 0 ≤ u₀) (huv : u₀ ≤ v₀)
    (hcone : ∃ c : ℝ, 0 < c ∧ c • v₀ ≤ u₀)
    (hanti : AntitoneOn T (Set.Icc 0 v₀))
    (hcont : ContinuousOn T (Set.Icc u₀ v₀))
    (hmaps : Set.MapsTo T (Set.Icc u₀ v₀) (Set.Icc u₀ v₀))
    (hcomp : IsCompact (closure (T '' Set.Icc u₀ v₀)))
    (hχ : ∀ c ∈ Set.Ioo (0 : ℝ) 1, 0 < χ c ∧ χ c < 1 / c ∧
      ∀ v ∈ Set.Icc u₀ v₀, T (c • v) ≤ χ c • T v) :
    ∃! u ∈ Set.Icc u₀ v₀, T u = u := by
  obtain ⟨u, hu_mem, hu_fp⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    isClosed_Icc (convex_Icc u₀ v₀) ⟨u₀, le_rfl, huv⟩ hcont hmaps hcomp
  refine ⟨u, ⟨hu_mem, hu_fp.eq⟩, fun w hw ↦ ?_⟩
  exact (eq_of_isFixedPt_antitoneOn_Icc hu₀ huv hcone hanti hχ hw.1 hu_mem hw.2 hu_fp.eq)

/-- Precup's fixed-point theorem on an order interval `Set.Icc u₀ v₀` of an ordered real normed
space with a normal cone and closed order: if `T` maps bounded subsets of `[u₀, v₀]` into
relatively compact sets, `IsNormalCone E` makes `[u₀, v₀]` bounded, so `T` admits a unique fixed
point in `[u₀, v₀]`. -/
theorem existsUnique_fixedPoint_antitoneOn_Icc_of_isNormalCone {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    [OrderClosedTopology E] (hnorm : IsNormalCone E)
    {T : E → E} {u₀ v₀ : E} {χ : ℝ → ℝ}
    (hu₀ : 0 ≤ u₀) (huv : u₀ ≤ v₀)
    (hcone : ∃ c : ℝ, 0 < c ∧ c • v₀ ≤ u₀)
    (hanti : AntitoneOn T (Set.Icc 0 v₀))
    (hcont : ContinuousOn T (Set.Icc u₀ v₀))
    (hmaps : Set.MapsTo T (Set.Icc u₀ v₀) (Set.Icc u₀ v₀))
    (hcomp : ∀ s : Set E, s ⊆ Set.Icc u₀ v₀ → Bornology.IsBounded s →
      IsCompact (closure (T '' s)))
    (hχ : ∀ c ∈ Set.Ioo (0 : ℝ) 1, 0 < χ c ∧ χ c < 1 / c ∧
      ∀ v ∈ Set.Icc u₀ v₀, T (c • v) ≤ χ c • T v) :
    ∃! u ∈ Set.Icc u₀ v₀, T u = u :=
  existsUnique_fixedPoint_antitoneOn_Icc hu₀ huv hcone hanti hcont hmaps
    (hcomp (Set.Icc u₀ v₀) Subset.rfl (hnorm.isBounded_Icc u₀ v₀)) hχ

/-- Endpoint-sandwich version of Precup's fixed-point theorem, inferring
`Set.MapsTo T (Set.Icc u₀ v₀) (Set.Icc u₀ v₀)` from `u₀ ≤ T v₀` and `T u₀ ≤ v₀`. -/
theorem existsUnique_fixedPoint_antitoneOn_Icc_of_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    [OrderClosedTopology E] (hnorm : IsNormalCone E)
    {T : E → E} {u₀ v₀ : E} {χ : ℝ → ℝ}
    (hu₀ : 0 ≤ u₀) (huv : u₀ ≤ v₀)
    (hcone : ∃ c : ℝ, 0 < c ∧ c • v₀ ≤ u₀)
    (hanti : AntitoneOn T (Set.Icc 0 v₀))
    (hcont : ContinuousOn T (Set.Icc u₀ v₀))
    (hlo : u₀ ≤ T v₀) (hhi : T u₀ ≤ v₀)
    (hcomp : ∀ s : Set E, s ⊆ Set.Icc u₀ v₀ → Bornology.IsBounded s →
      IsCompact (closure (T '' s)))
    (hχ : ∀ c ∈ Set.Ioo (0 : ℝ) 1, 0 < χ c ∧ χ c < 1 / c ∧
      ∀ v ∈ Set.Icc u₀ v₀, T (c • v) ≤ χ c • T v) :
    ∃! u ∈ Set.Icc u₀ v₀, T u = u :=
  existsUnique_fixedPoint_antitoneOn_Icc_of_isNormalCone hnorm hu₀ huv hcone hanti hcont
    (mapsTo_Icc_of_antitoneOn hu₀ hanti hlo hhi) hcomp hχ

end DecreasingConeFixedPoint

/-! ### 3. Ordered Cones and Normality on Continuous Function Spaces -/

namespace BoundedContinuousFunction

section OrderedInstances

variable {α E : Type*} [TopologicalSpace α]

/-- Every bounded continuous function lattice with a pointwise solid norm has a normal positive
cone. -/
theorem isNormalCone [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E]
    [IsOrderedAddMonoid E] : IsNormalCone (α →ᵇ E) :=
  IsNormalCone.of_hasSolidNorm (α →ᵇ E)

end OrderedInstances

end BoundedContinuousFunction

namespace ContinuousMap

section OrderedInstances

variable {α E : Type*} [TopologicalSpace α] [TopologicalSpace E]

/-- The pointwise partial order on `C(α, E)` is closed whenever the order on `E` is closed. -/
instance instOrderClosedTopology [PartialOrder E] [OrderClosedTopology E] :
    OrderClosedTopology C(α, E) where
  isClosed_le' := by
    have heq : {p : C(α, E) × C(α, E) | p.1 ≤ p.2} =
        ⋂ x : α, {p : C(α, E) × C(α, E) | p.1 x ≤ p.2 x} := by
      ext p
      simp [ContinuousMap.le_def]
    rw [heq]
    exact isClosed_iInter fun x ↦
      isClosed_le ((continuous_eval_const x).comp continuous_fst)
        ((continuous_eval_const x).comp continuous_snd)

end OrderedInstances

section CompactNormedInstances

variable {α E : Type*} [TopologicalSpace α] [CompactSpace α]

/-- On a compact space `α`, `C(α, E)` has a normal positive cone whenever `E` has a normal positive
cone. -/
theorem isNormalCone [NormedAddCommGroup E] [PartialOrder E] (hnorm : IsNormalCone E) :
    IsNormalCone C(α, E) := by
  obtain ⟨C, hC, h⟩ := hnorm
  refine ⟨C, hC, fun f g hf hfg ↦ ?_⟩
  refine (ContinuousMap.norm_le f (mul_nonneg hC.le (norm_nonneg g))).mpr fun x ↦ ?_
  exact (h (f x) (g x) (hf x) (hfg x)).trans
    (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm x) hC.le)

end CompactNormedInstances

end ContinuousMap

/-! ### 4. Active and Sharpness Witnesses -/

section DecreasingConeWitnesses

/-- Positive 1D witness for Precup's fixed-point theorem: `T(x) = (2 - x) / 3` on
`Set.Icc (1 / 4) 1 ⊆ ℝ` with `χ(c) = 2 - c` has the unique fixed point `1 / 2`. -/
theorem existsUnique_fixedPoint_antitoneOn_Icc_real_witness :
    (∃! u ∈ Set.Icc ((1 : ℝ) / 4) 1, (2 - u) / 3 = u) ∧
      (1 / 2 : ℝ) ∈ Set.Icc ((1 : ℝ) / 4) 1 ∧ (2 - (1 / 2 : ℝ)) / 3 = (1 / 2 : ℝ) := by
  let T : ℝ → ℝ := fun x ↦ (2 - x) / 3
  have hanti : AntitoneOn T (Set.Icc (0 : ℝ) 1) := by
    intro a _ b _ hab
    dsimp [T]
    linarith
  have hχ : ∀ c ∈ Set.Ioo (0 : ℝ) 1, 0 < (2 - c) ∧ (2 - c) < 1 / c ∧
      ∀ v ∈ Set.Icc ((1 : ℝ) / 4) 1, T (c • v) ≤ (2 - c) • T v := by
    intro c hc
    refine ⟨by linarith [hc.2], ?_, fun v hv ↦ ?_⟩
    · rw [lt_div_iff₀ hc.1]
      nlinarith [hc.2]
    · simp only [T, smul_eq_mul]
      have hnonneg : 0 ≤ 2 * (1 - c) * (1 - v) := by
        nlinarith [hc.1, hc.2, hv.1, hv.2]
      linarith
  have huniq : ∃! u ∈ Set.Icc ((1 : ℝ) / 4) 1, T u = u :=
    existsUnique_fixedPoint_antitoneOn_Icc_of_le isNormalCone_real
      (u₀ := 1 / 4) (v₀ := 1) (χ := fun c ↦ 2 - c) (by norm_num) (by norm_num)
      ⟨1 / 4, by norm_num, by norm_num⟩ hanti (by fun_prop) (by norm_num [T])
      (by norm_num [T])
      (fun s hs _ ↦
        (((isCompact_Icc (a := (1 : ℝ) / 4) (b := 1)).image
          (by fun_prop : Continuous T)).isBounded.subset (Set.image_mono hs)).isCompact_closure)
      hχ
  exact ⟨huniq, ⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- Sharpness counterexample on `Fin 2 → ℝ`: `T(v)(i) = (max (1 / 2) (v (1 - i)))⁻¹` on
`Set.Icc (fun _ ↦ 1 / 2) (fun _ ↦ 2)` satisfies every hypothesis of Precup's theorem except
strict inequality `χ c < 1 / c` (it satisfies `T (c • v) ≤ (1 / c) • T v` with equality in the
rate), yet admits three distinct fixed points `![1, 1]`, `![2, 1 / 2]`, and `![1 / 2, 2]`. -/
theorem exists_not_unique_fixedPoint_antitoneOn_Icc_strict_chi :
    ∃ (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (u₀ v₀ : Fin 2 → ℝ) (χ : ℝ → ℝ),
      0 ≤ u₀ ∧ u₀ ≤ v₀ ∧ (∃ c : ℝ, 0 < c ∧ c • v₀ ≤ u₀) ∧
      AntitoneOn T (Set.Icc 0 v₀) ∧ ContinuousOn T (Set.Icc u₀ v₀) ∧
      Set.MapsTo T (Set.Icc u₀ v₀) (Set.Icc u₀ v₀) ∧
      IsCompact (closure (T '' Set.Icc u₀ v₀)) ∧
      (∀ c ∈ Set.Ioo (0 : ℝ) 1, 0 < χ c ∧ χ c ≤ 1 / c ∧
        ∀ v ∈ Set.Icc u₀ v₀, T (c • v) ≤ χ c • T v) ∧
      ∃ u₁ u₂ u₃ : Fin 2 → ℝ,
        u₁ ∈ Set.Icc u₀ v₀ ∧ u₂ ∈ Set.Icc u₀ v₀ ∧ u₃ ∈ Set.Icc u₀ v₀ ∧
        T u₁ = u₁ ∧ T u₂ = u₂ ∧ T u₃ = u₃ ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by
  let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v i ↦ (max ((1 : ℝ) / 2) (v (1 - i)))⁻¹
  let u₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let v₀ : Fin 2 → ℝ := fun _ ↦ 2
  let χ : ℝ → ℝ := fun c ↦ 1 / c
  have hu₀ : 0 ≤ u₀ := fun _ ↦ by norm_num [u₀]
  have huv : u₀ ≤ v₀ := fun _ ↦ by norm_num [u₀, v₀]
  have hcone : ∃ c : ℝ, 0 < c ∧ c • v₀ ≤ u₀ := ⟨1 / 4, by norm_num, fun _ ↦ by norm_num [u₀, v₀]⟩
  have hanti : AntitoneOn T (Set.Icc 0 v₀) := by
    intro a _ b _ hab i
    dsimp [T]
    have hmax : (1 : ℝ) / 2 ≤ max ((1 : ℝ) / 2) (a (1 - i)) := le_max_left _ _
    have hmle : max ((1 : ℝ) / 2) (a (1 - i)) ≤ max ((1 : ℝ) / 2) (b (1 - i)) :=
      max_le_max_left _ (hab (1 - i))
    exact inv_anti₀ (lt_of_lt_of_le (by norm_num) hmax) hmle
  have hcont : ContinuousOn T (Set.Icc u₀ v₀) := by
    refine Continuous.continuousOn ?_
    refine continuous_pi fun i ↦ ?_
    refine Continuous.inv₀ (continuous_const.max (continuous_apply (1 - i))) fun x ↦ ?_
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  have hmaps : Set.MapsTo T (Set.Icc u₀ v₀) (Set.Icc u₀ v₀) := by
    refine mapsTo_Icc_of_antitoneOn hu₀ hanti (fun i ↦ ?_) (fun i ↦ ?_)
    · norm_num [T, u₀, v₀]
    · norm_num [T, u₀, v₀]
  refine ⟨T, u₀, v₀, χ, hu₀, huv, hcone, hanti, hcont, hmaps, ?_, ?_, ?_⟩
  · exact (isCompact_Icc (a := u₀) (b := v₀)).of_isClosed_subset isClosed_closure
      (closure_minimal hmaps.image_subset isClosed_Icc)
  · intro c hc
    refine ⟨div_pos one_pos hc.1, le_rfl, fun v _ i ↦ ?_⟩
    have hc_pos : 0 < c := hc.1
    have hc_le1 : c ≤ 1 := hc.2.le
    have hmax : c * max ((1 : ℝ) / 2) (v (1 - i)) ≤ max ((1 : ℝ) / 2) (c * v (1 - i)) := by
      rw [mul_max_of_nonneg _ _ hc_pos.le]
      exact max_le_max_right _ (by nlinarith)
    have hpos : 0 < c * max ((1 : ℝ) / 2) (v (1 - i)) :=
      mul_pos hc_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
    dsimp [T, χ]
    rw [one_div c, ← mul_inv]
    exact inv_anti₀ hpos hmax
  · let u₁ : Fin 2 → ℝ := ![1, 1]
    let u₂ : Fin 2 → ℝ := ![2, 1 / 2]
    let u₃ : Fin 2 → ℝ := ![1 / 2, 2]
    refine ⟨u₁, u₂, u₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨Fin.forall_fin_two.mpr ⟨by norm_num [u₀, u₁], by norm_num [u₀, u₁]⟩,
        Fin.forall_fin_two.mpr ⟨by norm_num [v₀, u₁], by norm_num [v₀, u₁]⟩⟩
    · exact ⟨Fin.forall_fin_two.mpr ⟨by norm_num [u₀, u₂], by norm_num [u₀, u₂]⟩,
        Fin.forall_fin_two.mpr ⟨by norm_num [v₀, u₂], by norm_num [v₀, u₂]⟩⟩
    · exact ⟨Fin.forall_fin_two.mpr ⟨by norm_num [u₀, u₃], by norm_num [u₀, u₃]⟩,
        Fin.forall_fin_two.mpr ⟨by norm_num [v₀, u₃], by norm_num [v₀, u₃]⟩⟩
    · ext i; revert i; exact Fin.forall_fin_two.mpr ⟨by norm_num [T, u₁], by norm_num [T, u₁]⟩
    · ext i; revert i; exact Fin.forall_fin_two.mpr ⟨by norm_num [T, u₂], by norm_num [T, u₂]⟩
    · ext i; revert i; exact Fin.forall_fin_two.mpr ⟨by norm_num [T, u₃], by norm_num [T, u₃]⟩
    · intro h; have h0 := congr_fun h 0; norm_num [u₁, u₂] at h0
    · intro h; have h0 := congr_fun h 0; norm_num [u₁, u₃] at h0
    · intro h; have h0 := congr_fun h 0; norm_num [u₂, u₃] at h0

end DecreasingConeWitnesses
