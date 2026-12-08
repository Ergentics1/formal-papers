module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import PaperLib.Analysis.RadonTransform.PaleyWiener

import PaperLib.Topology.Instances.Real
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Periodic Sets, Kronecker Commensurability, Finite Local Complexity, and Fourier Zeros

Structural and harmonic-analytic foundations for periodicity of translational tilings on `ℝ`:
periodic sets (`T = a ℤ + F`), Kronecker commensurability of uniformly discrete unions of
progressions, the difference-set characterization of finite local complexity (`HasBoundedGaps S ∧
IsClosed (S - S) ∧ DiscreteTopology ↥(S - S)`), and discreteness of real Fourier zeros of compactly
supported `L¹` functions via entire Fourier--Laplace extension and `L¹` Fourier uniqueness.

## Main declarations

* `MeasureTheory.IsPeriodicSet`, `MeasureTheory.IsDisjointUnionArithProg`,
  `MeasureTheory.isPeriodicSet_iff_exists_pos_add_mem_of_finite_inter_Icc`,
  `MeasureTheory.exists_rat_eq_div_of_arithProg_subset_of_uniformlyDiscrete`,
  `MeasureTheory.isPeriodicSet_of_isDisjointUnionArithProg_of_uniformlyDiscrete`.
* `MeasureTheory.HasFiniteLocalComplexity`, `MeasureTheory.HasBoundedGaps`,
  `MeasureTheory.hasFiniteLocalComplexity_iff_boundedGaps_and_discrete_closed`,
  `MeasureTheory.complexFourierIntegral`, `MeasureTheory.differentiable_complexFourierIntegral`,
  `MeasureTheory.isClosed_and_discreteTopology_setOf_fourier_eq_zero`,
  `MeasureTheory.isClosed_and_discreteTopology_of_subset_insert_zero`,
  `MeasureTheory.isClosed_and_discreteTopology_setOf_fourier_norm_sq_eq_zero`.
* `MeasureTheory.HasCompactSupportL1TilingDisjointAP`,
  `MeasureTheory.HasFLCL1TilingPeriodic`,
  `HasCompactSupportL1TilingDisjointAP.isDisjointUnionArithProg_of_forall_tsum_eq_one`,
  `MeasureTheory.HasCompactSupportL1TilingDisjointAP.isPeriodicSet_of_uniformlyDiscrete`,
  `MeasureTheory.HasFLCL1TilingPeriodic.isPeriodicSet_of_forall_tsum_eq_one`,
  `MeasureTheory.HasFLCL1TilingPeriodic.isPeriodicSet_of_boundedGaps_and_discrete_closed`,
  `MeasureTheory.integral_pos_of_ae_tsum_eq_one`,
  `MeasureTheory.tiling_baseCase_indicator_Ico_zero_one_range_intCast`,
  `MeasureTheory.not_ae_tsum_indicator_Ico_zero_one_int_sdiff_zero`,
  `MeasureTheory.tiling_counterexample_indicator_singleton_zero_univ`.
-/

@[expose] public section
noncomputable section

open Filter Metric Set
open scoped FourierTransform Pointwise Topology

namespace MeasureTheory

/-! ### 1. Periodic Sets and Disjoint Unions of Arithmetic Progressions on `ℝ` -/

/-- A subset `T ⊆ ℝ` is periodic if `T = a ℤ + F` for some period `a > 0` and finite set `F`. -/
def IsPeriodicSet (T : Set ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ F : Finset ℝ, T = {x : ℝ | ∃ (k : ℤ) (t : ℝ), t ∈ F ∧ x = a * (k : ℝ) + t}

/-- Definitional equality for `MeasureTheory.IsPeriodicSet`. -/
theorem isPeriodicSet_def (T : Set ℝ) :
    IsPeriodicSet T = (∃ a : ℝ, 0 < a ∧ ∃ F : Finset ℝ,
      T = {x : ℝ | ∃ (k : ℤ) (t : ℝ), t ∈ F ∧ x = a * (k : ℝ) + t}) := rfl

@[simp, grind =]
theorem isPeriodicSet_iff {T : Set ℝ} :
    IsPeriodicSet T ↔ ∃ a : ℝ, 0 < a ∧ ∃ F : Finset ℝ,
      T = {x : ℝ | ∃ (k : ℤ) (t : ℝ), t ∈ F ∧ x = a * (k : ℝ) + t} := Iff.rfl

/-- The empty subset of `ℝ` is periodic (with `F = ∅`). -/
theorem isPeriodicSet_empty : IsPeriodicSet (∅ : Set ℝ) := ⟨1, one_pos, ∅, by simp⟩

/-- Additive translation `c +ᵥ T` preserves `IsPeriodicSet`. -/
theorem IsPeriodicSet.vadd {T : Set ℝ} (hT : IsPeriodicSet T) (c : ℝ) : IsPeriodicSet (c +ᵥ T) := by
  classical
  obtain ⟨a, ha, F, rfl⟩ := hT
  refine ⟨a, ha, F.image (c + ·), Set.ext fun y ↦ ?_⟩
  simp only [Set.mem_vadd_set, vadd_eq_add, mem_ofPred_eq, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨k, t, ht, rfl⟩, rfl⟩; exact ⟨k, c + t, ⟨t, ht, rfl⟩, by ring⟩
  · rintro ⟨k, _, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨a * (k : ℝ) + t, ⟨k, t, ht, rfl⟩, by ring⟩

/-- Pointwise negation `-T` preserves `IsPeriodicSet`. -/
theorem IsPeriodicSet.neg {T : Set ℝ} (hT : IsPeriodicSet T) : IsPeriodicSet (-T) := by
  classical
  obtain ⟨a, ha, F, rfl⟩ := hT
  refine ⟨a, ha, F.image Neg.neg, Set.ext fun y ↦ ?_⟩
  simp only [Set.mem_neg, mem_ofPred_eq, Finset.mem_image]
  constructor
  · rintro ⟨k, t, ht, hny⟩; exact ⟨-k, -t, ⟨t, ht, rfl⟩, by push_cast; linarith⟩
  · rintro ⟨k, _, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨-k, t, ht, by push_cast; ring⟩

/-- Nonzero real dilation `c • T` preserves `IsPeriodicSet`. -/
theorem IsPeriodicSet.smul {T : Set ℝ} (hT : IsPeriodicSet T) {c : ℝ} (hc : c ≠ 0) :
    IsPeriodicSet (c • T) := by
  classical
  have hpos {S : Set ℝ} (hS : IsPeriodicSet S) {r : ℝ} (hr : 0 < r) : IsPeriodicSet (r • S) := by
    obtain ⟨a, ha, F, rfl⟩ := hS
    refine ⟨r * a, mul_pos hr ha, F.image (r * ·), Set.ext fun y ↦ ?_⟩
    simp only [Set.mem_smul_set, smul_eq_mul, mem_ofPred_eq, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨k, t, ht, rfl⟩, rfl⟩; exact ⟨k, r * t, ⟨t, ht, rfl⟩, by ring⟩
    · rintro ⟨k, _, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨a * (k : ℝ) + t, ⟨k, t, ht, rfl⟩, by ring⟩
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · convert hpos hT.neg (neg_pos.mpr hc_neg) using 1
    ext y; simp only [Set.mem_smul_set, Set.mem_neg, smul_eq_mul]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨-x, by simpa using hx, by rw [← h]; ring⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨-x, hx, by rw [← h]; ring⟩⟩
  · exact hpos hT hc_pos

/-- The difference set `T - T` of a periodic set `T ⊆ ℝ` is periodic. -/
theorem IsPeriodicSet.sub_self {T : Set ℝ} (hT : IsPeriodicSet T) : IsPeriodicSet (T - T) := by
  classical
  obtain ⟨a, ha, F, rfl⟩ := hT
  refine ⟨a, ha, (F ×ˢ F).image (fun p ↦ p.1 - p.2), Set.ext fun y ↦ ?_⟩
  simp only [Set.mem_sub, mem_ofPred_eq, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨_, ⟨k₁, t₁, ht₁, rfl⟩, _, ⟨k₂, t₂, ht₂, rfl⟩, rfl⟩
    exact ⟨k₁ - k₂, t₁ - t₂, ⟨t₁, t₂, ⟨ht₁, ht₂⟩, rfl⟩, by push_cast; ring⟩
  · rintro ⟨k, _, ⟨t₁, t₂, ⟨ht₁, ht₂⟩, rfl⟩, rfl⟩
    exact ⟨a * (k : ℝ) + t₁, ⟨k, t₁, ht₁, rfl⟩, a * ((0 : ℤ) : ℝ) + t₂, ⟨0, t₂, ht₂, rfl⟩,
      by push_cast; ring⟩

/-- Every periodic set on `ℝ` is locally finite (its intersection with any `[c, d]` is finite). -/
theorem IsPeriodicSet.finite_inter_Icc {T : Set ℝ} (hT : IsPeriodicSet T) (c d : ℝ) :
    (T ∩ Set.Icc c d).Finite := by
  obtain ⟨a, ha, F, rfl⟩ := hT
  have hterm (t : ℝ) : ({x : ℝ | ∃ k : ℤ, x = a * (k : ℝ) + t} ∩ Set.Icc c d).Finite := by
    refine ((Set.finite_Icc ⌊(c - t) / a⌋ ⌈(d - t) / a⌉).image
      (fun k : ℤ ↦ a * (k : ℝ) + t)).subset ?_
    rintro x ⟨⟨k, rfl⟩, hcx, hxd⟩
    exact ⟨k, ⟨Int.floor_le_iff.mpr
      (by linarith [(div_le_iff₀ ha).mpr (by linarith : c - t ≤ k * a)]),
      Int.le_ceil_iff.mpr (by linarith [(le_div_iff₀ ha).mpr (by linarith : k * a ≤ d - t)])⟩, rfl⟩
  refine (F.finite_toSet.biUnion fun t _ ↦ hterm t).subset ?_
  rintro x ⟨⟨k, t, ht, rfl⟩, hxIcc⟩; exact Set.mem_biUnion ht ⟨⟨k, rfl⟩, hxIcc⟩

/-- Every periodic set on `ℝ` admits a strictly positive translation period `a > 0`. -/
theorem IsPeriodicSet.exists_pos_forall_mem_iff_add_mem {T : Set ℝ} (hT : IsPeriodicSet T) :
    ∃ a > 0, ∀ x : ℝ, x ∈ T ↔ x + a ∈ T := by
  obtain ⟨a, ha, F, rfl⟩ := hT
  exact ⟨a, ha, fun x ↦ ⟨fun ⟨k, t, ht, h⟩ ↦ ⟨k + 1, t, ht, by push_cast; linarith⟩,
    fun ⟨k, t, ht, h⟩ ↦ ⟨k - 1, t, ht, by push_cast; linarith⟩⟩⟩

private lemma mem_iff_add_int_mul_of_period {T : Set ℝ} {a : ℝ}
    (hper : ∀ x : ℝ, x ∈ T ↔ x + a ∈ T) (k : ℤ) (x : ℝ) :
    x ∈ T ↔ a * (k : ℝ) + x ∈ T := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast; rw [ih, show a * ((n : ℝ) + 1) + x = (a * (n : ℝ) + x) + a by ring]; exact hper _
  | pred n ih =>
    push_cast at ih ⊢
    have hstep := hper (a * (-(n : ℝ) - 1) + x)
    rw [show a * (-(n : ℝ) - 1) + x + a = a * -(n : ℝ) + x by ring] at hstep
    exact ih.trans hstep.symm

/-- **Locally-finite period characterization.** A locally finite set `T ⊆ ℝ` satisfies
`IsPeriodicSet T` iff `T` is invariant under translation by some `a > 0`. -/
theorem isPeriodicSet_iff_exists_pos_add_mem_of_finite_inter_Icc {T : Set ℝ}
    (hlf : ∀ a b : ℝ, (T ∩ Set.Icc a b).Finite) :
    IsPeriodicSet T ↔ ∃ a > 0, ∀ x : ℝ, x ∈ T ↔ x + a ∈ T := by
  refine ⟨IsPeriodicSet.exists_pos_forall_mem_iff_add_mem, fun ⟨a, ha, hper⟩ ↦
    ⟨a, ha, (hlf 0 a).toFinset, Set.ext fun x ↦ ?_⟩⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_Icc, mem_ofPred_eq]
  refine ⟨fun hx ↦ ?_, fun ⟨k, t, ⟨ht, _, _⟩, hxt⟩ ↦
    hxt ▸ (mem_iff_add_int_mul_of_period hper k t).mp ht⟩
  set k : ℤ := ⌊x / a⌋; set t : ℝ := x - a * (k : ℝ)
  have ht_mem : t ∈ T := by
    rw [mem_iff_add_int_mul_of_period hper k t, show a * (k : ℝ) + t = x by ring]; exact hx
  exact ⟨k, t, ⟨ht_mem, by linarith [(le_div_iff₀ ha).mp (Int.floor_le (x / a))],
    by linarith [(div_lt_iff₀ ha).mp (Int.lt_floor_add_one (x / a))]⟩, by ring⟩

private lemma exists_pos_le_abs_sub_of_finite_sub_inter_Icc {T : Set ℝ}
    (hfin : ((T - T) ∩ Set.Icc (-1) 1).Finite) :
    ∃ δ > 0, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → δ ≤ |x - y| := by
  classical
  have hfin0 : (((T - T) ∩ Set.Icc (-1) 1) \ {0}).Finite := hfin.sdiff
  let G : Finset ℝ := insert 1 (hfin0.toFinset.image abs)
  have hG_pos : ∀ u ∈ G, 0 < u := by
    simp only [G, Finset.mem_insert, Finset.mem_image]
    rintro u (rfl | ⟨d, hd, rfl⟩); · exact one_pos
    · exact abs_pos.mpr (hfin0.mem_toFinset.mp hd).2
  refine ⟨G.min' (Finset.insert_nonempty _ _), hG_pos _ (Finset.min'_mem _ _),
    fun x hx y hy hxy ↦ ?_⟩
  by_cases hlt : |x - y| < 1
  · exact Finset.min'_le G _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem abs
      (hfin0.mem_toFinset.mpr ⟨⟨Set.sub_mem_sub hx hy, abs_le.mp hlt.le⟩, sub_ne_zero.mpr hxy⟩)))
  · exact (Finset.min'_le G 1 (Finset.mem_insert_self _ _)).trans (not_lt.mp hlt)

/-- Every periodic set on `ℝ` is uniformly discrete. -/
theorem IsPeriodicSet.exists_pos_le_abs_sub {T : Set ℝ} (hT : IsPeriodicSet T) :
    ∃ δ > 0, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → δ ≤ |x - y| :=
  exists_pos_le_abs_sub_of_finite_sub_inter_Icc (hT.sub_self.finite_inter_Icc (-1) 1)

/-- `T ⊆ ℝ` is a finite disjoint union of progressions `T = ⊎_{j=1}^N (a_j ℤ + b_j)` (`a_j > 0`). -/
def IsDisjointUnionArithProg (T : Set ℝ) : Prop :=
  ∃ (N : ℕ) (a b : Fin N → ℝ), (∀ j, 0 < a j) ∧
    Pairwise (fun i j ↦ Disjoint {x : ℝ | ∃ k : ℤ, x = a i * (k : ℝ) + b i}
      {x : ℝ | ∃ k : ℤ, x = a j * (k : ℝ) + b j}) ∧
    T = ⋃ j : Fin N, {x : ℝ | ∃ k : ℤ, x = a j * (k : ℝ) + b j}

/-- Definitional equality for `MeasureTheory.IsDisjointUnionArithProg`. -/
theorem isDisjointUnionArithProg_def (T : Set ℝ) :
    IsDisjointUnionArithProg T = (∃ (N : ℕ) (a b : Fin N → ℝ), (∀ j, 0 < a j) ∧
      Pairwise (fun i j ↦ Disjoint {x : ℝ | ∃ k : ℤ, x = a i * (k : ℝ) + b i}
        {x : ℝ | ∃ k : ℤ, x = a j * (k : ℝ) + b j}) ∧
      T = ⋃ j : Fin N, {x : ℝ | ∃ k : ℤ, x = a j * (k : ℝ) + b j}) := rfl

@[simp, grind =]
theorem isDisjointUnionArithProg_iff {T : Set ℝ} :
    IsDisjointUnionArithProg T ↔ ∃ (N : ℕ) (a b : Fin N → ℝ), (∀ j, 0 < a j) ∧
      Pairwise (fun i j ↦ Disjoint {x : ℝ | ∃ k : ℤ, x = a i * (k : ℝ) + b i}
        {x : ℝ | ∃ k : ℤ, x = a j * (k : ℝ) + b j}) ∧
      T = ⋃ j : Fin N, {x : ℝ | ∃ k : ℤ, x = a j * (k : ℝ) + b j} := Iff.rfl

/-- Every periodic set `T = a ℤ + F` is a finite disjoint union of arithmetic progressions. -/
theorem IsPeriodicSet.isDisjointUnionArithProg {T : Set ℝ} (hT : IsPeriodicSet T) :
    IsDisjointUnionArithProg T := by
  classical
  obtain ⟨a, ha, F, rfl⟩ := hT
  set r : ℝ → ℝ := fun t ↦ t - a * (⌊t / a⌋ : ℝ)
  have hbound (t : ℝ) : 0 ≤ r t ∧ r t < a :=
    ⟨by dsimp only [r]; linarith [(le_div_iff₀ ha).mp (Int.floor_le (t / a))],
     by dsimp only [r]; linarith [(div_lt_iff₀ ha).mp (Int.lt_floor_add_one (t / a))]⟩
  set F₀ : Finset ℝ := F.image r; let e : Fin F₀.card ≃ F₀ := F₀.equivFin.symm
  refine ⟨F₀.card, fun _ ↦ a, fun j ↦ (e j : ℝ), fun _ ↦ ha, ?_, Set.ext fun x ↦ ?_⟩
  · intro i j hij; rw [Set.disjoint_left]; rintro x ⟨k₁, rfl⟩ ⟨k₂, hx₂⟩
    obtain ⟨t₁, -, ht₁⟩ := Finset.mem_image.mp (e i).2
    obtain ⟨t₂, -, ht₂⟩ := Finset.mem_image.mp (e j).2
    have hi_bd := ht₁ ▸ hbound t₁; have hj_bd := ht₂ ▸ hbound t₂
    have hdiff : (e i : ℝ) - (e j : ℝ) = a * ((k₂ - k₁ : ℤ) : ℝ) := by push_cast; linarith
    have hk_hi : k₂ - k₁ < 1 := by
      exact_mod_cast lt_of_mul_lt_mul_left (a := a) (by linarith : a * (k₂ - k₁ : ℤ) < a * 1) ha.le
    have hk_lo : -1 < k₂ - k₁ := by
      exact_mod_cast lt_of_mul_lt_mul_left (a := a)
        (by linarith : a * (-1 : ℝ) < a * (k₂ - k₁ : ℤ)) ha.le
    have hk0 : k₂ - k₁ = 0 := by omega
    exact hij (e.injective (Subtype.ext (sub_eq_zero.mp (by rw [hdiff, hk0]; simp))))
  · simp only [mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun ⟨k, t, ht, hxt⟩ ↦ ⟨e.symm ⟨r t, Finset.mem_image_of_mem r ht⟩, k + ⌊t / a⌋, ?_⟩,
      fun ⟨j, k, hxj⟩ ↦ ?_⟩
    · simp only [Equiv.apply_symm_apply]; dsimp only [r]; push_cast; linarith
    · obtain ⟨t, ht, htej⟩ := Finset.mem_image.mp (e j).2
      exact ⟨k - ⌊t / a⌋, t, ht, by rw [hxj, ← htej]; dsimp only [r]; push_cast; ring⟩

/-! ### 2. Kronecker Commensurability Theorem -/

/-- **Kronecker commensurability theorem.** If a uniformly discrete set `T ⊆ ℝ` contains
`a₁ ℤ + b₁` and `a₂ ℤ + b₂` with `a₁, a₂ > 0`, then `a₁ / a₂` is rational. -/
theorem exists_rat_eq_div_of_arithProg_subset_of_uniformlyDiscrete
    {T : Set ℝ} {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hsub : {x : ℝ | ∃ k : ℤ, x = a₁ * (k : ℝ) + b₁} ∪
      {x : ℝ | ∃ k : ℤ, x = a₂ * (k : ℝ) + b₂} ⊆ T)
    (hud : ∃ δ > 0, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → δ ≤ |x - y|) :
    ∃ q : ℚ, (q : ℝ) = a₁ / a₂ := by
  obtain ⟨δ, hδ, hsep⟩ := hud
  set H : AddSubgroup ℝ := AddSubgroup.zmultiples a₁ ⊔ AddSubgroup.zmultiples a₂
  set K : AddSubgroup ℝ := H.topologicalClosure
  have hK_closed : IsClosed (K : Set ℝ) := H.isClosed_topologicalClosure
  have ha₁_mem : a₁ ∈ K :=
    H.le_topologicalClosure (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples a₁))
  have ha₂_mem : a₂ ∈ K :=
    H.le_topologicalClosure (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples a₂))
  rcases AddSubgroup.isClosed_iff_eq_bot_or_zmultiples_or_eq_top.mp hK_closed with
    hbot | ⟨g, -, hK_eq⟩ | htop
  · rw [hbot] at ha₁_mem; exact (ha₁.ne' (AddSubgroup.mem_bot.mp ha₁_mem)).elim
  · rw [hK_eq] at ha₁_mem ha₂_mem
    obtain ⟨m₁, hm₁⟩ := AddSubgroup.mem_zmultiples_iff.mp ha₁_mem
    obtain ⟨m₂, hm₂⟩ := AddSubgroup.mem_zmultiples_iff.mp ha₂_mem
    rw [zsmul_eq_mul] at hm₁ hm₂
    have hm₂_ne : (m₂ : ℝ) ≠ 0 := fun h0 ↦ ha₂.ne' (by rw [← hm₂, h0, zero_mul])
    refine ⟨(m₁ : ℚ) / (m₂ : ℚ), (eq_div_iff ha₂.ne').mpr ?_⟩
    push_cast; rw [← hm₁, ← hm₂]; field_simp [hm₂_ne]
  · exfalso
    have hdense : Dense (H : Set ℝ) := by
      rw [dense_iff_closure_eq]; change (K : Set ℝ) = Set.univ; rw [htop, AddSubgroup.coe_top]
    obtain ⟨z, ⟨hz_lo, hz_hi⟩, hzH⟩ := hdense.inter_open_nonempty (Set.Ioo (b₂ - b₁) (b₂ - b₁ + δ))
      isOpen_Ioo ⟨b₂ - b₁ + δ / 2, by linarith, by linarith⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp hzH
    obtain ⟨k₁, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hu
    obtain ⟨k₂, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
    rw [zsmul_eq_mul, zsmul_eq_mul] at hz_lo hz_hi
    set x : ℝ := a₁ * (k₁ : ℝ) + b₁; set y : ℝ := a₂ * ((-k₂ : ℤ) : ℝ) + b₂
    have hxy_sub : x - y = (k₁ : ℝ) * a₁ + (k₂ : ℝ) * a₂ + (b₁ - b₂) := by
      dsimp only [x, y]; push_cast; ring
    have hxy_pos : 0 < x - y := by linarith
    have hge := hsep x (hsub (Or.inl ⟨k₁, rfl⟩)) y (hsub (Or.inr ⟨-k₂, rfl⟩))
      (sub_ne_zero.mp hxy_pos.ne')
    rw [abs_of_pos hxy_pos] at hge; linarith

/-- Any uniformly discrete finite union of arithmetic progressions on `ℝ` is a periodic set. -/
theorem isPeriodicSet_of_isDisjointUnionArithProg_of_uniformlyDiscrete
    {T : Set ℝ} (hT : IsDisjointUnionArithProg T)
    (hud : ∃ δ > 0, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → δ ≤ |x - y|) : IsPeriodicSet T := by
  classical
  obtain ⟨N, a, b, ha, -, rfl⟩ := hT
  rcases N with _ | m
  · simpa using isPeriodicSet_empty
  · choose q hq using fun j : Fin (m + 1) ↦
      exists_rat_eq_div_of_arithProg_subset_of_uniformlyDiscrete (b₁ := b j) (b₂ := b 0)
        (ha j) (ha 0) (fun x h ↦ h.elim (fun hx ↦ Set.mem_iUnion.mpr ⟨j, hx⟩)
          fun hx ↦ Set.mem_iUnion.mpr ⟨0, hx⟩) hud
    have hq_pos (j : Fin (m + 1)) : 0 < q j := by
      exact_mod_cast (hq j).symm ▸ div_pos (ha j) (ha 0)
    set p : Fin (m + 1) → ℕ := fun j ↦ (q j).num.natAbs
    set d : Fin (m + 1) → ℕ := fun j ↦ (q j).den
    have hp_pos (j : Fin (m + 1)) : 0 < p j :=
      Int.natAbs_pos.mpr (Rat.num_pos.mpr (hq_pos j)).ne'
    have hrel (j : Fin (m + 1)) : a j * (d j : ℝ) = a 0 * (p j : ℝ) := by
      have hnum : ((q j).num : ℝ) = (p j : ℝ) := by
        dsimp only [p]
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.mpr (hq_pos j)).le]
      have hd_ne : (d j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q j).pos.ne'
      calc a j * (d j : ℝ) = (a j / a 0) * a 0 * (d j : ℝ) := by rw [div_mul_cancel₀ _ (ha 0).ne']
        _ = ((p j : ℝ) / (d j : ℝ)) * a 0 * (d j : ℝ) := by rw [← hq j, Rat.cast_def, hnum]
        _ = a 0 * (p j : ℝ) := by field_simp
    set P : ℕ := ∏ i : Fin (m + 1), p i
    have hP_pos : 0 < P := Finset.prod_pos fun i _ ↦ hp_pos i
    set A : ℝ := a 0 * (P : ℝ)
    have hmult (j : Fin (m + 1)) : ∃ M : ℕ, 0 < M ∧ A = a j * (M : ℝ) := by
      obtain ⟨Q, hQ⟩ := Finset.dvd_prod_of_mem p (Finset.mem_univ j)
      have hQ_pos : 0 < Q := Nat.pos_of_ne_zero fun h0 ↦
        hP_pos.ne' (by dsimp only [P]; rw [hQ, h0, mul_zero])
      refine ⟨d j * Q, Nat.mul_pos (q j).pos hQ_pos, ?_⟩
      calc A = (a 0 * (p j : ℝ)) * (Q : ℝ) := by dsimp only [A, P]; rw [hQ]; push_cast; ring
        _ = a j * ((d j * Q : ℕ) : ℝ) := by rw [← hrel j]; push_cast; ring
    choose M hM_pos hMA using hmult
    refine ⟨A, mul_pos (ha 0) (Nat.cast_pos.mpr hP_pos),
      Finset.univ.biUnion (fun j ↦ (Finset.range (M j)).image fun n : ℕ ↦ a j * (n : ℝ) + b j),
      Set.ext fun x ↦ ?_⟩
    simp only [Set.mem_iUnion, mem_ofPred_eq, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, k, rfl⟩
      have hMj : (0 : ℤ) < (M j : ℤ) := Nat.cast_pos.mpr (hM_pos j)
      set rk : ℤ := k % (M j : ℤ)
      have hn_eq : ((rk.toNat : ℕ) : ℤ) = rk := Int.toNat_of_nonneg (Int.emod_nonneg k hMj.ne')
      have hn_lt : rk.toNat < M j := by exact_mod_cast hn_eq.trans_lt (Int.emod_lt_of_pos k hMj)
      have hk_eq : (k : ℝ) = (M j : ℝ) * ((k / (M j : ℤ) : ℤ) : ℝ) + (rk.toNat : ℝ) := by
        exact_mod_cast (by rw [hn_eq, Int.mul_ediv_add_emod] :
          k = (M j : ℤ) * (k / (M j : ℤ)) + ((rk.toNat : ℕ) : ℤ))
      exact ⟨k / (M j : ℤ), a j * (rk.toNat : ℝ) + b j, ⟨j, rk.toNat, hn_lt, rfl⟩,
        by rw [hk_eq, hMA j]; ring⟩
    · rintro ⟨qk, _, ⟨j, n, -, rfl⟩, rfl⟩
      exact ⟨j, (M j : ℤ) * qk + (n : ℤ), by rw [hMA j]; push_cast; ring⟩

/-- Sharpness witness (part 1): `ℤ ∪ (√2 ℤ + √3)` is a disjoint union of two progressions. -/
theorem isDisjointUnionArithProg_int_union_sqrt_two_add_sqrt_three :
    IsDisjointUnionArithProg ({x : ℝ | ∃ k : ℤ, x = (k : ℝ)} ∪
      {x : ℝ | ∃ k : ℤ, x = Real.sqrt 2 * (k : ℝ) + Real.sqrt 3}) := by
  let a : Fin 2 → ℝ := ![1, Real.sqrt 2]
  let b : Fin 2 → ℝ := ![0, Real.sqrt 3]
  have hdisj01 : Disjoint {x : ℝ | ∃ k : ℤ, x = a 0 * (k : ℝ) + b 0}
      {x : ℝ | ∃ k : ℤ, x = a 1 * (k : ℝ) + b 1} := by
    rw [Set.disjoint_left]; rintro x ⟨k₁, rfl⟩ ⟨k₂, h₂⟩
    simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_mul, add_zero] at h₂
    have hexp : (k₁ : ℝ) ^ 2 = 2 * (k₂ : ℝ) ^ 2 + 3 + 2 * (k₂ : ℝ) * Real.sqrt 6 := by
      calc (k₁ : ℝ) ^ 2 = (Real.sqrt 2 * (k₂ : ℝ) + Real.sqrt 3) ^ 2 := by rw [h₂]
        _ = (Real.sqrt 2) ^ 2 * (k₂ : ℝ) ^ 2 + (Real.sqrt 3) ^ 2 +
            2 * (k₂ : ℝ) * (Real.sqrt 2 * Real.sqrt 3) := by ring
        _ = 2 * (k₂ : ℝ) ^ 2 + 3 + 2 * (k₂ : ℝ) * Real.sqrt 6 := by
            rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
              ← Real.sqrt_mul (by norm_num)]; norm_num
    by_cases hk₂ : k₂ = 0
    · subst hk₂; push_cast at hexp
      have hk₁ : k₁ ^ 2 = 3 := by exact_mod_cast (by linarith : (k₁ : ℝ) ^ 2 = 3)
      rcases (by omega : k₁ ≤ -2 ∨ k₁ = -1 ∨ k₁ = 0 ∨ k₁ = 1 ∨ 2 ≤ k₁) with
        h | rfl | rfl | rfl | h <;> nlinarith
    · have hnsq6 : ¬ IsSquare (6 : ℕ) := fun ⟨r, hr⟩ ↦ by
        rcases le_or_gt r 2 with h | h; · interval_cases r <;> omega
        · nlinarith
      have hirr : Irrational (Real.sqrt 6) := by simpa using irrational_sqrt_natCast_iff.mpr hnsq6
      have hne : 2 * (k₂ : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hk₂)
      exact hirr ⟨((k₁ : ℚ) ^ 2 - 2 * (k₂ : ℚ) ^ 2 - 3) / (2 * (k₂ : ℚ)), by
        push_cast; symm; exact eq_div_of_mul_eq hne (by linarith)⟩
  refine ⟨2, a, b, Fin.forall_fin_two.mpr ⟨one_pos, Real.sqrt_pos.mpr (by norm_num)⟩,
    fun i j hij ↦ ?_, by ext x; simp [Set.mem_iUnion, Fin.exists_fin_two, a, b]⟩
  fin_cases i <;> fin_cases j <;>
    [exact (hij rfl).elim; exact hdisj01; exact hdisj01.symm; exact (hij rfl).elim]

/-- Sharpness witness (part 2): `ℤ ∪ (√2 ℤ + √3)` is not uniformly discrete. -/
theorem not_uniformlyDiscrete_int_union_sqrt_two_add_sqrt_three :
    ¬ ∃ δ > 0,
      ∀ x ∈ ({x : ℝ | ∃ k : ℤ, x = (k : ℝ)} ∪
        {x : ℝ | ∃ k : ℤ, x = Real.sqrt 2 * (k : ℝ) + Real.sqrt 3}),
      ∀ y ∈ ({x : ℝ | ∃ k : ℤ, x = (k : ℝ)} ∪
        {x : ℝ | ∃ k : ℤ, x = Real.sqrt 2 * (k : ℝ) + Real.sqrt 3}),
      x ≠ y → δ ≤ |x - y| := fun hud ↦ by
  obtain ⟨q, hq⟩ := exists_rat_eq_div_of_arithProg_subset_of_uniformlyDiscrete
    (a₁ := Real.sqrt 2) (a₂ := 1) (b₁ := Real.sqrt 3) (b₂ := 0)
    (Real.sqrt_pos.mpr (by norm_num)) one_pos
    (fun x h ↦ h.elim Or.inr fun ⟨k, hk⟩ ↦ Or.inl ⟨k, by linarith⟩) hud
  exact irrational_sqrt_two ⟨q, by simpa using hq⟩

/-- Sharpness witness (part 3): `ℤ ∪ (√2 ℤ + √3)` is not periodic. -/
theorem not_isPeriodicSet_int_union_sqrt_two_add_sqrt_three :
    ¬ IsPeriodicSet ({x : ℝ | ∃ k : ℤ, x = (k : ℝ)} ∪
      {x : ℝ | ∃ k : ℤ, x = Real.sqrt 2 * (k : ℝ) + Real.sqrt 3}) :=
  fun hper ↦ not_uniformlyDiscrete_int_union_sqrt_two_add_sqrt_three hper.exists_pos_le_abs_sub

/-! ### 3. Finite Local Complexity and Difference-Set Characterization -/

private lemma isClosed_and_discreteTopology_iff_finite_inter_Icc {A : Set ℝ} :
    (IsClosed A ∧ DiscreteTopology ↥A) ↔ ∀ a b : ℝ, (A ∩ Set.Icc a b).Finite := by
  refine ⟨fun ⟨hclosed, hdisc⟩ a b ↦ ?_, fun hfin ↦ ?_⟩
  · exact ((tendsto_cofinite_cocompact_iff.mp (hclosed.tendsto_coe_cofinite_of_isDiscrete
      (isDiscrete_iff_discreteTopology.mpr hdisc)) _ isCompact_Icc).image Subtype.val).subset
      fun x ⟨hxA, hxIcc⟩ ↦ ⟨⟨x, hxA⟩, hxIcc, rfl⟩
  · rw [← isDiscrete_iff_discreteTopology, isClosed_and_discrete_iff]; intro x
    rw [disjoint_principal_right, mem_nhdsWithin]
    exact ⟨Set.Ioo (x - 1) (x + 1) \ ((A ∩ Set.Icc (x - 1) (x + 1)) \ {x}),
      isOpen_Ioo.sdiff (hfin (x - 1) (x + 1)).sdiff.isClosed,
      ⟨⟨by linarith, by linarith⟩, fun h ↦ h.2 rfl⟩,
      fun y ⟨⟨⟨hlo, hhi⟩, hnot⟩, hne⟩ hyA ↦ hnot ⟨⟨hyA, hlo.le, hhi.le⟩, hne⟩⟩

/-- `S ⊆ ℝ` has finite local complexity (FLC) if `S = Set.range s` for a strictly increasing
`s : ℤ → ℝ` whose consecutive differences `s (n + 1) - s n` take only finitely many values. -/
def HasFiniteLocalComplexity (S : Set ℝ) : Prop :=
  ∃ s : ℤ → ℝ, StrictMono s ∧ Set.range s = S ∧ (Set.range (fun n : ℤ ↦ s (n + 1) - s n)).Finite

/-- Definitional equality for `MeasureTheory.HasFiniteLocalComplexity`. -/
theorem hasFiniteLocalComplexity_def (S : Set ℝ) :
    HasFiniteLocalComplexity S = (∃ s : ℤ → ℝ, StrictMono s ∧ Set.range s = S ∧
      (Set.range (fun n : ℤ ↦ s (n + 1) - s n)).Finite) := rfl

@[simp, grind =]
theorem hasFiniteLocalComplexity_iff {S : Set ℝ} :
    HasFiniteLocalComplexity S ↔ ∃ s : ℤ → ℝ, StrictMono s ∧ Set.range s = S ∧
      (Set.range (fun n : ℤ ↦ s (n + 1) - s n)).Finite := Iff.rfl

/-- `S ⊆ ℝ` has bounded gaps if some `L > 0` makes every `[x, x + L]` meet `S`. -/
def HasBoundedGaps (S : Set ℝ) : Prop := ∃ L > 0, ∀ x : ℝ, (S ∩ Set.Icc x (x + L)).Nonempty

/-- Definitional equality for `MeasureTheory.HasBoundedGaps`. -/
theorem hasBoundedGaps_def (S : Set ℝ) :
    HasBoundedGaps S = (∃ L > 0, ∀ x : ℝ, (S ∩ Set.Icc x (x + L)).Nonempty) := rfl

@[simp, grind =]
theorem hasBoundedGaps_iff {S : Set ℝ} :
    HasBoundedGaps S ↔ ∃ L > 0, ∀ x : ℝ, (S ∩ Set.Icc x (x + L)).Nonempty := Iff.rfl

private lemma le_add_nat_of_le_sub_succ {s : ℤ → ℝ} {δ : ℝ}
    (hstep : ∀ n : ℤ, δ ≤ s (n + 1) - s n) (n : ℤ) (k : ℕ) :
    s n + (k : ℝ) * δ ≤ s (n + (k : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hg := hstep (n + (k : ℤ))
    rw [show n + ((k + 1 : ℕ) : ℤ) = n + (k : ℤ) + 1 by omega]; push_cast; linarith

private lemma exists_int_le_and_lt_succ {s : ℤ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hstep : ∀ n : ℤ, δ ≤ s (n + 1) - s n) (y : ℝ) : ∃ n : ℤ, s n ≤ y ∧ y < s (n + 1) := by
  set M : ℕ := ⌈|y - s 0| / δ⌉₊ + 1
  have hM_gt : |y - s 0| < (M : ℝ) * δ := by
    dsimp only [M]; push_cast; linarith [(div_le_iff₀ hδ).mp (Nat.le_ceil (|y - s 0| / δ))]
  have hy_lt_hi : y < s (M : ℤ) := by
    have hlo := le_add_nat_of_le_sub_succ hstep 0 M
    simp only [zero_add] at hlo; linarith [le_abs_self (y - s 0)]
  have hlo_le_y : s (-(M : ℤ)) ≤ y := by
    have hlo := le_add_nat_of_le_sub_succ hstep (-(M : ℤ)) M
    simp only [neg_add_cancel] at hlo; linarith [abs_sub_comm y (s 0) ▸ le_abs_self (s 0 - y)]
  let I : Finset ℤ := (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun n ↦ s n ≤ y)
  have hI_ne : I.Nonempty :=
    ⟨-(M : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hlo_le_y⟩⟩
  set n₀ : ℤ := I.max' hI_ne
  obtain ⟨hn₀_Icc, hsn₀_le⟩ := Finset.mem_filter.mp (show n₀ ∈ I from Finset.max'_mem I hI_ne)
  obtain ⟨hn₀_lo, hn₀_hi⟩ := Finset.mem_Icc.mp hn₀_Icc
  have hn₀_lt_M : n₀ < (M : ℤ) :=
    lt_of_le_of_ne hn₀_hi fun heq ↦ (lt_irrefl y (by rw [heq] at hsn₀_le; linarith)).elim
  refine ⟨n₀, hsn₀_le, ?_⟩
  by_contra! hle
  have := Finset.le_max' I (n₀ + 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩)
  omega

private lemma hasBoundedGaps_and_closed_discrete_of_flc {S : Set ℝ}
    (hS : HasFiniteLocalComplexity S) :
    HasBoundedGaps S ∧ IsClosed (S - S) ∧ DiscreteTopology ↥(S - S) := by
  classical
  obtain ⟨s, hs_mono, rfl, hs_fin⟩ := hS
  set G : Finset ℝ := hs_fin.toFinset
  have hG_ne : G.Nonempty := ⟨s (0 + 1) - s 0, hs_fin.mem_toFinset.mpr ⟨0, rfl⟩⟩
  set δ : ℝ := G.min' hG_ne; set L : ℝ := G.max' hG_ne
  have hδ_pos : 0 < δ := by
    obtain ⟨n, hn⟩ := hs_fin.mem_toFinset.mp (Finset.min'_mem G hG_ne)
    dsimp only [δ]; rw [← hn]; exact sub_pos.mpr (hs_mono (lt_add_one n))
  have hstep_lo (n : ℤ) : δ ≤ s (n + 1) - s n :=
    Finset.min'_le _ _ (hs_fin.mem_toFinset.mpr ⟨n, rfl⟩)
  have hstep_hi (n : ℤ) : s (n + 1) - s n ≤ L :=
    Finset.le_max' _ _ (hs_fin.mem_toFinset.mpr ⟨n, rfl⟩)
  refine ⟨⟨L, hδ_pos.trans_le ((hstep_lo 0).trans (hstep_hi 0)), fun x ↦ ?_⟩,
    isClosed_and_discreteTopology_iff_finite_inter_Icc.mpr fun a b ↦ ?_⟩
  · obtain ⟨n, hsn_le, hx_lt⟩ := exists_int_le_and_lt_succ hδ_pos hstep_lo x
    rcases eq_or_lt_of_le hsn_le with rfl | hsn_lt
    · exact ⟨s n, ⟨n, rfl⟩, le_rfl, by linarith [hstep_lo 0, hstep_hi 0]⟩
    · exact ⟨s (n + 1), ⟨n + 1, rfl⟩, hx_lt.le, by linarith [hstep_hi n]⟩
  · set R : ℝ := max (|a|) (|b|); set K : ℕ := ⌊R / δ⌋₊
    let sumSet : ℕ → Finset ℝ := Nat.rec {0} fun _ acc ↦ (acc ×ˢ G).image fun p ↦ p.1 + p.2
    have hmem_sumSet (k : ℕ) (n : ℤ) : s (n + (k : ℤ)) - s n ∈ sumSet k := by
      induction k with
      | zero => simp [sumSet]
      | succ k ih =>
        change s (n + ((k + 1 : ℕ) : ℤ)) - s n ∈ (sumSet k ×ˢ G).image fun p ↦ p.1 + p.2
        rw [show n + ((k + 1 : ℕ) : ℤ) = (n + (k : ℤ)) + 1 by omega,
          show s (n + (k : ℤ) + 1) - s n =
            (s (n + (k : ℤ)) - s n) + (s (n + (k : ℤ) + 1) - s (n + (k : ℤ))) by ring]
        exact Finset.mem_image.mpr
          ⟨(s (n + (k : ℤ)) - s n, s (n + (k : ℤ) + 1) - s (n + (k : ℤ))),
           Finset.mem_product.mpr ⟨ih, hs_fin.mem_toFinset.mpr ⟨n + (k : ℤ), rfl⟩⟩, rfl⟩
    let posSums : Finset ℝ := (Finset.range (K + 1)).biUnion sumSet
    have hpos_mem {m n : ℤ} (hle : n ≤ m) (hbd : s m - s n ≤ R) : s m - s n ∈ posSums := by
      set k : ℕ := (m - n).toNat; have hmk : m = n + (k : ℤ) := by omega
      have h1 : (k : ℝ) * δ ≤ s m - s n := by
        have := le_add_nat_of_le_sub_succ hstep_lo n k; rw [← hmk] at this; linarith
      have hk_le : k ≤ K := Nat.le_floor ((le_div_iff₀ hδ_pos).mpr (h1.trans hbd))
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), hmk ▸ hmem_sumSet k n⟩
    refine (posSums ∪ posSums.image Neg.neg).finite_toSet.subset ?_
    rintro d ⟨⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩, had, hdb⟩
    have hd_abs : |s m - s n| ≤ R := abs_le.mpr
      ⟨by linarith [neg_abs_le a, le_max_left (|a|) (|b|)],
       by linarith [le_abs_self b, le_max_right (|a|) (|b|)]⟩
    rw [Finset.mem_coe, Finset.mem_union]
    rcases le_or_gt n m with hle | hgt
    · exact Or.inl (hpos_mem hle ((le_abs_self _).trans hd_abs))
    · refine Or.inr (Finset.mem_image.mpr ⟨s n - s m, hpos_mem hgt.le ?_, by ring⟩)
      rw [← abs_sub_comm] at hd_abs; exact (le_abs_self _).trans hd_abs

private lemma flc_of_hasBoundedGaps_and_closed_discrete {S : Set ℝ}
    (hbg : HasBoundedGaps S) (hclosed : IsClosed (S - S)) (hdisc : DiscreteTopology ↥(S - S)) :
    HasFiniteLocalComplexity S := by
  classical
  obtain ⟨L, hL_pos, hgap⟩ := hbg; obtain ⟨x₀, hx₀S, -⟩ := hgap 0
  have hlf_diff := isClosed_and_discreteTopology_iff_finite_inter_Icc.mp ⟨hclosed, hdisc⟩
  have hlf (a b : ℝ) : (S ∩ Set.Icc a b).Finite :=
    ((hlf_diff (a - x₀) (b - x₀)).image (· + x₀)).subset fun y ⟨hyS, hay, hyb⟩ ↦
      ⟨y - x₀, ⟨Set.sub_mem_sub hyS hx₀S, by linarith, by linarith⟩, sub_add_cancel y x₀⟩
  have hnext_fin (x : ℝ) : (S ∩ Set.Ioc x (x + 1 + L)).Finite :=
    (hlf x (x + 1 + L)).subset (Set.inter_subset_inter_right S Set.Ioc_subset_Icc_self)
  have hnext_ne (x : ℝ) : (hnext_fin x).toFinset.Nonempty := by
    obtain ⟨y, hyS, hy1, hy2⟩ := hgap (x + 1)
    exact ⟨y, (hnext_fin x).mem_toFinset.mpr ⟨hyS, by linarith, by linarith⟩⟩
  let nextS (x : ℝ) : ℝ := (hnext_fin x).toFinset.min' (hnext_ne x)
  have hnext_mem (x : ℝ) : nextS x ∈ S ∧ x < nextS x ∧ nextS x ≤ x + 1 + L :=
    (hnext_fin x).mem_toFinset.mp (Finset.min'_mem (hnext_fin x).toFinset (hnext_ne x))
  have hnext_le {x y : ℝ} (hy : y ∈ S) (hxy : x < y) : nextS x ≤ y := by
    by_cases hy_hi : y ≤ x + 1 + L
    · exact Finset.min'_le _ _ ((hnext_fin x).mem_toFinset.mpr ⟨hy, hxy, hy_hi⟩)
    · linarith [(hnext_mem x).2.2]
  have hnext_gap (x : ℝ) : nextS x - x ≤ L := by
    by_contra! hgt; obtain ⟨y, hyS, hy_lo, hy_hi⟩ := hgap (x + (nextS x - x - L) / 2)
    linarith [hnext_le (x := x) hyS (by linarith)]
  have hprev_fin (x : ℝ) : (S ∩ Set.Ico (x - 1 - L) x).Finite :=
    (hlf (x - 1 - L) x).subset (Set.inter_subset_inter_right S Set.Ico_subset_Icc_self)
  have hprev_ne (x : ℝ) : (hprev_fin x).toFinset.Nonempty := by
    obtain ⟨y, hyS, hy1, hy2⟩ := hgap (x - 1 - L)
    exact ⟨y, (hprev_fin x).mem_toFinset.mpr ⟨hyS, hy1, by linarith⟩⟩
  let prevS (x : ℝ) : ℝ := (hprev_fin x).toFinset.max' (hprev_ne x)
  have hprev_mem (x : ℝ) : prevS x ∈ S ∧ x - 1 - L ≤ prevS x ∧ prevS x < x :=
    (hprev_fin x).mem_toFinset.mp (Finset.max'_mem (hprev_fin x).toFinset (hprev_ne x))
  have hprev_ge {x y : ℝ} (hy : y ∈ S) (hyx : y < x) : y ≤ prevS x := by
    by_cases hy_lo : x - 1 - L ≤ y
    · exact Finset.le_max' _ _ ((hprev_fin x).mem_toFinset.mpr ⟨hy, hy_lo, hyx⟩)
    · linarith [(hprev_mem x).2.1]
  have hnext_prev {x : ℝ} (hx : x ∈ S) : nextS (prevS x) = x := by
    refine le_antisymm (hnext_le hx (hprev_mem x).2.2) ?_; by_contra! hlt
    linarith [hprev_ge (hnext_mem (prevS x)).1 hlt, (hnext_mem (prevS x)).2.1]
  let s : ℤ → ℝ | Int.ofNat k => nextS^[k] x₀ | Int.negSucc k => prevS^[k + 1] x₀
  have hit_next (k : ℕ) : nextS^[k] x₀ ∈ S :=
    Nat.rec hx₀S (fun i _ ↦ by rw [Function.iterate_succ_apply']; exact (hnext_mem _).1) k
  have hit_prev (k : ℕ) : prevS^[k] x₀ ∈ S :=
    Nat.rec hx₀S (fun i _ ↦ by rw [Function.iterate_succ_apply']; exact (hprev_mem _).1) k
  have hs_mem (n : ℤ) : s n ∈ S := Int.casesOn n hit_next fun k ↦ hit_prev (k + 1)
  have hs_succ (n : ℤ) : s (n + 1) = nextS (s n) := by
    cases n with
    | ofNat k => exact Function.iterate_succ_apply' nextS k x₀
    | negSucc k => cases k with
      | zero => exact (hnext_prev hx₀S).symm
      | succ k =>
        change prevS^[k + 1] x₀ = nextS (prevS^[k + 2] x₀)
        rw [Function.iterate_succ_apply' prevS (k + 1) x₀]
        exact (hnext_prev (hit_prev (k + 1))).symm
  have hs_mono : StrictMono s :=
    strictMono_int_of_lt_succ fun n ↦ by rw [hs_succ]; exact (hnext_mem (s n)).2.1
  obtain ⟨δ, hδ_pos, hsep⟩ := exists_pos_le_abs_sub_of_finite_sub_inter_Icc (hlf_diff (-1) 1)
  have hstep_δ (n : ℤ) : δ ≤ s (n + 1) - s n := by
    have hlt := hs_mono (lt_add_one n); have hle := hsep _ (hs_mem (n + 1)) _ (hs_mem n) hlt.ne'
    rwa [abs_of_pos (sub_pos.mpr hlt)] at hle
  refine ⟨s, hs_mono, Set.ext fun y ↦ ?_, (hlf_diff 0 L).subset ?_⟩
  · simp only [Set.mem_range]; refine ⟨by rintro ⟨n, rfl⟩; exact hs_mem n, fun hyS ↦ ?_⟩
    obtain ⟨n, hsn_le, hy_lt⟩ := exists_int_le_and_lt_succ hδ_pos hstep_δ y
    refine ⟨n, le_antisymm hsn_le ?_⟩; by_contra! hlt
    have := hnext_le hyS hlt; rw [← hs_succ] at this; linarith
  · rintro _ ⟨n, rfl⟩; dsimp only
    exact ⟨Set.sub_mem_sub (hs_mem (n + 1)) (hs_mem n),
      sub_nonneg.mpr (hs_mono (lt_add_one n)).le, by rw [hs_succ]; exact hnext_gap (s n)⟩

/-- **Difference-set characterization of FLC.** `S ⊆ ℝ` has finite local complexity iff `S` has
bounded gaps and `S - S` is closed and discrete in `ℝ`. -/
theorem hasFiniteLocalComplexity_iff_boundedGaps_and_discrete_closed {S : Set ℝ} :
    HasFiniteLocalComplexity S ↔
      HasBoundedGaps S ∧ IsClosed (S - S) ∧ DiscreteTopology ↥(S - S) :=
  ⟨hasBoundedGaps_and_closed_discrete_of_flc,
   fun ⟨hbg, hc, hd⟩ ↦ flc_of_hasBoundedGaps_and_closed_discrete hbg hc hd⟩

/-- Every set of finite local complexity on `ℝ` is uniformly discrete. -/
theorem HasFiniteLocalComplexity.exists_pos_le_abs_sub {S : Set ℝ}
    (hS : HasFiniteLocalComplexity S) : ∃ δ > 0, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y| :=
  exists_pos_le_abs_sub_of_finite_sub_inter_Icc
    ((isClosed_and_discreteTopology_iff_finite_inter_Icc.mp
      (hasBoundedGaps_and_closed_discrete_of_flc hS).2) (-1) 1)

/-- Positive witness: every nonempty periodic set on `ℝ` has finite local complexity. -/
theorem IsPeriodicSet.hasFiniteLocalComplexity {S : Set ℝ} (hS : IsPeriodicSet S)
    (hne : S.Nonempty) : HasFiniteLocalComplexity S := by
  rw [hasFiniteLocalComplexity_iff_boundedGaps_and_discrete_closed]
  refine ⟨?_, isClosed_and_discreteTopology_iff_finite_inter_Icc.mpr hS.sub_self.finite_inter_Icc⟩
  obtain ⟨a, ha, hper⟩ := hS.exists_pos_forall_mem_iff_add_mem; obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨a, ha, fun x ↦ ?_⟩; set k : ℤ := ⌈(x - x₀) / a⌉
  refine ⟨a * (k : ℝ) + x₀, (mem_iff_add_int_mul_of_period hper k x₀).mp hx₀,
    by linarith [(div_le_iff₀ ha).mp (Int.le_ceil ((x - x₀) / a))], ?_⟩
  linarith [(lt_div_iff₀ ha).mp (by linarith [Int.ceil_lt_add_one ((x - x₀) / a)] :
    (k : ℝ) - 1 < (x - x₀) / a)]

/-- Separation witness (part 1): `ℤ \ {0}` has finite local complexity on `ℝ`. -/
theorem hasFiniteLocalComplexity_int_sdiff_zero :
    HasFiniteLocalComplexity (Set.range (Int.cast : ℤ → ℝ) \ {0}) := by
  rw [hasFiniteLocalComplexity_iff_boundedGaps_and_discrete_closed]
  have hP : IsPeriodicSet {x : ℝ | ∃ (k : ℤ) (t : ℝ), t ∈ ({0} : Finset ℝ) ∧ x = 1 * (k : ℝ) + t} :=
    ⟨1, one_pos, {0}, rfl⟩
  have hsub : Set.range (Int.cast : ℤ → ℝ) \ {0} ⊆
      {x : ℝ | ∃ (k : ℤ) (t : ℝ), t ∈ ({0} : Finset ℝ) ∧ x = 1 * (k : ℝ) + t} := by
    rintro x ⟨⟨k, rfl⟩, -⟩; exact ⟨k, 0, by simp, by ring⟩
  refine ⟨⟨2, two_pos, fun x ↦ ?_⟩, isClosed_and_discreteTopology_iff_finite_inter_Icc.mpr
    fun a b ↦ (hP.sub_self.finite_inter_Icc a b).subset
      (Set.inter_subset_inter_left _ (Set.sub_subset_sub hsub hsub))⟩
  by_cases hx0 : (⌈x⌉ : ℤ) = 0
  · have hle : x ≤ 0 := by simpa [hx0] using Int.le_ceil x
    have hgt : -1 < x := by linarith [show (⌈x⌉ : ℝ) < x + 1 from Int.ceil_lt_add_one x,
      show ((⌈x⌉ : ℤ) : ℝ) = 0 by exact_mod_cast hx0]
    exact ⟨1, ⟨⟨1, Int.cast_one⟩, one_ne_zero⟩, by linarith, by linarith⟩
  · exact ⟨(⌈x⌉ : ℝ), ⟨⟨⌈x⌉, rfl⟩, Int.cast_ne_zero.mpr hx0⟩, Int.le_ceil x,
      by linarith [Int.ceil_lt_add_one x]⟩

/-- Separation witness (part 2): `ℤ \ {0}` is not a periodic set on `ℝ`. -/
theorem not_isPeriodicSet_int_sdiff_zero :
    ¬ IsPeriodicSet (Set.range (Int.cast : ℤ → ℝ) \ {0}) := fun hper ↦ by
  obtain ⟨a, ha, hshift⟩ := hper.exists_pos_forall_mem_iff_add_mem
  obtain ⟨⟨m, hm⟩, -⟩ := (hshift 1).mp ⟨⟨1, Int.cast_one⟩, one_ne_zero⟩
  set k : ℤ := m - 1; have ha_eq : a = (k : ℝ) := by dsimp only [k]; push_cast; linarith
  have hk_pos : 0 < k := by exact_mod_cast (ha_eq ▸ ha)
  have hzero_mem := (hshift ((-k : ℤ) : ℝ)).mp ⟨⟨-k, rfl⟩, Int.cast_ne_zero.mpr (by omega)⟩
  rw [ha_eq, Int.cast_neg, neg_add_cancel] at hzero_mem; exact hzero_mem.2 rfl

/-- Separation witness (part 3): `ℤ ∪ √2 ℤ` has bounded gaps on `ℝ`. -/
theorem hasBoundedGaps_int_union_sqrt_two_mul :
    HasBoundedGaps
      (Set.range (Int.cast : ℤ → ℝ) ∪ Set.range (fun k : ℤ ↦ Real.sqrt 2 * (k : ℝ))) :=
  ⟨1, one_pos, fun x ↦ ⟨(⌈x⌉ : ℝ), Or.inl ⟨⌈x⌉, rfl⟩, Int.le_ceil x,
    by linarith [Int.ceil_lt_add_one x]⟩⟩

/-- Separation witness (part 4): `ℤ ∪ √2 ℤ` does not have finite local complexity. -/
theorem not_hasFiniteLocalComplexity_int_union_sqrt_two_mul :
    ¬ HasFiniteLocalComplexity
      (Set.range (Int.cast : ℤ → ℝ) ∪ Set.range (fun k : ℤ ↦ Real.sqrt 2 * (k : ℝ))) :=
  fun hflc ↦ irrational_sqrt_two <| by
    obtain ⟨q, hq⟩ := exists_rat_eq_div_of_arithProg_subset_of_uniformlyDiscrete
      (a₁ := Real.sqrt 2) (a₂ := 1) (b₁ := 0) (b₂ := 0) (Real.sqrt_pos.mpr (by norm_num)) one_pos
      (fun x h ↦ h.elim (fun ⟨k, hk⟩ ↦ Or.inr ⟨k, by linarith⟩)
        fun ⟨k, hk⟩ ↦ Or.inl ⟨k, by linarith⟩) hflc.exists_pos_le_abs_sub
    exact ⟨q, by simpa using hq⟩

/-- Adjoining `√2` to `ℤ` preserves `HasFiniteLocalComplexity` (contrasting with `ℤ ∪ √2 ℤ`). -/
theorem hasFiniteLocalComplexity_int_union_singleton_sqrt_two :
    HasFiniteLocalComplexity (Set.range (Int.cast : ℤ → ℝ) ∪ {Real.sqrt 2}) := by
  classical
  rw [hasFiniteLocalComplexity_iff_boundedGaps_and_discrete_closed]
  have hP : IsPeriodicSet
      {x : ℝ | ∃ (k : ℤ) (t : ℝ), t ∈ ({0, Real.sqrt 2} : Finset ℝ) ∧ x = 1 * (k : ℝ) + t} :=
    ⟨1, one_pos, {0, Real.sqrt 2}, rfl⟩
  have hsub : Set.range (Int.cast : ℤ → ℝ) ∪ {Real.sqrt 2} ⊆
      {x : ℝ | ∃ (k : ℤ) (t : ℝ), t ∈ ({0, Real.sqrt 2} : Finset ℝ) ∧ x = 1 * (k : ℝ) + t} := by
    rintro x (⟨k, rfl⟩ | rfl); · exact ⟨k, 0, by simp, by ring⟩
    · exact ⟨0, Real.sqrt 2, by simp, by ring⟩
  exact ⟨⟨1, one_pos, fun x ↦ ⟨(⌈x⌉ : ℝ), Or.inl ⟨⌈x⌉, rfl⟩, Int.le_ceil x,
    by linarith [Int.ceil_lt_add_one x]⟩⟩,
    isClosed_and_discreteTopology_iff_finite_inter_Icc.mpr fun a b ↦
      (hP.sub_self.finite_inter_Icc a b).subset
        (Set.inter_subset_inter_left _ (Set.sub_subset_sub hsub hsub))⟩

/-- Negative witness for `HasBoundedGaps`: `[0, ∞)` is nonempty yet fails `HasBoundedGaps`. -/
theorem not_hasBoundedGaps_Ici_zero : ¬ HasBoundedGaps (Set.Ici (0 : ℝ)) := fun ⟨L, _, hgap⟩ ↦ by
  obtain ⟨x, hx0, -, hxhi⟩ := hgap (-(L + 1)); linarith [Set.mem_Ici.mp hx0]

/-! ### 4. Compactly Supported `L¹` Fourier Real-Zero Set Discreteness -/

/-- Complex Fourier--Laplace extension `z ↦ ∫ x : ℝ, exp(-2 π i z x) φ(x) dx` of `φ : ℝ → ℂ`. -/
def complexFourierIntegral (φ : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * z * (x : ℂ)) * φ x

/-- Definitional equality for `MeasureTheory.complexFourierIntegral`. -/
theorem complexFourierIntegral_def (φ : ℝ → ℂ) :
    complexFourierIntegral φ =
      fun z : ℂ ↦ ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * z * (x : ℂ)) * φ x := rfl

@[simp, grind =]
theorem complexFourierIntegral_apply (φ : ℝ → ℂ) (z : ℂ) :
    complexFourierIntegral φ z =
      ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * z * (x : ℂ)) * φ x := rfl

/-- On the real axis `z = (ξ : ℂ)`, `complexFourierIntegral φ (ξ : ℂ)` agrees with `𝓕 φ ξ`. -/
theorem complexFourierIntegral_ofReal (φ : ℝ → ℂ) (ξ : ℝ) :
    complexFourierIntegral φ (ξ : ℂ) = 𝓕 φ ξ := by
  rw [complexFourierIntegral_apply, Real.fourier_real_eq_integral_exp_smul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    simp only [smul_eq_mul]; congr 2; push_cast; ring)

/-- For any compactly supported integrable `φ : ℝ → ℂ`, `complexFourierIntegral φ` is entire. -/
theorem differentiable_complexFourierIntegral {φ : ℝ → ℂ} (hφ : Integrable φ volume)
    (hsupp : HasCompactSupport φ) : Differentiable ℂ (complexFourierIntegral φ) := by
  obtain ⟨R, hR_sub⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
    hsupp.isCompact.isBounded
  set R' : ℝ := max R 1
  have hφ_out (x : ℝ) (hx : R' < |x|) : φ x = 0 := Function.notMem_support.mp fun hmem ↦ by
    have hcb := hR_sub (subset_tsupport φ hmem)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hcb; linarith [le_max_left R 1]
  set K : ℂ → ℝ → ℂ := fun z x ↦ Complex.exp (-2 * Real.pi * Complex.I * z * (x : ℂ)) * φ x
  set K' : ℂ → ℝ → ℂ := fun z x ↦
    (-2 * Real.pi * Complex.I * (x : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I * z * (x : ℂ)) * φ x
  have hexp_bd (z : ℂ) (x : ℝ) (hx : |x| ≤ R') :
      ‖Complex.exp (-2 * Real.pi * Complex.I * z * (x : ℂ))‖ ≤
        Real.exp (2 * Real.pi * ‖z‖ * R') := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    rw [show (-2 * (Real.pi : ℂ) * Complex.I * z * (x : ℂ)).re = 2 * Real.pi * z.im * x by
      simp [Complex.mul_re, Complex.mul_im]]
    calc 2 * Real.pi * z.im * x ≤ |2 * Real.pi * z.im * x| := le_abs_self _
      _ = 2 * Real.pi * |z.im| * |x| := by rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]
      _ ≤ 2 * Real.pi * ‖z‖ * R' := by gcongr; exact Complex.abs_im_le_norm z
  have hK_meas (z : ℂ) : AEStronglyMeasurable (K z) volume :=
    (Complex.continuous_exp.comp (continuous_const.mul
      Complex.continuous_ofReal)).aestronglyMeasurable.mul hφ.aestronglyMeasurable
  have hK_int (z : ℂ) : Integrable (K z) volume := by
    refine (hφ.norm.const_mul (Real.exp (2 * Real.pi * ‖z‖ * R'))).mono' (hK_meas z)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : |x| ≤ R'
    · simp only [K, norm_mul]; exact mul_le_mul_of_nonneg_right (hexp_bd z x hx) (norm_nonneg _)
    · push Not at hx; simp [K, hφ_out x hx]
  intro z₀; set M : ℝ := Real.exp (2 * Real.pi * (‖z₀‖ + 1) * R')
  set bound : ℝ → ℝ := fun x ↦ (2 * Real.pi * R' * M) * ‖φ x‖
  have hK'0_meas : AEStronglyMeasurable (K' z₀) volume :=
    ((continuous_const.mul Complex.continuous_ofReal).mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable.mul
      hφ.aestronglyMeasurable
  have hdiff_pt (x : ℝ) (z : ℂ) : HasDerivAt (K · x) (K' z x) z := by
    have hlin : HasDerivAt (fun w : ℂ ↦ -2 * (Real.pi : ℂ) * Complex.I * w * (x : ℂ))
        (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) z :=
      (((hasDerivAt_id z).const_mul (-2 * (Real.pi : ℂ) * Complex.I)).mul_const
        (x : ℂ)).congr_deriv (by ring)
    exact (hlin.cexp.mul_const (φ x)).congr_deriv (by simp only [K']; ring)
  have hdom (x : ℝ) (z : ℂ) (hz : z ∈ Metric.ball z₀ 1) : ‖K' z x‖ ≤ bound x := by
    by_cases hx : |x| ≤ R'
    · have hz_le : ‖z‖ ≤ ‖z₀‖ + 1 := by
        linarith [show ‖z - z₀‖ < 1 by simpa [dist_eq_norm] using hz,
          sub_add_cancel z z₀ ▸ norm_add_le (z - z₀) z₀]
      have hexp_z : ‖Complex.exp (-2 * Real.pi * Complex.I * z * (x : ℂ))‖ ≤ M :=
        (hexp_bd z x hx).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hz_le Real.two_pi_pos.le)
          (le_trans zero_le_one (le_max_right R 1))))
      have hcoef : ‖-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)‖ ≤ 2 * Real.pi * R' := by
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
          Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_one,
          Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hx Real.two_pi_pos.le
      dsimp only [K', bound]; rw [norm_mul, norm_mul]
      have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hcoef hexp_z (norm_nonneg _) (by positivity)) (norm_nonneg _)
    · push Not at hx; simp [K', bound, hφ_out x hx]
  rw [complexFourierIntegral_def]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Filter.Eventually.of_forall hK_meas) (hK_int z₀) hK'0_meas (Filter.Eventually.of_forall hdom)
    (hφ.norm.const_mul _) (Filter.Eventually.of_forall fun x z _ ↦ hdiff_pt x z)).2.differentiableAt

/-- Compactly supported integrable `φ : ℝ → ℂ` makes `complexFourierIntegral φ` analytic on `ℂ`. -/
theorem analyticOnNhd_complexFourierIntegral {φ : ℝ → ℂ} (hφ : Integrable φ volume)
    (hsupp : HasCompactSupport φ) : AnalyticOnNhd ℂ (complexFourierIntegral φ) Set.univ :=
  (differentiable_complexFourierIntegral hφ hsupp).differentiableOn.analyticOnNhd isOpen_univ

/-- If `φ : ℝ → ℂ` is integrable and not a.e. zero, `𝓕 φ` does not vanish identically on `ℝ`. -/
theorem exists_fourier_ne_zero_of_integrable {φ : ℝ → ℂ} (hφ : Integrable φ volume)
    (hne : ¬ (φ =ᵐ[volume] 0)) : ∃ ξ : ℝ, 𝓕 φ ξ ≠ 0 := by
  by_contra! hall; exact hne (ae_eq_zero_of_integrable_of_fourier_eq_zero hφ hall)

/-- Integrable `φ` with `¬ (φ =ᵐ[volume] 0)` has `complexFourierIntegral φ` nonzero on `ℝ`. -/
theorem exists_complexFourierIntegral_ofReal_ne_zero {φ : ℝ → ℂ} (hφ : Integrable φ volume)
    (hne : ¬ (φ =ᵐ[volume] 0)) : ∃ ξ : ℝ, complexFourierIntegral φ (ξ : ℂ) ≠ 0 := by
  obtain ⟨ξ, hξ⟩ := exists_fourier_ne_zero_of_integrable hφ hne
  exact ⟨ξ, by rwa [complexFourierIntegral_ofReal]⟩

/-- **Discreteness and closedness of real Fourier zeros.** If `φ : ℝ → ℂ` is integrable, compactly
supported, and not almost everywhere zero, then `{ξ : ℝ | 𝓕 φ ξ = 0}` is closed and discrete. -/
theorem isClosed_and_discreteTopology_setOf_fourier_eq_zero {φ : ℝ → ℂ}
    (hφ : Integrable φ volume) (hsupp : HasCompactSupport φ) (hne : ¬ (φ =ᵐ[volume] 0)) :
    IsClosed {ξ : ℝ | 𝓕 φ ξ = 0} ∧ DiscreteTopology ↥{ξ : ℝ | 𝓕 φ ξ = 0} := by
  have hF_diff := differentiable_complexFourierIntegral hφ hsupp
  have hF_ana := analyticOnNhd_complexFourierIntegral hφ hsupp
  obtain ⟨ξ₁, hξ₁⟩ := exists_complexFourierIntegral_ofReal_ne_zero hφ hne
  have hset : {ξ : ℝ | 𝓕 φ ξ = 0} = (fun ξ : ℝ ↦ complexFourierIntegral φ (ξ : ℂ)) ⁻¹' {0} :=
    Set.ext fun ξ ↦ by
      rw [Set.mem_preimage, Set.mem_singleton_iff, mem_ofPred_eq, complexFourierIntegral_ofReal]
  refine ⟨hset ▸ isClosed_singleton.preimage (hF_diff.continuous.comp Complex.continuous_ofReal),
    discreteTopology_subtype_iff'.mpr fun ξ₀ hξ₀ ↦ ?_⟩
  rcases (hF_ana (ξ₀ : ℂ) (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with
    heq | hne_nhds
  · exact (hξ₁ (hF_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ (ξ₀ : ℂ)) heq (Set.mem_univ (ξ₁ : ℂ)))).elim
  · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hne_nhds)
    refine ⟨Metric.ball ξ₀ ε, isOpen_ball, Set.ext fun ξ ↦ ?_⟩
    simp only [Set.mem_inter_iff, Metric.mem_ball, mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hdist, hz0⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨by rwa [dist_self], hξ₀⟩⟩
    by_contra hne_ξ
    exact hball (by rwa [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, ← Real.dist_eq])
      (fun h ↦ hne_ξ (Complex.ofReal_inj.mp h)) ((complexFourierIntegral_ofReal φ ξ).trans hz0)

/-- **Subset inheritance for closed discrete sets adjoining `0`.** If `Z ⊆ ℝ` is closed and
discrete, then every subset `D ⊆ insert (0 : ℝ) Z` (`D \ {0} ⊆ Z`) is closed and discrete. -/
theorem isClosed_and_discreteTopology_of_subset_insert_zero {Z D : Set ℝ}
    (hZ_closed : IsClosed Z) (hZ_disc : DiscreteTopology ↥Z) (hsub : D ⊆ insert (0 : ℝ) Z) :
    IsClosed D ∧ DiscreteTopology ↥D := by
  have hZ_fin := isClosed_and_discreteTopology_iff_finite_inter_Icc.mp ⟨hZ_closed, hZ_disc⟩
  refine isClosed_and_discreteTopology_iff_finite_inter_Icc.mpr fun a b ↦
    ((hZ_fin a b).insert 0).subset fun x ⟨hxD, hxIcc⟩ ↦ ?_
  rcases hsub hxD with rfl | hxZ; · exact Or.inl rfl
  · exact Or.inr ⟨hxZ, hxIcc⟩

/-- **Specialization to `x ↦ (‖g x‖ ^ 2 : ℂ)` for compactly supported `g ∈ L²(ℝ)`.** -/
theorem isClosed_and_discreteTopology_setOf_fourier_norm_sq_eq_zero
    {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg : MemLp g 2 volume) (hsupp : HasCompactSupport g) (hne : ¬ (g =ᵐ[volume] 0)) :
    IsClosed {ξ : ℝ | 𝓕 (fun x : ℝ ↦ ((‖g x‖ ^ 2 : ℝ) : ℂ)) ξ = 0} ∧
      DiscreteTopology ↥{ξ : ℝ | 𝓕 (fun x : ℝ ↦ ((‖g x‖ ^ 2 : ℝ) : ℂ)) ξ = 0} := by
  refine isClosed_and_discreteTopology_setOf_fourier_eq_zero
    (hg.integrable_norm_pow two_ne_zero).ofReal
    (hsupp.comp_left (g := fun v : E ↦ ((‖v‖ ^ 2 : ℝ) : ℂ)) (by simp)) fun h0 ↦ hne ?_
  filter_upwards [h0] with x hx
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp hx))

/-! ### 5. Canonical Layer 3 Tiling-Periodicity Structure Predicates -/

section TilingPeriodicityPredicates

/-- **Compactly supported `L¹` tiling structure predicate**: every nonnegative (a.e.) compactly
supported integrable function `φ : ℝ → ℝ` that tiles `ℝ` at level `1` almost everywhere by
translates along a countable set `T ⊆ ℝ` forces `T` to be a finite disjoint union of arithmetic
progressions. -/
def HasCompactSupportL1TilingDisjointAP : Prop :=
  ∀ (φ : ℝ → ℝ) (T : Set ℝ),
    T.Countable →
    Integrable φ volume →
    HasCompactSupport φ →
    0 ≤ᵐ[volume] φ →
    (∀ᵐ x ∂volume, Summable (fun t : T ↦ φ (x - t.1)) ∧ (∑' t : T, φ (x - t.1)) = 1) →
    IsDisjointUnionArithProg T

/-- Definitional equality for `MeasureTheory.HasCompactSupportL1TilingDisjointAP`. -/
theorem hasCompactSupportL1TilingDisjointAP_def :
    HasCompactSupportL1TilingDisjointAP =
      (∀ (φ : ℝ → ℝ) (T : Set ℝ),
        T.Countable →
        Integrable φ volume →
        HasCompactSupport φ →
        0 ≤ᵐ[volume] φ →
        (∀ᵐ x ∂volume, Summable (fun t : T ↦ φ (x - t.1)) ∧ (∑' t : T, φ (x - t.1)) = 1) →
        IsDisjointUnionArithProg T) := rfl

/-- Unfolding characterization of `MeasureTheory.HasCompactSupportL1TilingDisjointAP`. -/
@[simp, grind =]
theorem hasCompactSupportL1TilingDisjointAP_iff :
    HasCompactSupportL1TilingDisjointAP ↔
      ∀ (φ : ℝ → ℝ) (T : Set ℝ),
        T.Countable →
        Integrable φ volume →
        HasCompactSupport φ →
        0 ≤ᵐ[volume] φ →
        (∀ᵐ x ∂volume, Summable (fun t : T ↦ φ (x - t.1)) ∧ (∑' t : T, φ (x - t.1)) = 1) →
        IsDisjointUnionArithProg T := Iff.rfl

/-- **Finite-local-complexity `L¹` tiling periodicity predicate**: every integrable function
`ψ : ℝ → ℝ` that tiles `ℝ` at level `1` almost everywhere by translates along a set `S ⊆ ℝ` of
finite local complexity forces `S` to be periodic. -/
def HasFLCL1TilingPeriodic : Prop :=
  ∀ (ψ : ℝ → ℝ) (S : Set ℝ),
    Integrable ψ volume →
    HasFiniteLocalComplexity S →
    (∀ᵐ ξ ∂volume, Summable (fun s : S ↦ ψ (ξ - s.1)) ∧ (∑' s : S, ψ (ξ - s.1)) = 1) →
    IsPeriodicSet S

/-- Definitional equality for `MeasureTheory.HasFLCL1TilingPeriodic`. -/
theorem hasFLCL1TilingPeriodic_def :
    HasFLCL1TilingPeriodic =
      (∀ (ψ : ℝ → ℝ) (S : Set ℝ),
        Integrable ψ volume →
        HasFiniteLocalComplexity S →
        (∀ᵐ ξ ∂volume, Summable (fun s : S ↦ ψ (ξ - s.1)) ∧ (∑' s : S, ψ (ξ - s.1)) = 1) →
        IsPeriodicSet S) := rfl

/-- Unfolding characterization of `MeasureTheory.HasFLCL1TilingPeriodic`. -/
@[simp, grind =]
theorem hasFLCL1TilingPeriodic_iff :
    HasFLCL1TilingPeriodic ↔
      ∀ (ψ : ℝ → ℝ) (S : Set ℝ),
        Integrable ψ volume →
        HasFiniteLocalComplexity S →
        (∀ᵐ ξ ∂volume, Summable (fun s : S ↦ ψ (ξ - s.1)) ∧ (∑' s : S, ψ (ξ - s.1)) = 1) →
        IsPeriodicSet S := Iff.rfl

/-- Direct application of `HasCompactSupportL1TilingDisjointAP` to an a.e. level-`1` tiling. -/
theorem HasCompactSupportL1TilingDisjointAP.isDisjointUnionArithProg
    (hKL : HasCompactSupportL1TilingDisjointAP) {φ : ℝ → ℝ} {T : Set ℝ}
    (hT : T.Countable) (hφ : Integrable φ volume) (hsupp : HasCompactSupport φ)
    (hnonneg : 0 ≤ᵐ[volume] φ)
    (htile : ∀ᵐ x ∂volume, Summable (fun t : T ↦ φ (x - t.1)) ∧ (∑' t : T, φ (x - t.1)) = 1) :
    IsDisjointUnionArithProg T :=
  hKL φ T hT hφ hsupp hnonneg htile

/-- Pointwise-tiling specialization of `HasCompactSupportL1TilingDisjointAP`. -/
theorem HasCompactSupportL1TilingDisjointAP.isDisjointUnionArithProg_of_forall_tsum_eq_one
    (hKL : HasCompactSupportL1TilingDisjointAP) {φ : ℝ → ℝ} {T : Set ℝ}
    (hT : T.Countable) (hφ : Integrable φ volume) (hsupp : HasCompactSupport φ)
    (hnonneg : 0 ≤ᵐ[volume] φ)
    (htile : ∀ x : ℝ, Summable (fun t : T ↦ φ (x - t.1)) ∧ (∑' t : T, φ (x - t.1)) = 1) :
    IsDisjointUnionArithProg T :=
  hKL φ T hT hφ hsupp hnonneg (Filter.Eventually.of_forall htile)

/-- Combining `HasCompactSupportL1TilingDisjointAP` with uniform discreteness yields
`IsPeriodicSet T` via Kronecker commensurability. -/
theorem HasCompactSupportL1TilingDisjointAP.isPeriodicSet_of_uniformlyDiscrete
    (hKL : HasCompactSupportL1TilingDisjointAP) {φ : ℝ → ℝ} {T : Set ℝ}
    (hT : T.Countable) (hφ : Integrable φ volume) (hsupp : HasCompactSupport φ)
    (hnonneg : 0 ≤ᵐ[volume] φ)
    (htile : ∀ᵐ x ∂volume, Summable (fun t : T ↦ φ (x - t.1)) ∧ (∑' t : T, φ (x - t.1)) = 1)
    (hud : ∃ δ > 0, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → δ ≤ |x - y|) : IsPeriodicSet T :=
  isPeriodicSet_of_isDisjointUnionArithProg_of_uniformlyDiscrete
    (hKL φ T hT hφ hsupp hnonneg htile) hud

/-- Direct application of `HasFLCL1TilingPeriodic` to an a.e. level-`1` tiling. -/
theorem HasFLCL1TilingPeriodic.isPeriodicSet
    (hFLC : HasFLCL1TilingPeriodic) {ψ : ℝ → ℝ} {S : Set ℝ}
    (hψ : Integrable ψ volume) (hS : HasFiniteLocalComplexity S)
    (htile : ∀ᵐ ξ ∂volume, Summable (fun s : S ↦ ψ (ξ - s.1)) ∧ (∑' s : S, ψ (ξ - s.1)) = 1) :
    IsPeriodicSet S :=
  hFLC ψ S hψ hS htile

/-- Pointwise-tiling specialization of `HasFLCL1TilingPeriodic`. -/
theorem HasFLCL1TilingPeriodic.isPeriodicSet_of_forall_tsum_eq_one
    (hFLC : HasFLCL1TilingPeriodic) {ψ : ℝ → ℝ} {S : Set ℝ}
    (hψ : Integrable ψ volume) (hS : HasFiniteLocalComplexity S)
    (htile : ∀ ξ : ℝ, Summable (fun s : S ↦ ψ (ξ - s.1)) ∧ (∑' s : S, ψ (ξ - s.1)) = 1) :
    IsPeriodicSet S :=
  hFLC ψ S hψ hS (Filter.Eventually.of_forall htile)

/-- Difference-set variant of `HasFLCL1TilingPeriodic` assuming bounded gaps and closed discrete
`S - S`. -/
theorem HasFLCL1TilingPeriodic.isPeriodicSet_of_boundedGaps_and_discrete_closed
    (hFLC : HasFLCL1TilingPeriodic) {ψ : ℝ → ℝ} {S : Set ℝ}
    (hψ : Integrable ψ volume) (hbg : HasBoundedGaps S)
    (hclosed : IsClosed (S - S)) (hdisc : DiscreteTopology ↥(S - S))
    (htile : ∀ᵐ ξ ∂volume, Summable (fun s : S ↦ ψ (ξ - s.1)) ∧ (∑' s : S, ψ (ξ - s.1)) = 1) :
    IsPeriodicSet S :=
  hFLC ψ S hψ
    (hasFiniteLocalComplexity_iff_boundedGaps_and_discrete_closed.mpr ⟨hbg, hclosed, hdisc⟩)
    htile

end TilingPeriodicityPredicates

section StandardAxiomsWitnesses

private lemma not_ae_eq_zero_one : ¬ ((fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[volume] fun _ ↦ (1 : ℝ)) := by
  intro h
  obtain ⟨x, hx⟩ := h.exists
  exact zero_ne_one hx

/-- Non-tiling obstruction: the zero function cannot tile `ℝ` at level `1` a.e. along any set
`T ⊆ ℝ`. -/
theorem not_ae_tsum_eq_one_zero (T : Set ℝ) :
    ¬ ∀ᵐ x ∂volume, Summable (fun t : T ↦ (0 : ℝ → ℝ) (x - t.1)) ∧
      (∑' t : T, (0 : ℝ → ℝ) (x - t.1)) = 1 := fun h ↦ by
  refine not_ae_eq_zero_one ?_
  filter_upwards [h] with x hx
  simpa using hx.2

/-- Non-tiling obstruction: no function `φ : ℝ → ℝ` can tile `ℝ` at level `1` a.e. along `∅`. -/
theorem not_ae_tsum_eq_one_empty (φ : ℝ → ℝ) :
    ¬ ∀ᵐ x ∂volume, Summable (fun t : (∅ : Set ℝ) ↦ φ (x - t.1)) ∧
      (∑' t : (∅ : Set ℝ), φ (x - t.1)) = 1 := fun h ↦ by
  refine not_ae_eq_zero_one ?_
  filter_upwards [h] with x hx
  simpa using hx.2

/-- Non-tiling obstruction: an almost-everywhere zero function `φ` cannot tile `ℝ` at level `1`
a.e. along any countable set `T ⊆ ℝ`. -/
theorem not_ae_tsum_eq_one_of_ae_eq_zero {φ : ℝ → ℝ} {T : Set ℝ}
    (hT : T.Countable) (h0 : φ =ᵐ[volume] 0) :
    ¬ ∀ᵐ x ∂volume, Summable (fun t : T ↦ φ (x - t.1)) ∧ (∑' t : T, φ (x - t.1)) = 1 := by
  intro htile
  have hzero_shift : ∀ t ∈ T, ∀ᵐ x ∂volume, φ (x - t) = 0 := fun t _ ↦ by
    have hpre : volume ((fun x : ℝ ↦ x - t) ⁻¹' {y : ℝ | φ y ≠ 0}) = 0 := by
      simpa [sub_eq_add_neg] using
        (measure_preimage_add_right volume (-t) {y : ℝ | φ y ≠ 0}).trans (ae_iff.mp h0)
    exact ae_iff.mpr hpre
  have hall : ∀ᵐ x ∂volume, ∀ t ∈ T, φ (x - t) = 0 :=
    (ae_ball_iff hT).mpr hzero_shift
  refine not_ae_eq_zero_one ?_
  filter_upwards [htile, hall] with x hxt hx0
  have htsum : (∑' t : T, φ (x - t.1)) = 0 := by
    simp [fun t : T ↦ hx0 t.1 t.2]
  exact htsum.symm.trans hxt.2

/-- Any nonnegative (a.e.) integrable function `φ : ℝ → ℝ` that tiles `ℝ` at level `1` a.e. along
a countable set `T ⊆ ℝ` has strictly positive integral `0 < ∫ x, φ x`. -/
theorem integral_pos_of_ae_tsum_eq_one {φ : ℝ → ℝ} {T : Set ℝ}
    (hT : T.Countable) (hφ : Integrable φ volume) (hnonneg : 0 ≤ᵐ[volume] φ)
    (htile : ∀ᵐ x ∂volume, Summable (fun t : T ↦ φ (x - t.1)) ∧ (∑' t : T, φ (x - t.1)) = 1) :
    0 < ∫ x : ℝ, φ x := by
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnonneg) fun h0 ↦ ?_
  have h_ae : φ =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg_ae hnonneg hφ).mp h0.symm
  exact not_ae_tsum_eq_one_of_ae_eq_zero hT h_ae htile

/-- **Positive base-case witness**: `φ₀ := Set.indicator [0, 1) 1` and `T₀ := range (Int.cast)`
satisfy countability, compact support, `L¹` integrability, nonnegativity, finite local complexity,
pointwise and a.e. level-`1` tiling, disjoint-union-of-progressions, and periodicity. -/
theorem tiling_baseCase_indicator_Ico_zero_one_range_intCast :
    let φ₀ : ℝ → ℝ := Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))
    let T₀ : Set ℝ := Set.range (Int.cast : ℤ → ℝ)
    T₀.Countable ∧
    Integrable φ₀ volume ∧
    HasCompactSupport φ₀ ∧
    0 ≤ᵐ[volume] φ₀ ∧
    HasFiniteLocalComplexity T₀ ∧
    (∀ x : ℝ, Summable (fun t : T₀ ↦ φ₀ (x - t.1)) ∧ (∑' t : T₀, φ₀ (x - t.1)) = 1) ∧
    (∀ᵐ x ∂volume, Summable (fun t : T₀ ↦ φ₀ (x - t.1)) ∧ (∑' t : T₀, φ₀ (x - t.1)) = 1) ∧
    IsDisjointUnionArithProg T₀ ∧
    IsPeriodicSet T₀ := by
  intro φ₀ T₀
  have hT₀_cnt : T₀.Countable := Set.countable_range (Int.cast : ℤ → ℝ)
  have hφ₀_int : Integrable φ₀ volume :=
    (integrableOn_const (hs := by simp)).integrable_indicator measurableSet_Ico
  have hφ₀_supp : HasCompactSupport φ₀ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (Set.support_indicator_subset.trans Set.Ico_subset_Icc_self)
  have hφ₀_nonneg : 0 ≤ᵐ[volume] φ₀ :=
    Filter.Eventually.of_forall fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hT₀_per : IsPeriodicSet T₀ := by
    refine ⟨1, one_pos, {0}, Set.ext fun x ↦ ?_⟩
    simp only [T₀, Set.mem_range, mem_ofPred_eq, Finset.mem_singleton]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, 0, rfl, by linarith⟩, fun ⟨k, _, rfl, hk⟩ ↦ ⟨k, by linarith⟩⟩
  have hT₀_flc : HasFiniteLocalComplexity T₀ :=
    hT₀_per.hasFiniteLocalComplexity ⟨0, 0, Int.cast_zero⟩
  have hT₀_ap : IsDisjointUnionArithProg T₀ := hT₀_per.isDisjointUnionArithProg
  have htile : ∀ x : ℝ, Summable (fun t : T₀ ↦ φ₀ (x - t.1)) ∧ (∑' t : T₀, φ₀ (x - t.1)) = 1 := by
    intro x
    let t₀ : T₀ := ⟨(⌊x⌋ : ℝ), ⌊x⌋, rfl⟩
    have hfun : (fun t : T₀ ↦ φ₀ (x - t.1)) = fun t : T₀ ↦ if t = t₀ then (1 : ℝ) else 0 := by
      ext t
      obtain ⟨k, hk⟩ := t.2
      by_cases ht : t = t₀
      · subst ht
        have hmem : x - (⌊x⌋ : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
          ⟨sub_nonneg.mpr (Int.floor_le x), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)⟩
        simp only [φ₀, t₀, Set.indicator_of_mem hmem, ↓reduceIte]
      · have hk_ne : k ≠ ⌊x⌋ := fun heq ↦ ht (Subtype.ext (by simp [t₀, ← hk, heq]))
        have hnotmem : x - t.1 ∉ Set.Ico (0 : ℝ) 1 := by
          rw [← hk, Set.mem_Ico]
          intro ⟨hlo, hhi⟩
          exact hk_ne (Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩).symm
        simp [φ₀, ht, hnotmem]
    rw [hfun]
    exact ⟨summable_of_ne_finset_zero (s := {t₀}) fun t ht ↦ by
      simp only [Finset.mem_singleton] at ht; simp [ht], tsum_ite_eq t₀ (fun _ ↦ (1 : ℝ))⟩
  exact ⟨hT₀_cnt, hφ₀_int, hφ₀_supp, hφ₀_nonneg, hT₀_flc, htile,
    Filter.Eventually.of_forall htile, hT₀_ap, hT₀_per⟩

/-- **Sharpness witness for FLC without tiling**: `φ₀ := Set.indicator [0, 1) 1` fails to tile
`ℝ` at level `1` a.e. along `ℤ \ {0}` (which has FLC yet is not periodic). -/
theorem not_ae_tsum_indicator_Ico_zero_one_int_sdiff_zero :
    let φ₀ : ℝ → ℝ := Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))
    let S₁ : Set ℝ := Set.range (Int.cast : ℤ → ℝ) \ {0}
    ¬ ∀ᵐ x ∂volume, Summable (fun s : S₁ ↦ φ₀ (x - s.1)) ∧ (∑' s : S₁, φ₀ (x - s.1)) = 1 := by
  intro φ₀ S₁ htile
  have hIoo_pos : 0 < volume (Set.Ioo (0 : ℝ) 1) := by simp
  have h_ae_Ioo : ∀ᵐ x ∂volume, x ∈ Set.Ioo (0 : ℝ) 1 → False := by
    filter_upwards [htile] with x hx hIoo
    have hall0 : ∀ s : S₁, φ₀ (x - s.1) = 0 := fun ⟨y, ⟨k, hk⟩, hy0⟩ ↦ by
      have hk0 : k ≠ 0 := fun h ↦ hy0 (by simp [← hk, h])
      have hnotmem : x - y ∉ Set.Ico (0 : ℝ) 1 := by
        rw [← hk, Set.mem_Ico]
        intro ⟨hlo, hhi⟩
        have hfl : (⌊x⌋ : ℤ) = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        have hfl0 : (⌊x⌋ : ℤ) = 0 :=
          Int.floor_eq_iff.mpr ⟨by simpa using hIoo.1.le, by simpa using hIoo.2⟩
        exact hk0 (hfl.symm.trans hfl0)
      simp [φ₀, hnotmem]
    have htsum : (∑' s : S₁, φ₀ (x - s.1)) = 0 := by simp [hall0]
    exact zero_ne_one (htsum.symm.trans hx.2)
  have hnull : volume (Set.Ioo (0 : ℝ) 1) = 0 :=
    measure_mono_null (fun x (hx : x ∈ Set.Ioo (0 : ℝ) 1) ↦ show ¬ (x ∈ Set.Ioo (0 : ℝ) 1 → False)
      from fun h ↦ h hx) (ae_iff.mp h_ae_Ioo)
  exact hIoo_pos.ne' hnull

/-- **Sharpness witness for countability**: `φ₁ := Set.indicator {0} 1` is compactly supported,
integrable, and nonnegative, and tiles `ℝ` everywhere at level `1` along `Set.univ : Set ℝ`, yet
`Set.univ` is uncountable and not a finite disjoint union of arithmetic progressions. -/
theorem tiling_counterexample_indicator_singleton_zero_univ :
    let φ₁ : ℝ → ℝ := Set.indicator ({0} : Set ℝ) (fun _ ↦ (1 : ℝ))
    let T₁ : Set ℝ := Set.univ
    Integrable φ₁ volume ∧
    HasCompactSupport φ₁ ∧
    0 ≤ᵐ[volume] φ₁ ∧
    (∀ x : ℝ, Summable (fun t : T₁ ↦ φ₁ (x - t.1)) ∧ (∑' t : T₁, φ₁ (x - t.1)) = 1) ∧
    ¬ T₁.Countable ∧
    ¬ IsDisjointUnionArithProg T₁ := by
  intro φ₁ T₁
  have hφ₁_ae : φ₁ =ᵐ[volume] 0 := by
    refine ae_iff.mpr (measure_mono_null (t := ({0} : Set ℝ)) (fun x hx ↦ ?_)
      (Real.volume_singleton (a := (0 : ℝ))))
    by_contra h0
    exact hx (Set.indicator_of_notMem h0 _)
  have hφ₁_int : Integrable φ₁ volume := (integrable_zero ℝ ℝ volume).congr hφ₁_ae.symm
  have hφ₁_supp : HasCompactSupport φ₁ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_singleton Set.support_indicator_subset
  have hφ₁_nonneg : 0 ≤ᵐ[volume] φ₁ :=
    Filter.Eventually.of_forall fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have htile : ∀ x : ℝ, Summable (fun t : T₁ ↦ φ₁ (x - t.1)) ∧ (∑' t : T₁, φ₁ (x - t.1)) = 1 := by
    intro x
    let t₀ : T₁ := ⟨x, trivial⟩
    have hfun : (fun t : T₁ ↦ φ₁ (x - t.1)) = fun t : T₁ ↦ if t = t₀ then (1 : ℝ) else 0 := by
      ext t
      by_cases ht : t = t₀
      · subst ht; simp [φ₁, t₀]
      · have hne : x - t.1 ≠ 0 := sub_ne_zero.mpr fun h ↦ ht (Subtype.ext h.symm)
        simp [φ₁, ht, hne]
    rw [hfun]
    exact ⟨summable_of_ne_finset_zero (s := {t₀}) fun t ht ↦ by
      simp only [Finset.mem_singleton] at ht; simp [ht], tsum_ite_eq t₀ (fun _ ↦ (1 : ℝ))⟩
  have hT₁_ncnt : ¬ T₁.Countable := fun hcnt ↦
    (by simp : (0 : ENNReal) < volume (Set.Ioo (0 : ℝ) 1)).ne'
      (measure_mono_null (Set.subset_univ _) (hcnt.measure_zero volume))
  have hT₁_nap : ¬ IsDisjointUnionArithProg T₁ := by
    rintro ⟨N, a, b, -, -, hEq⟩
    refine hT₁_ncnt ?_
    rw [hEq]
    refine Set.countable_iUnion fun j ↦ ?_
    have hsub : {x : ℝ | ∃ k : ℤ, x = a j * (k : ℝ) + b j} =
        Set.range (fun k : ℤ ↦ a j * (k : ℝ) + b j) := by
      ext x; simp [eq_comm]
    rw [hsub]
    exact Set.countable_range _
  exact ⟨hφ₁_int, hφ₁_supp, hφ₁_nonneg, htile, hT₁_ncnt, hT₁_nap⟩

end StandardAxiomsWitnesses

end MeasureTheory
