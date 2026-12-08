module

public import PaperLib.Geometry.Convex.MinkowskiNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Radius of Robust Feasibility for Uncertain Linear Inequality Systems

This module develops robust counterpart feasibility and the Chuong–Jeyakumar (2017) exact radius
of robust feasibility (RRF) formula for uncertain linear inequality systems
`⟪a i + α • z.1, x⟫_ℝ ≤ b i + α * z.2` (`i : ι`, `z ∈ Z ⊆ E × ℝ`) in real inner product spaces:

1. **Robust counterpart and RRF**: `LinearProgramming.robustCounterpartFeasible`,
   `robustCounterpartFeasible_zero`, `antitone_robustCounterpartFeasible`,
   `convex_robustCounterpartFeasible`, `isClosed_robustCounterpartFeasible`, and
   `LinearProgramming.radiusRobustFeas`.
2. **Hypographical set**: `LinearProgramming.hypographSet`, membership, nonemptiness, convexity,
   and closedness for `[Finite ι]` via `Set.Finite.isCompact_convexHull` and
   `IsClosed.add_left_of_isCompact`.
3. **Chuong–Jeyakumar exact RRF formula**: upper bound
   `le_gauge_of_mem_robustCounterpartFeasible`, lower bound
   `nonempty_robustCounterpartFeasible_of_lt_sInf_gauge` via `geometric_hahn_banach_compact_closed`
   and `InnerProductSpace.toDual`, exact identity `radiusRobustFeas_eq_sInf_gauge`, Euclidean
   product closed ball `eucProdClosedBall` (`Convex.IsCenteredSymmetricConvexBody`, gauge
   `√(‖z.1‖ ^ 2 + z.2 ^ 2)`), SOCP reformulation, and `EuclideanSpace ℝ (Fin n)` specialization.
4. **Non-vacuity and sharpness witnesses**: unit-interval RRF (`1`), asymmetric box RRF (`1 / 2`,
   unattained at the supremum), `EuclideanSpace ℝ (Fin 2)` triangle RRF (`2 / √17`), infeasible
   nominal system (`x ≤ 0`, `-x ≤ -1`) with `radiusRobustFeas = 0 = sInf`, and sharpness witnesses
   for `0 ∈ interior Z` and `IsCompact Z`.

## Main declarations

- `LinearProgramming.robustCounterpartFeasible`, `LinearProgramming.robustCounterpartFeasible_zero`,
  `LinearProgramming.antitone_robustCounterpartFeasible`,
  `LinearProgramming.convex_robustCounterpartFeasible`,
  `LinearProgramming.isClosed_robustCounterpartFeasible`,
  `LinearProgramming.radiusRobustFeas`, `LinearProgramming.radiusRobustFeas_nonneg`.
- `LinearProgramming.hypographSet`, `LinearProgramming.nonempty_hypographSet`,
  `LinearProgramming.convex_hypographSet`, `LinearProgramming.isClosed_hypographSet`.
- `LinearProgramming.le_gauge_of_mem_robustCounterpartFeasible`,
  `LinearProgramming.nonempty_robustCounterpartFeasible_of_lt_sInf_gauge`,
  `LinearProgramming.radiusRobustFeas_eq_sInf_gauge`.
- `LinearProgramming.eucProdClosedBall`, `LinearProgramming.convex_eucProdClosedBall`,
  `LinearProgramming.isCompact_eucProdClosedBall`,
  `LinearProgramming.zero_mem_interior_eucProdClosedBall`,
  `LinearProgramming.isCenteredSymmetricConvexBody_eucProdClosedBall`,
  `LinearProgramming.gauge_eucProdClosedBall`,
  `LinearProgramming.mem_robustCounterpartFeasible_eucProdClosedBall_iff`,
  `LinearProgramming.radiusRobustFeas_eucProdClosedBall_eq_sInf`,
  `LinearProgramming.radiusRobustFeas_euclidean_eq_sInf`.
- Witnesses: `LinearProgramming.radiusRobustFeas_unitInterval_eq_one`,
  `LinearProgramming.radiusRobustFeas_asymmetricBox_eq_half`,
  `LinearProgramming.robustCounterpartFeasible_asymmetricBox_half_eq_empty`,
  `LinearProgramming.radiusRobustFeas_euclideanTriangle_eq`,
  `LinearProgramming.radiusRobustFeas_infeasibleNominal_eq_zero`,
  `LinearProgramming.extendedGauge_lt_extendedRRF_of_notMem_interior`,
  `LinearProgramming.radiusRobustFeas_lt_sInf_gauge_of_not_isCompact`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace Pointwise Topology

namespace LinearProgramming

/-! ### 1. Robust counterpart feasible sets and radius of robust feasibility -/

section RobustCounterpart

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Robust counterpart feasible set at perturbation radius `α : ℝ` for the uncertain linear
inequality system `⟪a i + α • z.1, x⟫_ℝ ≤ b i + α * z.2` (`i : ι`, `z ∈ Z`). -/
def robustCounterpartFeasible (a : ι → E) (b : ι → ℝ) (Z : Set (E × ℝ)) (α : ℝ) : Set E :=
  {x : E | ∀ i : ι, ∀ z ∈ Z, ⟪a i + α • z.1, x⟫_ℝ ≤ b i + α * z.2}

/-- Definitional characterization of `LinearProgramming.robustCounterpartFeasible`. -/
lemma robustCounterpartFeasible_def (a : ι → E) (b : ι → ℝ) (Z : Set (E × ℝ)) (α : ℝ) :
    robustCounterpartFeasible a b Z α =
      {x : E | ∀ i : ι, ∀ z ∈ Z, ⟪a i + α • z.1, x⟫_ℝ ≤ b i + α * z.2} :=
  rfl

@[simp, grind =]
lemma mem_robustCounterpartFeasible_iff {a : ι → E} {b : ι → ℝ} {Z : Set (E × ℝ)} {α : ℝ}
    {x : E} :
    x ∈ robustCounterpartFeasible a b Z α ↔
      ∀ i : ι, ∀ z ∈ Z, ⟪a i + α • z.1, x⟫_ℝ ≤ b i + α * z.2 :=
  Iff.rfl

/-- At radius `α = 0`, provided `Z` is nonempty, `robustCounterpartFeasible` coincides with the
nominal feasible set `{x : E | ∀ i : ι, ⟪a i, x⟫_ℝ ≤ b i}`. -/
theorem robustCounterpartFeasible_zero {a : ι → E} {b : ι → ℝ} {Z : Set (E × ℝ)}
    (hZ : Z.Nonempty) :
    robustCounterpartFeasible a b Z 0 = {x : E | ∀ i : ι, ⟪a i, x⟫_ℝ ≤ b i} := by
  ext x
  obtain ⟨z₀, hz₀⟩ := hZ
  simp only [mem_robustCounterpartFeasible_iff, zero_smul, add_zero, zero_mul, mem_ofPred_eq]
  exact ⟨fun h i ↦ h i z₀ hz₀, fun h i _ _ ↦ h i⟩

/-- When `Z` is convex and contains `0`, the robust counterpart feasible set is antitone in
`α ≥ 0`. -/
theorem antitone_robustCounterpartFeasible {a : ι → E} {b : ι → ℝ} {Z : Set (E × ℝ)}
    (hZc : Convex ℝ Z) (hZ0 : (0 : E × ℝ) ∈ Z) {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) :
    robustCounterpartFeasible a b Z α₂ ⊆ robustCounterpartFeasible a b Z α₁ := by
  intro x hx i z hz
  rcases eq_or_lt_of_le (hα₁.trans hα) with hα₂0 | hα₂pos
  · have hα₁0 : α₁ = 0 := le_antisymm (hα.trans hα₂0.symm.le) hα₁
    simpa [hα₁0, hα₂0] using hx i z hz
  · have ht0 : 0 ≤ α₁ / α₂ := div_nonneg hα₁ hα₂pos.le
    have ht1 : α₁ / α₂ ≤ 1 := (div_le_one hα₂pos).mpr hα
    have hz' : (α₁ / α₂) • z ∈ Z := hZc.smul_mem_of_zero_mem hZ0 hz ⟨ht0, ht1⟩
    have hstep := hx i ((α₁ / α₂) • z) hz'
    have h1 : α₂ • ((α₁ / α₂) • z).1 = α₁ • z.1 := by
      simp only [Prod.smul_fst, smul_smul, mul_div_cancel₀ _ hα₂pos.ne']
    have h2 : α₂ * ((α₁ / α₂) • z).2 = α₁ * z.2 := by
      simp only [Prod.smul_snd, smul_eq_mul]
      field_simp [hα₂pos.ne']
    rwa [h1, h2] at hstep

/-- For any perturbation radius `α`, `robustCounterpartFeasible a b Z α` is convex. -/
theorem convex_robustCounterpartFeasible (a : ι → E) (b : ι → ℝ) (Z : Set (E × ℝ)) (α : ℝ) :
    Convex ℝ (robustCounterpartFeasible a b Z α) := by
  intro x₁ hx₁ x₂ hx₂ t₁ t₂ ht₁ ht₂ ht i z hz
  rw [mem_robustCounterpartFeasible_iff] at hx₁ hx₂
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h1 := mul_le_mul_of_nonneg_left (hx₁ i z hz) ht₁
  have h2 := mul_le_mul_of_nonneg_left (hx₂ i z hz) ht₂
  calc t₁ * ⟪a i + α • z.1, x₁⟫_ℝ + t₂ * ⟪a i + α • z.1, x₂⟫_ℝ
      ≤ t₁ * (b i + α * z.2) + t₂ * (b i + α * z.2) := add_le_add h1 h2
    _ = (t₁ + t₂) * (b i + α * z.2) := by ring
    _ = b i + α * z.2 := by rw [ht, one_mul]

/-- For any perturbation radius `α`, `robustCounterpartFeasible a b Z α` is closed in `E`. -/
theorem isClosed_robustCounterpartFeasible (a : ι → E) (b : ι → ℝ) (Z : Set (E × ℝ)) (α : ℝ) :
    IsClosed (robustCounterpartFeasible a b Z α) := by
  have heq : robustCounterpartFeasible a b Z α =
      ⋂ i : ι, ⋂ z ∈ Z, {x : E | ⟪a i + α • z.1, x⟫_ℝ ≤ b i + α * z.2} := by
    ext x
    simp only [mem_robustCounterpartFeasible_iff, mem_iInter, mem_ofPred_eq]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun z ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_Iic.preimage (innerSL ℝ (a i + α • z.1)).continuous

/-- Radius of robust feasibility (RRF) of the uncertain linear inequality system `(a, b, Z)`:
the supremum of nonnegative perturbation radii `α` for which `robustCounterpartFeasible a b Z α`
is nonempty (with Mathlib's real `sSup ∅ = 0`). -/
noncomputable def radiusRobustFeas (a : ι → E) (b : ι → ℝ) (Z : Set (E × ℝ)) : ℝ :=
  sSup {α : ℝ | 0 ≤ α ∧ (robustCounterpartFeasible a b Z α).Nonempty}

/-- Definitional characterization of `LinearProgramming.radiusRobustFeas`. -/
lemma radiusRobustFeas_def (a : ι → E) (b : ι → ℝ) (Z : Set (E × ℝ)) :
    radiusRobustFeas a b Z =
      sSup {α : ℝ | 0 ≤ α ∧ (robustCounterpartFeasible a b Z α).Nonempty} :=
  rfl

/-- The radius of robust feasibility is always nonnegative. -/
theorem radiusRobustFeas_nonneg (a : ι → E) (b : ι → ℝ) (Z : Set (E × ℝ)) :
    0 ≤ radiusRobustFeas a b Z :=
  Real.sSup_nonneg fun _ h ↦ h.1

end RobustCounterpart

/-! ### 2. Hypographical set -/

section HypographSet

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Hypographical set `conv {(-a i, -b i)} + {0} × (-∞, 0]` associated with the nominal linear
inequality system `⟪a i, x⟫_ℝ ≤ b i`. -/
def hypographSet (a : ι → E) (b : ι → ℝ) : Set (E × ℝ) :=
  convexHull ℝ (Set.range fun i ↦ (-a i, -b i)) + {w : E × ℝ | w.1 = 0 ∧ w.2 ≤ 0}

/-- Definitional characterization of `LinearProgramming.hypographSet`. -/
lemma hypographSet_def (a : ι → E) (b : ι → ℝ) :
    hypographSet a b =
      convexHull ℝ (Set.range fun i ↦ (-a i, -b i)) + {w : E × ℝ | w.1 = 0 ∧ w.2 ≤ 0} :=
  rfl

@[simp, grind =]
lemma mem_hypographSet_iff {a : ι → E} {b : ι → ℝ} {y : E × ℝ} :
    y ∈ hypographSet a b ↔
      ∃ p ∈ convexHull ℝ (Set.range fun i ↦ (-a i, -b i)), p.1 = y.1 ∧ y.2 ≤ p.2 := by
  rw [hypographSet_def, Set.mem_add]
  constructor
  · rintro ⟨p, hp, w, ⟨hw1, hw2⟩, rfl⟩
    exact ⟨p, hp, by simp [hw1], by simp [hw2]⟩
  · rintro ⟨p, hp, hp1, hp2⟩
    refine ⟨p, hp, (0, y.2 - p.2), ⟨rfl, sub_nonpos.mpr hp2⟩, ?_⟩
    ext <;> simp [hp1]

/-- Every negated nominal data pair `(-a i, -b i)` belongs to `hypographSet a b`. -/
theorem neg_pair_mem_hypographSet (a : ι → E) (b : ι → ℝ) (i : ι) :
    (-a i, -b i) ∈ hypographSet a b :=
  mem_hypographSet_iff.mpr ⟨(-a i, -b i), subset_convexHull ℝ _ ⟨i, rfl⟩, rfl, le_rfl⟩

/-- When the constraint index type `ι` is nonempty, `hypographSet a b` is nonempty. -/
theorem nonempty_hypographSet [Nonempty ι] (a : ι → E) (b : ι → ℝ) :
    (hypographSet a b).Nonempty :=
  ⟨_, neg_pair_mem_hypographSet a b (Classical.arbitrary ι)⟩

/-- `hypographSet a b` is convex in `E × ℝ`. -/
theorem convex_hypographSet (a : ι → E) (b : ι → ℝ) : Convex ℝ (hypographSet a b) := by
  refine (convex_convexHull ℝ _).add fun w₁ hw₁ w₂ hw₂ t₁ t₂ ht₁ ht₂ _ ↦ ?_
  refine ⟨?_, ?_⟩
  · simp [hw₁.1, hw₂.1]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    nlinarith [hw₁.2, hw₂.2]

end HypographSet

section HypographClosed

variable {ι E : Type*} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- When the constraint index type `ι` is finite, `hypographSet a b` is closed in `E × ℝ`. -/
theorem isClosed_hypographSet (a : ι → E) (b : ι → ℝ) : IsClosed (hypographSet a b) := by
  have hcomp : IsCompact (convexHull ℝ (Set.range fun i : ι ↦ (-a i, -b i))) :=
    (Set.finite_range _).isCompact_convexHull ℝ
  have hray : IsClosed {w : E × ℝ | w.1 = 0 ∧ w.2 ≤ 0} := by
    have heq : {w : E × ℝ | w.1 = 0 ∧ w.2 ≤ 0} =
        (Prod.fst ⁻¹' {(0 : E)}) ∩ (Prod.snd ⁻¹' Set.Iic (0 : ℝ)) := by
      ext w
      simp
    rw [heq]
    exact (isClosed_singleton.preimage continuous_fst).inter (isClosed_Iic.preimage continuous_snd)
  exact hray.add_left_of_isCompact hcomp

end HypographClosed

/-! ### 3. Chuong–Jeyakumar (2017) exact RRF formula -/

section ChuongJeyakumar

private lemma bddBelow_image_gauge {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Z S : Set (E × ℝ)) : BddBelow (gauge Z '' S) :=
  ⟨0, by rintro _ ⟨w, _, rfl⟩; exact gauge_nonneg w⟩

/-- **Chuong–Jeyakumar upper bound.** If `0 ∈ interior Z`, `0 ≤ α`, `x` is robust feasible at
radius `α`, and `y ∈ hypographSet a b`, then `α ≤ gauge Z y`. -/
theorem le_gauge_of_mem_robustCounterpartFeasible {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ι → E} {b : ι → ℝ} {Z : Set (E × ℝ)} (hZ0 : (0 : E × ℝ) ∈ interior Z)
    {α : ℝ} (hα : 0 ≤ α) {x : E} (hx : x ∈ robustCounterpartFeasible a b Z α)
    {y : E × ℝ} (hy : y ∈ hypographSet a b) :
    α ≤ gauge Z y := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · exact gauge_nonneg y
  let φ : E × ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ ⟪p.1, x⟫_ℝ - p.2
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, inner_add_left]
        ring
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, RingHom.id_apply,
          smul_eq_mul]
        ring }
  have hφ_apply : ∀ p : E × ℝ, φ p = ⟪p.1, x⟫_ℝ - p.2 := fun _ ↦ rfl
  have hφ_ineq : ∀ z ∈ Z, α * φ z ≤ φ y := by
    intro z hz
    obtain ⟨p, hp, hp1, hp2⟩ := mem_hypographSet_iff.mp hy
    have hsub : Set.range (fun i : ι ↦ (-a i, -b i)) ⊆ φ ⁻¹' Set.Ici (α * φ z) := by
      rintro _ ⟨i, rfl⟩
      have hxz := hx i z hz
      rw [inner_add_left, real_inner_smul_left] at hxz
      simp only [Set.mem_preimage, Set.mem_Ici, hφ_apply, inner_neg_left]
      linarith
    have hp_mem : p ∈ φ ⁻¹' Set.Ici (α * φ z) :=
      convexHull_min hsub ((convex_Ici (α * φ z)).linear_preimage φ) hp
    have hp_le : φ p ≤ φ y := by
      rw [hφ_apply, hφ_apply, hp1]
      linarith
    exact le_trans hp_mem hp_le
  let w : E × ℝ := (x, -1)
  have hw_pos : 0 < φ w := by
    rw [hφ_apply]
    dsimp only [w]
    rw [real_inner_self_eq_norm_sq]
    linarith [sq_nonneg ‖x‖]
  have hZnhds : Z ∈ 𝓝 (0 : E × ℝ) := mem_interior_iff_mem_nhds.mp hZ0
  have htend : Filter.Tendsto (fun t : ℝ ↦ t • w) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ t • w) := by fun_prop
    simpa [zero_smul] using hcont.tendsto 0
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (htend hZnhds)
  have hε_pos : 0 < δ / 2 := half_pos hδ_pos
  have hε_mem : (δ / 2) • w ∈ Z := hδ_ball <| by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hε_pos]
    linarith
  have hφy_pos : 0 < φ y := by
    have hε_val : φ ((δ / 2) • w) = (δ / 2) * φ w := by
      simp [smul_eq_mul]
    have hprod : 0 < α * ((δ / 2) * φ w) := mul_pos hα_pos (mul_pos hε_pos hw_pos)
    exact lt_of_lt_of_le hprod (hε_val ▸ hφ_ineq _ hε_mem)
  refine le_csInf (absorbent_nhds_zero hZnhds).gauge_set_nonempty ?_
  rintro r ⟨hr_pos, z, hz, rfl⟩
  have hφr : φ (r • z) = r * φ z := by simp [smul_eq_mul]
  have hφz_pos : 0 < φ z := pos_of_mul_pos_right (hφr ▸ hφy_pos) hr_pos.le
  have hmul : α * φ z ≤ r * φ z := hφr ▸ hφ_ineq z hz
  exact le_of_mul_le_mul_right hmul hφz_pos

/-- **Chuong–Jeyakumar lower bound.** In a finite-dimensional real inner product space `E`, if `ι`
is finite and nonempty, `Z` is compact convex with `0 ∈ interior Z`, the nominal system is
feasible, and `0 ≤ α < sInf (gauge Z '' hypographSet a b)`, then the robust counterpart at radius
`α` is nonempty. -/
theorem nonempty_robustCounterpartFeasible_of_lt_sInf_gauge {ι E : Type*}
    [Finite ι] [Nonempty ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a : ι → E} {b : ι → ℝ} {Z : Set (E × ℝ)}
    (hZc : Convex ℝ Z) (hZk : IsCompact Z) (hZ0 : (0 : E × ℝ) ∈ interior Z)
    (hnom : (robustCounterpartFeasible a b Z 0).Nonempty)
    {α : ℝ} (hα : 0 ≤ α) (hαlt : α < sInf (gauge Z '' hypographSet a b)) :
    (robustCounterpartFeasible a b Z α).Nonempty := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · exact hnom
  have hZnhds : Z ∈ 𝓝 (0 : E × ℝ) := mem_interior_iff_mem_nhds.mp hZ0
  have hdisj : Disjoint (α • Z) (hypographSet a b) := by
    rw [Set.disjoint_left]
    intro y hyZ hyH
    have hy_cl : y ∈ α • closure Z := by
      rcases hyZ with ⟨z, hz, rfl⟩
      exact ⟨z, subset_closure hz, rfl⟩
    have hgauge_le : gauge Z y ≤ α :=
      (gauge_le_iff_mem_smul_closure hZc hZnhds hα_pos).mpr hy_cl
    have hsInf_le : sInf (gauge Z '' hypographSet a b) ≤ gauge Z y :=
      csInf_le (bddBelow_image_gauge Z (hypographSet a b)) (mem_image_of_mem _ hyH)
    linarith
  have hαZ_comp : IsCompact (α • Z) :=
    hZk.image (continuous_const_smul α)
  obtain ⟨L, u, v, hLu, huv, hvL⟩ :=
    geometric_hahn_banach_compact_closed (hZc.smul α) hαZ_comp
      (convex_hypographSet a b) (isClosed_hypographSet a b) hdisj
  let L₁ : StrongDual ℝ E := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let ξ : E := (InnerProductSpace.toDual ℝ E).symm L₁
  let c : ℝ := L (0, 1)
  have hL_eq : ∀ p : E × ℝ, L p = ⟪ξ, p.1⟫_ℝ + c * p.2 := by
    intro p
    have hp : p = (p.1, 0) + p.2 • (0, (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_smul, smul_eq_mul]
    have hL1 : L (p.1, 0) = L₁ p.1 := rfl
    have hξ : L₁ p.1 = ⟪ξ, p.1⟫_ℝ := (InnerProductSpace.toDual_symm_apply).symm
    rw [hL1, hξ, mul_comm p.2 c]
  have hc_nonpos : c ≤ 0 := by
    by_contra hc_pos
    push Not at hc_pos
    let i₀ : ι := Classical.arbitrary ι
    let r : ℝ := max 0 ((L (-a i₀, -b i₀) - v + 1) / c)
    have hr_nonneg : 0 ≤ r := le_max_left _ _
    have hy_mem : (-a i₀, -b i₀) + (0, -r) ∈ hypographSet a b := by
      rw [hypographSet_def]
      exact Set.add_mem_add (subset_convexHull ℝ _ ⟨i₀, rfl⟩) ⟨rfl, neg_nonpos.mpr hr_nonneg⟩
    have hLr : v < L ((-a i₀, -b i₀) + (0, -r)) := hvL _ hy_mem
    have hLstep : L ((-a i₀, -b i₀) + (0, -r)) = L (-a i₀, -b i₀) - r * c := by
      rw [map_add, hL_eq (0, -r), inner_zero_right, zero_add]
      ring
    have hrc : L (-a i₀, -b i₀) - v + 1 ≤ r * c :=
      (div_le_iff₀ hc_pos).mp (le_max_right _ _)
    linarith
  have hpair : ∀ i : ι, ∀ z ∈ Z,
      ⟪a i + α • z.1, ξ⟫_ℝ < -(v - u) + (-c) * (b i + α * z.2) := by
    intro i z hz
    have hLz : L (α • z) < u := hLu (α • z) ⟨z, hz, rfl⟩
    have hLi : v < L (-a i, -b i) := hvL _ (neg_pair_mem_hypographSet a b i)
    rw [hL_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_right] at hLz
    rw [hL_eq, inner_neg_right] at hLi
    dsimp only at hLi
    rw [inner_add_left, real_inner_smul_left, real_inner_comm ξ (a i),
      real_inner_comm ξ z.1]
    linarith
  rcases lt_or_eq_of_le hc_nonpos with hc_neg | hc_zero
  · have hcinv_pos : 0 < (-c)⁻¹ := inv_pos.mpr (neg_pos.mpr hc_neg)
    refine ⟨(-c)⁻¹ • ξ, fun i z hz ↦ ?_⟩
    rw [real_inner_smul_right]
    have hlt := hpair i z hz
    have hle : ⟪a i + α • z.1, ξ⟫_ℝ ≤ (-c) * (b i + α * z.2) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hle hcinv_pos.le
    have hcancel : (-c)⁻¹ * ((-c) * (b i + α * z.2)) = b i + α * z.2 := by
      rw [← mul_assoc, inv_mul_cancel₀ (neg_pos.mpr hc_neg).ne', one_mul]
    exact hmul.trans_eq hcancel
  · obtain ⟨x₀, hx₀⟩ := hnom
    have hx₀_nom : ∀ i : ι, ⟪a i, x₀⟫_ℝ ≤ b i := by
      have h0Z : (0 : E × ℝ) ∈ Z := interior_subset hZ0
      intro i
      simpa using hx₀ i 0 h0Z
    let g : E × ℝ → ℝ := fun z ↦ ⟪z.1, x₀⟫_ℝ - z.2
    have hg_cont : Continuous g := (continuous_fst.inner continuous_const).sub continuous_snd
    obtain ⟨zmax, _, hzmax⟩ :=
      hZk.exists_isMaxOn ⟨(0 : E × ℝ), interior_subset hZ0⟩ hg_cont.continuousOn
    let K : ℝ := α * g zmax
    let δ : ℝ := v - u
    have hδ_pos : 0 < δ := sub_pos.mpr huv
    let M : ℝ := max 0 (K / δ)
    have hM_nonneg : 0 ≤ M := le_max_left _ _
    have hKM : K ≤ M * δ := (div_le_iff₀ hδ_pos).mp (le_max_right _ _)
    refine ⟨x₀ + M • ξ, fun i z hz ↦ ?_⟩
    have hξ_bound : ⟪a i + α • z.1, ξ⟫_ℝ ≤ -δ := by
      have hlt := hpair i z hz
      simp only [hc_zero, neg_zero, zero_mul, add_zero] at hlt
      exact hlt.le
    have hg_le : α * g z ≤ K := mul_le_mul_of_nonneg_left (hzmax hz) hα_pos.le
    rw [inner_add_right, real_inner_smul_right, inner_add_left, real_inner_smul_left]
    have hM_ineq : M * ⟪a i + α • z.1, ξ⟫_ℝ ≤ M * (-δ) :=
      mul_le_mul_of_nonneg_left hξ_bound hM_nonneg
    have hnom_i : ⟪a i, x₀⟫_ℝ ≤ b i := hx₀_nom i
    have hg_def : α * g z = α * ⟪z.1, x₀⟫_ℝ - α * z.2 := by
      simp only [g]
      ring
    linarith

/-- **Chuong–Jeyakumar (2017) exact RRF theorem.** Under finite dimensionality of `E`, finite
nonemptiness of `ι`, compact convexity of `Z` with `0 ∈ interior Z`, and nominal feasibility, the
radius of robust feasibility equals `sInf (gauge Z '' hypographSet a b)`. -/
theorem radiusRobustFeas_eq_sInf_gauge {ι E : Type*}
    [Finite ι] [Nonempty ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a : ι → E} {b : ι → ℝ} {Z : Set (E × ℝ)}
    (hZc : Convex ℝ Z) (hZk : IsCompact Z) (hZ0 : (0 : E × ℝ) ∈ interior Z)
    (hnom : (robustCounterpartFeasible a b Z 0).Nonempty) :
    radiusRobustFeas a b Z = sInf (gauge Z '' hypographSet a b) := by
  let S : Set ℝ := {α : ℝ | 0 ≤ α ∧ (robustCounterpartFeasible a b Z α).Nonempty}
  have hS_ne : S.Nonempty := ⟨0, le_rfl, hnom⟩
  have hH_ne : (gauge Z '' hypographSet a b).Nonempty := (nonempty_hypographSet a b).image (gauge Z)
  have h_upper : ∀ α ∈ S, α ≤ sInf (gauge Z '' hypographSet a b) := fun α ⟨hα, x, hx⟩ ↦
    le_csInf hH_ne
      (by rintro _ ⟨y, hy, rfl⟩; exact le_gauge_of_mem_robustCounterpartFeasible hZ0 hα hx hy)
  have h_le : radiusRobustFeas a b Z ≤ sInf (gauge Z '' hypographSet a b) := csSup_le hS_ne h_upper
  have hS_bdd : BddAbove S := ⟨sInf (gauge Z '' hypographSet a b), h_upper⟩
  refine le_antisymm h_le ?_
  by_contra hlt
  push Not at hlt
  let α : ℝ := (radiusRobustFeas a b Z + sInf (gauge Z '' hypographSet a b)) / 2
  have hα_nonneg : 0 ≤ α := by dsimp [α]; linarith [radiusRobustFeas_nonneg a b Z]
  have hα_lt : α < sInf (gauge Z '' hypographSet a b) := by dsimp [α]; linarith
  have hρ_lt_α : radiusRobustFeas a b Z < α := by dsimp [α]; linarith
  exact not_le_of_gt hρ_lt_α (le_csSup hS_bdd
    ⟨hα_nonneg, nonempty_robustCounterpartFeasible_of_lt_sInf_gauge hZc hZk hZ0 hnom hα_nonneg
      hα_lt⟩)

end ChuongJeyakumar

/-! ### 4. Euclidean product ball and `EuclideanSpace ℝ (Fin n)` specializations -/

section EucProdClosedBall

/-- Unit Euclidean product closed ball `{z : E × ℝ | ‖z.1‖ ^ 2 + z.2 ^ 2 ≤ 1}` in `E × ℝ`. -/
def eucProdClosedBall (E : Type*) [NormedAddCommGroup E] : Set (E × ℝ) :=
  {z : E × ℝ | ‖z.1‖ ^ 2 + z.2 ^ 2 ≤ 1}

/-- Definitional characterization of `LinearProgramming.eucProdClosedBall`. -/
lemma eucProdClosedBall_def (E : Type*) [NormedAddCommGroup E] :
    eucProdClosedBall E = {z : E × ℝ | ‖z.1‖ ^ 2 + z.2 ^ 2 ≤ 1} :=
  rfl

@[simp, grind =]
lemma mem_eucProdClosedBall_iff {E : Type*} [NormedAddCommGroup E] {z : E × ℝ} :
    z ∈ eucProdClosedBall E ↔ ‖z.1‖ ^ 2 + z.2 ^ 2 ≤ 1 :=
  Iff.rfl

private lemma real_sq_combo_le {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
  have ha' : a * (1 - a) = a * b := by rw [show 1 - a = b by linarith]
  have hb' : b * (1 - b) = a * b := by rw [show 1 - b = a by linarith, mul_comm]
  have hrel : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    calc a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
        = a * (1 - a) * u ^ 2 + b * (1 - b) * v ^ 2 - 2 * a * b * u * v := by ring
      _ = a * b * (u - v) ^ 2 := by rw [ha', hb']; ring
  nlinarith [mul_nonneg ha hb, sq_nonneg (u - v)]

variable (E : Type*) [NormedAddCommGroup E]

/-- `eucProdClosedBall E` is closed in `E × ℝ`. -/
theorem isClosed_eucProdClosedBall : IsClosed (eucProdClosedBall E) :=
  isClosed_Iic.preimage (by fun_prop : Continuous fun z : E × ℝ ↦ ‖z.1‖ ^ 2 + z.2 ^ 2)

/-- `eucProdClosedBall E` is bounded in `E × ℝ`. -/
theorem isBounded_eucProdClosedBall : Bornology.IsBounded (eucProdClosedBall E) := by
  refine (Metric.isBounded_closedBall (x := (0 : E × ℝ)) (r := 1)).subset fun z hz ↦ ?_
  rw [mem_eucProdClosedBall_iff] at hz
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le]
  exact ⟨by nlinarith [norm_nonneg z.1, sq_nonneg z.2],
    ⟨by nlinarith [sq_nonneg ‖z.1‖], by nlinarith [sq_nonneg ‖z.1‖]⟩⟩

/-- The origin `(0, 0) : E × ℝ` lies in the interior of `eucProdClosedBall E`. -/
theorem zero_mem_interior_eucProdClosedBall : (0 : E × ℝ) ∈ interior (eucProdClosedBall E) := by
  have hsub : Metric.ball (0 : E × ℝ) (1 / 2) ⊆ eucProdClosedBall E := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs] at hz
    have h1 : ‖z.1‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg z.1, hz.1]
    have h2 : z.2 ^ 2 < 1 / 4 := by nlinarith [abs_nonneg z.2, abs_lt.mp hz.2]
    rw [mem_eucProdClosedBall_iff]
    linarith
  exact (Metric.isOpen_ball.subset_interior_iff.mpr hsub)
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))

variable [NormedSpace ℝ E]

/-- `eucProdClosedBall E` is convex in `E × ℝ`. -/
theorem convex_eucProdClosedBall : Convex ℝ (eucProdClosedBall E) := by
  intro x hx y hy a b ha hb hab
  rw [mem_eucProdClosedBall_iff] at hx hy ⊢
  have h1 : ‖a • x.1 + b • y.1‖ ≤ a * ‖x.1‖ + b * ‖y.1‖ :=
    (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq1 : ‖a • x.1 + b • y.1‖ ^ 2 ≤ (a * ‖x.1‖ + b * ‖y.1‖) ^ 2 :=
    sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr h1
  have hid1 := real_sq_combo_le (u := ‖x.1‖) (v := ‖y.1‖) ha hb hab
  have hid2 := real_sq_combo_le (u := x.2) (v := y.2) ha hb hab
  calc ‖(a • x + b • y).1‖ ^ 2 + (a • x + b • y).2 ^ 2
      = ‖a • x.1 + b • y.1‖ ^ 2 + (a * x.2 + b * y.2) ^ 2 := by
        simp [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    _ ≤ a * (‖x.1‖ ^ 2 + x.2 ^ 2) + b * (‖y.1‖ ^ 2 + y.2 ^ 2) := by linarith
    _ ≤ a * 1 + b * 1 := by nlinarith
    _ = 1 := by linarith

/-- `eucProdClosedBall E` is a centered symmetric convex body in `E × ℝ`. -/
theorem isCenteredSymmetricConvexBody_eucProdClosedBall :
    Convex.IsCenteredSymmetricConvexBody (eucProdClosedBall E) := by
  refine ⟨convex_eucProdClosedBall E, isClosed_eucProdClosedBall E,
    isBounded_eucProdClosedBall E, zero_mem_interior_eucProdClosedBall E, fun z hz ↦ ?_⟩
  simpa [mem_eucProdClosedBall_iff] using hz

/-- When `E` is finite-dimensional, `eucProdClosedBall E` is compact in `E × ℝ`. -/
theorem isCompact_eucProdClosedBall [FiniteDimensional ℝ E] :
    IsCompact (eucProdClosedBall E) := by
  have hsub : eucProdClosedBall E ⊆ Metric.closedBall (0 : E × ℝ) 1 := by
    intro z hz
    rw [mem_eucProdClosedBall_iff] at hz
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [norm_nonneg z.1, sq_nonneg ‖z.1‖, sq_nonneg z.2]
  exact (isCompact_closedBall (0 : E × ℝ) 1).of_isClosed_subset (isClosed_eucProdClosedBall E) hsub

/-- The Minkowski gauge of `eucProdClosedBall E` equals `√(‖z.1‖ ^ 2 + z.2 ^ 2)`. -/
theorem gauge_eucProdClosedBall (z : E × ℝ) :
    gauge (eucProdClosedBall E) z = Real.sqrt (‖z.1‖ ^ 2 + z.2 ^ 2) := by
  have hK := isCenteredSymmetricConvexBody_eucProdClosedBall E
  set r : ℝ := Real.sqrt (‖z.1‖ ^ 2 + z.2 ^ 2)
  have hnn : 0 ≤ ‖z.1‖ ^ 2 + z.2 ^ 2 := by positivity
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (‖z.1‖ ^ 2 + z.2 ^ 2)) with hr0 | hr_pos
  · have hr0' : r = 0 := hr0.symm
    have hsum0 : ‖z.1‖ ^ 2 + z.2 ^ 2 = 0 := by
      have hsq := Real.sq_sqrt hnn
      change r ^ 2 = ‖z.1‖ ^ 2 + z.2 ^ 2 at hsq; rw [hr0'] at hsq; linarith
    have hz1 : z.1 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg z.2, norm_nonneg z.1])
    have hz2 : z.2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖z.1‖])
    have hz0 : z = 0 := Prod.ext hz1 hz2
    rw [hz0, gauge_zero, ← hr0']
  · have hr_sq : r ^ 2 = ‖z.1‖ ^ 2 + z.2 ^ 2 := Real.sq_sqrt hnn
    let w : E × ℝ := r⁻¹ • z
    have hw_norm : ‖w.1‖ ^ 2 + w.2 ^ 2 = 1 := by
      have hw1 : ‖w.1‖ = r⁻¹ * ‖z.1‖ := by
        rw [Prod.smul_fst, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      rw [hw1]; simp only [w, Prod.smul_snd, smul_eq_mul]
      calc (r⁻¹ * ‖z.1‖) ^ 2 + (r⁻¹ * z.2) ^ 2 = (r ^ 2)⁻¹ * (‖z.1‖ ^ 2 + z.2 ^ 2) := by ring
        _ = (r ^ 2)⁻¹ * r ^ 2 := by rw [hr_sq]
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne')
    have hw_front : w ∈ frontier (eucProdClosedBall E) := by
      refine ⟨subset_closure (mem_eucProdClosedBall_iff.mpr hw_norm.le), fun hw_int ↦ ?_⟩
      have htend : Filter.Tendsto (fun t : ℝ ↦ t • w) (𝓝 1) (𝓝 w) := by
        simpa [one_smul] using (by fun_prop : Continuous fun t : ℝ ↦ t • w).tendsto 1
      obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
        Metric.mem_nhds_iff.mp (htend (mem_interior_iff_mem_nhds.mp hw_int))
      have ht_mem : (1 + δ / 2) • w ∈ eucProdClosedBall E := hδ_ball <| by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
        linarith
      rw [mem_eucProdClosedBall_iff] at ht_mem
      have hval : ‖((1 + δ / 2) • w).1‖ ^ 2 + ((1 + δ / 2) • w).2 ^ 2 = (1 + δ / 2) ^ 2 := by
        simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg
          (by linarith : 0 ≤ 1 + δ / 2), smul_eq_mul]
        calc ((1 + δ / 2) * ‖w.1‖) ^ 2 + ((1 + δ / 2) * w.2) ^ 2
            = (1 + δ / 2) ^ 2 * (‖w.1‖ ^ 2 + w.2 ^ 2) := by ring
          _ = (1 + δ / 2) ^ 2 := by rw [hw_norm, mul_one]
      nlinarith [show 1 < 1 + δ / 2 by linarith]
    have hzrw : z = r • w := by simp only [w, smul_smul]; rw [mul_inv_cancel₀ hr_pos.ne', one_smul]
    conv_lhs => rw [hzrw]
    rw [hK.gauge_smul r w, abs_of_pos hr_pos, hK.mem_frontier_iff_gauge_eq_one.mp hw_front,
      mul_one]

end EucProdClosedBall

section EucProdSOCP

/-- Second-order cone deterministic characterization of `robustCounterpartFeasible` for the
Euclidean product closed ball `eucProdClosedBall E` at radius `α ≥ 0`. -/
theorem mem_robustCounterpartFeasible_eucProdClosedBall_iff {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ι → E} {b : ι → ℝ} {α : ℝ} (hα : 0 ≤ α) {x : E} :
    x ∈ robustCounterpartFeasible a b (eucProdClosedBall E) α ↔
      ∀ i : ι, ⟪a i, x⟫_ℝ + α * Real.sqrt (‖x‖ ^ 2 + 1) ≤ b i := by
  set s : ℝ := Real.sqrt (‖x‖ ^ 2 + 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = ‖x‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  constructor
  · intro hx i
    let z₀ : E × ℝ := (s⁻¹ • x, -s⁻¹)
    have hz₀ : z₀ ∈ eucProdClosedBall E := by
      rw [mem_eucProdClosedBall_iff]
      simp only [z₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), neg_sq]
      exact (calc (s⁻¹ * ‖x‖) ^ 2 + (s⁻¹) ^ 2 = (s ^ 2)⁻¹ * (‖x‖ ^ 2 + 1) := by ring
        _ = (s ^ 2)⁻¹ * s ^ 2 := by rw [hs_sq]
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hs_pos.ne')).le
    have hxz := hx i z₀ hz₀
    dsimp only [z₀] at hxz
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      mul_neg] at hxz
    have hs_eq : s⁻¹ * ‖x‖ ^ 2 + s⁻¹ = s := by
      calc s⁻¹ * ‖x‖ ^ 2 + s⁻¹ = s⁻¹ * (‖x‖ ^ 2 + 1) := by ring
        _ = s⁻¹ * s ^ 2 := by rw [hs_sq]
        _ = s := by field_simp [hs_pos.ne']
    have hlin : ⟪a i, x⟫_ℝ + α * (s⁻¹ * ‖x‖ ^ 2 + s⁻¹) ≤ b i := by linarith
    rwa [hs_eq] at hlin
  · intro h i z hz
    rw [mem_eucProdClosedBall_iff] at hz
    have hcs : ⟪z.1, x⟫_ℝ - z.2 ≤ s := by
      have h1 : ⟪z.1, x⟫_ℝ - z.2 ≤ ‖z.1‖ * ‖x‖ + |z.2| := by
        have hinner := abs_real_inner_le_norm z.1 x
        linarith [le_abs_self ⟪z.1, x⟫_ℝ, neg_le_abs z.2]
      have hsq : (‖z.1‖ * ‖x‖ + |z.2|) ^ 2 ≤ s ^ 2 := by
        have hdiff : (‖z.1‖ ^ 2 + z.2 ^ 2) * (‖x‖ ^ 2 + 1) - (‖z.1‖ * ‖x‖ + |z.2|) ^ 2 =
            (‖z.1‖ - |z.2| * ‖x‖) ^ 2 := by rw [← sq_abs z.2]; ring
        have hle1 : (‖z.1‖ * ‖x‖ + |z.2|) ^ 2 ≤ (‖z.1‖ ^ 2 + z.2 ^ 2) * (‖x‖ ^ 2 + 1) := by
          linarith [sq_nonneg (‖z.1‖ - |z.2| * ‖x‖)]
        have hle2 : (‖z.1‖ ^ 2 + z.2 ^ 2) * (‖x‖ ^ 2 + 1) ≤ 1 * (‖x‖ ^ 2 + 1) :=
          mul_le_mul_of_nonneg_right hz (by positivity)
        linarith [hs_sq]
      exact h1.trans (by nlinarith [norm_nonneg z.1, norm_nonneg x, abs_nonneg z.2, hs_pos])
    rw [inner_add_left, real_inner_smul_left]
    have hmul : α * (⟪z.1, x⟫_ℝ - z.2) ≤ α * s := mul_le_mul_of_nonneg_left hcs hα
    linarith [h i]

/-- **Chuong–Jeyakumar RRF formula for the Euclidean product closed ball.** -/
theorem radiusRobustFeas_eucProdClosedBall_eq_sInf {ι E : Type*}
    [Finite ι] [Nonempty ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a : ι → E} {b : ι → ℝ}
    (hnom : (robustCounterpartFeasible a b (eucProdClosedBall E) 0).Nonempty) :
    radiusRobustFeas a b (eucProdClosedBall E) =
      sInf ((fun z : E × ℝ ↦ Real.sqrt (‖z.1‖ ^ 2 + z.2 ^ 2)) '' hypographSet a b) := by
  rw [radiusRobustFeas_eq_sInf_gauge (convex_eucProdClosedBall E) (isCompact_eucProdClosedBall E)
    (zero_mem_interior_eucProdClosedBall E) hnom]
  congr 1
  ext r
  simp only [Set.mem_image, gauge_eucProdClosedBall E]

/-- `dotProduct` characterization of robust feasibility in `EuclideanSpace ℝ (Fin n)` with respect
to `eucProdClosedBall (EuclideanSpace ℝ (Fin n))` at `α ≥ 0`. -/
theorem mem_robustCounterpartFeasible_eucProdClosedBall_euclidean_iff {ι : Type*} {n : ℕ}
    {a : ι → EuclideanSpace ℝ (Fin n)} {b : ι → ℝ} {α : ℝ} (hα : 0 ≤ α)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ robustCounterpartFeasible a b (eucProdClosedBall (EuclideanSpace ℝ (Fin n))) α ↔
      ∀ i : ι, (a i).ofLp ⬝ᵥ x.ofLp + α * Real.sqrt (x.ofLp ⬝ᵥ x.ofLp + 1) ≤ b i := by
  rw [mem_robustCounterpartFeasible_eucProdClosedBall_iff hα]
  refine forall_congr' fun i ↦ ?_
  have hinner : ⟪a i, x⟫_ℝ = (a i).ofLp ⬝ᵥ x.ofLp := by
    simpa [dotProduct_comm] using EuclideanSpace.inner_eq_star_dotProduct (a i) x
  have hnorm : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  rw [hinner, hnorm]

/-- **`EuclideanSpace ℝ (Fin n)` `dotProduct` specialization of Chuong–Jeyakumar's RRF formula.** -/
theorem radiusRobustFeas_euclidean_eq_sInf {ι : Type*} [Finite ι] [Nonempty ι] {n : ℕ}
    {a : ι → EuclideanSpace ℝ (Fin n)} {b : ι → ℝ}
    (hnom : (robustCounterpartFeasible a b
      (eucProdClosedBall (EuclideanSpace ℝ (Fin n))) 0).Nonempty) :
    radiusRobustFeas a b (eucProdClosedBall (EuclideanSpace ℝ (Fin n))) =
      sInf ((fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
        Real.sqrt (z.1.ofLp ⬝ᵥ z.1.ofLp + z.2 ^ 2)) '' hypographSet a b) := by
  rw [radiusRobustFeas_eucProdClosedBall_eq_sInf hnom]
  congr 1
  refine Set.image_congr fun z _ ↦ ?_
  have hnorm : ‖z.1‖ ^ 2 = z.1.ofLp ⬝ᵥ z.1.ofLp := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  rw [hnorm]

end EucProdSOCP

/-! ### 5. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

private lemma fin2_midpoint_mem_convexHull (a b : Fin 2 → ℝ) :
    (1 / 2 : ℝ) • (-a 0, -b 0) + (1 / 2 : ℝ) • (-a 1, -b 1) ∈
      convexHull ℝ (Set.range fun i : Fin 2 ↦ (-a i, -b i)) := by
  let S : Set (ℝ × ℝ) := Set.range fun i : Fin 2 ↦ (-a i, -b i)
  exact (convex_convexHull ℝ S) (subset_convexHull ℝ S ⟨0, rfl⟩)
    (subset_convexHull ℝ S ⟨1, rfl⟩) (by norm_num) (by norm_num) (by norm_num)

private lemma fst_eq_of_mem_hypographSet {ι : Type*} {a b : ι → ℝ} {c : ℝ}
    (h : ∀ i, -a i = c) {y : ℝ × ℝ} (hy : y ∈ hypographSet a b) : y.1 = c := by
  obtain ⟨p, hp, hp1, _⟩ := mem_hypographSet_iff.mp hy
  have hconv : Convex ℝ {q : ℝ × ℝ | q.1 = c} := fun q₁ hq₁ q₂ hq₂ t₁ t₂ _ _ ht ↦ by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hq₁ hq₂ ⊢
    rw [hq₁, hq₂]; linear_combination c * ht
  exact hp1.symm.trans (convexHull_min (by rintro _ ⟨i, rfl⟩; exact h i) hconv hp)

private lemma snd_le_of_mem_hypographSet {ι : Type*} {a b : ι → ℝ} {c : ℝ}
    (h : ∀ i, -b i = c) {y : ℝ × ℝ} (hy : y ∈ hypographSet a b) : y.2 ≤ c := by
  obtain ⟨p, hp, _, hp2⟩ := mem_hypographSet_iff.mp hy
  have hconv : Convex ℝ {q : ℝ × ℝ | q.2 = c} := fun q₁ hq₁ q₂ hq₂ t₁ t₂ _ _ ht ↦ by
    simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hq₁ hq₂ ⊢
    rw [hq₁, hq₂]; linear_combination c * ht
  exact hp2.trans_eq (convexHull_min (by rintro _ ⟨i, rfl⟩; exact h i) hconv hp)

/-- **Real interval witness:** the symmetric system `x ≤ 1`, `-x ≤ 1` in `ℝ` under the Euclidean
product closed ball perturbation has exact radius of robust feasibility `1`. -/
theorem radiusRobustFeas_unitInterval_eq_one :
    radiusRobustFeas ![1, -1] ![1, 1] (eucProdClosedBall ℝ) = 1 := by
  let a : Fin 2 → ℝ := ![1, -1]
  let b : Fin 2 → ℝ := ![1, 1]
  have hnom : (robustCounterpartFeasible a b (eucProdClosedBall ℝ) 0).Nonempty := ⟨0, by
    rw [robustCounterpartFeasible_zero ⟨0, interior_subset (zero_mem_interior_eucProdClosedBall ℝ)⟩]
    intro i; fin_cases i <;> simp [a, b]⟩
  rw [radiusRobustFeas_eucProdClosedBall_eq_sInf hnom]
  have hH_ne : ((fun z : ℝ × ℝ ↦ Real.sqrt (‖z.1‖ ^ 2 + z.2 ^ 2)) '' hypographSet a b).Nonempty :=
    (nonempty_hypographSet a b).image _
  apply le_antisymm
  · have hy : ((0 : ℝ), (-1 : ℝ)) ∈ hypographSet a b := mem_hypographSet_iff.mpr
      ⟨_, fin2_midpoint_mem_convexHull a b, by simp [a], by simp [b]; norm_num⟩
    have hbdd : BddBelow
        ((fun z : ℝ × ℝ ↦ Real.sqrt (‖z.1‖ ^ 2 + z.2 ^ 2)) '' hypographSet a b) :=
      ⟨0, by rintro _ ⟨w, _, rfl⟩; positivity⟩
    simpa using csInf_le hbdd (mem_image_of_mem _ hy)
  · refine le_csInf hH_ne ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy2 : y.2 ≤ -1 := snd_le_of_mem_hypographSet (fun i ↦ by fin_cases i <;> simp [b]) hy
    simpa using Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y.1‖] : 1 ≤ ‖y.1‖ ^ 2 + y.2 ^ 2)

/-- **Asymmetric perturbation witness:** for `Z = [-2, 1] × [-1, 1]` and the single constraint
`x ≤ 0` in `ℝ`, the exact radius of robust feasibility is `1 / 2`. -/
theorem radiusRobustFeas_asymmetricBox_eq_half :
    radiusRobustFeas (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ))
      (Icc (-2 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) = 1 / 2 := by
  let a : Fin 1 → ℝ := fun _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ 0
  let Z : Set (ℝ × ℝ) := Icc (-2 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  have hZc : Convex ℝ Z := (convex_Icc (-2 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)
  have hZk : IsCompact Z := isCompact_Icc.prod isCompact_Icc
  have hZ0 : (0 : ℝ × ℝ) ∈ interior Z := by
    rw [interior_prod_eq, interior_Icc, interior_Icc]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hnom : (robustCounterpartFeasible a b Z 0).Nonempty := ⟨0, by
    rw [robustCounterpartFeasible_zero ⟨0, interior_subset hZ0⟩]; intro _; simp [a, b]⟩
  rw [radiusRobustFeas_eq_sInf_gauge hZc hZk hZ0 hnom]
  have hZnhds : Z ∈ 𝓝 (0 : ℝ × ℝ) := mem_interior_iff_mem_nhds.mp hZ0
  apply le_antisymm
  · have hy : ((-1 : ℝ), (0 : ℝ)) ∈ hypographSet a b := by simp [a, b]
    have hle := csInf_le (bddBelow_image_gauge Z (hypographSet a b)) (mem_image_of_mem _ hy)
    have hhalf : gauge Z ((-1 : ℝ), (0 : ℝ)) ≤ 1 / 2 := by
      rw [gauge_le_iff_mem_smul_closure hZc hZnhds (by norm_num : (0 : ℝ) < 1 / 2),
        hZk.isClosed.closure_eq]
      exact ⟨(-2, 0), ⟨⟨le_rfl, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, by ext <;> norm_num⟩
    exact hle.trans hhalf
  · refine le_csInf ((nonempty_hypographSet a b).image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy1 : y.1 = -1 := fst_eq_of_mem_hypographSet (fun _ ↦ by simp [a]) hy
    refine le_csInf (absorbent_nhds_zero hZnhds).gauge_set_nonempty ?_
    rintro r ⟨hr_pos, z, hz, rfl⟩
    have hz1 : -2 ≤ z.1 := hz.1.1
    have hr_half : r * z.1 = -1 := by simpa [Prod.smul_fst, smul_eq_mul] using hy1
    nlinarith

/-- In the asymmetric box witness, the robust counterpart feasible set is empty at the
critical radius `α = 1 / 2`, showing the supremum is not attained. -/
theorem robustCounterpartFeasible_asymmetricBox_half_eq_empty :
    robustCounterpartFeasible (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ))
      (Icc (-2 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (1 / 2) = ∅ := by
  ext x
  simp only [mem_robustCounterpartFeasible_iff, Set.mem_empty_iff_false, iff_false]
  intro h
  have hneg := h 0 (-2, -1) ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul] at hneg
  linarith

/-- **`EuclideanSpace ℝ (Fin 2)` multi-constraint witness:** the simplex `x₀ + x₁ ≤ 2`, `-x₀ ≤ 0`,
`-x₁ ≤ 0` under the Euclidean product closed ball perturbation has exact radius of robust
feasibility `2 / √17`. -/
theorem radiusRobustFeas_euclideanTriangle_eq :
    radiusRobustFeas ![!₂[(1 : ℝ), 1], !₂[-1, 0], !₂[0, -1]] ![2, 0, 0]
      (eucProdClosedBall (EuclideanSpace ℝ (Fin 2))) = 2 / Real.sqrt 17 := by
  let a : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 1], !₂[-1, 0], !₂[0, -1]]
  let b : Fin 3 → ℝ := ![2, 0, 0]
  let Z := eucProdClosedBall (EuclideanSpace ℝ (Fin 2))
  have h17_pos : (0 : ℝ) < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
  have hnom : (robustCounterpartFeasible a b Z 0).Nonempty := ⟨!₂[2 / 3, 2 / 3], by
    rw [mem_robustCounterpartFeasible_eucProdClosedBall_euclidean_iff le_rfl]
    intro i; fin_cases i <;> simp [a, b, dotProduct, Fin.sum_univ_two] <;> norm_num⟩
  let y : EuclideanSpace ℝ (Fin 2) × ℝ := (!₂[(4 : ℝ) / 17, 4 / 17], -(6 : ℝ) / 17)
  have hy : y ∈ hypographSet a b := by
    rw [mem_hypographSet_iff]
    refine ⟨y, ?_, rfl, le_rfl⟩
    have hch : ∀ i : Fin 3,
        (-a i, -b i) ∈ convexHull ℝ (Set.range fun j : Fin 3 ↦ (-a j, -b j)) :=
      fun i ↦ subset_convexHull ℝ _ ⟨i, rfl⟩
    have hp₁₂ := (convex_convexHull ℝ _) (hch 1) (hch 2) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    have hcomb := (convex_convexHull ℝ _) (hch 0) hp₁₂ (a := (3 / 17 : ℝ)) (b := (14 / 17 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    convert hcomb using 1
    refine Prod.ext (by ext i; fin_cases i <;> simp [y, a] <;> norm_num) ?_
    simp [y, b]; norm_num
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsum_y : y.1.ofLp ⬝ᵥ y.1.ofLp + y.2 ^ 2 = 4 / 17 := by
    simp [y, dotProduct, Fin.sum_univ_two]; norm_num
  have hρ_le : radiusRobustFeas a b Z ≤ 2 / Real.sqrt 17 := by
    rw [radiusRobustFeas_euclidean_eq_sInf hnom]
    have hbdd : BddBelow ((fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        Real.sqrt (z.1.ofLp ⬝ᵥ z.1.ofLp + z.2 ^ 2)) '' hypographSet a b) :=
      ⟨0, by rintro _ ⟨w, _, rfl⟩; positivity⟩
    refine (csInf_le hbdd (mem_image_of_mem _ hy)).trans_eq ?_
    rw [hsum_y, Real.sqrt_div (by norm_num), hsqrt4]
  have hle_ρ : 2 / Real.sqrt 17 ≤ radiusRobustFeas a b Z := by
    have hS_bdd : BddAbove {α : ℝ | 0 ≤ α ∧ (robustCounterpartFeasible a b Z α).Nonempty} := by
      refine ⟨2 / Real.sqrt 17, fun α ⟨hα, x, hx⟩ ↦ ?_⟩
      have hle := le_gauge_of_mem_robustCounterpartFeasible
        (zero_mem_interior_eucProdClosedBall _) hα hx hy
      rw [gauge_eucProdClosedBall, EuclideanSpace.real_norm_sq_eq] at hle
      have hsum' : (∑ i : Fin 2, y.1 i ^ 2) + y.2 ^ 2 = 4 / 17 := by
        simpa [dotProduct, sq] using hsum_y
      rwa [hsum', Real.sqrt_div (by norm_num), hsqrt4] at hle
    refine le_csSup hS_bdd ⟨div_nonneg (by norm_num) h17_pos.le, !₂[2 / 3, 2 / 3], ?_⟩
    rw [mem_robustCounterpartFeasible_eucProdClosedBall_euclidean_iff
      (div_nonneg (by norm_num) h17_pos.le)]
    have hsum_x : (!₂[(2 : ℝ) / 3, 2 / 3] : EuclideanSpace ℝ (Fin 2)).ofLp ⬝ᵥ
        (!₂[(2 : ℝ) / 3, 2 / 3] : EuclideanSpace ℝ (Fin 2)).ofLp + 1 = 17 / 9 := by
      simp [dotProduct, Fin.sum_univ_two]; norm_num
    have hnorm : Real.sqrt ((!₂[(2 : ℝ) / 3, 2 / 3] : EuclideanSpace ℝ (Fin 2)).ofLp ⬝ᵥ
        (!₂[(2 : ℝ) / 3, 2 / 3] : EuclideanSpace ℝ (Fin 2)).ofLp + 1) = Real.sqrt 17 / 3 := by
      rw [hsum_x, Real.sqrt_div (by norm_num), hsqrt9]
    have hmul : (2 / Real.sqrt 17) * (Real.sqrt 17 / 3) = 2 / 3 := by field_simp [h17_pos.ne']
    rw [hnorm]; intro i; fin_cases i
    · simp [a, b, dotProduct, Fin.sum_univ_two, hmul]; norm_num
    · simp [a, b, dotProduct, Fin.sum_univ_two, hmul]
    · simp [a, b, dotProduct, Fin.sum_univ_two, hmul]
  exact le_antisymm hρ_le hle_ρ

/-- **Nominal-infeasible witness (`x ≤ 0`, `-x ≤ -1`):** when the nominal system is infeasible,
every robust counterpart (`0 ∈ Z`) is empty so `radiusRobustFeas = 0`, and `(0, 0)` lies in
`hypographSet a b` so `sInf (gauge Z '' hypographSet a b) = 0` as well (unlike extended-real RRF
definitions where `sup ∅ = -∞ < 0`). -/
theorem radiusRobustFeas_infeasibleNominal_eq_zero :
    let a : Fin 2 → ℝ := ![1, -1]
    let b : Fin 2 → ℝ := ![0, -1]
    let Z := eucProdClosedBall ℝ
    robustCounterpartFeasible a b Z 0 = ∅ ∧
      (0 : ℝ × ℝ) ∈ hypographSet a b ∧
      radiusRobustFeas a b Z = 0 ∧
      sInf (gauge Z '' hypographSet a b) = 0 := by
  intro a b Z
  have h0_mem : (0 : ℝ × ℝ) ∈ Z := interior_subset (zero_mem_interior_eucProdClosedBall ℝ)
  have hnom_empty : robustCounterpartFeasible a b Z 0 = ∅ := by
    ext x; simp only [mem_robustCounterpartFeasible_iff, Set.mem_empty_iff_false, iff_false]
    intro h
    have h0 := h 0 0 h0_mem; have h1 := h 1 0 h0_mem
    simp [a, b] at h0 h1; linarith
  have hzero_hyp : (0 : ℝ × ℝ) ∈ hypographSet a b := mem_hypographSet_iff.mpr
    ⟨_, fin2_midpoint_mem_convexHull a b, by simp [a], by simp [b]⟩
  have hα_empty : ∀ α : ℝ, robustCounterpartFeasible a b Z α = ∅ := fun α ↦ by
    ext x; simp only [mem_robustCounterpartFeasible_iff, Set.mem_empty_iff_false, iff_false]
    intro h
    have h0 : x ∈ robustCounterpartFeasible a b Z 0 := fun i _ _ ↦ by simpa using h i 0 h0_mem
    rwa [hnom_empty] at h0
  refine ⟨hnom_empty, hzero_hyp, by simp [radiusRobustFeas_def, hα_empty], ?_⟩
  refine le_antisymm ?_ (Real.sInf_nonneg fun _ ⟨w, _, hw⟩ ↦ hw ▸ gauge_nonneg w)
  simpa [gauge_zero] using
    csInf_le (bddBelow_image_gauge Z (hypographSet a b)) (mem_image_of_mem (gauge Z) hzero_hyp)

/-- **Sharpness of `0 ∈ interior Z`:** for the compact convex box `Z = [-1, 1] × [0, 1]`
(containing `0`, with `0 ∉ interior Z`) and the feasible constraint `x ≤ 0`, every perturbation
radius `α ≥ 0` is robust feasible (extended-real RRF `= ∞`), whereas `(-1, 0) ∈ hypographSet a b`
has nonempty gauge set `{r > 0 | (-1, 0) ∈ r • Z} = [1, ∞)` with `gauge Z (-1, 0) = 1` and the
extended-real gauge infimum over `hypographSet a b` is `1 < ∞`. In particular, both
`le_gauge_of_mem_robustCounterpartFeasible` (at any `α > 1`) and the extended-real
Chuong–Jeyakumar RRF formula fail without `0 ∈ interior Z`. -/
theorem extendedGauge_lt_extendedRRF_of_notMem_interior :
    let a : Fin 1 → ℝ := fun _ ↦ 1
    let b : Fin 1 → ℝ := fun _ ↦ 0
    let Z : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    Convex ℝ Z ∧ IsCompact Z ∧ (0 : ℝ × ℝ) ∈ Z ∧ (0 : ℝ × ℝ) ∉ interior Z ∧
      (∀ α : ℝ, 0 ≤ α → (robustCounterpartFeasible a b Z α).Nonempty) ∧
      ((-1 : ℝ), (0 : ℝ)) ∈ hypographSet a b ∧
      {r : ℝ | 0 < r ∧ ((-1 : ℝ), (0 : ℝ)) ∈ r • Z} = Set.Ici 1 ∧
      gauge Z ((-1 : ℝ), (0 : ℝ)) = 1 ∧
      (⨅ y ∈ hypographSet a b,
        ⨅ (r : ℝ) (_ : 0 < r) (_ : y ∈ r • Z), ENNReal.ofReal r) = 1 ∧
      (⨆ (α : ℝ) (_ : 0 ≤ α) (_ : (robustCounterpartFeasible a b Z α).Nonempty),
        ENNReal.ofReal α) = ⊤ := by
  intro a b Z
  have hZc : Convex ℝ Z := (convex_Icc (-1 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  have hZk : IsCompact Z := isCompact_Icc.prod isCompact_Icc
  have hZ0 : (0 : ℝ × ℝ) ∈ Z := ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩
  have hZ0_not_int : (0 : ℝ × ℝ) ∉ interior Z := by
    rw [interior_prod_eq, interior_Icc, interior_Icc]
    rintro ⟨_, h0, _⟩
    exact lt_irrefl _ h0
  have hfeas : ∀ α : ℝ, 0 ≤ α → (robustCounterpartFeasible a b Z α).Nonempty := by
    intro α hα
    refine ⟨0, fun _ z hz ↦ ?_⟩
    simp only [a, b, inner_zero_right, zero_add]
    exact mul_nonneg hα hz.2.1
  have hy0 : ((-1 : ℝ), (0 : ℝ)) ∈ hypographSet a b := by
    simp [a, b]
  have hlower : ∀ y ∈ hypographSet a b, ∀ r : ℝ, 0 < r → y ∈ r • Z → 1 ≤ r := by
    rintro y hy r hr ⟨z, hz, hrz⟩
    have hy1 : y.1 = -1 := fst_eq_of_mem_hypographSet (fun _ ↦ by simp [a]) hy
    have hr1 : r * z.1 = -1 := by
      have hfst := congrArg Prod.fst hrz
      simpa [Prod.smul_fst, smul_eq_mul, hy1] using hfst
    have hz1 : -1 ≤ z.1 := hz.1.1
    nlinarith
  have hset : {r : ℝ | 0 < r ∧ ((-1 : ℝ), (0 : ℝ)) ∈ r • Z} = Set.Ici 1 := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · rintro ⟨hr, hmem⟩
      exact hlower _ hy0 r hr hmem
    · intro hr1
      have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
      refine ⟨hr_pos, (-r⁻¹, 0), ⟨⟨?_, ?_⟩, ⟨le_rfl, by norm_num⟩⟩, ?_⟩
      · have hinv : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
        linarith
      · have hinv : 0 ≤ r⁻¹ := inv_nonneg.mpr hr_pos.le
        linarith
      · ext
        · simp [smul_eq_mul, mul_neg, mul_inv_cancel₀ hr_pos.ne']
        · simp
  have hgauge : gauge Z ((-1 : ℝ), (0 : ℝ)) = 1 := by
    rw [gauge_def]
    change sInf {r : ℝ | 0 < r ∧ ((-1 : ℝ), (0 : ℝ)) ∈ r • Z} = 1
    rw [hset, csInf_Ici]
  have hiInf : (⨅ y ∈ hypographSet a b,
      ⨅ (r : ℝ) (_ : 0 < r) (_ : y ∈ r • Z), ENNReal.ofReal r) = 1 := by
    refine le_antisymm ?_ ?_
    · refine iInf₂_le_of_le ((-1 : ℝ), (0 : ℝ)) hy0 ?_
      refine iInf_le_of_le (1 : ℝ) <| iInf_le_of_le zero_lt_one <| iInf_le_of_le ?_ ?_
      · exact ⟨((-1 : ℝ), (0 : ℝ)), ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩, by simp⟩
      · simp
    · refine le_iInf₂ fun y hy ↦ le_iInf fun r ↦ le_iInf fun hr ↦ le_iInf fun hmem ↦ ?_
      simpa using ENNReal.ofReal_le_ofReal (hlower y hy r hr hmem)
  have hiSup : (⨆ (α : ℝ) (_ : 0 ≤ α) (_ : (robustCounterpartFeasible a b Z α).Nonempty),
      ENNReal.ofReal α) = ⊤ := by
    set S : ENNReal :=
      ⨆ (α : ℝ) (_ : 0 ≤ α) (_ : (robustCounterpartFeasible a b Z α).Nonempty), ENNReal.ofReal α
    by_contra hne
    let α : ℝ := S.toReal + 1
    have hα : 0 ≤ α := by positivity
    have hle : ENNReal.ofReal α ≤ S :=
      le_iSup_of_le α <| le_iSup_of_le hα <| le_iSup_of_le (hfeas α hα) le_rfl
    have hlt : S < ENNReal.ofReal α := by
      rw [← ENNReal.ofReal_toReal hne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one S.toReal)
    exact not_le_of_gt hlt hle
  exact ⟨hZc, hZk, hZ0, hZ0_not_int, hfeas, hy0, hset, hgauge, hiInf, hiSup⟩

/-- **Sharpness of `IsCompact Z`:** for the unbounded closed convex strip `Z = {z | -1 ≤ z.1}`
(with `0 ∈ interior Z`) and the feasible nominal constraint `x ≤ 0`, one has
`radiusRobustFeas a b Z = 0 < 1 = sInf (gauge Z '' hypographSet a b)`. -/
theorem radiusRobustFeas_lt_sInf_gauge_of_not_isCompact :
    let a : Fin 1 → ℝ := fun _ ↦ 1
    let b : Fin 1 → ℝ := fun _ ↦ 0
    let Z : Set (ℝ × ℝ) := {z : ℝ × ℝ | -1 ≤ z.1}
    Convex ℝ Z ∧ IsClosed Z ∧ (0 : ℝ × ℝ) ∈ interior Z ∧
      (robustCounterpartFeasible a b Z 0).Nonempty ∧
      radiusRobustFeas a b Z = 0 ∧ sInf (gauge Z '' hypographSet a b) = 1 ∧
      radiusRobustFeas a b Z < sInf (gauge Z '' hypographSet a b) := by
  intro a b Z
  have hZc : Convex ℝ Z := fun z₁ hz₁ z₂ hz₂ t₁ t₂ ht₁ ht₂ _ ↦ by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Z] at hz₁ hz₂ ⊢
    nlinarith
  have hZk : IsClosed Z := isClosed_Ici.preimage continuous_fst
  have hZ0 : (0 : ℝ × ℝ) ∈ interior Z :=
    ((isOpen_Ioi.preimage continuous_fst).subset_interior_iff.mpr fun z hz ↦ by
      simp only [Set.mem_preimage, Set.mem_Ioi] at hz; exact hz.le) (by norm_num)
  have hnom : (robustCounterpartFeasible a b Z 0).Nonempty := ⟨0, by
    rw [robustCounterpartFeasible_zero ⟨0, interior_subset hZ0⟩]; intro _; simp [a, b]⟩
  have h_rrf : radiusRobustFeas a b Z = 0 := by
    have h_emp : {α : ℝ | 0 ≤ α ∧ (robustCounterpartFeasible a b Z α).Nonempty} ⊆ {0} := by
      rintro α ⟨hα, x, hx⟩; rw [Set.mem_singleton_iff]; by_contra hne
      have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hne)
      have hbad := hx 0 (0, -((|x| + 1) / α)) (by simp [Z])
      simp only [a, b, smul_zero, add_zero, RCLike.inner_apply, conj_trivial, zero_add,
        mul_neg] at hbad
      have hdiv : α * ((|x| + 1) / α) = |x| + 1 := mul_div_cancel₀ _ hα_pos.ne'
      linarith [neg_abs_le x]
    exact le_antisymm
      (csSup_le ⟨0, le_rfl, hnom⟩ fun α hα ↦ (Set.mem_singleton_iff.mp (h_emp hα)).le)
      (radiusRobustFeas_nonneg a b Z)
  have h_sInf : sInf (gauge Z '' hypographSet a b) = 1 := by
    apply le_antisymm
    · have hy : ((-1 : ℝ), (0 : ℝ)) ∈ hypographSet a b := by simp [a, b]
      exact (csInf_le (bddBelow_image_gauge Z (hypographSet a b))
        (mem_image_of_mem _ hy)).trans (gauge_le_one_of_mem (by simp [Z]))
    · refine le_csInf ((nonempty_hypographSet a b).image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      have hy1 : y.1 = -1 := fst_eq_of_mem_hypographSet (fun _ ↦ by simp [a]) hy
      refine le_csInf (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hZ0)).gauge_set_nonempty ?_
      rintro r ⟨hr_pos, z, hz, rfl⟩
      have hr1 : r * z.1 = -1 := by simpa [Prod.smul_fst, smul_eq_mul] using hy1
      have hz1 : -1 ≤ z.1 := hz
      nlinarith
  exact ⟨hZc, hZk, hZ0, hnom, h_rrf, h_sInf, by linarith⟩

end Witnesses

end LinearProgramming


