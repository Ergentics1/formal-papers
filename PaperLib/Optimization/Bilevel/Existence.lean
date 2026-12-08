/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Bilevel.Classical
public import PaperLib.Optimization.VariationalAnalysis.GraphicalDerivative
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Existence of Optimistic and Pessimistic Bilevel Optima

Reusable foundational existence theory and sharpness counterexamples for continuous and smooth
bilevel optimization programs $P = (F, f, G, g)$ under standard Lean axioms:

1. **Optimistic existence under lower-level MFCQ**: Aubin property of `lowerFeasibleSet` via
   `VariationalAnalysis.hasAubinPropertyAt_of_partialMFCQ`, lower hemicontinuity on `pr₁(Φ)`,
   closedness and compactness of `inducibleRegion`, and existence of an optimistic bilevel optimum
   (`exists_isOptimisticOptimum_of_hasLowerMFCQ`).
2. **Pessimistic existence under lower hemicontinuity**: lower semicontinuity of
   `pessimisticValue` and pessimistic existence for uncoupled upper constraints
   (`exists_isPessimisticOptimum_of_uncoupled`), together with reaction-graph closedness,
   `pessimisticSet` closedness, and pessimistic existence for general coupled upper constraints
   (`exists_isPessimisticOptimum_of_coupled`).
3. **Polynomial sharpness witnesses on `ℝ × ℝ`**:
   - `exists_optimistic_failure_joint_mfcq_uncoupled` (uncoupled upper constraints with joint
     `(x, y)`-MFCQ on all of `Φ`, yet lower-level MFCQ fails at `(0, 2) ∈ Φ` and no optimistic
     optimum exists),
   - `exists_optimistic_failure_without_full_mfcq` (both joint MFCQ and lower-level MFCQ on all of
     `Φ`, yet lower-level MFCQ fails at `(0, 2) ∈ gph Ω \ Φ` and no optimistic optimum exists),
   - `exists_pessimistic_empty_coupled` (coupled upper constraints making `I^p = ∅` despite smooth
     data, nonempty compact `Φ = I`, and constant `Ψ`),
   - `exists_pessimistic_failure_empty_reaction` (coupled upper constraints with nonempty `I^p`
     and globally lower hemicontinuous `Ψ`, yet `Ψ(0) = ∅` and no pessimistic optimum exists).

## Main declarations

- `Optimization.Bilevel.BilevelProgram.hasAubinPropertyAt_lowerFeasibleSet_of_hasLowerMFCQ`,
  `BilevelProgram.lowerHemicontinuousAt_of_forall_hasAubinPropertyAt`,
  `BilevelProgram.lowerHemicontinuousOn_lowerFeasibleSet_of_hasLowerMFCQ`,
  `BilevelProgram.isClosed_inducibleRegion_of_hasLowerMFCQ`,
  `BilevelProgram.exists_isOptimisticOptimum_of_hasLowerMFCQ`.
- `Optimization.Bilevel.BilevelProgram.lowerSemicontinuousOn_pessimisticValue_of_uncoupled`,
  `BilevelProgram.exists_isPessimisticOptimum_of_uncoupled`,
  `BilevelProgram.isClosed_reactionGraph_of_lowerHemicontinuousOn`,
  `BilevelProgram.isClosed_pessimisticSet_of_lowerHemicontinuousOn`,
  `BilevelProgram.exists_isPessimisticOptimum_of_coupled`.
- `Optimization.Bilevel.exists_optimistic_failure_joint_mfcq_uncoupled`,
  `Optimization.Bilevel.exists_optimistic_failure_without_full_mfcq`,
  `Optimization.Bilevel.exists_pessimistic_empty_coupled`,
  `Optimization.Bilevel.exists_pessimistic_failure_empty_reaction`.
-/

open Filter Set
open scoped Topology ContDiff

namespace Optimization.Bilevel

public section

namespace BilevelProgram

section OptimisticExistence

variable {U L ιU ιL : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- Under `C¹` lower constraints and lower-level MFCQ at `(x, y)`, `P.lowerFeasibleSet` has the
Aubin property at `(x, y)`. -/
theorem hasAubinPropertyAt_lowerFeasibleSet_of_hasLowerMFCQ [Finite ιL]
    (P : BilevelProgram U L ιU ιL) {x : U} {y : L}
    (hg : ∀ q, ContDiffAt ℝ 1 (Function.uncurry (P.lowerCon q)) (x, y))
    (hmfcq : P.HasLowerMFCQ x y) :
    VariationalAnalysis.HasAubinPropertyAt P.lowerFeasibleSet x y := by
  rw [hasLowerMFCQ_iff] at hmfcq
  let g : ιL → U × L → ℝ := fun q z ↦ P.lowerCon q z.1 z.2
  have hxy : (x, y) ∈ VariationalAnalysis.constraintSet (Set.univ ×ˢ Set.univ) g :=
    ⟨⟨trivial, trivial⟩, by simpa [mem_lowerFeasibleSet_iff, g] using hmfcq.1⟩
  have heq_map : P.lowerFeasibleSet =
      fun x' ↦ {y' | (x', y') ∈ VariationalAnalysis.constraintSet (Set.univ ×ˢ Set.univ) g} := by
    ext x' y'
    simp [g, VariationalAnalysis.mem_constraintSet_iff]
  rw [heq_map]
  exact VariationalAnalysis.hasAubinPropertyAt_of_partialMFCQ hxy (by simp) (by simp) hg hmfcq.2

/-- A set-valued map having the Aubin property at `(x₀, y)` for every `y ∈ Γ x₀` is lower
hemicontinuous at `x₀`. -/
theorem lowerHemicontinuousAt_of_forall_hasAubinPropertyAt {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y] {Γ : X → Set Y} {x₀ : X}
    (h : ∀ y ∈ Γ x₀, VariationalAnalysis.HasAubinPropertyAt Γ x₀ y) :
    LowerHemicontinuousAt Γ x₀ := by
  rw [lowerHemicontinuousAt_iff]
  intro W hW ⟨y₀, hy₀Γ, hy₀W⟩
  have hAubin := (VariationalAnalysis.hasAubinPropertyAt_iff.mp (h y₀ hy₀Γ)).2.2
  obtain ⟨Ux, hUx, V, hV, K, hK, hLip⟩ := hAubin
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hW y₀ hy₀W
  obtain ⟨s, hs_pos, hs_sub⟩ := Metric.mem_nhds_iff.mp hV
  let ε : ℝ := min r s
  have hε_pos : 0 < ε := lt_min hr_pos hs_pos
  have hy₀V : y₀ ∈ V := mem_of_mem_nhds hV
  have hBall_x : Metric.ball x₀ (ε / (K + 1)) ∈ 𝓝 x₀ :=
    Metric.ball_mem_nhds x₀ (div_pos hε_pos (by linarith))
  filter_upwards [hUx, hBall_x] with x' hx'U hx'B
  obtain ⟨y', hy'Γ, hdist⟩ := hLip x₀ (mem_of_mem_nhds hUx) x' hx'U y₀ ⟨hy₀Γ, hy₀V⟩
  refine ⟨y', hy'Γ, hr_sub ?_⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hx'B
  have h1 : K * ‖x₀ - x'‖ < ε := by
    calc K * ‖x₀ - x'‖ ≤ K * (ε / (K + 1)) :=
          mul_le_mul_of_nonneg_left hx'B.le hK
      _ < (K + 1) * (ε / (K + 1)) := by
          gcongr; linarith
      _ = ε := mul_div_cancel₀ ε (by linarith)
  exact (hdist.trans_lt h1).trans_le (min_le_left r s)

/-- Under finite $C^1$ lower constraints and lower-level MFCQ on `pr₁(Φ)`, `P.lowerFeasibleSet` is
lower hemicontinuous on `pr₁(Φ)`. -/
theorem lowerHemicontinuousOn_lowerFeasibleSet_of_hasLowerMFCQ [Finite ιL]
    (P : BilevelProgram U L ιU ιL)
    (hg : ∀ q, ContDiff ℝ 1 (Function.uncurry (P.lowerCon q)))
    (hmfcq : ∀ x ∈ Prod.fst '' P.constraintSet, ∀ y ∈ P.lowerFeasibleSet x, P.HasLowerMFCQ x y) :
    LowerHemicontinuousOn P.lowerFeasibleSet (Prod.fst '' P.constraintSet) := fun x₀ hx₀ ↦
  (lowerHemicontinuousAt_of_forall_hasAubinPropertyAt fun y hy ↦
    P.hasAubinPropertyAt_lowerFeasibleSet_of_hasLowerMFCQ (fun q ↦ (hg q).contDiffAt)
      (hmfcq x₀ hx₀ y hy)).lowerHemicontinuousWithinAt _

private theorem isClosed_reactionGraph_on_domain {X Y ιU ιL : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (P : BilevelProgram X Y ιU ιL)
    (hf : Continuous (Function.uncurry P.lowerObj))
    (hg_cont : ∀ q, Continuous (Function.uncurry (P.lowerCon q)))
    {D : Set X} (hD_closed : IsClosed D)
    (hΨ_lhc : LowerHemicontinuousOn P.lowerFeasibleSet D) :
    IsClosed {z : X × Y | z.1 ∈ D ∧ z.2 ∈ P.reactionSet z.1} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x₀, y₀⟩ hz_not
  have hnot : ¬ (x₀ ∈ D ∧ y₀ ∈ P.reactionSet x₀) := hz_not
  by_cases hx₀ : x₀ ∈ D
  · by_cases hy₀Ω : y₀ ∈ P.lowerFeasibleSet x₀
    · have hnot_min : ¬ ∀ z ∈ P.lowerFeasibleSet x₀, P.lowerObj x₀ y₀ ≤ P.lowerObj x₀ z :=
        fun h ↦ hnot ⟨hx₀, (P.mem_reactionSet_iff).mpr ⟨hy₀Ω, h⟩⟩
      push Not at hnot_min
      rcases hnot_min with ⟨z₀, hz₀Ω, hlt⟩
      let c : ℝ := (P.lowerObj x₀ z₀ + P.lowerObj x₀ y₀) / 2
      have hfz : (x₀, z₀) ∈ {(x, z) : X × Y | P.lowerObj x z < c} := by
        change P.lowerObj x₀ z₀ < c; dsimp [c]; linarith
      have hfy : c < P.lowerObj x₀ y₀ := by dsimp [c]; linarith
      have hUy : {(x, y) : X × Y | c < P.lowerObj x y} ∈ 𝓝 (x₀, y₀) :=
        (isOpen_lt continuous_const hf).mem_nhds hfy
      obtain ⟨O₁, W₁, hO₁open, hW₁open, hxO₁, hzW₁, hOW₁⟩ :=
        isOpen_prod_iff.mp (isOpen_lt hf continuous_const) x₀ z₀ hfz
      have hnhds_D : {x : X | (P.lowerFeasibleSet x ∩ W₁).Nonempty} ∈ 𝓝[D] x₀ :=
        lowerHemicontinuousWithinAt_iff.mp (hΨ_lhc x₀ hx₀) W₁ hW₁open ⟨z₀, hz₀Ω, hzW₁⟩
      obtain ⟨Ux, hUx_open, hxUx, hUx_sub⟩ := mem_nhdsWithin.mp hnhds_D
      have hprod_nhds : (Ux ∩ O₁) ×ˢ (Set.univ : Set Y) ∈ 𝓝 (x₀, y₀) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod
          (Filter.inter_mem (hUx_open.mem_nhds hxUx) (hO₁open.mem_nhds hxO₁)) Filter.univ_mem
      filter_upwards [hUy, hprod_nhds] with p hp_f hp_dom hp_mem
      rcases hp_dom with ⟨⟨hpUx, hpO₁⟩, -⟩
      obtain ⟨z, hzΩ, hzW₁'⟩ := hUx_sub ⟨hpUx, hp_mem.1⟩
      have hfz' : P.lowerObj p.1 z < c := by simpa using @hOW₁ (p.1, z) ⟨hpO₁, hzW₁'⟩
      have hle' : P.lowerObj p.1 p.2 ≤ P.lowerObj p.1 z :=
        ((P.mem_reactionSet_iff).mp hp_mem.2).2 z hzΩ
      have hp_f' : c < P.lowerObj p.1 p.2 := by simpa using hp_f
      linarith
    · simp only [P.mem_lowerFeasibleSet_iff, not_forall, not_le] at hy₀Ω
      rcases hy₀Ω with ⟨q, hq_pos⟩
      have hopen : IsOpen {z : X × Y | 0 < P.lowerCon q z.1 z.2} :=
        isOpen_lt continuous_const (hg_cont q)
      filter_upwards [hopen.mem_nhds hq_pos] with z hz ⟨_, hzΨ⟩
      have hz' : 0 < P.lowerCon q z.1 z.2 := by simpa using hz
      linarith [((P.mem_lowerFeasibleSet_iff).mp ((P.mem_reactionSet_iff).mp hzΨ).1) q]
  · have hopen : IsOpen (Dᶜ ×ˢ (Set.univ : Set Y)) := hD_closed.isOpen_compl.prod isOpen_univ
    filter_upwards [hopen.mem_nhds ⟨hx₀, trivial⟩] with z hz ⟨hzD, _⟩
    exact hz.1 hzD

private lemma isClosed_constraintSet_of_continuous {X Y ιU ιL : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (P : BilevelProgram X Y ιU ιL)
    (hG_cont : ∀ p, Continuous (Function.uncurry (P.upperCon p)))
    (hg_cont : ∀ q, Continuous (Function.uncurry (P.lowerCon q))) :
    IsClosed P.constraintSet := by
  have h_eq : P.constraintSet =
      (⋂ p : ιU, {z : X × Y | P.upperCon p z.1 z.2 ≤ 0}) ∩
        (⋂ q : ιL, {z : X × Y | P.lowerCon q z.1 z.2 ≤ 0}) := by
    ext z; simp [P.mem_constraintSet_iff]
  rw [h_eq]
  exact (isClosed_iInter fun p ↦ isClosed_le (hG_cont p) continuous_const).inter
    (isClosed_iInter fun q ↦ isClosed_le (hg_cont q) continuous_const)

/-- Under continuous data, compact `Φ`, and lower-level MFCQ on `pr₁(Φ)`, the inducible
region `I` is closed and compact. -/
theorem isClosed_inducibleRegion_of_hasLowerMFCQ [Finite ιL]
    (P : BilevelProgram U L ιU ιL)
    (hG_cont : ∀ p, Continuous (Function.uncurry (P.upperCon p)))
    (hf : Continuous (Function.uncurry P.lowerObj))
    (hg : ∀ q, ContDiff ℝ 1 (Function.uncurry (P.lowerCon q)))
    (hΦ_comp : IsCompact P.constraintSet)
    (hmfcq : ∀ x ∈ Prod.fst '' P.constraintSet, ∀ y ∈ P.lowerFeasibleSet x, P.HasLowerMFCQ x y) :
    IsClosed P.inducibleRegion ∧ IsCompact P.inducibleRegion := by
  have hΦ_closed := P.isClosed_constraintSet_of_continuous hG_cont (fun q ↦ (hg q).continuous)
  have hX0_comp : IsCompact (Prod.fst '' P.constraintSet) := hΦ_comp.image continuous_fst
  have hΨ_dom_closed : IsClosed
      {z : U × L | z.1 ∈ Prod.fst '' P.constraintSet ∧ z.2 ∈ P.reactionSet z.1} :=
    isClosed_reactionGraph_on_domain P hf (fun q ↦ (hg q).continuous) hX0_comp.isClosed
      (P.lowerHemicontinuousOn_lowerFeasibleSet_of_hasLowerMFCQ hg hmfcq)
  have hI_eq : P.inducibleRegion = P.constraintSet ∩
      {z : U × L | z.1 ∈ Prod.fst '' P.constraintSet ∧ z.2 ∈ P.reactionSet z.1} := by
    ext z
    exact ⟨fun hz ↦
        ⟨((P.mem_inducibleRegion_iff).mp hz).1,
          ⟨z, ((P.mem_inducibleRegion_iff).mp hz).1, rfl⟩,
          ((P.mem_inducibleRegion_iff).mp hz).2⟩,
      fun ⟨hzΦ, _, hzΨ⟩ ↦ (P.mem_inducibleRegion_iff).mpr ⟨hzΦ, hzΨ⟩⟩
  have hI_closed : IsClosed P.inducibleRegion := hI_eq ▸ hΦ_closed.inter hΨ_dom_closed
  exact ⟨hI_closed,
    hΦ_comp.of_isClosed_subset hI_closed (fun _ hz ↦ ((P.mem_inducibleRegion_iff).mp hz).1)⟩

/-- **Existence of optimistic bilevel optima under lower-level MFCQ**: if `F, f, G_p` are
continuous, each `g_q` is $C^1$, `Φ` is compact, `I` is nonempty, and lower-level MFCQ holds at
every `(x, y)` with `x ∈ pr₁(Φ)` and `y ∈ Ω(x)`, then an optimistic optimum exists. -/
theorem exists_isOptimisticOptimum_of_hasLowerMFCQ [Finite ιL]
    (P : BilevelProgram U L ιU ιL)
    (hF : Continuous (Function.uncurry P.upperObj))
    (hG_cont : ∀ p, Continuous (Function.uncurry (P.upperCon p)))
    (hf : Continuous (Function.uncurry P.lowerObj))
    (hg : ∀ q, ContDiff ℝ 1 (Function.uncurry (P.lowerCon q)))
    (hΦ_comp : IsCompact P.constraintSet) (hI_ne : P.inducibleRegion.Nonempty)
    (hmfcq : ∀ x ∈ Prod.fst '' P.constraintSet, ∀ y ∈ P.lowerFeasibleSet x, P.HasLowerMFCQ x y) :
    ∃ z : U × L, P.IsOptimisticOptimum z := by
  have hI_comp := (P.isClosed_inducibleRegion_of_hasLowerMFCQ hG_cont hf hg hΦ_comp hmfcq).2
  obtain ⟨z, hzI, hz_min⟩ := hI_comp.exists_isMinOn hI_ne hF.continuousOn
  rw [isMinOn_iff] at hz_min
  exact ⟨z, (P.isOptimisticOptimum_iff).mpr ⟨hzI, fun w hw ↦ hz_min w hw⟩⟩

end OptimisticExistence

section PessimisticExistence

variable {U L ιU ιL : Type*} [TopologicalSpace U] [TopologicalSpace L]

/-- In the uncoupled setting with continuous data, compact `Φ`, and `Ψ` lower hemicontinuous on
`pr₁(Φ)`, the pessimistic value function `φ^p` is lower semicontinuous on `pr₁(Φ)`. -/
theorem lowerSemicontinuousOn_pessimisticValue_of_uncoupled
    (P : BilevelProgram U L ιU ιL) (hunc : P.IsUncoupled)
    (hF : Continuous (Function.uncurry P.upperObj))
    (hG_cont : ∀ p, Continuous (Function.uncurry (P.upperCon p)))
    (hg_cont : ∀ q, Continuous (Function.uncurry (P.lowerCon q)))
    (hf : Continuous (Function.uncurry P.lowerObj))
    (hΦ_comp : IsCompact P.constraintSet)
    (hΨ_lhc : LowerHemicontinuousOn P.reactionSet (Prod.fst '' P.constraintSet)) :
    LowerSemicontinuousOn P.pessimisticValue (Prod.fst '' P.constraintSet) := by
  have hΦ_closed := P.isClosed_constraintSet_of_continuous hG_cont hg_cont
  rw [lowerSemicontinuousOn_iff]; intro x₀ hx₀; rw [lowerSemicontinuousWithinAt_iff]; intro a ha
  obtain ⟨-, -, -, -, -, yp, hyp⟩ :=
    P.isCompact_reactionSet_of_uncoupled hunc hF hf hΦ_comp hΦ_closed hx₀
  have hval0 := P.upperObj_eq_pessimisticValue_of_mem_pessimisticChoice hyp
  have hFa : (x₀, yp) ∈ {(x, y) : U × L | a < P.upperObj x y} := by
    change a < P.upperObj x₀ yp; exact hval0.symm ▸ ha
  obtain ⟨O₁, W₁, hO₁open, hW₁open, hxO₁, hyW₁, hOW₁⟩ :=
    isOpen_prod_iff.mp (isOpen_lt continuous_const hF) x₀ yp hFa
  have hypΨ : yp ∈ P.reactionSet x₀ := ((P.mem_pessimisticChoice_iff).mp hyp).1
  have hnhds_lhc :
      {x : U | (P.reactionSet x ∩ W₁).Nonempty} ∈ 𝓝[Prod.fst '' P.constraintSet] x₀ :=
    lowerHemicontinuousWithinAt_iff.mp (hΨ_lhc x₀ hx₀) W₁ hW₁open ⟨yp, hypΨ, hyW₁⟩
  filter_upwards [hnhds_lhc, nhdsWithin_le_nhds (hO₁open.mem_nhds hxO₁), self_mem_nhdsWithin]
    with x ⟨z, hzΨ, hzW₁⟩ hxO₁ hx_dom
  have hFz : a < P.upperObj x z := by simpa using @hOW₁ (x, z) ⟨hxO₁, hzW₁⟩
  obtain ⟨-, -, _, hΨx_comp, -⟩ :=
    P.isCompact_reactionSet_of_uncoupled hunc hF hf hΦ_comp hΦ_closed hx_dom
  have hF_cont_x : Continuous (P.upperObj x) := hF.comp (continuous_const.prodMk continuous_id)
  rw [P.pessimisticValue_apply]
  exact hFz.trans_le (le_csSup (hΨx_comp.image hF_cont_x).bddAbove ⟨z, hzΨ, rfl⟩)

/-- **Existence of pessimistic bilevel optima (uncoupled upper constraints)**: if `F, f, G_p, g_q`
are continuous, upper constraints are uncoupled, `Φ` is nonempty and compact, and `Ψ` is lower
hemicontinuous on `pr₁(Φ)`, then a pessimistic bilevel optimum exists. -/
theorem exists_isPessimisticOptimum_of_uncoupled
    (P : BilevelProgram U L ιU ιL) (hunc : P.IsUncoupled)
    (hF : Continuous (Function.uncurry P.upperObj))
    (hG_cont : ∀ p, Continuous (Function.uncurry (P.upperCon p)))
    (hg_cont : ∀ q, Continuous (Function.uncurry (P.lowerCon q)))
    (hf : Continuous (Function.uncurry P.lowerObj)) (hΦ_ne : P.constraintSet.Nonempty)
    (hΦ_comp : IsCompact P.constraintSet)
    (hΨ_lhc : LowerHemicontinuousOn P.reactionSet (Prod.fst '' P.constraintSet)) :
    ∃ z : U × L, P.IsPessimisticOptimum z := by
  have hΦ_closed := P.isClosed_constraintSet_of_continuous hG_cont hg_cont
  have hlsc := P.lowerSemicontinuousOn_pessimisticValue_of_uncoupled hunc hF hG_cont hg_cont hf
    hΦ_comp hΨ_lhc
  obtain ⟨xStar, hxStar, hxMin⟩ :=
    hlsc.exists_isMinOn (hΦ_ne.image Prod.fst) (hΦ_comp.image continuous_fst)
  rw [isMinOn_iff] at hxMin
  obtain ⟨-, -, -, -, -, yStar, hyStar⟩ :=
    P.isCompact_reactionSet_of_uncoupled hunc hF hf hΦ_comp hΦ_closed hxStar
  exact ⟨(xStar, yStar), (P.isPessimisticOptimum_iff_pessimisticValue_uncoupled hunc hF hf
    hΦ_comp hΦ_closed (xStar, yStar)).mpr ⟨hxStar, hyStar, hxMin⟩⟩

/-- Closedness of the reaction graph over `pr₁(Φ)` in the general coupled-constraint setting. -/
theorem isClosed_reactionGraph_of_lowerHemicontinuousOn [T2Space U]
    (P : BilevelProgram U L ιU ιL)
    (hg_cont : ∀ q, Continuous (Function.uncurry (P.lowerCon q)))
    (hf : Continuous (Function.uncurry P.lowerObj))
    (hΦ_comp : IsCompact P.constraintSet)
    (hΨ_nonempty : ∀ x ∈ Prod.fst '' P.constraintSet, (P.reactionSet x).Nonempty)
    (hΨ_lhc : LowerHemicontinuousOn P.reactionSet (Prod.fst '' P.constraintSet)) :
    IsClosed {z : U × L | z.1 ∈ Prod.fst '' P.constraintSet ∧ z.2 ∈ P.reactionSet z.1} := by
  have hX0_closed : IsClosed (Prod.fst '' P.constraintSet) :=
    (hΦ_comp.image continuous_fst).isClosed
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x₀, y₀⟩ hz_not
  by_cases hx₀ : x₀ ∈ Prod.fst '' P.constraintSet
  · by_cases hy₀Ω : y₀ ∈ P.lowerFeasibleSet x₀
    · have hnot_min : ¬ ∀ z ∈ P.lowerFeasibleSet x₀, P.lowerObj x₀ y₀ ≤ P.lowerObj x₀ z :=
        fun h ↦ hz_not ⟨hx₀, (P.mem_reactionSet_iff).mpr ⟨hy₀Ω, h⟩⟩
      push Not at hnot_min
      rcases hnot_min with ⟨z₀, hz₀Ω, hlt⟩
      let c : ℝ := (P.lowerObj x₀ z₀ + P.lowerObj x₀ y₀) / 2
      have hfz : P.lowerObj x₀ z₀ < c := by dsimp [c]; linarith
      have hfy : c < P.lowerObj x₀ y₀ := by dsimp [c]; linarith
      have hUy : {(x, y) : U × L | c < P.lowerObj x y} ∈ 𝓝 (x₀, y₀) :=
        (isOpen_lt continuous_const hf).mem_nhds hfy
      obtain ⟨r₀, hr₀Ψ⟩ := hΨ_nonempty x₀ hx₀
      have hfr₀ : P.lowerObj x₀ r₀ ≤ P.lowerObj x₀ z₀ :=
        ((P.mem_reactionSet_iff).mp hr₀Ψ).2 z₀ hz₀Ω
      have hr₀c : (x₀, r₀) ∈ {(x, z) : U × L | P.lowerObj x z < c} := by
        change P.lowerObj x₀ r₀ < c; exact hfr₀.trans_lt hfz
      obtain ⟨O₂, W₂, hO₂open, hW₂open, hxO₂, hrW₂, hOW₂⟩ :=
        isOpen_prod_iff.mp (isOpen_lt hf continuous_const) x₀ r₀ hr₀c
      have hnhds_D :
          {x : U | (P.reactionSet x ∩ W₂).Nonempty} ∈ 𝓝[Prod.fst '' P.constraintSet] x₀ :=
        lowerHemicontinuousWithinAt_iff.mp (hΨ_lhc x₀ hx₀) W₂ hW₂open ⟨r₀, hr₀Ψ, hrW₂⟩
      obtain ⟨Ux, hUx_open, hxUx, hUx_sub⟩ := mem_nhdsWithin.mp hnhds_D
      have hprod_nhds : (Ux ∩ O₂) ×ˢ (Set.univ : Set L) ∈ 𝓝 (x₀, y₀) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod
          (Filter.inter_mem (hUx_open.mem_nhds hxUx) (hO₂open.mem_nhds hxO₂)) Filter.univ_mem
      filter_upwards [hUy, hprod_nhds] with p hp_f hp_dom hp_mem
      rcases hp_dom with ⟨⟨hpUx, hpO₂⟩, -⟩
      obtain ⟨r, hrΨ, hrW₂'⟩ := hUx_sub ⟨hpUx, hp_mem.1⟩
      have hfr' : P.lowerObj p.1 r < c := by simpa using @hOW₂ (p.1, r) ⟨hpO₂, hrW₂'⟩
      have hle' : P.lowerObj p.1 p.2 ≤ P.lowerObj p.1 r :=
        ((P.mem_reactionSet_iff).mp hp_mem.2).2 r ((P.mem_reactionSet_iff).mp hrΨ).1
      have hp_f' : c < P.lowerObj p.1 p.2 := by simpa using hp_f
      linarith
    · simp only [P.mem_lowerFeasibleSet_iff, not_forall, not_le] at hy₀Ω
      rcases hy₀Ω with ⟨q, hq_pos⟩
      have hopen : IsOpen {z : U × L | 0 < P.lowerCon q z.1 z.2} :=
        isOpen_lt continuous_const (hg_cont q)
      filter_upwards [hopen.mem_nhds hq_pos] with z hz ⟨_, hzΨ⟩
      have hz' : 0 < P.lowerCon q z.1 z.2 := by simpa using hz
      linarith [((P.mem_lowerFeasibleSet_iff).mp ((P.mem_reactionSet_iff).mp hzΨ).1) q]
  · have hopen : IsOpen ((Prod.fst '' P.constraintSet)ᶜ ×ˢ (Set.univ : Set L)) :=
      hX0_closed.isOpen_compl.prod isOpen_univ
    filter_upwards [hopen.mem_nhds ⟨hx₀, trivial⟩] with z hz ⟨hzD, _⟩
    exact hz.1 hzD

/-- Closedness of the pessimistic feasible set `I^p` under general coupled constraints. -/
theorem isClosed_pessimisticSet_of_lowerHemicontinuousOn [T2Space U]
    (P : BilevelProgram U L ιU ιL)
    (hF : Continuous (Function.uncurry P.upperObj))
    (hG_cont : ∀ p, Continuous (Function.uncurry (P.upperCon p)))
    (hg_cont : ∀ q, Continuous (Function.uncurry (P.lowerCon q)))
    (hf : Continuous (Function.uncurry P.lowerObj))
    (hΦ_comp : IsCompact P.constraintSet)
    (hΨ_nonempty : ∀ x ∈ Prod.fst '' P.constraintSet, (P.reactionSet x).Nonempty)
    (hΨ_lhc : LowerHemicontinuousOn P.reactionSet (Prod.fst '' P.constraintSet)) :
    IsClosed P.pessimisticSet := by
  have hΦ_closed := P.isClosed_constraintSet_of_continuous hG_cont hg_cont
  have hX0_closed : IsClosed (Prod.fst '' P.constraintSet) :=
    (hΦ_comp.image continuous_fst).isClosed
  have hGph_closed := P.isClosed_reactionGraph_of_lowerHemicontinuousOn hg_cont hf hΦ_comp
    hΨ_nonempty hΨ_lhc
  have hI_sub_closed : IsClosed {z : U × L | z ∈ P.constraintSet ∧ z.2 ∈ P.reactionSet z.1} := by
    have h_eq : {z : U × L | z ∈ P.constraintSet ∧ z.2 ∈ P.reactionSet z.1} =
        P.constraintSet ∩
          {z : U × L | z.1 ∈ Prod.fst '' P.constraintSet ∧ z.2 ∈ P.reactionSet z.1} := by
      ext z
      exact ⟨fun ⟨hΦ, hΨ⟩ ↦ ⟨hΦ, ⟨⟨z, hΦ, rfl⟩, hΨ⟩⟩, fun ⟨hΦ, _, hΨ⟩ ↦ ⟨hΦ, hΨ⟩⟩
    exact h_eq ▸ hΦ_closed.inter hGph_closed
  have hp_eq : P.pessimisticSet =
      {z : U × L | z ∈ P.constraintSet ∧ z.2 ∈ P.reactionSet z.1} ∩
        {z : U × L | z.1 ∈ Prod.fst '' P.constraintSet ∧
          ∀ w ∈ P.reactionSet z.1, P.upperObj z.1 w ≤ P.upperObj z.1 z.2} := by
    ext z
    exact ⟨fun hz ↦
        have ⟨hΦ, hψp⟩ := (P.mem_pessimisticSet_iff).mp hz
        have ⟨hΨ, hmax⟩ := (P.mem_pessimisticChoice_iff).mp hψp
        ⟨⟨hΦ, hΨ⟩, ⟨⟨z, hΦ, rfl⟩, hmax⟩⟩,
      fun ⟨⟨hΦ, hΨ⟩, _, hmax⟩ ↦
        (P.mem_pessimisticSet_iff).mpr ⟨hΦ, (P.mem_pessimisticChoice_iff).mpr ⟨hΨ, hmax⟩⟩⟩
  have hmax_closed : IsClosed {z : U × L | z.1 ∈ Prod.fst '' P.constraintSet ∧
      ∀ w ∈ P.reactionSet z.1, P.upperObj z.1 w ≤ P.upperObj z.1 z.2} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨x₀, y₀⟩ hz_not
    by_cases hx₀ : x₀ ∈ Prod.fst '' P.constraintSet
    · have hnot_max : ¬ ∀ w ∈ P.reactionSet x₀, P.upperObj x₀ w ≤ P.upperObj x₀ y₀ :=
        fun h ↦ hz_not ⟨hx₀, h⟩
      push Not at hnot_max
      rcases hnot_max with ⟨z₀, hz₀Ψ, hlt⟩
      let c : ℝ := (P.upperObj x₀ y₀ + P.upperObj x₀ z₀) / 2
      have hFy : P.upperObj x₀ y₀ < c := by dsimp [c]; linarith
      have hFz : (x₀, z₀) ∈ {(x, z) : U × L | c < P.upperObj x z} := by
        change c < P.upperObj x₀ z₀; dsimp [c]; linarith
      have hUy : {(x, y) : U × L | P.upperObj x y < c} ∈ 𝓝 (x₀, y₀) :=
        (isOpen_lt hF continuous_const).mem_nhds hFy
      obtain ⟨O₁, W₁, hO₁open, hW₁open, hxO₁, hzW₁, hOW₁⟩ :=
        isOpen_prod_iff.mp (isOpen_lt continuous_const hF) x₀ z₀ hFz
      have hnhds_D :
          {x : U | (P.reactionSet x ∩ W₁).Nonempty} ∈ 𝓝[Prod.fst '' P.constraintSet] x₀ :=
        lowerHemicontinuousWithinAt_iff.mp (hΨ_lhc x₀ hx₀) W₁ hW₁open ⟨z₀, hz₀Ψ, hzW₁⟩
      obtain ⟨Ux, hUx_open, hxUx, hUx_sub⟩ := mem_nhdsWithin.mp hnhds_D
      have hprod_nhds : (Ux ∩ O₁) ×ˢ (Set.univ : Set L) ∈ 𝓝 (x₀, y₀) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod
          (Filter.inter_mem (hUx_open.mem_nhds hxUx) (hO₁open.mem_nhds hxO₁)) Filter.univ_mem
      filter_upwards [hUy, hprod_nhds] with p hp_f hp_dom hmem
      rcases hp_dom with ⟨⟨hpUx, hpO₁⟩, -⟩
      obtain ⟨z, hzΨ, hzW₁'⟩ := hUx_sub ⟨hpUx, hmem.1⟩
      have hFz' : c < P.upperObj p.1 z := by simpa using @hOW₁ (p.1, z) ⟨hpO₁, hzW₁'⟩
      have hle' : P.upperObj p.1 z ≤ P.upperObj p.1 p.2 := hmem.2 z hzΨ
      have hp_f' : P.upperObj p.1 p.2 < c := by simpa using hp_f
      linarith
    · have hopen : IsOpen ((Prod.fst '' P.constraintSet)ᶜ ×ˢ (Set.univ : Set L)) :=
        hX0_closed.isOpen_compl.prod isOpen_univ
      filter_upwards [hopen.mem_nhds ⟨hx₀, trivial⟩] with z hz ⟨hzD, _⟩
      exact hz.1 hzD
  exact hp_eq ▸ hI_sub_closed.inter hmax_closed

/-- **Existence of pessimistic bilevel optima (general coupled constraints)**: if `F, f, G_p, g_q`
are continuous, `Φ` is compact, `Ψ` is lower hemicontinuous on `pr₁(Φ)` with nonempty values on
`pr₁(Φ)`, and `I^p` is nonempty, then `I^p` is closed and compact and admits a pessimistic
optimum. -/
theorem exists_isPessimisticOptimum_of_coupled [T2Space U]
    (P : BilevelProgram U L ιU ιL)
    (hF : Continuous (Function.uncurry P.upperObj))
    (hG_cont : ∀ p, Continuous (Function.uncurry (P.upperCon p)))
    (hg_cont : ∀ q, Continuous (Function.uncurry (P.lowerCon q)))
    (hf : Continuous (Function.uncurry P.lowerObj))
    (hΦ_comp : IsCompact P.constraintSet)
    (hΨ_nonempty : ∀ x ∈ Prod.fst '' P.constraintSet, (P.reactionSet x).Nonempty)
    (hΨ_lhc : LowerHemicontinuousOn P.reactionSet (Prod.fst '' P.constraintSet))
    (hIp_ne : P.pessimisticSet.Nonempty) :
    IsClosed P.pessimisticSet ∧ IsCompact P.pessimisticSet ∧
      ∃ z : U × L, P.IsPessimisticOptimum z := by
  have hIp_closed := P.isClosed_pessimisticSet_of_lowerHemicontinuousOn hF hG_cont hg_cont hf
    hΦ_comp hΨ_nonempty hΨ_lhc
  have hIp_comp : IsCompact P.pessimisticSet :=
    hΦ_comp.of_isClosed_subset hIp_closed (fun _ hz ↦ ((P.mem_pessimisticSet_iff).mp hz).1)
  obtain ⟨z, hzIp, hz_min⟩ := hIp_comp.exists_isMinOn hIp_ne hF.continuousOn
  rw [isMinOn_iff] at hz_min
  exact ⟨hIp_closed, hIp_comp, z, (P.isPessimisticOptimum_iff).mpr ⟨hzIp, fun w hw ↦ hz_min w hw⟩⟩

end PessimisticExistence

end BilevelProgram

/-! ### 3. Polynomial Sharpness Witnesses on `ℝ × ℝ` -/

section SharpnessWitnesses

private lemma fderiv_uncurry_neg_fst_sub_one (z d : ℝ × ℝ) :
    fderiv ℝ (Function.uncurry fun x (_ : ℝ) ↦ -x - 1) z d = -d.1 := by
  have heq : (Function.uncurry fun x (_ : ℝ) ↦ -x - 1) = fun p : ℝ × ℝ ↦ -p.1 - 1 := by
    ext ⟨_, _⟩; rfl
  have h : HasFDerivAt (fun p : ℝ × ℝ ↦ -p.1 - 1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    simpa using ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).neg).sub_const (1 : ℝ)
  rw [heq]; simp [h.fderiv]

private lemma fderiv_uncurry_fst_sub_const (c : ℝ) (z d : ℝ × ℝ) :
    fderiv ℝ (Function.uncurry fun x (_ : ℝ) ↦ x - c) z d = d.1 := by
  have heq : (Function.uncurry fun x (_ : ℝ) ↦ x - c) = fun p ↦ p.1 - c := by ext ⟨_, _⟩; rfl
  rw [heq]; simp [((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).sub_const c).fderiv]

private lemma fderiv_uncurry_neg_fst (z d : ℝ × ℝ) :
    fderiv ℝ (Function.uncurry fun x (_ : ℝ) ↦ -x) z d = -d.1 := by
  have heq : (Function.uncurry fun x (_ : ℝ) ↦ -x) = fun p : ℝ × ℝ ↦ -p.1 := by ext ⟨_, _⟩; rfl
  have h : HasFDerivAt (fun p : ℝ × ℝ ↦ -p.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).neg
  rw [heq]; simp [h.fderiv]

private lemma fderiv_uncurry_neg_snd (z d : ℝ × ℝ) :
    fderiv ℝ (Function.uncurry fun (_ : ℝ) y ↦ -y) z d = -d.2 := by
  have heq : (Function.uncurry fun (_ : ℝ) y ↦ -y) = fun p : ℝ × ℝ ↦ -p.2 := by ext ⟨_, _⟩; rfl
  have h : HasFDerivAt (fun p : ℝ × ℝ ↦ -p.2) (-ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).neg
  rw [heq]; simp [h.fderiv]

private lemma fderiv_uncurry_snd_sub_const (c : ℝ) (z d : ℝ × ℝ) :
    fderiv ℝ (Function.uncurry fun (_ : ℝ) y ↦ y - c) z d = d.2 := by
  have heq : (Function.uncurry fun (_ : ℝ) y ↦ y - c) = fun p ↦ p.2 - c := by ext ⟨_, _⟩; rfl
  rw [heq]; simp [((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).sub_const c).fderiv]

private lemma fderiv_uncurry_cubic_add_fst (z d : ℝ × ℝ) :
    fderiv ℝ (Function.uncurry fun x y : ℝ ↦ (y - 1) * (y - 2) ^ 2 + x) z d =
      ((z.2 - 2) ^ 2 + 2 * (z.2 - 1) * (z.2 - 2)) * d.2 + d.1 := by
  have heq : (Function.uncurry fun x y : ℝ ↦ (y - 1) * (y - 2) ^ 2 + x) =
      fun p : ℝ × ℝ ↦ (p.2 - 1) * (p.2 - 2) ^ 2 + p.1 := by ext ⟨_, _⟩; rfl
  have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).sub_const (1 : ℝ)
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).sub_const (2 : ℝ)
  have h : HasFDerivAt (fun p : ℝ × ℝ ↦ (p.2 - 1) * (p.2 - 2) ^ 2 + p.1) _ z :=
    (h1.mul (h2.pow 2)).add (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z))
  rw [heq, h.fderiv]; simp; linarith

private lemma fderiv_uncurry_cubic_add_fst_sq (z d : ℝ × ℝ) :
    fderiv ℝ (Function.uncurry fun x y : ℝ ↦ (y - 1) * (y - 2) ^ 2 + x ^ 2) z d =
      ((z.2 - 2) ^ 2 + 2 * (z.2 - 1) * (z.2 - 2)) * d.2 + 2 * z.1 * d.1 := by
  have heq : (Function.uncurry fun x y : ℝ ↦ (y - 1) * (y - 2) ^ 2 + x ^ 2) =
      fun p : ℝ × ℝ ↦ (p.2 - 1) * (p.2 - 2) ^ 2 + p.1 ^ 2 := by ext ⟨_, _⟩; rfl
  have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).sub_const (1 : ℝ)
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).sub_const (2 : ℝ)
  have h3 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).pow 2
  have h : HasFDerivAt (fun p : ℝ × ℝ ↦ (p.2 - 1) * (p.2 - 2) ^ 2 + p.1 ^ 2) _ z :=
    (h1.mul (h2.pow 2)).add h3
  rw [heq, h.fderiv]; simp; linarith

/-- Sharpness witness (i): a smooth (`C^∞`, realized by polynomials) bilevel program on
`ℝ × ℝ` with uncoupled upper constraints, nonempty compact `Φ`, nonempty `I`, and joint
`(x, y)`-MFCQ at every point of `Φ`, for which lower-level MFCQ fails at `(0, 2) ∈ Φ` and no
optimistic bilevel optimum exists. -/
theorem exists_optimistic_failure_joint_mfcq_uncoupled :
    ∃ P : BilevelProgram ℝ ℝ (Fin 2) (Fin 3),
      ContDiff ℝ ∞ (Function.uncurry P.upperObj) ∧
      ContDiff ℝ ∞ (Function.uncurry P.lowerObj) ∧
      (∀ p, ContDiff ℝ ∞ (Function.uncurry (P.upperCon p))) ∧
      (∀ q, ContDiff ℝ ∞ (Function.uncurry (P.lowerCon q))) ∧
      P.IsUncoupled ∧ P.constraintSet.Nonempty ∧ IsCompact P.constraintSet ∧
      P.inducibleRegion.Nonempty ∧
      (∀ z ∈ P.constraintSet, ∃ d : ℝ × ℝ,
        (∀ p, P.upperCon p z.1 z.2 = 0 → fderiv ℝ (Function.uncurry (P.upperCon p)) z d < 0) ∧
        (∀ q, P.lowerCon q z.1 z.2 = 0 → fderiv ℝ (Function.uncurry (P.lowerCon q)) z d < 0)) ∧
      ((0 : ℝ), (2 : ℝ)) ∈ P.constraintSet ∧ ¬ P.HasLowerMFCQ 0 2 ∧
      ¬ ∃ z : ℝ × ℝ, P.IsOptimisticOptimum z := by
  let P : BilevelProgram ℝ ℝ (Fin 2) (Fin 3) :=
    { upperObj := fun x y ↦ x ^ 2 + (y - 1) ^ 2, lowerObj := fun _ y ↦ -y
      upperCon := fun p x _ ↦ match p with | 0 => -x - 1 | 1 => x - 1
      lowerCon := fun q x y ↦ match q with
        | 0 => -y | 1 => y - 3 | 2 => (y - 1) * (y - 2) ^ 2 + x }
  have hF_smooth : ContDiff ℝ ∞ (Function.uncurry P.upperObj) := by
    dsimp [P, Function.uncurry]; fun_prop
  have hf_smooth : ContDiff ℝ ∞ (Function.uncurry P.lowerObj) := by
    dsimp [P, Function.uncurry]; fun_prop
  have hG_smooth : ∀ p, ContDiff ℝ ∞ (Function.uncurry (P.upperCon p)) := fun p ↦ by
    fin_cases p <;> dsimp [P, Function.uncurry] <;> fun_prop
  have hg_smooth : ∀ q, ContDiff ℝ ∞ (Function.uncurry (P.lowerCon q)) := fun q ↦ by
    fin_cases q <;> dsimp [P, Function.uncurry] <;> fun_prop
  have hunc : P.IsUncoupled := (P.isUncoupled_iff).mpr fun p _ _ _ ↦ by fin_cases p <;> rfl
  have h02Φ : ((0 : ℝ), (2 : ℝ)) ∈ P.constraintSet := (P.mem_constraintSet_iff).mpr
    ⟨fun p ↦ by fin_cases p <;> norm_num [P], fun q ↦ by fin_cases q <;> norm_num [P]⟩
  have hG_cont : ∀ p, Continuous (Function.uncurry (P.upperCon p)) := fun p ↦
    (hG_smooth p).continuous
  have hg_cont : ∀ q, Continuous (Function.uncurry (P.lowerCon q)) := fun q ↦
    (hg_smooth q).continuous
  have hF_cont : Continuous (Function.uncurry P.upperObj) := hF_smooth.continuous
  have hf_cont : Continuous (Function.uncurry P.lowerObj) := hf_smooth.continuous
  have hΦ_closed := BilevelProgram.isClosed_constraintSet_of_continuous P hG_cont hg_cont
  have hΦ_sub : P.constraintSet ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 3 := fun z hz ↦ by
    have ⟨hG, hg⟩ := (P.mem_constraintSet_iff).mp hz
    have h0 := hG 0; have h1 := hG 1; have h2 := hg 0; have h3 := hg 1
    exact ⟨⟨by dsimp [P] at h0; linarith, by dsimp [P] at h1; linarith⟩,
      ⟨by dsimp [P] at h2; linarith, by dsimp [P] at h3; linarith⟩⟩
  have hΦ_comp := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hΦ_closed hΦ_sub
  have h02I : ((0 : ℝ), (2 : ℝ)) ∈ P.inducibleRegion := by
    rw [P.mem_inducibleRegion_iff, P.mem_reactionSet_iff]
    refine ⟨h02Φ, P.mem_lowerFeasibleSet_of_mem_constraintSet h02Φ, fun y hy ↦ ?_⟩
    have hy2 : (y - 1) * (y - 2) ^ 2 ≤ 0 := by
      simpa [P] using (P.mem_lowerFeasibleSet_iff.mp hy) 2
    have hle2 : y ≤ 2 := by
      by_contra hgt; push Not at hgt
      linarith [mul_pos (show 0 < y - 1 by linarith) (sq_pos_of_pos (show 0 < y - 2 by linarith))]
    change -(2 : ℝ) ≤ -y; linarith
  have hmfcq_joint : ∀ z ∈ P.constraintSet, ∃ d : ℝ × ℝ,
      (∀ p, P.upperCon p z.1 z.2 = 0 → fderiv ℝ (Function.uncurry (P.upperCon p)) z d < 0) ∧
      (∀ q, P.lowerCon q z.1 z.2 = 0 → fderiv ℝ (Function.uncurry (P.lowerCon q)) z d < 0) := by
    rintro ⟨x, y⟩ hz
    have ⟨⟨hx_lo, _⟩, ⟨hy_lo, _⟩⟩ := hΦ_sub hz
    have hg2_le : (y - 1) * (y - 2) ^ 2 + x ≤ 0 := ((P.mem_constraintSet_iff).mp hz).2 2
    have hy_ne3 : y - 3 ≠ 0 := fun h3 ↦ by nlinarith
    by_cases hx_eq : x = -1
    · subst hx_eq
      let α : ℝ := (y - 2) ^ 2 + 2 * (y - 1) * (y - 2)
      let d2 : ℝ := if y = 0 then 1 else if (y - 1) * (y - 2) ^ 2 + -1 = 0 then -2 / α else 0
      refine ⟨(1, d2), fun p hp ↦ ?_, fun q hq ↦ ?_⟩
      · fin_cases p
        · dsimp only [P]; rw [fderiv_uncurry_neg_fst_sub_one]; norm_num
        · exfalso; dsimp [P] at hp; norm_num at hp
      · fin_cases q
        · dsimp [P] at hq; have : y = 0 := by linarith
          subst this; dsimp only [P, d2]; rw [fderiv_uncurry_neg_snd]; norm_num
        · exfalso; exact hy_ne3 hq
        · dsimp [P] at hq
          have hy0 : y ≠ 0 := by intro h; subst h; norm_num at hq
          have hy_gt2 : 2 < y := by
            by_contra hle2; push Not at hle2
            by_cases hy1 : y ≤ 1
            · linarith [mul_nonpos_of_nonpos_of_nonneg
                (show y - 1 ≤ 0 by linarith) (sq_nonneg (y - 2))]
            · push Not at hy1; nlinarith [show (y - 2) ^ 2 < 1 by nlinarith]
          have hα_pos : 0 < α := by dsimp [α]; nlinarith
          dsimp only [P, d2]; rw [fderiv_uncurry_cubic_add_fst]; simp only [hy0, hq, ↓reduceIte]
          change α * (-2 / α) + 1 < 0; rw [mul_div_cancel₀ (-2) hα_pos.ne']; norm_num
    · have hx_gt : -1 < x := lt_of_le_of_ne hx_lo (Ne.symm hx_eq)
      refine ⟨(-1, if y = 0 then 1 else 0), fun p hp ↦ ?_, fun q hq ↦ ?_⟩
      · fin_cases p
        · exfalso; dsimp [P] at hp; linarith
        · dsimp only [P]; rw [fderiv_uncurry_fst_sub_const]; norm_num
      · fin_cases q
        · dsimp [P] at hq; have : y = 0 := by linarith
          subst this; dsimp only [P]; rw [fderiv_uncurry_neg_snd]; norm_num
        · exfalso; exact hy_ne3 hq
        · dsimp [P] at hq; have hy0 : y ≠ 0 := by intro h; subst h; linarith
          dsimp only [P]; rw [fderiv_uncurry_cubic_add_fst]; simp [hy0]
  have hno_lmfcq : ¬ P.HasLowerMFCQ 0 2 := by
    rw [P.hasLowerMFCQ_iff]; rintro ⟨_, v, hv⟩
    have hlt := hv 2 (by dsimp [P]; norm_num)
    dsimp only [P] at hlt; rw [fderiv_uncurry_cubic_add_fst] at hlt; norm_num at hlt
  have hno_opt : ¬ ∃ z : ℝ × ℝ, P.IsOptimisticOptimum z := by
    rintro ⟨⟨x₀, y₀⟩, hopt⟩
    have ⟨hz₀I, hz₀_min⟩ := (P.isOptimisticOptimum_iff).mp hopt
    let δ : ℝ := P.upperObj x₀ y₀
    have hδ_pos : 0 < δ := by
      by_contra hle; push Not at hle
      have hx0 : x₀ = 0 := by dsimp [δ, P] at hle; nlinarith
      have hy1 : y₀ = 1 := by dsimp [δ, P] at hle; nlinarith
      subst hx0 hy1
      have h1Ψ := ((P.mem_inducibleRegion_iff).mp hz₀I).2
      have hle_f := ((P.mem_reactionSet_iff).mp h1Ψ).2 2
        (P.mem_lowerFeasibleSet_of_mem_constraintSet h02Φ)
      dsimp [P] at hle_f; linarith
    let x₁ : ℝ := min (1 / 2) (δ / 3)
    have hx₁_pos : 0 < x₁ := lt_min (by norm_num) (by linarith)
    have hx₁_half : x₁ ≤ 1 / 2 := min_le_left _ _
    have hx₁_δ : x₁ ≤ δ / 3 := min_le_right _ _
    have hx₁_memΦ : (x₁, 1 - x₁) ∈ P.constraintSet := (P.mem_constraintSet_iff).mpr
      ⟨fun p ↦ by fin_cases p <;> dsimp [P] <;> linarith, fun q ↦ by
        fin_cases q <;> dsimp [P]
        · linarith
        · linarith
        · nlinarith [mul_nonneg hx₁_pos.le (sq_nonneg x₁)]⟩
    obtain ⟨-, -, ⟨y₁, hy₁Ψ⟩, -⟩ := P.isCompact_reactionSet_of_uncoupled hunc hF_cont hf_cont
      hΦ_comp hΦ_closed ⟨(x₁, 1 - x₁), hx₁_memΦ, rfl⟩
    have hy₁Φ : (x₁, y₁) ∈ P.constraintSet :=
      (P.mem_constraintSet_iff_mem_lowerFeasibleSet_of_uncoupled hunc
        ⟨(x₁, 1 - x₁), hx₁_memΦ, rfl⟩ y₁).mpr ((P.mem_reactionSet_iff).mp hy₁Ψ).1
    have hy₁_ge : 1 - x₁ ≤ y₁ := by
      have hmin := ((P.mem_reactionSet_iff).mp hy₁Ψ).2 (1 - x₁)
        (P.mem_lowerFeasibleSet_of_mem_constraintSet hx₁_memΦ)
      dsimp [P] at hmin; linarith
    have hy₁_lt1 : y₁ < 1 := by
      have hg2 : (y₁ - 1) * (y₁ - 2) ^ 2 + x₁ ≤ 0 := ((P.mem_constraintSet_iff).mp hy₁Φ).2 2
      by_contra hge1; push Not at hge1
      linarith [mul_nonneg (show 0 ≤ y₁ - 1 by linarith) (sq_nonneg (y₁ - 2))]
    have hmin_le := hz₀_min (x₁, y₁) ((P.mem_inducibleRegion_iff).mpr ⟨hy₁Φ, hy₁Ψ⟩)
    dsimp [P] at hmin_le; nlinarith
  exact ⟨P, hF_smooth, hf_smooth, hG_smooth, hg_smooth, hunc, ⟨(0, 2), h02Φ⟩, hΦ_comp,
    ⟨(0, 2), h02I⟩, hmfcq_joint, h02Φ, hno_lmfcq, hno_opt⟩

/-- Sharpness witness (ii): a smooth (`C^∞`, realized by polynomials) bilevel program on
`ℝ × ℝ` with nonempty compact `Φ` and nonempty `I` satisfying both lower-level MFCQ and joint
`(x, y)`-MFCQ at every point of `Φ`, yet `0 ∈ pr₁(Φ)` and lower-level MFCQ fails at
`(0, 2) ∈ gph Ω \ Φ` and no optimistic optimum exists. -/
theorem exists_optimistic_failure_without_full_mfcq :
    ∃ P : BilevelProgram ℝ ℝ (Fin 4) (Fin 2),
      ContDiff ℝ ∞ (Function.uncurry P.upperObj) ∧
      ContDiff ℝ ∞ (Function.uncurry P.lowerObj) ∧
      (∀ p, ContDiff ℝ ∞ (Function.uncurry (P.upperCon p))) ∧
      (∀ q, ContDiff ℝ ∞ (Function.uncurry (P.lowerCon q))) ∧
      P.constraintSet.Nonempty ∧ IsCompact P.constraintSet ∧ P.inducibleRegion.Nonempty ∧
      (∀ z ∈ P.constraintSet, P.HasLowerMFCQ z.1 z.2) ∧
      (∀ z ∈ P.constraintSet, ∃ d : ℝ × ℝ,
        (∀ p, P.upperCon p z.1 z.2 = 0 → fderiv ℝ (Function.uncurry (P.upperCon p)) z d < 0) ∧
        (∀ q, P.lowerCon q z.1 z.2 = 0 → fderiv ℝ (Function.uncurry (P.lowerCon q)) z d < 0)) ∧
      (0 : ℝ) ∈ Prod.fst '' P.constraintSet ∧ (2 : ℝ) ∈ P.lowerFeasibleSet 0 ∧
      ((0 : ℝ), (2 : ℝ)) ∉ P.constraintSet ∧ ¬ P.HasLowerMFCQ 0 2 ∧
      ¬ ∃ z : ℝ × ℝ, P.IsOptimisticOptimum z := by
  let P : BilevelProgram ℝ ℝ (Fin 4) (Fin 2) :=
    { upperObj := fun x _ ↦ x, lowerObj := fun _ y ↦ -y
      upperCon := fun p x y ↦ match p with | 0 => -x | 1 => x - 1 | 2 => -y | 3 => y - 1
      lowerCon := fun q x y ↦ match q with | 0 => -y | 1 => (y - 1) * (y - 2) ^ 2 + x ^ 2 }
  have hF_smooth : ContDiff ℝ ∞ (Function.uncurry P.upperObj) := by
    dsimp [P, Function.uncurry]; fun_prop
  have hf_smooth : ContDiff ℝ ∞ (Function.uncurry P.lowerObj) := by
    dsimp [P, Function.uncurry]; fun_prop
  have hG_smooth : ∀ p, ContDiff ℝ ∞ (Function.uncurry (P.upperCon p)) := fun p ↦ by
    fin_cases p <;> dsimp [P, Function.uncurry] <;> fun_prop
  have hg_smooth : ∀ q, ContDiff ℝ ∞ (Function.uncurry (P.lowerCon q)) := fun q ↦ by
    fin_cases q <;> dsimp [P, Function.uncurry] <;> fun_prop
  have h00Φ : ((0 : ℝ), (0 : ℝ)) ∈ P.constraintSet := (P.mem_constraintSet_iff).mpr
    ⟨fun p ↦ by fin_cases p <;> norm_num [P], fun q ↦ by fin_cases q <;> norm_num [P]⟩
  have hG_cont : ∀ p, Continuous (Function.uncurry (P.upperCon p)) := fun p ↦
    (hG_smooth p).continuous
  have hg_cont : ∀ q, Continuous (Function.uncurry (P.lowerCon q)) := fun q ↦
    (hg_smooth q).continuous
  have hΦ_closed := BilevelProgram.isClosed_constraintSet_of_continuous P hG_cont hg_cont
  have hΦ_sub : P.constraintSet ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun z hz ↦ by
    have ⟨hG, _⟩ := (P.mem_constraintSet_iff).mp hz
    have h0 := hG 0; have h1 := hG 1; have h2 := hG 2; have h3 := hG 3
    exact ⟨⟨by dsimp [P] at h0; linarith, by dsimp [P] at h1; linarith⟩,
      ⟨by dsimp [P] at h2; linarith, by dsimp [P] at h3; linarith⟩⟩
  have hΦ_comp := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hΦ_closed hΦ_sub
  have hex_slice : ∀ x : ℝ, 0 < x → x ≤ 1 / 2 → ∃ y, (x, y) ∈ P.inducibleRegion := by
    intro x hx_pos hx_half
    have h0Ω : (0 : ℝ) ∈ P.lowerFeasibleSet x :=
      (P.mem_lowerFeasibleSet_iff).mpr fun q ↦ by fin_cases q <;> dsimp [P] <;> nlinarith
    have hΩ_sub : P.lowerFeasibleSet x ⊆ Icc (0 : ℝ) 1 := fun y hy ↦ by
      have hy' := (P.mem_lowerFeasibleSet_iff).mp hy
      have hy0 := hy' 0; have hy1 := hy' 1
      refine ⟨by dsimp [P] at hy0; linarith, ?_⟩
      by_contra hgt1; push Not at hgt1; dsimp [P] at hy1
      linarith [sq_pos_of_pos hx_pos,
        mul_nonneg (show 0 ≤ y - 1 by linarith) (sq_nonneg (y - 2))]
    have hΩ_closed : IsClosed (P.lowerFeasibleSet x) := by
      have heq : P.lowerFeasibleSet x = ⋂ q : Fin 2, {y : ℝ | P.lowerCon q x y ≤ 0} := by
        ext y; simp [P.mem_lowerFeasibleSet_iff]
      rw [heq]; refine isClosed_iInter fun q ↦ isClosed_le ?_ continuous_const
      fin_cases q <;> dsimp [P] <;> fun_prop
    have hf_cont_x : Continuous (P.lowerObj x) := by dsimp [P]; fun_prop
    obtain ⟨y, hyΩ, hy_min⟩ := (isCompact_Icc.of_isClosed_subset hΩ_closed hΩ_sub).exists_isMinOn
      ⟨0, h0Ω⟩ hf_cont_x.continuousOn
    rw [isMinOn_iff] at hy_min
    have hy_bounds := hΩ_sub hyΩ
    refine ⟨y, (P.mem_inducibleRegion_iff).mpr ⟨?_, (P.mem_reactionSet_iff).mpr ⟨hyΩ, hy_min⟩⟩⟩
    refine (P.mem_constraintSet_iff).mpr ⟨fun p ↦ ?_, (P.mem_lowerFeasibleSet_iff).mp hyΩ⟩
    fin_cases p <;> dsimp [P] <;> linarith [hy_bounds.1, hy_bounds.2]
  obtain ⟨y_half, hy_half⟩ := hex_slice (1 / 2) (by norm_num) le_rfl
  have hmfcq_lower : ∀ z ∈ P.constraintSet, P.HasLowerMFCQ z.1 z.2 := by
    rintro ⟨x, y⟩ hz
    have ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ := hΦ_sub hz
    refine (P.hasLowerMFCQ_iff).mpr
      ⟨P.mem_lowerFeasibleSet_of_mem_constraintSet hz, if y = 0 then 1 else -1, fun q hq ↦ ?_⟩
    fin_cases q
    · dsimp [P] at hq; have hy_eq : y = 0 := by linarith
      subst hy_eq; dsimp only [P]; rw [fderiv_uncurry_neg_snd]; norm_num
    · dsimp [P] at hq; have hy_ne : y ≠ 0 := by intro h; subst h; nlinarith
      dsimp only [P]; rw [fderiv_uncurry_cubic_add_fst_sq]
      simp only [hy_ne, ↓reduceIte]; nlinarith
  have hmfcq_joint : ∀ z ∈ P.constraintSet, ∃ d : ℝ × ℝ,
      (∀ p, P.upperCon p z.1 z.2 = 0 → fderiv ℝ (Function.uncurry (P.upperCon p)) z d < 0) ∧
      (∀ q, P.lowerCon q z.1 z.2 = 0 → fderiv ℝ (Function.uncurry (P.lowerCon q)) z d < 0) := by
    rintro ⟨x, y⟩ hz
    have ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ := hΦ_sub hz
    refine ⟨(if x = 0 then 1 else -1, if y = 0 then 1 else -1), fun p hp ↦ ?_, fun q hq ↦ ?_⟩
    · fin_cases p
      · dsimp [P] at hp; have : x = 0 := by linarith
        subst this; dsimp only [P]; rw [fderiv_uncurry_neg_fst]; norm_num
      · dsimp [P] at hp; have hx_ne : x ≠ 0 := by linarith
        dsimp only [P]; rw [fderiv_uncurry_fst_sub_const]; simp [hx_ne]
      · dsimp [P] at hp; have : y = 0 := by linarith
        subst this; dsimp only [P]; rw [fderiv_uncurry_neg_snd]; norm_num
      · dsimp [P] at hp; have hy_ne : y ≠ 0 := by linarith
        dsimp only [P]; rw [fderiv_uncurry_snd_sub_const]; simp [hy_ne]
    · fin_cases q
      · dsimp [P] at hq; have : y = 0 := by linarith
        subst this; dsimp only [P]; rw [fderiv_uncurry_neg_snd]; norm_num
      · dsimp [P] at hq; have hy_ne : y ≠ 0 := by intro h; subst h; nlinarith
        dsimp only [P]; rw [fderiv_uncurry_cubic_add_fst_sq]; simp only [hy_ne, ↓reduceIte]
        by_cases hx_eq : x = 0 <;> simp [hx_eq] <;> nlinarith
  have h2Ω0 : (2 : ℝ) ∈ P.lowerFeasibleSet 0 :=
    (P.mem_lowerFeasibleSet_iff).mpr fun q ↦ by fin_cases q <;> norm_num [P]
  have h02_notΦ : ((0 : ℝ), (2 : ℝ)) ∉ P.constraintSet := fun h ↦ by
    have h3 := ((P.mem_constraintSet_iff).mp h).1 3; dsimp [P] at h3; linarith
  have hno_lmfcq02 : ¬ P.HasLowerMFCQ 0 2 := by
    rw [P.hasLowerMFCQ_iff]; rintro ⟨_, v, hv⟩
    have hlt := hv 1 (by dsimp [P]; norm_num)
    dsimp only [P] at hlt; rw [fderiv_uncurry_cubic_add_fst_sq] at hlt; norm_num at hlt
  have hno_opt : ¬ ∃ z : ℝ × ℝ, P.IsOptimisticOptimum z := by
    rintro ⟨⟨x₀, y₀⟩, hopt⟩
    have ⟨hz₀I, hz₀_min⟩ := (P.isOptimisticOptimum_iff).mp hopt
    have ⟨⟨hx₀_nonneg, _⟩, ⟨_, hy₀_le1⟩⟩ := hΦ_sub ((P.mem_inducibleRegion_iff).mp hz₀I).1
    have hx₀_ne0 : x₀ ≠ 0 := fun hx0 ↦ by
      subst hx0
      have hmin := ((P.mem_reactionSet_iff).mp ((P.mem_inducibleRegion_iff).mp hz₀I).2).2 2 h2Ω0
      dsimp [P] at hmin; linarith
    have hx₀_pos : 0 < x₀ := lt_of_le_of_ne hx₀_nonneg (Ne.symm hx₀_ne0)
    let x₁ : ℝ := min (1 / 2) (x₀ / 2)
    obtain ⟨y₁, hy₁I⟩ := hex_slice x₁ (lt_min (by norm_num) (by linarith)) (min_le_left _ _)
    have hle := hz₀_min (x₁, y₁) hy₁I
    have hx₁_le : x₁ ≤ x₀ / 2 := min_le_right _ _
    dsimp [P] at hle; linarith
  exact ⟨P, hF_smooth, hf_smooth, hG_smooth, hg_smooth, ⟨(0, 0), h00Φ⟩, hΦ_comp,
    ⟨(1 / 2, y_half), hy_half⟩, hmfcq_lower, hmfcq_joint, ⟨(0, 0), h00Φ, rfl⟩, h2Ω0,
    h02_notΦ, hno_lmfcq02, hno_opt⟩

/-- Sharpness witness (iii): a smooth (`C^∞`, realized by affine functions) coupled bilevel
program on `ℝ × ℝ` with nonempty compact `Φ`, `I = Φ`, and constant (hence globally lower
hemicontinuous) reaction mapping `Ψ(x) = [0, 1]`, whose pessimistic feasible set `I^p` is
empty. -/
theorem exists_pessimistic_empty_coupled :
    ∃ P : BilevelProgram ℝ ℝ (Fin 3) (Fin 2),
      ContDiff ℝ ∞ (Function.uncurry P.upperObj) ∧
      ContDiff ℝ ∞ (Function.uncurry P.lowerObj) ∧
      (∀ p, ContDiff ℝ ∞ (Function.uncurry (P.upperCon p))) ∧
      (∀ q, ContDiff ℝ ∞ (Function.uncurry (P.lowerCon q))) ∧
      ¬ P.IsUncoupled ∧ P.constraintSet.Nonempty ∧ IsCompact P.constraintSet ∧
      P.inducibleRegion = P.constraintSet ∧ (∀ x : ℝ, P.reactionSet x = Icc (0 : ℝ) 1) ∧
      LowerHemicontinuous P.reactionSet ∧ P.pessimisticSet = ∅ := by
  let P : BilevelProgram ℝ ℝ (Fin 3) (Fin 2) :=
    { upperObj := fun x y ↦ x + y, lowerObj := fun _ _ ↦ 0
      upperCon := fun p x y ↦ match p with | 0 => -x | 1 => x - 1 | 2 => y - 1 / 2
      lowerCon := fun q _ y ↦ match q with | 0 => -y | 1 => y - 1 }
  have hF_smooth : ContDiff ℝ ∞ (Function.uncurry P.upperObj) := by
    dsimp [P, Function.uncurry]; fun_prop
  have hf_smooth : ContDiff ℝ ∞ (Function.uncurry P.lowerObj) := by
    dsimp [P, Function.uncurry]; fun_prop
  have hG_smooth : ∀ p, ContDiff ℝ ∞ (Function.uncurry (P.upperCon p)) := fun p ↦ by
    fin_cases p <;> dsimp [P, Function.uncurry] <;> fun_prop
  have hg_smooth : ∀ q, ContDiff ℝ ∞ (Function.uncurry (P.lowerCon q)) := fun q ↦ by
    fin_cases q <;> dsimp [P, Function.uncurry] <;> fun_prop
  have hcoupled : ¬ P.IsUncoupled := fun h ↦ by
    have h2 := (P.isUncoupled_iff).mp h 2 0 0 1; dsimp [P] at h2; norm_num at h2
  have hΦ_eq : P.constraintSet = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2) := by
    ext ⟨x, y⟩; rw [P.mem_constraintSet_iff]
    refine ⟨fun ⟨hG, hg⟩ ↦ ?_, fun ⟨⟨hx0, hx1⟩, ⟨hy0, hy_half⟩⟩ ↦
      ⟨fun p ↦ by fin_cases p <;> dsimp [P] <;> linarith,
        fun q ↦ by fin_cases q <;> dsimp [P] <;> linarith⟩⟩
    have h0 := hG 0; have h1 := hG 1; have h2 := hG 2; have h3 := hg 0
    exact ⟨⟨by dsimp [P] at h0; linarith, by dsimp [P] at h1; linarith⟩,
      ⟨by dsimp [P] at h3; linarith, by dsimp [P] at h2; linarith⟩⟩
  have hΨ_eq : ∀ x : ℝ, P.reactionSet x = Icc (0 : ℝ) 1 := fun x ↦ by
    ext y; rw [P.mem_reactionSet_iff, P.mem_lowerFeasibleSet_iff]
    refine ⟨fun ⟨hy, _⟩ ↦ ?_, fun ⟨hy0, hy1⟩ ↦
      ⟨fun q ↦ by fin_cases q <;> dsimp [P] <;> linarith, fun _ _ ↦ le_rfl⟩⟩
    have h0 := hy 0; have h1 := hy 1
    exact ⟨by dsimp [P] at h0; linarith, by dsimp [P] at h1; linarith⟩
  have hI_eq : P.inducibleRegion = P.constraintSet := by
    ext ⟨x, y⟩; rw [P.mem_inducibleRegion_iff, hΨ_eq, hΦ_eq]
    exact ⟨fun h ↦ h.1, fun ⟨hx, hy0, hy_half⟩ ↦ ⟨⟨hx, hy0, hy_half⟩, hy0, by linarith⟩⟩
  have hΨ_lhc : LowerHemicontinuous P.reactionSet :=
    lowerHemicontinuous_iff.mpr fun _ ↦ lowerHemicontinuousAt_iff.mpr fun _ _ hne ↦
      Filter.Eventually.of_forall fun _ ↦ by simpa [hΨ_eq] using hne
  have hIp_empty : P.pessimisticSet = ∅ := by
    ext ⟨x, y⟩; simp only [P.mem_pessimisticSet_iff, P.mem_pessimisticChoice_iff, hΦ_eq, hΨ_eq,
      mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, _, hy_half⟩, _, hmax⟩
    linarith [show x + 1 ≤ x + y from hmax 1 ⟨by norm_num, le_rfl⟩]
  exact ⟨P, hF_smooth, hf_smooth, hG_smooth, hg_smooth, hcoupled,
    by rw [hΦ_eq]; exact ⟨(0, 0), ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩,
    by rw [hΦ_eq]; exact isCompact_Icc.prod isCompact_Icc, hI_eq, hΨ_eq, hΨ_lhc, hIp_empty⟩

/-- Sharpness witness (iv): a smooth (`C^∞`, realized by polynomials) coupled bilevel program on
`ℝ × ℝ` with `Φ = [0, 1]^2`, globally lower hemicontinuous `Ψ`, and nonempty
`I^p = (0, 1] × {1}`, for which `Ψ(0) = ∅` and no pessimistic bilevel optimum exists. -/
theorem exists_pessimistic_failure_empty_reaction :
    ∃ P : BilevelProgram ℝ ℝ (Fin 3) (Fin 2),
      ContDiff ℝ ∞ (Function.uncurry P.upperObj) ∧
      ContDiff ℝ ∞ (Function.uncurry P.lowerObj) ∧
      (∀ p, ContDiff ℝ ∞ (Function.uncurry (P.upperCon p))) ∧
      (∀ q, ContDiff ℝ ∞ (Function.uncurry (P.lowerCon q))) ∧
      ¬ P.IsUncoupled ∧ P.constraintSet = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      LowerHemicontinuous P.reactionSet ∧ P.reactionSet 0 = ∅ ∧
      P.pessimisticSet = Ioc (0 : ℝ) 1 ×ˢ {(1 : ℝ)} ∧
      ¬ ∃ z : ℝ × ℝ, P.IsPessimisticOptimum z := by
  let P : BilevelProgram ℝ ℝ (Fin 3) (Fin 2) :=
    { upperObj := fun x _ ↦ x, lowerObj := fun _ y ↦ -y
      upperCon := fun p x y ↦ match p with | 0 => -x | 1 => x - 1 | 2 => y - 1
      lowerCon := fun q x y ↦ match q with | 0 => -y | 1 => x * (y - 1) }
  have hF_smooth : ContDiff ℝ ∞ (Function.uncurry P.upperObj) := by
    dsimp [P, Function.uncurry]; fun_prop
  have hf_smooth : ContDiff ℝ ∞ (Function.uncurry P.lowerObj) := by
    dsimp [P, Function.uncurry]; fun_prop
  have hG_smooth : ∀ p, ContDiff ℝ ∞ (Function.uncurry (P.upperCon p)) := fun p ↦ by
    fin_cases p <;> dsimp [P, Function.uncurry] <;> fun_prop
  have hg_smooth : ∀ q, ContDiff ℝ ∞ (Function.uncurry (P.lowerCon q)) := fun q ↦ by
    fin_cases q <;> dsimp [P, Function.uncurry] <;> fun_prop
  have hcoupled : ¬ P.IsUncoupled := fun h ↦ by
    have h2 := (P.isUncoupled_iff).mp h 2 0 0 1; dsimp [P] at h2; norm_num at h2
  have hΦ_eq : P.constraintSet = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    ext ⟨x, y⟩; rw [P.mem_constraintSet_iff]
    refine ⟨fun ⟨hG, hg⟩ ↦ ?_, fun ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ ↦
      ⟨fun p ↦ by fin_cases p <;> dsimp [P] <;> linarith, fun q ↦ ?_⟩⟩
    · have h0 := hG 0; have h1 := hG 1; have h2 := hG 2; have h3 := hg 0
      exact ⟨⟨by dsimp [P] at h0; linarith, by dsimp [P] at h1; linarith⟩,
        ⟨by dsimp [P] at h3; linarith, by dsimp [P] at h2; linarith⟩⟩
    · fin_cases q <;> dsimp [P]
      · linarith
      · exact mul_nonpos_of_nonneg_of_nonpos hx0 (by linarith)
  have hΨ_pos : ∀ {x : ℝ}, 0 < x → P.reactionSet x = {(1 : ℝ)} := by
    intro x hx; ext y; rw [P.mem_reactionSet_iff, P.mem_lowerFeasibleSet_iff, mem_singleton_iff]
    refine ⟨fun ⟨hy, hmin⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hy_le1 : y ≤ 1 := by have h1 := hy 1; dsimp [P] at h1; nlinarith
      have h1_mem : (1 : ℝ) ∈ P.lowerFeasibleSet x :=
        (P.mem_lowerFeasibleSet_iff).mpr fun q ↦ by fin_cases q <;> dsimp [P] <;> linarith
      linarith [show -y ≤ -(1 : ℝ) from hmin 1 h1_mem]
    · subst h; refine ⟨fun q ↦ by fin_cases q <;> dsimp [P] <;> linarith, fun z hz ↦ ?_⟩
      have hz1 := ((P.mem_lowerFeasibleSet_iff).mp hz) 1
      dsimp [P] at hz1; change -(1 : ℝ) ≤ -z; nlinarith
  have hΨ_nonpos : ∀ {x : ℝ}, x ≤ 0 → P.reactionSet x = ∅ := by
    intro x hx; ext y; simp only [P.mem_reactionSet_iff, mem_empty_iff_false, iff_false]
    rintro ⟨_, hmin⟩; let z : ℝ := max y 1 + 1
    have hzΩ : z ∈ P.lowerFeasibleSet x := (P.mem_lowerFeasibleSet_iff).mpr fun q ↦ by
      fin_cases q <;> dsimp [P, z]
      · linarith [le_max_right y 1]
      · exact mul_nonpos_of_nonpos_of_nonneg hx (by linarith [le_max_right y 1])
    linarith [show -y ≤ -z from hmin z hzΩ, show y < z by dsimp [z]; linarith [le_max_left y 1]]
  have hΨ_lhc : LowerHemicontinuous P.reactionSet := by
    rw [lowerHemicontinuous_iff]; intro x₀; rw [lowerHemicontinuousAt_iff]; intro W _ hne
    by_cases hx₀ : x₀ ≤ 0
    · rw [hΨ_nonpos hx₀, empty_inter] at hne; exact False.elim (not_nonempty_empty hne)
    · push Not at hx₀; rw [hΨ_pos hx₀] at hne; rcases hne with ⟨y, rfl, h1W⟩
      filter_upwards [isOpen_Ioi.mem_nhds hx₀] with x' hx'; rw [hΨ_pos hx']; exact ⟨1, rfl, h1W⟩
  have hIp_eq : P.pessimisticSet = Ioc (0 : ℝ) 1 ×ˢ {(1 : ℝ)} := by
    ext ⟨x, y⟩; rw [P.mem_pessimisticSet_iff, P.mem_pessimisticChoice_iff, hΦ_eq]
    refine ⟨fun ⟨⟨⟨hx0, hx1⟩, _⟩, hyΨ, _⟩ ↦ ?_, fun ⟨⟨hx_pos, hx1⟩, hy1⟩ ↦ ?_⟩
    · have hx_pos : 0 < x := by
        by_contra hle; push Not at hle; rw [hΨ_nonpos hle] at hyΨ; exact hyΨ
      rw [hΨ_pos hx_pos, mem_singleton_iff] at hyΨ; exact ⟨⟨hx_pos, hx1⟩, hyΨ⟩
    · rw [mem_singleton_iff] at hy1; subst hy1
      exact ⟨⟨⟨hx_pos.le, hx1⟩, ⟨by norm_num, le_rfl⟩⟩, by rw [hΨ_pos hx_pos]; rfl,
        fun _ _ ↦ le_rfl⟩
  have hno_opt : ¬ ∃ z : ℝ × ℝ, P.IsPessimisticOptimum z := by
    rintro ⟨⟨x₀, y₀⟩, hopt⟩; rw [P.isPessimisticOptimum_iff, hIp_eq] at hopt
    rcases hopt with ⟨⟨⟨hx₀_pos, hx₀_le1⟩, _⟩, hmin⟩
    have hle := hmin (x₀ / 2, 1) ⟨⟨by linarith, by linarith⟩, rfl⟩
    dsimp [P] at hle; linarith
  exact ⟨P, hF_smooth, hf_smooth, hG_smooth, hg_smooth, hcoupled, hΦ_eq, hΨ_lhc,
    hΨ_nonpos le_rfl, hIp_eq, hno_opt⟩

end SharpnessWitnesses

end

end Optimization.Bilevel
