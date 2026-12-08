/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Normed.BanachLattice.Operators.Defs
public import PaperLib.Analysis.Normed.BanachLattice.BandProjection

import PaperLib.Analysis.Normed.BanachLattice.Operators.PhillipsLemma
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Dual Carrier Projections, Weakly Null Disjoint Sequences, and Dual/Primal Disjointification

This module develops Zaanen's dual carrier functional, establishes the primal and dual
disjointification extraction lemmas, characterizes dual order continuity via weakly null bounded
disjoint sequences, and proves weak nullness of disjoint sequences in solid hulls of relatively
weakly compact sets, all proved under standard Lean axioms (`lem:blo-disj-carrier-proj`,
`thm:blo-disj-dual-oc-kb`, `thm:blo-disj-weak-compact-solid`, `thm:blo-disj-extraction` (i)–(ii)):

1. **Zaanen's dual carrier functional**
   (`PaperLib.OrderedDual.carrierProj`, `lem:blo-disj-carrier-proj`):
   - Totalized via `u⁺` and `f⁺` as `⨆ n : ℕ, f⁺ (x ⊓ n • u⁺)` on `x ≥ 0`, extending to a
     positive continuous linear functional `PaperLib.OrderedDual.carrierProj u f : OrderedDual E`
     (`PaperLib.OrderedDual.carrierProj_apply`) with `0 ≤ carrierProj u f ≤ f⁺`,
     `‖carrierProj u f‖ ≤ ‖f‖`, agreement on `[0, u]` when `0 ≤ f`, vanishing when `|x| ⊓ u = 0`,
     `carrierProj u f ⊓ (f - carrierProj u f) = 0`, and `carrierProj u f ⊓ carrierProj v g = 0`
     when `u ⊓ v = 0`.
2. **Primal and dual disjointification (`thm:blo-disj-extraction` (i)–(ii))**:
   - Geometric tail-series construction extracting pairwise disjoint positive elements in
     `solidHull A`
     (`PaperLib.BanachLattice`
     `.exists_subseq_isDisjointSeq_nonneg_mem_solidHull_of_isWeakStarNullSeq`),
     full signed-functional extraction via Riesz–Kantorovich
     (`PaperLib.BanachLattice.exists_subseq_isDisjointSeq_mem_solidHull_of_abs_isWeakStarNullSeq`),
     and disjoint positive functionals `0 ≤ g_k ≤ f_{n_k}` witnessing failure of uniform weak*
     convergence.
3. **Dual order continuity, dual KB-spaces, and weakly null disjoint sequences**
   (`thm:blo-disj-dual-oc-kb`):
   - `PaperLib.OrderedDual.instIsMonotonicallyComplete`,
     `PaperLib.BanachLattice.hasOrderContinuousNorm_orderedDual_iff_isKBSpace`,
     `PaperLib.BanachLattice`
     `.tendsto_toWeakSpace_of_isDisjointSeq_of_hasOrderContinuousNorm_orderedDual`,
     `PaperLib.BanachLattice`
     `.hasOrderContinuousNorm_orderedDual_iff_forall_isDisjointSeq_tendsto_toWeakSpace`,
     `PaperLib.BanachLattice.isKBSpace_orderedDual_iff_forall_isDisjointSeq_tendsto_toWeakSpace`.
4. **Disjoint sequences in solid hulls of weakly compact sets & positive Schur property**
   (`thm:blo-disj-weak-compact-solid`):
   - `PaperLib.BanachLattice.tendsto_toWeakSpace_abs_of_isDisjointSeq_mem_solidHull`,
     `PaperLib.BanachLattice.tendsto_toWeakSpace_of_isDisjointSeq_mem_solidHull`,
     `PaperLib.BanachLattice.tendsto_toWeakSpace_abs_of_isDisjointSeq_tendsto_toWeakSpace`,
     `PaperLib.BanachLattice.tendsto_toWeakSpace_of_isDisjointSeq_tendsto_toWeakSpace`,
     `PaperLib.BanachLattice`
     `.tendsto_zero_of_isDisjointSeq_tendsto_toWeakSpace_of_hasPositiveSchurProperty`,
     `PaperLib.BanachLattice.hasOrderContinuousNorm_of_hasPositiveSchurProperty`.

## Main declarations

- `PaperLib.OrderedDual.carrierProj`, `PaperLib.OrderedDual.carrierProj_apply`,
  `PaperLib.OrderedDual.carrierProj_apply_of_nonneg`,
  `PaperLib.OrderedDual.carrierProj_nonneg`, `PaperLib.OrderedDual.carrierProj_le_posPart`,
  `PaperLib.OrderedDual.carrierProj_le_self`, `PaperLib.OrderedDual.norm_carrierProj_le`,
  `PaperLib.OrderedDual.carrierProj_apply_of_mem_Icc`,
  `PaperLib.OrderedDual.carrierProj_apply_eq_zero_of_inf_eq_zero`,
  `PaperLib.OrderedDual.carrierProj_inf_sub_self`,
  `PaperLib.OrderedDual.carrierProj_inf_carrierProj_of_inf_eq_zero`
- `PaperLib.OrderedDual.instIsMonotonicallyComplete`,
  `PaperLib.BanachLattice.hasOrderContinuousNorm_orderedDual_iff_isKBSpace`,
  `PaperLib.BanachLattice`
  `.tendsto_toWeakSpace_of_isDisjointSeq_of_hasOrderContinuousNorm_orderedDual`,
  `PaperLib.BanachLattice`
  `.hasOrderContinuousNorm_orderedDual_iff_forall_isDisjointSeq_tendsto_toWeakSpace`,
  `PaperLib.BanachLattice.isKBSpace_orderedDual_iff_forall_isDisjointSeq_tendsto_toWeakSpace`
- `PaperLib.BanachLattice.tendsto_toWeakSpace_abs_of_isDisjointSeq_mem_solidHull`,
  `PaperLib.BanachLattice.tendsto_toWeakSpace_of_isDisjointSeq_mem_solidHull`,
  `PaperLib.BanachLattice.tendsto_toWeakSpace_abs_of_isDisjointSeq_tendsto_toWeakSpace`,
  `PaperLib.BanachLattice.tendsto_toWeakSpace_of_isDisjointSeq_tendsto_toWeakSpace`,
  `PaperLib.BanachLattice`
  `.tendsto_zero_of_isDisjointSeq_tendsto_toWeakSpace_of_hasPositiveSchurProperty`,
  `PaperLib.BanachLattice.hasOrderContinuousNorm_of_hasPositiveSchurProperty`
- `PaperLib.BanachLattice.exists_subseq_isDisjointSeq_nonneg_mem_solidHull_of_isWeakStarNullSeq`,
  `PaperLib.BanachLattice.exists_subseq_isDisjointSeq_mem_solidHull_of_abs_isWeakStarNullSeq`,
  `PaperLib.BanachLattice.exists_subseq_isDisjointSeq_nonneg_mem_closedBall_of_not_tendsto_zero`,
  `PaperLib.BanachLattice.exists_subseq_isDisjointSeq_le_of_not_tendsto_zero`
-/

public section

open Bornology Filter Metric Set Topology
open scoped Pointwise

namespace PaperLib

/-! ### 1. Zaanen's Dual Carrier Functional (`lem:blo-disj-carrier-proj`) -/

section ConeLinearHelper

private def extendConeLinear {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] (σ : E → ℝ)
    (hadd : ∀ ⦃u v : E⦄, 0 ≤ u → 0 ≤ v → σ (u + v) = σ u + σ v)
    (hsmul : ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ⦃u : E⦄, 0 ≤ u → σ (c • u) = c * σ u) : E →ₗ[ℝ] ℝ where
  toFun x := σ x⁺ - σ x⁻
  map_add' x y := by
    have h : (x + y)⁺ + (x⁻ + y⁻) = (x⁺ + y⁺) + (x + y)⁻ :=
      sub_eq_sub_iff_add_eq_add.mp <| by
        rw [posPart_sub_negPart]
        conv_lhs => rw [← posPart_sub_negPart x, ← posPart_sub_negPart y]
        abel
    have hσ := congrArg σ h
    rw [hadd (posPart_nonneg _) (add_nonneg (negPart_nonneg x) (negPart_nonneg y)),
      hadd (negPart_nonneg x) (negPart_nonneg y),
      hadd (add_nonneg (posPart_nonneg x) (posPart_nonneg y)) (negPart_nonneg _),
      hadd (posPart_nonneg x) (posPart_nonneg y)] at hσ
    linarith
  map_smul' c x := by
    have hpos {a : ℝ} (ha : 0 ≤ a) (z : E) : (a • z)⁺ = a • z⁺ := by
      rcases ha.eq_or_lt with rfl | hapos
      · simp
      · simpa only [posPart_def, OrderIso.smulRight_apply, smul_zero] using
          ((OrderIso.smulRight (β := E) hapos).map_sup z 0).symm
    have hneg {a : ℝ} (ha : 0 ≤ a) (z : E) : (a • z)⁻ = a • z⁻ := by
      rw [← posPart_neg, ← smul_neg, hpos ha, posPart_neg]
    simp only [RingHom.id_apply, smul_eq_mul]
    rcases le_total 0 c with hc | hc
    · rw [hpos hc, hneg hc, hsmul hc (posPart_nonneg x), hsmul hc (negPart_nonneg x), mul_sub]
    · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
      rw [show c • x = (-c) • (-x) by simp, hpos hnc, hneg hnc, posPart_neg, negPart_neg,
        hsmul hnc (negPart_nonneg x), hsmul hnc (posPart_nonneg x)]
      ring

end ConeLinearHelper

namespace OrderedDual

open _root_.OrderedDual

section CarrierProj

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

/-- Cone-level Zaanen carrier functional `(u, f, x) ↦ ⨆ n : ℕ, f⁺ (x ⊓ n • u⁺)`. -/
private noncomputable def carrierProjCone (u : E) (f : OrderedDual E) (x : E) : ℝ :=
  ⨆ n : ℕ, ofOrderedDual f⁺ (x ⊓ n • u⁺)

private lemma monotone_carrierProjSeq (u : E) (f : OrderedDual E) (x : E) :
    Monotone (fun n : ℕ ↦ ofOrderedDual f⁺ (x ⊓ n • u⁺)) := fun m n hmn ↦ by
  have hle : x ⊓ m • u⁺ ≤ x ⊓ n • u⁺ :=
    inf_le_inf_left x (nsmul_le_nsmul_left (posPart_nonneg u) hmn)
  have hpos := nonneg_iff.mp (posPart_nonneg f) _ (sub_nonneg.mpr hle)
  rw [map_sub] at hpos; linarith

private lemma bddAbove_carrierProjSeq (u : E) (f : OrderedDual E) (x : E) :
    BddAbove (range fun n : ℕ ↦ ofOrderedDual f⁺ (x ⊓ n • u⁺)) := by
  refine ⟨ofOrderedDual f⁺ x, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hpos := nonneg_iff.mp (posPart_nonneg f) _ (sub_nonneg.mpr (inf_le_left : x ⊓ n • u⁺ ≤ x))
  rw [map_sub] at hpos; linarith

private lemma tendsto_carrierProjCone (u : E) (f : OrderedDual E) (x : E) :
    Tendsto (fun n : ℕ ↦ ofOrderedDual f⁺ (x ⊓ n • u⁺)) atTop (𝓝 (carrierProjCone u f x)) :=
  tendsto_atTop_ciSup (monotone_carrierProjSeq u f x) (bddAbove_carrierProjSeq u f x)

private lemma carrierProjCone_zero (u : E) (f : OrderedDual E) :
    carrierProjCone u f 0 = 0 := by
  unfold carrierProjCone
  have h0 (n : ℕ) : (0 : E) ⊓ n • u⁺ = 0 := inf_eq_left.mpr (nsmul_nonneg (posPart_nonneg u) n)
  simp [h0]

private lemma carrierProjCone_nonneg (u : E) (f : OrderedDual E) {x : E} (hx : 0 ≤ x) :
    0 ≤ carrierProjCone u f x :=
  ge_of_tendsto' (tendsto_carrierProjCone u f x) fun n ↦
    nonneg_iff.mp (posPart_nonneg f) _ (le_inf hx (nsmul_nonneg (posPart_nonneg u) n))

private lemma carrierProjCone_le (u : E) (f : OrderedDual E) (x : E) :
    carrierProjCone u f x ≤ ofOrderedDual f⁺ x :=
  le_of_tendsto' (tendsto_carrierProjCone u f x) fun n ↦ by
    have hpos := nonneg_iff.mp (posPart_nonneg f) _ (sub_nonneg.mpr (inf_le_left : x ⊓ n • u⁺ ≤ x))
    rw [map_sub] at hpos; linarith

private lemma carrierProjCone_add (u : E) (f : OrderedDual E) {x y : E} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    carrierProjCone u f (x + y) = carrierProjCone u f x + carrierProjCone u f y := by
  have hxy := tendsto_carrierProjCone u f (x + y)
  have hx_lim := tendsto_carrierProjCone u f x
  have hy_lim := tendsto_carrierProjCone u f y
  refine le_antisymm ?_ ?_
  · refine le_of_tendsto_of_tendsto hxy (hx_lim.add hy_lim) (Eventually.of_forall fun n ↦ ?_)
    have hle := _root_.BanachLattice.add_inf_le_add_inf hx hy (nsmul_nonneg (posPart_nonneg u) n)
    have hpos := nonneg_iff.mp (posPart_nonneg f) _ (sub_nonneg.mpr hle)
    rw [map_sub, map_add] at hpos; linarith
  · refine le_of_tendsto_of_tendsto (hx_lim.add hy_lim)
      (hxy.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2)))
      (Eventually.of_forall fun n ↦ ?_)
    have hle : x ⊓ n • u⁺ + y ⊓ n • u⁺ ≤ (x + y) ⊓ (2 * n) • u⁺ :=
      le_inf (add_le_add inf_le_left inf_le_left)
        ((add_le_add inf_le_right inf_le_right).trans_eq (by rw [two_mul, add_nsmul]))
    have hpos := nonneg_iff.mp (posPart_nonneg f) _ (sub_nonneg.mpr hle)
    rw [map_sub, map_add] at hpos
    change ofOrderedDual f⁺ (x ⊓ n • u⁺) + ofOrderedDual f⁺ (y ⊓ n • u⁺) ≤
      ofOrderedDual f⁺ ((x + y) ⊓ (2 * n) • u⁺)
    linarith

private lemma carrierProjCone_smul_nonneg (u : E) (f : OrderedDual E) {c : ℝ} (hc : 0 ≤ c)
    {x : E} (hx : 0 ≤ x) :
    carrierProjCone u f (c • x) = c * carrierProjCone u f x := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [zero_smul, zero_mul, carrierProjCone_zero]
  · have hstep {a : ℝ} (ha : 0 < a) {y : E} (hy : 0 ≤ y) :
        carrierProjCone u f (a • y) ≤ a * carrierProjCone u f y := by
      refine ciSup_le fun n ↦ ?_
      obtain ⟨m, hm⟩ := exists_nat_ge ((n : ℝ) / a)
      have hmn : (n : ℝ) ≤ a * (m : ℝ) := ((div_le_iff₀ ha).mp hm).trans_eq (mul_comm _ _)
      have hscale : a • (y ⊓ m • u⁺) = a • y ⊓ (a * (m : ℝ)) • u⁺ := by
        have hmap := (OrderIso.smulRight (β := E) ha).map_inf y (m • u⁺)
        simpa only [OrderIso.smulRight_apply, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul] using hmap
      have hle : a • y ⊓ n • u⁺ ≤ a • (y ⊓ m • u⁺) := by
        rw [hscale]
        refine inf_le_inf_left _ ?_
        rw [← Nat.cast_smul_eq_nsmul ℝ]
        exact smul_le_smul_of_nonneg_right hmn (posPart_nonneg u)
      have h1 : ofOrderedDual f⁺ (a • y ⊓ n • u⁺) ≤ a * ofOrderedDual f⁺ (y ⊓ m • u⁺) := by
        have hp := nonneg_iff.mp (posPart_nonneg f) _ (sub_nonneg.mpr hle)
        rw [map_sub, map_smul, smul_eq_mul] at hp; linarith
      have h2 : ofOrderedDual f⁺ (y ⊓ m • u⁺) ≤ carrierProjCone u f y :=
        le_ciSup (bddAbove_carrierProjSeq u f y) m
      nlinarith [hy]
    refine le_antisymm (hstep hc_pos hx) ?_
    have hinv := hstep (inv_pos.mpr hc_pos) (smul_nonneg hc_pos.le hx)
    rw [inv_smul_smul₀ hc_pos.ne'] at hinv
    exact (le_inv_mul_iff₀ hc_pos).mp hinv

private lemma carrierProjCone_norm_bound (u : E) (f : OrderedDual E) (x : E) :
    ‖extendConeLinear (carrierProjCone u f)
      (fun _ _ ha hb ↦ carrierProjCone_add u f ha hb)
      (fun _ hc _ ha ↦ carrierProjCone_smul_nonneg u f hc ha) x‖ ≤ ‖f‖ * ‖x‖ := by
  change |carrierProjCone u f x⁺ - carrierProjCone u f x⁻| ≤ ‖f‖ * ‖x‖
  have hp0 := carrierProjCone_nonneg u f (posPart_nonneg x)
  have hn0 := carrierProjCone_nonneg u f (negPart_nonneg x)
  have h1 : |carrierProjCone u f x⁺ - carrierProjCone u f x⁻| ≤
      carrierProjCone u f x⁺ + carrierProjCone u f x⁻ :=
    (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hp0, abs_of_nonneg hn0])
  have h2 : carrierProjCone u f x⁺ + carrierProjCone u f x⁻ = carrierProjCone u f |x| := by
    rw [← carrierProjCone_add u f (posPart_nonneg x) (negPart_nonneg x), posPart_add_negPart]
  have h3 : carrierProjCone u f |x| ≤ ofOrderedDual |f| |x| := by
    have hpos : f⁺ ≤ |f| := sup_le (le_abs_self f) (abs_nonneg f)
    have hle := hpos |x| (abs_nonneg x)
    exact (carrierProjCone_le u f |x|).trans hle
  have h4 : ofOrderedDual |f| |x| ≤ ‖f‖ * ‖x‖ := by
    calc ofOrderedDual |f| |x| ≤ ‖|f|‖ * ‖|x|‖ :=
          (le_abs_self _).trans ((ofOrderedDual |f|).le_opNorm |x|)
      _ = ‖f‖ * ‖x‖ := by rw [norm_abs_eq_norm, norm_abs_eq_norm]
  linarith

/-- **Zaanen's dual carrier functional** `carrierProj u f : OrderedDual E`, defined on `x ≥ 0` by
`⨆ n : ℕ, f⁺ (x ⊓ n • u⁺)` and extended linearly to `E`. -/
noncomputable def carrierProj (u : E) (f : OrderedDual E) : OrderedDual E :=
  toOrderedDual <| LinearMap.mkContinuous
    (extendConeLinear (carrierProjCone u f)
      (fun _ _ ha hb ↦ carrierProjCone_add u f ha hb)
      (fun _ hc _ ha ↦ carrierProjCone_smul_nonneg u f hc ha))
    ‖f‖ (carrierProjCone_norm_bound u f)

private lemma ofOrderedDual_carrierProj_apply (u : E) (f : OrderedDual E) (x : E) :
    ofOrderedDual (carrierProj u f) x = carrierProjCone u f x⁺ - carrierProjCone u f x⁻ :=
  rfl

/-- Cone supremum formula for `carrierProj u f` on nonnegative vectors `0 ≤ x`. -/
theorem carrierProj_apply_of_nonneg (u : E) (f : OrderedDual E) {x : E} (hx : 0 ≤ x) :
    ofOrderedDual (carrierProj u f) x = ⨆ n : ℕ, ofOrderedDual f⁺ (x ⊓ n • u⁺) := by
  rw [ofOrderedDual_carrierProj_apply, posPart_eq_self.mpr hx, negPart_eq_zero.mpr hx,
    carrierProjCone_zero, sub_zero]
  rfl

/-- Evaluation formula for `carrierProj u f` at arbitrary `x : E`. -/
theorem carrierProj_apply (u : E) (f : OrderedDual E) (x : E) :
    ofOrderedDual (carrierProj u f) x =
      (⨆ n : ℕ, ofOrderedDual f⁺ (x⁺ ⊓ n • u⁺)) -
        (⨆ n : ℕ, ofOrderedDual f⁺ (x⁻ ⊓ n • u⁺)) := by
  conv_lhs => rw [← posPart_sub_negPart x, map_sub]
  rw [carrierProj_apply_of_nonneg u f (posPart_nonneg x),
    carrierProj_apply_of_nonneg u f (negPart_nonneg x)]

/-- `0 ≤ carrierProj u f`. -/
theorem carrierProj_nonneg (u : E) (f : OrderedDual E) : 0 ≤ carrierProj u f :=
  nonneg_iff.mpr fun x hx ↦ by
    rw [ofOrderedDual_carrierProj_apply, posPart_eq_self.mpr hx, negPart_eq_zero.mpr hx,
      carrierProjCone_zero, sub_zero]
    exact carrierProjCone_nonneg u f hx

/-- `carrierProj u f ≤ f⁺`. -/
theorem carrierProj_le_posPart (u : E) (f : OrderedDual E) : carrierProj u f ≤ f⁺ :=
  fun x hx ↦ by
    rw [ofOrderedDual_carrierProj_apply, posPart_eq_self.mpr hx, negPart_eq_zero.mpr hx,
      carrierProjCone_zero, sub_zero]
    exact carrierProjCone_le u f x

/-- If `0 ≤ f`, then `carrierProj u f ≤ f`. -/
theorem carrierProj_le_self (u : E) {f : OrderedDual E} (hf : 0 ≤ f) :
    carrierProj u f ≤ f :=
  (carrierProj_le_posPart u f).trans_eq (posPart_eq_self.mpr hf)

/-- Norm contraction `‖carrierProj u f‖ ≤ ‖f‖`. -/
theorem norm_carrierProj_le (u : E) (f : OrderedDual E) : ‖carrierProj u f‖ ≤ ‖f‖ := by
  rw [← norm_ofOrderedDual]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x ↦ ?_
  rw [Real.norm_eq_abs, ofOrderedDual_carrierProj_apply]
  exact carrierProjCone_norm_bound u f x

/-- On `x ∈ [0, u]`, `carrierProj u f x = f x` whenever `0 ≤ f`. -/
theorem carrierProj_apply_of_mem_Icc {u : E} (hu : 0 ≤ u) {f : OrderedDual E} (hf : 0 ≤ f)
    {x : E} (hx0 : 0 ≤ x) (hxu : x ≤ u) :
    ofOrderedDual (carrierProj u f) x = ofOrderedDual f x := by
  rw [carrierProj_apply_of_nonneg u f hx0, posPart_eq_self.mpr hf]
  refine le_antisymm (ciSup_le fun n ↦ ?_) ?_
  · have hp := nonneg_iff.mp hf _ (sub_nonneg.mpr (inf_le_left : x ⊓ n • u⁺ ≤ x))
    rw [map_sub] at hp; linarith
  · have hbdd : BddAbove (range fun n : ℕ ↦ ofOrderedDual f (x ⊓ n • u⁺)) := by
      simpa only [posPart_eq_self.mpr hf] using bddAbove_carrierProjSeq u f x
    refine le_ciSup_of_le hbdd 1 ?_
    rw [one_smul, posPart_eq_self.mpr hu, inf_eq_left.mpr hxu]

/-- Vanishing on disjoint vectors: if `|x| ⊓ u = 0` with `0 ≤ u`, then `carrierProj u f x = 0`. -/
theorem carrierProj_apply_eq_zero_of_inf_eq_zero {u : E} (hu : 0 ≤ u) (f : OrderedDual E)
    {x : E} (hdisj : |x| ⊓ u = 0) : ofOrderedDual (carrierProj u f) x = 0 := by
  have hnonneg_zero {y : E} (hy0 : 0 ≤ y) (hyu : y ⊓ u = 0) :
      ofOrderedDual (carrierProj u f) y = 0 := by
    rw [carrierProj_apply_of_nonneg u f hy0]
    have hterm (n : ℕ) : y ⊓ n • u⁺ = 0 := by
      rw [posPart_eq_self.mpr hu]
      exact _root_.BanachLattice.inf_nsmul_eq_zero hy0 hu hyu n
    simp [hterm]
  have hp : x⁺ ⊓ u = 0 := le_antisymm
    ((inf_le_inf_right u (sup_le (le_abs_self x) (abs_nonneg x))).trans_eq hdisj)
    (le_inf (posPart_nonneg x) hu)
  have hn : x⁻ ⊓ u = 0 := le_antisymm
    ((inf_le_inf_right u (sup_le (neg_le_abs x) (abs_nonneg x))).trans_eq hdisj)
    (le_inf (negPart_nonneg x) hu)
  rw [← posPart_sub_negPart x, map_sub, hnonneg_zero (posPart_nonneg x) hp,
    hnonneg_zero (negPart_nonneg x) hn, sub_zero]

/-- Band-projection disjointness in `OrderedDual E`: when `0 ≤ f`,
`carrierProj u f ⊓ (f - carrierProj u f) = 0`. -/
theorem carrierProj_inf_sub_self (u : E) {f : OrderedDual E} (hf : 0 ≤ f) :
    carrierProj u f ⊓ (f - carrierProj u f) = 0 := by
  have hp0 : 0 ≤ carrierProj u f := carrierProj_nonneg u f
  have hq0 : 0 ≤ f - carrierProj u f := sub_nonneg.mpr (carrierProj_le_self u hf)
  refine le_antisymm (fun x hx ↦ ?_) (le_inf hp0 hq0)
  have hP_eq (n : ℕ) : ofOrderedDual (carrierProj u f) (x ⊓ n • u⁺) =
      ofOrderedDual f (x ⊓ n • u⁺) := by
    rw [carrierProj_apply_of_nonneg u f (le_inf hx (nsmul_nonneg (posPart_nonneg u) n)),
      posPart_eq_self.mpr hf]
    refine le_antisymm (ciSup_le fun m ↦ ?_) ?_
    · have hp := nonneg_iff.mp hf _ (sub_nonneg.mpr (inf_le_left : (x ⊓ n • u⁺) ⊓ m • u⁺ ≤ _))
      rw [map_sub] at hp; linarith
    · have hbdd : BddAbove (range fun m : ℕ ↦ ofOrderedDual f ((x ⊓ n • u⁺) ⊓ m • u⁺)) := by
        simpa only [posPart_eq_self.mpr hf] using bddAbove_carrierProjSeq u f (x ⊓ n • u⁺)
      refine le_ciSup_of_le hbdd n ?_
      rw [inf_eq_left.mpr inf_le_right]
  have hlim_zero : Tendsto (fun n : ℕ ↦ ofOrderedDual (f - carrierProj u f) (x ⊓ n • u⁺)) atTop
      (𝓝 0) :=
    tendsto_const_nhds.congr fun n ↦ by
      change 0 = ofOrderedDual f (x ⊓ n • u⁺) - ofOrderedDual (carrierProj u f) (x ⊓ n • u⁺)
      rw [hP_eq, sub_self]
  have h1 (n : ℕ) :
      ofOrderedDual (carrierProj u f ⊓ (f - carrierProj u f)) (x ⊓ n • u⁺) ≤
        ofOrderedDual (f - carrierProj u f) (x ⊓ n • u⁺) :=
    (inf_le_right : carrierProj u f ⊓ (f - carrierProj u f) ≤ f - carrierProj u f)
      (x ⊓ n • u⁺) (le_inf hx (nsmul_nonneg (posPart_nonneg u) n))
  have h2 (n : ℕ) :
      ofOrderedDual (carrierProj u f ⊓ (f - carrierProj u f)) (x - x ⊓ n • u⁺) ≤
        ofOrderedDual (carrierProj u f) (x - x ⊓ n • u⁺) :=
    (inf_le_left : carrierProj u f ⊓ (f - carrierProj u f) ≤ carrierProj u f)
      (x - x ⊓ n • u⁺) (sub_nonneg.mpr inf_le_left)
  have hP_diff_lim : Tendsto (fun n : ℕ ↦ ofOrderedDual (carrierProj u f) (x - x ⊓ n • u⁺)) atTop
      (𝓝 0) := by
    have h1' : Tendsto (fun n : ℕ ↦ ofOrderedDual f (x ⊓ n • u⁺)) atTop
        (𝓝 (ofOrderedDual (carrierProj u f) x)) := by
      have ht := tendsto_carrierProjCone u f x
      rw [posPart_eq_self.mpr hf] at ht
      have heq : ofOrderedDual (carrierProj u f) x = carrierProjCone u f x := by
        rw [ofOrderedDual_carrierProj_apply, posPart_eq_self.mpr hx, negPart_eq_zero.mpr hx,
          carrierProjCone_zero, sub_zero]
      rwa [← heq] at ht
    have hsub := tendsto_const_nhds (x := ofOrderedDual (carrierProj u f) x) |>.sub h1'
    rw [sub_self] at hsub
    exact hsub.congr fun n ↦ by rw [map_sub, hP_eq]
  have hsum := hlim_zero.add hP_diff_lim
  rw [add_zero] at hsum
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hsum (Eventually.of_forall fun n ↦ ?_)
  have hsplit : x = (x ⊓ n • u⁺) + (x - x ⊓ n • u⁺) := (add_sub_cancel _ x).symm
  conv_lhs => rw [hsplit, map_add]
  exact add_le_add (h1 n) (h2 n)

/-- Disjointness of carrier projections onto disjoint positive vectors: if `0 ≤ u, v` and
`u ⊓ v = 0`, then `carrierProj u f ⊓ carrierProj v g = 0`. -/
theorem carrierProj_inf_carrierProj_of_inf_eq_zero {u v : E} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u ⊓ v = 0) (f g : OrderedDual E) :
    carrierProj u f ⊓ carrierProj v g = 0 := by
  have hp0 := carrierProj_nonneg u f
  have hq0 := carrierProj_nonneg v g
  refine le_antisymm (fun x hx ↦ ?_) (le_inf hp0 hq0)
  let Φ : OrderedDual E := carrierProj u f ⊓ carrierProj v g
  have hΦ_u (n : ℕ) : ofOrderedDual Φ (x ⊓ n • u⁺) = 0 := by
    have h0 : 0 ≤ ofOrderedDual Φ (x ⊓ n • u⁺) :=
      nonneg_iff.mp (le_inf hp0 hq0) _ (le_inf hx (nsmul_nonneg (posPart_nonneg u) n))
    have hle : ofOrderedDual Φ (x ⊓ n • u⁺) ≤ ofOrderedDual (carrierProj v g) (x ⊓ n • u⁺) :=
      (inf_le_right : Φ ≤ carrierProj v g) _ (le_inf hx (nsmul_nonneg (posPart_nonneg u) n))
    have hdisj_v : |x ⊓ n • u⁺| ⊓ v = 0 := by
      rw [abs_of_nonneg (le_inf hx (nsmul_nonneg (posPart_nonneg u) n)), posPart_eq_self.mpr hu]
      refine le_antisymm ?_ (le_inf (le_inf hx (nsmul_nonneg hu n)) hv)
      calc (x ⊓ n • u) ⊓ v ≤ (n • u) ⊓ v := inf_le_inf_right v inf_le_right
        _ = v ⊓ n • u := inf_comm _ _
        _ = 0 := _root_.BanachLattice.inf_nsmul_eq_zero hv hu (by rw [inf_comm, huv]) n
    rw [carrierProj_apply_eq_zero_of_inf_eq_zero hv g hdisj_v] at hle
    exact le_antisymm hle h0
  have hlim_rem : Tendsto (fun n : ℕ ↦ ofOrderedDual (carrierProj u f) (x - x ⊓ n • u⁺))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ofOrderedDual f⁺ (x ⊓ n • u⁺)) atTop
        (𝓝 (ofOrderedDual (carrierProj u f) x)) := by
      have ht := tendsto_carrierProjCone u f x
      have heq : ofOrderedDual (carrierProj u f) x = carrierProjCone u f x := by
        rw [ofOrderedDual_carrierProj_apply, posPart_eq_self.mpr hx, negPart_eq_zero.mpr hx,
          carrierProjCone_zero, sub_zero]
      rwa [← heq] at ht
    have hP_eq (n : ℕ) : ofOrderedDual (carrierProj u f) (x ⊓ n • u⁺) =
        ofOrderedDual f⁺ (x ⊓ n • u⁺) := by
      rw [carrierProj_apply_of_nonneg u f (le_inf hx (nsmul_nonneg (posPart_nonneg u) n))]
      refine le_antisymm (ciSup_le fun m ↦ ?_) ?_
      · have hp := nonneg_iff.mp (posPart_nonneg f) _
          (sub_nonneg.mpr (inf_le_left : (x ⊓ n • u⁺) ⊓ m • u⁺ ≤ _))
        rw [map_sub] at hp; linarith
      · refine le_ciSup_of_le (bddAbove_carrierProjSeq u f _) n ?_
        rw [inf_eq_left.mpr inf_le_right]
    have hsub := tendsto_const_nhds (x := ofOrderedDual (carrierProj u f) x) |>.sub h1
    rw [sub_self] at hsub
    exact hsub.congr fun n ↦ by rw [map_sub, hP_eq]
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rem (Eventually.of_forall fun n ↦ ?_)
  have hsplit : x = (x ⊓ n • u⁺) + (x - x ⊓ n • u⁺) := (add_sub_cancel _ x).symm
  have hrem_le := (inf_le_left : Φ ≤ carrierProj u f) (x - x ⊓ n • u⁺) (sub_nonneg.mpr inf_le_left)
  calc ofOrderedDual Φ x = ofOrderedDual Φ (x ⊓ n • u⁺) + ofOrderedDual Φ (x - x ⊓ n • u⁺) := by
        conv_lhs => rw [hsplit]
        exact map_add _ _ _
    _ = ofOrderedDual Φ (x - x ⊓ n • u⁺) := by rw [hΦ_u n, zero_add]
    _ ≤ ofOrderedDual (carrierProj u f) (x - x ⊓ n • u⁺) := hrem_le

end CarrierProj

/-! ### 2. Monotone Completeness of `OrderedDual E` -/

section MonotoneComplete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

/-- Every real Banach lattice dual `OrderedDual E` is monotonically complete
(`IsMonotonicallyComplete`). -/
instance instIsMonotonicallyComplete : IsMonotonicallyComplete (OrderedDual E) where
  exists_isLUB S hne hnonneg hdir hbdd := by
    let S' : Set (StrongDual ℝ E) := ofOrderedDual '' S
    have hS'_ne : S'.Nonempty := hne.image _
    have hS'_nonneg : ∀ φ ∈ S', ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ φ x := by
      rintro _ ⟨f, hf, rfl⟩ x hx
      exact nonneg_iff.mp (hnonneg f hf) x hx
    have hS'_dir : ∀ φ ∈ S', ∀ ψ ∈ S', ∃ χ ∈ S',
        (∀ ⦃x : E⦄, 0 ≤ x → φ x ≤ χ x) ∧ ∀ ⦃x : E⦄, 0 ≤ x → ψ x ≤ χ x := by
      rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
      obtain ⟨h, hhS, hfh, hgh⟩ := hdir f hf g hg
      exact ⟨ofOrderedDual h, ⟨h, hhS, rfl⟩, hfh, hgh⟩
    have hS'_bdd : Bornology.IsBounded S' := by
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
      refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      exact (norm_ofOrderedDual f).trans_le (hC f hf)
    obtain ⟨ψ, hψ_nonneg, hψ_ub, hψ_lub⟩ :=
      StrongDual.exists_isLUB_of_directedOn_norm_bdd hS'_ne hS'_nonneg hS'_dir hS'_bdd
    refine ⟨toOrderedDual ψ, fun f hf ↦ ?_, fun θ hθ ↦ ?_⟩
    · exact hψ_ub (ofOrderedDual f) ⟨f, hf, rfl⟩
    · refine hψ_lub (ofOrderedDual θ) ?_
      rintro _ ⟨f, hf, rfl⟩
      exact hθ hf

end MonotoneComplete

end OrderedDual

/-! ### 3. Disjointification Helpers and Dual/Primal Extraction -/

namespace BanachLattice

open _root_.BanachLattice
open _root_.OrderedDual (IsWeakStarNullSeq abs_ofOrderedDual_apply_le
  exists_mem_Icc_lt_of_lt_abs_apply nonneg_iff norm_ofOrderedDual ofOrderedDual toOrderedDual)

section Disjointification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

/-- Lattice-theoretic disjointness of `(a - c • b)⁺` and `(b - c⁻¹ • a)⁺` for `c > 0`. -/
private lemma posPart_sub_smul_inf_posPart_sub_inv_smul {F : Type*}
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F]
    {c : ℝ} (hc : 0 < c) (a b : F) :
    (a - c • b)⁺ ⊓ (b - c⁻¹ • a)⁺ = 0 := by
  let d : F := (a - c • b)⁺ ⊓ (b - c⁻¹ • a)⁺
  have hd0 : 0 ≤ d := le_inf (posPart_nonneg _) (posPart_nonneg _)
  have h1 : d ≤ (a - c • b)⁺ := inf_le_left
  have h2 : c • d ≤ (a - c • b)⁻ := by
    have hcb : c • (b - c⁻¹ • a)⁺ = (c • b - a)⁺ := by
      have hmap := ((OrderIso.smulRight (β := F) hc).map_sup (b - c⁻¹ • a) 0)
      simpa only [posPart_def, OrderIso.smulRight_apply, smul_sub, smul_inv_smul₀ hc.ne',
        smul_zero] using hmap
    have hneg : (c • b - a)⁺ = (a - c • b)⁻ := by
      rw [← posPart_neg]; congr 1; abel
    calc c • d ≤ c • (b - c⁻¹ • a)⁺ := smul_le_smul_of_nonneg_left inf_le_right hc.le
      _ = (a - c • b)⁻ := hcb.trans hneg
  let m : ℝ := min 1 c
  have hm : 0 < m := lt_min zero_lt_one hc
  have hm_d0 : 0 ≤ m • d := smul_nonneg hm.le hd0
  have hm_d1 : m • d ≤ (a - c • b)⁺ :=
    (smul_le_smul_of_nonneg_right (min_le_left 1 c) hd0).trans (by simpa only [one_smul] using h1)
  have hm_d2 : m • d ≤ (a - c • b)⁻ :=
    (smul_le_smul_of_nonneg_right (min_le_right 1 c) hd0).trans h2
  have hm_d_eq : m • d = 0 :=
    le_antisymm ((le_inf hm_d1 hm_d2).trans_eq (_root_.posPart_inf_negPart_eq_zero _)) hm_d0
  calc d = m⁻¹ • (m • d) := (inv_smul_smul₀ hm.ne' d).symm
    _ = 0 := by rw [hm_d_eq, smul_zero]

/-- **Positive primal disjointification from weak\*-nullity**: if `x_k ∈ solidHull A` and
`f_k ≥ 0` in `OrderedDual E` satisfy `f_k |x_k| > ε` and `f_k →* 0`, then a subsequence yields
pairwise disjoint `u_j ∈ solidHull A` with `0 ≤ u_j` and `f_{n_j} u_j > ε / 2`. -/
theorem exists_subseq_isDisjointSeq_nonneg_mem_solidHull_of_isWeakStarNullSeq
    [CompleteSpace E] {A : Set E} (hA_bdd : Bornology.IsBounded A)
    {x : ℕ → E} (hx_mem : ∀ k, x k ∈ solidHull A)
    {f : ℕ → OrderedDual E} (hf_nonneg : ∀ k, 0 ≤ f k) (hf_ws : IsWeakStarNullSeq f)
    {ε : ℝ} (hε : 0 < ε) (hgt : ∀ k, ε < ofOrderedDual (f k) |x k|) :
    ∃ (n : ℕ → ℕ) (u : ℕ → E), StrictMono n ∧ IsDisjointSeq u ∧ (∀ j, 0 ≤ u j) ∧
      (∀ j, u j ∈ solidHull A) ∧
      ∀ j, ε / 2 < ofOrderedDual (f (n j)) (u j) := by
  obtain ⟨M, hM0, hM⟩ := hf_ws.exists_norm_le
  obtain ⟨CA, hCA⟩ := isBounded_iff_forall_norm_le.mp hA_bdd
  have hnorm_abs (k : ℕ) : ‖|x k|‖ ≤ CA := by
    obtain ⟨a, haA, hle⟩ := hx_mem k
    rw [norm_abs_eq_norm]
    exact (HasSolidNorm.solid hle).trans (hCA a haA)
  have hCA0 : 0 ≤ CA := (norm_nonneg |x 0|).trans (hnorm_abs 0)
  let s : ℝ := ε / (8 * (M + 1) * (CA + 1))
  have hs_pos : 0 < s := by positivity
  have hstep : ∀ l : List ℕ, ∃ m : ℕ, (∀ i ∈ l, i < m) ∧
      (s⁻¹ * (2 : ℝ) ^ l.length) *
        (l.map fun i ↦ ofOrderedDual (f m) |x i|).sum < ε / 4 := fun l ↦ by
    let C : ℝ := s⁻¹ * (2 : ℝ) ^ l.length
    have hsum : Tendsto (fun m ↦ (l.map fun i ↦ ofOrderedDual (f m) |x i|).sum)
        atTop (𝓝 0) := by
      induction l with
      | nil => simp
      | cons a t ih =>
        simpa only [List.map_cons, List.sum_cons, zero_add] using (hf_ws |x a|).add ih
    have hlim : Tendsto (fun m ↦ C * (l.map fun i ↦ ofOrderedDual (f m) |x i|).sum)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hsum.const_mul C
    have hev_lt : ∀ᶠ m in atTop,
        C * (l.map fun i ↦ ofOrderedDual (f m) |x i|).sum < ε / 4 :=
      ((Metric.tendsto_nhds.mp hlim) (ε / 4) (by positivity)).mono fun m hm ↦
        (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hm)
    have hev_gt : ∀ l' : List ℕ, ∀ᶠ m in atTop, ∀ i ∈ l', i < m := by
      intro l'
      induction l' with
      | nil => simp
      | cons a t ih =>
        refine ((eventually_gt_atTop a).and ih).mono fun m ⟨hma, hmt⟩ i hi ↦ ?_
        rcases List.mem_cons.mp hi with rfl | hit
        · exact hma
        · exact hmt i hit
    exact ((hev_gt l).and hev_lt).exists
  choose nxt hnxt_gt hnxt_lt using hstep
  let prefixList : ℕ → List ℕ := Nat.rec [] fun _ l ↦ l ++ [nxt l]
  have hpref_len (j : ℕ) : (prefixList j).length = j := by
    induction j with
    | zero => rfl
    | succ k ih => simp [prefixList, ih]
  let n : ℕ → ℕ := fun j ↦ nxt (prefixList j)
  have hn_mem_succ (j : ℕ) : n j ∈ prefixList (j + 1) := by
    simp [prefixList, n]
  have hn_strict : StrictMono n := strictMono_nat_of_lt_succ fun j ↦
    hnxt_gt (prefixList (j + 1)) (n j) (hn_mem_succ j)
  have hpref_sum (j : ℕ) :
      (s⁻¹ * (2 : ℝ) ^ j) *
        (∑ i ∈ Finset.range j, ofOrderedDual (f (n j)) |x (n i)|) < ε / 4 := by
    have hmap : prefixList j = (List.range j).map n := by
      induction j with
      | zero => rfl
      | succ k ih => simp [prefixList, List.range_succ, ih, n]
    have hlist_eq : ((prefixList j).map fun i ↦ ofOrderedDual (f (n j)) |x i|).sum =
        ∑ i ∈ Finset.range j, ofOrderedDual (f (n j)) |x (n i)| := by
      rw [hmap, List.map_map, ← List.sum_toFinset _ List.nodup_range]
      congr 1
      ext a
      simp
    have hlt := hnxt_lt (prefixList j)
    rw [hpref_len j] at hlt
    rwa [← hlist_eq]
  have h_summable (j : ℕ) :
      Summable (fun m : ℕ ↦ (s * (2 : ℝ)⁻¹ ^ (j + 1 + m)) • |x (n (j + 1 + m))|) := by
    refine Summable.of_norm_bounded (g := fun m : ℕ ↦ (s * (2 : ℝ)⁻¹ ^ (j + 1) * CA) *
        ((1 / 2 : ℝ) ^ m)) (summable_geometric_two.mul_left _) fun m ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), pow_add, one_div]
    calc s * ((2 : ℝ)⁻¹ ^ (j + 1) * (2 : ℝ)⁻¹ ^ m) * ‖|x (n (j + 1 + m))|‖
        ≤ s * ((2 : ℝ)⁻¹ ^ (j + 1) * (2 : ℝ)⁻¹ ^ m) * CA :=
          mul_le_mul_of_nonneg_left (hnorm_abs _) (by positivity)
      _ = s * (2 : ℝ)⁻¹ ^ (j + 1) * CA * (2 : ℝ)⁻¹ ^ m := by ring
  let tail : ℕ → E := fun j ↦ ∑' m : ℕ, (s * (2 : ℝ)⁻¹ ^ (j + 1 + m)) • |x (n (j + 1 + m))|
  have htail_nonneg (j : ℕ) : 0 ≤ tail j :=
    tsum_nonneg fun _ ↦ smul_nonneg (by positivity) (abs_nonneg _)
  have htail_norm (j : ℕ) : ‖tail j‖ ≤ s * CA := by
    have hdom (m : ℕ) : ‖(s * (2 : ℝ)⁻¹ ^ (j + 1 + m)) • |x (n (j + 1 + m))|‖ ≤
        (s * (2 : ℝ)⁻¹ ^ (j + 1) * CA) * ((1 / 2 : ℝ) ^ m) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), pow_add, one_div]
      calc s * ((2 : ℝ)⁻¹ ^ (j + 1) * (2 : ℝ)⁻¹ ^ m) * ‖|x (n (j + 1 + m))|‖
          ≤ s * ((2 : ℝ)⁻¹ ^ (j + 1) * (2 : ℝ)⁻¹ ^ m) * CA :=
            mul_le_mul_of_nonneg_left (hnorm_abs _) (by positivity)
        _ = s * (2 : ℝ)⁻¹ ^ (j + 1) * CA * (2 : ℝ)⁻¹ ^ m := by ring
    have hghas : HasSum (fun m : ℕ ↦ (s * (2 : ℝ)⁻¹ ^ (j + 1) * CA) * ((1 / 2 : ℝ) ^ m))
        (s * (2 : ℝ)⁻¹ ^ j * CA) := by
      have hg := hasSum_geometric_two.mul_left (s * (2 : ℝ)⁻¹ ^ (j + 1) * CA)
      rwa [show s * (2 : ℝ)⁻¹ ^ (j + 1) * CA * 2 = s * (2 : ℝ)⁻¹ ^ j * CA by
        rw [pow_succ]; ring] at hg
    have h1 : ‖tail j‖ ≤ s * (2 : ℝ)⁻¹ ^ j * CA := tsum_of_norm_bounded hghas hdom
    have hpow : (2 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    calc ‖tail j‖ ≤ s * (2 : ℝ)⁻¹ ^ j * CA := h1
      _ ≤ s * 1 * CA := by gcongr
      _ = s * CA := by ring
  let head : ℕ → E := fun j ↦ (s⁻¹ * (2 : ℝ) ^ j) • ∑ i ∈ Finset.range j, |x (n i)|
  have hhead_nonneg (j : ℕ) : 0 ≤ head j :=
    smul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  let u : ℕ → E := fun j ↦ (|x (n j)| - head j - tail j)⁺
  have hu0 (j : ℕ) : 0 ≤ u j := posPart_nonneg _
  have hu_le (j : ℕ) : u j ≤ |x (n j)| :=
    sup_le ((sub_le_self _ (htail_nonneg j)).trans (sub_le_self _ (hhead_nonneg j))) (abs_nonneg _)
  have hu_mem (j : ℕ) : u j ∈ solidHull A := by
    obtain ⟨a, haA, hle⟩ := hx_mem (n j)
    refine ⟨a, haA, ?_⟩
    rw [abs_of_nonneg (hu0 j)]
    exact (hu_le j).trans hle
  have hu_disj : IsDisjointSeq u := by
    suffices hlt : ∀ {i k : ℕ}, i < k → u i ⊓ u k = 0 by
      intro i k hik; rw [abs_of_nonneg (hu0 i), abs_of_nonneg (hu0 k)]
      rcases lt_trichotomy i k with h | rfl | h
      · exact hlt h
      · exact (hik rfl).elim
      · rw [inf_comm]; exact hlt h
    intro i k hik
    let m := k - (i + 1)
    let c : ℝ := s * (2 : ℝ)⁻¹ ^ k
    have hc : 0 < c := by positivity
    have hcinv : c⁻¹ = s⁻¹ * (2 : ℝ) ^ k := by
      dsimp [c]; rw [mul_inv, ← inv_pow, inv_inv]
    have htail_ge : c • |x (n k)| ≤ tail i := by
      have hterm := (h_summable i).le_tsum m (fun _ _ ↦ smul_nonneg (by positivity) (abs_nonneg _))
      rwa [show i + 1 + m = k by omega] at hterm
    have hhead_ge : c⁻¹ • |x (n i)| ≤ head k := by
      have hterm : |x (n i)| ≤ ∑ r ∈ Finset.range k, |x (n r)| :=
        Finset.single_le_sum (f := fun r ↦ |x (n r)|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hik)
      rw [hcinv]
      exact smul_le_smul_of_nonneg_left hterm (by positivity)
    have hui_val : |x (n i)| - head i - tail i ≤ |x (n i)| - c • |x (n k)| :=
      (sub_le_sub_right (sub_le_self _ (hhead_nonneg i)) (tail i)).trans
        (sub_le_sub_left htail_ge |x (n i)|)
    have hui : u i ≤ (|x (n i)| - c • |x (n k)|)⁺ :=
      sup_le (hui_val.trans le_sup_left) (posPart_nonneg _)
    have huk_val : |x (n k)| - head k - tail k ≤ |x (n k)| - c⁻¹ • |x (n i)| :=
      (sub_le_self _ (htail_nonneg k)).trans (sub_le_sub_left hhead_ge |x (n k)|)
    have huk : u k ≤ (|x (n k)| - c⁻¹ • |x (n i)|)⁺ :=
      sup_le (huk_val.trans le_sup_left) (posPart_nonneg _)
    exact le_antisymm ((inf_le_inf hui huk).trans_eq
      (posPart_sub_smul_inf_posPart_sub_inv_smul hc |x (n i)| |x (n k)|))
      (le_inf (hu0 i) (hu0 k))
  have hu_gt (j : ℕ) : ε / 2 < ofOrderedDual (f (n j)) (u j) := by
    have h1 : |x (n j)| - head j - tail j ≤ u j := le_posPart _
    have hf_le : ofOrderedDual (f (n j)) (|x (n j)| - head j - tail j) ≤
        ofOrderedDual (f (n j)) (u j) := by
      have hp := nonneg_iff.mp (hf_nonneg (n j)) _ (sub_nonneg.mpr h1)
      rw [map_sub] at hp; linarith
    have hhead_lt : ofOrderedDual (f (n j)) (head j) < ε / 4 := by
      dsimp [head]
      rw [map_smul, map_sum, smul_eq_mul]
      exact hpref_sum j
    have htail_lt : ofOrderedDual (f (n j)) (tail j) < ε / 4 := by
      have hfn : ‖ofOrderedDual (f (n j))‖ ≤ M :=
        (norm_ofOrderedDual _).trans_le (hM (n j))
      calc ofOrderedDual (f (n j)) (tail j)
          ≤ ‖ofOrderedDual (f (n j))‖ * ‖tail j‖ :=
            (le_abs_self _).trans ((ofOrderedDual (f (n j))).le_opNorm _)
        _ ≤ M * (s * CA) := mul_le_mul hfn (htail_norm j) (norm_nonneg _) hM0
        _ < ε / 4 := by
            dsimp [s]
            have hlt1 : M * (CA * (ε / (8 * (M + 1) * (CA + 1)))) ≤
                (M + 1) * ((CA + 1) * (ε / (8 * (M + 1) * (CA + 1)))) := by
              gcongr <;> linarith
            have heq : (M + 1) * ((CA + 1) * (ε / (8 * (M + 1) * (CA + 1)))) = ε / 8 := by
              field_simp [show M + 1 ≠ 0 by positivity, show CA + 1 ≠ 0 by positivity]
            linarith [half_pos (half_pos hε)]
    rw [map_sub, map_sub] at hf_le
    linarith [hgt (n j)]
  exact ⟨n, u, hn_strict, hu_disj, hu0, hu_mem, hu_gt⟩

/-- **Primal disjointification (`thm:blo-disj-extraction`(i))**: if `h_k` in `OrderedDual E`
satisfies `|h_k| →* 0` weak\*, and `A ⊆ E` is norm-bounded with
`sup_{x ∈ solidHull A} |h_k x| > ε > 0` for all `k`, then there exist a strictly increasing
subsequence `n_j` and a disjoint sequence `d_j ∈ solidHull A` with `|h_{n_j} (d_j)| > ε / 2`
for all `j`. -/
theorem exists_subseq_isDisjointSeq_mem_solidHull_of_abs_isWeakStarNullSeq
    [CompleteSpace E] {A : Set E} (hA_bdd : Bornology.IsBounded A)
    {h : ℕ → OrderedDual E} (hh_ws : IsWeakStarNullSeq (fun k ↦ |h k|))
    {ε : ℝ} (hε : 0 < ε)
    (hsup : ∀ k, ε < sSup ((fun x : E ↦ |ofOrderedDual (h k) x|) '' solidHull A)) :
    ∃ (n : ℕ → ℕ) (d : ℕ → E), StrictMono n ∧ IsDisjointSeq d ∧ (∀ j, d j ∈ solidHull A) ∧
      ∀ j, ε / 2 < |ofOrderedDual (h (n j)) (d j)| := by
  have hex (k : ℕ) : ∃ x ∈ solidHull A, ε < |ofOrderedDual (h k) x| := by
    by_cases hne : ((fun x : E ↦ |ofOrderedDual (h k) x|) '' solidHull A).Nonempty
    · obtain ⟨_, ⟨x, hx, rfl⟩, hxlt⟩ := exists_lt_of_lt_csSup hne (hsup k)
      exact ⟨x, hx, hxlt⟩
    · exfalso
      have hk := hsup k
      rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty] at hk
      linarith
  choose x hx_mem hx_gt using hex
  have hgt_abs (k : ℕ) : ε < ofOrderedDual |h k| |x k| :=
    (hx_gt k).trans_le (abs_ofOrderedDual_apply_le (h k) (x k))
  obtain ⟨n, u, hn_strict, hu_disj, hu0, hu_mem, hu_gt⟩ :=
    exists_subseq_isDisjointSeq_nonneg_mem_solidHull_of_isWeakStarNullSeq hA_bdd hx_mem
      (fun k ↦ abs_nonneg (h k)) hh_ws hε hgt_abs
  choose d hd_Icc hd_gt using fun j ↦
    exists_mem_Icc_lt_of_lt_abs_apply (h (n j)) (hu0 j) (hu_gt j)
  have hd_abs_le (j : ℕ) : |d j| ≤ u j := sup_le (hd_Icc j).2 (neg_le.mp (hd_Icc j).1)
  refine ⟨n, d, hn_strict, fun i j hij ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · have hu_ij : u i ⊓ u j = 0 := by
      have hd := hu_disj hij
      change |u i| ⊓ |u j| = 0 at hd
      rwa [abs_of_nonneg (hu0 i), abs_of_nonneg (hu0 j)] at hd
    exact le_antisymm ((inf_le_inf (hd_abs_le i) (hd_abs_le j)).trans_eq hu_ij)
      (le_inf (abs_nonneg _) (abs_nonneg _))
  · obtain ⟨a, haA, hle⟩ := hu_mem j
    exact ⟨a, haA, (hd_abs_le j).trans ((abs_of_nonneg (hu0 j)).symm ▸ hle)⟩
  · exact (hd_gt j).trans_le (le_abs_self _)

/-- Helper: if `0 ≤ f` in `OrderedDual E` and `ε < ‖f‖`, there exists `u ≥ 0` with `‖u‖ ≤ 1` and
`ε < f u`. -/
private lemma exists_nonneg_unit_lt_apply {f : OrderedDual E} (hf : 0 ≤ f) {ε : ℝ}
    (hε : 0 ≤ ε) (hgt : ε < ‖f‖) :
    ∃ u : E, 0 ≤ u ∧ ‖u‖ ≤ 1 ∧ ε < ofOrderedDual f u := by
  by_contra hnot
  push Not at hnot
  have hnorm_le : ‖f‖ ≤ ε := by
    rw [← norm_ofOrderedDual]
    refine ContinuousLinearMap.opNorm_le_bound _ hε fun x ↦ ?_
    rw [Real.norm_eq_abs]
    by_cases hx0 : ‖x‖ = 0
    · obtain rfl : x = 0 := norm_eq_zero.mp hx0; simp
    · have hxpos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx0
      let u : E := ‖x‖⁻¹ • |x|
      have hu0 : 0 ≤ u := smul_nonneg (inv_nonneg.mpr hxpos.le) (abs_nonneg x)
      have hu1 : ‖u‖ ≤ 1 := by
        dsimp [u]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos), norm_abs_eq_norm,
          inv_mul_cancel₀ hx0]
      have hfu := hnot u hu0 hu1
      have hfx : |ofOrderedDual f x| ≤ ofOrderedDual f |x| := by
        have := abs_ofOrderedDual_apply_le f x
        rwa [abs_of_nonneg hf] at this
      have hfu' : ofOrderedDual f |x| ≤ ε * ‖x‖ := by
        dsimp [u] at hfu
        rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hxpos, mul_comm] at hfu
        exact hfu
      exact hfx.trans hfu'
  linarith

/-- **Primal disjointification (`nonneg` dual sequence)**: if `0 ≤ f_k`, `f_k →* 0`, and
`‖f_k‖ > ε`, there exist a subsequence `n_j` and pairwise disjoint `u_j ≥ 0` with `‖u_j‖ ≤ 1`
such that `f_{n_j} u_j > ε / 2`. -/
theorem exists_subseq_isDisjointSeq_nonneg_mem_closedBall_of_not_tendsto_zero
    [CompleteSpace E] {f : ℕ → OrderedDual E} (hf_nonneg : ∀ k, 0 ≤ f k)
    (hf_ws : IsWeakStarNullSeq f)
    {ε : ℝ} (hε : 0 < ε) (hfreq : ∀ k, ε < ‖f k‖) :
    ∃ (n : ℕ → ℕ) (u : ℕ → E), StrictMono n ∧ IsDisjointSeq u ∧ (∀ j, 0 ≤ u j) ∧
      (∀ j, ‖u j‖ ≤ 1) ∧ ∀ j, ε / 2 < ofOrderedDual (f (n j)) (u j) := by
  choose x hx0 hx1 hx_gt using fun k : ℕ ↦
    exists_nonneg_unit_lt_apply (hf_nonneg k) hε.le (hfreq k)
  have hx_mem (k : ℕ) : x k ∈ solidHull (Metric.closedBall (0 : E) 1) :=
    ⟨x k, mem_closedBall_zero_iff.mpr (hx1 k), le_rfl⟩
  have hgt (k : ℕ) : ε < ofOrderedDual (f k) |x k| := by
    rw [abs_of_nonneg (hx0 k)]; exact hx_gt k
  obtain ⟨n, u, hn, hu_disj, hu0, hu_mem, hu_gt⟩ :=
    exists_subseq_isDisjointSeq_nonneg_mem_solidHull_of_isWeakStarNullSeq isBounded_closedBall
      hx_mem hf_nonneg hf_ws hε hgt
  refine ⟨n, u, hn, hu_disj, hu0, fun j ↦ ?_, hu_gt⟩
  obtain ⟨a, ha, hle⟩ := hu_mem j
  exact (HasSolidNorm.solid hle).trans (mem_closedBall_zero_iff.mp ha)

/-- **Dual disjointification (`thm:blo-disj-extraction`(ii))**: if `0 ≤ f_k` in
`OrderedDual E` is weak*-null and does not converge to `0` in norm, there exist `ε > 0`, a
strictly increasing subsequence `n_j`, and pairwise disjoint positive functionals
`0 ≤ g_j ≤ f_{n_j}` (`IsDisjointSeq g`) with `‖g_j‖ > ε` and `g_j →* 0`. -/
theorem exists_subseq_isDisjointSeq_le_of_not_tendsto_zero
    [CompleteSpace E] {f : ℕ → OrderedDual E} (hf_nonneg : ∀ k, 0 ≤ f k)
    (hf_ws : IsWeakStarNullSeq f) (hnot : ¬ Tendsto f atTop (𝓝 0)) :
    ∃ (ε : ℝ) (n : ℕ → ℕ) (g : ℕ → OrderedDual E),
      0 < ε ∧ StrictMono n ∧ IsDisjointSeq g ∧
      (∀ j, 0 ≤ g j) ∧ (∀ j, g j ≤ f (n j)) ∧
      IsWeakStarNullSeq g ∧ ∀ j, ε < ‖g j‖ := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hnot
  obtain ⟨U, hU, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hnot
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  let ε₀ : ℝ := δ / 2
  have hε₀ : 0 < ε₀ := half_pos hδ
  have hfreq₀ : ∃ᶠ k in atTop, ε₀ < ‖f k‖ := hfreq.mono fun k hk ↦ by
    have hge : δ ≤ ‖f k‖ := not_lt.mp fun hlt ↦ hk <| hball <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]; exact hlt
    exact (half_lt_self hδ).trans_le hge
  obtain ⟨ψ, hψ_mono, hψ_gt⟩ := extraction_of_frequently_atTop hfreq₀
  let f' : ℕ → OrderedDual E := fun k ↦ f (ψ k)
  have hf'_nonneg (k : ℕ) : 0 ≤ f' k := hf_nonneg (ψ k)
  have hf'_ws : IsWeakStarNullSeq f' := fun x ↦ (hf_ws x).comp hψ_mono.tendsto_atTop
  obtain ⟨m, u, hm_strict, hu_disj, hu0, hu1, hu_gt⟩ :=
    exists_subseq_isDisjointSeq_nonneg_mem_closedBall_of_not_tendsto_zero
      hf'_nonneg hf'_ws hε₀ hψ_gt
  let n : ℕ → ℕ := fun j ↦ ψ (m j)
  have hn_strict : StrictMono n := hψ_mono.comp hm_strict
  let g : ℕ → OrderedDual E := fun j ↦ OrderedDual.carrierProj (u j) (f (n j))
  refine ⟨ε₀ / 2, n, g, half_pos hε₀, hn_strict, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rw [abs_of_nonneg (OrderedDual.carrierProj_nonneg _ _),
      abs_of_nonneg (OrderedDual.carrierProj_nonneg _ _)]
    have hij_u : u i ⊓ u j = 0 := by
      have hd := hu_disj hij
      change |u i| ⊓ |u j| = 0 at hd
      rwa [abs_of_nonneg (hu0 i), abs_of_nonneg (hu0 j)] at hd
    exact OrderedDual.carrierProj_inf_carrierProj_of_inf_eq_zero (hu0 i) (hu0 j) hij_u _ _
  · exact fun j ↦ OrderedDual.carrierProj_nonneg _ _
  · exact fun j ↦ OrderedDual.carrierProj_le_self _ (hf_nonneg (n j))
  · intro x
    refine squeeze_zero_norm (fun j ↦ ?_) ((hf_ws |x|).comp hn_strict.tendsto_atTop)
    rw [Real.norm_eq_abs]
    have h1 := abs_ofOrderedDual_apply_le (g j) x
    rw [abs_of_nonneg (OrderedDual.carrierProj_nonneg (u j) (f (n j)))] at h1
    have h2 : ofOrderedDual (g j) |x| ≤ ofOrderedDual (f (n j)) |x| :=
      OrderedDual.carrierProj_le_self (u j) (hf_nonneg (n j)) |x| (abs_nonneg x)
    exact h1.trans h2
  · exact fun j ↦ by
      have h1 : ε₀ / 2 < ofOrderedDual (g j) (u j) := by
        dsimp [g]
        rw [OrderedDual.carrierProj_apply_of_mem_Icc (hu0 j) (hf_nonneg (n j)) (hu0 j) le_rfl]
        exact hu_gt j
      calc ε₀ / 2 < ofOrderedDual (g j) (u j) := h1
        _ ≤ ‖ofOrderedDual (g j)‖ * ‖u j‖ :=
            (le_abs_self _).trans ((ofOrderedDual (g j)).le_opNorm (u j))
        _ = ‖g j‖ * ‖u j‖ := by rw [norm_ofOrderedDual]
        _ ≤ ‖g j‖ * 1 := mul_le_mul_of_nonneg_left (hu1 j) (norm_nonneg _)
        _ = ‖g j‖ := mul_one _

end Disjointification

/-! ### 4. Dual Order Continuity, Dual KB-Spaces, and Weakly Null Disjoint Sequences -/

section DualOrderContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

/-- **Dual KB = Dual order-continuous norm** (`thm:blo-disj-dual-oc-kb`(i) ↔ (ii)): since
`OrderedDual E` is always monotonically complete, it has order-continuous norm iff it is a
KB-space. -/
theorem hasOrderContinuousNorm_orderedDual_iff_isKBSpace :
    HasOrderContinuousNorm (OrderedDual E) ↔ IsKBSpace (OrderedDual E) := by
  rw [isKBSpace_iff_hasOrderContinuousNorm_and_isMonotonicallyComplete]
  exact ⟨fun h ↦ ⟨h, inferInstance⟩, fun h ↦ h.1⟩

/-- Helper: in any lattice-ordered additive group, a finite sum of pairwise disjoint nonnegative
elements each `≤ F` is `≤ F`. -/
private lemma sum_le_of_pairwise_inf_eq_zero {L : Type*} [AddCommGroup L] [Lattice L]
    [IsOrderedAddMonoid L] {g : ℕ → L} {F : L} (hF0 : 0 ≤ F) (s : Finset ℕ)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → g a ⊓ g b = 0)
    (hnn : ∀ a ∈ s, 0 ≤ g a) (hle : ∀ a ∈ s, g a ≤ F) :
    (∑ a ∈ s, g a) ≤ F := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hF0
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    have hdisj_sum : g a ⊓ ∑ b ∈ t, g b = 0 := by
      refine le_antisymm ?_ (le_inf (hnn a (Finset.mem_insert_self a t))
        (Finset.sum_nonneg fun b hb ↦ hnn b (Finset.mem_insert_of_mem hb)))
      clear ih hle
      have hdisj_t : ∀ b ∈ t, g a ⊓ g b = 0 := fun b hb ↦
        hdisj a (Finset.mem_insert_self a t) b (Finset.mem_insert_of_mem hb)
          (fun h ↦ hat (h ▸ hb))
      have hnn_t : ∀ b ∈ t, 0 ≤ g b := fun b hb ↦ hnn b (Finset.mem_insert_of_mem hb)
      have ha0 : 0 ≤ g a := hnn a (Finset.mem_insert_self a t)
      clear hdisj hnn hat
      induction t using Finset.induction_on with
      | empty => simp [inf_eq_right.mpr ha0]
      | insert b s hbs ihs =>
        rw [Finset.sum_insert hbs]
        have hgab : g a ⊓ g b = 0 := hdisj_t b (Finset.mem_insert_self b s)
        have hsub : g a ⊓ ∑ c ∈ s, g c ≤ 0 := ihs
          (fun c hc ↦ hdisj_t c (Finset.mem_insert_of_mem hc))
          (fun c hc ↦ hnn_t c (Finset.mem_insert_of_mem hc))
        calc g a ⊓ (g b + ∑ c ∈ s, g c)
            ≤ g a ⊓ g b + g a ⊓ ∑ c ∈ s, g c :=
              inf_add_le_add_inf ha0 (hnn_t b (Finset.mem_insert_self b s))
                (Finset.sum_nonneg fun c hc ↦ hnn_t c (Finset.mem_insert_of_mem hc))
          _ ≤ 0 + 0 := add_le_add hgab.le hsub
          _ = 0 := add_zero 0
    have hsup : g a ⊔ ∑ b ∈ t, g b = g a + ∑ b ∈ t, g b := by
      have := inf_add_sup (g a) (∑ b ∈ t, g b)
      rwa [hdisj_sum, zero_add] at this
    rw [← hsup]
    exact sup_le (hle a (Finset.mem_insert_self a t))
      (ih (fun x hx y hy hxy ↦ hdisj x (Finset.mem_insert_of_mem hx) y
          (Finset.mem_insert_of_mem hy) hxy)
        (fun x hx ↦ hnn x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ hle x (Finset.mem_insert_of_mem hx)))

/-- **Bounded disjoint sequences are weakly null when `OrderedDual E` has order-continuous norm**:
if `HasOrderContinuousNorm (OrderedDual E)`, then every norm-bounded disjoint sequence `(x_n)` in
`E` converges weakly to `0` (`thm:blo-disj-dual-oc-kb`(i) → (iii)). -/
theorem tendsto_toWeakSpace_of_isDisjointSeq_of_hasOrderContinuousNorm_orderedDual
    [HasOrderContinuousNorm (OrderedDual E)]
    {x : ℕ → E} (hx_bdd : Bornology.IsBounded (range x)) (hx_disj : IsDisjointSeq x) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) := by
  have h0 : (0 : WeakSpace ℝ E) = toWeakSpace ℝ E 0 := rfl
  rw [h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  simp only [map_zero]
  by_contra hnot
  obtain ⟨U, hU, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hnot
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hfreq_ε : ∃ᶠ n in atTop, ε ≤ |f (x n)| := hfreq.mono fun n hn ↦ not_lt.mp fun hlt ↦
    hn <| hball <| by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hlt
  obtain ⟨ψ, hψ_mono, hψ_est⟩ := extraction_of_frequently_atTop hfreq_ε
  let y : ℕ → E := fun k ↦ |x (ψ k)|
  have hy0 (k : ℕ) : 0 ≤ y k := abs_nonneg _
  have hy_disj : IsDisjointSeq y := fun i j hij ↦ by
    change |y i| ⊓ |y j| = 0
    rw [abs_of_nonneg (hy0 i), abs_of_nonneg (hy0 j)]
    exact hx_disj (hψ_mono.injective.ne hij)
  have hy_bdd : Bornology.IsBounded (range y) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [norm_abs_eq_norm]
    exact hC _ (mem_range_self (ψ k))
  let F : OrderedDual E := |toOrderedDual f|
  have hF0 : 0 ≤ F := abs_nonneg _
  have hF_est (k : ℕ) : ε ≤ ofOrderedDual F (y k) :=
    (hψ_est k).trans (abs_ofOrderedDual_apply_le (toOrderedDual f) _)
  let g : ℕ → OrderedDual E := fun k ↦ OrderedDual.carrierProj (y k) F
  have hg0 (k : ℕ) : 0 ≤ g k := OrderedDual.carrierProj_nonneg _ _
  have hg_le_F (k : ℕ) : g k ≤ F := OrderedDual.carrierProj_le_self _ hF0
  have hg_disj : IsDisjointSeq g := fun i j hij ↦ by
    change |g i| ⊓ |g j| = 0
    rw [abs_of_nonneg (hg0 i), abs_of_nonneg (hg0 j)]
    have hdisj_y : y i ⊓ y j = 0 := by
      have hd := hy_disj hij
      change |y i| ⊓ |y j| = 0 at hd
      rwa [abs_of_nonneg (hy0 i), abs_of_nonneg (hy0 j)] at hd
    exact OrderedDual.carrierProj_inf_carrierProj_of_inf_eq_zero (hy0 i) (hy0 j) hdisj_y F F
  have hg_sum_le (s : Finset ℕ) : (∑ k ∈ s, g k) ≤ F :=
    sum_le_of_pairwise_inf_eq_zero hF0 s
      (fun a _ b _ hab ↦ by
        have hd := hg_disj hab
        change |g a| ⊓ |g b| = 0 at hd
        rwa [abs_of_nonneg (hg0 a), abs_of_nonneg (hg0 b)] at hd)
      (fun a _ ↦ hg0 a) (fun a _ ↦ hg_le_F a)
  let S : ℕ → OrderedDual E := fun N ↦ ∑ k ∈ Finset.range N, g k
  have hS_mono : Monotone S := monotone_nat_of_le_succ fun N ↦ by
    dsimp [S]; rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (hg0 N)
  have hS_bdd : BddAbove (range S) := ⟨F, by rintro _ ⟨N, rfl⟩; exact hg_sum_le (Finset.range N)⟩
  obtain ⟨G, hG⟩ := tendsto_of_monotone_bddAbove_of_hasOrderContinuousNorm hS_mono hS_bdd
  have hg_norm0 : Tendsto (fun k ↦ ‖g k‖) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun k ↦ ‖S (k + 1) - S k‖) atTop (𝓝 0) := by
      have := ((hG.comp (tendsto_add_atTop_nat 1)).sub hG).norm
      simpa [sub_self] using this
    refine hdiff.congr fun k ↦ ?_
    dsimp [S]; rw [Finset.sum_range_succ, add_sub_cancel_left]
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hy_bdd
  have hg_big (k : ℕ) : ε ≤ ‖g k‖ * C := by
    have hval : ofOrderedDual (g k) (y k) = ofOrderedDual F (y k) :=
      OrderedDual.carrierProj_apply_of_mem_Icc (hy0 k) hF0 (hy0 k) le_rfl
    have hnorm := (ofOrderedDual (g k)).le_opNorm (y k)
    calc ε ≤ ofOrderedDual F (y k) := hF_est k
      _ = ofOrderedDual (g k) (y k) := hval.symm
      _ ≤ |ofOrderedDual (g k) (y k)| := le_abs_self _
      _ ≤ ‖ofOrderedDual (g k)‖ * ‖y k‖ := hnorm
      _ = ‖g k‖ * ‖y k‖ := by rw [norm_ofOrderedDual]
      _ ≤ ‖g k‖ * C := mul_le_mul_of_nonneg_left (hC (y k) (mem_range_self k)) (norm_nonneg _)
  have hlim_prod : Tendsto (fun k ↦ ‖g k‖ * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using hg_norm0.mul_const C
  have hle0 : ε ≤ 0 := ge_of_tendsto' hlim_prod hg_big
  linarith

/-- **Order continuity of `OrderedDual E` via bounded disjoint sequences**
(`thm:blo-disj-dual-oc-kb`(i) ↔ (iii)): `HasOrderContinuousNorm (OrderedDual E)` if and
only if every norm-bounded disjoint sequence in `E` is weakly null. -/
theorem hasOrderContinuousNorm_orderedDual_iff_forall_isDisjointSeq_tendsto_toWeakSpace
    [CompleteSpace E] :
    HasOrderContinuousNorm (OrderedDual E) ↔
      ∀ x : ℕ → E, Bornology.IsBounded (range x) → IsDisjointSeq x →
        Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) := by
  refine ⟨fun _ _ hx_bdd hx_disj ↦
      tendsto_toWeakSpace_of_isDisjointSeq_of_hasOrderContinuousNorm_orderedDual hx_bdd hx_disj,
    fun hdisj ↦ hasOrderContinuousNorm_of_forall_monotone_bddAbove fun f hf_mono hf0 ⟨F, hF⟩ ↦ ?_⟩
  by_contra hnot
  have hnc : ¬ CauchySeq f := fun hc ↦ hnot (CompleteSpace.complete hc)
  rw [Metric.cauchySeq_iff] at hnc
  push Not at hnc
  obtain ⟨ε, hε, hjump⟩ := hnc
  have hstep (N : ℕ) : ∃ n : ℕ, N < n ∧ ε / 2 ≤ ‖f n - f N‖ := by
    obtain ⟨m, hm, k, hk, hdist⟩ := hjump N
    rcases le_total m k with hmk | hkm
    · have h1 : f N ≤ f m := hf_mono hm
      have h2 : f m ≤ f k := hf_mono hmk
      have hnorm : ‖f m - f N‖ ≤ ‖f k - f N‖ :=
        HasSolidNorm.solid (by
          rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
          exact sub_le_sub_right h2 _)
      have hkN : N < k := by
        rcases eq_or_lt_of_le hk with hkeq | hlt
        · have hmeq : m = k := le_antisymm hmk (hkeq ▸ hm)
          rw [hmeq, dist_self] at hdist; linarith
        · exact hlt
      have htri : dist (f m) (f k) ≤ ‖f m - f N‖ + ‖f k - f N‖ := by
        rw [dist_eq_norm, show f m - f k = (f m - f N) - (f k - f N) by abel]
        exact norm_sub_le _ _
      exact ⟨k, hkN, by linarith⟩
    · have h1 : f N ≤ f k := hf_mono hk
      have h2 : f k ≤ f m := hf_mono hkm
      have hnorm : ‖f k - f N‖ ≤ ‖f m - f N‖ :=
        HasSolidNorm.solid (by
          rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
          exact sub_le_sub_right h2 _)
      have hmN : N < m := by
        rcases eq_or_lt_of_le hm with hmeq | hlt
        · have hkeq : k = m := le_antisymm hkm (hmeq ▸ hk)
          rw [hkeq, dist_self] at hdist; linarith
        · exact hlt
      have htri : dist (f m) (f k) ≤ ‖f m - f N‖ + ‖f k - f N‖ := by
        rw [dist_eq_norm, show f m - f k = (f m - f N) - (f k - f N) by abel]
        exact norm_sub_le _ _
      exact ⟨m, hmN, by linarith⟩
  choose nxt hnxt_gt hnxt_norm using hstep
  let idx : ℕ → ℕ := Nat.rec 0 fun _ n₀ ↦ nxt n₀
  have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ fun k ↦ hnxt_gt (idx k)
  let d : ℕ → OrderedDual E := fun k ↦ f (idx (k + 1)) - f (idx k)
  have hd0 (k : ℕ) : 0 ≤ d k := sub_nonneg.mpr (hf_mono (hidx_strict (Nat.lt_succ_self k)).le)
  have hd_norm (k : ℕ) : ε / 4 < ‖d k‖ := (by linarith : ε / 4 < ε / 2).trans_le (hnxt_norm (idx k))
  have hd_ws : IsWeakStarNullSeq d := fun x ↦ by
    have hmono_x : Monotone (fun k ↦ ofOrderedDual (f (idx k)) |x|) :=
      fun a b hab ↦ hf_mono (hidx_strict.monotone hab) |x| (abs_nonneg x)
    have hbdd_x : BddAbove (range fun k ↦ ofOrderedDual (f (idx k)) |x|) :=
      ⟨ofOrderedDual F |x|, by
        rintro _ ⟨k, rfl⟩; exact hF ⟨idx k, rfl⟩ |x| (abs_nonneg x)⟩
    have hL := tendsto_atTop_ciSup hmono_x hbdd_x
    have hdiff_abs : Tendsto (fun k ↦ ofOrderedDual (d k) |x|) atTop (𝓝 0) := by
      have h := (hL.comp (tendsto_add_atTop_nat 1)).sub hL
      simpa [d, map_sub, sub_self] using h
    refine squeeze_zero_norm (fun k ↦ ?_) hdiff_abs
    rw [Real.norm_eq_abs]
    have ha := abs_ofOrderedDual_apply_le (d k) x
    rwa [abs_of_nonneg (hd0 k)] at ha
  have hd_le_F (k : ℕ) : d k ≤ F :=
    (sub_le_self _ (hf0 (idx k))).trans (hF ⟨idx (k + 1), rfl⟩)
  obtain ⟨m, u, _, hu_disj, hu0, hu1, hu_gt⟩ :=
    exists_subseq_isDisjointSeq_nonneg_mem_closedBall_of_not_tendsto_zero
      hd0 hd_ws (by positivity : 0 < ε / 4) hd_norm
  have hu_bdd : Bornology.IsBounded (range u) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨j, rfl⟩; exact hu1 j⟩
  have hu_weak := hdisj u hu_bdd hu_disj
  have h0 : (0 : WeakSpace ℝ E) = toWeakSpace ℝ E 0 := rfl
  rw [h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu_weak
  have hFu_lim : Tendsto (fun j ↦ ofOrderedDual F (u j)) atTop (𝓝 0) := by
    simpa only [map_zero] using hu_weak (ofOrderedDual F)
  have hle_Fu (j : ℕ) : (ε / 4) / 2 < ofOrderedDual F (u j) :=
    (hu_gt j).trans_le (hd_le_F (m j) (u j) (hu0 j))
  have hge0 : (ε / 4) / 2 ≤ 0 := ge_of_tendsto' hFu_lim fun j ↦ (hle_Fu j).le
  linarith

/-- **KB-space characterization of `OrderedDual E` via bounded disjoint sequences**
(`thm:blo-disj-dual-oc-kb`(ii) ↔ (iii)): `IsKBSpace (OrderedDual E)` if and only if every
norm-bounded disjoint sequence in `E` is weakly null. -/
theorem isKBSpace_orderedDual_iff_forall_isDisjointSeq_tendsto_toWeakSpace [CompleteSpace E] :
    IsKBSpace (OrderedDual E) ↔
      ∀ x : ℕ → E, Bornology.IsBounded (range x) → IsDisjointSeq x →
        Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) :=
  hasOrderContinuousNorm_orderedDual_iff_isKBSpace.symm.trans
    hasOrderContinuousNorm_orderedDual_iff_forall_isDisjointSeq_tendsto_toWeakSpace

end DualOrderContinuity

/-! ### 5. Disjoint Sequences in Solid Hulls of Weakly Compact Sets -/

section WeakCompactSolidDisjoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

/-- Helper: if `a, b ≥ 0` and `a ⊓ b = 0`, then `|a - b| = a + b`. -/
private lemma abs_sub_eq_add_of_inf_eq_zero {L : Type*} [AddCommGroup L] [Lattice L]
    [IsOrderedAddMonoid L] {a b : L} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ⊓ b = 0) :
    |a - b| = a + b := by
  have hd : |a| ⊓ |-b| = 0 := by
    rwa [abs_neg, abs_of_nonneg ha, abs_of_nonneg hb]
  rw [sub_eq_add_neg, abs_add_eq_add_abs_of_disj hd, abs_neg, abs_of_nonneg ha,
    abs_of_nonneg hb]

/-- **Weak nullness of moduli of disjoint sequences in `solidHull A`**
(`thm:blo-disj-weak-compact-solid`(i)): if `A ⊆ E` is relatively weakly compact and `(x_n)` is
a disjoint sequence in `solidHull A`, then `|x_n| → 0` weakly. -/
theorem tendsto_toWeakSpace_abs_of_isDisjointSeq_mem_solidHull
    {A : Set E} (hA : IsCompact (closure (toWeakSpace ℝ E '' A)))
    {x : ℕ → E} (hx_disj : IsDisjointSeq x) (hx_mem : ∀ n, x n ∈ solidHull A) :
    Tendsto (fun n ↦ toWeakSpace ℝ E |x n|) atTop (𝓝 0) := by
  have h0 : (0 : WeakSpace ℝ E) = toWeakSpace ℝ E 0 := rfl
  rw [h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  simp only [map_zero]
  let F : OrderedDual E := |toOrderedDual f|
  have hF0 : 0 ≤ F := abs_nonneg _
  suffices hF_lim : Tendsto (fun n ↦ ofOrderedDual F |x n|) atTop (𝓝 0) by
    refine squeeze_zero_norm (fun n ↦ ?_) hF_lim
    rw [Real.norm_eq_abs]
    have h1 := abs_ofOrderedDual_apply_le (toOrderedDual f) |x n|
    rwa [abs_of_nonneg (abs_nonneg (x n))] at h1
  by_contra hnot
  obtain ⟨U, hU, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hnot
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hfreq_ε : ∃ᶠ n in atTop, ε ≤ ofOrderedDual F |x n| := hfreq.mono fun n hn ↦
    not_lt.mp fun hlt ↦ hn <| hball <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg (nonneg_iff.mp hF0 _ (abs_nonneg _))]; exact hlt
  obtain ⟨ψ, hψ_mono, hψ_est⟩ := extraction_of_frequently_atTop hfreq_ε
  let y : ℕ → E := fun k ↦ |x (ψ k)|
  have hy0 (k : ℕ) : 0 ≤ y k := abs_nonneg _
  have hy_disj : IsDisjointSeq y := fun i j hij ↦ by
    change |y i| ⊓ |y j| = 0
    rw [abs_of_nonneg (hy0 i), abs_of_nonneg (hy0 j)]
    exact hx_disj (hψ_mono.injective.ne hij)
  have hy_mem (k : ℕ) : y k ∈ solidHull A := by
    obtain ⟨a, haA, hle⟩ := hx_mem (ψ k)
    refine ⟨a, haA, ?_⟩
    rwa [abs_of_nonneg (hy0 k)]
  choose a haA ha_le using fun k : ℕ ↦ hy_mem k
  obtain ⟨z, σ, hσ_mono, hz_lim⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hA haA
  let y₁ : ℕ → E := fun k ↦ y (σ k) ⊓ (a (σ k))⁺
  let y₂ : ℕ → E := fun k ↦ y (σ k) - y₁ k
  have hy₁0 (k : ℕ) : 0 ≤ y₁ k := le_inf (hy0 _) (posPart_nonneg _)
  have hy₁_le_y (k : ℕ) : y₁ k ≤ y (σ k) := inf_le_left
  have hy₁_le_pos (k : ℕ) : y₁ k ≤ (a (σ k))⁺ := inf_le_right
  have hy₂0 (k : ℕ) : 0 ≤ y₂ k := sub_nonneg.mpr (hy₁_le_y k)
  have hy₂_le_y (k : ℕ) : y₂ k ≤ y (σ k) := sub_le_self _ (hy₁0 k)
  have hy₂_le_neg (k : ℕ) : y₂ k ≤ (a (σ k))⁻ := by
    dsimp [y₂, y₁]
    rw [sub_inf, sub_self]
    refine sup_le (negPart_nonneg _) ?_
    have h := ha_le (σ k)
    rw [abs_of_nonneg (hy0 (σ k)), ← posPart_add_negPart (a (σ k))] at h
    exact sub_le_iff_le_add'.mpr h
  have hy_split (k : ℕ) : y (σ k) = y₁ k + y₂ k := (add_sub_cancel _ _).symm
  have hy₁_disj_neg (k : ℕ) : y₁ k ⊓ (a (σ k))⁻ = 0 := le_antisymm
    ((inf_le_inf_right _ (hy₁_le_pos k)).trans_eq (_root_.posPart_inf_negPart_eq_zero _))
    (le_inf (hy₁0 k) (negPart_nonneg _))
  have hy₂_disj_pos (k : ℕ) : y₂ k ⊓ (a (σ k))⁺ = 0 := le_antisymm
    ((inf_le_inf_right _ (hy₂_le_neg k)).trans_eq
      (by rw [inf_comm, _root_.posPart_inf_negPart_eq_zero]))
    (le_inf (hy₂0 k) (posPart_nonneg _))
  have hy₁_disj_y₂ (k : ℕ) : y₁ k ⊓ y₂ k = 0 := le_antisymm
    ((inf_le_inf_left _ (hy₂_le_neg k)).trans_eq (hy₁_disj_neg k))
    (le_inf (hy₁0 k) (hy₂0 k))
  let g₁ : ℕ → OrderedDual E := fun k ↦ OrderedDual.carrierProj (y₁ k) F
  let g₂ : ℕ → OrderedDual E := fun k ↦ OrderedDual.carrierProj (y₂ k) F
  let g : ℕ → OrderedDual E := fun k ↦ g₁ k - g₂ k
  have hg₁0 (k : ℕ) : 0 ≤ g₁ k := OrderedDual.carrierProj_nonneg _ _
  have hg₂0 (k : ℕ) : 0 ≤ g₂ k := OrderedDual.carrierProj_nonneg _ _
  have hg_disj12 (k : ℕ) : g₁ k ⊓ g₂ k = 0 :=
    OrderedDual.carrierProj_inf_carrierProj_of_inf_eq_zero (hy₁0 k) (hy₂0 k) (hy₁_disj_y₂ k) F F
  have hg_abs (k : ℕ) : |g k| = g₁ k + g₂ k :=
    abs_sub_eq_add_of_inf_eq_zero (hg₁0 k) (hg₂0 k) (hg_disj12 k)
  have hg_abs_disj : IsDisjointSeq g := by
    intro i j hij
    rw [hg_abs i, hg_abs j]
    have hdisj_y : y (σ i) ⊓ y (σ j) = 0 := by
      have hd := hy_disj (hσ_mono.injective.ne hij)
      change |y (σ i)| ⊓ |y (σ j)| = 0 at hd
      rwa [abs_of_nonneg (hy0 (σ i)), abs_of_nonneg (hy0 (σ j))] at hd
    have h11 : g₁ i ⊓ g₁ j = 0 :=
      OrderedDual.carrierProj_inf_carrierProj_of_inf_eq_zero (hy₁0 i) (hy₁0 j)
        (le_antisymm ((inf_le_inf (hy₁_le_y i) (hy₁_le_y j)).trans_eq hdisj_y)
          (le_inf (hy₁0 i) (hy₁0 j))) F F
    have h12 : g₁ i ⊓ g₂ j = 0 :=
      OrderedDual.carrierProj_inf_carrierProj_of_inf_eq_zero (hy₁0 i) (hy₂0 j)
        (le_antisymm ((inf_le_inf (hy₁_le_y i) (hy₂_le_y j)).trans_eq hdisj_y)
          (le_inf (hy₁0 i) (hy₂0 j))) F F
    have h21 : g₂ i ⊓ g₁ j = 0 :=
      OrderedDual.carrierProj_inf_carrierProj_of_inf_eq_zero (hy₂0 i) (hy₁0 j)
        (le_antisymm ((inf_le_inf (hy₂_le_y i) (hy₁_le_y j)).trans_eq hdisj_y)
          (le_inf (hy₂0 i) (hy₁0 j))) F F
    have h22 : g₂ i ⊓ g₂ j = 0 :=
      OrderedDual.carrierProj_inf_carrierProj_of_inf_eq_zero (hy₂0 i) (hy₂0 j)
        (le_antisymm ((inf_le_inf (hy₂_le_y i) (hy₂_le_y j)).trans_eq hdisj_y)
          (le_inf (hy₂0 i) (hy₂0 j))) F F
    refine le_antisymm ?_ (le_inf (add_nonneg (hg₁0 i) (hg₂0 i)) (add_nonneg (hg₁0 j) (hg₂0 j)))
    calc (g₁ i + g₂ i) ⊓ (g₁ j + g₂ j)
        ≤ g₁ i ⊓ (g₁ j + g₂ j) + g₂ i ⊓ (g₁ j + g₂ j) :=
          add_inf_le_add_inf (hg₁0 i) (hg₂0 i) (add_nonneg (hg₁0 j) (hg₂0 j))
      _ ≤ (g₁ i ⊓ g₁ j + g₁ i ⊓ g₂ j) + (g₂ i ⊓ g₁ j + g₂ i ⊓ g₂ j) :=
          add_le_add (BanachLattice.inf_add_le_add_inf (hg₁0 i) (hg₁0 j) (hg₂0 j))
            (BanachLattice.inf_add_le_add_inf (hg₂0 i) (hg₁0 j) (hg₂0 j))
      _ = 0 := by rw [h11, h12, h21, h22]; simp
  have hg_abs_le_F (k : ℕ) : |g k| ≤ F := by
    rw [hg_abs k]
    have hsup : g₁ k ⊔ g₂ k = g₁ k + g₂ k := by
      have := inf_add_sup (g₁ k) (g₂ k)
      rwa [hg_disj12 k, zero_add] at this
    rw [← hsup]
    exact sup_le (OrderedDual.carrierProj_le_self _ hF0) (OrderedDual.carrierProj_le_self _ hF0)
  have hg_sum_le (s : Finset ℕ) : (∑ k ∈ s, |g k|) ≤ F :=
    sum_le_of_pairwise_inf_eq_zero hF0 s
      (fun a _ b _ hab ↦ by simpa only [abs_abs] using hg_abs_disj hab)
      (fun a _ ↦ abs_nonneg _) (fun a _ ↦ hg_abs_le_F a)
  have hmem_lp (w : E) : Memℓp (fun k : ℕ ↦ ofOrderedDual (g k) w) 1 := by
    refine memℓp_gen' (C := ofOrderedDual F |w|) fun s ↦ ?_
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
    have h1 : ∑ k ∈ s, |ofOrderedDual (g k) w| ≤
        ∑ k ∈ s, ofOrderedDual |g k| |w| :=
      Finset.sum_le_sum fun k _ ↦ abs_ofOrderedDual_apply_le (g k) w
    have h2 : ∑ k ∈ s, ofOrderedDual |g k| |w| ≤ ofOrderedDual F |w| := by
      calc ∑ k ∈ s, ofOrderedDual |g k| |w|
          = ofOrderedDual (∑ k ∈ s, |g k|) |w| := by
              rw [map_sum, sum_apply]
        _ ≤ ofOrderedDual F |w| := hg_sum_le s |w| (abs_nonneg w)
    exact h1.trans h2
  have hnorm_lp (w : E) :
      ‖(⟨fun k ↦ ofOrderedDual (g k) w, hmem_lp w⟩ : lp (fun _ : ℕ ↦ ℝ) 1)‖ ≤
        ‖F‖ * ‖w‖ := by
    refine lp.norm_le_of_forall_sum_le (by norm_num) (mul_nonneg (norm_nonneg F) (norm_nonneg w))
      fun s ↦ ?_
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
    have h1 : ∑ k ∈ s, |ofOrderedDual (g k) w| ≤
        ∑ k ∈ s, ofOrderedDual |g k| |w| :=
      Finset.sum_le_sum fun k _ ↦ abs_ofOrderedDual_apply_le (g k) w
    have h2 : ∑ k ∈ s, ofOrderedDual |g k| |w| ≤ ofOrderedDual F |w| := by
      calc ∑ k ∈ s, ofOrderedDual |g k| |w|
          = ofOrderedDual (∑ k ∈ s, |g k|) |w| := by
              rw [map_sum, sum_apply]
        _ ≤ ofOrderedDual F |w| := hg_sum_le s |w| (abs_nonneg w)
    have h3 : ofOrderedDual F |w| ≤ ‖F‖ * ‖w‖ := by
      calc ofOrderedDual F |w| ≤ ‖ofOrderedDual F‖ * ‖|w|‖ :=
            (le_abs_self _).trans ((ofOrderedDual F).le_opNorm |w|)
        _ = ‖F‖ * ‖|w|‖ := by rw [norm_ofOrderedDual]
        _ = ‖F‖ * ‖w‖ := by rw [norm_abs_eq_norm w]
    exact (h1.trans h2).trans h3
  let T : E →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 := LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨fun k ↦ ofOrderedDual (g k) w, hmem_lp w⟩
      map_add' := fun u v ↦ by ext k; exact map_add _ u v
      map_smul' := fun c u ↦ by ext k; exact map_smul _ c u }
    ‖F‖ hnorm_lp
  have hT_weak : Tendsto (fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (T (a (σ k))))
      atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (T z))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro φ
    exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz_lim) (φ.comp T)
  have hT_norm : Tendsto (fun k ↦ T (a (σ k))) atTop (𝓝 (T z)) :=
    lp.tendsto_of_tendsto_toWeakSpace_one hT_weak
  have hTz_lim : Tendsto (fun k : ℕ ↦ (T z) k) atTop (𝓝 0) := by
    have hs := (lp.memℓp (T z)).summable (by simp only [ENNReal.toReal_one, zero_lt_one])
    have h0 := hs.tendsto_cofinite_zero.comp Nat.cofinite_eq_atTop.symm.le
    refine squeeze_zero_norm (fun k ↦ ?_) h0
    simp [ENNReal.toReal_one]
  have hT_diag_lim : Tendsto (fun k : ℕ ↦ (T (a (σ k))) k) atTop (𝓝 0) := by
    have hdiff0 : Tendsto (fun k ↦ (T (a (σ k)) - T z) k) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_) (tendsto_zero_iff_norm_tendsto_zero.mp
        (tendsto_sub_nhds_zero_iff.mpr hT_norm))
      have hp1 : (1 : ENNReal) ≠ 0 := one_ne_zero
      exact lp.norm_apply_le_norm hp1 (T (a (σ k)) - T z) k
    have hadd := hdiff0.add hTz_lim
    rw [zero_add] at hadd
    refine hadd.congr fun k ↦ ?_
    change (T (a (σ k)) - T z) k + (T z) k = (T (a (σ k))) k
    rw [lp.coeFn_sub, Pi.sub_apply, sub_add_cancel]
  have hdiag_ge (k : ℕ) : ε ≤ (T (a (σ k))) k := by
    change ε ≤ ofOrderedDual (g k) (a (σ k))
    have hdecomp : a (σ k) = (a (σ k))⁺ - (a (σ k))⁻ := (posPart_sub_negPart _).symm
    have hg1_neg : ofOrderedDual (g₁ k) (a (σ k))⁻ = 0 := by
      refine OrderedDual.carrierProj_apply_eq_zero_of_inf_eq_zero (hy₁0 k) F ?_
      rw [abs_of_nonneg (negPart_nonneg _), inf_comm]
      exact hy₁_disj_neg k
    have hg2_pos : ofOrderedDual (g₂ k) (a (σ k))⁺ = 0 := by
      refine OrderedDual.carrierProj_apply_eq_zero_of_inf_eq_zero (hy₂0 k) F ?_
      rw [abs_of_nonneg (posPart_nonneg _), inf_comm]
      exact hy₂_disj_pos k
    have hg1_ge : ofOrderedDual F (y₁ k) ≤
        ofOrderedDual (g₁ k) (a (σ k))⁺ := by
      have hp := nonneg_iff.mp (hg₁0 k) _ (sub_nonneg.mpr (hy₁_le_pos k))
      rw [map_sub] at hp
      have heq := OrderedDual.carrierProj_apply_of_mem_Icc (hy₁0 k) hF0 (hy₁0 k) le_rfl
      change ofOrderedDual (g₁ k) (y₁ k) = ofOrderedDual F (y₁ k) at heq
      linarith
    have hg2_ge : ofOrderedDual F (y₂ k) ≤
        ofOrderedDual (g₂ k) (a (σ k))⁻ := by
      have hp := nonneg_iff.mp (hg₂0 k) _ (sub_nonneg.mpr (hy₂_le_neg k))
      rw [map_sub] at hp
      have heq := OrderedDual.carrierProj_apply_of_mem_Icc (hy₂0 k) hF0 (hy₂0 k) le_rfl
      change ofOrderedDual (g₂ k) (y₂ k) = ofOrderedDual F (y₂ k) at heq
      linarith
    have hsplit : ofOrderedDual (g k) (a (σ k)) =
        ofOrderedDual (g₁ k) (a (σ k))⁺ +
          ofOrderedDual (g₂ k) (a (σ k))⁻ := by
      dsimp [g]
      conv_lhs => rw [hdecomp]
      rw [map_sub ofOrderedDual (g₁ k) (g₂ k), sub_apply, map_sub,
        map_sub, hg1_neg, hg2_pos, sub_zero, zero_sub, sub_neg_eq_add]
    rw [hsplit]
    calc ε ≤ ofOrderedDual F (y (σ k)) := hψ_est (σ k)
      _ = ofOrderedDual F (y₁ k) + ofOrderedDual F (y₂ k) := by
          rw [hy_split k, map_add]
      _ ≤ ofOrderedDual (g₁ k) (a (σ k))⁺ +
            ofOrderedDual (g₂ k) (a (σ k))⁻ := add_le_add hg1_ge hg2_ge
  have hle0 : ε ≤ 0 := ge_of_tendsto' hT_diag_lim hdiag_ge
  linarith

/-- If `A ⊆ E` is relatively weakly compact and `(x_n)` is a disjoint sequence in `solidHull A`,
then `x_n → 0` weakly (`thm:blo-disj-weak-compact-solid`(i)). -/
theorem tendsto_toWeakSpace_of_isDisjointSeq_mem_solidHull
    {A : Set E} (hA : IsCompact (closure (toWeakSpace ℝ E '' A)))
    {x : ℕ → E} (hx_disj : IsDisjointSeq x) (hx_mem : ∀ n, x n ∈ solidHull A) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) := by
  have habs := tendsto_toWeakSpace_abs_of_isDisjointSeq_mem_solidHull hA hx_disj hx_mem
  have h0 : (0 : WeakSpace ℝ E) = toWeakSpace ℝ E 0 := rfl
  rw [h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at habs ⊢
  intro f
  simp only [map_zero]
  let F : OrderedDual E := |toOrderedDual f|
  have hF_lim := habs (ofOrderedDual F)
  simp only [map_zero] at hF_lim
  refine squeeze_zero_norm (fun n ↦ ?_) hF_lim
  rw [Real.norm_eq_abs]
  exact abs_ofOrderedDual_apply_le (toOrderedDual f) (x n)

/-- If `(x_n)` is a weakly convergent disjoint sequence in `E`, then `|x_n| → 0` weakly
(`thm:blo-disj-weak-compact-solid`(ii)). -/
theorem tendsto_toWeakSpace_abs_of_isDisjointSeq_tendsto_toWeakSpace
    {x : ℕ → E} {x₀ : E} (hx_disj : IsDisjointSeq x)
    (hx_lim : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E x₀))) :
    Tendsto (fun n ↦ toWeakSpace ℝ E |x n|) atTop (𝓝 0) := by
  let A : Set E := insert x₀ (range x)
  have hA_comp : IsCompact (toWeakSpace ℝ E '' A) := by
    rw [show toWeakSpace ℝ E '' A =
        insert (toWeakSpace ℝ E x₀) (range fun n ↦ toWeakSpace ℝ E (x n)) by ext w; simp [A]]
    exact hx_lim.isCompact_insert_range
  have hA_cl : IsCompact (closure (toWeakSpace ℝ E '' A)) := by
    rw [hA_comp.isClosed.closure_eq]; exact hA_comp
  exact tendsto_toWeakSpace_abs_of_isDisjointSeq_mem_solidHull hA_cl hx_disj
    fun n ↦ ⟨x n, Set.mem_insert_of_mem x₀ (mem_range_self n), le_rfl⟩

/-- If `(x_n)` is a weakly convergent disjoint sequence in `E`, then `x_n → 0` weakly
(`thm:blo-disj-weak-compact-solid`(ii)). -/
theorem tendsto_toWeakSpace_of_isDisjointSeq_tendsto_toWeakSpace
    {x : ℕ → E} {x₀ : E} (hx_disj : IsDisjointSeq x)
    (hx_lim : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E x₀))) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) := by
  let A : Set E := insert x₀ (range x)
  have hA_comp : IsCompact (toWeakSpace ℝ E '' A) := by
    rw [show toWeakSpace ℝ E '' A =
        insert (toWeakSpace ℝ E x₀) (range fun n ↦ toWeakSpace ℝ E (x n)) by ext w; simp [A]]
    exact hx_lim.isCompact_insert_range
  have hA_cl : IsCompact (closure (toWeakSpace ℝ E '' A)) := by
    rw [hA_comp.isClosed.closure_eq]; exact hA_comp
  exact tendsto_toWeakSpace_of_isDisjointSeq_mem_solidHull hA_cl hx_disj
    fun n ↦ ⟨x n, Set.mem_insert_of_mem x₀ (mem_range_self n), le_rfl⟩

/-- **Positive Schur property characterization on disjoint sequences**: if
`HasPositiveSchurProperty E`, then every weakly convergent disjoint sequence in `E` converges to
`0` in norm. -/
theorem tendsto_zero_of_isDisjointSeq_tendsto_toWeakSpace_of_hasPositiveSchurProperty
    [hPSP : HasPositiveSchurProperty E] {x : ℕ → E} {x₀ : E} (hx_disj : IsDisjointSeq x)
    (hx_lim : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E x₀))) :
    Tendsto x atTop (𝓝 0) := by
  have habs_weak := tendsto_toWeakSpace_abs_of_isDisjointSeq_tendsto_toWeakSpace hx_disj hx_lim
  have habs_norm : Tendsto (fun n ↦ |x n|) atTop (𝓝 0) :=
    hPSP.tendsto_zero_of_nonneg_tendsto_toWeakSpace (fun _ ↦ abs_nonneg _) habs_weak
  rw [tendsto_zero_iff_norm_tendsto_zero] at habs_norm ⊢
  simpa only [norm_abs_eq_norm] using habs_norm

/-- Every Banach lattice with the positive Schur property has order-continuous norm
(`thm:blo-disj-weak-compact-solid`(iii)). -/
theorem hasOrderContinuousNorm_of_hasPositiveSchurProperty [CompleteSpace E]
    [hPSP : HasPositiveSchurProperty E] : HasOrderContinuousNorm E := by
  rw [← orderContinuousPart_eq_top_iff, Submodule.eq_top_iff']
  intro u
  rw [mem_orderContinuousPart_iff_disjoint_tendsto_zero]
  intro d hd_Icc hd_disj
  have hd_le_sum (s : Finset ℕ) : ∑ k ∈ s, d k ≤ |u| := by
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · simp [abs_nonneg u]
    · rw [sum_eq_sup'_of_isDisjointSeq hd_disj (fun k ↦ (hd_Icc k).1) hsne]
      exact Finset.sup'_le hsne d fun k _ ↦ (hd_Icc k).2
  have hd_weak : Tendsto (fun n ↦ toWeakSpace ℝ E (d n)) atTop (𝓝 0) := by
    have h0 : (0 : WeakSpace ℝ E) = toWeakSpace ℝ E 0 := rfl
    rw [h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    simp only [map_zero]
    let F : OrderedDual E := |toOrderedDual f|
    have hsum : Summable (fun n : ℕ ↦ |f (d n)|) := by
      refine summable_of_sum_le (fun _ ↦ abs_nonneg _) (c := ofOrderedDual F |u|)
        fun s ↦ ?_
      have h1 : ∑ k ∈ s, |f (d k)| ≤ ∑ k ∈ s, ofOrderedDual F (d k) :=
        Finset.sum_le_sum fun k _ ↦ by
          have h := abs_ofOrderedDual_apply_le (toOrderedDual f) (d k)
          rw [abs_of_nonneg (hd_Icc k).1] at h
          exact h
      have h2 : ∑ k ∈ s, ofOrderedDual F (d k) ≤ ofOrderedDual F |u| := by
        rw [← map_sum]
        have hp := nonneg_iff.mp (abs_nonneg (toOrderedDual f)) _
          (sub_nonneg.mpr (hd_le_sum s))
        rw [map_sub] at hp; linarith
      exact h1.trans h2
    have hlim_abs := hsum.tendsto_cofinite_zero.comp Nat.cofinite_eq_atTop.symm.le
    exact squeeze_zero_norm (fun n ↦ by rw [Real.norm_eq_abs]; rfl) hlim_abs
  exact tendsto_zero_iff_norm_tendsto_zero.mp
    (hPSP.tendsto_zero_of_nonneg_tendsto_toWeakSpace (fun n ↦ (hd_Icc n).1) hd_weak)

end WeakCompactSolidDisjoint

end BanachLattice

end PaperLib
