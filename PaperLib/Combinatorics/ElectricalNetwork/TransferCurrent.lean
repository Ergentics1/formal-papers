/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.IncidenceRank
public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import PaperLib.Probability.RandomWalk.SpanningTreeLaw.Kirchhoff
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Positivity

/-!
# The Transfer-Current Theorem and Determinantal Negative Dependence for WUSTs

The Burton--Pemantle transfer-current theorem for weighted uniform spanning trees (WUSTs) on
finite connected simple graphs `G : SimpleGraph V` with positive edge weights `w : Sym2 V → ℝ`,
connecting `SimpleGraph.wustEdgeProb` from
`PaperLib.Probability.RandomWalk.SpanningTreeLaw.Kirchhoff`, the Moore--Penrose effective
resistance `ElectricalNetwork.ResistorNetwork.mpEffectiveResistance` from
`PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance`, and edge-indicator covariance
domination in the Loewner order.

## Main declarations

- `SimpleGraph.resistorNetworkOfWeight`,
  `SimpleGraph.laplacianMatrix_resistorNetworkOfWeight_eq_weightedLapMatrix`: canonical
  `ElectricalNetwork.ResistorNetwork V` induced by `(G, w)` whose matrix Laplacian coincides with
  `G.edgeWeightedLapMatrix w`.
- `SimpleGraph.edgeSrc`, `SimpleGraph.edgeDst`: deterministic orientation of unordered edges
  `e ∈ G.edgeFinset` (from `(Quot.out e).1` to `(Quot.out e).2`).
- `SimpleGraph.slackEdgeIncidence`, `SimpleGraph.groundedLapMatrix_eq_incidence_mul`:
  reduced directed edge--vertex incidence matrix `B_red` relative to root `r : V` and normal-form
  factorization `L_red = B_red * diagonal w * B_redᵀ`.
- `SimpleGraph.transferCurrentMatrix`, `SimpleGraph.isHermitian_transferCurrentMatrix`,
  `SimpleGraph.posSemidef_transferCurrentMatrix`: the transfer-current kernel
  `M = diag(√w) * B_redᵀ * L_red⁻¹ * B_red * diag(√w)` and its symmetry and positive
  semidefiniteness.
- `SimpleGraph.transferCurrentMatrix_apply`,
  `SimpleGraph.transferCurrentMatrix_eq_pseudoInverse_pairing`: entrywise expression
  `M_{e,f} = √(w_e w_f) * δ_eᵀ L_N⁺ δ_f` in terms of the full Laplacian's Moore--Penrose
  pseudoinverse.
- `SimpleGraph.wustEdgeProb_eq_mul_mpEffectiveResistance`,
  `SimpleGraph.transferCurrentMatrix_diag_eq_wustEdgeProb`: Kirchhoff--Foster identification
  `M_{e,e} = ℙ(e ∈ T) = w_e R_eff(e)`.
- `SimpleGraph.wustPairProb`, `SimpleGraph.wustPairProb_eq_det`,
  `SimpleGraph.wustCovMatrix`, `SimpleGraph.wustCovMatrix_eq_diagonal_sub_hadamard`,
  `SimpleGraph.wustCovMatrix_le_diagonal`: exact determinantal pair correlation
  `ℙ(e, f ∈ T) = M_{e,e} M_{f,f} - M_{e,f}^2` for `e ≠ f`, covariance identity
  `Cov(X) = diag(p) - M ⊙ M`, and Loewner covariance domination `Cov(X) ≤ diag(p)`.
-/

public section

open Matrix ElectricalNetwork
open scoped MatrixOrder

namespace SimpleGraph

section ResistorNetworkBridge

variable {V : Type*}

/-- Resistor network on `V` induced by `(G, w)` with nonnegative-clamped symmetric conductances
`if G.Adj x y then max 0 (w s(x, y)) else 0`. Kept self-contained alongside `Kirchhoff`. -/
noncomputable def resistorNetworkOfWeight (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    ResistorNetwork V where
  conductance x y := @ite ℝ (G.Adj x y) (Classical.propDecidable _) (max 0 (w s(x, y))) 0
  conductance_nonneg x y := by
    classical
    by_cases h : G.Adj x y
    · simp only [h, ↓reduceIte]; exact le_max_left 0 _
    · simp only [h, ↓reduceIte, le_refl]
  conductance_symm x y := by
    classical
    by_cases h : G.Adj x y
    · simp only [h, h.symm, ↓reduceIte, Sym2.eq_swap]
    · have h' : ¬ G.Adj y x := fun hyx ↦ h hyx.symm
      simp only [h, h', ↓reduceIte]
  conductance_self x := by classical simp only [G.loopless.irrefl x, ↓reduceIte]

/-- Definitional expansion of `(G.resistorNetworkOfWeight w).conductance`. -/
theorem resistorNetworkOfWeight_conductance (G : SimpleGraph V) (w : Sym2 V → ℝ) (x y : V) :
    (G.resistorNetworkOfWeight w).conductance x y =
      @ite ℝ (G.Adj x y) (Classical.propDecidable _) (max 0 (w s(x, y))) 0 := by
  rw [resistorNetworkOfWeight]

@[simp, grind =]
theorem resistorNetworkOfWeight_conductance_of_adj {G : SimpleGraph V} {w : Sym2 V → ℝ} {x y : V}
    (h : G.Adj x y) :
    (G.resistorNetworkOfWeight w).conductance x y = max 0 (w s(x, y)) := by
  classical rw [resistorNetworkOfWeight_conductance]; simp only [h, ↓reduceIte]

@[simp, grind =]
theorem resistorNetworkOfWeight_conductance_of_not_adj {G : SimpleGraph V} (w : Sym2 V → ℝ)
    {x y : V} (h : ¬ G.Adj x y) :
    (G.resistorNetworkOfWeight w).conductance x y = 0 := by
  classical rw [resistorNetworkOfWeight_conductance]; simp only [h, ↓reduceIte]

/-- When `w > 0` on `G.edgeSet`, `(G.resistorNetworkOfWeight w).Connected ↔ G.Connected`. -/
theorem connected_resistorNetworkOfWeight_iff (G : SimpleGraph V) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) :
    (G.resistorNetworkOfWeight w).Connected ↔ G.Connected := by
  rw [ResistorNetwork.connected_iff]
  suffices (G.resistorNetworkOfWeight w).supportGraph = G by rw [this]
  ext x y
  rw [ResistorNetwork.supportGraph_adj]
  by_cases h : G.Adj x y
  · rw [resistorNetworkOfWeight_conductance_of_adj h,
      max_eq_right (hw _ (G.mem_edgeSet.mpr h)).le]
    exact iff_of_true (hw _ (G.mem_edgeSet.mpr h)) h
  · rw [resistorNetworkOfWeight_conductance_of_not_adj w h]
    exact iff_of_false (lt_irrefl 0) h

/-- For nonnegative weights on `G.edgeSet`, `(G.resistorNetworkOfWeight w).laplacianMatrix` equals
`G.edgeWeightedLapMatrix w`. -/
theorem laplacianMatrix_resistorNetworkOfWeight_eq_weightedLapMatrix [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) :
    (G.resistorNetworkOfWeight w).laplacianMatrix = G.edgeWeightedLapMatrix w := by
  classical
  ext a b
  rw [ResistorNetwork.laplacianMatrix_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, weightedLapMatrix_apply_self]
    rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset a))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hadj : G.Adj a k := (G.mem_neighborFinset a k).mp hk
      rw [resistorNetworkOfWeight_conductance_of_adj hadj,
        max_eq_right (hw _ (G.mem_edgeSet.mpr hadj))]
    · intro k _ hk
      have hnadj : ¬ G.Adj a k := fun h ↦ hk ((G.mem_neighborFinset a k).mpr h)
      exact resistorNetworkOfWeight_conductance_of_not_adj w hnadj
  · simp only [hab, ↓reduceIte, edgeWeightedLapMatrix_apply_of_ne G w hab]
    by_cases hadj : G.Adj a b
    · simp only [hadj, ↓reduceIte, resistorNetworkOfWeight_conductance_of_adj hadj,
        max_eq_right (hw _ (G.mem_edgeSet.mpr hadj))]
    · simp only [hadj, ↓reduceIte, resistorNetworkOfWeight_conductance_of_not_adj w hadj, neg_zero]

end ResistorNetworkBridge

section OrientationAndIncidence

variable {V : Type*}

/-- Canonical first endpoint of an unordered pair `e : Sym2 V` via `Quot.out`. -/
noncomputable def edgeSrc (e : Sym2 V) : V := (Quot.out e).1

/-- Canonical second endpoint of an unordered pair `e : Sym2 V` via `Quot.out`. -/
noncomputable def edgeDst (e : Sym2 V) : V := (Quot.out e).2

theorem edgeSrc_def (e : Sym2 V) : edgeSrc e = (Quot.out e).1 := by rw [edgeSrc]

theorem edgeDst_def (e : Sym2 V) : edgeDst e = (Quot.out e).2 := by rw [edgeDst]

/-- The canonical unordered pair `s(edgeSrc e, edgeDst e)` recovers `e`. -/
@[simp, grind =]
theorem s_edgeSrc_edgeDst (e : Sym2 V) : s(edgeSrc e, edgeDst e) = e := by
  change Quot.mk _ (Quot.out e) = e
  exact Quot.out_eq e

/-- For an edge `e ∈ G.edgeSet`, its canonical endpoints are adjacent in `G`. -/
theorem adj_edgeSrc_edgeDst {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    G.Adj (edgeSrc e) (edgeDst e) := by
  rw [← G.mem_edgeSet, s_edgeSrc_edgeDst]
  exact he

/-- For an edge `e ∈ G.edgeSet`, its canonical endpoints are distinct. -/
theorem edgeSrc_ne_edgeDst {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    edgeSrc e ≠ edgeDst e :=
  (adj_edgeSrc_edgeDst he).ne

variable [DecidableEq V]

/-- Full directed edge--vertex incidence matrix `B ∈ ℝ^{V × G.edgeFinset}` whose column `e` is
`e_{edgeDst e} - e_{edgeSrc e}`. -/
noncomputable def edgeIncidenceMatrix (G : SimpleGraph V) [Fintype G.edgeSet] :
    Matrix V G.edgeFinset ℝ :=
  directedIncidenceMatrix (fun e : G.edgeFinset ↦ edgeSrc e.1) (fun e : G.edgeFinset ↦ edgeDst e.1)

theorem edgeIncidenceMatrix_def (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeIncidenceMatrix =
      directedIncidenceMatrix (fun e : G.edgeFinset ↦ edgeSrc e.1)
        (fun e : G.edgeFinset ↦ edgeDst e.1) := by rw [edgeIncidenceMatrix]

@[simp, grind =]
theorem edgeIncidenceMatrix_apply (G : SimpleGraph V) [Fintype G.edgeSet]
    (v : V) (e : G.edgeFinset) :
    G.edgeIncidenceMatrix v e =
      (if v = edgeDst e.1 then (1 : ℝ) else 0) - (if v = edgeSrc e.1 then 1 else 0) := by
  rw [edgeIncidenceMatrix_def, directedIncidenceMatrix_apply]

/-- Root-deleted transposed edge incidence matrix `B_red ∈ ℝ^{G.edgeFinset × {x // x ≠ r}}`. -/
noncomputable def slackEdgeIncidence (G : SimpleGraph V) [Fintype G.edgeSet] (r : V) :
    Matrix G.edgeFinset {x : V // x ≠ r} ℝ :=
  slackDeletedIncidence (fun e : G.edgeFinset ↦ edgeSrc e.1)
    (fun e : G.edgeFinset ↦ edgeDst e.1) r

theorem slackEdgeIncidence_def (G : SimpleGraph V) [Fintype G.edgeSet] (r : V) :
    G.slackEdgeIncidence r =
      slackDeletedIncidence (fun e : G.edgeFinset ↦ edgeSrc e.1)
        (fun e : G.edgeFinset ↦ edgeDst e.1) r := by rw [slackEdgeIncidence]

@[simp, grind =]
theorem slackEdgeIncidence_apply (G : SimpleGraph V) [Fintype G.edgeSet] (r : V)
    (e : G.edgeFinset) (x : {v : V // v ≠ r}) :
    G.slackEdgeIncidence r e x =
      (if x.1 = edgeDst e.1 then (1 : ℝ) else 0) - (if x.1 = edgeSrc e.1 then 1 else 0) := by
  rw [slackEdgeIncidence_def, slackDeletedIncidence_apply]

variable [Fintype V]

omit [Fintype V] [DecidableEq V] in
/-- When `G` is connected, the multigraph formed by the canonical orientation of `G.edgeFinset`
is connected. -/
theorem connected_toMultigraph_edgeSet {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) :
    (toMultigraph (fun e : G.edgeFinset ↦ edgeSrc e.1)
      (fun e : G.edgeFinset ↦ edgeDst e.1)).Connected := by
  let M := toMultigraph (fun e : G.edgeFinset ↦ edgeSrc e.1)
    (fun e : G.edgeFinset ↦ edgeDst e.1)
  rw [Graph.connected_iff_forall_reachable]
  obtain ⟨v₀⟩ := hG.nonempty
  have hreach : ∀ a b : V, G.Reachable a b → M.Reachable a b := by
    intro a b hab
    obtain ⟨p⟩ := hab
    induction p with
    | nil => exact Graph.Reachable.refl (Set.mem_univ _)
    | @cons a b c hab' _ ih =>
      let e : G.edgeFinset := ⟨s(a, b), (G.mem_edgeFinset).mpr (G.mem_edgeSet.mpr hab')⟩
      have heq : s(edgeSrc e.1, edgeDst e.1) = s(a, b) := s_edgeSrc_edgeDst e.1
      have heq' := Sym2.eq_iff.mp heq
      have hlink : M.IsLink e a b := by
        rcases heq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
      exact hlink.reachable.trans ih
  exact ⟨⟨v₀, Set.mem_univ _⟩, fun x y _ _ ↦ hreach x y (hG.preconnected x y)⟩

/-- On a connected graph, `G.slackEdgeIncidence r` has trivial kernel. -/
theorem mulVec_slackEdgeIncidence_eq_zero {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (r : V) {φ : {x : V // x ≠ r} → ℝ}
    (hφ : G.slackEdgeIncidence r *ᵥ φ = 0) : φ = 0 :=
  mulVec_slackDeletedIncidence_eq_zero (connected_toMultigraph_edgeSet hG) r (by
    rw [← slackEdgeIncidence_def]; exact hφ)

/-- Factoring the weighted Laplacian of `G` via `B` and `w`:
`G.edgeWeightedLapMatrix w = B * diagonal (fun e ↦ w e.1) * Bᵀ`. -/
theorem weightedLapMatrix_eq_edgeIncidence_mul (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : Sym2 V → ℝ) :
    G.edgeWeightedLapMatrix w =
      G.edgeIncidenceMatrix * Matrix.diagonal (fun e : G.edgeFinset ↦ w e.1) *
        G.edgeIncidenceMatrixᵀ := by
  classical
  have h1 : ∀ x y : V,
      (G.edgeIncidenceMatrix * Matrix.diagonal (fun e : G.edgeFinset ↦ w e.1) *
        G.edgeIncidenceMatrixᵀ) x y =
        ∑ e : G.edgeFinset, w e.1 * (G.edgeIncidenceMatrix x e * G.edgeIncidenceMatrix y e) := by
    intro x y
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, transpose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun e _ ↦ by ring
  have h2 : ∀ e : G.edgeFinset, ∀ x y : V,
      G.edgeIncidenceMatrix x e * G.edgeIncidenceMatrix y e =
        rankOnePair (edgeDst e.1) (edgeSrc e.1) x y := by
    intro e x y
    simp only [edgeIncidenceMatrix_apply, rankOnePair_apply]
  have hinc : ∀ x y : V,
      (∑ e : G.edgeFinset, w e.1 * (G.edgeIncidenceMatrix x e * G.edgeIncidenceMatrix y e)) =
        (∑ e ∈ G.edgeFinset, w e • rankOnePairSym2 e) x y := by
    intro x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.sum_attach G.edgeFinset]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [h2 e x y, ← rankOnePairSym2_mk (edgeDst e.1) (edgeSrc e.1), Sym2.eq_swap,
      s_edgeSrc_edgeDst]
  have hL : G.edgeWeightedLapMatrix w = ∑ e ∈ G.edgeFinset, w e • rankOnePairSym2 e := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      rw [weightedLapMatrix_apply_self, Matrix.sum_apply]
      have hedge_map : ∑ e ∈ G.edgeFinset, (w e • rankOnePairSym2 e) x x =
          ∑ e ∈ G.edgeFinset, (if x ∈ e then w e else 0) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have heS : e ∈ G.edgeSet := Set.mem_toFinset.mp he
        have hne := edgeSrc_ne_edgeDst heS
        have he_eq : e = s(edgeSrc e, edgeDst e) := (s_edgeSrc_edgeDst e).symm
        rw [he_eq]
        simp only [Matrix.smul_apply, smul_eq_mul, rankOnePairSym2_mk, rankOnePair_apply,
          Sym2.mem_iff]
        by_cases h1 : x = edgeSrc e <;> by_cases h2 : x = edgeDst e
        · exfalso; exact hne (h1.symm.trans h2)
        · simp [h1, hne]
        · simp [h2, hne.symm]
        · simp [h1, h2]
      rw [hedge_map, ← Finset.sum_filter]
      refine (Finset.sum_nbij'
        (fun e ↦ if x = edgeSrc e then edgeDst e else edgeSrc e)
        (fun z ↦ s(x, z))
        (fun e he ↦ ?_) (fun z hz ↦ ?_) (fun e he ↦ ?_) (fun z hz ↦ ?_)
        (fun e he ↦ ?_)).symm
      · rw [Finset.mem_filter] at he
        have heS : e ∈ G.edgeSet := Set.mem_toFinset.mp he.1
        have hadj := adj_edgeSrc_edgeDst heS
        have hmem := he.2
        rw [← s_edgeSrc_edgeDst e, Sym2.mem_iff] at hmem
        rcases hmem with hx | hx
        · subst hx
          simp only [↓reduceIte, G.mem_neighborFinset]
          exact hadj
        · have hne := (edgeSrc_ne_edgeDst heS).symm
          subst hx
          simp only [hne, ↓reduceIte, G.mem_neighborFinset]
          exact hadj.symm
      · have hadj := (G.mem_neighborFinset x z).mp hz
        rw [Finset.mem_filter, Sym2.mem_iff]
        exact ⟨Set.mem_toFinset.mpr ((G.mem_edgeSet).mpr hadj), Or.inl rfl⟩
      · rw [Finset.mem_filter] at he
        have heS : e ∈ G.edgeSet := Set.mem_toFinset.mp he.1
        have hmem := he.2
        rw [← s_edgeSrc_edgeDst e, Sym2.mem_iff] at hmem
        rcases hmem with hx | hx
        · subst hx
          simp only [↓reduceIte, s_edgeSrc_edgeDst]
        · have hne := (edgeSrc_ne_edgeDst heS).symm
          subst hx
          simp only [hne, ↓reduceIte]
          rw [Sym2.eq_swap, s_edgeSrc_edgeDst]
      · have hadj := (G.mem_neighborFinset x z).mp hz
        have heq := s_edgeSrc_edgeDst s(x, z)
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1]
          simp only [↓reduceIte, h2]
        · have hne' : x ≠ z := hadj.ne
          rw [h1]
          simp only [hne', ↓reduceIte]
      · rw [Finset.mem_filter] at he
        have heS : e ∈ G.edgeSet := Set.mem_toFinset.mp he.1
        have hmem := he.2
        rw [← s_edgeSrc_edgeDst e, Sym2.mem_iff] at hmem
        rcases hmem with hx | hx
        · subst hx
          simp only [↓reduceIte, s_edgeSrc_edgeDst]
        · have hne := (edgeSrc_ne_edgeDst heS).symm
          subst hx
          simp only [hne, ↓reduceIte]
          rw [Sym2.eq_swap, s_edgeSrc_edgeDst]
    · rw [edgeWeightedLapMatrix_apply_of_ne G w hxy, Matrix.sum_apply]
      have hterm : ∀ e ∈ G.edgeFinset, (w e • rankOnePairSym2 e) x y =
          if e = s(x, y) then -w e else 0 := by
        intro e he
        have hne := edgeSrc_ne_edgeDst (Set.mem_toFinset.mp he)
        have heq : e = s(edgeSrc e, edgeDst e) := (s_edgeSrc_edgeDst e).symm
        rw [heq]
        simp only [Matrix.smul_apply, smul_eq_mul, rankOnePairSym2_mk, rankOnePair_apply]
        have hpair : s(edgeSrc e, edgeDst e) = s(x, y) ↔
            (edgeSrc e = x ∧ edgeDst e = y) ∨ (edgeSrc e = y ∧ edgeDst e = x) := Sym2.eq_iff
        by_cases hsplit : (edgeSrc e = x ∧ edgeDst e = y) ∨ (edgeSrc e = y ∧ edgeDst e = x)
        · have hcond : s(edgeSrc e, edgeDst e) = s(x, y) := hpair.mpr hsplit
          simp only [hcond, ↓reduceIte]
          rcases hsplit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [hne, hne.symm]
          · simp [hne, hne.symm]
        · have hcond : s(edgeSrc e, edgeDst e) ≠ s(x, y) := mt hpair.mp hsplit
          simp only [hcond, ↓reduceIte]
          by_cases hx : x = edgeDst e ∨ x = edgeSrc e
          · by_cases hy : y = edgeDst e ∨ y = edgeSrc e
            · exfalso
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · exact hxy rfl
              · exact hsplit (Or.inr ⟨rfl, rfl⟩)
              · exact hsplit (Or.inl ⟨rfl, rfl⟩)
              · exact hxy rfl
            · push Not at hy
              simp [hy.1, hy.2]
          · push Not at hx
            simp [hx.1, hx.2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hadj : G.Adj x y
      · have hmem : s(x, y) ∈ G.edgeFinset := (G.mem_edgeFinset).mpr hadj
        simp [hmem, hadj]
      · have hmem : s(x, y) ∉ G.edgeFinset := fun hm ↦ hadj ((G.mem_edgeFinset).mp hm)
        simp [hmem, hadj]
  ext x y
  rw [h1 x y, hinc x y, hL]

/-- Reindex `{x : V // x ≠ r}` to `{x : V // x ∉ ({r} : Set V)}`. -/
@[expose] def neEquivNotMem (r : V) : {x : V // x ≠ r} ≃ {x : V // x ∉ ({r} : Set V)} where
  toFun x := ⟨x.1, Set.mem_singleton_iff.not.mpr x.2⟩
  invFun x := ⟨x.1, Set.mem_singleton_iff.not.mp x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype V] [DecidableEq V] in
theorem neEquivNotMem_apply (r : V) (x : {x : V // x ≠ r}) :
    (neEquivNotMem r x).1 = x.1 := rfl

omit [Fintype V] [DecidableEq V] in
theorem neEquivNotMem_symm_apply (r : V) (x : {x : V // x ∉ ({r} : Set V)}) :
    ((neEquivNotMem r).symm x).1 = x.1 := rfl

/-- Normal-form factorization of the singleton-grounded Laplacian:
`G.setGroundedLapMatrix w {r} = (B_redᵀ * diagonal w * B_red).submatrix ...`. -/
theorem groundedLapMatrix_eq_incidence_mul (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : Sym2 V → ℝ) (r : V) :
    G.setGroundedLapMatrix w {r} =
      ((G.slackEdgeIncidence r)ᵀ * Matrix.diagonal (fun e : G.edgeFinset ↦ w e.1) *
        G.slackEdgeIncidence r).submatrix (neEquivNotMem r).symm (neEquivNotMem r).symm := by
  ext x y
  have h1 := congrFun (congrFun (weightedLapMatrix_eq_edgeIncidence_mul G w) x.1) y.1
  rw [groundedLapMatrix_apply, h1]
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply, transpose_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, slackEdgeIncidence_apply,
    edgeIncidenceMatrix_apply]
  rfl

omit [DecidableEq V] in
/-- When `0 ≤ w` on `G.edgeSet`, the singleton-grounded Laplacian is positive semidefinite. -/
theorem posSemidef_groundedLapMatrix_singleton {G : SimpleGraph V}
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (r : V) :
    (G.setGroundedLapMatrix w {r}).PosSemidef := by
  classical
  rw [groundedLapMatrix_eq_incidence_mul G w r]
  have hd : (Matrix.diagonal (fun e : G.edgeFinset ↦ w e.1)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun e ↦ hw e.1 (Set.mem_toFinset.mp e.2)
  have hsub : ((G.slackEdgeIncidence r)ᵀ * Matrix.diagonal (fun e : G.edgeFinset ↦ w e.1) *
      G.slackEdgeIncidence r).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hd.conjTranspose_mul_mul_same (G.slackEdgeIncidence r)
  exact hsub.submatrix (neEquivNotMem r).symm

omit [DecidableEq V] in
/-- When `G` is connected and `0 < w` on `G.edgeSet`, the singleton-grounded Laplacian is positive
definite. -/
theorem posDef_groundedLapMatrix_singleton {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (r : V) :
    (G.setGroundedLapMatrix w {r}).PosDef := by
  classical
  rw [groundedLapMatrix_eq_incidence_mul G w r]
  have hpd : ((G.slackEdgeIncidence r)ᵀ * Matrix.diagonal (fun e : G.edgeFinset ↦ w e.1) *
      G.slackEdgeIncidence r).PosDef :=
    posDef_transpose_mul_diagonal_mul
      (fun φ hφ ↦ mulVec_slackEdgeIncidence_eq_zero hG r hφ)
      (fun e ↦ hw e.1 (Set.mem_toFinset.mp e.2))
  exact hpd.submatrix (neEquivNotMem r).symm.injective

end OrientationAndIncidence

section TransferCurrentMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Reindexing helper for `L_red⁻¹` along `{x // x ≠ r} ≃ {x // x ∉ ({r} : Set V)}`. -/
private noncomputable def groundedLapInvReindexed (G : SimpleGraph V) (w : Sym2 V → ℝ) (r : V) :
    Matrix {x : V // x ≠ r} {x : V // x ≠ r} ℝ :=
  (G.setGroundedLapMatrix w {r})⁻¹.submatrix (neEquivNotMem r) (neEquivNotMem r)

private lemma groundedLapInvReindexed_isHermitian {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (r : V) :
    (groundedLapInvReindexed G w r).IsHermitian := by
  have hLpd := posDef_groundedLapMatrix_singleton hG hw r
  exact hLpd.inv.isHermitian.submatrix (neEquivNotMem r)

private lemma groundedLapInvReindexed_posSemidef {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (r : V) :
    (groundedLapInvReindexed G w r).PosSemidef := by
  have hLpd := posDef_groundedLapMatrix_singleton hG hw r
  exact hLpd.inv.posSemidef.submatrix (neEquivNotMem r)

private lemma groundedLapInvReindexed_eq_submatrix_inv (G : SimpleGraph V) [Fintype G.edgeSet]
    (hG : G.Connected) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (r : V) :
    groundedLapInvReindexed G w r =
      ((G.slackEdgeIncidence r)ᵀ * Matrix.diagonal (fun e : G.edgeFinset ↦ w e.1) *
        G.slackEdgeIncidence r)⁻¹ := by
  classical
  let K : Matrix {x : V // x ≠ r} {x : V // x ≠ r} ℝ :=
    (G.slackEdgeIncidence r)ᵀ * Matrix.diagonal (fun e : G.edgeFinset ↦ w e.1) *
      G.slackEdgeIncidence r
  have hLpd : (G.setGroundedLapMatrix w {r}).PosDef := posDef_groundedLapMatrix_singleton hG hw r
  let _ : Invertible (G.setGroundedLapMatrix w {r}) := hLpd.isUnit.invertible
  have hKpd : K.PosDef := posDef_transpose_mul_diagonal_mul
    (fun φ hφ ↦ mulVec_slackEdgeIncidence_eq_zero hG r hφ)
    (fun e ↦ hw e.1 (Set.mem_toFinset.mp e.2))
  let _ : Invertible K := hKpd.isUnit.invertible
  have hLK : G.setGroundedLapMatrix w {r} =
      K.submatrix (neEquivNotMem r).symm (neEquivNotMem r).symm :=
    groundedLapMatrix_eq_incidence_mul G w r
  have hmul : K * groundedLapInvReindexed G w r = 1 := by
    ext a b
    have h1 := congrFun (congrFun (Matrix.mul_inv_of_invertible (G.setGroundedLapMatrix w {r}))
      (neEquivNotMem r a)) (neEquivNotMem r b)
    rw [Matrix.mul_apply, Matrix.one_apply] at h1 ⊢
    have hsum := Equiv.sum_comp (neEquivNotMem r) (fun c ↦
      (G.setGroundedLapMatrix w {r}) (neEquivNotMem r a) c * (G.setGroundedLapMatrix w {r})⁻¹ c
        (neEquivNotMem r b))
    rw [← hsum] at h1
    simp only [groundedLapInvReindexed, Matrix.submatrix_apply] at h1 ⊢
    have hKa : ∀ c : {x : V // x ≠ r},
        (G.setGroundedLapMatrix w {r}) (neEquivNotMem r a) (neEquivNotMem r c) = K a c := by
      intro c; rw [hLK]; rfl
    have hLHS : (∑ c : {x : V // x ≠ r}, K a c *
          (G.setGroundedLapMatrix w {r})⁻¹ (neEquivNotMem r c) (neEquivNotMem r b)) =
        ∑ c : {x : V // x ≠ r},
          (G.setGroundedLapMatrix w {r}) (neEquivNotMem r a) (neEquivNotMem r c) *
            (G.setGroundedLapMatrix w {r})⁻¹ (neEquivNotMem r c) (neEquivNotMem r b) :=
      Finset.sum_congr rfl fun c _ ↦ by rw [hKa c]
    rw [hLHS, h1]
    have hiff : neEquivNotMem r a = neEquivNotMem r b ↔ a = b := (neEquivNotMem r).apply_eq_iff_eq
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]
    · simp only [hab, ↓reduceIte, mt hiff.mp hab]
  have hinv := congrArg (fun M ↦ K⁻¹ * M) hmul
  rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul, Matrix.mul_one] at hinv
  exact hinv

/-- The weighted transfer-current matrix `M ∈ ℝ^{G.edgeFinset × G.edgeFinset}` grounded at `r : V`:
`M = diag(√w) * B_red * L_red⁻¹ * B_redᵀ * diag(√w)`. -/
noncomputable def transferCurrentMatrix (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : Sym2 V → ℝ) (r : V) : Matrix G.edgeFinset G.edgeFinset ℝ :=
  let D : Matrix G.edgeFinset G.edgeFinset ℝ :=
    Matrix.diagonal (fun e : G.edgeFinset ↦ Real.sqrt (w e.1))
  let B : Matrix G.edgeFinset {x : V // x ≠ r} ℝ := G.slackEdgeIncidence r
  D * B * groundedLapInvReindexed G w r * Bᵀ * D

theorem transferCurrentMatrix_def (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : Sym2 V → ℝ) (r : V) :
    G.transferCurrentMatrix w r =
      Matrix.diagonal (fun e : G.edgeFinset ↦ Real.sqrt (w e.1)) *
        G.slackEdgeIncidence r *
        ((G.setGroundedLapMatrix w {r})⁻¹.submatrix (neEquivNotMem r) (neEquivNotMem r)) *
        (G.slackEdgeIncidence r)ᵀ *
        Matrix.diagonal (fun e : G.edgeFinset ↦ Real.sqrt (w e.1)) := by
  rw [transferCurrentMatrix]; rfl

private lemma diagonal_mul_mat_mul_diagonal_apply {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (d₁ : m → ℝ) (A : Matrix m n ℝ) (d₂ : n → ℝ) (i : m) (j : n) :
    (Matrix.diagonal d₁ * A * Matrix.diagonal d₂) i j = d₁ i * A i j * d₂ j := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

private lemma transferCurrentMatrix_apply_aux (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : Sym2 V → ℝ) (r : V) (e f : G.edgeFinset) :
    G.transferCurrentMatrix w r e f = Real.sqrt (w e.1) *
      (G.slackEdgeIncidence r * groundedLapInvReindexed G w r * (G.slackEdgeIncidence r)ᵀ) e f *
      Real.sqrt (w f.1) := by
  rw [transferCurrentMatrix_def]
  change (Matrix.diagonal (fun g : G.edgeFinset ↦ Real.sqrt (w g.1)) *
    G.slackEdgeIncidence r * groundedLapInvReindexed G w r * (G.slackEdgeIncidence r)ᵀ *
    Matrix.diagonal (fun g : G.edgeFinset ↦ Real.sqrt (w g.1))) e f = _
  rw [Matrix.mul_assoc (Matrix.diagonal _ * G.slackEdgeIncidence r)
    (groundedLapInvReindexed G w r) (G.slackEdgeIncidence r)ᵀ]
  rw [Matrix.mul_assoc (Matrix.diagonal _) (G.slackEdgeIncidence r)
    (groundedLapInvReindexed G w r * (G.slackEdgeIncidence r)ᵀ)]
  rw [← Matrix.mul_assoc (G.slackEdgeIncidence r) (groundedLapInvReindexed G w r)
    (G.slackEdgeIncidence r)ᵀ]
  exact diagonal_mul_mat_mul_diagonal_apply _ _ _ e f

/-- The weighted transfer-current matrix is symmetric (Hermitian). -/
theorem isHermitian_transferCurrentMatrix {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (r : V) :
    (G.transferCurrentMatrix w r).IsHermitian := by
  have hLinv_H : (groundedLapInvReindexed G w r).IsHermitian :=
    groundedLapInvReindexed_isHermitian hG hw r
  rw [transferCurrentMatrix_def, Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
  have hLt : (groundedLapInvReindexed G w r)ᵀ = groundedLapInvReindexed G w r := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hLinv_H.eq
  have hbody : (Matrix.diagonal (fun e : G.edgeFinset ↦ Real.sqrt (w e.1)) *
      (G.slackEdgeIncidence r * ((groundedLapInvReindexed G w r)ᵀ *
        ((G.slackEdgeIncidence r)ᵀ *
          Matrix.diagonal (fun e : G.edgeFinset ↦ Real.sqrt (w e.1)))))) =
      Matrix.diagonal (fun e : G.edgeFinset ↦ Real.sqrt (w e.1)) *
        G.slackEdgeIncidence r *
        ((G.setGroundedLapMatrix w {r})⁻¹.submatrix (neEquivNotMem r) (neEquivNotMem r)) *
        (G.slackEdgeIncidence r)ᵀ *
        Matrix.diagonal (fun e : G.edgeFinset ↦ Real.sqrt (w e.1)) := by
    rw [hLt]
    simp only [groundedLapInvReindexed, Matrix.mul_assoc]
  exact hbody

/-- The weighted transfer-current matrix is positive semidefinite. -/
theorem posSemidef_transferCurrentMatrix {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (r : V) :
    (G.transferCurrentMatrix w r).PosSemidef := by
  have hLinv : (groundedLapInvReindexed G w r).PosSemidef :=
    groundedLapInvReindexed_posSemidef hG hw r
  let U : Matrix {x : V // x ≠ r} G.edgeFinset ℝ :=
    (G.slackEdgeIncidence r)ᵀ * Matrix.diagonal (fun e : G.edgeFinset ↦ Real.sqrt (w e.1))
  have hM : G.transferCurrentMatrix w r = Uᴴ * groundedLapInvReindexed G w r * U := by
    rw [transferCurrentMatrix_def]
    simp only [U, groundedLapInvReindexed, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [hM]
  exact hLinv.conjTranspose_mul_mul_same U

/-- Link between `groundedLapMatrix⁻¹` and `ResistorNetwork.laplacianMatrix.hermitianPseudoInverse`
on zero-sum vectors `d`. -/
private lemma groundedLapMatrix_inv_mulVec_eq_pseudoInverse (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) (hG : G.Connected) (r : V) (d : V → ℝ)
    (hd : ∑ x : V, d x = 0) :
    let d' : {x : V // x ≠ r} → ℝ := fun x ↦ d x.1
    let N := G.resistorNetworkOfWeight w
    ∀ x : {v : V // v ≠ r},
      (groundedLapInvReindexed G w r *ᵥ d') x =
        N.laplacianMatrix.hermitianPseudoInverse.mulVec d x.1 -
          N.laplacianMatrix.hermitianPseudoInverse.mulVec d r := by
  classical
  intro d' N x
  have hw0 : ∀ e ∈ G.edgeSet, 0 ≤ w e := fun e he ↦ (hw e he).le
  have hconnN : N.Connected := (connected_resistorNetworkOfWeight_iff G hw).mpr hG
  have hLN : N.laplacianMatrix = G.edgeWeightedLapMatrix w :=
    laplacianMatrix_resistorNetworkOfWeight_eq_weightedLapMatrix hw0
  let φ : V → ℝ := N.laplacianMatrix.hermitianPseudoInverse.mulVec d
  have hLφ_full : N.laplacianMatrix.mulVec φ = d := by
    have hr := N.hermitianRangeProj_laplacianMatrix_add_allOnes hconnN
    have h1 := congrArg (fun M : Matrix V V ℝ ↦ M.mulVec d) hr
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.hermitianRangeProj_def,
      ← Matrix.mulVec_mulVec] at h1
    have hJd : (allOnesMatrix V).mulVec d = 0 :=
      funext fun i ↦ by rw [allOnesMatrix_mulVec, hd]; rfl
    rw [hJd, smul_zero, add_zero] at h1
    exact h1
  let ψ : {v : V // v ∉ ({r} : Set V)} → ℝ := fun v ↦ φ v.1 - φ r
  let dsub : {v : V // v ∉ ({r} : Set V)} → ℝ := fun v ↦ d v.1
  have hLψ : (G.setGroundedLapMatrix w {r}) *ᵥ ψ = dsub := by
    ext v
    have hfull : (G.edgeWeightedLapMatrix w *ᵥ (fun y : V ↦ φ y - φ r)) v.1 = d v.1 := by
      have h1 : (fun y : V ↦ φ y - φ r) = φ - fun _ ↦ φ r := rfl
      rw [h1, Matrix.mulVec_sub, ← hLN, N.laplacianMatrix_mulVec_const, sub_zero]
      exact congrFun hLφ_full v.1
    change (G.setGroundedLapMatrix w {r} *ᵥ ψ) v = d v.1
    rw [← hfull]
    simp only [Matrix.mulVec, dotProduct, groundedLapMatrix_apply, ψ]
    change ∑ y : {y : V // y ∉ ({r} : Set V)}, G.edgeWeightedLapMatrix w v.1 y.1 * (φ y.1 - φ r) =
      ∑ y : V, G.edgeWeightedLapMatrix w v.1 y * (φ y - φ r)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    simp only [sub_self, mul_zero, zero_add]
    exact (Finset.sum_subtype (Finset.univ.erase r) (fun y ↦ by simp)
      (fun y ↦ G.edgeWeightedLapMatrix w v.1 y * (φ y - φ r))).symm
  have hLpd := posDef_groundedLapMatrix_singleton hG hw r
  let _ : Invertible (G.setGroundedLapMatrix w {r}) := hLpd.isUnit.invertible
  have hinv := congrArg (fun u ↦ (G.setGroundedLapMatrix w {r})⁻¹ *ᵥ u) hLψ
  rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec] at hinv
  have hx' := congrFun hinv.symm (neEquivNotMem r x)
  rw [show (groundedLapInvReindexed G w r *ᵥ d') x =
      ((G.setGroundedLapMatrix w {r})⁻¹ *ᵥ dsub) (neEquivNotMem r x) from by
    simp only [Matrix.mulVec, dotProduct, groundedLapInvReindexed, Matrix.submatrix_apply]
    exact Equiv.sum_comp (neEquivNotMem r)
      (fun y ↦ (G.setGroundedLapMatrix w {r})⁻¹ (neEquivNotMem r x) y * d y.1)]
  exact hx'

/-- Entrywise transfer-current formula:
`M_{e, f} = √(w e) * √(w f) * (δ_eᵀ L_N⁺ δ_f)` where `δ_e = e_{edgeDst e} - e_{edgeSrc e}`. -/
theorem transferCurrentMatrix_eq_pseudoInverse_pairing {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    (r : V) (e f : G.edgeFinset) :
    G.transferCurrentMatrix w r e f =
      Real.sqrt (w e.1) * Real.sqrt (w f.1) *
        (unitDemand (edgeDst e.1) (edgeSrc e.1) ⬝ᵥ
          (G.resistorNetworkOfWeight w).laplacianMatrix.hermitianPseudoInverse.mulVec
            (unitDemand (edgeDst f.1) (edgeSrc f.1))) := by
  classical
  let Linv := groundedLapInvReindexed G w r
  let B := G.slackEdgeIncidence r
  let d_e : V → ℝ := unitDemand (edgeDst e.1) (edgeSrc e.1)
  let d_f : V → ℝ := unitDemand (edgeDst f.1) (edgeSrc f.1)
  let d_e' : {x : V // x ≠ r} → ℝ := fun x ↦ d_e x.1
  let d_f' : {x : V // x ≠ r} → ℝ := fun x ↦ d_f x.1
  have hBe : ∀ x : {x : V // x ≠ r}, B e x = d_e' x := fun x ↦ by
    change G.slackEdgeIncidence r e x = unitDemand (edgeDst e.1) (edgeSrc e.1) x.1
    rw [slackEdgeIncidence_apply, unitDemand_def]
    by_cases h1 : x.1 = edgeDst e.1 <;> by_cases h2 : x.1 = edgeSrc e.1
    · exfalso; exact edgeSrc_ne_edgeDst (Set.mem_toFinset.mp e.2) (h2.symm.trans h1)
    · simp only [h1, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
    · simp only [h1, h2, ↓reduceIte]
  have hBf : ∀ x : {x : V // x ≠ r}, B f x = d_f' x := fun x ↦ by
    change G.slackEdgeIncidence r f x = unitDemand (edgeDst f.1) (edgeSrc f.1) x.1
    rw [slackEdgeIncidence_apply, unitDemand_def]
    by_cases h1 : x.1 = edgeDst f.1 <;> by_cases h2 : x.1 = edgeSrc f.1
    · exfalso; exact edgeSrc_ne_edgeDst (Set.mem_toFinset.mp f.2) (h2.symm.trans h1)
    · simp only [h1, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
    · simp only [h1, h2, ↓reduceIte]
  have hMef : G.transferCurrentMatrix w r e f =
      Real.sqrt (w e.1) * Real.sqrt (w f.1) * (d_e' ⬝ᵥ (Linv *ᵥ d_f')) := by
    rw [transferCurrentMatrix_apply_aux]
    have hmid : (B * Linv * Bᵀ) e f = d_e' ⬝ᵥ (Linv *ᵥ d_f') := by
      rw [Matrix.mul_assoc, Matrix.mul_apply, dotProduct]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hBe x, Matrix.mulVec, dotProduct, Matrix.mul_apply]
      congr 1
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Matrix.transpose_apply, hBf y]
    change Real.sqrt (w e.1) * (B * Linv * Bᵀ) e f * Real.sqrt (w f.1) = _
    rw [hmid]; ring
  rw [hMef]
  congr 1
  let P := (G.resistorNetworkOfWeight w).laplacianMatrix.hermitianPseudoInverse
  let φ := P.mulVec d_f
  have hinv := groundedLapMatrix_inv_mulVec_eq_pseudoInverse G w hw hG r d_f
    (sum_unitDemand (edgeDst f.1) (edgeSrc f.1))
  have hdot : d_e' ⬝ᵥ (Linv *ᵥ d_f') = ∑ x : V, d_e x * (φ x - φ r) := by
    simp only [dotProduct]
    have hsum1 : ∑ x : {x : V // x ≠ r}, d_e' x * (Linv *ᵥ d_f') x =
        ∑ x : {x : V // x ≠ r}, d_e x.1 * (φ x.1 - φ r) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [hinv x]
    rw [hsum1, ← Finset.sum_subtype (Finset.univ.erase r) (fun x ↦ by simp)
      (fun x ↦ d_e x * (φ x - φ r)), ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    simp
  rw [hdot]
  have hsub : ∑ x : V, d_e x * (φ x - φ r) = ∑ x : V, d_e x * φ x := by
    have heq : ∑ x : V, d_e x * (φ x - φ r) =
        (∑ x : V, d_e x * φ x) - (∑ x : V, d_e x) * φ r := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [heq, sum_unitDemand, zero_mul, sub_zero]
  rw [hsub]; rfl

end TransferCurrentMatrix

section DeletionAndWeinsteinAronszajn

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma groundedLapMatrix_deleteEdges_eq_sub (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : Sym2 V → ℝ) (r : V) (S : Finset G.edgeFinset) :
    let E_S : Set (Sym2 V) := (S : Set G.edgeFinset).image Subtype.val
    (G.deleteEdges E_S).setGroundedLapMatrix w {r} =
      G.setGroundedLapMatrix w {r} -
        (∑ e ∈ S, w e.1 • Matrix.vecMulVec (fun x : {v : V // v ≠ r} ↦ G.slackEdgeIncidence r e x)
          (fun x : {v : V // v ≠ r} ↦ G.slackEdgeIncidence r e x)).submatrix
            (neEquivNotMem r).symm (neEquivNotMem r).symm := by
  classical
  intro E_S
  let G' := G.deleteEdges E_S
  have hL_G : G.edgeWeightedLapMatrix w = ∑ e ∈ G.edgeFinset, w e • rankOnePairSym2 e := by
    have h1 := weightedLapMatrix_eq_edgeIncidence_mul G w
    ext x y
    rw [h1]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, transpose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [← Finset.sum_attach G.edgeFinset]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hmul : G.edgeIncidenceMatrix x e * G.edgeIncidenceMatrix y e =
        rankOnePairSym2 e.1 x y := by
      have heq : rankOnePairSym2 e.1 = rankOnePair (edgeDst e.1) (edgeSrc e.1) := by
        rw [← rankOnePairSym2_mk, Sym2.eq_swap, s_edgeSrc_edgeDst]
      rw [heq, rankOnePair_apply, edgeIncidenceMatrix_apply, edgeIncidenceMatrix_apply]
    rw [← hmul]; ring
  have hL_G' : G'.edgeWeightedLapMatrix w = ∑ e ∈ G'.edgeFinset, w e • rankOnePairSym2 e := by
    have h1 := weightedLapMatrix_eq_edgeIncidence_mul G' w
    ext x y
    rw [h1]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, transpose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [← Finset.sum_attach G'.edgeFinset]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hmul : G'.edgeIncidenceMatrix x e * G'.edgeIncidenceMatrix y e =
        rankOnePairSym2 e.1 x y := by
      have heq : rankOnePairSym2 e.1 = rankOnePair (edgeDst e.1) (edgeSrc e.1) := by
        rw [← rankOnePairSym2_mk, Sym2.eq_swap, s_edgeSrc_edgeDst]
      rw [heq, rankOnePair_apply, edgeIncidenceMatrix_apply, edgeIncidenceMatrix_apply]
    rw [← hmul]; ring
  have hE' : G'.edgeFinset = G.edgeFinset \ (S.image Subtype.val) := by
    ext e
    rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset, Finset.mem_image]
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet, mem_edgeSet, deleteEdges_adj]
      constructor
      · rintro ⟨huv, hnot⟩
        refine ⟨huv, ?_⟩
        rintro ⟨a, haS, heq⟩
        exact hnot ⟨a, haS, heq⟩
      · rintro ⟨huv, hnot⟩
        refine ⟨huv, ?_⟩
        rintro ⟨a, haS, heq⟩
        exact hnot ⟨a, haS, heq⟩
  have hsub_fin : S.image Subtype.val ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨f, _, rfl⟩
    exact f.2
  have hdiff_sum : G.edgeWeightedLapMatrix w - G'.edgeWeightedLapMatrix w =
      ∑ e ∈ S, w e.1 • rankOnePairSym2 e.1 := by
    rw [hL_G, hL_G', hE']
    have hadd := Finset.sum_sdiff hsub_fin (f := fun e : Sym2 V ↦ w e • rankOnePairSym2 e)
    have hS_img : ∑ e ∈ S.image (Subtype.val : G.edgeFinset → Sym2 V),
        w e • rankOnePairSym2 e = ∑ e ∈ S, w e.1 • rankOnePairSym2 e.1 :=
      Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)
    rw [← hadd, hS_img, add_sub_cancel_left]
  ext x y
  have hent := congrFun (congrFun hdiff_sum x.1) y.1
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hent
  rw [Matrix.sub_apply, Matrix.submatrix_apply, groundedLapMatrix_apply, groundedLapMatrix_apply]
  have hsub2 : G'.edgeWeightedLapMatrix w x.1 y.1 =
      G.edgeWeightedLapMatrix w x.1 y.1 - (∑ e ∈ S, w e.1 • rankOnePairSym2 e.1) x.1 y.1 := by
    have hent' : G.edgeWeightedLapMatrix w x.1 y.1 - G'.edgeWeightedLapMatrix w x.1 y.1 =
        (∑ e ∈ S, w e.1 • rankOnePairSym2 e.1) x.1 y.1 := by
      simpa only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hent
    linarith
  rw [hsub2]
  congr 1
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  congr 1
  have heq : rankOnePairSym2 e.1 = rankOnePair (edgeDst e.1) (edgeSrc e.1) := by
    rw [← rankOnePairSym2_mk, Sym2.eq_swap, s_edgeSrc_edgeDst]
  rw [heq, rankOnePair_apply, slackEdgeIncidence_apply, slackEdgeIncidence_apply]
  rfl

omit [DecidableEq V] in
/-- Relation between edge weights `w` and `spanningTreePartitionFun` upon deleting a set of edges
`E_S ⊆ G.edgeSet`. -/
private lemma spanningTreePartitionFun_deleteEdges_eq_sum_ite (G : SimpleGraph V)
    [Fintype G.edgeSet] (w : Sym2 V → ℝ) (S : Finset G.edgeFinset) :
    let E_S : Set (Sym2 V) := (S : Set G.edgeFinset).image Subtype.val
    (G.deleteEdges E_S).spanningTreePartitionFun w =
      ∑ T ∈ G.spanningTrees,
        @ite ℝ (∀ e ∈ S, e.1 ∉ T.edgeSet) (Classical.propDecidable _)
          (T.spanningTreeWeight w) 0 := by
  classical
  intro E_S
  rw [spanningTreePartitionFun_def]
  let p : SimpleGraph V → Prop := fun T ↦ ∀ e ∈ S, e.1 ∉ T.edgeSet
  have htrees : (G.deleteEdges E_S).spanningTrees = G.spanningTrees.filter p := by
    ext T
    rw [mem_spanningTrees_iff, Finset.mem_filter, mem_spanningTrees_iff, le_iff_adj, le_iff_adj]
    constructor
    · rintro ⟨hTdel, hTtree⟩
      refine ⟨⟨fun u v huv ↦ (deleteEdges_adj.mp (hTdel u v huv)).1, hTtree⟩,
        fun e heS hmem ↦ ?_⟩
      rw [← s_edgeSrc_edgeDst e.1, mem_edgeSet] at hmem
      have hbad := (deleteEdges_adj.mp (hTdel (edgeSrc e.1) (edgeDst e.1) hmem)).2
      exact hbad ⟨e, heS, (s_edgeSrc_edgeDst e.1).symm⟩
    · rintro ⟨⟨hTG, hTtree⟩, hno⟩
      refine ⟨fun u v huv ↦ deleteEdges_adj.mpr ⟨hTG u v huv, ?_⟩, hTtree⟩
      rintro ⟨e, heS, heq⟩
      exact hno e heS (by rw [heq, mem_edgeSet]; exact huv)
  rw [htrees, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  by_cases h : ∀ e ∈ S, e.1 ∉ T.edgeSet
  · simp
  · simp

/-- Factoring out `L_red` gives `det(L_red - U * Uᵀ) = det(L_red) * det(1 - Uᵀ * L_red⁻¹ * U)`
by Weinstein--Aronszajn (`Matrix.det_one_sub_mul_comm`). -/
private lemma det_sub_mul_transpose_eq_det_mul_one_sub {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {L : Matrix n n ℝ} (hL : L.PosDef) (U : Matrix n k ℝ) :
    (L - U * Uᵀ).det = L.det * (1 - Uᵀ * L⁻¹ * U).det := by
  let _ : Invertible L := hL.isUnit.invertible
  have hfac : L - U * Uᵀ = L * (1 - (L⁻¹ * U) * Uᵀ) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_inv_of_invertible, Matrix.one_mul]
  rw [hfac, Matrix.det_mul, Matrix.det_one_sub_mul_comm (L⁻¹ * U) Uᵀ, ← Matrix.mul_assoc]

/-- **Kirchhoff--Burton--Pemantle transfer-current diagonal identity**: for a connected graph `G`
with positive edge weights `w` and any edge `e ∈ G.edgeFinset` and root `r : V`,
`G.transferCurrentMatrix w r e e = G.wustEdgeProb w e.1`. -/
theorem transferCurrentMatrix_diag_eq_wustEdgeProb {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    (r : V) (e : G.edgeFinset) :
    G.transferCurrentMatrix w r e e = G.wustEdgeProb w e.1 := by
  classical
  let K : Matrix {x : V // x ≠ r} {x : V // x ≠ r} ℝ :=
    (G.slackEdgeIncidence r)ᵀ * Matrix.diagonal (fun g : G.edgeFinset ↦ w g.1) *
      G.slackEdgeIncidence r
  have hKpd : K.PosDef := posDef_transpose_mul_diagonal_mul
    (fun φ hφ ↦ mulVec_slackEdgeIncidence_eq_zero hG r hφ)
    (fun g ↦ hw g.1 (Set.mem_toFinset.mp g.2))
  have hLdet_eq : K.det = G.spanningTreePartitionFun w := by
    have hLK := groundedLapMatrix_eq_incidence_mul G w r
    rw [← det_groundedLapMatrix_singleton G w r, hLK, Matrix.det_submatrix_equiv_self]
  let U : Matrix {x : V // x ≠ r} Unit ℝ :=
    Matrix.of fun x _ ↦ Real.sqrt (w e.1) * G.slackEdgeIncidence r e x
  have hUU : U * Uᵀ = w e.1 • Matrix.vecMulVec
      (fun x : {v : V // v ≠ r} ↦ G.slackEdgeIncidence r e x)
      (fun x : {v : V // v ≠ r} ↦ G.slackEdgeIncidence r e x) := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.of_apply, transpose_apply, Finset.univ_unique,
      Finset.sum_singleton, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, U]
    have hwe : 0 ≤ w e.1 := (hw e.1 (Set.mem_toFinset.mp e.2)).le
    calc Real.sqrt (w e.1) * G.slackEdgeIncidence r e x *
          (Real.sqrt (w e.1) * G.slackEdgeIncidence r e y)
        = (Real.sqrt (w e.1) * Real.sqrt (w e.1)) *
            (G.slackEdgeIncidence r e x * G.slackEdgeIncidence r e y) := by ring
      _ = w e.1 * (G.slackEdgeIncidence r e x * G.slackEdgeIncidence r e y) := by
          rw [Real.mul_self_sqrt hwe]
  have hdel := groundedLapMatrix_deleteEdges_eq_sub G w r ({e} : Finset G.edgeFinset)
  simp only [Finset.coe_singleton, Set.image_singleton, Finset.sum_singleton] at hdel
  have hdel' : (G.deleteEdges {e.1}).setGroundedLapMatrix w {r} =
      (K - U * Uᵀ).submatrix (neEquivNotMem r).symm (neEquivNotMem r).symm := by
    rw [hdel, groundedLapMatrix_eq_incidence_mul G w r, ← hUU]
    ext x y; rfl
  have hdet1 : ((G.deleteEdges {e.1}).setGroundedLapMatrix w {r}).det =
      K.det * (1 - Uᵀ * K⁻¹ * U).det := by
    rw [hdel', Matrix.det_submatrix_equiv_self]
    exact det_sub_mul_transpose_eq_det_mul_one_sub hKpd U
  have hKinv : groundedLapInvReindexed G w r = K⁻¹ :=
    groundedLapInvReindexed_eq_submatrix_inv G hG hw r
  have hquad : ((1 : Matrix Unit Unit ℝ) - Uᵀ * K⁻¹ * U) () () =
      1 - G.transferCurrentMatrix w r e e := by
    rw [transferCurrentMatrix_apply_aux, ← hKinv]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq]
    congr 1
    simp only [Matrix.mul_apply, transpose_apply, Matrix.of_apply, U]
    have hinner : (G.slackEdgeIncidence r *
        groundedLapInvReindexed G w r * (G.slackEdgeIncidence r)ᵀ) e e =
        ∑ y : {v : V // v ≠ r}, G.slackEdgeIncidence r e y *
          ∑ x : {v : V // v ≠ r},
            groundedLapInvReindexed G w r y x * G.slackEdgeIncidence r e x := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
    change (∑ x : {v : V // v ≠ r},
        (∑ y : {v : V // v ≠ r}, Real.sqrt (w e.1) * G.slackEdgeIncidence r e y *
          groundedLapInvReindexed G w r y x) *
        (Real.sqrt (w e.1) * G.slackEdgeIncidence r e x)) =
      Real.sqrt (w e.1) * (G.slackEdgeIncidence r *
          groundedLapInvReindexed G w r * (G.slackEdgeIncidence r)ᵀ) e e *
        Real.sqrt (w e.1)
    rw [hinner, Finset.mul_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  have hdet_one : (1 - Uᵀ * K⁻¹ * U).det = 1 - G.transferCurrentMatrix w r e e := by
    rw [Matrix.det_unique, hquad]
  have hpart_del :=
    spanningTreePartitionFun_deleteEdges_eq_sum_ite G w ({e} : Finset G.edgeFinset)
  simp only [Finset.coe_singleton, Set.image_singleton, Finset.mem_singleton,
    forall_eq] at hpart_del
  rw [det_groundedLapMatrix_singleton, hpart_del, hdet_one, hLdet_eq] at hdet1
  rw [wustEdgeProb_def, spanningTreePartitionFun_def]
  have hsplit : (∑ T ∈ G.spanningTrees, T.spanningTreeWeight w) =
      (∑ T ∈ G.spanningTrees,
        @ite ℝ (e.1 ∈ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0) +
      (∑ T ∈ G.spanningTrees,
        @ite ℝ (e.1 ∉ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases heT : e.1 ∈ T.edgeSet <;> simp [heT]
  have hZpos : 0 < G.spanningTreePartitionFun w := hG.spanningTreePartitionFun_pos hw
  rw [spanningTreePartitionFun_def] at hZpos hdet1
  have h1 : (1 - G.transferCurrentMatrix w r e e) *
      (∑ T ∈ G.spanningTrees, T.spanningTreeWeight w) =
      ∑ T ∈ G.spanningTrees,
        @ite ℝ (e.1 ∉ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0 := by
    calc (1 - G.transferCurrentMatrix w r e e) *
          (∑ T ∈ G.spanningTrees, T.spanningTreeWeight w)
        = (∑ T ∈ G.spanningTrees, T.spanningTreeWeight w) *
            (1 - G.transferCurrentMatrix w r e e) := mul_comm _ _
      _ = ∑ T ∈ G.spanningTrees,
            @ite ℝ (e.1 ∉ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0 := by
          rw [← hdet1]
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          by_cases he : e.1 ∈ T.edgeSet <;> simp [he]
  have hmul_eq : G.transferCurrentMatrix w r e e *
      (∑ T ∈ G.spanningTrees, T.spanningTreeWeight w) =
      ∑ T ∈ G.spanningTrees,
        @ite ℝ (e.1 ∈ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0 := by
    linarith [hsplit, h1]
  have hfinal := congrArg (fun t ↦ t / ∑ T ∈ G.spanningTrees, T.spanningTreeWeight w) hmul_eq
  rw [mul_div_cancel_right₀ _ hZpos.ne'] at hfinal
  exact hfinal

/-- **Kirchhoff--Foster effective-resistance identity via Moore--Penrose pseudoinverse**:
`G.wustEdgeProb w s(u, v) = w s(u, v) * (G.resistorNetworkOfWeight w).mpEffectiveResistance u v`.
-/
theorem wustEdgeProb_eq_mul_mpEffectiveResistance {G : SimpleGraph V}
    (hG : G.Connected) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    {u v : V} (huv : G.Adj u v) :
    G.wustEdgeProb w s(u, v) =
      w s(u, v) * (G.resistorNetworkOfWeight w).mpEffectiveResistance u v := by
  classical
  let e : G.edgeFinset := ⟨s(u, v), (G.mem_edgeFinset).mpr huv⟩
  obtain ⟨r⟩ := hG.nonempty
  rw [show s(u, v) = e.1 from rfl, ← transferCurrentMatrix_diag_eq_wustEdgeProb hG hw r e,
    transferCurrentMatrix_eq_pseudoInverse_pairing hG hw r e e]
  have hwe : 0 ≤ w e.1 := (hw e.1 (Set.mem_toFinset.mp e.2)).le
  have hdem : (edgeDst e.1 = u ∧ edgeSrc e.1 = v) ∨ (edgeDst e.1 = v ∧ edgeSrc e.1 = u) := by
    have heq : s(edgeSrc e.1, edgeDst e.1) = s(u, v) := s_edgeSrc_edgeDst e.1
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  have hquad : unitDemand (edgeDst e.1) (edgeSrc e.1) ⬝ᵥ
      (G.resistorNetworkOfWeight w).laplacianMatrix.hermitianPseudoInverse.mulVec
        (unitDemand (edgeDst e.1) (edgeSrc e.1)) =
      (G.resistorNetworkOfWeight w).mpEffectiveResistance u v := by
    rcases hdem with ⟨hdu, hsv⟩ | ⟨hdv, hsu⟩
    · rw [hdu, hsv, ← ResistorNetwork.mpEffectiveResistance_def]
    · rw [hdv, hsu, ← ResistorNetwork.mpEffectiveResistance_def,
        ResistorNetwork.mpEffectiveResistance_symm]
  rw [hquad, Real.mul_self_sqrt hwe]

omit [DecidableEq V] in
/-- Joint WUST probability that a random spanning tree of `(G, w)` contains both `e` and `f`. -/
noncomputable def wustPairProb (G : SimpleGraph V) (w : Sym2 V → ℝ) (e f : Sym2 V) : ℝ :=
  (∑ T ∈ G.spanningTrees,
      @ite ℝ (e ∈ T.edgeSet ∧ f ∈ T.edgeSet) (Classical.propDecidable _)
        (T.spanningTreeWeight w) 0) / G.spanningTreePartitionFun w

omit [DecidableEq V] in
theorem wustPairProb_def (G : SimpleGraph V) (w : Sym2 V → ℝ) (e f : Sym2 V) :
    G.wustPairProb w e f =
      (∑ T ∈ G.spanningTrees,
        @ite ℝ (e ∈ T.edgeSet ∧ f ∈ T.edgeSet) (Classical.propDecidable _)
          (T.spanningTreeWeight w) 0) / G.spanningTreePartitionFun w := by
  rw [wustPairProb]

omit [DecidableEq V] in
theorem wustPairProb_symm (G : SimpleGraph V) (w : Sym2 V → ℝ) (e f : Sym2 V) :
    G.wustPairProb w e f = G.wustPairProb w f e := by
  classical
  simp only [wustPairProb_def]
  congr 1
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  by_cases he : e ∈ T.edgeSet <;> by_cases hf : f ∈ T.edgeSet <;>
    simp only [he, hf, and_self, and_true, and_false, ↓reduceIte]

omit [DecidableEq V] in
@[simp, grind =]
theorem wustPairProb_self (G : SimpleGraph V) (w : Sym2 V → ℝ) (e : Sym2 V) :
    G.wustPairProb w e e = G.wustEdgeProb w e := by
  classical
  simp only [wustPairProb_def, wustEdgeProb_def]
  congr 1
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  by_cases he : e ∈ T.edgeSet <;> simp only [he, and_self, ↓reduceIte]

/-- **Burton--Pemantle determinantal pair correlation** for distinct edges `e ≠ f` of a connected
weighted graph `(G, w)`:
`ℙ(e, f ∈ T) = M_{e, e} M_{f, f} - M_{e, f} * M_{f, e} = p_e p_f - M_{e, f}^2`. -/
theorem wustPairProb_eq_det {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (r : V) {e f : G.edgeFinset}
    (hef : e ≠ f) :
    G.wustPairProb w e.1 f.1 =
      G.transferCurrentMatrix w r e e * G.transferCurrentMatrix w r f f -
        G.transferCurrentMatrix w r e f * G.transferCurrentMatrix w r f e := by
  classical
  let M := G.transferCurrentMatrix w r
  let K : Matrix {x : V // x ≠ r} {x : V // x ≠ r} ℝ :=
    (G.slackEdgeIncidence r)ᵀ * Matrix.diagonal (fun g : G.edgeFinset ↦ w g.1) *
      G.slackEdgeIncidence r
  have hKpd : K.PosDef := posDef_transpose_mul_diagonal_mul
    (fun φ hφ ↦ mulVec_slackEdgeIncidence_eq_zero hG r hφ)
    (fun g ↦ hw g.1 (Set.mem_toFinset.mp g.2))
  have hLdet_eq : K.det = G.spanningTreePartitionFun w := by
    have hLK := groundedLapMatrix_eq_incidence_mul G w r
    rw [← det_groundedLapMatrix_singleton G w r, hLK, Matrix.det_submatrix_equiv_self]
  let pairFn : Fin 2 → G.edgeFinset := ![e, f]
  let U : Matrix {x : V // x ≠ r} (Fin 2) ℝ :=
    Matrix.of fun x k ↦ Real.sqrt (w (pairFn k).1) * G.slackEdgeIncidence r (pairFn k) x
  have hUU : U * Uᵀ =
      ∑ k : Fin 2, w (pairFn k).1 • Matrix.vecMulVec
        (fun x : {v : V // v ≠ r} ↦ G.slackEdgeIncidence r (pairFn k) x)
        (fun x : {v : V // v ≠ r} ↦ G.slackEdgeIncidence r (pairFn k) x) := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.of_apply, transpose_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, U]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hwk : 0 ≤ w (pairFn k).1 := (hw (pairFn k).1 (Set.mem_toFinset.mp (pairFn k).2)).le
    calc Real.sqrt (w (pairFn k).1) * G.slackEdgeIncidence r (pairFn k) x *
          (Real.sqrt (w (pairFn k).1) * G.slackEdgeIncidence r (pairFn k) y)
        = (Real.sqrt (w (pairFn k).1) * Real.sqrt (w (pairFn k).1)) *
            (G.slackEdgeIncidence r (pairFn k) x * G.slackEdgeIncidence r (pairFn k) y) := by ring
      _ = w (pairFn k).1 *
            (G.slackEdgeIncidence r (pairFn k) x * G.slackEdgeIncidence r (pairFn k) y) := by
          rw [Real.mul_self_sqrt hwk]
  have hdel := groundedLapMatrix_deleteEdges_eq_sub G w r ({e, f} : Finset G.edgeFinset)
  have hsum_pair :
      ∑ g ∈ ({e, f} : Finset G.edgeFinset),
        w g.1 • Matrix.vecMulVec (fun x : {v : V // v ≠ r} ↦ G.slackEdgeIncidence r g x)
          (fun x : {v : V // v ≠ r} ↦ G.slackEdgeIncidence r g x) =
      U * Uᵀ := by
    rw [hUU, Finset.sum_pair hef, Fin.sum_univ_two]
    rfl
  rw [hsum_pair] at hdel
  have hdel' : (G.deleteEdges ((({e, f} : Finset G.edgeFinset) : Set G.edgeFinset).image
      Subtype.val)).setGroundedLapMatrix w {r} =
      (K - U * Uᵀ).submatrix (neEquivNotMem r).symm (neEquivNotMem r).symm := by
    rw [hdel, groundedLapMatrix_eq_incidence_mul G w r]
    ext x y; rfl
  have hdet2 : ((G.deleteEdges ((({e, f} : Finset G.edgeFinset) : Set G.edgeFinset).image
      Subtype.val)).setGroundedLapMatrix w {r}).det = K.det * (1 - Uᵀ * K⁻¹ * U).det := by
    rw [hdel', Matrix.det_submatrix_equiv_self]
    exact det_sub_mul_transpose_eq_det_mul_one_sub hKpd U
  have hKinv : groundedLapInvReindexed G w r = K⁻¹ :=
    groundedLapInvReindexed_eq_submatrix_inv G hG hw r
  have hU_entry : ∀ a b : Fin 2, (Uᵀ * K⁻¹ * U) a b = M (pairFn a) (pairFn b) := by
    intro a b
    dsimp only [M]
    rw [transferCurrentMatrix_apply_aux]
    simp only [Matrix.mul_apply, transpose_apply, Matrix.of_apply, U]
    have hinner : (G.slackEdgeIncidence r *
        groundedLapInvReindexed G w r * (G.slackEdgeIncidence r)ᵀ) (pairFn a) (pairFn b) =
        ∑ y : {v : V // v ≠ r}, G.slackEdgeIncidence r (pairFn a) y *
          ∑ x : {v : V // v ≠ r},
            groundedLapInvReindexed G w r y x * G.slackEdgeIncidence r (pairFn b) x := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
    change (∑ x : {v : V // v ≠ r},
        (∑ y : {v : V // v ≠ r}, Real.sqrt (w (pairFn a).1) * G.slackEdgeIncidence r (pairFn a) y *
          K⁻¹ y x) *
        (Real.sqrt (w (pairFn b).1) * G.slackEdgeIncidence r (pairFn b) x)) =
      Real.sqrt (w (pairFn a).1) * (G.slackEdgeIncidence r *
          groundedLapInvReindexed G w r * (G.slackEdgeIncidence r)ᵀ) (pairFn a) (pairFn b) *
        Real.sqrt (w (pairFn b).1)
    rw [hinner, hKinv, Finset.mul_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hdet_mat : (1 - Uᵀ * K⁻¹ * U).det =
      (1 - M e e) * (1 - M f f) - M e f * M f e := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne h01,
      Matrix.one_apply_ne h10, hU_entry]
    simp [pairFn]
  have hpart_del :=
    spanningTreePartitionFun_deleteEdges_eq_sum_ite G w ({e, f} : Finset G.edgeFinset)
  rw [det_groundedLapMatrix_singleton, hpart_del, hdet_mat, hLdet_eq] at hdet2
  have hZpos : 0 < G.spanningTreePartitionFun w := hG.spanningTreePartitionFun_pos hw
  have hpe := transferCurrentMatrix_diag_eq_wustEdgeProb hG hw r e
  have hpf := transferCurrentMatrix_diag_eq_wustEdgeProb hG hw r f
  have hZeq : G.spanningTreePartitionFun w =
      (∑ T ∈ G.spanningTrees,
        @ite ℝ (e.1 ∈ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0) +
      (∑ T ∈ G.spanningTrees,
        @ite ℝ (f.1 ∈ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0) -
      (∑ T ∈ G.spanningTrees,
        @ite ℝ (e.1 ∈ T.edgeSet ∧ f.1 ∈ T.edgeSet) (Classical.propDecidable _)
          (T.spanningTreeWeight w) 0) +
      ∑ T ∈ G.spanningTrees,
        @ite ℝ (∀ g ∈ ({e, f} : Finset G.edgeFinset), g.1 ∉ T.edgeSet) (Classical.propDecidable _)
          (T.spanningTreeWeight w) 0 := by
    rw [spanningTreePartitionFun_def]
    have hadd : (∑ T ∈ G.spanningTrees,
          @ite ℝ (e.1 ∈ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0) +
        (∑ T ∈ G.spanningTrees,
          @ite ℝ (f.1 ∈ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0) =
        ∑ T ∈ G.spanningTrees,
          (@ite ℝ (e.1 ∈ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0 +
           @ite ℝ (f.1 ∈ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0) :=
      Finset.sum_add_distrib.symm
    rw [hadd, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases heT : e.1 ∈ T.edgeSet <;> by_cases hfT : f.1 ∈ T.edgeSet <;>
      simp [heT, hfT]
  have hpe_mul : M e e * G.spanningTreePartitionFun w =
      ∑ T ∈ G.spanningTrees,
        @ite ℝ (e.1 ∈ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0 := by
    rw [show M e e = G.transferCurrentMatrix w r e e from rfl, hpe, wustEdgeProb_def,
      div_mul_cancel₀ _ hZpos.ne']
  have hpf_mul : M f f * G.spanningTreePartitionFun w =
      ∑ T ∈ G.spanningTrees,
        @ite ℝ (f.1 ∈ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0 := by
    rw [show M f f = G.transferCurrentMatrix w r f f from rfl, hpf, wustEdgeProb_def,
      div_mul_cancel₀ _ hZpos.ne']
  have hnum : G.wustPairProb w e.1 f.1 * G.spanningTreePartitionFun w =
      (M e e * M f f - M e f * M f e) * G.spanningTreePartitionFun w := by
    rw [wustPairProb_def, div_mul_cancel₀ _ hZpos.ne']
    nlinarith [hdet2, hZeq, hpe_mul, hpf_mul]
  exact mul_right_cancel₀ hZpos.ne' hnum

omit [DecidableEq V] in
/-- Covariance matrix `C_{e, f} = ℙ(e, f ∈ T) - ℙ(e ∈ T) ℙ(f ∈ T)` of the edge-inclusion
indicators `X_e = 1_{e ∈ T}` for a weighted random spanning tree of `(G, w)`. -/
noncomputable def wustCovMatrix (G : SimpleGraph V) [Fintype G.edgeSet] (w : Sym2 V → ℝ) :
    Matrix G.edgeFinset G.edgeFinset ℝ :=
  Matrix.of fun e f ↦ G.wustPairProb w e.1 f.1 - G.wustEdgeProb w e.1 * G.wustEdgeProb w f.1

omit [DecidableEq V] in
theorem wustCovMatrix_def (G : SimpleGraph V) [Fintype G.edgeSet] (w : Sym2 V → ℝ) :
    G.wustCovMatrix w = Matrix.of fun e f ↦
      G.wustPairProb w e.1 f.1 - G.wustEdgeProb w e.1 * G.wustEdgeProb w f.1 := by
  rw [wustCovMatrix]

omit [DecidableEq V] in
@[simp, grind =]
theorem wustCovMatrix_apply (G : SimpleGraph V) [Fintype G.edgeSet] (w : Sym2 V → ℝ)
    (e f : G.edgeFinset) :
    G.wustCovMatrix w e f =
      G.wustPairProb w e.1 f.1 - G.wustEdgeProb w e.1 * G.wustEdgeProb w f.1 := by
  rw [wustCovMatrix_def, Matrix.of_apply]

omit [DecidableEq V] in
theorem wustCovMatrix_symm (G : SimpleGraph V) [Fintype G.edgeSet] (w : Sym2 V → ℝ) :
    (G.wustCovMatrix w).IsSymm := by
  ext e f
  simp [wustCovMatrix_apply, wustPairProb_symm, mul_comm]

omit [DecidableEq V] in
theorem wustCovMatrix_posSemidef (G : SimpleGraph V) [Fintype G.edgeSet]
    (hG : G.Connected) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) :
    (G.wustCovMatrix w).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact G.wustCovMatrix_symm w
  · rw [star_trivial]
    let p : G.edgeFinset → ℝ := fun e ↦ G.wustEdgeProb w e.1
    have hZpos : 0 < G.spanningTreePartitionFun w := hG.spanningTreePartitionFun_pos hw
    have hw_nonneg : ∀ T ∈ G.spanningTrees, 0 ≤ T.spanningTreeWeight w := fun T hT ↦
      spanningTreeWeight_nonneg fun e he ↦
        (hw e (edgeSet_mono (mem_spanningTrees_iff.mp hT).1 he)).le
    have h1 : ∑ T ∈ G.spanningTrees, (T.spanningTreeWeight w / G.spanningTreePartitionFun w) =
        1 := by
      rw [← Finset.sum_div, ← spanningTreePartitionFun_def, div_self hZpos.ne']
    have hexp_sum : ∀ T : SimpleGraph V,
        (∑ e : G.edgeFinset, ((if e.1 ∈ T.edgeSet then (1 : ℝ) else 0) - p e) * x e) ^ 2 =
          ∑ e : G.edgeFinset, ∑ f : G.edgeFinset, x e * x f *
            (((if e.1 ∈ T.edgeSet then (1 : ℝ) else 0) - p e) *
             ((if f.1 ∈ T.edgeSet then (1 : ℝ) else 0) - p f)) := by
      intro T
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ by ring
    have hcov : ∀ e f : G.edgeFinset, (∑ T ∈ G.spanningTrees,
          T.spanningTreeWeight w / G.spanningTreePartitionFun w *
            (((if e.1 ∈ T.edgeSet then (1 : ℝ) else 0) - p e) *
             ((if f.1 ∈ T.edgeSet then (1 : ℝ) else 0) - p f))) =
        G.wustCovMatrix w e f := by
      intro e f
      have hterm : ∀ T : SimpleGraph V,
          T.spanningTreeWeight w / G.spanningTreePartitionFun w *
            (((if e.1 ∈ T.edgeSet then (1 : ℝ) else 0) - p e) *
             ((if f.1 ∈ T.edgeSet then (1 : ℝ) else 0) - p f)) =
          (@ite ℝ (e.1 ∈ T.edgeSet ∧ f.1 ∈ T.edgeSet) (Classical.propDecidable _)
            (T.spanningTreeWeight w) 0) / G.spanningTreePartitionFun w -
          p f * ((@ite ℝ (e.1 ∈ T.edgeSet) (Classical.propDecidable _)
            (T.spanningTreeWeight w) 0) / G.spanningTreePartitionFun w) -
          p e * ((@ite ℝ (f.1 ∈ T.edgeSet) (Classical.propDecidable _)
            (T.spanningTreeWeight w) 0) / G.spanningTreePartitionFun w) +
          p e * p f * (T.spanningTreeWeight w / G.spanningTreePartitionFun w) := by
        intro T
        by_cases heT : e.1 ∈ T.edgeSet <;> by_cases hfT : f.1 ∈ T.edgeSet <;>
          simp [heT, hfT] <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1,
        ← Finset.sum_div]
      rw [← wustPairProb_def, ← wustEdgeProb_def, ← wustEdgeProb_def, wustCovMatrix_apply]
      dsimp only [p]
      ring
    have hquad : x ⬝ᵥ (G.wustCovMatrix w *ᵥ x) =
        ∑ T ∈ G.spanningTrees, (T.spanningTreeWeight w / G.spanningTreePartitionFun w) *
          (∑ e : G.edgeFinset,
            ((if e.1 ∈ T.edgeSet then (1 : ℝ) else 0) - p e) * x e) ^ 2 := by
      simp_rw [hexp_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hreorder : (∑ e : G.edgeFinset, ∑ T ∈ G.spanningTrees, ∑ f : G.edgeFinset,
            T.spanningTreeWeight w / G.spanningTreePartitionFun w *
              (x e * x f *
                (((if e.1 ∈ T.edgeSet then (1 : ℝ) else 0) - p e) *
                 ((if f.1 ∈ T.edgeSet then (1 : ℝ) else 0) - p f)))) =
          ∑ e : G.edgeFinset, ∑ f : G.edgeFinset, x e * x f *
            (∑ T ∈ G.spanningTrees,
              T.spanningTreeWeight w / G.spanningTreePartitionFun w *
                (((if e.1 ∈ T.edgeSet then (1 : ℝ) else 0) - p e) *
                 ((if f.1 ∈ T.edgeSet then (1 : ℝ) else 0) - p f))) := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ ↦ by ring
      rw [hreorder]
      have hcov_sum : (∑ e : G.edgeFinset, ∑ f : G.edgeFinset, x e * x f *
            ∑ T ∈ G.spanningTrees, T.spanningTreeWeight w / G.spanningTreePartitionFun w *
              (((if e.1 ∈ T.edgeSet then (1 : ℝ) else 0) - p e) *
               ((if f.1 ∈ T.edgeSet then (1 : ℝ) else 0) - p f))) =
          ∑ e : G.edgeFinset, ∑ f : G.edgeFinset, x e * x f * G.wustCovMatrix w e f :=
        Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ by rw [hcov e f]
      rw [hcov_sum]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ by ring
    rw [hquad]
    exact Finset.sum_nonneg fun T hT ↦
      mul_nonneg (div_nonneg (hw_nonneg T hT) hZpos.le) (sq_nonneg _)

/-- **Determinantal covariance identity**:
`G.wustCovMatrix w = diagonal p - M ⊙ M`, where `p e = G.wustEdgeProb w e.1` and
`M = G.transferCurrentMatrix w r`. -/
theorem wustCovMatrix_eq_diagonal_sub_hadamard {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (r : V) :
    G.wustCovMatrix w =
      Matrix.diagonal (fun e : G.edgeFinset ↦ G.wustEdgeProb w e.1) -
        G.transferCurrentMatrix w r ⊙ G.transferCurrentMatrix w r := by
  let M := G.transferCurrentMatrix w r
  have hMsym : ∀ e f : G.edgeFinset, M e f = M f e := fun e f ↦ by
    have hH := isHermitian_transferCurrentMatrix hG hw r
    simpa [Matrix.conjTranspose_apply, M] using congrFun (congrFun hH.eq f) e
  ext e f
  simp only [wustCovMatrix_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.hadamard_apply]
  by_cases hef : e = f
  · subst hef
    have hdiag := transferCurrentMatrix_diag_eq_wustEdgeProb hG hw r e
    rw [wustPairProb_self, ← hdiag]
    simp only [↓reduceIte]
  · have hpair := wustPairProb_eq_det hG hw r hef
    have hpe := transferCurrentMatrix_diag_eq_wustEdgeProb hG hw r e
    have hpf := transferCurrentMatrix_diag_eq_wustEdgeProb hG hw r f
    have hMs := hMsym e f
    dsimp only [M] at hMs
    rw [hpair, ← hpe, ← hpf, ← hMs]
    simp only [hef, ↓reduceIte]
    ring

/-- **Determinantal covariance domination** (Burton--Pemantle):
`G.wustCovMatrix w ≤ Matrix.diagonal (fun e ↦ G.wustEdgeProb w e.1)` in the Loewner order. -/
theorem wustCovMatrix_le_diagonal {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) :
    G.wustCovMatrix w ≤ Matrix.diagonal (fun e : G.edgeFinset ↦ G.wustEdgeProb w e.1) := by
  obtain ⟨r⟩ := hG.nonempty
  rw [Matrix.le_iff, wustCovMatrix_eq_diagonal_sub_hadamard hG hw r]
  have hMpsd := posSemidef_transferCurrentMatrix hG hw r
  simpa only [sub_sub_cancel] using hMpsd.hadamard hMpsd

end DeletionAndWeinsteinAronszajn

section Witnesses

/-- Concrete witness on the complete graph `⊤ : SimpleGraph (Fin 3)` with unit weights:
all off-diagonal covariances are strictly negative (`-1 / 9`), and `Cov(X) ≤ diag(p)`. -/
theorem transferCurrent_top_fin_three_witness :
    let G := (⊤ : SimpleGraph (Fin 3))
    let w : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
    let e01 : G.edgeFinset := ⟨s((0 : Fin 3), 1), by decide⟩
    let e02 : G.edgeFinset := ⟨s((0 : Fin 3), 2), by decide⟩
    G.wustEdgeProb w e01.1 = 2 / 3 ∧
      G.wustPairProb w e01.1 e02.1 = 1 / 3 ∧
      G.wustCovMatrix w e01 e02 = -(1 / 9 : ℝ) ∧
      G.wustCovMatrix w ≤ Matrix.diagonal (fun e : G.edgeFinset ↦ G.wustEdgeProb w e.1) := by
  classical
  intro G w e01 e02
  have hGconn : G.Connected := by
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    by_cases h : x = y
    · subst h; exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable h
  have hw : ∀ e ∈ G.edgeSet, 0 < w e := fun _ _ ↦ one_pos
  have h02 : G.wustEdgeProb w e02.1 = 2 / 3 := wustEdgeProb_top_fin_three
  have h01 : G.wustEdgeProb w e01.1 = 2 / 3 := by
    have hZ : G.spanningTreePartitionFun w = 3 := by
      rw [spanningTreePartitionFun_one]; exact_mod_cast spanningTrees_top_fin_three_card
    have h01adj : G.Adj 0 1 := by decide
    have hpath := det_groundedLapMatrix_path G w
      (Walk.IsPath.cons Walk.IsPath.nil (by simp) : h01adj.toWalk.IsPath)
    have hsupp_eq : ({x : Fin 3 | x ∈ h01adj.toWalk.support} : Set (Fin 3)) = {0, 1} := by
      ext x; fin_cases x <;> simp
    let eqv : {x : Fin 3 // x ∉ ({0, 1} : Set (Fin 3))} ≃ Fin 1 :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ ⟨2, by simp⟩
        left_inv := fun ⟨x, hx⟩ ↦ by fin_cases x <;> simp at hx ⊢
        right_inv := fun i ↦ by fin_cases i; rfl }
    have hsum_eq : (∑ T ∈ G.spanningTrees,
          @ite ℝ (h01adj.toWalk.edgeSet ⊆ T.edgeSet) (Classical.propDecidable _)
            (T.spanningTreeWeight w) 0) =
        ∑ T ∈ G.spanningTrees,
          @ite ℝ (s((0 : Fin 3), 1) ∈ T.edgeSet) (Classical.propDecidable _)
            (T.spanningTreeWeight w) 0 :=
      Finset.sum_congr rfl fun T _ ↦
        if_congr (by simp [Walk.edgeSet_cons, Walk.edgeSet_nil]) rfl rfl
    rw [show (∏ e ∈ h01adj.toWalk.edges.toFinset, w e) = 1 by simp [w],
      one_mul, groundedLapMatrix_det_congr G w hsupp_eq, hsum_eq,
      ← Matrix.det_submatrix_equiv_self eqv.symm, Matrix.det_unique] at hpath
    have hdiag : ((G.setGroundedLapMatrix w {0, 1}).submatrix eqv.symm eqv.symm) default default =
        2 := by
      simp only [Matrix.submatrix_apply, groundedLapMatrix_apply, weightedLapMatrix_apply_self,
        eqv, Finset.sum_const, nsmul_eq_mul, mul_one, w]
      have hc : (G.neighborFinset 2).card = 2 := by decide
      exact_mod_cast hc
    rw [wustEdgeProb_def, ← hpath, hdiag, hZ]
  have hpair : G.wustPairProb w e01.1 e02.1 = 1 / 3 := by
    have hZ : G.spanningTreePartitionFun w = 3 := by
      rw [spanningTreePartitionFun_one]; exact_mod_cast spanningTrees_top_fin_three_card
    have h10adj : G.Adj 1 0 := by decide
    have h02adj : G.Adj 0 2 := by decide
    let p : G.Walk (1 : Fin 3) 2 := Walk.cons h10adj (Walk.cons h02adj Walk.nil)
    have hp : p.IsPath := by
      refine Walk.IsPath.cons ?_ (by simp)
      exact Walk.IsPath.cons Walk.IsPath.nil (by simp)
    have hpath := det_groundedLapMatrix_path G w hp
    have hsupp : {x : Fin 3 | x ∈ p.support} = Set.univ := by
      ext x; fin_cases x <;> simp [p, Walk.support_cons]
    have hIsEmpty : IsEmpty {x : Fin 3 // x ∉ ({x | x ∈ p.support} : Set (Fin 3))} :=
      ⟨fun ⟨x, hx⟩ ↦ hx (hsupp ▸ Set.mem_univ x)⟩
    have hdet0 : (G.setGroundedLapMatrix w {x : Fin 3 | x ∈ p.support}).det = 1 :=
      Matrix.det_isEmpty
    have hprod : (∏ e ∈ p.edges.toFinset, w e) = 1 := by simp [w]
    have hsum_eq :
        (∑ T ∈ G.spanningTrees,
            @ite ℝ (p.edgeSet ⊆ T.edgeSet) (Classical.propDecidable _)
              (T.spanningTreeWeight w) 0) =
          ∑ T ∈ G.spanningTrees,
            @ite ℝ (e01.1 ∈ T.edgeSet ∧ e02.1 ∈ T.edgeSet) (Classical.propDecidable _)
              (T.spanningTreeWeight w) 0 := by
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      have hiff : p.edgeSet ⊆ T.edgeSet ↔ (e01.1 ∈ T.edgeSet ∧ e02.1 ∈ T.edgeSet) := by
        simp [p, Walk.edgeSet_cons, Walk.edgeSet_nil, Set.insert_subset_iff, e01, e02,
          Sym2.eq_swap]
      by_cases h1 : p.edgeSet ⊆ T.edgeSet
      · simp only [h1, ↓reduceIte, hiff.mp h1, and_self]
      · have h2 : ¬ (e01.1 ∈ T.edgeSet ∧ e02.1 ∈ T.edgeSet) := mt hiff.mpr h1
        simp only [h1, h2, ↓reduceIte]
    rw [hdet0, hprod, mul_one, hsum_eq] at hpath
    rw [wustPairProb_def, ← hpath, hZ]
  refine ⟨h01, hpair, ?_, wustCovMatrix_le_diagonal hGconn hw⟩
  rw [wustCovMatrix_apply, hpair, h01, h02]; norm_num

end Witnesses

end SimpleGraph

end
