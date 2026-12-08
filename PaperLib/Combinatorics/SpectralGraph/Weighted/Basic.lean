/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.Combinatorics.SpectralGraph.NormalizedCheeger
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Canonical Weighted Graphs, Effective Resistance, Cuts, and Weighted Cheeger Constant

This module defines universe-polymorphic, loopless, symmetric, nonnegative real-weighted undirected
graphs `Combinatorics.WeightedGraph V` together with:

1. **Core structure & operations**: support simple graph `supportGraph`, connectedness `Connected`,
   unit-weight embedding `ofSimpleGraph`, induced weighted subgraphs `induce`, relabelling `map`,
   nonnegative scaling `scale`, and edgewise addition `add`.
2. **Resistor-network equivalence & effective resistance**: canonical equivalence
   `resistorNetworkEquiv : WeightedGraph V ≃ ElectricalNetwork.ResistorNetwork V`, effective
   resistance `effectiveResistance` and conductance `effectiveConductance`, Thomson/Dirichlet
   duality, Rayleigh monotonicity, scaling, isomorphism invariance, and Foster's first theorem.
3. **Weighted degrees, volume, and handshaking**: `weightMatrix`, `weightedDegree`, `volume`,
   `totalVolume`, and the weighted handshaking identities (both as double sums and over support
   edges).
4. **Cuts, conductance, and weighted Cheeger constant**: `cutWeight`, boundary cut bounds,
   `conductance`, `cheegerCuts`, `cheegerConst`, scale and isomorphism invariance, connectedness
   characterization, and exact compatibility with `SimpleGraph.cheegerConstant`.
5. **Non-degenerate witnesses**: weighted paths `weightedPath3` (with unequal weights `(1, 2)` and
   series effective resistance) and weighted 4-cycles `weightedCycle4` (with alternating weights
   `(1, 2, 1, 2)` and exact conductance `1 / 3`).

## Main declarations

- `Combinatorics.WeightedGraph`, `Combinatorics.WeightedGraph.supportGraph`,
  `Combinatorics.WeightedGraph.Connected`, `Combinatorics.WeightedGraph.zero`,
  `Combinatorics.WeightedGraph.ofSimpleGraph`, `Combinatorics.WeightedGraph.induce`,
  `Combinatorics.WeightedGraph.map`, `Combinatorics.WeightedGraph.scale`,
  `Combinatorics.WeightedGraph.add`.
- `Combinatorics.WeightedGraph.toResistorNetwork`, `Combinatorics.WeightedGraph.ofResistorNetwork`,
  `Combinatorics.WeightedGraph.resistorNetworkEquiv`,
  `Combinatorics.WeightedGraph.effectiveResistance`,
  `Combinatorics.WeightedGraph.effectiveConductance`,
  `Combinatorics.WeightedGraph.effectiveResistance_anti_of_le`,
  `Combinatorics.WeightedGraph.foster_first_theorem`.
- `Combinatorics.WeightedGraph.weightMatrix`, `Combinatorics.WeightedGraph.weightedDegree`,
  `Combinatorics.WeightedGraph.volume`, `Combinatorics.WeightedGraph.totalVolume`,
  `Combinatorics.WeightedGraph.totalVolume_eq_sum_sum_weight`,
  `Combinatorics.WeightedGraph.totalVolume_eq_two_mul_sum_edgeFinset`.
- `Combinatorics.WeightedGraph.cutWeight`, `Combinatorics.WeightedGraph.conductance`,
  `Combinatorics.WeightedGraph.cheegerCuts`, `Combinatorics.WeightedGraph.cheegerConst`,
  `Combinatorics.WeightedGraph.cheegerConst_eq_zero_iff`,
  `Combinatorics.WeightedGraph.cheegerConst_scale`,
  `Combinatorics.WeightedGraph.cheegerConst_map`,
  `Combinatorics.WeightedGraph.cheegerConst_ofSimpleGraph`.
- `Combinatorics.WeightedGraph.weightedPath3`, `Combinatorics.WeightedGraph.weightedCycle4`.
-/

public section

open Finset

namespace Combinatorics

/-! ### 1. Structure, Support Graph, Embeddings, and Operations -/

/-- A loopless, symmetric, nonnegative real-weighted undirected graph on vertex type `V`. -/
@[ext]
structure WeightedGraph (V : Type*) where
  /-- Symmetric nonnegative edge weight `w(u, v) ≥ 0`. -/
  weight : V → V → ℝ
  /-- Edge weights are nonnegative. -/
  weight_nonneg : ∀ u v, 0 ≤ weight u v
  /-- Edge weights are symmetric. -/
  weight_symm : ∀ u v, weight u v = weight v u
  /-- Loops carry zero weight. -/
  weight_self : ∀ v, weight v v = 0

namespace WeightedGraph

variable {V W : Type*}

/-- Positive weight is equivalent to nonzero weight. -/
theorem weight_pos_iff_ne_zero (G : WeightedGraph V) {u v : V} :
    0 < G.weight u v ↔ G.weight u v ≠ 0 :=
  ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (G.weight_nonneg u v) h.symm⟩

/-- The underlying support simple graph whose edges are pairs with strictly positive weight. -/
def supportGraph (G : WeightedGraph V) : SimpleGraph V where
  Adj u v := 0 < G.weight u v
  symm := ⟨fun _ _ h ↦ by rwa [G.weight_symm]⟩
  loopless := ⟨fun v h ↦ by linarith [G.weight_self v]⟩

@[simp, grind =]
theorem supportGraph_adj (G : WeightedGraph V) (u v : V) :
    G.supportGraph.Adj u v ↔ 0 < G.weight u v := by
  rfl

/-- Weight vanishes on every non-edge of the support graph. -/
theorem weight_eq_zero_of_not_adj (G : WeightedGraph V) {u v : V}
    (h : ¬ G.supportGraph.Adj u v) : G.weight u v = 0 :=
  le_antisymm (not_lt.mp h) (G.weight_nonneg u v)

/-- A weighted graph is connected when its support graph is connected. -/
def Connected (G : WeightedGraph V) : Prop := G.supportGraph.Connected

@[simp, grind =]
theorem connected_iff (G : WeightedGraph V) : G.Connected ↔ G.supportGraph.Connected := by
  rfl

/-- The zero-weight graph on `V`. -/
def zero : WeightedGraph V where
  weight _ _ := 0
  weight_nonneg _ _ := le_rfl
  weight_symm _ _ := rfl
  weight_self _ := rfl

@[simp, grind =]
theorem zero_weight (u v : V) : (zero : WeightedGraph V).weight u v = 0 := by
  rfl

@[simp, grind =]
theorem zero_supportGraph : (zero : WeightedGraph V).supportGraph = ⊥ := by
  ext u v; simp

/-- Canonical unit-weight embedding of a `SimpleGraph V` into `WeightedGraph V`. -/
noncomputable def ofSimpleGraph (H : SimpleGraph V) : WeightedGraph V where
  weight u v := by classical exact if H.Adj u v then 1 else 0
  weight_nonneg u v := by classical split_ifs <;> norm_num
  weight_symm u v := by classical simp only [H.adj_comm]
  weight_self v := by classical simp

/-- Definitional formula for `(ofSimpleGraph H).weight` with an explicit decidability instance. -/
theorem ofSimpleGraph_weight_def (H : SimpleGraph V) [DecidableRel H.Adj] (u v : V) :
    (ofSimpleGraph H).weight u v = if H.Adj u v then 1 else 0 := by
  unfold ofSimpleGraph; dsimp only; split_ifs <;> rfl

@[simp, grind =]
theorem ofSimpleGraph_weight_of_adj {H : SimpleGraph V} {u v : V} (h : H.Adj u v) :
    (ofSimpleGraph H).weight u v = 1 := by
  classical simp [ofSimpleGraph_weight_def, h]

@[simp, grind =]
theorem ofSimpleGraph_weight_of_not_adj {H : SimpleGraph V} {u v : V} (h : ¬ H.Adj u v) :
    (ofSimpleGraph H).weight u v = 0 := by
  classical simp [ofSimpleGraph_weight_def, h]

@[simp, grind =]
theorem ofSimpleGraph_supportGraph (H : SimpleGraph V) :
    (ofSimpleGraph H).supportGraph = H := by
  classical
  ext u v
  rw [supportGraph_adj, ofSimpleGraph_weight_def]
  split_ifs with h <;> simp [h]

@[simp, grind =]
theorem ofSimpleGraph_bot : ofSimpleGraph (⊥ : SimpleGraph V) = zero := by
  ext u v; simp

/-- Induced weighted subgraph on a vertex subset `S : Set V`. -/
def induce (G : WeightedGraph V) (S : Set V) : WeightedGraph S where
  weight u v := G.weight u.1 v.1
  weight_nonneg u v := G.weight_nonneg u.1 v.1
  weight_symm u v := G.weight_symm u.1 v.1
  weight_self v := G.weight_self v.1

@[simp, grind =]
theorem induce_weight (G : WeightedGraph V) (S : Set V) (u v : S) :
    (G.induce S).weight u v = G.weight u.1 v.1 := by
  rfl

@[simp, grind =]
theorem induce_supportGraph (G : WeightedGraph V) (S : Set V) :
    (G.induce S).supportGraph = G.supportGraph.induce S := by
  ext u v; rfl

/-- Relabelling (pushforward) of a weighted graph along a bijection `e : V ≃ W`. -/
def map (e : V ≃ W) (G : WeightedGraph V) : WeightedGraph W where
  weight x y := G.weight (e.symm x) (e.symm y)
  weight_nonneg _ _ := G.weight_nonneg _ _
  weight_symm _ _ := G.weight_symm _ _
  weight_self _ := G.weight_self _

@[simp, grind =]
theorem map_weight (e : V ≃ W) (G : WeightedGraph V) (x y : W) :
    (G.map e).weight x y = G.weight (e.symm x) (e.symm y) := by
  rfl

@[simp, grind =]
theorem map_id (G : WeightedGraph V) : G.map (Equiv.refl V) = G := by
  ext u v; rfl

/-- Composition of weighted-graph relabellings. -/
theorem map_comp {U : Type*} (e₁ : V ≃ W) (e₂ : W ≃ U) (G : WeightedGraph V) :
    (G.map e₁).map e₂ = G.map (e₁.trans e₂) := by
  ext u v; rfl

/-- Support-graph isomorphism induced by relabelling along `e : V ≃ W`. -/
def mapSupportGraphIso (e : V ≃ W) (G : WeightedGraph V) :
    G.supportGraph ≃g (G.map e).supportGraph where
  toEquiv := e
  map_rel_iff' := by
    intro u v
    simp only [supportGraph_adj, map_weight, Equiv.symm_apply_apply]

@[simp, grind =]
theorem mapSupportGraphIso_apply (e : V ≃ W) (G : WeightedGraph V) (u : V) :
    G.mapSupportGraphIso e u = e u := by
  rfl

@[simp, grind =]
theorem mapSupportGraphIso_symm_apply (e : V ≃ W) (G : WeightedGraph V) (w : W) :
    (G.mapSupportGraphIso e).symm w = e.symm w := by
  rfl

/-- Relabelling preserves connectedness. -/
theorem map_connected_iff (e : V ≃ W) (G : WeightedGraph V) :
    (G.map e).Connected ↔ G.Connected := by
  let iso := G.mapSupportGraphIso e
  constructor
  · intro h
    have : Nonempty V := ⟨e.symm h.nonempty.some⟩
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨p⟩ := h.preconnected (iso u) (iso v)
    have q := p.map iso.symm.toHom
    simpa [iso] using q.reachable
  · intro h
    have : Nonempty W := ⟨e h.nonempty.some⟩
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨p⟩ := h.preconnected (iso.symm x) (iso.symm y)
    have q := p.map iso.toHom
    simpa [iso] using q.reachable

/-- Scaling all edge weights of `G` by a nonnegative real scalar `c ≥ 0`. -/
def scale (c : ℝ) (hc : 0 ≤ c) (G : WeightedGraph V) : WeightedGraph V where
  weight u v := c * G.weight u v
  weight_nonneg u v := mul_nonneg hc (G.weight_nonneg u v)
  weight_symm u v := by rw [G.weight_symm]
  weight_self v := by rw [G.weight_self, mul_zero]

@[simp, grind =]
theorem scale_weight (c : ℝ) (hc : 0 ≤ c) (G : WeightedGraph V) (u v : V) :
    (G.scale c hc).weight u v = c * G.weight u v := by
  rfl

@[simp, grind =]
theorem scale_zero (G : WeightedGraph V) : G.scale 0 le_rfl = zero := by
  ext u v; simp

@[simp, grind =]
theorem scale_one (G : WeightedGraph V) : G.scale 1 zero_le_one = G := by
  ext u v; simp

/-- Strictly positive scaling preserves the support graph. -/
theorem scale_supportGraph (G : WeightedGraph V) {c : ℝ} (hc : 0 < c) :
    (G.scale c hc.le).supportGraph = G.supportGraph := by
  ext u v
  simp only [supportGraph_adj, scale_weight]
  exact mul_pos_iff_of_pos_left hc

/-- Strictly positive scaling preserves connectedness. -/
theorem scale_connected_iff (G : WeightedGraph V) {c : ℝ} (hc : 0 < c) :
    (G.scale c hc.le).Connected ↔ G.Connected := by
  simp only [connected_iff, G.scale_supportGraph hc]

/-- Edgewise sum of two weighted graphs on the same vertex set `V`. -/
def add (G₁ G₂ : WeightedGraph V) : WeightedGraph V where
  weight u v := G₁.weight u v + G₂.weight u v
  weight_nonneg u v := add_nonneg (G₁.weight_nonneg u v) (G₂.weight_nonneg u v)
  weight_symm u v := by rw [G₁.weight_symm, G₂.weight_symm]
  weight_self v := by rw [G₁.weight_self, G₂.weight_self, _root_.add_zero]

@[simp, grind =]
theorem add_weight (G₁ G₂ : WeightedGraph V) (u v : V) :
    (G₁.add G₂).weight u v = G₁.weight u v + G₂.weight u v := by
  rfl

/-- Addition of weighted graphs is commutative. -/
theorem add_comm (G₁ G₂ : WeightedGraph V) : G₁.add G₂ = G₂.add G₁ := by
  ext u v; exact _root_.add_comm _ _

/-- Addition of weighted graphs is associative. -/
theorem add_assoc (G₁ G₂ G₃ : WeightedGraph V) : (G₁.add G₂).add G₃ = G₁.add (G₂.add G₃) := by
  ext u v; exact _root_.add_assoc _ _ _

@[simp, grind =]
theorem add_zero (G : WeightedGraph V) : G.add zero = G := by
  ext u v; simp

@[simp, grind =]
theorem zero_add (G : WeightedGraph V) : zero.add G = G := by
  ext u v; simp

/-- The support graph of a sum is the join of the support graphs. -/
@[simp, grind =]
theorem add_supportGraph (G₁ G₂ : WeightedGraph V) :
    (G₁.add G₂).supportGraph = G₁.supportGraph ⊔ G₂.supportGraph := by
  ext u v
  simp only [supportGraph_adj, add_weight, SimpleGraph.sup_adj]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra h'
    push Not at h'
    linarith [h'.1, h'.2]
  · rcases h with h1 | h2
    · linarith [G₂.weight_nonneg u v]
    · linarith [G₁.weight_nonneg u v]

/-- Symmetric nonnegative weight matrix `W_{u,v} = w(u, v)` of a weighted graph. -/
def weightMatrix (G : WeightedGraph V) : Matrix V V ℝ := Matrix.of G.weight

/-- Definitional expansion of `WeightedGraph.weightMatrix`. -/
theorem weightMatrix_def (G : WeightedGraph V) : G.weightMatrix = Matrix.of G.weight := by
  rfl

@[simp, grind =]
theorem weightMatrix_apply (G : WeightedGraph V) (u v : V) :
    G.weightMatrix u v = G.weight u v := by
  rfl

/-- The weight matrix of a weighted graph is symmetric. -/
theorem isSymm_weightMatrix (G : WeightedGraph V) : G.weightMatrix.IsSymm := by
  ext u v; exact G.weight_symm v u

/-! ### 2. Canonical Resistor Network Equivalence and Effective Resistance -/

/-- View a weighted graph as an `ElectricalNetwork.ResistorNetwork` with edge conductances given
by its weights. -/
def toResistorNetwork (G : WeightedGraph V) : ElectricalNetwork.ResistorNetwork V where
  conductance := G.weight
  conductance_nonneg := G.weight_nonneg
  conductance_symm := G.weight_symm
  conductance_self := G.weight_self

@[simp, grind =]
theorem toResistorNetwork_conductance (G : WeightedGraph V) (u v : V) :
    G.toResistorNetwork.conductance u v = G.weight u v := by
  rfl

@[simp, grind =]
theorem toResistorNetwork_supportGraph (G : WeightedGraph V) :
    G.toResistorNetwork.supportGraph = G.supportGraph := by
  rfl

/-- `toResistorNetwork` preserves connectedness. -/
theorem toResistorNetwork_connected_iff (G : WeightedGraph V) :
    G.toResistorNetwork.Connected ↔ G.Connected := by
  rfl

/-- View an `ElectricalNetwork.ResistorNetwork` as a `WeightedGraph`. -/
def ofResistorNetwork (N : ElectricalNetwork.ResistorNetwork V) : WeightedGraph V where
  weight := N.conductance
  weight_nonneg := N.conductance_nonneg
  weight_symm := N.conductance_symm
  weight_self := N.conductance_self

@[simp, grind =]
theorem ofResistorNetwork_weight (N : ElectricalNetwork.ResistorNetwork V) (u v : V) :
    (ofResistorNetwork N).weight u v = N.conductance u v := by
  rfl

/-- Canonical equivalence between `WeightedGraph V` and `ElectricalNetwork.ResistorNetwork V`. -/
def resistorNetworkEquiv : WeightedGraph V ≃ ElectricalNetwork.ResistorNetwork V where
  toFun := toResistorNetwork
  invFun := ofResistorNetwork
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem resistorNetworkEquiv_apply (G : WeightedGraph V) :
    resistorNetworkEquiv G = G.toResistorNetwork := by
  rfl

@[simp, grind =]
theorem resistorNetworkEquiv_symm_apply (N : ElectricalNetwork.ResistorNetwork V) :
    resistorNetworkEquiv.symm N = ofResistorNetwork N := by
  rfl

@[simp, grind =]
theorem ofResistorNetwork_toResistorNetwork (G : WeightedGraph V) :
    ofResistorNetwork G.toResistorNetwork = G := by
  rfl

@[simp, grind =]
theorem toResistorNetwork_ofResistorNetwork (N : ElectricalNetwork.ResistorNetwork V) :
    (ofResistorNetwork N).toResistorNetwork = N := by
  rfl

/-- `toResistorNetwork` intertwines nonnegative weight scaling. -/
theorem toResistorNetwork_scale (c : ℝ) (hc : 0 ≤ c) (G : WeightedGraph V) :
    (G.scale c hc).toResistorNetwork = G.toResistorNetwork.scale c hc := by
  rfl

/-- `toResistorNetwork` intertwines vertex relabelling. -/
theorem toResistorNetwork_map (e : V ≃ W) (G : WeightedGraph V) :
    (G.map e).toResistorNetwork = G.toResistorNetwork.map e := by
  rfl

/-- `toResistorNetwork` sends `ofSimpleGraph H` to `H.resistorNetwork 1`. -/
theorem toResistorNetwork_ofSimpleGraph (H : SimpleGraph V) :
    (ofSimpleGraph H).toResistorNetwork = H.resistorNetwork 1 := by
  ext u v
  classical
  rw [toResistorNetwork_conductance, ofSimpleGraph_weight_def, H.resistorNetwork_conductance]
  by_cases h : H.Adj u v <;> simp [h]

section EffectiveResistance

variable [Fintype V]

/-- Effective resistance `R_eff(G; s, t)` between vertices `s` and `t`, inherited canonically from
the associated resistor network `G.toResistorNetwork`. -/
noncomputable def effectiveResistance (G : WeightedGraph V) (s t : V) : ℝ :=
  G.toResistorNetwork.effectiveResistance s t

/-- Definitional expansion of `WeightedGraph.effectiveResistance`. -/
theorem effectiveResistance_def (G : WeightedGraph V) (s t : V) :
    G.effectiveResistance s t = G.toResistorNetwork.effectiveResistance s t := by
  rfl

/-- Effective conductance `C_eff(G; s, t)` between vertices `s` and `t`. -/
noncomputable def effectiveConductance (G : WeightedGraph V) (s t : V) : ℝ :=
  G.toResistorNetwork.effectiveConductance s t

/-- Definitional expansion of `WeightedGraph.effectiveConductance`. -/
theorem effectiveConductance_def (G : WeightedGraph V) (s t : V) :
    G.effectiveConductance s t = G.toResistorNetwork.effectiveConductance s t := by
  rfl

/-- Effective resistance is nonnegative. -/
theorem effectiveResistance_nonneg (G : WeightedGraph V) (s t : V) :
    0 ≤ G.effectiveResistance s t :=
  G.toResistorNetwork.effectiveResistance_nonneg s t

@[simp, grind =]
theorem effectiveResistance_self (G : WeightedGraph V) (s : V) :
    G.effectiveResistance s s = 0 :=
  G.toResistorNetwork.effectiveResistance_self s

/-- Effective resistance is symmetric in its endpoints. -/
theorem effectiveResistance_symm (G : WeightedGraph V) (s t : V) :
    G.effectiveResistance s t = G.effectiveResistance t s :=
  G.toResistorNetwork.effectiveResistance_symm s t

/-- Effective resistance between distinct reachable vertices is strictly positive. -/
theorem effectiveResistance_pos_of_ne_of_reachable (G : WeightedGraph V) {s t : V}
    (hst : s ≠ t) (hreach : G.supportGraph.Reachable s t) :
    0 < G.effectiveResistance s t :=
  G.toResistorNetwork.effectiveResistance_pos_of_ne_of_reachable hst hreach

/-- Dirichlet–Thomson duality: `R_eff(G; s, t) * C_eff(G; s, t) = 1` for distinct reachable
vertices `s` and `t`. -/
theorem effectiveResistance_mul_effectiveConductance (G : WeightedGraph V) {s t : V}
    (hst : s ≠ t) (hreach : G.supportGraph.Reachable s t) :
    G.effectiveResistance s t * G.effectiveConductance s t = 1 :=
  G.toResistorNetwork.effectiveResistance_mul_effectiveConductance hst hreach

/-- **Rayleigh monotonicity**: increasing edge weights can only decrease effective resistance. -/
theorem effectiveResistance_anti_of_le {G₁ G₂ : WeightedGraph V}
    (hle : ∀ u v, G₁.weight u v ≤ G₂.weight u v) {s t : V}
    (hreach : G₁.supportGraph.Reachable s t) :
    G₂.effectiveResistance s t ≤ G₁.effectiveResistance s t :=
  ElectricalNetwork.ResistorNetwork.effectiveResistance_anti_of_le hle hreach

/-- Scaling all weights by `c > 0` scales effective resistance by `c⁻¹`. -/
theorem effectiveResistance_scale (G : WeightedGraph V) {c : ℝ} (hc : 0 < c) (s t : V) :
    (G.scale c hc.le).effectiveResistance s t = c⁻¹ * G.effectiveResistance s t :=
  G.toResistorNetwork.effectiveResistance_scale hc s t

/-- Relabelling preserves effective resistance. -/
theorem effectiveResistance_map [Fintype W] (e : V ≃ W) (G : WeightedGraph V) (s t : V) :
    (G.map e).effectiveResistance (e s) (e t) = G.effectiveResistance s t :=
  G.toResistorNetwork.effectiveResistance_map e s t

/-- Unit-weight effective resistance agrees with `SimpleGraph.effectiveResistance` at resistance
`1`. -/
theorem effectiveResistance_ofSimpleGraph (H : SimpleGraph V) (s t : V) :
    (ofSimpleGraph H).effectiveResistance s t = H.effectiveResistance 1 s t := by
  rw [effectiveResistance_def, toResistorNetwork_ofSimpleGraph, H.effectiveResistance_def]

/-- **Foster's first theorem** for connected weighted graphs:
`(1 / 2) * ∑ u, ∑ v, w(u, v) * R_eff(G; u, v) = |V| - 1`. -/
theorem foster_first_theorem {G : WeightedGraph V} (hconn : G.Connected) :
    (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.weight u v * G.effectiveResistance u v =
      (Fintype.card V : ℝ) - 1 :=
  G.toResistorNetwork.foster_first_theorem hconn

end EffectiveResistance

/-! ### 3. Weighted Degrees, Volume, and Weighted Handshaking -/

section DegreeVolume

variable [Fintype V]

/-- Weighted degree `d_G(v) = ∑ u, w(v, u)` of a vertex `v`. -/
def weightedDegree (G : WeightedGraph V) (v : V) : ℝ := ∑ u : V, G.weight v u

/-- Definitional expansion of `WeightedGraph.weightedDegree`. -/
theorem weightedDegree_def (G : WeightedGraph V) (v : V) :
    G.weightedDegree v = ∑ u : V, G.weight v u := by
  rfl

/-- Every vertex has nonnegative weighted degree. -/
theorem weightedDegree_nonneg (G : WeightedGraph V) (v : V) : 0 ≤ G.weightedDegree v :=
  Finset.sum_nonneg fun u _ ↦ G.weight_nonneg v u

/-- A vertex has positive weighted degree iff it has at least one neighbor in `G.supportGraph`. -/
theorem weightedDegree_pos_iff (G : WeightedGraph V) (v : V) :
    0 < G.weightedDegree v ↔ ∃ u : V, G.supportGraph.Adj v u := by
  rw [weightedDegree_def]
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have h0 : ∑ u : V, G.weight v u = 0 :=
      Finset.sum_eq_zero fun u _ ↦ G.weight_eq_zero_of_not_adj (hnone u)
    linarith
  · rintro ⟨u, huv⟩
    exact lt_of_lt_of_le huv
      (Finset.single_le_sum (fun x _ ↦ G.weight_nonneg v x) (Finset.mem_univ u))

/-- A vertex has zero weighted degree iff all incident weights vanish. -/
theorem weightedDegree_eq_zero_iff (G : WeightedGraph V) (v : V) :
    G.weightedDegree v = 0 ↔ ∀ u : V, G.weight v u = 0 := by
  rw [weightedDegree_def, Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ G.weight_nonneg v u]
  simp

/-- If `d_G(v) = 0`, then every weight incident to `v` vanishes. -/
theorem weight_eq_zero_of_weightedDegree_eq_zero (G : WeightedGraph V) {v : V}
    (hv : G.weightedDegree v = 0) (u : V) : G.weight v u = 0 :=
  (G.weightedDegree_eq_zero_iff v).mp hv u

/-- Every vertex of a connected weighted graph on at least 2 vertices has positive weighted
degree. -/
theorem weightedDegree_pos_of_connected [Nontrivial V] {G : WeightedGraph V}
    (hconn : G.Connected) (v : V) : 0 < G.weightedDegree v := by
  rw [G.weightedDegree_pos_iff]
  obtain ⟨w, hvw⟩ := exists_ne v
  obtain ⟨p⟩ := hconn.preconnected v w
  cases p with
  | nil => exact absurd rfl hvw
  | @cons _ u _ huv _ => exact ⟨u, huv⟩

@[simp, grind =]
theorem weightedDegree_zero (v : V) : (zero : WeightedGraph V).weightedDegree v = 0 := by
  simp [weightedDegree_def]

/-- Scaling weights by `c ≥ 0` scales every weighted degree by `c`. -/
theorem weightedDegree_scale (c : ℝ) (hc : 0 ≤ c) (G : WeightedGraph V) (v : V) :
    (G.scale c hc).weightedDegree v = c * G.weightedDegree v := by
  simp [weightedDegree_def, Finset.mul_sum]

/-- Weighted degree is additive in the graph. -/
theorem weightedDegree_add (G₁ G₂ : WeightedGraph V) (v : V) :
    (G₁.add G₂).weightedDegree v = G₁.weightedDegree v + G₂.weightedDegree v := by
  simp [weightedDegree_def, Finset.sum_add_distrib]

/-- Relabelling preserves weighted degree. -/
theorem weightedDegree_map [Fintype W] (e : V ≃ W) (G : WeightedGraph V) (x : W) :
    (G.map e).weightedDegree x = G.weightedDegree (e.symm x) := by
  rw [weightedDegree_def, weightedDegree_def]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

/-- Weighted degree of `ofSimpleGraph H` equals the combinatorial degree `(H.degree v : ℝ)`. -/
theorem weightedDegree_ofSimpleGraph (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    (ofSimpleGraph H).weightedDegree v = (H.degree v : ℝ) := by
  rw [weightedDegree_def]
  simp_rw [ofSimpleGraph_weight_def]
  rw [Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  refine congrArg Finset.card ?_
  ext u
  simp [SimpleGraph.mem_neighborFinset]

/-- Volume `vol_G(S) = ∑ v ∈ S, d_G(v)` of a vertex subset `S : Finset V`. -/
def volume (G : WeightedGraph V) (S : Finset V) : ℝ := ∑ v ∈ S, G.weightedDegree v

/-- Definitional expansion of `WeightedGraph.volume`. -/
theorem volume_def (G : WeightedGraph V) (S : Finset V) :
    G.volume S = ∑ v ∈ S, G.weightedDegree v := by
  rfl

@[simp, grind =]
theorem volume_empty (G : WeightedGraph V) : G.volume ∅ = 0 := by
  simp [volume_def]

@[simp, grind =]
theorem volume_singleton (G : WeightedGraph V) (v : V) : G.volume {v} = G.weightedDegree v := by
  simp [volume_def]

/-- Volume is always nonnegative. -/
theorem volume_nonneg (G : WeightedGraph V) (S : Finset V) : 0 ≤ G.volume S :=
  Finset.sum_nonneg fun v _ ↦ G.weightedDegree_nonneg v

/-- Volume is monotone under subset inclusion. -/
theorem volume_mono (G : WeightedGraph V) {S T : Finset V} (hST : S ⊆ T) :
    G.volume S ≤ G.volume T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun v _ _ ↦ G.weightedDegree_nonneg v

/-- Volume is additive on disjoint vertex subsets. -/
theorem volume_union_of_disjoint [DecidableEq V] (G : WeightedGraph V) {S T : Finset V}
    (hdisj : Disjoint S T) : G.volume (S ∪ T) = G.volume S + G.volume T :=
  Finset.sum_union hdisj

/-- A subset has positive volume iff it contains a vertex of positive weighted degree. -/
theorem volume_pos_iff (G : WeightedGraph V) (S : Finset V) :
    0 < G.volume S ↔ ∃ v ∈ S, 0 < G.weightedDegree v := by
  rw [volume_def]
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have h0 : ∑ v ∈ S, G.weightedDegree v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ le_antisymm (hnone v hv) (G.weightedDegree_nonneg v)
    linarith
  · rintro ⟨v, hv, hdv⟩
    exact lt_of_lt_of_le hdv
      (Finset.single_le_sum (fun x _ ↦ G.weightedDegree_nonneg x) hv)

/-- Every nonempty subset has positive volume when all weighted degrees are positive. -/
theorem volume_pos_of_nonempty (G : WeightedGraph V) (hdeg : ∀ v : V, 0 < G.weightedDegree v)
    {S : Finset V} (hS : S.Nonempty) : 0 < G.volume S :=
  (G.volume_pos_iff S).mpr (let ⟨v, hv⟩ := hS; ⟨v, hv, hdeg v⟩)

/-- Scaling weights by `c ≥ 0` scales subset volumes by `c`. -/
theorem volume_scale (c : ℝ) (hc : 0 ≤ c) (G : WeightedGraph V) (S : Finset V) :
    (G.scale c hc).volume S = c * G.volume S := by
  simp [volume_def, weightedDegree_scale, Finset.mul_sum]

/-- Volume is additive in the graph. -/
theorem volume_add (G₁ G₂ : WeightedGraph V) (S : Finset V) :
    (G₁.add G₂).volume S = G₁.volume S + G₂.volume S := by
  simp [volume_def, weightedDegree_add, Finset.sum_add_distrib]

/-- Relabelling preserves subset volume. -/
theorem volume_map [Fintype W] (e : V ≃ W) (G : WeightedGraph V) (S : Finset V) :
    (G.map e).volume (S.map e.toEmbedding) = G.volume S := by
  rw [volume_def, volume_def, Finset.sum_map]
  exact Finset.sum_congr rfl fun v _ ↦ by simp [weightedDegree_map]

/-- Volume of `ofSimpleGraph H` agrees with `PaperLib.SimpleGraph.vol`. -/
theorem volume_ofSimpleGraph (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) :
    (ofSimpleGraph H).volume S = (PaperLib.SimpleGraph.vol H S : ℝ) := by
  rw [volume_def, H.vol_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun v _ ↦ weightedDegree_ofSimpleGraph H v

/-- Total volume `vol(G) = ∑ v, d_G(v)` of a finite weighted graph. -/
def totalVolume (G : WeightedGraph V) : ℝ := ∑ v : V, G.weightedDegree v

/-- Definitional expansion of `WeightedGraph.totalVolume`. -/
theorem totalVolume_def (G : WeightedGraph V) : G.totalVolume = ∑ v : V, G.weightedDegree v := by
  rfl

/-- Total volume equals the volume of `Finset.univ`. -/
theorem totalVolume_eq_volume_univ (G : WeightedGraph V) :
    G.totalVolume = G.volume Finset.univ := by
  rfl

/-- Total volume is nonnegative. -/
theorem totalVolume_nonneg (G : WeightedGraph V) : 0 ≤ G.totalVolume :=
  G.volume_nonneg Finset.univ

/-- Complement partition identity: `vol_G(S) + vol_G(Sᶜ) = vol(G)`. -/
theorem volume_add_volume_compl [DecidableEq V] (G : WeightedGraph V) (S : Finset V) :
    G.volume S + G.volume Sᶜ = G.totalVolume :=
  Finset.sum_add_sum_compl S G.weightedDegree

/-- **Weighted handshaking identity (ordered pairs)**: `vol(G) = ∑ u, ∑ v, w(u, v)`. -/
theorem totalVolume_eq_sum_sum_weight (G : WeightedGraph V) :
    G.totalVolume = ∑ u : V, ∑ v : V, G.weight u v := by
  rfl

/-- **Weighted handshaking identity (support edges)**:
`vol(G) = 2 * ∑ e ∈ G.supportGraph.edgeFinset, w(e)`. -/
theorem totalVolume_eq_two_mul_sum_edgeFinset (G : WeightedGraph V)
    [DecidableRel G.supportGraph.Adj] :
    G.totalVolume =
      2 * ∑ e ∈ G.supportGraph.edgeFinset, Sym2.lift ⟨G.weight, G.weight_symm⟩ e := by
  classical
  rw [totalVolume_eq_sum_sum_weight]
  have h1 : (∑ u : V, ∑ v : V, G.weight u v) =
      ∑ u : V, ∑ v ∈ G.supportGraph.neighborFinset u, G.weight u v := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    intro v _ hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    exact G.weight_eq_zero_of_not_adj hv
  rw [h1]
  let f : (Σ u : V, G.supportGraph.neighborFinset u) → Sym2 V := fun p ↦ s(p.1, p.2.1)
  have hsigma : (∑ u : V, ∑ v ∈ G.supportGraph.neighborFinset u, G.weight u v) =
      ∑ p : (Σ u : V, G.supportGraph.neighborFinset u), G.weight p.1 p.2.1 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    exact (Finset.sum_coe_sort (G.supportGraph.neighborFinset u) (fun v ↦ G.weight u v)).symm
  rw [hsigma]
  have hmap : ∀ p ∈ (Finset.univ : Finset (Σ u : V, G.supportGraph.neighborFinset u)),
      f p ∈ G.supportGraph.edgeFinset := fun p _ ↦ by
    rw [SimpleGraph.mem_edgeFinset]
    exact (SimpleGraph.mem_neighborFinset G.supportGraph p.1 p.2.1).mp p.2.2
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  cases e using Sym2.ind with | _ a b =>
    have hab : G.supportGraph.Adj a b := SimpleGraph.mem_edgeFinset.mp he
    have hne : a ≠ b := hab.ne
    let p₁ : Σ u : V, G.supportGraph.neighborFinset u :=
      ⟨a, ⟨b, (SimpleGraph.mem_neighborFinset _ _ _).mpr hab⟩⟩
    let p₂ : Σ u : V, G.supportGraph.neighborFinset u :=
      ⟨b, ⟨a, (SimpleGraph.mem_neighborFinset _ _ _).mpr hab.symm⟩⟩
    have hp12 : p₁ ≠ p₂ := fun h ↦ hne (congrArg Sigma.fst h)
    have hfib : (Finset.univ.filter fun p ↦ f p = s(a, b)) = ({p₁, p₂} : Finset _) := by
      ext ⟨u, ⟨v, hv⟩⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, f, Sym2.eq_iff, p₁, p₂, Sigma.mk.inj_iff]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · left; exact ⟨rfl, HEq.rfl⟩
        · right; exact ⟨rfl, HEq.rfl⟩
      · rintro (⟨rfl, hv'⟩ | ⟨rfl, hv'⟩)
        · left; exact ⟨rfl, by simpa using hv'⟩
        · right; exact ⟨rfl, by simpa using hv'⟩
    rw [hfib, Finset.sum_pair hp12]
    simp only [p₁, p₂, Sym2.lift_mk]
    rw [G.weight_symm b a]
    ring

/-- Scaling weights by `c ≥ 0` scales total volume by `c`. -/
theorem totalVolume_scale (c : ℝ) (hc : 0 ≤ c) (G : WeightedGraph V) :
    (G.scale c hc).totalVolume = c * G.totalVolume :=
  G.volume_scale c hc Finset.univ

/-- Total volume is additive in the graph. -/
theorem totalVolume_add (G₁ G₂ : WeightedGraph V) :
    (G₁.add G₂).totalVolume = G₁.totalVolume + G₂.totalVolume :=
  G₁.volume_add G₂ Finset.univ

/-- Relabelling preserves total volume. -/
theorem totalVolume_map [Fintype W] (e : V ≃ W) (G : WeightedGraph V) :
    (G.map e).totalVolume = G.totalVolume := by
  rw [totalVolume_def, totalVolume_def]
  exact Fintype.sum_equiv e.symm _ _ fun x ↦ G.weightedDegree_map e x

/-- Total volume of `ofSimpleGraph H` equals `2 * |E(H)|`. -/
theorem totalVolume_ofSimpleGraph (H : SimpleGraph V) [DecidableRel H.Adj] :
    (ofSimpleGraph H).totalVolume = 2 * (H.edgeFinset.card : ℝ) := by
  rw [totalVolume_eq_volume_univ, volume_ofSimpleGraph, H.vol_univ]
  push_cast
  rfl

end DegreeVolume

/-! ### 4. Cut Weight, Conductance, and Weighted Cheeger Constant -/

section CutWeightGeneral

/-- Cut weight `w(S, T) = ∑ u ∈ S, ∑ v ∈ T, w(u, v)` between two finite vertex subsets `S, T`. -/
def cutWeight (G : WeightedGraph V) (S T : Finset V) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ T, G.weight u v

/-- Definitional expansion of `WeightedGraph.cutWeight`. -/
theorem cutWeight_def (G : WeightedGraph V) (S T : Finset V) :
    G.cutWeight S T = ∑ u ∈ S, ∑ v ∈ T, G.weight u v := by
  rfl

/-- Cut weight is always nonnegative. -/
theorem cutWeight_nonneg (G : WeightedGraph V) (S T : Finset V) : 0 ≤ G.cutWeight S T :=
  Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ G.weight_nonneg u v

/-- Cut weight is symmetric: `w(S, T) = w(T, S)`. -/
theorem cutWeight_symm (G : WeightedGraph V) (S T : Finset V) :
    G.cutWeight S T = G.cutWeight T S := by
  rw [cutWeight_def, cutWeight_def, Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ G.weight_symm u v

@[simp, grind =]
theorem cutWeight_empty_left (G : WeightedGraph V) (T : Finset V) : G.cutWeight ∅ T = 0 := by
  simp [cutWeight_def]

@[simp, grind =]
theorem cutWeight_empty_right (G : WeightedGraph V) (S : Finset V) : G.cutWeight S ∅ = 0 := by
  simp [cutWeight_def]

/-- Scaling weights by `c ≥ 0` scales cut weights by `c`. -/
theorem cutWeight_scale (c : ℝ) (hc : 0 ≤ c) (G : WeightedGraph V) (S T : Finset V) :
    (G.scale c hc).cutWeight S T = c * G.cutWeight S T := by
  simp [cutWeight_def, Finset.mul_sum]

/-- Cut weight is additive in the graph. -/
theorem cutWeight_add (G₁ G₂ : WeightedGraph V) (S T : Finset V) :
    (G₁.add G₂).cutWeight S T = G₁.cutWeight S T + G₂.cutWeight S T := by
  simp [cutWeight_def, Finset.sum_add_distrib]

/-- Relabelling preserves cut weights. -/
theorem cutWeight_map (e : V ≃ W) (G : WeightedGraph V) (S T : Finset V) :
    (G.map e).cutWeight (S.map e.toEmbedding) (T.map e.toEmbedding) = G.cutWeight S T := by
  rw [cutWeight_def, cutWeight_def, Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun v _ ↦ by simp

end CutWeightGeneral

section CutsAndCheeger

variable [Fintype V]

/-- Boundary cut weight is symmetric under taking complements. -/
theorem cutWeight_compl_symm [DecidableEq V] (G : WeightedGraph V) (S : Finset V) :
    G.cutWeight Sᶜ S = G.cutWeight S Sᶜ :=
  G.cutWeight_symm Sᶜ S

/-- Internal plus boundary weight equals subset volume: `w(S, S) + w(S, Sᶜ) = vol_G(S)`. -/
theorem cutWeight_add_cutWeight_compl [DecidableEq V] (G : WeightedGraph V) (S : Finset V) :
    G.cutWeight S S + G.cutWeight S Sᶜ = G.volume S := by
  rw [cutWeight_def, cutWeight_def, volume_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_add_sum_compl, G.weightedDegree_def]

/-- Boundary cut weight is bounded above by subset volume: `w(S, Sᶜ) ≤ vol_G(S)`. -/
theorem cutWeight_compl_le_volume [DecidableEq V] (G : WeightedGraph V) (S : Finset V) :
    G.cutWeight S Sᶜ ≤ G.volume S := by
  linarith [G.cutWeight_add_cutWeight_compl S, G.cutWeight_nonneg S S]

/-- Boundary cut weight is bounded above by `min (vol_G(S)) (vol_G(Sᶜ))`. -/
theorem cutWeight_compl_le_min_volume [DecidableEq V] (G : WeightedGraph V) (S : Finset V) :
    G.cutWeight S Sᶜ ≤ min (G.volume S) (G.volume Sᶜ) :=
  le_min (G.cutWeight_compl_le_volume S)
    (by simpa [compl_compl, G.cutWeight_compl_symm S] using G.cutWeight_compl_le_volume Sᶜ)

/-- On a unit-weight simple graph, `cutWeight S Sᶜ` equals `SimpleGraph.edgeCutCount S`. -/
theorem cutWeight_compl_ofSimpleGraph [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset V) : (ofSimpleGraph H).cutWeight S Sᶜ = (H.edgeCutCount S : ℝ) := by
  rw [cutWeight_def, H.edgeCutCount_eq_card_filter]
  simp_rw [ofSimpleGraph_weight_def]
  rw [← Finset.sum_product', Finset.sum_boole]
  congr 1
  refine congrArg Finset.card ?_
  ext ⟨u, v⟩
  simp [Finset.mem_compl, and_assoc]

/-- In a connected weighted graph, every proper nonempty vertex subset has strictly positive
boundary cut weight. -/
theorem cutWeight_compl_pos_of_connected [DecidableEq V] {G : WeightedGraph V}
    (hconn : G.Connected) {S : Finset V} (hS : S.Nonempty) (hSn : S ≠ Finset.univ) :
    0 < G.cutWeight S Sᶜ := by
  obtain ⟨u, hu⟩ := hS
  have hSc : Sᶜ.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    exact hSn (by simpa [hempty] using (compl_compl S).symm)
  obtain ⟨v, hv⟩ := hSc
  obtain ⟨p⟩ := hconn.preconnected u v
  have hex : ∃ a ∈ S, ∃ b ∈ Sᶜ, G.supportGraph.Adj a b := by
    induction p with
    | nil => exact absurd hu (Finset.mem_compl.mp hv)
    | @cons x y z hxy q ih =>
      by_cases hy : y ∈ S
      · exact ih hy hv
      · exact ⟨x, hu, y, Finset.mem_compl.mpr hy, hxy⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hex
  rw [cutWeight_def]
  have hinner : G.weight a b ≤ ∑ v ∈ Sᶜ, G.weight a v :=
    Finset.single_le_sum (fun x _ ↦ G.weight_nonneg a x) hb
  have houter : (∑ v ∈ Sᶜ, G.weight a v) ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, G.weight u v :=
    Finset.single_le_sum (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ G.weight_nonneg x y) ha
  exact lt_of_lt_of_le hab (hinner.trans houter)

/-- In a disconnected weighted graph on a nonempty vertex set, there exists a proper nonempty
subset with zero boundary cut weight. -/
theorem exists_cutWeight_compl_eq_zero_of_not_connected [DecidableEq V] [Nonempty V]
    {G : WeightedGraph V} (hnot : ¬ G.Connected) :
    ∃ S : Finset V, S.Nonempty ∧ S ≠ Finset.univ ∧ G.cutWeight S Sᶜ = 0 := by
  classical
  have hnot_pre : ¬ G.supportGraph.Preconnected := fun h ↦ hnot ⟨h⟩
  unfold SimpleGraph.Preconnected at hnot_pre
  push Not at hnot_pre
  obtain ⟨u₀, v₀, hnr⟩ := hnot_pre
  let S : Finset V := Finset.univ.filter fun x ↦ G.supportGraph.Reachable u₀ x
  refine ⟨S, ⟨u₀, by simp [S]⟩, ?_, ?_⟩
  · intro huniv
    have hv₀ : v₀ ∈ S := huniv ▸ Finset.mem_univ v₀
    exact hnr (Finset.mem_filter.mp hv₀).2
  · rw [cutWeight_def]
    refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
    have ha' : G.supportGraph.Reachable u₀ a := (Finset.mem_filter.mp ha).2
    have hb' : ¬ G.supportGraph.Reachable u₀ b := by
      have := Finset.mem_compl.mp hb
      simpa [S] using this
    exact G.weight_eq_zero_of_not_adj fun hab ↦ hb' (ha'.trans hab.reachable)

/-- Conductance `φ_G(S) = w(S, Sᶜ) / min (vol_G(S)) (vol_G(Sᶜ))` of a vertex subset `S`. -/
noncomputable def conductance (G : WeightedGraph V) (S : Finset V) : ℝ :=
  let _ := Classical.decEq V
  G.cutWeight S Sᶜ / min (G.volume S) (G.volume Sᶜ)

/-- Definitional formula for `WeightedGraph.conductance`. -/
theorem conductance_def [DecidableEq V] (G : WeightedGraph V) (S : Finset V) :
    G.conductance S = G.cutWeight S Sᶜ / min (G.volume S) (G.volume Sᶜ) := by
  unfold conductance; congr!

/-- Conductance is symmetric under taking complements. -/
theorem conductance_compl [DecidableEq V] (G : WeightedGraph V) (S : Finset V) :
    G.conductance Sᶜ = G.conductance S := by
  rw [conductance_def, conductance_def, compl_compl, G.cutWeight_compl_symm S, min_comm]

/-- Conductance is always nonnegative. -/
theorem conductance_nonneg (G : WeightedGraph V) (S : Finset V) : 0 ≤ G.conductance S := by
  classical
  rw [conductance_def]
  exact div_nonneg (G.cutWeight_nonneg S Sᶜ) (le_min (G.volume_nonneg S) (G.volume_nonneg Sᶜ))

/-- Conductance is always at most `1`. -/
theorem conductance_le_one (G : WeightedGraph V) (S : Finset V) : G.conductance S ≤ 1 := by
  classical
  rw [conductance_def]
  rcases eq_or_lt_of_le (le_min (G.volume_nonneg S) (G.volume_nonneg Sᶜ)) with hm0 | hmpos
  · rw [← hm0, div_zero]; norm_num
  · exact (div_le_one hmpos).mpr (G.cutWeight_compl_le_min_volume S)

/-- Conductance is invariant under strictly positive weight scaling. -/
theorem conductance_scale (G : WeightedGraph V) {c : ℝ} (hc : 0 < c) (S : Finset V) :
    (G.scale c hc.le).conductance S = G.conductance S := by
  classical
  rw [conductance_def, conductance_def, G.cutWeight_scale c hc.le, G.volume_scale c hc.le,
    G.volume_scale c hc.le, ← mul_min_of_nonneg _ _ hc.le, mul_div_mul_left _ _ hc.ne']

/-- Relabelling preserves conductance. -/
theorem conductance_map [Fintype W] (e : V ≃ W) (G : WeightedGraph V) (S : Finset V) :
    (G.map e).conductance (S.map e.toEmbedding) = G.conductance S := by
  classical
  have hcompl : (S.map e.toEmbedding)ᶜ = Sᶜ.map e.toEmbedding := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_map_equiv]
  rw [conductance_def, conductance_def, hcompl, G.cutWeight_map e S Sᶜ, G.volume_map e S,
    G.volume_map e Sᶜ]

/-- On a unit-weight simple graph, `conductance S` agrees with `SimpleGraph.edgeExpansion S`. -/
theorem conductance_ofSimpleGraph [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset V) : (ofSimpleGraph H).conductance S = H.edgeExpansion S := by
  rw [conductance_def, H.edgeExpansion_def, cutWeight_compl_ofSimpleGraph, volume_ofSimpleGraph,
    volume_ofSimpleGraph]

/-- The family of admissible Cheeger cuts: subsets `S` with both `vol_G(S) > 0` and
`vol_G(Sᶜ) > 0`. -/
noncomputable def cheegerCuts (G : WeightedGraph V) : Finset (Finset V) :=
  let _ := Classical.decEq V
  Finset.univ.filter fun S ↦ 0 < G.volume S ∧ 0 < G.volume Sᶜ

/-- Definitional formula for `WeightedGraph.cheegerCuts`. -/
theorem cheegerCuts_def [DecidableEq V] (G : WeightedGraph V) :
    G.cheegerCuts = Finset.univ.filter fun S ↦ 0 < G.volume S ∧ 0 < G.volume Sᶜ := by
  unfold cheegerCuts; congr!

@[simp, grind =]
theorem mem_cheegerCuts_iff [DecidableEq V] (G : WeightedGraph V) (S : Finset V) :
    S ∈ G.cheegerCuts ↔ 0 < G.volume S ∧ 0 < G.volume Sᶜ := by
  rw [cheegerCuts_def]; simp

/-- Admissibility of a Cheeger cut is invariant under taking complements. -/
theorem mem_cheegerCuts_compl [DecidableEq V] (G : WeightedGraph V) {S : Finset V} :
    Sᶜ ∈ G.cheegerCuts ↔ S ∈ G.cheegerCuts := by
  rw [mem_cheegerCuts_iff, mem_cheegerCuts_iff, compl_compl, and_comm]

/-- When every vertex has positive weighted degree, `cheegerCuts` consists precisely of proper
nonempty subsets. -/
theorem mem_cheegerCuts_iff_of_weightedDegree_pos (G : WeightedGraph V)
    (hdeg : ∀ v : V, 0 < G.weightedDegree v) (S : Finset V) :
    S ∈ G.cheegerCuts ↔ S.Nonempty ∧ S ≠ Finset.univ := by
  classical
  rw [mem_cheegerCuts_iff]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨u, hu, _⟩ := (G.volume_pos_iff S).mp h1
    obtain ⟨v, hv, _⟩ := (G.volume_pos_iff Sᶜ).mp h2
    refine ⟨⟨u, hu⟩, fun huniv ↦ ?_⟩
    rw [huniv, Finset.compl_univ] at hv
    exact Finset.notMem_empty v hv
  · rintro ⟨hS, hSn⟩
    have hSc : Sᶜ.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact hSn (by simpa [hempty] using (compl_compl S).symm)
    exact ⟨G.volume_pos_of_nonempty hdeg hS, G.volume_pos_of_nonempty hdeg hSc⟩

/-- On at least 2 vertices with all weighted degrees positive, `cheegerCuts` is nonempty. -/
theorem cheegerCuts_nonempty_of_weightedDegree_pos (G : WeightedGraph V)
    (hcard : 2 ≤ Fintype.card V) (hdeg : ∀ v : V, 0 < G.weightedDegree v) :
    G.cheegerCuts.Nonempty := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  refine ⟨{u}, (G.mem_cheegerCuts_iff_of_weightedDegree_pos hdeg {u}).mpr ⟨⟨u, by simp⟩, ?_⟩⟩
  intro h
  have hv : v ∈ ({u} : Finset V) := h ▸ Finset.mem_univ v
  exact huv.symm (Finset.mem_singleton.mp hv)

/-- On a connected weighted graph with at least 2 vertices, `cheegerCuts` is nonempty. -/
theorem cheegerCuts_nonempty_of_connected {G : WeightedGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) : G.cheegerCuts.Nonempty := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact G.cheegerCuts_nonempty_of_weightedDegree_pos hcard (weightedDegree_pos_of_connected hconn)

/-- The weighted Cheeger constant (conductance) `h_G = min_{S ∈ cheegerCuts G} φ_G(S)` (and `0`
when `G.cheegerCuts` is empty). -/
noncomputable def cheegerConst (G : WeightedGraph V) : ℝ :=
  if h : G.cheegerCuts.Nonempty then (G.cheegerCuts.image G.conductance).min' (h.image _) else 0

/-- Definitional expansion of `WeightedGraph.cheegerConst`. -/
theorem cheegerConst_def (G : WeightedGraph V) :
    G.cheegerConst =
      if h : G.cheegerCuts.Nonempty then (G.cheegerCuts.image G.conductance).min' (h.image _)
      else 0 := by
  rfl

/-- The weighted Cheeger constant is nonnegative. -/
theorem cheegerConst_nonneg (G : WeightedGraph V) : 0 ≤ G.cheegerConst := by
  rw [cheegerConst_def]
  split_ifs with h
  · exact Finset.le_min' _ _ _ fun r hr ↦ by
      obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hr
      exact G.conductance_nonneg S
  · exact le_rfl

/-- The weighted Cheeger constant is at most `1`. -/
theorem cheegerConst_le_one (G : WeightedGraph V) : G.cheegerConst ≤ 1 := by
  rw [cheegerConst_def]
  split_ifs with h
  · obtain ⟨S, hS⟩ := h
    exact (Finset.min'_le _ _ (Finset.mem_image_of_mem G.conductance hS)).trans
      (G.conductance_le_one S)
  · norm_num

/-- Every admissible cut upper-bounds `G.cheegerConst`. -/
theorem cheegerConst_le_conductance (G : WeightedGraph V) {S : Finset V}
    (hS : S ∈ G.cheegerCuts) : G.cheegerConst ≤ G.conductance S := by
  have hne : G.cheegerCuts.Nonempty := ⟨S, hS⟩
  simp only [cheegerConst_def, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem G.conductance hS)

/-- Cut-weight form of the Cheeger lower bound: `h_G * min (vol S) (vol Sᶜ) ≤ w(S, Sᶜ)`. -/
theorem cheegerConst_mul_min_volume_le [DecidableEq V] (G : WeightedGraph V) {S : Finset V}
    (hS : S ∈ G.cheegerCuts) :
    G.cheegerConst * min (G.volume S) (G.volume Sᶜ) ≤ G.cutWeight S Sᶜ := by
  obtain ⟨h1, h2⟩ := (G.mem_cheegerCuts_iff S).mp hS
  have hmin : 0 < min (G.volume S) (G.volume Sᶜ) := lt_min h1 h2
  have hle := G.cheegerConst_le_conductance hS
  rw [G.conductance_def, le_div_iff₀ hmin] at hle
  exact hle

/-- Whenever `G.cheegerCuts` is nonempty, `G.cheegerConst` is attained by a cut `S` with
`vol_G(S) ≤ vol_G(Sᶜ)`. -/
theorem exists_conductance_eq_cheegerConst [DecidableEq V] (G : WeightedGraph V)
    (hne : G.cheegerCuts.Nonempty) :
    ∃ S ∈ G.cheegerCuts, G.volume S ≤ G.volume Sᶜ ∧ G.conductance S = G.cheegerConst := by
  have hmem := Finset.min'_mem (G.cheegerCuts.image G.conductance) (hne.image _)
  obtain ⟨S, hS, hEq⟩ := Finset.mem_image.mp hmem
  simp only [cheegerConst_def, hne, ↓reduceDIte]
  rcases le_total (G.volume S) (G.volume Sᶜ) with hle | hle
  · exact ⟨S, hS, hle, hEq⟩
  · exact ⟨Sᶜ, (G.mem_cheegerCuts_compl).mpr hS, by simpa using hle,
      (G.conductance_compl S).trans hEq⟩

/-- On a connected weighted graph with at least 2 vertices, `0 < G.cheegerConst`. -/
theorem cheegerConst_pos_of_connected {G : WeightedGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) : 0 < G.cheegerConst := by
  classical
  have hne := G.cheegerCuts_nonempty_of_connected hconn hcard
  obtain ⟨S, hS, _, hEq⟩ := G.exists_conductance_eq_cheegerConst hne
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg : ∀ v : V, 0 < G.weightedDegree v := weightedDegree_pos_of_connected hconn
  obtain ⟨hS_ne, hS_univ⟩ := (G.mem_cheegerCuts_iff_of_weightedDegree_pos hdeg S).mp hS
  obtain ⟨h1, h2⟩ := (G.mem_cheegerCuts_iff S).mp hS
  rw [← hEq, G.conductance_def]
  exact div_pos (G.cutWeight_compl_pos_of_connected hconn hS_ne hS_univ) (lt_min h1 h2)

/-- When `2 ≤ |V|` and every vertex has positive weighted degree, `h_G = 0 ↔ ¬ G.Connected`. -/
theorem cheegerConst_eq_zero_iff (G : WeightedGraph V) (hcard : 2 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 0 < G.weightedDegree v) : G.cheegerConst = 0 ↔ ¬ G.Connected := by
  classical
  constructor
  · intro h0 hconn
    linarith [cheegerConst_pos_of_connected hconn hcard]
  · intro hnot
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨S, hS_ne, hS_univ, hcut0⟩ := exists_cutWeight_compl_eq_zero_of_not_connected hnot
    have hS : S ∈ G.cheegerCuts :=
      (G.mem_cheegerCuts_iff_of_weightedDegree_pos hdeg S).mpr ⟨hS_ne, hS_univ⟩
    have hle := G.cheegerConst_le_conductance hS
    rw [G.conductance_def, hcut0, zero_div] at hle
    exact le_antisymm hle G.cheegerConst_nonneg

/-- The weighted Cheeger constant is invariant under strictly positive scaling. -/
theorem cheegerConst_scale (G : WeightedGraph V) {c : ℝ} (hc : 0 < c) :
    (G.scale c hc.le).cheegerConst = G.cheegerConst := by
  classical
  have hcuts : (G.scale c hc.le).cheegerCuts = G.cheegerCuts := by
    ext S
    simp only [mem_cheegerCuts_iff, G.volume_scale c hc.le, mul_pos_iff_of_pos_left hc]
  rw [cheegerConst_def, cheegerConst_def]
  by_cases hne : G.cheegerCuts.Nonempty
  · have hne' : (G.scale c hc.le).cheegerCuts.Nonempty := hcuts ▸ hne
    simp only [hne', hne, ↓reduceDIte]
    congr 1
    rw [hcuts]
    exact Finset.image_congr fun S _ ↦ G.conductance_scale hc S
  · have hne' : ¬ (G.scale c hc.le).cheegerCuts.Nonempty := by rwa [hcuts]
    simp only [hne', hne, ↓reduceDIte]

/-- The weighted Cheeger constant is invariant under vertex relabelling. -/
theorem cheegerConst_map [Fintype W] (e : V ≃ W) (G : WeightedGraph V) :
    (G.map e).cheegerConst = G.cheegerConst := by
  classical
  let mapS : Finset V ≃ Finset W :=
    { toFun := fun S ↦ S.map e.toEmbedding
      invFun := fun T ↦ T.map e.symm.toEmbedding
      left_inv := fun S ↦ by ext v; simp
      right_inv := fun T ↦ by ext w; simp }
  have hmem : ∀ S : Finset V, mapS S ∈ (G.map e).cheegerCuts ↔ S ∈ G.cheegerCuts := fun S ↦ by
    have hcompl : (mapS S)ᶜ = mapS Sᶜ := by
      ext w; simp [mapS]
    rw [mem_cheegerCuts_iff, mem_cheegerCuts_iff, hcompl]
    change 0 < (G.map e).volume (S.map e.toEmbedding) ∧
      0 < (G.map e).volume (Sᶜ.map e.toEmbedding) ↔ 0 < G.volume S ∧ 0 < G.volume Sᶜ
    rw [G.volume_map e S, G.volume_map e Sᶜ]
  have himg : (G.map e).cheegerCuts.image (G.map e).conductance =
      G.cheegerCuts.image G.conductance := by
    ext r
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨T, hT, rfl⟩
      refine ⟨mapS.symm T, (hmem (mapS.symm T)).mp (by simpa using hT), ?_⟩
      have hmap : (G.map e).conductance ((mapS.symm T).map e.toEmbedding) =
          G.conductance (mapS.symm T) := G.conductance_map e (mapS.symm T)
      have hT_eq : (mapS.symm T).map e.toEmbedding = T := mapS.apply_symm_apply T
      rw [hT_eq] at hmap
      exact hmap.symm
    · rintro ⟨S, hS, rfl⟩
      exact ⟨mapS S, (hmem S).mpr hS, G.conductance_map e S⟩
  have hne_iff : (G.map e).cheegerCuts.Nonempty ↔ G.cheegerCuts.Nonempty := by
    constructor
    · rintro ⟨T, hT⟩; exact ⟨mapS.symm T, (hmem (mapS.symm T)).mp (by simpa using hT)⟩
    · rintro ⟨S, hS⟩; exact ⟨mapS S, (hmem S).mpr hS⟩
  rw [cheegerConst_def, cheegerConst_def]
  by_cases hne : G.cheegerCuts.Nonempty
  · have hne' : (G.map e).cheegerCuts.Nonempty := hne_iff.mpr hne
    simp only [hne', hne, ↓reduceDIte]
    exact le_antisymm
      (Finset.le_min' _ _ _ fun r hr ↦ Finset.min'_le _ _ (himg ▸ hr))
      (Finset.le_min' _ _ _ fun r hr ↦ Finset.min'_le _ _ (himg.symm ▸ hr))
  · have hne' : ¬ (G.map e).cheegerCuts.Nonempty := fun h ↦ hne (hne_iff.mp h)
    simp only [hne', hne, ↓reduceDIte]

/-- On a unit-weight simple graph, `cheegerConst` agrees with `SimpleGraph.cheegerConstant`. -/
theorem cheegerConst_ofSimpleGraph [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    (ofSimpleGraph H).cheegerConst = H.cheegerConstant := by
  have hcuts : (ofSimpleGraph H).cheegerCuts = H.cheegerCuts := by
    ext S
    simp only [mem_cheegerCuts_iff, H.mem_cheegerCuts_iff, volume_ofSimpleGraph, Nat.cast_pos]
  rw [cheegerConst_def, H.cheegerConstant_def]
  by_cases hne : H.cheegerCuts.Nonempty
  · have hne' : (ofSimpleGraph H).cheegerCuts.Nonempty := hcuts ▸ hne
    simp only [hne', hne, ↓reduceDIte]
    congr 1
    rw [hcuts]
    exact Finset.image_congr fun S _ ↦ conductance_ofSimpleGraph H S
  · have hne' : ¬ (ofSimpleGraph H).cheegerCuts.Nonempty := by rwa [hcuts]
    simp only [hne', hne, ↓reduceDIte]

end CutsAndCheeger

/-! ### 5. Non-Degenerate Concrete Witnesses -/

section Witnesses

/-- Weighted 3-vertex path `0 —a— 1 —b— 2` with nonnegative edge weights `a, b ≥ 0`. -/
def weightedPath3 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : WeightedGraph (Fin 3) where
  weight u v :=
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then a
    else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then b
    else 0
  weight_nonneg u v := by split_ifs <;> linarith
  weight_symm u v := by fin_cases u <;> fin_cases v <;> simp
  weight_self v := by fin_cases v <;> simp

/-- Entrywise weight formula for `weightedPath3`. -/
theorem weightedPath3_weight (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (u v : Fin 3) :
    (weightedPath3 a b ha hb).weight u v =
      if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then a
      else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then b
      else 0 := by
  rfl

/-- Weighted 4-cycle `0 —a— 1 —b— 2 —a— 3 —b— 0` with alternating nonnegative weights
`a, b ≥ 0`. -/
def weightedCycle4 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : WeightedGraph (Fin 4) where
  weight u v :=
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then a
    else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) then b
    else 0
  weight_nonneg u v := by split_ifs <;> linarith
  weight_symm u v := by fin_cases u <;> fin_cases v <;> simp
  weight_self v := by fin_cases v <;> simp

/-- Entrywise weight formula for `weightedCycle4`. -/
theorem weightedCycle4_weight (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (u v : Fin 4) :
    (weightedCycle4 a b ha hb).weight u v =
      if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then a
      else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) then b
      else 0 := by
  rfl

/-- Concrete witness on the asymmetric weighted path `0 —1— 1 —2— 2`: weighted degrees `(1, 3, 2)`,
total volume `6`, connectedness, and series effective resistance `R_eff(0, 2) = 3 / 2`. -/
theorem weightedPath3_one_two_properties :
    let G := weightedPath3 1 2 (by norm_num) (by norm_num)
    G.Connected ∧ G.weightedDegree 0 = 1 ∧ G.weightedDegree 1 = 3 ∧ G.weightedDegree 2 = 2 ∧
      G.totalVolume = 6 ∧ G.effectiveResistance 0 2 = 3 / 2 := by
  intro G
  have h01 : G.supportGraph.Adj 0 1 := by simp [G, weightedPath3]
  have h12 : G.supportGraph.Adj 1 2 := by simp [G, weightedPath3]
  have hconn : G.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ x : Fin 3, G.supportGraph.Reachable 0 x := by
      intro x; fin_cases x
      · exact SimpleGraph.Reachable.refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
    exact (h0 u).symm.trans (h0 v)
  have hd0 : G.weightedDegree 0 = 1 := by
    simp [G, weightedDegree_def, weightedPath3]
  have hd1 : G.weightedDegree 1 = 3 := by
    simp [G, weightedDegree_def, Fin.sum_univ_three, weightedPath3]; norm_num
  have hd2 : G.weightedDegree 2 = 2 := by
    simp [G, weightedDegree_def, weightedPath3]
  have hvol : G.totalVolume = 6 := by
    rw [totalVolume_def, Fin.sum_univ_three, hd0, hd1, hd2]; norm_num
  have hres : G.effectiveResistance 0 2 = 3 / 2 := by
    let φ : Fin 3 → ℝ := ![3 / 2, 1 / 2, 0]
    have hφ : G.toResistorNetwork.IsUnitPotential 0 2 φ := by
      intro x
      fin_cases x <;>
        simp [G, φ, ElectricalNetwork.ResistorNetwork.netCurrent_apply,
          ElectricalNetwork.unitDemand_def, Fin.sum_univ_three, weightedPath3] <;>
        norm_num
    rw [effectiveResistance_def,
      G.toResistorNetwork.effectiveResistance_eq_of_isUnitPotential hφ]
    simp [φ]
  exact ⟨hconn, hd0, hd1, hd2, hvol, hres⟩

/-- Concrete witness on the weighted 4-cycle with alternating weights `(1, 2, 1, 2)`:
connectedness, 3-regular weighted degrees, total volume `12`, cut weight `2` across `{0, 3}`, and
exact Cheeger constant `h_G = 1 / 3`. -/
theorem weightedCycle4_one_two_properties :
    let G := weightedCycle4 1 2 (by norm_num) (by norm_num)
    G.Connected ∧ (∀ v : Fin 4, G.weightedDegree v = 3) ∧ G.totalVolume = 12 ∧
      G.cutWeight ({0, 3} : Finset (Fin 4)) ({0, 3} : Finset (Fin 4))ᶜ = 2 ∧
      G.cheegerConst = 1 / 3 := by
  intro G
  have h01 : G.supportGraph.Adj 0 1 := by simp [G, weightedCycle4]
  have h12 : G.supportGraph.Adj 1 2 := by simp [G, weightedCycle4]
  have h23 : G.supportGraph.Adj 2 3 := by simp [G, weightedCycle4]
  have hconn : G.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ x : Fin 4, G.supportGraph.Reachable 0 x := by
      intro x; fin_cases x
      · exact SimpleGraph.Reachable.refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    exact (h0 u).symm.trans (h0 v)
  have hdeg : ∀ v : Fin 4, G.weightedDegree v = 3 := by
    intro v
    fin_cases v <;>
      simp [G, weightedDegree_def, Fin.sum_univ_four, weightedCycle4] <;> norm_num
  have hvol : G.totalVolume = 12 := by
    rw [totalVolume_def, Fin.sum_univ_four, hdeg 0, hdeg 1, hdeg 2, hdeg 3]; norm_num
  let S₀ : Finset (Fin 4) := {0, 3}
  have hS₀_compl : S₀ᶜ = ({1, 2} : Finset (Fin 4)) := by decide
  have hcut₀ : G.cutWeight S₀ S₀ᶜ = 2 := by
    rw [hS₀_compl, cutWeight_def]
    simp [G, S₀, weightedCycle4]
    norm_num
  have hvol_S₀ : G.volume S₀ = 6 := by
    rw [volume_def]; simp [S₀, hdeg]; norm_num
  have hvol_S₀c : G.volume S₀ᶜ = 6 := by
    rw [hS₀_compl, volume_def]; simp [hdeg]; norm_num
  have hS₀_mem : S₀ ∈ G.cheegerCuts := by
    rw [mem_cheegerCuts_iff, hvol_S₀, hvol_S₀c]; norm_num
  have hcond_S₀ : G.conductance S₀ = 1 / 3 := by
    rw [conductance_def, hcut₀, hvol_S₀, hvol_S₀c]; norm_num
  have hle_third : G.cheegerConst ≤ 1 / 3 :=
    (G.cheegerConst_le_conductance hS₀_mem).trans_eq hcond_S₀
  have hthird_le : (1 / 3 : ℝ) ≤ G.cheegerConst := by
    obtain ⟨S, hS, hvol_le, hEq⟩ :=
      G.exists_conductance_eq_cheegerConst ⟨S₀, hS₀_mem⟩
    rw [← hEq, conductance_def, min_eq_left hvol_le]
    have hvolS_eq : G.volume S = 3 * (S.card : ℝ) := by
      rw [volume_def, Finset.sum_congr rfl fun v _ ↦ hdeg v, Finset.sum_const, nsmul_eq_mul]
      ring
    have hvolSc_eq : G.volume Sᶜ = 3 * (Sᶜ.card : ℝ) := by
      rw [volume_def, Finset.sum_congr rfl fun v _ ↦ hdeg v, Finset.sum_const, nsmul_eq_mul]
      ring
    obtain ⟨h1, h2⟩ := (G.mem_cheegerCuts_iff S).mp hS
    have hcard_pos : 0 < S.card := by
      have h1' : (0 : ℝ) < (S.card : ℝ) := by linarith [hvolS_eq]
      exact Nat.cast_pos.mp h1'
    have hcard_le : S.card ≤ 2 := by
      have hsum : S.card + Sᶜ.card = 4 := by simp
      rw [hvolS_eq, hvolSc_eq] at hvol_le
      have : (S.card : ℝ) ≤ (Sᶜ.card : ℝ) := by linarith
      have : S.card ≤ Sᶜ.card := Nat.cast_le.mp this
      omega
    rw [le_div_iff₀ h1, hvolS_eq]
    have hgoal : (S.card : ℝ) ≤ G.cutWeight S Sᶜ := by
      interval_cases hcard : S.card
      · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hcard
        have hcut1 : G.cutWeight {u} {u}ᶜ = G.weightedDegree u := by
          have hadd := G.cutWeight_add_cutWeight_compl {u}
          have hself : G.cutWeight {u} {u} = 0 := by simp [cutWeight_def, G.weight_self]
          rw [hself, _root_.zero_add, volume_singleton] at hadd
          exact hadd
        rw [hcut1, hdeg u]; norm_num
      · have h2le : (2 : ℝ) ≤ G.cutWeight S Sᶜ := by
          have hcut_cases : ∀ T : Finset (Fin 4), T.card = 2 → 2 ≤ G.cutWeight T Tᶜ := by
            intro T hT
            have hT_mem : T ∈ (Finset.univ : Finset (Finset (Fin 4))).filter (·.card = 2) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩
            have hlist :
                ((Finset.univ : Finset (Finset (Fin 4))).filter (·.card = 2)) =
                  {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
            rw [hlist] at hT_mem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hT_mem
            rcases hT_mem with rfl | rfl | rfl | rfl | rfl | rfl
            · rw [show ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} by decide, cutWeight_def]
              simp [G, weightedCycle4]
            · rw [show ({0, 2} : Finset (Fin 4))ᶜ = {1, 3} by decide, cutWeight_def]
              simp [G, weightedCycle4]; norm_num
            · rw [show ({0, 3} : Finset (Fin 4))ᶜ = {1, 2} by decide, cutWeight_def]
              simp [G, weightedCycle4]; norm_num
            · rw [show ({1, 2} : Finset (Fin 4))ᶜ = {0, 3} by decide, cutWeight_def]
              simp [G, weightedCycle4]; norm_num
            · rw [show ({1, 3} : Finset (Fin 4))ᶜ = {0, 2} by decide, cutWeight_def]
              simp [G, weightedCycle4]; norm_num
            · rw [show ({2, 3} : Finset (Fin 4))ᶜ = {0, 1} by decide, cutWeight_def]
              simp [G, weightedCycle4]
          exact hcut_cases S hcard
        simpa [hcard] using h2le
    linarith
  exact ⟨hconn, hdeg, hvol, hcut₀, le_antisymm hle_third hthird_le⟩

end Witnesses

end WeightedGraph

end Combinatorics
