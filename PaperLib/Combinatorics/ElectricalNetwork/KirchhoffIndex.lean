/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import PaperLib.Combinatorics.MatrixTree.SpectralKirchhoff
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Analysis.Matrix.PrincipalPivot.Basic
import PaperLib.Combinatorics.ElectricalNetwork.Kemeny
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Kirchhoff Index, Laplacian Pseudoinverse Trace Identity, and Canonical Graph Families

Defines the Kirchhoff index (total effective resistance) `Kf(N) = (1 / 2) ∑_{u, v} R_eff(N; u, v)`
for finite resistor networks and finite simple graphs, establishes basic properties (nonnegativity,
vanishing on subsingletons, isomorphism invariance, and conductance scaling), proves the classical
Klein–Randić trace identity `Kf(N) = |V| * tr(L_N⁺)` for connected networks (both via the spectral
pseudoinverse `Matrix.hermitianPseudoInverse` and via `Matrix.pinv`), introduces the `[0, ∞]`-valued
extended effective resistance `R_eff^∞` and extended Kirchhoff index `Kf^∞` (which take value `⊤`
on unreachable pairs and disconnected graphs and characterize connectivity via the Klein–Randić
trace identity), computes exact closed forms for path graphs `P_n` and cycle graphs `C_n`, and
gives concrete witnesses including a disconnected `Fin 3` graph with `Kf^∞(G) = ⊤` and finite
`tr((G.lapMatrix ℝ)⁺) = 1 / 2` demonstrating sharpness of the connectivity hypothesis.

## Main declarations

- **Resistor-network Kirchhoff index**: `ElectricalNetwork.ResistorNetwork.kirchhoffIndex`,
  `ElectricalNetwork.ResistorNetwork.kirchhoffIndex_def`,
  `ElectricalNetwork.ResistorNetwork.kirchhoffIndex_nonneg`,
  `ElectricalNetwork.ResistorNetwork.kirchhoffIndex_of_subsingleton`,
  `ElectricalNetwork.ResistorNetwork.kirchhoffIndex_map`,
  `ElectricalNetwork.ResistorNetwork.kirchhoffIndex_scale`,
  `ElectricalNetwork.ResistorNetwork.kirchhoffIndex_eq_card_mul_trace_hermitianPseudoInverse`,
  `ElectricalNetwork.ResistorNetwork.kirchhoffIndex_eq_card_mul_trace_pinv`,
  `ElectricalNetwork.ResistorNetwork.extendedEffectiveResistance`,
  `ElectricalNetwork.ResistorNetwork.extendedEffectiveResistance_def`,
  `ElectricalNetwork.ResistorNetwork.extendedEffectiveResistance_eq_ofReal_of_reachable`,
  `ElectricalNetwork.ResistorNetwork.extendedEffectiveResistance_eq_top_of_not_reachable`,
  `ElectricalNetwork.ResistorNetwork.extendedEffectiveResistance_eq_top_iff`,
  `ElectricalNetwork.ResistorNetwork.extendedKirchhoffIndex`,
  `ElectricalNetwork.ResistorNetwork.extendedKirchhoffIndex_def`,
  `ElectricalNetwork.ResistorNetwork.extendedKirchhoffIndex_eq_ofReal_of_preconnected`,
  `ElectricalNetwork.ResistorNetwork.extendedKirchhoffIndex_eq_ofReal_of_connected`,
  `ElectricalNetwork.ResistorNetwork.extendedKirchhoffIndex_eq_top_iff`,
  `ElectricalNetwork.ResistorNetwork.extendedKirchhoffIndex_eq_ofReal_card_mul_trace_iff`.
- **Simple-graph Kirchhoff index and trace identity**: `SimpleGraph.kirchhoffIndex`,
  `SimpleGraph.kirchhoffIndex_def`, `SimpleGraph.kirchhoffIndex_eq_half_sum_sum`,
  `SimpleGraph.kirchhoffIndex_nonneg`, `SimpleGraph.Iso.kirchhoffIndex_eq`,
  `SimpleGraph.resistorNetwork_one_laplacianMatrix`,
  `SimpleGraph.kirchhoffIndex_eq_card_mul_trace_hermitianPseudoInverse`,
  `SimpleGraph.kirchhoffIndex_eq_card_mul_trace_pinv`,
  `SimpleGraph.extendedKirchhoffIndex`, `SimpleGraph.extendedKirchhoffIndex_def`,
  `SimpleGraph.extendedKirchhoffIndex_eq_ofReal_of_connected`,
  `SimpleGraph.extendedKirchhoffIndex_eq_top_iff`,
  `SimpleGraph.extendedKirchhoffIndex_eq_ofReal_card_mul_trace_iff`.
- **Canonical graph families and witnesses**: `SimpleGraph.kirchhoffIndex_pathGraph`,
  `SimpleGraph.effectiveResistance_cycleGraph`, `SimpleGraph.kirchhoffIndex_cycleGraph`,
  `SimpleGraph.kirchhoffIndex_pathGraph_three_witness`,
  `SimpleGraph.kirchhoffIndex_cycleGraph_four_witness`,
  `SimpleGraph.exists_disconnected_kirchhoffIndex_ne_card_mul_trace`.
-/

public section

/-! ### 1. Kirchhoff Index of Finite Resistor Networks and the Klein–Randić Trace Identity -/

namespace ElectricalNetwork.ResistorNetwork

variable {V W : Type*}

/-- The **Kirchhoff index** (total effective resistance) of a finite resistor network `N`:
`Kf(N) = (1 / 2) * ∑ u, ∑ v, N.effectiveResistance u v`.
On connected networks all pairwise effective resistances are finite and `kirchhoffIndex` agrees
with `extendedKirchhoffIndex`; for possibly disconnected networks, use `extendedKirchhoffIndex`,
which takes value `⊤` (`+∞`) whenever two vertices are unreachable. -/
noncomputable def kirchhoffIndex [Fintype V] (N : ResistorNetwork V) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, N.effectiveResistance u v

/-- Definitional expansion of `ElectricalNetwork.ResistorNetwork.kirchhoffIndex`. -/
theorem kirchhoffIndex_def [Fintype V] (N : ResistorNetwork V) :
    N.kirchhoffIndex = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, N.effectiveResistance u v := by rfl

/-- The Kirchhoff index of any finite resistor network is nonnegative. -/
theorem kirchhoffIndex_nonneg [Fintype V] (N : ResistorNetwork V) : 0 ≤ N.kirchhoffIndex := by
  rw [kirchhoffIndex_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ N.effectiveResistance_nonneg _ _)

/-- On a subsingleton vertex type, the Kirchhoff index vanishes. -/
@[simp, grind =]
theorem kirchhoffIndex_of_subsingleton [Fintype V] [Subsingleton V] (N : ResistorNetwork V) :
    N.kirchhoffIndex = 0 := by
  rw [kirchhoffIndex_def]
  have hzero : ∀ u v : V, N.effectiveResistance u v = 0 := fun u v ↦ by
    rw [Subsingleton.elim u v, N.effectiveResistance_self]
  simp [hzero]

/-- Isomorphism invariance of the Kirchhoff index for finite resistor networks. -/
theorem kirchhoffIndex_map [Fintype V] [Fintype W] (e : V ≃ W) (N : ResistorNetwork V) :
    (N.map e).kirchhoffIndex = N.kirchhoffIndex := by
  rw [kirchhoffIndex_def, kirchhoffIndex_def]
  congr 1
  symm
  exact Fintype.sum_equiv e _ _ fun u ↦
    Fintype.sum_equiv e _ _ fun v ↦ (N.effectiveResistance_map e u v).symm

/-- Conductance scaling: scaling all conductances by `a > 0` scales `Kf(N)` by `a⁻¹`. -/
theorem kirchhoffIndex_scale [Fintype V] (N : ResistorNetwork V) {a : ℝ} (ha : 0 < a) :
    (N.scale a ha.le).kirchhoffIndex = a⁻¹ * N.kirchhoffIndex := by
  rw [kirchhoffIndex_def, kirchhoffIndex_def]
  simp_rw [N.effectiveResistance_scale ha, ← Finset.mul_sum]
  ring

/-- **Klein–Randić trace identity** (via `Matrix.hermitianPseudoInverse`). On any connected finite
resistor network `N`, `Kf(N) = |V| * tr(L_N⁺)`. -/
theorem kirchhoffIndex_eq_card_mul_trace_hermitianPseudoInverse [Fintype V] [DecidableEq V]
    {N : ResistorNetwork V} (hconn : N.Connected) :
    N.kirchhoffIndex =
      (Fintype.card V : ℝ) * N.laplacianMatrix.hermitianPseudoInverse.trace := by
  set P : Matrix V V ℝ := N.laplacianMatrix.hermitianPseudoInverse
  have hrow : ∀ u : V, ∑ v : V, P u v = 0 := fun u ↦ by
    have h0 := congrFun (congrFun N.hermitianPseudoInverse_laplacianMatrix_mul_allOnes u) u
    simpa [P, Matrix.mul_apply, allOnesMatrix_apply] using h0
  rw [kirchhoffIndex_def]
  have hinner : ∀ u : V, ∑ v : V, N.effectiveResistance u v =
      (Fintype.card V : ℝ) * P u u + P.trace := fun u ↦ by
    have hR : ∀ v : V, N.effectiveResistance u v = P u u + P v v - 2 * P u v := fun v ↦ by
      rw [← N.mpEffectiveResistance_eq_effectiveResistance_of_connected hconn u v,
        N.mpEffectiveResistance_eq_entry]
    simp_rw [hR]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum, hrow u, mul_zero, sub_zero]
    rfl
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have htr : ∑ u : V, P u u = P.trace := rfl
  rw [htr]
  ring

/-- **Klein–Randić trace identity** (via `Matrix.pinv`). On any connected finite resistor network
`N`, `Kf(N) = |V| * tr(L_N.pinv)`. -/
theorem kirchhoffIndex_eq_card_mul_trace_pinv [Fintype V] [DecidableEq V]
    {N : ResistorNetwork V} (hconn : N.Connected) :
    N.kirchhoffIndex = (Fintype.card V : ℝ) * N.laplacianMatrix.pinv.trace := by
  rw [kirchhoffIndex_eq_card_mul_trace_hermitianPseudoInverse hconn,
    N.isHermitian_laplacianMatrix.pinv_eq_hermitianPseudoInverse]

/-- The **extended effective resistance** `R_eff^∞(N; s, t) ∈ [0, ∞]` of a finite resistor
network `N` via Thomson's infimum in `ENNReal`. For reachable pairs it equals
`ENNReal.ofReal (N.effectiveResistance s t)`; for unreachable pairs the unit-flow set is empty
and the `ENNReal` infimum equals `⊤` (`+∞`). -/
noncomputable def extendedEffectiveResistance [Fintype V] (N : ResistorNetwork V)
    (s t : V) : ENNReal :=
  sInf ((fun θ ↦ ENNReal.ofReal (N.flowEnergy θ)) '' {θ | N.IsUnitFlow s t θ})

/-- Definitional expansion of `ElectricalNetwork.ResistorNetwork.extendedEffectiveResistance`. -/
theorem extendedEffectiveResistance_def [Fintype V] (N : ResistorNetwork V) (s t : V) :
    N.extendedEffectiveResistance s t =
      sInf ((fun θ ↦ ENNReal.ofReal (N.flowEnergy θ)) '' {θ | N.IsUnitFlow s t θ}) := by rfl

/-- When `s` and `t` are reachable in `N.supportGraph`, `R_eff^∞(N; s, t)` agrees with
`ENNReal.ofReal (N.effectiveResistance s t)`. -/
theorem extendedEffectiveResistance_eq_ofReal_of_reachable [Fintype V] {N : ResistorNetwork V}
    {s t : V} (h : N.supportGraph.Reachable s t) :
    N.extendedEffectiveResistance s t = ENNReal.ofReal (N.effectiveResistance s t) := by
  obtain ⟨φ, hφ⟩ := (N.exists_isUnitPotential_iff_reachable s t).mpr h
  rw [extendedEffectiveResistance_def, effectiveResistance_eq_of_isUnitPotential hφ,
    ← flowEnergy_ohmCurrent_eq_potential_diff hφ]
  refine le_antisymm
    (sInf_le ⟨N.ohmCurrent φ, hφ.isUnitFlow_ohmCurrent, rfl⟩)
    (le_sInf ?_)
  rintro _ ⟨θ, hθ, rfl⟩
  exact ENNReal.ofReal_le_ofReal (flowEnergy_ohmCurrent_le hφ hθ)

/-- When `s` and `t` are not reachable in `N.supportGraph`, no unit `s`-to-`t` flow exists and
`R_eff^∞(N; s, t) = ⊤`. -/
theorem extendedEffectiveResistance_eq_top_of_not_reachable [Fintype V] {N : ResistorNetwork V}
    {s t : V} (h : ¬ N.supportGraph.Reachable s t) :
    N.extendedEffectiveResistance s t = ⊤ := by
  have hempty : {θ | N.IsUnitFlow s t θ} = ∅ := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hθ ↦ h ((N.exists_isUnitFlow_iff_reachable s t).mp ⟨θ, hθ⟩)
  rw [extendedEffectiveResistance_def, hempty, Set.image_empty, sInf_empty]

/-- Extended effective resistance is infinite (`⊤`) if and only if `s` and `t` are unreachable. -/
theorem extendedEffectiveResistance_eq_top_iff [Fintype V] (N : ResistorNetwork V) (s t : V) :
    N.extendedEffectiveResistance s t = ⊤ ↔ ¬ N.supportGraph.Reachable s t := by
  constructor
  · intro htop hreach
    rw [N.extendedEffectiveResistance_eq_ofReal_of_reachable hreach] at htop
    exact ENNReal.ofReal_ne_top htop
  · exact N.extendedEffectiveResistance_eq_top_of_not_reachable

/-- The **extended Kirchhoff index** `Kf^∞(N) ∈ [0, ∞]` of a finite resistor network `N`:
`Kf^∞(N) = (1 / 2) * ∑ u, ∑ v, N.extendedEffectiveResistance u v`.
On connected networks this equals `ENNReal.ofReal N.kirchhoffIndex < ⊤`; whenever `N` has an
unreachable pair of vertices it equals `⊤` (`+∞`). -/
noncomputable def extendedKirchhoffIndex [Fintype V] (N : ResistorNetwork V) : ENNReal :=
  (2 : ENNReal)⁻¹ * ∑ u : V, ∑ v : V, N.extendedEffectiveResistance u v

/-- Definitional expansion of `ElectricalNetwork.ResistorNetwork.extendedKirchhoffIndex`. -/
theorem extendedKirchhoffIndex_def [Fintype V] (N : ResistorNetwork V) :
    N.extendedKirchhoffIndex =
      (2 : ENNReal)⁻¹ * ∑ u : V, ∑ v : V, N.extendedEffectiveResistance u v := by rfl

/-- On any network with preconnected support graph, `Kf^∞(N)` agrees with
`ENNReal.ofReal N.kirchhoffIndex`. -/
theorem extendedKirchhoffIndex_eq_ofReal_of_preconnected [Fintype V] {N : ResistorNetwork V}
    (hpre : N.supportGraph.Preconnected) :
    N.extendedKirchhoffIndex = ENNReal.ofReal N.kirchhoffIndex := by
  rw [extendedKirchhoffIndex_def, kirchhoffIndex_def]
  have hterm : ∀ u v : V,
      N.extendedEffectiveResistance u v = ENNReal.ofReal (N.effectiveResistance u v) :=
    fun u v ↦ N.extendedEffectiveResistance_eq_ofReal_of_reachable (hpre u v)
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ENNReal)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  simp_rw [hterm]
  rw [ENNReal.ofReal_mul (by positivity), hhalf,
    ENNReal.ofReal_sum_of_nonneg fun u _ ↦
      Finset.sum_nonneg fun v _ ↦ N.effectiveResistance_nonneg u v]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact (ENNReal.ofReal_sum_of_nonneg fun v _ ↦ N.effectiveResistance_nonneg u v).symm

/-- On any connected finite resistor network `N`, `Kf^∞(N) = ENNReal.ofReal N.kirchhoffIndex`. -/
theorem extendedKirchhoffIndex_eq_ofReal_of_connected [Fintype V] {N : ResistorNetwork V}
    (hconn : N.Connected) : N.extendedKirchhoffIndex = ENNReal.ofReal N.kirchhoffIndex :=
  N.extendedKirchhoffIndex_eq_ofReal_of_preconnected hconn.preconnected

/-- On a finite resistor network `N`, `Kf^∞(N) = ⊤` if and only if `N.supportGraph` is not
preconnected. -/
theorem extendedKirchhoffIndex_eq_top_iff [Fintype V] (N : ResistorNetwork V) :
    N.extendedKirchhoffIndex = ⊤ ↔ ¬ N.supportGraph.Preconnected := by
  constructor
  · intro htop hpre
    rw [N.extendedKirchhoffIndex_eq_ofReal_of_preconnected hpre] at htop
    exact ENNReal.ofReal_ne_top htop
  · intro hnot
    simp only [SimpleGraph.Preconnected, not_forall] at hnot
    obtain ⟨u, v, huv⟩ := hnot
    have hinner : ∑ w : V, N.extendedEffectiveResistance u w = ⊤ :=
      ENNReal.sum_eq_top.mpr ⟨v, Finset.mem_univ v,
        N.extendedEffectiveResistance_eq_top_of_not_reachable huv⟩
    have houter : ∑ x : V, ∑ w : V, N.extendedEffectiveResistance x w = ⊤ :=
      ENNReal.sum_eq_top.mpr ⟨u, Finset.mem_univ u, hinner⟩
    rw [extendedKirchhoffIndex_def, houter, ENNReal.mul_top]
    simp

/-- **Sharp Klein–Randić trace characterization** in `ENNReal`: on any nonempty finite resistor
network `N`, `Kf^∞(N) = ENNReal.ofReal (|V| * tr(L_N⁺))` holds if and only if `N` is connected. -/
theorem extendedKirchhoffIndex_eq_ofReal_card_mul_trace_iff [Fintype V] [DecidableEq V]
    [Nonempty V] (N : ResistorNetwork V) :
    N.extendedKirchhoffIndex =
      ENNReal.ofReal
        ((Fintype.card V : ℝ) * N.laplacianMatrix.hermitianPseudoInverse.trace) ↔
      N.Connected := by
  constructor
  · intro heq
    have hne : N.extendedKirchhoffIndex ≠ ⊤ := by
      rw [heq]
      exact ENNReal.ofReal_ne_top
    have hpre : N.supportGraph.Preconnected := by
      by_contra hnot
      exact hne (N.extendedKirchhoffIndex_eq_top_iff.mpr hnot)
    exact ⟨hpre⟩
  · intro hconn
    rw [N.extendedKirchhoffIndex_eq_ofReal_of_connected hconn,
      N.kirchhoffIndex_eq_card_mul_trace_hermitianPseudoInverse hconn]

end ElectricalNetwork.ResistorNetwork

/-! ### 2. Simple-Graph Kirchhoff Index, Trace Identity, and Canonical Graph Families -/

namespace SimpleGraph

open ElectricalNetwork

variable {V W : Type*}

/-- The **Kirchhoff index** of a finite simple graph `G`, defined as
`(G.resistorNetwork 1).kirchhoffIndex`. -/
noncomputable def kirchhoffIndex [Fintype V] (G : SimpleGraph V) : ℝ :=
  (G.resistorNetwork 1).kirchhoffIndex

/-- Definitional expansion of `SimpleGraph.kirchhoffIndex`. -/
theorem kirchhoffIndex_def [Fintype V] (G : SimpleGraph V) :
    G.kirchhoffIndex = (G.resistorNetwork 1).kirchhoffIndex := by rfl

/-- Explicit double-sum formula `Kf(G) = (1 / 2) ∑ u, ∑ v, R_eff(G, 1; u, v)`. -/
theorem kirchhoffIndex_eq_half_sum_sum [Fintype V] (G : SimpleGraph V) :
    G.kirchhoffIndex = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.effectiveResistance 1 u v := by
  rw [kirchhoffIndex_def, ResistorNetwork.kirchhoffIndex_def]
  simp_rw [effectiveResistance_def]

/-- The Kirchhoff index of any finite simple graph is nonnegative. -/
theorem kirchhoffIndex_nonneg [Fintype V] (G : SimpleGraph V) : 0 ≤ G.kirchhoffIndex := by
  rw [kirchhoffIndex_def]
  exact (G.resistorNetwork 1).kirchhoffIndex_nonneg

/-- Isomorphism invariance of the simple-graph Kirchhoff index. -/
theorem Iso.kirchhoffIndex_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : H.kirchhoffIndex = G.kirchhoffIndex := by
  rw [kirchhoffIndex_eq_half_sum_sum, kirchhoffIndex_eq_half_sum_sum]
  congr 1
  symm
  exact Fintype.sum_equiv e _ _ fun u ↦
    Fintype.sum_equiv e _ _ fun v ↦ (effectiveResistance_map_iso e 1 u v).symm

/-- The resistor-network Laplacian `(G.resistorNetwork 1).laplacianMatrix` agrees with Mathlib's
combinatorial graph Laplacian `G.lapMatrix ℝ`. -/
theorem resistorNetwork_one_laplacianMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.resistorNetwork 1).laplacianMatrix = G.lapMatrix ℝ := by
  ext i j
  rw [ResistorNetwork.laplacianMatrix_apply, lapMatrix, Matrix.sub_apply, degMatrix,
    Matrix.diagonal_apply, adjMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, G.loopless.irrefl, sub_zero, degree_eq_sum_if_adj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hik : G.Adj i k <;> simp [hik]
  · simp only [hij, ↓reduceIte, zero_sub]
    by_cases hadj : G.Adj i j <;> simp [hadj]

/-- **Klein–Randić trace identity** for connected simple graphs (via `hermitianPseudoInverse`). -/
theorem kirchhoffIndex_eq_card_mul_trace_hermitianPseudoInverse [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.kirchhoffIndex = (Fintype.card V : ℝ) * (G.lapMatrix ℝ).hermitianPseudoInverse.trace := by
  rw [kirchhoffIndex_def,
    ResistorNetwork.kirchhoffIndex_eq_card_mul_trace_hermitianPseudoInverse
      ((G.resistorNetwork_connected_iff_of_pos one_pos).mpr hG),
    resistorNetwork_one_laplacianMatrix]

/-- **Klein–Randić trace identity** for connected simple graphs (via `Matrix.pinv`). -/
theorem kirchhoffIndex_eq_card_mul_trace_pinv [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.kirchhoffIndex = (Fintype.card V : ℝ) * (G.lapMatrix ℝ).pinv.trace := by
  rw [kirchhoffIndex_def,
    ResistorNetwork.kirchhoffIndex_eq_card_mul_trace_pinv
      ((G.resistorNetwork_connected_iff_of_pos one_pos).mpr hG),
    resistorNetwork_one_laplacianMatrix]

/-- The **extended Kirchhoff index** `Kf^∞(G) ∈ [0, ∞]` of a finite simple graph `G`, defined as
`(G.resistorNetwork 1).extendedKirchhoffIndex`. -/
noncomputable def extendedKirchhoffIndex [Fintype V] (G : SimpleGraph V) : ENNReal :=
  (G.resistorNetwork 1).extendedKirchhoffIndex

/-- Definitional expansion of `SimpleGraph.extendedKirchhoffIndex`. -/
theorem extendedKirchhoffIndex_def [Fintype V] (G : SimpleGraph V) :
    G.extendedKirchhoffIndex = (G.resistorNetwork 1).extendedKirchhoffIndex := by rfl

/-- On any connected simple graph `G`, `Kf^∞(G)` agrees with `ENNReal.ofReal G.kirchhoffIndex`. -/
theorem extendedKirchhoffIndex_eq_ofReal_of_connected [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : G.extendedKirchhoffIndex = ENNReal.ofReal G.kirchhoffIndex := by
  rw [extendedKirchhoffIndex_def, kirchhoffIndex_def]
  exact ResistorNetwork.extendedKirchhoffIndex_eq_ofReal_of_connected
    ((G.resistorNetwork_connected_iff_of_pos one_pos).mpr hG)

/-- On a finite simple graph `G`, `Kf^∞(G) = ⊤` if and only if `G` is not preconnected. -/
theorem extendedKirchhoffIndex_eq_top_iff [Fintype V] (G : SimpleGraph V) :
    G.extendedKirchhoffIndex = ⊤ ↔ ¬ G.Preconnected := by
  rw [extendedKirchhoffIndex_def, ResistorNetwork.extendedKirchhoffIndex_eq_top_iff,
    resistorNetwork_supportGraph_of_pos G one_pos]

/-- **Sharp Klein–Randić trace characterization** in `ENNReal`: on any nonempty finite simple graph
`G`, `Kf^∞(G) = ENNReal.ofReal (|V| * tr((G.lapMatrix ℝ)⁺))` holds if and only if `G` is
connected. -/
theorem extendedKirchhoffIndex_eq_ofReal_card_mul_trace_iff [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.extendedKirchhoffIndex =
      ENNReal.ofReal
        ((Fintype.card V : ℝ) * (G.lapMatrix ℝ).hermitianPseudoInverse.trace) ↔
      G.Connected := by
  rw [extendedKirchhoffIndex_def, ← resistorNetwork_one_laplacianMatrix,
    ResistorNetwork.extendedKirchhoffIndex_eq_ofReal_card_mul_trace_iff,
    G.resistorNetwork_connected_iff_of_pos one_pos]

private lemma sum_range_cast_real (m : ℕ) :
    2 * ∑ k ∈ Finset.range m, (k : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one]; ring

private lemma sum_range_sq_cast_real (m : ℕ) :
    6 * ∑ k ∈ Finset.range m, (k : ℝ) ^ 2 = (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one]; ring

/-- Kirchhoff index of the path graph `P_n`: `Kf(P_n) = n (n^2 - 1) / 6`. -/
theorem kirchhoffIndex_pathGraph (n : ℕ) :
    (pathGraph n).kirchhoffIndex = (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 6 := by
  rw [kirchhoffIndex_eq_half_sum_sum]
  simp_rw [effectiveResistance_pathGraph]
  suffices h : ∑ i : Fin n, ∑ j : Fin n, |(i : ℝ) - (j : ℝ)| =
      (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 3 by
    rw [h]; ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, sub_self, abs_zero, add_zero]
    have hright : ∀ i : Fin n, |(i : ℝ) - (n : ℝ)| = (n : ℝ) - (i : ℝ) := fun i ↦ by
      rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr i.isLt.le))]; ring
    have hleft : ∀ j : Fin n, |(n : ℝ) - (j : ℝ)| = (n : ℝ) - (j : ℝ) := fun j ↦
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr j.isLt.le))
    simp_rw [hright, hleft, Finset.sum_add_distrib, ih, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ))]
    have hlin : ∑ k ∈ Finset.range n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      linarith [sum_range_cast_real n]
    rw [hlin]
    push_cast
    ring

private lemma netCurrent_cycleGraph {m : ℕ} (φ : Fin (m + 3) → ℝ) (x : Fin (m + 3)) :
    ((cycleGraph (m + 3)).resistorNetwork 1).netCurrent φ x =
      (φ x - φ (x - 1)) + (φ x - φ (x + 1)) := by
  rw [ResistorNetwork.netCurrent_apply]
  have hterm : ∀ y : Fin (m + 3),
      ((cycleGraph (m + 3)).resistorNetwork 1).conductance x y * (φ x - φ y) =
        if y ∈ (cycleGraph (m + 3)).neighborFinset x then φ x - φ y else 0 := fun y ↦ by
    by_cases hy : y ∈ (cycleGraph (m + 3)).neighborFinset x
    · have hadj : (cycleGraph (m + 3)).Adj x y := (mem_neighborFinset _ _ _).mp hy
      simp [hy, hadj]
    · have hnadj : ¬ (cycleGraph (m + 3)).Adj x y := fun h ↦ hy ((mem_neighborFinset _ _ _).mpr h)
      simp [hy, hnadj]
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    cycleGraph_neighborFinset]
  have hne : x - 1 ≠ x + 1 := fun h ↦ by
    have hd := cycleGraph_degree_three_le (n := m) (v := x)
    rw [cycleGraph_degree_two_le, h, Finset.pair_eq_singleton, Finset.card_singleton] at hd
    omega
  exact Finset.sum_pair hne

private lemma fin_sub_one_val_zero (m : ℕ) :
    ((0 - 1 : Fin (m + 3)).val) = m + 2 := by
  have hlast : (Fin.last (m + 2) : Fin (m + 3)) + 1 = 0 := Fin.ext (by simp)
  rw [show (0 - 1 : Fin (m + 3)) = Fin.last (m + 2) from (eq_sub_of_add_eq hlast).symm,
    Fin.val_last]

private lemma fin_sub_one_val_of_ne_zero {m : ℕ} {x : Fin (m + 3)} (hx : x ≠ 0) :
    (x - 1).val = x.val - 1 := by
  have hpos : 0 < x.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hx)
  have hlt : x.val - 1 < m + 3 := by omega
  let p : Fin (m + 3) := ⟨x.val - 1, hlt⟩
  have hval1 : ((1 : Fin (m + 3)).val) = 1 := by
    change 1 % (m + 3) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hp : p + 1 = x := Fin.ext (by
    change (p.val + (1 : Fin (m + 3)).val) % (m + 3) = x.val
    rw [hval1]
    simp only [p]
    rw [Nat.sub_add_cancel hpos, Nat.mod_eq_of_lt x.isLt])
  have heq : x - 1 = p := (eq_sub_of_add_eq hp).symm
  rw [heq]

private lemma effectiveResistance_cycleGraph_zero {m : ℕ} (d : Fin (m + 3)) :
    (cycleGraph (m + 3)).effectiveResistance 1 0 d =
      ((d : ℝ) * (((m + 3 : ℕ) : ℝ) - (d : ℝ))) / ((m + 3 : ℕ) : ℝ) := by
  by_cases hd0 : d = 0
  · subst hd0
    rw [effectiveResistance_def, ((cycleGraph (m + 3)).resistorNetwork 1).effectiveResistance_self]
    simp
  have hd_pos : 0 < d.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hd0)
  have hd_lt : d.val < m + 3 := d.isLt
  have hval1 : ((1 : Fin (m + 3)).val) = 1 := by
    change 1 % (m + 3) = 1
    exact Nat.mod_eq_of_lt (by omega)
  let N : ℝ := ((m + 3 : ℕ) : ℝ)
  let dR : ℝ := (d.val : ℝ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let φ : Fin (m + 3) → ℝ := fun k ↦
    if k.val ≤ d.val then -(k.val : ℝ) * (N - dR) / N
    else -(N - (k.val : ℝ)) * dR / N
  have hstep : ∀ x : Fin (m + 3),
      φ x - φ (x + 1) = if x.val < d.val then (N - dR) / N else -dR / N := fun x ↦ by
    have hφ_le : ∀ k : Fin (m + 3), k.val ≤ d.val →
        φ k = -(k.val : ℝ) * (N - dR) / N := fun k hk ↦ by
      dsimp only [φ]
      rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hk hc)]
    have hφ_ge : ∀ k : Fin (m + 3), d.val ≤ k.val →
        φ k = -(N - (k.val : ℝ)) * dR / N := fun k hk ↦ by
      by_cases heq : k.val = d.val
      · rw [hφ_le k heq.le, heq]; change -(dR) * (N - dR) / N = -(N - dR) * dR / N; ring
      · dsimp only [φ]
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc (by omega))]
    by_cases hxd : x.val < d.val
    · have hx1_lt : x.val + 1 < m + 3 := by omega
      have hx1_val : (x + 1).val = x.val + 1 := by
        change (x.val + (1 : Fin (m + 3)).val) % (m + 3) = x.val + 1
        rw [hval1, Nat.mod_eq_of_lt hx1_lt]
      have hx1_le : (x + 1).val ≤ d.val := by omega
      rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hxd hc), hφ_le x hxd.le, hφ_le (x + 1) hx1_le,
        hx1_val, Nat.cast_add, Nat.cast_one]
      field_simp [hN]; ring
    · have hdx : d.val ≤ x.val := by omega
      rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hxd), hφ_ge x hdx]
      by_cases hx1_lt : x.val + 1 < m + 3
      · have hx1_val : (x + 1).val = x.val + 1 := by
          change (x.val + (1 : Fin (m + 3)).val) % (m + 3) = x.val + 1
          rw [hval1, Nat.mod_eq_of_lt hx1_lt]
        have hx1_gt : d.val ≤ (x + 1).val := by omega
        rw [hφ_ge (x + 1) hx1_gt, hx1_val, Nat.cast_add, Nat.cast_one]
        field_simp [hN]; ring
      · have hx_last : x.val = m + 2 := by have := x.isLt; omega
        have hx1_zero : x + 1 = 0 := Fin.ext (by
          change (x.val + (1 : Fin (m + 3)).val) % (m + 3) = 0
          rw [hval1, hx_last, Nat.mod_self])
        have hφ0 : φ 0 = 0 := by simp [hφ_le 0 (Nat.zero_le _)]
        rw [hx1_zero, hφ0, hx_last,
          show N = ((m + 2 : ℕ) : ℝ) + 1 by simp only [N]; push_cast; ring]
        field_simp [hN]; ring
  have hφ : ((cycleGraph (m + 3)).resistorNetwork 1).IsUnitPotential 0 d φ := fun x ↦ by
    rw [netCurrent_cycleGraph]
    have hback : φ x - φ (x - 1) =
        -(if (x - 1).val < d.val then (N - dR) / N else -dR / N) := by
      have h1 := hstep (x - 1)
      rw [sub_add_cancel] at h1
      linarith
    rw [hback, hstep]
    by_cases hx0 : x = 0
    · rw [hx0]
      have hm1 : ((0 - 1 : Fin (m + 3)).val) = m + 2 := fin_sub_one_val_zero m
      have hnot : ¬ (0 - 1 : Fin (m + 3)).val < d.val := by omega
      rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot),
        ite_eq_left_iff.mpr (fun hc ↦ absurd hd_pos (by simpa using hc)),
        unitDemand_apply_left (Ne.symm hd0)]
      field_simp [hN]; ring
    · by_cases hxd : x = d
      · rw [hxd]
        have hx1 : (d - 1).val = d.val - 1 := fin_sub_one_val_of_ne_zero hd0
        have h1 : (d - 1).val < d.val := by omega
        have h2 : ¬ d.val < d.val := lt_irrefl _
        rw [ite_eq_left_iff.mpr (fun hc ↦ absurd h1 hc),
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc h2), unitDemand_apply_right (Ne.symm hd0)]
        field_simp [hN]; ring
      · have hx_pos : 0 < x.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hx0)
        have hxm1 : (x - 1).val = x.val - 1 := fin_sub_one_val_of_ne_zero hx0
        rw [unitDemand_apply_of_ne hx0 hxd]
        by_cases hlt : x.val < d.val
        · have hlt' : (x - 1).val < d.val := by omega
          rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hlt' hc),
            ite_eq_left_iff.mpr (fun hc ↦ absurd hlt hc)]; ring
        · have hne_val : x.val ≠ d.val := Fin.val_ne_of_ne hxd
          have hge' : ¬ (x - 1).val < d.val := by omega
          rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hge'),
            ite_eq_right_iff.mpr (fun hc ↦ absurd hc hlt)]; ring
  rw [effectiveResistance_def, ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hφ]
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφd : φ d = -dR * (N - dR) / N := by simp [φ, dR]
  rw [hφ0, hφd]
  change 0 - (-dR * (N - dR) / N) = _
  ring

/-- Unit effective resistance between vertices `i` and `j` on the cycle graph `C_n` (`n ≥ 3`):
`R_eff(C_n, 1; i, j) = d (n - d) / n` where `d = (j - i : Fin n)`. -/
theorem effectiveResistance_cycleGraph {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (cycleGraph n).effectiveResistance 1 i j =
      (((j - i : Fin n) : ℝ) * ((n : ℝ) - ((j - i : Fin n) : ℝ))) / (n : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  let rot : cycleGraph (m + 3) ≃g cycleGraph (m + 3) :=
    { toFun := (· + i)
      invFun := (· - i)
      left_inv := fun u ↦ add_sub_cancel_right u i
      right_inv := fun u ↦ sub_add_cancel u i
      map_rel_iff' := fun {u v} ↦ by
        change (cycleGraph (m + 3)).Adj (u + i) (v + i) ↔ (cycleGraph (m + 3)).Adj u v
        simp only [cycleGraph_adj, add_sub_add_right_eq_sub] }
  have hrot := effectiveResistance_map_iso rot 1 0 (j - i)
  have h0 : rot 0 = i := zero_add i
  have hj : rot (j - i) = j := sub_add_cancel j i
  rw [h0, hj] at hrot
  rw [hrot, effectiveResistance_cycleGraph_zero]

/-- Kirchhoff index of the cycle graph `C_n` (`n ≥ 3`): `Kf(C_n) = n (n^2 - 1) / 12`. -/
theorem kirchhoffIndex_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).kirchhoffIndex = (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [kirchhoffIndex_eq_half_sum_sum]
  simp_rw [effectiveResistance_cycleGraph hn]
  have hinner : ∀ i : Fin (m + 3),
      ∑ j : Fin (m + 3),
          (((j - i : Fin (m + 3)) : ℝ) * (((m + 3 : ℕ) : ℝ) - ((j - i : Fin (m + 3)) : ℝ))) /
            ((m + 3 : ℕ) : ℝ) =
        ∑ k : Fin (m + 3),
          ((k : ℝ) * (((m + 3 : ℕ) : ℝ) - (k : ℝ))) / ((m + 3 : ℕ) : ℝ) := fun i ↦
    Fintype.sum_equiv (Equiv.subRight i) _ _ fun _ ↦ rfl
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_div]
  have hn0 : ((m + 3 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_div_cancel₀ _ hn0,
    Fin.sum_univ_eq_sum_range (fun k ↦ (k : ℝ) * (((m + 3 : ℕ) : ℝ) - (k : ℝ)))]
  have hexp : ∑ k ∈ Finset.range (m + 3), (k : ℝ) * (((m + 3 : ℕ) : ℝ) - (k : ℝ)) =
      ((m + 3 : ℕ) : ℝ) * ∑ k ∈ Finset.range (m + 3), (k : ℝ) -
        ∑ k ∈ Finset.range (m + 3), (k : ℝ) ^ 2 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp]
  have hlin : ∑ k ∈ Finset.range (m + 3), (k : ℝ) =
      ((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 1) / 2 := by
    linarith [sum_range_cast_real (m + 3)]
  have hsq : ∑ k ∈ Finset.range (m + 3), (k : ℝ) ^ 2 =
      ((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 1) * (2 * ((m + 3 : ℕ) : ℝ) - 1) / 6 := by
    linarith [sum_range_sq_cast_real (m + 3)]
  rw [hlin, hsq]
  ring

/-! ### 3. Concrete Non-Vacuity and Disconnected Separation Witnesses -/

section Witnesses

/-- Concrete path-graph witness: `Kf(P_3) = 4`. -/
theorem kirchhoffIndex_pathGraph_three_witness : (pathGraph 3).kirchhoffIndex = 4 := by
  rw [kirchhoffIndex_pathGraph]
  norm_num

/-- Concrete cycle-graph witness: `Kf(C_4) = 5`. -/
theorem kirchhoffIndex_cycleGraph_four_witness : (cycleGraph 4).kirchhoffIndex = 5 := by
  rw [kirchhoffIndex_cycleGraph (by decide : 3 ≤ 4)]
  norm_num

private lemma isHermitian_smul_real_witness {n : Type*} {M : Matrix n n ℝ}
    (hM : M.IsHermitian) (c : ℝ) : (c • M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hM.eq]

/-- Sharpness witness for the connectivity hypothesis in the Klein–Randić trace identity:
the single-edge disconnected graph `G` on `Fin 3` satisfies `¬ G.Connected`, has infinite
extended Kirchhoff index `Kf^∞(G) = ⊤` (since no unit flow connects vertex `2` to `0` or `1`),
and has finite Laplacian pseudoinverse trace `tr((G.lapMatrix ℝ)⁺) = 1 / 2`, so
`Kf^∞(G) ≠ ENNReal.ofReal (3 * tr((G.lapMatrix ℝ)⁺))`. -/
theorem exists_disconnected_kirchhoffIndex_ne_card_mul_trace :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj),
      ¬ G.Connected ∧ G.extendedKirchhoffIndex = ⊤ ∧
        (G.lapMatrix ℝ).hermitianPseudoInverse.trace = 1 / 2 ∧
        G.extendedKirchhoffIndex ≠
          ENNReal.ofReal
            ((Fintype.card (Fin 3) : ℝ) *
              (G.lapMatrix ℝ).hermitianPseudoInverse.trace) := by
  let G : SimpleGraph (Fin 3) := fromEdgeSet ({s((0 : Fin 3), 1)} : Set (Sym2 (Fin 3)))
  have hadj : ∀ u v : Fin 3, G.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := fun u v ↦ by
    rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    fin_cases u <;> fin_cases v <;> decide
  let dG : DecidableRel G.Adj := fun u v ↦ decidable_of_iff _ (hadj u v).symm
  let _ : DecidableRel G.Adj := dG
  have hnr02 : ¬ G.Reachable 0 2 := by
    rintro ⟨w⟩
    have hstep : ∀ {a b : Fin 3}, G.Walk a b → (a = 2 ↔ b = 2) := by
      intro a b p
      induction p with
      | nil => exact Iff.rfl
      | @cons x y _ hxy _ ih =>
        have hxy' := (hadj x y).mp hxy
        have hx2 : x ≠ 2 := by rcases hxy' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
        have hy2 : y ≠ 2 := by rcases hxy' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
        simpa [hx2, hy2] using ih
    exact (by decide : (0 : Fin 3) ≠ 2) ((hstep w).mpr rfl)
  have hnp : ¬ G.Preconnected := fun h ↦ hnr02 (h 0 2)
  have hnc : ¬ G.Connected := fun h ↦ hnp h.preconnected
  have hsq : G.lapMatrix ℝ * G.lapMatrix ℝ = (2 : ℝ) • G.lapMatrix ℝ := by
    ext i j
    rw [← resistorNetwork_one_laplacianMatrix]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three,
        ResistorNetwork.laplacianMatrix_apply, resistorNetwork_conductance, hadj] <;>
      norm_num
  have hpinv : (G.lapMatrix ℝ).hermitianPseudoInverse = (1 / 4 : ℝ) • G.lapMatrix ℝ := by
    symm
    refine Matrix.eq_hermitianPseudoInverse_of_penrose (G.isHermitian_lapMatrix ℝ) ?_ ?_ ?_ ?_
    · rw [Matrix.mul_smul, Matrix.smul_mul, hsq, Matrix.smul_mul, hsq, smul_smul, smul_smul]
      norm_num
    · rw [Matrix.smul_mul, Matrix.mul_smul, hsq, Matrix.smul_mul, Matrix.smul_mul, hsq,
        smul_smul, smul_smul, smul_smul]
      norm_num
    · rw [Matrix.mul_smul, hsq, smul_smul]
      exact isHermitian_smul_real_witness (G.isHermitian_lapMatrix ℝ) _
    · rw [Matrix.smul_mul, hsq, smul_smul]
      exact isHermitian_smul_real_witness (G.isHermitian_lapMatrix ℝ) _
  have hkf : G.extendedKirchhoffIndex = ⊤ := G.extendedKirchhoffIndex_eq_top_iff.mpr hnp
  have htr : (G.lapMatrix ℝ).hermitianPseudoInverse.trace = 1 / 2 := by
    rw [hpinv, Matrix.trace_smul, smul_eq_mul, ← resistorNetwork_one_laplacianMatrix,
      ResistorNetwork.trace_laplacianMatrix, Fin.sum_univ_three]
    simp_rw [Fin.sum_univ_three]
    simp only [resistorNetwork_conductance, hadj]
    norm_num
  refine ⟨G, dG, hnc, hkf, htr, ?_⟩
  rw [hkf]
  exact ENNReal.ofReal_ne_top.symm

end Witnesses

end SimpleGraph

end
