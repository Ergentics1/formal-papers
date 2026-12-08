/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.GraphBurning
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Generalized Closeness, Closeness, and Tree Distance Invariants

Theory (proved under standard Lean axioms) of Dangalchev's generalized closeness and closeness
centrality indices together with Gutman's pairwise distance invariant on finite simple graphs
`G : SimpleGraph V` (`[Fintype V]`):

1. **Vertex and graph generalized closeness and closeness**: `SimpleGraph.vertexGenCloseness`,
   `SimpleGraph.genCloseness`, `SimpleGraph.vertexCloseness`, and `SimpleGraph.closeness`, defined
   via extended shortest-path distance `SimpleGraph.edist` without decidability hypotheses on `V`
   or `G.Adj`, with edgeless and subsingleton vanishing, nonnegativity, connected erase sums,
   isomorphism invariance, and spanning-subgraph monotonicity for `0 ≤ α ≤ 1`.
2. **Symmetric pairwise distance invariant**: `SimpleGraph.distInvariant`
   ($\phi_f(G) = \frac{1}{2}\sum_{u \neq v,\, d(u, v) < \infty} f(d_G(u, v))$), connected-graph
   rewrites over off-diagonal and strictly ordered pairs, and the bridge
   `SimpleGraph.genCloseness_eq_two_mul_distInvariant_rpow` for `0 < α`.
3. **Closed-form evaluations on complete, star, and path graphs**: exact formulas for
   `genCloseness` and `closeness` on `⊤`, `starGraph r`, and `pathGraph n` (uniformly for all
   `n : ℕ` via integer powers on `closeness_pathGraph`).
4. **Gutman's tree distance-invariant lower bound**:
   `SimpleGraph.IsTree.distInvariant_ge_pathGraph` proving $\phi_f(P_n) \le \phi_f(T)$ for every
   `n`-vertex tree $T$ and every function $f$ antitone on $[1, n - 1]$, its corollaries
   `SimpleGraph.IsTree.genCloseness_ge_pathGraph` and `SimpleGraph.IsTree.closeness_ge_pathGraph`,
   and the strict `Fin 4` benchmark `SimpleGraph.closeness_starGraph_fin_four_gt_pathGraph_four`.

## Main declarations

- **Closeness and generalized closeness**: `SimpleGraph.vertexGenCloseness`,
  `SimpleGraph.genCloseness`, `SimpleGraph.vertexCloseness`, `SimpleGraph.closeness`,
  `SimpleGraph.vertexGenCloseness_def`, `SimpleGraph.genCloseness_def`,
  `SimpleGraph.vertexCloseness_def`, `SimpleGraph.closeness_def`,
  `SimpleGraph.vertexCloseness_eq_vertexGenCloseness_half`,
  `SimpleGraph.closeness_eq_genCloseness_half`, `SimpleGraph.closeness_eq_sum_vertexCloseness`,
  `SimpleGraph.vertexGenCloseness_bot`, `SimpleGraph.genCloseness_bot`,
  `SimpleGraph.vertexCloseness_bot`, `SimpleGraph.closeness_bot`,
  `SimpleGraph.vertexGenCloseness_eq_zero_of_subsingleton`,
  `SimpleGraph.genCloseness_eq_zero_of_subsingleton`,
  `SimpleGraph.vertexCloseness_eq_zero_of_subsingleton`,
  `SimpleGraph.closeness_eq_zero_of_subsingleton`,
  `SimpleGraph.vertexGenCloseness_nonneg`, `SimpleGraph.genCloseness_nonneg`,
  `SimpleGraph.vertexCloseness_nonneg`, `SimpleGraph.closeness_nonneg`,
  `SimpleGraph.Connected.vertexGenCloseness_eq_sum_erase`,
  `SimpleGraph.Connected.genCloseness_eq_sum_erase`,
  `SimpleGraph.Connected.vertexCloseness_eq_sum_erase`,
  `SimpleGraph.Connected.closeness_eq_sum_erase`,
  `SimpleGraph.Iso.vertexGenCloseness_eq`, `SimpleGraph.Iso.genCloseness_eq`,
  `SimpleGraph.Iso.vertexCloseness_eq`, `SimpleGraph.Iso.closeness_eq`,
  `SimpleGraph.vertexGenCloseness_mono`, `SimpleGraph.genCloseness_mono`,
  `SimpleGraph.closeness_mono`.
- **Pairwise distance invariant**: `SimpleGraph.distInvariant`, `SimpleGraph.distInvariant_def`,
  `SimpleGraph.distInvariant_bot`, `SimpleGraph.distInvariant_eq_zero_of_subsingleton`,
  `SimpleGraph.Iso.distInvariant_eq`, `SimpleGraph.Connected.distInvariant_eq_half_sum_erase`,
  `SimpleGraph.Connected.distInvariant_eq_sum_lt`,
  `SimpleGraph.genCloseness_eq_two_mul_distInvariant_rpow`.
- **Complete, star, and path evaluations**: `SimpleGraph.genCloseness_top`,
  `SimpleGraph.closeness_top`, `SimpleGraph.genCloseness_starGraph`,
  `SimpleGraph.closeness_starGraph`, `SimpleGraph.dist_pathGraph_eq_add_sub`,
  `SimpleGraph.genCloseness_pathGraph_eq_sum`, `SimpleGraph.genCloseness_pathGraph`,
  `SimpleGraph.closeness_pathGraph`.
- **Tree lower bounds and benchmark**: `SimpleGraph.IsTree.distInvariant_ge_pathGraph`,
  `SimpleGraph.IsTree.genCloseness_ge_pathGraph`, `SimpleGraph.IsTree.closeness_ge_pathGraph`,
  `SimpleGraph.closeness_pathGraph_four`, `SimpleGraph.closeness_starGraph_fin_four`,
  `SimpleGraph.closeness_starGraph_fin_four_gt_pathGraph_four`.
-/

public section

namespace SimpleGraph

/-! ### 1. Generalized Closeness and Closeness -/

/-- The **vertex generalized closeness** $C_\alpha(u) = \sum_{v \neq u,\, d(u, v) < \infty}
\alpha^{d_G(u, v)}$ of a vertex `u` in a finite simple graph `G` with base parameter `α : ℝ`.
Vertices `v` equal to `u` (`G.edist u v = 0`) or unreachable from `u` (`G.edist u v = ⊤`)
contribute `0`. -/
noncomputable def vertexGenCloseness {V : Type*} [Fintype V] (G : SimpleGraph V) (α : ℝ)
    (u : V) : ℝ :=
  ∑ v : V, if G.edist u v = 0 ∨ G.edist u v = ⊤ then 0 else α ^ G.dist u v

/-- The **generalized closeness** $C_\alpha(G) = \sum_{u \in V} C_\alpha(u)$ of a finite simple
graph `G` with base parameter `α : ℝ`. -/
noncomputable def genCloseness {V : Type*} [Fintype V] (G : SimpleGraph V) (α : ℝ) : ℝ :=
  ∑ u : V, G.vertexGenCloseness α u

/-- The **vertex closeness** $C(u) = \sum_{v \neq u,\, d(u, v) < \infty} 2^{-d_G(u, v)}$ of a
vertex `u` in a finite simple graph `G`. -/
noncomputable def vertexCloseness {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) : ℝ :=
  G.vertexGenCloseness (1 / 2) u

/-- The **closeness** $C(G) = \sum_{u \in V} C(u) = C_{1/2}(G)$ of a finite simple graph `G`. -/
noncomputable def closeness {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  G.genCloseness (1 / 2)

/-- Definitional expansion of `SimpleGraph.vertexGenCloseness`. -/
theorem vertexGenCloseness_def {V : Type*} [Fintype V] (G : SimpleGraph V) (α : ℝ) (u : V) :
    G.vertexGenCloseness α u =
      ∑ v : V, if G.edist u v = 0 ∨ G.edist u v = ⊤ then 0 else α ^ G.dist u v := by
  rfl

/-- Definitional expansion of `SimpleGraph.genCloseness`. -/
theorem genCloseness_def {V : Type*} [Fintype V] (G : SimpleGraph V) (α : ℝ) :
    G.genCloseness α = ∑ u : V, G.vertexGenCloseness α u := by
  rfl

/-- Definitional expansion of `SimpleGraph.vertexCloseness`. -/
theorem vertexCloseness_def {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    G.vertexCloseness u = G.vertexGenCloseness (1 / 2) u := by
  rfl

/-- Definitional expansion of `SimpleGraph.closeness`. -/
theorem closeness_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.closeness = G.genCloseness (1 / 2) := by
  rfl

/-- `SimpleGraph.vertexCloseness` is `SimpleGraph.vertexGenCloseness` at `α = 1 / 2`. -/
theorem vertexCloseness_eq_vertexGenCloseness_half {V : Type*} [Fintype V] (G : SimpleGraph V)
    (u : V) : G.vertexCloseness u = G.vertexGenCloseness (1 / 2) u := by
  rfl

/-- `SimpleGraph.closeness` is `SimpleGraph.genCloseness` at `α = 1 / 2`. -/
theorem closeness_eq_genCloseness_half {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.closeness = G.genCloseness (1 / 2) := by
  rfl

/-- `SimpleGraph.closeness` equals the sum of `SimpleGraph.vertexCloseness` over all vertices. -/
theorem closeness_eq_sum_vertexCloseness {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.closeness = ∑ u : V, G.vertexCloseness u := by
  rfl

private lemma edist_eq_zero_or_top_bot {V : Type*} (u v : V) :
    (⊥ : SimpleGraph V).edist u v = 0 ∨ (⊥ : SimpleGraph V).edist u v = ⊤ := by
  by_cases huv : u = v
  · subst huv; exact Or.inl edist_self
  · refine Or.inr (edist_eq_top_of_not_reachable fun hr ↦ huv ?_)
    exact reachable_bot.mp hr

/-- On the edgeless graph `⊥`, every vertex has generalized closeness `0`. -/
@[simp, grind =]
theorem vertexGenCloseness_bot {V : Type*} [Fintype V] (α : ℝ) (u : V) :
    (⊥ : SimpleGraph V).vertexGenCloseness α u = 0 := by
  rw [vertexGenCloseness_def]
  exact Finset.sum_eq_zero fun v _ ↦ ite_eq_left_iff.mpr fun h ↦
    False.elim (h (edist_eq_zero_or_top_bot u v))

/-- On the edgeless graph `⊥`, generalized closeness is `0`. -/
@[simp, grind =]
theorem genCloseness_bot {V : Type*} [Fintype V] (α : ℝ) :
    (⊥ : SimpleGraph V).genCloseness α = 0 := by
  simp [genCloseness_def]

/-- On the edgeless graph `⊥`, every vertex has closeness `0`. -/
@[simp, grind =]
theorem vertexCloseness_bot {V : Type*} [Fintype V] (u : V) :
    (⊥ : SimpleGraph V).vertexCloseness u = 0 := by
  simp [vertexCloseness_def]

/-- On the edgeless graph `⊥`, closeness is `0`. -/
@[simp, grind =]
theorem closeness_bot {V : Type*} [Fintype V] :
    (⊥ : SimpleGraph V).closeness = 0 := by
  simp [closeness_def]

/-- Vertex generalized closeness vanishes when the vertex type is a subsingleton. -/
theorem vertexGenCloseness_eq_zero_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) (α : ℝ) (u : V) : G.vertexGenCloseness α u = 0 := by
  rw [vertexGenCloseness_def]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [Subsingleton.elim v u, edist_self]
  simp

/-- Generalized closeness vanishes when the vertex type is a subsingleton. -/
theorem genCloseness_eq_zero_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) (α : ℝ) : G.genCloseness α = 0 := by
  rw [genCloseness_def]
  exact Finset.sum_eq_zero fun u _ ↦ G.vertexGenCloseness_eq_zero_of_subsingleton α u

/-- Vertex closeness vanishes when the vertex type is a subsingleton. -/
theorem vertexCloseness_eq_zero_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) (u : V) : G.vertexCloseness u = 0 :=
  G.vertexGenCloseness_eq_zero_of_subsingleton (1 / 2) u

/-- Closeness vanishes when the vertex type is a subsingleton. -/
theorem closeness_eq_zero_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) : G.closeness = 0 :=
  genCloseness_eq_zero_of_subsingleton G (1 / 2)

/-- Vertex generalized closeness is nonnegative for `0 ≤ α`. -/
theorem vertexGenCloseness_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) {α : ℝ}
    (hα : 0 ≤ α) (u : V) : 0 ≤ G.vertexGenCloseness α u := by
  rw [vertexGenCloseness_def]
  refine Finset.sum_nonneg fun v _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact pow_nonneg hα _

/-- Graph generalized closeness is nonnegative for `0 ≤ α`. -/
theorem genCloseness_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ G.genCloseness α := by
  rw [genCloseness_def]
  exact Finset.sum_nonneg fun u _ ↦ G.vertexGenCloseness_nonneg hα u

/-- Vertex closeness is nonnegative. -/
theorem vertexCloseness_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    0 ≤ G.vertexCloseness u :=
  G.vertexGenCloseness_nonneg (by norm_num) u

/-- Graph closeness is nonnegative. -/
theorem closeness_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) : 0 ≤ G.closeness :=
  G.genCloseness_nonneg (by norm_num)

private lemma Connected.not_edist_zero_or_top_of_ne {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {u v : V} (huv : u ≠ v) :
    ¬ (G.edist u v = 0 ∨ G.edist u v = ⊤) := by
  rintro (h0 | htop)
  · exact huv (edist_eq_zero_iff.mp h0)
  · exact (edist_ne_top_iff_reachable.mpr (hG u v)) htop

/-- In a connected finite graph, vertex generalized closeness sums `α ^ G.dist u v` over
`v ≠ u`. -/
theorem Connected.vertexGenCloseness_eq_sum_erase {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (α : ℝ) (u : V) :
    G.vertexGenCloseness α u = ∑ v ∈ Finset.univ.erase u, α ^ G.dist u v := by
  conv_lhs =>
    rw [vertexGenCloseness_def, ← Finset.insert_erase (Finset.mem_univ u),
      Finset.sum_insert (Finset.notMem_erase u _)]
  have hu : (if G.edist u u = 0 ∨ G.edist u u = ⊤ then (0 : ℝ) else α ^ G.dist u u) = 0 := by
    simp
  rw [hu, zero_add]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hne : u ≠ v := (Finset.ne_of_mem_erase hv).symm
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hG.not_edist_zero_or_top_of_ne hne h)

/-- In a connected finite graph, generalized closeness sums `α ^ G.dist u v` over all off-diagonal
ordered pairs. -/
theorem Connected.genCloseness_eq_sum_erase {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (α : ℝ) :
    G.genCloseness α = ∑ u : V, ∑ v ∈ Finset.univ.erase u, α ^ G.dist u v := by
  rw [genCloseness_def]
  exact Finset.sum_congr rfl fun u _ ↦ hG.vertexGenCloseness_eq_sum_erase α u

/-- In a connected finite graph, vertex closeness sums `(1 / 2) ^ G.dist u v` over `v ≠ u`. -/
theorem Connected.vertexCloseness_eq_sum_erase {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (u : V) :
    G.vertexCloseness u = ∑ v ∈ Finset.univ.erase u, (1 / 2 : ℝ) ^ G.dist u v :=
  hG.vertexGenCloseness_eq_sum_erase (1 / 2) u

/-- In a connected finite graph, closeness sums `(1 / 2) ^ G.dist u v` over all off-diagonal
ordered pairs. -/
theorem Connected.closeness_eq_sum_erase {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.closeness = ∑ u : V, ∑ v ∈ Finset.univ.erase u, (1 / 2 : ℝ) ^ G.dist u v :=
  hG.genCloseness_eq_sum_erase (1 / 2)

private lemma Iso.edist_eq_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) : H.edist (e u) (e v) = G.edist u v := by
  refine le_antisymm ?_ ?_
  · rw [edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    exact (edist_le (w.map e.toHom)).trans_eq (by simp)
  · rw [edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    let w' : G.Walk (e.symm (e u)) (e.symm (e v)) := w.map e.symm.toHom
    let w'' : G.Walk u v := w'.copy (e.symm_apply_apply u) (e.symm_apply_apply v)
    exact (edist_le w'').trans_eq (by simp [w'', w'])

private lemma Iso.dist_eq_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) : H.dist (e u) (e v) = G.dist u v := by
  simp only [dist, Iso.edist_eq_apply e u v]

/-- Graph isomorphisms preserve vertex generalized closeness. -/
theorem Iso.vertexGenCloseness_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (α : ℝ) (u : V) :
    G.vertexGenCloseness α u = H.vertexGenCloseness α (e u) := by
  rw [vertexGenCloseness_def, vertexGenCloseness_def, ← e.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  change _ = if H.edist (e u) (e v) = 0 ∨ H.edist (e u) (e v) = ⊤ then 0
    else α ^ H.dist (e u) (e v)
  rw [Iso.edist_eq_apply e u v, Iso.dist_eq_apply e u v]

/-- Graph isomorphisms preserve generalized closeness. -/
theorem Iso.genCloseness_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (α : ℝ) :
    G.genCloseness α = H.genCloseness α := by
  rw [genCloseness_def, genCloseness_def, ← e.toEquiv.sum_comp]
  exact Finset.sum_congr rfl fun u _ ↦ e.vertexGenCloseness_eq α u

/-- Graph isomorphisms preserve vertex closeness. -/
theorem Iso.vertexCloseness_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (u : V) :
    G.vertexCloseness u = H.vertexCloseness (e u) :=
  e.vertexGenCloseness_eq (1 / 2) u

/-- Graph isomorphisms preserve closeness. -/
theorem Iso.closeness_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.closeness = H.closeness :=
  e.genCloseness_eq (1 / 2)

private lemma edist_anti_of_le {V : Type*} {H G : SimpleGraph V} (hHG : H ≤ G) (u v : V) :
    G.edist u v ≤ H.edist u v := by
  rw [edist_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨w, rfl⟩
  exact (edist_le (w.map (Hom.ofLE hHG))).trans_eq (by simp)

/-- Vertex generalized closeness is monotone under spanning subgraphs `H ≤ G` for `0 ≤ α ≤ 1`,
without requiring connectivity of either `H` or `G`. -/
theorem vertexGenCloseness_mono {V : Type*} [Fintype V] {H G : SimpleGraph V} (hHG : H ≤ G)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (u : V) :
    H.vertexGenCloseness α u ≤ G.vertexGenCloseness α u := by
  rw [vertexGenCloseness_def, vertexGenCloseness_def]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  split_ifs with hH hG hG
  · exact le_rfl
  · exact pow_nonneg hα0 _
  · push Not at hH
    rcases hG with hG0 | hGtop
    · exact False.elim (hH.1 (edist_eq_zero_iff.mpr (edist_eq_zero_iff.mp hG0)))
    · have hle := edist_anti_of_le hHG u v
      rw [hGtop, top_le_iff] at hle
      exact False.elim (hH.2 hle)
  · push Not at hH hG
    have hle : G.edist u v ≤ H.edist u v := edist_anti_of_le hHG u v
    have hdist : G.dist u v ≤ H.dist u v := by
      simp only [dist]
      exact ENat.toNat_le_toNat hle hH.2
    exact pow_le_pow_of_le_one hα0 hα1 hdist

/-- Generalized closeness is monotone under spanning subgraphs `H ≤ G` for `0 ≤ α ≤ 1`. -/
theorem genCloseness_mono {V : Type*} [Fintype V] {H G : SimpleGraph V} (hHG : H ≤ G)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    H.genCloseness α ≤ G.genCloseness α := by
  rw [genCloseness_def, genCloseness_def]
  exact Finset.sum_le_sum fun u _ ↦ vertexGenCloseness_mono hHG hα0 hα1 u

/-- Closeness is monotone under spanning subgraphs `H ≤ G`. -/
theorem closeness_mono {V : Type*} [Fintype V] {H G : SimpleGraph V} (hHG : H ≤ G) :
    H.closeness ≤ G.closeness :=
  genCloseness_mono hHG (by norm_num) (by norm_num)

/-! ### 2. Symmetric Pairwise Distance Invariant -/

/-- Gutman's **symmetric pairwise distance invariant**
$\phi_f(G) = \frac{1}{2} \sum_{u \neq v,\, d_G(u, v) < \infty} f(d_G(u, v))$ of a finite simple
graph `G` with distance weight `f : ℝ → ℝ`. -/
noncomputable def distInvariant {V : Type*} [Fintype V] (G : SimpleGraph V) (f : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
    if G.edist u v = 0 ∨ G.edist u v = ⊤ then 0 else f (G.dist u v)

/-- Definitional expansion of `SimpleGraph.distInvariant`. -/
theorem distInvariant_def {V : Type*} [Fintype V] (G : SimpleGraph V) (f : ℝ → ℝ) :
    G.distInvariant f = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
      if G.edist u v = 0 ∨ G.edist u v = ⊤ then 0 else f (G.dist u v) := by
  rfl

/-- On the edgeless graph `⊥`, the pairwise distance invariant vanishes for every `f`. -/
@[simp, grind =]
theorem distInvariant_bot {V : Type*} [Fintype V] (f : ℝ → ℝ) :
    (⊥ : SimpleGraph V).distInvariant f = 0 := by
  rw [distInvariant_def]
  have h0 : (∑ u : V, ∑ v : V,
      if (⊥ : SimpleGraph V).edist u v = 0 ∨ (⊥ : SimpleGraph V).edist u v = ⊤ then (0 : ℝ)
      else f ((⊥ : SimpleGraph V).dist u v)) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦
      ite_eq_left_iff.mpr fun h ↦ False.elim (h (edist_eq_zero_or_top_bot u v))
  rw [h0, mul_zero]

/-- The pairwise distance invariant vanishes when `V` is a subsingleton. -/
theorem distInvariant_eq_zero_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) (f : ℝ → ℝ) : G.distInvariant f = 0 := by
  rw [distInvariant_def]
  have h0 : (∑ u : V, ∑ v : V,
      if G.edist u v = 0 ∨ G.edist u v = ⊤ then (0 : ℝ) else f (G.dist u v)) = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    rw [Subsingleton.elim v u, edist_self]
    simp
  rw [h0, mul_zero]

/-- Graph isomorphisms preserve `SimpleGraph.distInvariant`. -/
theorem Iso.distInvariant_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (f : ℝ → ℝ) :
    G.distInvariant f = H.distInvariant f := by
  rw [distInvariant_def, distInvariant_def]
  congr 1
  rw [← e.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← e.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  change _ = if H.edist (e u) (e v) = 0 ∨ H.edist (e u) (e v) = ⊤ then 0
    else f (H.dist (e u) (e v))
  rw [Iso.edist_eq_apply e u v, Iso.dist_eq_apply e u v]

/-- In a connected finite graph, `distInvariant` is half the sum of `f (G.dist u v)` over all
off-diagonal ordered pairs. -/
theorem Connected.distInvariant_eq_half_sum_erase {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (f : ℝ → ℝ) :
    G.distInvariant f = (1 / 2 : ℝ) * ∑ u : V, ∑ v ∈ Finset.univ.erase u, f (G.dist u v) := by
  rw [distInvariant_def]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  conv_lhs =>
    rw [← Finset.insert_erase (Finset.mem_univ u), Finset.sum_insert (Finset.notMem_erase u _)]
  have hu : (if G.edist u u = 0 ∨ G.edist u u = ⊤ then (0 : ℝ) else f (G.dist u u)) = 0 := by
    simp
  rw [hu, zero_add]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hne : u ≠ v := (Finset.ne_of_mem_erase hv).symm
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hG.not_edist_zero_or_top_of_ne hne h)

/-- In a connected finite graph on a linearly ordered vertex type, `distInvariant` sums
`f (G.dist u v)` over strictly ordered pairs `u < v`. -/
theorem Connected.distInvariant_eq_sum_lt {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G.Connected) (f : ℝ → ℝ) :
    G.distInvariant f = ∑ u : V, ∑ v ∈ Finset.univ.filter (u < ·), f (G.dist u v) := by
  rw [hG.distInvariant_eq_half_sum_erase f]
  have hsplit : ∀ u : V, Finset.univ.erase u =
      Finset.univ.filter (u < ·) ∪ Finset.univ.filter (· < u) := by
    intro u
    ext v
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      ne_iff_lt_or_gt]
    tauto
  have hdisj : ∀ u : V,
      Disjoint (Finset.univ.filter (u < ·)) (Finset.univ.filter (· < u)) := by
    intro u
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact lt_asymm (Finset.mem_filter.mp hv1).2 (Finset.mem_filter.mp hv2).2
  have hsum : (∑ u : V, ∑ v ∈ Finset.univ.erase u, f (G.dist u v)) =
      (∑ u : V, ∑ v ∈ Finset.univ.filter (u < ·), f (G.dist u v)) +
      (∑ u : V, ∑ v ∈ Finset.univ.filter (· < u), f (G.dist u v)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [hsplit u, Finset.sum_union (hdisj u)]
  have hsymm : (∑ u : V, ∑ v ∈ Finset.univ.filter (· < u), f (G.dist u v)) =
      ∑ u : V, ∑ v ∈ Finset.univ.filter (u < ·), f (G.dist u v) := by
    have h1 : ∀ u : V, (∑ v ∈ Finset.univ.filter (· < u), f (G.dist u v)) =
        ∑ v : V, if v < u then f (G.dist u v) else 0 := fun u ↦ by
      rw [Finset.sum_filter]
    have h2 : ∀ u : V, (∑ v ∈ Finset.univ.filter (u < ·), f (G.dist u v)) =
        ∑ v : V, if u < v then f (G.dist u v) else 0 := fun u ↦ by
      rw [Finset.sum_filter]
    simp_rw [h1, h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    rw [dist_comm]
  rw [hsum, hsymm]
  ring

/-- For `0 < α`, generalized closeness `G.genCloseness α` equals twice the pairwise distance
invariant with exponential weight `x ↦ α ^ x`. -/
theorem genCloseness_eq_two_mul_distInvariant_rpow {V : Type*} [Fintype V] (G : SimpleGraph V)
    {α : ℝ} (hα : 0 < α) :
    G.genCloseness α = 2 * G.distInvariant (fun x : ℝ ↦ α ^ x) := by
  rw [genCloseness_def, distInvariant_def, ← mul_assoc]
  have hmul : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  rw [hmul, one_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [vertexGenCloseness_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs
  · rfl
  · rw [Real.rpow_def_of_pos hα, mul_comm (Real.log α), Real.exp_nat_mul, Real.exp_log hα]

/-! ### 3. Closed-Form Evaluations on Complete, Star, and Path Graphs -/

/-- Closed-form evaluation of `SimpleGraph.genCloseness` on the complete graph `⊤`. -/
theorem genCloseness_top {V : Type*} [Fintype V] (α : ℝ) :
    (⊤ : SimpleGraph V).genCloseness α =
      α * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  classical
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp [genCloseness_def]
  · have hconn : (⊤ : SimpleGraph V).Connected := connected_top
    rw [hconn.genCloseness_eq_sum_erase]
    have hinner : ∀ u : V,
        (∑ v ∈ Finset.univ.erase u, α ^ (⊤ : SimpleGraph V).dist u v) =
          ((Fintype.card V : ℝ) - 1) * α := by
      intro u
      have h1 : ∀ v ∈ Finset.univ.erase u, α ^ (⊤ : SimpleGraph V).dist u v = α := by
        intro v hv
        have hne : u ≠ v := (Finset.ne_of_mem_erase hv).symm
        have hadj : (⊤ : SimpleGraph V).Adj u v := hne
        rw [dist_eq_one_iff_adj.mpr hadj, pow_one]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, nsmul_eq_mul]
      have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
      rw [Nat.cast_sub hpos, Nat.cast_one]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

/-- Closed-form evaluation of `SimpleGraph.closeness` on the complete graph `⊤`. -/
theorem closeness_top {V : Type*} [Fintype V] :
    (⊤ : SimpleGraph V).closeness =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 := by
  rw [closeness_def, genCloseness_top]
  ring

/-- Closed-form evaluation of `SimpleGraph.genCloseness` on `SimpleGraph.starGraph r`. -/
theorem genCloseness_starGraph {V : Type*} [Fintype V] (r : V) (α : ℝ) :
    (starGraph r).genCloseness α =
      2 * α * ((Fintype.card V : ℝ) - 1) +
        α ^ 2 * ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) := by
  classical
  have : Nonempty V := ⟨r⟩
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  rcases eq_or_lt_of_le hpos with h1 | h2
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1.symm.le
    rw [genCloseness_eq_zero_of_subsingleton, ← h1]
    norm_num
  · have hconn : (starGraph r).Connected := connected_starGraph r
    rw [hconn.genCloseness_eq_sum_erase,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have hcenter : (∑ v ∈ Finset.univ.erase r, α ^ (starGraph r).dist r v) =
        ((Fintype.card V : ℝ) - 1) * α := by
      have hv : ∀ v ∈ Finset.univ.erase r, α ^ (starGraph r).dist r v = α := by
        intro v hv
        have hne : r ≠ v := (Finset.ne_of_mem_erase hv).symm
        have hd : (starGraph r).dist r v = 1 := by
          rw [dist_starGraph]
          split_ifs with hrv hrr
          · exact False.elim (hne hrv)
          · rfl
          · exact False.elim (hrr (Or.inl rfl))
        rw [hd, pow_one]
      rw [Finset.sum_congr rfl hv, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, nsmul_eq_mul, Nat.cast_sub hpos, Nat.cast_one]
    have hleaf : ∀ u ∈ Finset.univ.erase r,
        (∑ v ∈ Finset.univ.erase u, α ^ (starGraph r).dist u v) =
          α + ((Fintype.card V : ℝ) - 2) * α ^ 2 := by
      intro u hu
      have hur : u ≠ r := Finset.ne_of_mem_erase hu
      have hr_mem : r ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hur.symm, Finset.mem_univ r⟩
      rw [← Finset.add_sum_erase _ _ hr_mem]
      have hdist_ur : (starGraph r).dist u r = 1 := by
        rw [dist_starGraph]
        split_ifs with h1' h2'
        · exact False.elim (hur h1')
        · rfl
        · exact False.elim (h2' (Or.inr rfl))
      have hrest : ∀ v ∈ (Finset.univ.erase u).erase r, α ^ (starGraph r).dist u v = α ^ 2 := by
        intro v hv
        have hvr : v ≠ r := (Finset.mem_erase.mp hv).1
        have hvu : v ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        have hd : (starGraph r).dist u v = 2 := by
          rw [dist_starGraph]
          split_ifs with h1' h2'
          · exact False.elim (hvu h1'.symm)
          · rcases h2' with rfl | rfl
            · exact False.elim (hur rfl)
            · exact False.elim (hvr rfl)
          · rfl
        rw [hd]
      rw [hdist_ur, pow_one, Finset.sum_congr rfl hrest, Finset.sum_const,
        Finset.card_erase_of_mem hr_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, nsmul_eq_mul,
        show Fintype.card V - 1 - 1 = Fintype.card V - 2 by omega,
        Nat.cast_sub (by omega : 2 ≤ Fintype.card V), Nat.cast_ofNat]
    rw [hcenter, Finset.sum_congr rfl hleaf, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub hpos, Nat.cast_one]
    ring

/-- Closed-form evaluation of `SimpleGraph.closeness` on `SimpleGraph.starGraph r`. -/
theorem closeness_starGraph {V : Type*} [Fintype V] (r : V) :
    (starGraph r).closeness =
      ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) + 2) / 4 := by
  rw [closeness_def, genCloseness_starGraph]
  ring

/-- Natural-number distance formula on `SimpleGraph.pathGraph n` via truncated subtraction. -/
theorem dist_pathGraph_eq_add_sub {n : ℕ} (i j : Fin n) :
    (pathGraph n).dist i j = (i : ℕ) - (j : ℕ) + ((j : ℕ) - (i : ℕ)) := by
  rw [dist_pathGraph]
  omega

private lemma genCloseness_pathGraph_succ (n : ℕ) (α : ℝ) :
    (pathGraph (n + 1)).genCloseness α =
      (pathGraph n).genCloseness α + 2 * ∑ k ∈ Finset.Icc 1 n, α ^ k := by
  have hterm : ∀ (m : ℕ) (i j : Fin m),
      (if (pathGraph m).edist i j = 0 ∨ (pathGraph m).edist i j = ⊤ then (0 : ℝ)
        else α ^ (pathGraph m).dist i j) =
        if i = j then 0 else α ^ Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := by
    intro m i j
    rw [edist_pathGraph, dist_pathGraph]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hij h)]
      refine ite_eq_right_iff.mpr ?_
      rintro (h0 | htop)
      · have := Nat.cast_eq_zero.mp h0; omega
      · exact False.elim (ENat.natCast_ne_top _ htop)
  simp only [genCloseness_def, vertexGenCloseness_def, hterm]
  rw [Fin.sum_univ_castSucc]
  simp_rw [Fin.sum_univ_castSucc]
  rw [Finset.sum_add_distrib]
  have hcast : (∑ x : Fin n, ∑ y : Fin n,
      if x.castSucc = y.castSucc then (0 : ℝ)
      else α ^ Int.natAbs (((x.castSucc : Fin (n + 1)).val : ℤ) -
        ((y.castSucc : Fin (n + 1)).val : ℤ))) =
      ∑ x : Fin n, ∑ y : Fin n,
        if x = y then (0 : ℝ) else α ^ Int.natAbs ((x.val : ℤ) - (y.val : ℤ)) := by
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    simp
  have htail1 : (∑ x : Fin n,
      if x.castSucc = Fin.last n then (0 : ℝ)
      else α ^ Int.natAbs (((x.castSucc : Fin (n + 1)).val : ℤ) -
        ((Fin.last n : Fin (n + 1)).val : ℤ))) =
      ∑ k ∈ Finset.Icc 1 n, α ^ k := by
    have h1 : ∀ x : Fin n,
        (if x.castSucc = Fin.last n then (0 : ℝ)
        else α ^ Int.natAbs (((x.castSucc : Fin (n + 1)).val : ℤ) -
          ((Fin.last n : Fin (n + 1)).val : ℤ))) = α ^ (n - x.val) := by
      intro x
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (Fin.castSucc_ne_last x h)]
      congr 1
      simp only [Fin.val_castSucc, Fin.val_last]
      omega
    simp_rw [h1]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ α ^ (n - i)),
      ← Finset.sum_range_reflect (fun i ↦ α ^ (n - i)) n]
    have hcongr : (∑ j ∈ Finset.range n, α ^ (n - (n - 1 - j))) =
        ∑ j ∈ Finset.range n, α ^ (j + 1) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j < n := Finset.mem_range.mp hj
      congr 1
      omega
    rw [hcongr]
    have hIcc : Finset.Icc 1 n = (Finset.range n).map ⟨(· + 1), add_left_injective 1⟩ := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      exact ⟨fun hk ↦ ⟨k - 1, by omega, by omega⟩, by rintro ⟨j, hj, rfl⟩; omega⟩
    rw [hIcc, Finset.sum_map]
    rfl
  have htail2 : (∑ y : Fin n,
      if Fin.last n = y.castSucc then (0 : ℝ)
      else α ^ Int.natAbs (((Fin.last n : Fin (n + 1)).val : ℤ) -
        ((y.castSucc : Fin (n + 1)).val : ℤ))) =
      ∑ k ∈ Finset.Icc 1 n, α ^ k := by
    rw [← htail1]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (Fin.castSucc_ne_last y h.symm),
      ite_eq_right_iff.mpr fun h ↦ False.elim (Fin.castSucc_ne_last y h)]
    congr 1
    simp only [Fin.val_castSucc, Fin.val_last]
    omega
  rw [hcast, htail1, htail2]
  simp only [↓reduceIte, add_zero]
  ring

/-- Distance-multiplicity expansion of `SimpleGraph.genCloseness` on `SimpleGraph.pathGraph n`. -/
theorem genCloseness_pathGraph_eq_sum (n : ℕ) (α : ℝ) :
    (pathGraph n).genCloseness α =
      2 * ∑ k ∈ Finset.Icc 1 (n - 1), ((n - k : ℕ) : ℝ) * α ^ k := by
  induction n with
  | zero => simp [genCloseness_def, vertexGenCloseness_def]
  | succ m ih =>
    rw [genCloseness_pathGraph_succ, ih]
    rcases m with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      conv_rhs => rw [hsplit, Finset.sum_insert hnotmem]
      have htop : ((m + 1 + 1 - (m + 1) : ℕ) : ℝ) * α ^ (m + 1) = α ^ (m + 1) := by
        rw [show m + 1 + 1 - (m + 1) = 1 by omega, Nat.cast_one, one_mul]
      have hbody : (∑ k ∈ Finset.Icc 1 m, ((m + 1 + 1 - k : ℕ) : ℝ) * α ^ k) =
          (∑ k ∈ Finset.Icc 1 m, ((m + 1 - k : ℕ) : ℝ) * α ^ k) +
            ∑ k ∈ Finset.Icc 1 m, α ^ k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m + 1 := by
          have := (Finset.mem_Icc.mp hk).2
          omega
        rw [show m + 1 + 1 - k = (m + 1 - k) + 1 by omega, Nat.cast_add, Nat.cast_one]
        ring
      rw [htop, hbody]
      have hsplit' : (∑ k ∈ Finset.Icc 1 (m + 1), α ^ k) =
          α ^ (m + 1) + ∑ k ∈ Finset.Icc 1 m, α ^ k := by
        rw [hsplit, Finset.sum_insert hnotmem]
      rw [hsplit']
      ring

private lemma one_sub_mul_sum_Icc_pow (n : ℕ) (α : ℝ) :
    (1 - α) * (∑ k ∈ Finset.Icc 1 n, α ^ k) = α * (1 - α ^ n) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnotmem, mul_add, ih]
    ring

/-- Rational closed form for `SimpleGraph.genCloseness` on `SimpleGraph.pathGraph n` for `α ≠ 1`
(valid for all `n : ℕ`, including `n = 0` and `n = 1`). -/
theorem genCloseness_pathGraph {n : ℕ} {α : ℝ} (hα : α ≠ 1) :
    (pathGraph n).genCloseness α =
      2 * ((n : ℝ) * α * (1 - α) - α * (1 - α ^ n)) / (1 - α) ^ 2 := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  induction n with
  | zero => simp [genCloseness_def, vertexGenCloseness_def]
  | succ m ih =>
    rw [genCloseness_pathGraph_succ, ih]
    have hsum : ∑ k ∈ Finset.Icc 1 m, α ^ k = α * (1 - α ^ m) / (1 - α) := by
      rw [eq_div_iff h1α, mul_comm, one_sub_mul_sum_Icc_pow]
    rw [hsum, Nat.cast_add, Nat.cast_one]
    field_simp [h1α]
    ring

/-- Exact closed form for `SimpleGraph.closeness` on `SimpleGraph.pathGraph n`, valid for all
`n : ℕ` (including `n = 0` and `n = 1` via integer powers). -/
theorem closeness_pathGraph (n : ℕ) :
    (pathGraph n).closeness = 2 * (n : ℝ) - 4 + (1 / 2 : ℝ) ^ ((n : ℤ) - 2) := by
  rw [closeness_def, genCloseness_pathGraph (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hzpow : (1 / 2 : ℝ) ^ ((n : ℤ) - 2) = 4 * (1 / 2 : ℝ) ^ n := by
    rw [zpow_sub₀ (by norm_num : (1 / 2 : ℝ) ≠ 0), zpow_natCast]
    norm_num
    ring
  rw [hzpow]
  ring

/-! ### 4. Gutman's Tree Distance-Invariant Lower Bound -/

private def walkPrefix {V : Type*} {G : SimpleGraph V} {u v : V} :
    (p : G.Walk u v) → (i : ℕ) → i ≤ p.length → G.Walk u (p.getVert i)
  | .nil, 0, _ => .nil
  | .cons _ _, 0, _ => .nil
  | .cons h p, i + 1, hi => .cons h (walkPrefix p i (Nat.le_of_succ_le_succ hi))

private lemma length_walkPrefix {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (i : ℕ) (hi : i ≤ p.length) :
    (walkPrefix p i hi).length = i := by
  induction p generalizing i with
  | nil =>
    cases i with
    | zero => rfl
    | succ i => simp at hi
  | cons h p ih =>
    cases i with
    | zero => rfl
    | succ i => simp [walkPrefix, ih i (Nat.le_of_succ_le_succ hi)]

private def walkSuffix {V : Type*} {G : SimpleGraph V} {u v : V} :
    (p : G.Walk u v) → (i : ℕ) → i ≤ p.length → G.Walk (p.getVert i) v
  | .nil, 0, _ => .nil
  | .cons h p, 0, _ => .cons h p
  | .cons _ p, i + 1, hi => walkSuffix p i (Nat.le_of_succ_le_succ hi)

private lemma length_walkSuffix {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (i : ℕ) (hi : i ≤ p.length) :
    (walkSuffix p i hi).length = p.length - i := by
  induction p generalizing i with
  | nil =>
    cases i with
    | zero => rfl
    | succ i => simp at hi
  | cons h p ih =>
    cases i with
    | zero => rfl
    | succ i => simp [walkSuffix, ih i (Nat.le_of_succ_le_succ hi)]

private lemma card_dist_le_ge_min {U : Type*} [Fintype U] {H : SimpleGraph U}
    (hH : H.Connected) (w₀ : U) (r : ℕ) :
    min (r + 1) (Fintype.card U) ≤ (Finset.univ.filter (fun u : U ↦ H.dist w₀ u ≤ r)).card := by
  by_cases hall : ∀ u : U, H.dist w₀ u ≤ r
  · have hset : Finset.univ.filter (fun u : U ↦ H.dist w₀ u ≤ r) = Finset.univ := by
      ext u
      simp [hall u]
    rw [hset, Finset.card_univ]
    exact min_le_right _ _
  · push Not at hall
    obtain ⟨z, hz⟩ := hall
    obtain ⟨p, hp⟩ := (hH w₀ z).exists_walk_length_eq_dist
    let g : Fin (r + 1) → U := fun i ↦ p.getVert i.val
    have hg_mem : ∀ i ∈ (Finset.univ : Finset (Fin (r + 1))),
        g i ∈ Finset.univ.filter (fun u : U ↦ H.dist w₀ u ≤ r) := by
      intro i _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hi : i.val ≤ p.length := by omega
      exact (dist_le (walkPrefix p i.val hi)).trans (by rw [length_walkPrefix]; omega)
    have hlt_ne : ∀ (a b : Fin (r + 1)), a.val < b.val → g a ≠ g b := by
      intro a b hab heq
      have ha : a.val ≤ p.length := by omega
      have hb : b.val ≤ p.length := by omega
      let q₁ : H.Walk w₀ (p.getVert a.val) := walkPrefix p a.val ha
      let q₂ : H.Walk (p.getVert a.val) z := (walkSuffix p b.val hb).copy heq.symm rfl
      have hlen : (q₁.append q₂).length < H.dist w₀ z := by
        rw [Walk.length_append, Walk.length_copy, length_walkPrefix, length_walkSuffix]
        omega
      exact (not_lt_of_ge (dist_le (q₁.append q₂))) hlen
    have hg_inj : Set.InjOn g (Finset.univ : Finset (Fin (r + 1))) := by
      intro i _ j _ hij
      ext
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact False.elim (hlt_ne i j hlt hij)
      · exact heq
      · exact False.elim (hlt_ne j i hgt hij.symm)
    have hcard := Finset.card_le_card_of_injOn g hg_mem hg_inj
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    exact (min_le_left _ _).trans hcard

private def liftWalkInduce {V : Type*} {G : SimpleGraph V} {S : Set V} {u v : V} :
    (p : G.Walk u v) → (hu : u ∈ S) → (hv : v ∈ S) → (∀ z ∈ p.support, z ∈ S) →
      (G.induce S).Walk ⟨u, hu⟩ ⟨v, hv⟩
  | .nil, _, _, _ => .nil
  | .cons (v := w) h p, hu, hv, hmem =>
    have hw : w ∈ S := hmem w (by simp)
    .cons (comap_adj.mpr (by simpa using h))
      (liftWalkInduce p hw hv fun z hz ↦ hmem z (by simp [hz]))

private lemma length_liftWalkInduce {V : Type*} {G : SimpleGraph V} {S : Set V} {u v : V}
    (p : G.Walk u v) (hu : u ∈ S) (hv : v ∈ S) (hmem : ∀ z ∈ p.support, z ∈ S) :
    (liftWalkInduce p hu hv hmem).length = p.length := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [liftWalkInduce, ih]

private lemma notMem_support_isPath_of_unique_neighbor {V : Type*} {G : SimpleGraph V}
    {v w x y : V} (hvw : ∀ z : V, G.Adj v z ↔ z = w) (hxv : x ≠ v) (hyv : y ≠ v)
    {q : G.Walk x y} (hq : q.IsPath) : v ∉ q.support := by
  intro hv
  obtain ⟨q₁, q₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp hv
  have hnd : (q₁.support ++ q₂.support.tail).Nodup := by
    rw [← Walk.support_append]
    exact hq.support_nodup
  have hw1 : w ∈ q₁.support := by
    cases hq₁ : q₁.reverse with
    | nil =>
      have hlen : q₁.length = 0 := by
        have := congrArg Walk.length hq₁
        simpa using this
      exact False.elim (hxv (Walk.eq_of_length_eq_zero hlen))
    | cons hadj r₁ =>
      have hvw' := (hvw _).mp hadj
      have hmem : w ∈ q₁.reverse.support := by
        rw [hq₁, Walk.support_cons]
        exact List.mem_cons_of_mem v (hvw' ▸ r₁.start_mem_support)
      rw [Walk.support_reverse, List.mem_reverse] at hmem
      exact hmem
  have hw2 : w ∈ q₂.support.tail := by
    cases q₂ with
    | nil => exact False.elim (hyv rfl)
    | cons hadj r₂ =>
      have hvw' := (hvw _).mp hadj
      simpa using (hvw' ▸ r₂.start_mem_support)
  exact (List.nodup_append.mp hnd).2.2 w hw1 w hw2 rfl

private lemma exists_leaf_unique_neighbor {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (hcard : 2 ≤ Fintype.card V) :
    ∃ v w : V, ∀ z : V, G.Adj v z ↔ z = w := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, hv_le⟩ := hG.isAcyclic.exists_degree_le_one
  obtain ⟨u, huv⟩ := exists_ne v
  have hv_pos : 1 ≤ G.degree v := by
    obtain ⟨q⟩ := hG.connected v u
    cases q with
    | nil => exact False.elim (huv.symm rfl)
    | cons hadj _ =>
      exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset v _).mpr hadj⟩
  have hdeg : (G.neighborFinset v).card = 1 := le_antisymm hv_le hv_pos
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hdeg
  refine ⟨v, w, fun z ↦ ?_⟩
  rw [← G.mem_neighborFinset v z, hw, Finset.mem_singleton]

private lemma leaf_induce_isTree_and_dist {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {v w : V} (hvw : ∀ z : V, G.Adj v z ↔ z = w) :
    ∃ hw : w ≠ v,
      (G.induce {x : V | x ≠ v}).IsTree ∧
      (∀ x y : {x : V | x ≠ v}, (G.induce {x : V | x ≠ v}).dist x y = G.dist x.1 y.1) ∧
      (∀ x : {x : V | x ≠ v},
        G.dist v x.1 = (G.induce {x : V | x ≠ v}).dist ⟨w, hw⟩ x + 1) := by
  classical
  let S : Set V := {x : V | x ≠ v}
  let T' : SimpleGraph S := G.induce S
  let hom : T' →g G := { toFun := Subtype.val, map_rel' := id }
  have hadj_vw : G.Adj v w := (hvw w).mpr rfl
  have hw : w ∈ S := hadj_vw.ne.symm
  let w' : S := ⟨w, hw⟩
  have hreach_S : ∀ x y : S, ∃ q' : T'.Walk x y, q'.length ≤ G.dist x.1 y.1 := by
    intro x y
    obtain ⟨p, hp⟩ := (hG.connected x.1 y.1).exists_walk_length_eq_dist
    let q := p.bypass
    have hq_path : q.IsPath := p.bypass_isPath
    have hq_len : q.length ≤ G.dist x.1 y.1 := p.length_bypass_le_length.trans_eq hp
    have hv_not : v ∉ q.support := notMem_support_isPath_of_unique_neighbor hvw x.2 y.2 hq_path
    have hmem : ∀ z ∈ q.support, z ∈ S := fun z hz hzv ↦ hv_not (hzv ▸ hz)
    exact ⟨liftWalkInduce q x.2 y.2 hmem, (length_liftWalkInduce q x.2 y.2 hmem).trans_le hq_len⟩
  have hT'_conn : T'.Connected :=
    { preconnected := fun x y ↦ let ⟨q', _⟩ := hreach_S x y; q'.reachable
      nonempty := ⟨w'⟩ }
  have hT'_acyc : T'.IsAcyclic :=
    IsAcyclic.comap hom Subtype.val_injective hG.isAcyclic
  have hdist_S : ∀ x y : S, T'.dist x y = G.dist x.1 y.1 := by
    intro x y
    refine le_antisymm ?_ ?_
    · obtain ⟨q', hq'⟩ := hreach_S x y
      exact (dist_le q').trans hq'
    · obtain ⟨q', hq'⟩ := (hT'_conn x y).exists_walk_length_eq_dist
      let p : G.Walk x.1 y.1 := q'.map hom
      exact (dist_le p).trans_eq ((Walk.length_map _ _).trans hq')
  have hdist_v : ∀ x : S, G.dist v x.1 = T'.dist w' x + 1 := by
    rintro ⟨xval, hxval⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨q', hq'⟩ := (hT'_conn w' ⟨xval, hxval⟩).exists_walk_length_eq_dist
      let p : G.Walk v xval := .cons hadj_vw (q'.map hom)
      exact (dist_le p).trans_eq (by simp [p, hq'])
    · obtain ⟨p, hp⟩ := (hG.connected v xval).exists_walk_length_eq_dist
      let q := p.bypass
      have hq_path : q.IsPath := p.bypass_isPath
      have hq_len : q.length ≤ G.dist v xval := p.length_bypass_le_length.trans_eq hp
      cases hq : q with
      | nil => exact False.elim (hxval rfl)
      | cons hadj r =>
        have hvw' := (hvw _).mp hadj
        have hnd : (v :: r.support).Nodup := by
          simpa [hq] using hq_path.support_nodup
        have hv_not : v ∉ r.support := (List.nodup_cons.mp hnd).1
        have hmem : ∀ z ∈ r.support, z ∈ S := fun z hz hzv ↦ hv_not (hzv ▸ hz)
        have hu_mem : _ ∈ S := hvw'.symm ▸ hw
        let r' := liftWalkInduce r hu_mem hxval hmem
        have hr' : T'.dist w' ⟨xval, hxval⟩ + 1 ≤ r.length + 1 := by
          have hd := dist_le r'
          rw [length_liftWalkInduce] at hd
          have heq : (⟨_, hu_mem⟩ : S) = w' := Subtype.ext hvw'
          rw [heq] at hd
          dsimp only [T'] at hd ⊢
          omega
        have hq_len' : r.length + 1 ≤ G.dist v xval := by simpa [hq] using hq_len
        exact hr'.trans hq_len'
  exact ⟨hw, ⟨hT'_conn, hT'_acyc⟩, hdist_S, hdist_v⟩

private noncomputable def offDiagDistLeCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) : ℕ :=
  ∑ u : V, ((Finset.univ.erase u).filter (fun v ↦ G.dist u v ≤ k)).card

private lemma offDiagDistLeCount_eq_zero_of_subsingleton {U : Type*} [Fintype U] [DecidableEq U]
    [Subsingleton U] (H : SimpleGraph U) (k : ℕ) :
    offDiagDistLeCount H k = 0 := by
  refine Finset.sum_eq_zero fun u _ ↦ Finset.card_eq_zero.mpr ?_
  ext v
  simp [Subsingleton.elim v u]

private lemma Iso.offDiagDistLeCount_eq {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    offDiagDistLeCount G k = offDiagDistLeCount H k := by
  simp only [offDiagDistLeCount]
  rw [← e.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (((Finset.univ : Finset V).erase i).filter (fun j ↦ G.dist i j ≤ k)).card =
    (((Finset.univ : Finset W).erase (e i)).filter (fun y ↦ H.dist (e i) y ≤ k)).card
  have hmap : ((Finset.univ : Finset W).erase (e i)).filter (fun y ↦ H.dist (e i) y ≤ k) =
      (((Finset.univ : Finset V).erase i).filter (fun j ↦ G.dist i j ≤ k)).map
        e.toEquiv.toEmbedding := by
    ext y
    obtain ⟨j, rfl⟩ := e.surjective y
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨hji, hd⟩
      exact ⟨j, ⟨fun h ↦ hji (congrArg e h), by rwa [← Iso.dist_eq_apply e i j]⟩, rfl⟩
    · rintro ⟨a, ⟨hai, hd⟩, hay⟩
      have haj : a = j := e.injective hay
      subst haj
      exact ⟨fun h ↦ hai (e.injective h), by rwa [Iso.dist_eq_apply e i a]⟩
  rw [hmap, Finset.card_map]

private lemma offDiagDistLeCount_peel {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V)
    (hsub : ∀ x y : {x : V | x ≠ v}, (G.induce {x : V | x ≠ v}).dist x y = G.dist x.1 y.1)
    (k : ℕ) :
    offDiagDistLeCount G k =
      offDiagDistLeCount (G.induce {x : V | x ≠ v}) k +
        2 * (Finset.univ.filter (fun x : {x : V | x ≠ v} ↦ G.dist v x.1 ≤ k)).card := by
  let S : Set V := {x : V | x ≠ v}
  let emb : S ↪ V := Function.Embedding.subtype _
  have hmap_erase : Finset.univ.erase v = (Finset.univ : Finset S).map emb := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, Subtype.exists]
    exact ⟨fun hx ↦ ⟨x, hx, trivial, rfl⟩, by rintro ⟨y, hy, _, rfl⟩; exact hy⟩
  rw [offDiagDistLeCount, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  have hv_card : ((Finset.univ.erase v).filter (fun y ↦ G.dist v y ≤ k)).card =
      (Finset.univ.filter (fun x : S ↦ G.dist v x.1 ≤ k)).card := by
    rw [hmap_erase, Finset.filter_map, Finset.card_map]
    rfl
  have hrest : ∀ u ∈ Finset.univ.erase v,
      ((Finset.univ.erase u).filter (fun y ↦ G.dist u y ≤ k)).card =
        (((Finset.univ.erase u).erase v).filter (fun y ↦ G.dist u y ≤ k)).card +
          if G.dist v u ≤ k then 1 else 0 := by
    intro u hu
    have huv : u ≠ v := Finset.ne_of_mem_erase hu
    have hv_in : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    conv_lhs => rw [← Finset.insert_erase hv_in, Finset.filter_insert]
    rw [dist_comm]
    split_ifs
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rw [add_zero]
  rw [hv_card, Finset.sum_congr rfl hrest, Finset.sum_add_distrib]
  have htail : (∑ u ∈ Finset.univ.erase v, if G.dist v u ≤ k then 1 else 0) =
      (Finset.univ.filter (fun x : S ↦ G.dist v x.1 ≤ k)).card := by
    rw [← Finset.card_filter, hv_card]
  have hbody : (∑ u ∈ Finset.univ.erase v,
      (((Finset.univ.erase u).erase v).filter (fun y ↦ G.dist u y ≤ k)).card) =
      offDiagDistLeCount (G.induce S) k := by
    rw [hmap_erase, Finset.sum_map, offDiagDistLeCount]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hmap2 : (Finset.univ.erase (emb x)).erase v =
        ((Finset.univ : Finset S).erase x).map emb := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
        Function.Embedding.coe_subtype, Subtype.exists, emb]
      exact ⟨fun ⟨hzv, hzx⟩ ↦ ⟨z, hzv, fun h ↦ hzx (congrArg Subtype.val h), rfl⟩,
        by rintro ⟨w, hw, hwx, rfl⟩; exact ⟨hw, fun h ↦ hwx (Subtype.ext h)⟩⟩
    rw [hmap2, Finset.filter_map, Finset.card_map]
    congr 1
    ext y
    rw [Finset.mem_filter, Finset.mem_filter, Function.comp_apply]
    change (y ∈ Finset.univ.erase x ∧ G.dist x.1 y.1 ≤ k) ↔
      y ∈ Finset.univ.erase x ∧ (G.induce {z : V | z ≠ v}).dist x y ≤ k
    rw [hsub x y]
  rw [htail, hbody]
  dsimp only [S]
  omega

private lemma offDiagDistLeCount_pathGraph_succ (m k : ℕ) :
    offDiagDistLeCount (pathGraph (m + 1)) k =
      offDiagDistLeCount (pathGraph m) k + 2 * min k m := by
  let v : Fin (m + 1) := Fin.last m
  let S : Set (Fin (m + 1)) := {x | x ≠ v}
  let e : pathGraph m ≃g (pathGraph (m + 1)).induce S :=
    { toEquiv :=
        { toFun := fun i ↦ ⟨i.castSucc, Fin.castSucc_ne_last i⟩
          invFun := fun x ↦ x.1.castPred x.2
          left_inv := fun i ↦ by simp
          right_inv := fun x ↦ Subtype.ext (Fin.castSucc_castPred x.1 x.2) }
      map_rel_iff' := by
        intro i j
        change (pathGraph (m + 1)).Adj i.castSucc j.castSucc ↔ (pathGraph m).Adj i j
        simp [pathGraph_adj] }
  have hsub : ∀ x y : S, ((pathGraph (m + 1)).induce S).dist x y =
      (pathGraph (m + 1)).dist x.1 y.1 := by
    intro x y
    obtain ⟨i, rfl⟩ := e.surjective x
    obtain ⟨j, rfl⟩ := e.surjective y
    rw [Iso.dist_eq_apply e i j]
    change (pathGraph m).dist i j = (pathGraph (m + 1)).dist i.castSucc j.castSucc
    simp [dist_pathGraph]
  rw [offDiagDistLeCount_peel (pathGraph (m + 1)) v hsub k,
    ← Iso.offDiagDistLeCount_eq e k]
  have hleaf : (Finset.univ.filter (fun x : S ↦ (pathGraph (m + 1)).dist v x.1 ≤ k)).card =
      min k m := by
    have hmap : Finset.univ.filter (fun x : S ↦ (pathGraph (m + 1)).dist v x.1 ≤ k) =
        (Finset.univ.filter (fun i : Fin m ↦ m - i.val ≤ k)).map e.toEquiv.toEmbedding := by
      ext x
      obtain ⟨i, rfl⟩ := e.surjective x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply]
      have hinj : ∀ j : Fin m, e.toEquiv j = e i ↔ j = i := fun j ↦ e.injective.eq_iff
      simp_rw [hinj, exists_eq_right]
      change (pathGraph (m + 1)).dist (Fin.last m) i.castSucc ≤ k ↔ m - i.val ≤ k
      rw [dist_pathGraph]
      simp only [Fin.val_last, Fin.val_castSucc]
      omega
    rw [hmap, Finset.card_map]
    let embNat : Fin m ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    have hIco : (Finset.univ.filter (fun i : Fin m ↦ m - i.val ≤ k)).map embNat =
        Finset.Ico (m - k) m := by
      ext a
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      constructor
      · rintro ⟨i, hi, rfl⟩
        dsimp [embNat]
        exact ⟨by omega, i.isLt⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨a, h2⟩, by dsimp; omega, rfl⟩
    rw [← Finset.card_map embNat, hIco, Nat.card_Ico]
    omega
  dsimp only [S] at hleaf ⊢
  rw [hleaf]

private lemma card_subtype_ne {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {x : V | x ≠ v} = Fintype.card V - 1 := by
  let emb : {x : V | x ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : Finset.univ.erase v = (Finset.univ : Finset {x : V | x ≠ v}).map emb := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map]
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, trivial, rfl⟩, by rintro ⟨⟨y, hy⟩, _, rfl⟩; exact hy⟩
  have hcard := congrArg Finset.card hmap
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Finset.card_map,
    Finset.card_univ] at hcard
  exact hcard.symm

private lemma offDiagDistLeCount_ge_pathGraph :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      G.IsTree → Fintype.card V = n → ∀ k : ℕ,
        offDiagDistLeCount (pathGraph n) k ≤ offDiagDistLeCount G k
  | 0, V, _, _, G, _, hcard, k => by
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    simp [offDiagDistLeCount]
  | 1, V, _, _, G, _, hcard, k => by
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    rw [offDiagDistLeCount_eq_zero_of_subsingleton (pathGraph 1) k,
      offDiagDistLeCount_eq_zero_of_subsingleton G k]
  | m + 2, V, _, _, G, hG, hcard, k => by
    obtain ⟨v, w, hvw⟩ := exists_leaf_unique_neighbor hG (by omega)
    obtain ⟨hw, hT'_tree, hdist_S, hdist_v⟩ := leaf_induce_isTree_and_dist hG hvw
    have hcard_S : Fintype.card {x : V | x ≠ v} = m + 1 := by
      rw [card_subtype_ne v, hcard]
      rfl
    have ih := offDiagDistLeCount_ge_pathGraph (m + 1) hT'_tree hcard_S k
    rw [offDiagDistLeCount_pathGraph_succ (m + 1) k,
      offDiagDistLeCount_peel G v hdist_S k]
    have hball : min k (m + 1) ≤
        (Finset.univ.filter (fun x : {x : V | x ≠ v} ↦ G.dist v x.1 ≤ k)).card := by
      cases k with
      | zero => simp
      | succ r =>
        have hrew : Finset.univ.filter (fun x : {x : V | x ≠ v} ↦ G.dist v x.1 ≤ r + 1) =
            Finset.univ.filter
              (fun x : {x : V | x ≠ v} ↦ (G.induce {x : V | x ≠ v}).dist ⟨w, hw⟩ x ≤ r) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdist_v x]
          omega
        rw [hrew, ← hcard_S]
        exact card_dist_le_ge_min hT'_tree.connected ⟨w, hw⟩ r
    omega

private lemma Connected.dist_bounds_of_ne {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {u v : V} (huv : u ≠ v) :
    1 ≤ G.dist u v ∧ G.dist u v ≤ Fintype.card V - 1 := by
  classical
  obtain ⟨p, hp⟩ := (hG u v).exists_walk_length_eq_dist
  have h1 : 1 ≤ G.dist u v := by
    cases p with
    | nil => exact False.elim (huv rfl)
    | cons _ _ => simp at hp; omega
  let q := p.bypass
  have hnd : q.support.Nodup := p.bypass_isPath.support_nodup
  have hlen_card : q.support.length ≤ Fintype.card V := hnd.length_le_card
  have hq_len : q.length ≤ G.dist u v := p.length_bypass_le_length.trans_eq hp
  have hsupp : q.support.length = q.length + 1 := Walk.length_support q
  have h2 : G.dist u v ≤ Fintype.card V - 1 := by
    have hdist_le_q : G.dist u v ≤ q.length := dist_le q
    omega
  exact ⟨h1, h2⟩

private lemma telescope_Ico_sub (f : ℝ → ℝ) (d M : ℕ) (hdM : d ≤ M) :
    f (d : ℝ) = f (M : ℝ) + ∑ k ∈ Finset.Ico d M, (f (k : ℝ) - f ((k + 1 : ℕ) : ℝ)) := by
  induction M with
  | zero =>
    have hd0 : d = 0 := by omega
    subst hd0
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le hdM with rfl | hlt
    · simp
    · have hdm : d ≤ m := by omega
      rw [Finset.sum_Ico_succ_top hdm, ih hdm]
      ring

private lemma Connected.two_mul_distInvariant_eq_abel {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (f : ℝ → ℝ) :
    2 * G.distInvariant f =
      (Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) *
          f ((Fintype.card V - 1 : ℕ) : ℝ) +
        ∑ k ∈ Finset.Ico 1 (Fintype.card V - 1),
          (offDiagDistLeCount G k : ℝ) * (f (k : ℝ) - f ((k + 1 : ℕ) : ℝ)) := by
  let M : ℕ := Fintype.card V - 1
  rw [hG.distInvariant_eq_half_sum_erase f, ← mul_assoc]
  have hmul : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  rw [hmul, one_mul]
  have hterm : ∀ (u : V), ∀ v ∈ Finset.univ.erase u,
      f (G.dist u v : ℝ) =
        f (M : ℝ) + ∑ k ∈ Finset.Ico 1 M,
          if G.dist u v ≤ k then f (k : ℝ) - f ((k + 1 : ℕ) : ℝ) else 0 := by
    intro u v hv
    have hne : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    obtain ⟨hd1, hdM⟩ := hG.dist_bounds_of_ne hne
    rw [telescope_Ico_sub f (G.dist u v) M hdM]
    congr 1
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_Ico, Finset.mem_filter]
    omega
  have houter : (∑ u : V, ∑ v ∈ Finset.univ.erase u, f (G.dist u v : ℝ)) =
      (∑ u : V, ∑ _v ∈ Finset.univ.erase u, f (M : ℝ)) +
        ∑ u : V, ∑ v ∈ Finset.univ.erase u, ∑ k ∈ Finset.Ico 1 M,
          if G.dist u v ≤ k then f (k : ℝ) - f ((k + 1 : ℕ) : ℝ) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (hterm u)
  rw [houter]
  have hconst : (∑ u : V, ∑ _v ∈ Finset.univ.erase u, f (M : ℝ)) =
      (Fintype.card V : ℝ) * (M : ℝ) * f (M : ℝ) := by
    have h1 : ∀ u : V, (∑ _v ∈ Finset.univ.erase u, f (M : ℝ)) = (M : ℝ) * f (M : ℝ) := by
      intro u
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
        nsmul_eq_mul]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  have habel : (∑ u : V, ∑ v ∈ Finset.univ.erase u, ∑ k ∈ Finset.Ico 1 M,
      if G.dist u v ≤ k then f (k : ℝ) - f ((k + 1 : ℕ) : ℝ) else 0) =
      ∑ k ∈ Finset.Ico 1 M,
        (offDiagDistLeCount G k : ℝ) * (f (k : ℝ) - f ((k + 1 : ℕ) : ℝ)) := by
    simp_rw [Finset.sum_comm (s := Finset.univ.erase _)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [offDiagDistLeCount, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hconst, habel]

private lemma connected_pathGraph_of_pos {n : ℕ} (hn : 1 ≤ n) : (pathGraph n).Connected :=
  { preconnected := fun i j ↦ edist_ne_top_iff_reachable.mp (by rw [edist_pathGraph]; simp)
    nonempty := ⟨⟨0, hn⟩⟩ }

/-- **Gutman's tree distance-invariant lower bound**: among all trees on `n = Fintype.card V`
vertices, `SimpleGraph.pathGraph n` minimizes `SimpleGraph.distInvariant f` for every function `f`
that is antitone on `[1, n - 1]`. -/
theorem IsTree.distInvariant_ge_pathGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) {f : ℝ → ℝ}
    (hf : AntitoneOn f (Set.Icc (1 : ℝ) ((Fintype.card V : ℝ) - 1))) :
    (pathGraph (Fintype.card V)).distInvariant f ≤ G.distInvariant f := by
  classical
  let n := Fintype.card V
  rcases le_or_gt n 1 with hn1 | hn2
  · have hV : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn1
    have hFin : Subsingleton (Fin n) :=
      Fintype.card_le_one_iff_subsingleton.mp (by simpa using hn1)
    rw [distInvariant_eq_zero_of_subsingleton, distInvariant_eq_zero_of_subsingleton]
  · have hP_conn : (pathGraph n).Connected := connected_pathGraph_of_pos (by omega)
    have h2 : 2 * (pathGraph n).distInvariant f ≤ 2 * G.distInvariant f := by
      rw [hP_conn.two_mul_distInvariant_eq_abel f, hG.connected.two_mul_distInvariant_eq_abel f]
      simp only [Fintype.card_fin]
      refine add_le_add le_rfl (Finset.sum_le_sum fun k hk ↦ ?_)
      obtain ⟨hk1, hkM⟩ := Finset.mem_Ico.mp hk
      have hk2 : ((k + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ n)
      have hk_mem : (k : ℝ) ∈ Set.Icc (1 : ℝ) ((n : ℝ) - 1) :=
        ⟨by exact_mod_cast hk1, by push_cast at hk2; linarith⟩
      have hk1_mem : ((k + 1 : ℕ) : ℝ) ∈ Set.Icc (1 : ℝ) ((n : ℝ) - 1) :=
        ⟨by exact_mod_cast (by omega : 1 ≤ k + 1), by push_cast at hk2 ⊢; linarith⟩
      have hdiff_nonneg : 0 ≤ f (k : ℝ) - f ((k + 1 : ℕ) : ℝ) :=
        sub_nonneg.mpr (hf hk_mem hk1_mem (by exact_mod_cast Nat.le_succ k))
      have hcount : (offDiagDistLeCount (pathGraph n) k : ℝ) ≤ offDiagDistLeCount G k := by
        exact_mod_cast offDiagDistLeCount_ge_pathGraph n hG rfl k
      exact mul_le_mul_of_nonneg_right hcount hdiff_nonneg
    linarith

/-- Among all trees on `n = Fintype.card V` vertices, `SimpleGraph.pathGraph n` minimizes
`SimpleGraph.genCloseness α` for `0 < α ≤ 1`. -/
theorem IsTree.genCloseness_ge_pathGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (pathGraph (Fintype.card V)).genCloseness α ≤ G.genCloseness α := by
  rw [genCloseness_eq_two_mul_distInvariant_rpow _ hα0,
    genCloseness_eq_two_mul_distInvariant_rpow _ hα0]
  have hanti : AntitoneOn (fun x : ℝ ↦ α ^ x)
      (Set.Icc (1 : ℝ) ((Fintype.card V : ℝ) - 1)) := by
    intro x _ y _ hxy
    exact Real.rpow_le_rpow_of_exponent_ge hα0 hα1 hxy
  exact mul_le_mul_of_nonneg_left (hG.distInvariant_ge_pathGraph hanti) (by norm_num)

/-- Among all trees on `n = Fintype.card V` vertices, `SimpleGraph.pathGraph n` minimizes
`SimpleGraph.closeness`. -/
theorem IsTree.closeness_ge_pathGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) :
    (pathGraph (Fintype.card V)).closeness ≤ G.closeness := by
  rw [closeness_def, closeness_def]
  exact hG.genCloseness_ge_pathGraph (by norm_num) (by norm_num)

/-! ### 5. Concrete Nontrivial Benchmark -/

/-- Exact closeness of the `4`-vertex path graph `pathGraph 4`: $C(P_4) = 17 / 4$. -/
theorem closeness_pathGraph_four : (pathGraph 4).closeness = 17 / 4 := by
  rw [closeness_pathGraph]
  norm_num

/-- Exact closeness of the `4`-vertex star graph `starGraph (0 : Fin 4)`: $C(K_{1,3}) = 9 / 2$. -/
theorem closeness_starGraph_fin_four : (starGraph (0 : Fin 4)).closeness = 9 / 2 := by
  rw [closeness_starGraph]
  norm_num

/-- Strict separation on `4`-vertex trees: $(P_4).\mathrm{closeness} = 17 / 4 < 9 / 2 =
(K_{1,3}).\mathrm{closeness}$. -/
theorem closeness_starGraph_fin_four_gt_pathGraph_four :
    (pathGraph 4).closeness < (starGraph (0 : Fin 4)).closeness := by
  rw [closeness_pathGraph_four, closeness_starGraph_fin_four]
  norm_num

end SimpleGraph
