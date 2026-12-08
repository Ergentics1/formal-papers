/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fuzzy Graphs and Fuzzy Topological Indices

Textbook definitions and basic algebraic/order API (under standard Lean axioms) for finite and
infinite fuzzy graphs $\Gamma = (V, \nu, \mu)$ in the sense of Rosenfeld (1975) and Sunitha and
Vijayakumar (1999), together with the classical fuzzy degree-based topological indices:

1. **Fuzzy graphs and crisp support**: `SimpleGraph.FuzzyGraph`, vertex membership `vertexMem`,
   symmetric irreflexive edge membership `edgeMem` bounded by $\min\{\nu(u), \nu(v)\}$, the
   underlying crisp support simple graph `SimpleGraph.FuzzyGraph.support`, the empty fuzzy graph
   `SimpleGraph.FuzzyGraph.bot`, and uniform fuzzy lift `SimpleGraph.toFuzzyGraph` of a crisp
   simple graph.
2. **Fuzzy degree and fuzzy size**: `SimpleGraph.FuzzyGraph.fuzzyDegree`
   ($\mu_u = \sum_{v \in V} \mu(u, v)$), `SimpleGraph.FuzzyGraph.fuzzySize`
   ($m_\mu = \frac{1}{2} \sum_{u, v \in V} \mu(u, v)$), the fuzzy handshaking identity
   `SimpleGraph.FuzzyGraph.sum_fuzzyDegree_eq_two_mul_fuzzySize`, and degree/size upper bounds.
3. **Fuzzy degree-based topological indices**:
   - `SimpleGraph.FuzzyGraph.fuzzySomborIndex`
     ($\mathrm{SO}^\mu(\Gamma) = \sum_{uv \in E(\Gamma)} \mu(u, v) \sqrt{\mu_u^2 + \mu_v^2}$),
   - `SimpleGraph.FuzzyGraph.generalFuzzySomborIndex`
     ($\mathrm{SO}^\mu_\alpha(\Gamma) = \sum_{uv \in E(\Gamma)}
     (\mu(u, v) \sqrt{\mu_u^2 + \mu_v^2})^\alpha$),
   - `SimpleGraph.FuzzyGraph.fuzzyFirstZagrebIndex` ($M_1(\Gamma) = \sum_{u \in V} \mu_u^2$),
   - `SimpleGraph.FuzzyGraph.fuzzySecondZagrebIndex`
     ($M_2(\Gamma) = \sum_{uv \in E(\Gamma)} \mu_u \mu_v$),
   - `SimpleGraph.FuzzyGraph.fuzzyRandicIndex`
     ($R(\Gamma) = \sum_{uv \in E(\Gamma)} \mu(u, v) / \sqrt{\mu_u \mu_v}$),
   - `SimpleGraph.FuzzyGraph.fuzzyNirmalaIndex`
     ($N(\Gamma) = \sum_{uv \in E(\Gamma)} \sqrt{\mu_u + \mu_v}$),
   together with nonnegativity, empty-graph evaluations, edge-sum bridges via
   `SimpleGraph.symEdgeWeightSum`, and exact evaluation on uniformly weighted simple graphs
   `SimpleGraph.fuzzySomborIndex_toFuzzyGraph`.

## Main declarations

- `SimpleGraph.FuzzyGraph`, `SimpleGraph.FuzzyGraph.support`, `SimpleGraph.FuzzyGraph.bot`,
  `SimpleGraph.toFuzzyGraph`.
- `SimpleGraph.FuzzyGraph.fuzzyDegree`, `SimpleGraph.FuzzyGraph.fuzzySize`,
  `SimpleGraph.FuzzyGraph.sum_fuzzyDegree_eq_two_mul_fuzzySize`,
  `SimpleGraph.FuzzyGraph.fuzzyDegree_le_pred_card`,
  `SimpleGraph.FuzzyGraph.fuzzySize_le_card_choose_two`.
- `SimpleGraph.FuzzyGraph.fuzzySomborIndex`, `SimpleGraph.FuzzyGraph.generalFuzzySomborIndex`,
  `SimpleGraph.FuzzyGraph.fuzzyFirstZagrebIndex`, `SimpleGraph.FuzzyGraph.fuzzySecondZagrebIndex`,
  `SimpleGraph.FuzzyGraph.fuzzyRandicIndex`, `SimpleGraph.FuzzyGraph.fuzzyNirmalaIndex`.
- `SimpleGraph.fuzzySomborIndex_toFuzzyGraph`,
  `SimpleGraph.FuzzyGraph.fuzzySomborIndex_eq_edgeWeightSum`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Fuzzy Graphs and Crisp Support -/

/-- A **fuzzy graph** $\Gamma = (V, \nu, \mu)$ on a vertex type $V$, consisting of a vertex
membership function $\nu : V \to [0, 1]$ and a symmetric irreflexive edge membership function
$\mu : V \times V \to [0, 1]$ satisfying $\mu(u, v) \le \min\{\nu(u), \nu(v)\}$ for all
$u, v \in V$. -/
@[ext]
structure FuzzyGraph (V : Type*) where
  /-- Vertex membership function $\nu : V \to [0, 1]$. -/
  vertexMem : V → ℝ
  /-- Symmetric irreflexive edge membership function $\mu : V \times V \to [0, 1]$. -/
  edgeMem : V → V → ℝ
  /-- Nonnegativity of vertex memberships. -/
  vertexMem_nonneg : ∀ u : V, 0 ≤ vertexMem u
  /-- Unit upper bound on vertex memberships. -/
  vertexMem_le_one : ∀ u : V, vertexMem u ≤ 1
  /-- Nonnegativity of edge memberships. -/
  edgeMem_nonneg : ∀ u v : V, 0 ≤ edgeMem u v
  /-- Symmetry of edge memberships. -/
  edgeMem_symm : ∀ u v : V, edgeMem u v = edgeMem v u
  /-- Irreflexivity (no self-loops) of edge memberships. -/
  edgeMem_self : ∀ u : V, edgeMem u u = 0
  /-- Dominance constraint $\mu(u, v) \le \min\{\nu(u), \nu(v)\}$. -/
  edgeMem_le_min : ∀ u v : V, edgeMem u v ≤ min (vertexMem u) (vertexMem v)

namespace FuzzyGraph

section Basic
variable {V : Type*} (Γ : FuzzyGraph V)

/-- Every edge membership in a fuzzy graph is bounded above by $1$. -/
theorem edgeMem_le_one (u v : V) : Γ.edgeMem u v ≤ 1 :=
  (Γ.edgeMem_le_min u v).trans ((min_le_left _ _).trans (Γ.vertexMem_le_one u))

/-- Edge membership is bounded above by the left endpoint's vertex membership. -/
theorem edgeMem_le_vertexMem_left (u v : V) : Γ.edgeMem u v ≤ Γ.vertexMem u :=
  (Γ.edgeMem_le_min u v).trans (min_le_left _ _)

/-- Edge membership is bounded above by the right endpoint's vertex membership. -/
theorem edgeMem_le_vertexMem_right (u v : V) : Γ.edgeMem u v ≤ Γ.vertexMem v :=
  (Γ.edgeMem_le_min u v).trans (min_le_right _ _)

/-- The underlying crisp **support simple graph** of a fuzzy graph $\Gamma$, with adjacency
$u \sim v \iff u \neq v \wedge \mu(u, v) > 0$. -/
def support : SimpleGraph V where
  Adj u v := u ≠ v ∧ 0 < Γ.edgeMem u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Γ.edgeMem_symm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency in the support simple graph characterizes strictly positive edge membership. -/
@[simp, grind =]
theorem support_adj_iff (u v : V) : Γ.support.Adj u v ↔ 0 < Γ.edgeMem u v := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun huv ↦ ?_, h⟩⟩
  subst huv
  rw [Γ.edgeMem_self] at h
  exact lt_irrefl 0 h

/-- An unordered pair $\{u, v\}$ lies in `Γ.support.edgeSet` iff `0 < Γ.edgeMem u v`. -/
theorem mem_support_edgeSet_iff (u v : V) : s(u, v) ∈ Γ.support.edgeSet ↔ 0 < Γ.edgeMem u v := by
  rw [mem_edgeSet, Γ.support_adj_iff]

/-- The empty fuzzy graph on $V$, with $\nu(u) = 0$ and $\mu(u, v) = 0$ everywhere. -/
def bot : FuzzyGraph V where
  vertexMem _ := 0
  edgeMem _ _ := 0
  vertexMem_nonneg _ := le_rfl
  vertexMem_le_one _ := zero_le_one
  edgeMem_nonneg _ _ := le_rfl
  edgeMem_symm _ _ := rfl
  edgeMem_self _ := rfl
  edgeMem_le_min _ _ := by simp

@[simp, grind =]
theorem bot_vertexMem (u : V) : (bot : FuzzyGraph V).vertexMem u = 0 := rfl

@[simp, grind =]
theorem bot_edgeMem (u v : V) : (bot : FuzzyGraph V).edgeMem u v = 0 := rfl

@[simp, grind =]
theorem support_bot : (bot : FuzzyGraph V).support = ⊥ := by
  ext u v
  simp

end Basic

end FuzzyGraph

/-- Promote a crisp simple graph $G$ on $V$ to a uniform fuzzy graph with vertex memberships $1$
and edge membership $p \in [0, 1]$ on edges of $G$ (and $0$ on non-edges). -/
def toFuzzyGraph {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : FuzzyGraph V where
  vertexMem _ := 1
  edgeMem u v := if G.Adj u v then p else 0
  vertexMem_nonneg _ := zero_le_one
  vertexMem_le_one _ := le_rfl
  edgeMem_nonneg u v := by split_ifs <;> linarith
  edgeMem_symm u v := by simp only [G.adj_comm]
  edgeMem_self u := by simp
  edgeMem_le_min u v := by
    simp only [min_self]
    split_ifs <;> linarith

@[simp, grind =]
theorem toFuzzyGraph_vertexMem {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : V) : (G.toFuzzyGraph p hp0 hp1).vertexMem u = 1 := rfl

@[simp, grind =]
theorem toFuzzyGraph_edgeMem {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u v : V) :
    (G.toFuzzyGraph p hp0 hp1).edgeMem u v = if G.Adj u v then p else 0 := rfl

@[simp, grind =]
theorem support_toFuzzyGraph {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : 0 < p) : (G.toFuzzyGraph p hp0 hp1).support = G := by
  ext u v
  simp only [FuzzyGraph.support_adj_iff, toFuzzyGraph_edgeMem]
  split_ifs with h <;> simp [h, hp]

/-! ### 2. Fuzzy Degree, Fuzzy Size, and Handshaking -/

namespace FuzzyGraph

section FiniteDefs
variable {V : Type*} [Fintype V] (Γ : FuzzyGraph V)

/-- The **fuzzy degree** of a vertex $u \in V$: $\mu_u = \sum_{v \in V} \mu(u, v)$. -/
def fuzzyDegree (u : V) : ℝ := ∑ v : V, Γ.edgeMem u v

/-- Definitional unfolding of `fuzzyDegree`. -/
theorem fuzzyDegree_def (u : V) : Γ.fuzzyDegree u = ∑ v : V, Γ.edgeMem u v := rfl

/-- The **fuzzy size** of $\Gamma$: $m_\mu = \frac{1}{2} \sum_{u, v \in V} \mu(u, v)$. -/
noncomputable def fuzzySize : ℝ := (∑ u : V, ∑ v : V, Γ.edgeMem u v) / 2

/-- Definitional unfolding of `fuzzySize`. -/
theorem fuzzySize_def : Γ.fuzzySize = (∑ u : V, ∑ v : V, Γ.edgeMem u v) / 2 := rfl

/-- Nonnegativity of fuzzy vertex degrees. -/
theorem fuzzyDegree_nonneg (u : V) : 0 ≤ Γ.fuzzyDegree u :=
  Finset.sum_nonneg fun v _ ↦ Γ.edgeMem_nonneg u v

/-- Nonnegativity of fuzzy size. -/
theorem fuzzySize_nonneg : 0 ≤ Γ.fuzzySize :=
  div_nonneg (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ Γ.edgeMem_nonneg u v)
    (by norm_num)

@[simp, grind =]
theorem fuzzyDegree_bot (u : V) : (bot : FuzzyGraph V).fuzzyDegree u = 0 := by
  simp [fuzzyDegree_def]

@[simp, grind =]
theorem fuzzySize_bot : (bot : FuzzyGraph V).fuzzySize = 0 := by
  simp [fuzzySize_def]

/-- **Fuzzy handshaking identity**: $\sum_{u \in V} \mu_u = 2 m_\mu$. -/
theorem sum_fuzzyDegree_eq_two_mul_fuzzySize :
    ∑ u : V, Γ.fuzzyDegree u = 2 * Γ.fuzzySize := by
  simp only [fuzzyDegree_def, fuzzySize_def]
  ring

/-- Every fuzzy degree is bounded above by $|V| - 1$. -/
theorem fuzzyDegree_le_pred_card (u : V) : Γ.fuzzyDegree u ≤ (Fintype.card V - 1 : ℕ) := by
  classical
  rw [fuzzyDegree_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
    Γ.edgeMem_self, zero_add]
  calc ∑ v ∈ Finset.univ.erase u, Γ.edgeMem u v
      ≤ ∑ _v ∈ Finset.univ.erase u, (1 : ℝ) :=
        Finset.sum_le_sum fun v _ ↦ Γ.edgeMem_le_one u v
    _ = ((Finset.univ.erase u).card : ℝ) := by simp
    _ = (Fintype.card V - 1 : ℕ) := by simp

/-- Every fuzzy degree is bounded above by the crisp support degree. -/
theorem fuzzyDegree_le_support_degree [DecidableRel Γ.support.Adj] (u : V) :
    Γ.fuzzyDegree u ≤ (Γ.support.degree u : ℝ) := by
  rw [fuzzyDegree_def, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : ∀ v ∈ Finset.univ, v ∉ Γ.support.neighborFinset u → Γ.edgeMem u v = 0 := by
    intro v _ hv
    rw [SimpleGraph.mem_neighborFinset, Γ.support_adj_iff, not_lt] at hv
    exact le_antisymm hv (Γ.edgeMem_nonneg u v)
  rw [← Finset.sum_subset (Finset.subset_univ (Γ.support.neighborFinset u)) hsub]
  calc ∑ v ∈ Γ.support.neighborFinset u, Γ.edgeMem u v
      ≤ ∑ _v ∈ Γ.support.neighborFinset u, (1 : ℝ) :=
        Finset.sum_le_sum fun v _ ↦ Γ.edgeMem_le_one u v
    _ = ((Γ.support.neighborFinset u).card : ℝ) := by simp

/-- Fuzzy size is bounded above by the crisp support edge count. -/
theorem fuzzySize_le_card_support_edgeFinset [DecidableRel Γ.support.Adj] :
    Γ.fuzzySize ≤ (#Γ.support.edgeFinset : ℝ) := by
  have hsum : ∑ u : V, Γ.fuzzyDegree u ≤ ∑ u : V, (Γ.support.degree u : ℝ) :=
    Finset.sum_le_sum fun u _ ↦ Γ.fuzzyDegree_le_support_degree u
  rw [Γ.sum_fuzzyDegree_eq_two_mul_fuzzySize] at hsum
  have hhand : (∑ u : V, (Γ.support.degree u : ℝ)) = 2 * (#Γ.support.edgeFinset : ℝ) := by
    exact_mod_cast Γ.support.sum_degrees_eq_twice_card_edges
  linarith

/-- Fuzzy size is bounded above by $\binom{|V|}{2}$. -/
theorem fuzzySize_le_card_choose_two :
    Γ.fuzzySize ≤ ((Fintype.card V).choose 2 : ℝ) := by
  classical
  exact Γ.fuzzySize_le_card_support_edgeFinset.trans
    (Nat.cast_le.mpr Γ.support.card_edgeFinset_le_card_choose_two)

/-- If the left endpoint has fuzzy degree $0$, then `Γ.edgeMem u v = 0`. -/
theorem edgeMem_eq_zero_of_fuzzyDegree_eq_zero_left {u : V} (hu : Γ.fuzzyDegree u = 0) (v : V) :
    Γ.edgeMem u v = 0 := by
  have hle : Γ.edgeMem u v ≤ Γ.fuzzyDegree u :=
    Finset.single_le_sum (fun w _ ↦ Γ.edgeMem_nonneg u w) (Finset.mem_univ v)
  linarith [Γ.edgeMem_nonneg u v]

/-- If `Γ.fuzzyDegree v = 0`, then `Γ.edgeMem u v = 0`. -/
theorem edgeMem_eq_zero_of_fuzzyDegree_eq_zero_right (u : V) {v : V} (hv : Γ.fuzzyDegree v = 0) :
    Γ.edgeMem u v = 0 := by
  rw [Γ.edgeMem_symm]
  exact Γ.edgeMem_eq_zero_of_fuzzyDegree_eq_zero_left hv u

/-- Positive edge membership implies positive fuzzy degree at the left endpoint. -/
theorem fuzzyDegree_pos_of_edgeMem_pos {u v : V} (h : 0 < Γ.edgeMem u v) :
    0 < Γ.fuzzyDegree u :=
  lt_of_lt_of_le h (Finset.single_le_sum (fun w _ ↦ Γ.edgeMem_nonneg u w) (Finset.mem_univ v))

/-- Positive edge membership implies positive fuzzy degree at the right endpoint. -/
theorem fuzzyDegree_pos_of_edgeMem_pos_right {u v : V} (h : 0 < Γ.edgeMem u v) :
    0 < Γ.fuzzyDegree v :=
  Γ.fuzzyDegree_pos_of_edgeMem_pos (Γ.edgeMem_symm u v ▸ h)

/-! ### 3. Fuzzy Topological Indices -/

/-- The **fuzzy Sombor index**
$\mathrm{SO}^\mu(\Gamma) = \sum_{uv \in E(\Gamma)} \mu(u, v) \sqrt{\mu_u^2 + \mu_v^2}$. -/
noncomputable def fuzzySomborIndex : ℝ :=
  (∑ u : V, ∑ v : V, Γ.edgeMem u v * Real.sqrt (Γ.fuzzyDegree u ^ 2 + Γ.fuzzyDegree v ^ 2)) / 2

/-- Definitional unfolding of `fuzzySomborIndex`. -/
theorem fuzzySomborIndex_def : Γ.fuzzySomborIndex =
    (∑ u : V, ∑ v : V, Γ.edgeMem u v * Real.sqrt (Γ.fuzzyDegree u ^ 2 + Γ.fuzzyDegree v ^ 2)) / 2 :=
  rfl

/-- The **general fuzzy Sombor index** for exponent $\alpha \in \mathbb{R}$:
$\mathrm{SO}^\mu_\alpha(\Gamma) =
\sum_{uv \in E(\Gamma)} \left(\mu(u, v) \sqrt{\mu_u^2 + \mu_v^2}\right)^\alpha$. -/
noncomputable def generalFuzzySomborIndex (α : ℝ) : ℝ :=
  (∑ u : V, ∑ v : V,
    if 0 < Γ.edgeMem u v then
      (Γ.edgeMem u v * Real.sqrt (Γ.fuzzyDegree u ^ 2 + Γ.fuzzyDegree v ^ 2)) ^ α
    else 0) / 2

/-- Definitional unfolding of `generalFuzzySomborIndex`. -/
theorem generalFuzzySomborIndex_def (α : ℝ) : Γ.generalFuzzySomborIndex α =
    (∑ u : V, ∑ v : V,
      if 0 < Γ.edgeMem u v then
        (Γ.edgeMem u v * Real.sqrt (Γ.fuzzyDegree u ^ 2 + Γ.fuzzyDegree v ^ 2)) ^ α
      else 0) / 2 := rfl

/-- The **fuzzy first Zagreb index** $M_1(\Gamma) = \sum_{u \in V} \mu_u^2$. -/
def fuzzyFirstZagrebIndex : ℝ := ∑ u : V, Γ.fuzzyDegree u ^ 2

/-- Definitional unfolding of `fuzzyFirstZagrebIndex`. -/
theorem fuzzyFirstZagrebIndex_def :
    Γ.fuzzyFirstZagrebIndex = ∑ u : V, Γ.fuzzyDegree u ^ 2 := rfl

/-- The **fuzzy second Zagreb index**
$M_2(\Gamma) = \sum_{uv \in E(\Gamma)} \mu_u \mu_v$. -/
noncomputable def fuzzySecondZagrebIndex : ℝ :=
  (∑ u : V, ∑ v : V, if 0 < Γ.edgeMem u v then Γ.fuzzyDegree u * Γ.fuzzyDegree v else 0) / 2

/-- Definitional unfolding of `fuzzySecondZagrebIndex`. -/
theorem fuzzySecondZagrebIndex_def : Γ.fuzzySecondZagrebIndex =
    (∑ u : V, ∑ v : V, if 0 < Γ.edgeMem u v then Γ.fuzzyDegree u * Γ.fuzzyDegree v else 0) / 2 :=
  rfl

/-- The **fuzzy Randić index**
$R(\Gamma) = \sum_{uv \in E(\Gamma)} \frac{\mu(u, v)}{\sqrt{\mu_u \mu_v}}$. -/
noncomputable def fuzzyRandicIndex : ℝ :=
  (∑ u : V, ∑ v : V, Γ.edgeMem u v / Real.sqrt (Γ.fuzzyDegree u * Γ.fuzzyDegree v)) / 2

/-- Definitional unfolding of `fuzzyRandicIndex`. -/
theorem fuzzyRandicIndex_def : Γ.fuzzyRandicIndex =
    (∑ u : V, ∑ v : V, Γ.edgeMem u v / Real.sqrt (Γ.fuzzyDegree u * Γ.fuzzyDegree v)) / 2 := rfl

/-- The **fuzzy Nirmala index**
$N(\Gamma) = \sum_{uv \in E(\Gamma)} \sqrt{\mu_u + \mu_v}$. -/
noncomputable def fuzzyNirmalaIndex : ℝ :=
  (∑ u : V, ∑ v : V,
    if 0 < Γ.edgeMem u v then Real.sqrt (Γ.fuzzyDegree u + Γ.fuzzyDegree v) else 0) / 2

/-- Definitional unfolding of `fuzzyNirmalaIndex`. -/
theorem fuzzyNirmalaIndex_def : Γ.fuzzyNirmalaIndex =
    (∑ u : V, ∑ v : V,
      if 0 < Γ.edgeMem u v then Real.sqrt (Γ.fuzzyDegree u + Γ.fuzzyDegree v) else 0) / 2 := rfl

@[simp, grind =]
theorem fuzzySomborIndex_bot : (bot : FuzzyGraph V).fuzzySomborIndex = 0 := by
  simp [fuzzySomborIndex_def]

@[simp, grind =]
theorem generalFuzzySomborIndex_bot (α : ℝ) :
    (bot : FuzzyGraph V).generalFuzzySomborIndex α = 0 := by
  simp [generalFuzzySomborIndex_def]

@[simp, grind =]
theorem fuzzyFirstZagrebIndex_bot : (bot : FuzzyGraph V).fuzzyFirstZagrebIndex = 0 := by
  simp [fuzzyFirstZagrebIndex_def]

@[simp, grind =]
theorem fuzzySecondZagrebIndex_bot : (bot : FuzzyGraph V).fuzzySecondZagrebIndex = 0 := by
  simp [fuzzySecondZagrebIndex_def]

@[simp, grind =]
theorem fuzzyRandicIndex_bot : (bot : FuzzyGraph V).fuzzyRandicIndex = 0 := by
  simp [fuzzyRandicIndex_def]

@[simp, grind =]
theorem fuzzyNirmalaIndex_bot : (bot : FuzzyGraph V).fuzzyNirmalaIndex = 0 := by
  simp [fuzzyNirmalaIndex_def]

theorem fuzzySomborIndex_nonneg : 0 ≤ Γ.fuzzySomborIndex :=
  div_nonneg (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
    mul_nonneg (Γ.edgeMem_nonneg u v) (Real.sqrt_nonneg _)) (by norm_num)

theorem generalFuzzySomborIndex_nonneg (α : ℝ) : 0 ≤ Γ.generalFuzzySomborIndex α := by
  refine div_nonneg (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_) (by norm_num)
  split_ifs
  · exact Real.rpow_nonneg (mul_nonneg (Γ.edgeMem_nonneg u v) (Real.sqrt_nonneg _)) α
  · exact le_rfl

theorem fuzzyFirstZagrebIndex_nonneg : 0 ≤ Γ.fuzzyFirstZagrebIndex :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem fuzzySecondZagrebIndex_nonneg : 0 ≤ Γ.fuzzySecondZagrebIndex := by
  refine div_nonneg (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_) (by norm_num)
  split_ifs
  · exact mul_nonneg (Γ.fuzzyDegree_nonneg u) (Γ.fuzzyDegree_nonneg v)
  · exact le_rfl

theorem fuzzyRandicIndex_nonneg : 0 ≤ Γ.fuzzyRandicIndex :=
  div_nonneg (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
    div_nonneg (Γ.edgeMem_nonneg u v) (Real.sqrt_nonneg _)) (by norm_num)

theorem fuzzyNirmalaIndex_nonneg : 0 ≤ Γ.fuzzyNirmalaIndex := by
  refine div_nonneg (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_) (by norm_num)
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- At $\alpha = 1$, the general fuzzy Sombor index coincides with `fuzzySomborIndex`. -/
@[simp, grind =]
theorem generalFuzzySomborIndex_one : Γ.generalFuzzySomborIndex 1 = Γ.fuzzySomborIndex := by
  simp only [generalFuzzySomborIndex_def, fuzzySomborIndex_def, Real.rpow_one]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs with h
  · rfl
  · have he : Γ.edgeMem u v = 0 := le_antisymm (not_lt.mp h) (Γ.edgeMem_nonneg u v)
    simp [he]

/-! ### 4. Bridges to `SimpleGraph.symEdgeWeightSum` and Crisp Topological Indices -/

private theorem double_sum_eq_two_mul_edgeWeightSum {G : SimpleGraph V} [DecidableRel G.Adj]
    (w : V → V → ℝ) (hw : ∀ u v : V, w u v = w v u) :
    (∑ u : V, ∑ v : V, if G.Adj u v then w u v else 0) = 2 * G.symEdgeWeightSum w hw := by
  classical
  have hfiber : ∀ e ∈ G.edgeFinset,
      (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ G.Adj p.1 p.2 ∧ s(p.1, p.2) = e),
        w p.1 p.2) = 2 * Sym2.lift ⟨w, hw⟩ e := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := G.mem_edgeFinset.mp he
      have hne : a ≠ b := G.ne_of_adj hab
      have hset : (Finset.univ ×ˢ Finset.univ).filter
          (fun p : V × V ↦ G.Adj p.1 p.2 ∧ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        refine ⟨fun ⟨_, hxy⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.sum_pair (by simp [hne]), Sym2.lift_mk, hw b a, two_mul]
  have hprod : (∑ u : V, ∑ v : V, if G.Adj u v then w u v else 0) =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ G.Adj p.1 p.2), w p.1 p.2 := by
    rw [← Fintype.sum_prod_type', ← Finset.univ_product_univ, Finset.sum_filter]
  have hmaps : ∀ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ G.Adj p.1 p.2),
      s(p.1, p.2) ∈ G.edgeFinset := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact G.mem_edgeFinset.mpr hp.2
  rw [hprod, ← Finset.sum_fiberwise_of_maps_to hmaps, G.edgeWeightSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [Finset.filter_filter]
  exact hfiber e he

/-- Express `fuzzySize` as an `symEdgeWeightSum` over the crisp support graph. -/
theorem fuzzySize_eq_edgeWeightSum [DecidableRel Γ.support.Adj] :
    Γ.fuzzySize = Γ.support.symEdgeWeightSum Γ.edgeMem Γ.edgeMem_symm := by
  rw [fuzzySize_def]
  have hsum : (∑ u : V, ∑ v : V, Γ.edgeMem u v) =
      ∑ u : V, ∑ v : V, if Γ.support.Adj u v then Γ.edgeMem u v else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with h
    · rfl
    · rw [Γ.support_adj_iff, not_lt] at h
      exact le_antisymm h (Γ.edgeMem_nonneg u v)
  rw [hsum, double_sum_eq_two_mul_edgeWeightSum Γ.edgeMem Γ.edgeMem_symm]
  ring

/-- Express `fuzzySomborIndex` as an `symEdgeWeightSum` over the crisp support graph. -/
theorem fuzzySomborIndex_eq_edgeWeightSum [DecidableRel Γ.support.Adj] :
    Γ.fuzzySomborIndex = Γ.support.symEdgeWeightSum
      (fun u v ↦ Γ.edgeMem u v * Real.sqrt (Γ.fuzzyDegree u ^ 2 + Γ.fuzzyDegree v ^ 2))
      (fun u v ↦ by rw [Γ.edgeMem_symm, add_comm (Γ.fuzzyDegree u ^ 2)]) := by
  rw [fuzzySomborIndex_def]
  have hsum : (∑ u : V, ∑ v : V,
      Γ.edgeMem u v * Real.sqrt (Γ.fuzzyDegree u ^ 2 + Γ.fuzzyDegree v ^ 2)) =
      ∑ u : V, ∑ v : V, if Γ.support.Adj u v then
        Γ.edgeMem u v * Real.sqrt (Γ.fuzzyDegree u ^ 2 + Γ.fuzzyDegree v ^ 2) else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with h
    · rfl
    · rw [Γ.support_adj_iff, not_lt] at h
      have he : Γ.edgeMem u v = 0 := le_antisymm h (Γ.edgeMem_nonneg u v)
      simp [he]
  rw [hsum, double_sum_eq_two_mul_edgeWeightSum _
    (fun u v ↦ by rw [Γ.edgeMem_symm, add_comm (Γ.fuzzyDegree u ^ 2)])]
  ring

/-- Express `generalFuzzySomborIndex` as an `symEdgeWeightSum` over the crisp support graph. -/
theorem generalFuzzySomborIndex_eq_edgeWeightSum [DecidableRel Γ.support.Adj] (α : ℝ) :
    Γ.generalFuzzySomborIndex α = Γ.support.symEdgeWeightSum
      (fun u v ↦ (Γ.edgeMem u v * Real.sqrt (Γ.fuzzyDegree u ^ 2 + Γ.fuzzyDegree v ^ 2)) ^ α)
      (fun u v ↦ by rw [Γ.edgeMem_symm, add_comm (Γ.fuzzyDegree u ^ 2)]) := by
  rw [generalFuzzySomborIndex_def]
  have hsum : (∑ u : V, ∑ v : V,
      if 0 < Γ.edgeMem u v then
        (Γ.edgeMem u v * Real.sqrt (Γ.fuzzyDegree u ^ 2 + Γ.fuzzyDegree v ^ 2)) ^ α
      else 0) =
      ∑ u : V, ∑ v : V, if Γ.support.Adj u v then
        (Γ.edgeMem u v * Real.sqrt (Γ.fuzzyDegree u ^ 2 + Γ.fuzzyDegree v ^ 2)) ^ α else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Γ.support_adj_iff]
  rw [hsum, double_sum_eq_two_mul_edgeWeightSum _
    (fun u v ↦ by rw [Γ.edgeMem_symm, add_comm (Γ.fuzzyDegree u ^ 2)])]
  ring

/-- Express `fuzzySecondZagrebIndex` as an `symEdgeWeightSum` over the crisp support graph. -/
theorem fuzzySecondZagrebIndex_eq_edgeWeightSum [DecidableRel Γ.support.Adj] :
    Γ.fuzzySecondZagrebIndex = Γ.support.symEdgeWeightSum
      (fun u v ↦ Γ.fuzzyDegree u * Γ.fuzzyDegree v)
      (fun _ _ ↦ mul_comm _ _) := by
  rw [fuzzySecondZagrebIndex_def]
  have hsum : (∑ u : V, ∑ v : V,
      if 0 < Γ.edgeMem u v then Γ.fuzzyDegree u * Γ.fuzzyDegree v else 0) =
      ∑ u : V, ∑ v : V, if Γ.support.Adj u v then Γ.fuzzyDegree u * Γ.fuzzyDegree v else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Γ.support_adj_iff]
  rw [hsum, double_sum_eq_two_mul_edgeWeightSum _ (fun _ _ ↦ mul_comm _ _)]
  ring

/-- Express `fuzzyRandicIndex` as an `symEdgeWeightSum` over the crisp support graph. -/
theorem fuzzyRandicIndex_eq_edgeWeightSum [DecidableRel Γ.support.Adj] :
    Γ.fuzzyRandicIndex = Γ.support.symEdgeWeightSum
      (fun u v ↦ Γ.edgeMem u v / Real.sqrt (Γ.fuzzyDegree u * Γ.fuzzyDegree v))
      (fun u v ↦ by rw [Γ.edgeMem_symm, mul_comm (Γ.fuzzyDegree u)]) := by
  rw [fuzzyRandicIndex_def]
  have hsum : (∑ u : V, ∑ v : V,
      Γ.edgeMem u v / Real.sqrt (Γ.fuzzyDegree u * Γ.fuzzyDegree v)) =
      ∑ u : V, ∑ v : V, if Γ.support.Adj u v then
        Γ.edgeMem u v / Real.sqrt (Γ.fuzzyDegree u * Γ.fuzzyDegree v) else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with h
    · rfl
    · rw [Γ.support_adj_iff, not_lt] at h
      have he : Γ.edgeMem u v = 0 := le_antisymm h (Γ.edgeMem_nonneg u v)
      simp [he]
  rw [hsum, double_sum_eq_two_mul_edgeWeightSum _
    (fun u v ↦ by rw [Γ.edgeMem_symm, mul_comm (Γ.fuzzyDegree u)])]
  ring

/-- Express `fuzzyNirmalaIndex` as an `symEdgeWeightSum` over the crisp support graph. -/
theorem fuzzyNirmalaIndex_eq_edgeWeightSum [DecidableRel Γ.support.Adj] :
    Γ.fuzzyNirmalaIndex = Γ.support.symEdgeWeightSum
      (fun u v ↦ Real.sqrt (Γ.fuzzyDegree u + Γ.fuzzyDegree v))
      (fun u v ↦ by rw [add_comm (Γ.fuzzyDegree u)]) := by
  rw [fuzzyNirmalaIndex_def]
  have hsum : (∑ u : V, ∑ v : V,
      if 0 < Γ.edgeMem u v then Real.sqrt (Γ.fuzzyDegree u + Γ.fuzzyDegree v) else 0) =
      ∑ u : V, ∑ v : V,
        if Γ.support.Adj u v then Real.sqrt (Γ.fuzzyDegree u + Γ.fuzzyDegree v) else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Γ.support_adj_iff]
  rw [hsum, double_sum_eq_two_mul_edgeWeightSum _ (fun u v ↦ by rw [add_comm (Γ.fuzzyDegree u)])]
  ring

end FiniteDefs

end FuzzyGraph

section ToFuzzyGraph
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The fuzzy degree of a vertex in `G.toFuzzyGraph p hp0 hp1` equals $p \cdot \deg_G(u)$. -/
@[simp, grind =]
theorem fuzzyDegree_toFuzzyGraph (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : V) :
    (G.toFuzzyGraph p hp0 hp1).fuzzyDegree u = p * (G.degree u : ℝ) := by
  rw [FuzzyGraph.fuzzyDegree_def, ← SimpleGraph.card_neighborFinset_eq_degree]
  simp only [toFuzzyGraph_edgeMem, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 3
  ext a
  simp

/-- The fuzzy size of `G.toFuzzyGraph p hp0 hp1` equals $p \cdot |E(G)|$. -/
@[simp, grind =]
theorem fuzzySize_toFuzzyGraph (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (G.toFuzzyGraph p hp0 hp1).fuzzySize = p * (#G.edgeFinset : ℝ) := by
  have hhand := (G.toFuzzyGraph p hp0 hp1).sum_fuzzyDegree_eq_two_mul_fuzzySize
  simp only [fuzzyDegree_toFuzzyGraph, ← Finset.mul_sum] at hhand
  have hcrisp : (∑ u : V, (G.degree u : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hcrisp] at hhand
  linarith

/-- Scaling bridge between the fuzzy Sombor index of a uniformly weighted simple graph and the
classical Sombor index: $\mathrm{SO}^\mu(G_p) = p^2 \, \mathrm{SO}(G)$. -/
theorem fuzzySomborIndex_toFuzzyGraph (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (G.toFuzzyGraph p hp0 hp1).fuzzySomborIndex = p ^ 2 * G.somborIndex := by
  rw [FuzzyGraph.fuzzySomborIndex_def, G.somborIndex_def, G.edgeDegreeSum_def]
  have hsum : (∑ u : V, ∑ v : V,
      (G.toFuzzyGraph p hp0 hp1).edgeMem u v *
        Real.sqrt ((G.toFuzzyGraph p hp0 hp1).fuzzyDegree u ^ 2 +
          (G.toFuzzyGraph p hp0 hp1).fuzzyDegree v ^ 2)) =
      ∑ u : V, ∑ v : V, if G.Adj u v then
        p ^ 2 * Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [toFuzzyGraph_edgeMem, fuzzyDegree_toFuzzyGraph]
    split_ifs with h
    · have hsq : (p * (G.degree u : ℝ)) ^ 2 + (p * (G.degree v : ℝ)) ^ 2 =
          p ^ 2 * ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) := by ring
      rw [hsq, Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp0]
      ring
    · simp
  rw [hsum, FuzzyGraph.double_sum_eq_two_mul_edgeWeightSum _
    (fun u v ↦ by rw [add_comm ((G.degree u : ℝ) ^ 2)])]
  rw [G.edgeWeightSum_mul_left]
  · ring
  · exact fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)]

end ToFuzzyGraph

end SimpleGraph
