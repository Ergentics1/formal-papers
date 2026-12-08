/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.Randic
public import Mathlib.Combinatorics.SimpleGraph.Star
public import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Parametric Degree-Based Topological Indices and the Hansen–Vukičević Ratio

Theory (under standard Lean axioms) of parametric additive degree-based topological indices
complementing `PaperLib.Combinatorics.TopologicalIndex.Randic`, classical irrational/rational
VDB specializations, Rada's exponential degree-sum index, three-part split vertex-partition
decompositions, and the Hansen–Vukičević Zagreb ratio comparison on finite simple graphs
`G : SimpleGraph V` (`[Fintype V] [DecidableRel G.Adj]`):

1. **Parametric, classical, and exponential VDB indices**: `SimpleGraph.generalSumConnectivityIndex`
   ($\chi_\alpha$), `SimpleGraph.generalInverseSumIndegIndex` ($S_\alpha$),
   `SimpleGraph.generalSomborIndex` ($SO_\alpha$), `SimpleGraph.agIndex` ($AG$),
   `SimpleGraph.isiIndex` ($ISI$), and `SimpleGraph.expDegreeSum` ($e^w$), with `_def`,
   `@[simp, grind =]` `_bot`, bridges to `degreeTopologicalIndex` and `edgeDegreeSum`, exact
   `α`-specializations (`α = 0, 1, 1/2, -1/2`), nonnegativity, strict positivity on nonempty edge
   sets (including `generalRandicIndex_pos` and `randicIndex_pos`), `Iso` invariance, regular/`⊤`
   formulas, AM–GM bounds, and disjoint-sum additivity.
2. **Three-part split vertex-partition decomposition**:
   `SimpleGraph.card_edgeFinset_of_splitThreePart`,
   `SimpleGraph.edgeDegreeSum_eq_of_splitThreePart`, and
   `SimpleGraph.degreeTopologicalIndex_eq_of_splitThreePart` on a pairwise-disjoint split
   `A ∪ B ∪ C = Finset.univ` (`A, B` cliques, `C` independent, `A` complete to `B` and `C`, no
   `B`–`C` edges), with vertex-degree formulas and `SimpleGraph.starGraph` evaluations.
3. **Hansen–Vukičević Zagreb ratio comparison**
   (Hansen & Vukičević, *Croat. Chem. Acta* **80** (2007), 165–168):
   `SimpleGraph.IsHansenVukicevic` guarding `0 < Fintype.card V` and `0 < G.edgeFinset.card` for
   `M_1(G) / |V| ≤ M_2(G) / |E|`, `SimpleGraph.IsRegular.isHansenVukicevic`,
   `SimpleGraph.isHansenVukicevic_starGraph` (giving connected non-regular witnesses on `Fin 3` and
   `pathGraph 3`), and the `Fin 3 ⊕ Fin 11` counterexample
   `SimpleGraph.not_isHansenVukicevic_top_fin_three_sum_starGraph` (`K_3 ⊕g K_{1, 10}`).

## Main declarations

- `SimpleGraph.generalSumConnectivityIndex`, `SimpleGraph.generalInverseSumIndegIndex`,
  `SimpleGraph.generalSomborIndex`, `SimpleGraph.agIndex`, `SimpleGraph.isiIndex`,
  `SimpleGraph.expDegreeSum`.
- `SimpleGraph.generalSumConnectivityIndex_zero`, `SimpleGraph.generalSumConnectivityIndex_one`,
  `SimpleGraph.generalInverseSumIndegIndex_zero`, `SimpleGraph.generalInverseSumIndegIndex_one`,
  `SimpleGraph.generalSomborIndex_zero`, `SimpleGraph.generalSomborIndex_one`,
  `SimpleGraph.generalSomborIndex_one_div_two`, `SimpleGraph.generalRandicIndex_pos`,
  `SimpleGraph.randicIndex_pos`.
- `SimpleGraph.card_edgeFinset_of_splitThreePart`,
  `SimpleGraph.edgeDegreeSum_eq_of_splitThreePart`,
  `SimpleGraph.degreeTopologicalIndex_eq_of_splitThreePart`,
  `SimpleGraph.card_edgeFinset_starGraph`, `SimpleGraph.edgeDegreeSum_starGraph`.
- `SimpleGraph.IsHansenVukicevic`, `SimpleGraph.isHansenVukicevic_iff_mul_le_mul`,
  `SimpleGraph.Iso.isHansenVukicevic_iff`, `SimpleGraph.IsRegular.isHansenVukicevic`,
  `SimpleGraph.isHansenVukicevic_starGraph`,
  `SimpleGraph.not_isHansenVukicevic_top_fin_three_sum_starGraph`,
  `SimpleGraph.exists_nonempty_edgeFinset_not_isHansenVukicevic`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

section ParametricHelpers

private lemma pos_cast_degree_of_adj {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) : 0 < (G.degree u : ℝ) := by
  have h1 : 1 ≤ G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩
  exact_mod_cast h1

private lemma two_mul_edgeWeightSum {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) :
    2 * G.symEdgeWeightSum w hw = ∑ u : V, ∑ v : V, if G.Adj u v then w u v else 0 := by
  classical
  let f : Sym2 V → ℝ := Sym2.lift ⟨w, hw⟩
  have hdouble :
      ∑ u : V, ∑ v : V, (if G.Adj u v then w u v else 0) = ∑ d : G.Dart, f d.edge := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    exact Finset.sum_bij (fun p hp ↦ (⟨p, (Finset.mem_filter.mp hp).2⟩ : G.Dart))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Dart.toProd h)
      (fun d _ ↦ ⟨d.toProd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩, rfl⟩) fun _ _ ↦ rfl
  have hfiber : ∑ d : G.Dart, f d.edge = 2 * G.symEdgeWeightSum w hw := by
    rw [edgeWeightSum_def, ← Finset.sum_fiberwise_of_maps_to (g := Dart.edge)
      (t := G.edgeFinset) (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Finset.sum_congr rfl (g := fun _ ↦ f e) (fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]),
      Finset.sum_const, G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he), nsmul_eq_mul,
      Nat.cast_ofNat]
  exact hfiber.symm.trans hdouble.symm

private lemma two_mul_choose_two_nat (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rcases Nat.even_mul_pred_self n with ⟨k, hk⟩; rw [Nat.choose_two_right, hk]; omega

end ParametricHelpers

/-! ### 1. Parametric, Classical, and Exponential Degree-Based Indices -/

section ParametricDefs
variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

/-- The **general sum-connectivity index** $\chi_\alpha(G) = \sum_{uv \in E(G)} (d_u + d_v)^\alpha$.
-/
noncomputable def generalSumConnectivityIndex (α : ℝ) : ℝ :=
  G.edgeDegreeSum (fun x y ↦ ((x : ℝ) + (y : ℝ)) ^ α) (fun _ _ ↦ by rw [add_comm])

theorem generalSumConnectivityIndex_def (α : ℝ) : G.generalSumConnectivityIndex α =
    G.edgeDegreeSum (fun x y ↦ ((x : ℝ) + (y : ℝ)) ^ α) (fun _ _ ↦ by rw [add_comm]) := rfl

/-- The **general inverse sum indeg index**
$S_\alpha(G) = \sum_{uv \in E(G)} (d_u d_v / (d_u + d_v))^\alpha$. -/
noncomputable def generalInverseSumIndegIndex (α : ℝ) : ℝ :=
  G.edgeDegreeSum (fun x y ↦ (((x : ℝ) * (y : ℝ)) / ((x : ℝ) + (y : ℝ))) ^ α)
    (fun _ _ ↦ by rw [mul_comm, add_comm])

theorem generalInverseSumIndegIndex_def (α : ℝ) : G.generalInverseSumIndegIndex α =
    G.edgeDegreeSum (fun x y ↦ (((x : ℝ) * (y : ℝ)) / ((x : ℝ) + (y : ℝ))) ^ α)
      (fun _ _ ↦ by rw [mul_comm, add_comm]) := rfl

/-- The **general Sombor index** $SO_\alpha(G) = \sum_{uv \in E(G)} (d_u^2 + d_v^2)^\alpha$. -/
noncomputable def generalSomborIndex (α : ℝ) : ℝ :=
  G.edgeDegreeSum (fun x y ↦ ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) ^ α)
    (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)])

theorem generalSomborIndex_def (α : ℝ) : G.generalSomborIndex α =
    G.edgeDegreeSum (fun x y ↦ ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) ^ α)
      (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)]) := rfl

/-- The **arithmetic-geometric ($AG$) index**
$AG(G) = \frac{1}{2}\sum_{u \sim v} \frac{d_u + d_v}{2\sqrt{d_u d_v}}$. -/
noncomputable def agIndex : ℝ := G.degreeTopologicalIndex agWeight

theorem agIndex_def : G.agIndex = G.degreeTopologicalIndex agWeight := rfl

/-- The **inverse sum indeg ($ISI$) index**
$ISI(G) = \frac{1}{2}\sum_{u \sim v} \frac{d_u d_v}{d_u + d_v}$. -/
noncomputable def isiIndex : ℝ := G.degreeTopologicalIndex isiWeight

theorem isiIndex_def : G.isiIndex = G.degreeTopologicalIndex isiWeight := rfl

/-- Rada's **exponential vertex-degree-based topological index**
$e^w(G) = \sum_{uv \in E(G)} \exp(w(d_u, d_v))$ for a symmetric degree kernel `w`. -/
noncomputable def expDegreeSum (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) : ℝ :=
  G.edgeDegreeSum (fun x y ↦ Real.exp (w x y)) (fun x y ↦ by rw [hw])

theorem expDegreeSum_def (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.expDegreeSum w hw =
      G.edgeDegreeSum (fun x y ↦ Real.exp (w x y)) (fun x y ↦ by rw [hw]) := rfl

theorem agIndex_eq_edgeDegreeSum : G.agIndex =
    G.edgeDegreeSum (fun x y ↦ agWeight (x : ℝ) (y : ℝ)) (fun _ _ ↦ agWeight_comm _ _) :=
  G.degreeTopologicalIndex_eq_edgeDegreeSum agWeight agWeight_comm

theorem isiIndex_eq_edgeDegreeSum : G.isiIndex =
    G.edgeDegreeSum (fun x y ↦ isiWeight (x : ℝ) (y : ℝ)) (fun _ _ ↦ isiWeight_comm _ _) :=
  G.degreeTopologicalIndex_eq_edgeDegreeSum isiWeight isiWeight_comm

theorem generalSumConnectivityIndex_eq_degreeTopologicalIndex (α : ℝ) :
    G.generalSumConnectivityIndex α = G.degreeTopologicalIndex (fun x y ↦ (x + y) ^ α) :=
  (G.degreeTopologicalIndex_eq_edgeDegreeSum (fun x y ↦ (x + y) ^ α)
    (fun _ _ ↦ by rw [add_comm])).symm

theorem generalInverseSumIndegIndex_eq_degreeTopologicalIndex (α : ℝ) :
    G.generalInverseSumIndegIndex α =
      G.degreeTopologicalIndex (fun x y ↦ ((x * y) / (x + y)) ^ α) :=
  (G.degreeTopologicalIndex_eq_edgeDegreeSum (fun x y ↦ ((x * y) / (x + y)) ^ α)
    (fun _ _ ↦ by rw [mul_comm, add_comm])).symm

theorem generalSomborIndex_eq_degreeTopologicalIndex (α : ℝ) :
    G.generalSomborIndex α = G.degreeTopologicalIndex (fun x y ↦ (x ^ 2 + y ^ 2) ^ α) :=
  (G.degreeTopologicalIndex_eq_edgeDegreeSum (fun x y ↦ (x ^ 2 + y ^ 2) ^ α)
    (fun _ _ ↦ by rw [add_comm (_ ^ 2)])).symm

@[simp] theorem generalSumConnectivityIndex_zero :
    G.generalSumConnectivityIndex 0 = (G.edgeFinset.card : ℝ) := by
  rw [generalSumConnectivityIndex_def, G.edgeDegreeSum_congr (w₂ := fun _ _ ↦ 1) _ (fun _ _ ↦ rfl)
    (fun _ _ _ ↦ Real.rpow_zero _), G.edgeDegreeSum_const, mul_one]

/-- At `α = 1`, `generalSumConnectivityIndex` recovers the first Zagreb index $M_1(G)$. -/
theorem generalSumConnectivityIndex_one :
    G.generalSumConnectivityIndex 1 = G.firstZagrebIndex :=
  G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ Real.rpow_one _

@[simp] theorem generalInverseSumIndegIndex_zero :
    G.generalInverseSumIndegIndex 0 = (G.edgeFinset.card : ℝ) := by
  rw [generalInverseSumIndegIndex_def, G.edgeDegreeSum_congr (w₂ := fun _ _ ↦ 1) _ (fun _ _ ↦ rfl)
    (fun _ _ _ ↦ Real.rpow_zero _), G.edgeDegreeSum_const, mul_one]

/-- At `α = 1`, `generalInverseSumIndegIndex` recovers the inverse sum indeg index $ISI(G)$. -/
theorem generalInverseSumIndegIndex_one : G.generalInverseSumIndegIndex 1 = G.isiIndex := by
  rw [generalInverseSumIndegIndex_def, G.isiIndex_eq_edgeDegreeSum]
  exact G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ (Real.rpow_one _).trans (isiWeight_def _ _).symm

@[simp] theorem generalSomborIndex_zero : G.generalSomborIndex 0 = (G.edgeFinset.card : ℝ) := by
  rw [generalSomborIndex_def, G.edgeDegreeSum_congr (w₂ := fun _ _ ↦ 1) _ (fun _ _ ↦ rfl)
    (fun _ _ _ ↦ Real.rpow_zero _), G.edgeDegreeSum_const, mul_one]

/-- At `α = 1`, `generalSomborIndex` recovers the forgotten topological index $F(G)$. -/
theorem generalSomborIndex_one : G.generalSomborIndex 1 = G.forgottenIndex :=
  G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ Real.rpow_one _

/-- At `α = 1 / 2`, `generalSomborIndex` recovers the classical Sombor index $SO(G)$. -/
theorem generalSomborIndex_one_div_two : G.generalSomborIndex (1 / 2) = G.somborIndex :=
  G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ (Real.sqrt_eq_rpow _).symm

/-- At `α = -1 / 2`, `generalSomborIndex` recovers the modified Sombor index. -/
theorem generalSomborIndex_neg_one_div_two :
    G.generalSomborIndex (-1 / 2) = G.degreeTopologicalIndex modifiedSomborWeight := by
  rw [generalSomborIndex_def,
    G.degreeTopologicalIndex_eq_edgeDegreeSum modifiedSomborWeight modifiedSomborWeight_comm]
  refine G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ ?_
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow, modifiedSomborWeight_def, one_div]

@[simp] theorem expDegreeSum_const (c : ℝ) :
    G.expDegreeSum (fun _ _ ↦ c) (fun _ _ ↦ rfl) = (G.edgeFinset.card : ℝ) * Real.exp c :=
  G.edgeDegreeSum_const (Real.exp c)

/-- Strict positivity of `SimpleGraph.generalRandicIndex` when `G.edgeFinset.Nonempty`. -/
theorem generalRandicIndex_pos (hne : G.edgeFinset.Nonempty) (α : ℝ) :
    0 < G.generalRandicIndex α := by
  rw [generalRandicIndex_def]
  refine G.edgeDegreeSum_pos _ hne fun _ _ h ↦ ?_
  rw [Nat.cast_mul]
  exact Real.rpow_pos_of_pos (mul_pos (G.pos_cast_degree_of_adj h)
    (G.pos_cast_degree_of_adj h.symm)) α

/-- Strict positivity of `SimpleGraph.randicIndex` when `G.edgeFinset.Nonempty`. -/
theorem randicIndex_pos (hne : G.edgeFinset.Nonempty) : 0 < G.randicIndex :=
  G.randicIndex_def.symm ▸ G.generalRandicIndex_pos hne _

theorem generalSumConnectivityIndex_nonneg (α : ℝ) : 0 ≤ G.generalSumConnectivityIndex α :=
  G.edgeDegreeSum_nonneg _ fun _ _ _ ↦ Real.rpow_nonneg (by positivity) α

/-- Strict positivity of `SimpleGraph.generalSumConnectivityIndex` when `G.edgeFinset.Nonempty`. -/
theorem generalSumConnectivityIndex_pos (hne : G.edgeFinset.Nonempty) (α : ℝ) :
    0 < G.generalSumConnectivityIndex α :=
  G.edgeDegreeSum_pos _ hne fun _ _ h ↦
    Real.rpow_pos_of_pos (add_pos (G.pos_cast_degree_of_adj h) (G.pos_cast_degree_of_adj h.symm)) α

theorem generalInverseSumIndegIndex_nonneg (α : ℝ) : 0 ≤ G.generalInverseSumIndegIndex α :=
  G.edgeDegreeSum_nonneg _ fun _ _ _ ↦ Real.rpow_nonneg (by positivity) α

/-- Strict positivity of `SimpleGraph.generalInverseSumIndegIndex` when `G.edgeFinset.Nonempty`. -/
theorem generalInverseSumIndegIndex_pos (hne : G.edgeFinset.Nonempty) (α : ℝ) :
    0 < G.generalInverseSumIndegIndex α :=
  G.edgeDegreeSum_pos _ hne fun _ _ h ↦
    let hu := G.pos_cast_degree_of_adj h; let hv := G.pos_cast_degree_of_adj h.symm
    Real.rpow_pos_of_pos (div_pos (mul_pos hu hv) (add_pos hu hv)) α

theorem generalSomborIndex_nonneg (α : ℝ) : 0 ≤ G.generalSomborIndex α :=
  G.edgeDegreeSum_nonneg _ fun _ _ _ ↦ Real.rpow_nonneg (by positivity) α

/-- Strict positivity of `SimpleGraph.generalSomborIndex` when `G.edgeFinset.Nonempty`. -/
theorem generalSomborIndex_pos (hne : G.edgeFinset.Nonempty) (α : ℝ) :
    0 < G.generalSomborIndex α :=
  G.edgeDegreeSum_pos _ hne fun _ _ h ↦
    let hu := G.pos_cast_degree_of_adj h; let hv := G.pos_cast_degree_of_adj h.symm
    Real.rpow_pos_of_pos (add_pos (sq_pos_of_pos hu) (sq_pos_of_pos hv)) α

/-- AM–GM lower bound `#G.edgeFinset ≤ G.agIndex` for every finite simple graph `G`. -/
theorem card_edgeFinset_le_agIndex : (G.edgeFinset.card : ℝ) ≤ G.agIndex := by
  rw [G.agIndex_eq_edgeDegreeSum]
  simpa using G.card_mul_le_edgeDegreeSum (w := fun x y ↦ agWeight (x : ℝ) (y : ℝ)) (c := 1)
    (fun _ _ ↦ agWeight_comm _ _) fun _ _ h ↦
      one_le_agWeight (G.pos_cast_degree_of_adj h) (G.pos_cast_degree_of_adj h.symm)

theorem agIndex_nonneg : 0 ≤ G.agIndex := (Nat.cast_nonneg _).trans G.card_edgeFinset_le_agIndex

theorem agIndex_pos (hne : G.edgeFinset.Nonempty) : 0 < G.agIndex :=
  (Nat.cast_pos.mpr (Finset.card_pos.mpr hne)).trans_le G.card_edgeFinset_le_agIndex

theorem isiIndex_nonneg : 0 ≤ G.isiIndex :=
  G.generalInverseSumIndegIndex_one ▸ G.generalInverseSumIndegIndex_nonneg 1

theorem isiIndex_pos (hne : G.edgeFinset.Nonempty) : 0 < G.isiIndex :=
  G.generalInverseSumIndegIndex_one ▸ G.generalInverseSumIndegIndex_pos hne 1

/-- AM–GM upper bound `G.isiIndex ≤ G.firstZagrebIndex / 4`. -/
theorem isiIndex_le_quarter_firstZagrebIndex : G.isiIndex ≤ G.firstZagrebIndex / 4 := by
  rw [G.isiIndex_eq_edgeDegreeSum, firstZagrebIndex_def, div_eq_inv_mul,
    ← G.edgeDegreeSum_mul_left (4 : ℝ)⁻¹]
  refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun _ _ h ↦ ?_
  have hle := isiWeight_le_quarter_firstZagreb (G.pos_cast_degree_of_adj h)
    (G.pos_cast_degree_of_adj h.symm)
  rw [firstZagrebWeight_def] at hle; linarith

theorem expDegreeSum_nonneg (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    0 ≤ G.expDegreeSum w hw := G.edgeDegreeSum_nonneg _ fun _ _ _ ↦ (Real.exp_pos _).le

theorem expDegreeSum_pos (hne : G.edgeFinset.Nonempty) (w : ℕ → ℕ → ℝ)
    (hw : ∀ x y, w x y = w y x) : 0 < G.expDegreeSum w hw :=
  G.edgeDegreeSum_pos _ hne fun _ _ _ ↦ Real.exp_pos _

end ParametricDefs

section ParametricSpecial
variable {V W : Type*} [Fintype V]

@[simp, grind =] theorem generalSumConnectivityIndex_bot (α : ℝ) :
    (⊥ : SimpleGraph V).generalSumConnectivityIndex α = 0 := edgeDegreeSum_bot _ _

@[simp, grind =] theorem generalInverseSumIndegIndex_bot (α : ℝ) :
    (⊥ : SimpleGraph V).generalInverseSumIndegIndex α = 0 := edgeDegreeSum_bot _ _

@[simp, grind =] theorem generalSomborIndex_bot (α : ℝ) :
    (⊥ : SimpleGraph V).generalSomborIndex α = 0 := edgeDegreeSum_bot _ _

@[simp, grind =] theorem agIndex_bot : (⊥ : SimpleGraph V).agIndex = 0 := by
  rw [agIndex_eq_edgeDegreeSum, edgeDegreeSum_bot]

@[simp, grind =] theorem isiIndex_bot : (⊥ : SimpleGraph V).isiIndex = 0 := by
  rw [isiIndex_eq_edgeDegreeSum, edgeDegreeSum_bot]

@[simp, grind =] theorem expDegreeSum_bot (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (⊥ : SimpleGraph V).expDegreeSum w hw = 0 := edgeDegreeSum_bot _ _

section RegularAndTop
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem IsRegularOfDegree.generalSumConnectivityIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d)
    (α : ℝ) :
    G.generalSumConnectivityIndex α = (G.edgeFinset.card : ℝ) * (2 * (d : ℝ)) ^ α := by
  rw [generalSumConnectivityIndex_def, h.edgeDegreeSum_eq, two_mul]

theorem IsRegularOfDegree.generalInverseSumIndegIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d)
    (α : ℝ) :
    G.generalInverseSumIndegIndex α = (G.edgeFinset.card : ℝ) * ((d : ℝ) / 2) ^ α := by
  have hd : ((d : ℝ) * (d : ℝ)) / ((d : ℝ) + (d : ℝ)) = (d : ℝ) / 2 :=
    (isiWeight_def (d : ℝ) (d : ℝ)).symm.trans (isiWeight_self (d : ℝ))
  rw [generalInverseSumIndegIndex_def, h.edgeDegreeSum_eq, hd]

theorem IsRegularOfDegree.generalSomborIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) (α : ℝ) :
    G.generalSomborIndex α = (G.edgeFinset.card : ℝ) * (2 * (d : ℝ) ^ 2) ^ α := by
  rw [generalSomborIndex_def, h.edgeDegreeSum_eq, two_mul]

/-- On any `d`-regular graph (including `d = 0`), $AG(G) = |E(G)|$. -/
theorem IsRegularOfDegree.agIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.agIndex = (G.edgeFinset.card : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hempty : G.edgeFinset = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      induction e using Sym2.ind with | _ u _ =>
        have hpos := G.pos_cast_degree_of_adj (G.mem_edgeFinset.mp he)
        rw [h u] at hpos; norm_num at hpos
    rw [G.agIndex_eq_edgeDegreeSum, h.edgeDegreeSum_eq, hempty]; simp
  · rw [G.agIndex_eq_edgeDegreeSum, h.edgeDegreeSum_eq, agWeight_self (Nat.cast_pos.mpr hd),
      mul_one]

theorem IsRegular.agIndex_eq (h : G.IsRegular) : G.agIndex = (G.edgeFinset.card : ℝ) :=
  let ⟨_, hd⟩ := h; hd.agIndex_eq

theorem IsRegularOfDegree.isiIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.isiIndex = (G.edgeFinset.card : ℝ) * ((d : ℝ) / 2) := by
  rw [G.isiIndex_eq_edgeDegreeSum, h.edgeDegreeSum_eq, isiWeight_self]

theorem IsRegularOfDegree.expDegreeSum_eq {d : ℕ} (h : G.IsRegularOfDegree d) (w : ℕ → ℕ → ℝ)
    (hw : ∀ x y, w x y = w y x) :
    G.expDegreeSum w hw = (G.edgeFinset.card : ℝ) * Real.exp (w d d) := h.edgeDegreeSum_eq _ _

theorem generalSumConnectivityIndex_top [DecidableEq V] (α : ℝ) :
    (⊤ : SimpleGraph V).generalSumConnectivityIndex α =
      (((Fintype.card V).choose 2 : ℕ) : ℝ) * (2 * ((Fintype.card V - 1 : ℕ) : ℝ)) ^ α := by
  rw [IsRegularOfDegree.top.generalSumConnectivityIndex_eq, card_edgeFinset_top_eq_card_choose_two]

theorem generalInverseSumIndegIndex_top [DecidableEq V] (α : ℝ) :
    (⊤ : SimpleGraph V).generalInverseSumIndegIndex α =
      (((Fintype.card V).choose 2 : ℕ) : ℝ) * (((Fintype.card V - 1 : ℕ) : ℝ) / 2) ^ α := by
  rw [IsRegularOfDegree.top.generalInverseSumIndegIndex_eq, card_edgeFinset_top_eq_card_choose_two]

theorem generalSomborIndex_top [DecidableEq V] (α : ℝ) :
    (⊤ : SimpleGraph V).generalSomborIndex α =
      (((Fintype.card V).choose 2 : ℕ) : ℝ) * (2 * ((Fintype.card V - 1 : ℕ) : ℝ) ^ 2) ^ α := by
  rw [IsRegularOfDegree.top.generalSomborIndex_eq, card_edgeFinset_top_eq_card_choose_two]

theorem agIndex_top [DecidableEq V] :
    (⊤ : SimpleGraph V).agIndex = (((Fintype.card V).choose 2 : ℕ) : ℝ) := by
  rw [IsRegularOfDegree.top.agIndex_eq, card_edgeFinset_top_eq_card_choose_two]

theorem isiIndex_top [DecidableEq V] : (⊤ : SimpleGraph V).isiIndex =
    (((Fintype.card V).choose 2 : ℕ) : ℝ) * (((Fintype.card V - 1 : ℕ) : ℝ) / 2) := by
  rw [IsRegularOfDegree.top.isiIndex_eq, card_edgeFinset_top_eq_card_choose_two]

theorem expDegreeSum_top [DecidableEq V] (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (⊤ : SimpleGraph V).expDegreeSum w hw =
      (((Fintype.card V).choose 2 : ℕ) : ℝ) *
        Real.exp (w (Fintype.card V - 1) (Fintype.card V - 1)) := by
  rw [IsRegularOfDegree.top.expDegreeSum_eq, card_edgeFinset_top_eq_card_choose_two]

end RegularAndTop

section Iso
variable [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem Iso.generalSumConnectivityIndex_eq (e : G ≃g H) (α : ℝ) :
    G.generalSumConnectivityIndex α = H.generalSumConnectivityIndex α := e.edgeDegreeSum_eq _ _

theorem Iso.generalInverseSumIndegIndex_eq (e : G ≃g H) (α : ℝ) :
    G.generalInverseSumIndegIndex α = H.generalInverseSumIndegIndex α := e.edgeDegreeSum_eq _ _

theorem Iso.generalSomborIndex_eq (e : G ≃g H) (α : ℝ) :
    G.generalSomborIndex α = H.generalSomborIndex α := e.edgeDegreeSum_eq _ _

theorem Iso.agIndex_eq (e : G ≃g H) : G.agIndex = H.agIndex := by
  rw [G.agIndex_eq_edgeDegreeSum, H.agIndex_eq_edgeDegreeSum]; exact e.edgeDegreeSum_eq _ _

theorem Iso.isiIndex_eq (e : G ≃g H) : G.isiIndex = H.isiIndex := by
  rw [G.isiIndex_eq_edgeDegreeSum, H.isiIndex_eq_edgeDegreeSum]; exact e.edgeDegreeSum_eq _ _

theorem Iso.expDegreeSum_eq (e : G ≃g H) (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.expDegreeSum w hw = H.expDegreeSum w hw := e.edgeDegreeSum_eq _ _

end Iso

section DisjointSum
variable [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
  [DecidableRel G.Adj] [DecidableRel H.Adj]

private lemma sum_deg_inl (u : V) : (G ⊕g H).degree (.inl u) = G.degree u := by
  have hnb : (G ⊕g H).neighborFinset (.inl u) = (G.neighborFinset u).disjSum ∅ := by
    ext (v | w) <;> simp
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_disjSum, Finset.card_empty, add_zero,
    card_neighborFinset_eq_degree]

private lemma sum_deg_inr (w : W) : (G ⊕g H).degree (.inr w) = H.degree w := by
  have hnb : (G ⊕g H).neighborFinset (.inr w) = (∅ : Finset V).disjSum (H.neighborFinset w) := by
    ext (v | w') <;> simp
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_disjSum, Finset.card_empty, zero_add,
    card_neighborFinset_eq_degree]

/-- Every additive degree-based index `edgeDegreeSum` is additive over disjoint graph sums `⊕g`. -/
theorem edgeDegreeSum_sum (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (G ⊕g H).edgeDegreeSum w hw = G.edgeDegreeSum w hw + H.edgeDegreeSum w hw := by
  have hGH := (G ⊕g H).two_mul_edgeWeightSum
    (fun u v ↦ w ((G ⊕g H).degree u) ((G ⊕g H).degree v)) (fun _ _ ↦ hw _ _)
  have hG := G.two_mul_edgeWeightSum (fun u v ↦ w (G.degree u) (G.degree v)) (fun _ _ ↦ hw _ _)
  have hH := H.two_mul_edgeWeightSum (fun u v ↦ w (H.degree u) (H.degree v)) (fun _ _ ↦ hw _ _)
  rw [← edgeDegreeSum_def] at hGH hG hH; rw [Fintype.sum_sum_type] at hGH
  simp only [Fintype.sum_sum_type, sum_adj_inl, sum_adj_inr, sum_deg_inl, sum_deg_inr] at hGH
  have hlr : ∀ u : V, ∑ v : W, (if (G ⊕g H).Adj (.inl u) (.inr v) then
      w (G.degree u) (H.degree v) else 0) = 0 := fun _ ↦ by simp
  have hrl : ∀ u : W, ∑ v : V, (if (G ⊕g H).Adj (.inr u) (.inl v) then
      w (H.degree u) (G.degree v) else 0) = 0 := fun _ ↦ by simp
  simp only [hlr, hrl, add_zero, zero_add] at hGH; linarith

theorem firstZagrebIndex_sum :
    (G ⊕g H).firstZagrebIndex = G.firstZagrebIndex + H.firstZagrebIndex :=
  edgeDegreeSum_sum G H _ _

theorem secondZagrebIndex_sum :
    (G ⊕g H).secondZagrebIndex = G.secondZagrebIndex + H.secondZagrebIndex :=
  edgeDegreeSum_sum G H _ _

end DisjointSum
end ParametricSpecial

/-! ### 2. Three-Part Split Vertex-Partition Formula -/

section BlockHelpers
variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma sum_clique_block {S : Finset V} (hS : G.IsClique (S : Set V))
    {f : V → V → ℝ} {c : ℝ} (hf : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → f u v = c) :
    ∑ u ∈ S, ∑ v ∈ S, (if G.Adj u v then f u v else 0) = 2 * ((#S).choose 2 : ℝ) * c := by
  classical
  have hrow : ∀ u ∈ S, ∑ v ∈ S, (if G.Adj u v then f u v else 0) = ((#S - 1 : ℕ) : ℝ) * c := by
    intro u hu
    have heq : ∑ v ∈ S, (if G.Adj u v then f u v else 0) =
        ∑ v ∈ S, if v ∈ S.erase u then c else 0 := Finset.sum_congr rfl fun v hv ↦ by
      rcases eq_or_ne v u with rfl | hne
      · simp
      · simp [Finset.mem_erase, hne, hv, hS hu hv hne.symm, hf u hu v hv hne.symm]
    rw [heq, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.erase_subset u S), Finset.sum_const,
      Finset.card_erase_of_mem hu, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  have hch : (2 : ℝ) * ((#S).choose 2 : ℝ) = (#S : ℝ) * ((#S - 1 : ℕ) : ℝ) := by
    exact_mod_cast two_mul_choose_two_nat #S
  rw [hch]

private lemma sum_complete_block {S T : Finset V} (hAdj : ∀ u ∈ S, ∀ v ∈ T, G.Adj u v)
    {f : V → V → ℝ} {c : ℝ} (hf : ∀ u ∈ S, ∀ v ∈ T, f u v = c) :
    ∑ u ∈ S, ∑ v ∈ T, (if G.Adj u v then f u v else 0) = (#S : ℝ) * (#T : ℝ) * c := by
  have hrow : ∀ u ∈ S, ∑ v ∈ T, (if G.Adj u v then f u v else 0) = (#T : ℝ) * c := fun u hu ↦ by
    rw [Finset.sum_congr rfl (g := fun _ ↦ c) fun v hv ↦ by
      simp [hAdj u hu v hv, hf u hu v hv], Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma sum_empty_block {S T : Finset V} (hNotAdj : ∀ u ∈ S, ∀ v ∈ T, ¬ G.Adj u v)
    (f : V → V → ℝ) : ∑ u ∈ S, ∑ v ∈ T, (if G.Adj u v then f u v else 0) = 0 :=
  Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ by simp [hNotAdj u hu v hv]

private lemma sum_indep_block {C : Finset V} (hC : G.IsIndepSet (C : Set V)) (f : V → V → ℝ) :
    ∑ u ∈ C, ∑ v ∈ C, (if G.Adj u v then f u v else 0) = 0 :=
  Finset.sum_eq_zero fun _ hu ↦ Finset.sum_eq_zero fun _ hv ↦
    ite_eq_right_iff.mpr fun hadj ↦ absurd hadj (hC hu hv (G.ne_of_adj hadj))

end BlockHelpers

section SplitThreePart
variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

private lemma edgeWeightSum_splitThreePart_aux {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (huniv : A ∪ B ∪ C = Finset.univ)
    (hA : G.IsClique (A : Set V)) (hB : G.IsClique (B : Set V)) (hC : G.IsIndepSet (C : Set V))
    (hAdjAB : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v) (hAdjAC : ∀ u ∈ A, ∀ v ∈ C, G.Adj u v)
    (hNotAdjBC : ∀ u ∈ B, ∀ v ∈ C, ¬ G.Adj u v)
    {f : V → V → ℝ} (hf : ∀ u v, f u v = f v u) {cAA cAB cBB cAC : ℝ}
    (hfAA : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → f u v = cAA) (hfAB : ∀ u ∈ A, ∀ v ∈ B, f u v = cAB)
    (hfBB : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → f u v = cBB) (hfAC : ∀ u ∈ A, ∀ v ∈ C, f u v = cAC) :
    G.symEdgeWeightSum f hf = ((#A).choose 2 : ℝ) * cAA + (#A : ℝ) * (#B : ℝ) * cAB +
      ((#B).choose 2 : ℝ) * cBB + (#C : ℝ) * (#A : ℝ) * cAC := by
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hdouble := G.two_mul_edgeWeightSum f hf
  change 2 * G.symEdgeWeightSum f hf =
    ∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, if G.Adj u v then f u v else 0 at hdouble
  rw [← huniv] at hdouble
  simp only [Finset.sum_union hABC, Finset.sum_union hAB, Finset.sum_add_distrib] at hdouble
  rw [G.sum_clique_block hA hfAA, G.sum_complete_block hAdjAB hfAB,
    G.sum_complete_block hAdjAC hfAC,
    G.sum_complete_block (fun u hu v hv ↦ (hAdjAB v hv u hu).symm)
      (fun u hu v hv ↦ (hf u v).trans (hfAB v hv u hu)),
    G.sum_clique_block hB hfBB, G.sum_empty_block hNotAdjBC f,
    G.sum_complete_block (fun u hu v hv ↦ (hAdjAC v hv u hu).symm)
      (fun u hu v hv ↦ (hf u v).trans (hfAC v hv u hu)),
    G.sum_empty_block (fun u hu v hv h ↦ hNotAdjBC v hv u hu h.symm) f,
    G.sum_indep_block hC f] at hdouble; linarith

/-- **Edge-cardinality formula on a three-part split partition**:
`#G.edgeFinset = (#A).choose 2 + #A * #B + (#B).choose 2 + #C * #A`. -/
theorem card_edgeFinset_of_splitThreePart {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (huniv : A ∪ B ∪ C = Finset.univ)
    (hA : G.IsClique (A : Set V)) (hB : G.IsClique (B : Set V)) (hC : G.IsIndepSet (C : Set V))
    (hAdjAB : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v) (hAdjAC : ∀ u ∈ A, ∀ v ∈ C, G.Adj u v)
    (hNotAdjBC : ∀ u ∈ B, ∀ v ∈ C, ¬ G.Adj u v) :
    #G.edgeFinset = (#A).choose 2 + #A * #B + (#B).choose 2 + #C * #A := by
  have h1 := G.edgeWeightSum_splitThreePart_aux hAB hAC hBC huniv hA hB hC hAdjAB hAdjAC
    hNotAdjBC (f := fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
    (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
  rw [G.edgeWeightSum_const 1, mul_one] at h1
  exact_mod_cast (by push_cast; linarith :
    (#G.edgeFinset : ℝ) = (((#A).choose 2 + #A * #B + (#B).choose 2 + #C * #A : ℕ) : ℝ))

/-- In a three-part split `(A, B, C)`, every `u ∈ A` has degree `#A - 1 + #B + #C`. -/
theorem degree_eq_of_mem_left_splitThreePart {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (huniv : A ∪ B ∪ C = Finset.univ) (hA : G.IsClique (A : Set V))
    (hAdjAB : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v) (hAdjAC : ∀ u ∈ A, ∀ v ∈ C, G.Adj u v)
    {u : V} (hu : u ∈ A) : G.degree u = #A - 1 + #B + #C := by
  have hnb : G.neighborFinset u = (A.erase u ∪ B) ∪ C := by
    ext v; have hv_univ : v ∈ A ∪ B ∪ C := huniv ▸ Finset.mem_univ v
    simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_erase] at hv_univ ⊢
    refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
    · rcases hv_univ with (hvA | hvB) | hvC
      · exact Or.inl (Or.inl ⟨(G.ne_of_adj hadj).symm, hvA⟩)
      · exact Or.inl (Or.inr hvB)
      · exact Or.inr hvC
    · rcases h with (⟨hne, hvA⟩ | hvB) | hvC
      · exact hA hu hvA hne.symm
      · exact hAdjAB u hu v hvB
      · exact hAdjAC u hu v hvC
  have hd2 : Disjoint (A.erase u ∪ B) C := Finset.disjoint_union_left.mpr
    ⟨Disjoint.mono_left (Finset.erase_subset u A) hAC, hBC⟩
  rw [← G.card_neighborFinset_eq_degree, hnb, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint (Disjoint.mono_left (Finset.erase_subset u A) hAB),
    Finset.card_erase_of_mem hu]

/-- In a three-part split `(A, B, C)`, every `u ∈ B` has degree `#A + (#B - 1)`. -/
theorem degree_eq_of_mem_mid_splitThreePart {A B C : Finset V}
    (hAB : Disjoint A B) (huniv : A ∪ B ∪ C = Finset.univ) (hB : G.IsClique (B : Set V))
    (hAdjAB : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v) (hNotAdjBC : ∀ u ∈ B, ∀ v ∈ C, ¬ G.Adj u v)
    {u : V} (hu : u ∈ B) : G.degree u = #A + (#B - 1) := by
  have hnb : G.neighborFinset u = A ∪ B.erase u := by
    ext v; have hv_univ : v ∈ A ∪ B ∪ C := huniv ▸ Finset.mem_univ v
    simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_erase] at hv_univ ⊢
    refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
    · rcases hv_univ with (hvA | hvB) | hvC
      · exact Or.inl hvA
      · exact Or.inr ⟨(G.ne_of_adj hadj).symm, hvB⟩
      · exact absurd hadj (hNotAdjBC u hu v hvC)
    · rcases h with hvA | ⟨hne, hvB⟩
      · exact (hAdjAB v hvA u hu).symm
      · exact hB hu hvB hne.symm
  rw [← G.card_neighborFinset_eq_degree, hnb,
    Finset.card_union_of_disjoint (Disjoint.mono_right (Finset.erase_subset u B) hAB),
    Finset.card_erase_of_mem hu]

/-- In a three-part split `(A, B, C)`, every `u ∈ C` has degree `#A`. -/
theorem degree_eq_of_mem_right_splitThreePart {A B C : Finset V}
    (huniv : A ∪ B ∪ C = Finset.univ) (hC : G.IsIndepSet (C : Set V))
    (hAdjAC : ∀ u ∈ A, ∀ v ∈ C, G.Adj u v) (hNotAdjBC : ∀ u ∈ B, ∀ v ∈ C, ¬ G.Adj u v)
    {u : V} (hu : u ∈ C) : G.degree u = #A := by
  have hnb : G.neighborFinset u = A := by
    ext v; have hv_univ : v ∈ A ∪ B ∪ C := huniv ▸ Finset.mem_univ v
    simp only [mem_neighborFinset, Finset.mem_union] at hv_univ ⊢
    refine ⟨fun hadj ↦ ?_, fun hvA ↦ (hAdjAC v hvA u hu).symm⟩
    rcases hv_univ with (hvA | hvB) | hvC
    · exact hvA
    · exact absurd hadj.symm (hNotAdjBC v hvB u hu)
    · exact absurd hadj (hC hu hvC (G.ne_of_adj hadj))
  rw [← G.card_neighborFinset_eq_degree, hnb]

/-- **Degree-constant three-part split formula for `SimpleGraph.edgeDegreeSum`**. -/
theorem edgeDegreeSum_eq_of_splitThreePart (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x)
    {A B C : Finset V} {dA dB dC : ℕ}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (huniv : A ∪ B ∪ C = Finset.univ)
    (hA : G.IsClique (A : Set V)) (hB : G.IsClique (B : Set V)) (hC : G.IsIndepSet (C : Set V))
    (hAdjAB : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v) (hAdjAC : ∀ u ∈ A, ∀ v ∈ C, G.Adj u v)
    (hNotAdjBC : ∀ u ∈ B, ∀ v ∈ C, ¬ G.Adj u v)
    (hdA : ∀ u ∈ A, G.degree u = dA) (hdB : ∀ u ∈ B, G.degree u = dB)
    (hdC : ∀ u ∈ C, G.degree u = dC) :
    G.edgeDegreeSum w hw = ((#A).choose 2 : ℝ) * w dA dA + (#A : ℝ) * (#B : ℝ) * w dA dB +
      ((#B).choose 2 : ℝ) * w dB dB + (#C : ℝ) * (#A : ℝ) * w dA dC := by
  rw [edgeDegreeSum_def]
  exact G.edgeWeightSum_splitThreePart_aux hAB hAC hBC huniv hA hB hC hAdjAB hAdjAC hNotAdjBC _
    (fun u hu v hv _ ↦ by rw [hdA u hu, hdA v hv]) (fun u hu v hv ↦ by rw [hdA u hu, hdB v hv])
    (fun u hu v hv _ ↦ by rw [hdB u hu, hdB v hv]) (fun u hu v hv ↦ by rw [hdA u hu, hdC v hv])

/-- **Degree-constant three-part split formula for `SimpleGraph.degreeTopologicalIndex`**. -/
theorem degreeTopologicalIndex_eq_of_splitThreePart (φ : ℝ → ℝ → ℝ) (hφ : ∀ x y, φ x y = φ y x)
    {A B C : Finset V} {dA dB dC : ℕ}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (huniv : A ∪ B ∪ C = Finset.univ)
    (hA : G.IsClique (A : Set V)) (hB : G.IsClique (B : Set V)) (hC : G.IsIndepSet (C : Set V))
    (hAdjAB : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v) (hAdjAC : ∀ u ∈ A, ∀ v ∈ C, G.Adj u v)
    (hNotAdjBC : ∀ u ∈ B, ∀ v ∈ C, ¬ G.Adj u v)
    (hdA : ∀ u ∈ A, G.degree u = dA) (hdB : ∀ u ∈ B, G.degree u = dB)
    (hdC : ∀ u ∈ C, G.degree u = dC) :
    G.degreeTopologicalIndex φ = ((#A).choose 2 : ℝ) * φ dA dA + (#A : ℝ) * (#B : ℝ) * φ dA dB +
      ((#B).choose 2 : ℝ) * φ dB dB + (#C : ℝ) * (#A : ℝ) * φ dA dC := by
  rw [G.degreeTopologicalIndex_eq_edgeDegreeSum φ hφ]
  exact G.edgeDegreeSum_eq_of_splitThreePart (fun x y ↦ φ (x : ℝ) (y : ℝ)) (fun _ _ ↦ hφ _ _)
    hAB hAC hBC huniv hA hB hC hAdjAB hAdjAC hNotAdjBC hdA hdB hdC

private lemma starGraph_split_props (r : V) :
    ({r} : Finset V) ∪ ∅ ∪ Finset.univ.erase r = Finset.univ ∧
      (starGraph r).IsClique (({r} : Finset V) : Set V) ∧
      (starGraph r).IsClique ((∅ : Finset V) : Set V) ∧
      (starGraph r).IsIndepSet ((Finset.univ.erase r : Finset V) : Set V) ∧
      ∀ u ∈ ({r} : Finset V), ∀ v ∈ Finset.univ.erase r, (starGraph r).Adj u v := by
  refine ⟨by ext v; by_cases hv : v = r <;> simp [hv], by simp, by simp, fun u hu v hv _ hadj ↦ ?_,
    fun u hu v hv ↦ ?_⟩
  · have := (Finset.mem_erase.mp hu).1; have := (Finset.mem_erase.mp hv).1
    rcases (starGraph_adj.mp hadj).2 with rfl | rfl <;> contradiction
  · rw [Finset.mem_singleton.mp hu]; exact starGraph_center_adj (Finset.mem_erase.mp hv).1.symm

/-- The star graph `starGraph r` on `V` has `Fintype.card V - 1` edges. -/
theorem card_edgeFinset_starGraph (r : V) :
    #(starGraph r).edgeFinset = Fintype.card V - 1 := by
  obtain ⟨huniv, hclA, hclB, hind, hadj⟩ := starGraph_split_props r
  simpa [Finset.card_erase_of_mem (Finset.mem_univ r)] using
    (starGraph r).card_edgeFinset_of_splitThreePart (Finset.disjoint_empty_right _)
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase r _))
      (Finset.disjoint_empty_left _) huniv hclA hclB hind
      (fun _ _ _ hv ↦ absurd hv (Finset.notMem_empty _)) hadj
      (fun _ hu ↦ absurd hu (Finset.notMem_empty _))

/-- Exact formula for `edgeDegreeSum` on `SimpleGraph.starGraph r`. -/
theorem edgeDegreeSum_starGraph (r : V) (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (starGraph r).edgeDegreeSum w hw =
      ((Fintype.card V - 1 : ℕ) : ℝ) * w (Fintype.card V - 1) 1 := by
  obtain ⟨huniv, hclA, hclB, hind, hadj⟩ := starGraph_split_props r
  simpa [Finset.card_erase_of_mem (Finset.mem_univ r)] using
    (starGraph r).edgeDegreeSum_eq_of_splitThreePart w hw (dA := Fintype.card V - 1) (dB := 0)
      (dC := 1) (Finset.disjoint_empty_right _)
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase r _))
      (Finset.disjoint_empty_left _) huniv hclA hclB hind
      (fun _ _ _ hv ↦ absurd hv (Finset.notMem_empty _)) hadj
      (fun _ hu ↦ absurd hu (Finset.notMem_empty _))
      (fun u hu ↦ by rw [Finset.mem_singleton.mp hu, degree_starGraph_center])
      (fun _ hu ↦ absurd hu (Finset.notMem_empty _))
      (fun _ hu ↦ degree_starGraph_of_ne_center (Finset.mem_erase.mp hu).1)

/-- First Zagreb index of the star graph `starGraph r` on `V`. -/
theorem firstZagrebIndex_starGraph (r : V) : (starGraph r).firstZagrebIndex =
    ((Fintype.card V - 1 : ℕ) : ℝ) * (((Fintype.card V - 1 : ℕ) : ℝ) + 1) := by
  simpa [firstZagrebIndex_def] using
    edgeDegreeSum_starGraph r (fun x y ↦ (x : ℝ) + (y : ℝ)) (fun _ _ ↦ add_comm _ _)

/-- Second Zagreb index of the star graph `starGraph r` on `V`. -/
theorem secondZagrebIndex_starGraph (r : V) :
    (starGraph r).secondZagrebIndex = ((Fintype.card V - 1 : ℕ) : ℝ) ^ 2 := by
  rw [secondZagrebIndex_def,
    edgeDegreeSum_starGraph r (fun x y ↦ (x : ℝ) * (y : ℝ)) (fun _ _ ↦ mul_comm _ _)]; ring

end SplitThreePart

/-! ### 3. Hansen–Vukičević Zagreb Ratio Comparison -/

section HansenVukicevic
variable {V W : Type*}

/-- A finite simple graph `G` satisfies the **Hansen–Vukičević Zagreb ratio inequality**
(Hansen & Vukičević, *Croat. Chem. Acta* **80** (2007), 165–168) if `0 < |V(G)|`, `0 < |E(G)|`,
and $M_1(G) / |V(G)| \le M_2(G) / |E(G)|$. Both denominators are explicitly guarded against
division-by-zero totalization. -/
def IsHansenVukicevic (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  0 < Fintype.card V ∧ 0 < G.edgeFinset.card ∧
    G.firstZagrebIndex / (Fintype.card V : ℝ) ≤ G.secondZagrebIndex / (G.edgeFinset.card : ℝ)

theorem isHansenVukicevic_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.IsHansenVukicevic ↔ 0 < Fintype.card V ∧ 0 < G.edgeFinset.card ∧
      G.firstZagrebIndex / (Fintype.card V : ℝ) ≤
        G.secondZagrebIndex / (G.edgeFinset.card : ℝ) := Iff.rfl

@[simp, grind =] theorem isHansenVukicevic_iff (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] : G.IsHansenVukicevic ↔ 0 < Fintype.card V ∧ 0 < G.edgeFinset.card ∧
      G.firstZagrebIndex / (Fintype.card V : ℝ) ≤
        G.secondZagrebIndex / (G.edgeFinset.card : ℝ) := Iff.rfl

/-- Division-free cross-multiplied characterization of `SimpleGraph.IsHansenVukicevic`. -/
theorem isHansenVukicevic_iff_mul_le_mul (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.IsHansenVukicevic ↔ 0 < Fintype.card V ∧ 0 < G.edgeFinset.card ∧
      G.firstZagrebIndex * (G.edgeFinset.card : ℝ) ≤
        G.secondZagrebIndex * (Fintype.card V : ℝ) := by
  rw [isHansenVukicevic_def]
  exact ⟨fun ⟨hv, he, h⟩ ↦ ⟨hv, he, (div_le_div_iff₀ (Nat.cast_pos.mpr hv)
    (Nat.cast_pos.mpr he)).mp h⟩, fun ⟨hv, he, h⟩ ↦ ⟨hv, he,
    (div_le_div_iff₀ (Nat.cast_pos.mpr hv) (Nat.cast_pos.mpr he)).mpr h⟩⟩

/-- No edgeless graph satisfies `SimpleGraph.IsHansenVukicevic`. -/
theorem not_isHansenVukicevic_bot [Fintype V] : ¬ (⊥ : SimpleGraph V).IsHansenVukicevic :=
  by simp [isHansenVukicevic_def]

/-- Graph isomorphisms preserve `SimpleGraph.IsHansenVukicevic`. -/
theorem Iso.isHansenVukicevic_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.IsHansenVukicevic ↔ H.IsHansenVukicevic := by
  have hcardE : G.edgeFinset.card = H.edgeFinset.card := by
    exact_mod_cast (G.generalRandicIndex_zero.symm.trans (e.generalRandicIndex_eq 0)).trans
      H.generalRandicIndex_zero
  simp only [isHansenVukicevic_def, Fintype.card_congr e.toEquiv, hcardE, e.firstZagrebIndex_eq,
    e.secondZagrebIndex_eq]

/-- On any nonempty `d`-regular graph, `M_1(G) / |V(G)| = d^2`. -/
theorem IsRegularOfDegree.firstZagrebIndex_div_card_eq [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.firstZagrebIndex / (Fintype.card V : ℝ) = (d : ℝ) ^ 2 := by
  rw [G.firstZagrebIndex_eq_sum_degree_sq, Finset.sum_congr rfl fun u _ ↦ by rw [h u],
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- On any `d`-regular graph with nonempty edge set, `M_2(G) / |E(G)| = d^2`. -/
theorem IsRegularOfDegree.secondZagrebIndex_div_card_edgeFinset_eq [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (h : G.IsRegularOfDegree d)
    (hne : G.edgeFinset.Nonempty) :
    G.secondZagrebIndex / (G.edgeFinset.card : ℝ) = (d : ℝ) ^ 2 :=
  h.secondZagrebIndex_eq.symm ▸
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne')

/-- Every `d`-regular finite simple graph with nonempty edge set satisfies
`SimpleGraph.IsHansenVukicevic`. -/
theorem IsRegularOfDegree.isHansenVukicevic [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (h : G.IsRegularOfDegree d) (hne : G.edgeFinset.Nonempty) :
    G.IsHansenVukicevic := by
  obtain ⟨e, he⟩ := hne
  have : Nonempty V := by induction e using Sym2.ind with | _ u _ => exact ⟨u⟩
  exact ⟨Fintype.card_pos, Finset.card_pos.mpr ⟨e, he⟩,
    by rw [h.firstZagrebIndex_div_card_eq, h.secondZagrebIndex_div_card_edgeFinset_eq ⟨e, he⟩]⟩

/-- Every regular finite simple graph with nonempty edge set satisfies
`SimpleGraph.IsHansenVukicevic` (with exact equality $M_1 / |V| = M_2 / |E| = d^2$). -/
theorem IsRegular.isHansenVukicevic [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsRegular) (hne : G.edgeFinset.Nonempty) : G.IsHansenVukicevic :=
  let ⟨_, hd⟩ := h; hd.isHansenVukicevic hne

/-- Every nontrivial complete graph satisfies `SimpleGraph.IsHansenVukicevic`. -/
theorem isHansenVukicevic_top [Fintype V] [DecidableEq V] [Nontrivial V] :
    (⊤ : SimpleGraph V).IsHansenVukicevic :=
  let ⟨u, v, huv⟩ := exists_pair_ne V
  isRegular_top.isHansenVukicevic ⟨s(u, v), (⊤ : SimpleGraph V).mem_edgeFinset.mpr huv⟩

/-- Ratio `M_1(starGraph r) / |V| = |V| - 1` on a nontrivial finite vertex type. -/
theorem firstZagrebIndex_div_card_starGraph [Fintype V] [DecidableEq V] [Nontrivial V] (r : V) :
    (starGraph r).firstZagrebIndex / (Fintype.card V : ℝ) = ((Fintype.card V - 1 : ℕ) : ℝ) := by
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hsub1 : ((Fintype.card V - 1 : ℕ) : ℝ) + 1 = (Fintype.card V : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card V)
  rw [firstZagrebIndex_starGraph, hsub1, mul_div_cancel_right₀ _ (by positivity)]

/-- Ratio `M_2(starGraph r) / |E| = |V| - 1` on a nontrivial finite vertex type. -/
theorem secondZagrebIndex_div_card_edgeFinset_starGraph [Fintype V] [DecidableEq V]
    [Nontrivial V] (r : V) :
    (starGraph r).secondZagrebIndex / ((starGraph r).edgeFinset.card : ℝ) =
      ((Fintype.card V - 1 : ℕ) : ℝ) := by
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  rw [secondZagrebIndex_starGraph, card_edgeFinset_starGraph, sq,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]

/-- Every star graph `starGraph r` on a nontrivial finite vertex type (`|V| ≥ 2`) satisfies
`SimpleGraph.IsHansenVukicevic` (with equality $M_1 / |V| = M_2 / |E| = |V| - 1$). -/
theorem isHansenVukicevic_starGraph [Fintype V] [DecidableEq V] [Nontrivial V] (r : V) :
    (starGraph r).IsHansenVukicevic := by
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  refine ⟨by omega, by rw [card_edgeFinset_starGraph]; omega, ?_⟩
  rw [firstZagrebIndex_div_card_starGraph, secondZagrebIndex_div_card_edgeFinset_starGraph]

/-- No star graph on `3` or more vertices is regular. -/
theorem not_isRegular_starGraph_of_three_le [Fintype V] [DecidableEq V]
    (hcard : 3 ≤ Fintype.card V) (r : V) : ¬ (starGraph r).IsRegular := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, hvr⟩ := exists_ne r; rintro ⟨d, hd⟩
  have hdr := hd r; have hdv := hd v
  rw [degree_starGraph_center] at hdr; rw [degree_starGraph_of_ne_center hvr] at hdv; omega

/-- Concrete connected non-regular positive witness on `Fin 3` (`starGraph (0 : Fin 3)`). -/
theorem not_isRegular_and_isHansenVukicevic_starGraph_fin_three :
    (starGraph (0 : Fin 3)).Connected ∧ ¬ (starGraph (0 : Fin 3)).IsRegular ∧
      (starGraph (0 : Fin 3)).IsHansenVukicevic :=
  ⟨connected_starGraph 0, not_isRegular_starGraph_of_three_le (by decide) 0,
    isHansenVukicevic_starGraph 0⟩

/-- Concrete connected non-regular positive witness: `pathGraph 3` ($P_3$) satisfies
`SimpleGraph.IsHansenVukicevic` while not being regular. -/
theorem isHansenVukicevic_pathGraph_three :
    ¬ (pathGraph 3).IsRegular ∧ (pathGraph 3).IsHansenVukicevic :=
  let e : pathGraph 3 ≃g starGraph (1 : Fin 3) :=
    { toEquiv := Equiv.refl (Fin 3), map_rel_iff' := by decide }
  ⟨fun h ↦ not_isRegular_starGraph_of_three_le (by decide) 1 (e.isRegular_iff.mp h),
    e.isHansenVukicevic_iff.mpr (isHansenVukicevic_starGraph 1)⟩

/-- **Hansen–Vukičević counterexample** (`K_3 ⊕g K_{1, 10}` on `Fin 3 ⊕ Fin 11`):
`|V| = 14 > 0`, `|E| = 13 > 0`, $M_1 = 122$, $M_2 = 112$, so $112 / 13 < 122 / 14$. -/
theorem not_isHansenVukicevic_top_fin_three_sum_starGraph :
    let G := (⊤ : SimpleGraph (Fin 3)) ⊕g starGraph (0 : Fin 11)
    Fintype.card (Fin 3 ⊕ Fin 11) = 14 ∧ G.edgeFinset.card = 13 ∧
      G.firstZagrebIndex = 122 ∧ G.secondZagrebIndex = 112 ∧ ¬ G.IsHansenVukicevic := by
  dsimp only
  let K3 := (⊤ : SimpleGraph (Fin 3)); let S10 := starGraph (0 : Fin 11)
  have hcardV : Fintype.card (Fin 3 ⊕ Fin 11) = 14 := by decide
  have hcardE : (K3 ⊕g S10).edgeFinset.card = 13 := by
    have hr : ((K3 ⊕g S10).edgeFinset.card : ℝ) =
        (K3.edgeFinset.card : ℝ) + (S10.edgeFinset.card : ℝ) := by
      simpa using edgeDegreeSum_sum K3 S10 (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
    have hK3E : K3.edgeFinset.card = 3 := by rw [card_edgeFinset_top_eq_card_choose_two]; decide
    have hS10E : S10.edgeFinset.card = 10 := by rw [card_edgeFinset_starGraph]; decide
    rw [hK3E, hS10E] at hr
    exact_mod_cast (by norm_num at hr; exact hr : ((K3 ⊕g S10).edgeFinset.card : ℝ) = (13 : ℕ))
  have hM1 : (K3 ⊕g S10).firstZagrebIndex = 122 := by
    rw [firstZagrebIndex_sum, firstZagrebIndex_top_fin_three, firstZagrebIndex_starGraph]; norm_num
  have hM2 : (K3 ⊕g S10).secondZagrebIndex = 112 := by
    rw [secondZagrebIndex_sum, secondZagrebIndex_top_fin_three, secondZagrebIndex_starGraph]
    norm_num
  refine ⟨hcardV, hcardE, hM1, hM2, ?_⟩
  rw [isHansenVukicevic_iff_mul_le_mul, hcardV, hcardE, hM1, hM2]; norm_num

/-- Existential negative witness: `SimpleGraph.IsHansenVukicevic` does not hold for all finite
simple graphs with nonempty edge set. -/
theorem exists_nonempty_edgeFinset_not_isHansenVukicevic :
    ∃ G : SimpleGraph (Fin 3 ⊕ Fin 11), ∀ [DecidableRel G.Adj],
      G.edgeFinset.Nonempty ∧ ¬ G.IsHansenVukicevic := by
  let G : SimpleGraph (Fin 3 ⊕ Fin 11) := (⊤ : SimpleGraph (Fin 3)) ⊕g starGraph (0 : Fin 11)
  let d₀ : DecidableRel G.Adj := inferInstance
  refine ⟨G, ?_⟩
  intro hDec
  obtain rfl : hDec = d₀ := Subsingleton.elim _ _
  obtain ⟨_, hE, _, _, hnot⟩ := not_isHansenVukicevic_top_fin_three_sum_starGraph
  exact ⟨Finset.card_pos.mp (hE.symm ▸ Nat.zero_lt_succ 12), hnot⟩

end HansenVukicevic

end SimpleGraph
