module

public import PaperLib.Combinatorics.ErdosHajnal.KleitmanWinston
public import PaperLib.Combinatorics.SmallUnitDistance.PlanarObstruction
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.PrimeCounting
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Extremal Number and Kleitman–Winston Enumeration of Four-Cycle-Free Graphs

This module develops the classical extremal and enumerative theory of $C_4$-free simple graphs
under standard Lean axioms on canonical Mathlib `SimpleGraph` carriers:

1. **$C_4 \simeq_g K_{2, 2}$ and common-neighbor characterization**: explicit graph isomorphism
   between `cycleGraph 4` and `completeBipartiteGraph (Fin 2) (Fin 2)`, giving the equivalence
   between $C_4$-freeness and the condition that every pair of distinct vertices has at most one
   common neighbor.
2. **Exact extremal asymptotics $\mathrm{ex}(n, C_4) = (\frac{1}{2} + o(1)) n^{3/2}$**:
   - Reiman's upper bound $\mathrm{ex}(n, C_4) \le \frac{n}{4}(1 + \sqrt{4n - 3})$ via
     `SimpleGraph.extremalNumber_completeBipartiteGraph_two_le_reiman`.
   - The Erdős–Rényi polarity graph on the $p^2 + p + 1$ points of $\mathrm{PG}(2, \mathbb{F}_p)$
     for prime $p$, proved $C_4$-free with at least $p(p^2 + p + 1) / 2$ edges.
   - Prime-gap bridging from the Prime Ideal Theorem over $\mathbb{Q}$
     (`TauCeti.primeCount_univ_isEquivalent_div_log`), establishing
     $\mathrm{ex}(n, C_4) / n^{3/2} \to 1/2$.
3. **Kleitman–Winston enumeration bound for $C_4$-free graphs**:
   defining `SimpleGraph.c4FreeSubgraphs G` and proving
   $\log_2 |\mathcal{I}_{C_4}(K_n)| \le c_0 n^{3/2}$ for an explicit constant $c_0 > 0$ via
   minimum-degree peeling and `SimpleGraph.kleitman_winston_container_bound` on the distance-$2$
   graph.

## Main declarations

- `SimpleGraph.cycleGraphFourIsoCompleteBipartiteTwoTwo`
- `SimpleGraph.free_cycleGraph_four_iff_free_completeBipartiteGraph_two_two`
- `SimpleGraph.free_cycleGraph_four_iff_card_commonNeighbors_le_one`
- `SimpleGraph.free_cycleGraph_four_iff_ncard_commonNeighbors_le_one`
- `SimpleGraph.card_edgeFinset_le_reiman_of_free_cycleGraph_four`
- `SimpleGraph.extremalNumber_cycleGraph_four_le_reiman`
- `SimpleGraph.extremalNumber_cycleGraph_four_le_half_rpow_add`
- `SimpleGraph.erdosRenyiPolarityGraph`, `SimpleGraph.erdosRenyiPolarityGraph_def`
- `SimpleGraph.free_cycleGraph_four_erdosRenyiPolarityGraph`
- `SimpleGraph.card_edgeFinset_erdosRenyiPolarityGraph_ge`
- `SimpleGraph.extremalNumber_cycleGraph_four_ge_of_prime`
- `SimpleGraph.tendsto_extremalNumber_cycleGraph_four_div_rpow`
- `SimpleGraph.c4FreeSubgraphs`, `SimpleGraph.c4FreeSubgraphs_def`,
  `SimpleGraph.mem_c4FreeSubgraphs_iff`, `SimpleGraph.card_c4FreeSubgraphs_pos`,
  `SimpleGraph.card_c4FreeSubgraphs_mono`, `SimpleGraph.Iso.card_c4FreeSubgraphs_eq`
- `SimpleGraph.exists_logb_card_c4FreeSubgraphs_top_le`
- Concrete witnesses: `SimpleGraph.free_cycleGraph_four_erdosRenyiPolarityGraph_two`,
  `SimpleGraph.seven_le_card_edgeFinset_erdosRenyiPolarityGraph_two`,
  `SimpleGraph.card_c4FreeSubgraphs_bot_fin_two`,
  `SimpleGraph.card_c4FreeSubgraphs_top_fin_four_lt`.
-/

public section

open Filter Finset
open scoped Topology

namespace SimpleGraph

/-! ### 1. $C_4 \simeq_g K_{2, 2}$ and Common-Neighbor Characterization -/

section CycleFourIso

private def cycleFourToK22Equiv : Fin 4 ≃ Fin 2 ⊕ Fin 2 where
  toFun | 0 => .inl 0 | 1 => .inr 0 | 2 => .inl 1 | 3 => .inr 1
  invFun | .inl 0 => 0 | .inr 0 => 1 | .inl 1 => 2 | .inr 1 => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv | .inl 0 => rfl | .inl 1 => rfl | .inr 0 => rfl | .inr 1 => rfl

/-- Explicit graph isomorphism $C_4 \simeq_g K_{2, 2}$ sending even vertices of `cycleGraph 4` to
the left part and odd vertices to the right part of `completeBipartiteGraph (Fin 2) (Fin 2)`. -/
def cycleGraphFourIsoCompleteBipartiteTwoTwo :
    cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toEquiv := cycleFourToK22Equiv
  map_rel_iff' {a b} := by
    fin_cases a <;> fin_cases b <;>
      rw [completeBipartiteGraph_adj, cycleGraph_adj] <;> decide

/-- A simple graph is $C_4$-free if and only if it is $K_{2, 2}$-free. -/
theorem free_cycleGraph_four_iff_free_completeBipartiteGraph_two_two {V : Type*}
    {G : SimpleGraph V} :
    (cycleGraph 4).Free G ↔ (completeBipartiteGraph (Fin 2) (Fin 2)).Free G :=
  free_congr cycleGraphFourIsoCompleteBipartiteTwoTwo Iso.refl

/-- Common-neighbor characterization of $C_4$-freeness via `neighborFinset`: `G` is $C_4$-free
iff every two distinct vertices have at most one common neighbor. -/
theorem free_cycleGraph_four_iff_card_commonNeighbors_le_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    (cycleGraph 4).Free G ↔
      ∀ ⦃u v : V⦄, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 := by
  rw [free_cycleGraph_four_iff_free_completeBipartiteGraph_two_two,
    completeBipartiteGraph_two_free_iff (by norm_num : 1 ≤ 2)]

/-- Decidability-free common-neighbor characterization of $C_4$-freeness via
`Set.ncard (G.commonNeighbors u v) ≤ 1`. -/
theorem free_cycleGraph_four_iff_ncard_commonNeighbors_le_one {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    (cycleGraph 4).Free G ↔ ∀ ⦃u v : V⦄, u ≠ v → (G.commonNeighbors u v).ncard ≤ 1 := by
  rw [free_cycleGraph_four_iff_free_completeBipartiteGraph_two_two,
    completeBipartiteGraph_two_free_iff_ncard_commonNeighbors (by norm_num : 1 ≤ 2)]

/-- Reiman's upper bound on the edge count of any nonempty finite $C_4$-free simple graph:
`|E(G)| ≤ |V| / 4 * (1 + √(4|V| - 3))`. -/
theorem card_edgeFinset_le_reiman_of_free_cycleGraph_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    (hfree : (cycleGraph 4).Free G) :
    (G.edgeFinset.card : ℝ) ≤
      (Fintype.card V : ℝ) / 4 * (1 + Real.sqrt (4 * (Fintype.card V : ℝ) - 3)) := by
  have hk22 := free_cycleGraph_four_iff_free_completeBipartiteGraph_two_two.mp hfree
  have hreiman := card_edgeFinset_le_reiman_of_k2t_free (t := 2) (by norm_num) hn hk22
  have hrad : 1 + 4 * (((2 : ℕ) : ℝ) - 1) * ((Fintype.card V : ℝ) - 1) =
      4 * (Fintype.card V : ℝ) - 3 := by norm_num; ring
  rwa [hrad] at hreiman

/-- Reiman's upper bound on `ex(n, C_4)` for `n ≥ 1`:
`ex(n, C_4) ≤ (n / 4) * (1 + √(4n - 3))`. -/
theorem extremalNumber_cycleGraph_four_le_reiman {n : ℕ} (hn : 1 ≤ n) :
    (extremalNumber n (cycleGraph 4) : ℝ) ≤
      (n : ℝ) / 4 * (1 + Real.sqrt (4 * (n : ℝ) - 3)) := by
  rw [extremalNumber_congr_right cycleGraphFourIsoCompleteBipartiteTwoTwo]
  have hreiman := extremalNumber_completeBipartiteGraph_two_le_reiman (t := 2) (by norm_num) hn
  have hrad : 1 + 4 * (((2 : ℕ) : ℝ) - 1) * ((n : ℝ) - 1) = 4 * (n : ℝ) - 3 := by norm_num; ring
  rwa [hrad] at hreiman

/-- Asymptotic upper bound `ex(n, C_4) ≤ (1 / 2) * n ^ (3 / 2) + n / 2` for all `n : ℕ`. -/
theorem extremalNumber_cycleGraph_four_le_half_rpow_add (n : ℕ) :
    (extremalNumber n (cycleGraph 4) : ℝ) ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) + (n : ℝ) / 2 := by
  rcases n with _ | n'
  · have h0 : extremalNumber 0 (cycleGraph 4) = 0 := by
      refine Nat.eq_zero_of_le_zero ?_
      rw [← Fintype.card_fin 0, extremalNumber_le_iff]
      intro G _ _
      have hle := G.card_edgeFinset_le_card_choose_two
      simp only [Fintype.card_fin, Nat.choose_zero_succ] at hle
      exact hle
    simp [h0]
  · set m : ℕ := n' + 1
    have hreiman := extremalNumber_cycleGraph_four_le_reiman (Nat.succ_pos n')
    have hsqrt : Real.sqrt (4 * (m : ℝ) - 3) ≤ 2 * Real.sqrt (m : ℝ) := by
      calc Real.sqrt (4 * (m : ℝ) - 3)
          ≤ Real.sqrt (4 * (m : ℝ)) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt (m : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
    have hrpow : (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by positivity), Real.rpow_one]
    have hmul : (m : ℝ) / 4 * (1 + Real.sqrt (4 * (m : ℝ) - 3)) ≤
        (m : ℝ) / 4 * (1 + 2 * Real.sqrt (m : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

end CycleFourIso

/-! ### 2. Erdős–Rényi Polarity Graph over $\mathbb{F}_p$ and $\mathrm{ex}(n, C_4)$ -/

section ErdosRenyiPolarity

/-- Normalized homogeneous coordinate triple in $\mathbb{F}_p^3$ for a point of the projective
plane model `Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)`. -/
@[expose] def projCoord {p : ℕ} :
    Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p) → ZMod p × ZMod p × ZMod p
  | .inl () => (0, 0, 1)
  | .inr (.inl x) => (0, 1, x)
  | .inr (.inr (x, y)) => (1, x, y)

/-- Standard dot product on $\mathbb{F}_p^3$. -/
@[expose] def projDot {p : ℕ} (a b : ZMod p × ZMod p × ZMod p) : ZMod p :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

private lemma projDot_comm {p : ℕ} (a b : ZMod p × ZMod p × ZMod p) :
    projDot a b = projDot b a := by simp only [projDot, mul_comm]

private lemma projCoord_ne_zero {p : ℕ} [Fact p.Prime]
    (x : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)) : projCoord x ≠ (0, 0, 0) := by
  rcases x with ⟨⟩ | y | ⟨a, b⟩ <;> simp [projCoord]

private lemma projCoord_eq_of_smul {p : ℕ} [Fact p.Prime]
    {x y : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)} {c : ZMod p} (hc : c ≠ 0)
    (h0 : (projCoord x).1 = c * (projCoord y).1)
    (h1 : (projCoord x).2.1 = c * (projCoord y).2.1)
    (h2 : (projCoord x).2.2 = c * (projCoord y).2.2) : x = y := by
  rcases x with ⟨⟩ | x1 | ⟨x1, x2⟩ <;> rcases y with ⟨⟩ | y1 | ⟨y1, y2⟩ <;>
    simp only [projCoord, mul_zero, mul_one] at h0 h1 h2
  · rfl
  · exact absurd h1.symm hc
  · exact absurd h0.symm hc
  · exact absurd h1 one_ne_zero
  · rw [← h1, one_mul] at h2; exact congrArg (Sum.inr ∘ Sum.inl) h2
  · exact absurd h0.symm hc
  · exact absurd h0 one_ne_zero
  · exact absurd h0 one_ne_zero
  · rw [← h0, one_mul] at h1 h2; exact congrArg (Sum.inr ∘ Sum.inr) (Prod.ext h1 h2)

private lemma exists_smul_of_minors_zero {K : Type*} [Field K] {a₀ a₁ a₂ b₀ b₁ b₂ : K}
    (ha : (a₀, a₁, a₂) ≠ (0, 0, 0)) (hb : (b₀, b₁, b₂) ≠ (0, 0, 0))
    (m01 : a₀ * b₁ = a₁ * b₀) (m02 : a₀ * b₂ = a₂ * b₀) (m12 : a₁ * b₂ = a₂ * b₁) :
    ∃ c : K, c ≠ 0 ∧ a₀ = c * b₀ ∧ a₁ = c * b₁ ∧ a₂ = c * b₂ := by
  by_cases hb0 : b₀ ≠ 0
  · refine ⟨a₀ / b₀, ?_, (div_mul_cancel₀ _ hb0).symm,
      by field_simp [hb0]; linear_combination -m01,
      by field_simp [hb0]; linear_combination -m02⟩
    intro hc0
    have ha0 : a₀ = 0 := by
      have := congrArg (· * b₀) hc0; rwa [div_mul_cancel₀ _ hb0, zero_mul] at this
    have ha1 : a₁ = 0 := (mul_eq_zero.mp (by linear_combination -m01 + b₁ * ha0)).resolve_right hb0
    have ha2 : a₂ = 0 := (mul_eq_zero.mp (by linear_combination -m02 + b₂ * ha0)).resolve_right hb0
    exact ha (by simp [ha0, ha1, ha2])
  · push Not at hb0
    by_cases hb1 : b₁ ≠ 0
    · have ha0 : a₀ = 0 :=
        (mul_eq_zero.mp (by linear_combination m01 + a₁ * hb0)).resolve_right hb1
      refine ⟨a₁ / b₁, ?_, by rw [hb0, mul_zero, ha0], (div_mul_cancel₀ _ hb1).symm,
        by field_simp [hb1]; linear_combination -m12⟩
      intro hc0
      have ha1 : a₁ = 0 := by
        have := congrArg (· * b₁) hc0; rwa [div_mul_cancel₀ _ hb1, zero_mul] at this
      have ha2 : a₂ = 0 :=
        (mul_eq_zero.mp (by linear_combination -m12 + b₂ * ha1)).resolve_right hb1
      exact ha (by simp [ha0, ha1, ha2])
    · push Not at hb1
      have hb2 : b₂ ≠ 0 := fun h ↦ hb (by simp [hb0, hb1, h])
      have ha0 : a₀ = 0 :=
        (mul_eq_zero.mp (by linear_combination m02 + a₂ * hb0)).resolve_right hb2
      have ha1 : a₁ = 0 :=
        (mul_eq_zero.mp (by linear_combination m12 + a₂ * hb1)).resolve_right hb2
      refine ⟨a₂ / b₂, ?_, by rw [hb0, mul_zero, ha0], by rw [hb1, mul_zero, ha1],
        (div_mul_cancel₀ _ hb2).symm⟩
      intro hc0
      have ha2 : a₂ = 0 := by
        have := congrArg (· * b₂) hc0; rwa [div_mul_cancel₀ _ hb2, zero_mul] at this
      exact ha (by simp [ha0, ha1, ha2])

/-- The **Erdős–Rényi polarity graph** over $\mathbb{Z}/p\mathbb{Z}$ (primarily used for prime $p$):
its vertex set is the canonical model `Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)` of
$\mathrm{PG}(2, \mathbb{F}_p)$, and two distinct points are adjacent iff their coordinate vectors
are orthogonal under `projDot`. -/
@[expose] def erdosRenyiPolarityGraph (p : ℕ) :
    SimpleGraph (Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)) where
  Adj u v := u ≠ v ∧ projDot (projCoord u) (projCoord v) = 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [projDot_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `SimpleGraph.erdosRenyiPolarityGraph`. -/
theorem erdosRenyiPolarityGraph_def (p : ℕ) :
    erdosRenyiPolarityGraph p =
      { Adj := fun u v ↦ u ≠ v ∧ projDot (projCoord u) (projCoord v) = 0
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [projDot_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization in `SimpleGraph.erdosRenyiPolarityGraph`. -/
@[simp, grind =]
theorem erdosRenyiPolarityGraph_adj {p : ℕ}
    {u v : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)} :
    (erdosRenyiPolarityGraph p).Adj u v ↔
      u ≠ v ∧ projDot (projCoord u) (projCoord v) = 0 := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.erdosRenyiPolarityGraph`. -/
instance instDecidableRelErdosRenyiPolarityGraphAdj (p : ℕ) :
    DecidableRel (erdosRenyiPolarityGraph p).Adj := fun u v ↦ by
  rw [erdosRenyiPolarityGraph_adj]; infer_instance

private lemma card_vertex_erdosRenyiPolarityGraph (p : ℕ) [Fact p.Prime] :
    Fintype.card (Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)) = p ^ 2 + p + 1 := by
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, ZMod.card]; ring

private lemma cross_prod_unique {p : ℕ} [Fact p.Prime]
    {u v w₁ w₂ : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)} (huv : u ≠ v)
    (hu1 : projDot (projCoord u) (projCoord w₁) = 0)
    (hv1 : projDot (projCoord v) (projCoord w₁) = 0)
    (hu2 : projDot (projCoord u) (projCoord w₂) = 0)
    (hv2 : projDot (projCoord v) (projCoord w₂) = 0) : w₁ = w₂ := by
  rcases hcu : projCoord u with ⟨a₀, a₁, a₂⟩
  rcases hcv : projCoord v with ⟨b₀, b₁, b₂⟩
  rcases hcw1 : projCoord w₁ with ⟨x₀, x₁, x₂⟩
  rcases hcw2 : projCoord w₂ with ⟨y₀, y₁, y₂⟩
  rw [hcu, hcw1, projDot] at hu1; rw [hcv, hcw1, projDot] at hv1
  rw [hcu, hcw2, projDot] at hu2; rw [hcv, hcw2, projDot] at hv2
  set d₀ := a₁ * b₂ - a₂ * b₁; set d₁ := a₂ * b₀ - a₀ * b₂; set d₂ := a₀ * b₁ - a₁ * b₀
  have hd_ne : (d₀, d₁, d₂) ≠ (0, 0, 0) := by
    intro hd0; simp only [Prod.mk.injEq] at hd0
    obtain ⟨c, hc, h0, h1, h2⟩ := exists_smul_of_minors_zero
      (hcu ▸ projCoord_ne_zero u) (hcv ▸ projCoord_ne_zero v)
      (sub_eq_zero.mp hd0.2.2) (by linear_combination -hd0.2.1) (sub_eq_zero.mp hd0.1)
    exact huv (projCoord_eq_of_smul hc (by rw [hcu, hcv]; exact h0)
      (by rw [hcu, hcv]; exact h1) (by rw [hcu, hcv]; exact h2))
  obtain ⟨c₁, hc₁, hx0, hx1, hx2⟩ := exists_smul_of_minors_zero
    (hcw1 ▸ projCoord_ne_zero w₁) hd_ne
    (by dsimp only [d₀, d₁]; linear_combination -b₂ * hu1 + a₂ * hv1)
    (by dsimp only [d₀, d₂]; linear_combination b₁ * hu1 - a₁ * hv1)
    (by dsimp only [d₁, d₂]; linear_combination -b₀ * hu1 + a₀ * hv1)
  obtain ⟨c₂, hc₂, hy0, hy1, hy2⟩ := exists_smul_of_minors_zero
    (hcw2 ▸ projCoord_ne_zero w₂) hd_ne
    (by dsimp only [d₀, d₁]; linear_combination -b₂ * hu2 + a₂ * hv2)
    (by dsimp only [d₀, d₂]; linear_combination b₁ * hu2 - a₁ * hv2)
    (by dsimp only [d₁, d₂]; linear_combination -b₀ * hu2 + a₀ * hv2)
  refine projCoord_eq_of_smul (div_ne_zero hc₁ hc₂) ?_ ?_ ?_
  · rw [hcw1, hcw2]; change x₀ = (c₁ / c₂) * y₀; rw [hx0, hy0]; field_simp [hc₂]
  · rw [hcw1, hcw2]; change x₁ = (c₁ / c₂) * y₁; rw [hx1, hy1]; field_simp [hc₂]
  · rw [hcw1, hcw2]; change x₂ = (c₁ / c₂) * y₂; rw [hx2, hy2]; field_simp [hc₂]

/-- The Erdős–Rényi polarity graph `erdosRenyiPolarityGraph p` is $C_4$-free for every prime `p`. -/
theorem free_cycleGraph_four_erdosRenyiPolarityGraph (p : ℕ) [Fact p.Prime] :
    (cycleGraph 4).Free (erdosRenyiPolarityGraph p) := by
  rw [free_cycleGraph_four_iff_card_commonNeighbors_le_one]
  intro u v huv
  rw [Finset.card_le_one]
  intro w₁ hw₁ w₂ hw₂
  simp only [Finset.mem_inter, mem_neighborFinset, erdosRenyiPolarityGraph_adj] at hw₁ hw₂
  exact cross_prod_unique huv hw₁.1.2 hw₁.2.2 hw₂.1.2 hw₂.2.2

/-- Counting the $p + 1$ points of $\mathrm{PG}(2, \mathbb{F}_p)$ orthogonal to `u` via the
bijection between nonzero vectors of the 2-plane `u^⊥` and `(ZMod p)ˣ × PG(u^⊥)`:
the map `(c, v) ↦ c • projCoord v` injects `Units (ZMod p) × {v | u · v = 0}` onto the
`p ^ 2 - 1` nonzero solutions of `a₀ z₀ + a₁ z₁ + a₂ z₂ = 0` in `(ZMod p)³`. -/
private lemma card_orth_erdosRenyiPolarityGraph (p : ℕ) [Fact p.Prime]
    (u : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)) :
    (Finset.univ.filter fun v ↦ projDot (projCoord u) (projCoord v) = 0).card = p + 1 := by
  set S := Finset.univ.filter fun v ↦ projDot (projCoord u) (projCoord v) = 0
  set H := Finset.univ.filter fun w : ZMod p × ZMod p × ZMod p ↦
    projDot (projCoord u) w = 0 ∧ w ≠ (0, 0, 0)
  have hH_card : H.card = p ^ 2 - 1 := by
    -- The hyperplane `{w | projDot (projCoord u) w = 0}` has `p^2` elements (parametrized by the
    -- two free coordinates); deleting `(0, 0, 0)` leaves `p^2 - 1`.
    set P := Finset.univ.filter fun w : ZMod p × ZMod p × ZMod p ↦ projDot (projCoord u) w = 0
    have hP_card : P.card = p ^ 2 := by
      rcases u with ⟨⟩ | x | ⟨x, y⟩
      · have heq : P = Finset.univ.image
            (fun ab : ZMod p × ZMod p ↦ (ab.1, ab.2, (0 : ZMod p))) := by
          ext ⟨w0, w1, w2⟩
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Prod.exists, Prod.mk.injEq, projDot, projCoord, zero_mul, zero_add, one_mul]
          exact ⟨fun h ↦ ⟨w0, w1, rfl, rfl, h.symm⟩, by rintro ⟨a, b, rfl, rfl, rfl⟩; rfl⟩
        rw [heq, Finset.card_image_of_injective _ (fun ⟨a1, b1⟩ ⟨a2, b2⟩ h ↦ by
          simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)]
        simp [ZMod.card, sq]
      · have heq : P = Finset.univ.image
            (fun ab : ZMod p × ZMod p ↦ (ab.1, -(x * ab.2), ab.2)) := by
          ext ⟨w0, w1, w2⟩
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Prod.exists, Prod.mk.injEq, projDot, projCoord, zero_mul, zero_add, one_mul]
          exact ⟨fun h ↦ ⟨w0, w2, rfl, (eq_neg_of_add_eq_zero_left h).symm, rfl⟩,
            by rintro ⟨a, b, _, rfl, rfl⟩; ring⟩
        rw [heq, Finset.card_image_of_injective _ (fun ⟨a1, b1⟩ ⟨a2, b2⟩ h ↦ by
          simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.2)]
        simp [ZMod.card, sq]
      · have heq : P = Finset.univ.image
            (fun ab : ZMod p × ZMod p ↦ (-(x * ab.1 + y * ab.2), ab.1, ab.2)) := by
          ext ⟨w0, w1, w2⟩
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Prod.exists, Prod.mk.injEq, projDot, projCoord, one_mul]
          exact ⟨fun h ↦ ⟨w1, w2, by linear_combination -h, rfl, rfl⟩,
            by rintro ⟨a, b, rfl, rfl, rfl⟩; ring⟩
        rw [heq, Finset.card_image_of_injective _ (fun ⟨a1, b1⟩ ⟨a2, b2⟩ h ↦ by
          simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.2.2)]
        simp [ZMod.card, sq]
    have hH_eq : H = P.erase (0, 0, 0) := by ext w; simp [H, P, and_comm]
    have h0_mem : (0, 0, 0) ∈ P := by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      simp [projDot]
    rw [hH_eq, Finset.card_erase_of_mem h0_mem, hP_card]
  have hbij : ((Finset.univ : Finset (ZMod p)ˣ) ×ˢ S).card = H.card := by
    refine Finset.card_bij (fun cv _ ↦ ((cv.1 : ZMod p) * (projCoord cv.2).1,
        (cv.1 : ZMod p) * (projCoord cv.2).2.1, (cv.1 : ZMod p) * (projCoord cv.2).2.2))
      (fun ⟨c, v⟩ hcv ↦ ?_) (fun ⟨c₁, v₁⟩ _ ⟨c₂, v₂⟩ _ heq ↦ ?_) (fun ⟨w0, w1, w2⟩ hw ↦ ?_)
    · simp only [Finset.mem_product, Finset.mem_univ, true_and, S, Finset.mem_filter] at hcv
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by dsimp only [projDot] at hcv ⊢; linear_combination (c : ZMod p) * hcv, fun h0 ↦ ?_⟩
      simp only [Prod.mk.injEq] at h0
      exact projCoord_ne_zero v (Prod.ext ((mul_eq_zero.mp h0.1).resolve_left c.ne_zero)
        (Prod.ext ((mul_eq_zero.mp h0.2.1).resolve_left c.ne_zero)
          ((mul_eq_zero.mp h0.2.2).resolve_left c.ne_zero)))
    · simp only [Prod.mk.injEq] at heq
      have hv : v₁ = v₂ := projCoord_eq_of_smul (div_ne_zero c₂.ne_zero c₁.ne_zero)
        (by rw [div_mul_eq_mul_div, ← heq.1, mul_div_cancel_left₀ _ c₁.ne_zero])
        (by rw [div_mul_eq_mul_div, ← heq.2.1, mul_div_cancel_left₀ _ c₁.ne_zero])
        (by rw [div_mul_eq_mul_div, ← heq.2.2, mul_div_cancel_left₀ _ c₁.ne_zero])
      subst hv
      have hc : (c₁ : ZMod p) = (c₂ : ZMod p) := by
        rcases v₁ with ⟨⟩ | x | ⟨x, y⟩ <;> simp only [projCoord, mul_one] at heq
        · exact heq.2.2
        · exact heq.2.1
        · exact heq.1
      exact Prod.ext (Units.ext hc) rfl
    · simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      by_cases hw0 : w0 ≠ 0
      · refine ⟨(Units.mk0 w0 hw0, .inr (.inr (w1 / w0, w2 / w0))), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_univ, true_and, S, Finset.mem_filter]
          have : projDot (projCoord u) (projCoord (.inr (.inr (w1 / w0, w2 / w0)))) =
              projDot (projCoord u) (w0, w1, w2) / w0 := by
            dsimp only [projDot, projCoord]; field_simp [hw0]
          rw [this, hw.1, zero_div]
        · simp [projCoord, mul_div_cancel₀ _ hw0]
      · push Not at hw0
        by_cases hw1 : w1 ≠ 0
        · refine ⟨(Units.mk0 w1 hw1, .inr (.inl (w2 / w1))), ?_, ?_⟩
          · simp only [Finset.mem_product, Finset.mem_univ, true_and, S, Finset.mem_filter]
            have : projDot (projCoord u) (projCoord (.inr (.inl (w2 / w1)))) =
                projDot (projCoord u) (w0, w1, w2) / w1 := by
              dsimp only [projDot, projCoord]; rw [hw0]; field_simp [hw1]; ring
            rw [this, hw.1, zero_div]
          · simp [projCoord, hw0, mul_div_cancel₀ _ hw1]
        · push Not at hw1
          have hw2 : w2 ≠ 0 := fun h ↦ hw.2 (by simp [hw0, hw1, h])
          refine ⟨(Units.mk0 w2 hw2, .inl ()), ?_, ?_⟩
          · simp only [Finset.mem_product, Finset.mem_univ, true_and, S, Finset.mem_filter]
            have : projDot (projCoord u) (projCoord (.inl ())) =
                projDot (projCoord u) (w0, w1, w2) / w2 := by
              dsimp only [projDot, projCoord]; rw [hw0, hw1]; field_simp [hw2]; ring
            rw [this, hw.1, zero_div]
          · simp [projCoord, hw0, hw1]
  rw [Finset.card_product, Finset.card_univ, ZMod.card_units_eq_totient,
    Nat.totient_prime Fact.out, hH_card] at hbij
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hmul : (p - 1) * S.card = (p - 1) * (p + 1) := by
    rw [hbij]; zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]; ring
  exact Nat.eq_of_mul_eq_mul_left (by omega) hmul

/-- Every vertex of `erdosRenyiPolarityGraph p` has degree at least `p`. -/
theorem degree_erdosRenyiPolarityGraph_ge (p : ℕ) [Fact p.Prime]
    (u : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)) : p ≤ (erdosRenyiPolarityGraph p).degree u := by
  let S := Finset.univ.filter fun v ↦ projDot (projCoord u) (projCoord v) = 0
  have hS_card : S.card = p + 1 := card_orth_erdosRenyiPolarityGraph p u
  have hN_eq : (erdosRenyiPolarityGraph p).neighborFinset u = S.erase u := by
    ext v
    simp only [mem_neighborFinset, erdosRenyiPolarityGraph_adj, S, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_univ, true_and, ne_comm]
  rw [← card_neighborFinset_eq_degree, hN_eq]
  have hle : S.card - 1 ≤ (S.erase u).card := Finset.pred_card_le_card_erase
  omega

/-- Handshaking lower bound on the edge count of `erdosRenyiPolarityGraph p`:
`p * (p ^ 2 + p + 1) / 2 ≤ |E(erdosRenyiPolarityGraph p)|`. -/
theorem card_edgeFinset_erdosRenyiPolarityGraph_ge (p : ℕ) [Fact p.Prime] :
    p * (p ^ 2 + p + 1) / 2 ≤ (erdosRenyiPolarityGraph p).edgeFinset.card := by
  have hsum := (erdosRenyiPolarityGraph p).sum_degrees_eq_twice_card_edges
  have hge : p * (p ^ 2 + p + 1) ≤
      ∑ u : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p), (erdosRenyiPolarityGraph p).degree u := by
    calc p * (p ^ 2 + p + 1)
        = ∑ _u : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p), p := by
            rw [Finset.sum_const, Finset.card_univ, card_vertex_erdosRenyiPolarityGraph,
              smul_eq_mul, mul_comm]
      _ ≤ ∑ u : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p), (erdosRenyiPolarityGraph p).degree u :=
          Finset.sum_le_sum fun u _ ↦ degree_erdosRenyiPolarityGraph_ge p u
  omega

/-- Lower bound on `ex(n, C_4)` from any prime `p` with `p ^ 2 + p + 1 ≤ n`:
`p * (p ^ 2 + p + 1) / 2 ≤ extremalNumber n (cycleGraph 4)`. -/
theorem extremalNumber_cycleGraph_four_ge_of_prime {p n : ℕ} [Fact p.Prime]
    (hpn : p ^ 2 + p + 1 ≤ n) :
    p * (p ^ 2 + p + 1) / 2 ≤ extremalNumber n (cycleGraph 4) := by
  classical
  let V := Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)
  have hcard : Fintype.card V = p ^ 2 + p + 1 := card_vertex_erdosRenyiPolarityGraph p
  let f : V ↪ Fin n := (Fintype.equivFinOfCardEq hcard).toEmbedding.trans (Fin.castLEEmb hpn)
  let G : SimpleGraph (Fin n) := (erdosRenyiPolarityGraph p).map f
  have hfree : (cycleGraph 4).Free G := by
    rintro ⟨c⟩
    have himg : ∀ i : Fin 4, ∃ v : V, f v = c i := fun i ↦ by
      have hadj_i : (cycleGraph 4).Adj i (i + 1) := by fin_cases i <;> decide
      obtain ⟨_, u, _, _, hu, _⟩ := c.toHom.map_adj hadj_i
      exact ⟨u, hu⟩
    choose g hg using himg
    exact free_cycleGraph_four_erdosRenyiPolarityGraph p ⟨{
      toHom := {
        toFun := g
        map_rel' := fun {i j} hadj ↦ by
          obtain ⟨_, u, v, huv, hu, hv⟩ := c.toHom.map_adj hadj
          rw [← f.injective (hu.trans (hg i).symm), ← f.injective (hv.trans (hg j).symm)]
          exact huv }
      injective' := fun i j hij ↦ c.injective (by
        change c i = c j; rw [← hg i, ← hg j]; exact congrArg f hij) }⟩
  have hedges : (erdosRenyiPolarityGraph p).edgeFinset.card ≤ G.edgeFinset.card := by
    rw [← (erdosRenyiPolarityGraph p).card_edgeSet, ← G.card_edgeSet]
    exact Fintype.card_le_of_injective _
      (Embedding.map f (erdosRenyiPolarityGraph p)).mapEdgeSet.injective
  have hex : G.edgeFinset.card ≤ extremalNumber n (cycleGraph 4) := by
    simpa [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hfree
  exact (card_edgeFinset_erdosRenyiPolarityGraph_ge p).trans (hedges.trans hex)

open scoped NumberField in
private lemma tendsto_primeCounting_floor_div_log :
    Tendsto (fun u : ℝ ↦ (Nat.primeCounting ⌊u⌋₊ : ℝ) / (u / Real.log u)) atTop (𝓝 1) := by
  have heq : TauCeti.primeCount ℚ Set.univ = fun u : ℝ ↦ (Nat.primeCounting ⌊u⌋₊ : ℝ) := by
    ext u
    have hinj : Function.Injective (Rat.HeightOneSpectrum.natGenerator (R := 𝓞 ℚ)) :=
      fun v w h ↦ IsDedekindDomain.HeightOneSpectrum.ext <| by
        rw [Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator,
          Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator, h]
    have himg : (TauCeti.primesLE ℚ u).image Rat.HeightOneSpectrum.natGenerator =
        (Finset.range (⌊u⌋₊ + 1)).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_image, TauCeti.mem_normLE, Finset.mem_filter, Finset.mem_range,
        Nat.lt_succ_iff]
      refine ⟨fun ⟨v, hv, hgen⟩ ↦ ?_, fun ⟨hp_le, hp⟩ ↦ ?_⟩
      · subst hgen; rw [Rat.HeightOneSpectrum.absNorm_asIdeal] at hv
        exact ⟨Nat.le_floor hv, Rat.HeightOneSpectrum.prime_natGenerator v⟩
      · have hp2 : 2 ≤ p := hp.two_le
        have hu0 : 0 ≤ u := by
          by_contra! hneg; rw [Nat.floor_of_nonpos hneg.le] at hp_le; omega
        obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
        exact ⟨v, hv ▸ (Nat.cast_le.mpr hp_le).trans (Nat.floor_le hu0),
          Rat.HeightOneSpectrum.absNorm_asIdeal v ▸ hv⟩
    rw [TauCeti.primeCount_apply, Set.indicator_univ]
    simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← Finset.card_image_of_injective _ hinj, himg]
    have hcount : ((Finset.range (⌊u⌋₊ + 1)).filter Nat.Prime).card = Nat.primeCounting ⌊u⌋₊ := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    rw [hcount]
  have hne : ∀ᶠ u : ℝ in atTop, u / Real.log u ≠ 0 :=
    (eventually_ge_atTop (2 : ℝ)).mono fun u hu ↦
      (_root_.div_pos (by linarith) (Real.log_pos (by linarith))).ne'
  have hequiv := TauCeti.primeCount_univ_isEquivalent_div_log ℚ
  rwa [heq, Asymptotics.isEquivalent_iff_tendsto_one hne] at hequiv

private lemma exists_prime_in_ratio_interval {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, Nat.Prime p ∧ c * x < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  have hPNT := tendsto_primeCounting_floor_div_log
  have hPNTc : Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊c * x⌋₊ : ℝ) / ((c * x) / Real.log (c * x)))
      atTop (𝓝 1) := hPNT.comp (tendsto_id.const_mul_atTop hc0)
  have hlog_ratio : Tendsto (fun x : ℝ ↦ Real.log x / Real.log (c * x)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun x : ℝ ↦ Real.log c * (Real.log x)⁻¹ + 1)
        atTop (𝓝 (Real.log c * 0 + 1)) :=
      ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log c)).add
        tendsto_const_nhds
    rw [mul_zero, zero_add] at hinv
    have hinv2 := hinv.inv₀ one_ne_zero; rw [inv_one] at hinv2
    refine hinv2.congr' ?_
    filter_upwards [eventually_ge_atTop (max 2 (2 / c))] with x hx
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hcx2 : 2 ≤ c * x := by
      have hmul := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hx) hc0.le
      rwa [mul_div_cancel₀ _ hc0.ne'] at hmul
    have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    rw [Real.log_mul hc0.ne' (by linarith)]; field_simp [hlogx]
  have hc_term : Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊c * x⌋₊ : ℝ) / (x / Real.log x))
      atTop (𝓝 c) := by
    have hprod := (hPNTc.mul hlog_ratio).const_mul c; simp only [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (max 2 (2 / c))] with x hx
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hcx2 : 2 ≤ c * x := by
      have hmul := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hx) hc0.le
      rwa [mul_div_cancel₀ _ hc0.ne'] at hmul
    have hx0 : x ≠ 0 := by linarith
    have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlogcx : Real.log (c * x) ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [hc0.ne', hx0, hlogx, hlogcx]
  have hdiff : Tendsto
      (fun x : ℝ ↦ ((Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊c * x⌋₊ : ℝ)) /
        (x / Real.log x)) atTop (𝓝 (1 - c)) :=
    (hPNT.sub hc_term).congr fun x ↦ (sub_div _ _ _).symm
  filter_upwards [eventually_ge_atTop (max 2 (2 / c)),
    hdiff.eventually (lt_mem_nhds (sub_pos.mpr hc1))] with x hx hdiff_pos
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hquot_pos : 0 < x / Real.log x := _root_.div_pos (by linarith) (Real.log_pos (by linarith))
  have hnum_pos : (0 : ℝ) < (Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊c * x⌋₊ : ℝ) := by
    have := mul_pos hdiff_pos hquot_pos; rwa [div_mul_cancel₀ _ hquot_pos.ne'] at this
  have hlt_nat : Nat.primeCounting ⌊c * x⌋₊ < Nat.primeCounting ⌊x⌋₊ := by
    exact_mod_cast sub_pos.mp hnum_pos
  have hsub_pos : 0 < ((Ioc ⌊c * x⌋₊ ⌊x⌋₊).filter Nat.Prime).card := by
    have hle : ⌊c * x⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor (by nlinarith)
    have hset : (Ioc ⌊c * x⌋₊ ⌊x⌋₊).filter Nat.Prime =
        (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime \
          (Finset.range (⌊c * x⌋₊ + 1)).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_range,
        Nat.lt_succ_iff]; grind
    rw [hset, Finset.card_sdiff_of_subset
      (Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ hle)))]
    have hc1' : ((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime).card = Nat.primeCounting ⌊x⌋₊ := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    have hc2' : ((Finset.range (⌊c * x⌋₊ + 1)).filter Nat.Prime).card =
        Nat.primeCounting ⌊c * x⌋₊ := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    rw [hc1', hc2']; omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hsub_pos
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  exact ⟨p, hp.2, (Nat.floor_lt (by positivity)).mp hp.1.1,
    (Nat.le_floor_iff (by linarith)).mp hp.1.2⟩

/-- **Exact $C_4$ Turán Asymptotic Theorem** (Erdős–Rényi, Brown, Reiman):
$$\lim_{n \to \infty} \frac{\mathrm{ex}(n, C_4)}{n^{3/2}} = \frac{1}{2}.$$ -/
theorem tendsto_extremalNumber_cycleGraph_four_div_rpow :
    Tendsto (fun n : ℕ ↦ (extremalNumber n (cycleGraph 4) : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2))
      atTop (𝓝 (1 / 2)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hup : ∀ᶠ n : ℕ in atTop,
      (extremalNumber n (cycleGraph 4) : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) < 1 / 2 + ε := by
    filter_upwards [eventually_ge_atTop 1,
      hsqrt_atTop.eventually_gt_atTop (1 / (2 * ε))] with n hn hsq
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
    have hdiv : (extremalNumber n (cycleGraph 4) : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) ≤
        1 / 2 + 1 / (2 * Real.sqrt (n : ℝ)) := by
      have h1 : ((1 / 2 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) + (n : ℝ) / 2) / (n : ℝ) ^ ((3 : ℝ) / 2) =
          1 / 2 + 1 / (2 * Real.sqrt (n : ℝ)) := by
        have hr : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
          rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
            Real.rpow_add hn_pos, Real.rpow_one]
        rw [hr]; have hsq_ne := (Real.sqrt_pos.mpr hn_pos).ne'
        field_simp [hn_pos.ne', hsq_ne]
      exact (div_le_div_of_nonneg_right (extremalNumber_cycleGraph_four_le_half_rpow_add n)
        hrpow_pos.le).trans_eq h1
    have hinv : 1 / (2 * Real.sqrt (n : ℝ)) < ε := by
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      rw [div_lt_iff₀ (by positivity)]
      have hmul := mul_lt_mul_of_pos_left hsq (by positivity : (0 : ℝ) < 2 * ε)
      rw [mul_div_cancel₀ _ (by positivity)] at hmul; linarith
    linarith
  have hlo : ∀ᶠ n : ℕ in atTop,
      1 / 2 - ε < (extremalNumber n (cycleGraph 4) : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
    set δ : ℝ := min (ε / 4) (1 / 8)
    have hδ0 : 0 < δ := by positivity
    have hδ_lt : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    set c : ℝ := 1 - δ
    have hx_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) - 1) atTop atTop := by
      simpa [sub_eq_add_neg] using hsqrt_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
    have hprimes := hx_atTop.eventually
      (exists_prime_in_ratio_interval (by linarith : 0 < c) (by linarith : c < 1))
    filter_upwards [eventually_ge_atTop 16, hprimes, hsqrt_atTop.eventually_ge_atTop (4 / δ)]
      with n hn16 ⟨p, hp_prime, hp_lo, hp_hi⟩ hsq_big
    have : Fact p.Prime := ⟨hp_prime⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq_ge4 : (4 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hn_pos.le]; exact_mod_cast (show 4 ^ 2 ≤ n by omega)
    have hp_sq_le : p ^ 2 + p + 1 ≤ n := by
      have hsq2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      exact_mod_cast (show (p : ℝ) ^ 2 + (p : ℝ) + 1 ≤ (n : ℝ) by
        nlinarith [sq_nonneg ((Real.sqrt (n : ℝ) - 1) - (p : ℝ)), Nat.cast_nonneg (α := ℝ) p])
    have hex_ge := extremalNumber_cycleGraph_four_ge_of_prime hp_sq_le
    have hp_cube : ((p : ℝ) ^ 3 - 1) / 2 ≤ (extremalNumber n (cycleGraph 4) : ℝ) := by
      have h3 : p * (p ^ 2 + p + 1) ≤ 2 * extremalNumber n (cycleGraph 4) + 1 :=
        (by omega : p * (p ^ 2 + p + 1) ≤ 2 * (p * (p ^ 2 + p + 1) / 2) + 1).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hex_ge) 1)
      have h2 : (p : ℝ) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ≤
          2 * (extremalNumber n (cycleGraph 4) : ℝ) + 1 := by exact_mod_cast h3
      nlinarith [Nat.cast_nonneg (α := ℝ) p]
    have h4 : (4 : ℝ) ≤ δ * Real.sqrt (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hsq_big hδ0.le
      rwa [mul_div_cancel₀ _ hδ0.ne'] at this
    have hp_ge_sq : (1 - 2 * δ) * Real.sqrt (n : ℝ) ≤ (p : ℝ) := by
      dsimp only [c] at hp_lo; nlinarith
    have hrpow_eq : (n : ℝ) ^ ((3 : ℝ) / 2) = Real.sqrt (n : ℝ) ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
    have hp3_ge : (1 - 2 * δ) ^ 3 * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (p : ℝ) ^ 3 := by
      rw [hrpow_eq, ← mul_pow]; exact pow_le_pow_left₀ (by nlinarith) hp_ge_sq 3
    have hbin : 1 - 6 * δ ≤ (1 - 2 * δ) ^ 3 := by nlinarith [sq_nonneg δ]
    have hinv_le : (1 : ℝ) ≤ δ * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [hrpow_eq]
      have hsq3 : Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) ^ 3 := by
        calc Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) * 1 := (mul_one _).symm
          _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) ^ 2 := by nlinarith
          _ = Real.sqrt (n : ℝ) ^ 3 := by ring
      nlinarith
    have hdiv_ge : ((1 - 6 * δ) - δ) / 2 ≤
        (extremalNumber n (cycleGraph 4) : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [le_div_iff₀ hrpow_pos]
      have h1 : (1 - 6 * δ) * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (p : ℝ) ^ 3 :=
        (mul_le_mul_of_nonneg_right hbin hrpow_pos.le).trans hp3_ge
      linarith
    have hδ_le_ε4 : δ ≤ ε / 4 := min_le_left _ _
    linarith
  filter_upwards [hup, hlo] with n hn_up hn_lo
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

end ErdosRenyiPolarity

/-! ### 3. $C_4$-Free Subgraphs and Kleitman–Winston Enumeration Bound -/

section C4FreeEnumeration

variable {V W : Type*}

/-- The finite set of all $C_4$-free spanning subgraphs of a finite simple graph `G`. -/
@[expose] noncomputable def c4FreeSubgraphs [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Finset (SimpleGraph V) :=
  @Finset.filter (SimpleGraph V) (fun I : SimpleGraph V ↦ I ≤ G ∧ (cycleGraph 4).Free I)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `SimpleGraph.c4FreeSubgraphs`. -/
theorem c4FreeSubgraphs_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    c4FreeSubgraphs G =
      @Finset.filter (SimpleGraph V) (fun I : SimpleGraph V ↦ I ≤ G ∧ (cycleGraph 4).Free I)
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `SimpleGraph.c4FreeSubgraphs`. -/
@[simp, grind =]
theorem mem_c4FreeSubgraphs_iff [Fintype V] [DecidableEq V] {G I : SimpleGraph V} :
    I ∈ c4FreeSubgraphs G ↔ I ≤ G ∧ (cycleGraph 4).Free I := by
  simp [c4FreeSubgraphs]

/-- The empty graph `⊥` is always a $C_4$-free spanning subgraph of `G`. -/
theorem bot_mem_c4FreeSubgraphs [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ⊥ ∈ c4FreeSubgraphs G := by
  rw [mem_c4FreeSubgraphs_iff]
  refine ⟨bot_le, free_bot fun hbot ↦ ?_⟩
  have hadj : (cycleGraph 4).Adj 0 1 := by decide
  rw [hbot] at hadj; exact hadj

/-- Every finite simple graph has at least one $C_4$-free spanning subgraph (namely `⊥`). -/
theorem card_c4FreeSubgraphs_pos [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    0 < (c4FreeSubgraphs G).card :=
  Finset.card_pos.mpr ⟨⊥, bot_mem_c4FreeSubgraphs G⟩

/-- Monotonicity of `c4FreeSubgraphs` under the subgraph order `G₁ ≤ G₂`. -/
theorem c4FreeSubgraphs_mono [Fintype V] [DecidableEq V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    c4FreeSubgraphs G₁ ⊆ c4FreeSubgraphs G₂ := fun _ hI ↦ by
  rw [mem_c4FreeSubgraphs_iff] at hI ⊢; exact ⟨hI.1.trans h, hI.2⟩

/-- Monotonicity of `#(c4FreeSubgraphs G)` under the subgraph order `G₁ ≤ G₂`. -/
theorem card_c4FreeSubgraphs_mono [Fintype V] [DecidableEq V] {G₁ G₂ : SimpleGraph V}
    (h : G₁ ≤ G₂) : (c4FreeSubgraphs G₁).card ≤ (c4FreeSubgraphs G₂).card :=
  Finset.card_le_card (c4FreeSubgraphs_mono h)

/-- Graph isomorphisms preserve the number of $C_4$-free spanning subgraphs. -/
theorem Iso.card_c4FreeSubgraphs_eq [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (c4FreeSubgraphs G).card = (c4FreeSubgraphs H).card := by
  refine Finset.card_bij (fun I _ ↦ I.map e.toEquiv) (fun I hI ↦ ?_) (fun I₁ _ I₂ _ h ↦ ?_)
    (fun J hJ ↦ ?_)
  · rw [mem_c4FreeSubgraphs_iff] at hI ⊢
    refine ⟨fun x y hxy ↦ ?_, (free_congr Iso.refl (Iso.map e.toEquiv I)).mp hI.2⟩
    rcases hxy with ⟨_, u, v, huv, rfl, rfl⟩; exact e.map_rel_iff.mpr (hI.1 huv)
  · ext u v
    have h1 : (I₁.map e.toEquiv).Adj (e u) (e v) ↔ (I₂.map e.toEquiv).Adj (e u) (e v) := by rw [h]
    have hmap : ∀ (I : SimpleGraph V), (I.map e.toEquiv).Adj (e u) (e v) ↔ I.Adj u v := fun I ↦
      (Iso.map e.toEquiv I).map_rel_iff (a := u) (b := v)
    rwa [hmap, hmap] at h1
  · rw [mem_c4FreeSubgraphs_iff] at hJ
    refine ⟨J.map e.symm.toEquiv, ?_, ?_⟩
    · rw [mem_c4FreeSubgraphs_iff]
      refine ⟨fun x y hxy ↦ ?_, (free_congr Iso.refl (Iso.map e.symm.toEquiv J)).mp hJ.2⟩
      rcases hxy with ⟨_, u, v, huv, rfl, rfl⟩; exact e.symm.map_rel_iff.mpr (hJ.1 huv)
    · ext x y
      have h1 : ((J.map e.symm.toEquiv).map e.toEquiv).Adj (e (e.symm x)) (e (e.symm y)) ↔
          (J.map e.symm.toEquiv).Adj (e.symm x) (e.symm y) :=
        (Iso.map e.toEquiv (J.map e.symm.toEquiv)).map_rel_iff (a := e.symm x) (b := e.symm y)
      rw [e.apply_symm_apply, e.apply_symm_apply] at h1
      exact h1.trans ((Iso.map e.symm.toEquiv J).map_rel_iff (a := x) (b := y))

/-! #### Distance-2 graph, minimum-degree peeling, and Kleitman–Winston bound -/

private def distTwoGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ w : V, G.Adj u w ∧ G.Adj v w
  symm := ⟨fun _ _ ⟨hne, w, hu, hv⟩ ↦ ⟨hne.symm, w, hv, hu⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma exists_high_degree_in_distTwoGraph {W : Type*} [Fintype W]
    (I' : SimpleGraph W) [DecidableRel I'.Adj]
    (hfree : (cycleGraph 4).Free I') {d : ℕ} (hdeg : ∀ u : W, d - 1 ≤ I'.degree u)
    {U : Finset W} (hU_pos : 0 < U.card)
    (hU_big : 2 * Fintype.card W ≤ U.card * (d - 1)) :
    ∃ w : (U : Set W),
      (((d - 1 : ℕ) : ℝ) ^ 2 / (2 * (Fintype.card W : ℝ))) * (U.card : ℝ) ≤
        ((((distTwoGraph I').induce (U : Set W)).neighborSet w).ncard : ℝ) := by
  classical
  have hW_pos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨(Finset.card_pos.mp hU_pos).choose⟩
  have hcn := free_cycleGraph_four_iff_card_commonNeighbors_le_one.mp hfree
  let H := distTwoGraph I'
  let E_ord := U.offDiag.filter fun p ↦ H.Adj p.1 p.2
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset W)
      (fun z ↦ (U ∩ I'.neighborFinset z).offDiag) := fun z₁ _ z₂ _ hne ↦ by
    change Disjoint _ _; rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_offDiag, Finset.mem_inter, mem_neighborFinset] at h1 h2
    have hz1 : z₁ ∈ I'.neighborFinset x ∩ I'.neighborFinset y :=
      Finset.mem_inter.mpr ⟨(I'.mem_neighborFinset x z₁).mpr h1.1.2.symm,
        (I'.mem_neighborFinset y z₁).mpr h1.2.1.2.symm⟩
    have hz2 : z₂ ∈ I'.neighborFinset x ∩ I'.neighborFinset y :=
      Finset.mem_inter.mpr ⟨(I'.mem_neighborFinset x z₂).mpr h2.1.2.symm,
        (I'.mem_neighborFinset y z₂).mpr h2.2.1.2.symm⟩
    exact hne (Finset.card_le_one.mp (hcn h1.2.2) _ hz1 _ hz2)
  have hsub : Finset.univ.biUnion (fun z : W ↦ (U ∩ I'.neighborFinset z).offDiag) ⊆ E_ord := by
    rintro ⟨x, y⟩ hxy; rw [Finset.mem_biUnion] at hxy; obtain ⟨z, _, hz⟩ := hxy
    simp only [Finset.mem_offDiag, Finset.mem_inter, mem_neighborFinset] at hz
    simp only [E_ord, Finset.mem_filter, Finset.mem_offDiag, H, distTwoGraph]
    exact ⟨⟨hz.1.1, hz.2.1.1, hz.2.2⟩, hz.2.2, z, hz.1.2.symm, hz.2.1.2.symm⟩
  have hE_ge_sum : ∑ z : W, (U ∩ I'.neighborFinset z).card * ((U ∩ I'.neighborFinset z).card - 1) ≤
      E_ord.card := by
    calc ∑ z : W, (U ∩ I'.neighborFinset z).card * ((U ∩ I'.neighborFinset z).card - 1)
        = ∑ z : W, ((U ∩ I'.neighborFinset z).offDiag).card := Finset.sum_congr rfl fun z _ ↦ by
            rw [Finset.offDiag_card]
            cases (U ∩ I'.neighborFinset z).card with
            | zero => rfl
            | succ k =>
                change (k + 1) * k = (k + 1) * (k + 1) - (k + 1)
                rw [Nat.mul_succ, Nat.add_sub_cancel]
      _ = (Finset.univ.biUnion (fun z : W ↦ (U ∩ I'.neighborFinset z).offDiag)).card :=
            (Finset.card_biUnion hdisj).symm
      _ ≤ E_ord.card := Finset.card_le_card hsub
  have hsum_deg : U.card * (d - 1) ≤ ∑ z : W, (U ∩ I'.neighborFinset z).card := by
    have hswap : ∑ z : W, (U ∩ I'.neighborFinset z).card = ∑ u ∈ U, I'.degree u := by
      have h1 : ∀ z : W, (U ∩ I'.neighborFinset z).card =
          ∑ u ∈ U, if I'.Adj u z then 1 else 0 := fun z ↦ by
        rw [← Finset.card_filter]; congr 1; ext u
        simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_filter, adj_comm]
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.card_filter, ← card_neighborFinset_eq_degree]
      congr 1; ext z; simp [mem_neighborFinset]
    rw [hswap]
    calc U.card * (d - 1) = ∑ _u ∈ U, (d - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ U, I'.degree u := Finset.sum_le_sum fun u _ ↦ hdeg u
  set S : ℝ := ∑ z : W, ((U ∩ I'.neighborFinset z).card : ℝ)
  have hS_ge : (U.card : ℝ) * ((d - 1 : ℕ) : ℝ) ≤ S := by dsimp [S]; exact_mod_cast hsum_deg
  have hW_pos_r : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr hW_pos
  have hcs : S ^ 2 ≤ (Fintype.card W : ℝ) * ∑ z : W, ((U ∩ I'.neighborFinset z).card : ℝ) ^ 2 := by
    simpa [S] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset W)
      (fun _ ↦ (1 : ℝ)) (fun z ↦ ((U ∩ I'.neighborFinset z).card : ℝ))
  have hE_real : S ^ 2 / (Fintype.card W : ℝ) - S ≤ (E_ord.card : ℝ) := by
    have hcast : ∑ z : W, (((U ∩ I'.neighborFinset z).card : ℝ) ^ 2 -
        ((U ∩ I'.neighborFinset z).card : ℝ)) ≤ (E_ord.card : ℝ) := by
      have h1 : (↑(∑ z : W, (U ∩ I'.neighborFinset z).card *
          ((U ∩ I'.neighborFinset z).card - 1)) : ℝ) ≤ (E_ord.card : ℝ) := by
        exact_mod_cast hE_ge_sum
      rw [Nat.cast_sum] at h1
      refine (Finset.sum_congr rfl fun z _ ↦ ?_).symm.trans_le h1
      cases (U ∩ I'.neighborFinset z).card with | zero => simp | succ k => push_cast; ring
    rw [Finset.sum_sub_distrib] at hcast
    have hdiv : S ^ 2 / (Fintype.card W : ℝ) ≤
        ∑ z : W, ((U ∩ I'.neighborFinset z).card : ℝ) ^ 2 := by
      rw [div_le_iff₀ hW_pos_r]; linarith
    linarith
  have hS_ge_2W : 2 * (Fintype.card W : ℝ) ≤ S :=
    (show 2 * (Fintype.card W : ℝ) ≤ (U.card : ℝ) * ((d - 1 : ℕ) : ℝ) by
      exact_mod_cast hU_big).trans hS_ge
  have hE_quad : ((d - 1 : ℕ) : ℝ) ^ 2 / (2 * (Fintype.card W : ℝ)) * (U.card : ℝ) ^ 2 ≤
      (E_ord.card : ℝ) := by
    have h1 : S ^ 2 / (2 * (Fintype.card W : ℝ)) ≤ S ^ 2 / (Fintype.card W : ℝ) - S := by
      have hmul : (S ^ 2 / (2 * (Fintype.card W : ℝ)) + S) * (Fintype.card W : ℝ) ≤ S ^ 2 := by
        have h2 : S ^ 2 / (2 * (Fintype.card W : ℝ)) * (Fintype.card W : ℝ) = S ^ 2 / 2 := by
          field_simp [hW_pos_r.ne']
        nlinarith [h2, hS_ge_2W]
      linarith [(le_div_iff₀ hW_pos_r).mpr hmul]
    have h2 : ((U.card : ℝ) * ((d - 1 : ℕ) : ℝ)) ^ 2 ≤ S ^ 2 :=
      pow_le_pow_left₀ (by positivity) hS_ge 2
    have h3 : ((d - 1 : ℕ) : ℝ) ^ 2 / (2 * (Fintype.card W : ℝ)) * (U.card : ℝ) ^ 2 ≤
        S ^ 2 / (2 * (Fintype.card W : ℝ)) := by
      rw [show ((d - 1 : ℕ) : ℝ) ^ 2 / (2 * (Fintype.card W : ℝ)) * (U.card : ℝ) ^ 2 =
          ((U.card : ℝ) * ((d - 1 : ℕ) : ℝ)) ^ 2 / (2 * (Fintype.card W : ℝ)) by ring]
      exact div_le_div_of_nonneg_right h2 (by positivity)
    exact h3.trans (h1.trans hE_real)
  have hE_sum_deg : E_ord.card =
      ∑ u ∈ U.attach, ((H.induce (U : Set W)).neighborSet ⟨u.1, u.2⟩).ncard := by
    have h1 : E_ord.card = ∑ u ∈ U, (U.filter fun v ↦ H.Adj u v).card := by
      have h2 : E_ord = U.biUnion
          (fun u ↦ (U.filter fun v ↦ H.Adj u v).image (fun v ↦ (u, v))) := by
        ext ⟨u, v⟩
        simp only [E_ord, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion,
          Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨hu, hv, _⟩, hadj⟩ ↦ ⟨u, hu, v, ⟨hv, hadj⟩, rfl, rfl⟩,
          fun ⟨u', hu', v', ⟨hv', hadj⟩, h1', h2'⟩ ↦ by
            subst h1'; subst h2'; exact ⟨⟨hu', hv', H.ne_of_adj hadj⟩, hadj⟩⟩
      rw [h2, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ ↦
          Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
      · intro u₁ _ u₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        rintro ⟨x, y⟩ h1 h2; simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨_, _, rfl, _⟩; rcases h2 with ⟨_, _, h2', _⟩; exact hne h2'.symm
    rw [h1, ← Finset.sum_attach U (fun u ↦ (U.filter fun v ↦ H.Adj u v).card)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, ← Set.ncard_coe_finset]
    congr 1; ext v
    simp only [Set.mem_image, mem_neighborSet, induce_adj, Subtype.exists, Finset.mem_coe,
      exists_and_right, exists_eq_right, exists_prop, Finset.mem_filter]
  have hU_nonempty : U.attach.Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hU_pos
    exact ⟨⟨x, hx⟩, Finset.mem_attach U ⟨x, hx⟩⟩
  by_contra! hall
  have hsum_lt : (E_ord.card : ℝ) <
      (U.card : ℝ) * (((d - 1 : ℕ) : ℝ) ^ 2 / (2 * (Fintype.card W : ℝ)) * (U.card : ℝ)) := by
    rw [hE_sum_deg, Nat.cast_sum]
    calc ∑ u ∈ U.attach, (((H.induce (U : Set W)).neighborSet ⟨u.1, u.2⟩).ncard : ℝ)
        < ∑ _u ∈ U.attach, (((d - 1 : ℕ) : ℝ) ^ 2 / (2 * (Fintype.card W : ℝ)) * (U.card : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty hU_nonempty fun u _ ↦ hall ⟨u.1, u.2⟩
      _ = (U.card : ℝ) * (((d - 1 : ℕ) : ℝ) ^ 2 / (2 * (Fintype.card W : ℝ)) * (U.card : ℝ)) := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
  linarith

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)).trans
    (by linarith : Real.sqrt x - 1 ≤ Real.sqrt x)
  rw [Real.log_sqrt hx.le] at h1; linarith

private lemma log_le_twelve_rpow_one_twelfth {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 12 * x ^ ((1 : ℝ) / 12) := by
  have h1 := (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ((1 : ℝ) / 12))).trans
    (by linarith : x ^ ((1 : ℝ) / 12) - 1 ≤ x ^ ((1 : ℝ) / 12))
  rw [Real.log_rpow hx] at h1; linarith

private lemma choose_le_exp_mul_div_pow {m k : ℕ} (hk : 1 ≤ k) :
    (m.choose k : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 : (k.factorial : ℝ) * (m.choose k : ℝ) ≤ (m : ℝ) ^ k := by
    exact_mod_cast (by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow m k)
  have h2 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    (Finset.single_le_sum (f := fun i ↦ (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
      (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1))
  have h3 : (k : ℝ) ^ k ≤ (k.factorial : ℝ) * (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one, mul_comm]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp h2
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hk_pos k)]
  calc (m.choose k : ℝ) * (k : ℝ) ^ k
      ≤ (m.choose k : ℝ) * ((k.factorial : ℝ) * (Real.exp 1) ^ k) :=
        mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    _ = ((k.factorial : ℝ) * (m.choose k : ℝ)) * (Real.exp 1) ^ k := by ring
    _ ≤ (m : ℝ) ^ k * (Real.exp 1) ^ k := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (Real.exp 1) ^ k * (m : ℝ) ^ k := mul_comm _ _

private lemma indepSetCount_distTwoGraph_le_exp_sqrt {W : Type*} [Fintype W]
    (I' : SimpleGraph W) [DecidableRel I'.Adj]
    (hfree : (cycleGraph 4).Free I') {d : ℕ} (hdeg : ∀ u : W, d - 1 ≤ I'.degree u)
    (hd_ub : (d : ℝ) ≤ 2 * Real.sqrt ((Fintype.card W : ℝ) + 1) + 1) :
    ((distTwoGraph I').nIndepSetCount d : ℝ) ≤
      Real.exp (6000 * Real.sqrt ((Fintype.card W : ℝ) + 1)) := by
  set N : ℕ := Fintype.card W
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt ((N : ℝ) + 1) := by
    rw [Real.le_sqrt (by norm_num) hN1_pos.le]; linarith
  by_cases hsmall : N ≤ 27 ∨ d ≤ 1 ∨ (d : ℝ) ≤ ((N : ℝ) + 1) ^ ((1 : ℝ) / 3)
  · rcases hsmall with hN_le | hd1 | hd_cube
    · have htriv : ((distTwoGraph I').nIndepSetCount d : ℝ) ≤ (2 : ℝ) ^ N := by
        exact_mod_cast ((distTwoGraph I').indepSetCount_le_choose d).trans
          (Nat.choose_le_two_pow N d)
      have h2_le_exp : (2 : ℝ) ^ N ≤ Real.exp (N : ℝ) := by
        calc (2 : ℝ) ^ N ≤ (Real.exp 1) ^ N :=
              pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) N
          _ = Real.exp (N : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      have hN_r : (N : ℝ) ≤ 27 := by exact_mod_cast hN_le
      exact htriv.trans (h2_le_exp.trans (Real.exp_le_exp.mpr (by linarith)))
    · have htriv : ((distTwoGraph I').nIndepSetCount d : ℝ) ≤ ((N : ℝ) + 1) ^ d := by
        exact_mod_cast (((distTwoGraph I').indepSetCount_le_choose d).trans <|
          (Nat.le_mul_of_pos_left _ (Nat.factorial_pos d)).trans <|
          (Nat.descFactorial_eq_factorial_mul_choose N d ▸ Nat.descFactorial_le_pow N d).trans <|
          Nat.pow_le_pow_left (Nat.le_succ N) d)
      refine htriv.trans ?_
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hN1_pos]
      apply Real.exp_le_exp.mpr
      have hlog := log_le_two_mul_sqrt hN1_pos
      have hd1_r : (d : ℝ) ≤ 1 := by exact_mod_cast hd1
      nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (N : ℝ) + 1)]
    · have htriv : ((distTwoGraph I').nIndepSetCount d : ℝ) ≤ ((N : ℝ) + 1) ^ d := by
        exact_mod_cast (((distTwoGraph I').indepSetCount_le_choose d).trans <|
          (Nat.le_mul_of_pos_left _ (Nat.factorial_pos d)).trans <|
          (Nat.descFactorial_eq_factorial_mul_choose N d ▸ Nat.descFactorial_le_pow N d).trans <|
          Nat.pow_le_pow_left (Nat.le_succ N) d)
      refine htriv.trans ?_
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hN1_pos, mul_comm]
      apply Real.exp_le_exp.mpr
      have hlog := log_le_twelve_rpow_one_twelfth hN1_pos
      have hprod_rpow : ((N : ℝ) + 1) ^ ((1 : ℝ) / 3) * ((N : ℝ) + 1) ^ ((1 : ℝ) / 12) ≤
          Real.sqrt ((N : ℝ) + 1) := by
        rw [← Real.rpow_add hN1_pos, Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      calc (d : ℝ) * Real.log ((N : ℝ) + 1)
          ≤ ((N : ℝ) + 1) ^ ((1 : ℝ) / 3) * (12 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 12)) :=
            mul_le_mul hd_cube hlog (Real.log_nonneg (by linarith)) (by positivity)
        _ = 12 * (((N : ℝ) + 1) ^ ((1 : ℝ) / 3) * ((N : ℝ) + 1) ^ ((1 : ℝ) / 12)) := by ring
        _ ≤ 6000 * Real.sqrt ((N : ℝ) + 1) := by linarith
  · push Not at hsmall
    obtain ⟨hN_big, _, hd_cube⟩ := hsmall
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd4 : 4 ≤ d := by
      by_contra! hlt
      have hd_le3 : (d : ℝ) ≤ 3 := by exact_mod_cast (show d ≤ 3 by omega)
      have h3cube : (3 : ℝ) < ((N : ℝ) + 1) ^ ((1 : ℝ) / 3) := by
        by_contra! hle
        have h1 : (((N : ℝ) + 1) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) ≤ (3 : ℝ) ^ (3 : ℕ) :=
          pow_le_pow_left₀ (by positivity) hle 3
        rw [← Real.rpow_natCast (((N : ℝ) + 1) ^ ((1 : ℝ) / 3)) 3,
          ← Real.rpow_mul hN1_pos.le] at h1
        norm_num at h1
        have : (27 : ℝ) < (N : ℝ) + 1 := by exact_mod_cast (show 27 < N + 1 by omega)
        linarith
      linarith
    have hd_sub_ge_half : (d : ℝ) / 2 ≤ ((d - 1 : ℕ) : ℝ) := by
      have : (d : ℝ) ≤ 2 * ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show d ≤ 2 * (d - 1) by omega)
      linarith
    set m : ℕ := 2 * N / (d - 1) + 1
    have hm1 : 1 ≤ m := Nat.succ_pos _
    have hmn : m ≤ N := by
      have hdiv : 2 * N / (d - 1) ≤ 2 * N / 3 := Nat.div_le_div_left (by omega) (by omega)
      have h3 : 2 * N / 3 + 1 ≤ N := by omega
      exact (Nat.add_le_add_right hdiv 1).trans h3
    have hm_big : 2 * N ≤ m * (d - 1) := by
      have h := Nat.lt_mul_div_succ (2 * N) (show 0 < d - 1 by omega)
      rw [mul_comm (d - 1)] at h; exact h.le
    set δ : ℝ := ((d - 1 : ℕ) : ℝ) ^ 2 / (10 * (N : ℝ))
    have hδ0 : 0 < δ := by
      have : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
      positivity
    have hδ1 : δ ≤ 1 := by
      have hd_sub_r : ((d - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((N : ℝ) + 1) := by
        have : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        linarith
      have hsq : ((d - 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((N : ℝ) + 1) :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hd_sub_r 2).trans_eq
          (by rw [mul_pow, Real.sq_sqrt hN1_pos.le]; norm_num)
      have hN28 : (28 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 28 ≤ N by omega)
      rw [div_le_one (by positivity)]; linarith
    have hkw := kleitman_winston_container_bound (distTwoGraph I') hδ0 hδ1 hm1 hmn
      (fun U hUm ↦ by
        obtain ⟨w, hw⟩ := exists_high_degree_in_distTwoGraph I' hfree hdeg
          (lt_of_lt_of_le hm1 hUm) (hm_big.trans (Nat.mul_le_mul_right (d - 1) hUm))
        refine ⟨w, le_trans ?_ hw⟩
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))
          (Nat.cast_nonneg _)) d
    set r : ℕ := Nat.floor (δ⁻¹ * Real.log ((N : ℝ) / (m : ℝ))) + 1
    have hr_le : (r : ℝ) ≤ 40 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 3) * Real.log ((N : ℝ) + 1) + 1 := by
      have hlog_le : Real.log ((N : ℝ) / (m : ℝ)) ≤ Real.log ((N : ℝ) + 1) :=
        Real.log_le_log (by positivity) <|
          (div_le_div_of_nonneg_left hN_pos.le one_pos (by exact_mod_cast hm1)).trans (by linarith)
      have hδ_inv : δ⁻¹ ≤ 40 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 3) := by
        dsimp only [δ]; rw [inv_div]
        have hsub_sq : (d : ℝ) ^ 2 / 4 ≤ ((d - 1 : ℕ) : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hd_sub_ge_half 2
          linarith [show ((d : ℝ) / 2) ^ 2 = (d : ℝ) ^ 2 / 4 by ring]
        have hcube_sq : ((N : ℝ) + 1) ^ ((2 : ℝ) / 3) ≤ (d : ℝ) ^ 2 := by
          calc ((N : ℝ) + 1) ^ ((2 : ℝ) / 3)
              = (((N : ℝ) + 1) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hN1_pos.le]; norm_num
            _ ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hd_cube.le 2
        have hden_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) ^ 2 := by
          have : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
          positivity
        rw [div_le_iff₀ hden_pos]
        have hN_mul : ((N : ℝ) + 1) ^ ((1 : ℝ) / 3) * ((N : ℝ) + 1) ^ ((2 : ℝ) / 3) =
            (N : ℝ) + 1 := by rw [← Real.rpow_add hN1_pos]; norm_num
        have h40 : 10 * ((N : ℝ) + 1) ≤
            40 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 3) * ((d - 1 : ℕ) : ℝ) ^ 2 := by
          calc 10 * ((N : ℝ) + 1)
              = 40 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 3) * (((N : ℝ) + 1) ^ ((2 : ℝ) / 3) / 4) := by
                  linarith [hN_mul]
            _ ≤ 40 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 3) * ((d : ℝ) ^ 2 / 4) := by gcongr
            _ ≤ 40 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 3) * ((d - 1 : ℕ) : ℝ) ^ 2 := by gcongr
        linarith
      have hfl : (Nat.floor (δ⁻¹ * Real.log ((N : ℝ) / (m : ℝ))) : ℝ) ≤
          δ⁻¹ * Real.log ((N : ℝ) / (m : ℝ)) :=
        Nat.floor_le (mul_nonneg (inv_nonneg.mpr hδ0.le)
          (Real.log_nonneg ((one_le_div (by positivity)).mpr (by exact_mod_cast hmn))))
      have hmul : δ⁻¹ * Real.log ((N : ℝ) / (m : ℝ)) ≤
          40 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 3) * Real.log ((N : ℝ) + 1) :=
        (mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hδ0.le)).trans
          (mul_le_mul_of_nonneg_right hδ_inv (Real.log_nonneg (by linarith)))
      dsimp only [r]; push_cast; linarith
    have hterm1 : ∀ j ≤ min r d, (N.choose j : ℝ) ≤ Real.exp (5800 * Real.sqrt ((N : ℝ) + 1)) := by
      intro j hj
      have hch : (N.choose j : ℝ) ≤ ((N : ℝ) + 1) ^ r := by
        exact_mod_cast ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)).trans <|
          (Nat.descFactorial_eq_factorial_mul_choose N j ▸ Nat.descFactorial_le_pow N j).trans <|
          (Nat.pow_le_pow_left (Nat.le_succ N) j).trans <|
          Nat.pow_le_pow_right (Nat.succ_pos N) (hj.trans (min_le_left r d)))
      refine hch.trans ?_
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hN1_pos, mul_comm]
      apply Real.exp_le_exp.mpr
      have hlog_nn : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
      have hlog_sq : Real.log ((N : ℝ) + 1) ^ 2 ≤ 144 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 6) := by
        calc Real.log ((N : ℝ) + 1) ^ 2
            ≤ (12 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 12)) ^ 2 :=
              pow_le_pow_left₀ hlog_nn (log_le_twelve_rpow_one_twelfth hN1_pos) 2
          _ = 144 * (((N : ℝ) + 1) ^ ((1 : ℝ) / 12)) ^ (2 : ℕ) := by ring
          _ = 144 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 6) := by
              rw [← Real.rpow_natCast (((N : ℝ) + 1) ^ ((1 : ℝ) / 12)) 2,
                ← Real.rpow_mul hN1_pos.le]; norm_num
      have hpow_half : ((N : ℝ) + 1) ^ ((1 : ℝ) / 3) * ((N : ℝ) + 1) ^ ((1 : ℝ) / 6) =
          Real.sqrt ((N : ℝ) + 1) := by rw [← Real.rpow_add hN1_pos, Real.sqrt_eq_rpow]; norm_num
      have h1 : (r : ℝ) * Real.log ((N : ℝ) + 1) ≤
          40 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 3) * Real.log ((N : ℝ) + 1) ^ 2 +
            Real.log ((N : ℝ) + 1) := by
        have := mul_le_mul_of_nonneg_right hr_le hlog_nn; linarith
      have h2 : 40 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 3) * Real.log ((N : ℝ) + 1) ^ 2 ≤
          5760 * Real.sqrt ((N : ℝ) + 1) :=
        (mul_le_mul_of_nonneg_left hlog_sq (by positivity)).trans_eq (by linarith [hpow_half])
      linarith [log_le_two_mul_sqrt hN1_pos]
    have hterm2 : ∀ j : ℕ, (m.choose (d - j) : ℝ) ≤ Real.exp (100 * Real.sqrt ((N : ℝ) + 1)) := by
      intro j; set t : ℕ := d - j
      rcases eq_or_ne t 0 with ht0 | ht0
      · rw [ht0, Nat.choose_zero_right, Nat.cast_one]; exact Real.one_le_exp (by positivity)
      · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
        have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
        have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
        have hm_ub : (m : ℝ) ≤ 5 * ((N : ℝ) + 1) / (d : ℝ) := by
          have h2 : ((2 * N / (d - 1) : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self (2 * N) (d - 1)
          have h3 := (mul_le_mul_of_nonneg_left hd_sub_ge_half (Nat.cast_nonneg _)).trans h2
          have h4 : ((2 * N / (d - 1) : ℕ) : ℝ) ≤ 4 * ((N : ℝ) + 1) / (d : ℝ) := by
            rw [le_div_iff₀ hd_pos]; linarith
          have h1_le : (1 : ℝ) ≤ ((N : ℝ) + 1) / (d : ℝ) := by
            rw [one_le_div hd_pos]
            have hN28 : (28 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 28 ≤ N by omega)
            have hsq_le_half : Real.sqrt ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) / 4 := by
              rw [Real.sqrt_le_left (by positivity)]; nlinarith
            linarith
          have hsum5 : 4 * ((N : ℝ) + 1) / (d : ℝ) + ((N : ℝ) + 1) / (d : ℝ) =
              5 * ((N : ℝ) + 1) / (d : ℝ) := by ring
          dsimp only [m]; push_cast; linarith
        refine (choose_le_exp_mul_div_pow ht1).trans ?_
        have hbase_pos : 0 < Real.exp 1 * (m : ℝ) / (t : ℝ) := by positivity
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos, mul_comm]
        apply Real.exp_le_exp.mpr
        have hstep1 : (t : ℝ) * Real.log (Real.exp 1 * (m : ℝ) / (t : ℝ)) ≤
            2 * Real.sqrt (Real.exp 1 * (m : ℝ) * (t : ℝ)) := by
          calc (t : ℝ) * Real.log (Real.exp 1 * (m : ℝ) / (t : ℝ))
              ≤ (t : ℝ) * (2 * Real.sqrt (Real.exp 1 * (m : ℝ) / (t : ℝ))) :=
                mul_le_mul_of_nonneg_left (log_le_two_mul_sqrt hbase_pos) ht_pos.le
            _ = 2 * (Real.sqrt ((t : ℝ) ^ 2) * Real.sqrt (Real.exp 1 * (m : ℝ) / (t : ℝ))) := by
                rw [Real.sqrt_sq ht_pos.le]; ring
            _ = 2 * Real.sqrt ((t : ℝ) ^ 2 * (Real.exp 1 * (m : ℝ) / (t : ℝ))) := by
                rw [Real.sqrt_mul (sq_nonneg _)]
            _ = 2 * Real.sqrt (Real.exp 1 * (m : ℝ) * (t : ℝ)) := by
                congr 2; field_simp [ht_pos.ne']
        have hmt_le : (m : ℝ) * (t : ℝ) ≤ 5 * ((N : ℝ) + 1) := by
          have ht_r : (t : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d j
          exact (mul_le_mul hm_ub ht_r ht_pos.le (by positivity)).trans_eq
            (div_mul_cancel₀ _ hd_pos.ne')
        have hexp1_le4 : Real.exp 1 ≤ 4 := by
          have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
            linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
          have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
            calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
              _ ≤ Real.exp (-1 / 2) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
              _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; norm_num
          rw [Real.exp_neg] at h2
          have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos 1).le
          rw [inv_mul_cancel₀ (Real.exp_pos 1).ne'] at h3
          linarith
        have hrad_le : Real.exp 1 * (m : ℝ) * (t : ℝ) ≤ 25 * ((N : ℝ) + 1) := by
          calc Real.exp 1 * (m : ℝ) * (t : ℝ) = Real.exp 1 * ((m : ℝ) * (t : ℝ)) := by ring
            _ ≤ 4 * (5 * ((N : ℝ) + 1)) :=
                mul_le_mul hexp1_le4 hmt_le (by positivity) (by norm_num)
            _ ≤ 25 * ((N : ℝ) + 1) := by linarith
        have h2 : Real.sqrt (25 * ((N : ℝ) + 1)) = 5 * Real.sqrt ((N : ℝ) + 1) := by
          rw [Real.sqrt_mul (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
        exact hstep1.trans (by linarith [Real.sqrt_le_sqrt hrad_le])
    have hkw_r : ((distTwoGraph I').nIndepSetCount d : ℝ) ≤
        ∑ j ∈ Finset.range (min r d + 1), (N.choose j : ℝ) * (m.choose (d - j) : ℝ) := by
      have : ((distTwoGraph I').nIndepSetCount d : ℝ) ≤
          ((∑ j ∈ Finset.range (min r d + 1), N.choose j * m.choose (d - j) : ℕ) : ℝ) := by
        exact_mod_cast hkw
      simpa only [Nat.cast_sum, Nat.cast_mul] using this
    have hsum_le : ∑ j ∈ Finset.range (min r d + 1), (N.choose j : ℝ) * (m.choose (d - j) : ℝ) ≤
        ((min r d + 1 : ℕ) : ℝ) * Real.exp (5900 * Real.sqrt ((N : ℝ) + 1)) := by
      calc ∑ j ∈ Finset.range (min r d + 1), (N.choose j : ℝ) * (m.choose (d - j) : ℝ)
          ≤ ∑ _j ∈ Finset.range (min r d + 1),
              (Real.exp (5800 * Real.sqrt ((N : ℝ) + 1)) *
                Real.exp (100 * Real.sqrt ((N : ℝ) + 1))) :=
            Finset.sum_le_sum fun j hj ↦
              mul_le_mul (hterm1 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
                (hterm2 j) (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = ((min r d + 1 : ℕ) : ℝ) * Real.exp (5900 * Real.sqrt ((N : ℝ) + 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Real.exp_add]; congr 3; ring
    have hlen_le : ((min r d + 1 : ℕ) : ℝ) ≤ Real.exp (100 * Real.sqrt ((N : ℝ) + 1)) := by
      have h1 : ((min r d + 1 : ℕ) : ℝ) ≤ (d : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (min_le_right r d) 1
      linarith [Real.add_one_le_exp (100 * Real.sqrt ((N : ℝ) + 1))]
    calc ((distTwoGraph I').nIndepSetCount d : ℝ)
        ≤ ((min r d + 1 : ℕ) : ℝ) * Real.exp (5900 * Real.sqrt ((N : ℝ) + 1)) :=
          hkw_r.trans hsum_le
      _ ≤ Real.exp (100 * Real.sqrt ((N : ℝ) + 1)) * Real.exp (5900 * Real.sqrt ((N : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hlen_le (Real.exp_pos _).le
      _ = Real.exp (6000 * Real.sqrt ((N : ℝ) + 1)) := by rw [← Real.exp_add]; congr 1; ring

private lemma card_c4FreeSubgraphs_top_succ_le (n : ℕ) :
    ((c4FreeSubgraphs (⊤ : SimpleGraph (Fin (n + 1)))).card : ℝ) ≤
      Real.exp (6004 * Real.sqrt ((n : ℝ) + 1)) *
        ((c4FreeSubgraphs (⊤ : SimpleGraph (Fin n))).card : ℝ) := by
  classical
  let fiber (v : Fin (n + 1)) (I' : SimpleGraph (Fin n)) (d : ℕ) :
      Finset (SimpleGraph (Fin (n + 1))) :=
    (c4FreeSubgraphs (⊤ : SimpleGraph (Fin (n + 1)))).filter fun I ↦
      I.degree v = d ∧ (∀ u : Fin (n + 1), d ≤ I.degree u) ∧ I.comap v.succAbove = I'
  have hcover : c4FreeSubgraphs (⊤ : SimpleGraph (Fin (n + 1))) ⊆
      (Finset.univ : Finset (Fin (n + 1))).biUnion fun v ↦
        (c4FreeSubgraphs (⊤ : SimpleGraph (Fin n))).biUnion fun I' ↦
          (Finset.range (n + 1)).biUnion fun d ↦ fiber v I' d := by
    intro I hI
    obtain ⟨v, _, hv_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (n + 1)))
      (fun u ↦ I.degree u) Finset.univ_nonempty
    rw [Finset.mem_biUnion]; refine ⟨v, Finset.mem_univ v, ?_⟩
    rw [Finset.mem_biUnion]; refine ⟨I.comap v.succAbove, ?_, ?_⟩
    · rw [mem_c4FreeSubgraphs_iff] at hI ⊢
      refine ⟨le_top, fun ⟨c⟩ ↦ hI.2 ⟨{
        toHom := { toFun := fun i ↦ v.succAbove (c i), map_rel' := fun hadj ↦ c.toHom.map_rel hadj }
        injective' := v.succAbove_right_injective.comp c.injective }⟩⟩
    · rw [Finset.mem_biUnion]
      refine ⟨I.degree v, Finset.mem_range.mpr (by
        have := I.degree_lt_card_verts v; simpa using this), ?_⟩
      rw [Finset.mem_filter]
      exact ⟨hI, rfl, fun u ↦ hv_min u (Finset.mem_univ u), rfl⟩
  have hfiber_le : ∀ v : Fin (n + 1), ∀ I' ∈ c4FreeSubgraphs (⊤ : SimpleGraph (Fin n)),
      ∀ d ∈ Finset.range (n + 1),
      ((fiber v I' d).card : ℝ) ≤ Real.exp (6000 * Real.sqrt ((n : ℝ) + 1)) := by
    intro v I' hI' d _
    by_cases hne : (fiber v I' d).Nonempty
    · obtain ⟨I₀, hI₀⟩ := hne
      simp only [fiber, Finset.mem_filter, mem_c4FreeSubgraphs_iff] at hI₀
      obtain ⟨⟨_, hI₀_free⟩, hI₀_degv, hI₀_min, hI₀_comap⟩ := hI₀
      have hd_ub : (d : ℝ) ≤ 2 * Real.sqrt ((n : ℝ) + 1) + 1 := by
        have hreiman := card_edgeFinset_le_reiman_of_free_cycleGraph_four
          (by simp : 1 ≤ Fintype.card (Fin (n + 1))) hI₀_free
        simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hreiman
        have hsum_deg : (n + 1) * d ≤ 2 * I₀.edgeFinset.card := by
          rw [← I₀.sum_degrees_eq_twice_card_edges]
          calc (n + 1) * d = ∑ _u : Fin (n + 1), d := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            _ ≤ ∑ u : Fin (n + 1), I₀.degree u := Finset.sum_le_sum fun u _ ↦ hI₀_min u
        have hsum_r : ((n : ℝ) + 1) * (d : ℝ) ≤ 2 * (I₀.edgeFinset.card : ℝ) := by
          exact_mod_cast hsum_deg
        have hsqrt : Real.sqrt (4 * ((n : ℝ) + 1) - 3) ≤ 2 * Real.sqrt ((n : ℝ) + 1) := by
          calc Real.sqrt (4 * ((n : ℝ) + 1) - 3)
              ≤ Real.sqrt (4 * ((n : ℝ) + 1)) := Real.sqrt_le_sqrt (by linarith)
            _ = 2 * Real.sqrt ((n : ℝ) + 1) := by
                rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
                  Real.sqrt_sq (by norm_num)]
        have h2e : 2 * (I₀.edgeFinset.card : ℝ) ≤
            ((n : ℝ) + 1) * (2 * Real.sqrt ((n : ℝ) + 1) + 1) := by
          have := mul_le_mul_of_nonneg_left
            (by linarith : 1 + Real.sqrt (4 * ((n : ℝ) + 1) - 3) ≤ 1 + 2 * Real.sqrt ((n : ℝ) + 1))
            (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) / 2)
          linarith
        nlinarith [show (0 : ℝ) < (n : ℝ) + 1 by positivity]
      have hI'_deg : ∀ u : Fin n, d - 1 ≤ I'.degree u := fun u ↦ by
        have hu_min : d ≤ I₀.degree (v.succAbove u) := hI₀_min (v.succAbove u)
        have hsub : (I₀.neighborFinset (v.succAbove u)).erase v ⊆
            (I'.neighborFinset u).image v.succAbove := fun w hw ↦ by
          simp only [Finset.mem_erase, mem_neighborFinset, Finset.mem_image] at hw ⊢
          obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hw.1
          exact ⟨a, by rw [← hI₀_comap]; exact hw.2, rfl⟩
        have hle := Finset.pred_card_le_card_erase.trans
          ((Finset.card_le_card hsub).trans Finset.card_image_le)
        rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hle
        omega
      have hcard_le : (fiber v I' d).card ≤ (distTwoGraph I').nIndepSetCount d := by
        rw [indepSetCount_eq_card_indepSetFinset]
        refine Finset.card_le_card_of_injOn
          (fun I ↦ Finset.univ.filter fun u : Fin n ↦ I.Adj v (v.succAbove u))
          (fun I hI ↦ ?_) (fun I₁ hI₁ I₂ hI₂ heq ↦ ?_)
        · simp only [Finset.mem_coe, fiber, Finset.mem_filter, mem_c4FreeSubgraphs_iff] at hI
          rw [Finset.mem_coe, mem_indepSetFinset_iff, isNIndepSet_iff]
          refine ⟨fun a ha b hb hab hadj ↦ ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            obtain ⟨_, w, haw, hbw⟩ := hadj
            rw [← hI.2.2.2] at haw hbw
            have hcn := free_cycleGraph_four_iff_card_commonNeighbors_le_one.mp hI.1.2
              (v.succAbove_right_injective.ne hab)
            have hv_mem : v ∈ I.neighborFinset (v.succAbove a) ∩ I.neighborFinset (v.succAbove b) :=
              Finset.mem_inter.mpr ⟨(I.mem_neighborFinset _ _).mpr ha.symm,
                (I.mem_neighborFinset _ _).mpr hb.symm⟩
            have hw_mem : v.succAbove w ∈
                I.neighborFinset (v.succAbove a) ∩ I.neighborFinset (v.succAbove b) :=
              Finset.mem_inter.mpr ⟨(I.mem_neighborFinset _ _).mpr haw,
                (I.mem_neighborFinset _ _).mpr hbw⟩
            exact (v.succAbove_ne w) (Finset.card_le_one.mp hcn _ hw_mem _ hv_mem)
          · have hbij : (Finset.univ.filter fun u : Fin n ↦ I.Adj v (v.succAbove u)).card =
                (I.neighborFinset v).card := by
              refine Finset.card_bij (fun u _ ↦ v.succAbove u) (fun u hu ↦ ?_)
                (fun _ _ _ _ h ↦ v.succAbove_right_injective h) (fun w hw ↦ ?_)
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
                exact (I.mem_neighborFinset v _).mpr hu
              · rw [mem_neighborFinset] at hw
                obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq (I.ne_of_adj hw).symm
                exact ⟨u, by simp [hw], rfl⟩
            rw [hbij, card_neighborFinset_eq_degree, hI.2.1]
        · simp only [Finset.mem_coe, fiber, Finset.mem_filter] at hI₁ hI₂
          ext x y
          by_cases hx : x = v
          · subst hx
            by_cases hy : y = x
            · subst hy; simp
            · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hy
              have := Finset.ext_iff.mp heq u; simpa using this
          · by_cases hy : y = v
            · subst hy
              obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hx
              have := Finset.ext_iff.mp heq u; simpa [adj_comm] using this
            · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hx
              obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hy
              have h1 : I₁.Adj (v.succAbove a) (v.succAbove b) ↔ I'.Adj a b := by
                rw [← hI₁.2.2.2]; rfl
              have h2 : I₂.Adj (v.succAbove a) (v.succAbove b) ↔ I'.Adj a b := by
                rw [← hI₂.2.2.2]; rfl
              exact h1.trans h2.symm
      have hkw := indepSetCount_distTwoGraph_le_exp_sqrt I' (mem_c4FreeSubgraphs_iff.mp hI').2
        hI'_deg (by simpa [Fintype.card_fin] using hd_ub)
      have hcard_r : ((fiber v I' d).card : ℝ) ≤ ((distTwoGraph I').nIndepSetCount d : ℝ) := by
        exact_mod_cast hcard_le
      simpa [Fintype.card_fin] using hcard_r.trans hkw
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      exact (Real.exp_pos _).le
  have hcard_nat : (c4FreeSubgraphs (⊤ : SimpleGraph (Fin (n + 1)))).card ≤
      ∑ v : Fin (n + 1), ∑ I' ∈ c4FreeSubgraphs (⊤ : SimpleGraph (Fin n)),
        ∑ d ∈ Finset.range (n + 1), (fiber v I' d).card :=
    (Finset.card_le_card hcover).trans <|
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
  have hcard_r : ((c4FreeSubgraphs (⊤ : SimpleGraph (Fin (n + 1)))).card : ℝ) ≤
      ((n : ℝ) + 1) ^ 2 * Real.exp (6000 * Real.sqrt ((n : ℝ) + 1)) *
        ((c4FreeSubgraphs (⊤ : SimpleGraph (Fin n))).card : ℝ) := by
    have h1 : ((c4FreeSubgraphs (⊤ : SimpleGraph (Fin (n + 1)))).card : ℝ) ≤
        ∑ v : Fin (n + 1), ∑ I' ∈ c4FreeSubgraphs (⊤ : SimpleGraph (Fin n)),
          ∑ d ∈ Finset.range (n + 1), ((fiber v I' d).card : ℝ) := by
      have : ((c4FreeSubgraphs (⊤ : SimpleGraph (Fin (n + 1)))).card : ℝ) ≤
          ((∑ v : Fin (n + 1), ∑ I' ∈ c4FreeSubgraphs (⊤ : SimpleGraph (Fin n)),
            ∑ d ∈ Finset.range (n + 1), (fiber v I' d).card : ℕ) : ℝ) := by
        exact_mod_cast hcard_nat
      simpa only [Nat.cast_sum] using this
    refine h1.trans ?_
    calc ∑ v : Fin (n + 1), ∑ I' ∈ c4FreeSubgraphs (⊤ : SimpleGraph (Fin n)),
            ∑ d ∈ Finset.range (n + 1), ((fiber v I' d).card : ℝ)
        ≤ ∑ _v : Fin (n + 1), ∑ _I' ∈ c4FreeSubgraphs (⊤ : SimpleGraph (Fin n)),
            ∑ _d ∈ Finset.range (n + 1), Real.exp (6000 * Real.sqrt ((n : ℝ) + 1)) :=
          Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun I' hI' ↦
            Finset.sum_le_sum fun d hd ↦ hfiber_le v I' hI' d hd
      _ = ((n : ℝ) + 1) ^ 2 * Real.exp (6000 * Real.sqrt ((n : ℝ) + 1)) *
            ((c4FreeSubgraphs (⊤ : SimpleGraph (Fin n))).card : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range,
            nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
  have hsq_le_exp : ((n : ℝ) + 1) ^ 2 ≤ Real.exp (4 * Real.sqrt ((n : ℝ) + 1)) := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [← Real.exp_log (pow_pos hpos 2), Real.log_pow]
    apply Real.exp_le_exp.mpr
    have hlog := log_le_two_mul_sqrt hpos; push_cast; linarith
  calc ((c4FreeSubgraphs (⊤ : SimpleGraph (Fin (n + 1)))).card : ℝ)
      ≤ ((n : ℝ) + 1) ^ 2 * Real.exp (6000 * Real.sqrt ((n : ℝ) + 1)) *
          ((c4FreeSubgraphs (⊤ : SimpleGraph (Fin n))).card : ℝ) := hcard_r
    _ ≤ Real.exp (4 * Real.sqrt ((n : ℝ) + 1)) * Real.exp (6000 * Real.sqrt ((n : ℝ) + 1)) *
          ((c4FreeSubgraphs (⊤ : SimpleGraph (Fin n))).card : ℝ) := by gcongr
    _ = Real.exp (6004 * Real.sqrt ((n : ℝ) + 1)) *
          ((c4FreeSubgraphs (⊤ : SimpleGraph (Fin n))).card : ℝ) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma card_c4FreeSubgraphs_top_le_exp (n : ℕ) :
    ((c4FreeSubgraphs (⊤ : SimpleGraph (Fin n))).card : ℝ) ≤
      Real.exp (6004 * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  induction n with
  | zero =>
    have hcard : (c4FreeSubgraphs (⊤ : SimpleGraph (Fin 0))).card = 1 := by
      have heq : c4FreeSubgraphs (⊤ : SimpleGraph (Fin 0)) = {⊥} := by
        ext I; simp only [mem_c4FreeSubgraphs_iff, Finset.mem_singleton]
        refine ⟨fun _ ↦ Subsingleton.elim I ⊥, fun h ↦ h ▸ ?_⟩
        exact mem_c4FreeSubgraphs_iff.mp (bot_mem_c4FreeSubgraphs _)
      rw [heq, Finset.card_singleton]
    simp [hcard]
  | succ n ih =>
    have hmul : ((c4FreeSubgraphs (⊤ : SimpleGraph (Fin (n + 1)))).card : ℝ) ≤
        Real.exp (6004 * (Real.sqrt ((n : ℝ) + 1) + (n : ℝ) ^ ((3 : ℝ) / 2))) := by
      calc ((c4FreeSubgraphs (⊤ : SimpleGraph (Fin (n + 1)))).card : ℝ)
          ≤ Real.exp (6004 * Real.sqrt ((n : ℝ) + 1)) *
              Real.exp (6004 * (n : ℝ) ^ ((3 : ℝ) / 2)) :=
            (card_c4FreeSubgraphs_top_succ_le n).trans
              (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)
        _ = Real.exp (6004 * (Real.sqrt ((n : ℝ) + 1) + (n : ℝ) ^ ((3 : ℝ) / 2))) := by
            rw [← Real.exp_add]; congr 1; ring
    refine hmul.trans (Real.exp_le_exp.mpr ?_)
    have hexp : Real.sqrt ((n : ℝ) + 1) + (n : ℝ) ^ ((3 : ℝ) / 2) ≤
        ((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
      push_cast
      have hr : ((n : ℝ) + 1) ^ ((3 : ℝ) / 2) = ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) := by
        rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
          Real.rpow_add (by positivity), Real.rpow_one]
      have hn_le : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) * Real.sqrt ((n : ℝ) + 1) := by
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
          have hrn : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
            rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
              Real.rpow_add hn_pos, Real.rpow_one]
          rw [hrn]; exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hn_pos.le
      linarith
    linarith

/-- **Kleitman–Winston Enumeration Bound for $C_4$-Free Graphs**: there exists an absolute
constant $c_0 > 0$ such that for every integer $n \ge 1$, the number of $C_4$-free graphs on
`Fin n` satisfies
$$\log_2 |\mathcal{I}_{C_4}(K_n)| \le c_0\, n^{3/2}.$$ -/
theorem exists_logb_card_c4FreeSubgraphs_top_le :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ n : ℕ, 1 ≤ n →
      Real.logb 2 ((c4FreeSubgraphs (⊤ : SimpleGraph (Fin n))).card : ℝ) ≤
        c₀ * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  refine ⟨12008, by norm_num, fun n _ ↦ ?_⟩
  have hpos : (0 : ℝ) < ((c4FreeSubgraphs (⊤ : SimpleGraph (Fin n))).card : ℝ) :=
    Nat.cast_pos.mpr (card_c4FreeSubgraphs_pos _)
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 2)]
  rw [Real.logb_le_iff_le_rpow (by norm_num) hpos, Real.rpow_def_of_pos (by norm_num)]
  refine (card_c4FreeSubgraphs_top_le_exp n).trans (Real.exp_le_exp.mpr ?_)
  have hrpow_nn : (0 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  nlinarith

end C4FreeEnumeration

/-! ### 4. Concrete Witnesses -/

section Witnesses

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Concrete witness: the Erdős–Rényi polarity graph over $\mathbb{F}_2$ (on $7$ vertices) is
$C_4$-free. -/
theorem free_cycleGraph_four_erdosRenyiPolarityGraph_two :
    (cycleGraph 4).Free (erdosRenyiPolarityGraph 2) :=
  free_cycleGraph_four_erdosRenyiPolarityGraph 2

/-- Concrete witness: the Erdős–Rényi polarity graph over $\mathbb{F}_2$ has at least $7$ edges. -/
theorem seven_le_card_edgeFinset_erdosRenyiPolarityGraph_two :
    7 ≤ (erdosRenyiPolarityGraph 2).edgeFinset.card := by
  simpa using card_edgeFinset_erdosRenyiPolarityGraph_ge 2

/-- Concrete witness: the edgeless graph on `Fin 2` has exactly `1` $C_4$-free spanning subgraph. -/
theorem card_c4FreeSubgraphs_bot_fin_two :
    (c4FreeSubgraphs (⊥ : SimpleGraph (Fin 2))).card = 1 := by
  have heq : c4FreeSubgraphs (⊥ : SimpleGraph (Fin 2)) = {⊥} := by
    ext I; simp only [mem_c4FreeSubgraphs_iff, Finset.mem_singleton, le_bot_iff]
    refine ⟨fun h ↦ h.1, fun h ↦ ?_⟩
    subst h
    exact ⟨rfl, (mem_c4FreeSubgraphs_iff.mp (bot_mem_c4FreeSubgraphs (⊥ : SimpleGraph (Fin 2)))).2⟩
  rw [heq, Finset.card_singleton]

/-- Concrete witness: $K_4$ is not $C_4$-free, so `c4FreeSubgraphs (⊤ : SimpleGraph (Fin 4))` has
strictly fewer than `2 ^ 6` graphs (the total number of graphs on `Fin 4`). -/
theorem card_c4FreeSubgraphs_top_fin_four_lt :
    (c4FreeSubgraphs (⊤ : SimpleGraph (Fin 4))).card < 2 ^ 6 := by
  have hnot_mem : (⊤ : SimpleGraph (Fin 4)) ∉ c4FreeSubgraphs (⊤ : SimpleGraph (Fin 4)) := by
    rw [mem_c4FreeSubgraphs_iff]
    rintro ⟨_, hfree⟩
    exact hfree ⟨{ toHom := Hom.ofLE (le_top : cycleGraph 4 ≤ ⊤)
                   injective' := Function.injective_id }⟩
  have hss : c4FreeSubgraphs (⊤ : SimpleGraph (Fin 4)) ⊂ Finset.univ := by
    rw [Finset.ssubset_univ_iff]; intro huniv; exact hnot_mem (huniv ▸ Finset.mem_univ _)
  have hlt := Finset.card_lt_card hss
  have hcard_all : Fintype.card (SimpleGraph (Fin 4)) = 2 ^ 6 := by
    classical
    have hcard_e : Fintype.card (⊤ : SimpleGraph (Fin 4)).edgeSet = 6 := by
      rw [card_edgeSet]; decide
    have hequiv : SimpleGraph (Fin 4) ≃ ((⊤ : SimpleGraph (Fin 4)).edgeSet → Bool) :=
      { toFun := fun G e ↦ decide (e.1 ∈ G.edgeSet)
        invFun := fun f ↦ SimpleGraph.fromEdgeSet {e | ∃ h : e ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet,
          f ⟨e, h⟩ = true}
        left_inv := fun G ↦ by
          ext u v
          simp only [fromEdgeSet_adj, Set.mem_ofPred_eq, decide_eq_true_eq, mem_edgeSet,
            top_adj, exists_prop]
          exact ⟨fun ⟨⟨_, h⟩, _⟩ ↦ h, fun h ↦ ⟨⟨G.ne_of_adj h, h⟩, G.ne_of_adj h⟩⟩
        right_inv := fun f ↦ by
          funext ⟨e, he⟩
          induction e using Sym2.ind with
          | _ u v =>
            have huv : u ≠ v := by simpa [mem_edgeSet] using he
            simp [huv] }
    rw [Fintype.card_congr hequiv, Fintype.card_fun, Fintype.card_bool, hcard_e]
  simpa [Finset.card_univ, hcard_all] using hlt

end Witnesses

end SimpleGraph
