module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Star

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Stem-Free Spanning Trees, HISTs, Parent Trees, and Non-Adjacent Degree Invariants

Foundational definitions and algebraic properties for homeomorphically irreducible spanning trees
(HISTs), `[2, k]`-spanning trees (`[2, k]`-STs), rooted parent-pointer trees, and two-vertex
non-adjacent degree-sum and degree-product invariants on simple graphs:

1. **Non-adjacent degree invariants (`SimpleGraph.sigmaTwoNat`, `SimpleGraph.sigmaTwo`,
   `SimpleGraph.piTwoNat`, `SimpleGraph.piTwo`)**: minimum degree sum `σ₂(G)` and minimum degree
   product `π₂(G)` over pairs of distinct non-adjacent vertices, valued in `WithTop ℕ` and
   `WithTop ℝ` without decidability assumptions (`⊤` precisely when `G = ⊤`), with exact
   lower-bound, attainment, monotonicity, and isomorphism-invariance characterizations in terms of
   both neighborhood `ncard` and `SimpleGraph.degree`.
2. **Stem-free trees and HISTs (`SimpleGraph.IsStemFreeTree`,
   `SimpleGraph.IsSpanningStemFreeTree`, `SimpleGraph.IsHIST`)**: trees without vertices of degree
   in `[2, k]`, spanning `[2, k]`-trees of `G`, and homeomorphically irreducible spanning trees
   (`k = 2`), together with finite-degree characterizations, parameter monotonicity, isomorphism
   transfer, star-tree existence on complete graphs, and non-existence on `cycleGraph 4`.
3. **Directed-parent spanning trees (`PaperLib.SimpleGraph.parentTree`)**: simple graphs generated
   by directing every non-root vertex `v ≠ r` to a parent `p v`, with tree-hood under any
   well-founded strictly decreasing height function and exact neighborhood and `ncard` formulas.
4. **Minimum-degree coefficient (`SimpleGraph.stemFreeConst`)**: the real constant
   `c_k = √(k(k - 1)(k + 2√(2k) + 2))`, its square and factored identities, exact value `c_2 = 4`,
   monotonicity bounds `4 ≤ c_k` and `2 < c_k`, and strict cubic lower bounds `k³ < c_k²` and
   `√(k³) < c_k` for `2 ≤ k`.

## Main declarations

- `SimpleGraph.sigmaTwoNat`, `SimpleGraph.sigmaTwo`, `SimpleGraph.piTwoNat`, `SimpleGraph.piTwo`
- `SimpleGraph.sigmaTwo_eq_top_iff`, `SimpleGraph.le_sigmaTwo_iff_ncard`,
  `SimpleGraph.le_sigmaTwo_iff`, `SimpleGraph.sigmaTwo_eq_coe_iff_ncard`,
  `SimpleGraph.sigmaTwo_eq_coe_iff`, `SimpleGraph.sigmaTwo_mono`, `SimpleGraph.Iso.sigmaTwo_eq`
- `SimpleGraph.piTwo_eq_top_iff`, `SimpleGraph.le_piTwo_iff_ncard`, `SimpleGraph.le_piTwo_iff`,
  `SimpleGraph.piTwo_eq_coe_iff_ncard`, `SimpleGraph.piTwo_eq_coe_iff`, `SimpleGraph.piTwo_mono`,
  `SimpleGraph.Iso.piTwo_eq`
- `SimpleGraph.IsStemFreeTree`, `SimpleGraph.IsSpanningStemFreeTree`, `SimpleGraph.IsHIST`,
  `SimpleGraph.isSpanningStemFreeTree_two_iff_isHIST`,
  `SimpleGraph.isStemFreeTree_iff_degree_eq_one_or_le`,
  `SimpleGraph.isStemFreeTree_starGraph`, `SimpleGraph.not_exists_isHIST_cycleGraph_four`
- `PaperLib.SimpleGraph.parentTree`, `SimpleGraph.parentTree_le`,
  `SimpleGraph.isTree_parentTree_of_lt`, `SimpleGraph.neighborSet_parentTree_root`,
  `SimpleGraph.notMem_children_parentTree_of_ne`, `SimpleGraph.neighborSet_parentTree_of_ne`,
  `SimpleGraph.ncard_neighborSet_parentTree_root`, `SimpleGraph.ncard_neighborSet_parentTree_of_ne`
- `SimpleGraph.stemFreeConst`, `SimpleGraph.stemFreeConst_eq_mul`, `SimpleGraph.stemFreeConst_sq`,
  `SimpleGraph.stemFreeConst_two`, `SimpleGraph.four_le_stemFreeConst`,
  `SimpleGraph.two_lt_stemFreeConst`, `SimpleGraph.cube_lt_stemFreeConst_sq`,
  `SimpleGraph.sqrt_cube_lt_stemFreeConst`
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Non-Adjacent Degree-Sum and Degree-Product Invariants -/

section DegreeInvariants

variable {V W : Type*}

/-- Minimum degree sum `σ₂(G) ∈ WithTop ℕ` over all pairs of distinct non-adjacent vertices of a
finite simple graph `G`, equal to `⊤` when `G` is complete. -/
noncomputable def sigmaTwoNat (G : SimpleGraph V) [Fintype V] : WithTop ℕ := by
  classical
  exact (((Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦
    p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2).image
    fun p ↦ (G.neighborSet p.1).ncard + (G.neighborSet p.2).ncard).min

/-- Real-valued minimum non-adjacent degree sum `σ₂(G) ∈ WithTop ℝ`, equal to `⊤` when `G` is
complete. -/
noncomputable def sigmaTwo (G : SimpleGraph V) [Fintype V] : WithTop ℝ :=
  G.sigmaTwoNat.map (Nat.cast : ℕ → ℝ)

/-- Minimum degree product `π₂(G) ∈ WithTop ℕ` over all pairs of distinct non-adjacent vertices of
a finite simple graph `G`, equal to `⊤` when `G` is complete. -/
noncomputable def piTwoNat (G : SimpleGraph V) [Fintype V] : WithTop ℕ := by
  classical
  exact (((Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦
    p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2).image
    fun p ↦ (G.neighborSet p.1).ncard * (G.neighborSet p.2).ncard).min

/-- Real-valued minimum non-adjacent degree product `π₂(G) ∈ WithTop ℝ`, equal to `⊤` when `G` is
complete. -/
noncomputable def piTwo (G : SimpleGraph V) [Fintype V] : WithTop ℝ :=
  G.piTwoNat.map (Nat.cast : ℕ → ℝ)

private noncomputable def nonAdjMin (G : SimpleGraph V) [Fintype V] (f : V → V → ℕ) :
    WithTop ℕ := by
  classical
  exact (((Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦
    p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2).image fun p ↦ f p.1 p.2).min

section FiniteGraph

variable [Fintype V] {G H : SimpleGraph V}

/-- Definitional unfolding of `SimpleGraph.sigmaTwo` as the real cast of `sigmaTwoNat`. -/
theorem sigmaTwo_def : G.sigmaTwo = G.sigmaTwoNat.map (Nat.cast : ℕ → ℝ) := rfl

/-- Definitional unfolding of `SimpleGraph.piTwo` as the real cast of `SimpleGraph.piTwoNat`. -/
theorem piTwo_def : G.piTwo = G.piTwoNat.map (Nat.cast : ℕ → ℝ) := rfl

private lemma sigmaTwoNat_eq_nonAdjMin :
    G.sigmaTwoNat = nonAdjMin G fun u v ↦ (G.neighborSet u).ncard + (G.neighborSet v).ncard := rfl

private lemma piTwoNat_eq_nonAdjMin :
    G.piTwoNat = nonAdjMin G fun u v ↦ (G.neighborSet u).ncard * (G.neighborSet v).ncard := rfl

private lemma nonAdjMin_eq_top_iff {f : V → V → ℕ} : nonAdjMin G f = ⊤ ↔ G = ⊤ := by
  classical
  simp only [nonAdjMin, Finset.min_eq_top, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
  refine ⟨fun h ↦ ?_, fun h p _ ↦ ?_⟩
  · ext u v
    simp only [top_adj]
    refine ⟨Adj.ne, fun hne ↦ by_contra fun hnadj ↦ ?_⟩
    exact @h (u, v) (Finset.mem_product.mpr ⟨Finset.mem_univ u, Finset.mem_univ v⟩) ⟨hne, hnadj⟩
  · subst h; simp

private lemma le_nonAdjMin_iff {f : V → V → ℕ} {m : ℕ} :
    (m : WithTop ℕ) ≤ nonAdjMin G f ↔ ∀ u v : V, u ≠ v → ¬ G.Adj u v → m ≤ f u v := by
  classical
  simp only [nonAdjMin, Finset.le_min_iff, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, true_and, Prod.exists]
  exact ⟨fun h u v hne hnadj ↦ WithTop.coe_le_coe.mp (h (f u v) ⟨u, v, ⟨hne, hnadj⟩, rfl⟩),
    fun h _ ⟨u, v, ⟨hne, hnadj⟩, heq⟩ ↦ heq ▸ WithTop.coe_le_coe.mpr (h u v hne hnadj)⟩

private lemma nonAdjMin_le_of_not_adj {f : V → V → ℕ} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    nonAdjMin G f ≤ ((f u v : ℕ) : WithTop ℕ) := by
  classical
  exact Finset.min_le (Finset.mem_image.mpr ⟨(u, v),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ u, Finset.mem_univ v⟩,
      hne, hnadj⟩, rfl⟩)

private lemma map_nonAdjMin_le_of_not_adj {f : V → V → ℕ} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    (nonAdjMin G f).map (Nat.cast : ℕ → ℝ) ≤ ((f u v : ℝ) : WithTop ℝ) := by
  have h := nonAdjMin_le_of_not_adj (f := f) hne hnadj
  cases hs : nonAdjMin G f with
  | top =>
    rw [hs] at h
    exact absurd h (WithTop.coe_lt_top _).not_ge
  | coe m =>
    rw [hs] at h
    simp only [WithTop.map_coe, WithTop.coe_le_coe]
    exact Nat.cast_le.mpr (WithTop.coe_le_coe.mp h)

private lemma le_map_nonAdjMin_iff {f : V → V → ℕ} {r : ℝ} :
    (r : WithTop ℝ) ≤ (nonAdjMin G f).map (Nat.cast : ℕ → ℝ) ↔
      ∀ u v : V, u ≠ v → ¬ G.Adj u v → r ≤ (f u v : ℝ) := by
  classical
  cases h : nonAdjMin G f with
  | top =>
    have htop : G = ⊤ := nonAdjMin_eq_top_iff.mp h
    subst htop
    simp only [WithTop.map_top, le_top, top_adj, not_not, true_iff]
    intro u v hne heq
    exact absurd heq hne
  | coe m =>
    have hall := le_nonAdjMin_iff.mp (h.symm.le : (m : WithTop ℕ) ≤ nonAdjMin G f)
    obtain ⟨⟨u₀, v₀⟩, hp₀, hm₀⟩ := Finset.mem_image.mp (Finset.mem_of_min h)
    obtain ⟨-, hne₀, hnadj₀⟩ := Finset.mem_filter.mp hp₀
    simp only [WithTop.map_coe, WithTop.coe_le_coe]
    refine ⟨fun hr u v hne hnadj ↦ hr.trans (Nat.cast_le.mpr (hall u v hne hnadj)), fun hr ↦ ?_⟩
    exact hm₀ ▸ hr u₀ v₀ hne₀ hnadj₀

private lemma map_nonAdjMin_eq_coe_iff {f : V → V → ℕ} {r : ℝ} :
    (nonAdjMin G f).map (Nat.cast : ℕ → ℝ) = (r : WithTop ℝ) ↔
      (∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ (f u v : ℝ) = r) ∧
        ∀ u v : V, u ≠ v → ¬ G.Adj u v → r ≤ (f u v : ℝ) := by
  classical
  refine ⟨fun heq ↦ ?_, fun ⟨⟨u₀, v₀, hne₀, hnadj₀, heq₀⟩, hall⟩ ↦ ?_⟩
  · have hle : (r : WithTop ℝ) ≤ (nonAdjMin G f).map (Nat.cast : ℕ → ℝ) := heq.symm.le
    cases hs : nonAdjMin G f with
    | top =>
      rw [hs, WithTop.map_top] at heq
      exact absurd heq WithTop.top_ne_coe
    | coe m =>
      obtain ⟨⟨u₀, v₀⟩, hp₀, hm₀⟩ := Finset.mem_image.mp (Finset.mem_of_min hs)
      obtain ⟨-, hne₀, hnadj₀⟩ := Finset.mem_filter.mp hp₀
      rw [hs, WithTop.map_coe, WithTop.coe_inj] at heq
      refine ⟨⟨u₀, v₀, hne₀, hnadj₀, ?_⟩, le_map_nonAdjMin_iff.mp hle⟩
      rw [← heq, ← hm₀]
  · exact le_antisymm
      (heq₀ ▸ map_nonAdjMin_le_of_not_adj (f := f) hne₀ hnadj₀)
      (le_map_nonAdjMin_iff.mpr hall)

/-- `SimpleGraph.sigmaTwoNat` equals `⊤` if and only if `G` is the complete graph `⊤`. -/
theorem sigmaTwoNat_eq_top_iff : G.sigmaTwoNat = ⊤ ↔ G = ⊤ := by
  rw [sigmaTwoNat_eq_nonAdjMin, nonAdjMin_eq_top_iff]

/-- `SimpleGraph.sigmaTwo` equals `⊤` if and only if `G` is the complete graph `⊤`. -/
theorem sigmaTwo_eq_top_iff : G.sigmaTwo = ⊤ ↔ G = ⊤ := by
  rw [sigmaTwo_def, WithTop.map_eq_top_iff, sigmaTwoNat_eq_top_iff]

/-- `SimpleGraph.piTwoNat` equals `⊤` if and only if `G` is the complete graph `⊤`. -/
theorem piTwoNat_eq_top_iff : G.piTwoNat = ⊤ ↔ G = ⊤ := by
  rw [piTwoNat_eq_nonAdjMin, nonAdjMin_eq_top_iff]

/-- `SimpleGraph.piTwo` equals `⊤` if and only if `G` is the complete graph `⊤`. -/
theorem piTwo_eq_top_iff : G.piTwo = ⊤ ↔ G = ⊤ := by
  rw [piTwo_def, WithTop.map_eq_top_iff, piTwoNat_eq_top_iff]

/-- On a complete graph `⊤`, `SimpleGraph.sigmaTwoNat` is `⊤`. -/
@[simp]
theorem sigmaTwoNat_top : (⊤ : SimpleGraph V).sigmaTwoNat = ⊤ :=
  sigmaTwoNat_eq_top_iff.mpr rfl

/-- On a complete graph `⊤`, `SimpleGraph.sigmaTwo` is `⊤`. -/
@[simp]
theorem sigmaTwo_top : (⊤ : SimpleGraph V).sigmaTwo = ⊤ :=
  sigmaTwo_eq_top_iff.mpr rfl

/-- On a complete graph `⊤`, `SimpleGraph.piTwoNat` is `⊤`. -/
@[simp]
theorem piTwoNat_top : (⊤ : SimpleGraph V).piTwoNat = ⊤ :=
  piTwoNat_eq_top_iff.mpr rfl

/-- On a complete graph `⊤`, `SimpleGraph.piTwo` is `⊤`. -/
@[simp]
theorem piTwo_top : (⊤ : SimpleGraph V).piTwo = ⊤ :=
  piTwo_eq_top_iff.mpr rfl

/-- Neighborhood-cardinality lower-bound characterization of `SimpleGraph.sigmaTwoNat`. -/
theorem le_sigmaTwoNat_iff_ncard {m : ℕ} :
    (m : WithTop ℕ) ≤ G.sigmaTwoNat ↔
      ∀ u v : V, u ≠ v → ¬ G.Adj u v →
        m ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard := by
  rw [sigmaTwoNat_eq_nonAdjMin, le_nonAdjMin_iff]

/-- Upper bound on `SimpleGraph.sigmaTwoNat` from a distinct non-adjacent vertex pair in terms of
neighborhood cardinalities. -/
theorem sigmaTwoNat_le_of_not_adj_ncard {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.sigmaTwoNat ≤ (((G.neighborSet u).ncard + (G.neighborSet v).ncard : ℕ) : WithTop ℕ) := by
  rw [sigmaTwoNat_eq_nonAdjMin]
  exact nonAdjMin_le_of_not_adj hne hnadj

/-- Neighborhood-cardinality lower-bound characterization of `SimpleGraph.sigmaTwo` for any real
threshold `r : ℝ`. -/
theorem le_sigmaTwo_iff_ncard {r : ℝ} :
    (r : WithTop ℝ) ≤ G.sigmaTwo ↔
      ∀ u v : V, u ≠ v → ¬ G.Adj u v →
        r ≤ ((G.neighborSet u).ncard + (G.neighborSet v).ncard : ℝ) := by
  rw [sigmaTwo_def, sigmaTwoNat_eq_nonAdjMin, le_map_nonAdjMin_iff]
  simp only [Nat.cast_add]

/-- Upper bound on `SimpleGraph.sigmaTwo` from a distinct non-adjacent vertex pair in terms of
neighborhood cardinalities. -/
theorem sigmaTwo_le_of_not_adj_ncard {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.sigmaTwo ≤ (((G.neighborSet u).ncard + (G.neighborSet v).ncard : ℝ) : WithTop ℝ) := by
  rw [sigmaTwo_def, sigmaTwoNat_eq_nonAdjMin]
  simpa only [Nat.cast_add] using
    (map_nonAdjMin_le_of_not_adj (G := G)
      (f := fun a b ↦ (G.neighborSet a).ncard + (G.neighborSet b).ncard) hne hnadj)

/-- Exact finite-value characterization of `SimpleGraph.sigmaTwo` in terms of neighborhood
cardinalities. -/
theorem sigmaTwo_eq_coe_iff_ncard {r : ℝ} :
    G.sigmaTwo = (r : WithTop ℝ) ↔
      (∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧
        ((G.neighborSet u).ncard + (G.neighborSet v).ncard : ℝ) = r) ∧
        ∀ u v : V, u ≠ v → ¬ G.Adj u v →
          r ≤ ((G.neighborSet u).ncard + (G.neighborSet v).ncard : ℝ) := by
  rw [sigmaTwo_def, sigmaTwoNat_eq_nonAdjMin, map_nonAdjMin_eq_coe_iff]
  simp only [Nat.cast_add]

/-- Neighborhood-cardinality lower-bound characterization of `SimpleGraph.piTwoNat`. -/
theorem le_piTwoNat_iff_ncard {m : ℕ} :
    (m : WithTop ℕ) ≤ G.piTwoNat ↔
      ∀ u v : V, u ≠ v → ¬ G.Adj u v →
        m ≤ (G.neighborSet u).ncard * (G.neighborSet v).ncard := by
  rw [piTwoNat_eq_nonAdjMin, le_nonAdjMin_iff]

/-- Upper bound on `SimpleGraph.piTwoNat` from a distinct non-adjacent vertex pair in terms of
neighborhood cardinalities. -/
theorem piTwoNat_le_of_not_adj_ncard {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.piTwoNat ≤ (((G.neighborSet u).ncard * (G.neighborSet v).ncard : ℕ) : WithTop ℕ) := by
  rw [piTwoNat_eq_nonAdjMin]
  exact nonAdjMin_le_of_not_adj hne hnadj

/-- Neighborhood-cardinality lower-bound characterization of `SimpleGraph.piTwo` for any real
threshold `r : ℝ`. -/
theorem le_piTwo_iff_ncard {r : ℝ} :
    (r : WithTop ℝ) ≤ G.piTwo ↔
      ∀ u v : V, u ≠ v → ¬ G.Adj u v →
        r ≤ ((G.neighborSet u).ncard * (G.neighborSet v).ncard : ℝ) := by
  rw [piTwo_def, piTwoNat_eq_nonAdjMin, le_map_nonAdjMin_iff]
  simp only [Nat.cast_mul]

/-- Upper bound on `SimpleGraph.piTwo` from a distinct non-adjacent vertex pair in terms of
neighborhood cardinalities. -/
theorem piTwo_le_of_not_adj_ncard {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.piTwo ≤ (((G.neighborSet u).ncard * (G.neighborSet v).ncard : ℝ) : WithTop ℝ) := by
  rw [piTwo_def, piTwoNat_eq_nonAdjMin]
  simpa only [Nat.cast_mul] using
    (map_nonAdjMin_le_of_not_adj (G := G)
      (f := fun a b ↦ (G.neighborSet a).ncard * (G.neighborSet b).ncard) hne hnadj)

/-- Exact finite-value characterization of `SimpleGraph.piTwo` in terms of neighborhood
cardinalities. -/
theorem piTwo_eq_coe_iff_ncard {r : ℝ} :
    G.piTwo = (r : WithTop ℝ) ↔
      (∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧
        ((G.neighborSet u).ncard * (G.neighborSet v).ncard : ℝ) = r) ∧
        ∀ u v : V, u ≠ v → ¬ G.Adj u v →
          r ≤ ((G.neighborSet u).ncard * (G.neighborSet v).ncard : ℝ) := by
  rw [piTwo_def, piTwoNat_eq_nonAdjMin, map_nonAdjMin_eq_coe_iff]
  simp only [Nat.cast_mul]

private lemma map_nonAdjMin_mono {f g : V → V → ℕ} (hle : G ≤ H)
    (hfg : ∀ u v, f u v ≤ g u v) :
    (nonAdjMin G f).map (Nat.cast : ℕ → ℝ) ≤ (nonAdjMin H g).map (Nat.cast : ℕ → ℝ) := by
  cases hs : nonAdjMin G f with
  | top =>
    have htop : H = ⊤ := eq_top_iff.mpr ((nonAdjMin_eq_top_iff.mp hs).symm.le.trans hle)
    rw [nonAdjMin_eq_top_iff.mpr htop]
  | coe m =>
    rw [WithTop.map_coe]
    refine le_map_nonAdjMin_iff.mpr fun u v hne hnadj ↦ ?_
    have hm := (le_nonAdjMin_iff.mp (hs.symm.le : (m : WithTop ℕ) ≤ nonAdjMin G f)) u v hne
      (fun hadj ↦ hnadj (hle hadj))
    exact Nat.cast_le.mpr (hm.trans (hfg u v))

/-- Adding edges to a finite simple graph can only increase `σ₂`. -/
theorem sigmaTwo_mono (hle : G ≤ H) : G.sigmaTwo ≤ H.sigmaTwo :=
  map_nonAdjMin_mono hle fun u v ↦
    Nat.add_le_add (Set.ncard_le_ncard (neighborSet_mono hle u))
      (Set.ncard_le_ncard (neighborSet_mono hle v))

/-- Adding edges to a finite simple graph can only increase `π₂`. -/
theorem piTwo_mono (hle : G ≤ H) : G.piTwo ≤ H.piTwo :=
  map_nonAdjMin_mono hle fun u v ↦
    Nat.mul_le_mul (Set.ncard_le_ncard (neighborSet_mono hle u))
      (Set.ncard_le_ncard (neighborSet_mono hle v))

end FiniteGraph

section FiniteGraphDecidable

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Degree lower-bound characterization of `SimpleGraph.sigmaTwoNat`. -/
theorem le_sigmaTwoNat_iff {m : ℕ} :
    (m : WithTop ℕ) ≤ G.sigmaTwoNat ↔
      ∀ u v : V, u ≠ v → ¬ G.Adj u v → m ≤ G.degree u + G.degree v := by
  simp [le_sigmaTwoNat_iff_ncard]

/-- Upper bound on `SimpleGraph.sigmaTwoNat` from a distinct non-adjacent vertex pair. -/
theorem sigmaTwoNat_le_of_not_adj {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.sigmaTwoNat ≤ ((G.degree u + G.degree v : ℕ) : WithTop ℕ) := by
  simpa using sigmaTwoNat_le_of_not_adj_ncard hne hnadj

/-- Degree lower-bound characterization of `SimpleGraph.sigmaTwo` for any `r : ℝ`. -/
@[simp, grind =]
theorem le_sigmaTwo_iff {r : ℝ} :
    (r : WithTop ℝ) ≤ G.sigmaTwo ↔
      ∀ u v : V, u ≠ v → ¬ G.Adj u v → r ≤ (G.degree u + G.degree v : ℝ) := by
  simp [le_sigmaTwo_iff_ncard]

/-- Upper bound on `SimpleGraph.sigmaTwo` from a distinct non-adjacent vertex pair. -/
theorem sigmaTwo_le_of_not_adj {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.sigmaTwo ≤ ((G.degree u + G.degree v : ℝ) : WithTop ℝ) := by
  simpa using sigmaTwo_le_of_not_adj_ncard hne hnadj

/-- Exact finite-value characterization of `SimpleGraph.sigmaTwo` in terms of vertex degrees. -/
theorem sigmaTwo_eq_coe_iff {r : ℝ} :
    G.sigmaTwo = (r : WithTop ℝ) ↔
      (∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ (G.degree u + G.degree v : ℝ) = r) ∧
        ∀ u v : V, u ≠ v → ¬ G.Adj u v → r ≤ (G.degree u + G.degree v : ℝ) := by
  simp [sigmaTwo_eq_coe_iff_ncard]

/-- Degree lower-bound characterization of `SimpleGraph.piTwoNat`. -/
theorem le_piTwoNat_iff {m : ℕ} :
    (m : WithTop ℕ) ≤ G.piTwoNat ↔
      ∀ u v : V, u ≠ v → ¬ G.Adj u v → m ≤ G.degree u * G.degree v := by
  simp [le_piTwoNat_iff_ncard]

/-- Upper bound on `SimpleGraph.piTwoNat` from a distinct non-adjacent vertex pair. -/
theorem piTwoNat_le_of_not_adj {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.piTwoNat ≤ ((G.degree u * G.degree v : ℕ) : WithTop ℕ) := by
  simpa using piTwoNat_le_of_not_adj_ncard hne hnadj

/-- Degree lower-bound characterization of `SimpleGraph.piTwo` for any `r : ℝ`. -/
@[simp, grind =]
theorem le_piTwo_iff {r : ℝ} :
    (r : WithTop ℝ) ≤ G.piTwo ↔
      ∀ u v : V, u ≠ v → ¬ G.Adj u v → r ≤ (G.degree u * G.degree v : ℝ) := by
  simp [le_piTwo_iff_ncard]

/-- Upper bound on `SimpleGraph.piTwo` from a distinct non-adjacent vertex pair. -/
theorem piTwo_le_of_not_adj {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.piTwo ≤ ((G.degree u * G.degree v : ℝ) : WithTop ℝ) := by
  simpa using piTwo_le_of_not_adj_ncard hne hnadj

/-- Exact finite-value characterization of `SimpleGraph.piTwo` in terms of vertex degrees. -/
theorem piTwo_eq_coe_iff {r : ℝ} :
    G.piTwo = (r : WithTop ℝ) ↔
      (∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ (G.degree u * G.degree v : ℝ) = r) ∧
        ∀ u v : V, u ≠ v → ¬ G.Adj u v → r ≤ (G.degree u * G.degree v : ℝ) := by
  simp [piTwo_eq_coe_iff_ncard]

end FiniteGraphDecidable

section IsoInvariants

variable [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}

private lemma Iso.ncard_neighborSet_eq {V' W' : Type*} {H₁ : SimpleGraph V'}
    {H₂ : SimpleGraph W'} (e : H₁ ≃g H₂) (u : V') :
    (H₁.neighborSet u).ncard = (H₂.neighborSet (e u)).ncard :=
  Nat.card_congr (e.mapNeighborSet u)

private lemma Iso.nonAdjMin_le {f : V → V → ℕ} {f' : W → W → ℕ} (e : G ≃g G')
    (hf : ∀ u v, f u v = f' (e u) (e v)) : nonAdjMin G f ≤ nonAdjMin G' f' := by
  cases hs : nonAdjMin G f with
  | top =>
    have hG : G = ⊤ := nonAdjMin_eq_top_iff.mp hs
    have hG' : G' = ⊤ := by
      ext x y
      simp only [top_adj]
      refine ⟨Adj.ne, fun hne ↦ ?_⟩
      have hadj : (⊤ : SimpleGraph V).Adj (e.symm x) (e.symm y) := e.symm.injective.ne hne
      rw [← hG] at hadj
      simpa using e.map_rel_iff.mpr hadj
    rw [nonAdjMin_eq_top_iff.mpr hG']
  | coe m =>
    refine le_nonAdjMin_iff.mpr fun x y hne hnadj ↦ ?_
    have hm := (le_nonAdjMin_iff.mp (hs.symm.le : (m : WithTop ℕ) ≤ nonAdjMin G f))
      (e.symm x) (e.symm y) (e.symm.injective.ne hne)
      (fun h ↦ hnadj (by simpa using e.map_rel_iff.mpr h))
    simpa [hf (e.symm x) (e.symm y)] using hm

/-- Graph isomorphisms preserve `σ₂` in `WithTop ℕ`. -/
theorem Iso.sigmaTwoNat_eq (e : G ≃g G') : G.sigmaTwoNat = G'.sigmaTwoNat := by
  rw [sigmaTwoNat_eq_nonAdjMin, sigmaTwoNat_eq_nonAdjMin]
  exact le_antisymm
    (e.nonAdjMin_le fun u v ↦ by rw [e.ncard_neighborSet_eq, e.ncard_neighborSet_eq])
    (e.symm.nonAdjMin_le fun x y ↦ by rw [e.symm.ncard_neighborSet_eq, e.symm.ncard_neighborSet_eq])

/-- Graph isomorphisms preserve `σ₂`. -/
theorem Iso.sigmaTwo_eq (e : G ≃g G') : G.sigmaTwo = G'.sigmaTwo := by
  rw [sigmaTwo_def, sigmaTwo_def, e.sigmaTwoNat_eq]

/-- Graph isomorphisms preserve `π₂` in `WithTop ℕ`. -/
theorem Iso.piTwoNat_eq (e : G ≃g G') : G.piTwoNat = G'.piTwoNat := by
  rw [piTwoNat_eq_nonAdjMin, piTwoNat_eq_nonAdjMin]
  exact le_antisymm
    (e.nonAdjMin_le fun u v ↦ by rw [e.ncard_neighborSet_eq, e.ncard_neighborSet_eq])
    (e.symm.nonAdjMin_le fun x y ↦ by rw [e.symm.ncard_neighborSet_eq, e.symm.ncard_neighborSet_eq])

/-- Graph isomorphisms preserve `π₂`. -/
theorem Iso.piTwo_eq (e : G ≃g G') : G.piTwo = G'.piTwo := by
  rw [piTwo_def, piTwo_def, e.piTwoNat_eq]

end IsoInvariants

end DegreeInvariants

/-! ### 2. Stem-Free Trees (`[2, k]`-Trees), `[2, k]`-Spanning Trees, and HISTs -/

section StemFreeTrees

variable {V W : Type*}

/-- A simple graph `T` is a `[2, k]`-stem-free tree if `T` is a tree and no vertex `v` of `T` has
neighborhood cardinality in the interval `[2, k]`. -/
def IsStemFreeTree (k : ℕ) (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ ∀ v : V, ¬ (2 ≤ (T.neighborSet v).ncard ∧ (T.neighborSet v).ncard ≤ k)

/-- A subgraph `T` of `G` is a `[2, k]`-spanning tree (`[2, k]`-ST) of `G` if `T ≤ G` and `T` is
a `[2, k]`-stem-free tree. -/
def IsSpanningStemFreeTree (k : ℕ) (G T : SimpleGraph V) : Prop :=
  T ≤ G ∧ T.IsStemFreeTree k

/-- A subgraph `T` of `G` is a homeomorphically irreducible spanning tree (HIST) of `G` if `T ≤ G`,
`T` is a tree, and no vertex of `T` has neighborhood cardinality `2`. -/
def IsHIST (G T : SimpleGraph V) : Prop :=
  T ≤ G ∧ T.IsTree ∧ ∀ v : V, (T.neighborSet v).ncard ≠ 2

/-- Definitional unfolding of `SimpleGraph.IsStemFreeTree`. -/
theorem isStemFreeTree_def (k : ℕ) (T : SimpleGraph V) :
    T.IsStemFreeTree k =
      (T.IsTree ∧ ∀ v : V, ¬ (2 ≤ (T.neighborSet v).ncard ∧ (T.neighborSet v).ncard ≤ k)) := rfl

/-- Definitional unfolding of `SimpleGraph.IsSpanningStemFreeTree`. -/
theorem isSpanningStemFreeTree_def (k : ℕ) (G T : SimpleGraph V) :
    G.IsSpanningStemFreeTree k T = (T ≤ G ∧ T.IsStemFreeTree k) := rfl

/-- Definitional unfolding of `SimpleGraph.IsHIST`. -/
theorem isHIST_def (G T : SimpleGraph V) :
    G.IsHIST T = (T ≤ G ∧ T.IsTree ∧ ∀ v : V, (T.neighborSet v).ncard ≠ 2) := rfl

/-- Equivalence characterization of `SimpleGraph.IsStemFreeTree`. -/
@[simp, grind =]
theorem isStemFreeTree_iff {k : ℕ} {T : SimpleGraph V} :
    T.IsStemFreeTree k ↔
      T.IsTree ∧ ∀ v : V, ¬ (2 ≤ (T.neighborSet v).ncard ∧ (T.neighborSet v).ncard ≤ k) := Iff.rfl

/-- Equivalence characterization of `SimpleGraph.IsSpanningStemFreeTree`. -/
@[simp, grind =]
theorem isSpanningStemFreeTree_iff {k : ℕ} {G T : SimpleGraph V} :
    G.IsSpanningStemFreeTree k T ↔ T ≤ G ∧ T.IsStemFreeTree k := Iff.rfl

/-- Equivalence characterization of `SimpleGraph.IsHIST`. -/
@[simp, grind =]
theorem isHIST_iff {G T : SimpleGraph V} :
    G.IsHIST T ↔ T ≤ G ∧ T.IsTree ∧ ∀ v : V, (T.neighborSet v).ncard ≠ 2 := Iff.rfl

/-- At `k = 2`, `[2, 2]`-spanning trees are identical to homeomorphically irreducible spanning
trees. -/
theorem isSpanningStemFreeTree_two_iff_isHIST {G T : SimpleGraph V} :
    G.IsSpanningStemFreeTree 2 T ↔ G.IsHIST T := by
  simp only [isSpanningStemFreeTree_iff, isStemFreeTree_iff, isHIST_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  omega

/-- Decreasing `k` relaxes the `[2, k]`-stem-free condition on a tree. -/
theorem IsStemFreeTree.anti {k₁ k₂ : ℕ} {T : SimpleGraph V} (hk : k₁ ≤ k₂)
    (hT : T.IsStemFreeTree k₂) : T.IsStemFreeTree k₁ :=
  ⟨hT.1, fun v ⟨h2, hle⟩ ↦ hT.2 v ⟨h2, hle.trans hk⟩⟩

/-- Every `[2, k₂]`-spanning tree of `G` is also a `[2, k₁]`-spanning tree for `k₁ ≤ k₂`. -/
theorem IsSpanningStemFreeTree.anti {k₁ k₂ : ℕ} {G T : SimpleGraph V} (hk : k₁ ≤ k₂)
    (hT : G.IsSpanningStemFreeTree k₂ T) : G.IsSpanningStemFreeTree k₁ T :=
  ⟨hT.1, hT.2.anti hk⟩

/-- Every `[2, k]`-spanning tree of `G` remains a `[2, k]`-spanning tree of any supergraph
`H ≥ G`. -/
theorem IsSpanningStemFreeTree.mono {k : ℕ} {G H T : SimpleGraph V} (hle : G ≤ H)
    (hT : G.IsSpanningStemFreeTree k T) : H.IsSpanningStemFreeTree k T :=
  ⟨hT.1.trans hle, hT.2⟩

/-- Every HIST of `G` remains a HIST of any supergraph `H ≥ G`. -/
theorem IsHIST.mono {G H T : SimpleGraph V} (hle : G ≤ H) (hT : G.IsHIST T) : H.IsHIST T :=
  ⟨hT.1.trans hle, hT.2⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsStemFreeTree`. -/
theorem Iso.isStemFreeTree_iff {k : ℕ} {T : SimpleGraph V} {T' : SimpleGraph W} (e : T ≃g T') :
    T.IsStemFreeTree k ↔ T'.IsStemFreeTree k := by
  refine ⟨fun ⟨ht, hd⟩ ↦ ⟨e.isTree_iff.mp ht, fun w ↦ ?_⟩,
    fun ⟨ht, hd⟩ ↦ ⟨e.isTree_iff.mpr ht, fun v ↦ ?_⟩⟩
  · have hnc : (T'.neighborSet w).ncard = (T.neighborSet (e.symm w)).ncard :=
      Nat.card_congr (e.symm.mapNeighborSet w)
    rw [hnc]; exact hd (e.symm w)
  · have hnc : (T.neighborSet v).ncard = (T'.neighborSet (e v)).ncard :=
      Nat.card_congr (e.mapNeighborSet v)
    rw [hnc]; exact hd (e v)

/-- Graph isomorphisms preserve the existence of a `[2, k]`-spanning tree. -/
theorem Iso.exists_isSpanningStemFreeTree_iff {k : ℕ} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') :
    (∃ T, G.IsSpanningStemFreeTree k T) ↔ ∃ T', G'.IsSpanningStemFreeTree k T' := by
  refine ⟨fun ⟨T, hle, hT⟩ ↦ ?_, fun ⟨T', hle', hT'⟩ ↦ ?_⟩
  · let T' : SimpleGraph W := T.map e.toEquiv.toEmbedding
    have eT : T ≃g T' := Iso.map e.toEquiv T
    refine ⟨T', ?_, eT.isStemFreeTree_iff.mp hT⟩
    intro x y hadj
    obtain ⟨_, u, v, huv, rfl, rfl⟩ := hadj
    exact e.map_rel_iff.mpr (hle huv)
  · let T : SimpleGraph V := T'.map e.symm.toEquiv.toEmbedding
    have eT : T' ≃g T := Iso.map e.symm.toEquiv T'
    refine ⟨T, ?_, eT.isStemFreeTree_iff.mp hT'⟩
    intro x y hadj
    obtain ⟨_, u, v, huv, rfl, rfl⟩ := hadj
    exact e.symm.map_rel_iff.mpr (hle' huv)

/-- Graph isomorphisms preserve the existence of a HIST. -/
theorem Iso.exists_isHIST_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    (∃ T, G.IsHIST T) ↔ ∃ T', G'.IsHIST T' := by
  simp_rw [← isSpanningStemFreeTree_two_iff_isHIST]
  exact e.exists_isSpanningStemFreeTree_iff

section FiniteDegree

variable [Fintype V] {G T : SimpleGraph V}

/-- Degree characterization of `SimpleGraph.IsStemFreeTree` on a finite vertex type. -/
theorem isStemFreeTree_iff_degree [DecidableRel T.Adj] {k : ℕ} :
    T.IsStemFreeTree k ↔ T.IsTree ∧ ∀ v : V, ¬ (2 ≤ T.degree v ∧ T.degree v ≤ k) := by
  simp [isStemFreeTree_iff]

/-- Degree characterization of `SimpleGraph.IsHIST` on a finite vertex type. -/
theorem isHIST_iff_degree [DecidableRel T.Adj] :
    G.IsHIST T ↔ T ≤ G ∧ T.IsTree ∧ ∀ v : V, T.degree v ≠ 2 := by
  simp [isHIST_iff]

/-- On a finite vertex set of cardinality at least `2`, a tree `T` is `[2, k]`-stem-free if and
only if every vertex has degree `1` or degree at least `k + 1`. -/
theorem isStemFreeTree_iff_degree_eq_one_or_le [DecidableRel T.Adj] {k : ℕ}
    (hcard : 2 ≤ Fintype.card V) :
    T.IsStemFreeTree k ↔ T.IsTree ∧ ∀ v : V, T.degree v = 1 ∨ k + 1 ≤ T.degree v := by
  rw [isStemFreeTree_iff_degree]
  refine and_congr_right fun hT ↦ forall_congr' fun v ↦ ?_
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos : 1 ≤ T.degree v :=
    Nat.succ_le_of_lt (lt_of_lt_of_le hT.connected.preconnected.minDegree_pos_of_nontrivial
      (T.minDegree_le_degree v))
  omega

/-- On a finite vertex set of cardinality at least `2`, a spanning tree `T ≤ G` is a HIST if and
only if every vertex of `T` has degree `1` or degree at least `3`. -/
theorem isHIST_iff_degree_eq_one_or_three_le [DecidableRel T.Adj] (hcard : 2 ≤ Fintype.card V) :
    G.IsHIST T ↔ T ≤ G ∧ T.IsTree ∧ ∀ v : V, T.degree v = 1 ∨ 3 ≤ T.degree v := by
  rw [← isSpanningStemFreeTree_two_iff_isHIST, isSpanningStemFreeTree_iff,
    isStemFreeTree_iff_degree_eq_one_or_le hcard]

/-- A star graph `starGraph c` on a finite type `V` is a `[2, k]`-stem-free tree whenever
`Fintype.card V ≤ 2` or `k + 2 ≤ Fintype.card V`. -/
theorem isStemFreeTree_starGraph {k : ℕ} (c : V)
    (hcard : Fintype.card V ≤ 2 ∨ k + 2 ≤ Fintype.card V) :
    (starGraph c).IsStemFreeTree k := by
  classical
  rw [isStemFreeTree_iff_degree]
  refine ⟨isTree_starGraph c, fun v ↦ ?_⟩
  by_cases hvc : v = c
  · subst hvc
    rw [degree_starGraph_center]
    omega
  · rw [degree_starGraph_of_ne_center hvc]
    omega

/-- Every complete graph on at least `k + 2` vertices admits a `[2, k]`-spanning tree. -/
theorem exists_isSpanningStemFreeTree_top {k : ℕ} [Nonempty V] (hcard : k + 2 ≤ Fintype.card V) :
    ∃ T : SimpleGraph V, (⊤ : SimpleGraph V).IsSpanningStemFreeTree k T := by
  obtain ⟨c⟩ := ‹Nonempty V›
  exact ⟨starGraph c, le_top, isStemFreeTree_starGraph c (Or.inr hcard)⟩

end FiniteDegree

/-- Positive witness: `⊤ : SimpleGraph (Fin 4)` admits a HIST. -/
theorem exists_isHIST_top_four : ∃ T : SimpleGraph (Fin 4), (⊤ : SimpleGraph (Fin 4)).IsHIST T := by
  simp_rw [← isSpanningStemFreeTree_two_iff_isHIST]
  exact exists_isSpanningStemFreeTree_top (by decide)

/-- Negative witness: `cycleGraph 4` is connected and `2`-regular (`σ₂ = 4`), yet admits no HIST
because every `4`-vertex tree without degree-`2` vertices has a vertex of degree `3`. -/
theorem not_exists_isHIST_cycleGraph_four :
    ¬ ∃ T : SimpleGraph (Fin 4), (cycleGraph 4).IsHIST T := by
  rintro ⟨T, hle, hT, hdeg⟩
  classical
  have hsum : ∑ v : Fin 4, T.degree v = 6 := by
    have he := hT.card_edgeFinset
    have hs := T.sum_degrees_eq_twice_card_edges
    rw [Fintype.card_fin] at he
    omega
  have hbound : ∀ v : Fin 4, T.degree v = 1 := fun v ↦ by
    have : Nontrivial (Fin 4) := inferInstance
    have h1 : 1 ≤ T.degree v :=
      Nat.succ_le_of_lt (lt_of_lt_of_le hT.connected.preconnected.minDegree_pos_of_nontrivial
        (T.minDegree_le_degree v))
    have h2 : T.degree v ≤ (cycleGraph 4).degree v := degree_le_of_le hle
    have hc : (cycleGraph 4).degree v = 2 := by fin_cases v <;> decide
    have hne2 : T.degree v ≠ 2 := by simpa using hdeg v
    omega
  have : ∑ v : Fin 4, T.degree v = 4 := by simp [hbound]
  omega

end StemFreeTrees

end SimpleGraph

/-! ### 3. Directed-Parent Spanning Trees (`PaperLib.SimpleGraph.parentTree`) -/

namespace PaperLib.SimpleGraph

section ParentTreeDef

variable {V : Type*}

/-- The simple graph on `V` obtained by connecting every non-root vertex `v ≠ r` to its assigned
parent `p v` whenever `v ≠ p v`. -/
def parentTree (r : V) (p : V → V) : _root_.SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u ≠ r ∧ p u = v) ∨ (v ≠ r ∧ p v = u))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `PaperLib.SimpleGraph.parentTree`. -/
@[simp, grind =]
theorem parentTree_adj {r : V} {p : V → V} {u v : V} :
    (parentTree r p).Adj u v ↔ u ≠ v ∧ ((u ≠ r ∧ p u = v) ∨ (v ≠ r ∧ p v = u)) := Iff.rfl

end ParentTreeDef

end PaperLib.SimpleGraph

namespace SimpleGraph

section ParentTree

open PaperLib.SimpleGraph

variable {V : Type*}

/-- Definitional unfolding of `PaperLib.SimpleGraph.parentTree`. -/
theorem parentTree_def (r : V) (p : V → V) :
    parentTree r p =
      { Adj := fun u v ↦ u ≠ v ∧ ((u ≠ r ∧ p u = v) ∨ (v ≠ r ∧ p v = u))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- If every non-root vertex `v ≠ r` is adjacent in `G` to `p v`, then `parentTree r p ≤ G`. -/
theorem parentTree_le {G : SimpleGraph V} {r : V} {p : V → V}
    (hp : ∀ v ≠ r, G.Adj v (p v)) : parentTree r p ≤ G := by
  intro u v ⟨_, h⟩
  rcases h with ⟨hur, rfl⟩ | ⟨hvr, rfl⟩
  · exact hp u hur
  · exact (hp v hvr).symm

/-- If `ρ : V → α` into a well-founded linear order strictly decreases along `v ↦ p v` at every
non-root vertex `v ≠ r`, then `parentTree r p` is a tree on `V`. -/
theorem isTree_parentTree_of_lt {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {r : V} {p : V → V} {ρ : V → α} (hρ : ∀ v ≠ r, ρ (p v) < ρ v) :
    (parentTree r p).IsTree := by
  have : Nonempty V := ⟨r⟩
  have hwf : WellFounded (InvImage (· < ·) ρ) := InvImage.wf ρ wellFounded_lt
  have hreach : ∀ v : V, (parentTree r p).Reachable v r := fun v ↦
    hwf.induction (C := fun x ↦ (parentTree r p).Reachable x r) v fun u ih ↦ by
      by_cases hur : u = r
      · subst hur; exact Reachable.rfl
      · have hlt : ρ (p u) < ρ u := hρ u hur
        have hne : u ≠ p u := fun heq ↦ by
          have hlt' := hlt
          rw [← heq] at hlt'
          exact lt_irrefl _ hlt'
        exact (show (parentTree r p).Adj u (p u) from ⟨hne, Or.inl ⟨hur, rfl⟩⟩).reachable.trans
          (ih (p u) hlt)
  refine ⟨⟨fun u v ↦ (hreach u).trans (hreach v).symm⟩,
    isAcyclic_of_forall_adj_le_eq ρ fun v u w huv hvw hleu hlew ↦ ?_⟩
  rcases huv.2 with ⟨_, rfl⟩ | ⟨hur, rfl⟩
  · rcases hvw.2 with ⟨_, rfl⟩ | ⟨hwr, rfl⟩
    · rfl
    · exact absurd (hρ w hwr) (not_lt_of_ge hlew)
  · exact absurd (hρ u hur) (not_lt_of_ge hleu)

/-- The open neighborhood of the root `r` in `parentTree r p` is the set of non-root children of
`r`. -/
theorem neighborSet_parentTree_root (r : V) (p : V → V) :
    (parentTree r p).neighborSet r = {u : V | u ≠ r ∧ p u = r} := by
  ext u
  simp only [mem_neighborSet, parentTree_adj]
  change (r ≠ u ∧ ((r ≠ r ∧ p r = u) ∨ (u ≠ r ∧ p u = r))) ↔ u ≠ r ∧ p u = r
  exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨hrr, _⟩ ↦ absurd rfl hrr) id,
    fun ⟨hur, hpu⟩ ↦ ⟨hur.symm, Or.inr ⟨hur, hpu⟩⟩⟩

/-- Under a strictly decreasing height function `ρ`, the parent `p v` of a non-root vertex `v ≠ r`
is not itself a child of `v`. -/
theorem notMem_children_parentTree_of_ne {α : Type*} [Preorder α] {r v : V}
    {p : V → V} {ρ : V → α} (hρ : ∀ w ≠ r, ρ (p w) < ρ w) (hv : v ≠ r) :
    p v ∉ {u : V | u ≠ r ∧ p u = v} := by
  rintro ⟨hpv, hpp⟩
  have h1 : ρ (p v) < ρ v := hρ v hv
  have h2 : ρ (p (p v)) < ρ (p v) := hρ (p v) hpv
  rw [hpp] at h2
  exact lt_asymm h1 h2

/-- Under a strictly decreasing height function `ρ`, the neighborhood of any non-root vertex
`v ≠ r` in `parentTree r p` consists of its parent `p v` together with its children. -/
theorem neighborSet_parentTree_of_ne {α : Type*} [Preorder α] {r v : V}
    {p : V → V} {ρ : V → α} (hρ : ∀ w ≠ r, ρ (p w) < ρ w) (hv : v ≠ r) :
    (parentTree r p).neighborSet v = insert (p v) {u : V | u ≠ r ∧ p u = v} := by
  ext u
  simp only [mem_neighborSet, parentTree_adj, Set.mem_insert_iff]
  change (v ≠ u ∧ ((v ≠ r ∧ p v = u) ∨ (u ≠ r ∧ p u = v))) ↔ u = p v ∨ (u ≠ r ∧ p u = v)
  refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨_, hpu⟩ ↦ Or.inl hpu.symm) Or.inr, ?_⟩
  rintro (rfl | ⟨hur, hpu⟩)
  · refine ⟨fun hvp ↦ ?_, Or.inl ⟨hv, rfl⟩⟩
    have hlt := hρ v hv
    rw [← hvp] at hlt
    exact lt_irrefl _ hlt
  · refine ⟨fun hvu ↦ ?_, Or.inr ⟨hur, hpu⟩⟩
    have hlt := hρ u hur
    rw [hpu, hvu] at hlt
    exact lt_irrefl _ hlt

/-- Neighborhood cardinality of the root `r` in `parentTree r p`. -/
theorem ncard_neighborSet_parentTree_root (r : V) (p : V → V) :
    ((parentTree r p).neighborSet r).ncard = {u : V | u ≠ r ∧ p u = r}.ncard := by
  rw [neighborSet_parentTree_root]

/-- Under a strictly decreasing height function `ρ` on a finite vertex type, the neighborhood
cardinality of any non-root vertex `v ≠ r` in `parentTree r p` is one plus its number of children.
-/
theorem ncard_neighborSet_parentTree_of_ne [Finite V] {α : Type*} [Preorder α] {r v : V}
    {p : V → V} {ρ : V → α} (hρ : ∀ w ≠ r, ρ (p w) < ρ w) (hv : v ≠ r) :
    ((parentTree r p).neighborSet v).ncard = 1 + {u : V | u ≠ r ∧ p u = v}.ncard := by
  rw [neighborSet_parentTree_of_ne hρ hv,
    Set.ncard_insert_of_notMem (notMem_children_parentTree_of_ne hρ hv) (Set.toFinite _),
    Nat.add_comm]

end ParentTree

/-! ### 4. Minimum-Degree Threshold Coefficient `c_k` -/

section StemFreeConst

/-- The minimum-degree threshold coefficient `c_k = √(k(k - 1)(k + 2√(2k) + 2))` governing the
existence of `[2, k]`-spanning trees. -/
noncomputable def stemFreeConst (k : ℕ) : ℝ :=
  Real.sqrt ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 2 * Real.sqrt (2 * (k : ℝ)) + 2))

/-- Definitional unfolding of `SimpleGraph.stemFreeConst`. -/
theorem stemFreeConst_def (k : ℕ) :
    stemFreeConst k =
      Real.sqrt ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 2 * Real.sqrt (2 * (k : ℝ)) + 2)) := rfl

/-- Exact formula for `c_k²` for all `1 ≤ k`. -/
theorem stemFreeConst_sq {k : ℕ} (hk : 1 ≤ k) :
    stemFreeConst k ^ 2 =
      (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 2 * Real.sqrt (2 * (k : ℝ)) + 2) := by
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  have hrad : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 2 * Real.sqrt (2 * (k : ℝ)) + 2) := by
    positivity
  rw [stemFreeConst_def, Real.sq_sqrt hrad]

/-- Factored form `c_k = √(k - 1) · (k + √(2k))` for all `1 ≤ k`. -/
theorem stemFreeConst_eq_mul {k : ℕ} (hk : 1 ≤ k) :
    stemFreeConst k = Real.sqrt ((k : ℝ) - 1) * ((k : ℝ) + Real.sqrt (2 * (k : ℝ))) := by
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  have hk0 : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
  have hprod : 0 ≤ Real.sqrt ((k : ℝ) - 1) * ((k : ℝ) + Real.sqrt (2 * (k : ℝ))) := by positivity
  rw [stemFreeConst_def, ← Real.sqrt_sq hprod]
  congr 1
  have hsq1 : Real.sqrt ((k : ℝ) - 1) ^ 2 = (k : ℝ) - 1 := Real.sq_sqrt hk1
  have hsq2 : Real.sqrt (2 * (k : ℝ)) ^ 2 = 2 * (k : ℝ) := Real.sq_sqrt hk0
  calc
    (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 2 * Real.sqrt (2 * (k : ℝ)) + 2)
      = ((k : ℝ) - 1) * ((k : ℝ) ^ 2 + 2 * (k : ℝ) * Real.sqrt (2 * (k : ℝ)) + 2 * (k : ℝ)) := by
          ring
    _ = Real.sqrt ((k : ℝ) - 1) ^ 2 * ((k : ℝ) ^ 2 +
          2 * (k : ℝ) * Real.sqrt (2 * (k : ℝ)) + Real.sqrt (2 * (k : ℝ)) ^ 2) := by
          rw [hsq1, hsq2]
    _ = (Real.sqrt ((k : ℝ) - 1) * ((k : ℝ) + Real.sqrt (2 * (k : ℝ)))) ^ 2 := by ring

/-- Exact evaluation `c_2 = 4`. -/
@[simp]
theorem stemFreeConst_two : stemFreeConst 2 = 4 := by
  rw [stemFreeConst_eq_mul (by decide)]
  have h4 : (2 : ℝ) * (2 : ℕ) = (2 : ℝ) ^ 2 := by norm_num
  rw [h4, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Monotonicity of `stemFreeConst` for `1 ≤ k₁ ≤ k₂`. -/
theorem stemFreeConst_mono {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂) :
    stemFreeConst k₁ ≤ stemFreeConst k₂ := by
  rw [stemFreeConst_eq_mul hk₁, stemFreeConst_eq_mul (hk₁.trans hle)]
  have hcast : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hle
  refine mul_le_mul (Real.sqrt_le_sqrt (by linarith))
    (add_le_add hcast (Real.sqrt_le_sqrt (by linarith))) ?_ (Real.sqrt_nonneg _)
  positivity

/-- For every `2 ≤ k`, `4 ≤ c_k`. -/
theorem four_le_stemFreeConst {k : ℕ} (hk : 2 ≤ k) : 4 ≤ stemFreeConst k :=
  stemFreeConst_two ▸ stemFreeConst_mono (by decide) hk

/-- For every `2 ≤ k`, `2 < c_k`. -/
theorem two_lt_stemFreeConst {k : ℕ} (hk : 2 ≤ k) : 2 < stemFreeConst k :=
  lt_of_lt_of_le (by norm_num : (2 : ℝ) < 4) (four_le_stemFreeConst hk)

/-- Nonnegativity of `c_k`. -/
@[simp]
theorem stemFreeConst_nonneg (k : ℕ) : 0 ≤ stemFreeConst k :=
  Real.sqrt_nonneg _

/-- Strict cubic lower bound `k³ < c_k²` for all `2 ≤ k`. -/
theorem cube_lt_stemFreeConst_sq {k : ℕ} (hk : 2 ≤ k) : (k : ℝ) ^ 3 < stemFreeConst k ^ 2 := by
  rw [stemFreeConst_sq (by omega)]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hsqrt : 0 < Real.sqrt (2 * (k : ℝ)) := Real.sqrt_pos.mpr (by linarith)
  have hpos1 : 0 ≤ (k : ℝ) * ((k : ℝ) - 2) := mul_nonneg (by linarith) (by linarith)
  have hpos2 : 0 < 2 * (k : ℝ) * ((k : ℝ) - 1) * Real.sqrt (2 * (k : ℝ)) :=
    mul_pos (mul_pos (by linarith) (by linarith)) hsqrt
  have hid : (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 2 * Real.sqrt (2 * (k : ℝ)) + 2) -
      (k : ℝ) ^ 3 = (k : ℝ) * ((k : ℝ) - 2) +
        2 * (k : ℝ) * ((k : ℝ) - 1) * Real.sqrt (2 * (k : ℝ)) := by ring
  linarith

/-- Strict lower bound `√(k³) < c_k` for all `2 ≤ k`. -/
theorem sqrt_cube_lt_stemFreeConst {k : ℕ} (hk : 2 ≤ k) :
    Real.sqrt ((k : ℝ) ^ 3) < stemFreeConst k := by
  rw [← Real.sqrt_sq (stemFreeConst_nonneg k)]
  exact Real.sqrt_lt_sqrt (by positivity) (cube_lt_stemFreeConst_sq hk)

end StemFreeConst

end SimpleGraph
