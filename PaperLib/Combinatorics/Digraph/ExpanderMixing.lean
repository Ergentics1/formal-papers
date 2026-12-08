module

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Spectral Expansion and Directed Expander Mixing

Adjacency matrices, inter-set arc counts, regularity, Vu's singular-value spectral expansion, and
the directed expander mixing lemma for directed graphs (`Digraph V`) on finite vertex sets,
together with sharp two-vertex witnesses and the $4$-vertex binary de Bruijn digraph counterexample
showing that complex eigenvalues alone do not control directed edge mixing.

## Main declarations

- `Digraph.interedges`, `PaperLib.Digraph.adjMatrix`, `Digraph.adjMatrix_transpose`,
  `Digraph.adjMatrix_mul_transpose_apply`, `Digraph.transpose_mul_adjMatrix_apply`,
  `Digraph.card_interedges_eq_sum`
- `Digraph.IsRegularOfDegree`, `Digraph.isRegularOfDegree_reverse_iff`,
  `Digraph.IsRegularOfDegree.adjMatrix_mulVec_const`,
  `Digraph.IsRegularOfDegree.vecMul_const_adjMatrix`, `Digraph.IsRegularOfDegree.arcCount_eq`
- `Digraph.IsSpectralExpander`, `Digraph.IsSpectralExpander.mono`,
  `Digraph.isSpectralExpander_reverse_iff`, `Digraph.IsRegularOfDegree.isSpectralExpander_self`,
  `Digraph.isSpectralExpander_of_sub_mean_bound`, `Digraph.isSpectralExpander_iff_sub_mean_bound`,
  `Digraph.IsSpectralExpander.bilinear_bound_real`, `Digraph.isSpectralExpander_iff_real_bilinear`,
  `Digraph.isSpectralExpander_iff_transpose_mulVec`, `Digraph.isSpectralExpander_iff_mulVec`,
  `Digraph.IsSpectralExpander.eigenvalue_norm_le`
- `Digraph.IsSpectralExpander.abs_card_interedges_sub_le_density`,
  `Digraph.IsSpectralExpander.abs_card_interedges_sub_div_le_mul_sqrt_card`,
  `Digraph.IsSpectralExpander.abs_card_mul_interedges_sub_le`
- `Digraph.directedCycleTwo`, `Digraph.isSpectralExpander_directedCycleTwo_iff`,
  `Digraph.deBruijnDigraphTwo`, `Digraph.adjMatrix_sq_deBruijnDigraphTwo`,
  `Digraph.adjMatrix_mul_transpose_ne_transpose_mul_deBruijnDigraphTwo`,
  `Digraph.eq_two_or_eq_zero_of_mulVec_deBruijnDigraphTwo`,
  `Digraph.mulVec_eq_two_smul_iff_const_deBruijnDigraphTwo`,
  `Digraph.isSpectralExpander_deBruijnDigraphTwo_iff`,
  `Digraph.not_isSpectralExpander_deBruijnDigraphTwo_zero`,
  `Digraph.exists_regular_digraph_eigenvalue_zero_not_expanderMixing`
-/

@[expose] public section

open Finset Function
open scoped Matrix

namespace PaperLib.Digraph

section AdjMatrix
variable {V : Type*}

/-- The classical `(0, 1)`-adjacency matrix of a digraph `D` with entries in a type `R` equipped
with `0` and `1`: entry `(u, v)` is `1` if `D.Adj u v` and `0` otherwise. -/
noncomputable def adjMatrix (D : _root_.Digraph V) (R : Type*) [Zero R] [One R] :
    Matrix V V R := by
  classical exact Matrix.of fun u v ↦ if D.Adj u v then 1 else 0

@[simp] theorem adjMatrix_apply (D : _root_.Digraph V) (R : Type*) [Zero R] [One R]
    [DecidableRel D.Adj] (u v : V) : adjMatrix D R u v = if D.Adj u v then 1 else 0 := by
  classical simp only [adjMatrix, Matrix.of_apply]; split_ifs <;> rfl

end AdjMatrix

end PaperLib.Digraph

open PaperLib.Digraph (adjMatrix adjMatrix_apply)

namespace Digraph

/-! ### Interedges and Adjacency Matrices -/

section InteredgesAndAdjMatrix
variable {V : Type*}

/-- The `Finset` of directed arcs `(u, v)` of a digraph `D` with `u ∈ B` and `v ∈ C`, wrapping
`Rel.interedges` via classical choice to avoid `[DecidableRel D.Adj]` in signatures. -/
noncomputable def interedges (D : Digraph V) (B C : Finset V) : Finset (V × V) := by
  classical exact Rel.interedges D.Adj B C

lemma interedges_def (D : Digraph V) [DecidableRel D.Adj] (B C : Finset V) :
    D.interedges B C = Rel.interedges D.Adj B C := by
  classical ext p; simp only [interedges, Rel.mem_interedges_iff]

@[simp, grind =] theorem mem_interedges_iff {D : Digraph V} {B C : Finset V} {p : V × V} :
    p ∈ D.interedges B C ↔ p.1 ∈ B ∧ p.2 ∈ C ∧ D.Adj p.1 p.2 := by
  classical simp only [interedges, Rel.mem_interedges_iff]

theorem mk_mem_interedges_iff {D : Digraph V} {B C : Finset V} {u v : V} :
    (u, v) ∈ D.interedges B C ↔ u ∈ B ∧ v ∈ C ∧ D.Adj u v := mem_interedges_iff

@[simp] theorem interedges_empty_left (D : Digraph V) (C : Finset V) :
    D.interedges ∅ C = ∅ := by ext p; simp

@[simp] theorem interedges_empty_right (D : Digraph V) (B : Finset V) :
    D.interedges B ∅ = ∅ := by ext p; simp

@[simp] theorem interedges_bot (B C : Finset V) : (⊥ : Digraph V).interedges B C = ∅ := by
  ext p; simp

@[simp] theorem interedges_top (B C : Finset V) : (⊤ : Digraph V).interedges B C = B ×ˢ C := by
  ext p; simp

/-- `Digraph.interedges` is monotone in the digraph and in both vertex subsets. -/
theorem interedges_mono {D₁ D₂ : Digraph V} (hD : D₁ ≤ D₂) {B₁ B₂ C₁ C₂ : Finset V}
    (hB : B₁ ⊆ B₂) (hC : C₁ ⊆ C₂) : D₁.interedges B₁ C₁ ⊆ D₂.interedges B₂ C₂ := fun _ hp ↦ by
  rw [mem_interedges_iff] at hp ⊢; exact ⟨hB hp.1, hC hp.2.1, hD hp.2.2⟩

/-- Reversing a digraph swaps the endpoints of interedges between `B` and `C`. -/
theorem interedges_reverse (D : Digraph V) (B C : Finset V) :
    D.reverse.interedges B C = (D.interedges C B).map ⟨Prod.swap, Prod.swap_injective⟩ := by
  ext ⟨u, v⟩
  simp only [mem_interedges_iff, reverse_adj, mem_map, Embedding.coeFn_mk, Prod.exists,
    Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨fun ⟨hu, hv, hvu⟩ ↦ ⟨v, u, ⟨hv, hu, hvu⟩, rfl, rfl⟩,
    by rintro ⟨_, _, ⟨ha, hb, hab⟩, rfl, rfl⟩; exact ⟨hb, ha, hab⟩⟩

@[simp] theorem card_interedges_reverse (D : Digraph V) (B C : Finset V) :
    #(D.reverse.interedges B C) = #(D.interedges C B) := by rw [interedges_reverse, card_map]

/-- The number of arcs from `B` to `C` is at most `#B * #C`. -/
theorem card_interedges_le_mul (D : Digraph V) (B C : Finset V) :
    #(D.interedges B C) ≤ #B * #C :=
  (card_le_card fun _ hp ↦ mem_product.mpr ⟨(mem_interedges_iff.mp hp).1,
    (mem_interedges_iff.mp hp).2.1⟩).trans_eq (card_product B C)

@[simp] theorem card_interedges_univ [Fintype V] (D : Digraph V) :
    #(D.interedges univ univ) = D.arcCount := by
  classical rw [D.arcCount_eq_card_filter]; exact congrArg card (by ext p; simp)

lemma adjMatrix_def (D : Digraph V) (R : Type*) [Zero R] [One R] [DecidableRel D.Adj] :
    adjMatrix D R = Matrix.of fun u v ↦ if D.Adj u v then 1 else 0 := by
  classical ext u v; simp only [adjMatrix, Matrix.of_apply]; split_ifs <;> rfl

theorem adjMatrix_apply_of_adj {D : Digraph V} {R : Type*} [Zero R] [One R] {u v : V}
    (h : D.Adj u v) : adjMatrix D R u v = 1 := by classical simp [h]

theorem adjMatrix_apply_of_not_adj {D : Digraph V} {R : Type*} [Zero R] [One R] {u v : V}
    (h : ¬ D.Adj u v) : adjMatrix D R u v = 0 := by classical simp [h]

/-- Mapping a `(0, 1)`-preserving function over `D.adjMatrix R` yields `D.adjMatrix S`. -/
theorem map_adjMatrix {R S : Type*} [Zero R] [One R] [Zero S] [One S] (D : Digraph V) (f : R → S)
    (h0 : f 0 = 0) (h1 : f 1 = 1) : (adjMatrix D R).map f = adjMatrix D S := by
  classical ext u v; simp only [Matrix.map_apply, adjMatrix_apply]; split_ifs <;> assumption

@[simp] theorem natCast_adjMatrix_apply {R : Type*} [AddCommMonoidWithOne R] (D : Digraph V)
    (u v : V) : (adjMatrix D ℕ u v : R) = adjMatrix D R u v := by
  classical simp only [adjMatrix_apply]; split_ifs <;> simp

@[simp] theorem ofReal_adjMatrix_apply (D : Digraph V) (u v : V) :
    ((adjMatrix D ℝ u v : ℝ) : ℂ) = adjMatrix D ℂ u v := by
  classical simp only [adjMatrix_apply]; split_ifs <;> simp

@[simp] theorem adjMatrix_bot (R : Type*) [Zero R] [One R] :
    adjMatrix (⊥ : Digraph V) R = 0 := by classical ext u v; simp

@[simp] theorem adjMatrix_top (R : Type*) [Zero R] [One R] :
    adjMatrix (⊤ : Digraph V) R = Matrix.of fun _ _ ↦ (1 : R) := by classical ext u v; simp

/-- Transposing the adjacency matrix of `D` yields the adjacency matrix of `D.reverse`. -/
@[simp] theorem adjMatrix_transpose (D : Digraph V) (R : Type*) [Zero R] [One R] :
    (adjMatrix D R)ᵀ = adjMatrix D.reverse R := by classical ext u v; simp

@[simp] theorem adjMatrix_conjTranspose (D : Digraph V) :
    (adjMatrix D ℂ)ᴴ = adjMatrix D.reverse ℂ := by
  classical ext u v; simp only [Matrix.conjTranspose_apply, adjMatrix_apply, reverse_adj]
  split_ifs <;> simp

/-- Interedge count `#(D.interedges B C)` in `R` as the double sum of adjacency entries. -/
theorem natCast_card_interedges_eq_sum {R : Type*} [AddCommMonoidWithOne R] (D : Digraph V)
    (B C : Finset V) : (#(D.interedges B C) : R) = ∑ u ∈ B, ∑ v ∈ C, adjMatrix D R u v := by
  classical
  have hnat : #(D.interedges B C) = ∑ u ∈ B, ∑ v ∈ C, if D.Adj u v then 1 else 0 := by
    rw [interedges_def, Rel.interedges, card_filter, sum_product]
  rw [hnat, Nat.cast_sum]
  exact sum_congr rfl fun u _ ↦ by
    rw [Nat.cast_sum]; exact sum_congr rfl fun v _ ↦ by rw [adjMatrix_apply]; split_ifs <;> simp

/-- Natural-number interedge count as the double sum of `D.adjMatrix ℕ` entries over `B` and `C`. -/
theorem card_interedges_eq_sum (D : Digraph V) (B C : Finset V) :
    #(D.interedges B C) = ∑ u ∈ B, ∑ v ∈ C, adjMatrix D ℕ u v := by
  simpa using natCast_card_interedges_eq_sum (R := ℕ) D B C

/-- Each row sum of `D.adjMatrix R` equals the outdegree of the corresponding vertex. -/
theorem sum_adjMatrix_row [Fintype V] (D : Digraph V) (R : Type*) [AddCommMonoidWithOne R]
    (u : V) : ∑ v : V, adjMatrix D R u v = (D.outDegree u : R) := by
  classical
  rw [D.outDegree_eq_card_filter, card_filter, Nat.cast_sum]
  exact sum_congr rfl fun v _ ↦ by rw [adjMatrix_apply]; split_ifs <;> simp

/-- Each column sum of `D.adjMatrix R` equals the indegree of the corresponding vertex. -/
theorem sum_adjMatrix_col [Fintype V] (D : Digraph V) (R : Type*) [AddCommMonoidWithOne R]
    (v : V) : ∑ u : V, adjMatrix D R u v = (D.inDegree v : R) := by
  classical
  rw [D.inDegree_eq_card_filter, card_filter, Nat.cast_sum]
  exact sum_congr rfl fun u _ ↦ by rw [adjMatrix_apply]; split_ifs <;> simp

/-- The total sum of all entries of `D.adjMatrix R` equals `D.arcCount`. -/
theorem sum_adjMatrix [Fintype V] (D : Digraph V) (R : Type*) [AddCommMonoidWithOne R] :
    ∑ u : V, ∑ v : V, adjMatrix D R u v = (D.arcCount : R) := by
  simpa [card_interedges_univ] using (natCast_card_interedges_eq_sum (R := R) D univ univ).symm

/-- Entry `(u, v)` of `A * Aᵀ` counts common out-neighbors of `u` and `v` (`Set.ncard` form). -/
theorem adjMatrix_mul_transpose_apply [Fintype V] (D : Digraph V) (R : Type*) [Semiring R]
    (u v : V) :
    (adjMatrix D R * (adjMatrix D R)ᵀ) u v =
      ((D.outNeighborSet u ∩ D.outNeighborSet v).ncard : R) := by
  classical
  have hncard : (D.outNeighborSet u ∩ D.outNeighborSet v).ncard =
      #(univ.filter fun w : V ↦ D.Adj u w ∧ D.Adj v w) := by
    rw [← Set.ncard_coe_finset]; exact congrArg Set.ncard (by ext w; simp)
  rw [hncard, Matrix.mul_apply, card_filter, Nat.cast_sum]
  exact sum_congr rfl fun w _ ↦ by
    simp only [Matrix.transpose_apply, adjMatrix_apply]; split_ifs <;> simp_all

/-- Entry `(u, v)` of `A * Aᵀ` counts common out-neighbors of `u` and `v` (`Finset.filter` form). -/
theorem adjMatrix_mul_transpose_apply_eq_card_filter [Fintype V] (D : Digraph V) (R : Type*)
    [Semiring R] [DecidableRel D.Adj] (u v : V) :
    (adjMatrix D R * (adjMatrix D R)ᵀ) u v =
      (#(univ.filter fun w : V ↦ D.Adj u w ∧ D.Adj v w) : R) := by
  rw [adjMatrix_mul_transpose_apply, ← Set.ncard_coe_finset]; congr 2; ext w; simp

/-- Entry `(u, v)` of `Aᵀ * A` counts common in-neighbors of `u` and `v` (`Set.ncard` form). -/
theorem transpose_mul_adjMatrix_apply [Fintype V] (D : Digraph V) (R : Type*) [Semiring R]
    (u v : V) :
    ((adjMatrix D R)ᵀ * adjMatrix D R) u v =
      ((D.inNeighborSet u ∩ D.inNeighborSet v).ncard : R) := by
  simpa [adjMatrix_transpose, Matrix.transpose_transpose] using
    adjMatrix_mul_transpose_apply D.reverse R u v

/-- Entry `(u, v)` of `Aᵀ * A` counts common in-neighbors of `u` and `v` (`Finset.filter` form). -/
theorem transpose_mul_adjMatrix_apply_eq_card_filter [Fintype V] (D : Digraph V) (R : Type*)
    [Semiring R] [DecidableRel D.Adj] (u v : V) :
    ((adjMatrix D R)ᵀ * adjMatrix D R) u v =
      (#(univ.filter fun w : V ↦ D.Adj w u ∧ D.Adj w v) : R) := by
  rw [transpose_mul_adjMatrix_apply, ← Set.ncard_coe_finset]; congr 2; ext w; simp

end InteredgesAndAdjMatrix

/-! ### Regular Digraphs -/

section Regularity
variable {V W : Type*}

/-- A digraph `D` on a finite vertex type `V` is `d`-regular (`IsRegularOfDegree d`) if every
vertex has both outdegree `d` and indegree `d`. -/
def IsRegularOfDegree [Fintype V] (D : Digraph V) (d : ℕ) : Prop :=
  ∀ v, D.outDegree v = d ∧ D.inDegree v = d

lemma isRegularOfDegree_def [Fintype V] (D : Digraph V) (d : ℕ) :
    D.IsRegularOfDegree d = ∀ v, D.outDegree v = d ∧ D.inDegree v = d := rfl

@[grind =] theorem isRegularOfDegree_iff [Fintype V] {D : Digraph V} {d : ℕ} :
    D.IsRegularOfDegree d ↔ ∀ v, D.outDegree v = d ∧ D.inDegree v = d := .rfl

theorem IsRegularOfDegree.outDegree_eq [Fintype V] {D : Digraph V} {d : ℕ}
    (h : D.IsRegularOfDegree d) (v : V) : D.outDegree v = d := (h v).1

theorem IsRegularOfDegree.inDegree_eq [Fintype V] {D : Digraph V} {d : ℕ}
    (h : D.IsRegularOfDegree d) (v : V) : D.inDegree v = d := (h v).2

/-- On a nonempty finite vertex type, the regularity degree of a digraph is unique. -/
theorem IsRegularOfDegree.unique [Fintype V] [Nonempty V] {D : Digraph V} {d₁ d₂ : ℕ}
    (h₁ : D.IsRegularOfDegree d₁) (h₂ : D.IsRegularOfDegree d₂) : d₁ = d₂ :=
  let ⟨v⟩ := ‹Nonempty V›; (h₁.outDegree_eq v).symm.trans (h₂.outDegree_eq v)

/-- On a nonempty finite vertex type, the regularity degree is at most `Fintype.card V`. -/
theorem IsRegularOfDegree.le_card [Fintype V] [Nonempty V] {D : Digraph V} {d : ℕ}
    (h : D.IsRegularOfDegree d) : d ≤ Fintype.card V :=
  let ⟨v⟩ := ‹Nonempty V›; h.outDegree_eq v ▸ (outDegree_mono le_top v).trans_eq (outDegree_top v)

@[simp] theorem isRegularOfDegree_reverse_iff [Fintype V] {D : Digraph V} {d : ℕ} :
    D.reverse.IsRegularOfDegree d ↔ D.IsRegularOfDegree d := by
  simp only [isRegularOfDegree_iff, outDegree_reverse, inDegree_reverse, and_comm]

@[simp] theorem isRegularOfDegree_bot_zero [Fintype V] :
    (⊥ : Digraph V).IsRegularOfDegree 0 := fun _ ↦ by simp

@[simp] theorem isRegularOfDegree_top [Fintype V] :
    (⊤ : Digraph V).IsRegularOfDegree (Fintype.card V) := fun _ ↦ by simp

/-- Digraph isomorphisms preserve and reflect `d`-regularity. -/
theorem Iso.isRegularOfDegree_iff [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {d : ℕ} : D.IsRegularOfDegree d ↔ E.IsRegularOfDegree d := by
  refine ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := φ.surjective w; rw [φ.outDegree_eq v, φ.inDegree_eq v]; exact h v
  · rw [← φ.outDegree_eq v, ← φ.inDegree_eq v]; exact h (φ v)

theorem IsRegularOfDegree.sum_adjMatrix_row [Fintype V] {D : Digraph V} {d : ℕ}
    (h : D.IsRegularOfDegree d) (R : Type*) [AddCommMonoidWithOne R] (u : V) :
    ∑ v : V, adjMatrix D R u v = (d : R) := by rw [D.sum_adjMatrix_row R u, h.outDegree_eq u]

theorem IsRegularOfDegree.sum_adjMatrix_col [Fintype V] {D : Digraph V} {d : ℕ}
    (h : D.IsRegularOfDegree d) (R : Type*) [AddCommMonoidWithOne R] (v : V) :
    ∑ u : V, adjMatrix D R u v = (d : R) := by rw [D.sum_adjMatrix_col R v, h.inDegree_eq v]

/-- Left multiplication of a constant vector by `D.adjMatrix R` scales it by `d`. -/
theorem IsRegularOfDegree.adjMatrix_mulVec_const [Fintype V] {D : Digraph V} {d : ℕ}
    (h : D.IsRegularOfDegree d) {R : Type*} [Semiring R] (c : R) :
    adjMatrix D R *ᵥ const V c = const V ((d : R) * c) := by
  ext u; simp only [Matrix.mulVec, dotProduct, const_apply, ← sum_mul, h.sum_adjMatrix_row R u]

/-- Right multiplication of a constant row vector by `D.adjMatrix R` scales it by `d`. -/
theorem IsRegularOfDegree.vecMul_const_adjMatrix [Fintype V] {D : Digraph V} {d : ℕ}
    (h : D.IsRegularOfDegree d) {R : Type*} [Semiring R] (c : R) :
    const V c ᵥ* adjMatrix D R = const V (c * (d : R)) := by
  ext v; simp only [Matrix.vecMul, dotProduct, const_apply, ← mul_sum, h.sum_adjMatrix_col R v]

/-- A `d`-regular digraph on `V` has exactly `Fintype.card V * d` directed arcs. -/
theorem IsRegularOfDegree.arcCount_eq [Fintype V] {D : Digraph V} {d : ℕ}
    (h : D.IsRegularOfDegree d) : D.arcCount = Fintype.card V * d := by
  rw [← D.sum_outDegree_eq_arcCount]
  exact (sum_congr rfl fun v _ ↦ h.outDegree_eq v).trans (by simp)

end Regularity

/-! ### Vu's Spectral Expansion -/

section SpectralExpansion
variable {V W : Type*}

/-- Vu's singular-value spectral expansion for digraphs: `D` is a `(d, μ)`-spectral expander if
`0 ≤ μ`, `D` is `d`-regular, and its complex adjacency bilinear form satisfies
`‖∑ u, ∑ v, A u v * x u * y v‖ ≤ μ * √(∑ u, ‖x u‖²) * √(∑ v, ‖y v‖²)` on all zero-sum complex
vectors `x, y : V → ℂ`. -/
def IsSpectralExpander [Fintype V] (D : Digraph V) (d : ℕ) (μ : ℝ) : Prop :=
  0 ≤ μ ∧ D.IsRegularOfDegree d ∧
    ∀ (x y : V → ℂ), (∑ u : V, x u = 0) → (∑ v : V, y v = 0) →
      ‖∑ u : V, ∑ v : V, adjMatrix D ℂ u v * x u * y v‖ ≤
        μ * Real.sqrt (∑ u : V, ‖x u‖ ^ 2) * Real.sqrt (∑ v : V, ‖y v‖ ^ 2)

lemma isSpectralExpander_def [Fintype V] (D : Digraph V) (d : ℕ) (μ : ℝ) :
    D.IsSpectralExpander d μ =
      (0 ≤ μ ∧ D.IsRegularOfDegree d ∧
        ∀ (x y : V → ℂ), (∑ u : V, x u = 0) → (∑ v : V, y v = 0) →
          ‖∑ u : V, ∑ v : V, adjMatrix D ℂ u v * x u * y v‖ ≤
            μ * Real.sqrt (∑ u : V, ‖x u‖ ^ 2) * Real.sqrt (∑ v : V, ‖y v‖ ^ 2)) := rfl

@[grind =] theorem isSpectralExpander_iff [Fintype V] {D : Digraph V} {d : ℕ} {μ : ℝ} :
    D.IsSpectralExpander d μ ↔
      0 ≤ μ ∧ D.IsRegularOfDegree d ∧
        ∀ (x y : V → ℂ), (∑ u : V, x u = 0) → (∑ v : V, y v = 0) →
          ‖∑ u : V, ∑ v : V, adjMatrix D ℂ u v * x u * y v‖ ≤
            μ * Real.sqrt (∑ u : V, ‖x u‖ ^ 2) * Real.sqrt (∑ v : V, ‖y v‖ ^ 2) := .rfl

theorem IsSpectralExpander.nonneg [Fintype V] {D : Digraph V} {d : ℕ} {μ : ℝ}
    (h : D.IsSpectralExpander d μ) : 0 ≤ μ := h.1

theorem IsSpectralExpander.isRegularOfDegree [Fintype V] {D : Digraph V} {d : ℕ} {μ : ℝ}
    (h : D.IsSpectralExpander d μ) : D.IsRegularOfDegree d := h.2.1

theorem IsSpectralExpander.bilinear_bound [Fintype V] {D : Digraph V} {d : ℕ} {μ : ℝ}
    (h : D.IsSpectralExpander d μ) {x y : V → ℂ} (hx : ∑ u : V, x u = 0)
    (hy : ∑ v : V, y v = 0) :
    ‖∑ u : V, ∑ v : V, adjMatrix D ℂ u v * x u * y v‖ ≤
      μ * Real.sqrt (∑ u : V, ‖x u‖ ^ 2) * Real.sqrt (∑ v : V, ‖y v‖ ^ 2) := h.2.2 x y hx hy

/-- Monotonicity of `IsSpectralExpander` in the spectral parameter `μ`. -/
theorem IsSpectralExpander.mono [Fintype V] {D : Digraph V} {d : ℕ} {μ μ' : ℝ}
    (h : D.IsSpectralExpander d μ) (hle : μ ≤ μ') : D.IsSpectralExpander d μ' :=
  ⟨h.nonneg.trans hle, h.isRegularOfDegree, fun _ _ hx hy ↦ (h.bilinear_bound hx hy).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))⟩

/-- Arc reversal preserves and reflects spectral expansion. -/
@[simp] theorem isSpectralExpander_reverse_iff [Fintype V] {D : Digraph V} {d : ℕ} {μ : ℝ} :
    D.reverse.IsSpectralExpander d μ ↔ D.IsSpectralExpander d μ := by
  have hdir : ∀ E : Digraph V, E.IsSpectralExpander d μ → E.reverse.IsSpectralExpander d μ := by
    intro E hE
    refine ⟨hE.nonneg, isRegularOfDegree_reverse_iff.mpr hE.isRegularOfDegree, fun x y hx hy ↦ ?_⟩
    rw [show (∑ u : V, ∑ v : V, adjMatrix E.reverse ℂ u v * x u * y v) =
        ∑ v : V, ∑ u : V, adjMatrix E ℂ v u * y v * x u from by
      rw [sum_comm]; exact sum_congr rfl fun v _ ↦ sum_congr rfl fun u _ ↦ by
        rw [show adjMatrix E.reverse ℂ u v = adjMatrix E ℂ v u from by
          rw [← adjMatrix_transpose]; rfl]; ring]
    exact (hE.bilinear_bound hy hx).trans_eq (by ring)
  exact ⟨fun h ↦ by simpa using hdir D.reverse h, hdir D⟩

private lemma isSpectralExpander_of_iso [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {d : ℕ} {μ : ℝ} (hD : D.IsSpectralExpander d μ) : E.IsSpectralExpander d μ := by
  refine ⟨hD.nonneg, φ.isRegularOfDegree_iff.mp hD.isRegularOfDegree, fun x y hx hy ↦ ?_⟩
  have hx' : ∑ u : V, x (φ u) = 0 := (Fintype.sum_equiv φ.toEquiv _ _ fun _ ↦ rfl).trans hx
  have hy' : ∑ v : V, y (φ v) = 0 := (Fintype.sum_equiv φ.toEquiv _ _ fun _ ↦ rfl).trans hy
  have hsum : (∑ u : W, ∑ v : W, adjMatrix E ℂ u v * x u * y v) =
      ∑ u : V, ∑ v : V, adjMatrix D ℂ u v * x (φ u) * y (φ v) :=
    (Fintype.sum_equiv φ.toEquiv _ _ fun u ↦ Fintype.sum_equiv φ.toEquiv _ _ fun v ↦ by
      classical
      change adjMatrix D ℂ u v * x (φ u) * y (φ v) = adjMatrix E ℂ (φ u) (φ v) * x (φ u) * y (φ v)
      simp only [adjMatrix_apply, φ.map_rel_iff]).symm
  rw [hsum, ← Fintype.sum_equiv φ.toEquiv (fun u ↦ ‖x (φ u)‖ ^ 2) (fun u ↦ ‖x u‖ ^ 2) fun _ ↦ rfl,
    ← Fintype.sum_equiv φ.toEquiv (fun v ↦ ‖y (φ v)‖ ^ 2) (fun v ↦ ‖y v‖ ^ 2) fun _ ↦ rfl]
  exact hD.bilinear_bound hx' hy'

/-- Digraph isomorphisms preserve and reflect spectral expansion. -/
theorem Iso.isSpectralExpander_iff [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {d : ℕ} {μ : ℝ} : D.IsSpectralExpander d μ ↔ E.IsSpectralExpander d μ :=
  ⟨isSpectralExpander_of_iso φ, isSpectralExpander_of_iso φ.symm⟩

/-- Real zero-sum bilinear bound extracted from `IsSpectralExpander`. -/
theorem IsSpectralExpander.bilinear_bound_real [Fintype V] {D : Digraph V} {d : ℕ} {μ : ℝ}
    (h : D.IsSpectralExpander d μ) {x y : V → ℝ} (hx : ∑ u : V, x u = 0)
    (hy : ∑ v : V, y v = 0) :
    |∑ u : V, ∑ v : V, adjMatrix D ℝ u v * x u * y v| ≤
      μ * Real.sqrt (∑ u : V, x u ^ 2) * Real.sqrt (∑ v : V, y v ^ 2) := by
  have hx' : ∑ u : V, (x u : ℂ) = 0 := by rw [← Complex.ofReal_sum, hx, Complex.ofReal_zero]
  have hy' : ∑ v : V, (y v : ℂ) = 0 := by rw [← Complex.ofReal_sum, hy, Complex.ofReal_zero]
  have hbd := h.bilinear_bound hx' hy'
  have hcast : (∑ u : V, ∑ v : V, adjMatrix D ℂ u v * (x u : ℂ) * (y v : ℂ)) =
      ((∑ u : V, ∑ v : V, adjMatrix D ℝ u v * x u * y v : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, ofReal_adjMatrix_apply]
  rw [hcast, Complex.norm_real, Real.norm_eq_abs] at hbd
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hbd

private lemma transpose_mulVec_dotProduct_le_of_real_bilinear [Fintype V] {D : Digraph V} {d : ℕ}
    {μ : ℝ} (hreg : D.IsRegularOfDegree d)
    (hreal : ∀ (x y : V → ℝ), (∑ u : V, x u = 0) → (∑ v : V, y v = 0) →
      |∑ u : V, ∑ v : V, adjMatrix D ℝ u v * x u * y v| ≤
        μ * Real.sqrt (∑ u : V, x u ^ 2) * Real.sqrt (∑ v : V, y v ^ 2))
    {g : V → ℝ} (hg : ∑ u : V, g u = 0) :
    ((adjMatrix D ℝ)ᵀ *ᵥ g) ⬝ᵥ ((adjMatrix D ℝ)ᵀ *ᵥ g) ≤ μ ^ 2 * (g ⬝ᵥ g) := by
  let k : V → ℝ := (adjMatrix D ℝ)ᵀ *ᵥ g
  have hk : ∀ v : V, k v = ∑ u : V, adjMatrix D ℝ u v * g u := fun v ↦ by
    simp only [k, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hk_sum : ∑ v : V, k v = 0 := by
    simp_rw [hk]; rw [sum_comm]
    simp_rw [← sum_mul, hreg.sum_adjMatrix_row ℝ, ← mul_sum, hg, mul_zero]
  have hbil : (∑ u : V, ∑ v : V, adjMatrix D ℝ u v * g u * k v) = k ⬝ᵥ k := by
    rw [sum_comm]; simp_rw [← sum_mul, ← hk]; rfl
  have hkk : 0 ≤ k ⬝ᵥ k := sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hgg : 0 ≤ g ⬝ᵥ g := sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hsq : ∀ f : V → ℝ, ∑ u : V, f u ^ 2 = f ⬝ᵥ f := fun f ↦ by simp [dotProduct, sq]
  have hbd := hreal g k hg hk_sum
  rw [hbil, abs_of_nonneg hkk, hsq g, hsq k] at hbd
  change k ⬝ᵥ k ≤ μ ^ 2 * (g ⬝ᵥ g)
  by_cases hk0 : k ⬝ᵥ k = 0
  · rw [hk0]; exact mul_nonneg (sq_nonneg μ) hgg
  · have hroot : Real.sqrt (k ⬝ᵥ k) ≤ μ * Real.sqrt (g ⬝ᵥ g) :=
      le_of_mul_le_mul_right (by simpa [Real.mul_self_sqrt hkk] using hbd)
        (Real.sqrt_pos.mpr (lt_of_le_of_ne hkk (Ne.symm hk0)))
    have hmul := mul_self_le_mul_self (Real.sqrt_nonneg _) hroot
    rw [Real.mul_self_sqrt hkk] at hmul
    calc k ⬝ᵥ k ≤ μ * Real.sqrt (g ⬝ᵥ g) * (μ * Real.sqrt (g ⬝ᵥ g)) := hmul
      _ = μ ^ 2 * (Real.sqrt (g ⬝ᵥ g) * Real.sqrt (g ⬝ᵥ g)) := by ring
      _ = μ ^ 2 * (g ⬝ᵥ g) := by rw [Real.mul_self_sqrt hgg]

/-- Equivalent characterization of `IsSpectralExpander` via the `L²` operator norm of `Aᵀ` on real
zero-sum vectors: `‖Aᵀ g‖₂² ≤ μ² ‖g‖₂²` for all `g : V → ℝ` with `∑ u, g u = 0`. -/
theorem isSpectralExpander_iff_transpose_mulVec [Fintype V] {D : Digraph V} {d : ℕ} {μ : ℝ} :
    D.IsSpectralExpander d μ ↔
      0 ≤ μ ∧ D.IsRegularOfDegree d ∧
        ∀ g : V → ℝ, (∑ u : V, g u = 0) →
          ((adjMatrix D ℝ)ᵀ *ᵥ g) ⬝ᵥ ((adjMatrix D ℝ)ᵀ *ᵥ g) ≤ μ ^ 2 * (g ⬝ᵥ g) := by
  refine ⟨fun h ↦ ⟨h.nonneg, h.isRegularOfDegree, fun _ hg ↦
    transpose_mulVec_dotProduct_le_of_real_bilinear h.isRegularOfDegree
      (fun _ _ hx hy ↦ h.bilinear_bound_real hx hy) hg⟩, ?_⟩
  rintro ⟨hμ, hreg, hT⟩
  refine ⟨hμ, hreg, fun x y hx _ ↦ ?_⟩
  let a : V → ℝ := fun u ↦ (x u).re; let b : V → ℝ := fun u ↦ (x u).im
  have ha : ∑ u : V, a u = 0 := by rw [← Complex.re_sum, hx]; rfl
  have hb : ∑ u : V, b u = 0 := by rw [← Complex.im_sum, hx]; rfl
  let hvec : V → ℂ := fun v ↦ ∑ u : V, adjMatrix D ℂ u v * x u
  have hre_im : ∀ v : V,
      (hvec v).re = ((adjMatrix D ℝ)ᵀ *ᵥ a) v ∧ (hvec v).im = ((adjMatrix D ℝ)ᵀ *ᵥ b) v :=
    fun v ↦ by
      have hterm : ∀ u : V, adjMatrix D ℂ u v * x u = ((adjMatrix D ℝ u v : ℝ) : ℂ) * x u :=
        fun u ↦ by rw [ofReal_adjMatrix_apply]
      constructor <;> simp only [hvec, hterm, Complex.re_sum, Complex.im_sum, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply, a, b]
  have hnorm_x : ∑ u : V, ‖x u‖ ^ 2 = (a ⬝ᵥ a) + (b ⬝ᵥ b) := by
    simp only [dotProduct, ← sum_add_distrib, Complex.sq_norm, Complex.normSq_apply, a, b]
  have hnorm_h : ∑ v : V, ‖hvec v‖ ^ 2 =
      ((adjMatrix D ℝ)ᵀ *ᵥ a) ⬝ᵥ ((adjMatrix D ℝ)ᵀ *ᵥ a) +
        ((adjMatrix D ℝ)ᵀ *ᵥ b) ⬝ᵥ ((adjMatrix D ℝ)ᵀ *ᵥ b) := by
    simp only [dotProduct, ← sum_add_distrib]
    exact sum_congr rfl fun v _ ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply, (hre_im v).1, (hre_im v).2]
  have hnorm_le : ∑ v : V, ‖hvec v‖ ^ 2 ≤ μ ^ 2 * ∑ u : V, ‖x u‖ ^ 2 := by
    rw [hnorm_h, hnorm_x, mul_add]; exact add_le_add (hT a ha) (hT b hb)
  rw [show (∑ u : V, ∑ v : V, adjMatrix D ℂ u v * x u * y v) = ∑ v : V, hvec v * y v from by
    rw [sum_comm]; simp_rw [← sum_mul]; rfl]
  have htri : ‖∑ v : V, hvec v * y v‖ ≤ ∑ v : V, ‖hvec v‖ * ‖y v‖ :=
    (norm_sum_le _ _).trans (sum_le_sum fun _ _ ↦ (Complex.norm_mul _ _).le)
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun v ↦ ‖hvec v‖) (fun v ↦ ‖y v‖)
  have hcs_root : ∑ v : V, ‖hvec v‖ * ‖y v‖ ≤
      Real.sqrt (∑ v : V, ‖hvec v‖ ^ 2) * Real.sqrt (∑ v : V, ‖y v‖ ^ 2) :=
    le_of_sq_le_sq (by rwa [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)])
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hroot_le : Real.sqrt (∑ v : V, ‖hvec v‖ ^ 2) ≤ μ * Real.sqrt (∑ u : V, ‖x u‖ ^ 2) :=
    (Real.sqrt_le_sqrt hnorm_le).trans_eq (by rw [Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ])
  exact htri.trans (hcs_root.trans (mul_le_mul_of_nonneg_right hroot_le (Real.sqrt_nonneg _)))

/-- Equivalent characterization of `IsSpectralExpander` via the `L²` operator norm of `A` on real
zero-sum vectors: `‖A g‖₂² ≤ μ² ‖g‖₂²` for all `g : V → ℝ` with `∑ v, g v = 0`. -/
theorem isSpectralExpander_iff_mulVec [Fintype V] {D : Digraph V} {d : ℕ} {μ : ℝ} :
    D.IsSpectralExpander d μ ↔
      0 ≤ μ ∧ D.IsRegularOfDegree d ∧
        ∀ g : V → ℝ, (∑ v : V, g v = 0) →
          (adjMatrix D ℝ *ᵥ g) ⬝ᵥ (adjMatrix D ℝ *ᵥ g) ≤ μ ^ 2 * (g ⬝ᵥ g) := by
  rw [← isSpectralExpander_reverse_iff, isSpectralExpander_iff_transpose_mulVec]
  simp only [isRegularOfDegree_reverse_iff, adjMatrix_transpose, reverse_reverse]

/-- Real bilinear characterization of `IsSpectralExpander`: for a real adjacency matrix, the complex
zero-sum bilinear bound is equivalent to the real zero-sum bilinear bound. -/
theorem isSpectralExpander_iff_real_bilinear [Fintype V] {D : Digraph V} {d : ℕ} {μ : ℝ} :
    D.IsSpectralExpander d μ ↔
      0 ≤ μ ∧ D.IsRegularOfDegree d ∧
        ∀ (x y : V → ℝ), (∑ u : V, x u = 0) → (∑ v : V, y v = 0) →
          |∑ u : V, ∑ v : V, adjMatrix D ℝ u v * x u * y v| ≤
            μ * Real.sqrt (∑ u : V, x u ^ 2) * Real.sqrt (∑ v : V, y v ^ 2) :=
  ⟨fun h ↦ ⟨h.nonneg, h.isRegularOfDegree, fun _ _ hx hy ↦ h.bilinear_bound_real hx hy⟩,
    fun ⟨hμ, hreg, hreal⟩ ↦ isSpectralExpander_iff_transpose_mulVec.mpr
      ⟨hμ, hreg, fun _ hg ↦ transpose_mulVec_dotProduct_le_of_real_bilinear hreg hreal hg⟩⟩

/-- Every `d`-regular digraph is trivially a `(d, d)`-spectral expander by Schur's test
(Cauchy–Schwarz on incoming arcs). -/
theorem IsRegularOfDegree.isSpectralExpander_self [Fintype V] {D : Digraph V} {d : ℕ}
    (hD : D.IsRegularOfDegree d) : D.IsSpectralExpander d (d : ℝ) := by
  classical
  rw [isSpectralExpander_iff_transpose_mulVec]
  refine ⟨Nat.cast_nonneg d, hD, fun g _ ↦ ?_⟩
  have hidem : ∀ u v : V, adjMatrix D ℝ u v ^ 2 = adjMatrix D ℝ u v := fun u v ↦ by
    simp only [adjMatrix_apply]; split_ifs <;> norm_num
  have hpt : ∀ v : V, ((adjMatrix D ℝ)ᵀ *ᵥ g) v * ((adjMatrix D ℝ)ᵀ *ᵥ g) v ≤
      (d : ℝ) * ∑ u : V, adjMatrix D ℝ u v * (g u * g u) := fun v ↦ by
    have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset V)
      (fun u ↦ adjMatrix D ℝ u v) (fun u ↦ adjMatrix D ℝ u v * g u)
    have hlhs : ∑ u : V, adjMatrix D ℝ u v * (adjMatrix D ℝ u v * g u) =
        ((adjMatrix D ℝ)ᵀ *ᵥ g) v := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact sum_congr rfl fun u _ ↦ by rw [← mul_assoc, ← sq, hidem]
    have hrhs1 : ∑ u : V, adjMatrix D ℝ u v ^ 2 = (d : ℝ) := by
      simp_rw [hidem]; exact hD.sum_adjMatrix_col ℝ v
    have hrhs2 : ∑ u : V, (adjMatrix D ℝ u v * g u) ^ 2 =
        ∑ u : V, adjMatrix D ℝ u v * (g u * g u) :=
      sum_congr rfl fun u _ ↦ by rw [mul_pow, hidem, sq (g u)]
    rw [hlhs, hrhs1, hrhs2] at hcs; simpa only [sq] using hcs
  calc ((adjMatrix D ℝ)ᵀ *ᵥ g) ⬝ᵥ ((adjMatrix D ℝ)ᵀ *ᵥ g)
      ≤ ∑ v : V, (d : ℝ) * ∑ u : V, adjMatrix D ℝ u v * (g u * g u) := sum_le_sum fun v _ ↦ hpt v
    _ = (d : ℝ) * ∑ u : V, (∑ v : V, adjMatrix D ℝ u v) * (g u * g u) := by
        rw [← mul_sum, sum_comm]; congr 1; simp_rw [← sum_mul]
    _ = (d : ℝ) ^ 2 * (g ⬝ᵥ g) := by
        simp_rw [hD.sum_adjMatrix_row ℝ, ← mul_sum, dotProduct, ← mul_assoc, sq]

@[simp] theorem isSpectralExpander_bot_zero [Fintype V] :
    (⊥ : Digraph V).IsSpectralExpander 0 0 := by
  simpa using isRegularOfDegree_bot_zero.isSpectralExpander_self

@[simp] theorem isSpectralExpander_top_zero [Fintype V] :
    (⊤ : Digraph V).IsSpectralExpander (Fintype.card V) 0 := by
  refine ⟨le_rfl, isRegularOfDegree_top, fun x y hx _ ↦ ?_⟩
  have hzero : (∑ u : V, ∑ v : V, adjMatrix (⊤ : Digraph V) ℂ u v * x u * y v) = 0 := by
    simp only [adjMatrix_top, Matrix.of_apply, one_mul, ← mul_sum, ← sum_mul, hx, zero_mul]
  rw [hzero, norm_zero, zero_mul, zero_mul]

/-- Helper constructor: a `d`-regular digraph whose centered adjacency matrix `A - (d / |V|) J`
satisfies the complex bilinear bound with constant `μ ≥ 0` on all vectors `x, y` is a
`(d, μ)`-spectral expander. -/
theorem isSpectralExpander_of_sub_mean_bound [Fintype V] {D : Digraph V} {d : ℕ} {μ : ℝ}
    (hμ : 0 ≤ μ) (hreg : D.IsRegularOfDegree d)
    (hbd : ∀ (x y : V → ℂ),
      ‖∑ u : V, ∑ v : V,
          (adjMatrix D ℂ u v - (d : ℂ) / (Fintype.card V : ℂ)) * x u * y v‖ ≤
        μ * Real.sqrt (∑ u : V, ‖x u‖ ^ 2) * Real.sqrt (∑ v : V, ‖y v‖ ^ 2)) :
    D.IsSpectralExpander d μ := by
  refine ⟨hμ, hreg, fun x y _ hy ↦ ?_⟩
  have hmean : (∑ u : V, ∑ v : V, ((d : ℂ) / (Fintype.card V : ℂ)) * x u * y v) = 0 := by
    calc _ = ∑ u : V, ((d : ℂ) / (Fintype.card V : ℂ)) * x u * ∑ v : V, y v :=
            sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
      _ = 0 := by simp [hy]
  have heq : (∑ u : V, ∑ v : V,
      (adjMatrix D ℂ u v - (d : ℂ) / (Fintype.card V : ℂ)) * x u * y v) =
      ∑ u : V, ∑ v : V, adjMatrix D ℂ u v * x u * y v := by
    simp_rw [sub_mul, sum_sub_distrib, hmean, sub_zero]
  rw [← heq]; exact hbd x y

private lemma sum_sub_mean_eq_centered {K : Type*} [Field K] [Fintype V] {D : Digraph V} {d : ℕ}
    (hreg : D.IsRegularOfDegree d) (hn : (Fintype.card V : K) ≠ 0) (x y : V → K) :
    let cx : K := (∑ u : V, x u) / (Fintype.card V : K)
    let cy : K := (∑ v : V, y v) / (Fintype.card V : K)
    (∑ u : V, ∑ v : V, (adjMatrix D K u v - (d : K) / (Fintype.card V : K)) * x u * y v) =
      ∑ u : V, ∑ v : V, adjMatrix D K u v * (x u - cx) * (y v - cy) := by
  intro cx cy
  have hx : ∑ u : V, x u = (Fintype.card V : K) * cx := by simp [cx, mul_div_cancel₀ _ hn]
  have hy : ∑ v : V, y v = (Fintype.card V : K) * cy := by simp [cy, mul_div_cancel₀ _ hn]
  have hrhs : ∀ u v : V, adjMatrix D K u v * (x u - cx) * (y v - cy) =
      adjMatrix D K u v * x u * y v - adjMatrix D K u v * x u * cy -
        adjMatrix D K u v * cx * y v + adjMatrix D K u v * cx * cy := fun _ _ ↦ by ring
  simp_rw [sub_mul, hrhs, sum_add_distrib, sum_sub_distrib]
  have h1 : (∑ u : V, ∑ v : V, adjMatrix D K u v * x u * cy) =
      (d : K) * (Fintype.card V : K) * cx * cy := by
    have hs : ∀ u : V, ∑ v : V, adjMatrix D K u v * x u * cy =
        (∑ v : V, adjMatrix D K u v) * (x u * cy) := fun u ↦ by
      rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hs, hreg.sum_adjMatrix_row K, ← mul_sum, ← sum_mul, hx]; ring
  have h2 : (∑ u : V, ∑ v : V, adjMatrix D K u v * cx * y v) =
      (d : K) * (Fintype.card V : K) * cx * cy := by
    rw [sum_comm]
    have hs : ∀ v : V, ∑ u : V, adjMatrix D K u v * cx * y v =
        (∑ u : V, adjMatrix D K u v) * (cx * y v) := fun v ↦ by
      rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hs, hreg.sum_adjMatrix_col K, ← mul_sum, hy]; ring
  have h3 : (∑ u : V, ∑ v : V, adjMatrix D K u v * cx * cy) =
      (d : K) * (Fintype.card V : K) * cx * cy := by
    have hsumA : (∑ u : V, ∑ v : V, adjMatrix D K u v * cx * cy) =
        (∑ u : V, ∑ v : V, adjMatrix D K u v) * (cx * cy) := by
      rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by
        rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [hsumA, D.sum_adjMatrix K, hreg.arcCount_eq]; push_cast; ring
  have h4 : (∑ u : V, ∑ v : V, ((d : K) / (Fintype.card V : K)) * x u * y v) =
      (d : K) * (Fintype.card V : K) * cx * cy := by
    have hf : (∑ u : V, ∑ v : V, ((d : K) / (Fintype.card V : K)) * x u * y v) =
        ((d : K) / (Fintype.card V : K)) * ((∑ u : V, x u) * ∑ v : V, y v) := by
      rw [sum_mul, mul_sum]; refine sum_congr rfl fun _ _ ↦ ?_
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [hf, hx, hy]; field_simp [hn]
  rw [h1, h2, h3, h4]; ring

private lemma sum_norm_sub_mean_sq [Fintype V] (hV : 0 < Fintype.card V) (x : V → ℂ) :
    let c : ℂ := (∑ u : V, x u) / (Fintype.card V : ℂ)
    ∑ u : V, ‖x u - c‖ ^ 2 = (∑ u : V, ‖x u‖ ^ 2) - (Fintype.card V : ℝ) * ‖c‖ ^ 2 := by
  intro c
  have hn0 : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hV.ne'
  have hsum_x : ∑ u : V, x u = (Fintype.card V : ℂ) * c := by simp [c, mul_div_cancel₀ _ hn0]
  have hpt : ∀ u : V, ‖x u - c‖ ^ 2 =
      ‖x u‖ ^ 2 - 2 * ((x u).re * c.re + (x u).im * c.im) + ‖c‖ ^ 2 := fun u ↦ by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_add_distrib, ← sum_mul,
    ← Complex.re_sum, ← Complex.im_sum, hsum_x]
  have hre : ((Fintype.card V : ℂ) * c).re = (Fintype.card V : ℝ) * c.re := by simp
  have him : ((Fintype.card V : ℂ) * c).im = (Fintype.card V : ℝ) * c.im := by simp
  rw [hre, him, sum_const, card_univ, nsmul_eq_mul, Complex.sq_norm, Complex.normSq_apply]; ring

/-- Every `(d, μ)`-spectral expander satisfies the centered sub-mean bilinear bound on arbitrary
complex vectors `x, y : V → ℂ` (without zero-sum assumptions). -/
theorem IsSpectralExpander.sub_mean_bilinear_bound [Fintype V] {D : Digraph V} {d : ℕ} {μ : ℝ}
    (h : D.IsSpectralExpander d μ) (x y : V → ℂ) :
    ‖∑ u : V, ∑ v : V, (adjMatrix D ℂ u v - (d : ℂ) / (Fintype.card V : ℂ)) * x u * y v‖ ≤
      μ * Real.sqrt (∑ u : V, ‖x u‖ ^ 2) * Real.sqrt (∑ v : V, ‖y v‖ ^ 2) := by
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV; simp
  · have hVpos : 0 < Fintype.card V := Nat.pos_of_ne_zero hV
    have hn0 : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hV
    let cx : ℂ := (∑ u : V, x u) / (Fintype.card V : ℂ)
    let cy : ℂ := (∑ v : V, y v) / (Fintype.card V : ℂ)
    have hx0 : ∑ u : V, (x u - cx) = 0 := by simp [cx, mul_div_cancel₀ _ hn0]
    have hy0 : ∑ v : V, (y v - cy) = 0 := by simp [cy, mul_div_cancel₀ _ hn0]
    rw [sum_sub_mean_eq_centered h.isRegularOfDegree hn0 x y]
    have hle : ∀ z : V → ℂ, ∑ u : V, ‖z u - (∑ w, z w) / (Fintype.card V : ℂ)‖ ^ 2 ≤
        ∑ u : V, ‖z u‖ ^ 2 := fun z ↦ by
      rw [sum_norm_sub_mean_sq hVpos z]
      exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    exact (h.bilinear_bound hx0 hy0).trans <|
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hle x)) h.nonneg)
        (Real.sqrt_le_sqrt (hle y)) (Real.sqrt_nonneg _)
        (mul_nonneg h.nonneg (Real.sqrt_nonneg _))

/-- Equivalence between `IsSpectralExpander` and the centered sub-mean bilinear bound on all
complex vectors. -/
theorem isSpectralExpander_iff_sub_mean_bound [Fintype V] {D : Digraph V} {d : ℕ} {μ : ℝ} :
    D.IsSpectralExpander d μ ↔
      0 ≤ μ ∧ D.IsRegularOfDegree d ∧
        ∀ (x y : V → ℂ),
          ‖∑ u : V, ∑ v : V,
              (adjMatrix D ℂ u v - (d : ℂ) / (Fintype.card V : ℂ)) * x u * y v‖ ≤
            μ * Real.sqrt (∑ u : V, ‖x u‖ ^ 2) * Real.sqrt (∑ v : V, ‖y v‖ ^ 2) :=
  ⟨fun h ↦ ⟨h.nonneg, h.isRegularOfDegree, h.sub_mean_bilinear_bound⟩,
    fun ⟨hμ, hreg, hbd⟩ ↦ isSpectralExpander_of_sub_mean_bound hμ hreg hbd⟩

/-- Every complex eigenvalue of `D.adjMatrix ℂ` possessing a nonzero zero-sum eigenvector has
modulus at most `μ` whenever `D.IsSpectralExpander d μ`. -/
theorem IsSpectralExpander.eigenvalue_norm_le [Fintype V] {D : Digraph V} {d : ℕ} {μ : ℝ}
    (h : D.IsSpectralExpander d μ) {lam : ℂ} {v : V → ℂ} (hv : v ≠ 0) (hsum : ∑ u : V, v u = 0)
    (heig : adjMatrix D ℂ *ᵥ v = lam • v) : ‖lam‖ ≤ μ := by
  have hstar_sum : ∑ u : V, star (v u) = 0 := by rw [← star_sum, hsum, star_zero]
  have hbd := h.bilinear_bound hstar_sum hsum
  have hnorm_star : ∑ u : V, ‖star (v u)‖ ^ 2 = ∑ u : V, ‖v u‖ ^ 2 :=
    sum_congr rfl fun _ _ ↦ by rw [Complex.star_def, Complex.norm_conj]
  have hform : (∑ u : V, ∑ w : V, adjMatrix D ℂ u w * star (v u) * v w) =
      lam * ((∑ u : V, ‖v u‖ ^ 2 : ℝ) : ℂ) := by
    calc _ = ∑ u : V, star (v u) * (adjMatrix D ℂ *ᵥ v) u := sum_congr rfl fun _ _ ↦ by
            simp only [Matrix.mulVec, dotProduct, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      _ = lam * ∑ u : V, (v u * star (v u)) := by
          rw [mul_sum]; exact sum_congr rfl fun u _ ↦ by rw [heig]; simp; ring
      _ = lam * ((∑ u : V, ‖v u‖ ^ 2 : ℝ) : ℂ) := by
          congr 1; rw [Complex.ofReal_sum]
          exact sum_congr rfl fun u _ ↦ by rw [Complex.star_def, Complex.sq_norm, Complex.mul_conj]
  have hpos : 0 < ∑ u : V, ‖v u‖ ^ 2 := by
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hv
    exact sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨u₀, mem_univ u₀, sq_pos_of_pos (norm_pos_iff.mpr hu₀)⟩
  rw [hform, hnorm_star, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
    mul_assoc, Real.mul_self_sqrt hpos.le] at hbd
  exact le_of_mul_le_mul_right hbd hpos

end SpectralExpansion

/-! ### Directed Expander Mixing Lemma -/

section ExpanderMixing
variable {V : Type*}

/-- **Directed expander mixing lemma (strong density-adjusted form)**: for a `(d, μ)`-spectral
expander `D` on a nonempty finite vertex set `V` (`0 < Fintype.card V`) and any `B, C : Finset V`,
`|e(B, C) - (d / |V|) |B| |C|| ≤ μ * √(|B| (1 - |B| / |V|)) * √(|C| (1 - |C| / |V|))`. -/
theorem IsSpectralExpander.abs_card_interedges_sub_le_density [Fintype V] {D : Digraph V}
    {d : ℕ} {μ : ℝ} (hD : D.IsSpectralExpander d μ) (hV : 0 < Fintype.card V)
    (B C : Finset V) :
    |(#(D.interedges B C) : ℝ) - (d : ℝ) / (Fintype.card V : ℝ) * (#B : ℝ) * (#C : ℝ)| ≤
      μ * Real.sqrt ((#B : ℝ) * (1 - (#B : ℝ) / Fintype.card V)) *
        Real.sqrt ((#C : ℝ) * (1 - (#C : ℝ) / Fintype.card V)) := by
  classical
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV.ne'
  let indB : V → ℝ := fun u ↦ if u ∈ B then 1 else 0
  let indC : V → ℝ := fun v ↦ if v ∈ C then 1 else 0
  have hsum_ind : ∀ S : Finset V, (∑ u : V, if u ∈ S then (1 : ℝ) else 0) = (#S : ℝ) :=
    fun _ ↦ by simp [sum_ite_mem]
  let xB : V → ℝ := fun u ↦ indB u - (∑ w : V, indB w) / (Fintype.card V : ℝ)
  let yC : V → ℝ := fun v ↦ indC v - (∑ w : V, indC w) / (Fintype.card V : ℝ)
  have hsum0 : ∀ f : V → ℝ, ∑ u : V, (f u - (∑ w : V, f w) / (Fintype.card V : ℝ)) = 0 :=
    fun _ ↦ by simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hn_ne, sub_self]
  have hsq_ind : ∀ S : Finset V,
      ∑ u : V, ((if u ∈ S then (1 : ℝ) else 0) - (#S : ℝ) / (Fintype.card V : ℝ)) ^ 2 =
        (#S : ℝ) * (1 - (#S : ℝ) / (Fintype.card V : ℝ)) := fun S ↦ by
    have hpt : ∀ u : V, ((if u ∈ S then (1 : ℝ) else 0) - (#S : ℝ) / (Fintype.card V : ℝ)) ^ 2 =
        (if u ∈ S then (1 : ℝ) else 0) -
          2 * ((#S : ℝ) / (Fintype.card V : ℝ)) * (if u ∈ S then (1 : ℝ) else 0) +
          ((#S : ℝ) / (Fintype.card V : ℝ)) ^ 2 := fun _ ↦ by split_ifs <;> ring
    simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum_ind, sum_const, card_univ,
      nsmul_eq_mul]; field_simp [hn_ne]; ring
  have he_sum : (∑ u : V, ∑ v : V, adjMatrix D ℝ u v * indB u * indC v) =
      (#(D.interedges B C) : ℝ) := by
    rw [natCast_card_interedges_eq_sum (R := ℝ) D B C]
    have step : (∑ u : V, ∑ v : V, adjMatrix D ℝ u v * indB u * indC v) =
        ∑ u : V, if u ∈ B then ∑ v : V, if v ∈ C then adjMatrix D ℝ u v else 0 else 0 :=
      sum_congr rfl fun u _ ↦ by
        by_cases hu : u ∈ B
        · simp only [indB, hu, ↓reduceIte, mul_one]
          exact sum_congr rfl fun v _ ↦ by by_cases hv : v ∈ C <;> simp [indC, hv]
        · simp [indB, hu]
    rw [step, sum_ite_mem, univ_inter]
    exact sum_congr rfl fun _ _ ↦ by rw [sum_ite_mem, univ_inter]
  have hbil : (∑ u : V, ∑ v : V, adjMatrix D ℝ u v * xB u * yC v) =
      (#(D.interedges B C) : ℝ) - (d : ℝ) / (Fintype.card V : ℝ) * (#B : ℝ) * (#C : ℝ) := by
    rw [← sum_sub_mean_eq_centered hD.isRegularOfDegree hn_ne indB indC]
    have hsplit : ∀ u v : V, (adjMatrix D ℝ u v - (d : ℝ) / (Fintype.card V : ℝ)) * indB u *
        indC v = adjMatrix D ℝ u v * indB u * indC v -
          ((d : ℝ) / (Fintype.card V : ℝ)) * (indB u * indC v) := fun _ _ ↦ by ring
    have hmean : ∑ u : V, ∑ v : V, ((d : ℝ) / (Fintype.card V : ℝ)) * (indB u * indC v) =
        (d : ℝ) / (Fintype.card V : ℝ) * (#B : ℝ) * (#C : ℝ) := by
      simp_rw [← mul_sum, ← sum_mul, indB, indC, hsum_ind]; ring
    simp_rw [hsplit, sum_sub_distrib, he_sum, hmean]
  have hbd := hD.bilinear_bound_real (hsum0 indB) (hsum0 indC)
  have hx_eq : ∑ u : V, xB u ^ 2 = (#B : ℝ) * (1 - (#B : ℝ) / Fintype.card V) := by
    simpa only [xB, indB, hsum_ind] using hsq_ind B
  have hy_eq : ∑ v : V, yC v ^ 2 = (#C : ℝ) * (1 - (#C : ℝ) / Fintype.card V) := by
    simpa only [yC, indC, hsum_ind] using hsq_ind C
  rwa [hbil, hx_eq, hy_eq] at hbd

/-- **Directed expander mixing lemma (standard ratio form)**: holds for every finite vertex type `V`
(including empty `V`). -/
theorem IsSpectralExpander.abs_card_interedges_sub_div_le_mul_sqrt_card [Fintype V]
    {D : Digraph V} {d : ℕ} {μ : ℝ} (hD : D.IsSpectralExpander d μ) (B C : Finset V) :
    |(#(D.interedges B C) : ℝ) - (d : ℝ) / (Fintype.card V : ℝ) * ((#B : ℝ) * (#C : ℝ))| ≤
      μ * Real.sqrt ((#B : ℝ) * (#C : ℝ)) := by
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    rw [eq_empty_of_isEmpty B, eq_empty_of_isEmpty C]; simp
  · have hle_sub : ∀ S : Finset V, (#S : ℝ) * (1 - (#S : ℝ) / Fintype.card V) ≤ (#S : ℝ) :=
      fun S ↦ by
        have hS : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
        nlinarith [div_nonneg hS (Nat.cast_nonneg (Fintype.card V))]
    calc _ = |(#(D.interedges B C) : ℝ) - (d : ℝ) / (Fintype.card V : ℝ) * (#B : ℝ) * (#C : ℝ)| :=
            by ring_nf
      _ ≤ μ * Real.sqrt ((#B : ℝ) * (1 - (#B : ℝ) / Fintype.card V)) *
            Real.sqrt ((#C : ℝ) * (1 - (#C : ℝ) / Fintype.card V)) :=
          hD.abs_card_interedges_sub_le_density (Nat.pos_of_ne_zero hV) B C
      _ ≤ μ * Real.sqrt (#B : ℝ) * Real.sqrt (#C : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hle_sub B)) hD.nonneg)
            (Real.sqrt_le_sqrt (hle_sub C)) (Real.sqrt_nonneg _)
            (mul_nonneg hD.nonneg (Real.sqrt_nonneg _))
      _ = μ * Real.sqrt ((#B : ℝ) * (#C : ℝ)) := by
          rw [mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _)]

/-- **Directed expander mixing lemma (cleared-denominator form)**: division-free bound holding for
every finite vertex type `V` (including empty `V`). -/
theorem IsSpectralExpander.abs_card_mul_interedges_sub_le [Fintype V] {D : Digraph V}
    {d : ℕ} {μ : ℝ} (hD : D.IsSpectralExpander d μ) (B C : Finset V) :
    |(Fintype.card V : ℝ) * (#(D.interedges B C) : ℝ) - (d : ℝ) * ((#B : ℝ) * (#C : ℝ))| ≤
      (Fintype.card V : ℝ) * μ * Real.sqrt ((#B : ℝ) * (#C : ℝ)) := by
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    rw [eq_empty_of_isEmpty B, eq_empty_of_isEmpty C]; simp
  · have hn_nn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV
    calc _ = |(Fintype.card V : ℝ) * ((#(D.interedges B C) : ℝ) -
                (d : ℝ) / (Fintype.card V : ℝ) * ((#B : ℝ) * (#C : ℝ)))| := by
            congr 1; field_simp [hn_ne]
      _ = (Fintype.card V : ℝ) * |(#(D.interedges B C) : ℝ) -
            (d : ℝ) / (Fintype.card V : ℝ) * ((#B : ℝ) * (#C : ℝ))| := by
            rw [abs_mul, abs_of_nonneg hn_nn]
      _ ≤ (Fintype.card V : ℝ) * (μ * Real.sqrt ((#B : ℝ) * (#C : ℝ))) :=
          mul_le_mul_of_nonneg_left (hD.abs_card_interedges_sub_div_le_mul_sqrt_card B C) hn_nn
      _ = _ := (mul_assoc _ _ _).symm
end ExpanderMixing

/-! ### Non-Vacuity Witnesses and the Binary de Bruijn Counterexample -/

section WitnessesAndDeBruijn
/-- The directed $2$-cycle on `Fin 2`, with an arc `u → v` if and only if `u ≠ v`. -/
def directedCycleTwo : Digraph (Fin 2) where Adj u v := u ≠ v

lemma directedCycleTwo_def : directedCycleTwo = ⟨fun u v : Fin 2 ↦ u ≠ v⟩ := rfl

@[simp, grind =] theorem directedCycleTwo_adj (u v : Fin 2) :
    directedCycleTwo.Adj u v ↔ u ≠ v := .rfl

instance instDecidableRelDirectedCycleTwo : DecidableRel directedCycleTwo.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v))

/-- The directed $2$-cycle on `Fin 2` is $1$-regular. -/
theorem isRegularOfDegree_directedCycleTwo : directedCycleTwo.IsRegularOfDegree 1 := by
  intro v; rw [directedCycleTwo.outDegree_eq_card_filter, directedCycleTwo.inDegree_eq_card_filter]
  simp only [directedCycleTwo_adj]; revert v; decide

/-- The directed $2$-cycle on `Fin 2` is a `(1, μ)`-spectral expander if and only if `1 ≤ μ`. -/
theorem isSpectralExpander_directedCycleTwo_iff {μ : ℝ} :
    directedCycleTwo.IsSpectralExpander 1 μ ↔ 1 ≤ μ := by
  refine ⟨fun h ↦ ?_, fun hμ ↦
    (isRegularOfDegree_directedCycleTwo.isSpectralExpander_self).mono (by simpa using hμ)⟩
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hx : ∑ i : Fin 2, x i = 0 := by simp [Fin.sum_univ_two, x]
  have hbd := h.bilinear_bound_real hx hx
  have hsum : (∑ u : Fin 2, ∑ v : Fin 2, adjMatrix directedCycleTwo ℝ u v * x u * x v) = -2 := by
    simp only [Fin.sum_univ_two, adjMatrix_apply, directedCycleTwo_adj, x]; norm_num
  have hnorm : ∑ u : Fin 2, x u ^ 2 = 2 := by simp [x]
  rw [hsum, hnorm, mul_assoc, Real.mul_self_sqrt (by norm_num)] at hbd
  norm_num at hbd; linarith

/-- The directed $2$-cycle on `Fin 2` is a `(1, 1)`-spectral expander. -/
theorem isSpectralExpander_directedCycleTwo_one : directedCycleTwo.IsSpectralExpander 1 1 :=
  isSpectralExpander_directedCycleTwo_iff.mpr le_rfl

/-- The directed $2$-cycle on `Fin 2` is not a `(1, 0)`-spectral expander. -/
theorem not_isSpectralExpander_directedCycleTwo_zero : ¬ directedCycleTwo.IsSpectralExpander 1 0 :=
  fun h ↦ by linarith [isSpectralExpander_directedCycleTwo_iff.mp h]

/-- The complete looped digraph `⊤` on `Fin 2` is a `(2, 0)`-spectral expander. -/
theorem isSpectralExpander_top_fin_two : (⊤ : Digraph (Fin 2)).IsSpectralExpander 2 0 := by
  simpa using isSpectralExpander_top_zero (V := Fin 2)

/-- Nontrivial positive and negative witnesses for `Digraph.IsRegularOfDegree` on `Fin 2`. -/
theorem exists_fin_two_isRegularOfDegree_and_not_isRegularOfDegree :
    (∃ D : Digraph (Fin 2), D.IsRegularOfDegree 1) ∧
      ∃ E : Digraph (Fin 2), ∀ d : ℕ, ¬ E.IsRegularOfDegree d := by
  refine ⟨⟨directedCycleTwo, isRegularOfDegree_directedCycleTwo⟩,
    ⟨⟨fun u v ↦ u = 0 ∧ v = 1⟩, fun d hd ↦ ?_⟩⟩
  have h0 : (⟨fun u v : Fin 2 ↦ u = 0 ∧ v = 1⟩ : Digraph (Fin 2)).outDegree 0 = 1 := by
    classical rw [Digraph.outDegree_eq_card_filter]; decide
  have h1 : (⟨fun u v : Fin 2 ↦ u = 0 ∧ v = 1⟩ : Digraph (Fin 2)).outDegree 1 = 0 := by
    classical rw [Digraph.outDegree_eq_card_filter]; decide
  have hd0 := hd.outDegree_eq 0; have hd1 := hd.outDegree_eq 1; omega

/-- Nontrivial positive and negative witnesses for `Digraph.IsSpectralExpander` on `Fin 2`. -/
theorem exists_fin_two_isSpectralExpander_and_not_isSpectralExpander :
    (∃ D : Digraph (Fin 2), D.IsSpectralExpander 2 0) ∧
      (∃ D : Digraph (Fin 2), D.IsSpectralExpander 1 1 ∧ ¬ D.IsSpectralExpander 1 0) :=
  ⟨⟨⊤, isSpectralExpander_top_fin_two⟩,
    ⟨directedCycleTwo, isSpectralExpander_directedCycleTwo_one,
      not_isSpectralExpander_directedCycleTwo_zero⟩⟩

/-- The $4$-vertex $2$-regular binary de Bruijn digraph on `Fin 2 × Fin 2`, with an arc
`(a, b) → (c, d)` if and only if `b = c`. -/
def deBruijnDigraphTwo : Digraph (Fin 2 × Fin 2) where Adj u v := u.2 = v.1

lemma deBruijnDigraphTwo_def :
    deBruijnDigraphTwo = ⟨fun u v : Fin 2 × Fin 2 ↦ u.2 = v.1⟩ := rfl

@[simp, grind =] theorem deBruijnDigraphTwo_adj (u v : Fin 2 × Fin 2) :
    deBruijnDigraphTwo.Adj u v ↔ u.2 = v.1 := .rfl

instance instDecidableRelDeBruijnDigraphTwo : DecidableRel deBruijnDigraphTwo.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.2 = v.1))

/-- The binary de Bruijn digraph `deBruijnDigraphTwo` is $2$-regular. -/
theorem isRegularOfDegree_deBruijnDigraphTwo : deBruijnDigraphTwo.IsRegularOfDegree 2 := by
  intro v
  rw [deBruijnDigraphTwo.outDegree_eq_card_filter, deBruijnDigraphTwo.inDegree_eq_card_filter]
  simp only [deBruijnDigraphTwo_adj]; revert v; decide

/-- Every ordered pair of vertices in `deBruijnDigraphTwo` is joined by a directed walk of
length $2$ (strong connectivity of diameter $2$). -/
theorem exists_walk_two_deBruijnDigraphTwo (u v : Fin 2 × Fin 2) :
    ∃ w : Fin 2 × Fin 2, deBruijnDigraphTwo.Adj u w ∧ deBruijnDigraphTwo.Adj w v :=
  ⟨(u.2, v.1), rfl, rfl⟩

/-- Over any semiring `R`, the square of the adjacency matrix of `deBruijnDigraphTwo` is the
all-ones matrix `J`. -/
theorem adjMatrix_sq_deBruijnDigraphTwo (R : Type*) [Semiring R] :
    (adjMatrix deBruijnDigraphTwo R) ^ 2 = Matrix.of fun _ _ ↦ (1 : R) := by
  ext u v; rw [sq, Matrix.mul_apply, Matrix.of_apply]
  have heq : ∀ w : Fin 2 × Fin 2,
      adjMatrix deBruijnDigraphTwo R u w * adjMatrix deBruijnDigraphTwo R w v =
        if w = (u.2, v.1) then 1 else 0 := fun w ↦ by
    rw [adjMatrix_apply deBruijnDigraphTwo R u w, adjMatrix_apply deBruijnDigraphTwo R w v]
    rcases eq_or_ne w (u.2, v.1) with rfl | hne
    · simp
    · simp only [deBruijnDigraphTwo_adj, hne, ↓reduceIte]
      by_cases h1 : u.2 = w.1
      · have h2 : w.2 ≠ v.1 := fun h2 ↦ hne (Prod.ext h1.symm h2); simp [h1, h2]
      · simp [h1]
  simp_rw [heq]; simp

/-- The adjacency matrix of `deBruijnDigraphTwo` is not normal: `A * Aᵀ ≠ Aᵀ * A` over `ℝ`. -/
theorem adjMatrix_mul_transpose_ne_transpose_mul_deBruijnDigraphTwo :
    adjMatrix deBruijnDigraphTwo ℝ * (adjMatrix deBruijnDigraphTwo ℝ)ᵀ ≠
      (adjMatrix deBruijnDigraphTwo ℝ)ᵀ * adjMatrix deBruijnDigraphTwo ℝ := by
  intro heq
  have hpt := congrFun (congrFun heq (0, 0)) (1, 0)
  rw [deBruijnDigraphTwo.adjMatrix_mul_transpose_apply_eq_card_filter ℝ (0, 0) (1, 0),
    deBruijnDigraphTwo.transpose_mul_adjMatrix_apply_eq_card_filter ℝ (0, 0) (1, 0)] at hpt
  have hout : #(univ.filter fun w : Fin 2 × Fin 2 ↦
      deBruijnDigraphTwo.Adj (0, 0) w ∧ deBruijnDigraphTwo.Adj (1, 0) w) = 2 := by decide
  have hin : #(univ.filter fun w : Fin 2 × Fin 2 ↦
      deBruijnDigraphTwo.Adj w (0, 0) ∧ deBruijnDigraphTwo.Adj w (1, 0)) = 0 := by decide
  rw [hout, hin] at hpt; norm_num at hpt

/-- Every complex eigenvalue of `deBruijnDigraphTwo.adjMatrix ℂ` is either `2` or `0`. -/
theorem eq_two_or_eq_zero_of_mulVec_deBruijnDigraphTwo {μ : ℂ} {v : (Fin 2 × Fin 2) → ℂ}
    (hv : v ≠ 0) (heig : adjMatrix deBruijnDigraphTwo ℂ *ᵥ v = μ • v) : μ = 2 ∨ μ = 0 := by
  let A := adjMatrix deBruijnDigraphTwo ℂ
  let J : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
  have hM2 : A * A = J := by rw [← sq]; exact adjMatrix_sq_deBruijnDigraphTwo ℂ
  have hJv : J *ᵥ v = (μ ^ 2) • v := by
    rw [← hM2, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul, sq]
  have hMJv : A *ᵥ (J *ᵥ v) = (2 : ℂ) • (J *ᵥ v) := by
    have hJ : J *ᵥ v = const (Fin 2 × Fin 2) (∑ w : Fin 2 × Fin 2, v w) := by
      ext u; simp [J, Matrix.mulVec, dotProduct]
    rw [hJ, isRegularOfDegree_deBruijnDigraphTwo.adjMatrix_mulVec_const]; ext u; simp
  have hM3v : (μ ^ 3) • v = (2 * μ ^ 2) • v := by
    calc (μ ^ 3) • v = (μ ^ 2) • (μ • v) := by rw [smul_smul]; ring_nf
      _ = A *ᵥ ((μ ^ 2) • v) := by rw [Matrix.mulVec_smul, heig]
      _ = (2 * μ ^ 2) • v := by rw [← hJv, hMJv, hJv, smul_smul]
  obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hv
  have hpt := congrFun hM3v u₀; simp only [Pi.smul_apply, smul_eq_mul] at hpt
  have hpoly : (μ ^ 2 * (μ - 2)) * v u₀ = 0 := by linear_combination hpt
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hpoly).resolve_right hu₀) with h0 | h2
  · exact Or.inr (sq_eq_zero_iff.mp h0)
  · exact Or.inl (sub_eq_zero.mp h2)

/-- The `2`-eigenspace of `deBruijnDigraphTwo.adjMatrix ℂ` consists precisely of constant
vectors. -/
theorem mulVec_eq_two_smul_iff_const_deBruijnDigraphTwo (v : (Fin 2 × Fin 2) → ℂ) :
    adjMatrix deBruijnDigraphTwo ℂ *ᵥ v = (2 : ℂ) • v ↔
      ∃ c : ℂ, v = const (Fin 2 × Fin 2) c := by
  let A := adjMatrix deBruijnDigraphTwo ℂ
  constructor
  · intro heig
    have hM2 : (A * A) *ᵥ v = (4 : ℂ) • v := by
      rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul]; norm_num
    rw [← sq, adjMatrix_sq_deBruijnDigraphTwo ℂ] at hM2
    refine ⟨(∑ w : Fin 2 × Fin 2, v w) / 4, ?_⟩
    ext u; have hpt := congrFun hM2 u
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, Pi.smul_apply,
      smul_eq_mul] at hpt
    simp only [const_apply]; linear_combination -hpt / 4
  · rintro ⟨c, rfl⟩
    rw [isRegularOfDegree_deBruijnDigraphTwo.adjMatrix_mulVec_const]; ext u; simp

private lemma card_interedges_deBruijn_witness :
    let B : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 0)}
    let C : Finset (Fin 2 × Fin 2) := {(0, 0), (0, 1)}
    #(deBruijnDigraphTwo.interedges B C) = 4 ∧ #B = 2 ∧ #C = 2 := by
  let B : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 0)}
  let C : Finset (Fin 2 × Fin 2) := {(0, 0), (0, 1)}
  have hB : #B = 2 := by decide
  have hC : #C = 2 := by decide
  have heq : deBruijnDigraphTwo.interedges B C = B ×ˢ C := by
    ext ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩; rw [mem_interedges_iff]
    simp only [mem_product, deBruijnDigraphTwo_adj, B, C, mem_insert, mem_singleton]
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> decide
  exact ⟨by rw [heq, card_product, hB, hC], hB, hC⟩

/-- Exact spectral-expansion threshold for `deBruijnDigraphTwo`: despite every non-trivial complex
eigenvalue being `0`, `deBruijnDigraphTwo` is a `(2, μ)`-spectral expander if and only if `2 ≤ μ`.
-/
theorem isSpectralExpander_deBruijnDigraphTwo_iff {μ : ℝ} :
    deBruijnDigraphTwo.IsSpectralExpander 2 μ ↔ 2 ≤ μ := by
  refine ⟨fun h ↦ ?_, fun hμ ↦
    (isRegularOfDegree_deBruijnDigraphTwo.isSpectralExpander_self).mono (by simpa using hμ)⟩
  let B : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 0)}
  let C : Finset (Fin 2 × Fin 2) := {(0, 0), (0, 1)}
  obtain ⟨hE, hB, hC⟩ := card_interedges_deBruijn_witness
  have hV : Fintype.card (Fin 2 × Fin 2) = 4 := by decide
  have hmix := h.abs_card_interedges_sub_le_density (by decide) B C
  change |(#(deBruijnDigraphTwo.interedges B C) : ℝ) -
      (2 : ℝ) / (Fintype.card (Fin 2 × Fin 2) : ℝ) * (#B : ℝ) * (#C : ℝ)| ≤
    μ * Real.sqrt ((#B : ℝ) * (1 - (#B : ℝ) / Fintype.card (Fin 2 × Fin 2))) *
      Real.sqrt ((#C : ℝ) * (1 - (#C : ℝ) / Fintype.card (Fin 2 × Fin 2))) at hmix
  rw [hE, hB, hC, hV] at hmix; norm_num at hmix; exact hmix

/-- `deBruijnDigraphTwo` is not a `(2, 0)`-spectral expander. -/
theorem not_isSpectralExpander_deBruijnDigraphTwo_zero :
    ¬ deBruijnDigraphTwo.IsSpectralExpander 2 0 :=
  fun h ↦ by linarith [isSpectralExpander_deBruijnDigraphTwo_iff.mp h]

/-- Counterexample to the eigenvalue-only formulation of directed expander mixing:
`deBruijnDigraphTwo` is a strongly connected $2$-regular digraph on $4$ vertices whose complex
adjacency matrix has simple eigenvalue `2` (constant eigenspace) and all other complex eigenvalues
equal to `0`, yet it fails `IsSpectralExpander 2 0` and violates the `μ = 0` expander mixing
inequality on `B = {(0, 0), (1, 0)}` and `C = {(0, 0), (0, 1)}`. -/
theorem exists_regular_digraph_eigenvalue_zero_not_expanderMixing :
    ∃ D : Digraph (Fin 2 × Fin 2),
      D.IsRegularOfDegree 2 ∧
      (∀ u v : Fin 2 × Fin 2, ∃ w : Fin 2 × Fin 2, D.Adj u w ∧ D.Adj w v) ∧
      (∀ (μ : ℂ) (v : (Fin 2 × Fin 2) → ℂ),
        v ≠ 0 → adjMatrix D ℂ *ᵥ v = μ • v → ‖μ‖ ≠ 2 → ‖μ‖ ≤ 0) ∧
      (∀ v : (Fin 2 × Fin 2) → ℂ,
        adjMatrix D ℂ *ᵥ v = (2 : ℂ) • v ↔ ∃ c : ℂ, v = const (Fin 2 × Fin 2) c) ∧
      ¬ D.IsSpectralExpander 2 0 ∧
      ∃ B C : Finset (Fin 2 × Fin 2),
        ¬ (|(#(D.interedges B C) : ℝ) -
            (2 : ℝ) / (Fintype.card (Fin 2 × Fin 2) : ℝ) * ((#B : ℝ) * (#C : ℝ))| ≤
          (0 : ℝ) * Real.sqrt ((#B : ℝ) * (#C : ℝ))) := by
  refine ⟨deBruijnDigraphTwo, isRegularOfDegree_deBruijnDigraphTwo,
    exists_walk_two_deBruijnDigraphTwo, ?_, mulVec_eq_two_smul_iff_const_deBruijnDigraphTwo,
    not_isSpectralExpander_deBruijnDigraphTwo_zero, ?_⟩
  · intro μ v hv heig hne
    rcases eq_two_or_eq_zero_of_mulVec_deBruijnDigraphTwo hv heig with rfl | rfl
    · exact absurd (by norm_num) hne
    · simp
  · let B : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 0)}
    let C : Finset (Fin 2 × Fin 2) := {(0, 0), (0, 1)}
    obtain ⟨hE, hB, hC⟩ := card_interedges_deBruijn_witness
    have hV : Fintype.card (Fin 2 × Fin 2) = 4 := by decide
    refine ⟨B, C, ?_⟩; rw [hE, hB, hC, hV]; norm_num

end WitnessesAndDeBruijn
end Digraph
