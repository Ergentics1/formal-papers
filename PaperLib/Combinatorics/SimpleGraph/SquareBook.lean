module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Domination.Packing
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Quadrangular Book Graphs and Their Domination Polynomials

This module develops the $n$-page quadrangular (Cartesian) book graph $B_n = K_{1, n} \square K_2$,
formed by identifying a common spine edge across $n$ copies of the $4$-cycle $C_4$, together with
its structural invariants, induced $C_4$ page embeddings, and exact domination polynomial:

1. **Quadrangular book graph (`squareBookGraph`)**: `SimpleGraph.squareBookGraph n` on
   `Option (Fin n) × Fin 2` defined as `starGraph none □ ⊤`, with decidable adjacency, spine/page/
   side adjacency characterizations, exact vertex count `2 * n + 2`, exact edge count `3 * n + 1`,
   exact spine degree `n + 1` and page degree `2`, connectedness, bipartiteness, and page-count
   monotonicity.
2. **Induced $C_4$ page embeddings and $B_1 \simeq_g C_4$**: canonical induced page embedding
   `SimpleGraph.squareBookGraphPageEmb n i : cycleGraph 4 ↪g squareBookGraph n` sending
   `0 ↦ (none, 0)`, `1 ↦ (none, 1)`, `2 ↦ (some i, 1)`, `3 ↦ (some i, 0)`, and canonical
   isomorphism `SimpleGraph.squareBookGraphOneIsoCycleGraphFour`
   (`squareBookGraph 1 ≃g cycleGraph 4`).
3. **Exact domination polynomial and sharpness witnesses**: for `1 ≤ n`,
   `SimpleGraph.dominationPolynomial_squareBookGraph` proves
   $D(B_n, x) = (x^2 + 2x)^n (2x + 1) + x^2 (1 + x)^{2n} - 2x^n$ by partitioning dominating sets
   according to membership of the two spine vertices `(none, 0)` and `(none, 1)`, accompanied by
   exact domination numbers and concrete evaluations at $n = 0$ ($D(B_0, x) = x^2 + 2x$, certifying
   sharpness of `1 ≤ n`) and $n = 1$ ($D(B_1, x) = D(C_4, x) = x^4 + 4x^3 + 6x^2$).

Note: the quadrangular book graph $K_{1, n} \square K_2$ (whose pages are $4$-cycles $C_4$) is
distinct from the triangular book graph `SimpleGraph.bookGraph k = K_2 ∨ I_k` (whose pages are
triangles $K_3$) in `PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph`.

## Main declarations

- **Definition and structural API**: `SimpleGraph.squareBookGraph`,
  `SimpleGraph.squareBookGraph_def`, `SimpleGraph.instDecidableRelSquareBookGraphAdj`,
  `SimpleGraph.squareBookGraph_adj`, `SimpleGraph.squareBookGraph_adj_spine`,
  `SimpleGraph.squareBookGraph_adj_page`, `SimpleGraph.squareBookGraph_adj_side`,
  `SimpleGraph.squareBookGraph_adj_side_symm`, `SimpleGraph.card_squareBookGraph_verts`,
  `SimpleGraph.natCard_squareBookGraph_verts`, `SimpleGraph.degree_squareBookGraph_none`,
  `SimpleGraph.degree_squareBookGraph_some`, `SimpleGraph.card_edgeFinset_squareBookGraph`,
  `SimpleGraph.connected_squareBookGraph`, `SimpleGraph.isBipartite_squareBookGraph`,
  `SimpleGraph.squareBookGraph_mono`.
- **Page embeddings and $B_1 \simeq_g C_4$**: `SimpleGraph.squareBookGraphPageEmb`,
  `SimpleGraph.squareBookGraphOneIsoCycleGraphFour`.
- **Domination polynomial and witnesses**: `SimpleGraph.dominationPolynomial_squareBookGraph`,
  `SimpleGraph.dominationNumber_squareBookGraph`,
  `SimpleGraph.dominationPolynomial_squareBookGraph_zero`,
  `SimpleGraph.dominationPolynomial_squareBookGraph_zero_ne`,
  `SimpleGraph.dominationNumber_squareBookGraph_zero`,
  `SimpleGraph.dominationPolynomial_squareBookGraph_one`,
  `SimpleGraph.dominationPolynomial_cycleGraph_four`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Definition, Adjacency, Degrees, Edge Count, and Connectedness -/

section Structure

/-- The $n$-page **quadrangular (Cartesian) book graph** $B_n = K_{1, n} \square K_2$ on
`Option (Fin n) × Fin 2`, formed by identifying a common spine edge across $n$ copies of the
$4$-cycle $C_4$.

The two spine vertices are `(none, 0)` and `(none, 1)`, and for each page `i : Fin n` the outer
page vertices `(some i, 0)` and `(some i, 1)` together with the spine span an induced $4$-cycle.

This Cartesian book graph $K_{1, n} \square K_2$ (with $C_4$ pages) is distinct from the
triangular book graph `SimpleGraph.bookGraph k = K_2 ∨ I_k` (with $K_3$ pages) defined in
`PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph`. -/
def squareBookGraph (n : ℕ) : SimpleGraph (Option (Fin n) × Fin 2) :=
  starGraph (none : Option (Fin n)) □ (⊤ : SimpleGraph (Fin 2))

/-- Definitional unfolding of `SimpleGraph.squareBookGraph`. -/
theorem squareBookGraph_def (n : ℕ) :
    squareBookGraph n = starGraph (none : Option (Fin n)) □ (⊤ : SimpleGraph (Fin 2)) := rfl

/-- Decidability of adjacency in `SimpleGraph.squareBookGraph`. -/
instance instDecidableRelSquareBookGraphAdj (n : ℕ) : DecidableRel (squareBookGraph n).Adj :=
  fun x y ↦ inferInstanceAs (Decidable
    ((starGraph (none : Option (Fin n))).Adj x.1 y.1 ∧ x.2 = y.2 ∨
      (⊤ : SimpleGraph (Fin 2)).Adj x.2 y.2 ∧ x.1 = y.1))

@[simp, grind =]
theorem squareBookGraph_adj {n : ℕ} {x y : Option (Fin n) × Fin 2} :
    (squareBookGraph n).Adj x y ↔
      (x.1 ≠ y.1 ∧ (x.1 = none ∨ y.1 = none) ∧ x.2 = y.2) ∨ (x.2 ≠ y.2 ∧ x.1 = y.1) := by
  simp [squareBookGraph_def, and_assoc]

/-- Adjacency on the spine of `SimpleGraph.squareBookGraph n`: `(none, b₁)` and `(none, b₂)` are
adjacent iff `b₁ ≠ b₂`. -/
@[grind =]
theorem squareBookGraph_adj_spine {n : ℕ} {b₁ b₂ : Fin 2} :
    (squareBookGraph n).Adj (none, b₁) (none, b₂) ↔ b₁ ≠ b₂ := by simp

/-- Adjacency between outer page vertices of `SimpleGraph.squareBookGraph n`: `(some i, b₁)` and
`(some j, b₂)` are adjacent iff they belong to the same page (`i = j`) on opposite sides
(`b₁ ≠ b₂`). -/
@[grind =]
theorem squareBookGraph_adj_page {n : ℕ} {i j : Fin n} {b₁ b₂ : Fin 2} :
    (squareBookGraph n).Adj (some i, b₁) (some j, b₂) ↔ i = j ∧ b₁ ≠ b₂ := by
  simp [and_comm]

/-- Adjacency between a spine vertex and an outer page vertex of `SimpleGraph.squareBookGraph n`:
`(none, b₁)` and `(some i, b₂)` are adjacent iff they lie on the same side (`b₁ = b₂`). -/
@[grind =]
theorem squareBookGraph_adj_side {n : ℕ} {i : Fin n} {b₁ b₂ : Fin 2} :
    (squareBookGraph n).Adj (none, b₁) (some i, b₂) ↔ b₁ = b₂ := by simp

/-- Symmetric form of spine-to-page adjacency in `SimpleGraph.squareBookGraph n`. -/
@[grind =]
theorem squareBookGraph_adj_side_symm {n : ℕ} {i : Fin n} {b₁ b₂ : Fin 2} :
    (squareBookGraph n).Adj (some i, b₁) (none, b₂) ↔ b₁ = b₂ := by simp

/-- The quadrangular book graph `SimpleGraph.squareBookGraph n` has `2 * n + 2` vertices
(`Fintype.card`). -/
theorem card_squareBookGraph_verts (n : ℕ) :
    Fintype.card (Option (Fin n) × Fin 2) = 2 * n + 2 := by
  simp [Fintype.card_prod, Fintype.card_option]
  omega

/-- The quadrangular book graph `SimpleGraph.squareBookGraph n` has `2 * n + 2` vertices
(`Nat.card`). -/
theorem natCard_squareBookGraph_verts (n : ℕ) :
    Nat.card (Option (Fin n) × Fin 2) = 2 * n + 2 := by
  rw [Nat.card_eq_fintype_card, card_squareBookGraph_verts]

/-- Each spine vertex `(none, b)` of `SimpleGraph.squareBookGraph n` has degree `n + 1`. -/
theorem degree_squareBookGraph_none (n : ℕ) (b : Fin 2) :
    (squareBookGraph n).degree (none, b) = n + 1 := by
  have hset : (squareBookGraph n).neighborFinset (none, b) =
      insert (none, 1 - b) (Finset.univ.image fun i : Fin n ↦ (some i, b)) := by
    ext ⟨_ | i, b'⟩
    · fin_cases b <;> fin_cases b' <;> simp
    · simp [eq_comm]
  have hinj : Function.Injective (fun i : Fin n ↦ ((some i : Option (Fin n)), b)) :=
    fun _ _ h ↦ Option.some.inj (Prod.mk.inj h).1
  rw [degree, hset, Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin, add_comm]

/-- Each outer page vertex `(some i, b)` of `SimpleGraph.squareBookGraph n` has degree `2`. -/
theorem degree_squareBookGraph_some (n : ℕ) (i : Fin n) (b : Fin 2) :
    (squareBookGraph n).degree (some i, b) = 2 := by
  have hset : (squareBookGraph n).neighborFinset (some i, b) = {(none, b), (some i, 1 - b)} := by
    ext ⟨_ | j, b'⟩
    · simp [eq_comm]
    · fin_cases b <;> fin_cases b' <;> simp [eq_comm]
  rw [degree, hset, Finset.card_pair (by simp)]

/-- The quadrangular book graph `SimpleGraph.squareBookGraph n` has `3 * n + 1` edges. -/
theorem card_edgeFinset_squareBookGraph (n : ℕ) :
    (squareBookGraph n).edgeFinset.card = 3 * n + 1 := by
  have hsum := (squareBookGraph n).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_prod_type, Fintype.sum_option] at hsum
  simp only [degree_squareBookGraph_none, degree_squareBookGraph_some, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

/-- The quadrangular book graph `SimpleGraph.squareBookGraph n` is connected for every `n : ℕ`. -/
theorem connected_squareBookGraph (n : ℕ) : (squareBookGraph n).Connected :=
  (connected_starGraph _).boxProd connected_top

/-- The quadrangular book graph `SimpleGraph.squareBookGraph n` is bipartite for every `n : ℕ`. -/
theorem isBipartite_squareBookGraph (n : ℕ) : (squareBookGraph n).IsBipartite := by
  refine ⟨⟨fun x ↦ match x.1 with | none => x.2 | some _ => 1 - x.2, ?_⟩⟩
  rintro ⟨_ | i, b₁⟩ ⟨_ | j, b₂⟩ hadj
  · rw [squareBookGraph_adj_spine] at hadj
    exact hadj
  · rw [squareBookGraph_adj_side] at hadj
    subst hadj; dsimp only; fin_cases b₁ <;> decide
  · rw [squareBookGraph_adj_side_symm] at hadj
    subst hadj; dsimp only; fin_cases b₁ <;> decide
  · rw [squareBookGraph_adj_page] at hadj
    rcases hadj with ⟨_, hb⟩
    dsimp only; fin_cases b₁ <;> fin_cases b₂ <;> simp_all

/-- Monotonicity of quadrangular book graphs under page count: if `m ≤ n`, then
`squareBookGraph m ⊑ squareBookGraph n`. -/
theorem squareBookGraph_mono {m n : ℕ} (h : m ≤ n) :
    squareBookGraph m ⊑ squareBookGraph n := by
  refine ⟨⟨⟨fun x ↦ (x.1.map (Fin.castLE h), x.2), ?_⟩, ?_⟩⟩
  · rintro ⟨_ | i, b₁⟩ ⟨_ | j, b₂⟩ hadj
    · simpa using hadj
    · simpa using hadj
    · simpa using hadj
    · dsimp only [Option.map_some]
      rw [squareBookGraph_adj_page] at hadj ⊢
      exact ⟨congrArg (Fin.castLE h) hadj.1, hadj.2⟩
  · rintro ⟨_ | i, b₁⟩ ⟨_ | j, b₂⟩ heq
    · exact Prod.ext rfl (Prod.mk.inj heq).2
    · cases (Prod.mk.inj heq).1
    · cases (Prod.mk.inj heq).1
    · rcases Prod.mk.inj heq with ⟨hij, hb⟩
      exact Prod.ext (congrArg some (Fin.castLE_injective h (Option.some.inj hij))) hb

end Structure

/-! ### 2. Induced $C_4$ Page Embeddings and $B_1 \simeq_g C_4$ -/

section PageEmbeddings

private lemma cycleGraph_four_adj (a b : Fin 4) :
    (cycleGraph 4).Adj a b ↔
      (a = 0 ∧ (b = 1 ∨ b = 3)) ∨ (a = 1 ∧ (b = 0 ∨ b = 2)) ∨
        (a = 2 ∧ (b = 1 ∨ b = 3)) ∨ (a = 3 ∧ (b = 0 ∨ b = 2)) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Canonical induced embedding of the $i$-th $4$-cycle page `cycleGraph 4` into
`SimpleGraph.squareBookGraph n`, sending `0 ↦ (none, 0)`, `1 ↦ (none, 1)`, `2 ↦ (some i, 1)`, and
`3 ↦ (some i, 0)`. -/
def squareBookGraphPageEmb (n : ℕ) (i : Fin n) : cycleGraph 4 ↪g squareBookGraph n where
  toFun x := match x.val with
    | 0 => (none, 0)
    | 1 => (none, 1)
    | 2 => (some i, 1)
    | _ => (some i, 0)
  inj' a b hab := by
    fin_cases a <;> fin_cases b <;> simp_all
  map_rel_iff' {a b} := by
    change (squareBookGraph n).Adj
      (match a.val with | 0 => (none, 0) | 1 => (none, 1) | 2 => (some i, 1) | _ => (some i, 0))
      (match b.val with | 0 => (none, 0) | 1 => (none, 1) | 2 => (some i, 1) | _ => (some i, 0)) ↔
      (cycleGraph 4).Adj a b
    fin_cases a <;> fin_cases b <;> dsimp <;> simp [cycleGraph_four_adj]

@[simp]
theorem squareBookGraphPageEmb_zero (n : ℕ) (i : Fin n) :
    squareBookGraphPageEmb n i 0 = (none, 0) := rfl

@[simp]
theorem squareBookGraphPageEmb_one (n : ℕ) (i : Fin n) :
    squareBookGraphPageEmb n i 1 = (none, 1) := rfl

@[simp]
theorem squareBookGraphPageEmb_two (n : ℕ) (i : Fin n) :
    squareBookGraphPageEmb n i 2 = (some i, 1) := rfl

@[simp]
theorem squareBookGraphPageEmb_three (n : ℕ) (i : Fin n) :
    squareBookGraphPageEmb n i 3 = (some i, 0) := rfl

/-- Canonical graph isomorphism identifying the $1$-page quadrangular book graph
`SimpleGraph.squareBookGraph 1` with the $4$-cycle `SimpleGraph.cycleGraph 4`. -/
def squareBookGraphOneIsoCycleGraphFour : squareBookGraph 1 ≃g cycleGraph 4 where
  toFun x := match x.1, x.2.val with
    | none, 0 => 0
    | none, _ => 1
    | some _, 1 => 2
    | some _, _ => 3
  invFun := squareBookGraphPageEmb 1 0
  left_inv x := by
    rcases x with ⟨_ | i, b⟩
    · fin_cases b <;> rfl
    · fin_cases i; fin_cases b <;> rfl
  right_inv y := by
    fin_cases y <;> rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨_ | i, b₁⟩ <;> rcases y with ⟨_ | j, b₂⟩
    · fin_cases b₁ <;> fin_cases b₂ <;> dsimp <;> simp [cycleGraph_four_adj]
    · fin_cases j; fin_cases b₁ <;> fin_cases b₂ <;> dsimp <;> simp [cycleGraph_four_adj]
    · fin_cases i; fin_cases b₁ <;> fin_cases b₂ <;> dsimp <;> simp [cycleGraph_four_adj]
    · fin_cases i; fin_cases j; fin_cases b₁ <;> fin_cases b₂ <;>
        dsimp <;> simp [cycleGraph_four_adj]

@[simp]
theorem squareBookGraphOneIsoCycleGraphFour_none_zero :
    squareBookGraphOneIsoCycleGraphFour (none, 0) = 0 := rfl

@[simp]
theorem squareBookGraphOneIsoCycleGraphFour_none_one :
    squareBookGraphOneIsoCycleGraphFour (none, 1) = 1 := rfl

@[simp]
theorem squareBookGraphOneIsoCycleGraphFour_some_one (i : Fin 1) :
    squareBookGraphOneIsoCycleGraphFour (some i, 1) = 2 := rfl

@[simp]
theorem squareBookGraphOneIsoCycleGraphFour_some_zero (i : Fin 1) :
    squareBookGraphOneIsoCycleGraphFour (some i, 0) = 3 := rfl

@[simp]
theorem squareBookGraphOneIsoCycleGraphFour_symm_apply (y : Fin 4) :
    squareBookGraphOneIsoCycleGraphFour.symm y = squareBookGraphPageEmb 1 0 y := rfl

end PageEmbeddings

/-! ### 3. Domination Polynomial Formula via Spine-Membership Partition -/

section DominationPolynomial

private noncomputable def mkSquareBookFinset (n : ℕ) (S₀ : Finset (Fin 2))
    (F : Fin n → Finset (Fin 2)) : Finset (Option (Fin n) × Fin 2) := by
  classical exact Finset.univ.filter fun x ↦ match x.1 with
    | none => x.2 ∈ S₀
    | some i => x.2 ∈ F i

@[simp]
private lemma mem_mkSquareBookFinset_none (n : ℕ) (S₀ : Finset (Fin 2))
    (F : Fin n → Finset (Fin 2)) (b : Fin 2) :
    (none, b) ∈ mkSquareBookFinset n S₀ F ↔ b ∈ S₀ := by
  classical simp [mkSquareBookFinset]

@[simp]
private lemma mem_mkSquareBookFinset_some (n : ℕ) (S₀ : Finset (Fin 2))
    (F : Fin n → Finset (Fin 2)) (i : Fin n) (b : Fin 2) :
    (some i, b) ∈ mkSquareBookFinset n S₀ F ↔ b ∈ F i := by
  classical simp [mkSquareBookFinset]

private lemma card_mkSquareBookFinset (n : ℕ) (S₀ : Finset (Fin 2))
    (F : Fin n → Finset (Fin 2)) :
    (mkSquareBookFinset n S₀ F).card = S₀.card + ∑ i : Fin n, (F i).card := by
  have hcard (A : Finset (Fin 2)) (p : Fin 2 → Prop) (inst : DecidablePred p)
      (hp : ∀ b, p b ↔ b ∈ A) : (∑ b : Fin 2, @ite _ (p b) (inst b) 1 0) = A.card := by
    rw [← @Finset.card_filter _ p inst]
    congr 1; ext b; simp [hp]
  rw [mkSquareBookFinset, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_option]
  congr 1
  · exact hcard S₀ _ _ fun _ ↦ Iff.rfl
  · exact Finset.sum_congr rfl fun i _ ↦ hcard (F i) _ _ fun _ ↦ Iff.rfl

private noncomputable def squareBookFinsetEquiv (n : ℕ) :
    Finset (Option (Fin n) × Fin 2) ≃ Finset (Fin 2) × (Fin n → Finset (Fin 2)) where
  toFun S :=
    (Finset.univ.filter fun b ↦ (none, b) ∈ S,
     fun i ↦ Finset.univ.filter fun b ↦ (some i, b) ∈ S)
  invFun p := mkSquareBookFinset n p.1 p.2
  left_inv S := by
    ext ⟨_ | i, b⟩ <;> simp
  right_inv p := by
    rcases p with ⟨S₀, F⟩
    refine Prod.ext ?_ (funext fun i ↦ ?_) <;> ext b <;> simp

private lemma fin_two_mem_or_exists_ne_iff_nonempty (A : Finset (Fin 2)) (b : Fin 2) :
    (b ∈ A ∨ ∃ b' ∈ A, b' ≠ b) ↔ A.Nonempty := by
  refine ⟨?_, fun ⟨x, hx⟩ ↦ by_cases (fun h : x = b ↦ Or.inl (h ▸ hx))
    (fun h ↦ Or.inr ⟨x, hx, h⟩)⟩
  rintro (hb | ⟨b', hb', _⟩)
  · exact ⟨b, hb⟩
  · exact ⟨b', hb'⟩

private lemma isDominatingSet_mkSquareBookFinset_iff (n : ℕ) (S₀ : Finset (Fin 2))
    (F : Fin n → Finset (Fin 2)) :
    (squareBookGraph n).IsDominatingSet (mkSquareBookFinset n S₀ F : Set _) ↔
      (∀ b : Fin 2, S₀.Nonempty ∨ ∃ i : Fin n, b ∈ F i) ∧
        (∀ (i : Fin n) (b : Fin 2), b ∈ S₀ ∨ (F i).Nonempty) := by
  rw [isDominatingSet_iff_setClosedNeighborSet_eq_univ, Set.eq_univ_iff_forall]
  simp only [mem_setClosedNeighborSet, Finset.mem_coe, Prod.forall]
  refine ⟨fun h ↦ ⟨fun b ↦ ?_, fun i b ↦ ?_⟩, fun ⟨hspine, hpage⟩ o b ↦ ?_⟩
  · have hb := h none b
    rcases hb with hb | ⟨⟨_ | i, b'⟩, hmem, hadj⟩
    · exact Or.inl ⟨b, by simpa using hb⟩
    · exact Or.inl ⟨b', by simpa using hmem⟩
    · rw [squareBookGraph_adj_side_symm] at hadj
      exact Or.inr ⟨i, by simpa [hadj] using hmem⟩
  · have hb := h (some i) b
    rcases hb with hb | ⟨⟨_ | j, b'⟩, hmem, hadj⟩
    · exact Or.inr ⟨b, by simpa using hb⟩
    · rw [squareBookGraph_adj_side] at hadj
      exact Or.inl (by simpa [hadj] using hmem)
    · rw [squareBookGraph_adj_page] at hadj
      exact Or.inr ⟨b', by simpa [hadj.1] using hmem⟩
  · rcases o with _ | i
    · rcases hspine b with hne | ⟨i, hi⟩
      · rcases (fin_two_mem_or_exists_ne_iff_nonempty S₀ b).mpr hne with hb | ⟨b', hb', hne'⟩
        · exact Or.inl (by simpa using hb)
        · exact Or.inr ⟨(none, b'), by simpa using hb',
            squareBookGraph_adj_spine.mpr hne'⟩
      · exact Or.inr ⟨(some i, b), by simpa using hi, squareBookGraph_adj_side_symm.mpr rfl⟩
    · rcases hpage i b with hb₀ | hne
      · exact Or.inr ⟨(none, b), by simpa using hb₀, squareBookGraph_adj_side.mpr rfl⟩
      · rcases (fin_two_mem_or_exists_ne_iff_nonempty (F i) b).mpr hne with hb | ⟨b', hb', hne'⟩
        · exact Or.inl (by simpa using hb)
        · exact Or.inr ⟨(some i, b'), by simpa using hb',
            squareBookGraph_adj_page.mpr ⟨rfl, hne'⟩⟩

private lemma univ_finset_fin_two :
    (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by
  ext A
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A
  · refine Or.inr (Or.inr (Or.inr (Finset.ext fun x ↦ ?_)))
    fin_cases x <;> simp [h0, h1]
  · refine Or.inr (Or.inl (Finset.ext fun x ↦ ?_))
    fin_cases x <;> simp [h0, h1]
  · refine Or.inr (Or.inr (Or.inl (Finset.ext fun x ↦ ?_)))
    fin_cases x <;> simp [h0, h1]
  · refine Or.inl (Finset.ext fun x ↦ ?_)
    fin_cases x <;> simp [h0, h1]

private lemma sum_finset_fin_two {R : Type*} [AddCommMonoid R] (g : Finset (Fin 2) → R) :
    (∑ A : Finset (Fin 2), g A) = g ∅ + g {0} + g {1} + g {0, 1} := by
  have h1 : (∅ : Finset (Fin 2)) ∉ ({({0} : Finset (Fin 2)), {1}, {0, 1}} : Finset _) := by decide
  have h2 : ({0} : Finset (Fin 2)) ∉ ({({1} : Finset (Fin 2)), {0, 1}} : Finset _) := by decide
  have h3 : ({1} : Finset (Fin 2)) ∉ ({({0, 1} : Finset (Fin 2))} : Finset _) := by decide
  rw [univ_finset_fin_two, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_singleton, add_assoc, add_assoc]

private lemma sum_X_pow_finset_fin_two :
    (∑ A : Finset (Fin 2), (Polynomial.X : Polynomial ℤ) ^ A.card) = (1 + Polynomial.X) ^ 2 := by
  have hc01 : ({(0 : Fin 2), 1} : Finset (Fin 2)).card = 2 := by decide
  rw [sum_finset_fin_two, Finset.card_empty, Finset.card_singleton, Finset.card_singleton, hc01]
  ring

private lemma sum_X_pow_nonempty_finset_fin_two :
    (∑ A : Finset (Fin 2),
      if A.Nonempty then (Polynomial.X : Polynomial ℤ) ^ A.card else 0) =
        Polynomial.X ^ 2 + 2 * Polynomial.X := by
  have hc01 : ({(0 : Fin 2), 1} : Finset (Fin 2)).card = 2 := by decide
  have hne01 : ({(0 : Fin 2), 1} : Finset (Fin 2)).Nonempty := ⟨0, by simp⟩
  rw [sum_finset_fin_two]
  simp only [Finset.not_nonempty_empty, ↓reduceIte, Finset.singleton_nonempty,
    Finset.card_singleton, hne01, hc01]
  ring

private lemma sum_page_all (n : ℕ) :
    (∑ F : Fin n → Finset (Fin 2), ∏ i : Fin n, (Polynomial.X : Polynomial ℤ) ^ (F i).card) =
      (1 + Polynomial.X) ^ (2 * n) := by
  rw [← Fintype.sum_pow (fun A : Finset (Fin 2) ↦ (Polynomial.X : Polynomial ℤ) ^ A.card) n,
    sum_X_pow_finset_fin_two, ← pow_mul]

private lemma prod_ite_nonempty (n : ℕ) (F : Fin n → Finset (Fin 2)) :
    (∏ i : Fin n,
      if (F i).Nonempty then (Polynomial.X : Polynomial ℤ) ^ (F i).card else 0) =
        if ∀ i : Fin n, (F i).Nonempty then
          ∏ i : Fin n, (Polynomial.X : Polynomial ℤ) ^ (F i).card
        else 0 := by
  by_cases h : ∀ i : Fin n, (F i).Nonempty
  · simp [h]
  · simp only [h, ↓reduceIte]
    push Not at h
    obtain ⟨i₀, hi₀⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

private lemma sum_page_nonempty (n : ℕ) :
    (∑ F : Fin n → Finset (Fin 2),
      if ∀ i : Fin n, (F i).Nonempty then
        ∏ i : Fin n, (Polynomial.X : Polynomial ℤ) ^ (F i).card
      else 0) = (Polynomial.X ^ 2 + 2 * Polynomial.X) ^ n := by
  simp_rw [← prod_ite_nonempty]
  rw [← Fintype.sum_pow (fun A : Finset (Fin 2) ↦
    if A.Nonempty then (Polynomial.X : Polynomial ℤ) ^ A.card else 0) n,
    sum_X_pow_nonempty_finset_fin_two]

private lemma nonempty_fin_two_not_mem_zero {A : Finset (Fin 2)} (hne : A.Nonempty) :
    (0 : Fin 2) ∉ A ↔ A = {1} := by
  refine ⟨fun h0 ↦ Finset.ext fun x ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨y, hy⟩ := hne
  fin_cases y
  · exact absurd hy h0
  · fin_cases x <;> simp_all

private lemma nonempty_fin_two_not_mem_one {A : Finset (Fin 2)} (hne : A.Nonempty) :
    (1 : Fin 2) ∉ A ↔ A = {0} := by
  refine ⟨fun h1 ↦ Finset.ext fun x ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨y, hy⟩ := hne
  fin_cases y
  · fin_cases x <;> simp_all
  · exact absurd hy h1

private lemma dominationPolynomial_squareBookGraph_spine_sum (n : ℕ) :
    (squareBookGraph n).dominationPolynomial =
      (∑ F : Fin n → Finset (Fin 2),
        if (squareBookGraph n).IsDominatingSet (mkSquareBookFinset n ∅ F : Set _) then
          ∏ i : Fin n, (Polynomial.X : Polynomial ℤ) ^ (F i).card
        else 0) +
        2 * Polynomial.X * (Polynomial.X ^ 2 + 2 * Polynomial.X) ^ n +
        Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (2 * n) := by
  classical
  rw [dominationPolynomial_eq_sum_dominatingFinsets]
  have hfilter :
      ∑ S ∈ (squareBookGraph n).dominatingFinsets, (Polynomial.X : Polynomial ℤ) ^ S.card =
        ∑ S : Finset (Option (Fin n) × Fin 2),
          if (squareBookGraph n).IsDominatingSet (S : Set _) then
            (Polynomial.X : Polynomial ℤ) ^ S.card
          else 0 := by
    rw [← Finset.sum_filter]
    congr 1; ext S; simp
  rw [hfilter, ← Equiv.sum_comp (squareBookFinsetEquiv n).symm, Fintype.sum_prod_type]
  have hterm (S₀ : Finset (Fin 2)) :
      (∑ F : Fin n → Finset (Fin 2),
        if (squareBookGraph n).IsDominatingSet
            (((squareBookFinsetEquiv n).symm (S₀, F) : Finset _) : Set _) then
          (Polynomial.X : Polynomial ℤ) ^ ((squareBookFinsetEquiv n).symm (S₀, F)).card
        else 0) =
        (Polynomial.X : Polynomial ℤ) ^ S₀.card *
          ∑ F : Fin n → Finset (Fin 2),
            if (squareBookGraph n).IsDominatingSet (mkSquareBookFinset n S₀ F : Set _) then
              ∏ i : Fin n, (Polynomial.X : Polynomial ℤ) ^ (F i).card
            else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    change (if (squareBookGraph n).IsDominatingSet (mkSquareBookFinset n S₀ F : Set _) then
      (Polynomial.X : Polynomial ℤ) ^ (mkSquareBookFinset n S₀ F).card else 0) = _
    split_ifs
    · rw [card_mkSquareBookFinset, pow_add, Finset.prod_pow_eq_pow_sum]
    · simp
  simp_rw [hterm]
  rw [sum_finset_fin_two]
  have hdom_zero (F : Fin n → Finset (Fin 2)) :
      (squareBookGraph n).IsDominatingSet (mkSquareBookFinset n {0} F : Set _) ↔
        ∀ i : Fin n, (F i).Nonempty := by
    rw [isDominatingSet_mkSquareBookFinset_iff]
    refine ⟨fun ⟨_, hp⟩ i ↦ (hp i 1).resolve_left (by decide),
      fun h ↦ ⟨fun _ ↦ Or.inl ⟨0, by simp⟩, fun i b ↦ ?_⟩⟩
    fin_cases b
    · exact Or.inl (by simp)
    · exact Or.inr (h i)
  have hdom_one (F : Fin n → Finset (Fin 2)) :
      (squareBookGraph n).IsDominatingSet (mkSquareBookFinset n {1} F : Set _) ↔
        ∀ i : Fin n, (F i).Nonempty := by
    rw [isDominatingSet_mkSquareBookFinset_iff]
    refine ⟨fun ⟨_, hp⟩ i ↦ (hp i 0).resolve_left (by decide),
      fun h ↦ ⟨fun _ ↦ Or.inl ⟨1, by simp⟩, fun i b ↦ ?_⟩⟩
    fin_cases b
    · exact Or.inr (h i)
    · exact Or.inl (by simp)
  have hdom_both (F : Fin n → Finset (Fin 2)) :
      (squareBookGraph n).IsDominatingSet (mkSquareBookFinset n {0, 1} F : Set _) := by
    rw [isDominatingSet_mkSquareBookFinset_iff]
    refine ⟨fun _ ↦ Or.inl ⟨0, by simp⟩, fun _ b ↦ Or.inl ?_⟩
    fin_cases b <;> simp
  have hc01 : ({(0 : Fin 2), 1} : Finset (Fin 2)).card = 2 := by decide
  simp only [hdom_zero, hdom_one, hdom_both, ↓reduceIte, sum_page_nonempty, sum_page_all,
    Finset.card_empty, Finset.card_singleton, hc01, pow_zero, pow_one, one_mul]
  ring

private lemma sum_page_empty_spine {n : ℕ} (hn : 1 ≤ n) :
    (∑ F : Fin n → Finset (Fin 2),
      if (squareBookGraph n).IsDominatingSet (mkSquareBookFinset n ∅ F : Set _) then
        ∏ i : Fin n, (Polynomial.X : Polynomial ℤ) ^ (F i).card
      else 0) = (Polynomial.X ^ 2 + 2 * Polynomial.X) ^ n - 2 * Polynomial.X ^ n := by
  classical
  let F₀ : Fin n → Finset (Fin 2) := fun _ ↦ {0}
  let F₁ : Fin n → Finset (Fin 2) := fun _ ↦ {1}
  have hF₀_ne_F₁ : F₀ ≠ F₁ := fun heq ↦ by
    have h := congrFun heq ⟨0, hn⟩
    exact absurd h (by decide)
  have hdom_empty (F : Fin n → Finset (Fin 2)) :
      (squareBookGraph n).IsDominatingSet (mkSquareBookFinset n ∅ F : Set _) ↔
        (∀ i : Fin n, (F i).Nonempty) ∧ F ≠ F₀ ∧ F ≠ F₁ := by
    rw [isDominatingSet_mkSquareBookFinset_iff]
    simp only [Finset.not_nonempty_empty, Finset.notMem_empty, false_or]
    refine ⟨fun ⟨hsp, hne⟩ ↦ ⟨fun i ↦ hne i 0, ?_, ?_⟩,
      fun ⟨hne, hne0, hne1⟩ ↦ ⟨?_, fun i _ ↦ hne i⟩⟩
    · rintro rfl
      obtain ⟨i, hi⟩ := hsp 1
      exact absurd hi (by decide)
    · rintro rfl
      obtain ⟨i, hi⟩ := hsp 0
      exact absurd hi (by decide)
    · intro b
      fin_cases b
      · by_contra h0
        push Not at h0
        exact hne1 (funext fun i ↦ (nonempty_fin_two_not_mem_zero (hne i)).mp (h0 i))
      · by_contra h1
        push Not at h1
        exact hne0 (funext fun i ↦ (nonempty_fin_two_not_mem_one (hne i)).mp (h1 i))
  let g : (Fin n → Finset (Fin 2)) → Polynomial ℤ := fun F ↦
    if ∀ i : Fin n, (F i).Nonempty then
      ∏ i : Fin n, (Polynomial.X : Polynomial ℤ) ^ (F i).card
    else 0
  have hg₀ : g F₀ = Polynomial.X ^ n := by simp [g, F₀]
  have hg₁ : g F₁ = Polynomial.X ^ n := by simp [g, F₁]
  have hpoint (F : Fin n → Finset (Fin 2)) :
      (if (squareBookGraph n).IsDominatingSet (mkSquareBookFinset n ∅ F : Set _) then
        ∏ i : Fin n, (Polynomial.X : Polynomial ℤ) ^ (F i).card
      else 0) + (if F = F₀ then g F else 0) + (if F = F₁ then g F else 0) = g F := by
    simp only [hdom_empty]
    by_cases h0 : F = F₀
    · subst h0; simp [hF₀_ne_F₁]
    · by_cases h1 : F = F₁
      · subst h1; simp [Ne.symm hF₀_ne_F₁]
      · simp [h0, h1, g]
  have hsum :
      (∑ F : Fin n → Finset (Fin 2),
        ((if (squareBookGraph n).IsDominatingSet (mkSquareBookFinset n ∅ F : Set _) then
          ∏ i : Fin n, (Polynomial.X : Polynomial ℤ) ^ (F i).card
        else 0) + (if F = F₀ then g F else 0) + (if F = F₁ then g F else 0))) =
        ∑ F : Fin n → Finset (Fin 2), g F :=
    Finset.sum_congr rfl fun F _ ↦ hpoint F
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq',
    hg₀, hg₁, sum_page_nonempty] at hsum
  refine eq_sub_of_add_eq ?_
  linear_combination hsum

/-- **Domination polynomial of the quadrangular book graph**: for every `1 ≤ n`,
$$D(B_n, x) = (x^2 + 2x)^n (2x + 1) + x^2 (1 + x)^{2n} - 2x^n.$$ -/
theorem dominationPolynomial_squareBookGraph {n : ℕ} (hn : 1 ≤ n) :
    (squareBookGraph n).dominationPolynomial =
      (Polynomial.X ^ 2 + 2 * Polynomial.X) ^ n * (2 * Polynomial.X + 1) +
        Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (2 * n) - 2 * Polynomial.X ^ n := by
  rw [dominationPolynomial_squareBookGraph_spine_sum, sum_page_empty_spine hn]
  ring

/-- For `1 ≤ n`, the quadrangular book graph `SimpleGraph.squareBookGraph n` has domination
number `2` (achieved by the two-vertex spine `{(none, 0), (none, 1)}`). -/
theorem dominationNumber_squareBookGraph {n : ℕ} (hn : 1 ≤ n) :
    (squareBookGraph n).dominationNumber = 2 := by
  classical
  refine le_antisymm ?_ ?_
  · have hspine : (squareBookGraph n).IsDominatingSet
        (({(none, 0), (none, 1)} : Finset (Option (Fin n) × Fin 2)) : Set _) := by
      rw [isDominatingSet_iff]
      rintro ⟨_ | i, b⟩
      · exact Or.inl (by fin_cases b <;> simp)
      · exact Or.inr
          ⟨(none, b), by fin_cases b <;> simp, squareBookGraph_adj_side_symm.mpr rfl⟩
    exact ((squareBookGraph n).dominationNumber_le_of_isDominatingSet hspine).trans_eq
      (Finset.card_pair (by simp))
  · obtain ⟨S, hS, hcard⟩ := (squareBookGraph n).exists_isDominatingSet_card_eq_dominationNumber
    have hpos : 1 ≤ S.card := by
      rw [hcard]
      exact (squareBookGraph n).one_le_dominationNumber_of_nonempty
    by_contra hlt
    have hc1 : S.card = 1 := by omega
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
    rw [isDominatingSet_iff] at hS
    let i₀ : Fin n := ⟨0, hn⟩
    rcases v with ⟨_ | j, b⟩
    · fin_cases b
      · obtain ⟨w, hw, hadj⟩ := (hS (some i₀, 1)).resolve_left (by simp)
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hw
        subst hw; simp at hadj
      · obtain ⟨w, hw, hadj⟩ := (hS (some i₀, 0)).resolve_left (by simp)
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hw
        subst hw; simp at hadj
    · fin_cases b
      · obtain ⟨w, hw, hadj⟩ := (hS (none, 1)).resolve_left (by simp)
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hw
        subst hw; simp at hadj
      · obtain ⟨w, hw, hadj⟩ := (hS (none, 0)).resolve_left (by simp)
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hw
        subst hw; simp at hadj

end DominationPolynomial

/-! ### 4. Low-Order Witnesses and Sharpness of `1 ≤ n` -/

section Witnesses

/-- Degenerate $0$-page witness: `squareBookGraph 0` is a single spine edge ($\simeq_g K_2$) with
domination polynomial $x^2 + 2x$. -/
theorem dominationPolynomial_squareBookGraph_zero :
    (squareBookGraph 0).dominationPolynomial = Polynomial.X ^ 2 + 2 * Polynomial.X := by
  rw [dominationPolynomial_squareBookGraph_spine_sum]
  have hempty (F : Fin 0 → Finset (Fin 2)) :
      ¬ (squareBookGraph 0).IsDominatingSet (mkSquareBookFinset 0 ∅ F : Set _) := by
    rw [isDominatingSet_mkSquareBookFinset_iff]
    rintro ⟨hsp, _⟩
    rcases hsp 0 with hne | ⟨i, _⟩
    · exact Finset.not_nonempty_empty hne
    · exact i.elim0
  simp only [hempty, ↓reduceIte, Finset.sum_const_zero]
  ring

/-- **Sharpness witness for `1 ≤ n` in `dominationPolynomial_squareBookGraph`**: at `n = 0`, the
general formula evaluates to $x^2 + 2x - 1$, which differs from the true domination polynomial
$D(B_0, x) = x^2 + 2x$ by the constant term $-1$. -/
theorem dominationPolynomial_squareBookGraph_zero_ne :
    (squareBookGraph 0).dominationPolynomial ≠
      (Polynomial.X ^ 2 + 2 * Polynomial.X) ^ 0 * (2 * Polynomial.X + 1) +
        Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (2 * 0) - 2 * Polynomial.X ^ 0 := by
  rw [dominationPolynomial_squareBookGraph_zero]
  intro h
  have hc := congrArg (fun p : Polynomial ℤ ↦ p.eval 0) h
  norm_num at hc

/-- Degenerate $0$-page domination number: `(squareBookGraph 0).dominationNumber = 1` (showing
`1 ≤ n` is also sharp in `dominationNumber_squareBookGraph`). -/
theorem dominationNumber_squareBookGraph_zero :
    (squareBookGraph 0).dominationNumber = 1 := by
  refine le_antisymm ?_ (squareBookGraph 0).one_le_dominationNumber_of_nonempty
  have hdom : (squareBookGraph 0).IsDominatingSet
      (({(none, 0)} : Finset (Option (Fin 0) × Fin 2)) : Set _) := by
    rw [isDominatingSet_iff]
    rintro ⟨_ | i, b⟩
    · fin_cases b
      · exact Or.inl (by simp)
      · exact Or.inr ⟨(none, 0), by simp, by decide⟩
    · exact i.elim0
  exact ((squareBookGraph 0).dominationNumber_le_of_isDominatingSet hdom).trans_eq
    (Finset.card_singleton _)

/-- $1$-page witness: `squareBookGraph 1` has domination polynomial $x^4 + 4x^3 + 6x^2$. -/
theorem dominationPolynomial_squareBookGraph_one :
    (squareBookGraph 1).dominationPolynomial =
      Polynomial.X ^ 4 + 4 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 2 := by
  rw [dominationPolynomial_squareBookGraph le_rfl]
  ring

/-- $4$-cycle witness deduced via `squareBookGraphOneIsoCycleGraphFour`: `cycleGraph 4` has
domination polynomial $x^4 + 4x^3 + 6x^2$. -/
theorem dominationPolynomial_cycleGraph_four :
    (cycleGraph 4).dominationPolynomial =
      Polynomial.X ^ 4 + 4 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 2 := by
  rw [← squareBookGraphOneIsoCycleGraphFour.dominationPolynomial_eq,
    dominationPolynomial_squareBookGraph_one]

end Witnesses

end SimpleGraph
