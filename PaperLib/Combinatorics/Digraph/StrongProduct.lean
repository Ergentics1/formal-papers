module

public import PaperLib.Combinatorics.Digraph.MetricGirth
public import PaperLib.Combinatorics.SimpleGraph.StrongProduct.Basic

/-!
# Strong Products, Strong Powers, and the $\ell_\infty$ Directed Metric on Digraphs

This module develops binary strong products (`Digraph.strongProd`), dependent indexed strong
products (`Digraph.piStrongProd`), and $p$-fold strong powers (`Digraph.strongPow`) of directed
graphs (`Digraph V`, permitting self-loops unless looplessness is assumed explicitly) on arbitrary
universe-polymorphic vertex types, together with their `SimpleGraph` bridges, structural
`Digraph.Iso` calculus, and exact $\ell_\infty$ extended directed distance formulas (Bang-Jensen
and Gutin, *Digraphs: Theory, Algorithms and Applications*, Springer, 2009; Hammack, Imrich, and
Klavžar, *Handbook of Product Graphs*, 2nd ed., CRC Press, 2011):

1. **Binary, indexed, and power strong products of digraphs**:
   `Digraph.strongProd`, `Digraph.piStrongProd`, and `Digraph.strongPow`, their three-case and
   coordinatewise adjacency characterizations, decidability instances, unconditional looplessness
   and invariance under `Digraph.loopless`, monotonicity under spanning subdigraph inclusion, and
   commutation with arc reversal `Digraph.reverse`.
2. **Bridges with `SimpleGraph`**:
   upper bounds `(D₁.strongProd D₂).toSimpleGraphInclusive ≤ D₁.toSimpleGraphInclusive ⊠
   D₂.toSimpleGraphInclusive` (and indexed/power counterparts), exact commutation of
   `SimpleGraph.toDigraph` with binary, indexed, and power strong products, and exact equality of
   inclusive underlying simple graphs for symmetric factor digraphs.
3. **Structural `Digraph.Iso` calculus**:
   commutativity, associativity, and congruence isomorphisms for `Digraph.strongProd` and
   `Digraph.piStrongProd`, together with exponent laws `Iso.strongPowZero`, `Iso.strongPowOne`
   (onto `D.loopless`, and onto `D` under `D.IsLoopless`), `Iso.strongPowSucc`,
   `Iso.strongPowAdd`, `Iso.strongPowMul`, and `Iso.strongPowCongr`.
4. **Exact $\ell_\infty$ extended directed distance (`Digraph.edist`)**:
   stationary-collapsing coordinate walk projections and synchronized product-walk constructions on
   `TauCeti.ArrowWalk`, reachability characterizations, and unconditional $\ell_\infty$ formulas
   `(D₁.strongProd D₂).edist p q = max (D₁.edist p.1 q.1) (D₂.edist p.2 q.2)`,
   `(piStrongProd D).edist f g = ⨆ i, (D i).edist (f i) (g i)` over `[Finite ι]`, and
   `(D.strongPow p).edist f g = ⨆ i : Fin p, D.edist (f i) (g i)` under standard Lean axioms.
5. **Non-vacuity and strict-separation witnesses**:
   explicit strict inequality `(D.strongProd D).toSimpleGraphInclusive <
   D.toSimpleGraphInclusive ⊠ D.toSimpleGraphInclusive` on `Fin 2`, and exact directed distance
   evaluations on `Fin 2 × Fin 2` and on the anti-diagonal triple `(0, 0), (1, 2), (2, 1)` of the
   strong square of the directed $3$-cycle on `Fin 3`.

## Main declarations

- `Digraph.strongProd`, `Digraph.strongProd_adj`, `Digraph.strongProd_adj_iff_three_cases`,
  `Digraph.IsLoopless.strongProd_adj_iff_three_cases`, `Digraph.isLoopless_strongProd`,
  `Digraph.strongProd_loopless`, `Digraph.strongProd_mono`, `Digraph.reverse_strongProd`
- `Digraph.piStrongProd`, `Digraph.piStrongProd_adj`, `Digraph.isLoopless_piStrongProd`,
  `Digraph.piStrongProd_loopless`, `Digraph.piStrongProd_mono`, `Digraph.reverse_piStrongProd`
- `Digraph.strongPow`, `Digraph.strongPow_adj`, `Digraph.isLoopless_strongPow`,
  `Digraph.loopless_strongPow`, `Digraph.strongPow_mono`, `Digraph.reverse_strongPow`
- `Digraph.toSimpleGraphInclusive_strongProd_le`,
  `Digraph.toSimpleGraphInclusive_piStrongProd_le`,
  `Digraph.toSimpleGraphInclusive_strongPow_le`, `Digraph.toDigraph_strongProd`,
  `Digraph.toDigraph_piStrongProd`, `Digraph.toDigraph_strongPow`,
  `Digraph.IsSymmetric.toSimpleGraphInclusive_strongProd`,
  `Digraph.IsSymmetric.toSimpleGraphInclusive_strongPow`
- `Digraph.Iso.strongProdComm`, `Digraph.Iso.strongProdAssoc`, `Digraph.Iso.strongProdCongr`,
  `Digraph.Iso.piStrongProdCongr`, `Digraph.Iso.strongPowZero`, `Digraph.Iso.strongPowOne`,
  `Digraph.Iso.strongPowOneOfIsLoopless`, `Digraph.Iso.strongPowSucc`, `Digraph.Iso.strongPowAdd`,
  `Digraph.Iso.strongPowMul`, `Digraph.Iso.strongPowCongr`
- `Digraph.edist_le_edist_strongProd_left`, `Digraph.edist_le_edist_strongProd_right`,
  `Digraph.strongProdArrowWalk`, `Digraph.length_strongProdArrowWalk_of_isPath`,
  `Digraph.edist_strongProd`, `Digraph.edist_piStrongProd`, `Digraph.edist_strongPow`
- `Digraph.fin_two_toSimpleGraphInclusive_strongProd_lt_and_edist`,
  `Digraph.fin_three_cycle_strongProd_antidiagonal_edist`
-/

@[expose] public section

open Function Relation
open scoped SimpleGraph

namespace Digraph

/-! ### 1. Binary, Indexed, and Power Strong Products of Digraphs -/

section DefinitionsAndBasic
variable {V W U : Type*}

/-- The **strong product** of two digraphs `D₁` and `D₂`: an ordered pair `p : V × W` has an arc
to a distinct pair `q : V × W` iff `p.1 = q.1 ∨ D₁.Adj p.1 q.1` and
`p.2 = q.2 ∨ D₂.Adj p.2 q.2`. -/
def strongProd (D₁ : Digraph V) (D₂ : Digraph W) : Digraph (V × W) where
  Adj p q := p ≠ q ∧ (p.1 = q.1 ∨ D₁.Adj p.1 q.1) ∧ (p.2 = q.2 ∨ D₂.Adj p.2 q.2)

/-- Definitional unfolding of `Digraph.strongProd`. -/
lemma strongProd_def (D₁ : Digraph V) (D₂ : Digraph W) (p q : V × W) :
    (D₁.strongProd D₂).Adj p q =
      (p ≠ q ∧ (p.1 = q.1 ∨ D₁.Adj p.1 q.1) ∧ (p.2 = q.2 ∨ D₂.Adj p.2 q.2)) := rfl

/-- Coordinatewise adjacency characterization for `Digraph.strongProd`. -/
@[simp, grind =] theorem strongProd_adj {D₁ : Digraph V} {D₂ : Digraph W} {p q : V × W} :
    (D₁.strongProd D₂).Adj p q ↔
      p ≠ q ∧ (p.1 = q.1 ∨ D₁.Adj p.1 q.1) ∧ (p.2 = q.2 ∨ D₂.Adj p.2 q.2) := .rfl

/-- Unconditional three-case adjacency partition for `Digraph.strongProd`, valid even when `D₁` or
`D₂` contains self-loops. -/
theorem strongProd_adj_iff_three_cases {D₁ : Digraph V} {D₂ : Digraph W} {p q : V × W} :
    (D₁.strongProd D₂).Adj p q ↔
      (p.1 = q.1 ∧ p.2 ≠ q.2 ∧ D₂.Adj p.2 q.2) ∨
        (p.1 ≠ q.1 ∧ p.2 = q.2 ∧ D₁.Adj p.1 q.1) ∨
        (p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ D₁.Adj p.1 q.1 ∧ D₂.Adj p.2 q.2) := by
  rw [strongProd_adj]; refine ⟨fun ⟨hne, h1, h2⟩ ↦ ?_, ?_⟩
  · by_cases heq1 : p.1 = q.1 <;> by_cases heq2 : p.2 = q.2
    · exact absurd (Prod.ext heq1 heq2) hne
    · exact .inl ⟨heq1, heq2, h2.resolve_left heq2⟩
    · exact .inr (.inl ⟨heq1, heq2, h1.resolve_left heq1⟩)
    · exact .inr (.inr ⟨heq1, heq2, h1.resolve_left heq1, h2.resolve_left heq2⟩)
  · rintro (⟨h1, hne2, h2⟩ | ⟨hne1, h2, h1⟩ | ⟨hne1, _, h1, h2⟩)
    exacts [⟨fun hp ↦ hne2 (congrArg Prod.snd hp), .inl h1, .inr h2⟩,
      ⟨fun hp ↦ hne1 (congrArg Prod.fst hp), .inr h1, .inl h2⟩,
      ⟨fun hp ↦ hne1 (congrArg Prod.fst hp), .inr h1, .inr h2⟩]

/-- Three-case adjacency characterization for `Digraph.strongProd` of loopless digraphs. -/
theorem IsLoopless.strongProd_adj_iff_three_cases {D₁ : Digraph V} {D₂ : Digraph W}
    (h₁ : D₁.IsLoopless) (h₂ : D₂.IsLoopless) {p q : V × W} :
    (D₁.strongProd D₂).Adj p q ↔
      (p.1 = q.1 ∧ D₂.Adj p.2 q.2) ∨ (p.2 = q.2 ∧ D₁.Adj p.1 q.1) ∨
        (D₁.Adj p.1 q.1 ∧ D₂.Adj p.2 q.2) := by
  rw [Digraph.strongProd_adj_iff_three_cases]; refine ⟨?_, ?_⟩
  · rintro (⟨h1, _, h2⟩ | ⟨_, h2, h1⟩ | ⟨_, _, h1, h2⟩)
    exacts [.inl ⟨h1, h2⟩, .inr (.inl ⟨h2, h1⟩), .inr (.inr ⟨h1, h2⟩)]
  · rintro (⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h1, h2⟩)
    exacts [.inl ⟨h1, h₂.ne_of_adj h2, h2⟩, .inr (.inl ⟨h₁.ne_of_adj h1, h2, h1⟩),
      .inr (.inr ⟨h₁.ne_of_adj h1, h₂.ne_of_adj h2, h1, h2⟩)]

/-- Adjacency in `D₁.strongProd D₂` is decidable when vertex equality and factor adjacencies are
decidable. -/
instance instDecidableRelStrongProdAdj [DecidableEq V] [DecidableEq W]
    (D₁ : Digraph V) (D₂ : Digraph W) [DecidableRel D₁.Adj] [DecidableRel D₂.Adj] :
    DecidableRel (D₁.strongProd D₂).Adj := fun p q ↦
  inferInstanceAs <|
    Decidable (p ≠ q ∧ (p.1 = q.1 ∨ D₁.Adj p.1 q.1) ∧ (p.2 = q.2 ∨ D₂.Adj p.2 q.2))

/-- Every strong product of digraphs is loopless. -/
@[simp] theorem isLoopless_strongProd (D₁ : Digraph V) (D₂ : Digraph W) :
    (D₁.strongProd D₂).IsLoopless := fun _ h ↦ h.1 rfl

/-- Deleting self-loops from the factors does not change `Digraph.strongProd`. -/
@[simp] theorem strongProd_loopless (D₁ : Digraph V) (D₂ : Digraph W) :
    D₁.loopless.strongProd D₂.loopless = D₁.strongProd D₂ := by
  ext p q; simp only [strongProd_adj, loopless_adj]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · by_cases h1 : p.1 = q.1 <;> simp [h1]
  · by_cases h2 : p.2 = q.2 <;> simp [h2]

/-- Spanning subdigraph monotonicity of `Digraph.strongProd`. -/
@[gcongr] theorem strongProd_mono {D₁ D₁' : Digraph V} {D₂ D₂' : Digraph W}
    (h₁ : D₁ ≤ D₁') (h₂ : D₂ ≤ D₂') : D₁.strongProd D₂ ≤ D₁'.strongProd D₂' :=
  fun _ _ ⟨hne, ha, hb⟩ ↦ ⟨hne, ha.imp id (@h₁ _ _), hb.imp id (@h₂ _ _)⟩

/-- Arc reversal distributes over `Digraph.strongProd`. -/
@[simp] theorem reverse_strongProd (D₁ : Digraph V) (D₂ : Digraph W) :
    (D₁.strongProd D₂).reverse = D₁.reverse.strongProd D₂.reverse := by
  ext p q; simp [strongProd_adj, eq_comm]

/-- The strong product of two symmetric digraphs is symmetric. -/
theorem IsSymmetric.strongProd {D₁ : Digraph V} {D₂ : Digraph W}
    (h₁ : D₁.IsSymmetric) (h₂ : D₂.IsSymmetric) : (D₁.strongProd D₂).IsSymmetric := by
  rw [isSymmetric_iff_reverse_eq, reverse_strongProd,
    isSymmetric_iff_reverse_eq.mp h₁, isSymmetric_iff_reverse_eq.mp h₂]

/-- Adjacency within a horizontal fiber of `D₁.strongProd D₂`. -/
theorem strongProd_adj_left {D₁ : Digraph V} {D₂ : Digraph W} {u₁ u₂ : V} {w : W} :
    (D₁.strongProd D₂).Adj (u₁, w) (u₂, w) ↔ u₁ ≠ u₂ ∧ D₁.Adj u₁ u₂ := by
  rw [strongProd_adj]
  refine ⟨fun ⟨hne, h1, _⟩ ↦ ?_,
    fun ⟨hne, h1⟩ ↦ ⟨fun hp ↦ hne (congrArg Prod.fst hp), .inr h1, .inl rfl⟩⟩
  have hne1 : u₁ ≠ u₂ := fun h ↦ hne (Prod.ext h rfl)
  exact ⟨hne1, h1.resolve_left hne1⟩

/-- Adjacency within a vertical fiber of `D₁.strongProd D₂`. -/
theorem strongProd_adj_right {D₁ : Digraph V} {D₂ : Digraph W} {v : V} {w₁ w₂ : W} :
    (D₁.strongProd D₂).Adj (v, w₁) (v, w₂) ↔ w₁ ≠ w₂ ∧ D₂.Adj w₁ w₂ := by
  rw [strongProd_adj]
  refine ⟨fun ⟨hne, _, h2⟩ ↦ ?_,
    fun ⟨hne, h2⟩ ↦ ⟨fun hp ↦ hne (congrArg Prod.snd hp), .inl rfl, .inr h2⟩⟩
  have hne2 : w₁ ≠ w₂ := fun h ↦ hne (Prod.ext rfl h)
  exact ⟨hne2, h2.resolve_left hne2⟩

/-- The **indexed strong product** of a dependent family of digraphs `D : ∀ i, Digraph (X i)`:
an arc runs from `f` to a distinct tuple `g` iff at every coordinate `i`, either `f i = g i` or
`(D i).Adj (f i) (g i)`. -/
def piStrongProd {ι : Type*} {X : ι → Type*} (D : ∀ i, Digraph (X i)) : Digraph (∀ i, X i) where
  Adj f g := f ≠ g ∧ ∀ i, f i = g i ∨ (D i).Adj (f i) (g i)

/-- Definitional unfolding of `Digraph.piStrongProd`. -/
lemma piStrongProd_def {ι : Type*} {X : ι → Type*} (D : ∀ i, Digraph (X i)) (f g : ∀ i, X i) :
    (piStrongProd D).Adj f g = (f ≠ g ∧ ∀ i, f i = g i ∨ (D i).Adj (f i) (g i)) := rfl

/-- Coordinatewise adjacency characterization for `Digraph.piStrongProd`. -/
@[simp, grind =] theorem piStrongProd_adj {ι : Type*} {X : ι → Type*}
    {D : ∀ i, Digraph (X i)} {f g : ∀ i, X i} :
    (piStrongProd D).Adj f g ↔ f ≠ g ∧ ∀ i, f i = g i ∨ (D i).Adj (f i) (g i) := .rfl

/-- Adjacency in `Digraph.piStrongProd` is decidable over a finite index type when coordinate
equality and factor adjacencies are decidable. -/
instance instDecidableRelPiStrongProdAdj {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, DecidableEq (X i)] (D : ∀ i, Digraph (X i)) [∀ i, DecidableRel (D i).Adj] :
    DecidableRel (piStrongProd D).Adj := fun f g ↦
  inferInstanceAs <| Decidable (f ≠ g ∧ ∀ i, f i = g i ∨ (D i).Adj (f i) (g i))

/-- Every indexed strong product of digraphs is loopless. -/
@[simp] theorem isLoopless_piStrongProd {ι : Type*} {X : ι → Type*} (D : ∀ i, Digraph (X i)) :
    (piStrongProd D).IsLoopless := fun _ h ↦ h.1 rfl

/-- Deleting self-loops coordinatewise does not change `Digraph.piStrongProd`. -/
@[simp] theorem piStrongProd_loopless {ι : Type*} {X : ι → Type*} (D : ∀ i, Digraph (X i)) :
    piStrongProd (fun i ↦ (D i).loopless) = piStrongProd D := by
  ext f g; simp only [piStrongProd_adj, loopless_adj]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  by_cases hi : f i = g i <;> simp [hi]

/-- Spanning subdigraph monotonicity of `Digraph.piStrongProd`. -/
theorem piStrongProd_mono {ι : Type*} {X : ι → Type*} {D D' : ∀ i, Digraph (X i)}
    (h : ∀ i, D i ≤ D' i) : piStrongProd D ≤ piStrongProd D' :=
  fun _ _ ⟨hne, hadj⟩ ↦ ⟨hne, fun i ↦ (hadj i).imp id fun hi ↦ h i hi⟩

/-- Arc reversal distributes over `Digraph.piStrongProd`. -/
@[simp] theorem reverse_piStrongProd {ι : Type*} {X : ι → Type*} (D : ∀ i, Digraph (X i)) :
    (piStrongProd D).reverse = piStrongProd (fun i ↦ (D i).reverse) := by
  ext f g; simp [piStrongProd_adj, eq_comm]

/-- An indexed strong product of symmetric digraphs is symmetric. -/
theorem IsSymmetric.piStrongProd {ι : Type*} {X : ι → Type*} {D : ∀ i, Digraph (X i)}
    (h : ∀ i, (D i).IsSymmetric) : (piStrongProd D).IsSymmetric := by
  rw [isSymmetric_iff_reverse_eq, reverse_piStrongProd]
  congr 1; ext i : 1; exact isSymmetric_iff_reverse_eq.mp (h i)

/-- Over an empty index type, `Digraph.piStrongProd D` is the empty digraph `⊥` on `∀ i, X i`. -/
@[simp] theorem piStrongProd_eq_bot_of_isEmpty {ι : Type*} [IsEmpty ι] {X : ι → Type*}
    (D : ∀ i, Digraph (X i)) : piStrongProd D = ⊥ := by
  ext f g; simp [Subsingleton.elim f g]

/-- The $p$-fold **strong power** of a digraph `D` on `Fin p → V`, defined as the constant indexed
strong product over `Fin p`. -/
def strongPow (D : Digraph V) (p : ℕ) : Digraph (Fin p → V) := piStrongProd (fun _ : Fin p ↦ D)

/-- Definitional unfolding of `Digraph.strongPow` in terms of `Digraph.piStrongProd`. -/
lemma strongPow_def (D : Digraph V) (p : ℕ) :
    D.strongPow p = piStrongProd (fun _ : Fin p ↦ D) := rfl

/-- Coordinatewise adjacency characterization for `Digraph.strongPow`. -/
@[simp, grind =] theorem strongPow_adj {D : Digraph V} {p : ℕ} {f g : Fin p → V} :
    (D.strongPow p).Adj f g ↔ f ≠ g ∧ ∀ i : Fin p, f i = g i ∨ D.Adj (f i) (g i) := .rfl

/-- Adjacency in `D.strongPow p` is decidable when equality and adjacency in `D` are decidable. -/
instance instDecidableRelStrongPowAdj [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (p : ℕ) : DecidableRel (D.strongPow p).Adj := fun f g ↦
  inferInstanceAs <| Decidable (f ≠ g ∧ ∀ i : Fin p, f i = g i ∨ D.Adj (f i) (g i))

/-- Every strong power of a digraph is loopless. -/
@[simp] theorem isLoopless_strongPow (D : Digraph V) (p : ℕ) : (D.strongPow p).IsLoopless :=
  isLoopless_piStrongProd _

/-- Deleting self-loops from `D` does not change `D.strongPow p`. -/
@[simp] theorem loopless_strongPow (D : Digraph V) (p : ℕ) :
    D.loopless.strongPow p = D.strongPow p := piStrongProd_loopless _

/-- Spanning subdigraph monotonicity of `Digraph.strongPow`. -/
@[gcongr] theorem strongPow_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (p : ℕ) :
    D₁.strongPow p ≤ D₂.strongPow p := piStrongProd_mono fun _ ↦ h

/-- Arc reversal commutes with `Digraph.strongPow`. -/
@[simp] theorem reverse_strongPow (D : Digraph V) (p : ℕ) :
    (D.strongPow p).reverse = D.reverse.strongPow p := reverse_piStrongProd _

/-- Strong powers preserve digraph symmetry. -/
theorem IsSymmetric.strongPow {D : Digraph V} (h : D.IsSymmetric) (p : ℕ) :
    (D.strongPow p).IsSymmetric := IsSymmetric.piStrongProd fun _ ↦ h

/-- The $0$-th strong power of any digraph is the empty digraph `⊥` on `Fin 0 → V`. -/
@[simp] theorem strongPow_zero (D : Digraph V) : D.strongPow 0 = ⊥ :=
  piStrongProd_eq_bot_of_isEmpty _

end DefinitionsAndBasic

/-! ### 2. Bridges with `SimpleGraph` -/

section SimpleGraphBridges
variable {V W : Type*}

/-- The inclusive underlying simple graph of `D₁.strongProd D₂` is a spanning subgraph of
`D₁.toSimpleGraphInclusive ⊠ D₂.toSimpleGraphInclusive`. -/
theorem toSimpleGraphInclusive_strongProd_le (D₁ : Digraph V) (D₂ : Digraph W) :
    (D₁.strongProd D₂).toSimpleGraphInclusive ≤
      D₁.toSimpleGraphInclusive ⊠ D₂.toSimpleGraphInclusive := by
  intro p q ⟨hne, hor⟩; refine ⟨hne, ?_⟩
  rcases hor with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
  · refine ⟨?_, ?_⟩
    · by_cases heq1 : p.1 = q.1; exacts [.inl heq1, .inr ⟨heq1, .inl (h1.resolve_left heq1)⟩]
    · by_cases heq2 : p.2 = q.2; exacts [.inl heq2, .inr ⟨heq2, .inl (h2.resolve_left heq2)⟩]
  · refine ⟨?_, ?_⟩
    · by_cases heq1 : p.1 = q.1
      exacts [.inl heq1, .inr ⟨heq1, .inr (h1.resolve_left (Ne.symm heq1))⟩]
    · by_cases heq2 : p.2 = q.2
      exacts [.inl heq2, .inr ⟨heq2, .inr (h2.resolve_left (Ne.symm heq2))⟩]

/-- The inclusive underlying simple graph of `Digraph.piStrongProd D` is a spanning subgraph of
`PaperLib.SimpleGraph.piStrongProd (fun i ↦ (D i).toSimpleGraphInclusive)`. -/
theorem toSimpleGraphInclusive_piStrongProd_le {ι : Type*} {X : ι → Type*}
    (D : ∀ i, Digraph (X i)) :
    (piStrongProd D).toSimpleGraphInclusive ≤
      PaperLib.SimpleGraph.piStrongProd (fun i ↦ (D i).toSimpleGraphInclusive) := by
  intro f g ⟨hne, hor⟩; refine ⟨hne, fun i ↦ ?_⟩
  by_cases hi : f i = g i
  · exact .inl hi
  · rcases hor with ⟨_, hfg⟩ | ⟨_, hgf⟩
    exacts [.inr ⟨hi, .inl ((hfg i).resolve_left hi)⟩,
      .inr ⟨hi, .inr ((hgf i).resolve_left (Ne.symm hi))⟩]

/-- The inclusive underlying simple graph of `D.strongPow p` is a spanning subgraph of
`PaperLib.SimpleGraph.strongPow D.toSimpleGraphInclusive p`. -/
theorem toSimpleGraphInclusive_strongPow_le (D : Digraph V) (p : ℕ) :
    (D.strongPow p).toSimpleGraphInclusive ≤
      PaperLib.SimpleGraph.strongPow D.toSimpleGraphInclusive p :=
  toSimpleGraphInclusive_piStrongProd_le (fun _ : Fin p ↦ D)

/-- Bidirected-digraph functoriality for binary strong products:
`G₁.toDigraph.strongProd G₂.toDigraph = (G₁ ⊠ G₂).toDigraph`. -/
@[simp] theorem toDigraph_strongProd (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    G₁.toDigraph.strongProd G₂.toDigraph = (G₁ ⊠ G₂).toDigraph := rfl

/-- Bidirected-digraph functoriality for indexed strong products. -/
@[simp] theorem toDigraph_piStrongProd {ι : Type*} {X : ι → Type*} (G : ∀ i, SimpleGraph (X i)) :
    piStrongProd (fun i ↦ (G i).toDigraph) =
      (PaperLib.SimpleGraph.piStrongProd G).toDigraph := rfl

/-- Bidirected-digraph functoriality for strong powers:
`G.toDigraph.strongPow p = (PaperLib.SimpleGraph.strongPow G p).toDigraph`. -/
@[simp] theorem toDigraph_strongPow (G : SimpleGraph V) (p : ℕ) :
    G.toDigraph.strongPow p = (PaperLib.SimpleGraph.strongPow G p).toDigraph := rfl

/-- For symmetric digraphs `D₁` and `D₂`, `(D₁.strongProd D₂).toSimpleGraphInclusive` equals
`D₁.toSimpleGraphInclusive ⊠ D₂.toSimpleGraphInclusive`. -/
theorem IsSymmetric.toSimpleGraphInclusive_strongProd {D₁ : Digraph V} {D₂ : Digraph W}
    (h₁ : D₁.IsSymmetric) (h₂ : D₂.IsSymmetric) :
    (D₁.strongProd D₂).toSimpleGraphInclusive =
      D₁.toSimpleGraphInclusive ⊠ D₂.toSimpleGraphInclusive := by
  refine le_antisymm (toSimpleGraphInclusive_strongProd_le D₁ D₂) fun p q ⟨hne, h1, h2⟩ ↦ ?_
  refine ⟨hne, .inl ⟨hne, ?_, ?_⟩⟩
  · rcases h1 with h1 | ⟨_, h1 | h1⟩; exacts [.inl h1, .inr h1, .inr (h₁ h1)]
  · rcases h2 with h2 | ⟨_, h2 | h2⟩; exacts [.inl h2, .inr h2, .inr (h₂ h2)]

/-- For a family of symmetric digraphs `D`, `(piStrongProd D).toSimpleGraphInclusive` equals
`PaperLib.SimpleGraph.piStrongProd (fun i ↦ (D i).toSimpleGraphInclusive)`. -/
theorem toSimpleGraphInclusive_piStrongProd_eq_of_isSymmetric {ι : Type*} {X : ι → Type*}
    {D : ∀ i, Digraph (X i)} (h : ∀ i, (D i).IsSymmetric) :
    (piStrongProd D).toSimpleGraphInclusive =
      PaperLib.SimpleGraph.piStrongProd (fun i ↦ (D i).toSimpleGraphInclusive) := by
  refine le_antisymm (toSimpleGraphInclusive_piStrongProd_le D) fun f g ⟨hne, hcoord⟩ ↦ ?_
  refine ⟨hne, .inl ⟨hne, fun i ↦ ?_⟩⟩
  rcases hcoord i with hi | ⟨_, hi | hi⟩; exacts [.inl hi, .inr hi, .inr (h i hi)]

/-- For a symmetric digraph `D`, `(D.strongPow p).toSimpleGraphInclusive` equals
`PaperLib.SimpleGraph.strongPow D.toSimpleGraphInclusive p`. -/
theorem IsSymmetric.toSimpleGraphInclusive_strongPow {D : Digraph V} (h : D.IsSymmetric) (p : ℕ) :
    (D.strongPow p).toSimpleGraphInclusive =
      PaperLib.SimpleGraph.strongPow D.toSimpleGraphInclusive p :=
  toSimpleGraphInclusive_piStrongProd_eq_of_isSymmetric fun _ : Fin p ↦ h

end SimpleGraphBridges

/-! ### 3. Structural `Digraph.Iso` Calculus -/

section IsoCalculus
variable {V W U V₁ V₂ W₁ W₂ : Type*}

private theorem or_not_and_iff {A B : Prop} (h : A → B) : A ∨ ¬ A ∧ B ↔ B := by tauto

/-- Commutativity isomorphism `(D₁.strongProd D₂).Iso (D₂.strongProd D₁)` swapping coordinates. -/
def Iso.strongProdComm (D₁ : Digraph V) (D₂ : Digraph W) :
    (D₁.strongProd D₂).Iso (D₂.strongProd D₁) where
  toEquiv := Equiv.prodComm V W
  map_rel_iff' := by simp only [strongProd_adj, Equiv.prodComm_apply, ne_eq, Prod.swap_inj]; tauto

/-- Evaluation of `Digraph.Iso.strongProdComm`. -/
@[simp] theorem Iso.strongProdComm_apply (D₁ : Digraph V) (D₂ : Digraph W) (p : V × W) :
    Iso.strongProdComm D₁ D₂ p = p.swap := rfl

/-- Inverse evaluation of `Digraph.Iso.strongProdComm`. -/
@[simp] theorem Iso.strongProdComm_symm_apply (D₁ : Digraph V) (D₂ : Digraph W) (q : W × V) :
    (Iso.strongProdComm D₁ D₂).symm q = q.swap := rfl

/-- Associativity isomorphism for `Digraph.strongProd`. -/
def Iso.strongProdAssoc (D₁ : Digraph V) (D₂ : Digraph W) (D₃ : Digraph U) :
    ((D₁.strongProd D₂).strongProd D₃).Iso (D₁.strongProd (D₂.strongProd D₃)) where
  toEquiv := Equiv.prodAssoc V W U
  map_rel_iff' {x y} := by
    rcases x with ⟨⟨a, b⟩, c⟩; rcases y with ⟨⟨a', b'⟩, c'⟩
    simp only [strongProd_adj, Equiv.prodAssoc_apply, ne_eq, Prod.ext_iff]; tauto

/-- Evaluation of `Digraph.Iso.strongProdAssoc`. -/
@[simp] theorem Iso.strongProdAssoc_apply (D₁ : Digraph V) (D₂ : Digraph W) (D₃ : Digraph U)
    (x : (V × W) × U) : Iso.strongProdAssoc D₁ D₂ D₃ x = (x.1.1, (x.1.2, x.2)) := rfl

/-- Inverse evaluation of `Digraph.Iso.strongProdAssoc`. -/
@[simp] theorem Iso.strongProdAssoc_symm_apply (D₁ : Digraph V) (D₂ : Digraph W) (D₃ : Digraph U)
    (y : V × (W × U)) : (Iso.strongProdAssoc D₁ D₂ D₃).symm y = ((y.1, y.2.1), y.2.2) := rfl

/-- Congruence isomorphism for `Digraph.strongProd`. -/
def Iso.strongProdCongr {D₁ : Digraph V₁} {D₂ : Digraph V₂} {E₁ : Digraph W₁} {E₂ : Digraph W₂}
    (e₁ : D₁.Iso D₂) (e₂ : E₁.Iso E₂) : (D₁.strongProd E₁).Iso (D₂.strongProd E₂) where
  toEquiv := e₁.toEquiv.prodCongr e₂.toEquiv
  map_rel_iff' {p q} := by
    rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
    simp [strongProd_adj, Prod.ext_iff, e₁.map_rel_iff, e₂.map_rel_iff]

/-- Evaluation of `Digraph.Iso.strongProdCongr`. -/
@[simp] theorem Iso.strongProdCongr_apply {D₁ : Digraph V₁} {D₂ : Digraph V₂} {E₁ : Digraph W₁}
    {E₂ : Digraph W₂} (e₁ : D₁.Iso D₂) (e₂ : E₁.Iso E₂) (p : V₁ × W₁) :
    Iso.strongProdCongr e₁ e₂ p = (e₁ p.1, e₂ p.2) := rfl

/-- Inverse evaluation of `Digraph.Iso.strongProdCongr`. -/
@[simp] theorem Iso.strongProdCongr_symm_apply {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    {E₁ : Digraph W₁} {E₂ : Digraph W₂} (e₁ : D₁.Iso D₂) (e₂ : E₁.Iso E₂) (q : V₂ × W₂) :
    (Iso.strongProdCongr e₁ e₂).symm q = (e₁.symm q.1, e₂.symm q.2) := rfl

/-- Coordinatewise congruence isomorphism for `Digraph.piStrongProd`. -/
def Iso.piStrongProdCongr {ι : Type*} {X Y : ι → Type*} {D : ∀ i, Digraph (X i)}
    {E : ∀ i, Digraph (Y i)} (e : ∀ i, (D i).Iso (E i)) :
    (piStrongProd D).Iso (piStrongProd E) where
  toEquiv := Equiv.piCongrRight fun i ↦ (e i).toEquiv
  map_rel_iff' {f g} := by
    change (piStrongProd E).Adj (fun i ↦ e i (f i)) (fun i ↦ e i (g i)) ↔ (piStrongProd D).Adj f g
    simp only [piStrongProd_adj, ne_eq, funext_iff, EmbeddingLike.apply_eq_iff_eq]
    exact Iff.and .rfl (forall_congr' fun i ↦ or_congr .rfl (e i).map_rel_iff)

/-- Evaluation of `Digraph.Iso.piStrongProdCongr`. -/
@[simp] theorem Iso.piStrongProdCongr_apply {ι : Type*} {X Y : ι → Type*} {D : ∀ i, Digraph (X i)}
    {E : ∀ i, Digraph (Y i)} (e : ∀ i, (D i).Iso (E i)) (f : ∀ i, X i) (i : ι) :
    Iso.piStrongProdCongr e f i = e i (f i) := rfl

/-- Inverse evaluation of `Digraph.Iso.piStrongProdCongr`. -/
@[simp] theorem Iso.piStrongProdCongr_symm_apply {ι : Type*} {X Y : ι → Type*}
    {D : ∀ i, Digraph (X i)} {E : ∀ i, Digraph (Y i)} (e : ∀ i, (D i).Iso (E i)) (g : ∀ i, Y i)
    (i : ι) : (Iso.piStrongProdCongr e).symm g i = (e i).symm (g i) := rfl

/-- Canonical isomorphism `(D.strongPow 0).Iso (⊥ : Digraph Unit)` identifying the $0$-th strong
power with the singleton empty digraph. -/
def Iso.strongPowZero (D : Digraph V) : (D.strongPow 0).Iso (⊥ : Digraph Unit) where
  toFun _ := ()
  invFun _ := Fin.elim0
  left_inv f := Subsingleton.elim _ f
  right_inv u := Subsingleton.elim _ u
  map_rel_iff' {f g} := by simp [Subsingleton.elim f g]

/-- Canonical isomorphism `(D.strongPow 1).Iso D.loopless` evaluating at `0 : Fin 1` (since
`D.strongPow 1` deletes any self-loops of `D`). -/
def Iso.strongPowOne (D : Digraph V) : (D.strongPow 1).Iso D.loopless where
  toFun f := f 0
  invFun v _ := v
  left_inv f := funext fun i ↦ by rw [Fin.eq_zero i]
  right_inv _ := rfl
  map_rel_iff' {f g} := by
    simp only [Equiv.coe_fn_mk, loopless_adj, strongPow_adj]
    refine ⟨fun ⟨hadj, hne⟩ ↦ ⟨fun h ↦ hne (congrFun h 0), fun i ↦ ?_⟩, fun ⟨hne, hcoord⟩ ↦ ?_⟩
    · rw [Fin.eq_zero i]; exact .inr hadj
    · rcases hcoord 0 with h0 | h0
      · exact (hne (funext fun i ↦ by rw [Fin.eq_zero i]; exact h0)).elim
      · exact ⟨h0, fun h0eq ↦ hne (funext fun i ↦ by rw [Fin.eq_zero i]; exact h0eq)⟩

/-- Evaluation of `Digraph.Iso.strongPowOne`. -/
@[simp] theorem Iso.strongPowOne_apply (D : Digraph V) (f : Fin 1 → V) :
    Iso.strongPowOne D f = f 0 := rfl

/-- Inverse evaluation of `Digraph.Iso.strongPowOne`. -/
@[simp] theorem Iso.strongPowOne_symm_apply (D : Digraph V) (v : V) (i : Fin 1) :
    (Iso.strongPowOne D).symm v i = v := rfl

/-- When `D` is loopless, `D.strongPow 1` is canonically isomorphic to `D` itself. -/
def Iso.strongPowOneOfIsLoopless {D : Digraph V} (hD : D.IsLoopless) : (D.strongPow 1).Iso D where
  toEquiv := (Iso.strongPowOne D).toEquiv
  map_rel_iff' {f g} := by
    change D.Adj (f 0) (g 0) ↔ (D.strongPow 1).Adj f g
    rw [← isLoopless_iff_loopless_eq.mp hD, loopless_strongPow]
    exact (Iso.strongPowOne D).map_rel_iff

/-- Evaluation of `Digraph.Iso.strongPowOneOfIsLoopless`. -/
@[simp] theorem Iso.strongPowOneOfIsLoopless_apply {D : Digraph V} (hD : D.IsLoopless)
    (f : Fin 1 → V) : Iso.strongPowOneOfIsLoopless hD f = f 0 := rfl

/-- Inverse evaluation of `Digraph.Iso.strongPowOneOfIsLoopless`. -/
@[simp] theorem Iso.strongPowOneOfIsLoopless_symm_apply {D : Digraph V} (hD : D.IsLoopless)
    (v : V) (i : Fin 1) : (Iso.strongPowOneOfIsLoopless hD).symm v i = v := rfl

/-- Unconditional successor isomorphism `(D.strongPow (p + 1)).Iso (D.strongProd (D.strongPow p))`
splitting off coordinate `0` for every `p : ℕ` (including `p = 0` and looped digraphs `D`). -/
def Iso.strongPowSucc (D : Digraph V) (p : ℕ) :
    (D.strongPow (p + 1)).Iso (D.strongProd (D.strongPow p)) where
  toFun f := (f 0, Fin.tail f)
  invFun x := Fin.cons x.1 x.2
  left_inv f := Fin.cons_self_tail f
  right_inv x := by ext <;> simp
  map_rel_iff' {f g} := by
    simp only [Equiv.coe_fn_mk, strongProd_adj, strongPow_adj]
    constructor
    · rintro ⟨hne, h0, htail⟩
      refine ⟨fun heq ↦ hne (Prod.ext (congrFun heq 0) (congrArg Fin.tail heq)), fun i ↦ ?_⟩
      refine Fin.cases h0 (fun j ↦ ?_) i
      rcases htail with hteq | ⟨_, htcoord⟩
      · exact .inl (congrFun hteq j)
      · exact htcoord j
    · rintro ⟨hne, hcoord⟩
      have hpair : (f 0, Fin.tail f) ≠ (g 0, Fin.tail g) := fun hp ↦ hne <| by
        have hp0 : f 0 = g 0 := congrArg Prod.fst hp
        have hpt : Fin.tail f = Fin.tail g := congrArg Prod.snd hp
        rw [← Fin.cons_self_tail f, ← Fin.cons_self_tail g, hp0, hpt]
      refine ⟨hpair, hcoord 0,
        (or_not_and_iff fun hteq j ↦ .inl (congrFun hteq j)).mpr fun j ↦ hcoord j.succ⟩

/-- Evaluation of `Digraph.Iso.strongPowSucc`. -/
@[simp] theorem Iso.strongPowSucc_apply (D : Digraph V) (p : ℕ) (f : Fin (p + 1) → V) :
    Iso.strongPowSucc D p f = (f 0, Fin.tail f) := rfl

/-- Inverse evaluation of `Digraph.Iso.strongPowSucc`. -/
@[simp] theorem Iso.strongPowSucc_symm_apply (D : Digraph V) (p : ℕ) (x : V × (Fin p → V)) :
    (Iso.strongPowSucc D p).symm x = Fin.cons x.1 x.2 := rfl

/-- Addition law for strong digraph powers:
`(D.strongPow (p + q)).Iso ((D.strongPow p).strongProd (D.strongPow q))`. -/
def Iso.strongPowAdd (D : Digraph V) (p q : ℕ) :
    (D.strongPow (p + q)).Iso ((D.strongPow p).strongProd (D.strongPow q)) where
  toEquiv :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl V)).trans
      (Equiv.sumArrowEquivProdArrow (Fin p) (Fin q) V)
  map_rel_iff' {f g} := by
    let e :=
      (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl V)).trans
        (Equiv.sumArrowEquivProdArrow (Fin p) (Fin q) V)
    change ((D.strongPow p).strongProd (D.strongPow q)).Adj (e f) (e g) ↔
      (D.strongPow (p + q)).Adj f g
    simp only [strongProd_adj, strongPow_adj, ne_eq, e.apply_eq_iff_eq]
    refine and_congr_right fun _ ↦ ?_
    rw [or_not_and_iff (fun heq i ↦ .inl (congrFun heq i)),
      or_not_and_iff (fun heq j ↦ .inl (congrFun heq j))]
    refine ⟨fun ⟨hl, hr⟩ k ↦ ?_, fun hk ↦ ⟨fun i ↦ hk _, fun j ↦ hk _⟩⟩
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k; exacts [hl i, hr j]

/-- Multiplication law for strong digraph powers:
`(D.strongPow (p * q)).Iso ((D.strongPow q).strongPow p)`. -/
def Iso.strongPowMul (D : Digraph V) (p q : ℕ) :
    (D.strongPow (p * q)).Iso ((D.strongPow q).strongPow p) where
  toEquiv :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl V)).trans
      (Equiv.curry (Fin p) (Fin q) V)
  map_rel_iff' {f g} := by
    let e :=
      (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl V)).trans
        (Equiv.curry (Fin p) (Fin q) V)
    change ((D.strongPow q).strongPow p).Adj (e f) (e g) ↔ (D.strongPow (p * q)).Adj f g
    simp only [strongPow_adj, ne_eq, e.apply_eq_iff_eq]
    refine and_congr_right fun _ ↦ ?_
    have hrow : ∀ i : Fin p,
        (e f i = e g i ∨ e f i ≠ e g i ∧ ∀ j : Fin q,
            e f i j = e g i j ∨ D.Adj (e f i j) (e g i j)) ↔
          ∀ j : Fin q,
            f (finProdFinEquiv (i, j)) = g (finProdFinEquiv (i, j)) ∨
              D.Adj (f (finProdFinEquiv (i, j))) (g (finProdFinEquiv (i, j))) :=
      fun i ↦ or_not_and_iff fun heq j ↦ .inl (congrFun heq j)
    simp_rw [hrow]
    refine ⟨fun h k ↦ ?_, fun hk i j ↦ hk _⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k; exact h i j

/-- Congruence isomorphism for `Digraph.strongPow`. -/
def Iso.strongPowCongr {D₁ : Digraph V} {D₂ : Digraph W} (e : D₁.Iso D₂) (p : ℕ) :
    (D₁.strongPow p).Iso (D₂.strongPow p) := Iso.piStrongProdCongr fun _ : Fin p ↦ e

/-- Evaluation of `Digraph.Iso.strongPowCongr`. -/
@[simp] theorem Iso.strongPowCongr_apply {D₁ : Digraph V} {D₂ : Digraph W} (e : D₁.Iso D₂) (p : ℕ)
    (f : Fin p → V) (i : Fin p) : Iso.strongPowCongr e p f i = e (f i) := rfl

/-- Inverse evaluation of `Digraph.Iso.strongPowCongr`. -/
@[simp] theorem Iso.strongPowCongr_symm_apply {D₁ : Digraph V} {D₂ : Digraph W} (e : D₁.Iso D₂)
    (p : ℕ) (g : Fin p → W) (i : Fin p) : (Iso.strongPowCongr e p).symm g i = e.symm (g i) := rfl

end IsoCalculus

/-! ### 4. Exact $\ell_\infty$ Extended Directed Distance -/

section ExtendedDirectedDistance
variable {V W : Type*}

private theorem length_eq_rec_arrowWalk {D : Digraph V} {u x y : V} (h : x = y)
    (w : TauCeti.ArrowWalk D.AdjHom u x) :
    (h ▸ w : TauCeti.ArrowWalk D.AdjHom u y).length = w.length := by subst h; rfl

private theorem ne_of_isPath_cons {D : Digraph V} {u z v : V}
    {q : TauCeti.ArrowWalk D.AdjHom u z} {e : D.AdjHom z v}
    (hp : (q.cons e).IsPath) : z ≠ v := by
  rintro rfl
  have hnodup : (q.vertices ++ [z]).Nodup := by
    simpa [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
      List.concat_eq_append] using hp
  exact (List.nodup_append.mp hnodup).2.2 z
    (@Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ u z q) z (List.mem_singleton_self z) rfl

/-- Project a directed walk in `D₁.strongProd D₂` onto the first coordinate in `D₁`, collapsing
steps whose first coordinate is stationary. -/
noncomputable def strongProdFstArrowWalk {D₁ : Digraph V} {D₂ : Digraph W} {p : V × W} :
    ∀ {q : V × W}, TauCeti.ArrowWalk (D₁.strongProd D₂).AdjHom p q →
      TauCeti.ArrowWalk D₁.AdjHom p.1 q.1
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil p.1
  | q, @Quiver.Path.cons _ .(_) _ r _ w e => by
    classical
    let w₁ := strongProdFstArrowWalk w
    exact if h : r.1 = q.1 then h ▸ w₁
      else w₁.cons ⟨((strongProd_adj.mp e.down).2.1).resolve_left h⟩

/-- Projecting a directed walk in `D₁.strongProd D₂` onto `D₁` does not increase walk length. -/
theorem length_strongProdFstArrowWalk_le {D₁ : Digraph V} {D₂ : Digraph W} {p q : V × W}
    (w : TauCeti.ArrowWalk (D₁.strongProd D₂).AdjHom p q) :
    (strongProdFstArrowWalk w).length ≤ w.length := by
  classical
  induction w with
  | nil => exact le_rfl
  | @cons r q w e ih =>
    simp only [strongProdFstArrowWalk]; split_ifs with h
    · rw [length_eq_rec_arrowWalk]; exact ih.trans (Nat.le_succ _)
    · exact Nat.succ_le_succ ih

/-- Project a directed walk in `D₁.strongProd D₂` onto the second coordinate in `D₂`, collapsing
steps whose second coordinate is stationary. -/
noncomputable def strongProdSndArrowWalk {D₁ : Digraph V} {D₂ : Digraph W} {p : V × W} :
    ∀ {q : V × W}, TauCeti.ArrowWalk (D₁.strongProd D₂).AdjHom p q →
      TauCeti.ArrowWalk D₂.AdjHom p.2 q.2
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil p.2
  | q, @Quiver.Path.cons _ .(_) _ r _ w e => by
    classical
    let w₂ := strongProdSndArrowWalk w
    exact if h : r.2 = q.2 then h ▸ w₂
      else w₂.cons ⟨((strongProd_adj.mp e.down).2.2).resolve_left h⟩

/-- Projecting a directed walk in `D₁.strongProd D₂` onto `D₂` does not increase walk length. -/
theorem length_strongProdSndArrowWalk_le {D₁ : Digraph V} {D₂ : Digraph W} {p q : V × W}
    (w : TauCeti.ArrowWalk (D₁.strongProd D₂).AdjHom p q) :
    (strongProdSndArrowWalk w).length ≤ w.length := by
  classical
  induction w with
  | nil => exact le_rfl
  | @cons r q w e ih =>
    simp only [strongProdSndArrowWalk]; split_ifs with h
    · rw [length_eq_rec_arrowWalk]; exact ih.trans (Nat.le_succ _)
    · exact Nat.succ_le_succ ih

/-- First-coordinate lower bound on extended directed distance in `D₁.strongProd D₂`. -/
theorem edist_le_edist_strongProd_left (D₁ : Digraph V) (D₂ : Digraph W) (p q : V × W) :
    D₁.edist p.1 q.1 ≤ (D₁.strongProd D₂).edist p q := by
  rw [edist_def (D₁.strongProd D₂)]
  exact le_iInf fun w ↦ (edist_le_length (strongProdFstArrowWalk w)).trans
    (Nat.cast_le.mpr (length_strongProdFstArrowWalk_le w))

/-- Second-coordinate lower bound on extended directed distance in `D₁.strongProd D₂`. -/
theorem edist_le_edist_strongProd_right (D₁ : Digraph V) (D₂ : Digraph W) (p q : V × W) :
    D₂.edist p.2 q.2 ≤ (D₁.strongProd D₂).edist p q := by
  rw [edist_def (D₁.strongProd D₂)]
  exact le_iInf fun w ↦ (edist_le_length (strongProdSndArrowWalk w)).trans
    (Nat.cast_le.mpr (length_strongProdSndArrowWalk_le w))

/-- Synchronized diagonal-plus-tail directed walk construction on `D₁.strongProd D₂`: steps `p₁`
and `p₂` simultaneously from their targets backwards, collapsing any step where both coordinates
traverse self-loops. On simple directed paths (`IsPath`), every step changes at least one
coordinate without delayed-step casework. -/
noncomputable def strongProdArrowWalk {D₁ : Digraph V} {D₂ : Digraph W} {u₁ : V} {u₂ : W} :
    ∀ {v₁ : V} {v₂ : W},
      TauCeti.ArrowWalk D₁.AdjHom u₁ v₁ →
      TauCeti.ArrowWalk D₂.AdjHom u₂ v₂ →
      TauCeti.ArrowWalk (D₁.strongProd D₂).AdjHom (u₁, u₂) (v₁, v₂)
  | _, _, @Quiver.Path.nil _ .(_) _, @Quiver.Path.nil _ .(_) _ =>
    TauCeti.ArrowWalk.nil (u₁, u₂)
  | v₁, _, @Quiver.Path.cons _ .(_) _ z₁ _ q₁ e₁, @Quiver.Path.nil _ .(_) _ => by
    classical
    let w :=
      strongProdArrowWalk (D₁ := D₁) (D₂ := D₂) q₁ (TauCeti.ArrowWalk.nil (Q := D₂.AdjHom) u₂)
    exact if h : z₁ = v₁ then congrArg (·, u₂) h ▸ w
      else w.cons ⟨⟨fun hp ↦ h (congrArg Prod.fst hp), .inr e₁.down, .inl rfl⟩⟩
  | _, v₂, @Quiver.Path.nil _ .(_) _, @Quiver.Path.cons _ .(_) _ z₂ _ q₂ e₂ => by
    classical
    let w :=
      strongProdArrowWalk (D₁ := D₁) (D₂ := D₂) (TauCeti.ArrowWalk.nil (Q := D₁.AdjHom) u₁) q₂
    exact if h : z₂ = v₂ then congrArg (u₁, ·) h ▸ w
      else w.cons ⟨⟨fun hp ↦ h (congrArg Prod.snd hp), .inl rfl, .inr e₂.down⟩⟩
  | v₁, v₂, @Quiver.Path.cons _ .(_) _ z₁ _ q₁ e₁,
      @Quiver.Path.cons _ .(_) _ z₂ _ q₂ e₂ => by
    classical
    let w := strongProdArrowWalk (D₁ := D₁) (D₂ := D₂) q₁ q₂
    exact if h : (z₁, z₂) = (v₁, v₂) then h ▸ w
      else w.cons ⟨⟨h, .inr e₁.down, .inr e₂.down⟩⟩
termination_by _ _ p₁ p₂ => p₁.length + p₂.length
decreasing_by
  all_goals
    simp only [TauCeti.ArrowWalk.length, Quiver.Path.length_cons, Quiver.Path.length_nil]
    omega

/-- The synchronized product walk has length at most `max p₁.length p₂.length` for arbitrary
directed walks `p₁` and `p₂` (even on looped digraphs). -/
theorem length_strongProdArrowWalk_le {D₁ : Digraph V} {D₂ : Digraph W}
    {u₁ v₁ : V} {u₂ v₂ : W}
    (p₁ : TauCeti.ArrowWalk D₁.AdjHom u₁ v₁) (p₂ : TauCeti.ArrowWalk D₂.AdjHom u₂ v₂) :
    (strongProdArrowWalk p₁ p₂).length ≤ max p₁.length p₂.length := by
  classical
  revert v₁ v₂; refine fun {v₁ v₂} p₁ p₂ ↦ ?_
  induction hsum : p₁.length + p₂.length using Nat.strong_induction_on
    generalizing v₁ v₂ with
  | ind n ih =>
    cases p₁ with
    | nil =>
      cases p₂ with
      | nil => simp [strongProdArrowWalk]
      | @cons z₂ v₂ q₂ e₂ =>
        simp only [strongProdArrowWalk]
        have hlt : (TauCeti.ArrowWalk.nil (Q := D₁.AdjHom) u₁).length +
            TauCeti.ArrowWalk.length q₂ < n := by subst hsum; simp [TauCeti.ArrowWalk.length]
        have hrec := ih _ hlt (TauCeti.ArrowWalk.nil u₁) q₂ rfl
        split_ifs with h
        · rw [length_eq_rec_arrowWalk]; exact hrec.trans (by simp [TauCeti.ArrowWalk.length])
        · simp only [TauCeti.ArrowWalk.length, Quiver.Path.length_cons,
            Quiver.Path.length_nil] at hrec ⊢; omega
    | @cons z₁ v₁ q₁ e₁ =>
      cases p₂ with
      | nil =>
        simp only [strongProdArrowWalk]
        have hlt : TauCeti.ArrowWalk.length q₁ +
            (TauCeti.ArrowWalk.nil (Q := D₂.AdjHom) u₂).length < n := by
          subst hsum; simp [TauCeti.ArrowWalk.length]
        have hrec := ih _ hlt q₁ (TauCeti.ArrowWalk.nil u₂) rfl
        split_ifs with h
        · rw [length_eq_rec_arrowWalk]; exact hrec.trans (by simp [TauCeti.ArrowWalk.length])
        · simp only [TauCeti.ArrowWalk.length, Quiver.Path.length_cons,
            Quiver.Path.length_nil] at hrec ⊢; omega
      | @cons z₂ v₂ q₂ e₂ =>
        simp only [strongProdArrowWalk]
        have hlt : TauCeti.ArrowWalk.length q₁ + TauCeti.ArrowWalk.length q₂ < n := by
          subst hsum; simp only [TauCeti.ArrowWalk.length, Quiver.Path.length_cons]; omega
        have hrec := ih _ hlt q₁ q₂ rfl
        split_ifs with h
        · rw [length_eq_rec_arrowWalk]
          exact hrec.trans (by simp only [TauCeti.ArrowWalk.length, Quiver.Path.length_cons]; omega)
        · simp only [TauCeti.ArrowWalk.length, Quiver.Path.length_cons] at hrec ⊢; omega

/-- When `p₁` and `p₂` are simple directed paths (`IsPath`), `strongProdArrowWalk p₁ p₂` has exact
length `max p₁.length p₂.length`. -/
theorem length_strongProdArrowWalk_of_isPath {D₁ : Digraph V} {D₂ : Digraph W}
    {u₁ v₁ : V} {u₂ v₂ : W}
    {p₁ : TauCeti.ArrowWalk D₁.AdjHom u₁ v₁} {p₂ : TauCeti.ArrowWalk D₂.AdjHom u₂ v₂}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) :
    (strongProdArrowWalk p₁ p₂).length = max p₁.length p₂.length := by
  classical
  induction hsum : p₁.length + p₂.length using Nat.strong_induction_on
    generalizing v₁ v₂ with
  | ind n ih =>
    cases p₁ with
    | nil =>
      cases p₂ with
      | nil => simp [strongProdArrowWalk]
      | @cons z₂ v₂ q₂ e₂ =>
        have hne : z₂ ≠ v₂ := ne_of_isPath_cons hp₂
        have hlt : (TauCeti.ArrowWalk.nil (Q := D₁.AdjHom) u₁).length +
            TauCeti.ArrowWalk.length q₂ < n := by subst hsum; simp [TauCeti.ArrowWalk.length]
        have hrec := ih _ hlt hp₁ hp₂.of_cons rfl
        simp only [strongProdArrowWalk, hne, ↓reduceDIte]
        simp only [TauCeti.ArrowWalk.length, TauCeti.ArrowWalk.nil, TauCeti.ArrowWalk.cons,
          Quiver.Path.length_cons, Quiver.Path.length_nil] at hrec ⊢; omega
    | @cons z₁ v₁ q₁ e₁ =>
      cases p₂ with
      | nil =>
        have hne : z₁ ≠ v₁ := ne_of_isPath_cons hp₁
        have hlt : TauCeti.ArrowWalk.length q₁ +
            (TauCeti.ArrowWalk.nil (Q := D₂.AdjHom) u₂).length < n := by
          subst hsum; simp [TauCeti.ArrowWalk.length]
        have hrec := ih _ hlt hp₁.of_cons hp₂ rfl
        simp only [strongProdArrowWalk, hne, ↓reduceDIte]
        simp only [TauCeti.ArrowWalk.length, TauCeti.ArrowWalk.nil, TauCeti.ArrowWalk.cons,
          Quiver.Path.length_cons, Quiver.Path.length_nil] at hrec ⊢; omega
      | @cons z₂ v₂ q₂ e₂ =>
        have hne : (z₁, z₂) ≠ (v₁, v₂) := fun hp ↦ ne_of_isPath_cons hp₁ (congrArg Prod.fst hp)
        have hlt : TauCeti.ArrowWalk.length q₁ + TauCeti.ArrowWalk.length q₂ < n := by
          subst hsum; simp only [TauCeti.ArrowWalk.length, Quiver.Path.length_cons]; omega
        have hrec := ih _ hlt hp₁.of_cons hp₂.of_cons rfl
        simp only [strongProdArrowWalk, hne, ↓reduceDIte]
        simp only [TauCeti.ArrowWalk.length, Quiver.Path.length_cons] at hrec ⊢; omega

/-- Directed reachability in `D₁.strongProd D₂` factors coordinatewise. -/
theorem reflTransGen_strongProd_iff {D₁ : Digraph V} {D₂ : Digraph W} {p q : V × W} :
    ReflTransGen (D₁.strongProd D₂).Adj p q ↔
      ReflTransGen D₁.Adj p.1 q.1 ∧ ReflTransGen D₂.Adj p.2 q.2 := by
  simp_rw [← nonempty_arrowWalk_iff_reflTransGen]
  exact ⟨fun ⟨w⟩ ↦ ⟨⟨strongProdFstArrowWalk w⟩, ⟨strongProdSndArrowWalk w⟩⟩,
    fun ⟨⟨p₁⟩, ⟨p₂⟩⟩ ↦ ⟨strongProdArrowWalk p₁ p₂⟩⟩

/-- **Exact $\ell_\infty$ extended directed distance on `Digraph.strongProd`** (holding
unconditionally without `IsLoopless` or strong-connectivity hypotheses):
`(D₁.strongProd D₂).edist p q = max (D₁.edist p.1 q.1) (D₂.edist p.2 q.2)`. -/
@[simp] theorem edist_strongProd (D₁ : Digraph V) (D₂ : Digraph W) (p q : V × W) :
    (D₁.strongProd D₂).edist p q = max (D₁.edist p.1 q.1) (D₂.edist p.2 q.2) := by
  refine le_antisymm ?_
    (max_le (edist_le_edist_strongProd_left D₁ D₂ p q)
      (edist_le_edist_strongProd_right D₁ D₂ p q))
  by_cases h1 : D₁.edist p.1 q.1 = ⊤
  · simp [h1]
  · by_cases h2 : D₂.edist p.2 q.2 = ⊤
    · simp [h2]
    · lift D₁.edist p.1 q.1 to ℕ using h1 with n₁ hn₁
      lift D₂.edist p.2 q.2 to ℕ using h2 with n₂ hn₂
      obtain ⟨p₁, hp₁, hlen₁⟩ := exists_isPath_length_eq_of_edist_eq_coe hn₁.symm
      obtain ⟨p₂, hp₂, hlen₂⟩ := exists_isPath_length_eq_of_edist_eq_coe hn₂.symm
      calc (D₁.strongProd D₂).edist p q
          ≤ ((strongProdArrowWalk p₁ p₂).length : ℕ∞) :=
            edist_le_length (strongProdArrowWalk p₁ p₂)
        _ = (max n₁ n₂ : ℕ) := by
            rw [length_strongProdArrowWalk_of_isPath hp₁ hp₂, hlen₁, hlen₂]
        _ = max (n₁ : ℕ∞) (n₂ : ℕ∞) := Nat.mono_cast.map_max

/-- Coordinate walk projection from `Digraph.piStrongProd D` onto factor `D i`, collapsing steps
stationary at coordinate `i`. -/
noncomputable def projPiStrongProdArrowWalk {ι : Type*} {X : ι → Type*} {D : ∀ i, Digraph (X i)}
    (i : ι) {f : ∀ k, X k} :
    ∀ {g : ∀ k, X k}, TauCeti.ArrowWalk (piStrongProd D).AdjHom f g →
      TauCeti.ArrowWalk (D i).AdjHom (f i) (g i)
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil (f i)
  | g, @Quiver.Path.cons _ .(_) _ r _ w e => by
    classical
    let wi := projPiStrongProdArrowWalk i w
    exact if h : r i = g i then h ▸ wi
      else wi.cons ⟨((piStrongProd_adj.mp e.down).2 i).resolve_left h⟩

/-- Projecting a walk in `Digraph.piStrongProd D` onto coordinate `i` does not increase walk
length. -/
theorem length_projPiStrongProdArrowWalk_le {ι : Type*} {X : ι → Type*} {D : ∀ i, Digraph (X i)}
    (i : ι) {f g : ∀ k, X k} (w : TauCeti.ArrowWalk (piStrongProd D).AdjHom f g) :
    (projPiStrongProdArrowWalk i w).length ≤ w.length := by
  classical
  induction w with
  | nil => exact le_rfl
  | @cons r g w e ih =>
    simp only [projPiStrongProdArrowWalk]; split_ifs with h
    · rw [length_eq_rec_arrowWalk]; exact ih.trans (Nat.le_succ _)
    · exact Nat.succ_le_succ ih

/-- Coordinate lower bound on extended directed distance in `Digraph.piStrongProd D` (valid over
arbitrary index types `ι`). -/
theorem edist_le_edist_piStrongProd {ι : Type*} {X : ι → Type*} (D : ∀ i, Digraph (X i))
    (f g : ∀ i, X i) (i : ι) : (D i).edist (f i) (g i) ≤ (piStrongProd D).edist f g := by
  rw [edist_def (piStrongProd D)]
  exact le_iInf fun w ↦ (edist_le_length (projPiStrongProdArrowWalk i w)).trans
    (Nat.cast_le.mpr (length_projPiStrongProdArrowWalk_le i w))

private def arrowWalkPrev {D : Digraph V} {u : V} :
    ∀ {v : V}, TauCeti.ArrowWalk D.AdjHom u v → V
  | _, @Quiver.Path.nil _ .(_) _ => u
  | _, @Quiver.Path.cons _ .(_) _ z _ _ _ => z

private def arrowWalkInit {D : Digraph V} {u : V} :
    ∀ {v : V} (p : TauCeti.ArrowWalk D.AdjHom u v), TauCeti.ArrowWalk D.AdjHom u (arrowWalkPrev p)
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil u
  | _, @Quiver.Path.cons _ .(_) _ _ _ q _ => q

private theorem arrowWalkPrev_eq_or_adj {D : Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) : arrowWalkPrev p = v ∨ D.Adj (arrowWalkPrev p) v := by
  cases p with | nil => exact .inl rfl | cons _ e => exact .inr e.down

private theorem length_arrowWalkInit_le {D : Digraph V} {u v : V}
    {p : TauCeti.ArrowWalk D.AdjHom u v} {m : ℕ} (hp : p.length ≤ m + 1) :
    (arrowWalkInit p).length ≤ m := by
  cases p with
  | nil => exact Nat.zero_le m
  | cons q _ =>
    simp only [TauCeti.ArrowWalk.length, Quiver.Path.length_cons] at hp
    exact Nat.le_of_succ_le_succ hp

/-- Synchronized product-walk existence on `Digraph.piStrongProd D`: uniformly bounded coordinate
walks of length at most `M` combine into a directed walk in `piStrongProd D` of length at most `M`.
-/
theorem exists_arrowWalk_piStrongProd_of_le {ι : Type*} {X : ι → Type*} {D : ∀ i, Digraph (X i)}
    {f g : ∀ i, X i} (w : ∀ i, TauCeti.ArrowWalk (D i).AdjHom (f i) (g i)) (M : ℕ)
    (hM : ∀ i, (w i).length ≤ M) :
    ∃ W : TauCeti.ArrowWalk (piStrongProd D).AdjHom f g, W.length ≤ M := by
  classical
  induction M generalizing g with
  | zero =>
    have hfg : f = g := funext fun i ↦
      @Quiver.Path.eq_of_length_zero (X i) ⟨(D i).AdjHom⟩ (f i) (g i) (w i)
        (Nat.eq_zero_of_le_zero (hM i))
    subst hfg; exact ⟨TauCeti.ArrowWalk.nil f, le_rfl⟩
  | succ m ih =>
    let g' : ∀ i, X i := fun i ↦ arrowWalkPrev (w i)
    let w' : ∀ i, TauCeti.ArrowWalk (D i).AdjHom (f i) (g' i) := fun i ↦ arrowWalkInit (w i)
    obtain ⟨W', hW'⟩ := ih w' fun i ↦ length_arrowWalkInit_le (hM i)
    by_cases hgg' : g' = g
    · exact ⟨hgg' ▸ W', by rw [length_eq_rec_arrowWalk]; exact hW'.trans (Nat.le_succ m)⟩
    · exact ⟨W'.cons ⟨⟨hgg', fun i ↦ arrowWalkPrev_eq_or_adj (w i)⟩⟩, Nat.succ_le_succ hW'⟩

/-- Over a finite index type `ι`, directed reachability in `Digraph.piStrongProd D` factors
coordinatewise. -/
theorem reflTransGen_piStrongProd_iff {ι : Type*} [Finite ι] {X : ι → Type*}
    {D : ∀ i, Digraph (X i)} {f g : ∀ i, X i} :
    ReflTransGen (piStrongProd D).Adj f g ↔ ∀ i, ReflTransGen (D i).Adj (f i) (g i) := by
  simp_rw [← nonempty_arrowWalk_iff_reflTransGen]
  refine ⟨fun ⟨w⟩ i ↦ ⟨projPiStrongProdArrowWalk i w⟩, fun h ↦ ?_⟩
  have := Fintype.ofFinite ι
  let w : ∀ i, TauCeti.ArrowWalk (D i).AdjHom (f i) (g i) := fun i ↦ Classical.choice (h i)
  let M : ℕ := Finset.univ.sup fun i ↦ (w i).length
  obtain ⟨W, _⟩ := exists_arrowWalk_piStrongProd_of_le w M
    fun i ↦ Finset.le_sup (f := fun j ↦ (w j).length) (Finset.mem_univ i)
  exact ⟨W⟩

/-- **Exact $\ell_\infty$ extended directed distance on a finite indexed strong product**:
`(piStrongProd D).edist f g = ⨆ i, (D i).edist (f i) (g i)` (without looplessness, nonemptiness, or
connectivity assumptions). -/
theorem edist_piStrongProd {ι : Type*} [Finite ι] {X : ι → Type*} (D : ∀ i, Digraph (X i))
    (f g : ∀ i, X i) :
    (piStrongProd D).edist f g = ⨆ i, (D i).edist (f i) (g i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ edist_le_edist_piStrongProd D f g i)
  by_cases htop : ∃ i, (D i).edist (f i) (g i) = ⊤
  · obtain ⟨i₀, hi₀⟩ := htop
    have hsup : (⨆ i, (D i).edist (f i) (g i)) = ⊤ :=
      eq_top_iff.mpr (hi₀.symm.trans_le (le_iSup (fun i ↦ (D i).edist (f i) (g i)) i₀))
    rw [hsup]; exact le_top
  · push Not at htop
    by_cases hne : Nonempty ι
    · have := Fintype.ofFinite ι
      choose w hw using fun i ↦ exists_arrowWalk_length_eq_edist_of_ne_top (htop i)
      let M : ℕ := Finset.univ.sup fun i ↦ (w i).length
      obtain ⟨W, hW⟩ := exists_arrowWalk_piStrongProd_of_le w M
        fun i ↦ Finset.le_sup (f := fun j ↦ (w j).length) (Finset.mem_univ i)
      obtain ⟨i₀, -, hi₀⟩ :=
        Finset.univ.exists_mem_eq_sup Finset.univ_nonempty fun i ↦ (w i).length
      calc (piStrongProd D).edist f g
          ≤ (W.length : ℕ∞) := edist_le_length W
        _ ≤ (M : ℕ∞) := Nat.cast_le.mpr hW
        _ = ((w i₀).length : ℕ∞) := congrArg Nat.cast hi₀
        _ = (D i₀).edist (f i₀) (g i₀) := hw i₀
        _ ≤ ⨆ i, (D i).edist (f i) (g i) := le_iSup (fun i ↦ (D i).edist (f i) (g i)) i₀
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      have hfg : f = g := funext isEmptyElim
      rw [hfg, edist_self]; exact bot_le

/-- Directed reachability in `D.strongPow p` factors coordinatewise across `Fin p`. -/
theorem reflTransGen_strongPow_iff {D : Digraph V} {p : ℕ} {f g : Fin p → V} :
    ReflTransGen (D.strongPow p).Adj f g ↔ ∀ i : Fin p, ReflTransGen D.Adj (f i) (g i) :=
  reflTransGen_piStrongProd_iff

/-- **Exact $\ell_\infty$ extended directed distance on `Digraph.strongPow`** (valid for every
`p : ℕ`, including `p = 0`, and every digraph `D`):
`(D.strongPow p).edist f g = ⨆ i : Fin p, D.edist (f i) (g i)`. -/
@[simp] theorem edist_strongPow (D : Digraph V) (p : ℕ) (f g : Fin p → V) :
    (D.strongPow p).edist f g = ⨆ i : Fin p, D.edist (f i) (g i) := by
  rw [strongPow_def, edist_piStrongProd]

end ExtendedDirectedDistance

/-! ### 5. Non-Vacuity and Strict-Separation Witnesses -/

section Witnesses

/-- Strict separation witness on `Fin 2` for the single-arc digraph `0 → 1`:
`(D.strongProd D).toSimpleGraphInclusive < D.toSimpleGraphInclusive ⊠ D.toSimpleGraphInclusive`
(since `(0, 1)` and `(1, 0)` are adjacent in `K₂ ⊠ K₂` but incomparable in `D.strongProd D`),
together with exact `edist` evaluations on `Fin 2 × Fin 2`. -/
theorem fin_two_toSimpleGraphInclusive_strongProd_lt_and_edist :
    let D : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
    (D.strongProd D).toSimpleGraphInclusive <
        D.toSimpleGraphInclusive ⊠ D.toSimpleGraphInclusive ∧
      (D.strongProd D).edist (0, 0) (1, 1) = 1 ∧
      (D.strongProd D).edist (0, 1) (1, 0) = ⊤ ∧
      (D.strongProd D).edist (1, 0) (0, 1) = ⊤ := by
  intro D
  have h10 : D.edist 1 0 = ⊤ := by
    rw [edist_eq_top_iff_not_reflTransGen]; intro h
    have hconst : ∀ y : Fin 2, ReflTransGen D.Adj 1 y → y = 1 := by
      intro y hy; induction hy with
      | refl => rfl
      | @tail b c _ hbc ih => exact absurd (ih.symm.trans hbc.1) (by decide)
    exact absurd (hconst 0 h) (by decide)
  have h01 : D.edist 0 1 = 1 := edist_eq_one_of_adj_of_ne ⟨rfl, rfl⟩ (by decide)
  refine ⟨lt_of_le_of_ne (toSimpleGraphInclusive_strongProd_le D D) fun heq ↦ ?_,
    by simp [h01], by simp [h01, h10], by simp [h01, h10]⟩
  have hadj_rhs :
      (D.toSimpleGraphInclusive ⊠ D.toSimpleGraphInclusive).Adj (0, 1) (1, 0) :=
    ⟨by decide, .inr ⟨by decide, .inl ⟨rfl, rfl⟩⟩, .inr ⟨by decide, .inr ⟨rfl, rfl⟩⟩⟩
  rw [← heq] at hadj_rhs
  rcases hadj_rhs.2 with ⟨_, _, h2⟩ | ⟨_, h1, _⟩
  · rcases h2 with h2 | ⟨_h1z, _⟩ <;> exact absurd (by assumption) (by decide)
  · rcases h1 with h1 | ⟨_h1z, _⟩ <;> exact absurd (by assumption) (by decide)

private theorem edist_two_of_cycle_fin_three (u v : Fin 3)
    (hne : u ≠ v) (hnadj : v ≠ u + 1) (hadj2 : v = u + 1 + 1) :
    (⟨fun a b : Fin 3 ↦ b = a + 1⟩ : Digraph (Fin 3)).edist u v = 2 := by
  let D : Digraph (Fin 3) := ⟨fun a b ↦ b = a + 1⟩
  refine le_antisymm ?_ ?_
  · let p : TauCeti.ArrowWalk D.AdjHom u v :=
      ((TauCeti.ArrowWalk.nil u).cons ⟨(rfl : u + 1 = u + 1)⟩).cons ⟨hadj2⟩
    exact (edist_le_length p).trans_eq rfl
  · by_contra hlt
    have hle1 : D.edist u v ≤ 1 := Order.le_of_lt_add_one (lt_of_not_ge hlt)
    have h1 : D.edist u v = 1 :=
      le_antisymm hle1 (Order.one_le_iff_pos.mpr (edist_pos_of_ne hne))
    exact hnadj (edist_eq_one_iff.mp h1).1

/-- Anti-diagonal distance-$2$ witness on the strong square of the directed $3$-cycle
`0 → 1 → 2 → 0` on `Fin 3`: all six ordered pairs of distinct vertices from the anti-diagonal
triple `{(0, 0), (1, 2), (2, 1)}` have extended directed distance `2` in `D.strongProd D` (and
correspondingly in `D.strongPow 2`). -/
theorem fin_three_cycle_strongProd_antidiagonal_edist :
    let D : Digraph (Fin 3) := ⟨fun u v ↦ v = u + 1⟩
    (D.strongProd D).edist (0, 0) (1, 2) = 2 ∧
      (D.strongProd D).edist (1, 2) (0, 0) = 2 ∧
      (D.strongProd D).edist (0, 0) (2, 1) = 2 ∧
      (D.strongProd D).edist (2, 1) (0, 0) = 2 ∧
      (D.strongProd D).edist (1, 2) (2, 1) = 2 ∧
      (D.strongProd D).edist (2, 1) (1, 2) = 2 ∧
      (D.strongPow 2).edist ![0, 0] ![1, 2] = 2 := by
  intro D
  have h01 : D.edist 0 1 = 1 := edist_eq_one_of_adj_of_ne rfl (by decide)
  have h12 : D.edist 1 2 = 1 := edist_eq_one_of_adj_of_ne rfl (by decide)
  have h20 : D.edist 2 0 = 1 := edist_eq_one_of_adj_of_ne rfl (by decide)
  have h02 : D.edist 0 2 = 2 := edist_two_of_cycle_fin_three 0 2 (by decide) (by decide) rfl
  have h10 : D.edist 1 0 = 2 := edist_two_of_cycle_fin_three 1 0 (by decide) (by decide) rfl
  have h21 : D.edist 2 1 = 2 := edist_two_of_cycle_fin_three 2 1 (by decide) (by decide) rfl
  have hpow : (D.strongPow 2).edist ![0, 0] ![1, 2] = 2 := by
    rw [edist_strongPow]; refine le_antisymm (iSup_le fun i ↦ ?_) ?_
    · fin_cases i
      · simp [h01]
      · simp [h02]
    · exact h02.symm.trans_le (le_iSup (fun i : Fin 2 ↦ D.edist (![0, 0] i) (![1, 2] i)) 1)
  exact ⟨by simp [h01, h02], by simp [h10, h20], by simp [h02, h01],
    by simp [h20, h10], by simp [h12, h21], by simp [h21, h12], hpow⟩

end Witnesses

end Digraph
