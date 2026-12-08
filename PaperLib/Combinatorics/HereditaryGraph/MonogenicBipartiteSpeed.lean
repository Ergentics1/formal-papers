module

public import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
public import PaperLib.Combinatorics.HereditaryGraph.BipartitePart
public import PaperLib.Combinatorics.HereditaryGraph.Speed
public import PaperLib.Combinatorics.SimpleGraph.ChainGraph

import PaperLib.Combinatorics.GirthRamseyTheory.BernoulliGraph
import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.BimoduleSpeed
import PaperLib.Combinatorics.HereditaryGraph.ImplicitRepresentation
import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.PathSevenStructure
import PaperLib.Combinatorics.HereditaryGraph.SkewStarSpeed

/-!
# Monogenic Bipartite Graph Classes and Labeled Speed Thresholds

Foundations for the labeled speed of monogenic hereditary classes of bipartite graphs
$\mathcal{B} \cap \mathrm{Free}(H)$ obtained by forbidding a single graph $H$ as an induced
subgraph within the class of bipartite graphs:

1. **Three-arm subdivided stars (`SimpleGraph.subdividedThreeStar`)**: the tree $S_{i,j,k}$ on
   `Option (Fin i ⊕ Fin j ⊕ Fin k)` obtained by attaching three induced paths of vertex sizes
   `i`, `j`, and `k` at their initial vertices to a central vertex `none`, together with decidable
   adjacency, `@[simp]` adjacency characterizations, induced monotonicity embeddings, and proofs
   that every $S_{i,j,k}$ is a tree, acyclic, and bipartite under standard Lean axioms.
2. **Maximal factorial monogenic bipartite classes**: unconditional proofs under standard Lean
   axioms of the Lozin–Allen theorem that $S_{1,2,3}$-free bipartite graphs have at most factorial
   speed (`SimpleGraph.hasAtMostFactorialSpeed_skewStarFreeBipartite`), the Lozin–Zamaraev theorem
   that $P_7$-free bipartite graphs have at most factorial speed
   (`SimpleGraph.hasAtMostFactorialSpeed_p7FreeBipartite`), and their induced-subgraph monotonicity
   corollaries (`SimpleGraph.hasAtMostFactorialSpeed_of_bipartite_isIndContained_skewStar` and
   `SimpleGraph.hasAtMostFactorialSpeed_of_bipartite_isIndContained_pathSeven`).
3. **High-girth dense bipartite graphs & superfactorial lower bounds (standard Lean axioms)**:
   probabilistic alteration on balanced bipartite edge sets producing finite balanced bipartite
   graphs of arbitrarily large extended girth and superlinear edge density
   (`SimpleGraph.exists_bipartite_egirth_ge_and_card_edgeFinset_ge`), together with superfactorial
   lower bounds for `{G | G.IsBipartite ∧ G.IsInducedSubgraphFree H}` whenever `H` has a cycle
   (`SimpleGraph.not_hasAtMostFactorialSpeed_bipartiteFree_of_not_isAcyclic`) or every bipartition
   of `H` has a cycle in its bipartite complement
   (`SimpleGraph.not_hasAtMostFactorialSpeed_bipartiteFree_of_forall_bipartiteCompl_not_isAcyclic`
   ).
4. **Unconditional base cases & hypothesis sharpness (standard Lean axioms)**: unconditional
   proofs that $P_4$-free bipartite graphs (`SimpleGraph.hasAtMostFactorialSpeed_p4FreeBipartite`)
   and $2K_2$-free bipartite graphs (`SimpleGraph.hasAtMostFactorialSpeed_twoK2FreeBipartite`)
   have at most factorial speed, paired with co-bipartite superfactorial lower bounds showing that
   dropping `G.IsBipartite` from either $S_{1,2,3}$-freeness or $P_7$-freeness fails
   (`SimpleGraph.not_hasAtMostFactorialSpeed_skewStarFree`,
   `SimpleGraph.not_hasAtMostFactorialSpeed_p7Free`).

## Main declarations

- `SimpleGraph.subdividedThreeStar`, `SimpleGraph.subdividedThreeStar_def`,
  `SimpleGraph.instDecidableRelSubdividedThreeStarAdj`, `SimpleGraph.pathGraphEmbeddingOfLe`,
  `SimpleGraph.subdividedThreeStarEmbeddingOfLe`, `SimpleGraph.isTree_subdividedThreeStar`,
  `SimpleGraph.isAcyclic_subdividedThreeStar`, `SimpleGraph.isBipartite_subdividedThreeStar`.
- `SimpleGraph.hasAtMostFactorialSpeed_skewStarFreeBipartite`,
  `SimpleGraph.hasAtMostFactorialSpeed_p7FreeBipartite`,
  `SimpleGraph.hasAtMostFactorialSpeed_of_bipartite_isIndContained_skewStar`,
  `SimpleGraph.hasAtMostFactorialSpeed_of_bipartite_isIndContained_pathSeven`.
- `SimpleGraph.exists_bipartite_egirth_ge_and_card_edgeFinset_ge`,
  `SimpleGraph.not_hasAtMostFactorialSpeed_bipartiteFree_of_not_isAcyclic`,
  `SimpleGraph.not_hasAtMostFactorialSpeed_bipartiteFree_of_forall_bipartiteCompl_not_isAcyclic`,
  `SimpleGraph.not_hasAtMostFactorialSpeed_c4FreeBipartite`.
- `SimpleGraph.hasAtMostFactorialSpeed_p4FreeBipartite`,
  `SimpleGraph.hasAtMostFactorialSpeed_twoK2FreeBipartite`,
  `SimpleGraph.not_hasAtMostFactorialSpeed_skewStarFree`,
  `SimpleGraph.not_hasAtMostFactorialSpeed_p7Free`.
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Three-Arm Subdivided Star $S_{i,j,k}$ and Induced Monotonicity -/

section SubdividedThreeStar

/-- The three-arm subdivided star $S_{i,j,k}$ on vertex type `Option (Fin i ⊕ Fin j ⊕ Fin k)`,
formed by joining the initial vertices (`0`) of three induced paths `pathGraph i`, `pathGraph j`,
and `pathGraph k` to a central vertex `none`, with no edges between distinct arms. -/
def subdividedThreeStar (i j k : ℕ) : SimpleGraph (Option (Fin i ⊕ Fin j ⊕ Fin k)) where
  Adj x y :=
    match x, y with
    | none, some (.inl a) => a.1 = 0
    | some (.inl a), none => a.1 = 0
    | none, some (.inr (.inl b)) => b.1 = 0
    | some (.inr (.inl b)), none => b.1 = 0
    | none, some (.inr (.inr c)) => c.1 = 0
    | some (.inr (.inr c)), none => c.1 = 0
    | some (.inl a₁), some (.inl a₂) => (pathGraph i).Adj a₁ a₂
    | some (.inr (.inl b₁)), some (.inr (.inl b₂)) => (pathGraph j).Adj b₁ b₂
    | some (.inr (.inr c₁)), some (.inr (.inr c₂)) => (pathGraph k).Adj c₁ c₂
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with _ | (a₁ | b₁ | c₁) <;> rcases y with _ | (a₂ | b₂ | c₂) <;>
      first | exact h | exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases x with _ | (a | b | c)
    · exact h
    · exact (pathGraph i).loopless.irrefl a h
    · exact (pathGraph j).loopless.irrefl b h
    · exact (pathGraph k).loopless.irrefl c h⟩

/-- Definitional expansion of `(subdividedThreeStar i j k).Adj`. -/
lemma subdividedThreeStar_def (i j k : ℕ) :
    (subdividedThreeStar i j k).Adj = fun x y ↦
      match x, y with
      | none, some (.inl a) => a.1 = 0
      | some (.inl a), none => a.1 = 0
      | none, some (.inr (.inl b)) => b.1 = 0
      | some (.inr (.inl b)), none => b.1 = 0
      | none, some (.inr (.inr c)) => c.1 = 0
      | some (.inr (.inr c)), none => c.1 = 0
      | some (.inl a₁), some (.inl a₂) => (pathGraph i).Adj a₁ a₂
      | some (.inr (.inl b₁)), some (.inr (.inl b₂)) => (pathGraph j).Adj b₁ b₂
      | some (.inr (.inr c₁)), some (.inr (.inr c₂)) => (pathGraph k).Adj c₁ c₂
      | _, _ => False := by
  ext x y
  rcases x with _ | (a₁ | b₁ | c₁) <;> rcases y with _ | (a₂ | b₂ | c₂) <;> rfl

theorem not_subdividedThreeStar_adj_none_none (i j k : ℕ) :
    ¬ (subdividedThreeStar i j k).Adj none none := id

@[simp, grind =] theorem subdividedThreeStar_adj_none_some_inl {i j k : ℕ} (a : Fin i) :
    (subdividedThreeStar i j k).Adj none (some (.inl a)) ↔ a.1 = 0 := Iff.rfl

@[simp, grind =] theorem subdividedThreeStar_adj_some_inl_none {i j k : ℕ} (a : Fin i) :
    (subdividedThreeStar i j k).Adj (some (.inl a)) none ↔ a.1 = 0 := Iff.rfl

@[simp, grind =] theorem subdividedThreeStar_adj_none_some_inr_inl {i j k : ℕ} (b : Fin j) :
    (subdividedThreeStar i j k).Adj none (some (.inr (.inl b))) ↔ b.1 = 0 := Iff.rfl

@[simp, grind =] theorem subdividedThreeStar_adj_some_inr_inl_none {i j k : ℕ} (b : Fin j) :
    (subdividedThreeStar i j k).Adj (some (.inr (.inl b))) none ↔ b.1 = 0 := Iff.rfl

@[simp, grind =] theorem subdividedThreeStar_adj_none_some_inr_inr {i j k : ℕ} (c : Fin k) :
    (subdividedThreeStar i j k).Adj none (some (.inr (.inr c))) ↔ c.1 = 0 := Iff.rfl

@[simp, grind =] theorem subdividedThreeStar_adj_some_inr_inr_none {i j k : ℕ} (c : Fin k) :
    (subdividedThreeStar i j k).Adj (some (.inr (.inr c))) none ↔ c.1 = 0 := Iff.rfl

@[simp, grind =] theorem subdividedThreeStar_adj_some_inl_some_inl {i j k : ℕ} (a₁ a₂ : Fin i) :
    (subdividedThreeStar i j k).Adj (some (.inl a₁)) (some (.inl a₂)) ↔
      (pathGraph i).Adj a₁ a₂ := Iff.rfl

@[simp, grind =] theorem subdividedThreeStar_adj_some_inr_inl_some_inr_inl {i j k : ℕ}
    (b₁ b₂ : Fin j) :
    (subdividedThreeStar i j k).Adj (some (.inr (.inl b₁))) (some (.inr (.inl b₂))) ↔
      (pathGraph j).Adj b₁ b₂ := Iff.rfl

@[simp, grind =] theorem subdividedThreeStar_adj_some_inr_inr_some_inr_inr {i j k : ℕ}
    (c₁ c₂ : Fin k) :
    (subdividedThreeStar i j k).Adj (some (.inr (.inr c₁))) (some (.inr (.inr c₂))) ↔
      (pathGraph k).Adj c₁ c₂ := Iff.rfl

@[simp] theorem not_subdividedThreeStar_adj_some_inl_some_inr {i j k : ℕ} (a : Fin i)
    (x : Fin j ⊕ Fin k) :
    ¬ (subdividedThreeStar i j k).Adj (some (.inl a)) (some (.inr x)) := by
  rcases x with b | c <;> exact id

@[simp] theorem not_subdividedThreeStar_adj_some_inr_some_inl {i j k : ℕ} (x : Fin j ⊕ Fin k)
    (a : Fin i) :
    ¬ (subdividedThreeStar i j k).Adj (some (.inr x)) (some (.inl a)) := by
  rcases x with b | c <;> exact id

@[simp] theorem not_subdividedThreeStar_adj_some_inr_inl_some_inr_inr {i j k : ℕ} (b : Fin j)
    (c : Fin k) :
    ¬ (subdividedThreeStar i j k).Adj (some (.inr (.inl b))) (some (.inr (.inr c))) := id

@[simp] theorem not_subdividedThreeStar_adj_some_inr_inr_some_inr_inl {i j k : ℕ} (c : Fin k)
    (b : Fin j) :
    ¬ (subdividedThreeStar i j k).Adj (some (.inr (.inr c))) (some (.inr (.inl b))) := id

/-- Decidable adjacency on `SimpleGraph.subdividedThreeStar i j k`. -/
instance instDecidableRelSubdividedThreeStarAdj (i j k : ℕ) :
    DecidableRel (subdividedThreeStar i j k).Adj
  | none, none => decidable_of_iff False ⟨False.elim, not_subdividedThreeStar_adj_none_none i j k⟩
  | none, some (.inl a) =>
      decidable_of_iff (a.1 = 0) (subdividedThreeStar_adj_none_some_inl a).symm
  | none, some (.inr (.inl b)) =>
      decidable_of_iff (b.1 = 0) (subdividedThreeStar_adj_none_some_inr_inl b).symm
  | none, some (.inr (.inr c)) =>
      decidable_of_iff (c.1 = 0) (subdividedThreeStar_adj_none_some_inr_inr c).symm
  | some (.inl a), none =>
      decidable_of_iff (a.1 = 0) (subdividedThreeStar_adj_some_inl_none a).symm
  | some (.inr (.inl b)), none =>
      decidable_of_iff (b.1 = 0) (subdividedThreeStar_adj_some_inr_inl_none b).symm
  | some (.inr (.inr c)), none =>
      decidable_of_iff (c.1 = 0) (subdividedThreeStar_adj_some_inr_inr_none c).symm
  | some (.inl a₁), some (.inl a₂) =>
      decidable_of_iff (a₁.1 + 1 = a₂.1 ∨ a₂.1 + 1 = a₁.1)
        ((subdividedThreeStar_adj_some_inl_some_inl a₁ a₂).trans pathGraph_adj).symm
  | some (.inl a), some (.inr x) =>
      decidable_of_iff False ⟨False.elim, not_subdividedThreeStar_adj_some_inl_some_inr a x⟩
  | some (.inr x), some (.inl a) =>
      decidable_of_iff False ⟨False.elim, not_subdividedThreeStar_adj_some_inr_some_inl x a⟩
  | some (.inr (.inl b₁)), some (.inr (.inl b₂)) =>
      decidable_of_iff (b₁.1 + 1 = b₂.1 ∨ b₂.1 + 1 = b₁.1)
        ((subdividedThreeStar_adj_some_inr_inl_some_inr_inl b₁ b₂).trans pathGraph_adj).symm
  | some (.inr (.inl b)), some (.inr (.inr c)) =>
      decidable_of_iff False
        ⟨False.elim, not_subdividedThreeStar_adj_some_inr_inl_some_inr_inr b c⟩
  | some (.inr (.inr c)), some (.inr (.inl b)) =>
      decidable_of_iff False
        ⟨False.elim, not_subdividedThreeStar_adj_some_inr_inr_some_inr_inl c b⟩
  | some (.inr (.inr c₁)), some (.inr (.inr c₂)) =>
      decidable_of_iff (c₁.1 + 1 = c₂.1 ∨ c₂.1 + 1 = c₁.1)
        ((subdividedThreeStar_adj_some_inr_inr_some_inr_inr c₁ c₂).trans pathGraph_adj).symm

/-- Canonical induced embedding `pathGraph m ↪g pathGraph n` for `m ≤ n`. -/
def pathGraphEmbeddingOfLe {m n : ℕ} (h : m ≤ n) : pathGraph m ↪g pathGraph n where
  toEmbedding := Fin.castLEEmb h
  map_rel_iff' := by simp [pathGraph_adj]

/-- Canonical induced embedding `subdividedThreeStar i j k ↪g subdividedThreeStar i' j' k'` for
`i ≤ i'`, `j ≤ j'`, and `k ≤ k'`. -/
def subdividedThreeStarEmbeddingOfLe {i i' j j' k k' : ℕ} (hi : i ≤ i') (hj : j ≤ j')
    (hk : k ≤ k') : subdividedThreeStar i j k ↪g subdividedThreeStar i' j' k' where
  toEmbedding := Function.Embedding.optionMap
    (Function.Embedding.sumMap (Fin.castLEEmb hi)
      (Function.Embedding.sumMap (Fin.castLEEmb hj) (Fin.castLEEmb hk)))
  map_rel_iff' {x y} := by
    rcases x with _ | (a₁ | b₁ | c₁) <;> rcases y with _ | (a₂ | b₂ | c₂) <;>
      simp [pathGraph_adj]

private def threeStarDepth {i j k : ℕ} : Option (Fin i ⊕ Fin j ⊕ Fin k) → ℕ
  | none => 0 | some (.inl a) => a.1 + 1 | some (.inr (.inl b)) => b.1 + 1
  | some (.inr (.inr c)) => c.1 + 1

private def threeStarParent {i j k : ℕ} :
    Fin i ⊕ Fin j ⊕ Fin k → Option (Fin i ⊕ Fin j ⊕ Fin k)
  | .inl a => if h : a.1 = 0 then none else some (.inl ⟨a.1 - 1, by omega⟩)
  | .inr (.inl b) => if h : b.1 = 0 then none else some (.inr (.inl ⟨b.1 - 1, by omega⟩))
  | .inr (.inr c) => if h : c.1 = 0 then none else some (.inr (.inr ⟨c.1 - 1, by omega⟩))

private lemma threeStarParent_adj {i j k : ℕ} (v : Fin i ⊕ Fin j ⊕ Fin k) :
    (subdividedThreeStar i j k).Adj (threeStarParent v) (some v) := by
  rcases v with a | b | c <;> dsimp [threeStarParent] <;> split_ifs with h
  · exact h
  · rw [subdividedThreeStar_adj_some_inl_some_inl, pathGraph_adj]; dsimp; omega
  · exact h
  · rw [subdividedThreeStar_adj_some_inr_inl_some_inr_inl, pathGraph_adj]; dsimp; omega
  · exact h
  · rw [subdividedThreeStar_adj_some_inr_inr_some_inr_inr, pathGraph_adj]; dsimp; omega

private lemma threeStarDepth_parent {i j k : ℕ} (v : Fin i ⊕ Fin j ⊕ Fin k) :
    threeStarDepth (threeStarParent v) + 1 = threeStarDepth (some v) := by
  rcases v with a | b | c <;> dsimp [threeStarParent, threeStarDepth] <;>
    split_ifs with h <;> dsimp [threeStarDepth] <;> omega

private lemma threeStar_adj_imp_parent {i j k : ℕ} {x y : Option (Fin i ⊕ Fin j ⊕ Fin k)}
    (h : (subdividedThreeStar i j k).Adj x y) :
    (∃ v, y = some v ∧ x = threeStarParent v) ∨ (∃ v, x = some v ∧ y = threeStarParent v) := by
  rcases x with _ | (a₁ | b₁ | c₁) <;> rcases y with _ | (a₂ | b₂ | c₂)
  · cases h
  · simp only [subdividedThreeStar_adj_none_some_inl] at h
    exact Or.inl ⟨.inl a₂, rfl, by simp [threeStarParent, h]⟩
  · simp only [subdividedThreeStar_adj_none_some_inr_inl] at h
    exact Or.inl ⟨.inr (.inl b₂), rfl, by simp [threeStarParent, h]⟩
  · simp only [subdividedThreeStar_adj_none_some_inr_inr] at h
    exact Or.inl ⟨.inr (.inr c₂), rfl, by simp [threeStarParent, h]⟩
  · simp only [subdividedThreeStar_adj_some_inl_none] at h
    exact Or.inr ⟨.inl a₁, rfl, by simp [threeStarParent, h]⟩
  · rcases pathGraph_adj.mp h with h1 | h2
    · have hne : a₂.1 ≠ 0 := by omega
      exact Or.inl ⟨.inl a₂, rfl, by
        simp only [threeStarParent, hne, ↓reduceDIte, Option.some.injEq, Sum.inl.injEq]
        exact Fin.ext (by dsimp; omega)⟩
    · have hne : a₁.1 ≠ 0 := by omega
      exact Or.inr ⟨.inl a₁, rfl, by
        simp only [threeStarParent, hne, ↓reduceDIte, Option.some.injEq, Sum.inl.injEq]
        exact Fin.ext (by dsimp; omega)⟩
  · cases h
  · cases h
  · simp only [subdividedThreeStar_adj_some_inr_inl_none] at h
    exact Or.inr ⟨.inr (.inl b₁), rfl, by simp [threeStarParent, h]⟩
  · cases h
  · rcases pathGraph_adj.mp h with h1 | h2
    · have hne : b₂.1 ≠ 0 := by omega
      exact Or.inl ⟨.inr (.inl b₂), rfl, by
        simp only [threeStarParent, hne, ↓reduceDIte, Option.some.injEq, Sum.inr.injEq,
          Sum.inl.injEq]
        exact Fin.ext (by dsimp; omega)⟩
    · have hne : b₁.1 ≠ 0 := by omega
      exact Or.inr ⟨.inr (.inl b₁), rfl, by
        simp only [threeStarParent, hne, ↓reduceDIte, Option.some.injEq, Sum.inr.injEq,
          Sum.inl.injEq]
        exact Fin.ext (by dsimp; omega)⟩
  · cases h
  · simp only [subdividedThreeStar_adj_some_inr_inr_none] at h
    exact Or.inr ⟨.inr (.inr c₁), rfl, by simp [threeStarParent, h]⟩
  · cases h
  · cases h
  · rcases pathGraph_adj.mp h with h1 | h2
    · have hne : c₂.1 ≠ 0 := by omega
      exact Or.inl ⟨.inr (.inr c₂), rfl, by
        simp only [threeStarParent, hne, ↓reduceDIte, Option.some.injEq, Sum.inr.injEq]
        exact Fin.ext (by dsimp; omega)⟩
    · have hne : c₁.1 ≠ 0 := by omega
      exact Or.inr ⟨.inr (.inr c₁), rfl, by
        simp only [threeStarParent, hne, ↓reduceDIte, Option.some.injEq, Sum.inr.injEq]
        exact Fin.ext (by dsimp; omega)⟩

private lemma reachable_none_subdividedThreeStar (i j k : ℕ) :
    ∀ x : Option (Fin i ⊕ Fin j ⊕ Fin k), (subdividedThreeStar i j k).Reachable none x := by
  have harm1 : ∀ (m : ℕ) (hm : m < i),
      (subdividedThreeStar i j k).Reachable none (some (.inl ⟨m, hm⟩)) := by
    intro m; induction m with
    | zero => intro hm; exact Adj.reachable (by simp)
    | succ m ih => intro hm; exact (ih (by omega)).trans (Adj.reachable (by simp [pathGraph_adj]))
  have harm2 : ∀ (m : ℕ) (hm : m < j),
      (subdividedThreeStar i j k).Reachable none (some (.inr (.inl ⟨m, hm⟩))) := by
    intro m; induction m with
    | zero => intro hm; exact Adj.reachable (by simp)
    | succ m ih => intro hm; exact (ih (by omega)).trans (Adj.reachable (by simp [pathGraph_adj]))
  have harm3 : ∀ (m : ℕ) (hm : m < k),
      (subdividedThreeStar i j k).Reachable none (some (.inr (.inr ⟨m, hm⟩))) := by
    intro m; induction m with
    | zero => intro hm; exact Adj.reachable (by simp)
    | succ m ih => intro hm; exact (ih (by omega)).trans (Adj.reachable (by simp [pathGraph_adj]))
  rintro (_ | (⟨a, ha⟩ | ⟨b, hb⟩ | ⟨c, hc⟩))
  · exact Reachable.refl none
  · exact harm1 a ha
  · exact harm2 b hb
  · exact harm3 c hc

/-- Every three-arm subdivided star `subdividedThreeStar i j k` is a tree. -/
theorem isTree_subdividedThreeStar (i j k : ℕ) : (subdividedThreeStar i j k).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun x y ↦ (reachable_none_subdividedThreeStar i j k x).symm.trans
    (reachable_none_subdividedThreeStar i j k y)⟩, ?_⟩
  let φ : Fin i ⊕ Fin j ⊕ Fin k → (subdividedThreeStar i j k).edgeSet :=
    fun v ↦ ⟨s(threeStarParent v, some v), threeStarParent_adj v⟩
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun v₁ v₂ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact Option.some.inj h2
      · have hd1 := threeStarDepth_parent v₁; have hd2 := threeStarDepth_parent v₂
        rw [h1, h2] at hd1; omega
    · refine Sym2.ind (fun x y he ↦ ?_) e he
      rcases threeStar_adj_imp_parent he with ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩
      · exact ⟨v, rfl⟩
      · exact ⟨v, Subtype.ext Sym2.eq_swap⟩
  rw [(Nat.card_congr (Equiv.ofBijective φ hφ_bij)).symm]
  simp only [Nat.card_eq_fintype_card, Fintype.card_option]

/-- Every three-arm subdivided star `subdividedThreeStar i j k` is acyclic. -/
theorem isAcyclic_subdividedThreeStar (i j k : ℕ) : (subdividedThreeStar i j k).IsAcyclic :=
  (isTree_subdividedThreeStar i j k).isAcyclic

/-- Every three-arm subdivided star `subdividedThreeStar i j k` is bipartite. -/
theorem isBipartite_subdividedThreeStar (i j k : ℕ) : (subdividedThreeStar i j k).IsBipartite :=
  (isTree_subdividedThreeStar i j k).isBipartite

end SubdividedThreeStar

/-! ### 2. Maximal Factorial Monogenic Bipartite Classes -/

section MaximalFactorialBipartiteClasses

private lemma subdividedThreeStar_123_eq_of_adj_iff (x y : Option (Fin 1 ⊕ Fin 2 ⊕ Fin 3))
    (h : ∀ z, (subdividedThreeStar 1 2 3).Adj x z ↔ (subdividedThreeStar 1 2 3).Adj y z) :
    x = y := by
  revert x y h
  decide

private lemma not_hasSkewStar_of_isInducedSubgraphFree_subdividedThreeStar {V : Type*}
    {G : SimpleGraph V} (hfree : G.IsInducedSubgraphFree (subdividedThreeStar 1 2 3)) :
    ¬ G.HasSkewStar := by
  intro hskew
  rw [hasSkewStar_def] at hskew
  obtain ⟨r, a₁, b₁, b₂, c₁, c₂, c₃,
    hra₁, hrb₁, hrc₁, hb₂b₁, hc₂c₁, hc₂c₃,
    hnrb₂, hnrc₂, hnrc₃, hna₁b₁, hna₁b₂, hna₁c₁, hna₁c₂, hna₁c₃,
    hnb₁c₁, hnb₁c₂, hnb₁c₃, hnb₂c₁, hnb₂c₂, hnb₂c₃, hnc₁c₃⟩ := hskew
  let f : Option (Fin 1 ⊕ Fin 2 ⊕ Fin 3) → V
    | none => r
    | some (.inl ⟨0, _⟩) => a₁
    | some (.inr (.inl ⟨0, _⟩)) => b₁
    | some (.inr (.inl ⟨1, _⟩)) => b₂
    | some (.inr (.inr ⟨0, _⟩)) => c₁
    | some (.inr (.inr ⟨1, _⟩)) => c₂
    | some (.inr (.inr ⟨2, _⟩)) => c₃
  have hfin : ∀ x : Option (Fin 1 ⊕ Fin 2 ⊕ Fin 3),
      x = none ∨ x = some (.inl 0) ∨ x = some (.inr (.inl 0)) ∨ x = some (.inr (.inl 1)) ∨
        x = some (.inr (.inr 0)) ∨ x = some (.inr (.inr 1)) ∨ x = some (.inr (.inr 2)) := by
    decide
  have hmap : ∀ {x y : Option (Fin 1 ⊕ Fin 2 ⊕ Fin 3)},
      G.Adj (f x) (f y) ↔ (subdividedThreeStar 1 2 3).Adj x y := by
    intro x y
    rcases hfin x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hfin y with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [f] <;>
      first
        | exact iff_of_true (by assumption) (by decide)
        | exact iff_of_true (by symm; assumption) (by decide)
        | exact iff_of_false (G.loopless.irrefl _) (by decide)
        | exact iff_of_false (by assumption) (by decide)
        | exact iff_of_false (mt G.adj_symm (by assumption)) (by decide)
  have hfinj : Function.Injective f := fun x y hxy ↦
    subdividedThreeStar_123_eq_of_adj_iff x y fun z ↦ by rw [← hmap, ← hmap, hxy]
  rw [isInducedSubgraphFree_iff] at hfree
  exact hfree.false ⟨⟨f, hfinj⟩, hmap⟩

/-- The hereditary class of bipartite graphs excluding the skew star $S_{1,2,3}$
(`subdividedThreeStar 1 2 3`) as an induced subgraph has at most factorial speed of growth
(Lozin, *Discrete Mathematics* 257 (2002), 83–100; Allen, *Journal of Graph Theory* 60 (2009),
219–241, Theorem 2). -/
theorem hasAtMostFactorialSpeed_skewStarFreeBipartite :
    HasAtMostFactorialSpeed
      (fun ⦃_⦄ G ↦ G.IsBipartite ∧ G.IsInducedSubgraphFree (subdividedThreeStar 1 2 3)) :=
  hasAtMostFactorialSpeed_skewStarFree.mono fun _ _ h ↦
    ⟨h.1, not_hasSkewStar_of_isInducedSubgraphFree_subdividedThreeStar h.2⟩

/-- The hereditary class of $P_7$-free (`pathGraph 7`-free) bipartite graphs has at most
factorial speed of growth (Lozin and Zamaraev, *European Journal of Combinatorics* 65 (2017),
143–153, Theorem 1). -/
theorem hasAtMostFactorialSpeed_p7FreeBipartite :
    HasAtMostFactorialSpeed
      (fun ⦃_⦄ G ↦ G.IsBipartite ∧ G.IsInducedSubgraphFree (pathGraph 7)) := by
  refine PaperLib.SimpleGraph.hasAtMostFactorialSpeed_of_prime_deg_or_codeg_le_one
    ((isHereditaryGraphClass_def _).mpr
      ⟨fun _ _ _ _ e h ↦ ⟨h.1.of_hom e.symm.toHom, (e.isInducedSubgraphFree_iff_left _).mp h.2⟩,
       fun _ _ s h ↦ ⟨h.1.of_hom (Embedding.induce s).toHom, h.2.induce s⟩⟩)
    (fun _ _ h ↦ h.1) ?_
  intro V _ G A B hbip huniv hX hcard
  by_cases hmod : ∃ U : Set V, U ≠ Set.univ ∧ G.IsBipartiteBiModule A B U ∧
      (2 ≤ (A ∩ U).ncard ∨ 2 ≤ (B ∩ U).ncard)
  · exact Or.inl hmod
  · right
    have hprime : PaperLib.SimpleGraph.IsBipartitePrime G A B :=
      (PaperLib.SimpleGraph.isBipartitePrime_iff_ncard (Set.toFinite A) (Set.toFinite B)).mpr
        fun U hUne hUmod ↦ by
      by_contra hnot
      have hge : 2 ≤ (A ∩ U).ncard ∨ 2 ≤ (B ∩ U).ncard := by omega
      exact hmod ⟨U, hUne, hUmod, hge⟩
    exact PaperLib.SimpleGraph.exists_deg_le_one_or_codeg_le_one_of_prime_p7Free
      hbip huniv hX.2 hprime hcard

/-- For any graph `H` contained as an induced subgraph in `subdividedThreeStar 1 2 3`, the
hereditary class of `H`-free bipartite graphs has at most factorial speed. -/
theorem hasAtMostFactorialSpeed_of_bipartite_isIndContained_skewStar {W : Type*}
    {H : SimpleGraph W} (hH : H ⊴ subdividedThreeStar 1 2 3) :
    HasAtMostFactorialSpeed (fun ⦃_⦄ G ↦ G.IsBipartite ∧ G.IsInducedSubgraphFree H) :=
  hasAtMostFactorialSpeed_skewStarFreeBipartite.mono fun _ _ h ↦ ⟨h.1, h.2.mono_right hH⟩

/-- For any graph `H` contained as an induced subgraph in `pathGraph 7`, the hereditary class of
`H`-free bipartite graphs has at most factorial speed. -/
theorem hasAtMostFactorialSpeed_of_bipartite_isIndContained_pathSeven {W : Type*}
    {H : SimpleGraph W} (hH : H ⊴ pathGraph 7) :
    HasAtMostFactorialSpeed (fun ⦃_⦄ G ↦ G.IsBipartite ∧ G.IsInducedSubgraphFree H) :=
  hasAtMostFactorialSpeed_p7FreeBipartite.mono fun _ _ h ↦ ⟨h.1, h.2.mono_right hH⟩

end MaximalFactorialBipartiteClasses

/-! ### 3. High-Girth Dense Bipartite Graphs and Superfactorial Lower Bounds -/

section HighGirthDenseBipartite

private def balancedBipartiteEdgeFinset (m : ℕ) : Finset (Sym2 (Fin (2 * m))) :=
  ((Finset.univ.filter fun x : Fin (2 * m) ↦ x.1 < m) ×ˢ
    (Finset.univ.filter fun y : Fin (2 * m) ↦ m ≤ y.1)).image fun p ↦ s(p.1, p.2)

private lemma balancedBipartiteEdgeFinset_subset_top (m : ℕ) :
    balancedBipartiteEdgeFinset m ⊆ (⊤ : SimpleGraph (Fin (2 * m))).edgeFinset := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨⟨x, y⟩, hxy, rfl⟩
  have hx : x.1 < m := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).1).2
  have hy : m ≤ y.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).2).2
  have hne : x ≠ y := fun h ↦ by subst h; omega
  simp [hne]

private lemma card_balancedBipartiteEdgeFinset (m : ℕ) :
    #(balancedBipartiteEdgeFinset m) = m * m := by
  let L := Finset.univ.filter fun x : Fin (2 * m) ↦ x.1 < m
  let R := Finset.univ.filter fun y : Fin (2 * m) ↦ m ≤ y.1
  have hL : #L = m := by
    let embL : Fin m → Fin (2 * m) := fun i ↦ ⟨i.1, by omega⟩
    have hinjL : Function.Injective embL := fun _ _ h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp [embL] at this; exact this)
    have himg : Finset.univ.image embL = L := by
      ext x; simp only [L, embL, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.2, fun hx ↦ ⟨⟨x.1, hx⟩, Fin.ext rfl⟩⟩
    rw [← himg, Finset.card_image_of_injective Finset.univ hinjL, Finset.card_univ,
      Fintype.card_fin]
  have hR : #R = m := by
    let embR : Fin m → Fin (2 * m) := fun j ↦ ⟨m + j.1, by omega⟩
    have hinjR : Function.Injective embR := fun _ _ h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp [embR] at this; omega)
    have himg : Finset.univ.image embR = R := by
      ext y; simp only [R, embR, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ Nat.le_add_right m j.1,
        fun hy ↦ ⟨⟨y.1 - m, by omega⟩, Fin.ext (by dsimp; omega)⟩⟩
    rw [← himg, Finset.card_image_of_injective Finset.univ hinjR, Finset.card_univ,
      Fintype.card_fin]
  have hinj : Set.InjOn (fun p : Fin (2 * m) × Fin (2 * m) ↦ s(p.1, p.2))
      ((L ×ˢ R : Finset (Fin (2 * m) × Fin (2 * m))) : Set (Fin (2 * m) × Fin (2 * m))) := by
    intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hs
    rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    have hx₁ : x₁.1 < m := (Finset.mem_filter.mp h₁.1).2
    have hy₂ : m ≤ y₂.1 := (Finset.mem_filter.mp h₂.2).2
    rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp at h1 h2; subst h1 h2; rfl
    · dsimp at h1; subst h1; omega
  change #((L ×ˢ R).image fun p : Fin (2 * m) × Fin (2 * m) ↦ s(p.1, p.2)) = m * m
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, hL, hR]

private lemma sum_bernoulliWeight_card_inter_eq {α : Type*} [DecidableEq α] (p : ℝ)
    {E B : Finset α} (hBE : B ⊆ E) :
    ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * (#(A ∩ B) : ℝ) = (#B : ℝ) * p := by
  have hcard : ∀ A : Finset α,
      (#(A ∩ B) : ℝ) = ∑ e ∈ B, if ({e} : Finset α) ⊆ A then (1 : ℝ) else 0 := fun A ↦ by
    have hfilt : A ∩ B = B.filter (fun e ↦ ({e} : Finset α) ⊆ A) := by
      ext e; simp [Finset.singleton_subset_iff, and_comm]
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ e ∈ B,
      ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A *
        (if ({e} : Finset α) ⊆ A then (1 : ℝ) else 0) = p := fun e he ↦ by
    have hsub : ({e} : Finset α) ⊆ E := Finset.singleton_subset_iff.mpr (hBE he)
    have hite : ∀ A ∈ E.powerset,
        Finset.bernoulliWeight p E A * (if ({e} : Finset α) ⊆ A then (1 : ℝ) else 0) =
          if ({e} : Finset α) ⊆ A then Finset.bernoulliWeight p E A else 0 :=
      fun _ _ ↦ by split_ifs <;> simp
    rw [Finset.sum_congr rfl hite, ← Finset.sum_filter,
      Finset.sum_bernoulliWeight_filter_subset p hsub, Finset.card_singleton, pow_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

private noncomputable def shortCycleCopySum (n g : ℕ) (A : Finset (Sym2 (Fin n))) : ℕ :=
  ∑ r ∈ Finset.Ico 3 g, #{f : Fin r ↪ Fin n | (cycleGraph r).edgeFinset.image (Sym2.map f) ⊆ A}

private lemma edgeFinset_edgeSampleGraph_of_subset_top {n : ℕ} {A : Finset (Sym2 (Fin n))}
    (hA : A ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset) :
    (edgeSampleGraph A).edgeFinset = A := by
  ext e
  refine Sym2.ind (fun u v ↦ ?_) e
  simp only [mem_edgeFinset, mem_edgeSet, edgeSampleGraph_adj]
  refine ⟨fun h ↦ h.1, fun he ↦ ⟨he, ?_⟩⟩
  have htop := hA he
  rwa [mem_edgeFinset, mem_edgeSet, top_adj] at htop

/-- **Quantitative existence of high-girth dense balanced bipartite graphs.** For every `g ≥ 4`
and `k ≥ 4 * g`, with `m = k ^ (2 * g)` and `n = 2 * m`, there exists a simple graph `G` on
`Fin n` that is bipartite across `{x | x.1 < m}` and `{x | m ≤ x.1}`, has extended girth at least
`g`, and satisfies `k * n ≤ 16 * #G.edgeFinset`. -/
theorem exists_bipartite_egirth_ge_and_card_edgeFinset_ge {g k : ℕ} (hg : 4 ≤ g)
    (hk : 4 * g ≤ k) :
    let m := k ^ (2 * g)
    let n := 2 * m
    ∃ (G : SimpleGraph (Fin n)) (_ : Fintype G.edgeSet),
      G.IsBipartiteWith {x : Fin n | x.1 < m} {x : Fin n | m ≤ x.1} ∧
        (g : ℕ∞) ≤ G.egirth ∧ k * n ≤ 16 * #G.edgeFinset := by
  classical
  dsimp only
  let m : ℕ := k ^ (2 * g); let n : ℕ := 2 * m
  have hk_ge16 : 16 ≤ k := by omega
  have hm_pos : 1 ≤ m := Nat.pow_pos (by omega)
  have hk_lt_n : k < n := by
    have hk_le_m : k ≤ m :=
      (pow_one k).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ 2 * g))
    dsimp [n]; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let p : ℝ := (k : ℝ) / (n : ℝ)
  have hp₀ : 0 ≤ p := div_nonneg (Nat.cast_nonneg k) hn_pos.le
  have hp₁ : p ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hk_lt_n.le)
  have hnp : (n : ℝ) * p = (k : ℝ) := mul_div_cancel₀ (k : ℝ) hn_pos.ne'
  let E := (⊤ : SimpleGraph (Fin n)).edgeFinset; let Ebip := balancedBipartiteEdgeFinset m
  have hEbip_sub : Ebip ⊆ E := balancedBipartiteEdgeFinset_subset_top m
  have hexp_edges : ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * (#(A ∩ Ebip) : ℝ) =
      (k : ℝ) * (n : ℝ) / 4 := by
    rw [sum_bernoulliWeight_card_inter_eq p hEbip_sub, card_balancedBipartiteEdgeFinset]
    dsimp [p, n]
    have hm_cast_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    push_cast; field_simp [hm_cast_ne]; ring
  have hexp_cyc : ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * (shortCycleCopySum n g A : ℝ) <
      (k : ℝ) * (n : ℝ) / 8 := by
    have h1 : ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * (shortCycleCopySum n g A : ℝ) ≤
        ∑ r ∈ Finset.Ico 3 g, ((n : ℝ) * p) ^ r := by
      simpa only [shortCycleCopySum, Nat.cast_sum] using
        sum_bernoulliWeight_shortCycleCopies_le (n := n) (g := g) hp₀
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have h2 : ∑ r ∈ Finset.Ico 3 g, ((n : ℝ) * p) ^ r ≤ (g : ℝ) * (k : ℝ) ^ g := by
      rw [hnp]
      calc ∑ r ∈ Finset.Ico 3 g, (k : ℝ) ^ r
          ≤ ∑ _r ∈ Finset.Ico 3 g, (k : ℝ) ^ g :=
            Finset.sum_le_sum fun r hr ↦ pow_le_pow_right₀ hk1 (Finset.mem_Ico.mp hr).2.le
        _ = ((#(Finset.Ico 3 g) : ℕ) : ℝ) * (k : ℝ) ^ g := by simp
        _ ≤ (g : ℝ) * (k : ℝ) ^ g := by gcongr; rw [Nat.card_Ico]; omega
    have hnat_lt : 8 * (g * k ^ g) < k * n := by
      have hpow_lt : k ^ (g + 1) < k ^ (2 * g + 1) :=
        Nat.pow_lt_pow_right (by omega : 1 < k) (by omega : g + 1 < 2 * g + 1)
      have hkn : k * n = 2 * k ^ (2 * g + 1) := by dsimp [n, m]; rw [pow_succ']; ring
      calc 8 * (g * k ^ g) = 2 * (4 * g) * k ^ g := by ring
        _ ≤ 2 * k * k ^ g := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hk)
        _ = 2 * k ^ (g + 1) := by rw [pow_succ']; ring
        _ < 2 * k ^ (2 * g + 1) := Nat.mul_lt_mul_of_pos_left hpow_lt (by omega)
        _ = k * n := hkn.symm
    have hcast : (8 : ℝ) * ((g : ℝ) * (k : ℝ) ^ g) < (k : ℝ) * (n : ℝ) := by
      exact_mod_cast hnat_lt
    exact (h1.trans h2).trans_lt (by linarith)
  let φ : Finset (Sym2 (Fin n)) → ℝ := fun A ↦ (shortCycleCopySum n g A : ℝ) - (#(A ∩ Ebip) : ℝ)
  have hsum_φ : ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * φ A <
      - ((k : ℝ) * (n : ℝ) / 8) := by
    have hsplit : ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * φ A =
        (∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * (shortCycleCopySum n g A : ℝ)) -
          (∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * (#(A ∩ Ebip) : ℝ)) := by
      simp_rw [φ, mul_sub, Finset.sum_sub_distrib]
    rw [hsplit, hexp_edges]; linarith
  obtain ⟨A₀, _, hφA₀⟩ :=
    Finset.exists_mem_powerset_lt_of_sum_bernoulliWeight_lt hp₀ hp₁ E hsum_φ
  let S : Finset (Sym2 (Fin n)) :=
    (Finset.Ico 3 g).biUnion fun r ↦
      if hr : 3 ≤ r then
        ({emb : Fin r ↪ Fin n | (cycleGraph r).edgeFinset.image (Sym2.map emb) ⊆ A₀} :
          Finset (Fin r ↪ Fin n)).image fun emb ↦ s(emb ⟨0, by omega⟩, emb ⟨1, by omega⟩)
      else ∅
  have hS_card : #S ≤ shortCycleCopySum n g A₀ := by
    rw [shortCycleCopySum]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r hr ↦ ?_)
    have hr3 : 3 ≤ r := (Finset.mem_Ico.mp hr).1
    simp only [hr3, ↓reduceDIte]; exact Finset.card_image_le
  let A₁ : Finset (Sym2 (Fin n)) := (A₀ ∩ Ebip) \ S
  let G : SimpleGraph (Fin n) := edgeSampleGraph A₁
  have hA₁_sub_Ebip : A₁ ⊆ Ebip := Finset.sdiff_subset.trans Finset.inter_subset_right
  have hA₁_sub_E : A₁ ⊆ E := hA₁_sub_Ebip.trans hEbip_sub
  refine ⟨G, inferInstance, ?_, ?_, ?_⟩
  · refine ⟨Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_, fun u v hadj ↦ ?_⟩
    · change x.1 < m at hx₁; change m ≤ x.1 at hx₂; omega
    · have he : s(u, v) ∈ Ebip := hA₁_sub_Ebip (edgeSampleGraph_adj.mp hadj).1
      rcases Finset.mem_image.mp he with ⟨⟨x, y⟩, hxy, hs⟩
      have hx : x.1 < m := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).1).2
      have hy : m ≤ y.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).2).2
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · dsimp at h1 h2; subst h1 h2; exact Or.inl ⟨hx, hy⟩
      · dsimp at h1 h2; subst h1 h2; exact Or.inr ⟨hy, hx⟩
  · rw [le_egirth_iff_forall_free_cycleGraph]
    intro r hr3 hrg hcopy; rcases hcopy with ⟨c⟩
    have hadj01 : (cycleGraph r).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
      pathGraph_le_cycleGraph (pathGraph_adj.mpr (Or.inl rfl))
    have hmem_A₁ : s(c ⟨0, by omega⟩, c ⟨1, by omega⟩) ∈ A₁ :=
      (edgeSampleGraph_adj.mp (c.toHom.map_adj hadj01)).1
    have hsub_A₀ : (cycleGraph r).edgeFinset.image (Sym2.map c.toEmbedding) ⊆ A₀ := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, he₀, rfl⟩
      rw [mem_edgeFinset, mem_edgeSet] at he₀
      exact Finset.inter_subset_left
        (Finset.sdiff_subset (edgeSampleGraph_adj.mp (c.toHom.map_adj he₀)).1)
    have hmem_S : s(c ⟨0, by omega⟩, c ⟨1, by omega⟩) ∈ S := by
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_Ico.mpr ⟨hr3, hrg⟩, ?_⟩
      simp only [hr3, ↓reduceDIte]
      exact Finset.mem_image.mpr
        ⟨c.toEmbedding, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub_A₀⟩, rfl⟩
    exact (Finset.mem_sdiff.mp hmem_A₁).2 hmem_S
  · rw [edgeFinset_edgeSampleGraph_of_subset_top hA₁_sub_E]
    have hnat_bound : k * n + 8 * shortCycleCopySum n g A₀ < 8 * #(A₀ ∩ Ebip) := by
      have hreal : (k : ℝ) * (n : ℝ) + 8 * (shortCycleCopySum n g A₀ : ℝ) <
          8 * (#(A₀ ∩ Ebip) : ℝ) := by dsimp [φ] at hφA₀; linarith
      exact_mod_cast hreal
    have hsdiff : #(A₀ ∩ Ebip) ≤ #A₁ + #S := by
      have h := Finset.card_sdiff_add_card_inter (A₀ ∩ Ebip) S
      have hinter : #((A₀ ∩ Ebip) ∩ S) ≤ #S := Finset.card_le_card Finset.inter_subset_right
      dsimp [A₁]; omega
    change k * n ≤ 16 * #A₁; omega

private lemma sq_lt_two_pow_of_five_le : ∀ t : ℕ, 5 ≤ t → t * t < 2 ^ t := fun t ht ↦ by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    calc (k + 1) * (k + 1) < 2 * (k * k) := by nlinarith
      _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

private lemma exists_scale_pow_cn_lt_two_pow {C g : ℕ} (hC : 1 ≤ C) (hg : 4 ≤ g) :
    ∃ k : ℕ, 4 * g ≤ k ∧
      let m := k ^ (2 * g)
      let n := 2 * m
      1 ≤ n ∧ ∀ e : ℕ, k * n ≤ 16 * e → (C * n) ^ (C * n) < 2 ^ e := by
  let s : ℕ := 4 * C * g + 4 * C + 10; let t : ℕ := s + 4; let k : ℕ := 2 ^ t
  have hk_ge : 4 * g ≤ k :=
    (show 4 * g ≤ t by dsimp [t, s]; nlinarith).trans Nat.lt_two_pow_self.le
  refine ⟨k, hk_ge, ?_⟩
  dsimp only
  let m : ℕ := k ^ (2 * g); let n : ℕ := 2 * m
  have hm_eq : m = 2 ^ (2 * g * t) := by dsimp [m, k]; rw [← Nat.pow_mul, Nat.mul_comm]
  have hn_eq : n = 2 ^ (2 * g * t + 1) := by dsimp [n]; rw [hm_eq, Nat.pow_succ, Nat.mul_comm]
  have hn_pos : 1 ≤ n := by rw [hn_eq]; exact Nat.pow_pos (by omega)
  refine ⟨hn_pos, fun e he ↦ ?_⟩
  change k * n ≤ 16 * e at he
  have hk_split : k = 16 * 2 ^ s := by dsimp [k, t]; rw [Nat.add_comm s 4, Nat.pow_add]
  have he_low : 2 ^ s * n ≤ e := by rw [hk_split, Nat.mul_assoc] at he; omega
  have hbase : C * n ≤ 2 ^ (C + 2 * g * t + 1) := by
    rw [hn_eq]
    calc C * 2 ^ (2 * g * t + 1)
        ≤ 2 ^ C * 2 ^ (2 * g * t + 1) :=
          Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := C)).le
      _ = 2 ^ (C + (2 * g * t + 1)) := (Nat.pow_add 2 C (2 * g * t + 1)).symm
      _ = 2 ^ (C + 2 * g * t + 1) := by ring_nf
  have hsq : (C + 2 * g * t + 1) * C < s * s := by
    have h1 : C + 2 * g * t + 1 ≤ (2 * g + 3) * s := by dsimp [t, s]; nlinarith
    have h2 : (2 * g + 3) * C < s := by dsimp [s]; nlinarith
    calc (C + 2 * g * t + 1) * C
        ≤ ((2 * g + 3) * s) * C := Nat.mul_le_mul_right C h1
      _ = ((2 * g + 3) * C) * s := by ring
      _ < s * s := Nat.mul_lt_mul_of_pos_right h2 (by dsimp [s]; omega)
  have hcoef_lt : (C + 2 * g * t + 1) * C < 2 ^ s :=
    hsq.trans (sq_lt_two_pow_of_five_le s (by dsimp [s]; omega))
  have hexp_lt : (C + 2 * g * t + 1) * (C * n) < e := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right hcoef_lt hn_pos).trans_le he_low
  calc (C * n) ^ (C * n)
      ≤ (2 ^ (C + 2 * g * t + 1)) ^ (C * n) := Nat.pow_le_pow_left hbase _
    _ = 2 ^ ((C + 2 * g * t + 1) * (C * n)) := (Nat.pow_mul 2 _ _).symm
    _ < 2 ^ e := Nat.pow_lt_pow_right (by omega) hexp_lt

private lemma egirth_le_natCard_of_not_isAcyclic {U : Type*} [Finite U] {F : SimpleGraph U}
    (hF : ¬ F.IsAcyclic) : F.egirth ≤ (Nat.card U : ℕ∞) := by
  have := Fintype.ofFinite U; classical
  rw [IsAcyclic] at hF; push Not at hF; obtain ⟨u, w, hw⟩ := hF
  have hlen : w.length ≤ Nat.card U := by
    have hcard : #w.support.tail.toFinset ≤ #(Finset.univ : Finset U) :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [List.toFinset_card_of_nodup hw.support_nodup, List.length_tail, w.length_support,
      Nat.add_sub_cancel, Finset.card_univ, ← Nat.card_eq_fintype_card] at hcard
    exact hcard
  exact hw.egirth_le_length.trans (by exact_mod_cast hlen)

private lemma edgeSampleGraph_le_of_subset {V : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] {B : Finset (Sym2 V)} (hB : B ⊆ G.edgeFinset) :
    edgeSampleGraph B ≤ G := fun _ _ hadj ↦ by
  have hm := hB (edgeSampleGraph_adj.mp hadj).1; rwa [mem_edgeFinset, mem_edgeSet] at hm

/-- **Superfactorial lower bound for cyclic forbidden graphs in bipartite classes.** For every
finite graph `H` that is not acyclic, the hereditary class of `H`-free bipartite graphs does not
have at most factorial speed. -/
theorem not_hasAtMostFactorialSpeed_bipartiteFree_of_not_isAcyclic {W : Type*} [Finite W]
    {H : SimpleGraph W} (hH : ¬ H.IsAcyclic) :
    ¬ HasAtMostFactorialSpeed (fun ⦃_⦄ G ↦ G.IsBipartite ∧ G.IsInducedSubgraphFree H) := by
  let X : GraphClass := fun ⦃_⦄ G ↦ G.IsBipartite ∧ G.IsInducedSubgraphFree H
  rw [hasAtMostFactorialSpeed_iff_exists_nat_pow_bound]
  rintro ⟨C, hC, hbound⟩
  let g : ℕ := max (Nat.card W + 1) 4
  have hg4 : 4 ≤ g := le_max_right _ _
  have hW_lt_g : Nat.card W < g := Nat.lt_of_succ_le (le_max_left _ _)
  obtain ⟨k, hk, hn_pos, hpow_lt⟩ := exists_scale_pow_cn_lt_two_pow hC hg4
  let m : ℕ := k ^ (2 * g); let n : ℕ := 2 * m
  obtain ⟨G, _, hbip, heg, hedge⟩ := exists_bipartite_egirth_ge_and_card_edgeFinset_ge hg4 hk
  classical
  let f : {B // B ∈ G.edgeFinset.powerset} → labeledGraphsInClass X n := fun B ↦
    ⟨edgeSampleGraph B.1, by
      have hle : edgeSampleGraph B.1 ≤ G :=
        edgeSampleGraph_le_of_subset (Finset.mem_powerset.mp B.2)
      refine ⟨IsBipartiteWith.isBipartite ⟨hbip.1, fun _ _ hadj ↦ hbip.2 (hle hadj)⟩, ?_⟩
      rw [isInducedSubgraphFree_iff]; refine ⟨fun emb ↦ ?_⟩
      have hcont : H ⊑ G := ⟨⟨(Hom.ofLE hle).comp emb.toHom, emb.injective⟩⟩
      exact hW_lt_g.not_ge (Nat.cast_le.mp
        ((heg.trans hcont.egirth_le).trans (egirth_le_natCard_of_not_isAcyclic hH)))⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ hEq
    have hGeq : edgeSampleGraph B₁ = edgeSampleGraph B₂ := congrArg Subtype.val hEq
    apply Subtype.ext; dsimp only; ext e; refine Sym2.ind (fun u v ↦ ?_) e
    by_cases heG : s(u, v) ∈ G.edgeFinset
    · have hadjG : G.Adj u v := by rwa [mem_edgeFinset, mem_edgeSet] at heG
      have hne : u ≠ v := G.ne_of_adj hadjG
      have hiff : (edgeSampleGraph B₁).Adj u v ↔ (edgeSampleGraph B₂).Adj u v := by rw [hGeq]
      simp only [edgeSampleGraph_adj] at hiff
      exact ⟨fun h ↦ (hiff.mp ⟨h, hne⟩).1, fun h ↦ (hiff.mpr ⟨h, hne⟩).1⟩
    · exact iff_of_false (fun h1 ↦ heG (Finset.mem_powerset.mp hB₁ h1))
        (fun h2 ↦ heG (Finset.mem_powerset.mp hB₂ h2))
  have hspeed : 2 ^ #G.edgeFinset ≤ classSpeed X n := by
    rw [classSpeed_eq_natCard]
    have : Finite (labeledGraphsInClass X n) := (finite_labeledGraphsInClass X n).to_subtype
    have hcard_dom : Nat.card {B // B ∈ G.edgeFinset.powerset} = 2 ^ #G.edgeFinset := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset]
    exact hcard_dom ▸ Nat.card_le_card_of_injective f hf_inj
  exact not_lt_of_ge (hspeed.trans (hbound n hn_pos)) (hpow_lt #G.edgeFinset hedge)

private def bipComplSubgraph {V : Type*} (L R : Set V) (hLR : Disjoint L R)
    (K : SimpleGraph V) : SimpleGraph V where
  Adj x y := ((x ∈ L ∧ y ∈ R) ∨ (x ∈ R ∧ y ∈ L)) ∧ ¬ K.Adj x y
  symm := ⟨fun _ _ h ↦
    ⟨h.1.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩),
      fun hadj ↦ h.2 hadj.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases h.1 with ⟨hxL, hxR⟩ | ⟨hxR, hxL⟩ <;> exact Set.disjoint_left.mp hLR hxL hxR⟩

/-- **Superfactorial lower bound for co-cyclic forbidden graphs in bipartite classes.** For every
finite graph `H` such that for every bipartition `W = A ∪ B` of `H` (`H.IsBipartiteWith A B` and
`A ∪ B = Set.univ`) the bipartite complement `(BipartiteGraph.betweenParts H A B).compl` has a
cycle, the hereditary class of `H`-free bipartite graphs does not have at most factorial speed. -/
theorem not_hasAtMostFactorialSpeed_bipartiteFree_of_forall_bipartiteCompl_not_isAcyclic
    {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : ∀ A B : Set W, H.IsBipartiteWith A B → A ∪ B = Set.univ →
      ¬ (BipartiteGraph.betweenParts H A B).compl.toSimpleGraph.IsAcyclic) :
    ¬ HasAtMostFactorialSpeed (fun ⦃_⦄ G ↦ G.IsBipartite ∧ G.IsInducedSubgraphFree H) := by
  let X : GraphClass := fun ⦃_⦄ G ↦ G.IsBipartite ∧ G.IsInducedSubgraphFree H
  rw [hasAtMostFactorialSpeed_iff_exists_nat_pow_bound]
  rintro ⟨C, hC, hbound⟩
  let g : ℕ := max (Nat.card W + 1) 4
  have hg4 : 4 ≤ g := le_max_right _ _
  have hW_lt_g : Nat.card W < g := Nat.lt_of_succ_le (le_max_left _ _)
  obtain ⟨k, hk, hn_pos, hpow_lt⟩ := exists_scale_pow_cn_lt_two_pow hC hg4
  let m : ℕ := k ^ (2 * g); let n : ℕ := 2 * m
  let L : Set (Fin n) := {x : Fin n | x.1 < m}; let R : Set (Fin n) := {x : Fin n | m ≤ x.1}
  have hLR_disj : Disjoint L R := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    change x.1 < m at hx₁; change m ≤ x.1 at hx₂; omega
  have hLR_univ : L ∪ R = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]; change x.1 < m ∨ m ≤ x.1; omega
  obtain ⟨G, _, hbip, heg, hedge⟩ := exists_bipartite_egirth_ge_and_card_edgeFinset_ge hg4 hk
  classical
  let f : {B // B ∈ G.edgeFinset.powerset} → labeledGraphsInClass X n := fun B ↦
    ⟨bipComplSubgraph L R hLR_disj (edgeSampleGraph B.1), by
      have hle : edgeSampleGraph B.1 ≤ G :=
        edgeSampleGraph_le_of_subset (Finset.mem_powerset.mp B.2)
      refine ⟨IsBipartiteWith.isBipartite ⟨hLR_disj, fun _ _ hadj ↦ hadj.1⟩, ?_⟩
      rw [isInducedSubgraphFree_iff]; refine ⟨fun emb ↦ ?_⟩
      let Af : Set W := emb ⁻¹' L; let Bf : Set W := emb ⁻¹' R
      have hAfBf_disj : Disjoint Af Bf := hLR_disj.preimage emb
      have hAfBf_bip : H.IsBipartiteWith Af Bf :=
        ⟨hAfBf_disj, fun _ _ hadj ↦ (emb.map_rel_iff.mpr hadj).1⟩
      have hAfBf_univ : Af ∪ Bf = Set.univ := by
        rw [← Set.preimage_union, hLR_univ, Set.preimage_univ]
      have hnot_acyc := hH Af Bf hAfBf_bip hAfBf_univ
      let Hc := (BipartiteGraph.betweenParts H Af Bf).compl.toSimpleGraph
      let ψ : Af ⊕ Bf → Fin n := Sum.elim (fun a ↦ emb a.1) (fun b ↦ emb b.1)
      have hψ_inj : Function.Injective ψ := by
        rintro (a₁ | b₁) (a₂ | b₂) hEq <;> dsimp [ψ] at hEq
        · exact congrArg Sum.inl (Subtype.ext (emb.injective hEq))
        · exact False.elim (Set.disjoint_left.mp hLR_disj a₁.2 (hEq ▸ b₂.2))
        · exact False.elim (Set.disjoint_left.mp hLR_disj a₂.2 (hEq.symm ▸ b₁.2))
        · exact congrArg Sum.inr (Subtype.ext (emb.injective hEq))
      have hψ_hom : ∀ {z₁ z₂ : Af ⊕ Bf}, Hc.Adj z₁ z₂ → G.Adj (ψ z₁) (ψ z₂) := by
        rintro (a₁ | b₁) (a₂ | b₂) hadj
        · cases hadj
        · have hnotH : ¬ H.Adj a₁.1 b₂.1 := by simpa [Hc] using hadj
          have hnotK : ¬ (bipComplSubgraph L R hLR_disj (edgeSampleGraph B.1)).Adj
              (emb a₁.1) (emb b₂.1) := mt emb.map_rel_iff.mp hnotH
          exact hle (by by_contra hnotKB; exact hnotK ⟨Or.inl ⟨a₁.2, b₂.2⟩, hnotKB⟩)
        · have hnotH : ¬ H.Adj a₂.1 b₁.1 := by simpa [Hc] using hadj
          have hnotK : ¬ (bipComplSubgraph L R hLR_disj (edgeSampleGraph B.1)).Adj
              (emb b₁.1) (emb a₂.1) := mt emb.map_rel_iff.mp (fun h ↦ hnotH h.symm)
          exact hle (by by_contra hnotKB; exact hnotK ⟨Or.inr ⟨b₁.2, a₂.2⟩, hnotKB⟩)
        · cases hadj
      have hcont : Hc ⊑ G := ⟨⟨⟨ψ, hψ_hom⟩, hψ_inj⟩⟩
      have hcard_le : Nat.card (Af ⊕ Bf) ≤ Nat.card W := by
        refine Nat.card_le_card_of_injective (Sum.elim Subtype.val Subtype.val) ?_
        rintro (a₁ | b₁) (a₂ | b₂) hEq <;> dsimp at hEq
        · exact congrArg Sum.inl (Subtype.ext hEq)
        · exact False.elim (Set.disjoint_left.mp hAfBf_disj a₁.2 (hEq ▸ b₂.2))
        · exact False.elim (Set.disjoint_left.mp hAfBf_disj a₂.2 (hEq.symm ▸ b₁.2))
        · exact congrArg Sum.inr (Subtype.ext hEq)
      have hegHc : (g : ℕ∞) ≤ Hc.egirth := heg.trans hcont.egirth_le
      have hleHc : Hc.egirth ≤ (Nat.card W : ℕ∞) :=
        (egirth_le_natCard_of_not_isAcyclic hnot_acyc).trans (by exact_mod_cast hcard_le)
      exact hW_lt_g.not_ge (Nat.cast_le.mp (hegHc.trans hleHc))⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ hEq
    have hKeq : bipComplSubgraph L R hLR_disj (edgeSampleGraph B₁) =
        bipComplSubgraph L R hLR_disj (edgeSampleGraph B₂) := congrArg Subtype.val hEq
    apply Subtype.ext; dsimp only; ext e; refine Sym2.ind (fun u v ↦ ?_) e
    by_cases heG : s(u, v) ∈ G.edgeFinset
    · have hadjG : G.Adj u v := by rwa [mem_edgeFinset, mem_edgeSet] at heG
      have hne : u ≠ v := G.ne_of_adj hadjG
      have hcross : (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L) := hbip.2 hadjG
      have hiff : (bipComplSubgraph L R hLR_disj (edgeSampleGraph B₁)).Adj u v ↔
          (bipComplSubgraph L R hLR_disj (edgeSampleGraph B₂)).Adj u v := by rw [hKeq]
      simp only [bipComplSubgraph, hcross, true_and, not_iff_not, edgeSampleGraph_adj] at hiff
      exact ⟨fun h ↦ (hiff.mp ⟨h, hne⟩).1, fun h ↦ (hiff.mpr ⟨h, hne⟩).1⟩
    · exact iff_of_false (fun h1 ↦ heG (Finset.mem_powerset.mp hB₁ h1))
        (fun h2 ↦ heG (Finset.mem_powerset.mp hB₂ h2))
  have hspeed : 2 ^ #G.edgeFinset ≤ classSpeed X n := by
    rw [classSpeed_eq_natCard]
    have : Finite (labeledGraphsInClass X n) := (finite_labeledGraphsInClass X n).to_subtype
    have hcard_dom : Nat.card {B // B ∈ G.edgeFinset.powerset} = 2 ^ #G.edgeFinset := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset]
    exact hcard_dom ▸ Nat.card_le_card_of_injective f hf_inj
  exact not_lt_of_ge (hspeed.trans (hbound n hn_pos)) (hpow_lt #G.edgeFinset hedge)

/-- The hereditary class of $C_4$-free (`cycleGraph 4`-free) bipartite graphs does not have at
most factorial speed. -/
theorem not_hasAtMostFactorialSpeed_c4FreeBipartite :
    ¬ HasAtMostFactorialSpeed
      (fun ⦃_⦄ G ↦ G.IsBipartite ∧ G.IsInducedSubgraphFree (cycleGraph 4)) :=
  not_hasAtMostFactorialSpeed_bipartiteFree_of_not_isAcyclic
    (not_isAcyclic_cycleGraph (by decide))

end HighGirthDenseBipartite

/-! ### 4. Unconditional Base Cases and Non-Bipartite Sharpness -/

section BaseCasesAndSharpness

private lemma bool_color_walk_even {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool) :
    ∀ {u v : V} (w : G.Walk u v), Even w.length → c u = c v
  | _, _, .nil, _ => rfl
  | _, _, .cons _ .nil, ⟨k, hk⟩ => by simp at hk; omega
  | u, _, @Walk.cons _ _ _ x _ h₁ (@Walk.cons _ _ _ y _ h₂ w), heven => by
    have hlen : Even w.length := by
      simp only [Walk.length_cons] at heven; obtain ⟨k, hk⟩ := heven; exact ⟨k - 1, by omega⟩
    have hc₁ := c.valid h₁; have hc₂ := c.valid h₂
    have heq : c u = c y := by
      cases hcu : c u <;> cases hcx : c x <;> cases hcy : c y <;> simp_all
    exact heq.trans (bool_color_walk_even c w hlen)

private lemma adj_iff_reachable_and_color_ne_of_p4Free {V : Type*} {G : SimpleGraph V}
    (c : G.Coloring Bool) (hP4 : G.IsInducedSubgraphFree (pathGraph 4)) (u v : V) :
    G.Adj u v ↔ G.Reachable u v ∧ c u ≠ c v := by
  refine ⟨fun hadj ↦ ⟨hadj.reachable, c.valid hadj⟩, fun ⟨hreach, hcol⟩ ↦ ?_⟩
  classical
  by_contra hnot_adj
  have hex : ∃ n : ℕ, ∃ w : G.Walk u v, w.length = n := let ⟨w⟩ := hreach; ⟨w.length, w, rfl⟩
  let d := Nat.find hex
  obtain ⟨w, hw_len⟩ := Nat.find_spec hex; change w.length = d at hw_len
  have hmin : ∀ w' : G.Walk u v, d ≤ w'.length := fun w' ↦ Nat.find_min' hex ⟨w', rfl⟩
  have hd_ne0 : d ≠ 0 := fun hd0 ↦ by
    rcases Walk.eq_of_length_eq_zero (hw_len.trans hd0); exact hcol rfl
  have hd_ne1 : d ≠ 1 := fun hd1 ↦ by
    rcases w with _ | ⟨hadj, w'⟩
    · simp at hw_len; omega
    · simp only [Walk.length_cons] at hw_len
      rcases Walk.eq_of_length_eq_zero (show w'.length = 0 by omega); exact hnot_adj hadj
  have hd_ne2 : d ≠ 2 := fun hd2 ↦
    hcol (bool_color_walk_even c w (by rw [hw_len, hd2]; decide))
  have hd_ge3 : 3 ≤ d := by omega
  rcases w with _ | @⟨_, x₁, _, h01, w₁⟩; · simp at hw_len; omega
  rcases w₁ with _ | @⟨_, x₂, _, h12, w₂⟩; · simp at hw_len; omega
  rcases w₂ with _ | @⟨_, x₃, _, h23, w₃⟩; · simp at hw_len; omega
  have hw₃_len : d = w₃.length + 3 := by simpa [Walk.length_cons, Nat.add_assoc] using hw_len.symm
  have h02_ne : u ≠ x₂ := fun h ↦ by
    subst h; have := hmin (.cons h23 w₃); simp only [Walk.length_cons] at this; omega
  have h13_ne : x₁ ≠ x₃ := fun h ↦ by
    subst h; have := hmin (.cons h01 w₃); simp only [Walk.length_cons] at this; omega
  have h03_ne : u ≠ x₃ := fun h ↦ by subst h; have := hmin w₃; omega
  have h02_nadj : ¬ G.Adj u x₂ := fun hadj ↦ by
    have := hmin (.cons hadj (.cons h23 w₃)); simp only [Walk.length_cons] at this; omega
  have h13_nadj : ¬ G.Adj x₁ x₃ := fun hadj ↦ by
    have := hmin (.cons h01 (.cons hadj w₃)); simp only [Walk.length_cons] at this; omega
  have h03_nadj : ¬ G.Adj u x₃ := fun hadj ↦ by
    have := hmin (.cons hadj w₃); simp only [Walk.length_cons] at this; omega
  have h20_nadj : ¬ G.Adj x₂ u := fun h ↦ h02_nadj h.symm
  have h31_nadj : ¬ G.Adj x₃ x₁ := fun h ↦ h13_nadj h.symm
  have h30_nadj : ¬ G.Adj x₃ u := fun h ↦ h03_nadj h.symm
  let f : Fin 4 → V := fun i ↦
    if i.1 = 0 then u else if i.1 = 1 then x₁ else if i.1 = 2 then x₂ else x₃
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp [f] at hab ⊢
    · exact False.elim (G.ne_of_adj h01 hab)
    · exact False.elim (h02_ne hab)
    · exact False.elim (h03_ne hab)
    · exact False.elim (G.ne_of_adj h01 hab.symm)
    · exact False.elim (G.ne_of_adj h12 hab)
    · exact False.elim (h13_ne hab)
    · exact False.elim (h02_ne hab.symm)
    · exact False.elim (G.ne_of_adj h12 hab.symm)
    · exact False.elim (G.ne_of_adj h23 hab)
    · exact False.elim (h03_ne hab.symm)
    · exact False.elim (h13_ne hab.symm)
    · exact False.elim (G.ne_of_adj h23 hab.symm)
  have emb : pathGraph 4 ↪g G :=
    { toEmbedding := ⟨f, hf_inj⟩
      map_rel_iff' := fun {a b} ↦ by
        fin_cases a <;> fin_cases b <;>
          simp [f, pathGraph_adj, h01, h01.symm, h12, h12.symm, h23, h23.symm,
            h02_nadj, h20_nadj, h13_nadj, h31_nadj, h03_nadj, h30_nadj] }
  exact ((isInducedSubgraphFree_iff G (pathGraph 4)).mp hP4).elim emb

/-- **Unconditional base case ($P_4$-free bipartite graphs).** The hereditary class of $P_4$-free
(`pathGraph 4`-free) bipartite graphs has at most factorial speed under standard Lean axioms. -/
theorem hasAtMostFactorialSpeed_p4FreeBipartite :
    HasAtMostFactorialSpeed
      (fun ⦃_⦄ G ↦ G.IsBipartite ∧ G.IsInducedSubgraphFree (pathGraph 4)) := by
  let X : GraphClass := fun ⦃_⦄ G ↦ G.IsBipartite ∧ G.IsInducedSubgraphFree (pathGraph 4)
  refine hasAtMostFactorialSpeed_of_injective_encoding 2 1 fun n _ ↦ ?_
  classical
  let colorOf : ∀ G : labeledGraphsInClass X n, G.1.Coloring Bool := fun G ↦
    let c₂ : G.1.Coloring (Fin 2) := Classical.choice G.2.1
    Coloring.mk (fun v ↦ decide ((c₂ v).1 = 1)) fun {u v} hadj ↦ by
      have hne := c₂.valid hadj
      rcases cu : c₂ u with ⟨u0, hu0⟩; rcases cv : c₂ v with ⟨v0, hv0⟩
      rw [cu, cv] at hne
      have hne_val : u0 ≠ v0 := fun h ↦ hne (Fin.ext h)
      simp only [ne_eq, decide_eq_decide]; omega
  let repOf : ∀ (G : SimpleGraph (Fin n)), G.ConnectedComponent → Fin n :=
    fun _ K ↦ Classical.choose K.nonempty_supp
  let enc : labeledGraphsInClass X n → (Fin n → Fin n × Bool) := fun G v ↦
    (repOf G.1 (G.1.connectedComponentMk v), colorOf G v)
  have henc_inj : Function.Injective enc := fun G₁ G₂ hEq ↦ by
    apply Subtype.ext; ext u v
    have hu := congrFun hEq u; have hv := congrFun hEq v
    have hrep : (G₁.1.Reachable u v ↔ G₂.1.Reachable u v) := by
      have h1 : ∀ (G : SimpleGraph (Fin n)) (x y : Fin n),
          repOf G (G.connectedComponentMk x) = repOf G (G.connectedComponentMk y) ↔
            G.Reachable x y := fun G x y ↦ by
        refine ⟨fun hr ↦ ?_, fun hr ↦ congrArg (repOf G) (ConnectedComponent.eq.mpr hr)⟩
        have hx : repOf G (G.connectedComponentMk x) ∈ (G.connectedComponentMk x).supp :=
          Classical.choose_spec (G.connectedComponentMk x).nonempty_supp
        have hy : repOf G (G.connectedComponentMk y) ∈ (G.connectedComponentMk y).supp :=
          Classical.choose_spec (G.connectedComponentMk y).nonempty_supp
        rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hx hy
        exact hx.symm.trans (by rw [hr]; exact hy)
      rw [← h1 G₁.1 u v, ← h1 G₂.1 u v,
        show repOf G₁.1 (G₁.1.connectedComponentMk u) =
          repOf G₂.1 (G₂.1.connectedComponentMk u) from congrArg Prod.fst hu,
        show repOf G₁.1 (G₁.1.connectedComponentMk v) =
          repOf G₂.1 (G₂.1.connectedComponentMk v) from congrArg Prod.fst hv]
    have hcol : (colorOf G₁ u ≠ colorOf G₁ v ↔ colorOf G₂ u ≠ colorOf G₂ v) := by
      rw [show colorOf G₁ u = colorOf G₂ u from congrArg Prod.snd hu,
        show colorOf G₁ v = colorOf G₂ v from congrArg Prod.snd hv]
    rw [adj_iff_reachable_and_color_ne_of_p4Free (colorOf G₁) G₁.2.2,
      adj_iff_reachable_and_color_ne_of_p4Free (colorOf G₂) G₂.2.2, hrep, hcol]
  have hcard : Nat.card (Fin n → Fin n × Bool) ≤ (2 * n) ^ (1 * n) := by
    rw [Nat.card_fun, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool,
      Nat.mul_comm n 2, Nat.one_mul]
  exact ⟨Fin n → Fin n × Bool, inferInstance, enc, henc_inj, hcard⟩

/-- **Unconditional base case ($2K_2$-free bipartite / chain graphs).** The hereditary class of
`twoK2Graph`-free bipartite graphs has at most factorial speed under standard Lean axioms. -/
theorem hasAtMostFactorialSpeed_twoK2FreeBipartite :
    HasAtMostFactorialSpeed
      (fun ⦃_⦄ G ↦ G.IsBipartite ∧ G.IsInducedSubgraphFree twoK2Graph) :=
  admitsImplicitRepresentation_chainGraphClass.hasAtMostFactorialSpeed.mono fun _ G hG ↦
    isChainGraph_iff_isBipartite_and_isEmpty_twoK2Graph.mpr
      ⟨hG.1, (isInducedSubgraphFree_iff G twoK2Graph).mp hG.2⟩

private def coBipMatrixGraph {k : ℕ} (M : Fin k → Fin k → Bool) : SimpleGraph (Fin (2 * k)) where
  Adj u v :=
    u ≠ v ∧ ((u.1 < k ∧ v.1 < k) ∨ (k ≤ u.1 ∧ k ≤ v.1) ∨
      (∃ (hu : u.1 < k) (hv : k ≤ v.1), M ⟨u.1, hu⟩ ⟨v.1 - k, by omega⟩ = true) ∨
      (∃ (hv : v.1 < k) (hu : k ≤ u.1), M ⟨v.1, hv⟩ ⟨u.1 - k, by omega⟩ = true))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h3 | h4
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr (Or.inr h3))
    · exact Or.inr (Or.inr (Or.inl h4))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma coBipMatrixGraph_adj_cross {k : ℕ} (M : Fin k → Fin k → Bool) (i j : Fin k) :
    (coBipMatrixGraph M).Adj ⟨i.1, by omega⟩ ⟨k + j.1, by omega⟩ ↔ M i j = true := by
  have hne : (⟨i.1, by omega⟩ : Fin (2 * k)) ≠ ⟨k + j.1, by omega⟩ :=
    fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  dsimp only [coBipMatrixGraph]; rw [and_iff_right hne]
  refine ⟨?_, fun h ↦ Or.inr (Or.inr (Or.inl ⟨i.2, Nat.le_add_right k j.1,
    by simpa [Nat.add_sub_cancel_left] using h⟩))⟩
  rintro (⟨_, hlt⟩ | ⟨hge, _⟩ | ⟨_, _, h⟩ | ⟨hlt, _, _⟩)
  · omega
  · omega
  · simpa [Nat.add_sub_cancel_left] using h
  · omega

private lemma not_three_indep_coBipMatrixGraph {k : ℕ} (M : Fin k → Fin k → Bool)
    (v : Fin 3 → Fin (2 * k)) (hinj : Function.Injective v) :
    ∃ a b : Fin 3, a ≠ b ∧ (coBipMatrixGraph M).Adj (v a) (v b) := by
  by_cases h01 : (v 0).1 < k ∧ (v 1).1 < k
  · exact ⟨0, 1, by decide, hinj.ne (by decide), Or.inl h01⟩
  by_cases h02 : (v 0).1 < k ∧ (v 2).1 < k
  · exact ⟨0, 2, by decide, hinj.ne (by decide), Or.inl h02⟩
  by_cases h12 : (v 1).1 < k ∧ (v 2).1 < k
  · exact ⟨1, 2, by decide, hinj.ne (by decide), Or.inl h12⟩
  by_cases h0 : (v 0).1 < k
  · exact ⟨1, 2, by decide, hinj.ne (by decide), Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
  · by_cases h1 : (v 1).1 < k
    · exact ⟨0, 2, by decide, hinj.ne (by decide), Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
    · exact ⟨0, 1, by decide, hinj.ne (by decide), Or.inr (Or.inl ⟨by omega, by omega⟩)⟩

private lemma not_hasAtMostFactorialSpeed_free_of_three_indep {W : Type*} {H : SimpleGraph W}
    (v : Fin 3 ↪ W) (hind : ∀ a b : Fin 3, a ≠ b → ¬ H.Adj (v a) (v b)) :
    ¬ HasAtMostFactorialSpeed (fun ⦃_⦄ G ↦ G.IsInducedSubgraphFree H) := by
  let X : GraphClass := fun ⦃_⦄ G ↦ G.IsInducedSubgraphFree H
  rw [hasAtMostFactorialSpeed_iff_exists_nat_pow_bound]
  rintro ⟨C, hC, hbound⟩
  let m : ℕ := 4 * C + 5
  let k : ℕ := 2 ^ m
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (by positivity)
  let f : (Fin k → Fin k → Bool) → labeledGraphsInClass X (2 * k) := fun M ↦
    ⟨coBipMatrixGraph M, by
      change (coBipMatrixGraph M).IsInducedSubgraphFree H
      rw [isInducedSubgraphFree_iff]
      refine ⟨fun emb ↦ ?_⟩
      obtain ⟨a, b, hab, hadj⟩ :=
        not_three_indep_coBipMatrixGraph M (fun i ↦ emb (v i)) (emb.injective.comp v.injective)
      exact hind a b hab (emb.map_rel_iff.mp hadj)⟩
  have hf_inj : Function.Injective f := fun M₁ M₂ hM ↦ funext fun i ↦ funext fun j ↦ by
    have hg : coBipMatrixGraph M₁ = coBipMatrixGraph M₂ := congrArg Subtype.val hM
    have hadj : (coBipMatrixGraph M₁).Adj ⟨i.1, by omega⟩ ⟨k + j.1, by omega⟩ ↔
        (coBipMatrixGraph M₂).Adj ⟨i.1, by omega⟩ ⟨k + j.1, by omega⟩ := by rw [hg]
    exact Bool.eq_iff_iff.mpr ((coBipMatrixGraph_adj_cross M₁ i j).symm.trans
      (hadj.trans (coBipMatrixGraph_adj_cross M₂ i j)))
  have hlow : 2 ^ (k * k) ≤ classSpeed X (2 * k) := by
    rw [classSpeed_eq_natCard]
    have : Finite (labeledGraphsInClass X (2 * k)) :=
      (finite_labeledGraphsInClass X (2 * k)).to_subtype
    simpa [Nat.card_fun, Nat.card_fin, Nat.pow_mul, Nat.mul_comm] using
      Nat.card_le_card_of_injective f hf_inj
  have hbase : C * (2 * k) ≤ 2 ^ (2 * C + m) :=
    (show C * (2 * k) = (2 * C) * 2 ^ m by ring).trans_le <|
      (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := 2 * C)).le).trans_eq
        (Nat.pow_add 2 (2 * C) m).symm
  have hexp_lt : (2 * C + m) * (C * (2 * k)) < k * k :=
    (show (2 * C + m) * (C * (2 * k)) = (2 * C + m) * (2 * C) * k by ring).trans_lt <|
      Nat.mul_lt_mul_of_pos_right
        (lt_trans (by dsimp [m]; nlinarith) (sq_lt_two_pow_of_five_le m (by omega))) hk_pos
  have hstrict : (C * (2 * k)) ^ (C * (2 * k)) < 2 ^ (k * k) :=
    (Nat.pow_le_pow_left hbase _).trans_lt <|
      (Nat.pow_mul 2 _ _).symm.trans_lt (Nat.pow_lt_pow_right (by omega) hexp_lt)
  exact not_lt_of_ge (hlow.trans (hbound (2 * k) (by omega))) hstrict

private def skewStarThreeIndep (i : Fin 3) : Option (Fin 1 ⊕ Fin 2 ⊕ Fin 3) :=
  if i.1 = 0 then some (.inl 0)
  else if i.1 = 1 then some (.inr (.inl 0))
  else some (.inr (.inr 0))

/-- **Hypothesis sharpness for $S_{1,2,3}$-free graphs.** Dropping `G.IsBipartite` from
`hasAtMostFactorialSpeed_skewStarFreeBipartite` fails: the unrestricted hereditary class of
`subdividedThreeStar 1 2 3`-free graphs does not have at most factorial speed. -/
theorem not_hasAtMostFactorialSpeed_skewStarFree :
    ¬ HasAtMostFactorialSpeed
      (fun ⦃_⦄ G ↦ G.IsInducedSubgraphFree (subdividedThreeStar 1 2 3)) := by
  let v : Fin 3 ↪ Option (Fin 1 ⊕ Fin 2 ⊕ Fin 3) :=
    ⟨skewStarThreeIndep, fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> dsimp [skewStarThreeIndep] at h ⊢ <;> nomatch h⟩
  refine not_hasAtMostFactorialSpeed_free_of_three_indep v fun a b hab ↦ ?_
  change ¬ (subdividedThreeStar 1 2 3).Adj (skewStarThreeIndep a) (skewStarThreeIndep b)
  fin_cases a <;> fin_cases b <;> dsimp [skewStarThreeIndep] <;> simp_all

private def pathSevenThreeIndep (i : Fin 3) : Fin 7 :=
  if i.1 = 0 then 0 else if i.1 = 1 then 2 else 4

/-- **Hypothesis sharpness for $P_7$-free graphs.** Dropping `G.IsBipartite` from
`hasAtMostFactorialSpeed_p7FreeBipartite` fails: the unrestricted hereditary class of
`pathGraph 7`-free graphs does not have at most factorial speed. -/
theorem not_hasAtMostFactorialSpeed_p7Free :
    ¬ HasAtMostFactorialSpeed (fun ⦃_⦄ G ↦ G.IsInducedSubgraphFree (pathGraph 7)) := by
  let v : Fin 3 ↪ Fin 7 :=
    ⟨pathSevenThreeIndep, fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> dsimp [pathSevenThreeIndep] at h ⊢ <;> nomatch h⟩
  refine not_hasAtMostFactorialSpeed_free_of_three_indep v fun a b hab ↦ ?_
  change ¬ (pathGraph 7).Adj (pathSevenThreeIndep a) (pathSevenThreeIndep b)
  fin_cases a <;> fin_cases b <;> dsimp [pathSevenThreeIndep] <;> simp_all [pathGraph_adj]

end BaseCasesAndSharpness

end SimpleGraph

end
