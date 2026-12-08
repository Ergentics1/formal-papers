module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.ErdosHajnal.KleitmanWinston
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Hard-Core Partition Functions, Disjoint Copies, and Complete Bipartite Evaluations

This module develops real hard-core evaluations of `SimpleGraph.independencePolynomial` and
`SimpleGraph.merrifieldSimmonsIndex`, multiplicativity on disjoint unions and Cartesian box
products `(⊥ : SimpleGraph (Fin t)) □ G`, and exact closed forms on `completeBipartiteGraph`.

## Main results

* `PaperLib.SimpleGraph.aeval_independencePolynomial_eq_sum_indepFinsets`,
  `PaperLib.SimpleGraph.aeval_zero_independencePolynomial`,
  `PaperLib.SimpleGraph.aeval_one_independencePolynomial`:
  real evaluation of `independencePolynomial` and positivity for $\lambda \ge 0$.
* `PaperLib.SimpleGraph.bot_boxProd_adj`, `PaperLib.SimpleGraph.independencePolynomial_sum`,
  `PaperLib.SimpleGraph.merrifieldSimmonsIndex_disjointSum`,
  `PaperLib.SimpleGraph.independencePolynomial_bot_boxProd`,
  `PaperLib.SimpleGraph.merrifieldSimmonsIndex_bot_boxProd`: multiplicativity over disjoint unions
  and `t`-copy box products `(⊥ : SimpleGraph (Fin t)) □ G`.
* `PaperLib.SimpleGraph.independencePolynomial_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.aeval_independencePolynomial_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.merrifieldSimmonsIndex_completeBipartiteGraph`: exact formulas
  $P(\lambda, K_{d,d}) = 2(1 + \lambda)^d - 1$ and $i(K_{d,d}) = 2^{d+1} - 1$.

## References

* J. Kahn, *An Entropy Approach to the Hard-Core Model on Bipartite Graphs*, Combinatorics,
  Probability and Computing (2001), `doi:10.1017/s0963548301004631`.
* D. Galvin and P. Tetali, *On weighted graph homomorphisms*, DIMACS Series in Discrete
  Mathematics and Theoretical Computer Science (2004), `doi:10.1090/dimacs/063/07`.
* Y. Zhao, *The Bipartite Swapping Trick on Graph Homomorphisms*, SIAM Journal on Discrete
  Mathematics (2011), `doi:10.1137/100800415`.
* Y. Zhao, *Extremal Regular Graphs: Independent Sets and Graph Homomorphisms*, American
  Mathematical Monthly (2017), `doi:10.4169/amer.math.monthly.124.9.827`.
* L. Lovász, *Large Networks and Graph Limits*, American Mathematical Society (2012),
  `doi:10.1090/coll/060`.
* B. Bollobás, *Modern Graph Theory*, Springer (1998), `doi:10.1007/978-1-4612-0619-4`.
-/

public section

open scoped BigOperators Polynomial

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section MerrifieldSimmonsAndHardCore

variable {V W : Type*}

/-- An edgeless graph on `V` has `2 ^ |V|` independent sets. -/
@[simp]
theorem merrifieldSimmonsIndex_bot [Fintype V] :
    (⊥ : SimpleGraph V).merrifieldSimmonsIndex = 2 ^ Fintype.card V := by
  classical
  rw [merrifieldSimmonsIndex_def]
  have heq : (⊥ : SimpleGraph V).indepFinsets = Finset.univ := by
    ext I
    simp [IsIndepSet, Set.Pairwise]
  rw [heq, Finset.card_univ, Fintype.card_finset]

/-- A complete graph on `V` has `|V| + 1` independent sets (the empty set and singletons). -/
@[simp]
theorem merrifieldSimmonsIndex_top [Fintype V] :
    (⊤ : SimpleGraph V).merrifieldSimmonsIndex = Fintype.card V + 1 := by
  classical
  rw [merrifieldSimmonsIndex_def]
  have hsub : (⊤ : SimpleGraph V).indepFinsets =
      insert ∅ ((Finset.univ : Finset V).image fun v : V ↦ ({v} : Finset V)) := by
    ext I
    simp only [mem_indepFinsets, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hI
      by_cases h0 : I = ∅
      · exact Or.inl h0
      · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr h0
        refine Or.inr ⟨v, ?_⟩
        ext w
        simp only [Finset.mem_singleton]
        exact ⟨fun h ↦ h ▸ hv, fun hw ↦ by_contra fun hne ↦ hI hw hv hne hne⟩
    · rintro (rfl | ⟨v, rfl⟩)
      · simp
      · simp [IsIndepSet]
  rw [hsub, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ, add_comm]

/-- The degree-`k` coefficient of `SimpleGraph.independencePolynomial` is
`(G.nIndepSetCount k : ℤ)`. -/
@[simp, grind =]
theorem coeff_independencePolynomial [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.independencePolynomial.coeff k = (G.nIndepSetCount k : ℤ) := by
  rw [G.independencePolynomial_eq_sum_indepSetCount, ← Polynomial.lcoeff_apply (R := ℤ), map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range (Fintype.card V + 1)) k]
  by_cases hk : k < Fintype.card V + 1
  · simp [hk]
  · simp only [Finset.mem_range, hk, ↓reduceIte]
    have hle := G.indepSetCount_le_choose k
    rw [Nat.choose_eq_zero_of_lt (by omega)] at hle
    have h0 : G.nIndepSetCount k = 0 := Nat.eq_zero_of_le_zero hle
    simp [h0]

/-- Subset-sum expansion $P(\lambda, G) = \sum_{I \in \mathcal{I}(G)} \lambda^{|I|}$ of
`Polynomial.aeval lam G.independencePolynomial` over `G.indepFinsets`. -/
theorem aeval_independencePolynomial_eq_sum_indepFinsets [Fintype V] (G : SimpleGraph V)
    (lam : ℝ) :
    Polynomial.aeval lam G.independencePolynomial = ∑ I ∈ G.indepFinsets, lam ^ I.card := by
  rw [independencePolynomial_def, map_sum]
  simp

/-- Size-stratified expansion $P(\lambda, G) = \sum_{k=0}^{|V|} i_k(G) \lambda^k$ of
`Polynomial.aeval lam G.independencePolynomial`. -/
theorem aeval_independencePolynomial_eq_sum_indepSetCount [Fintype V] (G : SimpleGraph V)
    (lam : ℝ) :
    Polynomial.aeval lam G.independencePolynomial =
      ∑ k ∈ Finset.range (Fintype.card V + 1), (G.nIndepSetCount k : ℝ) * lam ^ k := by
  rw [G.independencePolynomial_eq_sum_indepSetCount, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Computable powerset-filter expansion of `Polynomial.aeval lam G.independencePolynomial` on a
finite decidable graph. -/
theorem aeval_independencePolynomial_eq_sum_filter [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : ℝ) :
    Polynomial.aeval lam G.independencePolynomial =
      ∑ I ∈ ((Finset.univ : Finset V).powerset.filter fun I : Finset V ↦
        G.IsIndepSet (I : Set V)), lam ^ I.card := by
  rw [aeval_independencePolynomial_eq_sum_indepFinsets]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext I
  simp

/-- Evaluating `SimpleGraph.independencePolynomial` at `0 : ℝ` gives `1` (counting `∅`). -/
@[simp]
theorem aeval_zero_independencePolynomial [Fintype V] (G : SimpleGraph V) :
    Polynomial.aeval (0 : ℝ) G.independencePolynomial = 1 := by
  rw [aeval_independencePolynomial_eq_sum_indepSetCount, Finset.sum_range_succ']
  simp

/-- Evaluating `SimpleGraph.independencePolynomial` at `1 : ℝ` gives
`(G.merrifieldSimmonsIndex : ℝ)`. -/
@[simp]
theorem aeval_one_independencePolynomial [Fintype V] (G : SimpleGraph V) :
    Polynomial.aeval (1 : ℝ) G.independencePolynomial = (G.merrifieldSimmonsIndex : ℝ) := by
  rw [aeval_independencePolynomial_eq_sum_indepFinsets, merrifieldSimmonsIndex_def]
  simp

/-- For every nonnegative fugacity `0 ≤ lam`, `1 ≤ Polynomial.aeval lam G.independencePolynomial`
(contributed by `∅`). -/
theorem one_le_aeval_independencePolynomial [Fintype V] (G : SimpleGraph V) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    1 ≤ Polynomial.aeval lam G.independencePolynomial := by
  rw [aeval_independencePolynomial_eq_sum_indepSetCount, Finset.sum_range_succ']
  have hnn : 0 ≤ ∑ k ∈ Finset.range (Fintype.card V),
      (G.nIndepSetCount (k + 1) : ℝ) * lam ^ (k + 1) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hlam _)
  simp only [indepSetCount_zero, Nat.cast_one, pow_zero, mul_one]
  linarith

/-- Strict positivity `0 < Polynomial.aeval lam G.independencePolynomial` for `0 ≤ lam`. -/
theorem aeval_independencePolynomial_pos [Fintype V] (G : SimpleGraph V) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    0 < Polynomial.aeval lam G.independencePolynomial :=
  lt_of_lt_of_le zero_lt_one (one_le_aeval_independencePolynomial G hlam)

/-- Nonnegativity `0 ≤ Polynomial.aeval lam G.independencePolynomial` for `0 ≤ lam`. -/
theorem aeval_independencePolynomial_nonneg [Fintype V] (G : SimpleGraph V) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    0 ≤ Polynomial.aeval lam G.independencePolynomial :=
  (aeval_independencePolynomial_pos G hlam).le

/-- On an empty vertex type, `SimpleGraph.independencePolynomial` equals `1`. -/
@[simp]
theorem independencePolynomial_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.independencePolynomial = 1 := by
  rw [G.independencePolynomial_eq_sum_indepSetCount, Fintype.card_eq_zero]
  simp

/-- On an empty vertex type, `SimpleGraph.merrifieldSimmonsIndex` equals `1`. -/
@[simp]
theorem merrifieldSimmonsIndex_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.merrifieldSimmonsIndex = 1 := by
  rw [G.merrifieldSimmonsIndex_eq_sum_indepSetCount, Fintype.card_eq_zero]
  simp

/-- Multiplicativity of `SimpleGraph.independencePolynomial` under disjoint graph union
`G ⊕g H`. -/
@[simp]
theorem independencePolynomial_sum [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).independencePolynomial = G.independencePolynomial * H.independencePolynomial := by
  classical
  rw [independencePolynomial_def, independencePolynomial_def, independencePolynomial_def,
    Finset.sum_mul_sum, ← Finset.sum_product']
  refine (Finset.sum_bij (fun (p : Finset V × Finset W) _ ↦ p.1.disjSum p.2)
    ?_ ?_ ?_ ?_).symm
  · rintro ⟨I, J⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hI, hJ⟩
    have hIG := (G.mem_indepFinsets I).mp hI
    have hJH := (H.mem_indepFinsets J).mp hJ
    rw [mem_indepFinsets]
    intro x hx y hy hxy hadj
    rcases x with u | w <;> rcases y with u' | w'
    · have hu : u ∈ (I : Set V) := by simpa [Finset.mem_disjSum] using hx
      have hu' : u' ∈ (I : Set V) := by simpa [Finset.mem_disjSum] using hy
      exact hIG hu hu' (fun h ↦ hxy (congrArg Sum.inl h)) (sum_adj_inl.mp hadj)
    · exact not_adj_sum_inl_inr u w' hadj
    · exact not_adj_sum_inl_inr u' w hadj.symm
    · have hw : w ∈ (J : Set W) := by simpa [Finset.mem_disjSum] using hx
      have hw' : w' ∈ (J : Set W) := by simpa [Finset.mem_disjSum] using hy
      exact hJH hw hw' (fun h ↦ hxy (congrArg Sum.inr h)) (sum_adj_inr.mp hadj)
  · rintro ⟨I₁, J₁⟩ _ ⟨I₂, J₂⟩ _ heq
    ext x
    · simpa using Finset.ext_iff.mp heq (Sum.inl x)
    · simpa using Finset.ext_iff.mp heq (Sum.inr x)
  · intro K hK
    have hKind := ((G ⊕g H).mem_indepFinsets K).mp hK
    let I : Finset V := Finset.univ.filter fun u ↦ Sum.inl u ∈ K
    let J : Finset W := Finset.univ.filter fun w ↦ Sum.inr w ∈ K
    refine ⟨(I, J), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [mem_indepFinsets]
      intro u₁ hu₁ u₂ hu₂ hne hadj
      simp only [I, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      exact hKind hu₁ hu₂ (fun h ↦ hne (Sum.inl.inj h)) (sum_adj_inl.mpr hadj)
    · rw [mem_indepFinsets]
      intro w₁ hw₁ w₂ hw₂ hne hadj
      simp only [J, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      exact hKind hw₁ hw₂ (fun h ↦ hne (Sum.inr.inj h)) (sum_adj_inr.mpr hadj)
    · ext x
      rcases x with u | w <;> simp [I, J]
  · rintro ⟨I, J⟩ _
    rw [Finset.card_disjSum, pow_add]

/-- Multiplicativity of `SimpleGraph.merrifieldSimmonsIndex` under disjoint graph union
`G ⊕g H`. -/
@[simp]
theorem merrifieldSimmonsIndex_disjointSum [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    (G ⊕g H).merrifieldSimmonsIndex = G.merrifieldSimmonsIndex * H.merrifieldSimmonsIndex := by
  have h := (G ⊕g H).eval_one_independencePolynomial
  rw [independencePolynomial_sum, Polynomial.eval_mul, eval_one_independencePolynomial,
    eval_one_independencePolynomial] at h
  exact_mod_cast h.symm

end MerrifieldSimmonsAndHardCore

section DisjointBoxProdCopies

variable {V : Type*}

/-- Adjacency in Mathlib's disjoint-copy box product `(⊥ : SimpleGraph ι) □ G`: two vertices in
`ι × V` are adjacent iff they lie in the same copy (`x.1 = y.1`) and are adjacent in `G`. -/
theorem bot_boxProd_adj {ι : Type*} {G : SimpleGraph V} {x y : ι × V} :
    ((⊥ : SimpleGraph ι) □ G).Adj x y ↔ x.1 = y.1 ∧ G.Adj x.2 y.2 := by
  simp [and_comm]

/-- Computable adjacency decidability on disjoint copies `(⊥ : SimpleGraph ι) □ G`. -/
scoped instance instDecidableRelBotBoxProdAdj {ι : Type*} [DecidableEq ι] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    DecidableRel ((⊥ : SimpleGraph ι) □ G).Adj :=
  fun x y ↦ decidable_of_iff (x.1 = y.1 ∧ G.Adj x.2 y.2) bot_boxProd_adj.symm

private def botBoxProdSuccIso (t : ℕ) (G : SimpleGraph V) :
    ((⊥ : SimpleGraph (Fin (t + 1))) □ G) ≃g G ⊕g ((⊥ : SimpleGraph (Fin t)) □ G) where
  toEquiv :=
    { toFun := fun ⟨i, u⟩ ↦
        if _ : (i : ℕ) = 0 then Sum.inl u else Sum.inr (⟨(i : ℕ) - 1, by omega⟩, u)
      invFun := fun x ↦
        match x with
        | Sum.inl u => (0, u)
        | Sum.inr ⟨k, u⟩ => (k.succ, u)
      left_inv := fun ⟨i, u⟩ ↦ by
        by_cases h : (i : ℕ) = 0
        · have hi0 : i = 0 := Fin.ext h
          subst hi0
          simp
        · simp only [h, ↓reduceDIte]
          ext
          · dsimp only [Fin.val_succ]
            omega
          · rfl
      right_inv := fun x ↦ by
        rcases x with u | ⟨k, u⟩ <;> simp }
  map_rel_iff' := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    dsimp only [Equiv.coe_fn_mk]
    by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0
    · have hi0 : i = 0 := Fin.ext hi
      have hj0 : j = 0 := Fin.ext hj
      subst hi0 hj0
      simp
    · simp only [hi, hj, ↓reduceDIte, not_adj_sum_inl_inr, bot_boxProd_adj, false_iff,
        not_and]
      intro hij
      exact False.elim (hj (congrArg Fin.val hij ▸ hi))
    · simp only [hi, hj, ↓reduceDIte, bot_boxProd_adj]
      exact ⟨fun h ↦ False.elim (not_adj_sum_inl_inr v _ h.symm),
        fun ⟨hij, _⟩ ↦ False.elim (hi (congrArg Fin.val hij ▸ hj))⟩
    · simp only [hi, hj, ↓reduceDIte, sum_adj_inr, bot_boxProd_adj, Fin.ext_iff]
      exact ⟨fun ⟨_, h2⟩ ↦ ⟨by omega, h2⟩, fun ⟨_, h2⟩ ↦ ⟨by omega, h2⟩⟩

/-- Power identity $P(X, t \cdot G) = P(X, G)^t$ on Mathlib's disjoint-copy box product
`(⊥ : SimpleGraph (Fin t)) □ G`. -/
@[simp]
theorem independencePolynomial_bot_boxProd [Fintype V] (t : ℕ) (G : SimpleGraph V) :
    ((⊥ : SimpleGraph (Fin t)) □ G).independencePolynomial = G.independencePolynomial ^ t := by
  induction t with
  | zero =>
    rw [pow_zero]
    exact independencePolynomial_isEmpty _
  | succ t ih =>
    rw [(botBoxProdSuccIso t G).independencePolynomial_eq, independencePolynomial_sum, ih,
      pow_succ']

/-- Real evaluation identity $P(\lambda, t \cdot G) = P(\lambda, G)^t$ on
`(⊥ : SimpleGraph (Fin t)) □ G`. -/
theorem aeval_independencePolynomial_bot_boxProd [Fintype V] (t : ℕ) (G : SimpleGraph V)
    (lam : ℝ) :
    Polynomial.aeval lam ((⊥ : SimpleGraph (Fin t)) □ G).independencePolynomial =
      (Polynomial.aeval lam G.independencePolynomial) ^ t := by
  rw [independencePolynomial_bot_boxProd, map_pow]

/-- Power identity $i(t \cdot G) = i(G)^t$ on `(⊥ : SimpleGraph (Fin t)) □ G`. -/
@[simp]
theorem merrifieldSimmonsIndex_bot_boxProd [Fintype V] (t : ℕ) (G : SimpleGraph V) :
    ((⊥ : SimpleGraph (Fin t)) □ G).merrifieldSimmonsIndex = G.merrifieldSimmonsIndex ^ t := by
  have h := ((⊥ : SimpleGraph (Fin t)) □ G).eval_one_independencePolynomial
  rw [independencePolynomial_bot_boxProd, Polynomial.eval_pow, eval_one_independencePolynomial] at h
  exact_mod_cast h.symm

/-- Disjoint copies preserve degree: if `G` is `d`-regular, then `(⊥ : SimpleGraph ι) □ G` is
`d`-regular. -/
theorem IsRegularOfDegree.bot_boxProd {ι : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hG : G.IsRegularOfDegree d) [((⊥ : SimpleGraph ι) □ G).LocallyFinite] :
    ((⊥ : SimpleGraph ι) □ G).IsRegularOfDegree d := by
  rintro ⟨i, v⟩
  rw [← card_neighborSet_eq_degree, ← hG v, ← card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun x ↦ ⟨x.1.2, (bot_boxProd_adj.mp x.2).2⟩
      invFun := fun y ↦ ⟨(i, y.1), bot_boxProd_adj.mpr ⟨rfl, y.2⟩⟩
      left_inv := fun x ↦ Subtype.ext (Prod.ext (bot_boxProd_adj.mp x.2).1 rfl)
      right_inv := fun _ ↦ rfl }

/-- If `G` has bipartition `(s, u)`, then `(⊥ : SimpleGraph ι) □ G` has bipartition
`({x | x.2 ∈ s}, {x | x.2 ∈ u})`. -/
theorem IsBipartiteWith.bot_boxProd {ι : Type*} {G : SimpleGraph V} {s u : Set V}
    (hG : G.IsBipartiteWith s u) :
    ((⊥ : SimpleGraph ι) □ G).IsBipartiteWith {x : ι × V | x.2 ∈ s} {x : ι × V | x.2 ∈ u} where
  disjoint := Set.disjoint_left.mpr fun _ hxs hxu ↦ Set.disjoint_left.mp hG.disjoint hxs hxu
  mem_of_adj := by intro _ _ h; exact hG.mem_of_adj (bot_boxProd_adj.mp h).2

/-- Disjoint copies `(⊥ : SimpleGraph ι) □ G` of a bipartite graph are bipartite. -/
theorem IsBipartite.bot_boxProd {ι : Type*} {G : SimpleGraph V} (hG : G.IsBipartite) :
    ((⊥ : SimpleGraph ι) □ G).IsBipartite := by
  obtain ⟨s, u, hsu⟩ := hG.exists_isBipartiteWith
  exact (IsBipartiteWith.bot_boxProd hsu).isBipartite

end DisjointBoxProdCopies

section CompleteBipartite

/-- The complete bipartite graph $K_{d,d}$ on `Fin d ⊕ Fin d` is `d`-regular for every `d : ℕ`. -/
theorem isRegularOfDegree_completeBipartiteGraph (d : ℕ)
    [(completeBipartiteGraph (Fin d) (Fin d)).LocallyFinite] :
    (completeBipartiteGraph (Fin d) (Fin d)).IsRegularOfDegree d := by
  rintro (u | v)
  · rw [← card_neighborSet_eq_degree]
    refine (Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ ↦
          match x, hx with
          | Sum.inr w, _ => w
          | Sum.inl _, hx => False.elim (by simp at hx)
        invFun := fun w ↦ ⟨Sum.inr w, by simp⟩
        left_inv := fun ⟨x, hx⟩ ↦ by rcases x with w | w <;> [exact False.elim (by simp at hx); rfl]
        right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin d)
  · rw [← card_neighborSet_eq_degree]
    refine (Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ ↦
          match x, hx with
          | Sum.inl w, _ => w
          | Sum.inr _, hx => False.elim (by simp at hx)
        invFun := fun w ↦ ⟨Sum.inl w, by simp⟩
        left_inv := fun ⟨x, hx⟩ ↦ by rcases x with w | w <;> [rfl; exact False.elim (by simp at hx)]
        right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin d)

/-- The complete bipartite graph $K_{d,d}$ is bipartite. -/
theorem isBipartite_completeBipartiteGraph (V W : Type*) :
    (completeBipartiteGraph V W).IsBipartite := by
  refine ⟨⟨fun x ↦ match x with | Sum.inl _ => 0 | Sum.inr _ => 1, ?_⟩⟩
  rintro (u | u) (v | v) hadj <;> simp at hadj ⊢

private lemma sum_pow_card_powerset {R : Type*} [CommRing R] (d : ℕ) (r : R) :
    ∑ s ∈ (Finset.univ : Finset (Fin d)).powerset, r ^ s.card = (1 + r) ^ d := by
  rw [add_comm, add_pow]
  have hmaps : ∀ s ∈ (Finset.univ : Finset (Fin d)).powerset,
      s.card ∈ Finset.range (d + 1) := fun s _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin d)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hfib : ((Finset.univ : Finset (Fin d)).powerset.filter fun s ↦ s.card = m) =
      (Finset.univ : Finset (Fin d)).powersetCard m := by
    ext s
    simp [Finset.mem_powersetCard]
  have hcongr : ∑ s ∈ (Finset.univ : Finset (Fin d)).powerset.filter (fun s ↦ s.card = m),
      r ^ s.card = ∑ _s ∈ (Finset.univ : Finset (Fin d)).powersetCard m, r ^ m := by
    rw [← hfib]
    exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
  rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, one_pow, mul_one, mul_comm]

/-- Polynomial closed form `2 * (1 + X) ^ d - 1` of `SimpleGraph.independencePolynomial` on
$K_{d,d}$. -/
@[simp]
theorem independencePolynomial_completeBipartiteGraph (d : ℕ) :
    (completeBipartiteGraph (Fin d) (Fin d)).independencePolynomial =
      2 * (1 + Polynomial.X) ^ d - 1 := by
  classical
  rw [independencePolynomial_def]
  let eL : Finset (Fin d) ↪ Finset (Fin d ⊕ Fin d) :=
    (Finset.mapEmbedding ⟨Sum.inl, Sum.inl_injective⟩).toEmbedding
  let eR : Finset (Fin d) ↪ Finset (Fin d ⊕ Fin d) :=
    (Finset.mapEmbedding ⟨Sum.inr, Sum.inr_injective⟩).toEmbedding
  let L : Finset (Finset (Fin d ⊕ Fin d)) := (Finset.univ : Finset (Fin d)).powerset.map eL
  let R : Finset (Finset (Fin d ⊕ Fin d)) := (Finset.univ : Finset (Fin d)).powerset.map eR
  have hunion : (completeBipartiteGraph (Fin d) (Fin d)).indepFinsets = L ∪ R := by
    ext I
    simp only [mem_indepFinsets, Finset.mem_union, L, R, Finset.mem_map, Finset.mem_powerset,
      Finset.subset_univ, true_and, eL, eR, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply]
    constructor
    · intro hI
      by_cases hleft : ∃ i : Fin d, Sum.inl i ∈ I
      · obtain ⟨i₀, hi₀⟩ := hleft
        refine Or.inl ⟨Finset.univ.filter fun i ↦ Sum.inl i ∈ I, ?_⟩
        ext x
        rcases x with i | j
        · simp
        · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, false_iff]
          intro hj
          exact hI hi₀ hj (by simp) (by simp)
      · rw [not_exists] at hleft
        refine Or.inr ⟨Finset.univ.filter fun j ↦ Sum.inr j ∈ I, ?_⟩
        ext x
        rcases x with i | j
        · simp [hleft i]
        · simp
    · rintro (⟨A, rfl⟩ | ⟨B, rfl⟩)
      · intro x hx y hy _ hadj
        rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
        rcases Finset.mem_map.mp hy with ⟨j, _, rfl⟩
        simp at hadj
      · intro x hx y hy _ hadj
        rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
        rcases Finset.mem_map.mp hy with ⟨j, _, rfl⟩
        simp at hadj
  have hinter : L ∩ R = {∅} := by
    ext I
    simp only [Finset.mem_inter, Finset.mem_singleton, L, R, Finset.mem_map, Finset.mem_powerset,
      Finset.subset_univ, true_and, eL, eR, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply]
    constructor
    · rintro ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
      ext x
      rcases x with i | j
      · have : Sum.inl i ∉ B.map ⟨Sum.inr, Sum.inr_injective⟩ := by simp
        rw [hB] at this
        simpa using this
      · have : Sum.inr j ∉ A.map ⟨Sum.inl, Sum.inl_injective⟩ := by simp
        rw [hA] at this
        simpa using this
    · rintro rfl
      exact ⟨⟨∅, by simp⟩, ⟨∅, by simp⟩⟩
  have hadd := Finset.sum_union_inter (s₁ := L) (s₂ := R)
    (f := fun I ↦ (Polynomial.X : Polynomial ℤ) ^ I.card)
  have hL : ∑ I ∈ L, (Polynomial.X : Polynomial ℤ) ^ I.card = (1 + Polynomial.X) ^ d := by
    dsimp only [L]
    rw [Finset.sum_map]
    simp only [eL, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.card_map]
    exact sum_pow_card_powerset d Polynomial.X
  have hR : ∑ I ∈ R, (Polynomial.X : Polynomial ℤ) ^ I.card = (1 + Polynomial.X) ^ d := by
    dsimp only [R]
    rw [Finset.sum_map]
    simp only [eR, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.card_map]
    exact sum_pow_card_powerset d Polynomial.X
  rw [hunion]
  rw [hinter, Finset.sum_singleton, Finset.card_empty, pow_zero, hL, hR] at hadd
  calc
    ∑ x ∈ L ∪ R, (Polynomial.X : Polynomial ℤ) ^ x.card =
        ((1 + Polynomial.X) ^ d + (1 + Polynomial.X) ^ d) - 1 := eq_sub_of_add_eq hadd
    _ = 2 * (1 + Polynomial.X) ^ d - 1 := by ring

/-- Real closed form `2 * (1 + lam) ^ d - 1` of
`Polynomial.aeval lam (completeBipartiteGraph (Fin d) (Fin d)).independencePolynomial`. -/
theorem aeval_independencePolynomial_completeBipartiteGraph (d : ℕ) (lam : ℝ) :
    Polynomial.aeval lam (completeBipartiteGraph (Fin d) (Fin d)).independencePolynomial =
      2 * (1 + lam) ^ d - 1 := by
  rw [independencePolynomial_completeBipartiteGraph]
  simp [map_ofNat]

/-- Closed form `2 ^ (d + 1) - 1` of `SimpleGraph.merrifieldSimmonsIndex` on $K_{d,d}$. -/
@[simp]
theorem merrifieldSimmonsIndex_completeBipartiteGraph (d : ℕ) :
    (completeBipartiteGraph (Fin d) (Fin d)).merrifieldSimmonsIndex = 2 ^ (d + 1) - 1 := by
  have h := aeval_one_independencePolynomial (completeBipartiteGraph (Fin d) (Fin d))
  rw [aeval_independencePolynomial_completeBipartiteGraph] at h
  have h1 : (2 : ℝ) * (1 + 1) ^ d - 1 = ((2 ^ (d + 1) - 1 : ℕ) : ℝ) := by
    have hpos : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by decide)
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, pow_succ']
    norm_num
  rw [h1] at h
  exact_mod_cast h.symm

end CompleteBipartite

section AsymptoticAndWitnesses

/-- Nontrivial separation witness on `Fin 3`: `⊤` and `⊥` have distinct Merrifield–Simmons
independent-set counts `4` and `8` (`i(K₃) = 4 < 8 = i(K̄₃)`). -/
private theorem exists_merrifieldSimmonsIndex_lt_and_gt_fin3 :
    Nontrivial (Fin 3) ∧
      (⊤ : SimpleGraph (Fin 3)).merrifieldSimmonsIndex = 4 ∧
      (⊥ : SimpleGraph (Fin 3)).merrifieldSimmonsIndex = 8 := by
  exact ⟨inferInstance, by simp, by simp⟩

end AsymptoticAndWitnesses

end PaperLib.SimpleGraph
