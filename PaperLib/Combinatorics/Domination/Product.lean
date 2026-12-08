module

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import TauCeti.Combinatorics.SimpleGraph.Sum

import Mathlib.Algebra.Polynomial.Coeff

/-!
# Domination Polynomials of Disjoint Sums and Connected Components

Multiplicativity of the domination polynomial and additivity of the domination number across
binary disjoint sums (`G ⊕g H`), indexed disjoint unions (`SimpleGraph.sigmaGraph`), and
connected-component decompositions of `SimpleGraph`s.

## Main declarations

- **Binary disjoint sums**: `SimpleGraph.isDominatingSet_sum_iff`,
  `SimpleGraph.isDominatingSet_sum_disjSum_iff`, `SimpleGraph.dominatingFinsetsSumEquiv`,
  `SimpleGraph.dominationNumber_sum`, `SimpleGraph.dominationCount_sum`,
  `SimpleGraph.dominationPolynomial_sum`.
- **Indexed disjoint unions**: `SimpleGraph.sigmaGraph`, `SimpleGraph.sigmaGraph_adj_iff`,
  `SimpleGraph.sigmaGraph_adj_mk`, `SimpleGraph.sigmaGraph_adj_mk_mk`,
  `SimpleGraph.sigmaGraph_adj_of_fst_ne`, `SimpleGraph.sigmaGraphCongrIso`,
  `SimpleGraph.sigmaGraphOptionIso`, `SimpleGraph.sigmaGraphSumIso`,
  `SimpleGraph.sigmaGraphUniqueIso`, `SimpleGraph.isDominatingSet_sigmaGraph_iff`,
  `SimpleGraph.dominatingFinsetsSigmaEquiv`, `SimpleGraph.dominationNumber_sigmaGraph`,
  `SimpleGraph.dominationPolynomial_sigmaGraph`.
- **Connected-component factorization**: `SimpleGraph.connectedComponentSigmaIso`,
  `SimpleGraph.dominationNumber_eq_sum_connectedComponents`,
  `SimpleGraph.dominationPolynomial_eq_prod_connectedComponents`,
  `SimpleGraph.dominationPolynomial_eq_prod_toSimpleGraph`.
- **Edgeless formula and nontrivial witnesses**: `SimpleGraph.dominationPolynomial_bot`,
  `SimpleGraph.dominationPolynomial_bot_fin_two`, `SimpleGraph.dominationPolynomial_top_fin_two`,
  `SimpleGraph.dominationPolynomial_sum_top_fin_two`,
  `SimpleGraph.prod_connectedComponents_sum_top_fin_two`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Binary Disjoint Sums -/

section Sum

variable {V W : Type*}

/-- A vertex set `S` dominates `G ⊕g H` iff its left and right preimages dominate `G` and `H`. -/
@[simp]
theorem isDominatingSet_sum_iff (G : SimpleGraph V) (H : SimpleGraph W) (S : Set (V ⊕ W)) :
    (G ⊕g H).IsDominatingSet S ↔
      G.IsDominatingSet (Sum.inl ⁻¹' S) ∧ H.IsDominatingSet (Sum.inr ⁻¹' S) := by
  simp only [isDominatingSet_iff]
  refine ⟨fun h ↦ ⟨fun u ↦ ?_, fun w ↦ ?_⟩, fun ⟨hG, hH⟩ x ↦ ?_⟩
  · rcases h (.inl u) with hu | ⟨y, hy, hadj⟩
    · exact Or.inl hu
    · rcases y with v | v
      · exact Or.inr ⟨v, hy, sum_adj_inl.mp hadj⟩
      · simp at hadj
  · rcases h (.inr w) with hw | ⟨y, hy, hadj⟩
    · exact Or.inl hw
    · rcases y with v | v
      · simp at hadj
      · exact Or.inr ⟨v, hy, sum_adj_inr.mp hadj⟩
  · rcases x with u | w
    · exact (hG u).imp id fun ⟨v, hv, hadj⟩ ↦ ⟨.inl v, hv, sum_adj_inl.mpr hadj⟩
    · exact (hH w).imp id fun ⟨v, hv, hadj⟩ ↦ ⟨.inr v, hv, sum_adj_inr.mpr hadj⟩

private lemma preimage_inl_coe_disjSum (s : Finset V) (t : Finset W) :
    Sum.inl ⁻¹' ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) = (s : Set V) := by ext; simp

private lemma preimage_inr_coe_disjSum (s : Finset V) (t : Finset W) :
    Sum.inr ⁻¹' ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) = (t : Set W) := by ext; simp

private lemma preimage_inl_coe_finset (S : Finset (V ⊕ W)) :
    Sum.inl ⁻¹' (S : Set (V ⊕ W)) = (S.toLeft : Set V) := by ext; simp

private lemma preimage_inr_coe_finset (S : Finset (V ⊕ W)) :
    Sum.inr ⁻¹' (S : Set (V ⊕ W)) = (S.toRight : Set W) := by ext; simp

/-- A disjoint-sum finset `s.disjSum t` dominates `G ⊕g H` iff `s` dominates `G` and `t` dominates
`H`. -/
lemma isDominatingSet_sum_disjSum_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (s : Finset V) (t : Finset W) :
    (G ⊕g H).IsDominatingSet ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) ↔
      G.IsDominatingSet (s : Set V) ∧ H.IsDominatingSet (t : Set W) := by
  rw [isDominatingSet_sum_iff, preimage_inl_coe_disjSum, preimage_inr_coe_disjSum]

/-- Dominating finsets of `G ⊕g H` correspond bijectively to pairs of dominating finsets of
`G` and `H`. -/
@[simps!]
def dominatingFinsetsSumEquiv [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).dominatingFinsets ≃ G.dominatingFinsets × H.dominatingFinsets where
  toFun S :=
    (⟨S.1.toLeft, (G.mem_dominatingFinsets _).mpr <| by
        simpa [preimage_inl_coe_finset] using
          ((G.isDominatingSet_sum_iff H (S.1 : Set (V ⊕ W))).mp
            (((G ⊕g H).mem_dominatingFinsets _).mp S.2)).1⟩,
     ⟨S.1.toRight, (H.mem_dominatingFinsets _).mpr <| by
        simpa [preimage_inr_coe_finset] using
          ((G.isDominatingSet_sum_iff H (S.1 : Set (V ⊕ W))).mp
            (((G ⊕g H).mem_dominatingFinsets _).mp S.2)).2⟩)
  invFun p :=
    ⟨p.1.1.disjSum p.2.1, ((G ⊕g H).mem_dominatingFinsets _).mpr <|
      (G.isDominatingSet_sum_disjSum_iff H p.1.1 p.2.1).mpr
        ⟨(G.mem_dominatingFinsets _).mp p.1.2, (H.mem_dominatingFinsets _).mp p.2.2⟩⟩
  left_inv S := Subtype.ext Finset.toLeft_disjSum_toRight
  right_inv p := Prod.ext (Subtype.ext Finset.toLeft_disjSum) (Subtype.ext Finset.toRight_disjSum)

/-- The domination number is additive over binary disjoint sums:
$\gamma(G \oplus H) = \gamma(G) + \gamma(H)$. -/
theorem dominationNumber_sum [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).dominationNumber = G.dominationNumber + H.dominationNumber := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S₁, hS₁, hcard₁⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
    obtain ⟨S₂, hS₂, hcard₂⟩ := H.exists_isDominatingSet_card_eq_dominationNumber
    have hdom :
        (G ⊕g H).IsDominatingSet ((S₁.disjSum S₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) :=
      (G.isDominatingSet_sum_disjSum_iff H S₁ S₂).mpr ⟨hS₁, hS₂⟩
    exact ((G ⊕g H).dominationNumber_le_of_isDominatingSet hdom).trans_eq
      (by rw [Finset.card_disjSum, hcard₁, hcard₂])
  · obtain ⟨S, hS, hcard⟩ := (G ⊕g H).exists_isDominatingSet_card_eq_dominationNumber
    have hLR := (G.isDominatingSet_sum_iff H (S : Set (V ⊕ W))).mp hS
    rw [preimage_inl_coe_finset, preimage_inr_coe_finset] at hLR
    have h₁ := G.dominationNumber_le_of_isDominatingSet hLR.1
    have h₂ := H.dominationNumber_le_of_isDominatingSet hLR.2
    rw [← hcard, ← Finset.card_toLeft_add_card_toRight (u := S)]
    exact Nat.add_le_add h₁ h₂

/-- The domination polynomial is multiplicative over binary disjoint sums:
$D(G \oplus H, x) = D(G, x) \, D(H, x)$. -/
theorem dominationPolynomial_sum [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).dominationPolynomial = G.dominationPolynomial * H.dominationPolynomial := by
  rw [(G ⊕g H).dominationPolynomial_eq_sum_dominatingFinsets,
    G.dominationPolynomial_eq_sum_dominatingFinsets,
    H.dominationPolynomial_eq_sum_dominatingFinsets,
    ← Finset.sum_coe_sort (G ⊕g H).dominatingFinsets,
    ← Finset.sum_coe_sort G.dominatingFinsets,
    ← Finset.sum_coe_sort H.dominatingFinsets,
    Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (G.dominatingFinsetsSumEquiv H) _ _ fun S ↦ by
    simp [← pow_add, Finset.card_toLeft_add_card_toRight]

/-- The cardinality-`k` domination count of a binary disjoint sum is the convolution of the
component domination counts. -/
theorem dominationCount_sum [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (k : ℕ) :
    (G ⊕g H).dominationCount k =
      ∑ p ∈ Finset.antidiagonal k, G.dominationCount p.1 * H.dominationCount p.2 := by
  refine Int.natCast_inj.mp ?_
  simpa [coeff_dominationPolynomial, Polynomial.coeff_mul] using
    congrArg (fun q : Polynomial ℤ ↦ q.coeff k) (G.dominationPolynomial_sum H)

end Sum

/-! ### 2. Indexed Disjoint Unions -/

section SigmaGraph

/-- The indexed disjoint union $\bigsqcup_{i \in \iota} G_i$ on the dependent sum
`Σ i, W i`, where `⟨i, u⟩` and `⟨j, v⟩` are adjacent iff `i = j` and `u` is adjacent to `v`
in `G i`. -/
def sigmaGraph {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i)) :
    SimpleGraph (Σ i, W i) where
  Adj x y := ∃ h : x.1 = y.1, (G x.1).Adj x.2 (h ▸ y.2)
  symm := ⟨by
    rintro ⟨i, u⟩ ⟨j, v⟩ ⟨h, hadj⟩
    dsimp only at h hadj
    subst h
    exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨fun ⟨i, u⟩ ⟨_, hadj⟩ ↦ (G i).irrefl hadj⟩

lemma sigmaGraph_adj_iff {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i))
    (x y : Σ i, W i) :
    (sigmaGraph G).Adj x y ↔ ∃ h : x.1 = y.1, (G x.1).Adj x.2 (h ▸ y.2) := Iff.rfl

lemma sigmaGraph_adj_mk {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i))
    {i j : ι} (u : W i) (v : W j) :
    (sigmaGraph G).Adj ⟨i, u⟩ ⟨j, v⟩ ↔ ∃ h : i = j, (G i).Adj u (h ▸ v) := Iff.rfl

@[simp, grind =]
lemma sigmaGraph_adj_mk_mk {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i))
    {i : ι} (u v : W i) :
    (sigmaGraph G).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (G i).Adj u v :=
  ⟨fun ⟨_, hadj⟩ ↦ by simpa using hadj, fun hadj ↦ ⟨rfl, hadj⟩⟩

lemma sigmaGraph_adj_of_fst_ne {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i))
    {x y : Σ i, W i} (h : x.1 ≠ y.1) : ¬ (sigmaGraph G).Adj x y :=
  fun ⟨heq, _⟩ ↦ h heq

/-- An equivalence of index types together with a family of graph isomorphisms induces a graph
isomorphism between the corresponding `sigmaGraph`s. -/
def sigmaGraphCongrIso {ι ι' : Type*} {W : ι → Type*} {W' : ι' → Type*}
    {G : ∀ i, SimpleGraph (W i)} {G' : ∀ j, SimpleGraph (W' j)}
    (e : ι ≃ ι') (f : ∀ i, G i ≃g G' (e i)) :
    sigmaGraph G ≃g sigmaGraph G' where
  toEquiv := Equiv.sigmaCongr e fun i ↦ (f i).toEquiv
  map_rel_iff' := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    simp only [Equiv.sigmaCongr, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
      Equiv.sigmaCongrLeft_apply, RelIso.coe_fn_toEquiv, sigmaGraph_adj_mk]
    constructor
    · rintro ⟨h, hadj⟩
      obtain rfl : i = j := e.injective h
      exact ⟨rfl, (f i).map_rel_iff.mp hadj⟩
    · rintro ⟨rfl, hadj⟩
      exact ⟨rfl, (f i).map_rel_iff.mpr hadj⟩

@[simp]
lemma sigmaGraphCongrIso_apply {ι ι' : Type*} {W : ι → Type*} {W' : ι' → Type*}
    {G : ∀ i, SimpleGraph (W i)} {G' : ∀ j, SimpleGraph (W' j)}
    (e : ι ≃ ι') (f : ∀ i, G i ≃g G' (e i)) (x : Σ i, W i) :
    sigmaGraphCongrIso e f x = ⟨e x.1, f x.1 x.2⟩ := rfl

@[simp]
lemma sigmaGraphCongrIso_symm_apply_mk {ι ι' : Type*} {W : ι → Type*} {W' : ι' → Type*}
    {G : ∀ i, SimpleGraph (W i)} {G' : ∀ j, SimpleGraph (W' j)}
    (e : ι ≃ ι') (f : ∀ i, G i ≃g G' (e i)) (i : ι) (v : W' (e i)) :
    (sigmaGraphCongrIso e f).symm ⟨e i, v⟩ = ⟨i, (f i).symm v⟩ := by
  apply (sigmaGraphCongrIso e f).injective
  simp

/-- Separating the `none` summand from an `Option`-indexed disjoint union gives a graph
isomorphism with `G none ⊕g sigmaGraph (fun i ↦ G (some i))`. -/
def sigmaGraphOptionIso {ι : Type*} {W : Option ι → Type*} (G : ∀ i, SimpleGraph (W i)) :
    sigmaGraph G ≃g G none ⊕g sigmaGraph (fun i ↦ G (some i)) where
  toFun
    | ⟨none, u⟩ => .inl u
    | ⟨some i, u⟩ => .inr ⟨i, u⟩
  invFun
    | .inl u => ⟨none, u⟩
    | .inr ⟨i, u⟩ => ⟨some i, u⟩
  left_inv
    | ⟨none, _⟩ => rfl
    | ⟨some _, _⟩ => rfl
  right_inv
    | .inl _ => rfl
    | .inr ⟨_, _⟩ => rfl
  map_rel_iff' := by
    rintro ⟨_ | i, u⟩ ⟨_ | j, v⟩
    · simp
    · constructor
      · intro h; simp at h
      · rintro ⟨h, _⟩; exact absurd h (by simp)
    · constructor
      · intro h; simp at h
      · rintro ⟨h, _⟩; exact absurd h (by simp)
    · constructor
      · intro h
        have h' : (sigmaGraph fun i ↦ G (some i)).Adj ⟨i, u⟩ ⟨j, v⟩ := by simpa using h
        obtain ⟨rfl, hadj⟩ := (sigmaGraph_adj_mk _ _ _).mp h'
        exact ⟨rfl, hadj⟩
      · rintro ⟨h, hadj⟩
        cases h
        exact sum_adj_inr.mpr ⟨rfl, hadj⟩

@[simp]
lemma sigmaGraphOptionIso_apply_none {ι : Type*} {W : Option ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (u : W none) :
    sigmaGraphOptionIso G ⟨none, u⟩ = .inl u := rfl

@[simp]
lemma sigmaGraphOptionIso_apply_some {ι : Type*} {W : Option ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (i : ι) (u : W (some i)) :
    sigmaGraphOptionIso G ⟨some i, u⟩ = .inr ⟨i, u⟩ := rfl

@[simp]
lemma sigmaGraphOptionIso_symm_inl {ι : Type*} {W : Option ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (u : W none) :
    (sigmaGraphOptionIso G).symm (.inl u) = ⟨none, u⟩ := rfl

@[simp]
lemma sigmaGraphOptionIso_symm_inr {ι : Type*} {W : Option ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (p : Σ i, W (some i)) :
    (sigmaGraphOptionIso G).symm (.inr p) = ⟨some p.1, p.2⟩ := rfl

/-- Splitting a sum-indexed disjoint union into the binary disjoint sum of the two sides. -/
def sigmaGraphSumIso {ι κ : Type*} {W : ι ⊕ κ → Type*} (G : ∀ i, SimpleGraph (W i)) :
    sigmaGraph G ≃g sigmaGraph (fun i ↦ G (.inl i)) ⊕g sigmaGraph (fun j ↦ G (.inr j)) where
  toEquiv := Equiv.sumSigmaDistrib W
  map_rel_iff' := by
    rintro ⟨i | i, u⟩ ⟨j | j, v⟩
    · simp only [Equiv.sumSigmaDistrib_apply, sum_adj_inl, sigmaGraph_adj_mk]
      exact ⟨fun ⟨h, hadj⟩ ↦ by cases h; exact ⟨rfl, hadj⟩,
        fun ⟨h, hadj⟩ ↦ by cases h; exact ⟨rfl, hadj⟩⟩
    · constructor
      · intro h; simp at h
      · rintro ⟨h, _⟩; exact absurd h (by simp)
    · constructor
      · intro h; simp at h
      · rintro ⟨h, _⟩; exact absurd h (by simp)
    · simp only [Equiv.sumSigmaDistrib_apply, sum_adj_inr, sigmaGraph_adj_mk]
      exact ⟨fun ⟨h, hadj⟩ ↦ by cases h; exact ⟨rfl, hadj⟩,
        fun ⟨h, hadj⟩ ↦ by cases h; exact ⟨rfl, hadj⟩⟩

@[simp]
lemma sigmaGraphSumIso_apply_inl {ι κ : Type*} {W : ι ⊕ κ → Type*}
    (G : ∀ i, SimpleGraph (W i)) (i : ι) (u : W (.inl i)) :
    sigmaGraphSumIso G ⟨.inl i, u⟩ = .inl ⟨i, u⟩ := rfl

@[simp]
lemma sigmaGraphSumIso_apply_inr {ι κ : Type*} {W : ι ⊕ κ → Type*}
    (G : ∀ i, SimpleGraph (W i)) (j : κ) (v : W (.inr j)) :
    sigmaGraphSumIso G ⟨.inr j, v⟩ = .inr ⟨j, v⟩ := rfl

@[simp]
lemma sigmaGraphSumIso_symm_inl {ι κ : Type*} {W : ι ⊕ κ → Type*}
    (G : ∀ i, SimpleGraph (W i)) (p : Σ i, W (.inl i)) :
    (sigmaGraphSumIso G).symm (.inl p) = ⟨.inl p.1, p.2⟩ := rfl

@[simp]
lemma sigmaGraphSumIso_symm_inr {ι κ : Type*} {W : ι ⊕ κ → Type*}
    (G : ∀ i, SimpleGraph (W i)) (q : Σ j, W (.inr j)) :
    (sigmaGraphSumIso G).symm (.inr q) = ⟨.inr q.1, q.2⟩ := rfl

/-- An indexed disjoint union over a `Unique` index type is isomorphic to its single fiber. -/
def sigmaGraphUniqueIso {ι : Type*} [Unique ι] {W : ι → Type*} (G : ∀ i, SimpleGraph (W i)) :
    sigmaGraph G ≃g G default where
  toEquiv := Equiv.uniqueSigma W
  map_rel_iff' := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    obtain rfl := Unique.eq_default i
    obtain rfl := Unique.eq_default j
    simp [Equiv.uniqueSigma]

@[simp]
lemma sigmaGraphUniqueIso_apply_mk {ι : Type*} [Unique ι] {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (u : W default) :
    sigmaGraphUniqueIso G ⟨default, u⟩ = u := rfl

@[simp]
lemma sigmaGraphUniqueIso_symm_apply {ι : Type*} [Unique ι] {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (u : W default) :
    (sigmaGraphUniqueIso G).symm u = ⟨default, u⟩ := rfl

/-- A vertex set `S` dominates `sigmaGraph G` iff for every index `i`, `Sigma.mk i ⁻¹' S`
dominates `G i`. -/
@[simp]
theorem isDominatingSet_sigmaGraph_iff {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (S : Set (Σ i, W i)) :
    (sigmaGraph G).IsDominatingSet S ↔ ∀ i, (G i).IsDominatingSet (Sigma.mk i ⁻¹' S) := by
  simp only [isDominatingSet_iff]
  refine ⟨fun h i u ↦ ?_, fun h x ↦ ?_⟩
  · rcases h ⟨i, u⟩ with hu | ⟨⟨j, v⟩, hv, hadj⟩
    · exact Or.inl hu
    · obtain ⟨rfl, hadj'⟩ := (sigmaGraph_adj_mk G u v).mp hadj
      exact Or.inr ⟨v, hv, hadj'⟩
  · rcases x with ⟨i, u⟩
    exact (h i u).imp id fun ⟨v, hv, hadj⟩ ↦ ⟨⟨i, v⟩, hv, ⟨rfl, hadj⟩⟩

private lemma preimage_sigmaMk_coe_finset {ι : Type*} {W : ι → Type*}
    (S : Finset (Σ i, W i)) (i : ι) :
    Sigma.mk i ⁻¹' (S : Set (Σ i, W i)) =
      ((S.preimage (Sigma.mk i) sigma_mk_injective.injOn : Finset (W i)) : Set (W i)) := by
  ext; simp

private lemma preimage_sigmaMk_coe_sigma {ι : Type*} [Fintype ι] {W : ι → Type*}
    (f : ∀ i, Finset (W i)) (i : ι) :
    Sigma.mk i ⁻¹' ((Finset.univ.sigma f : Finset (Σ i, W i)) : Set (Σ i, W i)) =
      (f i : Set (W i)) := by
  ext; simp

/-- Dominating finsets of a finite indexed disjoint union `sigmaGraph G` correspond bijectively
to dependent tuples of dominating finsets across the summands. -/
@[simps!]
noncomputable def dominatingFinsetsSigmaEquiv {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) :
    (sigmaGraph G).dominatingFinsets ≃ ∀ i : ι, (G i).dominatingFinsets where
  toFun S i :=
    ⟨S.1.preimage (Sigma.mk i) sigma_mk_injective.injOn,
      ((G i).mem_dominatingFinsets _).mpr <| by
        have hdom := ((isDominatingSet_sigmaGraph_iff G (S.1 : Set (Σ i, W i))).mp
          (((sigmaGraph G).mem_dominatingFinsets _).mp S.2)) i
        rwa [preimage_sigmaMk_coe_finset] at hdom⟩
  invFun f :=
    ⟨Finset.univ.sigma fun i ↦ (f i).1, ((sigmaGraph G).mem_dominatingFinsets _).mpr <|
      (isDominatingSet_sigmaGraph_iff G _).mpr fun i ↦ by
        rw [preimage_sigmaMk_coe_sigma]
        exact ((G i).mem_dominatingFinsets _).mp (f i).2⟩
  left_inv S := Subtype.ext <| Finset.coe_injective <| by
    rw [Finset.coe_sigma]; ext ⟨i, u⟩; simp
  right_inv f := funext fun i ↦ Subtype.ext <| Finset.ext fun u ↦ by simp

/-- The domination number is additive over finite indexed disjoint unions:
$\gamma(\bigsqcup_i G_i) = \sum_i \gamma(G_i)$. -/
theorem dominationNumber_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) :
    (sigmaGraph G).dominationNumber = ∑ i : ι, (G i).dominationNumber := by
  refine le_antisymm ?_ ?_
  · classical
    choose f hf hcard using fun i ↦ (G i).exists_isDominatingSet_card_eq_dominationNumber
    have hdom : (sigmaGraph G).IsDominatingSet
        ((Finset.univ.sigma f : Finset (Σ i, W i)) : Set (Σ i, W i)) :=
      (isDominatingSet_sigmaGraph_iff G _).mpr fun i ↦ by
        rw [preimage_sigmaMk_coe_sigma]
        exact hf i
    exact ((sigmaGraph G).dominationNumber_le_of_isDominatingSet hdom).trans_eq <| by
      simp [Finset.card_sigma, hcard]
  · obtain ⟨S, hS, hcard⟩ := (sigmaGraph G).exists_isDominatingSet_card_eq_dominationNumber
    have hfib := (isDominatingSet_sigmaGraph_iff G (S : Set (Σ i, W i))).mp hS
    have hle : ∀ i, (G i).dominationNumber ≤
        (S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card := fun i ↦ by
      have hi := hfib i
      rw [preimage_sigmaMk_coe_finset] at hi
      exact (G i).dominationNumber_le_of_isDominatingSet hi
    have hsum : (Finset.univ.sigma fun i ↦
        S.preimage (Sigma.mk i) sigma_mk_injective.injOn) = S := Finset.coe_injective <| by
      rw [Finset.coe_sigma]; ext ⟨i, u⟩; simp
    calc
      ∑ i : ι, (G i).dominationNumber
          ≤ ∑ i : ι, (S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card :=
        Finset.sum_le_sum fun i _ ↦ hle i
      _ = (Finset.univ.sigma fun i ↦
            S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card :=
        (Finset.card_sigma _ _).symm
      _ = S.card := by rw [hsum]
      _ = (sigmaGraph G).dominationNumber := hcard

/-- The domination polynomial is multiplicative over finite indexed disjoint unions:
$D(\bigsqcup_i G_i, x) = \prod_i D(G_i, x)$. -/
theorem dominationPolynomial_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) :
    (sigmaGraph G).dominationPolynomial = ∏ i : ι, (G i).dominationPolynomial := by
  refine Fintype.induction_empty_option
    (P := fun (α : Type _) [Fintype α] ↦
      ∀ (U : α → Type _) [∀ i, Fintype (U i)] (H : ∀ i, SimpleGraph (U i)),
        (sigmaGraph H).dominationPolynomial = ∏ i : α, (H i).dominationPolynomial)
    ?_ ?_ ?_ ι W G
  · intro α β _ e ih U _ H
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    have heq := (sigmaGraphCongrIso e fun i ↦
      (Iso.refl : H (e i) ≃g H (e i))).dominationPolynomial_eq
    rw [← heq, ih (fun i ↦ U (e i)) (fun i ↦ H (e i))]
    exact Fintype.prod_equiv e _ _ fun _ ↦ rfl
  · intro U _ H
    simp
  · intro α _ ih U _ H
    rw [(sigmaGraphOptionIso H).dominationPolynomial_eq, dominationPolynomial_sum,
      ih (fun i ↦ U (some i)) (fun i ↦ H (some i)), Fintype.prod_option]

end SigmaGraph

/-! ### 3. Connected-Component Factorization -/

section ConnectedComponents

variable {V : Type*}

/-- Every graph is isomorphic to the indexed disjoint union of its connected-component subgraphs
`c.toSimpleGraph`. -/
def connectedComponentSigmaIso (G : SimpleGraph V) :
    G ≃g sigmaGraph fun c : G.ConnectedComponent ↦ c.toSimpleGraph where
  toEquiv := G.verticesEquivSigmaConnectedComponent
  map_rel_iff' := by
    intro u v
    constructor
    · rintro ⟨hc, hadj⟩
      have hval : ∀ (c : G.ConnectedComponent) (x : c) (hc' : G.connectedComponentMk u = c),
          (G.connectedComponentMk u).toSimpleGraph.Adj ⟨u, rfl⟩ (hc' ▸ x) →
          G.Adj u x.1 := by
        rintro _ ⟨w, hw⟩ rfl hadj'
        exact ((G.connectedComponentMk u).toSimpleGraph_adj rfl hw).mp hadj'
      exact hval (G.connectedComponentMk v) ⟨v, rfl⟩ hc hadj
    · intro h
      have hmk : G.connectedComponentMk u = G.connectedComponentMk v :=
        ConnectedComponent.connectedComponentMk_eq_of_adj h
      have hgen : ∀ (c : G.ConnectedComponent) (hv : v ∈ c),
          G.connectedComponentMk u = c →
          (sigmaGraph fun c : G.ConnectedComponent ↦ c.toSimpleGraph).Adj
            ⟨G.connectedComponentMk u, ⟨u, rfl⟩⟩ ⟨c, ⟨v, hv⟩⟩ := by
        rintro _ hv rfl
        exact (sigmaGraph_adj_mk_mk _ _ _).mpr
          (((G.connectedComponentMk u).toSimpleGraph_adj rfl hv).mpr h)
      exact hgen (G.connectedComponentMk v) rfl hmk

@[simp]
lemma connectedComponentSigmaIso_apply (G : SimpleGraph V) (v : V) :
    G.connectedComponentSigmaIso v = ⟨G.connectedComponentMk v, ⟨v, rfl⟩⟩ := rfl

@[simp]
lemma connectedComponentSigmaIso_symm_apply (G : SimpleGraph V)
    (x : Σ c : G.ConnectedComponent, c) :
    G.connectedComponentSigmaIso.symm x = x.2.1 := rfl

/-- The domination number of a finite graph equals the sum of the domination numbers of its
connected components. -/
theorem dominationNumber_eq_sum_connectedComponents [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c.supp] :
    G.dominationNumber = ∑ c : G.ConnectedComponent, (G.induce c.supp).dominationNumber := by
  rw [G.connectedComponentSigmaIso.dominationNumber_eq, dominationNumber_sigmaGraph]
  rfl

/-- The domination polynomial of a finite graph equals the product of the domination polynomials
of its connected components:
$D(G, x) = \prod_{C \in \pi_0(G)} D(G[C], x)$. -/
theorem dominationPolynomial_eq_prod_connectedComponents [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c.supp] :
    G.dominationPolynomial =
      ∏ c : G.ConnectedComponent, (G.induce c.supp).dominationPolynomial := by
  rw [G.connectedComponentSigmaIso.dominationPolynomial_eq, dominationPolynomial_sigmaGraph]
  rfl

/-- Connected-component factorization of the domination polynomial stated via
`ConnectedComponent.toSimpleGraph`. -/
theorem dominationPolynomial_eq_prod_toSimpleGraph [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c] :
    G.dominationPolynomial =
      ∏ c : G.ConnectedComponent, c.toSimpleGraph.dominationPolynomial := by
  rw [G.connectedComponentSigmaIso.dominationPolynomial_eq, dominationPolynomial_sigmaGraph]

end ConnectedComponents

/-! ### 4. Edgeless Graphs and Nontrivial Witnesses -/

section Witnesses

/-- The domination polynomial of an edgeless graph on a finite vertex type `V` is $x^{|V|}$. -/
theorem dominationPolynomial_bot {V : Type*} [Fintype V] :
    (⊥ : SimpleGraph V).dominationPolynomial = Polynomial.X ^ Fintype.card V := by
  have hdom : (⊥ : SimpleGraph V).dominatingFinsets = {Finset.univ} := by
    ext S
    simp only [mem_dominatingFinsets, isDominatingSet_iff, Finset.mem_singleton,
      Finset.eq_univ_iff_forall]
    exact ⟨fun h u ↦ (h u).elim id fun ⟨_, _, hadj⟩ ↦ False.elim hadj,
      fun h u ↦ Or.inl (h u)⟩
  rw [dominationPolynomial_eq_sum_dominatingFinsets, hdom, Finset.sum_singleton, Finset.card_univ]

/-- Nontrivial witness for edgeless graphs: $D(\overline{K_2}, x) = x^2$. -/
theorem dominationPolynomial_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).dominationPolynomial = Polynomial.X ^ 2 := by
  simpa using dominationPolynomial_bot (V := Fin 2)

/-- Nontrivial witness on $K_2$: $D(K_2, x) = x^2 + 2x$. -/
theorem dominationPolynomial_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).dominationPolynomial = Polynomial.X ^ 2 + 2 * Polynomial.X := by
  have hdom : (⊤ : SimpleGraph (Fin 2)).dominatingFinsets = {Finset.univ, {0}, {1}} := by
    ext S
    simp only [mem_dominatingFinsets, isDominatingSet_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      have hne : S.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        subst hempty
        simpa using h 0
      by_cases huniv : S = Finset.univ
      · exact Or.inl huniv
      · have hlt : S.card < 2 := by
          simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr huniv)
        have h1 : S.card = 1 := by
          have hpos := Finset.card_pos.mpr hne
          omega
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        fin_cases a <;> simp
    · rintro (rfl | rfl | rfl) u
      · exact Or.inl (Finset.mem_univ u)
      · by_cases hu : u = 0
        · exact Or.inl (by simp [hu])
        · exact Or.inr ⟨0, by simp, by simpa using hu⟩
      · by_cases hu : u = 1
        · exact Or.inl (by simp [hu])
        · exact Or.inr ⟨1, by simp, by simpa using hu⟩
  rw [dominationPolynomial_eq_sum_dominatingFinsets, hdom, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton, pow_one]
  ring

/-- Nontrivial witness for `dominationPolynomial_sum`: $D(K_2 \oplus K_2, x) = (x^2 + 2x)^2$. -/
theorem dominationPolynomial_sum_top_fin_two :
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).dominationPolynomial =
      (Polynomial.X ^ 2 + 2 * Polynomial.X) ^ 2 := by
  rw [dominationPolynomial_sum, dominationPolynomial_top_fin_two]
  ring

/-- Nontrivial witness for `dominationPolynomial_eq_prod_connectedComponents` on the disconnected
graph $K_2 \oplus K_2$. -/
theorem prod_connectedComponents_sum_top_fin_two :
    let G := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))
    ¬ G.Connected ∧
      ∏ c : G.ConnectedComponent, (G.induce c.supp).dominationPolynomial =
        (Polynomial.X ^ 2 + 2 * Polynomial.X) ^ 2 := by
  intro G
  exact ⟨not_connected_sum, G.dominationPolynomial_eq_prod_connectedComponents.symm.trans
    dominationPolynomial_sum_top_fin_two⟩

end Witnesses

end SimpleGraph
