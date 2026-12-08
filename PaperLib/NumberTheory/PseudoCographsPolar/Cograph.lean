module

public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph

/-!
# Graph Joins, Lexicographic Sums, and Cographs

This module develops the structural and metric theory of graph joins, indexed lexicographic
(modular) sums, and cographs (`P₄`-free simple graphs) on arbitrary vertex types, together with
Seinsche's complement-connectivity dichotomy on finite vertex types and an explicit infinite
counterexample demonstrating the necessity of finiteness.

## Main declarations

* `SimpleGraph.join`, `SimpleGraph.join_eq_sup_completeBipartiteGraph`,
  `SimpleGraph.compl_join_eq_sum_compl`, `SimpleGraph.compl_sum_eq_join_compl`,
  `SimpleGraph.Embedding.joinInl`, `SimpleGraph.Embedding.joinInr`,
  `SimpleGraph.Iso.joinComm`, `SimpleGraph.Iso.joinAssoc`, `SimpleGraph.Iso.joinCongr`: binary
  complete join, De Morgan duality with `SimpleGraph.sum` (`⊕g`), and canonical embeddings and
  isomorphisms.
* `SimpleGraph.sigmaLex`, `SimpleGraph.sigmaSum`, `SimpleGraph.sigmaJoin`,
  `SimpleGraph.compl_sigmaLex`, `SimpleGraph.compl_sigmaJoin`, `SimpleGraph.compl_sigmaSum`,
  `SimpleGraph.sigmaJoin_bot`, `SimpleGraph.Embedding.sigmaLexFiber`,
  `SimpleGraph.Embedding.sigmaLexBase`, `SimpleGraph.Iso.sigmaLexCongr`: indexed lexicographic sum,
  indexed disjoint sum and complete join, De Morgan dualities, and `completeMultipartiteGraph`.
* `SimpleGraph.IsInducedP4`, `SimpleGraph.IsInducedP4.reverse`,
  `SimpleGraph.isInducedP4_compl_iff`, `SimpleGraph.IsInducedP4.pathGraphFourEmbedding`,
  `SimpleGraph.IsInducedP4.of_pathGraphFourEmbedding`: induced four-vertex paths and `pathGraph 4`
  embeddings.
* `SimpleGraph.IsCograph`, `SimpleGraph.isCograph_compl`, `SimpleGraph.Embedding.isCograph`,
  `SimpleGraph.IsCograph.induce`, `SimpleGraph.IsCompleteMultipartite.isCograph`,
  `SimpleGraph.IsCograph.sigmaLex`, `SimpleGraph.sigmaLex_isCograph_iff`,
  `SimpleGraph.sigmaSum_isCograph_iff`, `SimpleGraph.sigmaJoin_isCograph_iff`,
  `SimpleGraph.isCograph_sum_iff`, `SimpleGraph.isCograph_join_iff`,
  `SimpleGraph.isCograph_of_adj_iff_rel`: cographs, modular substitution, and relational blow-ups.
* `SimpleGraph.clopenSumIso`, `SimpleGraph.exists_clopen_split_of_not_preconnected`,
  `SimpleGraph.IsCograph.not_preconnected_or_not_preconnected_compl`,
  `SimpleGraph.isCograph_iff_forall_induce_not_preconnected`,
  `SimpleGraph.IsCograph.edist_le_two_of_reachable`: clopen splitting, Seinsche's dichotomy, and
  diameter-two bound.
* `SimpleGraph.intParityMinGraph`, `SimpleGraph.intParityMinGraph_isCograph`,
  `SimpleGraph.intParityMinGraph_connected`, `SimpleGraph.intParityMinGraph_compl_connected`,
  `SimpleGraph.isCograph_cycleGraph_four`, `SimpleGraph.not_isCograph_pathGraph_four`,
  `SimpleGraph.not_isCograph_cycleGraph_five`: infinite sharpness and finite nontrivial witnesses.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Binary Complete Join -/

section Join

variable {V W : Type*}

/-- Lattice decomposition `G.join H = (G ⊕g H) ⊔ completeBipartiteGraph V W`. -/
theorem join_eq_sup_completeBipartiteGraph (G : SimpleGraph V) (H : SimpleGraph W) :
    G.join H = (G ⊕g H) ⊔ completeBipartiteGraph V W := by
  ext (u | u) (v | v) <;> simp

end Join

/-! ### 2. Lexicographic (Modular) Sum & Indexed Sums/Joins -/

section SigmaLex

variable {ι : Type*} {V V' : ι → Type*} {H : SimpleGraph ι} {K : ∀ i, SimpleGraph (V i)}
  {K' : ∀ i, SimpleGraph (V' i)}

/-- Lexicographic (modular) sum of `K : ∀ i, SimpleGraph (V i)` over `H : SimpleGraph ι`: distinct
fibers inherit adjacency from `H`, and each fiber `i` carries `K i`. -/
def sigmaLex (H : SimpleGraph ι) (K : ∀ i, SimpleGraph (V i)) : SimpleGraph (Σ i, V i) where
  Adj x y := H.Adj x.1 y.1 ∨ ∃ h : x.1 = y.1, (K y.1).Adj (h ▸ x.2) y.2
  symm := ⟨fun ⟨i, u⟩ ⟨j, v⟩ h => by
    dsimp only at h ⊢
    rcases h with hij | ⟨rfl, huv⟩
    · exact Or.inl hij.symm
    · exact Or.inr ⟨rfl, huv.symm⟩⟩
  loopless := ⟨fun ⟨i, u⟩ h => by
    rcases h with hii | ⟨_, huu⟩
    · exact H.loopless.irrefl i hii
    · exact (K i).loopless.irrefl u huu⟩

/-- Definitional characterization of adjacency in `SimpleGraph.sigmaLex`. -/
theorem sigmaLex_def (H : SimpleGraph ι) (K : ∀ i, SimpleGraph (V i)) (x y : Σ i, V i) :
    (sigmaLex H K).Adj x y = (H.Adj x.1 y.1 ∨ ∃ h : x.1 = y.1, (K y.1).Adj (h ▸ x.2) y.2) := rfl

/-- Adjacency in `sigmaLex H K` within a single fiber `i` reduces to adjacency in `K i`. -/
@[simp]
theorem sigmaLex_adj_mk_same {i : ι} {u v : V i} :
    (sigmaLex H K).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (K i).Adj u v := by simp [sigmaLex]

/-- Logical characterization of adjacency in `SimpleGraph.sigmaLex`. -/
@[grind =]
theorem sigmaLex_adj {x y : Σ i, V i} :
    (sigmaLex H K).Adj x y ↔ H.Adj x.1 y.1 ∨ ∃ h : x.1 = y.1, (K y.1).Adj (h ▸ x.2) y.2 :=
  Iff.rfl

/-- Vertices in distinct fibers of `sigmaLex H K` are adjacent iff their indices are adjacent in
`H`. -/
theorem sigmaLex_adj_mk_of_ne {i j : ι} (hij : i ≠ j) {u : V i} {v : V j} :
    (sigmaLex H K).Adj ⟨i, u⟩ ⟨j, v⟩ ↔ H.Adj i j := by simp [sigmaLex_adj, hij]

/-- Canonical graph embedding of the `i`-th fiber `K i` into `sigmaLex H K`. -/
def Embedding.sigmaLexFiber (i : ι) : K i ↪g sigmaLex H K where
  toEmbedding := Function.Embedding.sigmaMk i
  map_rel_iff' := by simp

/-- Evaluation of `Embedding.sigmaLexFiber i` at a fiber vertex `u : V i`. -/
@[simp]
theorem Embedding.sigmaLexFiber_apply (i : ι) (u : V i) :
    (Embedding.sigmaLexFiber i : K i ↪g sigmaLex H K) u = ⟨i, u⟩ := rfl

/-- Given a section `s : ∀ i, V i`, `H` embeds as an induced subgraph of `sigmaLex H K`. -/
def Embedding.sigmaLexBase (s : ∀ i, V i) : H ↪g sigmaLex H K where
  toFun i := ⟨i, s i⟩
  inj' i j h := congrArg Sigma.fst h
  map_rel_iff' {i j} := by
    change (sigmaLex H K).Adj ⟨i, s i⟩ ⟨j, s j⟩ ↔ H.Adj i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [sigmaLex_adj, hij]

/-- Evaluation of `Embedding.sigmaLexBase s` at a base vertex `i : ι`. -/
@[simp]
theorem Embedding.sigmaLexBase_apply (s : ∀ i, V i) (i : ι) :
    (Embedding.sigmaLexBase s : H ↪g sigmaLex H K) i = ⟨i, s i⟩ := rfl

/-- Complement duality for `sigmaLex`: `(sigmaLex H K)ᶜ = sigmaLex Hᶜ (fun i ↦ (K i)ᶜ)`. -/
@[simp]
theorem compl_sigmaLex (H : SimpleGraph ι) (K : ∀ i, SimpleGraph (V i)) :
    (sigmaLex H K)ᶜ = sigmaLex Hᶜ (fun i ↦ (K i)ᶜ) := by
  ext ⟨i, u⟩ ⟨j, v⟩
  by_cases hij : i = j
  · subst hij; simp
  · simp [sigmaLex_adj, hij]

/-- Fiberwise graph isomorphisms induce a graph isomorphism on lexicographic sums. -/
@[simps!, simps toEquiv]
def Iso.sigmaLexCongr (e : ∀ i, K i ≃g K' i) : sigmaLex H K ≃g sigmaLex H K' where
  toEquiv := Equiv.sigmaCongrRight fun i ↦ (e i).toEquiv
  map_rel_iff' {x y} := by
    rcases x with ⟨i, u⟩
    rcases y with ⟨j, v⟩
    by_cases hij : i = j
    · subst hij; simp [(e i).map_rel_iff]
    · simp [sigmaLex_adj, hij]

/-- Indexed disjoint sum of a family of simple graphs `K : ∀ i, SimpleGraph (V i)`. -/
def sigmaSum (K : ∀ i, SimpleGraph (V i)) : SimpleGraph (Σ i, V i) := sigmaLex ⊥ K

/-- Definitional equality `sigmaSum K = sigmaLex ⊥ K`. -/
theorem sigmaSum_def (K : ∀ i, SimpleGraph (V i)) : sigmaSum K = sigmaLex ⊥ K := rfl

/-- Indexed complete join of a family of simple graphs `K : ∀ i, SimpleGraph (V i)`. -/
def sigmaJoin (K : ∀ i, SimpleGraph (V i)) : SimpleGraph (Σ i, V i) := sigmaLex ⊤ K

/-- Definitional equality `sigmaJoin K = sigmaLex ⊤ K`. -/
theorem sigmaJoin_def (K : ∀ i, SimpleGraph (V i)) : sigmaJoin K = sigmaLex ⊤ K := rfl

/-- Adjacency in `sigmaSum K` within a single fiber `i` reduces to adjacency in `K i`. -/
@[simp]
theorem sigmaSum_adj_mk_same {i : ι} {u v : V i} :
    (sigmaSum K).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (K i).Adj u v := by simp [sigmaSum]

/-- Adjacency in `sigmaSum K`: same fiber and adjacent in that fiber. -/
@[grind =]
theorem sigmaSum_adj {x y : Σ i, V i} :
    (sigmaSum K).Adj x y ↔ ∃ h : x.1 = y.1, (K y.1).Adj (h ▸ x.2) y.2 := by
  simp [sigmaSum, sigmaLex_adj]

/-- Adjacency in `sigmaJoin K` within a single fiber `i` reduces to adjacency in `K i`. -/
@[simp]
theorem sigmaJoin_adj_mk_same {i : ι} {u v : V i} :
    (sigmaJoin K).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (K i).Adj u v := by simp [sigmaJoin]

/-- Adjacency in `sigmaJoin K`: distinct fibers or adjacent in their common fiber. -/
@[grind =]
theorem sigmaJoin_adj {x y : Σ i, V i} :
    (sigmaJoin K).Adj x y ↔ x.1 ≠ y.1 ∨ ∃ h : x.1 = y.1, (K y.1).Adj (h ▸ x.2) y.2 := by
  simp [sigmaJoin, sigmaLex_adj]

/-- De Morgan duality: `(sigmaJoin K)ᶜ = sigmaSum (fun i ↦ (K i)ᶜ)`. -/
@[simp]
theorem compl_sigmaJoin (K : ∀ i, SimpleGraph (V i)) :
    (sigmaJoin K)ᶜ = sigmaSum (fun i ↦ (K i)ᶜ) := by simp [sigmaJoin, sigmaSum]

/-- De Morgan duality: `(sigmaSum K)ᶜ = sigmaJoin (fun i ↦ (K i)ᶜ)`. -/
@[simp]
theorem compl_sigmaSum (K : ∀ i, SimpleGraph (V i)) :
    (sigmaSum K)ᶜ = sigmaJoin (fun i ↦ (K i)ᶜ) := by simp [sigmaJoin, sigmaSum]

/-- The indexed complete join of edgeless graphs is `completeMultipartiteGraph V`. -/
@[simp]
theorem sigmaJoin_bot :
    sigmaJoin (fun i ↦ (⊥ : SimpleGraph (V i))) = completeMultipartiteGraph V := by
  ext ⟨i, u⟩ ⟨j, v⟩; simp [sigmaJoin_adj]

/-- Canonical graph embedding of `K i` into `sigmaSum K`. -/
def Embedding.sigmaSumIn (i : ι) : K i ↪g sigmaSum K := Embedding.sigmaLexFiber i

/-- Evaluation of `Embedding.sigmaSumIn i` at a fiber vertex `u : V i`. -/
@[simp]
theorem Embedding.sigmaSumIn_apply (i : ι) (u : V i) :
    (Embedding.sigmaSumIn i : K i ↪g sigmaSum K) u = ⟨i, u⟩ := rfl

/-- Canonical graph embedding of `K i` into `sigmaJoin K`. -/
def Embedding.sigmaJoinIn (i : ι) : K i ↪g sigmaJoin K := Embedding.sigmaLexFiber i

/-- Evaluation of `Embedding.sigmaJoinIn i` at a fiber vertex `u : V i`. -/
@[simp]
theorem Embedding.sigmaJoinIn_apply (i : ι) (u : V i) :
    (Embedding.sigmaJoinIn i : K i ↪g sigmaJoin K) u = ⟨i, u⟩ := rfl

/-- Fiberwise graph isomorphisms induce an isomorphism on indexed disjoint sums. -/
@[simps!]
def Iso.sigmaSumCongr (e : ∀ i, K i ≃g K' i) : sigmaSum K ≃g sigmaSum K' := Iso.sigmaLexCongr e

/-- Fiberwise graph isomorphisms induce an isomorphism on indexed complete joins. -/
@[simps!]
def Iso.sigmaJoinCongr (e : ∀ i, K i ≃g K' i) : sigmaJoin K ≃g sigmaJoin K' := Iso.sigmaLexCongr e

end SigmaLex

/-! ### 3. Induced Four-Vertex Paths and Cographs -/

section InducedP4

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Four vertices `(a, b, c, d)` in `G` form an induced four-vertex path `P₄` when `ab`, `bc`,
and `cd` are edges and `ac`, `bd`, and `ad` are non-edges. -/
def IsInducedP4 (G : SimpleGraph V) (a b c d : V) : Prop :=
  G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj b d ∧ ¬ G.Adj a d

/-- Definitional equality for `SimpleGraph.IsInducedP4`. -/
theorem isInducedP4_def (G : SimpleGraph V) (a b c d : V) :
    G.IsInducedP4 a b c d =
      (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj b d ∧ ¬ G.Adj a d) := rfl

/-- Logical characterization of `SimpleGraph.IsInducedP4`. -/
@[grind =]
theorem isInducedP4_iff {a b c d : V} :
    G.IsInducedP4 a b c d ↔
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj b d ∧ ¬ G.Adj a d := Iff.rfl

/-- Decidability of `IsInducedP4` when `G.Adj` is decidable. -/
instance instDecidableIsInducedP4 (G : SimpleGraph V) [DecidableRel G.Adj] (a b c d : V) :
    Decidable (G.IsInducedP4 a b c d) :=
  inferInstanceAs <| Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)

/-- First and second vertices of an induced `P₄` are distinct. -/
theorem IsInducedP4.ne_12 {a b c d : V} (h : G.IsInducedP4 a b c d) : a ≠ b := h.1.ne

/-- First and third vertices of an induced `P₄` are distinct. -/
theorem IsInducedP4.ne_13 {a b c d : V} (h : G.IsInducedP4 a b c d) : a ≠ c := by
  rintro rfl; exact h.2.2.2.2.2 h.2.2.1

/-- First and fourth vertices of an induced `P₄` are distinct. -/
theorem IsInducedP4.ne_14 {a b c d : V} (h : G.IsInducedP4 a b c d) : a ≠ d := by
  rintro rfl; exact h.2.2.2.1 h.2.2.1.symm

/-- Second and third vertices of an induced `P₄` are distinct. -/
theorem IsInducedP4.ne_23 {a b c d : V} (h : G.IsInducedP4 a b c d) : b ≠ c := h.2.1.ne

/-- Second and fourth vertices of an induced `P₄` are distinct. -/
theorem IsInducedP4.ne_24 {a b c d : V} (h : G.IsInducedP4 a b c d) : b ≠ d := by
  rintro rfl; exact h.2.2.2.2.2 h.1

/-- Third and fourth vertices of an induced `P₄` are distinct. -/
theorem IsInducedP4.ne_34 {a b c d : V} (h : G.IsInducedP4 a b c d) : c ≠ d := h.2.2.1.ne

/-- Reversing the vertex order of an induced `P₄` yields an induced `P₄`. -/
theorem IsInducedP4.reverse {a b c d : V} (h : G.IsInducedP4 a b c d) :
    G.IsInducedP4 d c b a := by
  rcases h with ⟨hab, hbc, hcd, hnac, hnbd, hnad⟩
  refine ⟨hcd.symm, hbc.symm, hab.symm, ?_, ?_, ?_⟩ <;> rwa [adj_comm]

private lemma isInducedP4_compl {a b c d : V} (h : G.IsInducedP4 a b c d) :
    Gᶜ.IsInducedP4 b d a c := by
  refine ⟨⟨h.ne_24, h.2.2.2.2.1⟩, ⟨h.ne_14.symm, fun hda ↦ h.2.2.2.2.2 hda.symm⟩,
    ⟨h.ne_13, h.2.2.2.1⟩, ?_, ?_, ?_⟩
  · simp [h.1.symm]
  · simp [h.2.2.1.symm]
  · simp [h.2.1]

/-- Self-complementarity of `P₄`: `(b, d, a, c)` forms an induced `P₄` in `Gᶜ` iff `(a, b, c, d)`
forms an induced `P₄` in `G`. -/
@[simp]
theorem isInducedP4_compl_iff {a b c d : V} :
    Gᶜ.IsInducedP4 b d a c ↔ G.IsInducedP4 a b c d := by
  refine ⟨fun h ↦ ?_, isInducedP4_compl⟩
  simpa only [compl_compl] using isInducedP4_compl (isInducedP4_compl (isInducedP4_compl h))

/-- Graph embeddings preserve induced four-vertex paths. -/
theorem IsInducedP4.map (f : G ↪g H) {a b c d : V} (h : G.IsInducedP4 a b c d) :
    H.IsInducedP4 (f a) (f b) (f c) (f d) := by simpa [isInducedP4_iff] using h

/-- An induced `P₄` on `(a, b, c, d)` yields a graph embedding `pathGraph 4 ↪g G` via
`![a, b, c, d]`. -/
@[simps]
def IsInducedP4.pathGraphFourEmbedding {a b c d : V} (h : G.IsInducedP4 a b c d) :
    pathGraph 4 ↪g G where
  toFun := ![a, b, c, d]
  inj' i j hij := by
    have h12 := h.ne_12; have h13 := h.ne_13; have h14 := h.ne_14
    have h23 := h.ne_23; have h24 := h.ne_24; have h34 := h.ne_34
    fin_cases i <;> fin_cases j <;> simp_all
  map_rel_iff' {i j} := by
    change G.Adj (![a, b, c, d] i) (![a, b, c, d] j) ↔ (pathGraph 4).Adj i j
    rcases h with ⟨hab, hbc, hcd, hnac, hnbd, hnad⟩
    have hba := hab.symm; have hcb := hbc.symm; have hdc := hcd.symm
    have hnca : ¬ G.Adj c a := fun x ↦ hnac x.symm
    have hndb : ¬ G.Adj d b := fun x ↦ hnbd x.symm
    have hnda : ¬ G.Adj d a := fun x ↦ hnad x.symm
    fin_cases i <;> fin_cases j <;> simp [pathGraph_adj, *]

/-- Every graph embedding `pathGraph 4 ↪g G` traces an induced `P₄` on `(e 0, e 1, e 2, e 3)`. -/
theorem IsInducedP4.of_pathGraphFourEmbedding (e : pathGraph 4 ↪g G) :
    G.IsInducedP4 (e 0) (e 1) (e 2) (e 3) := by simp [isInducedP4_iff, pathGraph_adj]

end InducedP4

section Cograph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- `IsInducedP4` characterization of `SimpleGraph.IsCograph`. -/
@[grind =]
theorem isCograph_iff_forall_not_isInducedP4 :
    G.IsCograph ↔ ∀ ⦃a b c d : V⦄, ¬ G.IsInducedP4 a b c d := by
  rw [isCograph_iff]
  exact ⟨fun ⟨hem⟩ _ _ _ _ hp ↦ hem hp.pathGraphFourEmbedding,
    fun h ↦ ⟨fun e ↦ h (IsInducedP4.of_pathGraphFourEmbedding e)⟩⟩

/-- A graph fails to be a cograph iff it admits four vertices forming an induced `P₄`. -/
theorem not_isCograph_iff_exists_isInducedP4 :
    ¬ G.IsCograph ↔ ∃ a b c d : V, G.IsInducedP4 a b c d := by
  rw [isCograph_iff_forall_not_isInducedP4]; push Not; rfl

/-- Every complete multipartite graph is a cograph. -/
theorem IsCompleteMultipartite.isCograph (hG : G.IsCompleteMultipartite) : G.IsCograph :=
  isCograph_iff_forall_not_isInducedP4.mpr fun a b _ d ⟨hab, _, _, _, hnbd, hnad⟩ ↦
    hG.trans b d a hnbd (fun h ↦ hnad h.symm) hab.symm

end Cograph

section ModularSubstitution

variable {ι : Type*} {V : ι → Type*} {H : SimpleGraph ι} {K : ∀ i, SimpleGraph (V i)}

/-- Modular substitution theorem: if `H` and all fiber graphs `K i` are cographs, then their
lexicographic sum `sigmaLex H K` is a cograph. -/
theorem IsCograph.sigmaLex (hH : H.IsCograph) (hK : ∀ i, (K i).IsCograph) :
    (sigmaLex H K).IsCograph := by
  rw [isCograph_iff_forall_not_isInducedP4]
  rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, c⟩ ⟨l, d⟩ ⟨hab, hbc, hcd, hnac, hnbd, hnad⟩
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k
    · subst hik
      by_cases hil : i = l
      · subst hil
        simp only [sigmaLex_adj_mk_same] at hab hbc hcd hnac hnbd hnad
        exact isCograph_iff_forall_not_isInducedP4.mp (hK i)
          ⟨hab, hbc, hcd, hnac, hnbd, hnad⟩
      · rw [sigmaLex_adj_mk_of_ne hil] at hcd hnad; exact hnad hcd
    · rw [sigmaLex_adj_mk_of_ne hik] at hbc hnac; exact hnac hbc
  · by_cases hjk : j = k
    · subst hjk; rw [sigmaLex_adj_mk_of_ne hij] at hab hnac; exact hnac hab
    · by_cases hkl : k = l
      · subst hkl; rw [sigmaLex_adj_mk_of_ne hjk] at hbc hnbd; exact hnbd hbc
      · rw [sigmaLex_adj_mk_of_ne hij] at hab
        rw [sigmaLex_adj_mk_of_ne hjk] at hbc
        rw [sigmaLex_adj_mk_of_ne hkl] at hcd
        have hik : i ≠ k := fun h ↦ by subst h; exact hnad ((sigmaLex_adj_mk_of_ne hkl).mpr hcd)
        have hjl : j ≠ l := fun h ↦ by subst h; exact hnad ((sigmaLex_adj_mk_of_ne hij).mpr hab)
        have hil : i ≠ l := fun h ↦ by
          subst h; exact hnbd ((sigmaLex_adj_mk_of_ne (Ne.symm hij)).mpr hab.symm)
        rw [sigmaLex_adj_mk_of_ne hik] at hnac
        rw [sigmaLex_adj_mk_of_ne hjl] at hnbd
        rw [sigmaLex_adj_mk_of_ne hil] at hnad
        exact isCograph_iff_forall_not_isInducedP4.mp hH ⟨hab, hbc, hcd, hnac, hnbd, hnad⟩

/-- When every fiber `V i` is nonempty, `sigmaLex H K` is a cograph iff `H` and all `K i` are
cographs. -/
theorem sigmaLex_isCograph_iff [∀ i, Nonempty (V i)] :
    (sigmaLex H K).IsCograph ↔ H.IsCograph ∧ ∀ i, (K i).IsCograph :=
  ⟨fun h ↦ ⟨(Embedding.sigmaLexBase fun i ↦ Classical.arbitrary (V i)).isCograph h,
    fun i ↦ (Embedding.sigmaLexFiber i).isCograph h⟩,
   fun ⟨hH, hK⟩ ↦ hH.sigmaLex hK⟩

/-- An indexed disjoint sum `sigmaSum K` is a cograph iff every summand `K i` is a cograph. -/
@[simp]
theorem sigmaSum_isCograph_iff : (sigmaSum K).IsCograph ↔ ∀ i, (K i).IsCograph :=
  ⟨fun h i ↦ (Embedding.sigmaLexFiber i).isCograph h, fun hK ↦ isCograph_bot.sigmaLex hK⟩

/-- An indexed complete join `sigmaJoin K` is a cograph iff every summand `K i` is a cograph. -/
@[simp]
theorem sigmaJoin_isCograph_iff : (sigmaJoin K).IsCograph ↔ ∀ i, (K i).IsCograph :=
  ⟨fun h i ↦ (Embedding.sigmaLexFiber i).isCograph h, fun hK ↦ isCograph_top.sigmaLex hK⟩

end ModularSubstitution

section BinaryCographClosure

variable {V ι : Type*} {G : SimpleGraph V}

/-- Relational blow-up criterion: if `f : V → ι` maps `G` into a cograph `H` so that distinct
fibers inherit adjacency from `H` and each fiber is a clique or independent set via `rclique`,
then `G` is a cograph. -/
theorem isCograph_of_adj_iff_rel {H : SimpleGraph ι} (f : V → ι) (rclique : ι → Prop)
    (hH : H.IsCograph)
    (hadj : ∀ ⦃u v : V⦄, u ≠ v →
      (G.Adj u v ↔ (f u ≠ f v ∧ H.Adj (f u) (f v)) ∨ (f u = f v ∧ rclique (f u)))) :
    G.IsCograph := by
  classical
  let K : ∀ _ : ι, SimpleGraph V := fun i ↦ if rclique i then ⊤ else ⊥
  let e : G ↪g sigmaLex H K :=
    { toFun := fun v ↦ ⟨f v, v⟩
      inj' := fun u v h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2
      map_rel_iff' := fun {u v} ↦ by
        change (sigmaLex H K).Adj ⟨f u, u⟩ ⟨f v, v⟩ ↔ G.Adj u v
        by_cases huv : u = v
        · subst huv; simp
        · rw [hadj huv]
          by_cases hfu : f u = f v
          · simp only [hfu, ne_eq, not_true_eq_false, false_and, true_and, false_or,
              sigmaLex_adj_mk_same, K]
            split_ifs with hr <;> simp [huv, hr]
          · simp [sigmaLex_adj, hfu] }
  refine e.isCograph (hH.sigmaLex fun i ↦ ?_)
  dsimp only [K]; split_ifs
  · exact isCograph_top
  · exact isCograph_bot

end BinaryCographClosure

/-! ### 4. Clopen Splitting, Seinsche's Dichotomy, Diameter Bound, and Sharpness Witnesses -/

section Seinsche

variable {V : Type*} {G : SimpleGraph V}

/-- When no edge of `G` crosses between `s : Set V` and `sᶜ`, `(Equiv.Set.sumCompl s).symm`
upgrades to a graph isomorphism `G ≃g G.induce s ⊕g G.induce sᶜ`. -/
noncomputable def clopenSumIso (G : SimpleGraph V) (s : Set V)
    (hno : ∀ ⦃u v : V⦄, u ∈ s → v ∉ s → ¬ G.Adj u v) :
    G ≃g G.induce s ⊕g G.induce sᶜ where
  toEquiv := by classical exact (Equiv.Set.sumCompl s).symm
  map_rel_iff' {u v} := by
    classical
    by_cases hu : u ∈ s <;> by_cases hv : v ∈ s
    · simp [Equiv.Set.sumCompl_symm_apply_of_mem, hu, hv]
    · simp [Equiv.Set.sumCompl_symm_apply_of_mem, Equiv.Set.sumCompl_symm_apply_of_notMem, hu, hv,
        hno hu hv]
    · have hvu : ¬ G.Adj u v := fun h ↦ hno hv hu h.symm
      simp [Equiv.Set.sumCompl_symm_apply_of_mem, Equiv.Set.sumCompl_symm_apply_of_notMem, hu, hv,
        hvu]
    · simp [Equiv.Set.sumCompl_symm_apply_of_notMem, hu, hv]

/-- On `u ∈ s`, `clopenSumIso G s hno` maps `u` into the left summand. -/
@[simp]
theorem clopenSumIso_apply_of_mem {s : Set V}
    (hno : ∀ ⦃u v : V⦄, u ∈ s → v ∉ s → ¬ G.Adj u v) {u : V} (hu : u ∈ s) :
    clopenSumIso G s hno u = Sum.inl ⟨u, hu⟩ := by
  classical exact Equiv.Set.sumCompl_symm_apply_of_mem hu

/-- On `u ∉ s`, `clopenSumIso G s hno` maps `u` into the right summand. -/
@[simp]
theorem clopenSumIso_apply_of_notMem {s : Set V}
    (hno : ∀ ⦃u v : V⦄, u ∈ s → v ∉ s → ¬ G.Adj u v) {u : V} (hu : u ∉ s) :
    clopenSumIso G s hno u = Sum.inr ⟨u, hu⟩ := by
  classical exact Equiv.Set.sumCompl_symm_apply_of_notMem hu

/-- The inverse of `clopenSumIso G s hno` sends left-summand vertices to their underlying value. -/
@[simp]
theorem clopenSumIso_symm_apply_inl {s : Set V}
    (hno : ∀ ⦃u v : V⦄, u ∈ s → v ∉ s → ¬ G.Adj u v) (u : s) :
    (clopenSumIso G s hno).symm (Sum.inl u) = u.1 := by
  classical change Equiv.Set.sumCompl s (Sum.inl u) = u.1; simp

/-- The inverse of `clopenSumIso G s hno` sends right-summand vertices to their underlying value. -/
@[simp]
theorem clopenSumIso_symm_apply_inr {s : Set V}
    (hno : ∀ ⦃u v : V⦄, u ∈ s → v ∉ s → ¬ G.Adj u v) (u : ↑sᶜ) :
    (clopenSumIso G s hno).symm (Sum.inr u) = u.1 := by
  classical change Equiv.Set.sumCompl s (Sum.inr u) = u.1; simp

/-- Every non-preconnected graph admits a proper nonempty clopen split `s` with no edges crossing
between `s` and `sᶜ`. -/
theorem exists_clopen_split_of_not_preconnected (h : ¬ G.Preconnected) :
    ∃ s : Set V, s.Nonempty ∧ sᶜ.Nonempty ∧ ∀ ⦃u v : V⦄, u ∈ s → v ∉ s → ¬ G.Adj u v := by
  simp only [Preconnected, not_forall] at h
  obtain ⟨u₀, v₀, hnr⟩ := h
  exact ⟨{w | G.Reachable u₀ w}, ⟨u₀, Reachable.rfl⟩, ⟨v₀, hnr⟩,
    fun _ _ hu hv hadj ↦ hv (hu.trans hadj.reachable)⟩

private lemma preconnected_induce_of_isInducedP4 {a b c d : V} (hp : G.IsInducedP4 a b c d)
    (s : Set V) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (hcov : ∀ x ∈ s, x = a ∨ x = b ∨ x = c ∨ x = d) :
    (G.induce s).Preconnected := by
  have h1 : (G.induce s).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hp.1
  have h2 : (G.induce s).Adj ⟨b, hb⟩ ⟨c, hc⟩ := hp.2.1
  have h3 : (G.induce s).Adj ⟨c, hc⟩ ⟨d, hd⟩ := hp.2.2.1
  let p : (G.induce s).Walk ⟨a, ha⟩ ⟨d, hd⟩ := Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))
  have hmem : ∀ x : s, x ∈ p.support := by
    rintro ⟨x, hx⟩; rcases hcov x hx with rfl | rfl | rfl | rfl <;> simp [p]
  exact fun x y ↦ p.reachable_of_mem_support (hmem x) (hmem y)

/-- Hereditary complement-reducibility characterization of finite cographs: a graph on a finite
vertex type is a cograph iff on every nontrivial `s : Set V`, `G.induce s` or `Gᶜ.induce s` fails
to be preconnected. -/
theorem isCograph_iff_forall_induce_not_preconnected [Finite V] :
    G.IsCograph ↔
      ∀ s : Set V, Nontrivial s → ¬ (G.induce s).Preconnected ∨ ¬ (Gᶜ.induce s).Preconnected := by
  constructor
  · intro hG s hs
    have h : ¬ (G.induce s).Preconnected ∨ ¬ (G.induce s)ᶜ.Preconnected :=
      (hG.induce s).not_preconnected_or_not_preconnected_compl
    rwa [compl_induce] at h
  · intro h
    rw [isCograph_iff_forall_not_isInducedP4]
    intro a b c d hp
    let s : Set V := {a, b, c, d}
    have ha : a ∈ s := by simp [s]
    have hb : b ∈ s := by simp [s]
    have hc : c ∈ s := by simp [s]
    have hd : d ∈ s := by simp [s]
    have hs : Nontrivial s := ⟨⟨a, ha⟩, ⟨b, hb⟩, fun heq ↦ hp.ne_12 (congrArg Subtype.val heq)⟩
    rcases h s hs with h1 | h2
    · exact h1 (preconnected_induce_of_isInducedP4 hp s ha hb hc hd
        fun x hx ↦ by simpa [s] using hx)
    · exact h2 (preconnected_induce_of_isInducedP4 (isInducedP4_compl_iff.mpr hp) s hb hd ha hc
        fun x hx ↦ by simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff] at hx; tauto)

/-- Every pair of reachable vertices in a cograph (on an arbitrary, possibly infinite, vertex type)
has extended graph distance at most `2`. -/
theorem IsCograph.edist_le_two_of_reachable (hG : G.IsCograph) {u v : V} (hr : G.Reachable u v) :
    G.edist u v ≤ 2 := by
  by_contra! hgt
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
  have hmin : ∀ q : G.Walk u v, p.length ≤ q.length := fun q ↦ by
    have hle : (p.length : ℕ∞) ≤ q.length := hp ▸ G.edist_le q
    exact_mod_cast hle
  cases p with
  | nil =>
    rw [← hp, Walk.length_nil, Nat.cast_zero] at hgt
    exact absurd hgt (by decide)
  | @cons _ b _ hab p1 =>
    cases p1 with
    | nil =>
      simp only [Walk.length_cons, Walk.length_nil, zero_add, Nat.cast_one] at hp
      rw [← hp] at hgt; exact absurd hgt (by decide)
    | @cons _ c _ hbc p2 =>
      cases p2 with
      | nil =>
        simp only [Walk.length_cons, Walk.length_nil, zero_add] at hp
        rw [← hp] at hgt; exact absurd hgt (by decide)
      | @cons _ d _ hcd p3 =>
        have hnot_ac : ¬ G.Adj u c := fun hac ↦ by
          have hq := hmin (Walk.cons hac (Walk.cons hcd p3))
          simp only [Walk.length_cons] at hq; omega
        have hnot_bd : ¬ G.Adj b d := fun hbd ↦ by
          have hq := hmin (Walk.cons hab (Walk.cons hbd p3))
          simp only [Walk.length_cons] at hq; omega
        have hnot_ad : ¬ G.Adj u d := fun had ↦ by
          have hq := hmin (Walk.cons had p3)
          simp only [Walk.length_cons] at hq; omega
        exact isCograph_iff_forall_not_isInducedP4.mp hG
          ⟨hab, hbc, hcd, hnot_ac, hnot_bd, hnot_ad⟩

end Seinsche

section Witnesses

/-- Infinite sharpness witness on `ℤ` for Seinsche's theorem: two distinct integers are adjacent
iff their minimum is even. -/
def intParityMinGraph : SimpleGraph ℤ where
  Adj x y := x ≠ y ∧ Even (min x y)
  symm := ⟨fun _ _ ⟨hne, hev⟩ ↦ ⟨hne.symm, by rwa [min_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional equality for `intParityMinGraph.Adj`. -/
theorem intParityMinGraph_def (x y : ℤ) :
    intParityMinGraph.Adj x y = (x ≠ y ∧ Even (min x y)) := rfl

/-- Logical characterization of adjacency in `intParityMinGraph`. -/
@[simp, grind =]
theorem intParityMinGraph_adj {x y : ℤ} :
    intParityMinGraph.Adj x y ↔ x ≠ y ∧ Even (min x y) := Iff.rfl

/-- `intParityMinGraph` is an infinite cograph. -/
theorem intParityMinGraph_isCograph : intParityMinGraph.IsCograph := by
  rw [isCograph_iff_forall_not_isInducedP4]
  intro a b c d h
  have hac := h.ne_13; have hbd := h.ne_24
  rcases h with ⟨⟨_, hev_ab⟩, ⟨_, hev_bc⟩, ⟨_, hev_cd⟩, hnac, hnbd, _⟩
  have hnod_ac : ¬ Even (min a c) := fun hev ↦ hnac ⟨hac, hev⟩
  have hnod_bd : ¬ Even (min b d) := fun hev ↦ hnbd ⟨hbd, hev⟩
  rcases le_total a b with hab_le | hba_le
  · rw [min_eq_left hab_le] at hev_ab
    have hca : c ≤ a := by
      by_contra! hac_lt; exact hnod_ac (by simpa [min_eq_left hac_lt.le] using hev_ab)
    have hev_c : Even c := by simpa [min_eq_right (hca.trans hab_le)] using hev_bc
    exact hnod_ac (by simpa [min_eq_right hca] using hev_c)
  · rw [min_eq_right hba_le] at hev_ab
    have hdb : d ≤ b := by
      by_contra! hbd_lt; exact hnod_bd (by simpa [min_eq_left hbd_lt.le] using hev_ab)
    rcases le_total c d with hcd_le | hdc_le
    · have hcb : c ≤ b := hcd_le.trans hdb
      have hev_c : Even c := by simpa [min_eq_right hcb] using hev_bc
      exact hnod_ac (by simpa [min_eq_right (hcb.trans hba_le)] using hev_c)
    · have hev_d : Even d := by simpa [min_eq_right hdc_le] using hev_cd
      exact hnod_bd (by simpa [min_eq_right hdb] using hev_d)

/-- `intParityMinGraph` is connected, witnessing half of the failure of Seinsche's dichotomy
without `[Finite V]`. -/
theorem intParityMinGraph_connected : intParityMinGraph.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; exact Reachable.rfl
  · by_cases hxpos : 0 < x
    · exact Adj.reachable ⟨Ne.symm hx, by simp [min_eq_left hxpos.le]⟩
    · let m : ℤ := 2 * x - 2
      have hm_lt_x : m < x := by omega
      have hm_lt_0 : m < 0 := by omega
      have hevm : Even m := ⟨x - 1, by omega⟩
      have h0m : intParityMinGraph.Adj 0 m :=
        ⟨by omega, by simpa [min_eq_right hm_lt_0.le] using hevm⟩
      have hmx : intParityMinGraph.Adj m x :=
        ⟨by omega, by simpa [min_eq_left hm_lt_x.le] using hevm⟩
      exact h0m.reachable.trans hmx.reachable

/-- `intParityMinGraphᶜ` is also connected, completing the infinite sharpness counterexample for
Seinsche's dichotomy. -/
theorem intParityMinGraph_compl_connected : intParityMinGraphᶜ.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨1, fun x ↦ ?_⟩
  by_cases hx : x = 1
  · subst hx; exact Reachable.rfl
  · let m : ℤ := 2 * min 0 x - 1
    have hm_lt_1 : m < 1 := by omega
    have hm_lt_x : m < x := by omega
    have hnot_evm : ¬ Even m := by rintro ⟨k, hk⟩; omega
    have h1m : intParityMinGraphᶜ.Adj 1 m :=
      ⟨by omega, by simp [min_eq_right hm_lt_1.le, hnot_evm]⟩
    have hmx : intParityMinGraphᶜ.Adj m x :=
      ⟨by omega, by simp [min_eq_left hm_lt_x.le, hnot_evm]⟩
    exact h1m.reachable.trans hmx.reachable

/-- Nontrivial positive witness on `Fin 4`: there exists a cograph on four vertices with edges and
non-edges (`cycleGraph 4`). -/
theorem exists_isCograph_fin_four : ∃ G : SimpleGraph (Fin 4), G ≠ ⊥ ∧ G ≠ ⊤ ∧ G.IsCograph := by
  refine ⟨cycleGraph 4, ?_, ?_, isCograph_cycleGraph_four⟩
  · intro h
    have hadj : (cycleGraph 4).Adj 0 1 := by decide
    rw [h] at hadj; exact hadj
  · intro h
    have hnadj : ¬ (cycleGraph 4).Adj 0 2 := by decide
    rw [h] at hnadj; exact hnadj (by decide)

/-- Nontrivial negative witness on `Fin 4`: there exists a simple graph on four vertices that is
not a cograph (`pathGraph 4`). -/
theorem exists_not_isCograph_fin_four : ∃ G : SimpleGraph (Fin 4), ¬ G.IsCograph :=
  ⟨pathGraph 4, not_isCograph_pathGraph_four⟩

end Witnesses

end SimpleGraph
