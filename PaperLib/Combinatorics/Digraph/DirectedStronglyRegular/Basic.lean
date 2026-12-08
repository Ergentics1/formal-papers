module

public import PaperLib.Combinatorics.AssociationScheme.Defs
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

/-!
# Directed Strongly Regular Graphs: Foundations, Matrix Characterizations, and Symmetries

Foundational combinatorial and algebraic theory of directed strongly regular graphs (DSRGs),
introduced by Duval (1988) as a directed generalization of strongly regular graphs, built on
`PaperLib.Combinatorics.Digraph`, `PaperLib.Combinatorics.AssociationScheme.Defs`, and
`Mathlib.Combinatorics.SimpleGraph.StronglyRegular`. Covers loopless complementation
(`PaperLib.Digraph.looplessCompl`), DSRG and proper DSRG predicates, matrix and multiplicative
span-closure characterizations, arc-reversal and isomorphism invariance, DSRG complementation,
fundamental parameter identities and bounds, the `SimpleGraph.IsSRGWith` bridge (`t = k`),
orientation characterization (`t = 0`), and `[Nontrivial]` witnesses across all four regimes under
standard Lean axioms.

## Main definitions

- `PaperLib.Digraph.looplessCompl`, `PaperLib.Digraph.Iso.looplessCompl`: loopless complement of
  a digraph and isomorphism transport.
- `PaperLib.Digraph.IsDSRGWith`, `PaperLib.Digraph.IsDSRG`,
  `PaperLib.Digraph.IsProperDSRGWith`, `PaperLib.Digraph.IsProperDSRG`: DSRG and proper DSRG
  predicates.
- `PaperLib.Digraph.dsrgSix`, `PaperLib.Digraph.directedCycleThree`,
  `PaperLib.Digraph.directedCycleFour`: concrete finite digraph witnesses.

## Main results

- `PaperLib.Digraph.adjMatrix_mul_adjMatrix_apply`,
  `PaperLib.Digraph.isDSRGWith_iff_adjMatrix_sq_ring`,
  `PaperLib.Digraph.isDSRGWith_iff_adjMatrix_sq`,
  `PaperLib.Digraph.isDSRGWith_iff_adjMatrix_sq_complex`,
  `PaperLib.Digraph.isDSRG_iff_subalgebra_span`: matrix and span-closure characterizations.
- `PaperLib.Digraph.IsDSRGWith.reverse`, `PaperLib.Digraph.isDSRGWith_reverse_iff`,
  `PaperLib.Digraph.Iso.isDSRGWith_iff`, `PaperLib.Digraph.IsDSRGWith.looplessCompl`,
  `PaperLib.Digraph.IsDSRGWith.two_mul_k_lt_or_compl`,
  `PaperLib.Digraph.IsProperDSRGWith.looplessCompl_of_lt`,
  `PaperLib.Digraph.IsProperDSRGWith.looplessCompl_of_two_mul_lt`: reversal, isomorphism, and
  complementation symmetries.
- `PaperLib.Digraph.IsDSRGWith.t_le_k`, `PaperLib.Digraph.IsDSRGWith.two_mul_k_sub_t_le`,
  `PaperLib.Digraph.IsDSRGWith.k_sq_eq`, `PaperLib.Digraph.IsDSRGWith.mu_pos_of_t_lt_k`,
  `PaperLib.Digraph.IsDSRGWith.lt_pred_card_of_t_lt_k`,
  `PaperLib.Digraph.IsDSRGWith.t_eq_k_iff_isSymmetric`,
  `PaperLib.Digraph.IsDSRGWith.t_eq_zero_iff_isOriented`,
  `PaperLib.Digraph.toDigraph_isDSRGWith_iff_isSRGWith`,
  `PaperLib.Digraph.isDSRGWith_t_eq_k_iff_isSRGWith`: parameter identities, bounds, and the
  strongly regular graph bridge.
- `PaperLib.Digraph.isProperDSRGWith_dsrgSix`,
  `PaperLib.Digraph.isDSRGWith_toDigraph_cycleGraph_four`,
  `PaperLib.Digraph.isDSRGWith_directedCycleThree`,
  `PaperLib.Digraph.not_isDSRG_directedCycleFour`: concrete regime-separating witnesses.

## References

- A. M. Duval, *A directed graph version of strongly regular graphs*, J. Combin. Theory Ser. A
  **47** (1988), 71–100, doi:10.1016/0097-3165(88)90043-x.
- M. Klin, A. Munemasa, M. Muzychuk, and P.-H. Zieschang, *Directed strongly regular graphs
  obtained from coherent algebras*, Linear Algebra Appl. **377** (2004), 83–109,
  doi:10.1016/j.laa.2003.06.020.
- L. K. Jørgensen, *Non-existence of directed strongly regular graphs*, Discrete Math. **264**
  (2003), 111–126, doi:10.1016/s0012-365x(02)00555-1.
- C. Godsil and G. Royle, *Algebraic Graph Theory*, Springer, New York, 2001,
  doi:10.1007/978-1-4613-0163-9.
-/

public section

open AssociationScheme Finset Function
open scoped Matrix

namespace PaperLib.Digraph

open _root_.Digraph

private lemma ncard_compl_eq {V : Type*} [Fintype V] (s : Set V) :
    sᶜ.ncard = Fintype.card V - s.ncard := by
  have h := Set.ncard_union_eq (disjoint_compl_left : Disjoint sᶜ s)
    (Set.toFinite sᶜ) (Set.toFinite s)
  rw [Set.compl_union_self, Set.ncard_univ, Nat.card_eq_fintype_card] at h; omega

/-! ### 1. Loopless Complementation -/

section LooplessCompl
variable {V W : Type*}

/-- The loopless complement of a digraph `D`, having an arc `(u, v)` iff `u ≠ v ∧ ¬ D.Adj u v`. -/
@[expose] def looplessCompl (D : _root_.Digraph V) : _root_.Digraph V := Dᶜ \ diagDigraph V

lemma looplessCompl_def (D : _root_.Digraph V) : looplessCompl D = Dᶜ \ diagDigraph V := rfl

@[simp, grind =] theorem looplessCompl_adj (D : _root_.Digraph V) (u v : V) :
    (looplessCompl D).Adj u v ↔ u ≠ v ∧ ¬ D.Adj u v := and_comm

@[simp] theorem isLoopless_looplessCompl (D : _root_.Digraph V) :
    (looplessCompl D).IsLoopless :=
  fun _ h ↦ h.2 rfl

@[simp] theorem looplessCompl_looplessCompl_eq_loopless (D : _root_.Digraph V) :
    looplessCompl (looplessCompl D) = D.loopless := by
  ext u v; simp only [looplessCompl_adj, loopless_adj, not_and, Classical.not_not]
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨h hne, hne⟩, fun ⟨huv, hne⟩ ↦ ⟨hne, fun _ ↦ huv⟩⟩

/-- On a loopless digraph `D`, `PaperLib.Digraph.looplessCompl` is an involution. -/
theorem looplessCompl_looplessCompl {D : _root_.Digraph V} (h : D.IsLoopless) :
    looplessCompl (looplessCompl D) = D := by
  rw [looplessCompl_looplessCompl_eq_loopless, isLoopless_iff_loopless_eq.mp h]

@[simp] theorem reverse_looplessCompl (D : _root_.Digraph V) :
    (looplessCompl D).reverse = looplessCompl D.reverse := by
  rw [looplessCompl_def, reverse_sdiff, reverse_compl, reverse_diagDigraph, looplessCompl_def]

@[simp] theorem looplessCompl_bot :
    looplessCompl (⊥ : _root_.Digraph V) = (⊤ : _root_.Digraph V).loopless := by
  ext u v; simp

@[simp] theorem looplessCompl_loopless_top :
    looplessCompl (⊤ : _root_.Digraph V).loopless = ⊥ := by
  ext u v; simp

@[simp] theorem looplessCompl_toDigraph (G : SimpleGraph V) :
    looplessCompl G.toDigraph = Gᶜ.toDigraph := by ext u v; simp [SimpleGraph.compl_adj]

/-- The loopless complement of a symmetric digraph is symmetric. -/
theorem IsSymmetric.looplessCompl {D : _root_.Digraph V} (h : D.IsSymmetric) :
    (looplessCompl D).IsSymmetric :=
  fun _ _ huv ↦ (looplessCompl_adj D _ _).mpr ⟨Ne.symm huv.2, fun hvu ↦ huv.1 (h hvu)⟩

/-- Out-neighborhood of a vertex in the loopless complement `looplessCompl D`. -/
theorem outNeighborSet_looplessCompl (D : _root_.Digraph V) (u : V) :
    (looplessCompl D).outNeighborSet u = (D.outNeighborSet u)ᶜ \ {u} := by
  ext v; simp [ne_comm, and_comm]

/-- In-neighborhood of a vertex in the loopless complement `looplessCompl D`. -/
theorem inNeighborSet_looplessCompl (D : _root_.Digraph V) (u : V) :
    (looplessCompl D).inNeighborSet u = (D.inNeighborSet u)ᶜ \ {u} := by ext v; simp [and_comm]

/-- Outdegree of a vertex in the loopless complement of a finite loopless digraph. -/
theorem outDegree_looplessCompl [Fintype V] {D : _root_.Digraph V} (h : D.IsLoopless) (u : V) :
    (looplessCompl D).outDegree u = Fintype.card V - 1 - D.outDegree u := by
  have heq : (looplessCompl D).outNeighborSet u = (insert u (D.outNeighborSet u))ᶜ := by
    ext v; simp [ne_comm]
  rw [outDegree_eq_ncard, outDegree_eq_ncard, heq, ncard_compl_eq,
    Set.ncard_insert_of_notMem (h.not_adj_self u) (Set.toFinite _)]; omega

/-- Indegree of a vertex in the loopless complement of a finite loopless digraph. -/
theorem inDegree_looplessCompl [Fintype V] {D : _root_.Digraph V} (h : D.IsLoopless) (u : V) :
    (looplessCompl D).inDegree u = Fintype.card V - 1 - D.inDegree u := by
  rw [← outDegree_reverse, reverse_looplessCompl,
    outDegree_looplessCompl (isLoopless_reverse_iff.mpr h) u, outDegree_reverse]

/-- The loopless complement of a finite loopless `k`-regular digraph is `(card V - 1 - k)`-regular.
-/
theorem IsRegularOfDegree.looplessCompl [Fintype V] {D : _root_.Digraph V} {k : ℕ}
    (hloop : D.IsLoopless) (hreg : D.IsRegularOfDegree k) :
    (looplessCompl D).IsRegularOfDegree (Fintype.card V - 1 - k) := fun u ↦
  ⟨by rw [outDegree_looplessCompl hloop u, hreg.outDegree_eq u],
    by rw [inDegree_looplessCompl hloop u, hreg.inDegree_eq u]⟩

/-- Adjacency matrix of the loopless complement of a loopless digraph: `Ā = J - I - A`. -/
theorem adjMatrix_looplessCompl {D : _root_.Digraph V} (h : D.IsLoopless) (R : Type*) [Ring R]
    [DecidableEq V] : adjMatrix (looplessCompl D) R = allOnes V R - 1 - adjMatrix D R := by
  classical
  ext u v; simp only [adjMatrix_apply, looplessCompl_adj, Matrix.sub_apply, allOnes_apply,
    Matrix.one_apply]
  by_cases huv : u = v
  · subst huv; simp [h.not_adj_self u]
  · by_cases hadj : D.Adj u v <;> simp [huv, hadj]

/-- Transport a digraph isomorphism `φ : D.Iso E` to an isomorphism between loopless complements. -/
@[expose] def Iso.looplessCompl {D : _root_.Digraph V} {E : _root_.Digraph W} (φ : D.Iso E) :
    (looplessCompl D).Iso (looplessCompl E) where
  toEquiv := φ.toEquiv
  map_rel_iff' := fun {u v} ↦ by
    simp only [looplessCompl_adj, RelIso.coe_fn_toEquiv, ne_eq, φ.injective.eq_iff, φ.map_rel_iff]

@[simp] theorem Iso.looplessCompl_apply {D : _root_.Digraph V} {E : _root_.Digraph W}
    (φ : D.Iso E) (v : V) : Iso.looplessCompl φ v = φ v := rfl

@[simp] theorem Iso.looplessCompl_symm_apply {D : _root_.Digraph V} {E : _root_.Digraph W}
    (φ : D.Iso E) (w : W) : (Iso.looplessCompl φ).symm w = φ.symm w := rfl

end LooplessCompl

/-! ### 2. Directed Strongly Regular Graph Definitions and Accessors -/

section Definitions
variable {V : Type*} [Fintype V]

/-- A finite digraph `D` on `V` is a directed strongly regular graph with parameters
`(v, k, t, l, μ)` if `Fintype.card V = v`, `D` is loopless and `k`-regular, every vertex `x` lies
in `t` directed `2`-cycles `(x, z, x)`, every adjacent pair `(x, y)` has `l` directed `2`-walks
from `x` to `y`, and every distinct non-adjacent pair `(x, y)` has `μ` directed `2`-walks from
`x` to `y`. -/
@[expose] def IsDSRGWith (D : _root_.Digraph V) (v k t l μ : ℕ) : Prop :=
  Fintype.card V = v ∧ D.IsLoopless ∧ D.IsRegularOfDegree k ∧
    (∀ x, (D.outNeighborSet x ∩ D.inNeighborSet x).ncard = t) ∧
    (∀ x y, x ≠ y → D.Adj x y → (D.outNeighborSet x ∩ D.inNeighborSet y).ncard = l) ∧
    (∀ x y, x ≠ y → ¬ D.Adj x y → (D.outNeighborSet x ∩ D.inNeighborSet y).ncard = μ)

lemma isDSRGWith_def (D : _root_.Digraph V) (v k t l μ : ℕ) :
    IsDSRGWith D v k t l μ =
      (Fintype.card V = v ∧ D.IsLoopless ∧ D.IsRegularOfDegree k ∧
        (∀ x, (D.outNeighborSet x ∩ D.inNeighborSet x).ncard = t) ∧
        (∀ x y, x ≠ y → D.Adj x y → (D.outNeighborSet x ∩ D.inNeighborSet y).ncard = l) ∧
        (∀ x y, x ≠ y → ¬ D.Adj x y → (D.outNeighborSet x ∩ D.inNeighborSet y).ncard = μ)) := rfl

@[grind =] theorem isDSRGWith_iff {D : _root_.Digraph V} {v k t l μ : ℕ} :
    IsDSRGWith D v k t l μ ↔
      Fintype.card V = v ∧ D.IsLoopless ∧ D.IsRegularOfDegree k ∧
        (∀ x, (D.outNeighborSet x ∩ D.inNeighborSet x).ncard = t) ∧
        (∀ x y, x ≠ y → D.Adj x y → (D.outNeighborSet x ∩ D.inNeighborSet y).ncard = l) ∧
        (∀ x y, x ≠ y → ¬ D.Adj x y → (D.outNeighborSet x ∩ D.inNeighborSet y).ncard = μ) := .rfl

/-- A finite digraph `D` is a directed strongly regular graph if `IsDSRGWith D v k t l μ` holds
for some parameters `(v, k, t, l, μ)`. -/
@[expose] def IsDSRG (D : _root_.Digraph V) : Prop := ∃ v k t l μ, IsDSRGWith D v k t l μ

lemma isDSRG_def (D : _root_.Digraph V) : IsDSRG D = ∃ v k t l μ, IsDSRGWith D v k t l μ := rfl

@[grind =] theorem isDSRG_iff {D : _root_.Digraph V} :
    IsDSRG D ↔ ∃ v k t l μ, IsDSRGWith D v k t l μ := .rfl

/-- A finite digraph `D` is a *proper* DSRG with parameters `(v, k, t, l, μ)` if
`IsDSRGWith D v k t l μ` and `0 < t < k` (neither oriented nor symmetric). -/
@[expose] def IsProperDSRGWith (D : _root_.Digraph V) (v k t l μ : ℕ) : Prop :=
  IsDSRGWith D v k t l μ ∧ 0 < t ∧ t < k

lemma isProperDSRGWith_def (D : _root_.Digraph V) (v k t l μ : ℕ) :
    IsProperDSRGWith D v k t l μ = (IsDSRGWith D v k t l μ ∧ 0 < t ∧ t < k) := rfl

@[grind =] theorem isProperDSRGWith_iff {D : _root_.Digraph V} {v k t l μ : ℕ} :
    IsProperDSRGWith D v k t l μ ↔ IsDSRGWith D v k t l μ ∧ 0 < t ∧ t < k := .rfl

/-- A finite digraph `D` is a proper DSRG if `IsProperDSRGWith D v k t l μ` holds for some
`(v, k, t, l, μ)`. -/
@[expose] def IsProperDSRG (D : _root_.Digraph V) : Prop :=
  ∃ v k t l μ, IsProperDSRGWith D v k t l μ

lemma isProperDSRG_def (D : _root_.Digraph V) :
    IsProperDSRG D = ∃ v k t l μ, IsProperDSRGWith D v k t l μ := rfl

@[grind =] theorem isProperDSRG_iff {D : _root_.Digraph V} :
    IsProperDSRG D ↔ ∃ v k t l μ, IsProperDSRGWith D v k t l μ := .rfl

section Accessors
variable {D : _root_.Digraph V} {v k t l μ : ℕ}

theorem IsDSRGWith.card_eq (h : IsDSRGWith D v k t l μ) : Fintype.card V = v := h.1

theorem IsDSRGWith.isLoopless (h : IsDSRGWith D v k t l μ) : D.IsLoopless := h.2.1

theorem IsDSRGWith.isRegularOfDegree (h : IsDSRGWith D v k t l μ) : D.IsRegularOfDegree k :=
  h.2.2.1

theorem IsDSRGWith.outDegree_eq (h : IsDSRGWith D v k t l μ) (x : V) : D.outDegree x = k :=
  h.isRegularOfDegree.outDegree_eq x

theorem IsDSRGWith.inDegree_eq (h : IsDSRGWith D v k t l μ) (x : V) : D.inDegree x = k :=
  h.isRegularOfDegree.inDegree_eq x

theorem IsDSRGWith.ncard_outNeighborSet_eq (h : IsDSRGWith D v k t l μ) (x : V) :
    (D.outNeighborSet x).ncard = k := by rw [← outDegree_eq_ncard, h.outDegree_eq x]

theorem IsDSRGWith.ncard_inNeighborSet_eq (h : IsDSRGWith D v k t l μ) (x : V) :
    (D.inNeighborSet x).ncard = k := by rw [← inDegree_eq_ncard, h.inDegree_eq x]

theorem IsDSRGWith.ncard_inter_self (h : IsDSRGWith D v k t l μ) (x : V) :
    (D.outNeighborSet x ∩ D.inNeighborSet x).ncard = t := h.2.2.2.1 x

theorem IsDSRGWith.ncard_inter_of_adj (h : IsDSRGWith D v k t l μ) {x y : V} (hxy : D.Adj x y) :
    (D.outNeighborSet x ∩ D.inNeighborSet y).ncard = l :=
  h.2.2.2.2.1 x y (h.isLoopless.ne_of_adj hxy) hxy

theorem IsDSRGWith.ncard_inter_of_not_adj (h : IsDSRGWith D v k t l μ) {x y : V} (hne : x ≠ y)
    (hxy : ¬ D.Adj x y) : (D.outNeighborSet x ∩ D.inNeighborSet y).ncard = μ :=
  h.2.2.2.2.2 x y hne hxy

/-- A `(v, k, t, l, μ)`-DSRG is a DSRG. -/
theorem IsDSRGWith.isDSRG (h : IsDSRGWith D v k t l μ) : IsDSRG D := ⟨v, k, t, l, μ, h⟩

/-- A `(v, k, t, l, μ)`-DSRG with `0 < v` has a nonempty vertex type. -/
theorem IsDSRGWith.nonempty_of_pos (h : IsDSRGWith D v k t l μ) (hv : 0 < v) : Nonempty V :=
  Fintype.card_pos_iff.mp (h.card_eq.symm ▸ hv)

/-- A `(v, k, t, l, μ)`-DSRG on a nonempty vertex type satisfies `0 < v`. -/
theorem IsDSRGWith.v_pos [Nonempty V] (h : IsDSRGWith D v k t l μ) : 0 < v :=
  h.card_eq ▸ Fintype.card_pos

theorem IsProperDSRGWith.isDSRGWith (h : IsProperDSRGWith D v k t l μ) :
    IsDSRGWith D v k t l μ := h.1

theorem IsProperDSRGWith.t_pos (h : IsProperDSRGWith D v k t l μ) : 0 < t := h.2.1

theorem IsProperDSRGWith.t_lt_k (h : IsProperDSRGWith D v k t l μ) : t < k := h.2.2

/-- In a proper `(v, k, t, l, μ)`-DSRG, the regularity degree satisfies `0 < k`. -/
theorem IsProperDSRGWith.k_pos (h : IsProperDSRGWith D v k t l μ) : 0 < k := h.t_pos.trans h.t_lt_k

/-- A proper `(v, k, t, l, μ)`-DSRG is a proper DSRG. -/
theorem IsProperDSRGWith.isProperDSRG (h : IsProperDSRGWith D v k t l μ) : IsProperDSRG D :=
  ⟨v, k, t, l, μ, h⟩

/-- Every proper DSRG is a DSRG. -/
theorem IsProperDSRG.isDSRG (h : IsProperDSRG D) : IsDSRG D :=
  let ⟨v, k, t, l, μ, h'⟩ := h; ⟨v, k, t, l, μ, h'.isDSRGWith⟩
end Accessors

/-- The empty digraph `⊥` on `V` is a DSRG with parameters `(card V, 0, 0, l, 0)` for any `l`. -/
theorem isDSRGWith_bot (l : ℕ) : IsDSRGWith (⊥ : _root_.Digraph V) (Fintype.card V) 0 0 l 0 :=
  ⟨rfl, isLoopless_bot, isRegularOfDegree_bot_zero, fun _ ↦ by simp, fun _ _ _ h ↦ h.elim,
    fun _ _ _ _ ↦ by simp⟩

/-- The complete loopless digraph `(⊤ : Digraph V).loopless` is a DSRG with parameters
`(card V, card V - 1, card V - 1, card V - 2, μ)` for any `μ`. -/
theorem isDSRGWith_loopless_top (μ : ℕ) :
    IsDSRGWith (⊤ : _root_.Digraph V).loopless (Fintype.card V) (Fintype.card V - 1)
      (Fintype.card V - 1) (Fintype.card V - 2) μ := by
  have hout : ∀ x : V, (⊤ : _root_.Digraph V).loopless.outNeighborSet x = ({x} : Set V)ᶜ :=
    fun x ↦ by ext y; simp [ne_comm]
  have hin : ∀ x : V, (⊤ : _root_.Digraph V).loopless.inNeighborSet x = ({x} : Set V)ᶜ :=
    fun x ↦ by ext y; simp
  have hdeg : ∀ x : V, ({x} : Set V)ᶜ.ncard = Fintype.card V - 1 := fun x ↦ by
    rw [ncard_compl_eq, Set.ncard_singleton]
  refine ⟨rfl, isLoopless_loopless ⊤,
    fun x ↦ by rw [outDegree_eq_ncard, inDegree_eq_ncard, hout, hin]; exact ⟨hdeg x, hdeg x⟩,
    fun x ↦ by rw [hout, hin, Set.inter_self, hdeg],
    fun x y hxy _ ↦ by
      rw [hout, hin, ← Set.compl_union, ncard_compl_eq, Set.union_comm, Set.singleton_union,
        Set.ncard_insert_of_notMem (by simpa using hxy.symm) (Set.toFinite _), Set.ncard_singleton],
    fun x y hxy hna ↦ (hna ⟨trivial, hxy⟩).elim⟩

end Definitions

/-! ### 3. Matrix Equations and Span-Closure Characterization -/

/-- The square of the all-ones matrix is `(Fintype.card V) • J`. -/
theorem allOnes_mul_allOnes (V R : Type*) [Fintype V] [Semiring R] :
    allOnes V R * allOnes V R = (Fintype.card V : R) • allOnes V R := by
  ext x y; simp [Matrix.mul_apply]

section MatrixCharacterizations
variable {V : Type*} [Fintype V]

/-- Entry `(x, y)` of `A * A` counts directed `2`-walks from `x` to `y`, i.e.,
`(D.outNeighborSet x ∩ D.inNeighborSet y).ncard`. -/
theorem adjMatrix_mul_adjMatrix_apply (D : _root_.Digraph V) (R : Type*) [Semiring R] (x y : V) :
    (adjMatrix D R * adjMatrix D R) x y =
      ((D.outNeighborSet x ∩ D.inNeighborSet y).ncard : R) := by
  classical
  have hncard : (D.outNeighborSet x ∩ D.inNeighborSet y).ncard =
      #(univ.filter fun z : V ↦ D.Adj x z ∧ D.Adj z y) := by
    rw [← Set.ncard_coe_finset]; exact congrArg Set.ncard (by ext z; simp)
  rw [hncard, Matrix.mul_apply, card_filter, Nat.cast_sum]
  exact sum_congr rfl fun z _ ↦ by simp only [adjMatrix_apply]; split_ifs <;> simp_all

theorem adjMatrix_mul_allOnes_apply (D : _root_.Digraph V) (R : Type*) [Semiring R] (x y : V) :
    (adjMatrix D R * allOnes V R) x y = (D.outDegree x : R) := by
  simp only [Matrix.mul_apply, allOnes_apply, mul_one, sum_adjMatrix_row]

theorem allOnes_mul_adjMatrix_apply (D : _root_.Digraph V) (R : Type*) [Semiring R] (x y : V) :
    (allOnes V R * adjMatrix D R) x y = (D.inDegree y : R) := by
  simp only [Matrix.mul_apply, allOnes_apply, one_mul, sum_adjMatrix_col]

/-- For a `k`-regular digraph `D`, `A * J = k • J` over any semiring `R`. -/
theorem IsRegularOfDegree.adjMatrix_mul_allOnes {D : _root_.Digraph V} {k : ℕ}
    (h : D.IsRegularOfDegree k) (R : Type*) [Semiring R] :
    adjMatrix D R * allOnes V R = (k : R) • allOnes V R := by
  ext x y; simp [adjMatrix_mul_allOnes_apply, h.outDegree_eq x]

/-- For a `k`-regular digraph `D`, `J * A = k • J` over any semiring `R`. -/
theorem IsRegularOfDegree.allOnes_mul_adjMatrix {D : _root_.Digraph V} {k : ℕ}
    (h : D.IsRegularOfDegree k) (R : Type*) [Semiring R] :
    allOnes V R * adjMatrix D R = (k : R) • allOnes V R := by
  ext x y; simp [allOnes_mul_adjMatrix_apply, h.inDegree_eq y]

/-- Over a characteristic-zero semiring `R`, `k`-regularity is equivalent to `A * J = k • J` and
`J * A = k • J`. -/
theorem isRegularOfDegree_iff_adjMatrix_mul_allOnes {D : _root_.Digraph V} {k : ℕ} (R : Type*)
    [Semiring R] [CharZero R] :
    D.IsRegularOfDegree k ↔
      adjMatrix D R * allOnes V R = (k : R) • allOnes V R ∧
        allOnes V R * adjMatrix D R = (k : R) • allOnes V R := by
  refine ⟨fun h ↦ ⟨IsRegularOfDegree.adjMatrix_mul_allOnes h R,
    IsRegularOfDegree.allOnes_mul_adjMatrix h R⟩, fun ⟨hL, hR⟩ x ↦ ?_⟩
  have h1 := congr_fun (congr_fun hL x) x; have h2 := congr_fun (congr_fun hR x) x
  simp only [adjMatrix_mul_allOnes_apply, allOnes_mul_adjMatrix_apply, Matrix.smul_apply,
    allOnes_apply, smul_eq_mul, mul_one, Nat.cast_inj] at h1 h2
  exact ⟨h1, h2⟩

/-- For a `(v, k, t, l, μ)`-DSRG `D`, `A * J = k • J` over any semiring `R`. -/
theorem IsDSRGWith.adjMatrix_mul_allOnes {D : _root_.Digraph V} {v k t l μ : ℕ}
    (h : IsDSRGWith D v k t l μ) (R : Type*) [Semiring R] :
    adjMatrix D R * allOnes V R = (k : R) • allOnes V R :=
  IsRegularOfDegree.adjMatrix_mul_allOnes h.isRegularOfDegree R

/-- For a `(v, k, t, l, μ)`-DSRG `D`, `J * A = k • J` over any semiring `R`. -/
theorem IsDSRGWith.allOnes_mul_adjMatrix {D : _root_.Digraph V} {v k t l μ : ℕ}
    (h : IsDSRGWith D v k t l μ) (R : Type*) [Semiring R] :
    allOnes V R * adjMatrix D R = (k : R) • allOnes V R :=
  IsRegularOfDegree.allOnes_mul_adjMatrix h.isRegularOfDegree R

/-- Quadratic adjacency matrix equation `A * A = t • I + l • A + μ • (J - I - A)` of a DSRG over
any ring `R`. -/
theorem IsDSRGWith.adjMatrix_sq [DecidableEq V] {D : _root_.Digraph V} {v k t l μ : ℕ}
    (h : IsDSRGWith D v k t l μ) (R : Type*) [Ring R] :
    adjMatrix D R * adjMatrix D R =
      (t : R) • (1 : Matrix V V R) + (l : R) • adjMatrix D R +
        (μ : R) • (allOnes V R - 1 - adjMatrix D R) := by
  classical
  ext x y; rw [adjMatrix_mul_adjMatrix_apply]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    allOnes_apply, adjMatrix_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy; simp [h.isLoopless.not_adj_self x, h.ncard_inter_self x]
  · by_cases hadj : D.Adj x y
    · simp [hxy, hadj, h.ncard_inter_of_adj hadj]
    · simp [hxy, hadj, h.ncard_inter_of_not_adj hxy hadj]

/-- Power-of-two form of the DSRG adjacency matrix equation over any ring `R`. -/
theorem IsDSRGWith.adjMatrix_pow_two [DecidableEq V] {D : _root_.Digraph V} {v k t l μ : ℕ}
    (h : IsDSRGWith D v k t l μ) (R : Type*) [Ring R] :
    adjMatrix D R ^ 2 = (t : R) • (1 : Matrix V V R) + (l : R) • adjMatrix D R +
      (μ : R) • (allOnes V R - 1 - adjMatrix D R) := by rw [sq, h.adjMatrix_sq R]

/-- Collected form `A * A = (t - μ) • I + (l - μ) • A + μ • J` of the DSRG matrix equation. -/
theorem IsDSRGWith.adjMatrix_sq_eq_add_allOnes [DecidableEq V] {D : _root_.Digraph V}
    {v k t l μ : ℕ} (h : IsDSRGWith D v k t l μ) (R : Type*) [Ring R] :
    adjMatrix D R * adjMatrix D R = ((t : R) - (μ : R)) • (1 : Matrix V V R) +
      ((l : R) - (μ : R)) • adjMatrix D R + (μ : R) • allOnes V R := by
  rw [h.adjMatrix_sq R]; ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; noncomm_ring

/-- Matrix equation characterization of `PaperLib.Digraph.IsDSRGWith` over any
characteristic-zero ring `R`. -/
theorem isDSRGWith_iff_adjMatrix_sq_ring [DecidableEq V] {D : _root_.Digraph V} {v k t l μ : ℕ}
    (hcard : Fintype.card V = v) (hloop : D.IsLoopless) (R : Type*) [Ring R] [CharZero R] :
    IsDSRGWith D v k t l μ ↔
      adjMatrix D R * allOnes V R = (k : R) • allOnes V R ∧
        allOnes V R * adjMatrix D R = (k : R) • allOnes V R ∧
        adjMatrix D R * adjMatrix D R = (t : R) • (1 : Matrix V V R) + (l : R) • adjMatrix D R +
          (μ : R) • (allOnes V R - 1 - adjMatrix D R) := by
  classical
  refine ⟨fun h ↦ ⟨h.adjMatrix_mul_allOnes R, h.allOnes_mul_adjMatrix R, h.adjMatrix_sq R⟩, ?_⟩
  rintro ⟨hAJ, hJA, hsq⟩
  refine ⟨hcard, hloop, (isRegularOfDegree_iff_adjMatrix_mul_allOnes R).mpr ⟨hAJ, hJA⟩,
    fun x ↦ ?_, fun x y hxy hadj ↦ ?_, fun x y hxy hna ↦ ?_⟩
  · have hxx := congr_fun (congr_fun hsq x) x; rw [adjMatrix_mul_adjMatrix_apply] at hxx
    simpa [Matrix.one_apply_eq, hloop.not_adj_self x, Nat.cast_inj] using hxx
  · have hxy' := congr_fun (congr_fun hsq x) y; rw [adjMatrix_mul_adjMatrix_apply] at hxy'
    simpa [Matrix.one_apply_ne hxy, hadj, Nat.cast_inj] using hxy'
  · have hxy' := congr_fun (congr_fun hsq x) y; rw [adjMatrix_mul_adjMatrix_apply] at hxy'
    simpa [Matrix.one_apply_ne hxy, hna, Nat.cast_inj] using hxy'

/-- Matrix equation characterization of `PaperLib.Digraph.IsDSRGWith` over `ℝ`. -/
theorem isDSRGWith_iff_adjMatrix_sq [DecidableEq V] {D : _root_.Digraph V} {v k t l μ : ℕ}
    (hcard : Fintype.card V = v) (hloop : D.IsLoopless) :
    IsDSRGWith D v k t l μ ↔
      adjMatrix D ℝ * allOnes V ℝ = (k : ℝ) • allOnes V ℝ ∧
        allOnes V ℝ * adjMatrix D ℝ = (k : ℝ) • allOnes V ℝ ∧
        adjMatrix D ℝ * adjMatrix D ℝ = (t : ℝ) • (1 : Matrix V V ℝ) + (l : ℝ) • adjMatrix D ℝ +
          (μ : ℝ) • (allOnes V ℝ - 1 - adjMatrix D ℝ) :=
  isDSRGWith_iff_adjMatrix_sq_ring hcard hloop ℝ

/-- Matrix equation characterization of `PaperLib.Digraph.IsDSRGWith` over `ℂ`. -/
theorem isDSRGWith_iff_adjMatrix_sq_complex [DecidableEq V] {D : _root_.Digraph V}
    {v k t l μ : ℕ} (hcard : Fintype.card V = v) (hloop : D.IsLoopless) :
    IsDSRGWith D v k t l μ ↔
      adjMatrix D ℂ * allOnes V ℂ = (k : ℂ) • allOnes V ℂ ∧
        allOnes V ℂ * adjMatrix D ℂ = (k : ℂ) • allOnes V ℂ ∧
        adjMatrix D ℂ * adjMatrix D ℂ = (t : ℂ) • (1 : Matrix V V ℂ) + (l : ℂ) • adjMatrix D ℂ +
          (μ : ℂ) • (allOnes V ℂ - 1 - adjMatrix D ℂ) :=
  isDSRGWith_iff_adjMatrix_sq_ring hcard hloop ℂ

private lemma mem_span_triple_iff {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    (u v w x : E) :
    x ∈ Submodule.span K ({u, v, w} : Set E) ↔ ∃ a b c : K, x = a • u + b • v + c • w := by
  refine ⟨fun hx ↦ ?_, fun ⟨a, b, c, hx⟩ ↦ hx ▸ Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ a (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ b (Submodule.subset_span (by simp))))
    (Submodule.smul_mem _ c (Submodule.subset_span (by simp)))⟩
  rw [Submodule.mem_span_insert] at hx; rcases hx with ⟨a, y, hy, rfl⟩
  rw [Submodule.mem_span_insert] at hy; rcases hy with ⟨b, z, hz, rfl⟩
  rw [Submodule.mem_span_singleton] at hz; rcases hz with ⟨c, rfl⟩; exact ⟨a, b, c, by abel⟩

/-- **Span-closure characterization of DSRGs**: over any characteristic-zero commutative ring `K`
(in particular, any field of characteristic zero), a loopless finite digraph `D` is a DSRG if and
only if the `K`-linear span `S = Submodule.span K {1, J, A}` is closed under matrix multiplication.
-/
theorem isDSRG_iff_subalgebra_span (K : Type*) [CommRing K] [CharZero K] [DecidableEq V]
    {D : _root_.Digraph V} (hloop : D.IsLoopless) :
    IsDSRG D ↔
      let S : Submodule K (Matrix V V K) :=
        Submodule.span K {(1 : Matrix V V K), allOnes V K, adjMatrix D K}
      ∀ M ∈ S, ∀ N ∈ S, M * N ∈ S := by
  dsimp only
  set S : Submodule K (Matrix V V K) :=
    Submodule.span K {(1 : Matrix V V K), allOnes V K, adjMatrix D K}
  have h1S : (1 : Matrix V V K) ∈ S := Submodule.subset_span (by simp)
  have hJS : allOnes V K ∈ S := Submodule.subset_span (by simp)
  have hAS : adjMatrix D K ∈ S := Submodule.subset_span (by simp)
  constructor
  · rintro ⟨v, k, t, l, μ, hD⟩ M hM N hN
    obtain ⟨a₁, b₁, c₁, rfl⟩ := (mem_span_triple_iff _ _ _ M).mp hM
    obtain ⟨a₂, b₂, c₂, rfl⟩ := (mem_span_triple_iff _ _ _ N).mp hN
    have hJJ : allOnes V K * allOnes V K ∈ S := by rw [allOnes_mul_allOnes]; exact S.smul_mem _ hJS
    have hAJ : adjMatrix D K * allOnes V K ∈ S := by
      rw [hD.adjMatrix_mul_allOnes K]; exact S.smul_mem _ hJS
    have hJA : allOnes V K * adjMatrix D K ∈ S := by
      rw [hD.allOnes_mul_adjMatrix K]; exact S.smul_mem _ hJS
    have hAA : adjMatrix D K * adjMatrix D K ∈ S := by
      rw [hD.adjMatrix_sq_eq_add_allOnes K]
      exact S.add_mem (S.add_mem (S.smul_mem _ h1S) (S.smul_mem _ hAS)) (S.smul_mem _ hJS)
    have hright : ∀ X : Matrix V V K, X * 1 ∈ S → X * allOnes V K ∈ S → X * adjMatrix D K ∈ S →
        X * (a₂ • (1 : Matrix V V K) + b₂ • allOnes V K + c₂ • adjMatrix D K) ∈ S :=
      fun X h1 h2 h3 ↦ by
        simp only [mul_add, mul_smul_comm]
        exact S.add_mem (S.add_mem (S.smul_mem _ h1) (S.smul_mem _ h2)) (S.smul_mem _ h3)
    simp only [add_mul, smul_mul_assoc]
    exact S.add_mem (S.add_mem
      (S.smul_mem _ (hright 1 (by simpa using h1S) (by simpa using hJS) (by simpa using hAS)))
      (S.smul_mem _ (hright _ (by simpa using hJS) hJJ hJA)))
      (S.smul_mem _ (hright _ (by simpa using hAS) hAJ hAA))
  · intro hclosed
    rcases isEmpty_or_nonempty V with hemp | ⟨⟨x₀⟩⟩
    · exact ⟨0, 0, 0, 0, 0, Fintype.card_eq_zero, hloop, fun x ↦ isEmptyElim x,
        fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩
    · obtain ⟨a₁, b₁, c₁, hAJ⟩ := (mem_span_triple_iff _ _ _ _).mp (hclosed _ hAS _ hJS)
      obtain ⟨a₂, b₂, c₂, hJA⟩ := (mem_span_triple_iff _ _ _ _).mp (hclosed _ hJS _ hAS)
      obtain ⟨a₃, b₃, c₃, hAA⟩ := (mem_span_triple_iff _ _ _ _).mp (hclosed _ hAS _ hAS)
      have hout_eq : ∀ x : V, (D.outDegree x : K) = a₁ + b₁ := fun x ↦ by
        have h := congr_fun (congr_fun hAJ x) x; rw [adjMatrix_mul_allOnes_apply] at h
        simpa [adjMatrix_apply_of_not_adj (hloop.not_adj_self x)] using h
      have hin_eq : ∀ x : V, (D.inDegree x : K) = a₂ + b₂ := fun x ↦ by
        have h := congr_fun (congr_fun hJA x) x; rw [allOnes_mul_adjMatrix_apply] at h
        simpa [adjMatrix_apply_of_not_adj (hloop.not_adj_self x)] using h
      set k := D.outDegree x₀
      have hout_c : ∀ x : V, D.outDegree x = k := fun x ↦
        Nat.cast_injective (R := K) ((hout_eq x).trans (hout_eq x₀).symm)
      have hin_c : ∀ x : V, D.inDegree x = D.inDegree x₀ := fun x ↦
        Nat.cast_injective (R := K) ((hin_eq x).trans (hin_eq x₀).symm)
      have hkin : D.inDegree x₀ = k := by
        have hsum := D.sum_outDegree_eq_sum_inDegree
        simp only [hout_c, hin_c, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
        exact (Nat.eq_of_mul_eq_mul_left (Fintype.card_pos_iff.mpr ⟨x₀⟩) hsum).symm
      have hdiag : ∀ x : V, ((D.outNeighborSet x ∩ D.inNeighborSet x).ncard : K) = a₃ + b₃ :=
        fun x ↦ by
          have h := congr_fun (congr_fun hAA x) x; rw [adjMatrix_mul_adjMatrix_apply] at h
          simpa [adjMatrix_apply_of_not_adj (hloop.not_adj_self x)] using h
      have hadj_v : ∀ x y : V, x ≠ y → D.Adj x y →
          ((D.outNeighborSet x ∩ D.inNeighborSet y).ncard : K) = b₃ + c₃ := fun x y hxy hadj ↦ by
        have h := congr_fun (congr_fun hAA x) y; rw [adjMatrix_mul_adjMatrix_apply] at h
        simpa [Matrix.one_apply_ne hxy, adjMatrix_apply_of_adj hadj] using h
      have hna_v : ∀ x y : V, x ≠ y → ¬ D.Adj x y →
          ((D.outNeighborSet x ∩ D.inNeighborSet y).ncard : K) = b₃ := fun x y hxy hna ↦ by
        have h := congr_fun (congr_fun hAA x) y; rw [adjMatrix_mul_adjMatrix_apply] at h
        simpa [Matrix.one_apply_ne hxy, adjMatrix_apply_of_not_adj hna] using h
      have ⟨l, hl'⟩ : ∃ l : ℕ, ∀ x y : V, x ≠ y → D.Adj x y →
          (D.outNeighborSet x ∩ D.inNeighborSet y).ncard = l := by
        by_cases hex : ∃ x y : V, x ≠ y ∧ D.Adj x y
        · obtain ⟨x₁, y₁, hne₁, hadj₁⟩ := hex
          exact ⟨_, fun x y hxy hadj ↦ Nat.cast_injective (R := K)
            ((hadj_v x y hxy hadj).trans (hadj_v x₁ y₁ hne₁ hadj₁).symm)⟩
        · push Not at hex; exact ⟨0, fun x y hxy hadj ↦ (hex x y hxy hadj).elim⟩
      have ⟨μ, hμ'⟩ : ∃ μ : ℕ, ∀ x y : V, x ≠ y → ¬ D.Adj x y →
          (D.outNeighborSet x ∩ D.inNeighborSet y).ncard = μ := by
        by_cases hex : ∃ x y : V, x ≠ y ∧ ¬ D.Adj x y
        · obtain ⟨x₂, y₂, hne₂, hna₂⟩ := hex
          exact ⟨_, fun x y hxy hna ↦ Nat.cast_injective (R := K)
            ((hna_v x y hxy hna).trans (hna_v x₂ y₂ hne₂ hna₂).symm)⟩
        · push Not at hex; exact ⟨0, fun x y hxy hna ↦ (hna (hex x y hxy)).elim⟩
      exact ⟨Fintype.card V, k, (D.outNeighborSet x₀ ∩ D.inNeighborSet x₀).ncard, l, μ, rfl,
        hloop, fun x ↦ ⟨hout_c x, (hin_c x).trans hkin⟩,
        fun x ↦ Nat.cast_injective (R := K) ((hdiag x).trans (hdiag x₀).symm), hl', hμ'⟩

/-- Real specialization of `PaperLib.Digraph.isDSRG_iff_subalgebra_span`. -/
theorem isDSRG_iff_subalgebra_span_real [DecidableEq V] {D : _root_.Digraph V}
    (hloop : D.IsLoopless) :
    IsDSRG D ↔
      let S : Submodule ℝ (Matrix V V ℝ) :=
        Submodule.span ℝ {(1 : Matrix V V ℝ), allOnes V ℝ, adjMatrix D ℝ}
      ∀ M ∈ S, ∀ N ∈ S, M * N ∈ S :=
  isDSRG_iff_subalgebra_span ℝ hloop

end MatrixCharacterizations

/-! ### 4. Reversal, Isomorphism Invariance, and Complementation -/

section SymmetriesAndComplementation
variable {V W : Type*}

/-- Reversing all arcs of a `(v, k, t, l, μ)`-DSRG preserves all parameters. -/
theorem IsDSRGWith.reverse [Fintype V] {D : _root_.Digraph V} {v k t l μ : ℕ}
    (h : IsDSRGWith D v k t l μ) : IsDSRGWith D.reverse v k t l μ :=
  ⟨h.card_eq, isLoopless_reverse_iff.mpr h.isLoopless,
    isRegularOfDegree_reverse_iff.mpr h.isRegularOfDegree,
    fun x ↦ by simpa [Set.inter_comm] using h.ncard_inter_self x,
    fun _ _ _ hadj ↦ by simpa [Set.inter_comm] using h.ncard_inter_of_adj hadj,
    fun _ _ hxy hna ↦ by simpa [Set.inter_comm] using h.ncard_inter_of_not_adj hxy.symm hna⟩

@[simp] theorem isDSRGWith_reverse_iff [Fintype V] {D : _root_.Digraph V} {v k t l μ : ℕ} :
    IsDSRGWith D.reverse v k t l μ ↔ IsDSRGWith D v k t l μ :=
  ⟨fun h ↦ by simpa using h.reverse, IsDSRGWith.reverse⟩

@[simp] theorem isDSRG_reverse_iff [Fintype V] {D : _root_.Digraph V} :
    IsDSRG D.reverse ↔ IsDSRG D :=
  exists₅_congr fun _ _ _ _ _ ↦ isDSRGWith_reverse_iff

/-- Reversing all arcs of a proper DSRG yields a proper DSRG with the same parameters. -/
theorem IsProperDSRGWith.reverse [Fintype V] {D : _root_.Digraph V} {v k t l μ : ℕ}
    (h : IsProperDSRGWith D v k t l μ) : IsProperDSRGWith D.reverse v k t l μ :=
  ⟨h.isDSRGWith.reverse, h.t_pos, h.t_lt_k⟩

@[simp] theorem isProperDSRGWith_reverse_iff [Fintype V] {D : _root_.Digraph V} {v k t l μ : ℕ} :
    IsProperDSRGWith D.reverse v k t l μ ↔ IsProperDSRGWith D v k t l μ :=
  ⟨fun h ↦ by simpa using h.reverse, IsProperDSRGWith.reverse⟩

@[simp] theorem isProperDSRG_reverse_iff [Fintype V] {D : _root_.Digraph V} :
    IsProperDSRG D.reverse ↔ IsProperDSRG D :=
  exists₅_congr fun _ _ _ _ _ ↦ isProperDSRGWith_reverse_iff

/-- Digraph isomorphisms preserve the number of directed `2`-walks between any pair of vertices. -/
theorem Iso.ncard_outNeighborSet_inter_inNeighborSet_eq {D : _root_.Digraph V}
    {E : _root_.Digraph W} (φ : D.Iso E) (x y : V) :
    (E.outNeighborSet (φ x) ∩ E.inNeighborSet (φ y)).ncard =
      (D.outNeighborSet x ∩ D.inNeighborSet y).ncard := by
  rw [← Set.ncard_image_of_injective _ φ.injective]; congr 1; ext w
  refine ⟨fun ⟨hxw, hwy⟩ ↦ ?_, fun ⟨z, ⟨hxz, hzy⟩, hzw⟩ ↦
    hzw ▸ ⟨φ.map_rel_iff.mpr hxz, φ.map_rel_iff.mpr hzy⟩⟩
  obtain ⟨z, rfl⟩ := φ.surjective w; exact ⟨z, ⟨φ.map_rel_iff.mp hxw, φ.map_rel_iff.mp hwy⟩, rfl⟩

private lemma iso_isDSRGWith_mp [Fintype V] [Fintype W] {D : _root_.Digraph V}
    {E : _root_.Digraph W} (φ : D.Iso E) {v k t l μ : ℕ} (h : IsDSRGWith D v k t l μ) :
    IsDSRGWith E v k t l μ := by
  refine ⟨(Fintype.card_congr φ.toEquiv).symm.trans h.card_eq, φ.isLoopless_iff.mp h.isLoopless,
    φ.isRegularOfDegree_iff.mp h.isRegularOfDegree, fun w ↦ ?_, fun w₁ w₂ _ hadj ↦ ?_,
    fun w₁ w₂ hne hna ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := φ.surjective w
    rw [Iso.ncard_outNeighborSet_inter_inNeighborSet_eq φ x x, h.ncard_inter_self x]
  · obtain ⟨x₁, rfl⟩ := φ.surjective w₁; obtain ⟨x₂, rfl⟩ := φ.surjective w₂
    rw [Iso.ncard_outNeighborSet_inter_inNeighborSet_eq φ x₁ x₂,
      h.ncard_inter_of_adj (φ.map_rel_iff.mp hadj)]
  · obtain ⟨x₁, rfl⟩ := φ.surjective w₁; obtain ⟨x₂, rfl⟩ := φ.surjective w₂
    rw [Iso.ncard_outNeighborSet_inter_inNeighborSet_eq φ x₁ x₂]
    exact h.ncard_inter_of_not_adj (fun hx ↦ hne (congrArg φ hx)) (mt φ.map_rel_iff.mpr hna)

/-- Digraph isomorphisms preserve and reflect `PaperLib.Digraph.IsDSRGWith`. -/
theorem Iso.isDSRGWith_iff [Fintype V] [Fintype W] {D : _root_.Digraph V} {E : _root_.Digraph W}
    (φ : D.Iso E) {v k t l μ : ℕ} : IsDSRGWith D v k t l μ ↔ IsDSRGWith E v k t l μ :=
  ⟨iso_isDSRGWith_mp φ, iso_isDSRGWith_mp φ.symm⟩

theorem Iso.isDSRG_iff [Fintype V] [Fintype W] {D : _root_.Digraph V} {E : _root_.Digraph W}
    (φ : D.Iso E) : IsDSRG D ↔ IsDSRG E := exists₅_congr fun _ _ _ _ _ ↦ Iso.isDSRGWith_iff φ

/-- Digraph isomorphisms preserve and reflect `PaperLib.Digraph.IsProperDSRGWith`. -/
theorem Iso.isProperDSRGWith_iff [Fintype V] [Fintype W] {D : _root_.Digraph V}
    {E : _root_.Digraph W} (φ : D.Iso E) {v k t l μ : ℕ} :
    IsProperDSRGWith D v k t l μ ↔ IsProperDSRGWith E v k t l μ :=
  and_congr (Iso.isDSRGWith_iff φ) .rfl

theorem Iso.isProperDSRG_iff [Fintype V] [Fintype W] {D : _root_.Digraph V}
    {E : _root_.Digraph W} (φ : D.Iso E) : IsProperDSRG D ↔ IsProperDSRG E :=
  exists₅_congr fun _ _ _ _ _ ↦ Iso.isProperDSRGWith_iff φ

/-- **DSRG complementation theorem**: the loopless complement of a `(v, k, t, l, μ)`-DSRG is a DSRG
with parameters `(v, v - k - 1, v + t - 2 * k - 1, v + μ - 2 * k - 2, v + l - 2 * k)`. -/
theorem IsDSRGWith.looplessCompl [Fintype V] {D : _root_.Digraph V} {v k t l μ : ℕ}
    (h : IsDSRGWith D v k t l μ) :
    IsDSRGWith (looplessCompl D) v (v - k - 1) (v + t - 2 * k - 1)
      (v + μ - 2 * k - 2) (v + l - 2 * k) := by
  have hreg : (PaperLib.Digraph.looplessCompl D).IsRegularOfDegree (v - k - 1) := by
    have h' := IsRegularOfDegree.looplessCompl h.isLoopless h.isRegularOfDegree
    rwa [h.card_eq, Nat.sub_right_comm] at h'
  have hncard_eq : ∀ x y : V,
      ((PaperLib.Digraph.looplessCompl D).outNeighborSet x ∩
        (PaperLib.Digraph.looplessCompl D).inNeighborSet y).ncard =
        v - (insert x (D.outNeighborSet x) ∪ insert y (D.inNeighborSet y)).ncard := fun x y ↦ by
    have hcompl : (PaperLib.Digraph.looplessCompl D).outNeighborSet x ∩
        (PaperLib.Digraph.looplessCompl D).inNeighborSet y =
        (insert x (D.outNeighborSet x) ∪ insert y (D.inNeighborSet y))ᶜ := by
      ext z; simp [ne_comm]; tauto
    rw [hcompl, ncard_compl_eq, h.card_eq]
  have hunion_card : ∀ x y : V,
      (D.outNeighborSet x ∪ D.inNeighborSet y).ncard +
        (D.outNeighborSet x ∩ D.inNeighborSet y).ncard = 2 * k := fun x y ↦ by
    have hu := Set.ncard_union_add_ncard_inter (D.outNeighborSet x) (D.inNeighborSet y)
      (Set.toFinite _) (Set.toFinite _)
    rw [h.ncard_outNeighborSet_eq x, h.ncard_inNeighborSet_eq y] at hu; omega
  refine ⟨h.card_eq, isLoopless_looplessCompl D, hreg, fun x ↦ ?_, fun x y hxy hadj ↦ ?_,
    fun x y hxy hna ↦ ?_⟩
  · have hu := hunion_card x x; rw [h.ncard_inter_self x] at hu
    have hset : insert x (D.outNeighborSet x) ∪ insert x (D.inNeighborSet x) =
        insert x (D.outNeighborSet x ∪ D.inNeighborSet x) := by ext z; simp; tauto
    rw [hncard_eq x x, hset,
      Set.ncard_insert_of_notMem (by simp [h.isLoopless.not_adj_self x]) (Set.toFinite _)]; omega
  · have hnaD : ¬ D.Adj x y := ((looplessCompl_adj D x y).mp hadj).2
    have hu := hunion_card x y; rw [h.ncard_inter_of_not_adj hxy hnaD] at hu
    have hset : insert x (D.outNeighborSet x) ∪ insert y (D.inNeighborSet y) =
        insert x (insert y (D.outNeighborSet x ∪ D.inNeighborSet y)) := by ext z; simp; tauto
    rw [hncard_eq x y, hset,
      Set.ncard_insert_of_notMem (by simp [hxy, h.isLoopless.not_adj_self x, hnaD])
        (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp [h.isLoopless.not_adj_self y, hnaD]) (Set.toFinite _)]
    omega
  · have hadjD : D.Adj x y := by
      rw [looplessCompl_adj] at hna; exact Classical.not_not.mp fun h' ↦ hna ⟨hxy, h'⟩
    have hu := hunion_card x y; rw [h.ncard_inter_of_adj hadjD] at hu
    have hset : insert x (D.outNeighborSet x) ∪ insert y (D.inNeighborSet y) =
        D.outNeighborSet x ∪ D.inNeighborSet y := by
      ext z; simp only [Set.mem_union, Set.mem_insert_iff, mem_outNeighborSet_iff,
        mem_inNeighborSet_iff]
      refine ⟨?_, fun hz ↦ hz.imp .inr .inr⟩
      rintro ((rfl | hxz) | (rfl | hzy))
      exacts [.inr hadjD, .inl hxz, .inl hadjD, .inr hzy]
    rw [hncard_eq x y, hset]; omega

/-- A loopless finite digraph is a DSRG if and only if its loopless complement is a DSRG. -/
theorem isDSRG_looplessCompl_iff [Fintype V] {D : _root_.Digraph V} (hloop : D.IsLoopless) :
    IsDSRG (looplessCompl D) ↔ IsDSRG D :=
  ⟨fun ⟨_, _, _, _, _, h⟩ ↦ looplessCompl_looplessCompl hloop ▸ h.looplessCompl.isDSRG,
    fun ⟨_, _, _, _, _, h⟩ ↦ h.looplessCompl.isDSRG⟩

/-- In any nonempty `(v, k, t, l, μ)`-DSRG, either `2 * k < v` or `2 * (v - k - 1) < v`. -/
theorem IsDSRGWith.two_mul_k_lt_or_compl [Fintype V] [Nonempty V] {D : _root_.Digraph V}
    {v k t l μ : ℕ} (h : IsDSRGWith D v k t l μ) : 2 * k < v ∨ 2 * (v - k - 1) < v := by
  have hv := h.v_pos; omega

end SymmetriesAndComplementation

/-! ### 5. Basic Parameter Identities, Bounds, and Simple-Graph Bridge -/

section ParameterIdentitiesAndSRGBridge
variable {V : Type*} [Fintype V] {D : _root_.Digraph V} {v k t l μ : ℕ}

/-- In a nonempty `(v, k, t, l, μ)`-DSRG, the degree satisfies `k < v`. -/
theorem IsDSRGWith.k_lt_v [Nonempty V] (h : IsDSRGWith D v k t l μ) : k < v := by
  obtain ⟨x⟩ := ‹Nonempty V›
  have hle := Set.ncard_le_ncard (Set.subset_univ (insert x (D.outNeighborSet x))) (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem (h.isLoopless.not_adj_self x) (Set.toFinite _),
    h.ncard_outNeighborSet_eq x, Set.ncard_univ, Nat.card_eq_fintype_card, h.card_eq] at hle
  omega

/-- In a nonempty `(v, k, t, l, μ)`-DSRG, `t ≤ k`. -/
theorem IsDSRGWith.t_le_k [Nonempty V] (h : IsDSRGWith D v k t l μ) : t ≤ k := by
  obtain ⟨x⟩ := ‹Nonempty V›
  rw [← h.ncard_inter_self x, ← h.ncard_outNeighborSet_eq x]
  exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)

/-- In a nonempty `(v, k, t, l, μ)`-DSRG, `2 * k - t ≤ v - 1`. -/
theorem IsDSRGWith.two_mul_k_sub_t_le [Nonempty V] (h : IsDSRGWith D v k t l μ) :
    2 * k - t ≤ v - 1 := by
  obtain ⟨x⟩ := ‹Nonempty V›
  have hu := Set.ncard_union_add_ncard_inter (D.outNeighborSet x) (D.inNeighborSet x)
    (Set.toFinite _) (Set.toFinite _)
  rw [h.ncard_outNeighborSet_eq x, h.ncard_inNeighborSet_eq x, h.ncard_inter_self x] at hu
  have hle := Set.ncard_le_ncard
    (Set.subset_univ (insert x (D.outNeighborSet x ∪ D.inNeighborSet x))) (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem (by simp [h.isLoopless.not_adj_self x]) (Set.toFinite _),
    Set.ncard_univ, Nat.card_eq_fintype_card, h.card_eq] at hle; omega

/-- In a nonempty `(v, k, t, l, μ)`-DSRG with `0 < k`, `l < k`. -/
theorem IsDSRGWith.l_lt_k [Nonempty V] (h : IsDSRGWith D v k t l μ) (hk : 0 < k) : l < k := by
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨y, hxy⟩ := outDegree_pos_iff.mp (h.outDegree_eq x ▸ hk)
  have hsub : insert x (D.outNeighborSet x ∩ D.inNeighborSet y) ⊆ D.inNeighborSet y := by
    rintro z (rfl | hz); exacts [hxy, hz.2]
  have hxnot : x ∉ D.outNeighborSet x ∩ D.inNeighborSet y :=
    fun hx ↦ h.isLoopless.not_adj_self x hx.1
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem hxnot (Set.toFinite _), h.ncard_inter_of_adj hxy,
    h.ncard_inNeighborSet_eq y] at hle; omega

/-- In a nonempty `(v, k, t, l, μ)`-DSRG with `k < v - 1`, `μ ≤ k`. -/
theorem IsDSRGWith.mu_le_k [Nonempty V] (h : IsDSRGWith D v k t l μ) (hkv : k < v - 1) : μ ≤ k := by
  obtain ⟨x⟩ := ‹Nonempty V›
  have hex : ∃ y : V, x ≠ y ∧ ¬ D.Adj x y := by
    by_contra hall; push Not at hall
    have hsub : Set.univ ⊆ insert x (D.outNeighborSet x) := fun y _ ↦ by
      by_cases hxy : x = y; exacts [.inl hxy.symm, .inr (hall y hxy)]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem (h.isLoopless.not_adj_self x) (Set.toFinite _),
      h.ncard_outNeighborSet_eq x, Set.ncard_univ, Nat.card_eq_fintype_card, h.card_eq] at hle
    omega
  obtain ⟨y, hxy, hna⟩ := hex
  rw [← h.ncard_inter_of_not_adj hxy hna, ← h.ncard_outNeighborSet_eq x]
  exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)

/-- **Fundamental DSRG parameter identity**: in any nonempty `(v, k, t, l, μ)`-DSRG,
`k ^ 2 = t + k * l + (v - 1 - k) * μ`. -/
theorem IsDSRGWith.k_sq_eq [Nonempty V] (h : IsDSRGWith D v k t l μ) :
    k ^ 2 = t + k * l + (v - 1 - k) * μ := by
  classical
  obtain ⟨x⟩ := ‹Nonempty V›; have hkv : k + 1 ≤ v := h.k_lt_v
  have hmat : (adjMatrix D ℝ * adjMatrix D ℝ) * allOnes V ℝ =
      ((t : ℝ) + (k : ℝ) * (l : ℝ) + ((v - 1 - k : ℕ) : ℝ) * (μ : ℝ)) • allOnes V ℝ := by
    rw [h.adjMatrix_sq ℝ, add_mul, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc,
      h.adjMatrix_mul_allOnes ℝ, smul_mul_assoc, sub_mul, sub_mul, one_mul, allOnes_mul_allOnes,
      h.card_eq, h.adjMatrix_mul_allOnes ℝ]
    ext a b
    have hcast : ((v - 1 - k : ℕ) : ℝ) = (v : ℝ) - 1 - (k : ℝ) := by
      rw [Nat.cast_sub (by omega : k ≤ v - 1), Nat.cast_sub (by omega : 1 ≤ v), Nat.cast_one]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, allOnes_apply,
      smul_eq_mul, mul_one, hcast]; ring
  have hlhs : (adjMatrix D ℝ * adjMatrix D ℝ) * allOnes V ℝ = ((k ^ 2 : ℕ) : ℝ) • allOnes V ℝ := by
    rw [Matrix.mul_assoc, h.adjMatrix_mul_allOnes ℝ, Matrix.mul_smul, h.adjMatrix_mul_allOnes ℝ,
      smul_smul, Nat.cast_pow, sq]
  have heq := congr_fun (congr_fun (hlhs.symm.trans hmat) x) x
  simp only [Matrix.smul_apply, allOnes_apply, smul_eq_mul, mul_one] at heq
  exact Nat.cast_injective (R := ℝ) (by simpa [Nat.cast_pow] using heq)

/-- In a nonempty `(v, k, t, l, μ)`-DSRG with `t < k`, we must have `0 < μ`. -/
theorem IsDSRGWith.mu_pos_of_t_lt_k [Nonempty V] (h : IsDSRGWith D v k t l μ) (htk : t < k) :
    0 < μ := by
  have hk : 0 < k := (Nat.zero_le t).trans_lt htk
  have hlk : l + 1 ≤ k := h.l_lt_k hk; have hsq := h.k_sq_eq
  by_contra hμ
  have hμ0 : μ = 0 := Nat.eq_zero_of_not_pos hμ; rw [hμ0, mul_zero, add_zero] at hsq
  have hle : k * (l + 1) ≤ k * k := Nat.mul_le_mul_left k hlk; nlinarith

/-- In a nonempty `(v, k, t, l, μ)`-DSRG with `t < k`, we must have `k < v - 1`. -/
theorem IsDSRGWith.lt_pred_card_of_t_lt_k [Nonempty V] (h : IsDSRGWith D v k t l μ)
    (htk : t < k) : k < v - 1 := by
  have hk : 0 < k := (Nat.zero_le t).trans_lt htk
  have hlk : l + 1 ≤ k := h.l_lt_k hk; have hsq := h.k_sq_eq
  have hle : k * (l + 1) ≤ k * k := Nat.mul_le_mul_left k hlk
  have hvsub : 0 < v - 1 - k := Nat.pos_of_mul_pos_right (by nlinarith : 0 < (v - 1 - k) * μ)
  omega

/-- In a nonempty `(v, k, t, l, μ)`-DSRG with `0 < k`, `μ = 0` forces `t = k` and `l = k - 1`. -/
theorem IsDSRGWith.eq_of_mu_eq_zero [Nonempty V] (h : IsDSRGWith D v k t l μ) (hk : 0 < k)
    (hμ : μ = 0) : t = k ∧ l = k - 1 := by
  have htk : t ≤ k := h.t_le_k; have hlk : l + 1 ≤ k := h.l_lt_k hk
  have hsq := h.k_sq_eq; rw [hμ, mul_zero, add_zero] at hsq
  have hmul : k * l + k ≤ k * k :=
    (by ring : k * l + k = k * (l + 1)).trans_le (Nat.mul_le_mul_left k hlk)
  have ht_eq : t = k := by nlinarith
  have hl_eq : k * l = k * (k - 1) := by
    have : k * (k - 1) + k = k ^ 2 := by
      calc k * (k - 1) + k = k * (k - 1 + 1) := by ring
        _ = k ^ 2 := by rw [Nat.sub_add_cancel hk, sq]
    omega
  exact ⟨ht_eq, Nat.eq_of_mul_eq_mul_left hk hl_eq⟩

/-- In a nonempty proper DSRG, `0 < μ`. -/
theorem IsProperDSRGWith.mu_pos [Nonempty V] (h : IsProperDSRGWith D v k t l μ) : 0 < μ :=
  h.isDSRGWith.mu_pos_of_t_lt_k h.t_lt_k

/-- In a nonempty proper DSRG, `k < v - 1`. -/
theorem IsProperDSRGWith.lt_pred_card [Nonempty V] (h : IsProperDSRGWith D v k t l μ) :
    k < v - 1 := h.isDSRGWith.lt_pred_card_of_t_lt_k h.t_lt_k

/-- The loopless complement of a nonempty proper DSRG is proper whenever `2 * k + 1 < v + t`. -/
theorem IsProperDSRGWith.looplessCompl_of_lt [Nonempty V] (h : IsProperDSRGWith D v k t l μ)
    (hbound : 2 * k + 1 < v + t) :
    IsProperDSRGWith (looplessCompl D) v (v - k - 1) (v + t - 2 * k - 1)
      (v + μ - 2 * k - 2) (v + l - 2 * k) := by
  have htk := h.t_lt_k; have _hsub := h.isDSRGWith.two_mul_k_sub_t_le
  exact ⟨h.isDSRGWith.looplessCompl, by omega, by omega⟩

/-- The loopless complement of a nonempty proper DSRG with `2 * k < v` is proper. -/
theorem IsProperDSRGWith.looplessCompl_of_two_mul_lt [Nonempty V]
    (h : IsProperDSRGWith D v k t l μ) (hbound : 2 * k < v) :
    IsProperDSRGWith (looplessCompl D) v (v - k - 1) (v + t - 2 * k - 1)
      (v + μ - 2 * k - 2) (v + l - 2 * k) :=
  h.looplessCompl_of_lt (by have := h.t_pos; omega)

/-- If a DSRG has `t = k`, then it is symmetric. -/
theorem IsDSRGWith.isSymmetric_of_t_eq_k (h : IsDSRGWith D v k t l μ) (htk : t = k) :
    D.IsSymmetric := fun x y hxy ↦ by
  have heq : D.outNeighborSet x ∩ D.inNeighborSet x = D.outNeighborSet x :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_left
      (by rw [h.ncard_inter_self x, h.ncard_outNeighborSet_eq x, htk]) (Set.toFinite _)
  exact (heq.symm ▸ hxy : y ∈ D.outNeighborSet x ∩ D.inNeighborSet x).2

/-- In a nonempty `(v, k, t, l, μ)`-DSRG, `t = k` if and only if `D` is symmetric. -/
theorem IsDSRGWith.t_eq_k_iff_isSymmetric [Nonempty V] (h : IsDSRGWith D v k t l μ) :
    t = k ↔ D.IsSymmetric := by
  refine ⟨h.isSymmetric_of_t_eq_k, fun hsymm ↦ ?_⟩
  obtain ⟨x⟩ := ‹Nonempty V›
  have hin : D.inNeighborSet x = D.outNeighborSet x := by
    ext y; exact ⟨fun hy ↦ hsymm hy, fun hy ↦ hsymm hy⟩
  rw [← h.ncard_inter_self x, hin, Set.inter_self, h.ncard_outNeighborSet_eq x]

/-- If a DSRG has `t = 0`, then it is oriented (asymmetric). -/
theorem IsDSRGWith.isOriented_of_t_eq_zero (h : IsDSRGWith D v k t l μ) (ht0 : t = 0) :
    D.IsOriented := fun x y hxy hyx ↦ by
  have hempty : D.outNeighborSet x ∩ D.inNeighborSet x = ∅ :=
    (Set.ncard_eq_zero (Set.toFinite _)).mp ((h.ncard_inter_self x).trans ht0)
  have hy : y ∈ D.outNeighborSet x ∩ D.inNeighborSet x := ⟨hxy, hyx⟩
  rw [hempty] at hy; exact hy

/-- In a nonempty `(v, k, t, l, μ)`-DSRG, `t = 0` if and only if `D` is oriented. -/
theorem IsDSRGWith.t_eq_zero_iff_isOriented [Nonempty V] (h : IsDSRGWith D v k t l μ) :
    t = 0 ↔ D.IsOriented := by
  refine ⟨h.isOriented_of_t_eq_zero, fun hor ↦ ?_⟩
  obtain ⟨x⟩ := ‹Nonempty V›
  have hempty : D.outNeighborSet x ∩ D.inNeighborSet x = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun y ⟨hxy, hyx⟩ ↦ hor hxy hyx
  rw [← h.ncard_inter_self x, hempty, Set.ncard_empty]

/-- A nonempty `(v, k, t, l, μ)`-DSRG is proper if and only if it is neither oriented nor symmetric.
-/
theorem IsDSRGWith.isProperDSRGWith_iff_not_isOriented_and_not_isSymmetric [Nonempty V]
    (h : IsDSRGWith D v k t l μ) :
    IsProperDSRGWith D v k t l μ ↔ ¬ D.IsOriented ∧ ¬ D.IsSymmetric := by
  have htk := h.t_le_k
  rw [isProperDSRGWith_iff, ← h.t_eq_zero_iff_isOriented, ← h.t_eq_k_iff_isSymmetric]
  exact ⟨fun ⟨_, ht0, hlt⟩ ↦ ⟨Nat.ne_of_gt ht0, Nat.ne_of_lt hlt⟩,
    fun ⟨ht0, hne⟩ ↦ ⟨h, Nat.pos_of_ne_zero ht0, lt_of_le_of_ne htk hne⟩⟩

/-- **Simple-graph SRG bridge**: a simple graph `G` is strongly regular with parameters
`(v, k, l, μ)` iff `G.toDigraph` is a DSRG with parameters `(v, k, k, l, μ)`. -/
theorem toDigraph_isDSRGWith_iff_isSRGWith (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsDSRGWith G.toDigraph v k k l μ ↔ G.IsSRGWith v k l μ := by
  have hset_out : ∀ x : V, G.toDigraph.outNeighborSet x = G.neighborSet x := fun _ ↦ rfl
  have hset_in : ∀ x : V, G.toDigraph.inNeighborSet x = G.neighborSet x := fun x ↦ by
    ext y; simp [SimpleGraph.adj_comm]
  have hdeg : ∀ x : V, G.toDigraph.outDegree x = G.degree x ∧ G.toDigraph.inDegree x = G.degree x :=
    fun x ↦ by
      classical
      rw [outDegree_eq_ncard, inDegree_eq_ncard, hset_out, hset_in,
        ← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
      have heq : (G.neighborFinset x : Set V) = G.neighborSet x := by ext y; simp
      rw [heq]; exact ⟨rfl, rfl⟩
  have hcommon : ∀ x y : V,
      (G.toDigraph.outNeighborSet x ∩ G.toDigraph.inNeighborSet y).ncard =
        Fintype.card (G.commonNeighbors x y) := fun x y ↦ by
    rw [hset_out, hset_in, ← Nat.card_coe_set_eq, Fintype.card_eq_nat_card]; rfl
  refine ⟨fun h ↦ ⟨h.card_eq, fun x ↦ (hdeg x).1 ▸ h.outDegree_eq x,
      fun x y hxy ↦ (hcommon x y) ▸ h.ncard_inter_of_adj hxy,
      fun x y hne hna ↦ (hcommon x y) ▸ h.ncard_inter_of_not_adj hne hna⟩,
    fun h ↦ ⟨h.card, G.isLoopless_toDigraph,
      fun x ↦ ⟨(hdeg x).1.trans (h.regular x), (hdeg x).2.trans (h.regular x)⟩,
      fun x ↦ by rw [hset_out, hset_in, Set.inter_self, ← hset_out, ← outDegree_eq_ncard,
        (hdeg x).1, h.regular x],
      fun x y _ hxy ↦ (hcommon x y).trans (h.of_adj x y hxy),
      fun x y hne hna ↦ (hcommon x y).trans (h.of_not_adj hne hna)⟩⟩

/-- A finite digraph `D` is a DSRG with `t = k` if and only if `D` is loopless, symmetric, and
`D.toSimpleGraphInclusive` is strongly regular with parameters `(v, k, l, μ)`. -/
theorem isDSRGWith_t_eq_k_iff_isSRGWith (D : _root_.Digraph V)
    [DecidableRel D.toSimpleGraphInclusive.Adj] :
    IsDSRGWith D v k k l μ ↔
      D.IsLoopless ∧ D.IsSymmetric ∧ D.toSimpleGraphInclusive.IsSRGWith v k l μ := by
  refine ⟨fun h ↦ ?_, fun ⟨hloop, hsymm, hsrg⟩ ↦ ?_⟩
  · have heq : D.toSimpleGraphInclusive.toDigraph = D := congrArg Subtype.val
      ((simpleGraphOrderIso V).apply_symm_apply ⟨D, h.isLoopless, h.isSymmetric_of_t_eq_k rfl⟩)
    exact ⟨h.isLoopless, h.isSymmetric_of_t_eq_k rfl,
      (toDigraph_isDSRGWith_iff_isSRGWith _).mp (heq.symm ▸ h)⟩
  · have heq : D.toSimpleGraphInclusive.toDigraph = D :=
      congrArg Subtype.val ((simpleGraphOrderIso V).apply_symm_apply ⟨D, hloop, hsymm⟩)
    exact heq ▸ (toDigraph_isDSRGWith_iff_isSRGWith _).mpr hsrg

end ParameterIdentitiesAndSRGBridge

/-! ### 6. Concrete Nontrivial Witnesses -/

section Witnesses

private lemma ncard_inter_eq_card_filter {V : Type*} [Fintype V] (D : _root_.Digraph V)
    [DecidableRel D.Adj] (x y : V) :
    (D.outNeighborSet x ∩ D.inNeighborSet y).ncard =
      #(univ.filter fun z : V ↦ D.Adj x z ∧ D.Adj z y) := by
  rw [← Set.ncard_coe_finset]; exact congrArg Set.ncard (by ext z; simp)

/-- The smallest proper DSRG on `Fin 6`, with parameters `(6, 2, 1, 0, 1)`: two oppositely oriented
`3`-cycles `0 → 1 → 2 → 0` and `3 → 5 → 4 → 3` joined by `0 ↔ 3`, `1 ↔ 4`, `2 ↔ 5`. -/
@[expose] def dsrgSix : _root_.Digraph (Fin 6) where
  Adj u v := (u.val + 3 = v.val ∨ v.val + 3 = u.val) ∨
    (u.val < 3 ∧ v.val < 3 ∧ (u.val + 1) % 3 = v.val) ∨
    (3 ≤ u.val ∧ 3 ≤ v.val ∧ (u.val + 2) % 3 = v.val % 3)

lemma dsrgSix_def : dsrgSix = ⟨fun u v ↦ (u.val + 3 = v.val ∨ v.val + 3 = u.val) ∨
    (u.val < 3 ∧ v.val < 3 ∧ (u.val + 1) % 3 = v.val) ∨
    (3 ≤ u.val ∧ 3 ≤ v.val ∧ (u.val + 2) % 3 = v.val % 3)⟩ := rfl

@[simp, grind =] theorem dsrgSix_adj (u v : Fin 6) :
    dsrgSix.Adj u v ↔ (u.val + 3 = v.val ∨ v.val + 3 = u.val) ∨
      (u.val < 3 ∧ v.val < 3 ∧ (u.val + 1) % 3 = v.val) ∨
      (3 ≤ u.val ∧ 3 ≤ v.val ∧ (u.val + 2) % 3 = v.val % 3) := .rfl

private instance : DecidableRel dsrgSix.Adj := fun u v ↦ by rw [dsrgSix_adj]; infer_instance

/-- `PaperLib.Digraph.dsrgSix` is a proper DSRG with parameters `(6, 2, 1, 0, 1)`. -/
theorem isProperDSRGWith_dsrgSix : IsProperDSRGWith dsrgSix 6 2 1 0 1 :=
  ⟨⟨rfl, fun x ↦ by revert x; decide,
    fun x ↦ ⟨by rw [outDegree_eq_card_filter]; revert x; decide,
      by rw [inDegree_eq_card_filter]; revert x; decide⟩,
    fun x ↦ by rw [ncard_inter_eq_card_filter]; revert x; decide,
    fun x y hxy hadj ↦ by rw [ncard_inter_eq_card_filter]; revert x y hxy hadj; decide,
    fun x y hxy hna ↦ by rw [ncard_inter_eq_card_filter]; revert x y hxy hna; decide⟩,
    by decide, by decide⟩

/-- The loopless complement of `PaperLib.Digraph.dsrgSix` is a proper DSRG with parameters
`(6, 3, 2, 1, 2)`. -/
theorem isProperDSRGWith_looplessCompl_dsrgSix :
    IsProperDSRGWith (looplessCompl dsrgSix) 6 3 2 1 2 :=
  isProperDSRGWith_dsrgSix.looplessCompl_of_two_mul_lt (by decide)

/-- The bidirected `4`-cycle is a symmetric DSRG with parameters `(4, 2, 2, 0, 2)`. -/
theorem isDSRGWith_toDigraph_cycleGraph_four :
    IsDSRGWith (SimpleGraph.cycleGraph 4).toDigraph 4 2 2 0 2 :=
  (toDigraph_isDSRGWith_iff_isSRGWith _).mpr
    ⟨rfl, fun _ ↦ SimpleGraph.cycleGraph_degree_three_le,
      fun x y hxy ↦ by rw [← Set.toFinset_card]; revert x y hxy; decide,
      fun x y hne hna ↦ by rw [← Set.toFinset_card]; revert x y hne hna; decide⟩

/-- The bidirected `4`-cycle is not a proper DSRG (since it is symmetric). -/
theorem not_isProperDSRG_toDigraph_cycleGraph_four :
    ¬ IsProperDSRG (SimpleGraph.cycleGraph 4).toDigraph := fun ⟨_, _, _, _, _, h⟩ ↦
  ((h.isDSRGWith.isProperDSRGWith_iff_not_isOriented_and_not_isSymmetric).mp h).2
    (SimpleGraph.cycleGraph 4).isSymmetric_toDigraph

/-- The directed `3`-cycle `0 → 1 → 2 → 0` on `Fin 3`. -/
@[expose] def directedCycleThree : _root_.Digraph (Fin 3) where
  Adj u v := (u.val + 1) % 3 = v.val

lemma directedCycleThree_def : directedCycleThree = ⟨fun u v ↦ (u.val + 1) % 3 = v.val⟩ := rfl

@[simp, grind =] theorem directedCycleThree_adj (u v : Fin 3) :
    directedCycleThree.Adj u v ↔ (u.val + 1) % 3 = v.val := .rfl

private instance : DecidableRel directedCycleThree.Adj := fun u v ↦ by
  rw [directedCycleThree_adj]; infer_instance

/-- The directed `3`-cycle is an oriented DSRG with parameters `(3, 1, 0, 0, 1)`. -/
theorem isDSRGWith_directedCycleThree : IsDSRGWith directedCycleThree 3 1 0 0 1 :=
  ⟨rfl, fun x ↦ by revert x; decide,
    fun x ↦ ⟨by rw [outDegree_eq_card_filter]; revert x; decide,
      by rw [inDegree_eq_card_filter]; revert x; decide⟩,
    fun x ↦ by rw [ncard_inter_eq_card_filter]; revert x; decide,
    fun x y hxy hadj ↦ by rw [ncard_inter_eq_card_filter]; revert x y hxy hadj; decide,
    fun x y hxy hna ↦ by rw [ncard_inter_eq_card_filter]; revert x y hxy hna; decide⟩

/-- The directed `3`-cycle is not a proper DSRG (since it is oriented). -/
theorem not_isProperDSRG_directedCycleThree : ¬ IsProperDSRG directedCycleThree :=
  fun ⟨_, _, _, _, _, h⟩ ↦
    ((h.isDSRGWith.isProperDSRGWith_iff_not_isOriented_and_not_isSymmetric).mp h).1
      (isDSRGWith_directedCycleThree.isOriented_of_t_eq_zero rfl)

/-- The directed `4`-cycle `0 → 1 → 2 → 3 → 0` on `Fin 4`. -/
@[expose] def directedCycleFour : _root_.Digraph (Fin 4) where
  Adj u v := (u.val + 1) % 4 = v.val

lemma directedCycleFour_def : directedCycleFour = ⟨fun u v ↦ (u.val + 1) % 4 = v.val⟩ := rfl

@[simp, grind =] theorem directedCycleFour_adj (u v : Fin 4) :
    directedCycleFour.Adj u v ↔ (u.val + 1) % 4 = v.val := .rfl

private instance : DecidableRel directedCycleFour.Adj := fun u v ↦ by
  rw [directedCycleFour_adj]; infer_instance

/-- The directed `4`-cycle is loopless. -/
theorem isLoopless_directedCycleFour : directedCycleFour.IsLoopless := fun x ↦ by revert x; decide

/-- The directed `4`-cycle is `1`-regular. -/
theorem isRegularOfDegree_directedCycleFour : directedCycleFour.IsRegularOfDegree 1 := fun x ↦
  ⟨by rw [outDegree_eq_card_filter]; revert x; decide,
    by rw [inDegree_eq_card_filter]; revert x; decide⟩

/-- The directed `4`-cycle is not a DSRG (non-adjacent pairs `(0, 2)` and `(0, 3)` have `1` and
`0` directed `2`-walks respectively). -/
theorem not_isDSRG_directedCycleFour : ¬ IsDSRG directedCycleFour := fun ⟨_, _, _, _, _, h⟩ ↦ by
  have h02 := h.ncard_inter_of_not_adj (x := 0) (y := 2) (by decide) (by decide)
  have h03 := h.ncard_inter_of_not_adj (x := 0) (y := 3) (by decide) (by decide)
  rw [ncard_inter_eq_card_filter] at h02 h03
  exact absurd (h02.trans h03.symm) (by decide)

/-- Nontrivial existence witness for `PaperLib.Digraph.IsProperDSRG` and `PaperLib.Digraph.IsDSRG`.
-/
theorem exists_nontrivial_isProperDSRG :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (D : _root_.Digraph V), IsProperDSRG D :=
  ⟨Fin 6, inferInstance, inferInstance, dsrgSix, isProperDSRGWith_dsrgSix.isProperDSRG⟩

/-- Nontrivial negative witness: a loopless `1`-regular digraph on `Fin 4` that is not a DSRG. -/
theorem exists_nontrivial_regular_not_isDSRG :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (D : _root_.Digraph V),
      D.IsLoopless ∧ D.IsRegularOfDegree 1 ∧ ¬ IsDSRG D :=
  ⟨Fin 4, inferInstance, inferInstance, directedCycleFour, isLoopless_directedCycleFour,
    isRegularOfDegree_directedCycleFour, not_isDSRG_directedCycleFour⟩
end Witnesses
end PaperLib.Digraph
