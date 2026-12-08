module

public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import Mathlib.LinearAlgebra.Matrix.Reindex

import Mathlib.Data.Fintype.Card
import TauCeti.Combinatorics.Network.Walk

/-!
# Counting Directed Walks of Prescribed Length and Adjacency Matrix Powers

This module develops combinatorial walk counting for directed graphs (`Digraph V`, permitting
self-loops unless excluded explicitly) on finite vertex types, bridging `TauCeti.ArrowWalk D.AdjHom`
with powers of the directed adjacency matrix `adjMatrix D R`:

1. **Finite sets of length-$k$ directed walks**: recursive construction of
   `Digraph.finsetWalkLength` via right-step extension (`ArrowWalk.cons`), membership
   characterization `Digraph.mem_finsetWalkLength_iff`, `Fintype` instances on fixed-length
   `ArrowWalk` subtypes, base-case/step cardinality formulas, and support criteria.
2. **Adjacency matrix power--walk identity**: matrix entry identity
   `(adjMatrix D R ^ k) u v = (Fintype.card {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k} :`
   `R)` over any semiring `R` (`Digraph.adjMatrix_pow_apply_eq_card_walk`), trace formulas for
   closed walks, nonvanishing/uniqueness equivalences over `CharZero` semirings
   (`Digraph.adjMatrix_pow_apply_ne_zero_iff_exists_arrowWalk`,
   `Digraph.adjMatrix_pow_apply_eq_one_iff_existsUnique_arrowWalk`), and $\mathbb{N}$-cast transfer.
3. **Isomorphism transport**: `Digraph.Iso.reindex_adjMatrix`, `Digraph.Iso.reindex_adjMatrix_pow`,
   walk equivalences `Digraph.Iso.mapArrowWalkEquiv` and `Digraph.Iso.mapArrowWalkLengthEquiv`,
   and walk-count preservation.
4. **Finite witnesses on three vertices**: directed $3$-cycle (`Digraph.finThreeCycle`) and
   empty-digraph witnesses verifying positive, zero, and unique walk counts cleanly.

## Main declarations

- `Digraph.finsetWalkLength`, `Digraph.mem_finsetWalkLength_iff`, `Digraph.coe_finsetWalkLength`,
  `Digraph.fintypeSubtypeArrowWalkLength`, `Digraph.card_subtype_arrowWalk_length_eq`
- `Digraph.adjMatrix_pow_apply_eq_card_finsetWalkLength`,
  `Digraph.adjMatrix_pow_apply_eq_card_walk`, `Digraph.adjMatrix_pow_apply_nat_eq_card`,
  `Digraph.natCast_adjMatrix_pow`, `Digraph.trace_adjMatrix_pow_eq_sum_card_closedWalks`,
  `Digraph.adjMatrix_pow_apply_ne_zero_iff_exists_arrowWalk`,
  `Digraph.adjMatrix_pow_apply_eq_one_iff_existsUnique_arrowWalk`
- `Digraph.Iso.reindex_adjMatrix`, `Digraph.Iso.reindex_adjMatrix_pow`,
  `Digraph.Iso.mapArrowWalkEquiv`, `Digraph.Iso.mapArrowWalkLengthEquiv`,
  `Digraph.Iso.card_finsetWalkLength_eq`
- `Digraph.finThreeCycle`, `Digraph.adjMatrix_pow_three_finThreeCycle_self`,
  `Digraph.adjMatrix_pow_two_finThreeCycle_self`, `Digraph.finsetWalkLength_bot`
-/

@[expose] public section

open Finset Function
open scoped Matrix
open PaperLib.Digraph (adjMatrix adjMatrix_apply)

namespace Digraph

/-! ### Finite Sets of Directed Walks of Prescribed Length -/

section FinsetWalkLength

variable {V : Type*} [Fintype V] (D : Digraph V)

/-- Classical finite set of directed walks of length `k` from `u` to `v` along `D.AdjHom`.
Extends by single arcs on the right (`ArrowWalk.cons`) to match left-to-right matrix
multiplication. -/
noncomputable def finsetWalkLength :
    ℕ → ∀ u v : V, Finset (TauCeti.ArrowWalk D.AdjHom u v)
  | 0, u, v => by
    classical
    exact if h : u = v then
      {Eq.rec (motive := fun x _ ↦ TauCeti.ArrowWalk D.AdjHom u x) (TauCeti.ArrowWalk.nil u) h}
    else ∅
  | k + 1, u, v => by
    classical
    exact Finset.univ.biUnion fun w : V ↦
      if hw : D.Adj w v then
        (finsetWalkLength k u w).map
          ⟨fun p ↦ p.cons ⟨hw⟩, fun p q hpq ↦ TauCeti.ArrowWalk.vertices_injective <| by
            have hv := congrArg TauCeti.ArrowWalk.vertices hpq
            simp only [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
              List.append_cancel_right_eq] at hv
            exact hv⟩
      else ∅

/-- Base case `k = 0` unfolding for `Digraph.finsetWalkLength`. -/
theorem finsetWalkLength_zero (u v : V) :
    D.finsetWalkLength 0 u v = by
      classical
      exact if h : u = v then
        {Eq.rec (motive := fun x _ ↦ TauCeti.ArrowWalk D.AdjHom u x) (TauCeti.ArrowWalk.nil u) h}
      else ∅ :=
  rfl

/-- Successor case `k + 1` unfolding for `Digraph.finsetWalkLength`. -/
theorem finsetWalkLength_succ (k : ℕ) (u v : V) :
    D.finsetWalkLength (k + 1) u v = by
      classical
      exact Finset.univ.biUnion fun w : V ↦
        if hw : D.Adj w v then
          (D.finsetWalkLength k u w).map
            ⟨fun p ↦ p.cons ⟨hw⟩, fun p q hpq ↦ TauCeti.ArrowWalk.vertices_injective <| by
              have hv := congrArg TauCeti.ArrowWalk.vertices hpq
              simp only [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
                List.append_cancel_right_eq] at hv
              exact hv⟩
        else ∅ :=
  rfl

/-- A directed walk `p : TauCeti.ArrowWalk D.AdjHom u v` belongs to `D.finsetWalkLength k u v` iff
it has length `k`. -/
@[simp, grind =] theorem mem_finsetWalkLength_iff {D : Digraph V} {k : ℕ} {u v : V}
    {p : TauCeti.ArrowWalk D.AdjHom u v} :
    p ∈ D.finsetWalkLength k u v ↔ p.length = k := by
  classical
  induction k generalizing u v with
  | zero =>
    rw [finsetWalkLength_zero]
    split_ifs with huv
    · subst huv
      simp only [Finset.mem_singleton]
      exact ⟨fun h ↦ h ▸ rfl, fun h ↦ @Quiver.Path.eq_nil_of_length_zero V ⟨D.AdjHom⟩ _ p h⟩
    · simp only [Finset.notMem_empty, false_iff]
      intro hp
      exact huv (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ u v p hp)
  | succ k ih =>
    rw [finsetWalkLength_succ, Finset.mem_biUnion]
    cases p with
    | nil =>
      refine ⟨?_, fun h ↦ absurd h (Nat.succ_ne_zero k).symm⟩
      rintro ⟨w, _, hw⟩
      split_ifs at hw with hwv
      · simp only [Finset.mem_map] at hw
        rcases hw with ⟨q, _, hq⟩
        have hlen := congrArg (TauCeti.ArrowWalk.length (Q := D.AdjHom)) hq
        have hlen' : (TauCeti.ArrowWalk.length (Q := D.AdjHom) q) + 1 = 0 := hlen
        exact (Nat.succ_ne_zero _ hlen').elim
      · simp at hw
    | @cons x _ q e =>
      have hcons :
          TauCeti.ArrowWalk.length (Q := D.AdjHom)
              (TauCeti.ArrowWalk.cons (Q := D.AdjHom) q e) =
            TauCeti.ArrowWalk.length (Q := D.AdjHom) q + 1 := rfl
      constructor
      · rintro ⟨w, _, hw⟩
        split_ifs at hw with hwv
        · simp only [Finset.mem_map] at hw
          rcases hw with ⟨q', hq'mem, hq'eq⟩
          have htl := congrArg (@Quiver.Path.toList V ⟨D.AdjHom⟩ u v) hq'eq
          change w :: @Quiver.Path.toList V ⟨D.AdjHom⟩ u w q' =
            x :: @Quiver.Path.toList V ⟨D.AdjHom⟩ u x q at htl
          obtain ⟨hxw, htl'⟩ := List.cons_eq_cons.mp htl
          subst hxw
          have hqq' : q' = q := @Quiver.Path.toList_injective V ⟨D.AdjHom⟩
            (fun _ _ ↦ Subsingleton.intro fun ⟨_⟩ ⟨_⟩ ↦ rfl) u w q' q htl'
          have hqmem : q ∈ D.finsetWalkLength k u w := hqq' ▸ hq'mem
          rw [hcons, ih.mp hqmem]
        · simp at hw
      · intro hlen
        refine ⟨x, Finset.mem_univ x, ?_⟩
        split_ifs with hx
        · rw [Finset.mem_map]
          refine ⟨q, ih.mpr (Nat.succ.inj (hcons.symm.trans hlen)), ?_⟩
          rcases e with ⟨_⟩
          rfl
        · exact absurd e.down hx

/-- As a set, `D.finsetWalkLength k u v` equals the set of length-`k` directed walks from `u`
to `v`. -/
theorem coe_finsetWalkLength (k : ℕ) (u v : V) :
    (D.finsetWalkLength k u v : Set (TauCeti.ArrowWalk D.AdjHom u v)) =
      {p : TauCeti.ArrowWalk D.AdjHom u v | p.length = k} := by
  ext p
  simp

/-- Finite type structure on `{p : TauCeti.ArrowWalk D.AdjHom u v | p.length = k}`. -/
noncomputable instance fintypeSetArrowWalkLength (u v : V) (k : ℕ) :
    Fintype {p : TauCeti.ArrowWalk D.AdjHom u v | p.length = k} :=
  Fintype.ofFinset (D.finsetWalkLength k u v) fun _ ↦ mem_finsetWalkLength_iff

/-- Finite type structure on `{p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k}`. -/
noncomputable instance fintypeSubtypeArrowWalkLength (u v : V) (k : ℕ) :
    Fintype {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k} :=
  inferInstanceAs <| Fintype {p : TauCeti.ArrowWalk D.AdjHom u v | p.length = k}

/-- The cardinality of `{p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k}` equals
`#(D.finsetWalkLength k u v)`. -/
theorem card_subtype_arrowWalk_length_eq (u v : V) (k : ℕ) :
    Fintype.card {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k} =
      #(D.finsetWalkLength k u v) :=
  Fintype.card_ofFinset (D.finsetWalkLength k u v) fun _ ↦ mem_finsetWalkLength_iff

/-- There is a unique walk of length `0` from `u` to itself. -/
theorem card_finsetWalkLength_zero_self (u : V) : #(D.finsetWalkLength 0 u u) = 1 := by
  rw [finsetWalkLength_zero]
  split_ifs with h
  · exact Finset.card_singleton _
  · exact (h rfl).elim

/-- There are no walks of length `0` between distinct vertices `u ≠ v`. -/
theorem card_finsetWalkLength_zero_of_ne {u v : V} (h : u ≠ v) :
    #(D.finsetWalkLength 0 u v) = 0 := by
  rw [finsetWalkLength_zero]
  split_ifs with huv
  · exact (h huv).elim
  · exact Finset.card_empty

@[simp] theorem finsetWalkLength_zero_self (u : V) :
    D.finsetWalkLength 0 u u = {TauCeti.ArrowWalk.nil u} := by
  rw [finsetWalkLength_zero]
  split_ifs with h
  · rfl
  · exact (h rfl).elim

/-- The finset of length-`0` walks between distinct vertices `u ≠ v` is empty. -/
theorem finsetWalkLength_zero_of_ne {u v : V} (h : u ≠ v) : D.finsetWalkLength 0 u v = ∅ := by
  rw [finsetWalkLength_zero]
  split_ifs with huv
  · exact (h huv).elim
  · rfl

/-- Step-by-step recurrence for the number of directed walks of length `k + 1` from `u` to `v`. -/
theorem card_finsetWalkLength_succ [DecidableRel D.Adj] (k : ℕ) (u v : V) :
    #(D.finsetWalkLength (k + 1) u v) =
      ∑ w : V, if D.Adj w v then #(D.finsetWalkLength k u w) else 0 := by
  classical
  rw [finsetWalkLength_succ, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : D.Adj w v <;> simp [hw]
  · intro w₁ _ w₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    split_ifs at hp₁ with hw₁
    · split_ifs at hp₂ with hw₂
      · simp only [Finset.mem_map] at hp₁ hp₂
        rcases hp₁ with ⟨q₁, _, hq₁⟩
        rcases hp₂ with ⟨q₂, _, hq₂⟩
        have htl := congrArg (@Quiver.Path.toList V ⟨D.AdjHom⟩ u v) (hq₁.trans hq₂.symm)
        change w₁ :: @Quiver.Path.toList V ⟨D.AdjHom⟩ u w₁ q₁ =
          w₂ :: @Quiver.Path.toList V ⟨D.AdjHom⟩ u w₂ q₂ at htl
        exact hne (List.cons_eq_cons.mp htl).1
      · exact (Finset.notMem_empty p hp₂).elim
    · exact (Finset.notMem_empty p hp₁).elim

/-- The empty digraph `⊥ : Digraph V` admits no walks of positive length. -/
@[simp] theorem finsetWalkLength_bot (k : ℕ) (u v : V) :
    (⊥ : Digraph V).finsetWalkLength (k + 1) u v = ∅ := by
  ext p
  simp only [mem_finsetWalkLength_iff, Finset.notMem_empty, iff_false]
  intro hlen
  cases p with
  | nil => exact Nat.succ_ne_zero k hlen.symm
  | cons _ e => exact e.down

end FinsetWalkLength

/-! ### Adjacency Matrix Powers and Walk Enumeration -/

section AdjMatrixPow

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Entry `(u, v)` of `(D.adjMatrix R) ^ k` equals `#(D.finsetWalkLength k u v)` cast to `R`. -/
theorem adjMatrix_pow_apply_eq_card_finsetWalkLength (D : Digraph V) (R : Type*) [Semiring R]
    (k : ℕ) (u v : V) :
    ((adjMatrix D R ^ k) u v) = (#(D.finsetWalkLength k u v) : R) := by
  induction k generalizing u v with
  | zero =>
    rw [pow_zero]
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv, card_finsetWalkLength_zero_of_ne D huv]
  | succ k ih =>
    classical
    rw [pow_succ, Matrix.mul_apply, D.card_finsetWalkLength_succ k u v, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [ih u w]
    by_cases hw : D.Adj w v <;> simp [hw]

/-- Over any semiring `R`, the `(u, v)` entry of `(D.adjMatrix R) ^ k` counts directed walks of
length `k` from `u` to `v` in `D`. -/
theorem adjMatrix_pow_apply_eq_card_walk (D : Digraph V) (R : Type*) [Semiring R] (k : ℕ)
    (u v : V) :
    ((adjMatrix D R ^ k) u v) =
      (Fintype.card {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k} : R) := by
  rw [D.adjMatrix_pow_apply_eq_card_finsetWalkLength R k u v, D.card_subtype_arrowWalk_length_eq]

/-- Over `ℕ`, entry `(u, v)` of `D.adjMatrix ℕ ^ k` literally equals the number of length-`k`
directed walks from `u` to `v`. -/
theorem adjMatrix_pow_apply_nat_eq_card (D : Digraph V) (k : ℕ) (u v : V) :
    (adjMatrix D ℕ ^ k) u v =
      Fintype.card {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k} := by
  simpa using D.adjMatrix_pow_apply_eq_card_walk ℕ k u v

/-- Casting entries of `(D.adjMatrix ℕ) ^ k` to any semiring `R` yields `(D.adjMatrix R) ^ k`. -/
theorem natCast_adjMatrix_pow (D : Digraph V) (R : Type*) [Semiring R] (k : ℕ) (u v : V) :
    (((adjMatrix D ℕ ^ k) u v : ℕ) : R) = (adjMatrix D R ^ k) u v := by
  rw [D.adjMatrix_pow_apply_nat_eq_card, D.adjMatrix_pow_apply_eq_card_walk]

/-- The trace of `(D.adjMatrix R) ^ k` equals the cast total number of closed directed walks of
length `k` in `D`. -/
theorem trace_adjMatrix_pow_eq_sum_card_closedWalks (D : Digraph V) (R : Type*) [Semiring R]
    (k : ℕ) :
    Matrix.trace (adjMatrix D R ^ k) =
      ∑ v : V, (Fintype.card {p : TauCeti.ArrowWalk D.AdjHom v v // p.length = k} : R) := by
  simp only [Matrix.trace, Matrix.diag_apply, adjMatrix_pow_apply_eq_card_walk]

/-- Over a characteristic-zero semiring `R`, `(D.adjMatrix R ^ k) u v ≠ 0` iff there exists at
least one directed walk of length `k` from `u` to `v` in `D`. -/
theorem adjMatrix_pow_apply_ne_zero_iff_exists_arrowWalk (D : Digraph V) (R : Type*)
    [Semiring R] [CharZero R] (k : ℕ) (u v : V) :
    (adjMatrix D R ^ k) u v ≠ 0 ↔ ∃ p : TauCeti.ArrowWalk D.AdjHom u v, p.length = k := by
  rw [D.adjMatrix_pow_apply_eq_card_finsetWalkLength R k u v, ne_eq, Nat.cast_eq_zero,
    Finset.card_eq_zero, ← ne_eq, ← Finset.nonempty_iff_ne_empty]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, mem_finsetWalkLength_iff.mp hp⟩,
    fun ⟨p, hp⟩ ↦ ⟨p, mem_finsetWalkLength_iff.mpr hp⟩⟩

/-- Over a characteristic-zero semiring `R`, `(D.adjMatrix R ^ k) u v = 1` iff there exists a
unique directed walk of length `k` from `u` to `v` in `D`. -/
theorem adjMatrix_pow_apply_eq_one_iff_existsUnique_arrowWalk (D : Digraph V) (R : Type*)
    [Semiring R] [CharZero R] (k : ℕ) (u v : V) :
    (adjMatrix D R ^ k) u v = 1 ↔ ∃! p : TauCeti.ArrowWalk D.AdjHom u v, p.length = k := by
  rw [D.adjMatrix_pow_apply_eq_card_finsetWalkLength R k u v, Nat.cast_eq_one, Finset.card_eq_one]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, mem_finsetWalkLength_iff.mp (hp ▸ Finset.mem_singleton_self p), fun q hq ↦ ?_⟩
    exact Finset.mem_singleton.mp (hp ▸ mem_finsetWalkLength_iff.mpr hq)
  · rintro ⟨p, hp, huniq⟩
    refine ⟨p, Finset.ext fun q ↦ ?_⟩
    simp only [Finset.mem_singleton, mem_finsetWalkLength_iff]
    exact ⟨fun hq ↦ huniq q hq, fun hqp ↦ hqp ▸ hp⟩

end AdjMatrixPow

/-! ### Digraph Isomorphism Invariance -/

section Isomorphism

variable {V W : Type*}

/-- Canonical equivalence between directed walks `TauCeti.ArrowWalk D.AdjHom s t` and
`TauCeti.ArrowWalk E.AdjHom (φ s) (φ t)` induced by a digraph isomorphism `φ : D.Iso E`. -/
noncomputable def Iso.mapArrowWalkEquiv {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (s t : V) :
    TauCeti.ArrowWalk D.AdjHom s t ≃ TauCeti.ArrowWalk E.AdjHom (φ s) (φ t) :=
  Equiv.ofBijective (Hom.mapArrowWalk φ.toRelEmbedding.toRelHom)
    ⟨fun p q h ↦ TauCeti.ArrowWalk.vertices_injective <| by
      have hv := congrArg (TauCeti.ArrowWalk.vertices (Q := E.AdjHom)) h
      simp only [Hom.vertices_mapArrowWalk, RelEmbedding.coe_toRelHom,
        RelIso.coe_toRelEmbedding] at hv
      exact List.map_injective_iff.mpr φ.injective hv,
    fun q ↦ by
      refine ⟨(D.arrowWalkEquiv s t).symm ⟨q.vertices.map φ.symm, ?_, ?_, ?_⟩, ?_⟩
      · simpa [List.isChain_map, φ.symm.map_rel_iff] using E.isChain_vertices q
      · cases hq : q.vertices with
        | nil => exact absurd hq (@Quiver.Path.vertices_ne_nil W ⟨E.AdjHom⟩ _ _ q)
        | cons a l =>
          have ha : a = φ s := by
            have hh := @Quiver.Path.vertices_head? W ⟨E.AdjHom⟩ (φ s) (φ t) q
            change (TauCeti.ArrowWalk.vertices (Q := E.AdjHom) q).head? = some (φ s) at hh
            rw [hq] at hh
            exact Option.some.inj hh
          simp [ha]
      · have hl := q.vertices_getLast?
        rw [List.getLast?_map, hl]
        simp
      · apply TauCeti.ArrowWalk.vertices_injective
        simp only [Hom.vertices_mapArrowWalk, RelEmbedding.coe_toRelHom,
          RelIso.coe_toRelEmbedding, vertices_arrowWalkEquiv_symm_apply, List.map_map]
        exact (List.map_congr_left fun x _ ↦ φ.apply_symm_apply x).trans
          (List.map_id q.vertices)⟩

@[simp] theorem Iso.mapArrowWalkEquiv_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {s t : V} (p : TauCeti.ArrowWalk D.AdjHom s t) :
    Iso.mapArrowWalkEquiv φ s t p = Hom.mapArrowWalk φ.toRelEmbedding.toRelHom p :=
  rfl

/-- Vertex lists of inverse-transported walks under `Digraph.Iso.mapArrowWalkEquiv`. -/
@[simp] theorem Iso.vertices_mapArrowWalkEquiv_symm_apply {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {s t : V} (q : TauCeti.ArrowWalk E.AdjHom (φ s) (φ t)) :
    ((Iso.mapArrowWalkEquiv φ s t).symm q).vertices = q.vertices.map φ.symm := by
  have h := congrArg (TauCeti.ArrowWalk.vertices (Q := E.AdjHom))
    ((Iso.mapArrowWalkEquiv φ s t).apply_symm_apply q)
  rw [Iso.mapArrowWalkEquiv_apply, Hom.vertices_mapArrowWalk] at h
  have hmap := congrArg (List.map φ.symm) h
  rw [List.map_map] at hmap
  have hid : (((Iso.mapArrowWalkEquiv φ s t).symm q).vertices).map (⇑φ.symm ∘ ⇑φ) =
      ((Iso.mapArrowWalkEquiv φ s t).symm q).vertices :=
    (List.map_congr_left fun x _ ↦ φ.symm_apply_apply x).trans (List.map_id _)
  exact hid.symm.trans hmap

/-- Canonical equivalence between length-`k` directed walks in `D` and `E` under a digraph
isomorphism `φ : D.Iso E`. -/
noncomputable def Iso.mapArrowWalkLengthEquiv {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (k : ℕ) (s t : V) :
    {p : TauCeti.ArrowWalk D.AdjHom s t // p.length = k} ≃
      {q : TauCeti.ArrowWalk E.AdjHom (φ s) (φ t) // q.length = k} where
  toFun p := ⟨Iso.mapArrowWalkEquiv φ s t p.1, by simp [p.2]⟩
  invFun q := ⟨(Iso.mapArrowWalkEquiv φ s t).symm q.1, by
    have hq := congrArg (TauCeti.ArrowWalk.length (Q := E.AdjHom))
      ((Iso.mapArrowWalkEquiv φ s t).apply_symm_apply q.1)
    rw [Iso.mapArrowWalkEquiv_apply, Hom.length_mapArrowWalk] at hq
    exact hq.trans q.2⟩
  left_inv p := Subtype.ext ((Iso.mapArrowWalkEquiv φ s t).symm_apply_apply p.1)
  right_inv q := Subtype.ext ((Iso.mapArrowWalkEquiv φ s t).apply_symm_apply q.1)

/-- Forward coercion evaluation for `Digraph.Iso.mapArrowWalkLengthEquiv`. -/
@[simp] theorem Iso.coe_mapArrowWalkLengthEquiv_apply {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (k : ℕ) {s t : V}
    (p : {p : TauCeti.ArrowWalk D.AdjHom s t // p.length = k}) :
    (Iso.mapArrowWalkLengthEquiv φ k s t p : TauCeti.ArrowWalk E.AdjHom (φ s) (φ t)) =
      Iso.mapArrowWalkEquiv φ s t p.1 :=
  rfl

/-- Inverse coercion evaluation for `Digraph.Iso.mapArrowWalkLengthEquiv`. -/
@[simp] theorem Iso.coe_mapArrowWalkLengthEquiv_symm_apply {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (k : ℕ) {s t : V}
    (q : {q : TauCeti.ArrowWalk E.AdjHom (φ s) (φ t) // q.length = k}) :
    ((Iso.mapArrowWalkLengthEquiv φ k s t).symm q : TauCeti.ArrowWalk D.AdjHom s t) =
      (Iso.mapArrowWalkEquiv φ s t).symm q.1 :=
  rfl

/-- Matrix reindexing along a digraph isomorphism `φ : D.Iso E` sends `D.adjMatrix R` to
`adjMatrix E R`. -/
theorem Iso.reindex_adjMatrix {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (R : Type*)
    [Zero R] [One R] :
    (adjMatrix D R).reindex φ.toEquiv φ.toEquiv = adjMatrix E R := by
  classical
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, adjMatrix_apply]
  change (if D.Adj (φ.symm u) (φ.symm v) then (1 : R) else 0) = if E.Adj u v then 1 else 0
  rw [φ.symm.map_rel_iff]

/-- Matrix reindexing along a digraph isomorphism `φ : D.Iso E` commutes with arbitrary matrix
powers of adjacency matrices. -/
theorem Iso.reindex_adjMatrix_pow [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (R : Type*) [Semiring R] (k : ℕ) :
    ((adjMatrix D R) ^ k).reindex φ.toEquiv φ.toEquiv = (adjMatrix E R) ^ k := by
  have hre : Matrix.reindexRingEquiv R φ.toEquiv (adjMatrix D R) = adjMatrix E R :=
    Iso.reindex_adjMatrix φ R
  have hm := congrArg (fun M ↦ M ^ k) hre
  rw [← map_pow] at hm
  exact hm

/-- A digraph isomorphism `φ : D.Iso E` preserves the number of length-`k` directed walks between
corresponding vertices. -/
theorem Iso.card_finsetWalkLength_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (k : ℕ) (s t : V) :
    #(E.finsetWalkLength k (φ s) (φ t)) = #(D.finsetWalkLength k s t) := by
  rw [← E.card_subtype_arrowWalk_length_eq, ← D.card_subtype_arrowWalk_length_eq]
  exact Fintype.card_congr (Iso.mapArrowWalkLengthEquiv φ k s t).symm

end Isomorphism

/-! ### Finite Witnesses on Three Vertices -/

section ConcreteWitnesses

/-- The directed $3$-cycle on `Fin 3` with arcs `0 → 1 → 2 → 0`. -/
def finThreeCycle : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)

theorem finThreeCycle_adj_iff {u v : Fin 3} :
    finThreeCycle.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) :=
  Iff.rfl

private theorem finThreeCycle_adj_zero_one : finThreeCycle.Adj 0 1 := by
  simp [finThreeCycle_adj_iff]

private theorem finThreeCycle_adj_one_two : finThreeCycle.Adj 1 2 := by
  simp [finThreeCycle_adj_iff]

private theorem finThreeCycle_adj_two_zero : finThreeCycle.Adj 2 0 := by
  simp [finThreeCycle_adj_iff]

/-- Every closed walk of length `3` from `0` to `0` in `finThreeCycle` has `(0, 0)` count `1`,
reflected directly by `(adjMatrix finThreeCycle ℝ ^ 3) 0 0 = 1`. -/
theorem adjMatrix_pow_three_finThreeCycle_self :
    (adjMatrix finThreeCycle ℝ ^ 3) 0 0 = 1 := by
  have heq :
      (∃! p : TauCeti.ArrowWalk finThreeCycle.AdjHom 0 0, p.length = 3) := by
    let p₀ : TauCeti.ArrowWalk finThreeCycle.AdjHom 0 0 :=
      (((TauCeti.ArrowWalk.nil 0).cons ⟨finThreeCycle_adj_zero_one⟩).cons
        ⟨finThreeCycle_adj_one_two⟩).cons ⟨finThreeCycle_adj_two_zero⟩
    refine ⟨p₀, rfl, fun q hq ↦ ?_⟩
    apply TauCeti.ArrowWalk.vertices_injective
    have hlen : q.vertices.length = 4 := by
      have hv : q.vertices.length = q.length + 1 :=
        @Quiver.Path.vertices_length _ ⟨finThreeCycle.AdjHom⟩ _ _ q
      omega
    have hch := finThreeCycle.isChain_vertices q
    have hhead : q.vertices.head? = some 0 :=
      @Quiver.Path.vertices_head? _ ⟨finThreeCycle.AdjHom⟩ 0 0 q
    have hlast : q.vertices.getLast? = some 0 := q.vertices_getLast?
    rcases List.length_eq_four.mp hlen with ⟨a, b, c, d, hverts⟩
    rw [hverts] at hhead hlast hch ⊢
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead hlast
    have hab : finThreeCycle.Adj 0 b := (List.isChain_cons_cons.mp hch).1
    have hb : b = 1 := by rcases hab with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp_all
    subst hb
    have hbc : finThreeCycle.Adj 1 c :=
      (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1
    have hc : c = 2 := by rcases hbc with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ <;> simp_all
    subst hc
    rfl
  exact (finThreeCycle.adjMatrix_pow_apply_eq_one_iff_existsUnique_arrowWalk ℝ 3 0 0).mpr heq

/-- In `finThreeCycle`, no directed walk of length `2` starts and ends at `0`, so
`(adjMatrix finThreeCycle ℝ ^ 2) 0 0 = 0`. -/
theorem adjMatrix_pow_two_finThreeCycle_self :
    (adjMatrix finThreeCycle ℝ ^ 2) 0 0 = 0 := by
  by_contra hne
  obtain ⟨q, hq⟩ :=
    (finThreeCycle.adjMatrix_pow_apply_ne_zero_iff_exists_arrowWalk ℝ 2 0 0).mp hne
  have hlen : q.vertices.length = 3 := by
    have hv : q.vertices.length = q.length + 1 :=
      @Quiver.Path.vertices_length _ ⟨finThreeCycle.AdjHom⟩ _ _ q
    omega
  have hch := finThreeCycle.isChain_vertices q
  have hhead : q.vertices.head? = some 0 :=
    @Quiver.Path.vertices_head? _ ⟨finThreeCycle.AdjHom⟩ 0 0 q
  have hlast : q.vertices.getLast? = some 0 := q.vertices_getLast?
  rcases List.length_eq_three.mp hlen with ⟨a, b, c, hverts⟩
  rw [hverts] at hhead hlast hch
  simp only [List.head?_cons, Option.some.injEq] at hhead
  simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
  subst hhead hlast
  have hab : finThreeCycle.Adj 0 b := (List.isChain_cons_cons.mp hch).1
  have hbc : finThreeCycle.Adj b 0 :=
    (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1
  have hb : b = 1 := by rcases hab with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp_all
  subst hb
  rcases hbc with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h

end ConcreteWitnesses

end Digraph
