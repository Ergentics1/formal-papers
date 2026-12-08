module

public import PaperLib.Combinatorics.SimpleGraph.HomDistinguishing
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum

/-!
# Cai–Fürer–Immerman Graphs, Parity Homomorphisms, and Component Homomorphism Counts

This module develops the Cai–Fürer–Immerman (CFI) construction, `ZMod 2` linear-algebraic
homomorphism-count bounds, oddomorphism extraction, and connected-component / disjoint-sum
homomorphism counting formulas for finite simple graphs, in Lean with standard Lean axioms:

1. **Oddomorphisms**:
   - `SimpleGraph.IsOddomorphism`, `SimpleGraph.isOddomorphism_iff`,
     `SimpleGraph.isOddomorphism_def`: parity-preserving homomorphisms `φ : A' →g F₀`
     accompanied by a vertex subset `W` whose odd-degree fiber condition holds over neighbors of
     `φ a` and which contains at least one odd fiber over `F₀`.
2. **Cai–Fürer–Immerman (CFI) graphs**:
   - `PaperLib.SimpleGraph.CFIVertex`, `PaperLib.SimpleGraph.CFIVertex.ext`,
     `SimpleGraph.instFiniteCFIVertex`: CFI vertices over a finite host graph `F₀` with parity
     charge `S : U₀ → ZMod 2`.
   - `PaperLib.SimpleGraph.cfiGraph`, `SimpleGraph.cfiGraph_adj`, `SimpleGraph.cfiProj`,
     `SimpleGraph.cfiProj_apply`: the CFI graph `cfiGraph F₀ S` and its base projection
     `cfiProj : cfiGraph F₀ S →g F₀`.
3. **Homomorphism counts into CFI graphs and oddomorphism extraction**:
   - `SimpleGraph.card_hom_cfiGraph_le`: twisting `F₀` by any charge `S` never increases the
     number of homomorphisms from a finite graph `A`.
   - `SimpleGraph.card_hom_cfiGraph_lt_self`: twisting at a single vertex `u₀` strictly
     decreases the number of homomorphisms from `F₀` itself.
   - `SimpleGraph.exists_isOddomorphism_of_card_hom_cfiGraph_ne`: whenever a finite graph `A`
     has different numbers of homomorphisms into `cfiGraph F₀ (Pi.single u₀ 1)` and
     `cfiGraph F₀ 0`, there exists a spanning subgraph `A' ≤ A` admitting an oddomorphism onto
     `F₀`.
4. **Disjoint-sum and connected-component homomorphism counts**:
   - `SimpleGraph.card_hom_sum_of_connected`: homomorphisms from a connected finite graph into
     `G ⊕g H` split additively as `Nat.card (F →g G) + Nat.card (F →g H)`.
   - `SimpleGraph.card_hom_eq_prod_connectedComponent`: homomorphisms from a finite graph `A`
     factor multiplicatively over its connected components.
   - `SimpleGraph.isHomIndistinguishable_of_connectedComponent`,
     `SimpleGraph.isHomIndistinguishable_sum_right`, and
     `SimpleGraph.card_hom_sum_right_lt_of_connectedComponents`: preservation of homomorphism
     indistinguishability and strict homomorphism-count separation under disjoint union with a
     finite graph `K`.

## Main declarations

* `SimpleGraph.IsOddomorphism`, `SimpleGraph.isOddomorphism_iff`,
  `SimpleGraph.isOddomorphism_def`.
* `PaperLib.SimpleGraph.CFIVertex`, `PaperLib.SimpleGraph.CFIVertex.ext`,
  `SimpleGraph.instFiniteCFIVertex`, `PaperLib.SimpleGraph.cfiGraph`, `SimpleGraph.cfiGraph_adj`,
  `SimpleGraph.cfiProj`, `SimpleGraph.cfiProj_apply`.
* `SimpleGraph.card_hom_cfiGraph_le`, `SimpleGraph.card_hom_cfiGraph_lt_self`,
  `SimpleGraph.exists_isOddomorphism_of_card_hom_cfiGraph_ne`.
* `SimpleGraph.card_hom_sum_of_connected`, `SimpleGraph.card_hom_eq_prod_connectedComponent`,
  `SimpleGraph.isHomIndistinguishable_of_connectedComponent`,
  `SimpleGraph.isHomIndistinguishable_sum_right`,
  `SimpleGraph.card_hom_sum_right_lt_of_connectedComponents`.

## Formalization notes

None.
-/

public section

namespace SimpleGraph

/-! ### 1. Oddomorphisms -/

section Oddomorphism

/-- An oddomorphism from a finite simple graph `A'` to `F₀` with witness set `W : Set V` is a
graph homomorphism `φ : A' →g F₀` such that for every `a : V` and neighbor `w` of `φ a`,
membership `a ∈ W` matches the parity of `A'`-neighbors of `a` mapped to `w`, and at least one
fiber of `W` under `φ` has odd cardinality. -/
structure IsOddomorphism {V U₀ : Type*} [Finite V]
    (A' : SimpleGraph V) (F₀ : SimpleGraph U₀) (φ : A' →g F₀) (W : Set V) : Prop where
  /-- Parity condition on neighbors of `a` mapped to each `F₀`-neighbor `w` of `φ a`. -/
  fiber_parity : ∀ (a : V) (w : U₀), F₀.Adj (φ a) w →
    (a ∈ W ↔ Odd {b : V | A'.Adj a b ∧ φ b = w}.ncard)
  /-- Existence of a vertex `u₀ : U₀` whose `W`-fiber has odd cardinality. -/
  exists_odd_fiber : ∃ u₀ : U₀, Odd (W ∩ φ ⁻¹' {u₀}).ncard

/-- Characterization of `SimpleGraph.IsOddomorphism`. -/
theorem isOddomorphism_iff {V U₀ : Type*} [Finite V]
    (A' : SimpleGraph V) (F₀ : SimpleGraph U₀) (φ : A' →g F₀) (W : Set V) :
    IsOddomorphism A' F₀ φ W ↔
      (∀ (a : V) (w : U₀), F₀.Adj (φ a) w →
        (a ∈ W ↔ Odd {b : V | A'.Adj a b ∧ φ b = w}.ncard)) ∧
      ∃ u₀ : U₀, Odd (W ∩ φ ⁻¹' {u₀}).ncard :=
  ⟨fun h ↦ ⟨h.fiber_parity, h.exists_odd_fiber⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Definitional unfolding of `SimpleGraph.IsOddomorphism`. -/
theorem isOddomorphism_def {V U₀ : Type*} [Finite V]
    (A' : SimpleGraph V) (F₀ : SimpleGraph U₀) (φ : A' →g F₀) (W : Set V) :
    IsOddomorphism A' F₀ φ W =
      ((∀ (a : V) (w : U₀), F₀.Adj (φ a) w →
        (a ∈ W ↔ Odd {b : V | A'.Adj a b ∧ φ b = w}.ncard)) ∧
      ∃ u₀ : U₀, Odd (W ∩ φ ⁻¹' {u₀}).ncard) :=
  propext (isOddomorphism_iff A' F₀ φ W)

end Oddomorphism

/-! ### 2. Cai–Fürer–Immerman Graphs -/

end SimpleGraph

namespace PaperLib.SimpleGraph

/-- A vertex of the Cai–Fürer–Immerman graph over `F₀` with parity charge `S : U₀ → ZMod 2`
consists of a base vertex `base : U₀` together with a `ZMod 2`-valued selector supported on
`F₀`-neighbors of `base` whose sum equals `S base`. -/
structure CFIVertex {U₀ : Type*} (F₀ : _root_.SimpleGraph U₀) [Fintype U₀] [DecidableEq U₀]
    [DecidableRel F₀.Adj] (S : U₀ → ZMod 2) where
  /-- Underlying base vertex in `U₀`. -/
  base : U₀
  /-- Selector bits indexed by `U₀`. -/
  sel : U₀ → ZMod 2
  /-- The selector vanishes outside `F₀`-neighbors of `base`. -/
  support : ∀ w : U₀, ¬ F₀.Adj base w → sel w = 0
  /-- Sum of selector bits over neighbors of `base` equals the charge `S base`. -/
  parity : ∑ w ∈ F₀.neighborFinset base, sel w = S base

/-- Extensionality for `PaperLib.SimpleGraph.CFIVertex`: equality depends only on `base` and
`sel`. -/
@[ext]
theorem CFIVertex.ext {U₀ : Type*} {F₀ : _root_.SimpleGraph U₀} [Fintype U₀] [DecidableEq U₀]
    [DecidableRel F₀.Adj] {S : U₀ → ZMod 2} {x y : CFIVertex F₀ S}
    (hbase : x.base = y.base) (hsel : x.sel = y.sel) : x = y := by
  cases x
  cases y
  subst hbase
  subst hsel
  rfl

/-- The Cai–Fürer–Immerman graph over `F₀` with charge `S : U₀ → ZMod 2`. Two CFI vertices
`x` and `y` are adjacent iff their base vertices are adjacent in `F₀` and their selectors agree
on the edge between them (`x.sel y.base = y.sel x.base`). -/
@[expose]
def cfiGraph {U₀ : Type*} (F₀ : _root_.SimpleGraph U₀) [Fintype U₀] [DecidableEq U₀]
    [DecidableRel F₀.Adj] (S : U₀ → ZMod 2) : _root_.SimpleGraph (CFIVertex F₀ S) where
  Adj x y := F₀.Adj x.base y.base ∧ x.sel y.base = y.sel x.base
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ F₀.ne_of_adj h.1 rfl⟩

end PaperLib.SimpleGraph

namespace SimpleGraph

open PaperLib.SimpleGraph (CFIVertex cfiGraph)

section CFIGraph

/-- `CFIVertex F₀ S` is finite whenever `U₀` is finite. -/
instance instFiniteCFIVertex {U₀ : Type*} (F₀ : SimpleGraph U₀) [Fintype U₀] [DecidableEq U₀]
    [DecidableRel F₀.Adj] (S : U₀ → ZMod 2) : Finite (CFIVertex F₀ S) :=
  Finite.of_injective (fun x : CFIVertex F₀ S ↦ (x.base, x.sel))
    (fun _ _ h ↦ CFIVertex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

/-- Characterization of adjacency in `PaperLib.SimpleGraph.cfiGraph`. -/
@[simp, grind =]
theorem cfiGraph_adj {U₀ : Type*} (F₀ : SimpleGraph U₀) [Fintype U₀] [DecidableEq U₀]
    [DecidableRel F₀.Adj] (S : U₀ → ZMod 2) (x y : CFIVertex F₀ S) :
    (cfiGraph F₀ S).Adj x y ↔ F₀.Adj x.base y.base ∧ x.sel y.base = y.sel x.base :=
  Iff.rfl

/-- Canonical projection from `cfiGraph F₀ S` to the base graph `F₀`. -/
@[expose]
def cfiProj {U₀ : Type*} {F₀ : SimpleGraph U₀} [Fintype U₀] [DecidableEq U₀]
    [DecidableRel F₀.Adj] {S : U₀ → ZMod 2} : cfiGraph F₀ S →g F₀ where
  toFun x := x.base
  map_rel' h := ((cfiGraph_adj F₀ S _ _).mp h).1

/-- Application formula for `SimpleGraph.cfiProj`. -/
@[simp]
theorem cfiProj_apply {U₀ : Type*} {F₀ : SimpleGraph U₀} [Fintype U₀] [DecidableEq U₀]
    [DecidableRel F₀.Adj] {S : U₀ → ZMod 2} (x : CFIVertex F₀ S) :
    cfiProj x = x.base :=
  rfl

end CFIGraph

/-! ### 3. CFI Homomorphism Counts and Oddomorphism Extraction -/

section CFIHomCounts

private lemma zmod2_add_self_eq_zero (a : ZMod 2) : a + a = 0 := by
  apply ZMod.val_injective
  simp only [ZMod.val_add, ZMod.val_zero]
  have ha := ZMod.val_lt a
  omega

private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rw [← Function.Injective.eq_iff (ZMod.val_injective (n := 2)),
    ← Function.Injective.eq_iff (ZMod.val_injective (n := 2))]
  simp only [ZMod.val_add, ZMod.val_zero]
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  omega

private lemma zmod2_ne_zero_iff (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  rw [ne_eq, ← Function.Injective.eq_iff (ZMod.val_injective (n := 2)),
    ← Function.Injective.eq_iff (ZMod.val_injective (n := 2))]
  simp only [ZMod.val_zero, ZMod.val_one]
  have ha := ZMod.val_lt a
  omega

private lemma zmod2_natCast_eq_one_iff (n : ℕ) : (n : ZMod 2) = 1 ↔ Odd n := by
  rw [← zmod2_ne_zero_iff, ne_eq, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd,
    Nat.not_even_iff_odd]

private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b :=
  sub_eq_iff_eq_add.mpr (by rw [add_assoc, zmod2_add_self_eq_zero, add_zero])

private abbrev LiftVar {V U₀ : Type*} {F₀ : SimpleGraph U₀} {A : SimpleGraph V}
    (φ : A →g F₀) :=
  {p : V × U₀ // F₀.Adj (φ p.1) p.2}

private noncomputable def cfiEdgeVal {V U₀ : Type*} {F₀ : SimpleGraph U₀} {A : SimpleGraph V}
    (φ : A →g F₀) (x : LiftVar φ → ZMod 2) (e : Sym2 V) : ZMod 2 := by
  classical
  exact Sym2.lift
    ⟨fun a b ↦ if h : A.Adj a b then
        x ⟨(a, φ b), φ.map_adj h⟩ + x ⟨(b, φ a), φ.map_adj h.symm⟩
      else 0,
     fun a b ↦ by
       by_cases h : A.Adj a b
       · have h' : A.Adj b a := h.symm
         simp only [h, h', ↓reduceDIte, add_comm]
       · have h' : ¬ A.Adj b a := fun hba ↦ h hba.symm
         simp only [h, h', ↓reduceDIte]⟩
    e

private lemma cfiEdgeVal_mk {V U₀ : Type*} {F₀ : SimpleGraph U₀} {A : SimpleGraph V}
    (φ : A →g F₀) (x : LiftVar φ → ZMod 2) {a b : V} (hab : A.Adj a b) :
    cfiEdgeVal φ x s(a, b) =
      x ⟨(a, φ b), φ.map_adj hab⟩ + x ⟨(b, φ a), φ.map_adj hab.symm⟩ := by
  classical
  unfold cfiEdgeVal
  rw [Sym2.lift_mk]
  dsimp
  split_ifs
  rfl

private noncomputable def cfiLiftMap {V U₀ : Type*} {F₀ : SimpleGraph U₀} [Fintype U₀]
    [DecidableRel F₀.Adj] {A : SimpleGraph V} (φ : A →g F₀)
    (x : LiftVar φ → ZMod 2) : (V ⊕ A.edgeSet) → ZMod 2
  | Sum.inl a =>
    ∑ w ∈ F₀.neighborFinset (φ a),
      if h : F₀.Adj (φ a) w then x ⟨(a, w), h⟩ else 0
  | Sum.inr e => cfiEdgeVal φ x e.1

private lemma cfiLiftMap_zero {V U₀ : Type*} {F₀ : SimpleGraph U₀} [Fintype U₀]
    [DecidableRel F₀.Adj] {A : SimpleGraph V} (φ : A →g F₀) :
    cfiLiftMap φ 0 = 0 := by
  ext i
  rcases i with a | ⟨e, he⟩
  · simp [cfiLiftMap]
  · induction e using Sym2.ind with
    | _ a b => simp [cfiLiftMap, cfiEdgeVal_mk φ _ he]

private lemma cfiLiftMap_add {V U₀ : Type*} {F₀ : SimpleGraph U₀} [Fintype U₀]
    [DecidableRel F₀.Adj] {A : SimpleGraph V} (φ : A →g F₀)
    (x y : LiftVar φ → ZMod 2) :
    cfiLiftMap φ (x + y) = cfiLiftMap φ x + cfiLiftMap φ y := by
  ext i
  rcases i with a | ⟨e, he⟩
  · simp only [cfiLiftMap, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hadj : F₀.Adj (φ a) w := (F₀.mem_neighborFinset _ _).mp hw
    simp [hadj]
  · induction e using Sym2.ind with
    | _ a b =>
      have hab : A.Adj a b := he
      simp only [cfiLiftMap, Pi.add_apply, cfiEdgeVal_mk φ _ hab]
      exact add_add_add_comm _ _ _ _

private lemma cfiLiftMap_sub {V U₀ : Type*} {F₀ : SimpleGraph U₀} [Fintype U₀]
    [DecidableRel F₀.Adj] {A : SimpleGraph V} (φ : A →g F₀)
    (x y : LiftVar φ → ZMod 2) :
    cfiLiftMap φ (x - y) = cfiLiftMap φ x - cfiLiftMap φ y := by
  have hxy : x - y = x + y := funext fun p ↦ zmod2_sub_eq_add _ _
  have hrhs : cfiLiftMap φ x - cfiLiftMap φ y = cfiLiftMap φ x + cfiLiftMap φ y :=
    funext fun i ↦ zmod2_sub_eq_add _ _
  rw [hxy, hrhs, cfiLiftMap_add]

private def cfiRhs {V U₀ : Type*} {F₀ : SimpleGraph U₀} {A : SimpleGraph V}
    (φ : A →g F₀) (S : U₀ → ZMod 2) : (V ⊕ A.edgeSet) → ZMod 2
  | Sum.inl a => S (φ a)
  | Sum.inr _ => 0

private noncomputable def cfiLiftEquiv {V U₀ : Type*} {F₀ : SimpleGraph U₀} [Fintype U₀]
    [DecidableEq U₀] [DecidableRel F₀.Adj] {A : SimpleGraph V}
    (φ : A →g F₀) (S : U₀ → ZMod 2) :
    {ψ : A →g cfiGraph F₀ S // cfiProj.comp ψ = φ} ≃
      {x : LiftVar φ → ZMod 2 // cfiLiftMap φ x = cfiRhs φ S} where
  toFun ψ :=
    ⟨fun p ↦ (ψ.1 p.1.1).sel p.1.2, by
      have hbase : ∀ a, (ψ.1 a).base = φ a := fun a ↦ DFunLike.congr_fun ψ.2 a
      ext i
      rcases i with a | ⟨e, he⟩
      · simp only [cfiLiftMap, cfiRhs]
        have hsum : (∑ w ∈ F₀.neighborFinset (φ a),
            if h : F₀.Adj (φ a) w then (ψ.1 a).sel w else 0) =
            ∑ w ∈ F₀.neighborFinset (ψ.1 a).base, (ψ.1 a).sel w := by
          have hcongr : (∑ w ∈ F₀.neighborFinset (φ a),
              if h : F₀.Adj (φ a) w then (ψ.1 a).sel w else 0) =
              ∑ w ∈ F₀.neighborFinset (φ a), (ψ.1 a).sel w := by
            refine Finset.sum_congr rfl fun w hw ↦ ?_
            exact dite_eq_left ((F₀.mem_neighborFinset _ _).mp hw)
          rw [hcongr, hbase a]
        rw [hsum, (ψ.1 a).parity, hbase a]
      · induction e using Sym2.ind with
        | _ a b =>
          have hab : A.Adj a b := he
          have hadj : (cfiGraph F₀ S).Adj (ψ.1 a) (ψ.1 b) := ψ.1.map_adj hab
          rw [cfiGraph_adj, hbase a, hbase b] at hadj
          simp only [cfiLiftMap, cfiEdgeVal_mk φ _ hab, cfiRhs]
          rw [hadj.2]
          exact zmod2_add_self_eq_zero _⟩
  invFun x :=
    ⟨{ toFun := fun a ↦
        { base := φ a
          sel := fun w ↦ if h : F₀.Adj (φ a) w then x.1 ⟨(a, w), h⟩ else 0
          support := fun _ hw ↦ dite_eq_right hw
          parity := by
            have hx := congr_fun x.2 (Sum.inl a)
            simpa [cfiLiftMap, cfiRhs] using hx }
       map_rel' := fun {a b} hab ↦ by
        rw [cfiGraph_adj]
        refine ⟨φ.map_adj hab, ?_⟩
        have hx := congr_fun x.2 (Sum.inr ⟨s(a, b), hab⟩)
        simp only [cfiLiftMap, cfiEdgeVal_mk φ _ hab, cfiRhs] at hx
        dsimp
        rw [dite_eq_left (φ.map_adj hab), dite_eq_left (φ.map_adj hab.symm)]
        exact (zmod2_add_eq_zero_iff _ _).mp hx },
     by ext a; rfl⟩
  left_inv ψ := by
    have hbase : ∀ a, (ψ.1 a).base = φ a := fun a ↦ by
      simpa [cfiProj_apply] using DFunLike.congr_fun ψ.2 a
    refine Subtype.ext (DFunLike.ext _ _ fun a ↦ CFIVertex.ext (hbase a).symm (funext fun w ↦ ?_))
    change (if h : F₀.Adj (φ a) w then (ψ.1 a).sel w else 0) = (ψ.1 a).sel w
    by_cases hw : F₀.Adj (φ a) w
    · exact dite_eq_left hw
    · rw [dite_eq_right hw]
      have hw' : ¬ F₀.Adj (ψ.1 a).base w := by rwa [hbase a]
      exact ((ψ.1 a).support w hw').symm
  right_inv x := by
    refine Subtype.ext (funext fun ⟨⟨a, w⟩, h⟩ ↦ ?_)
    exact dite_eq_left h

private lemma card_cfiLift_le {V U₀ : Type*} {F₀ : SimpleGraph U₀} [Fintype U₀]
    [DecidableEq U₀] [DecidableRel F₀.Adj] {A : SimpleGraph V}
    (φ : A →g F₀) (S : U₀ → ZMod 2) :
    Nat.card {ψ : A →g cfiGraph F₀ S // cfiProj.comp ψ = φ} ≤
      Nat.card {ψ : A →g cfiGraph F₀ 0 // cfiProj.comp ψ = φ} := by
  rw [Nat.card_congr (cfiLiftEquiv φ S), Nat.card_congr (cfiLiftEquiv φ 0)]
  by_cases hmem : cfiRhs φ S ∈ Set.range (cfiLiftMap φ)
  · obtain ⟨x₀, hx₀⟩ := hmem
    have h0 : cfiRhs φ 0 = 0 := by ext (a | e) <;> rfl
    have heq : {x : LiftVar φ → ZMod 2 // cfiLiftMap φ x = cfiRhs φ S} ≃
        {x : LiftVar φ → ZMod 2 // cfiLiftMap φ x = cfiRhs φ 0} :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x - x₀, by rw [cfiLiftMap_sub, hx, hx₀, sub_self, h0]⟩
        invFun := fun ⟨k, hk⟩ ↦ ⟨x₀ + k, by rw [cfiLiftMap_add, hx₀, hk, h0, add_zero]⟩
        left_inv := fun ⟨x, _⟩ ↦ by ext p; simp
        right_inv := fun ⟨k, _⟩ ↦ by ext p; simp }
    exact (Nat.card_congr heq).le
  · have hemp : IsEmpty {x : LiftVar φ → ZMod 2 // cfiLiftMap φ x = cfiRhs φ S} :=
      ⟨fun ⟨x, hx⟩ ↦ hmem ⟨x, hx⟩⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

private lemma card_cfiLift_eq_of_mem_range {V U₀ : Type*} {F₀ : SimpleGraph U₀} [Fintype U₀]
    [DecidableEq U₀] [DecidableRel F₀.Adj] {A : SimpleGraph V}
    {φ : A →g F₀} {S : U₀ → ZMod 2} (hmem : cfiRhs φ S ∈ Set.range (cfiLiftMap φ)) :
    Nat.card {ψ : A →g cfiGraph F₀ S // cfiProj.comp ψ = φ} =
      Nat.card {ψ : A →g cfiGraph F₀ 0 // cfiProj.comp ψ = φ} := by
  rw [Nat.card_congr (cfiLiftEquiv φ S), Nat.card_congr (cfiLiftEquiv φ 0)]
  obtain ⟨x₀, hx₀⟩ := hmem
  have h0 : cfiRhs φ 0 = 0 := by ext (a | e) <;> rfl
  refine Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x - x₀, by rw [cfiLiftMap_sub, hx, hx₀, sub_self, h0]⟩
      invFun := fun ⟨k, hk⟩ ↦ ⟨x₀ + k, by rw [cfiLiftMap_add, hx₀, hk, h0, add_zero]⟩
      left_inv := fun ⟨x, _⟩ ↦ by ext p; simp
      right_inv := fun ⟨k, _⟩ ↦ by ext p; simp }

private def homCfiSigmaEquiv {V U₀ : Type*} {F₀ : SimpleGraph U₀} [Fintype U₀]
    [DecidableEq U₀] [DecidableRel F₀.Adj] (A : SimpleGraph V) (S : U₀ → ZMod 2) :
    (A →g cfiGraph F₀ S) ≃ Σ φ : A →g F₀, {ψ : A →g cfiGraph F₀ S // cfiProj.comp ψ = φ} where
  toFun ψ := ⟨cfiProj.comp ψ, ⟨ψ, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by rcases p with ⟨φ, ⟨ψ, rfl⟩⟩; rfl

private lemma finite_hom {V W : Type*} [Finite V] [Finite W]
    (A : SimpleGraph V) (B : SimpleGraph W) : Finite (A →g B) :=
  Finite.of_injective (fun ψ : A →g B ↦ (ψ : V → W)) DFunLike.coe_injective

/-- For any finite simple graph `A`, base graph `F₀`, and parity charge `S : U₀ → ZMod 2`,
the number of homomorphisms from `A` into `cfiGraph F₀ S` is at most the number of homomorphisms
from `A` into the untwisted graph `cfiGraph F₀ 0`. -/
theorem card_hom_cfiGraph_le {V U₀ : Type*} [Finite V] (F₀ : SimpleGraph U₀) [Fintype U₀]
    [DecidableEq U₀] [DecidableRel F₀.Adj] (A : SimpleGraph V) (S : U₀ → ZMod 2) :
    Nat.card (A →g cfiGraph F₀ S) ≤ Nat.card (A →g cfiGraph F₀ 0) := by
  classical
  have _ : Finite (A →g F₀) := finite_hom A F₀
  have _ : ∀ φ : A →g F₀, Finite {ψ : A →g cfiGraph F₀ S // cfiProj.comp ψ = φ} :=
    fun _ ↦ @Subtype.finite _ (finite_hom A (cfiGraph F₀ S)) _
  have _ : ∀ φ : A →g F₀, Finite {ψ : A →g cfiGraph F₀ 0 // cfiProj.comp ψ = φ} :=
    fun _ ↦ @Subtype.finite _ (finite_hom A (cfiGraph F₀ 0)) _
  let _ : Fintype (A →g F₀) := Fintype.ofFinite _
  rw [Nat.card_congr (homCfiSigmaEquiv A S), Nat.card_congr (homCfiSigmaEquiv A 0),
    Nat.card_sigma, Nat.card_sigma]
  exact Finset.sum_le_sum fun φ _ ↦ card_cfiLift_le φ S

/-- Twisting `F₀` by a unit charge `Pi.single u₀ 1` strictly decreases the number of
homomorphisms from `F₀` itself compared to the untwisted CFI graph `cfiGraph F₀ 0`. -/
theorem card_hom_cfiGraph_lt_self {U₀ : Type*} (F₀ : SimpleGraph U₀) [Fintype U₀]
    [DecidableEq U₀] [DecidableRel F₀.Adj] (u₀ : U₀) :
    Nat.card (F₀ →g cfiGraph F₀ (Pi.single u₀ 1)) < Nat.card (F₀ →g cfiGraph F₀ 0) := by
  classical
  have _ : Finite (F₀ →g F₀) := finite_hom F₀ F₀
  have _ : ∀ φ : F₀ →g F₀,
      Finite {ψ : F₀ →g cfiGraph F₀ (Pi.single u₀ 1) // cfiProj.comp ψ = φ} :=
    fun _ ↦ @Subtype.finite _ (finite_hom F₀ (cfiGraph F₀ (Pi.single u₀ 1))) _
  have _ : ∀ φ : F₀ →g F₀, Finite {ψ : F₀ →g cfiGraph F₀ 0 // cfiProj.comp ψ = φ} :=
    fun _ ↦ @Subtype.finite _ (finite_hom F₀ (cfiGraph F₀ 0)) _
  let _ : Fintype (F₀ →g F₀) := Fintype.ofFinite _
  rw [Nat.card_congr (homCfiSigmaEquiv F₀ (Pi.single u₀ 1)),
    Nat.card_congr (homCfiSigmaEquiv F₀ 0), Nat.card_sigma, Nat.card_sigma]
  refine Finset.sum_lt_sum (fun φ _ ↦ card_cfiLift_le φ (Pi.single u₀ 1)) ?_
  refine ⟨Hom.id, Finset.mem_univ _, ?_⟩
  have hpos0 : 0 < Nat.card {ψ : F₀ →g cfiGraph F₀ 0 // cfiProj.comp ψ = Hom.id} := by
    rw [Nat.card_congr (cfiLiftEquiv (Hom.id : F₀ →g F₀) 0)]
    have h0 : cfiLiftMap (Hom.id : F₀ →g F₀) 0 = cfiRhs (Hom.id : F₀ →g F₀) 0 := by
      rw [cfiLiftMap_zero]
      ext (a | e) <;> rfl
    have _ : Nonempty {x : LiftVar (Hom.id : F₀ →g F₀) → ZMod 2 //
        cfiLiftMap (Hom.id : F₀ →g F₀) x = cfiRhs (Hom.id : F₀ →g F₀) 0} := ⟨⟨0, h0⟩⟩
    exact Nat.card_pos
  have hzeroS : Nat.card {ψ : F₀ →g cfiGraph F₀ (Pi.single u₀ 1) //
      cfiProj.comp ψ = Hom.id} = 0 := by
    rw [Nat.card_congr (cfiLiftEquiv (Hom.id : F₀ →g F₀) (Pi.single u₀ 1))]
    suffices IsEmpty {x : LiftVar (Hom.id : F₀ →g F₀) → ZMod 2 //
        cfiLiftMap (Hom.id : F₀ →g F₀) x = cfiRhs (Hom.id : F₀ →g F₀) (Pi.single u₀ 1)} by
      exact Nat.card_of_isEmpty
    refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
    let _ : Fintype (LiftVar (Hom.id : F₀ →g F₀)) := Fintype.ofFinite _
    let _ : Fintype F₀.edgeSet := Fintype.ofFinite _
    have hsum_eq := congrArg (fun f ↦ ∑ i : U₀ ⊕ F₀.edgeSet, f i) hx
    have hlhs : (∑ i : U₀ ⊕ F₀.edgeSet, cfiLiftMap (Hom.id : F₀ →g F₀) x i) = 0 := by
      rw [Fintype.sum_sum_type]
      have hinl : (∑ a : U₀, cfiLiftMap (Hom.id : F₀ →g F₀) x (Sum.inl a)) =
          ∑ p : LiftVar (Hom.id : F₀ →g F₀), x p := by
        rw [← Finset.sum_fiberwise (Finset.univ : Finset (LiftVar (Hom.id : F₀ →g F₀)))
          (fun p ↦ p.1.1) x]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [cfiLiftMap]
        refine (Finset.sum_bij (fun p _ ↦ p.1.2)
          (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun w hw ↦ ?_) (fun p hp ↦ ?_)).symm
        · have hp_eq : p.1.1 = a := (Finset.mem_filter.mp hp).2
          exact (F₀.mem_neighborFinset _ _).mpr (hp_eq ▸ p.2)
        · have h₁ : p₁.1.1 = a := (Finset.mem_filter.mp hp₁).2
          have h₂ : p₂.1.1 = a := (Finset.mem_filter.mp hp₂).2
          exact Subtype.ext (Prod.ext (h₁.trans h₂.symm) heq)
        · exact ⟨⟨(a, w), (F₀.mem_neighborFinset _ _).mp hw⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · rcases p with ⟨⟨a', w⟩, h'⟩
          have hp_eq : a' = a := (Finset.mem_filter.mp hp).2
          subst hp_eq
          dsimp only at h' ⊢
          rw [dite_eq_left h']
      have hinr : (∑ e : F₀.edgeSet, cfiLiftMap (Hom.id : F₀ →g F₀) x (Sum.inr e)) =
          ∑ p : LiftVar (Hom.id : F₀ →g F₀), x p := by
        rw [← Finset.sum_fiberwise (Finset.univ : Finset (LiftVar (Hom.id : F₀ →g F₀)))
          (fun p ↦ (⟨s(p.1.1, p.1.2), F₀.mem_edgeSet.mpr p.2⟩ : F₀.edgeSet)) x]
        refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
        induction e using Sym2.ind with
        | _ a b =>
          have hab : F₀.Adj a b := he
          have hne_ab : a ≠ b := F₀.ne_of_adj hab
          let p₁ : LiftVar (Hom.id : F₀ →g F₀) := ⟨(a, b), hab⟩
          let p₂ : LiftVar (Hom.id : F₀ →g F₀) := ⟨(b, a), hab.symm⟩
          have hp12 : p₁ ≠ p₂ := fun h ↦ hne_ab (congrArg (fun p ↦ p.1.1) h)
          have hfilt : Finset.univ.filter (fun p : LiftVar (Hom.id : F₀ →g F₀) ↦
              (⟨s(p.1.1, p.1.2), F₀.mem_edgeSet.mpr p.2⟩ : F₀.edgeSet) =
                ⟨s(a, b), he⟩) = {p₁, p₂} := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · intro hp
              have hp' : s(p.1.1, p.1.2) = s(a, b) := congrArg Subtype.val hp
              simp only [Sym2.eq_iff] at hp'
              rcases hp' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
              · left; exact Subtype.ext (Prod.ext h₁ h₂)
              · right; exact Subtype.ext (Prod.ext h₁ h₂)
            · rintro (rfl | rfl)
              · rfl
              · exact Subtype.ext (Sym2.eq_swap)
          rw [hfilt, Finset.sum_pair hp12]
          simp only [cfiLiftMap, cfiEdgeVal_mk _ _ hab, Hom.coe_id, id_eq]
          rfl
      rw [hinl, hinr]
      exact zmod2_add_self_eq_zero _
    have hrhs : (∑ i : U₀ ⊕ F₀.edgeSet,
        cfiRhs (Hom.id : F₀ →g F₀) (Pi.single u₀ 1) i) = 1 := by
      rw [Fintype.sum_sum_type]
      have h1 : (∑ a : U₀, cfiRhs (Hom.id : F₀ →g F₀) (Pi.single u₀ 1) (Sum.inl a)) = 1 := by
        simp [cfiRhs]
      have h2 : (∑ e : F₀.edgeSet,
          cfiRhs (Hom.id : F₀ →g F₀) (Pi.single u₀ 1) (Sum.inr e)) = 0 := by
        simp [cfiRhs]
      rw [h1, h2, add_zero]
    rw [hlhs, hrhs] at hsum_eq
    exact zero_ne_one hsum_eq
  omega

private lemma exists_zmod2_dot_eq_zero_and_one_fin :
    ∀ (n : ℕ) (S : Set (Fin n → ZMod 2)),
      0 ∈ S → (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) → ∀ {v : Fin n → ZMod 2}, v ∉ S →
        ∃ c : Fin n → ZMod 2,
          (∀ s ∈ S, ∑ i : Fin n, s i * c i = 0) ∧ (∑ i : Fin n, v i * c i) = 1
  | 0, S, h0, _, v, hv => by
    have hv0 : v = 0 := funext fun i ↦ Fin.elim0 i
    exact absurd (hv0 ▸ h0) hv
  | n + 1, S, h0, hadd, v, hv => by
    classical
    let S' : Set (Fin n → ZMod 2) := {s' | Fin.cons (α := fun _ ↦ ZMod 2) 0 s' ∈ S}
    have h0' : (0 : Fin n → ZMod 2) ∈ S' := by
      change @Fin.cons n (fun _ ↦ ZMod 2) 0 0 ∈ S
      have hcons : @Fin.cons n (fun _ ↦ ZMod 2) 0 0 = 0 := by
        ext i; cases i using Fin.cases with
        | zero => rfl
        | succ _ => rfl
      rwa [hcons]
    have hadd' : ∀ x ∈ S', ∀ y ∈ S', x + y ∈ S' := by
      intro x hx y hy
      change Fin.cons (α := fun _ ↦ ZMod 2) 0 (x + y) ∈ S
      have hcons : Fin.cons (α := fun _ ↦ ZMod 2) 0 (x + y) =
          Fin.cons (α := fun _ ↦ ZMod 2) 0 x + Fin.cons (α := fun _ ↦ ZMod 2) 0 y := by
        ext i; cases i using Fin.cases with
        | zero => simp
        | succ _ => rfl
      rw [hcons]
      exact hadd _ hx _ hy
    have hcons_tail : ∀ {f : Fin (n + 1) → ZMod 2},
        f 0 = 0 → Fin.cons (α := fun _ ↦ ZMod 2) 0 (Fin.tail f) = f := by
      intro f hf0
      ext i
      cases i using Fin.cases with
      | zero => exact hf0.symm
      | succ _ => rfl
    by_cases h1 : ∃ s₀ ∈ S, s₀ 0 = 1
    · obtain ⟨s₀, hs₀, hs₀_zero⟩ := h1
      let v' : Fin (n + 1) → ZMod 2 := if v 0 = 0 then v else v + s₀
      have hv'0 : v' 0 = 0 := by
        dsimp only [v']
        split_ifs with hv0
        · exact hv0
        · have hv1 : v 0 = 1 := (zmod2_ne_zero_iff _).mp hv0
          simp [hv1, hs₀_zero, zmod2_add_self_eq_zero]
      have hv'tail : Fin.tail v' ∉ S' := by
        intro hmem
        have hv'S : v' ∈ S := by
          change Fin.cons (α := fun _ ↦ ZMod 2) 0 (Fin.tail v') ∈ S at hmem
          rwa [hcons_tail hv'0] at hmem
        dsimp only [v'] at hv'S
        split_ifs at hv'S with hv0
        · exact hv hv'S
        · have hsum : (v + s₀) + s₀ = v := by
            ext i; simp [add_assoc, zmod2_add_self_eq_zero]
          exact hv (hsum ▸ hadd _ hv'S _ hs₀)
      obtain ⟨c', hc'_ann, hc'_v⟩ := exists_zmod2_dot_eq_zero_and_one_fin n S' h0' hadd' hv'tail
      let c0 : ZMod 2 := ∑ j : Fin n, s₀ j.succ * c' j
      refine ⟨Fin.cons (α := fun _ ↦ ZMod 2) c0 c', ?_, ?_⟩
      · intro s hs
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        by_cases hs0 : s 0 = 0
        · have htail : Fin.tail s ∈ S' := by
            change Fin.cons (α := fun _ ↦ ZMod 2) 0 (Fin.tail s) ∈ S
            rwa [hcons_tail hs0]
          have hdot := hc'_ann (Fin.tail s) htail
          simp only [Fin.tail] at hdot
          rw [hs0, zero_mul, zero_add, hdot]
        · have hs1 : s 0 = 1 := (zmod2_ne_zero_iff _).mp hs0
          have hsum0 : (s + s₀) 0 = 0 := by
            simp [hs1, hs₀_zero, zmod2_add_self_eq_zero]
          have htail : Fin.tail (s + s₀) ∈ S' := by
            change Fin.cons (α := fun _ ↦ ZMod 2) 0 (Fin.tail (s + s₀)) ∈ S
            rw [hcons_tail hsum0]
            exact hadd _ hs _ hs₀
          have hdot := hc'_ann (Fin.tail (s + s₀)) htail
          have hsplit : (∑ j : Fin n, Fin.tail (s + s₀) j * c' j) =
              (∑ j : Fin n, s j.succ * c' j) + c0 := by
            dsimp only [c0]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            exact add_mul (s j.succ) (s₀ j.succ) (c' j)
          rw [hsplit] at hdot
          rw [hs1, one_mul, add_comm]
          exact hdot
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        dsimp only [v'] at hc'_v
        split_ifs at hc'_v with hv0
        · rw [hv0, zero_mul, zero_add]
          exact hc'_v
        · have hv1 : v 0 = 1 := (zmod2_ne_zero_iff _).mp hv0
          have hsplit : (∑ j : Fin n, Fin.tail (v + s₀) j * c' j) =
              (∑ j : Fin n, v j.succ * c' j) + c0 := by
            dsimp only [c0]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            exact add_mul (v j.succ) (s₀ j.succ) (c' j)
          rw [hsplit] at hc'_v
          rw [hv1, one_mul, add_comm]
          exact hc'_v
    · have hs0_zero : ∀ s ∈ S, s 0 = 0 := by
        intro s hs
        by_contra hne
        exact h1 ⟨s, hs, (zmod2_ne_zero_iff _).mp hne⟩
      by_cases hv0 : v 0 = 1
      · refine ⟨Fin.cons (α := fun _ ↦ ZMod 2) 1 0, ?_, ?_⟩
        · intro s hs
          rw [Fin.sum_univ_succ]
          simp [hs0_zero s hs]
        · rw [Fin.sum_univ_succ]
          simp [hv0]
      · have hv_zero : v 0 = 0 := by
          by_contra hne
          exact hv0 ((zmod2_ne_zero_iff _).mp hne)
        have hv_tail : Fin.tail v ∉ S' := by
          intro hmem
          change Fin.cons (α := fun _ ↦ ZMod 2) 0 (Fin.tail v) ∈ S at hmem
          rw [hcons_tail hv_zero] at hmem
          exact hv hmem
        obtain ⟨c', hc'_ann, hc'_v⟩ := exists_zmod2_dot_eq_zero_and_one_fin n S' h0' hadd' hv_tail
        refine ⟨Fin.cons (α := fun _ ↦ ZMod 2) 0 c', ?_, ?_⟩
        · intro s hs
          rw [Fin.sum_univ_succ]
          have htail : Fin.tail s ∈ S' := by
            change Fin.cons (α := fun _ ↦ ZMod 2) 0 (Fin.tail s) ∈ S
            rwa [hcons_tail (hs0_zero s hs)]
          have hdot := hc'_ann (Fin.tail s) htail
          simp only [Fin.cons_zero, Fin.cons_succ, hs0_zero s hs, zero_mul, zero_add]
          exact hdot
        · rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, hv_zero, zero_mul, zero_add]
          exact hc'_v

private lemma exists_zmod2_dot_eq_zero_and_one {β : Type*} [Fintype β]
    (S : Set (β → ZMod 2)) (h0 : 0 ∈ S) (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    {v : β → ZMod 2} (hv : v ∉ S) :
    ∃ c : β → ZMod 2, (∀ s ∈ S, ∑ i : β, s i * c i = 0) ∧ (∑ i : β, v i * c i) = 1 := by
  let e := Fintype.equivFin β
  let S_fin : Set (Fin (Fintype.card β) → ZMod 2) := {f | (f ∘ e) ∈ S}
  have h0_fin : (0 : Fin (Fintype.card β) → ZMod 2) ∈ S_fin := by
    change ((0 : Fin (Fintype.card β) → ZMod 2) ∘ e) ∈ S
    exact h0
  have hadd_fin : ∀ x ∈ S_fin, ∀ y ∈ S_fin, x + y ∈ S_fin := fun x hx y hy ↦ by
    change ((x + y) ∘ e) ∈ S
    exact hadd (x ∘ e) hx (y ∘ e) hy
  have hv_fin : (v ∘ e.symm) ∉ S_fin := by
    intro hmem
    change ((v ∘ e.symm) ∘ e) ∈ S at hmem
    have heq : (v ∘ e.symm) ∘ e = v := funext fun i ↦ congrArg v (e.symm_apply_apply i)
    rw [heq] at hmem
    exact hv hmem
  obtain ⟨c_fin, hc_ann, hc_v⟩ :=
    exists_zmod2_dot_eq_zero_and_one_fin (Fintype.card β) S_fin h0_fin hadd_fin hv_fin
  refine ⟨c_fin ∘ e, ?_, ?_⟩
  · intro s hs
    have hs_fin : (s ∘ e.symm) ∈ S_fin := by
      change ((s ∘ e.symm) ∘ e) ∈ S
      have heq : (s ∘ e.symm) ∘ e = s := funext fun i ↦ congrArg s (e.symm_apply_apply i)
      rwa [heq]
    have hsum := hc_ann (s ∘ e.symm) hs_fin
    rw [← Fintype.sum_equiv e (fun i ↦ s i * (c_fin ∘ e) i)
      (fun j ↦ (s ∘ e.symm) j * c_fin j) (fun i ↦ by simp [Function.comp])] at hsum
    exact hsum
  · have hsum := hc_v
    rw [← Fintype.sum_equiv e (fun i ↦ v i * (c_fin ∘ e) i)
      (fun j ↦ (v ∘ e.symm) j * c_fin j) (fun i ↦ by simp [Function.comp])] at hsum
    exact hsum

/-- Whenever a finite graph `A` distinguishes `cfiGraph F₀ (Pi.single u₀ 1)` from
`cfiGraph F₀ 0` by homomorphism counts, there exists a spanning subgraph `A' ≤ A` admitting an
oddomorphism onto `F₀`. -/
theorem exists_isOddomorphism_of_card_hom_cfiGraph_ne {V U₀ : Type*} [Finite V]
    {F₀ : SimpleGraph U₀} [Fintype U₀] [DecidableEq U₀] [DecidableRel F₀.Adj]
    {A : SimpleGraph V} {u₀ : U₀}
    (hne : Nat.card (A →g cfiGraph F₀ (Pi.single u₀ 1)) ≠ Nat.card (A →g cfiGraph F₀ 0)) :
    ∃ (A' : SimpleGraph V) (_ : A' ≤ A) (φ : A' →g F₀) (W : Set V),
      IsOddomorphism A' F₀ φ W := by
  classical
  have hnot : ¬ ∀ φ : A →g F₀,
      cfiRhs φ (Pi.single u₀ 1) ∈ Set.range (cfiLiftMap φ) := by
    intro hall
    apply hne
    have _ : Finite (A →g F₀) := finite_hom A F₀
    have _ : ∀ φ : A →g F₀,
        Finite {ψ : A →g cfiGraph F₀ (Pi.single u₀ 1) // cfiProj.comp ψ = φ} :=
      fun _ ↦ @Subtype.finite _ (finite_hom A (cfiGraph F₀ (Pi.single u₀ 1))) _
    have _ : ∀ φ : A →g F₀, Finite {ψ : A →g cfiGraph F₀ 0 // cfiProj.comp ψ = φ} :=
      fun _ ↦ @Subtype.finite _ (finite_hom A (cfiGraph F₀ 0)) _
    let _ : Fintype (A →g F₀) := Fintype.ofFinite _
    rw [Nat.card_congr (homCfiSigmaEquiv A (Pi.single u₀ 1)),
      Nat.card_congr (homCfiSigmaEquiv A 0), Nat.card_sigma, Nat.card_sigma]
    exact Finset.sum_congr rfl fun φ _ ↦ card_cfiLift_eq_of_mem_range (hall φ)
  push Not at hnot
  obtain ⟨φ, hnmem⟩ := hnot
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype A.edgeSet := Fintype.ofFinite _
  obtain ⟨c, hc_ann, hc_rhs⟩ := exists_zmod2_dot_eq_zero_and_one (Set.range (cfiLiftMap φ))
    ⟨0, cfiLiftMap_zero φ⟩
    (by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x + y, cfiLiftMap_add φ x y⟩)
    hnmem
  let W : Set V := {a : V | c (Sum.inl a) = 1}
  let A' : SimpleGraph V :=
    { Adj := fun a b ↦ ∃ hab : A.Adj a b, c (Sum.inr ⟨s(a, b), A.mem_edgeSet.mpr hab⟩) = 1
      symm := { symm := fun {a b} ⟨hab, hc⟩ ↦ ⟨hab.symm, by simpa [Sym2.eq_swap] using hc⟩ }
      loopless := { irrefl := fun a ⟨haa, _⟩ ↦ A.ne_of_adj haa rfl } }
  have hle : A' ≤ A := fun _ _ h ↦ h.1
  let φ' : A' →g F₀ := φ.comp (Hom.ofLE hle)
  refine ⟨A', hle, φ', W, ⟨?_, ?_⟩⟩
  · intro a w haw
    have haw' : F₀.Adj (φ a) w := haw
    let p : LiftVar φ := ⟨(a, w), haw'⟩
    have hf0 : (∑ i : V ⊕ A.edgeSet, cfiLiftMap φ (Pi.single p 1) i * c i) = 0 :=
      hc_ann _ ⟨Pi.single p 1, rfl⟩
    rw [Fintype.sum_sum_type] at hf0
    have hinl : (∑ a' : V, cfiLiftMap φ (Pi.single p 1) (Sum.inl a') * c (Sum.inl a')) =
        c (Sum.inl a) := by
      rw [Finset.sum_eq_single a]
      · simp only [cfiLiftMap]
        rw [Finset.sum_eq_single w]
        · rw [dite_eq_left haw']
          simp [p]
        · intro w' _ hne_w
          by_cases hw'_adj : F₀.Adj (φ a) w'
          · rw [dite_eq_left hw'_adj]
            have hne_p : (⟨(a, w'), hw'_adj⟩ : LiftVar φ) ≠ p :=
              fun h ↦ hne_w (congrArg (fun q ↦ q.1.2) h)
            simp [Pi.single_eq_of_ne hne_p]
          · exact dite_eq_right hw'_adj
        · intro hw
          exact absurd ((F₀.mem_neighborFinset _ _).mpr haw) hw
      · intro a' _ hne_a
        have hsum0 : cfiLiftMap φ (Pi.single p 1) (Sum.inl a') = 0 := by
          simp only [cfiLiftMap]
          refine Finset.sum_eq_zero fun w' _ ↦ ?_
          by_cases hw'_adj : F₀.Adj (φ a') w'
          · rw [dite_eq_left hw'_adj]
            have hne_p : (⟨(a', w'), hw'_adj⟩ : LiftVar φ) ≠ p :=
              fun h ↦ hne_a (congrArg (fun q ↦ q.1.1) h)
            simp [Pi.single_eq_of_ne hne_p]
          · exact dite_eq_right hw'_adj
        rw [hsum0, zero_mul]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    let Se : Finset A.edgeSet :=
      Finset.univ.filter fun e ↦ cfiLiftMap φ (Pi.single p 1) (Sum.inr e) ≠ 0
    let Sb : Finset V := Finset.univ.filter fun b ↦ A.Adj a b ∧ φ b = w
    have hinr : (∑ e : A.edgeSet, cfiLiftMap φ (Pi.single p 1) (Sum.inr e) * c (Sum.inr e)) =
        ({b : V | A'.Adj a b ∧ φ' b = w}.ncard : ZMod 2) := by
      have hfilt_e : (∑ e : A.edgeSet,
          cfiLiftMap φ (Pi.single p 1) (Sum.inr e) * c (Sum.inr e)) =
          ∑ e ∈ Se, c (Sum.inr e) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun e : A.edgeSet ↦ cfiLiftMap φ (Pi.single p 1) (Sum.inr e) ≠ 0)]
        have hzero : (∑ e ∈ Finset.univ.filter
            (fun e : A.edgeSet ↦ ¬ cfiLiftMap φ (Pi.single p 1) (Sum.inr e) ≠ 0),
            cfiLiftMap φ (Pi.single p 1) (Sum.inr e) * c (Sum.inr e)) = 0 := by
          refine Finset.sum_eq_zero fun e he ↦ ?_
          have he0 : cfiLiftMap φ (Pi.single p 1) (Sum.inr e) = 0 :=
            not_not.mp (Finset.mem_filter.mp he).2
          rw [he0, zero_mul]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have he1 : cfiLiftMap φ (Pi.single p 1) (Sum.inr e) = 1 :=
          (zmod2_ne_zero_iff _).mp (Finset.mem_filter.mp he).2
        rw [he1, one_mul]
      have hbij_b : (∑ b ∈ Sb, if h : A.Adj a b then
            c (Sum.inr ⟨s(a, b), A.mem_edgeSet.mpr h⟩) else 0) =
          ∑ e ∈ Se, c (Sum.inr e) := by
        refine Finset.sum_bij
          (fun b hb ↦ (⟨s(a, b), A.mem_edgeSet.mpr (Finset.mem_filter.mp hb).2.1⟩ : A.edgeSet))
          (fun b hb ↦ ?_) (fun b₁ hb₁ b₂ hb₂ heq ↦ ?_) (fun e he ↦ ?_) (fun b hb ↦ ?_)
        · obtain ⟨hab, hφb⟩ := (Finset.mem_filter.mp hb).2
          have hne_ba : b ≠ a := (A.ne_of_adj hab).symm
          have hp1 : (⟨(a, φ b), φ.map_adj hab⟩ : LiftVar φ) = p :=
            Subtype.ext (Prod.ext rfl hφb)
          have hp2 : (⟨(b, φ a), φ.map_adj hab.symm⟩ : LiftVar φ) ≠ p :=
            fun h ↦ hne_ba (congrArg (fun q ↦ q.1.1) h)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [cfiLiftMap, cfiEdgeVal_mk φ _ hab,
            hp1, Pi.single_eq_same, Pi.single_eq_of_ne hp2, add_zero]
          exact one_ne_zero
        · have hab₁ := (Finset.mem_filter.mp hb₁).2.1
          have hne_ab₁ : a ≠ b₁ := A.ne_of_adj hab₁
          have hs : s(a, b₁) = s(a, b₂) := congrArg Subtype.val heq
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨_, h₂⟩ | ⟨h₁, h₂⟩
          · exact h₂
          · exact absurd h₂.symm hne_ab₁
        · have he_ne := (Finset.mem_filter.mp he).2
          rcases e with ⟨e₁, he₁⟩
          induction e₁ using Sym2.ind with
          | _ b₁ b₂ =>
            have hb : A.Adj b₁ b₂ := he₁
            simp only [cfiLiftMap, cfiEdgeVal_mk φ _ hb] at he_ne
            by_cases hp1 : (⟨(b₁, φ b₂), φ.map_adj hb⟩ : LiftVar φ) = p
            · have hb₁a : b₁ = a := congrArg (fun q ↦ q.1.1) hp1
              have hφb₂ : φ b₂ = w := congrArg (fun q ↦ q.1.2) hp1
              subst hb₁a
              refine ⟨b₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, hφb₂⟩, rfl⟩
            · have hp2 : (⟨(b₂, φ b₁), φ.map_adj hb.symm⟩ : LiftVar φ) = p := by
                by_contra h2
                rw [Pi.single_eq_of_ne hp1, Pi.single_eq_of_ne h2, add_zero] at he_ne
                exact he_ne rfl
              have hb₂a : b₂ = a := congrArg (fun q ↦ q.1.1) hp2
              have hφb₁ : φ b₁ = w := congrArg (fun q ↦ q.1.2) hp2
              subst hb₂a
              refine ⟨b₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.symm, hφb₁⟩, ?_⟩
              exact Subtype.ext Sym2.eq_swap
        · rw [dite_eq_left (Finset.mem_filter.mp hb).2.1]
      have hcard_b : (∑ b ∈ Sb, if h : A.Adj a b then
            c (Sum.inr ⟨s(a, b), A.mem_edgeSet.mpr h⟩) else 0) =
          ({b : V | A'.Adj a b ∧ φ' b = w}.ncard : ZMod 2) := by
        dsimp only [Sb]
        rw [Finset.sum_filter]
        have hsum_ind : (∑ b : V, if A.Adj a b ∧ φ b = w then
              if h : A.Adj a b then c (Sum.inr ⟨s(a, b), A.mem_edgeSet.mpr h⟩) else 0 else 0) =
            ∑ b : V, if A'.Adj a b ∧ φ' b = w then (1 : ZMod 2) else 0 := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          by_cases hA' : A'.Adj a b ∧ φ' b = w
          · have hab : A.Adj a b := hle hA'.1
            have hc1 : c (Sum.inr ⟨s(a, b), A.mem_edgeSet.mpr hab⟩) = 1 := hA'.1.2
            have hAb : A.Adj a b ∧ φ b = w := ⟨hab, hA'.2⟩
            simp [hA', hAb, hc1]
          · simp only [ite_eq_right hA']
            split_ifs with hAb hA
            · have hcne : c (Sum.inr ⟨s(a, b), A.mem_edgeSet.mpr hA⟩) ≠ 1 :=
                fun hc1 ↦ hA' ⟨⟨hA, hc1⟩, hAb.2⟩
              by_contra hc0
              exact hcne ((zmod2_ne_zero_iff _).mp hc0)
            · rfl
            · rfl
        rw [hsum_ind, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        rw [← Set.ncard_coe_finset]
        congr 1
        ext b
        simp
      rw [hfilt_e, ← hbij_b, hcard_b]
    rw [hinl, hinr] at hf0
    have heq := (zmod2_add_eq_zero_iff _ _).mp hf0
    change a ∈ W ↔ Odd {b : V | A'.Adj a b ∧ φ' b = w}.ncard
    rw [Set.mem_ofPred_eq, heq, zmod2_natCast_eq_one_iff]
  · refine ⟨u₀, ?_⟩
    rw [Fintype.sum_sum_type] at hc_rhs
    have hinr0 : (∑ e : A.edgeSet, cfiRhs φ (Pi.single u₀ 1) (Sum.inr e) * c (Sum.inr e)) = 0 := by
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      simp [cfiRhs]
    rw [hinr0, add_zero] at hc_rhs
    have hinl_eq : (∑ a : V, cfiRhs φ (Pi.single u₀ 1) (Sum.inl a) * c (Sum.inl a)) =
        ((W ∩ φ' ⁻¹' {u₀}).ncard : ZMod 2) := by
      have hsum_ind : (∑ a : V, cfiRhs φ (Pi.single u₀ 1) (Sum.inl a) * c (Sum.inl a)) =
          ∑ a : V, if a ∈ W ∧ φ' a = u₀ then (1 : ZMod 2) else 0 := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [cfiRhs]
        by_cases hφ : φ a = u₀
        · have hφ' : φ' a = u₀ := hφ
          rw [hφ, Pi.single_eq_same, one_mul]
          by_cases haW : a ∈ W
          · have hc1 : c (Sum.inl a) = 1 := haW
            simp [haW, hφ', hc1]
          · have hc0 : c (Sum.inl a) = 0 := by
              by_contra hne0
              exact haW ((zmod2_ne_zero_iff _).mp hne0)
            simp [haW, hφ', hc0]
        · have hφ' : φ' a ≠ u₀ := hφ
          rw [Pi.single_eq_of_ne hφ, zero_mul]
          simp [hφ']
      rw [hsum_ind, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      rw [← Set.ncard_coe_finset]
      congr 1
      ext a
      simp [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    rw [hinl_eq] at hc_rhs
    exact (zmod2_natCast_eq_one_iff _).mp hc_rhs

end CFIHomCounts

/-! ### 4. Disjoint-Sum and Connected-Component Homomorphism Counts -/

section SumAndConnectedComponent

universe u

private lemma hom_sum_mem_inl_of_connected {V W X : Type*} {F : SimpleGraph V}
    (hF : F.Connected) {G : SimpleGraph W} {H : SimpleGraph X} (φ : F →g (G ⊕g H))
    {v₀ : V} {w₀ : W} (hv₀ : φ v₀ = Sum.inl w₀) (v : V) : ∃ w : W, φ v = Sum.inl w := by
  cases hv : φ v with
  | inl w => exact ⟨w, rfl⟩
  | inr x =>
    have hreach : (G ⊕g H).Reachable (Sum.inl w₀) (Sum.inr x) := by
      rw [← hv₀, ← hv]
      exact (hF.preconnected v₀ v).map φ
    exact absurd hreach (not_reachable_sum_inl_inr w₀ x)

private lemma hom_sum_mem_inr_of_connected {V W X : Type*} {F : SimpleGraph V}
    (hF : F.Connected) {G : SimpleGraph W} {H : SimpleGraph X} (φ : F →g (G ⊕g H))
    {v₀ : V} {x₀ : X} (hv₀ : φ v₀ = Sum.inr x₀) (v : V) : ∃ x : X, φ v = Sum.inr x := by
  cases hv : φ v with
  | inl w =>
    have hreach : (G ⊕g H).Reachable (Sum.inl w) (Sum.inr x₀) := by
      rw [← hv, ← hv₀]
      exact ((hF.preconnected v₀ v).map φ).symm
    exact absurd hreach (not_reachable_sum_inl_inr w x₀)
  | inr x => exact ⟨x, rfl⟩

private noncomputable def homSumEquivOfConnected {V W X : Type*} {F : SimpleGraph V}
    (hF : F.Connected) (G : SimpleGraph W) (H : SimpleGraph X) :
    (F →g (G ⊕g H)) ≃ (F →g G) ⊕ (F →g H) where
  toFun φ := by
    classical
    let v₀ : V := hF.nonempty.some
    exact if h : ∃ w₀ : W, φ v₀ = Sum.inl w₀ then
      Sum.inl
        { toFun := fun v ↦ (hom_sum_mem_inl_of_connected hF φ h.choose_spec v).choose
          map_rel' := fun {a b} hab ↦ by
            have ha := (hom_sum_mem_inl_of_connected hF φ h.choose_spec a).choose_spec
            have hb := (hom_sum_mem_inl_of_connected hF φ h.choose_spec b).choose_spec
            have hadj := φ.map_adj hab
            rw [ha, hb, sum_adj_inl] at hadj
            exact hadj }
    else
      have hx₀ : ∃ x₀ : X, φ v₀ = Sum.inr x₀ := by
        cases hv : φ v₀ with
        | inl w₀ => exact absurd ⟨w₀, hv⟩ h
        | inr x₀ => exact ⟨x₀, rfl⟩
      Sum.inr
        { toFun := fun v ↦ (hom_sum_mem_inr_of_connected hF φ hx₀.choose_spec v).choose
          map_rel' := fun {a b} hab ↦ by
            have ha := (hom_sum_mem_inr_of_connected hF φ hx₀.choose_spec a).choose_spec
            have hb := (hom_sum_mem_inr_of_connected hF φ hx₀.choose_spec b).choose_spec
            have hadj := φ.map_adj hab
            rw [ha, hb, sum_adj_inr] at hadj
            exact hadj }
  invFun
    | Sum.inl φ => Embedding.sumInl.toHom.comp φ
    | Sum.inr ψ => Embedding.sumInr.toHom.comp ψ
  left_inv φ := by
    classical
    dsimp
    split_ifs with h
    · ext v
      exact (hom_sum_mem_inl_of_connected hF φ h.choose_spec v).choose_spec.symm
    · ext v
      have hx₀ : ∃ x₀ : X, φ hF.nonempty.some = Sum.inr x₀ := by
        cases hv : φ hF.nonempty.some with
        | inl w₀ => exact absurd ⟨w₀, hv⟩ h
        | inr x₀ => exact ⟨x₀, rfl⟩
      exact (hom_sum_mem_inr_of_connected hF φ hx₀.choose_spec v).choose_spec.symm
  right_inv s := by
    classical
    dsimp
    rcases s with φ | ψ
    · split_ifs with h
      · congr 1
        ext v
        have hspec := (hom_sum_mem_inl_of_connected hF (Embedding.sumInl.toHom.comp φ)
          h.choose_spec v).choose_spec
        have hval : (Embedding.sumInl.toHom.comp φ : F →g (G ⊕g H)) v = Sum.inl (φ v) := rfl
        exact Sum.inl.inj (hspec.symm.trans hval)
      · exact absurd ⟨φ hF.nonempty.some, rfl⟩ h
    · split_ifs with h
      · exfalso
        obtain ⟨w₀, hw₀⟩ := h
        exact Sum.inl_ne_inr hw₀.symm
      · congr 1
        ext v
        have hx₀ : ∃ x₀ : X,
            (Embedding.sumInr.toHom.comp ψ : F →g (G ⊕g H)) hF.nonempty.some = Sum.inr x₀ :=
          ⟨ψ hF.nonempty.some, rfl⟩
        have hspec := (hom_sum_mem_inr_of_connected hF
          (Embedding.sumInr.toHom.comp ψ : F →g (G ⊕g H)) hx₀.choose_spec v).choose_spec
        have hval : (Embedding.sumInr.toHom.comp ψ : F →g (G ⊕g H)) v = Sum.inr (ψ v) := rfl
        exact Sum.inr.inj (hspec.symm.trans hval)

/-- Homomorphisms from a connected finite graph `F` into `G ⊕g H` split disjointly into
homomorphisms into `G` and homomorphisms into `H`. -/
theorem card_hom_sum_of_connected {V W X : Type*} [Finite V] [Finite W] [Finite X]
    {F : SimpleGraph V} (hF : F.Connected) (G : SimpleGraph W) (H : SimpleGraph X) :
    Nat.card (F →g (G ⊕g H)) = Nat.card (F →g G) + Nat.card (F →g H) := by
  have _ : Finite (F →g G) := finite_hom F G
  have _ : Finite (F →g H) := finite_hom F H
  rw [Nat.card_congr (homSumEquivOfConnected hF G H), Nat.card_sum]

private def homEquivConnectedComponents {V W : Type*} (A : SimpleGraph V) (G : SimpleGraph W) :
    (A →g G) ≃ ((C : A.ConnectedComponent) → C.toSimpleGraph →g G) where
  toFun φ C := φ.comp C.toSimpleGraph_hom
  invFun f := A.homOfConnectedComponents f
  left_inv φ := by ext x; rfl
  right_inv f := by
    ext C u
    dsimp [homOfConnectedComponents]
    have hC : A.connectedComponentMk u.1 = C := (ConnectedComponent.mem_supp_iff _ _).mp u.2
    have hcast : ∀ {C₁ C₂ : A.ConnectedComponent} (h : C₁ = C₂)
        (x : V) (hx₁ : x ∈ C₁) (hx₂ : x ∈ C₂), f C₁ ⟨x, hx₁⟩ = f C₂ ⟨x, hx₂⟩ := by
      rintro _ _ rfl _ _ _; rfl
    exact hcast hC u.1 ConnectedComponent.connectedComponentMk_mem u.2

/-- The number of homomorphisms from a finite graph `A` into `G` factors as the product of
homomorphism counts over the connected components of `A`. -/
theorem card_hom_eq_prod_connectedComponent {V W : Type*}
    (A : SimpleGraph V) [Fintype A.ConnectedComponent] (G : SimpleGraph W) :
    Nat.card (A →g G) = ∏ C : A.ConnectedComponent, Nat.card (C.toSimpleGraph →g G) := by
  rw [Nat.card_congr (homEquivConnectedComponents A G), Nat.card_pi]

/-- If `ℱ` is closed under passing to connected components and `G`, `H` have equal homomorphism
counts from every connected graph in `ℱ`, then `G` and `H` are `ℱ`-homomorphism
indistinguishable. -/
theorem isHomIndistinguishable_of_connectedComponent
    {ℱ : ∀ {U : Type u}, SimpleGraph U → Prop} {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hclosed : ∀ {U : Type u} [Finite U] (A : SimpleGraph U),
      ℱ A → ∀ C : A.ConnectedComponent, ℱ C.toSimpleGraph)
    (hconn : ∀ {U : Type u} [Finite U] (C : SimpleGraph U),
      C.Connected → ℱ C → Nat.card (C →g G) = Nat.card (C →g H)) :
    IsHomIndistinguishable ℱ G H := by
  rw [isHomIndistinguishable_iff]
  intro U _ A hA
  classical
  have _ : Finite A.ConnectedComponent := Finite.of_surjective _ (fun C ↦ C.exists_rep)
  let _ : Fintype A.ConnectedComponent := Fintype.ofFinite _
  rw [card_hom_eq_prod_connectedComponent A G, card_hom_eq_prod_connectedComponent A H]
  refine Finset.prod_congr rfl fun C _ ↦ ?_
  exact hconn C.toSimpleGraph C.connected_toSimpleGraph (hclosed A hA C)

/-- Disjoint union on the right with a finite graph `K` preserves `ℱ`-homomorphism
indistinguishability whenever `ℱ` is closed under connected components. -/
theorem isHomIndistinguishable_sum_right
    {ℱ : ∀ {U : Type u}, SimpleGraph U → Prop} {V W X : Type*} [Finite V] [Finite W] [Finite X]
    {G : SimpleGraph V} {H : SimpleGraph W} (K : SimpleGraph X)
    (hclosed : ∀ {U : Type u} [Finite U] (A : SimpleGraph U),
      ℱ A → ∀ C : A.ConnectedComponent, ℱ C.toSimpleGraph)
    (hInd : IsHomIndistinguishable ℱ G H) :
    IsHomIndistinguishable ℱ (G ⊕g K) (H ⊕g K) := by
  refine isHomIndistinguishable_of_connectedComponent hclosed fun C hCconn hC ↦ ?_
  rw [card_hom_sum_of_connected hCconn G K, card_hom_sum_of_connected hCconn H K,
    hInd.eq_card_of_mem hC]

/-- Component-wise domination and strict separation on at least one connected component lift to
strict homomorphism-count separation after disjoint union with a graph `K` that admits at least
one homomorphism from every component of `F`. -/
theorem card_hom_sum_right_lt_of_connectedComponents
    {V W X : Type*} [Finite V] [Finite W] [Finite X]
    (F : SimpleGraph V) {G : SimpleGraph W} {H : SimpleGraph X}
    {Y : Type*} [Finite Y] (K : SimpleGraph Y)
    (hle : ∀ C : F.ConnectedComponent,
      Nat.card (C.toSimpleGraph →g G) ≤ Nat.card (C.toSimpleGraph →g H))
    (hpos : ∀ C : F.ConnectedComponent, 0 < Nat.card (C.toSimpleGraph →g K))
    (hlt : ∃ C₀ : F.ConnectedComponent,
      Nat.card (C₀.toSimpleGraph →g G) < Nat.card (C₀.toSimpleGraph →g H)) :
    Nat.card (F →g (G ⊕g K)) < Nat.card (F →g (H ⊕g K)) := by
  classical
  have _ : Finite F.ConnectedComponent := Finite.of_surjective _ (fun C ↦ C.exists_rep)
  let _ : Fintype F.ConnectedComponent := Fintype.ofFinite _
  obtain ⟨C₀, hlt₀⟩ := hlt
  rw [card_hom_eq_prod_connectedComponent F (G ⊕g K),
    card_hom_eq_prod_connectedComponent F (H ⊕g K),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ C₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ C₀)]
  have hcomp_le : ∀ C : F.ConnectedComponent,
      Nat.card (C.toSimpleGraph →g (G ⊕g K)) ≤ Nat.card (C.toSimpleGraph →g (H ⊕g K)) := by
    intro C
    rw [card_hom_sum_of_connected C.connected_toSimpleGraph G K,
      card_hom_sum_of_connected C.connected_toSimpleGraph H K]
    exact Nat.add_le_add_right (hle C) _
  have hcomp_lt₀ :
      Nat.card (C₀.toSimpleGraph →g (G ⊕g K)) < Nat.card (C₀.toSimpleGraph →g (H ⊕g K)) := by
    rw [card_hom_sum_of_connected C₀.connected_toSimpleGraph G K,
      card_hom_sum_of_connected C₀.connected_toSimpleGraph H K]
    exact Nat.add_lt_add_right hlt₀ _
  have hprod_le :
      ∏ C ∈ Finset.univ.erase C₀, Nat.card (C.toSimpleGraph →g (G ⊕g K)) ≤
        ∏ C ∈ Finset.univ.erase C₀, Nat.card (C.toSimpleGraph →g (H ⊕g K)) :=
    Finset.prod_le_prod fun C _ ↦ hcomp_le C
  have hprod_pos :
      0 < ∏ C ∈ Finset.univ.erase C₀, Nat.card (C.toSimpleGraph →g (G ⊕g K)) := by
    rw [Nat.pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro C _
    rw [← Nat.pos_iff_ne_zero, card_hom_sum_of_connected C.connected_toSimpleGraph G K]
    exact Nat.add_pos_right _ (hpos C)
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hcomp_lt₀ hprod_pos)
    (Nat.mul_le_mul_left _ hprod_le)

end SumAndConnectedComponent

end SimpleGraph
