module

public import PaperLib.Logic.Temporal.Operations
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Syntactic Normal Forms for Temporal Relations Preserved by `pp`, `min`, and `mi`

This module establishes the order-invariance characterization of temporal relations over
$(\mathbb{Q}; <)$ and the syntactic normal forms (`SNF`) for temporal relations preserved by the
canonical binary operations $\mathrm{pp}$, $\min$, and $\mathrm{mi}$, together with reduced
(tightened) conjunctive normal form witnesses for $\min$:

1. **Order-invariance characterization of temporal relations**: a relation `R : Set (Fin n → ℚ)` is
   temporal (`IsTemporalRelation R`) if and only if membership in `R` depends only on the weak
   order profile `(a i ≤ a j)`.
2. **Clause syntaxes (`PpClause`, `MinClause`, `MiClause`, `LlClause`)**: normal-form clause syntax
   types over `Fin n` and their temporal definability.
3. **Syntactic normal forms for `opPp`, `opMin`, and `opMi`**: complete `↔` characterizations of
   temporal relations of positive arity preserved by `opPp`, `opMin`, and `opMi`, plus a tightened
   CNF witness `exists_tightened_minClauses` for `opMin` in which no literal can be removed or
   strengthened from $\ge$ to $>$.

## Main definitions

* `PaperLib.Temporal.SameOrderProfile`: weak-order profile equivalence on `Fin n → ℚ`.
* `PaperLib.Temporal.PpClause`, `PaperLib.Temporal.MinClause`, `PaperLib.Temporal.MiClause`,
  `PaperLib.Temporal.LlClause`: normal-form clause syntaxes over `Fin n`.

## Main results

* `PaperLib.Temporal.isTemporalRelation_iff_orderInvariant`: `R : Set (Fin n → ℚ)` is temporal iff
  it is invariant under `SameOrderProfile`.
* `PaperLib.Temporal.isPolymorphism_opPp_iff_ppClauses`: `SNF` characterization for `opPp`.
* `PaperLib.Temporal.isPolymorphism_opMin_iff_minClauses`,
  `PaperLib.Temporal.exists_tightened_minClauses`: `SNF` and tightened CNF for `opMin`.
* `PaperLib.Temporal.isPolymorphism_opMi_iff_miClauses`: `SNF` characterization for `opMi`.

## References

* M. Bodirsky and J. Kára, "The complexity of temporal constraint satisfaction problems",
  *Journal of the ACM* 57(2):1–41, 2009.
* J. Rydval, "Using model theory to find decidable and tractable description logics with concrete
  domains", *International Journal of Algebra and Computation* 31(3):475–520, 2021.
* M. Bodirsky, *Complexity of Infinite-Domain Constraint Satisfaction*, Lecture Notes in Logic,
  Vol. 52, Cambridge University Press, 2021, Chapter 12.
-/

public section

namespace PaperLib.Temporal

open FirstOrder FirstOrder.Language Cslib.Logic PaperLib.ModelTheory PaperLib.UniversalAlgebra

section Helpers

private theorem strictMono_sort_get (s : Finset ℚ) : StrictMono (s.sort (· ≤ ·)).get :=
  fun _ _ hij => lt_of_le_of_ne
    (List.Pairwise.rel_get_of_lt (s.pairwise_sort (· ≤ ·)) hij)
    ((List.nodup_iff_injective_get.mp (s.sort_nodup (· ≤ ·))).ne hij.ne)

private theorem exists_of_not_forall_mem {α : Type*} {s : Set α} {P : α → Prop}
    (h : ¬∀ x ∈ s, P x) : ∃ x ∈ s, ¬P x := by
  obtain ⟨x, hx⟩ := not_forall.mp h
  obtain ⟨hxs, hnp⟩ := Classical.not_imp.mp hx
  exact ⟨x, hxs, hnp⟩

private theorem exists_of_not_forall_list {α : Type*} {l : List α} {P : α → Prop}
    (h : ¬∀ x ∈ l, P x) : ∃ x ∈ l, ¬P x := by
  obtain ⟨x, hx⟩ := not_forall.mp h
  obtain ⟨hxl, hnp⟩ := Classical.not_imp.mp hx
  exact ⟨x, hxl, hnp⟩

private theorem sum_map_set_lt {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length) (x : α),
      f x < f l[i] → ((l.set i x).map f).sum < (l.map f).sum
  | [], _, hi, _, _ => nomatch hi
  | a :: as, 0, _, x, hlt => by
      have hlt' : f x < f a := hlt
      change f x + (as.map f).sum < f a + (as.map f).sum
      omega
  | a :: as, i + 1, hi, x, hlt => by
      have hi' : i < as.length := Nat.lt_of_succ_lt_succ hi
      have hlt' : f x < f as[i] := hlt
      change f a + ((as.set i x).map f).sum < f a + (as.map f).sum
      have := sum_map_set_lt f as i hi' x hlt'
      omega

private theorem le_sum_of_mem : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ l.sum
  | _, _, .head _ => Nat.le_add_right _ _
  | _, _, .tail _ h => (le_sum_of_mem h).trans (Nat.le_add_left _ _)

private theorem fin2_fun_eq_vec {n : ℕ} (rows : Fin 2 → Fin n → ℚ) (k : Fin n) :
    (fun j : Fin 2 => rows j k) = ![rows 0 k, rows 1 k] := by
  ext j; fin_cases j <;> rfl

end Helpers

section OrderInvariance

/-- Two tuples `a, b : Fin n → ℚ` have the same weak-order profile if `a i ≤ a j ↔ b i ≤ b j` for
all `i, j : Fin n`. -/
@[expose] def SameOrderProfile {n : ℕ} (a b : Fin n → ℚ) : Prop :=
  ∀ i j : Fin n, a i ≤ a j ↔ b i ≤ b j

theorem SameOrderProfile.lt_iff_lt {n : ℕ} {a b : Fin n → ℚ} (h : SameOrderProfile a b)
    (i j : Fin n) : a i < a j ↔ b i < b j := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, h i j, h j i]

theorem SameOrderProfile.eq_iff_eq {n : ℕ} {a b : Fin n → ℚ} (h : SameOrderProfile a b)
    (i j : Fin n) : a i = a j ↔ b i = b j := by
  rw [le_antisymm_iff, le_antisymm_iff, h i j, h j i]

/-- Two tuples on `ℚ` have the same weak-order profile if and only if some `α : ℚ ≃o ℚ` maps one to
the other coordinatewise. -/
theorem sameOrderProfile_iff_exists_orderIso {n : ℕ} (a b : Fin n → ℚ) :
    SameOrderProfile a b ↔ ∃ α : ℚ ≃o ℚ, α ∘ a = b := by
  classical
  constructor
  · intro h
    let S : Finset ℚ := Finset.univ.image a
    let listA : List ℚ := S.sort (· ≤ ·)
    let r : ℕ := listA.length
    let src : Fin r → ℚ := listA.get
    have hsrc : StrictMono src := strictMono_sort_get S
    have hex_idx : ∀ k : Fin r, ∃ i : Fin n, a i = src k := by
      intro k
      have hmem : src k ∈ S := (S.mem_sort (· ≤ ·)).mp (List.get_mem listA k)
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      exact ⟨i, hi⟩
    choose idx hidx using hex_idx
    let dst : Fin r → ℚ := fun k => b (idx k)
    have hdst : StrictMono dst := by
      intro u v huv
      have halt : a (idx u) < a (idx v) := by
        rw [hidx u, hidx v]
        exact hsrc huv
      exact (h.lt_iff_lt _ _).mp halt
    obtain ⟨α, hα⟩ := exists_rat_orderIso_interpolating src dst hsrc hdst
    refine ⟨α, funext fun i => ?_⟩
    have hai : a i ∈ listA :=
      (S.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem a (Finset.mem_univ i))
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp hai
    change α (a i) = b i
    have hsrc_k : src k = a i := hk
    rw [← hsrc_k, hα k]
    dsimp [dst]
    exact (h.eq_iff_eq _ _).mp ((hidx k).trans hk)
  · rintro ⟨α, rfl⟩ i j
    exact α.le_iff_le.symm

/-- Every `α : ℚ ≃o ℚ` preserves every temporal relation. -/
theorem IsTemporalRelation.map_orderIso {V : Type*} {R : Set (V → ℚ)}
    (hR : IsTemporalRelation R) (α : ℚ ≃o ℚ) {a : V → ℚ} (ha : a ∈ R) : α ∘ a ∈ R := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  have : Language.order.OrderedStructure ℚ := ⟨fun _ => Iff.rfl⟩
  let g : ℚ ≃[Language.order] ℚ := StrongHomClass.toEquiv α
  exact isAutInvariant_of_definable hR g ha

/-- Every polymorphism of a temporal structure belongs to the polymorphism clone over
$\mathrm{Aut}(\mathbb{Q}; <)$, so any operation in `localClosure (opWithOrderAut m)` preserves every
temporal relation preserved by `m`. -/
theorem IsTemporalRelation.isPolymorphism_of_mem_localClosure {k : ℕ} {R : Set (Fin k → ℚ)}
    (hR : IsTemporalRelation R) {m : (Fin 2 → ℚ) → ℚ} (hm : IsPolymorphism m R)
    {r : ℕ} {g : (Fin r → ℚ) → ℚ} (hg : g ∈ localClosure (opWithOrderAut m) r) :
    IsPolymorphism g R := by
  refine PaperLib.UniversalAlgebra.isPolymorphism_of_mem_localClosure ?_ hg
  intro s f hf
  match s with
  | 1 =>
    rcases hf with ⟨α, hα⟩
    intro rows hrows
    have heq : (fun i => f (fun j => rows j i)) = α ∘ rows 0 := funext fun i => hα _
    rw [heq]
    exact hR.map_orderIso α (hrows 0)
  | 2 =>
    rcases hf with rfl
    exact hm
  | 0 => exact False.elim hf
  | _ + 3 => exact False.elim hf

/-- **Order-Invariance Characterization of Temporal Relations.** A finitary relation
`R : Set (Fin n → ℚ)` is temporal if and only if membership in `R` is invariant under
`SameOrderProfile`. -/
theorem isTemporalRelation_iff_orderInvariant {n : ℕ} (R : Set (Fin n → ℚ)) :
    IsTemporalRelation R ↔
      ∀ ⦃a b : Fin n → ℚ⦄, SameOrderProfile a b → a ∈ R → b ∈ R := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  have : Language.order.OrderedStructure ℚ := ⟨fun _ => Iff.rfl⟩
  have hIsoClass := StrongHomClass.toOrderIsoClass Language.order ℚ ℚ (ℚ ≃[Language.order] ℚ)
  constructor
  · intro hR a b hab ha
    obtain ⟨α, rfl⟩ := (sameOrderProfile_iff_exists_orderIso a b).mp hab
    exact hR.map_orderIso α ha
  · intro hinv
    have haut : IsAutInvariant Language.order R := by
      intro g a ha
      let α : ℚ ≃o ℚ :=
        { toEquiv := g.toEquiv
          map_rel_iff' := @OrderIsoClass.map_le_map_iff _ _ _ _ _ _ hIsoClass g }
      exact hinv ((sameOrderProfile_iff_exists_orderIso a (α ∘ a)).mpr ⟨α, rfl⟩) ha
    exact definable_of_isAutInvariant_of_finite_completeType
      (finite_completeType_of_isOmegaCategorical isOmegaCategorical_rat_order) haut

end OrderInvariance

section ClauseSyntaxes

/-- A `pp`-normal-form clause $\bigvee_{y \in \mathrm{geVars}} (x \ge y) \vee
\bigvee_{z \in \mathrm{neVars}} (x \neq z)$ over `Fin n`. -/
@[ext]
structure PpClause (n : ℕ) where
  /-- Left-hand variable `x` of every literal in the clause. -/
  head : Fin n
  /-- Variables `y` appearing in literals `x ≥ y`. -/
  geVars : List (Fin n)
  /-- Variables `z` appearing in literals `x ≠ z`. -/
  neVars : List (Fin n)

/-- Satisfaction of a `PpClause` by `a : Fin n → ℚ`. -/
@[expose] def PpClause.Eval {n : ℕ} (c : PpClause n) (a : Fin n → ℚ) : Prop :=
  (∃ y ∈ c.geVars, a y ≤ a c.head) ∨ (∃ z ∈ c.neVars, a c.head ≠ a z)

theorem PpClause.eval_iff {n : ℕ} (c : PpClause n) (a : Fin n → ℚ) :
    c.Eval a ↔ (∃ y ∈ c.geVars, a y ≤ a c.head) ∨ (∃ z ∈ c.neVars, a c.head ≠ a z) := Iff.rfl

theorem PpClause.isTemporalRelation {n : ℕ} (c : PpClause n) :
    IsTemporalRelation {a : Fin n → ℚ | c.Eval a} := by
  rw [isTemporalRelation_iff_orderInvariant]
  intro a b hab hc
  rcases hc with ⟨y, hy, hle⟩ | ⟨z, hz, hne⟩
  · exact Or.inl ⟨y, hy, (hab y c.head).mp hle⟩
  · exact Or.inr ⟨z, hz, mt (hab.eq_iff_eq c.head z).mpr hne⟩

/-- A `min`-normal-form clause $\bigvee_{y \in \mathrm{geVars}} (x \ge y) \vee
\bigvee_{z \in \mathrm{gtVars}} (x > z)$ over `Fin n`. -/
@[ext]
structure MinClause (n : ℕ) where
  /-- Left-hand variable `x` of every literal in the clause. -/
  head : Fin n
  /-- Variables `y` appearing in literals `x ≥ y`. -/
  geVars : List (Fin n)
  /-- Variables `z` appearing in literals `x > z`. -/
  gtVars : List (Fin n)

/-- Satisfaction of a `MinClause` by `a : Fin n → ℚ`. -/
@[expose] def MinClause.Eval {n : ℕ} (c : MinClause n) (a : Fin n → ℚ) : Prop :=
  (∃ y ∈ c.geVars, a y ≤ a c.head) ∨ (∃ z ∈ c.gtVars, a z < a c.head)

theorem MinClause.eval_iff {n : ℕ} (c : MinClause n) (a : Fin n → ℚ) :
    c.Eval a ↔ (∃ y ∈ c.geVars, a y ≤ a c.head) ∨ (∃ z ∈ c.gtVars, a z < a c.head) := Iff.rfl

theorem MinClause.isTemporalRelation {n : ℕ} (c : MinClause n) :
    IsTemporalRelation {a : Fin n → ℚ | c.Eval a} := by
  rw [isTemporalRelation_iff_orderInvariant]
  intro a b hab hc
  rcases hc with ⟨y, hy, hle⟩ | ⟨z, hz, hlt⟩
  · exact Or.inl ⟨y, hy, (hab y c.head).mp hle⟩
  · exact Or.inr ⟨z, hz, (hab.lt_iff_lt z c.head).mp hlt⟩

/-- A `mi`-normal-form clause $(x \ge y) \vee \bigvee_{z \in \mathrm{neVars}} (x \neq z) \vee
\bigvee_{w \in \mathrm{gtVars}} (x > w)$, with at most one weak inequality `geVar : Option (Fin n)`.
-/
@[ext]
structure MiClause (n : ℕ) where
  /-- Left-hand variable `x` of every literal in the clause. -/
  head : Fin n
  /-- Optional single variable `y` appearing in `x ≥ y`. -/
  geVar : Option (Fin n)
  /-- Variables `z` appearing in `x ≠ z`. -/
  neVars : List (Fin n)
  /-- Variables `w` appearing in `x > w`. -/
  gtVars : List (Fin n)

/-- Satisfaction of a `MiClause` by `a : Fin n → ℚ`. -/
@[expose] def MiClause.Eval {n : ℕ} (c : MiClause n) (a : Fin n → ℚ) : Prop :=
  (∃ y ∈ c.geVar, a y ≤ a c.head) ∨
    (∃ z ∈ c.neVars, a c.head ≠ a z) ∨
    (∃ w ∈ c.gtVars, a w < a c.head)

theorem MiClause.eval_iff {n : ℕ} (c : MiClause n) (a : Fin n → ℚ) :
    c.Eval a ↔ (∃ y ∈ c.geVar, a y ≤ a c.head) ∨
      (∃ z ∈ c.neVars, a c.head ≠ a z) ∨ (∃ w ∈ c.gtVars, a w < a c.head) := Iff.rfl

theorem MiClause.isTemporalRelation {n : ℕ} (c : MiClause n) :
    IsTemporalRelation {a : Fin n → ℚ | c.Eval a} := by
  rw [isTemporalRelation_iff_orderInvariant]
  intro a b hab hc
  rcases hc with ⟨y, hy, hle⟩ | ⟨z, hz, hne⟩ | ⟨w, hw, hlt⟩
  · exact Or.inl ⟨y, hy, (hab y c.head).mp hle⟩
  · exact Or.inr (Or.inl ⟨z, hz, mt (hab.eq_iff_eq c.head z).mpr hne⟩)
  · exact Or.inr (Or.inr ⟨w, hw, (hab.lt_iff_lt w c.head).mp hlt⟩)

/-- An `ll`-normal-form clause
$(\bigvee_{y \in Y} x > y) \vee (x = \dots = y_m) \vee \bigvee_{(u,v) \in P} u \neq v$, where the
all-equal disjunct on `{x} ∪ Y` is controlled by `allowAllEq : Bool` and the head group `(x, Y)` is
optional (`headGroup : Option (Fin n × List (Fin n))`). -/
@[ext]
structure LlClause (n : ℕ) where
  /-- Optional head variable `x` paired with its comparison variables `Y`. -/
  headGroup : Option (Fin n × List (Fin n))
  /-- Whether the all-equal disjunct `∀ y ∈ Y, x = y` is included when `headGroup = some (x, Y)`. -/
  allowAllEq : Bool
  /-- Disequality literals `u ≠ v`. -/
  neqPairs : List (Fin n × Fin n)

/-- Satisfaction of an `LlClause` by `a : Fin n → ℚ`. -/
@[expose] def LlClause.Eval {n : ℕ} (c : LlClause n) (a : Fin n → ℚ) : Prop :=
  (match c.headGroup with
   | none => False
   | some (x, ys) =>
       (∃ y ∈ ys, a y < a x) ∨ (c.allowAllEq = true ∧ ∀ y ∈ ys, a x = a y)) ∨
    ∃ p ∈ c.neqPairs, a p.1 ≠ a p.2

theorem LlClause.eval_iff {n : ℕ} (c : LlClause n) (a : Fin n → ℚ) :
    c.Eval a ↔ (match c.headGroup with
      | none => False
      | some (x, ys) =>
          (∃ y ∈ ys, a y < a x) ∨ (c.allowAllEq = true ∧ ∀ y ∈ ys, a x = a y)) ∨
      ∃ p ∈ c.neqPairs, a p.1 ≠ a p.2 := Iff.rfl

theorem LlClause.isTemporalRelation {n : ℕ} (c : LlClause n) :
    IsTemporalRelation {a : Fin n → ℚ | c.Eval a} := by
  rw [isTemporalRelation_iff_orderInvariant]
  intro a b hab hc
  rcases hc with hhead | ⟨p, hp, hne⟩
  · left
    cases hg : c.headGroup with
    | none => rw [hg] at hhead; exact False.elim hhead
    | some xy =>
      rw [hg] at hhead
      rcases hhead with ⟨y, hy, hlt⟩ | ⟨heq_flag, hall⟩
      · exact Or.inl ⟨y, hy, (hab.lt_iff_lt y xy.1).mp hlt⟩
      · exact Or.inr ⟨heq_flag, fun y hy => (hab.eq_iff_eq xy.1 y).mp (hall y hy)⟩
  · exact Or.inr ⟨p, hp, mt (hab.eq_iff_eq p.1 p.2).mpr hne⟩

end ClauseSyntaxes

section SNFPp

theorem PpClause.isPolymorphism_opPp {n : ℕ} (c : PpClause n) :
    IsPolymorphism opPp {a : Fin n → ℚ | c.Eval a} := by
  intro rows hrows
  by_contra hnot
  have hge_not : ∀ y ∈ c.geVars,
      opPp ![rows 0 c.head, rows 1 c.head] < opPp ![rows 0 y, rows 1 y] :=
    fun y hy => lt_of_not_ge fun hle => hnot (Or.inl ⟨y, hy, by
      change opPp (fun j => rows j y) ≤ opPp (fun j => rows j c.head)
      rwa [fin2_fun_eq_vec, fin2_fun_eq_vec]⟩)
  have hne_not : ∀ z ∈ c.neVars,
      opPp ![rows 0 c.head, rows 1 c.head] = opPp ![rows 0 z, rows 1 z] :=
    fun z hz => not_ne_iff.mp fun hne => hnot (Or.inr ⟨z, hz, by
      change opPp (fun j => rows j c.head) ≠ opPp (fun j => rows j z)
      rwa [fin2_fun_eq_vec, fin2_fun_eq_vec]⟩)
  by_cases ha : rows 0 c.head ≤ 0
  · have false0 : ¬c.Eval (rows 0) := by
      rintro (⟨y, hy, hle⟩ | ⟨z, hz, hne⟩)
      · have hlt := (opPp_lt_iff _ _).mp (hge_not y hy)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hlt
        rcases hlt with ⟨_, h0⟩ | ⟨hpos, _, _⟩ <;> linarith
      · have heq := hne_not z hz
        have hle1 := (opPp_le_iff _ _).mp heq.le
        have hle2 := (opPp_le_iff _ _).mp heq.ge
        rw [ppPreorder_iff] at hle1 hle2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle1 hle2
        apply hne
        rcases hle1 with ⟨_, h1⟩ | ⟨hpos, _, _⟩ <;>
          rcases hle2 with ⟨_, h2⟩ | ⟨_, hpos2, _⟩ <;> linarith
    exact false0 (hrows 0)
  · rw [not_le] at ha
    have false1 : ¬c.Eval (rows 1) := by
      rintro (⟨y, hy, hle⟩ | ⟨z, hz, hne⟩)
      · have hlt := (opPp_lt_iff _ _).mp (hge_not y hy)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hlt
        rcases hlt with ⟨h0, _⟩ | ⟨_, _, h1⟩ <;> linarith
      · have heq := hne_not z hz
        have hle1 := (opPp_le_iff _ _).mp heq.le
        have hle2 := (opPp_le_iff _ _).mp heq.ge
        rw [ppPreorder_iff] at hle1 hle2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle1 hle2
        apply hne
        rcases hle1 with ⟨h0, _⟩ | ⟨_, _, h1⟩ <;>
          rcases hle2 with ⟨h0', _⟩ | ⟨_, _, h2⟩ <;> linarith
    exact false1 (hrows 1)

/-- **Syntactic Normal Form for `opPp`.** For $n \ge 1$, a relation `R : Set (Fin n → ℚ)` is a
temporal relation preserved by `opPp` if and only if `R` is the solution set of a finite conjunction
of `PpClause`s. -/
theorem isPolymorphism_opPp_iff_ppClauses {n : ℕ} [NeZero n] (R : Set (Fin n → ℚ)) :
    (IsTemporalRelation R ∧ IsPolymorphism opPp R) ↔
      ∃ cs : List (PpClause n), R = {a | ∀ c ∈ cs, c.Eval a} := by
  classical
  constructor
  · rintro ⟨hR_temp, hR_pp⟩
    let _ : Language.order.Structure ℚ := orderStructure ℚ
    have hR_inv := (isTemporalRelation_iff_orderInvariant R).mp hR_temp
    have hsep : ∀ u : Fin n → ℚ, u ∉ R →
        ∃ c : PpClause n, (∀ t ∈ R, c.Eval t) ∧ ¬c.Eval u := by
      intro u hu
      by_cases hRne : R.Nonempty
      · by_contra! hall
        have hex_t : ∀ x : Fin n, ∃ t ∈ R,
            (∀ y, u x < u y → t x < t y) ∧ (∀ z, u x = u z → t x = t z) := by
          intro x
          let c : PpClause n :=
            { head := x
              geVars := (Finset.univ.filter fun y => u x < u y).toList
              neVars := (Finset.univ.filter fun z => u x = u z).toList }
          have hnu : ¬c.Eval u := by
            rintro (⟨y, hy, hle⟩ | ⟨z, hz, hne⟩)
            · simp only [c, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hy
              linarith
            · simp only [c, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hz
              exact hne hz
          obtain ⟨t, htR, hnt⟩ := exists_of_not_forall_mem fun h => hnu (hall c h)
          refine ⟨t, htR, fun y huy => ?_, fun z huz => ?_⟩
          · exact lt_of_not_ge fun hle => hnt (Or.inl ⟨y, by simp [c, huy], hle⟩)
          · exact not_ne_iff.mp fun hne => hnt (Or.inr ⟨z, by simp [c, huz], hne⟩)
        choose tx htx_R htx_lt htx_eq using hex_t
        let Su : Finset ℚ := Finset.univ.image u
        let vals : List ℚ := Su.sort (· ≤ ·)
        have hvals_mono : StrictMono vals.get := strictMono_sort_get Su
        have hbuild : ∀ m : ℕ, m ≤ vals.length →
            ∃ w ∈ R, ∀ i j : Fin n,
              (∀ idx : Fin vals.length, vals.length - m ≤ idx.1 →
                vals.get idx ≤ u i → vals.get idx ≤ u j → (w i ≤ w j ↔ u i ≤ u j)) := by
          intro m
          induction m with
          | zero =>
            intro _
            obtain ⟨t₀, ht₀⟩ := hRne
            exact ⟨t₀, ht₀, fun _ _ idx hle => absurd idx.2 (not_lt_of_ge hle)⟩
          | succ m ih =>
            intro hm_succ
            obtain ⟨w, hwR, hw_ord⟩ := ih (Nat.le_of_succ_le hm_succ)
            let kIdx : Fin vals.length := ⟨vals.length - (m + 1), by omega⟩
            let vk : ℚ := vals.get kIdx
            have hex_x : ∃ x : Fin n, u x = vk := by
              have hmem : vk ∈ Su := (Su.mem_sort (· ≤ ·)).mp (List.get_mem vals kIdx)
              obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
              exact ⟨x, hx⟩
            obtain ⟨x, hx_vk⟩ := hex_x
            let α : ℚ ≃o ℚ := OrderIso.addRight (-tx x x)
            have ht'_R : α ∘ tx x ∈ R := hR_temp.map_orderIso α (htx_R x)
            let w' : Fin n → ℚ := fun i => opPp ![(α ∘ tx x) i, w i]
            have hw'_R : w' ∈ R := by
              convert hR_pp ![α ∘ tx x, w] (fun j => by fin_cases j <;> [exact ht'_R; exact hwR])
                using 1
              ext i; exact congrArg opPp (fin2_fun_eq_vec ![α ∘ tx x, w] i).symm
            refine ⟨w', hw'_R, fun i j idx hidx hvi hvj => ?_⟩
            have hvk_le_idx : vk ≤ vals.get idx := by
              have hle_pos : kIdx ≤ idx := by change vals.length - (m + 1) ≤ idx.1; omega
              exact hvals_mono.monotone hle_pos
            have hui : vk ≤ u i := hvk_le_idx.trans hvi
            have huj : vk ≤ u j := hvk_le_idx.trans hvj
            dsimp [w']
            rw [opPp_le_iff, ppPreorder_iff]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            have hα_zero : ∀ z : Fin n, u z = vk → α (tx x z) = 0 := by
              intro z hz
              have heq := htx_eq x z (hx_vk.trans hz.symm)
              change tx x z + (-tx x x) = 0
              linarith
            have hα_pos : ∀ z : Fin n, vk < u z → 0 < α (tx x z) := by
              intro z hz
              have hlt := htx_lt x z (hx_vk.symm ▸ hz)
              change 0 < tx x z + (-tx x x)
              linarith
            rcases eq_or_lt_of_le hui with hui_eq | hui_gt <;>
              rcases eq_or_lt_of_le huj with huj_eq | huj_gt
            · rw [hα_zero i hui_eq.symm, hα_zero j huj_eq.symm, ← hui_eq, ← huj_eq]
              simp
            · rw [hα_zero i hui_eq.symm]
              have hj_pos := hα_pos j huj_gt
              exact iff_of_true (Or.inl ⟨le_rfl, hj_pos.le⟩) (hui_eq ▸ huj_gt.le)
            · rw [hα_zero j huj_eq.symm]
              have hi_pos := hα_pos i hui_gt
              exact iff_of_false (by rintro (⟨h, _⟩ | ⟨_, h, _⟩) <;> linarith) (by linarith)
            · have hi_pos := hα_pos i hui_gt
              have hj_pos := hα_pos j huj_gt
              have hnext : ∃ idx' : Fin vals.length,
                  vals.length - m ≤ idx'.1 ∧ vals.get idx' ≤ u i ∧ vals.get idx' ≤ u j := by
                have himem : u i ∈ vals :=
                  (Su.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem u (Finset.mem_univ i))
                have hjmem : u j ∈ vals :=
                  (Su.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem u (Finset.mem_univ j))
                obtain ⟨ii, hii⟩ := List.mem_iff_get.mp himem
                obtain ⟨jj, hjj⟩ := List.mem_iff_get.mp hjmem
                have hk_lt_i : kIdx < ii := hvals_mono.lt_iff_lt.mp (hii.symm ▸ hui_gt)
                have hk_lt_j : kIdx < jj := hvals_mono.lt_iff_lt.mp (hjj.symm ▸ huj_gt)
                let mIdx : Fin vals.length := min ii jj
                refine ⟨mIdx, ?_, ?_, ?_⟩
                · have : kIdx < mIdx := lt_min hk_lt_i hk_lt_j
                  change vals.length - m ≤ mIdx.1
                  have hk_val : kIdx.1 = vals.length - (m + 1) := rfl
                  omega
                · exact (hvals_mono.monotone (min_le_left ii jj)).trans hii.le
                · exact (hvals_mono.monotone (min_le_right ii jj)).trans hjj.le
              obtain ⟨idx', hidx', hvi', hvj'⟩ := hnext
              have hwij := hw_ord i j idx' hidx' hvi' hvj'
              exact ⟨fun h => by
                  rcases h with ⟨h, _⟩ | ⟨_, _, h⟩
                  · linarith
                  · exact hwij.mp h,
                fun h => Or.inr ⟨hi_pos, hj_pos, hwij.mpr h⟩⟩
        obtain ⟨w, hwR, hw_full⟩ := hbuild vals.length le_rfl
        have hvals_ne : 0 < vals.length := by
          have hmem : u 0 ∈ vals :=
            (Su.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem u (Finset.mem_univ 0))
          exact List.length_pos_of_mem hmem
        have hmin_le : ∀ i : Fin n, vals.get ⟨0, hvals_ne⟩ ≤ u i := by
          intro i
          have himem : u i ∈ vals :=
            (Su.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem u (Finset.mem_univ i))
          obtain ⟨ii, hii⟩ := List.mem_iff_get.mp himem
          rw [← hii]
          exact hvals_mono.monotone (show (⟨0, hvals_ne⟩ : Fin vals.length) ≤ ii from Nat.zero_le _)
        have hprof : SameOrderProfile w u := fun i j =>
          hw_full i j ⟨0, hvals_ne⟩ (by simp) (hmin_le i) (hmin_le j)
        exact hu (hR_inv hprof hwR)
      · rw [Set.not_nonempty_iff_eq_empty] at hRne
        subst hRne
        exact ⟨⟨0, [], []⟩, fun _ h => False.elim h, by simp [PpClause.Eval]⟩
    let Prof := Fin n → Fin n → Bool
    let bad : Finset Prof := Finset.univ.filter fun P =>
      ∃ u : Fin n → ℚ, u ∉ R ∧ ∀ i j, decide (u i ≤ u j) = P i j
    choose uRep huRep_notR huRep_prof using fun P : bad => (Finset.mem_filter.mp P.2).2
    choose cSep hcSep_R hcSep_not using fun P : bad => hsep (uRep P) (huRep_notR P)
    let cs : List (PpClause n) := Finset.univ.toList.map cSep
    refine ⟨cs, Set.Subset.antisymm ?_ ?_⟩
    · intro t ht c hc
      simp only [cs, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hc
      rcases hc with ⟨P, rfl⟩
      exact hcSep_R P t ht
    · intro u hu
      by_contra hu_notR
      let P₀ : Prof := fun i j => decide (u i ≤ u j)
      have hP₀ : P₀ ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu_notR, fun _ _ => rfl⟩
      have hsame : SameOrderProfile (uRep ⟨P₀, hP₀⟩) u := fun i j =>
        decide_eq_decide.mp (huRep_prof ⟨P₀, hP₀⟩ i j)
      have hc_u : (cSep ⟨P₀, hP₀⟩).Eval u :=
        hu _ (List.mem_map.mpr ⟨⟨P₀, hP₀⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
      have hc_rep : (cSep ⟨P₀, hP₀⟩).Eval (uRep ⟨P₀, hP₀⟩) :=
        ((isTemporalRelation_iff_orderInvariant _).mp (cSep ⟨P₀, hP₀⟩).isTemporalRelation)
          (fun i j => (hsame i j).symm) hc_u
      exact hcSep_not ⟨P₀, hP₀⟩ hc_rep
  · rintro ⟨cs, rfl⟩
    let _ : Language.order.Structure ℚ := orderStructure ℚ
    refine ⟨?_, ?_⟩
    · rw [isTemporalRelation_iff_orderInvariant]
      intro a b hab ha c hc
      exact ((isTemporalRelation_iff_orderInvariant _).mp c.isTemporalRelation) hab (ha c hc)
    · intro rows hrows c hc
      exact c.isPolymorphism_opPp rows (fun j => hrows j c hc)

end SNFPp

section SNFMin

theorem MinClause.isPolymorphism_opMin {n : ℕ} (c : MinClause n) :
    IsPolymorphism opMin {a : Fin n → ℚ | c.Eval a} := by
  intro rows hrows
  by_contra hnot
  have hge_not : ∀ y ∈ c.geVars,
      min (rows 0 c.head) (rows 1 c.head) < min (rows 0 y) (rows 1 y) :=
    fun y hy => lt_of_not_ge fun hle => hnot (Or.inl ⟨y, hy, hle⟩)
  have hgt_not : ∀ z ∈ c.gtVars,
      min (rows 0 c.head) (rows 1 c.head) ≤ min (rows 0 z) (rows 1 z) :=
    fun z hz => le_of_not_gt fun hlt => hnot (Or.inr ⟨z, hz, hlt⟩)
  rcases le_total (rows 0 c.head) (rows 1 c.head) with hle | hle
  · have hfalse0 : ¬c.Eval (rows 0) := by
      rintro (⟨y, hy, h0⟩ | ⟨z, hz, h0⟩)
      · have := hge_not y hy
        rw [min_eq_left hle] at this
        linarith [min_le_left (rows 0 y) (rows 1 y)]
      · have := hgt_not z hz
        rw [min_eq_left hle] at this
        linarith [min_le_left (rows 0 z) (rows 1 z)]
    exact hfalse0 (hrows 0)
  · have hfalse1 : ¬c.Eval (rows 1) := by
      rintro (⟨y, hy, h1⟩ | ⟨z, hz, h1⟩)
      · have := hge_not y hy
        rw [min_eq_right hle] at this
        linarith [min_le_right (rows 0 y) (rows 1 y)]
      · have := hgt_not z hz
        rw [min_eq_right hle] at this
        linarith [min_le_right (rows 0 z) (rows 1 z)]
    exact hfalse1 (hrows 1)

/-- **Syntactic Normal Form for `opMin`.** For $n \ge 1$, a relation `R : Set (Fin n → ℚ)` is a
temporal relation preserved by `opMin` if and only if `R` is the solution set of a finite
conjunction of `MinClause`s. -/
theorem isPolymorphism_opMin_iff_minClauses {n : ℕ} [NeZero n] (R : Set (Fin n → ℚ)) :
    (IsTemporalRelation R ∧ IsPolymorphism opMin R) ↔
      ∃ cs : List (MinClause n), R = {a | ∀ c ∈ cs, c.Eval a} := by
  classical
  constructor
  · rintro ⟨hR_temp, hR_min⟩
    have hsep : ∀ u : Fin n → ℚ, u ∉ R →
        ∃ c : MinClause n, (∀ t ∈ R, c.Eval t) ∧ ¬c.Eval u := by
      intro u hu
      by_cases hRne : R.Nonempty
      · by_contra! hall
        let Su : Finset ℚ := Finset.univ.image u
        let valsU : List ℚ := Su.sort (· ≤ ·)
        let srcU : Fin valsU.length → ℚ := valsU.get
        let dstU : Fin valsU.length → ℚ := fun k => (k.1 : ℚ)
        obtain ⟨αU, hαU⟩ := exists_rat_orderIso_interpolating srcU dstU
          (strictMono_sort_get Su) (fun _ _ hij => Nat.cast_lt.mpr hij)
        let u' : Fin n → ℚ := αU ∘ u
        have hu'_notR : u' ∉ R := fun h => by
          have hcomp : αU.symm ∘ u' = u := funext fun i => αU.symm_apply_apply (u i)
          exact hu (hcomp ▸ hR_temp.map_orderIso αU.symm h)
        have hu'_int : ∀ i : Fin n, ∃ k : ℕ, k < valsU.length ∧ u' i = (k : ℚ) := by
          intro i
          have hmem : u i ∈ valsU :=
            (Su.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem u (Finset.mem_univ i))
          obtain ⟨k, hk⟩ := List.mem_iff_get.mp hmem
          refine ⟨k.1, k.2, ?_⟩
          change αU (u i) = (k.1 : ℚ)
          have hsk : srcU k = u i := hk
          rw [← hsk, hαU k]
        have hex_t : ∀ x : Fin n, ∃ t ∈ R,
            (∀ y, u' x < u' y → t x < t y) ∧ (∀ z, u' x ≤ u' z → t x ≤ t z) := by
          intro x
          let c : MinClause n :=
            { head := x
              geVars := (Finset.univ.filter fun y => u x < u y).toList
              gtVars := (Finset.univ.filter fun z => u x ≤ u z).toList }
          have hnu : ¬c.Eval u := by
            rintro (⟨y, hy, hle⟩ | ⟨z, hz, hlt⟩)
            · simp only [c, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hy
              linarith
            · simp only [c, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hz
              linarith
          obtain ⟨t, htR, hnt⟩ := exists_of_not_forall_mem fun h => hnu (hall c h)
          refine ⟨t, htR, fun y huy => ?_, fun z huz => ?_⟩
          · have huy' : u x < u y := αU.lt_iff_lt.mp huy
            exact lt_of_not_ge fun hle => hnt (Or.inl ⟨y, by simp [c, huy'], hle⟩)
          · have huz' : u x ≤ u z := αU.le_iff_le.mp huz
            exact le_of_not_gt fun hlt => hnt (Or.inr ⟨z, by simp [c, huz'], hlt⟩)
        choose tx htx_R htx_lt htx_le using hex_t
        have hex_sx : ∀ x : Fin n, ∃ s ∈ R, s x = u' x ∧ ∀ i : Fin n, u' i ≤ s i := by
          intro x
          let Sx : Finset ℚ := Finset.univ.image (tx x)
          let listT : List ℚ := Sx.sort (· ≤ ·)
          let srcT : Fin listT.length → ℚ := listT.get
          have hsrcT : StrictMono srcT := strictMono_sort_get Sx
          let rT : ℕ := listT.length
          let topBound : ℚ := (valsU.length : ℚ) + 2
          let dstT : Fin rT → ℚ := fun k =>
            if srcT k < tx x x then
              u' x - 1 + ((k.1 : ℚ) + 1) / ((rT : ℚ) + 2)
            else if srcT k = tx x x then
              u' x
            else
              topBound + (k.1 : ℚ)
          have hdstT : StrictMono dstT := by
            intro a b hab
            have hlt_ab : srcT a < srcT b := hsrcT hab
            have hab_q : (a.1 : ℚ) < (b.1 : ℚ) := Nat.cast_lt.mpr hab
            have ha_lt : (a.1 : ℚ) < (rT : ℚ) := Nat.cast_lt.mpr a.2
            have hpos : (0 : ℚ) < (rT : ℚ) + 2 := by positivity
            have hfrac_a : ((a.1 : ℚ) + 1) / ((rT : ℚ) + 2) < 1 :=
              (div_lt_one hpos).mpr (by linarith)
            have hfrac_pos : 0 < ((a.1 : ℚ) + 1) / ((rT : ℚ) + 2) := div_pos (by positivity) hpos
            obtain ⟨kx, hkx_lt, hux_eq⟩ := hu'_int x
            have hux_lt_top : u' x < topBound := by
              rw [hux_eq]
              dsimp [topBound]
              have : (kx : ℚ) < (valsU.length : ℚ) := Nat.cast_lt.mpr hkx_lt
              linarith
            dsimp [dstT]
            by_cases ha1 : srcT a < tx x x
            · simp only [ha1, ↓reduceIte]
              by_cases hb1 : srcT b < tx x x
              · simp only [hb1, ↓reduceIte]
                have hdiv : ((a.1 : ℚ) + 1) / ((rT : ℚ) + 2) <
                    ((b.1 : ℚ) + 1) / ((rT : ℚ) + 2) :=
                  div_lt_div_of_pos_right (by linarith) hpos
                linarith
              · simp only [hb1, ↓reduceIte]
                by_cases hb2 : srcT b = tx x x
                · simp only [hb2, ↓reduceIte]; linarith
                · simp only [hb2, ↓reduceIte]
                  have : (0 : ℚ) ≤ (b.1 : ℚ) := Nat.cast_nonneg _
                  linarith
            · simp only [ha1, ↓reduceIte]
              by_cases ha2 : srcT a = tx x x
              · have hb_gt : ¬(srcT b < tx x x) ∧ ¬(srcT b = tx x x) :=
                  ⟨by linarith, by linarith⟩
                simp only [ha2, hb_gt.1, hb_gt.2, ↓reduceIte]
                have : (0 : ℚ) ≤ (b.1 : ℚ) := Nat.cast_nonneg _
                linarith
              · have hb_gt : ¬(srcT b < tx x x) ∧ ¬(srcT b = tx x x) :=
                  ⟨by linarith, by linarith⟩
                simp only [ha2, hb_gt.1, hb_gt.2, ↓reduceIte]
                linarith
          obtain ⟨αx, hαx⟩ := exists_rat_orderIso_interpolating srcT dstT hsrcT hdstT
          refine ⟨αx ∘ tx x, hR_temp.map_orderIso αx (htx_R x), ?_, ?_⟩
          · have hmem : tx x x ∈ listT :=
              (Sx.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem (tx x) (Finset.mem_univ x))
            obtain ⟨k, hk⟩ := List.mem_iff_get.mp hmem
            change αx (tx x x) = u' x
            have hsk : srcT k = tx x x := hk
            rw [← hsk, hαx k]
            simp [dstT, hsk]
          · intro i
            have hmem : tx x i ∈ listT :=
              (Sx.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem (tx x) (Finset.mem_univ i))
            obtain ⟨k, hk⟩ := List.mem_iff_get.mp hmem
            change u' i ≤ αx (tx x i)
            have hsk : srcT k = tx x i := hk
            rw [← hsk, hαx k]
            dsimp [dstT]
            rcases lt_trichotomy (u' i) (u' x) with hui_lt | hui_eq | hui_gt
            · obtain ⟨ki, _, hui_k⟩ := hu'_int i
              obtain ⟨kx, hkx_lt, hux_k⟩ := hu'_int x
              have hki_lt : ki < kx := by
                have : (ki : ℚ) < (kx : ℚ) := by linarith
                exact Nat.cast_lt.mp this
              have hle_diff : u' i ≤ u' x - 1 := by
                rw [hui_k, hux_k]
                have : (ki + 1 : ℕ) ≤ kx := hki_lt
                have hq : (ki : ℚ) + 1 ≤ (kx : ℚ) := by exact_mod_cast this
                linarith
              have hpos : (0 : ℚ) < (rT : ℚ) + 2 := by positivity
              have hfrac_pos : 0 < ((k.1 : ℚ) + 1) / ((rT : ℚ) + 2) := div_pos (by positivity) hpos
              have hkx_q : (kx : ℚ) < (valsU.length : ℚ) := Nat.cast_lt.mpr hkx_lt
              split_ifs <;> linarith [Nat.cast_nonneg (α := ℚ) k.1]
            · have htx_ge : tx x x ≤ srcT k := hsk ▸ htx_le x i hui_eq.ge
              have hnot_lt : ¬(srcT k < tx x x) := not_lt.mpr htx_ge
              simp only [hnot_lt, ↓reduceIte]
              obtain ⟨kx, hkx_lt, hux_k⟩ := hu'_int x
              have hkx_q : (kx : ℚ) < (valsU.length : ℚ) := Nat.cast_lt.mpr hkx_lt
              split_ifs <;> linarith [Nat.cast_nonneg (α := ℚ) k.1]
            · have htx_gt : tx x x < srcT k := hsk ▸ htx_lt x i hui_gt
              have hnot_lt : ¬(srcT k < tx x x) := not_lt.mpr htx_gt.le
              have hnot_eq : ¬(srcT k = tx x x) := htx_gt.ne'
              simp only [hnot_lt, hnot_eq, ↓reduceIte]
              obtain ⟨ki, hki_lt, hui_k⟩ := hu'_int i
              have : (ki : ℚ) < (valsU.length : ℚ) := Nat.cast_lt.mpr hki_lt
              have : (0 : ℚ) ≤ (k.1 : ℚ) := Nat.cast_nonneg _
              dsimp [topBound]
              linarith
        choose sx hsx_R hsx_eq hsx_ge using hex_sx
        have hfold : ∀ m : ℕ, (hm : m ≤ n) → 1 ≤ m →
            ∃ w ∈ R, (∀ i : Fin n, u' i ≤ w i) ∧ ∀ j : Fin n, j.1 < m → w j = u' j := by
          intro m hm hm1
          induction m, hm1 using Nat.le_induction with
          | base =>
            refine ⟨sx ⟨0, NeZero.pos n⟩, hsx_R _, hsx_ge _, fun j hj => ?_⟩
            have hj0 : j = ⟨0, NeZero.pos n⟩ := Fin.ext (Nat.lt_one_iff.mp hj)
            rw [hj0]
            exact hsx_eq _
          | succ m _ ih =>
            have hm_lt : m < n := hm
            obtain ⟨w, hwR, hw_ge, hw_eq⟩ := ih (Nat.le_of_lt hm_lt)
            let w' : Fin n → ℚ := fun i => opMin ![w i, sx ⟨m, hm_lt⟩ i]
            have hw'R : w' ∈ R :=
              hR_min ![w, sx ⟨m, hm_lt⟩] (fun b => by fin_cases b <;> [exact hwR; exact hsx_R _])
            refine ⟨w', hw'R, fun i => le_min (hw_ge i) (hsx_ge _ i), fun j hj => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
            · dsimp [w']; rw [opMin_eq]
              rw [hw_eq j hlt]
              exact min_eq_left (hsx_ge _ j)
            · have hjm : j = ⟨m, hm_lt⟩ := Fin.ext heq
              subst hjm
              dsimp [w']; rw [opMin_eq]
              rw [hsx_eq ⟨m, hm_lt⟩]
              exact min_eq_right (hw_ge _)
        obtain ⟨w, hwR, _, hw_all⟩ := hfold n le_rfl (NeZero.pos n)
        have hwu' : w = u' := funext fun j => hw_all j j.2
        exact hu'_notR (hwu' ▸ hwR)
      · rw [Set.not_nonempty_iff_eq_empty] at hRne
        subst hRne
        exact ⟨⟨0, [], []⟩, fun _ h => False.elim h, by simp [MinClause.Eval]⟩
    let Prof := Fin n → Fin n → Bool
    let bad : Finset Prof := Finset.univ.filter fun P =>
      ∃ u : Fin n → ℚ, u ∉ R ∧ ∀ i j, decide (u i ≤ u j) = P i j
    choose uRep huRep_notR huRep_prof using fun P : bad => (Finset.mem_filter.mp P.2).2
    choose cSep hcSep_R hcSep_not using fun P : bad => hsep (uRep P) (huRep_notR P)
    let cs : List (MinClause n) := Finset.univ.toList.map cSep
    refine ⟨cs, Set.Subset.antisymm ?_ ?_⟩
    · intro t ht c hc
      simp only [cs, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hc
      rcases hc with ⟨P, rfl⟩
      exact hcSep_R P t ht
    · intro u hu
      by_contra hu_notR
      let P₀ : Prof := fun i j => decide (u i ≤ u j)
      have hP₀ : P₀ ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu_notR, fun _ _ => rfl⟩
      have hsame : SameOrderProfile (uRep ⟨P₀, hP₀⟩) u := fun i j =>
        decide_eq_decide.mp (huRep_prof ⟨P₀, hP₀⟩ i j)
      have hc_u : (cSep ⟨P₀, hP₀⟩).Eval u :=
        hu _ (List.mem_map.mpr ⟨⟨P₀, hP₀⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
      have hc_rep : (cSep ⟨P₀, hP₀⟩).Eval (uRep ⟨P₀, hP₀⟩) :=
        ((isTemporalRelation_iff_orderInvariant _).mp (cSep ⟨P₀, hP₀⟩).isTemporalRelation)
          (fun i j => (hsame i j).symm) hc_u
      exact hcSep_not ⟨P₀, hP₀⟩ hc_rep
  · rintro ⟨cs, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [isTemporalRelation_iff_orderInvariant]
      intro a b hab ha c hc
      exact ((isTemporalRelation_iff_orderInvariant _).mp c.isTemporalRelation) hab (ha c hc)
    · intro rows hrows c hc
      exact c.isPolymorphism_opMin rows (fun j => hrows j c hc)

/-- **Tightened `MinClause` CNF.** Every temporal relation `R : Set (Fin n → ℚ)` ($n \ge 1$)
preserved by `opMin` can be defined by a list `cs : List (MinClause n)` in which every `geVars` and
`gtVars` list is duplicate-free and for every `c ∈ cs`:
1. Every `y ∈ c.geVars` has a witness `t ∈ R` with `t c.head = t y`,
   `∀ y' ∈ c.geVars, y' ≠ y → t c.head < t y'`, and `∀ z ∈ c.gtVars, t c.head ≤ t z`.
2. Every `z ∈ c.gtVars` has a witness `t ∈ R` with `t z < t c.head`,
   `∀ y ∈ c.geVars, t c.head < t y`, and `∀ z' ∈ c.gtVars, z' ≠ z → t c.head ≤ t z'`. -/
theorem exists_tightened_minClauses {n : ℕ} [NeZero n] {R : Set (Fin n → ℚ)}
    (hR_temp : IsTemporalRelation R) (hR_min : IsPolymorphism opMin R) :
    ∃ cs : List (MinClause n),
      R = {a | ∀ c ∈ cs, c.Eval a} ∧
      ∀ c ∈ cs, c.geVars.Nodup ∧ c.gtVars.Nodup ∧
        (∀ y ∈ c.geVars, ∃ t ∈ R, t c.head = t y ∧
          (∀ y' ∈ c.geVars, y' ≠ y → t c.head < t y') ∧
          (∀ z ∈ c.gtVars, t c.head ≤ t z)) ∧
        (∀ z ∈ c.gtVars, ∃ t ∈ R, t z < t c.head ∧
          (∀ y ∈ c.geVars, t c.head < t y) ∧
          (∀ z' ∈ c.gtVars, z' ≠ z → t c.head ≤ t z')) := by
  classical
  obtain ⟨cs₀, hcs₀⟩ := (isPolymorphism_opMin_iff_minClauses R).mp ⟨hR_temp, hR_min⟩
  let dedupClause (c : MinClause n) : MinClause n := ⟨c.head, c.geVars.dedup, c.gtVars.dedup⟩
  have hdedup_eval : ∀ (c : MinClause n) (a : Fin n → ℚ),
      (dedupClause c).Eval a ↔ c.Eval a := fun c a => by simp [dedupClause, MinClause.Eval]
  let cs₁ : List (MinClause n) := cs₀.map dedupClause
  have hcs₁ : R = {a | ∀ c ∈ cs₁, c.Eval a} := by rw [hcs₀]; ext a; simp [cs₁, hdedup_eval]
  have hnodup₁ : ∀ c ∈ cs₁, c.geVars.Nodup ∧ c.gtVars.Nodup := by
    intro d hd
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hd
    exact ⟨List.nodup_dedup _, List.nodup_dedup _⟩
  let wClause (c : MinClause n) : ℕ := 2 * c.geVars.length + c.gtVars.length
  let weight (cs : List (MinClause n)) : ℕ := (cs.map wClause).sum
  suffices hrec : ∀ (W : ℕ) (cs : List (MinClause n)),
      weight cs ≤ W → R = {a | ∀ c ∈ cs, c.Eval a} →
      (∀ c ∈ cs, c.geVars.Nodup ∧ c.gtVars.Nodup) →
      ∃ cs' : List (MinClause n),
        R = {a | ∀ c ∈ cs', c.Eval a} ∧
        ∀ c ∈ cs', c.geVars.Nodup ∧ c.gtVars.Nodup ∧
          (∀ y ∈ c.geVars, ∃ t ∈ R, t c.head = t y ∧
            (∀ y' ∈ c.geVars, y' ≠ y → t c.head < t y') ∧
            (∀ z ∈ c.gtVars, t c.head ≤ t z)) ∧
          (∀ z ∈ c.gtVars, ∃ t ∈ R, t z < t c.head ∧
            (∀ y ∈ c.geVars, t c.head < t y) ∧
            (∀ z' ∈ c.gtVars, z' ≠ z → t c.head ≤ t z')) from
    hrec (weight cs₁) cs₁ le_rfl hcs₁ hnodup₁
  intro W
  induction W with
  | zero =>
    intro cs hW hR hnd
    refine ⟨cs, hR, fun c hc => ⟨(hnd c hc).1, (hnd c hc).2, ?_, ?_⟩⟩
    · intro y hy
      have hlen : wClause c ≤ weight cs := le_sum_of_mem (List.mem_map_of_mem hc)
      have : c.geVars.length = 0 := by dsimp [wClause] at hlen; omega
      exact absurd (List.length_pos_of_mem hy) (by omega)
    · intro z hz
      have hlen : wClause c ≤ weight cs := le_sum_of_mem (List.mem_map_of_mem hc)
      have : c.gtVars.length = 0 := by dsimp [wClause] at hlen; omega
      exact absurd (List.length_pos_of_mem hz) (by omega)
  | succ W ih =>
    intro cs hW hR hnd
    by_cases hgood : ∀ idx : Fin cs.length,
        (∀ y ∈ (cs.get idx).geVars, ∃ t ∈ R, t (cs.get idx).head = t y ∧
          (∀ y' ∈ (cs.get idx).geVars, y' ≠ y → t (cs.get idx).head < t y') ∧
          (∀ z ∈ (cs.get idx).gtVars, t (cs.get idx).head ≤ t z)) ∧
        (∀ z ∈ (cs.get idx).gtVars, ∃ t ∈ R, t z < t (cs.get idx).head ∧
          (∀ y ∈ (cs.get idx).geVars, t (cs.get idx).head < t y) ∧
          (∀ z' ∈ (cs.get idx).gtVars, z' ≠ z → t (cs.get idx).head ≤ t z'))
    · refine ⟨cs, hR, fun c hc => ?_⟩
      obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hc
      exact ⟨(hnd _ hc).1, (hnd _ hc).2, (hgood idx).1, (hgood idx).2⟩
    · obtain ⟨idx, hbad⟩ := not_forall.mp hgood
      let c := cs.get idx
      have hc_mem : c ∈ cs := List.get_mem cs idx
      have hc_nd := hnd c hc_mem
      by_cases hbad1 : ∀ y ∈ c.geVars, ∃ t ∈ R, t c.head = t y ∧
          (∀ y' ∈ c.geVars, y' ≠ y → t c.head < t y') ∧
          (∀ z ∈ c.gtVars, t c.head ≤ t z)
      · have hbad2 : ¬∀ z ∈ c.gtVars, ∃ t ∈ R, t z < t c.head ∧
            (∀ y ∈ c.geVars, t c.head < t y) ∧
            (∀ z' ∈ c.gtVars, z' ≠ z → t c.head ≤ t z') := fun h2 => hbad ⟨hbad1, h2⟩
        obtain ⟨z, hz, hnowit⟩ := exists_of_not_forall_list hbad2
        let c' : MinClause n := ⟨c.head, c.geVars, c.gtVars.erase z⟩
        let cs' : List (MinClause n) := cs.set idx c'
        have hc'_imp : ∀ a, c'.Eval a → c.Eval a := by
          rintro a (⟨y, hy, hle⟩ | ⟨z', hz', hlt⟩)
          · exact Or.inl ⟨y, hy, hle⟩
          · exact Or.inr ⟨z', List.mem_of_mem_erase hz', hlt⟩
        have hR' : R = {a | ∀ d ∈ cs', d.Eval a} := by
          apply Set.Subset.antisymm
          · intro t ht d hd
            rcases List.mem_or_eq_of_mem_set hd with hd_old | rfl
            · rw [hR] at ht; exact ht d hd_old
            · by_contra hnot_c'
              have htc : c.Eval t := by rw [hR] at ht; exact ht c hc_mem
              have hy_all : ∀ y ∈ c.geVars, t c.head < t y := fun y hy =>
                lt_of_not_ge fun hle => hnot_c' (Or.inl ⟨y, hy, hle⟩)
              have hz_other : ∀ z' ∈ c.gtVars, z' ≠ z → t c.head ≤ t z' := fun z' hz' hne =>
                le_of_not_gt fun hlt => hnot_c' (Or.inr ⟨z',
                  (hc_nd.2.mem_erase_iff).mpr ⟨hne, hz'⟩, hlt⟩)
              have htz : t z < t c.head := by
                rcases htc with ⟨y, hy, hle⟩ | ⟨z', hz', hlt⟩
                · linarith [hy_all y hy]
                · by_cases hzz' : z' = z
                  · exact hzz' ▸ hlt
                  · linarith [hz_other z' hz' hzz']
              exact hnowit ⟨t, ht, htz, hy_all, hz_other⟩
          · intro a ha
            rw [hR]
            intro d hd
            obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hd
            by_cases hj : j = idx
            · rw [hj]
              have hget : cs'[idx.1]'(by simp [cs']) = c' := List.getElem_set_self ..
              exact hc'_imp a (ha c' (hget ▸ List.getElem_mem _))
            · have hne : idx.1 ≠ j.1 := fun h => hj (Fin.ext h.symm)
              have hget : cs'[j.1]'(by simp [cs']) = cs.get j := List.getElem_set_ne (h := hne) ..
              exact ha _ (hget ▸ List.getElem_mem _)
        have hnd' : ∀ d ∈ cs', d.geVars.Nodup ∧ d.gtVars.Nodup := by
          intro d hd
          rcases List.mem_or_eq_of_mem_set hd with hd_old | rfl
          · exact hnd d hd_old
          · exact ⟨hc_nd.1, hc_nd.2.erase z⟩
        have hW' : weight cs' ≤ W := by
          have hlt_c : wClause c' < wClause cs[idx.1] := by
            have her := List.length_erase_of_mem hz
            have hpos := List.length_pos_of_mem hz
            change 2 * c.geVars.length + (c.gtVars.erase z).length <
              2 * c.geVars.length + c.gtVars.length
            omega
          have hsum := sum_map_set_lt wClause cs idx.1 idx.2 c' hlt_c
          dsimp [weight, cs'] at hW ⊢
          omega
        exact ih cs' hW' hR' hnd'
      · obtain ⟨y, hy, hnowit⟩ := exists_of_not_forall_list hbad1
        let c' : MinClause n :=
          ⟨c.head, c.geVars.erase y, if y ∈ c.gtVars then c.gtVars else y :: c.gtVars⟩
        let cs' : List (MinClause n) := cs.set idx c'
        have hc'_imp : ∀ a, c'.Eval a → c.Eval a := by
          rintro a (⟨y', hy', hle⟩ | ⟨z', hz', hlt⟩)
          · exact Or.inl ⟨y', List.mem_of_mem_erase hy', hle⟩
          · dsimp [c'] at hz'
            split_ifs at hz' with hygt
            · exact Or.inr ⟨z', hz', hlt⟩
            · rcases List.mem_cons.mp hz' with rfl | hz''
              · exact Or.inl ⟨z', hy, hlt.le⟩
              · exact Or.inr ⟨z', hz'', hlt⟩
        have hR' : R = {a | ∀ d ∈ cs', d.Eval a} := by
          apply Set.Subset.antisymm
          · intro t ht d hd
            rcases List.mem_or_eq_of_mem_set hd with hd_old | rfl
            · rw [hR] at ht; exact ht d hd_old
            · by_contra hnot_c'
              have htc : c.Eval t := by rw [hR] at ht; exact ht c hc_mem
              have hy_other : ∀ y' ∈ c.geVars, y' ≠ y → t c.head < t y' := fun y' hy' hne =>
                lt_of_not_ge fun hle => hnot_c' (Or.inl ⟨y',
                  (hc_nd.1.mem_erase_iff).mpr ⟨hne, hy'⟩, hle⟩)
              have hz_all : ∀ z ∈ c.gtVars, t c.head ≤ t z := by
                intro z hz
                refine le_of_not_gt fun hlt => hnot_c' (Or.inr ⟨z, ?_, hlt⟩)
                dsimp [c']
                split_ifs with hygt
                · exact hz
                · exact List.mem_cons_of_mem y hz
              have hty_ge : t c.head ≤ t y := by
                refine le_of_not_gt fun hlt => hnot_c' (Or.inr ⟨y, ?_, hlt⟩)
                dsimp [c']
                split_ifs with hygt
                · exact hygt
                · exact List.mem_cons_self
              have hty_le : t y ≤ t c.head := by
                rcases htc with ⟨y', hy', hle⟩ | ⟨z, hz, hlt⟩
                · by_cases hyy' : y' = y
                  · exact hyy' ▸ hle
                  · linarith [hy_other y' hy' hyy']
                · linarith [hz_all z hz]
              exact hnowit ⟨t, ht, le_antisymm hty_ge hty_le, hy_other, hz_all⟩
          · intro a ha
            rw [hR]
            intro d hd
            obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hd
            by_cases hj : j = idx
            · rw [hj]
              have hget : cs'[idx.1]'(by simp [cs']) = c' := List.getElem_set_self ..
              exact hc'_imp a (ha c' (hget ▸ List.getElem_mem _))
            · have hne : idx.1 ≠ j.1 := fun h => hj (Fin.ext h.symm)
              have hget : cs'[j.1]'(by simp [cs']) = cs.get j := List.getElem_set_ne (h := hne) ..
              exact ha _ (hget ▸ List.getElem_mem _)
        have hnd' : ∀ d ∈ cs', d.geVars.Nodup ∧ d.gtVars.Nodup := by
          intro d hd
          rcases List.mem_or_eq_of_mem_set hd with hd_old | rfl
          · exact hnd d hd_old
          · refine ⟨hc_nd.1.erase y, ?_⟩
            dsimp [c']
            split_ifs with hygt
            · exact hc_nd.2
            · exact List.nodup_cons.mpr ⟨hygt, hc_nd.2⟩
        have hW' : weight cs' ≤ W := by
          have hlt_c : wClause c' < wClause cs[idx.1] := by
            have her := List.length_erase_of_mem hy
            have hpos := List.length_pos_of_mem hy
            have hgt_le : c'.gtVars.length ≤ c.gtVars.length + 1 := by
              dsimp [c']; split_ifs <;> simp
            change 2 * (c.geVars.erase y).length + c'.gtVars.length <
              2 * c.geVars.length + c.gtVars.length
            omega
          have hsum := sum_map_set_lt wClause cs idx.1 idx.2 c' hlt_c
          dsimp [weight, cs'] at hW ⊢
          omega
        exact ih cs' hW' hR' hnd'

end SNFMin

section SNFMi

theorem MiClause.isPolymorphism_opMi {n : ℕ} (c : MiClause n) :
    IsPolymorphism opMi {a : Fin n → ℚ | c.Eval a} := by
  intro rows hrows
  by_contra hnot
  have hge_not : ∀ y ∈ c.geVar,
      opMi ![rows 0 c.head, rows 1 c.head] < opMi ![rows 0 y, rows 1 y] :=
    fun y hy => lt_of_not_ge fun hle => hnot (Or.inl ⟨y, hy, by
      change opMi (fun j => rows j y) ≤ opMi (fun j => rows j c.head)
      rwa [fin2_fun_eq_vec, fin2_fun_eq_vec]⟩)
  have hne_not : ∀ z ∈ c.neVars,
      opMi ![rows 0 c.head, rows 1 c.head] = opMi ![rows 0 z, rows 1 z] :=
    fun z hz => not_ne_iff.mp fun hne => hnot (Or.inr (Or.inl ⟨z, hz, by
      change opMi (fun j => rows j c.head) ≠ opMi (fun j => rows j z)
      rwa [fin2_fun_eq_vec, fin2_fun_eq_vec]⟩))
  have hgt_not : ∀ w ∈ c.gtVars,
      opMi ![rows 0 c.head, rows 1 c.head] ≤ opMi ![rows 0 w, rows 1 w] :=
    fun w hw => le_of_not_gt fun hlt => hnot (Or.inr (Or.inr ⟨w, hw, by
      change opMi (fun j => rows j w) < opMi (fun j => rows j c.head)
      rwa [fin2_fun_eq_vec, fin2_fun_eq_vec]⟩))
  have hmin_rank_eq : ∀ z ∈ c.neVars,
      min (rows 0 c.head) (rows 1 c.head) = min (rows 0 z) (rows 1 z) ∧
        miRank ![rows 0 c.head, rows 1 c.head] = miRank ![rows 0 z, rows 1 z] := by
    intro z hz
    have heq := hne_not z hz
    have h1 := (opMi_le_iff _ _).mp heq.le
    have h2 := (opMi_le_iff _ _).mp heq.ge
    rw [miPreorder_iff] at h1 h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    rcases h1 with hlt1 | ⟨hm1, hr1⟩ <;> rcases h2 with hlt2 | ⟨hm2, hr2⟩
    · linarith
    · linarith
    · linarith
    · exact ⟨hm1, le_antisymm hr1 hr2⟩
  rcases lt_trichotomy (rows 0 c.head) (rows 1 c.head) with hlt01 | heq01 | hgt01
  · have hrank_x : miRank ![rows 0 c.head, rows 1 c.head] = 2 := by
      simp [miRank_eq, hlt01.ne, hlt01.not_gt]
    have hfalse0 : ¬c.Eval (rows 0) := by
      rintro (⟨y, hy, hle⟩ | ⟨z, hz, hne⟩ | ⟨w, hw, hlt⟩)
      · have hlt_mi := (opMi_lt_iff _ _).mp (hge_not y hy)
        have hlt1 := hlt_mi.1
        rw [miPreorder_iff] at hlt1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hlt1
        rcases hlt1 with hmin | ⟨hmin_eq, _⟩
        · rw [min_eq_left hlt01.le] at hmin
          linarith [min_le_left (rows 0 y) (rows 1 y)]
        · have hr_max : miRank ![rows 0 y, rows 1 y] ≤ 2 := by
            rw [miRank_eq]; split_ifs <;> omega
          refine hlt_mi.2 (Or.inr ⟨?_, by rw [hrank_x]; omega⟩)
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          exact hmin_eq.symm
      · obtain ⟨hm_eq, hr_eq⟩ := hmin_rank_eq z hz
        rw [hrank_x] at hr_eq
        rw [min_eq_left hlt01.le] at hm_eq
        rw [miRank_eq] at hr_eq
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hr_eq
        by_cases hz_eq : rows 0 z = rows 1 z
        · simp [hz_eq] at hr_eq
        · by_cases hz_gt : rows 1 z < rows 0 z
          · simp [hz_eq, hz_gt] at hr_eq
          · rw [min_eq_left (le_of_not_gt hz_gt)] at hm_eq
            exact hne hm_eq
      · have hle_mi := (opMi_le_iff _ _).mp (hgt_not w hw)
        rw [miPreorder_iff] at hle_mi
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle_mi
        rw [min_eq_left hlt01.le, hrank_x] at hle_mi
        rcases hle_mi with hmin | ⟨hm_eq, hr_le⟩
        · linarith [min_le_left (rows 0 w) (rows 1 w)]
        · rw [miRank_eq] at hr_le
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hr_le
          by_cases hw_eq : rows 0 w = rows 1 w
          · simp [hw_eq] at hr_le
          · by_cases hw_gt : rows 1 w < rows 0 w
            · simp [hw_eq, hw_gt] at hr_le
            · rw [min_eq_left (le_of_not_gt hw_gt)] at hm_eq
              linarith
    exact hfalse0 (hrows 0)
  · have hrank_x : miRank ![rows 0 c.head, rows 1 c.head] = 0 := by simp [miRank_eq, heq01]
    have hne_both : ∀ z ∈ c.neVars, rows 0 c.head = rows 0 z ∧ rows 1 c.head = rows 1 z := by
      intro z hz
      obtain ⟨hm_eq, hr_eq⟩ := hmin_rank_eq z hz
      rw [hrank_x] at hr_eq
      rw [← heq01, min_self] at hm_eq
      rw [miRank_eq] at hr_eq
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hr_eq
      by_cases hz_eq : rows 0 z = rows 1 z
      · rw [hz_eq, min_self] at hm_eq
        exact ⟨hm_eq.trans hz_eq.symm, heq01.symm.trans hm_eq⟩
      · by_cases hz_gt : rows 1 z < rows 0 z <;> simp [hz_eq, hz_gt] at hr_eq
    have hgt_both : ∀ w ∈ c.gtVars, rows 0 c.head ≤ rows 0 w ∧ rows 1 c.head ≤ rows 1 w := by
      intro w hw
      have hle_mi := (opMi_le_iff _ _).mp (hgt_not w hw)
      rw [miPreorder_iff] at hle_mi
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle_mi
      rw [← heq01, min_self] at hle_mi
      have hmin_le : rows 0 c.head ≤ min (rows 0 w) (rows 1 w) := by
        rcases hle_mi with hlt | ⟨heq, _⟩ <;> linarith
      exact ⟨hmin_le.trans (min_le_left _ _), heq01 ▸ hmin_le.trans (min_le_right _ _)⟩
    cases hg : c.geVar with
    | none =>
      have hfalse0 : ¬c.Eval (rows 0) := by
        rintro (⟨y, hy, _⟩ | ⟨z, hz, hne⟩ | ⟨w, hw, hlt⟩)
        · rw [hg] at hy; exact Option.not_mem_none y hy
        · exact hne (hne_both z hz).1
        · linarith [(hgt_both w hw).1]
      exact hfalse0 (hrows 0)
    | some y =>
      have hlt_y := (opMi_lt_iff _ _).mp (hge_not y (by simp [hg]))
      have hlt_y1 := hlt_y.1
      rw [miPreorder_iff] at hlt_y1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hlt_y1
      have hor_y : rows 0 c.head < rows 0 y ∨ rows 1 c.head < rows 1 y := by
        rcases hlt_y1 with hmin | ⟨hm_eq, _⟩
        · rw [← heq01, min_self] at hmin
          exact Or.inl (hmin.trans_le (min_le_left _ _))
        · by_cases hy_eq : rows 0 y = rows 1 y
          · exfalso
            refine hlt_y.2 (Or.inr ⟨?_, ?_⟩)
            · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
              exact hm_eq.symm
            · rw [hrank_x]; simp [miRank_eq, hy_eq]
          · rw [← heq01, min_self] at hm_eq
            rcases lt_or_gt_of_ne hy_eq with hlt_y01 | hgt_y01
            · rw [min_eq_left hlt_y01.le] at hm_eq
              exact Or.inr (heq01 ▸ hm_eq.trans_lt hlt_y01)
            · rw [min_eq_right hgt_y01.le] at hm_eq
              exact Or.inl (hm_eq.trans_lt hgt_y01)
      rcases hor_y with hy0 | hy1
      · refine (show ¬c.Eval (rows 0) from ?_) (hrows 0)
        rintro (⟨y', hy', hle⟩ | ⟨z, hz, hne⟩ | ⟨w, hw, hlt⟩)
        · rw [hg] at hy'; cases Option.some.inj (Option.mem_def.mp hy'); linarith
        · exact hne (hne_both z hz).1
        · linarith [(hgt_both w hw).1]
      · refine (show ¬c.Eval (rows 1) from ?_) (hrows 1)
        rintro (⟨y', hy', hle⟩ | ⟨z, hz, hne⟩ | ⟨w, hw, hlt⟩)
        · rw [hg] at hy'; cases Option.some.inj (Option.mem_def.mp hy'); linarith
        · exact hne (hne_both z hz).2
        · linarith [(hgt_both w hw).2]
  · have hrank_x : miRank ![rows 0 c.head, rows 1 c.head] = 1 := by
      simp [miRank_eq, hgt01.ne', hgt01]
    have hfalse1 : ¬c.Eval (rows 1) := by
      rintro (⟨y, hy, hle⟩ | ⟨z, hz, hne⟩ | ⟨w, hw, hlt⟩)
      · have hlt_mi := (opMi_lt_iff _ _).mp (hge_not y hy)
        have hlt1 := hlt_mi.1
        rw [miPreorder_iff] at hlt1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hlt1
        rcases hlt1 with hmin | ⟨hm_eq, hr_le⟩
        · rw [min_eq_right hgt01.le] at hmin
          linarith [min_le_right (rows 0 y) (rows 1 y)]
        · rw [hrank_x] at hr_le
          have hr_gt : 1 < miRank ![rows 0 y, rows 1 y] := by
            refine lt_of_le_of_ne hr_le fun hr1 => ?_
            refine hlt_mi.2 (Or.inr ⟨?_, by rw [hrank_x, ← hr1]⟩)
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            exact hm_eq.symm
          rw [miRank_eq] at hr_gt
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hr_gt
          by_cases hy_eq : rows 0 y = rows 1 y
          · simp [hy_eq] at hr_gt
          · by_cases hy_gt : rows 1 y < rows 0 y
            · simp [hy_eq, hy_gt] at hr_gt
            · have hlt_y : rows 0 y < rows 1 y := lt_of_le_of_ne (le_of_not_gt hy_gt) hy_eq
              rw [min_eq_right hgt01.le, min_eq_left hlt_y.le] at hm_eq
              linarith
      · obtain ⟨hm_eq, hr_eq⟩ := hmin_rank_eq z hz
        rw [hrank_x] at hr_eq
        rw [min_eq_right hgt01.le] at hm_eq
        rw [miRank_eq] at hr_eq
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hr_eq
        by_cases hz_eq : rows 0 z = rows 1 z
        · simp [hz_eq] at hr_eq
        · by_cases hz_gt : rows 1 z < rows 0 z
          · rw [min_eq_right hz_gt.le] at hm_eq
            exact hne hm_eq
          · simp [hz_eq, hz_gt] at hr_eq
      · have hle_mi := (opMi_le_iff _ _).mp (hgt_not w hw)
        rw [miPreorder_iff] at hle_mi
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle_mi
        rw [min_eq_right hgt01.le] at hle_mi
        rcases hle_mi with hmin | ⟨hm_eq, _⟩ <;> linarith [min_le_right (rows 0 w) (rows 1 w)]
    exact hfalse1 (hrows 1)

private structure GenMiClause (n : ℕ) where
  head : Fin n
  geVars : List (Fin n)
  neVars : List (Fin n)
  gtVars : List (Fin n)

private def GenMiClause.Eval {n : ℕ} (c : GenMiClause n) (a : Fin n → ℚ) : Prop :=
  (∃ y ∈ c.geVars, a y ≤ a c.head) ∨
    (∃ z ∈ c.neVars, a c.head ≠ a z) ∨
    (∃ w ∈ c.gtVars, a w < a c.head)

/-- **Syntactic Normal Form for `opMi`.** For $n \ge 1$, a relation `R : Set (Fin n → ℚ)` is a
temporal relation preserved by `opMi` if and only if `R` is the solution set of a finite
conjunction of `MiClause`s. -/
theorem isPolymorphism_opMi_iff_miClauses {n : ℕ} [NeZero n] (R : Set (Fin n → ℚ)) :
    (IsTemporalRelation R ∧ IsPolymorphism opMi R) ↔
      ∃ cs : List (MiClause n), R = {a | ∀ c ∈ cs, c.Eval a} := by
  classical
  constructor
  · rintro ⟨hR_temp, hR_mi⟩
    have hR_pp : IsPolymorphism opPp R :=
      hR_temp.isPolymorphism_of_mem_localClosure hR_mi opPp_mem_localClosure_opMi
    obtain ⟨ppCs, hppCs⟩ := (isPolymorphism_opPp_iff_ppClauses R).mp ⟨hR_temp, hR_pp⟩
    have hreduce : ∀ c : GenMiClause n, c.geVars.Nodup → (∀ t ∈ R, c.Eval t) →
        ∃ m : MiClause n, (∀ t ∈ R, m.Eval t) ∧ (∀ a, m.Eval a → c.Eval a) := by
      intro c
      suffices hrec : ∀ (k : ℕ) (c : GenMiClause n), c.geVars.length ≤ k →
          c.geVars.Nodup → (∀ t ∈ R, c.Eval t) →
          ∃ m : MiClause n, (∀ t ∈ R, m.Eval t) ∧ (∀ a, m.Eval a → c.Eval a) from
        fun hnd hv => hrec c.geVars.length c le_rfl hnd hv
      intro k
      induction k with
      | zero =>
        intro c hk _ hv
        have hemp : c.geVars = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hk)
        refine ⟨⟨c.head, none, c.neVars, c.gtVars⟩, ?_, ?_⟩
        · intro t ht; have h := hv t ht; simpa [GenMiClause.Eval, MiClause.Eval, hemp] using h
        · intro a ha; simpa [GenMiClause.Eval, MiClause.Eval, hemp] using ha
      | succ k ih =>
        intro c hk hnd hv
        by_cases hle1 : c.geVars.length ≤ 1
        · cases hge : c.geVars with
          | nil =>
            refine ⟨⟨c.head, none, c.neVars, c.gtVars⟩, ?_, ?_⟩
            · intro t ht; have := hv t ht; simpa [GenMiClause.Eval, MiClause.Eval, hge] using this
            · intro a ha; simpa [GenMiClause.Eval, MiClause.Eval, hge] using ha
          | cons y ys =>
            rw [hge] at hle1
            have hys : ys = [] := List.eq_nil_of_length_eq_zero (by simpa using hle1)
            subst hys
            refine ⟨⟨c.head, some y, c.neVars, c.gtVars⟩, ?_, ?_⟩
            · intro t ht; have := hv t ht; simpa [GenMiClause.Eval, MiClause.Eval, hge] using this
            · intro a ha; simpa [GenMiClause.Eval, MiClause.Eval, hge] using ha
        · by_cases htight : ∃ y ∈ c.geVars, ∀ t ∈ R,
              (GenMiClause.mk c.head (c.geVars.erase y) c.neVars (y :: c.gtVars)).Eval t
          · obtain ⟨y, hy, hvalid'⟩ := htight
            let c' : GenMiClause n := ⟨c.head, c.geVars.erase y, c.neVars, y :: c.gtVars⟩
            have hlen' : c'.geVars.length ≤ k := by
              dsimp [c']
              rw [List.length_erase_of_mem hy]
              have : 0 < c.geVars.length := List.length_pos_of_mem hy
              omega
            obtain ⟨m, hm_R, hm_imp⟩ := ih c' hlen' (hnd.erase y) hvalid'
            refine ⟨m, hm_R, fun a ha => ?_⟩
            rcases hm_imp a ha with ⟨y', hy', hle⟩ | ⟨z, hz, hne⟩ | ⟨w, hw, hlt⟩
            · exact Or.inl ⟨y', List.mem_of_mem_erase hy', hle⟩
            · exact Or.inr (Or.inl ⟨z, hz, hne⟩)
            · rcases List.mem_cons.mp hw with rfl | hw'
              · exact Or.inl ⟨w, hy, hlt.le⟩
              · exact Or.inr (Or.inr ⟨w, hw', hlt⟩)
          · exfalso
            obtain ⟨y₁, y₂, ys_rest, hge_eq⟩ : ∃ y₁ y₂ ys_rest, c.geVars = y₁ :: y₂ :: ys_rest := by
              rcases h1 : c.geVars with _ | ⟨y₁, _ | ⟨y₂, ys_rest⟩⟩
              · rw [h1] at hle1; simp at hle1
              · rw [h1] at hle1; simp at hle1
              · exact ⟨y₁, y₂, ys_rest, rfl⟩
            have hy₁ : y₁ ∈ c.geVars := by rw [hge_eq]; simp
            have hy₂ : y₂ ∈ c.geVars := by rw [hge_eq]; simp
            have hy₁₂ : y₁ ≠ y₂ := by
              rw [hge_eq] at hnd
              exact (List.nodup_cons.mp hnd).1 ∘ fun h => h ▸ List.mem_cons_self
            obtain ⟨t₁, ht₁R, hnt₁⟩ := exists_of_not_forall_mem
              (fun h => htight ⟨y₁, hy₁, h⟩)
            obtain ⟨t₂, ht₂R, hnt₂⟩ := exists_of_not_forall_mem
              (fun h => htight ⟨y₂, hy₂, h⟩)
            have ht₁_props : t₁ c.head = t₁ y₁ ∧
                (∀ y' ∈ c.geVars, y' ≠ y₁ → t₁ c.head < t₁ y') ∧
                (∀ z ∈ c.neVars, t₁ c.head = t₁ z) ∧
                (∀ w ∈ c.gtVars, t₁ c.head ≤ t₁ w) := by
              have hc1 := hv t₁ ht₁R
              have hy_oth : ∀ y' ∈ c.geVars, y' ≠ y₁ → t₁ c.head < t₁ y' := fun y' hy' hne =>
                lt_of_not_ge fun hle => hnt₁ (Or.inl ⟨y',
                  (hnd.mem_erase_iff).mpr ⟨hne, hy'⟩, hle⟩)
              have hne_all : ∀ z ∈ c.neVars, t₁ c.head = t₁ z := fun z hz =>
                not_ne_iff.mp fun hne => hnt₁ (Or.inr (Or.inl ⟨z, hz, hne⟩))
              have hgt_all : ∀ w ∈ c.gtVars, t₁ c.head ≤ t₁ w := fun w hw =>
                le_of_not_gt fun hlt => hnt₁ (Or.inr (Or.inr ⟨w, List.mem_cons_of_mem y₁ hw, hlt⟩))
              have hy₁_ge : t₁ c.head ≤ t₁ y₁ :=
                le_of_not_gt fun hlt => hnt₁ (Or.inr (Or.inr ⟨y₁, List.mem_cons_self, hlt⟩))
              have hy₁_le : t₁ y₁ ≤ t₁ c.head := by
                rcases hc1 with ⟨y', hy', hle⟩ | ⟨z, hz, hne⟩ | ⟨w, hw, hlt⟩
                · by_cases heq : y' = y₁
                  · exact heq ▸ hle
                  · linarith [hy_oth y' hy' heq]
                · exact False.elim (hne (hne_all z hz))
                · linarith [hgt_all w hw]
              exact ⟨le_antisymm hy₁_ge hy₁_le, hy_oth, hne_all, hgt_all⟩
            have ht₂_props : t₂ c.head = t₂ y₂ ∧
                (∀ y' ∈ c.geVars, y' ≠ y₂ → t₂ c.head < t₂ y') ∧
                (∀ z ∈ c.neVars, t₂ c.head = t₂ z) ∧
                (∀ w ∈ c.gtVars, t₂ c.head ≤ t₂ w) := by
              have hc2 := hv t₂ ht₂R
              have hy_oth : ∀ y' ∈ c.geVars, y' ≠ y₂ → t₂ c.head < t₂ y' := fun y' hy' hne =>
                lt_of_not_ge fun hle => hnt₂ (Or.inl ⟨y',
                  (hnd.mem_erase_iff).mpr ⟨hne, hy'⟩, hle⟩)
              have hne_all : ∀ z ∈ c.neVars, t₂ c.head = t₂ z := fun z hz =>
                not_ne_iff.mp fun hne => hnt₂ (Or.inr (Or.inl ⟨z, hz, hne⟩))
              have hgt_all : ∀ w ∈ c.gtVars, t₂ c.head ≤ t₂ w := fun w hw =>
                le_of_not_gt fun hlt => hnt₂ (Or.inr (Or.inr ⟨w, List.mem_cons_of_mem y₂ hw, hlt⟩))
              have hy₂_ge : t₂ c.head ≤ t₂ y₂ :=
                le_of_not_gt fun hlt => hnt₂ (Or.inr (Or.inr ⟨y₂, List.mem_cons_self, hlt⟩))
              have hy₂_le : t₂ y₂ ≤ t₂ c.head := by
                rcases hc2 with ⟨y', hy', hle⟩ | ⟨z, hz, hne⟩ | ⟨w, hw, hlt⟩
                · by_cases heq : y' = y₂
                  · exact heq ▸ hle
                  · linarith [hy_oth y' hy' heq]
                · exact False.elim (hne (hne_all z hz))
                · linarith [hgt_all w hw]
              exact ⟨le_antisymm hy₂_ge hy₂_le, hy_oth, hne_all, hgt_all⟩
            let α₁ : ℚ ≃o ℚ := OrderIso.addRight (-t₁ c.head)
            let α₂ : ℚ ≃o ℚ := OrderIso.addRight (-t₂ c.head)
            have hs₁R : α₁ ∘ t₁ ∈ R := hR_temp.map_orderIso α₁ ht₁R
            have hs₂R : α₂ ∘ t₂ ∈ R := hR_temp.map_orderIso α₂ ht₂R
            let comb : Fin n → ℚ := fun i => opMi ![α₁ (t₁ i), α₂ (t₂ i)]
            have hcombR : comb ∈ R := by
              convert hR_mi ![α₁ ∘ t₁, α₂ ∘ t₂]
                (fun b => by fin_cases b <;> [exact hs₁R; exact hs₂R]) using 1
              ext i; exact congrArg opMi (fin2_fun_eq_vec ![α₁ ∘ t₁, α₂ ∘ t₂] i).symm
            have hcomb_head : comb c.head = opMi ![0, 0] := by
              dsimp [comb]; congr 1; ext b; fin_cases b <;> simp [α₁, α₂]
            have hcomb_false : ¬c.Eval comb := by
              rintro (⟨y', hy', hle⟩ | ⟨z, hz, hne⟩ | ⟨w, hw, hlt⟩)
              · have hlt_comb : comb c.head < comb y' := by
                  rw [hcomb_head]
                  dsimp [comb]
                  rw [opMi_lt_iff]
                  simp only [miPreorder_iff]
                  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, min_self]
                  by_cases hy'₁ : y' = y₁
                  · subst hy'₁
                    have h1 : α₁ (t₁ y') = 0 := by
                      change t₁ y' + (-t₁ c.head) = 0; linarith [ht₁_props.1]
                    have h2 : 0 < α₂ (t₂ y') := by
                      change 0 < t₂ y' + (-t₂ c.head); linarith [ht₂_props.2.1 y' hy' hy₁₂]
                    rw [h1]
                    refine ⟨Or.inr ⟨by simp [min_eq_left h2.le], by simp [miRank_eq]⟩, ?_⟩
                    rintro (hlt0 | ⟨_, hr_le⟩)
                    · simp [min_eq_left h2.le] at hlt0
                    · simp [miRank_eq, h2.ne, h2.not_gt] at hr_le
                  · by_cases hy'₂ : y' = y₂
                    · subst hy'₂
                      have h1 : 0 < α₁ (t₁ y') := by
                        change 0 < t₁ y' + (-t₁ c.head)
                        linarith [ht₁_props.2.1 y' hy' hy₁₂.symm]
                      have h2 : α₂ (t₂ y') = 0 := by
                        change t₂ y' + (-t₂ c.head) = 0; linarith [ht₂_props.1]
                      rw [h2]
                      refine ⟨Or.inr ⟨by simp [min_eq_right h1.le], by simp [miRank_eq]⟩, ?_⟩
                      rintro (hlt0 | ⟨_, hr_le⟩)
                      · simp [min_eq_right h1.le] at hlt0
                      · simp [miRank_eq, h1.ne', h1] at hr_le
                    · have h1 : 0 < α₁ (t₁ y') := by
                        change 0 < t₁ y' + (-t₁ c.head); linarith [ht₁_props.2.1 y' hy' hy'₁]
                      have h2 : 0 < α₂ (t₂ y') := by
                        change 0 < t₂ y' + (-t₂ c.head); linarith [ht₂_props.2.1 y' hy' hy'₂]
                      have hm_pos : 0 < min (α₁ (t₁ y')) (α₂ (t₂ y')) := lt_min h1 h2
                      exact ⟨Or.inl hm_pos, by rintro (hlt0 | ⟨heq0, _⟩) <;> linarith⟩
                linarith
              · apply hne
                rw [hcomb_head]
                dsimp [comb]
                have hz1 : α₁ (t₁ z) = 0 := by
                  change t₁ z + (-t₁ c.head) = 0; linarith [ht₁_props.2.2.1 z hz]
                have hz2 : α₂ (t₂ z) = 0 := by
                  change t₂ z + (-t₂ c.head) = 0; linarith [ht₂_props.2.2.1 z hz]
                rw [hz1, hz2]
              · have hle_comb : comb c.head ≤ comb w := by
                  rw [hcomb_head]
                  dsimp [comb]
                  rw [opMi_le_iff]
                  rw [miPreorder_iff]
                  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, min_self]
                  have h1 : 0 ≤ α₁ (t₁ w) := by
                    change 0 ≤ t₁ w + (-t₁ c.head); linarith [ht₁_props.2.2.2 w hw]
                  have h2 : 0 ≤ α₂ (t₂ w) := by
                    change 0 ≤ t₂ w + (-t₂ c.head); linarith [ht₂_props.2.2.2 w hw]
                  have hmin0 : 0 ≤ min (α₁ (t₁ w)) (α₂ (t₂ w)) := le_min h1 h2
                  rcases eq_or_lt_of_le hmin0 with heq0 | hpos0
                  · exact Or.inr ⟨heq0, by simp [miRank_eq]⟩
                  · exact Or.inl hpos0
                linarith
            exact hcomb_false (hv comb hcombR)
    let toGen (c : PpClause n) : GenMiClause n := ⟨c.head, c.geVars.dedup, c.neVars, []⟩
    have hgen_valid : ∀ idx : Fin ppCs.length, ∀ t ∈ R, (toGen (ppCs.get idx)).Eval t := by
      intro idx t ht
      have htc : (ppCs.get idx).Eval t := by rw [hppCs] at ht; exact ht _ (List.get_mem ppCs idx)
      rcases htc with ⟨y, hy, hle⟩ | ⟨z, hz, hne⟩
      · exact Or.inl ⟨y, List.mem_dedup.mpr hy, hle⟩
      · exact Or.inr (Or.inl ⟨z, hz, hne⟩)
    choose miOf hmi_R hmi_imp using fun idx : Fin ppCs.length =>
      hreduce (toGen (ppCs.get idx)) (List.nodup_dedup _) (hgen_valid idx)
    let miCs : List (MiClause n) := (List.finRange ppCs.length).map miOf
    refine ⟨miCs, Set.Subset.antisymm ?_ ?_⟩
    · intro t ht m hm
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hm
      exact hmi_R idx t ht
    · intro a ha
      rw [hppCs]
      intro c hc
      obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hc
      have hm : (miOf idx).Eval a :=
        ha _ (List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩)
      rcases hmi_imp idx a hm with ⟨y, hy, hle⟩ | ⟨z, hz, hne⟩ | ⟨_, hw, _⟩
      · exact Or.inl ⟨y, List.mem_dedup.mp hy, hle⟩
      · exact Or.inr ⟨z, hz, hne⟩
      · exact nomatch hw
  · rintro ⟨cs, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [isTemporalRelation_iff_orderInvariant]
      intro a b hab ha c hc
      exact ((isTemporalRelation_iff_orderInvariant _).mp c.isTemporalRelation) hab (ha c hc)
    · intro rows hrows c hc
      exact c.isPolymorphism_opMi rows (fun j => hrows j c hc)

example : ∃ cs : List (MinClause 3), relJ = {a | ∀ c ∈ cs, c.Eval a} := by
  refine ⟨[⟨0, [1], [2]⟩, ⟨1, [0], [2]⟩], ?_⟩
  rw [relJ_eq_clauses]
  ext a
  simp [MinClause.Eval]

end SNFMi

end PaperLib.Temporal
