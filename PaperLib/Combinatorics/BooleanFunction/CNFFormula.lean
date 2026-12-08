module

public import PaperLib.Combinatorics.BooleanFunction.Literal
public import PaperLib.Combinatorics.BooleanFunction.Sensitivity
public import PaperLib.Combinatorics.SetFamily.Trace
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Data.Nat.Choose.Sum

/-!
# Boolean CSPs, $k$-CNF Formulas, and Distributive Clause Padding

This module develops conjunction-closed Boolean function classes, general Boolean Constraint
Satisfaction Problems ($\mathcal{D}$-CSPs), $k$-CNF and monotone $k$-CNF classes, and distributive
clause padding over arbitrary domains and the $d$-dimensional Boolean hypercube
$\Omega_d = (\mathrm{Fin}\,d \to \mathrm{Bool})$:

1. **Finite conjunctions, disjunctions, conjunction-closed classes, and $\mathcal{D}$-CSPs**:
   `BooleanFunction.boolConj` ($\bigwedge F$), `BooleanFunction.boolDisj` ($\bigvee F$),
   `BooleanFunction.IsConjClosed`, `BooleanFunction.cspClass`, Galois reconstruction via
   `BooleanFunction.satisfiedConstraints`, and the strict chain length bound $r \le |D|$.
2. **Disjunctive clauses, simple $k$-clauses, Sauer--Shelah prefix sums, and clause padding**:
   coordinate variables (`BooleanFunction.posBoolVar`, `BooleanFunction.negBoolVar`), disjunctive
   and monotone clauses (`BooleanFunction.evalClause`, `BooleanFunction.evalMonotoneClause`) with De
   Morgan bridges to `BooleanFunction.Term.eval`, simple $k$-clauses
   (`BooleanFunction.mkSimpleClause`, `BooleanFunction.simpleKClauses`) of cardinality
   $2^k \binom{d}{k}$, the Sauer--Shelah prefix sum `BooleanFunction.sauerBound` and monotone
   clauses `BooleanFunction.monotoneAtMostKClauses` (reusing `Finset.powersetCardLe`), distributive
   clause padding, and strict chain bounds for `BooleanFunction.kCNFClass` and
   `BooleanFunction.monotoneKCNFClass`.

## Main declarations

- `BooleanFunction.boolConj`, `BooleanFunction.boolDisj`, `BooleanFunction.IsConjClosed`,
  `BooleanFunction.cspClass`, `BooleanFunction.satisfiedConstraints`,
  `BooleanFunction.strictChain_length_le_card_of_mem_cspClass`: finite conjunctions/disjunctions,
  conjunction-closed classes, $\mathcal{D}$-CSP Galois reconstruction, and chain bound $r \le |D|$.
- `BooleanFunction.posBoolVar`, `BooleanFunction.negBoolVar`, `BooleanFunction.evalClause`,
  `BooleanFunction.term_eval_image_negate`, `BooleanFunction.evalClause_image_negate`,
  `BooleanFunction.evalMonotoneClause`: clauses and De Morgan bridges to
  `BooleanFunction.Term.eval`.
- `BooleanFunction.mkSimpleClause`, `BooleanFunction.simpleKClauses`,
  `BooleanFunction.card_simpleKClauses`, `BooleanFunction.sauerBound`,
  `BooleanFunction.monotoneAtMostKClauses`, `BooleanFunction.card_monotoneAtMostKClauses`: simple
  $k$-clauses, Sauer--Shelah binomial prefix sums, and bounded-width monotone clauses.
- `BooleanFunction.kCNFClass`, `BooleanFunction.monotoneKCNFClass`,
  `BooleanFunction.evalClause_mkSimpleClause_eq_boolConj_padding`,
  `BooleanFunction.kCNFClass_eq_cspClass_simpleKClauses`,
  `BooleanFunction.strictChain_length_le_of_mem_kCNFClass`,
  `BooleanFunction.strictChain_length_le_sauerBound_of_mem_monotoneKCNFClass`,
  `BooleanFunction.strictChain_length_le_exp_mul_div_pow_of_mem_monotoneKCNFClass`: $k$-CNF and
  monotone $k$-CNF classes, distributive clause padding, and strict chain length bounds.
-/

@[expose] public section

namespace BooleanFunction

/-! ### Finite Conjunctions, Disjunctions, Conjunction-Closed Classes, and Boolean CSPs -/

section BooleanCSPs

variable {Ω : Type*}

/-- The finite conjunction $\bigwedge_{f \in F} f$ of a finset $F$ of Boolean functions on $\Omega$,
evaluating to `true` at $x \in \Omega$ if and only if $f(x) = \mathrm{true}$ for all $f \in F$. -/
noncomputable def boolConj (F : Finset (Ω → Bool)) (x : Ω) : Bool :=
  decide (∀ f ∈ F, f x = true)

/-- Definitional unfolding of `BooleanFunction.boolConj` as a function on $\Omega$. -/
lemma boolConj_def (F : Finset (Ω → Bool)) :
    boolConj F = fun x ↦ decide (∀ f ∈ F, f x = true) := rfl

/-- Pointwise evaluation of `BooleanFunction.boolConj` at $x \in \Omega$. -/
lemma boolConj_apply (F : Finset (Ω → Bool)) (x : Ω) :
    boolConj F x = decide (∀ f ∈ F, f x = true) := rfl

/-- `BooleanFunction.boolConj` on $F$ evaluates to `true` at $x$ iff every $f \in F$ does. -/
@[simp, grind =]
lemma boolConj_eq_true_iff {F : Finset (Ω → Bool)} {x : Ω} :
    boolConj F x = true ↔ ∀ f ∈ F, f x = true := decide_eq_true_iff

/-- `BooleanFunction.boolConj` on $F$ evaluates to `false` at $x$ iff some $f \in F$ does. -/
@[simp, grind =]
lemma boolConj_eq_false_iff {F : Finset (Ω → Bool)} {x : Ω} :
    boolConj F x = false ↔ ∃ f ∈ F, f x = false := by simp [boolConj_apply]

/-- The conjunction of the empty family of Boolean functions is the constant `true` function. -/
@[simp]
lemma boolConj_empty : boolConj (∅ : Finset (Ω → Bool)) = fun _ ↦ true := by
  ext x; simp [boolConj_apply]

/-- The conjunction of a singleton $\{f\}$ via `BooleanFunction.boolConj` equals $f$. -/
@[simp]
lemma boolConj_singleton (f : Ω → Bool) : boolConj ({f} : Finset (Ω → Bool)) = f := by
  ext x; exact Bool.eq_iff_iff.mpr (by simp)

/-- The conjunction over a union $F_1 \cup F_2$ is the pointwise Boolean conjunction of
`BooleanFunction.boolConj` on $F_1$ and $F_2$. -/
lemma boolConj_union [DecidableEq (Ω → Bool)] (F₁ F₂ : Finset (Ω → Bool)) :
    boolConj (F₁ ∪ F₂) = fun x ↦ boolConj F₁ x && boolConj F₂ x := by
  ext x; exact Bool.eq_iff_iff.mpr (by simp [or_imp, forall_and])

/-- The true-set `BooleanFunction.trueSet` of `BooleanFunction.boolConj` on $F$ equals
$\bigcap_{f \in F} T(f)$. -/
lemma trueSet_boolConj (F : Finset (Ω → Bool)) :
    trueSet (boolConj F) = ⋂ f ∈ F, trueSet f := by ext x; simp

/-- `BooleanFunction.boolConj` is antitone in the constraint family: if $F_1 \subseteq F_2$, then
$\bigwedge F_2 \le \bigwedge F_1$. -/
lemma boolConj_anti {F₁ F₂ : Finset (Ω → Bool)} (h : F₁ ⊆ F₂) :
    boolConj F₂ ≤ boolConj F₁ := by
  rw [le_iff_trueSet_subset]
  intro x hx
  rw [mem_trueSet_iff, boolConj_eq_true_iff] at hx ⊢
  exact fun f hf ↦ hx f (h hf)

/-- Every function $f \in F$ pointwise dominates `BooleanFunction.boolConj` on $F$. -/
lemma boolConj_le_of_mem {F : Finset (Ω → Bool)} {f : Ω → Bool} (hf : f ∈ F) :
    boolConj F ≤ f := by
  rw [le_iff_trueSet_subset]
  intro x hx
  rw [mem_trueSet_iff, boolConj_eq_true_iff] at hx
  exact mem_trueSet_iff.mpr (hx f hf)

/-- A Boolean function $g$ is bounded above by `BooleanFunction.boolConj` on $F$ if and only if
$g \le f$ for every $f \in F$. -/
lemma le_boolConj_iff {F : Finset (Ω → Bool)} {g : Ω → Bool} :
    g ≤ boolConj F ↔ ∀ f ∈ F, g ≤ f := by
  simp only [le_iff_trueSet_subset, Set.subset_def, mem_trueSet_iff, boolConj_eq_true_iff]
  exact ⟨fun h f hf x hx ↦ h x hx f hf, fun h x hx f hf ↦ h f hf x hx⟩

/-- The finite disjunction $\bigvee_{f \in F} f$ of a finset $F$ of Boolean functions on $\Omega$,
evaluating to `true` at $x \in \Omega$ if and only if $f(x) = \mathrm{true}$ for some $f \in F$. -/
noncomputable def boolDisj (F : Finset (Ω → Bool)) (x : Ω) : Bool :=
  decide (∃ f ∈ F, f x = true)

/-- Definitional unfolding of `BooleanFunction.boolDisj` as a function on $\Omega$. -/
lemma boolDisj_def (F : Finset (Ω → Bool)) :
    boolDisj F = fun x ↦ decide (∃ f ∈ F, f x = true) := rfl

/-- Pointwise evaluation of `BooleanFunction.boolDisj` at $x \in \Omega$. -/
lemma boolDisj_apply (F : Finset (Ω → Bool)) (x : Ω) :
    boolDisj F x = decide (∃ f ∈ F, f x = true) := rfl

/-- `BooleanFunction.boolDisj` on $F$ evaluates to `true` at $x$ iff some $f \in F$ does. -/
@[simp, grind =]
lemma boolDisj_eq_true_iff {F : Finset (Ω → Bool)} {x : Ω} :
    boolDisj F x = true ↔ ∃ f ∈ F, f x = true := decide_eq_true_iff

/-- `BooleanFunction.boolDisj` on $F$ evaluates to `false` at $x$ iff every $f \in F$ does. -/
@[simp, grind =]
lemma boolDisj_eq_false_iff {F : Finset (Ω → Bool)} {x : Ω} :
    boolDisj F x = false ↔ ∀ f ∈ F, f x = false := by simp [boolDisj_apply]

/-- The disjunction of the empty family of Boolean functions is the constant `false` function. -/
@[simp]
lemma boolDisj_empty : boolDisj (∅ : Finset (Ω → Bool)) = fun _ ↦ false := by
  ext x; simp [boolDisj_apply]

/-- The disjunction of a singleton $\{f\}$ via `BooleanFunction.boolDisj` equals $f$. -/
@[simp]
lemma boolDisj_singleton (f : Ω → Bool) : boolDisj ({f} : Finset (Ω → Bool)) = f := by
  ext x; exact Bool.eq_iff_iff.mpr (by simp)

/-- The disjunction over a union $F_1 \cup F_2$ is the pointwise Boolean disjunction of
`BooleanFunction.boolDisj` on $F_1$ and $F_2$. -/
lemma boolDisj_union [DecidableEq (Ω → Bool)] (F₁ F₂ : Finset (Ω → Bool)) :
    boolDisj (F₁ ∪ F₂) = fun x ↦ boolDisj F₁ x || boolDisj F₂ x := by
  ext x; exact Bool.eq_iff_iff.mpr (by simp [or_and_right, exists_or])

/-- The true-set `BooleanFunction.trueSet` of `BooleanFunction.boolDisj` on $F$ equals
$\bigcup_{f \in F} T(f)$. -/
lemma trueSet_boolDisj (F : Finset (Ω → Bool)) :
    trueSet (boolDisj F) = ⋃ f ∈ F, trueSet f := by ext x; simp

/-- A class $\mathcal{C} \subseteq (\Omega \to \mathrm{Bool})$ is conjunction-closed if it contains
the constant `true` function and is closed under binary pointwise Boolean conjunction. -/
def IsConjClosed (C : Set (Ω → Bool)) : Prop :=
  (fun _ ↦ true) ∈ C ∧ ∀ f ∈ C, ∀ g ∈ C, (fun x ↦ f x && g x) ∈ C

/-- Definitional unfolding of `BooleanFunction.IsConjClosed`. -/
lemma isConjClosed_def (C : Set (Ω → Bool)) :
    IsConjClosed C =
      ((fun _ ↦ true) ∈ C ∧ ∀ f ∈ C, ∀ g ∈ C, (fun x ↦ f x && g x) ∈ C) :=
  rfl

/-- Logical characterization of `BooleanFunction.IsConjClosed`. -/
@[simp, grind =]
lemma isConjClosed_iff {C : Set (Ω → Bool)} :
    IsConjClosed C ↔
      (fun _ ↦ true) ∈ C ∧ ∀ f ∈ C, ∀ g ∈ C, (fun x ↦ f x && g x) ∈ C :=
  Iff.rfl

/-- Every conjunction-closed class $\mathcal{C}$ is closed under arbitrary finite conjunctions
`BooleanFunction.boolConj`. -/
lemma IsConjClosed.boolConj_mem {C : Set (Ω → Bool)} (hC : IsConjClosed C)
    {F : Finset (Ω → Bool)} (hF : (↑F : Set (Ω → Bool)) ⊆ C) :
    boolConj F ∈ C := by
  classical
  induction F using Finset.induction_on with
  | empty => rw [boolConj_empty]; exact hC.1
  | insert f s _ ih =>
    have hf : f ∈ C := hF (Finset.mem_coe.mpr (Finset.mem_insert_self f s))
    have hs : (↑s : Set (Ω → Bool)) ⊆ C :=
      fun g hg ↦ hF (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hg)))
    have h_eq : insert f s = {f} ∪ s := by ext; simp
    rw [h_eq, boolConj_union, boolConj_singleton]
    exact hC.2 f hf (boolConj s) (ih hs)

/-- The universal Boolean function class `Set.univ` is conjunction-closed. -/
theorem isConjClosed_univ : IsConjClosed (Set.univ : Set (Ω → Bool)) :=
  ⟨Set.mem_univ _, fun _ _ _ _ ↦ Set.mem_univ _⟩

/-- On a nonempty domain $\Omega$, the singleton class consisting of the constant `false` function
is not conjunction-closed. -/
theorem not_isConjClosed_singleton_false [Nonempty Ω] :
    ¬ IsConjClosed ({fun _ : Ω ↦ false} : Set (Ω → Bool)) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty Ω›
  exact Bool.noConfusion (congr_fun (Set.mem_singleton_iff.mp h.1) x)

/-- Non-vacuity witness: on any nontrivial domain $\Omega$, there exists a proper nonempty
conjunction-closed Boolean function class. -/
theorem exists_nontrivial_isConjClosed [Nontrivial Ω] :
    ∃ C : Set (Ω → Bool), C.Nonempty ∧ C ≠ Set.univ ∧ IsConjClosed C := by
  refine ⟨{fun _ : Ω ↦ true}, ⟨_, rfl⟩, fun h ↦ ?_, ⟨rfl, ?_⟩⟩
  · have hmem : (fun _ : Ω ↦ false) ∈ ({fun _ : Ω ↦ true} : Set (Ω → Bool)) :=
      h ▸ Set.mem_univ _
    obtain ⟨x, -⟩ := exists_pair_ne Ω
    exact Bool.noConfusion (congr_fun (Set.mem_singleton_iff.mp hmem) x)
  · rintro f rfl g rfl; rfl

/-- Non-tautology witness: on any nontrivial domain $\Omega$, there exists a nonempty Boolean
function class that is not conjunction-closed. -/
theorem exists_nonempty_not_isConjClosed [Nontrivial Ω] :
    ∃ C : Set (Ω → Bool), C.Nonempty ∧ ¬ IsConjClosed C :=
  ⟨{fun _ : Ω ↦ false}, ⟨_, rfl⟩, not_isConjClosed_singleton_false⟩

/-- Given a constraint dictionary $\mathcal{D} \subseteq (\Omega \to \mathrm{Bool})$, the
$\mathcal{D}$-CSP class `BooleanFunction.cspClass` is the set of all finite conjunctions
`BooleanFunction.boolConj` of finite subsets $F \subseteq \mathcal{D}$. -/
def cspClass (D : Set (Ω → Bool)) : Set (Ω → Bool) :=
  {g | ∃ F : Finset (Ω → Bool), (↑F : Set (Ω → Bool)) ⊆ D ∧ g = boolConj F}

/-- Definitional unfolding of `BooleanFunction.cspClass`. -/
lemma cspClass_def (D : Set (Ω → Bool)) :
    cspClass D =
      {g | ∃ F : Finset (Ω → Bool), (↑F : Set (Ω → Bool)) ⊆ D ∧ g = boolConj F} :=
  rfl

/-- Membership characterization for `BooleanFunction.cspClass`. -/
@[simp, grind =]
lemma mem_cspClass_iff {D : Set (Ω → Bool)} {g : Ω → Bool} :
    g ∈ cspClass D ↔
      ∃ F : Finset (Ω → Bool), (↑F : Set (Ω → Bool)) ⊆ D ∧ g = boolConj F :=
  Iff.rfl

/-- Every constraint in $\mathcal{D}$ belongs to `BooleanFunction.cspClass` on $\mathcal{D}$. -/
lemma subset_cspClass (D : Set (Ω → Bool)) : D ⊆ cspClass D := by
  intro f hf; refine ⟨{f}, ?_, (boolConj_singleton f).symm⟩; simp [hf]

/-- Monotonicity of `BooleanFunction.cspClass` in the constraint dictionary $\mathcal{D}$. -/
lemma cspClass_mono {D₁ D₂ : Set (Ω → Bool)} (h : D₁ ⊆ D₂) :
    cspClass D₁ ⊆ cspClass D₂ := by
  rintro g ⟨F, hF, rfl⟩; exact ⟨F, hF.trans h, rfl⟩

/-- For every constraint dictionary $\mathcal{D}$, `BooleanFunction.cspClass` on $\mathcal{D}$ is
conjunction-closed. -/
lemma isConjClosed_cspClass (D : Set (Ω → Bool)) : IsConjClosed (cspClass D) := by
  classical
  refine ⟨⟨∅, by simp, boolConj_empty.symm⟩, ?_⟩
  rintro f ⟨F₁, hF₁, rfl⟩ g ⟨F₂, hF₂, rfl⟩
  refine ⟨F₁ ∪ F₂, ?_, (boolConj_union F₁ F₂).symm⟩
  rw [Finset.coe_union]; exact Set.union_subset hF₁ hF₂

/-- Given a finite constraint dictionary $D : \mathrm{Finset}(\Omega \to \mathrm{Bool})$ and a
Boolean function $f : \Omega \to \mathrm{Bool}$, `BooleanFunction.satisfiedConstraints` is the
finset $S_D(f) := \{g \in D \mid f \le g\}$ of constraints in $D$ satisfied by $f$. -/
noncomputable def satisfiedConstraints (D : Finset (Ω → Bool)) (f : Ω → Bool) :
    Finset (Ω → Bool) := by
  classical exact D.filter (fun g ↦ f ≤ g)

/-- Filter characterization of `BooleanFunction.satisfiedConstraints` under a `DecidablePred`
instance on $g \mapsto f \le g$. -/
lemma satisfiedConstraints_def (D : Finset (Ω → Bool)) (f : Ω → Bool)
    [DecidablePred (fun g : Ω → Bool ↦ f ≤ g)] :
    satisfiedConstraints D f = D.filter (fun g ↦ f ≤ g) := by
  ext g; simp [satisfiedConstraints]

/-- A constraint $g$ belongs to `BooleanFunction.satisfiedConstraints` iff $g \in D$ and
$f \le g$. -/
@[simp, grind =]
lemma mem_satisfiedConstraints_iff {D : Finset (Ω → Bool)} {f g : Ω → Bool} :
    g ∈ satisfiedConstraints D f ↔ g ∈ D ∧ f ≤ g := by
  classical simp [satisfiedConstraints]

/-- For every $D$ and $f$, `BooleanFunction.satisfiedConstraints` is a subset of $D$. -/
lemma satisfiedConstraints_subset (D : Finset (Ω → Bool)) (f : Ω → Bool) :
    satisfiedConstraints D f ⊆ D :=
  fun _ hg ↦ (mem_satisfiedConstraints_iff.mp hg).1

/-- `BooleanFunction.satisfiedConstraints` is antitone in $f$: if $f_1 \le f_2$, then
$S_D(f_2) \subseteq S_D(f_1)$. -/
lemma satisfiedConstraints_anti {D : Finset (Ω → Bool)} {f₁ f₂ : Ω → Bool}
    (h : f₁ ≤ f₂) :
    satisfiedConstraints D f₂ ⊆ satisfiedConstraints D f₁ := by
  intro g hg
  rw [mem_satisfiedConstraints_iff] at hg ⊢
  exact ⟨hg.1, h.trans hg.2⟩

/-- Galois reconstruction for finite CSPs: every $f \in \mathrm{CSP}(\uparrow D)$ equals the
conjunction `BooleanFunction.boolConj` of its satisfied constraints $S_D(f)$. -/
lemma boolConj_satisfiedConstraints_eq {D : Finset (Ω → Bool)} {f : Ω → Bool}
    (hf : f ∈ cspClass (↑D : Set (Ω → Bool))) :
    boolConj (satisfiedConstraints D f) = f := by
  obtain ⟨F, hF, rfl⟩ := hf
  refine le_antisymm ?_ ?_
  · refine boolConj_anti fun g hg ↦ ?_
    rw [mem_satisfiedConstraints_iff]
    exact ⟨hF hg, boolConj_le_of_mem hg⟩
  · rw [le_boolConj_iff]
    exact fun _ hg ↦ (mem_satisfiedConstraints_iff.mp hg).2

/-- Strict reverse inclusion of satisfied constraints: if $f_1, f_2 \in \mathrm{CSP}(\uparrow D)$
satisfy $f_1 < f_2$, then $S_D(f_2) \subset S_D(f_1)$. -/
lemma satisfiedConstraints_ssubset_of_lt {D : Finset (Ω → Bool)} {f₁ f₂ : Ω → Bool}
    (hf₁ : f₁ ∈ cspClass (↑D : Set (Ω → Bool)))
    (hf₂ : f₂ ∈ cspClass (↑D : Set (Ω → Bool))) (hlt : f₁ < f₂) :
    satisfiedConstraints D f₂ ⊂ satisfiedConstraints D f₁ := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨satisfiedConstraints_anti hlt.le, fun heq ↦ hlt.ne ?_⟩
  rw [← boolConj_satisfiedConstraints_eq hf₁, ← boolConj_satisfiedConstraints_eq hf₂, heq]

/-- Strict cardinality decrease of satisfied constraints: if
$f_1, f_2 \in \mathrm{CSP}(\uparrow D)$ satisfy $f_1 < f_2$, then $|S_D(f_2)| < |S_D(f_1)|$. -/
lemma card_satisfiedConstraints_lt_of_lt {D : Finset (Ω → Bool)} {f₁ f₂ : Ω → Bool}
    (hf₁ : f₁ ∈ cspClass (↑D : Set (Ω → Bool)))
    (hf₂ : f₂ ∈ cspClass (↑D : Set (Ω → Bool))) (hlt : f₁ < f₂) :
    (satisfiedConstraints D f₂).card < (satisfiedConstraints D f₁).card :=
  Finset.card_lt_card (satisfiedConstraints_ssubset_of_lt hf₁ hf₂ hlt)

/-- Every strictly increasing chain $c_0 < c_1 < \dots < c_r$ in the finite CSP class
$\mathrm{CSP}(\uparrow D)$ has length $r \le |D|$. -/
theorem strictChain_length_le_card_of_mem_cspClass {D : Finset (Ω → Bool)} {r : ℕ}
    {c : Fin (r + 1) → (Ω → Bool)} (hc : StrictMono c)
    (hmem : ∀ i : Fin (r + 1), c i ∈ cspClass (↑D : Set (Ω → Bool))) :
    r ≤ D.card := by
  have hanti : StrictAnti (fun i : Fin (r + 1) ↦ (satisfiedConstraints D (c i)).card) :=
    fun i j hij ↦ card_satisfiedConstraints_lt_of_lt (hmem i) (hmem j) (hc hij)
  let f : Fin (r + 1) → Fin (D.card + 1) := fun i ↦
    ⟨(satisfiedConstraints D (c i)).card,
      Nat.lt_succ_of_le (Finset.card_le_card (satisfiedConstraints_subset D (c i)))⟩
  have hf : Function.Injective f := fun _ _ hij ↦ hanti.injective (congr_arg Fin.val hij)
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hcard
  omega

end BooleanCSPs

/-! ### Disjunctive Clauses, Simple $k$-Clauses, and Sauer--Shelah Prefix Sums -/

section ClausesAndCounting

variable {d k : ℕ}

/-- The $i$-th Boolean coordinate projection $x_i : (\mathrm{Fin}\,d \to \mathrm{Bool}) \to
\mathrm{Bool}$ sending $x \mapsto x_i$. -/
def posBoolVar (i : Fin d) (x : Fin d → Bool) : Bool := x i

/-- Definitional unfolding of `BooleanFunction.posBoolVar`. -/
lemma posBoolVar_def (i : Fin d) : posBoolVar i = fun x ↦ x i := rfl

/-- Evaluating `BooleanFunction.posBoolVar` at $(i, x)$ returns $x_i$. -/
@[simp, grind =]
lemma posBoolVar_apply (i : Fin d) (x : Fin d → Bool) : posBoolVar i x = x i := rfl

/-- The negated $i$-th Boolean coordinate variable $\bar{x}_i : (\mathrm{Fin}\,d \to \mathrm{Bool})
\to \mathrm{Bool}$ sending $x \mapsto \neg x_i$. -/
def negBoolVar (i : Fin d) (x : Fin d → Bool) : Bool := !(x i)

/-- Definitional unfolding of `BooleanFunction.negBoolVar`. -/
lemma negBoolVar_def (i : Fin d) : negBoolVar i = fun x ↦ !(x i) := rfl

/-- Evaluating `BooleanFunction.negBoolVar` at $(i, x)$ returns `!x i`. -/
@[simp, grind =]
lemma negBoolVar_apply (i : Fin d) (x : Fin d → Bool) : negBoolVar i x = !(x i) := rfl

/-- Evaluating the positive literal `(i, true)` via `BooleanFunction.Literal.eval` equals
`BooleanFunction.posBoolVar` at $i$. -/
lemma eval_literal_mk_true_eq_posBoolVar (i : Fin d) :
    (Literal.mk i true).eval = posBoolVar i := by
  ext x; simp

/-- Evaluating the negated literal `(i, false)` via `BooleanFunction.Literal.eval` equals
`BooleanFunction.negBoolVar` at $i$. -/
lemma eval_literal_mk_false_eq_negBoolVar (i : Fin d) :
    (Literal.mk i false).eval = negBoolVar i := by
  ext x; simp

/-- Evaluates a disjunctive clause $C : \mathrm{Finset}(\mathrm{Literal}\,d)$ at an assignment
$x : \mathrm{Fin}\,d \to \mathrm{Bool}$, returning `true` if and only if some literal $l \in C$
evaluates to `true` at $x$. -/
def evalClause (C : Finset (Literal d)) (x : Fin d → Bool) : Bool :=
  decide (∃ l ∈ C, l.eval x = true)

/-- Definitional unfolding of `BooleanFunction.evalClause`. -/
lemma evalClause_def (C : Finset (Literal d)) :
    evalClause C = fun x ↦ decide (∃ l ∈ C, l.eval x = true) := rfl

/-- Pointwise evaluation of `BooleanFunction.evalClause` at $x : \mathrm{Fin}\,d \to \mathrm{Bool}$.
-/
lemma evalClause_apply (C : Finset (Literal d)) (x : Fin d → Bool) :
    evalClause C x = decide (∃ l ∈ C, l.eval x = true) := rfl

/-- Evaluating a disjunctive clause $C$ coincides with applying `BooleanFunction.boolDisj` to the
image of $C$ under `BooleanFunction.Literal.eval`. -/
lemma evalClause_eq_boolDisj_image (C : Finset (Literal d)) :
    evalClause C = boolDisj (C.image Literal.eval) := by
  ext x; simp only [evalClause_apply, boolDisj_apply, Finset.mem_image, exists_exists_and_eq_and]

/-- A disjunctive clause $C$ evaluates to `true` at $x$ iff some literal $l \in C$ does. -/
@[simp, grind =]
lemma evalClause_eq_true_iff {C : Finset (Literal d)} {x : Fin d → Bool} :
    evalClause C x = true ↔ ∃ l ∈ C, l.eval x = true := decide_eq_true_iff

/-- A disjunctive clause $C$ evaluates to `false` at $x$ iff every literal $l \in C$ does. -/
@[simp, grind =]
lemma evalClause_eq_false_iff {C : Finset (Literal d)} {x : Fin d → Bool} :
    evalClause C x = false ↔ ∀ l ∈ C, l.eval x = false := by
  simp only [evalClause_apply, decide_eq_false_iff_not, not_exists, not_and, Bool.not_eq_true]

/-- The empty disjunctive clause evaluates to the constant `false` function. -/
@[simp]
lemma evalClause_empty : evalClause (∅ : Finset (Literal d)) = fun _ ↦ false := by
  ext x; simp [evalClause_apply]

/-- Inserting a literal $l$ into a clause $C$ disjunctively combines `l.eval x` with
`BooleanFunction.evalClause` on $C$. -/
lemma evalClause_insert (l : Literal d) (C : Finset (Literal d)) (x : Fin d → Bool) :
    evalClause (insert l C) x = (l.eval x || evalClause C x) :=
  Bool.eq_iff_iff.mpr (by simp)

/-- Taking the union of two clauses $C_1, C_2$ disjunctively combines their evaluations. -/
lemma evalClause_union (C₁ C₂ : Finset (Literal d)) (x : Fin d → Bool) :
    evalClause (C₁ ∪ C₂) x = (evalClause C₁ x || evalClause C₂ x) :=
  Bool.eq_iff_iff.mpr (by simp [or_and_right, exists_or])

/-- De Morgan bridge: evaluating the conjunctive term of negated literals via
`BooleanFunction.Term.eval` and `BooleanFunction.Literal.negate` negates
`BooleanFunction.evalClause`. -/
@[simp]
lemma term_eval_image_negate (C : Finset (Literal d)) (x : Fin d → Bool) :
    Term.eval (C.image Literal.negate) x = !evalClause C x := by
  apply Bool.eq_iff_iff.mpr
  simp only [Term.eval_eq_true_iff, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Literal.eval_negate, Bool.not_eq_true', evalClause_eq_false_iff]

/-- Dual De Morgan bridge: applying `BooleanFunction.evalClause` to negated literals via
`BooleanFunction.Literal.negate` negates `BooleanFunction.Term.eval`. -/
@[simp]
lemma evalClause_image_negate (T : Finset (Literal d)) (x : Fin d → Bool) :
    evalClause (T.image Literal.negate) x = !Term.eval T x := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalClause_eq_true_iff, Finset.mem_image, exists_exists_and_eq_and,
    Literal.eval_negate, Bool.not_eq_true', Term.eval_eq_false_iff]

/-- Evaluates a monotone disjunctive clause $M : \mathrm{Finset}(\mathrm{Fin}\,d)$ at
$x : \mathrm{Fin}\,d \to \mathrm{Bool}$, returning `true` if and only if $x_i = \mathrm{true}$ for
some $i \in M$. -/
def evalMonotoneClause (M : Finset (Fin d)) (x : Fin d → Bool) : Bool :=
  decide (∃ i ∈ M, x i = true)

/-- Definitional unfolding of `BooleanFunction.evalMonotoneClause`. -/
lemma evalMonotoneClause_def (M : Finset (Fin d)) :
    evalMonotoneClause M = fun x ↦ decide (∃ i ∈ M, x i = true) := rfl

/-- Pointwise evaluation of `BooleanFunction.evalMonotoneClause` at
$x : \mathrm{Fin}\,d \to \mathrm{Bool}$. -/
lemma evalMonotoneClause_apply (M : Finset (Fin d)) (x : Fin d → Bool) :
    evalMonotoneClause M x = decide (∃ i ∈ M, x i = true) := rfl

/-- Evaluating a monotone clause $M$ coincides with applying `BooleanFunction.boolDisj` to the image
of $M$ under `BooleanFunction.posBoolVar`. -/
lemma evalMonotoneClause_eq_boolDisj_image (M : Finset (Fin d)) :
    evalMonotoneClause M = boolDisj (M.image posBoolVar) := by
  ext x
  simp only [evalMonotoneClause_apply, boolDisj_apply, Finset.mem_image, exists_exists_and_eq_and,
    posBoolVar_apply]

/-- A monotone clause $M$ evaluates to `true` at $x$ iff $x_i = \mathrm{true}$ for some $i \in M$.
-/
@[simp, grind =]
lemma evalMonotoneClause_eq_true_iff {M : Finset (Fin d)} {x : Fin d → Bool} :
    evalMonotoneClause M x = true ↔ ∃ i ∈ M, x i = true := decide_eq_true_iff

/-- A monotone clause $M$ evaluates to `false` at $x$ iff $x_i = \mathrm{false}$ for all $i \in M$.
-/
@[simp, grind =]
lemma evalMonotoneClause_eq_false_iff {M : Finset (Fin d)} {x : Fin d → Bool} :
    evalMonotoneClause M x = false ↔ ∀ i ∈ M, x i = false := by
  simp [evalMonotoneClause_apply]

/-- Evaluating a monotone clause $M$ agrees with applying `BooleanFunction.evalClause` to the
positive literals indexed by $M$. -/
lemma evalMonotoneClause_eq_evalClause_image (M : Finset (Fin d)) :
    evalMonotoneClause M = evalClause (M.image (fun i ↦ Literal.mk i true)) := by
  ext x; exact Bool.eq_iff_iff.mpr (by simp)

/-- Constructs the simple (non-tautological) clause $C(S, P)$ on variable set
$S \subseteq \mathrm{Fin}\,d$ with positive literals on $P$ and negated literals on
$S \setminus P$. -/
def mkSimpleClause (S P : Finset (Fin d)) : Finset (Literal d) :=
  P.image (fun i ↦ Literal.mk i true) ∪ (S \ P).image (fun i ↦ Literal.mk i false)

/-- Definitional unfolding of `BooleanFunction.mkSimpleClause`. -/
lemma mkSimpleClause_def (S P : Finset (Fin d)) :
    mkSimpleClause S P =
      P.image (fun i ↦ Literal.mk i true) ∪ (S \ P).image (fun i ↦ Literal.mk i false) := rfl

/-- Membership characterization for `BooleanFunction.mkSimpleClause`. -/
@[simp, grind =]
lemma mem_mkSimpleClause_iff {S P : Finset (Fin d)} {l : Literal d} :
    l ∈ mkSimpleClause S P ↔
      (l.polarity = true ∧ l.var ∈ P) ∨ (l.polarity = false ∧ l.var ∈ S \ P) := by
  rcases l with ⟨i, b⟩; cases b <;> simp [mkSimpleClause]

/-- When $P \subseteq S$, projecting `BooleanFunction.mkSimpleClause` on $(S, P)$ via
`BooleanFunction.Literal.var` recovers $S$. -/
lemma image_var_mkSimpleClause {S P : Finset (Fin d)} (hPS : P ⊆ S) :
    (mkSimpleClause S P).image Literal.var = S := by
  ext i
  simp only [Finset.mem_image, mem_mkSimpleClause_iff]
  refine ⟨?_, fun hi ↦ ?_⟩
  · rintro ⟨⟨i', b⟩, ⟨⟨_, hi'⟩ | ⟨_, hi'⟩, rfl⟩⟩
    · exact hPS hi'
    · exact (Finset.mem_sdiff.mp hi').1
  · by_cases hiP : i ∈ P
    · exact ⟨⟨i, true⟩, Or.inl ⟨rfl, hiP⟩, rfl⟩
    · exact ⟨⟨i, false⟩, Or.inr ⟨rfl, Finset.mem_sdiff.mpr ⟨hi, hiP⟩⟩, rfl⟩

/-- When $P \subseteq S$, filtering $S$ by positive-literal membership in
`BooleanFunction.mkSimpleClause` on $(S, P)$ recovers $P$. -/
lemma filter_pos_mkSimpleClause {S P : Finset (Fin d)} (hPS : P ⊆ S) :
    S.filter (fun i ↦ Literal.mk i true ∈ mkSimpleClause S P) = P := by
  ext i
  simp only [Finset.mem_filter, mem_mkSimpleClause_iff, true_and, Bool.true_eq_false, false_and,
    or_false]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hPS h, h⟩⟩

/-- Every simple clause `BooleanFunction.mkSimpleClause` on $(S, P)$ contains no contradictory
literal pair (`¬ BooleanFunction.Term.HasContradictoryPair (mkSimpleClause S P)`). -/
lemma not_hasContradictoryPair_mkSimpleClause (S P : Finset (Fin d)) :
    ¬ Term.HasContradictoryPair (mkSimpleClause S P) := by
  intro h
  obtain ⟨i, hpos, hneg⟩ := (Term.hasContradictoryPair_iff _).mp h
  simp only [mem_mkSimpleClause_iff, true_and, Bool.true_eq_false, false_and, or_false,
    Bool.false_eq_true, false_or, Finset.mem_sdiff] at hpos hneg
  exact hneg.2 hpos

/-- When $P \subseteq S$, the cardinality of `BooleanFunction.mkSimpleClause` on $(S, P)$ equals
$|S|$. -/
lemma card_mkSimpleClause {S P : Finset (Fin d)} (hPS : P ⊆ S) :
    (mkSimpleClause S P).card = S.card := by
  rw [← (Term.hasDistinctVars_iff_card_image_var _).mp
    (Term.hasDistinctVars_of_not_hasContradictoryPair
      (not_hasContradictoryPair_mkSimpleClause S P)), image_var_mkSimpleClause hPS]

/-- `BooleanFunction.evalClause` on `BooleanFunction.mkSimpleClause` for $(S, P)$ evaluates to
`false` at $x$ if and only if $x_i = \mathrm{false}$ on $P$ and $x_i = \mathrm{true}$ on
$S \setminus P$. -/
lemma evalClause_mkSimpleClause_eq_false_iff {S P : Finset (Fin d)} {x : Fin d → Bool} :
    evalClause (mkSimpleClause S P) x = false ↔
      (∀ i ∈ P, x i = false) ∧ (∀ i ∈ S \ P, x i = true) := by
  rw [evalClause_eq_false_iff]
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, fun ⟨h₁, h₂⟩ l hl ↦ ?_⟩
  · simpa using h ⟨i, true⟩ (mem_mkSimpleClause_iff.mpr (Or.inl ⟨rfl, hi⟩))
  · have hneg := h ⟨i, false⟩ (mem_mkSimpleClause_iff.mpr (Or.inr ⟨rfl, hi⟩))
    rw [Literal.eval_mk_false] at hneg; simpa using hneg
  · rw [mem_mkSimpleClause_iff] at hl
    rcases l with ⟨i, b⟩
    rcases hl with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
    · simp [h₁ i hi]
    · simp [h₂ i hi]

variable (d k) in
/-- The finset $\mathcal{K}_{d, k}$ of all simple (non-tautological) clauses of exact size $k$ in
$d$ Boolean variables. -/
def simpleKClauses : Finset (Finset (Literal d)) :=
  (Finset.univ.powersetCard k).biUnion (fun S ↦ S.powerset.image (mkSimpleClause S))

variable (d k) in
/-- Definitional unfolding of `BooleanFunction.simpleKClauses`. -/
lemma simpleKClauses_def :
    simpleKClauses d k =
      (Finset.univ.powersetCard k).biUnion (fun S ↦ S.powerset.image (mkSimpleClause S)) := rfl

/-- Membership characterization for `BooleanFunction.simpleKClauses`. -/
@[simp, grind =]
lemma mem_simpleKClauses_iff {C : Finset (Literal d)} :
    C ∈ simpleKClauses d k ↔
      ∃ S : Finset (Fin d), S.card = k ∧ ∃ P ⊆ S, mkSimpleClause S P = C := by
  simp [simpleKClauses]

/-- Every clause $C \in \mathcal{K}_{d, k}$ has exact cardinality $k$. -/
lemma card_of_mem_simpleKClauses {C : Finset (Literal d)} (hC : C ∈ simpleKClauses d k) :
    C.card = k := by
  obtain ⟨S, hScard, P, hPS, rfl⟩ := mem_simpleKClauses_iff.mp hC
  rw [card_mkSimpleClause hPS, hScard]

variable (d k) in
/-- The number of simple clauses of exact size $k$ in $d$ Boolean variables is
$|\mathcal{K}_{d, k}| = 2^k \binom{d}{k}$. -/
theorem card_simpleKClauses : (simpleKClauses d k).card = 2 ^ k * d.choose k := by
  rw [simpleKClauses, Finset.card_biUnion]
  · have h_inner : ∀ S ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
        (S.powerset.image (mkSimpleClause S)).card = 2 ^ k := by
      intro S hS
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_powerset, hScard]
      · intro P₁ hP₁ P₂ hP₂ heq
        rw [Finset.mem_coe, Finset.mem_powerset] at hP₁ hP₂
        rw [← filter_pos_mkSimpleClause hP₁, ← filter_pos_mkSimpleClause hP₂, heq]
    rw [Finset.sum_congr rfl h_inner, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  · intro S₁ _ S₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro C hC₁ hC₂
    rw [Finset.mem_image] at hC₁ hC₂
    obtain ⟨P₁, hP₁, rfl⟩ := hC₁
    obtain ⟨P₂, hP₂, heq⟩ := hC₂
    rw [Finset.mem_powerset] at hP₁ hP₂
    exact hne (by rw [← image_var_mkSimpleClause hP₁, ← image_var_mkSimpleClause hP₂, heq])

/-- The Sauer--Shelah binomial prefix sum $\Phi(m, n) := \sum_{i=0}^m \binom{n}{i}$. -/
def sauerBound (m n : ℕ) : ℕ := ∑ i ∈ Finset.range (m + 1), n.choose i

/-- Definitional unfolding of `BooleanFunction.sauerBound`. -/
lemma sauerBound_def (m n : ℕ) :
    sauerBound m n = ∑ i ∈ Finset.range (m + 1), n.choose i :=
  rfl

/-- `BooleanFunction.sauerBound` coincides with the binomial sum $\sum_{i \le m} \binom{n}{i}$
indexed by `Finset.Iic`. -/
lemma sauerBound_eq_sum_Iic (m n : ℕ) : sauerBound m n = ∑ i ∈ Finset.Iic m, n.choose i := by
  rw [sauerBound_def, ← Nat.range_succ_eq_Iic]

/-- Multiplicative binomial lower bound: for $k \le d$, $d^k \le k^k \binom{d}{k}$. -/
theorem pow_le_pow_mul_choose (hkd : k ≤ d) : d ^ k ≤ k ^ k * d.choose k := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hkd' : k ≤ d' := by omega
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · have h_ih : d' ^ k ≤ k ^ k * d'.choose k := ih hkd'
      have h_mul : (d' + 1) * k ≤ d' * (k + 1) := by nlinarith
      have h_pow : (d' + 1) ^ k * k ^ k ≤ d' ^ k * (k + 1) ^ k := by
        rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left h_mul k
      have h_comb : (d' + 1) ^ k * k ^ k ≤ ((k + 1) ^ k * d'.choose k) * k ^ k := by
        calc (d' + 1) ^ k * k ^ k
          _ ≤ d' ^ k * (k + 1) ^ k := h_pow
          _ ≤ (k ^ k * d'.choose k) * (k + 1) ^ k := Nat.mul_le_mul_right _ h_ih
          _ = ((k + 1) ^ k * d'.choose k) * k ^ k := by ring
      have hk_pow : 0 < k ^ k := Nat.pos_of_ne_zero (pow_ne_zero k (by omega))
      have h_step : (d' + 1) ^ k ≤ (k + 1) ^ k * d'.choose k :=
        Nat.le_of_mul_le_mul_right h_comb hk_pow
      calc (d' + 1) ^ (k + 1)
        _ = (d' + 1) ^ k * (d' + 1) := pow_succ (d' + 1) k
        _ ≤ ((k + 1) ^ k * d'.choose k) * (d' + 1) := Nat.mul_le_mul_right (d' + 1) h_step
        _ = (k + 1) ^ k * ((d' + 1) * d'.choose k) := by ring
        _ = (k + 1) ^ k * ((d' + 1).choose (k + 1) * (k + 1)) := by
          rw [Nat.add_one_mul_choose_eq d' k]
        _ = (k + 1) ^ (k + 1) * (d' + 1).choose (k + 1) := by ring

/-- Real binomial lower bound: for $0 < k \le d$, $(d / k)^k \le \binom{d}{k}$. -/
theorem div_pow_le_choose_nat (hk : 0 < k) (hkd : k ≤ d) :
    ((d : ℝ) / (k : ℝ)) ^ k ≤ (d.choose k : ℝ) := by
  rw [div_pow, div_le_iff₀ (by positivity)]
  have hR : (d : ℝ) ^ k ≤ (k : ℝ) ^ k * (d.choose k : ℝ) := by
    exact_mod_cast pow_le_pow_mul_choose hkd
  linarith

/-- Weighted Sauer--Shelah binomial bound: for $1 \le k \le d$, $(k / d)^k \Phi(k, d) \le e^k$. -/
lemma div_pow_mul_sauerBound_le_exp (hk : 1 ≤ k) (hkd : k ≤ d) :
    ((k : ℝ) / (d : ℝ)) ^ k * (sauerBound k d : ℝ) ≤ Real.exp k := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hk.trans hkd))
  have hkd_le_one : (k : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hkd)
  have hkd_nonneg : 0 ≤ (k : ℝ) / (d : ℝ) := by positivity
  calc
    ((k : ℝ) / (d : ℝ)) ^ k * (sauerBound k d : ℝ)
        = ∑ i ∈ Finset.range (k + 1), (d.choose i : ℝ) * ((k : ℝ) / (d : ℝ)) ^ k := by
          simp [sauerBound, Finset.mul_sum, mul_comm]
    _ ≤ ∑ i ∈ Finset.range (k + 1),
          (d.choose i : ℝ) * (((k : ℝ) / (d : ℝ)) ^ i * 1 ^ (d - i)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [one_pow, mul_one]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact pow_le_pow_of_le_one hkd_nonneg hkd_le_one (Finset.mem_range_succ_iff.mp hi)
    _ ≤ ∑ i ∈ Finset.range (d + 1),
          (d.choose i : ℝ) * (((k : ℝ) / (d : ℝ)) ^ i * 1 ^ (d - i)) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.add_le_add_right hkd 1)) (fun _ _ _ ↦ by positivity)
    _ = ∑ i ∈ Finset.range (d + 1),
          ((k : ℝ) / (d : ℝ)) ^ i * 1 ^ (d - i) * (d.choose i : ℝ) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ((k : ℝ) / (d : ℝ) + 1) ^ d := (add_pow ((k : ℝ) / (d : ℝ)) 1 d).symm
    _ ≤ (Real.exp ((k : ℝ) / (d : ℝ))) ^ d :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) d
    _ = Real.exp k := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hd_pos.ne']

/-- Exponential-polynomial upper bound on the Sauer--Shelah sum: for $1 \le k \le d$,
$\Phi(k, d) \le e^k (d / k)^k$. -/
lemma sauerBound_le_exp_mul_div_pow (hk : 1 ≤ k) (hkd : k ≤ d) :
    (sauerBound k d : ℝ) ≤ Real.exp k * ((d : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hk.trans hkd))
  have h1 := mul_le_mul_of_nonneg_right (div_pow_mul_sauerBound_le_exp hk hkd)
    (by positivity : 0 ≤ ((d : ℝ) / (k : ℝ)) ^ k)
  have hcancel : ((k : ℝ) / (d : ℝ)) ^ k * ((d : ℝ) / (k : ℝ)) ^ k = 1 := by
    rw [← mul_pow, div_mul_div_cancel₀ hd_pos.ne', div_self hk_pos.ne', one_pow]
  have hprod : ((k : ℝ) / (d : ℝ)) ^ k * (sauerBound k d : ℝ) * ((d : ℝ) / (k : ℝ)) ^ k =
      (sauerBound k d : ℝ) := by
    calc ((k : ℝ) / (d : ℝ)) ^ k * (sauerBound k d : ℝ) * ((d : ℝ) / (k : ℝ)) ^ k
        = (((k : ℝ) / (d : ℝ)) ^ k * ((d : ℝ) / (k : ℝ)) ^ k) * (sauerBound k d : ℝ) := by
          ring
      _ = (sauerBound k d : ℝ) := by rw [hcancel, one_mul]
  linarith

variable (d k) in
/-- The finset $\mathcal{M}_{d, \le k}$ of all monotone clauses $M \subseteq \mathrm{Fin}\,d$ of
cardinality at most $k$, defined via `Finset.powersetCardLe` on `Finset.univ`. -/
def monotoneAtMostKClauses : Finset (Finset (Fin d)) := Finset.powersetCardLe k Finset.univ

variable (d k) in
/-- Definitional unfolding of `BooleanFunction.monotoneAtMostKClauses`. -/
lemma monotoneAtMostKClauses_def :
    monotoneAtMostKClauses d k = Finset.powersetCardLe k Finset.univ := rfl

/-- Membership characterization for `BooleanFunction.monotoneAtMostKClauses`. -/
@[simp, grind =]
lemma mem_monotoneAtMostKClauses_iff {M : Finset (Fin d)} :
    M ∈ monotoneAtMostKClauses d k ↔ M.card ≤ k := by
  rw [monotoneAtMostKClauses_def, Finset.mem_powersetCardLe]; simp

variable (d k) in
/-- The number of monotone clauses of size at most $k$ in $d$ Boolean variables equals
$\Phi(k, d) = \sum_{i=0}^k \binom{d}{i}$. -/
theorem card_monotoneAtMostKClauses : (monotoneAtMostKClauses d k).card = sauerBound k d := by
  rw [monotoneAtMostKClauses_def, Finset.card_powersetCardLe, Finset.card_univ, Fintype.card_fin,
    sauerBound_def]

end ClausesAndCounting

/-! ### $k$-CNF Classes, Distributive Clause Padding, and Strict Chain Bounds -/

section KCNFAndClausePadding

variable {d k : ℕ}

variable (d k) in
/-- The dictionary $\mathcal{D}_{d, \le k}$ of Boolean functions on $\mathrm{Fin}\,d \to
\mathrm{Bool}$ expressible as a single disjunctive clause of size at most $k$. -/
def atMostKClauseSet : Set ((Fin d → Bool) → Bool) :=
  {f | ∃ C : Finset (Literal d), C.card ≤ k ∧ f = evalClause C}

variable (d k) in
/-- Definitional unfolding of `BooleanFunction.atMostKClauseSet`. -/
lemma atMostKClauseSet_def :
    atMostKClauseSet d k =
      {f | ∃ C : Finset (Literal d), C.card ≤ k ∧ f = evalClause C} :=
  rfl

/-- Membership characterization for `BooleanFunction.atMostKClauseSet`. -/
@[simp, grind =]
lemma mem_atMostKClauseSet_iff {f : (Fin d → Bool) → Bool} :
    f ∈ atMostKClauseSet d k ↔
      ∃ C : Finset (Literal d), C.card ≤ k ∧ f = evalClause C :=
  Iff.rfl

variable (d k) in
/-- The dictionary $\mathcal{D}_{d, \le k}^+$ of Boolean functions on $\mathrm{Fin}\,d \to
\mathrm{Bool}$ expressible as a single monotone disjunctive clause of size at most $k$. -/
def monotoneAtMostKClauseSet : Set ((Fin d → Bool) → Bool) :=
  {f | ∃ M : Finset (Fin d), M.card ≤ k ∧ f = evalMonotoneClause M}

variable (d k) in
/-- Definitional unfolding of `BooleanFunction.monotoneAtMostKClauseSet`. -/
lemma monotoneAtMostKClauseSet_def :
    monotoneAtMostKClauseSet d k =
      {f | ∃ M : Finset (Fin d), M.card ≤ k ∧ f = evalMonotoneClause M} := rfl

/-- Membership characterization for `BooleanFunction.monotoneAtMostKClauseSet`. -/
@[simp, grind =]
lemma mem_monotoneAtMostKClauseSet_iff {f : (Fin d → Bool) → Bool} :
    f ∈ monotoneAtMostKClauseSet d k ↔
      ∃ M : Finset (Fin d), M.card ≤ k ∧ f = evalMonotoneClause M := Iff.rfl

variable (d k) in
/-- The $k$-CNF class $\text{$k$-$\mathrm{CNF}$}_d := \mathrm{CSP}(\mathcal{D}_{d, \le k})$ of
Boolean functions in $d$ variables expressible as finite conjunctions of clauses of width $\le k$.
-/
def kCNFClass : Set ((Fin d → Bool) → Bool) := cspClass (atMostKClauseSet d k)

variable (d k) in
/-- Definitional unfolding of `BooleanFunction.kCNFClass`. -/
lemma kCNFClass_def : kCNFClass d k = cspClass (atMostKClauseSet d k) := rfl

variable (d k) in
/-- The monotone $k$-CNF class $\text{$k$-$\mathrm{CNF}$}_d^+ :=
\mathrm{CSP}(\mathcal{D}_{d, \le k}^+)$ of Boolean functions in $d$ variables expressible as finite
conjunctions of monotone clauses of width $\le k$. -/
def monotoneKCNFClass : Set ((Fin d → Bool) → Bool) := cspClass (monotoneAtMostKClauseSet d k)

variable (d k) in
/-- Definitional unfolding of `BooleanFunction.monotoneKCNFClass`. -/
lemma monotoneKCNFClass_def :
    monotoneKCNFClass d k = cspClass (monotoneAtMostKClauseSet d k) := rfl

variable (d k) in
/-- The $k$-CNF class `BooleanFunction.kCNFClass` is conjunction-closed. -/
lemma isConjClosed_kCNFClass : IsConjClosed (kCNFClass d k) :=
  isConjClosed_cspClass (atMostKClauseSet d k)

variable (d k) in
/-- The monotone $k$-CNF class `BooleanFunction.monotoneKCNFClass` is conjunction-closed. -/
lemma isConjClosed_monotoneKCNFClass : IsConjClosed (monotoneKCNFClass d k) :=
  isConjClosed_cspClass (monotoneAtMostKClauseSet d k)

variable (d k) in
/-- Every monotone $k$-CNF function belongs to the $k$-CNF class `BooleanFunction.kCNFClass`. -/
lemma monotoneKCNFClass_subset_kCNFClass : monotoneKCNFClass d k ⊆ kCNFClass d k := by
  refine cspClass_mono ?_
  rintro f ⟨M, hM, rfl⟩
  exact ⟨M.image (fun i ↦ Literal.mk i true), Finset.card_image_le.trans hM,
    evalMonotoneClause_eq_evalClause_image M⟩

/-- Single-variable distributive clause-padding identity:
$\mathrm{eval}(C \cup \{l_j^+\})(x) \wedge \mathrm{eval}(C \cup \{l_j^-\})(x) =
\mathrm{eval}(C)(x)$. -/
lemma evalClause_insert_pos_and_insert_neg (C : Finset (Literal d)) (j : Fin d)
    (x : Fin d → Bool) :
    (evalClause (insert (Literal.mk j true) C) x &&
      evalClause (insert (Literal.mk j false) C) x) = evalClause C x := by
  rw [evalClause_insert, evalClause_insert, Literal.eval_mk_true, Literal.eval_mk_false]
  cases x j <;> cases evalClause C x <;> rfl

/-- Multi-variable distributive clause-padding identity: for any $S' \subseteq S \subseteq
\mathrm{Fin}\,d$ and $P' \subseteq \mathrm{Fin}\,d$, evaluating the simple clause $C(S', P')$ equals
the finite conjunction over all $Q \subseteq S \setminus S'$ of $\mathrm{eval}(C(S, P' \cup Q))$. -/
theorem evalClause_mkSimpleClause_eq_boolConj_padding {S' S : Finset (Fin d)}
    (P' : Finset (Fin d)) (hS'S : S' ⊆ S) :
    evalClause (mkSimpleClause S' P') =
      boolConj (((S \ S').powerset.image
        (fun Q ↦ mkSimpleClause S (P' ∪ Q))).image evalClause) := by
  ext x
  rcases Bool.eq_false_or_eq_true (evalClause (mkSimpleClause S' P') x) with htrue | hfalse
  · rw [htrue]; symm; rw [boolConj_eq_true_iff]
    intro f hf
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hC
    rw [Finset.mem_powerset] at hQ
    rw [evalClause_eq_true_iff] at htrue ⊢
    obtain ⟨l, hl, hlx⟩ := htrue
    refine ⟨l, ?_, hlx⟩
    rw [mem_mkSimpleClause_iff] at hl ⊢
    rcases hl with ⟨hb, hi⟩ | ⟨hb, hi⟩
    · exact Or.inl ⟨hb, Finset.mem_union_left Q hi⟩
    · refine Or.inr ⟨hb, ?_⟩
      rw [Finset.mem_sdiff] at hi ⊢
      refine ⟨hS'S hi.1, ?_⟩
      rw [Finset.mem_union, not_or]
      exact ⟨hi.2, fun hiQ ↦ (Finset.mem_sdiff.mp (hQ hiQ)).2 hi.1⟩
  · rw [hfalse]; symm; rw [Bool.eq_false_iff, Ne, boolConj_eq_true_iff]
    intro h_all
    have hfalse_iff := evalClause_mkSimpleClause_eq_false_iff.mp hfalse
    let Qx : Finset (Fin d) := (S \ S').filter (fun i ↦
      evalClause (insert (Literal.mk i true) (mkSimpleClause S' P')) x = false)
    have hQx : Qx ∈ (S \ S').powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    have h_mem : evalClause (mkSimpleClause S (P' ∪ Qx)) ∈
        (((S \ S').powerset.image (fun Q ↦ mkSimpleClause S (P' ∪ Q))).image evalClause) :=
      Finset.mem_image_of_mem evalClause (Finset.mem_image_of_mem _ hQx)
    have h_true : evalClause (mkSimpleClause S (P' ∪ Qx)) x = true := h_all _ h_mem
    have h_false : evalClause (mkSimpleClause S (P' ∪ Qx)) x = false := by
      rw [evalClause_mkSimpleClause_eq_false_iff]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rcases Finset.mem_union.mp hi with hiP' | hiQx
        · exact hfalse_iff.1 i hiP'
        · have hpos := (Finset.mem_filter.mp hiQx).2
          rw [evalClause_insert, Literal.eval_mk_true, Bool.or_eq_false_iff] at hpos
          exact hpos.1
      · rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hi
        by_cases hiS' : i ∈ S'
        · exact hfalse_iff.2 i (Finset.mem_sdiff.mpr ⟨hiS', hi.2.1⟩)
        · have hpos_true :
              evalClause (insert (Literal.mk i true) (mkSimpleClause S' P')) x = true := by
            rw [← Bool.not_eq_false]
            exact fun h ↦
              hi.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hi.1, hiS'⟩, h⟩)
          have hpad := evalClause_insert_pos_and_insert_neg (mkSimpleClause S' P') i x
          rw [hpos_true, Bool.true_and, hfalse, evalClause_insert, Literal.eval_mk_false,
            Bool.or_eq_false_iff] at hpad
          simpa using hpad.1
    rw [h_true] at h_false; exact Bool.noConfusion h_false

/-- Any disjunctive clause containing a contradictory literal pair evaluates to `true` on every
Boolean assignment $x$. -/
lemma evalClause_eq_true_of_hasContradictoryPair {C : Finset (Literal d)}
    (h : Term.HasContradictoryPair C) (x : Fin d → Bool) : evalClause C x = true := by
  obtain ⟨i, hpos, hneg⟩ := (Term.hasContradictoryPair_iff C).mp h
  rw [evalClause_eq_true_iff]
  cases hx : x i
  · exact ⟨Literal.mk i false, hneg, by simp [hx]⟩
  · exact ⟨Literal.mk i true, hpos, by simp [hx]⟩

/-- Every non-tautological clause $C$ (having no contradictory literal pair under
`BooleanFunction.Term.HasContradictoryPair`) coincides with `BooleanFunction.mkSimpleClause` on
its variable projection and positive-literal variable filter. -/
lemma eq_mkSimpleClause_of_not_tautology {C : Finset (Literal d)}
    (hnt : ¬ Term.HasContradictoryPair C) :
    C = mkSimpleClause (C.image Literal.var)
      ((C.image Literal.var).filter (fun i ↦ Literal.mk i true ∈ C)) := by
  ext ⟨i, b⟩
  rw [mem_mkSimpleClause_iff]
  cases b
  · simp only [Bool.false_eq_true, false_and, true_and, false_or, Finset.mem_sdiff,
      Finset.mem_image, Finset.mem_filter, not_and]
    refine ⟨fun h ↦ ⟨⟨⟨i, false⟩, h, rfl⟩,
      fun _ hpos ↦ hnt ((Term.hasContradictoryPair_iff C).mpr ⟨i, hpos, h⟩)⟩, ?_⟩
    rintro ⟨⟨⟨i', b'⟩, hb', heq⟩, hnot⟩
    dsimp at heq; subst heq
    cases b'
    · exact hb'
    · exact False.elim (hnot ⟨⟨i', true⟩, hb', rfl⟩ hb')
  · simp only [true_and, Bool.true_eq_false, false_and, or_false, Finset.mem_filter,
      Finset.mem_image]
    exact ⟨fun h ↦ ⟨⟨⟨i, true⟩, h, rfl⟩, h⟩, fun h ↦ h.2⟩

/-- Whenever $k \le d$, every disjunctive clause $C$ of size at most $k$ has evaluation in the CSP
class generated by `BooleanFunction.simpleKClauses` for $(d, k)$. -/
lemma evalClause_mem_cspClass_simpleKClauses {C : Finset (Literal d)}
    (hC : C.card ≤ k) (hkd : k ≤ d) :
    evalClause C ∈ cspClass (↑((simpleKClauses d k).image evalClause) :
      Set ((Fin d → Bool) → Bool)) := by
  by_cases htaut : Term.HasContradictoryPair C
  · have heq : evalClause C = fun _ ↦ true :=
      funext (evalClause_eq_true_of_hasContradictoryPair htaut)
    rw [heq]; exact (isConjClosed_cspClass _).1
  · let S' := C.image Literal.var
    let P' := S'.filter (fun i ↦ Literal.mk i true ∈ C)
    have hP'S' : P' ⊆ S' := Finset.filter_subset _ _
    have hC_eq : C = mkSimpleClause S' P' := eq_mkSimpleClause_of_not_tautology htaut
    have hS'_card : S'.card ≤ k := Finset.card_image_le.trans hC
    have h_sdiff_card : k - S'.card ≤ (Finset.univ \ S').card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S'), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq h_sdiff_card
    let S := S' ∪ T
    have hS'S : S' ⊆ S := Finset.subset_union_left
    have hdisj : Disjoint S' T := disjoint_sdiff_self_right.mono_right hT_sub
    have hS_card : S.card = k := by rw [Finset.card_union_of_disjoint hdisj, hT_card]; omega
    rw [hC_eq, evalClause_mkSimpleClause_eq_boolConj_padding P' hS'S]
    refine ⟨(((S \ S').powerset.image
      (fun Q ↦ mkSimpleClause S (P' ∪ Q))).image evalClause), ?_, rfl⟩
    intro f hf
    rw [Finset.mem_coe, Finset.mem_image] at hf ⊢
    obtain ⟨D, hD, rfl⟩ := hf
    refine ⟨D, ?_, rfl⟩
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hD
    rw [mem_simpleKClauses_iff]
    exact ⟨S, hS_card, P' ∪ Q,
      Finset.union_subset (hP'S'.trans hS'S)
        ((Finset.mem_powerset.mp hQ).trans Finset.sdiff_subset), rfl⟩

/-- Whenever $k \le d$, the $k$-CNF class `BooleanFunction.kCNFClass` coincides with the CSP class
generated by `BooleanFunction.simpleKClauses` for $(d, k)$. -/
theorem kCNFClass_eq_cspClass_simpleKClauses (hkd : k ≤ d) :
    kCNFClass d k =
      cspClass (↑((simpleKClauses d k).image evalClause) : Set ((Fin d → Bool) → Bool)) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro f ⟨F, hF, rfl⟩
    refine (isConjClosed_cspClass _).boolConj_mem fun g hg ↦ ?_
    obtain ⟨C, hC, rfl⟩ := hF hg
    exact evalClause_mem_cspClass_simpleKClauses hC hkd
  · refine cspClass_mono fun f hf ↦ ?_
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hf)
    exact ⟨C, (card_of_mem_simpleKClauses hC).le, rfl⟩

/-- Whenever $k \le d$, every strictly increasing chain $c_0 < c_1 < \dots < c_r$ in
`BooleanFunction.kCNFClass` for $(d, k)$ has length $r \le 2^k \binom{d}{k}$. -/
theorem strictChain_length_le_of_mem_kCNFClass (hkd : k ≤ d) {r : ℕ}
    {c : Fin (r + 1) → ((Fin d → Bool) → Bool)} (hc : StrictMono c)
    (hmem : ∀ i : Fin (r + 1), c i ∈ kCNFClass d k) :
    r ≤ 2 ^ k * d.choose k := by
  have hmem' : ∀ i : Fin (r + 1),
      c i ∈ cspClass (↑((simpleKClauses d k).image evalClause) :
        Set ((Fin d → Bool) → Bool)) := by
    rwa [← kCNFClass_eq_cspClass_simpleKClauses hkd]
  exact (strictChain_length_le_card_of_mem_cspClass hc hmem').trans
    (Finset.card_image_le.trans (card_simpleKClauses d k).le)

variable (d k) in
/-- The monotone $k$-CNF class `BooleanFunction.monotoneKCNFClass` coincides unconditionally with
the CSP class generated by `BooleanFunction.monotoneAtMostKClauses` for $(d, k)$. -/
theorem monotoneKCNFClass_eq_cspClass_monotoneAtMostKClauses :
    monotoneKCNFClass d k =
      cspClass (↑((monotoneAtMostKClauses d k).image evalMonotoneClause) :
        Set ((Fin d → Bool) → Bool)) := by
  rw [monotoneKCNFClass_def]; congr 1; ext f; simp [eq_comm]

/-- Every strictly increasing chain $c_0 < c_1 < \dots < c_r$ in
`BooleanFunction.monotoneKCNFClass` for $(d, k)$ has length
$r \le \Phi(k, d) = \sum_{i=0}^k \binom{d}{i}$. -/
theorem strictChain_length_le_sauerBound_of_mem_monotoneKCNFClass {r : ℕ}
    {c : Fin (r + 1) → ((Fin d → Bool) → Bool)} (hc : StrictMono c)
    (hmem : ∀ i : Fin (r + 1), c i ∈ monotoneKCNFClass d k) :
    r ≤ sauerBound k d := by
  have hmem' : ∀ i : Fin (r + 1),
      c i ∈ cspClass (↑((monotoneAtMostKClauses d k).image evalMonotoneClause) :
        Set ((Fin d → Bool) → Bool)) := by
    rwa [← monotoneKCNFClass_eq_cspClass_monotoneAtMostKClauses d k]
  exact (strictChain_length_le_card_of_mem_cspClass hc hmem').trans
    (Finset.card_image_le.trans (card_monotoneAtMostKClauses d k).le)

/-- For $1 \le k \le d$, every strictly increasing chain $c_0 < c_1 < \dots < c_r$ in
`BooleanFunction.monotoneKCNFClass` for $(d, k)$ satisfies $(r : \mathbb{R}) \le e^k (d / k)^k$. -/
theorem strictChain_length_le_exp_mul_div_pow_of_mem_monotoneKCNFClass
    (hk : 1 ≤ k) (hkd : k ≤ d) {r : ℕ}
    {c : Fin (r + 1) → ((Fin d → Bool) → Bool)} (hc : StrictMono c)
    (hmem : ∀ i : Fin (r + 1), c i ∈ monotoneKCNFClass d k) :
    (r : ℝ) ≤ Real.exp k * ((d : ℝ) / (k : ℝ)) ^ k := by
  have hle : (r : ℝ) ≤ (sauerBound k d : ℝ) := by
    exact_mod_cast strictChain_length_le_sauerBound_of_mem_monotoneKCNFClass hc hmem
  exact hle.trans (sauerBound_le_exp_mul_div_pow hk hkd)

/-- Separation witness on the nontrivial hypercube $\mathrm{Fin}\,2 \to \mathrm{Bool}$: the negated
coordinate variable $\bar{x}_0$ belongs to `BooleanFunction.kCNFClass 2 1` but not to
`BooleanFunction.monotoneKCNFClass 2 1`. -/
theorem exists_mem_kCNFClass_notMem_monotoneKCNFClass :
    ∃ f : (Fin 2 → Bool) → Bool, f ∈ kCNFClass 2 1 ∧ f ∉ monotoneKCNFClass 2 1 := by
  refine ⟨negBoolVar 0, ?_, ?_⟩
  · refine subset_cspClass _ ⟨{Literal.mk 0 false}, by simp, ?_⟩
    ext x; exact Bool.eq_iff_iff.mpr (by simp)
  · rintro ⟨F, hF, heq⟩
    have h0 : boolConj F (fun _ ↦ false) = true := by
      simpa using (congr_fun heq (fun _ ↦ false)).symm
    have h1 : boolConj F (fun _ ↦ true) = false := by
      simpa using (congr_fun heq (fun _ ↦ true)).symm
    obtain ⟨g, hgF, hg1⟩ := boolConj_eq_false_iff.mp h1
    obtain ⟨M, -, rfl⟩ := hF hgF
    obtain ⟨i, -, hi0⟩ :=
      evalMonotoneClause_eq_true_iff.mp (boolConj_eq_true_iff.mp h0 _ hgF)
    exact Bool.noConfusion hi0

/-- Non-tautology witness on the nontrivial hypercube $\mathrm{Fin}\,2 \to \mathrm{Bool}$: the
$2$-variable disjunction `BooleanFunction.orBool` does not belong to `BooleanFunction.kCNFClass 2 1`
(since a $2$-clause disjunction requires width $2$). -/
theorem exists_notMem_kCNFClass :
    ∃ f : (Fin 2 → Bool) → Bool, f ∉ kCNFClass 2 1 := by
  refine ⟨orBool, ?_⟩
  rw [kCNFClass_eq_cspClass_simpleKClauses (by decide)]
  rintro ⟨F, hF, heq⟩
  have h00 : boolConj F (fun _ ↦ false) = false := by
    simpa using (congr_fun heq (fun _ ↦ false)).symm
  obtain ⟨g, hgF, hg00⟩ := boolConj_eq_false_iff.mp h00
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp (hF hgF)
  obtain ⟨S, hScard, P, hPS, rfl⟩ := mem_simpleKClauses_iff.mp hC
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hScard
  have hP : P = {i} := by
    by_cases hiP : i ∈ P
    · exact Finset.Subset.antisymm hPS (Finset.singleton_subset_iff.mpr hiP)
    · have his : i ∈ ({i} : Finset (Fin 2)) \ P :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_singleton_self i, hiP⟩
      exact Bool.noConfusion ((evalClause_mkSimpleClause_eq_false_iff.mp hg00).2 i his)
  subst hP
  let y : Fin 2 → Bool := fun j ↦ j != i
  have hy_or : orBool y = true :=
    orBool_eq_true_of_eq_true (i := i + 1) (by fin_cases i <;> decide)
  have hy_conj : boolConj F y = true := by
    have h := congr_fun heq y; rwa [hy_or, eq_comm] at h
  have hy_clause : evalClause (mkSimpleClause {i} {i}) y = true :=
    boolConj_eq_true_iff.mp hy_conj _ hgF
  have hy_false : evalClause (mkSimpleClause {i} {i}) y = false := by
    rw [evalClause_mkSimpleClause_eq_false_iff]
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ by simp at hj⟩
    rw [Finset.mem_singleton.mp hj]; simp [y]
  rw [hy_clause] at hy_false; exact Bool.noConfusion hy_false

end KCNFAndClausePadding

end BooleanFunction
