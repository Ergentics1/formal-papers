module

public import PaperLib.Computability.EffectiveAlgebra.Presentation
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Generators

import PaperLib.NumberTheory.Diophantine.DPRM

/-!
# Diophantine Problems with Relations, PE-Definability, and PE-Interpretability

General syntactic framework for Diophantine problems over groups, monoids, and rings enriched with
finitary relational constraints (`RelSpec`), generating-set invariance, undecidability of the ring
Diophantine problem over `ℤ` (Hilbert's Tenth Problem), positive-existential definability
(`Set.IsPEDefinableIn`), and positive-existential interpretability (`IsPEInterpretableGroup`,
`IsPEInterpretableRing`). See `PaperLib.GroupTheory.Equations.EquationReduction` for syntactic
equation reduction, many-one decidability transfer, and direct-product undecidability transfer.

## Main declarations

- **Relational specifications & group Diophantine problem**: `RelSpec`, `GroupEqWord`,
  `GroupEqWord.eval`, `GroupRelAtom`, `GroupEqClause`, `GroupEqFormula`, `IsDecidableDP`,
  `isDecidableDP_iff_formula`, `abelianPredSpec`, `IsDecidableDPAb`,
  `isDecidableDP_iff_of_generators`, `isDecidableDPAb_iff_of_generators`.
- **Monoid & ring Diophantine problems**: `MonoidEqWord`, `MonoidEqWord.eval`, `MonoidRelAtom`,
  `MonoidEqClause`, `MonoidEqFormula`, `IsDecidableMonoidDP`, `RingEqTerm`, `RingEqTerm.eval`,
  `RingRelAtom`, `RingEqClause`, `RingEqFormula`, `IsDecidableRingDP`,
  `not_isDecidableRingDP_int`.
- **PE-definability and PE-interpretability**: `Set.IsPEDefinableIn`,
  `Set.isPEDefinableIn_centralizer`, `interpTuplePred`, `IsPEInterpretableGroup`,
  `IsPEInterpretableGroup.of_dimOne`, `IsPEInterpretableGroup.refl`, `IsPEInterpretableRing`,
  `IsPEInterpretableRing.of_dimOne`.
-/

@[expose] public section

open Encodable

private lemma computablePred_formula_iff {α : Type*} [Primcodable α] {P : α → Prop} :
    ComputablePred P ↔ ComputablePred fun f : List α ↦ ∃ c ∈ f, P c := by
  constructor
  · intro h
    exact PaperLib.ComputablePred.exists_mem_list Computable.id
      (ComputablePred.computable_of_manyOneReducible ⟨Prod.snd, Computable.snd, fun _ ↦ Iff.rfl⟩ h)
  · intro h
    refine ComputablePred.computable_of_manyOneReducible
      ⟨fun c ↦ [c], (Primrec.list_cons.comp Primrec.id (Primrec.const [])).to_comp, fun c ↦ ?_⟩ h
    simp

private lemma primrec_of_finite {α β : Type*} [Finite α] [Primcodable α] [Primcodable β]
    (f : α → β) : Primrec f := by
  classical
  let instFin : Fintype α := Fintype.ofFinite α
  let L : List (α × β) := Finset.univ.toList.map fun x ↦ (x, f x)
  have hstep : Primrec₂ (fun (a : α) (q : (α × β) × Option β) ↦
      if q.1.1 = a then some q.1.2 else q.2) :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) Primrec.fst)
      (Primrec.option_some.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  refine Primrec.option_some_iff.mp <|
    (Primrec.list_foldr (Primrec.const L) (Primrec.const none) hstep).of_eq fun a ↦ ?_
  suffices ∀ l : List α,
      (l.map fun x ↦ (x, f x)).foldr (fun p acc ↦ if p.1 = a then some p.2 else acc) none =
        if a ∈ l then some (f a) else none by
    simpa using this Finset.univ.toList
  intro l; induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.map_cons, List.foldr_cons, List.mem_cons]
    by_cases hxa : x = a
    · subst hxa; simp
    · simp [hxa, ne_comm.mp hxa, ih]

private lemma primrec₂_max : Primrec₂ (max : ℕ → ℕ → ℕ) :=
  Primrec₂.mk <| (Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd)
    Primrec.snd Primrec.fst).of_eq fun _ ↦ max_def _ _

private lemma le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

/-! ### 1. Group Equations with Relations, Abelian Predicates, and Generator Invariance -/

/-- Specification of a finitary relation on a carrier `α`: an arity `n` paired with an `n`-ary
predicate `(Fin n → α) → Prop`. -/
abbrev RelSpec (α : Type*) := Σ n : ℕ, (Fin n → α) → Prop

/-- Syntactic group words over generator constants `ι` and variable indices `ℕ`. -/
abbrev GroupEqWord (ι : Type*) := FreeGroup (ι ⊕ ℕ)

namespace GroupEqWord

/-- Evaluate a syntactic group word in `G` along a generating family `P` and valuation `σ`. -/
def eval {G ι : Type*} [Group G] (P : Group.Generators G ι) (σ : ℕ → G) (w : GroupEqWord ι) :
    G := FreeGroup.lift (Sum.elim P.val σ) w

/-- Definitional unfolding of `GroupEqWord.eval`. -/
theorem eval_def {G ι : Type*} [Group G] (P : Group.Generators G ι) (σ : ℕ → G)
    (w : GroupEqWord ι) : eval P σ w = FreeGroup.lift (Sum.elim P.val σ) w := rfl

@[simp, grind =] theorem eval_one {G ι : Type*} [Group G] (P : Group.Generators G ι) (σ : ℕ → G) :
    eval P σ (1 : GroupEqWord ι) = 1 := map_one _

@[simp, grind =] theorem eval_mul {G ι : Type*} [Group G] (P : Group.Generators G ι) (σ : ℕ → G)
    (u v : GroupEqWord ι) : eval P σ (u * v) = eval P σ u * eval P σ v := map_mul _ u v

@[simp, grind =] theorem eval_inv {G ι : Type*} [Group G] (P : Group.Generators G ι) (σ : ℕ → G)
    (u : GroupEqWord ι) : eval P σ u⁻¹ = (eval P σ u)⁻¹ := map_inv _ u

@[simp, grind =] theorem eval_of_inl {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (σ : ℕ → G) (i : ι) : eval P σ (FreeGroup.of (.inl i)) = P.val i := FreeGroup.lift_apply_of

@[simp, grind =] theorem eval_of_inr {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (σ : ℕ → G) (v : ℕ) : eval P σ (FreeGroup.of (.inr v)) = σ v := FreeGroup.lift_apply_of

/-- Rename variable indices in a `GroupEqWord` along `f : ℕ → ℕ`. -/
def renameVars {ι : Type*} (f : ℕ → ℕ) : GroupEqWord ι →* GroupEqWord ι :=
  FreeGroup.map (Sum.map id f)

/-- Definitional unfolding of `GroupEqWord.renameVars`. -/
theorem renameVars_def {ι : Type*} (f : ℕ → ℕ) (w : GroupEqWord ι) :
    renameVars f w = FreeGroup.map (Sum.map id f) w := rfl

@[simp, grind =]
theorem eval_renameVars {G ι : Type*} [Group G] (P : Group.Generators G ι) (σ : ℕ → G)
    (f : ℕ → ℕ) (w : GroupEqWord ι) : eval P σ (renameVars f w) = eval P (σ ∘ f) w := by
  change ((FreeGroup.lift (Sum.elim P.val σ)).comp (FreeGroup.map (Sum.map id f))) w =
    (FreeGroup.lift (Sum.elim P.val (σ ∘ f))) w
  congr 1; ext x; cases x <;> simp [FreeGroup.map.of]

/-- Strict upper bound on all variable indices occurring in the reduced word of `w`. -/
def varBound {ι : Type*} [Primcodable ι] (w : GroupEqWord ι) : ℕ :=
  (w.primToWord.map fun p ↦ match p.1 with | .inl _ => 0 | .inr v => v + 1).foldr max 0

/-- Definitional unfolding of `GroupEqWord.varBound`. -/
theorem varBound_def {ι : Type*} [Primcodable ι] (w : GroupEqWord ι) : varBound w =
    (w.primToWord.map fun p ↦ match p.1 with | .inl _ => 0 | .inr v => v + 1).foldr max 0 := rfl

theorem eval_congr_lt {G ι : Type*} [Group G] [Primcodable ι] (P : Group.Generators G ι)
    {σ₁ σ₂ : ℕ → G} {w : GroupEqWord ι} (h : ∀ v < varBound w, σ₁ v = σ₂ v) :
    eval P σ₁ w = eval P σ₂ w := by
  rw [← FreeGroup.mk_primToWord w, eval_def, eval_def, FreeGroup.lift_mk, FreeGroup.lift_mk]
  congr 1
  refine List.map_congr_left fun ⟨x, b⟩ hp ↦ ?_
  rcases x with i | v
  · rfl
  · exact congrArg (fun g ↦ cond b g g⁻¹)
      (h v (Nat.lt_of_succ_le (varBound_def w ▸ le_foldr_max (List.mem_map.mpr ⟨_, hp, rfl⟩))))

end GroupEqWord

/-- Syntactic relational constraint atom `R[rel](args)` in group equations. -/
@[ext]
structure GroupRelAtom (ι : Type*) where
  /-- Index into the relation list. -/
  rel : ℕ
  /-- Argument words passed to the relation. -/
  args : List (GroupEqWord ι)

namespace GroupRelAtom

/-- Canonical product equivalence for `GroupRelAtom`. -/
def equivProd (ι : Type*) : GroupRelAtom ι ≃ ℕ × List (GroupEqWord ι) :=
  ⟨fun a ↦ (a.rel, a.args), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical `Primcodable` instance on `GroupRelAtom ι`. -/
instance instPrimcodable {ι : Type*} [Primcodable ι] : Primcodable (GroupRelAtom ι) :=
  Primcodable.ofEquiv _ (equivProd ι)

/-- Primitive recursiveness of `GroupRelAtom.mk`. -/
theorem primrec₂_mk {ι : Type*} [Primcodable ι] :
    Primrec₂ (GroupRelAtom.mk : ℕ → List (GroupEqWord ι) → GroupRelAtom ι) :=
  Primrec₂.mk <| (Primrec.of_equiv_symm (e := equivProd ι)).comp Primrec.id

/-- Primitive recursiveness of `GroupRelAtom.rel`. -/
theorem primrec_rel {ι : Type*} [Primcodable ι] : Primrec (GroupRelAtom.rel (ι := ι)) :=
  Primrec.fst.comp (Primrec.of_equiv (e := equivProd ι))

/-- Primitive recursiveness of `GroupRelAtom.args`. -/
theorem primrec_args {ι : Type*} [Primcodable ι] : Primrec (GroupRelAtom.args (ι := ι)) :=
  Primrec.snd.comp (Primrec.of_equiv (e := equivProd ι))

/-- Satisfaction of a relational atom `a` under `σ` in `(P, R)` (`False` on invalid index/arity). -/
def Satisfies {G ι : Type*} [Group G] (P : Group.Generators G ι) (R : List (RelSpec G))
    (a : GroupRelAtom ι) (σ : ℕ → G) : Prop :=
  match R[a.rel]? with
  | none => False
  | some ⟨n, S⟩ => ∃ h : a.args.length = n,
      S (fun i : Fin n ↦ GroupEqWord.eval P σ (a.args[i.1]'(h ▸ i.2)))

/-- Definitional unfolding of `GroupRelAtom.Satisfies`. -/
theorem satisfies_def {G ι : Type*} [Group G] (P : Group.Generators G ι) (R : List (RelSpec G))
    (a : GroupRelAtom ι) (σ : ℕ → G) : a.Satisfies P R σ = (match R[a.rel]? with
    | none => False
    | some ⟨n, S⟩ => ∃ h : a.args.length = n,
        S (fun i : Fin n ↦ GroupEqWord.eval P σ (a.args[i.1]'(h ▸ i.2)))) := rfl

/-- Rename variable indices inside a `GroupRelAtom`. -/
def renameVars {ι : Type*} (f : ℕ → ℕ) (a : GroupRelAtom ι) : GroupRelAtom ι :=
  ⟨a.rel, a.args.map (GroupEqWord.renameVars f)⟩

/-- Definitional unfolding of `GroupRelAtom.renameVars`. -/
theorem renameVars_def {ι : Type*} (f : ℕ → ℕ) (a : GroupRelAtom ι) :
    a.renameVars f = ⟨a.rel, a.args.map (GroupEqWord.renameVars f)⟩ := rfl

/-- Satisfaction of a variable-renamed `GroupRelAtom`. -/
@[simp, grind =]
theorem satisfies_renameVars {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (R : List (RelSpec G)) (f : ℕ → ℕ) (a : GroupRelAtom ι) (σ : ℕ → G) :
    (a.renameVars f).Satisfies P R σ ↔ a.Satisfies P R (σ ∘ f) := by
  simp only [satisfies_def, renameVars_def]
  cases R[a.rel]? with
  | none => rfl
  | some sp => rcases sp with ⟨n, S⟩; simp [GroupEqWord.eval_renameVars]

/-- Strict upper bound on all variable indices occurring in `a`. -/
def varBound {ι : Type*} [Primcodable ι] (a : GroupRelAtom ι) : ℕ :=
  (a.args.map GroupEqWord.varBound).foldr max 0

/-- Definitional unfolding of `GroupRelAtom.varBound`. -/
theorem varBound_def {ι : Type*} [Primcodable ι] (a : GroupRelAtom ι) :
    a.varBound = (a.args.map GroupEqWord.varBound).foldr max 0 := rfl

/-- Atom satisfaction depends only on variable values below `a.varBound`. -/
theorem satisfies_congr_lt {G ι : Type*} [Group G] [Primcodable ι] (P : Group.Generators G ι)
    (R : List (RelSpec G)) {σ₁ σ₂ : ℕ → G} {a : GroupRelAtom ι}
    (h : ∀ v < a.varBound, σ₁ v = σ₂ v) : a.Satisfies P R σ₁ ↔ a.Satisfies P R σ₂ := by
  simp only [satisfies_def]
  cases R[a.rel]? with
  | none => rfl
  | some sp =>
    rcases sp with ⟨n, S⟩
    refine exists_congr fun hlen ↦ ?_
    have hfun : (fun i : Fin n ↦ GroupEqWord.eval P σ₁ (a.args[i.1]'(hlen ▸ i.2))) =
        (fun i : Fin n ↦ GroupEqWord.eval P σ₂ (a.args[i.1]'(hlen ▸ i.2))) := by
      ext i; refine GroupEqWord.eval_congr_lt P fun v hv ↦ h v (lt_of_lt_of_le hv ?_)
      exact varBound_def a ▸ le_foldr_max (List.mem_map.mpr ⟨_, List.getElem_mem (hlen ▸ i.2), rfl⟩)
    rw [hfun]

end GroupRelAtom

/-- Conjunction system of group equations `w = 1` and relational atoms. -/
@[ext]
structure GroupEqClause (ι : Type*) where
  /-- Word equations `w = 1`. -/
  eqs : List (GroupEqWord ι)
  /-- Relational constraint atoms. -/
  atoms : List (GroupRelAtom ι)

namespace GroupEqClause

/-- Canonical product equivalence for `GroupEqClause`. -/
def equivProd (ι : Type*) :
    GroupEqClause ι ≃ List (GroupEqWord ι) × List (GroupRelAtom ι) :=
  ⟨fun c ↦ (c.eqs, c.atoms), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical `Primcodable` instance on `GroupEqClause ι`. -/
instance instPrimcodable {ι : Type*} [Primcodable ι] : Primcodable (GroupEqClause ι) :=
  Primcodable.ofEquiv _ (equivProd ι)

/-- Primitive recursiveness of `GroupEqClause.mk`. -/
theorem primrec₂_mk {ι : Type*} [Primcodable ι] :
    Primrec₂ (GroupEqClause.mk : List (GroupEqWord ι) → List (GroupRelAtom ι) → GroupEqClause ι) :=
  Primrec₂.mk <| (Primrec.of_equiv_symm (e := equivProd ι)).comp Primrec.id

/-- Primitive recursiveness of `GroupEqClause.eqs`. -/
theorem primrec_eqs {ι : Type*} [Primcodable ι] : Primrec (GroupEqClause.eqs (ι := ι)) :=
  Primrec.fst.comp (Primrec.of_equiv (e := equivProd ι))

/-- Primitive recursiveness of `GroupEqClause.atoms`. -/
theorem primrec_atoms {ι : Type*} [Primcodable ι] : Primrec (GroupEqClause.atoms (ι := ι)) :=
  Primrec.snd.comp (Primrec.of_equiv (e := equivProd ι))

/-- Satisfaction of a `GroupEqClause` under valuation `σ : ℕ → G`. -/
def Satisfies {G ι : Type*} [Group G] (P : Group.Generators G ι) (R : List (RelSpec G))
    (c : GroupEqClause ι) (σ : ℕ → G) : Prop :=
  (∀ w ∈ c.eqs, GroupEqWord.eval P σ w = 1) ∧ (∀ a ∈ c.atoms, a.Satisfies P R σ)

/-- Definitional unfolding of `GroupEqClause.Satisfies`. -/
theorem satisfies_def {G ι : Type*} [Group G] (P : Group.Generators G ι) (R : List (RelSpec G))
    (c : GroupEqClause ι) (σ : ℕ → G) : c.Satisfies P R σ =
    ((∀ w ∈ c.eqs, GroupEqWord.eval P σ w = 1) ∧ (∀ a ∈ c.atoms, a.Satisfies P R σ)) := rfl

/-- Characterization of `GroupEqClause.Satisfies`. -/
@[simp, grind =] theorem satisfies_iff {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (R : List (RelSpec G)) (c : GroupEqClause ι) (σ : ℕ → G) : c.Satisfies P R σ ↔
    (∀ w ∈ c.eqs, GroupEqWord.eval P σ w = 1) ∧ (∀ a ∈ c.atoms, a.Satisfies P R σ) := Iff.rfl

/-- Satisfiability of a `GroupEqClause` in `(P, R)`. -/
def IsSatisfiable {G ι : Type*} [Group G] (P : Group.Generators G ι) (R : List (RelSpec G))
    (c : GroupEqClause ι) : Prop := ∃ σ : ℕ → G, c.Satisfies P R σ

/-- Definitional unfolding of `GroupEqClause.IsSatisfiable`. -/
theorem isSatisfiable_def {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (R : List (RelSpec G)) (c : GroupEqClause ι) :
    c.IsSatisfiable P R = ∃ σ : ℕ → G, c.Satisfies P R σ := rfl

/-- Characterization of `GroupEqClause.IsSatisfiable`. -/
@[simp, grind =] theorem isSatisfiable_iff {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (R : List (RelSpec G)) (c : GroupEqClause ι) :
    c.IsSatisfiable P R ↔ ∃ σ : ℕ → G, c.Satisfies P R σ := Iff.rfl

/-- Rename variable indices inside a `GroupEqClause`. -/
def renameVars {ι : Type*} (f : ℕ → ℕ) (c : GroupEqClause ι) : GroupEqClause ι :=
  ⟨c.eqs.map (GroupEqWord.renameVars f), c.atoms.map (GroupRelAtom.renameVars f)⟩

/-- Definitional unfolding of `GroupEqClause.renameVars`. -/
theorem renameVars_def {ι : Type*} (f : ℕ → ℕ) (c : GroupEqClause ι) : c.renameVars f =
    ⟨c.eqs.map (GroupEqWord.renameVars f), c.atoms.map (GroupRelAtom.renameVars f)⟩ := rfl

/-- Satisfaction of a variable-renamed `GroupEqClause`. -/
@[grind =] theorem satisfies_renameVars {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (R : List (RelSpec G)) (f : ℕ → ℕ) (c : GroupEqClause ι) (σ : ℕ → G) :
    (c.renameVars f).Satisfies P R σ ↔ c.Satisfies P R (σ ∘ f) := by simp [renameVars_def]

/-- Strict upper bound on all variable indices occurring in `c`. -/
def varBound {ι : Type*} [Primcodable ι] (c : GroupEqClause ι) : ℕ :=
  max ((c.eqs.map GroupEqWord.varBound).foldr max 0)
    ((c.atoms.map GroupRelAtom.varBound).foldr max 0)

/-- Definitional unfolding of `GroupEqClause.varBound`. -/
theorem varBound_def {ι : Type*} [Primcodable ι] (c : GroupEqClause ι) :
    c.varBound = max ((c.eqs.map GroupEqWord.varBound).foldr max 0)
      ((c.atoms.map GroupRelAtom.varBound).foldr max 0) := rfl

/-- Clause satisfaction depends only on variable values below `c.varBound`. -/
theorem satisfies_congr_lt {G ι : Type*} [Group G] [Primcodable ι] (P : Group.Generators G ι)
    (R : List (RelSpec G)) {σ₁ σ₂ : ℕ → G} {c : GroupEqClause ι}
    (h : ∀ v < c.varBound, σ₁ v = σ₂ v) : c.Satisfies P R σ₁ ↔ c.Satisfies P R σ₂ := by
  have heqs : ∀ w ∈ c.eqs, GroupEqWord.eval P σ₁ w = GroupEqWord.eval P σ₂ w := fun w hw ↦
    GroupEqWord.eval_congr_lt P fun v hv ↦ h v (lt_of_lt_of_le hv <|
      (le_foldr_max (List.mem_map.mpr ⟨w, hw, rfl⟩)).trans (le_max_left _ _))
  have hatoms : ∀ a ∈ c.atoms, a.Satisfies P R σ₁ ↔ a.Satisfies P R σ₂ := fun a ha ↦
    GroupRelAtom.satisfies_congr_lt P R fun v hv ↦ h v (lt_of_lt_of_le hv <|
      (le_foldr_max (List.mem_map.mpr ⟨a, ha, rfl⟩)).trans (le_max_right _ _))
  simp only [satisfies_def]
  exact and_congr
    ⟨fun h1 w hw ↦ heqs w hw ▸ h1 w hw, fun h2 w hw ↦ (heqs w hw).symm ▸ h2 w hw⟩
    ⟨fun h1 a ha ↦ (hatoms a ha).mp (h1 a ha), fun h2 a ha ↦ (hatoms a ha).mpr (h2 a ha)⟩

end GroupEqClause

/-- Positive-existential formula (disjunction of finite conjunction systems) over group words and
relations. -/
abbrev GroupEqFormula (ι : Type*) := List (GroupEqClause ι)

namespace GroupEqFormula

/-- Satisfaction of a `GroupEqFormula` under valuation `σ : ℕ → G`. -/
def Satisfies {G ι : Type*} [Group G] (P : Group.Generators G ι) (R : List (RelSpec G))
    (f : GroupEqFormula ι) (σ : ℕ → G) : Prop := ∃ c ∈ f, c.Satisfies P R σ

/-- Definitional unfolding of `GroupEqFormula.Satisfies`. -/
theorem satisfies_def {G ι : Type*} [Group G] (P : Group.Generators G ι) (R : List (RelSpec G))
    (f : GroupEqFormula ι) (σ : ℕ → G) : Satisfies P R f σ = ∃ c ∈ f, c.Satisfies P R σ := rfl

@[simp, grind =] theorem satisfies_iff {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (R : List (RelSpec G)) (f : GroupEqFormula ι) (σ : ℕ → G) :
    Satisfies P R f σ ↔ ∃ c ∈ f, c.Satisfies P R σ := Iff.rfl

/-- Satisfiability of a `GroupEqFormula` in `(P, R)`. -/
def IsSatisfiable {G ι : Type*} [Group G] (P : Group.Generators G ι) (R : List (RelSpec G))
    (f : GroupEqFormula ι) : Prop := ∃ σ : ℕ → G, Satisfies P R f σ

/-- Definitional unfolding of `GroupEqFormula.IsSatisfiable`. -/
theorem isSatisfiable_def {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (R : List (RelSpec G)) (f : GroupEqFormula ι) :
    IsSatisfiable P R f = ∃ σ : ℕ → G, Satisfies P R f σ := rfl

@[simp, grind =] theorem isSatisfiable_iff {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (R : List (RelSpec G)) (f : GroupEqFormula ι) :
    IsSatisfiable P R f ↔ ∃ σ : ℕ → G, Satisfies P R f σ := Iff.rfl

theorem isSatisfiable_iff_exists_mem {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (R : List (RelSpec G)) (f : GroupEqFormula ι) :
    IsSatisfiable P R f ↔ ∃ c ∈ f, c.IsSatisfiable P R := by
  simp only [isSatisfiable_def, satisfies_def, GroupEqClause.isSatisfiable_def]
  exact ⟨fun ⟨σ, c, hc, hsat⟩ ↦ ⟨c, hc, σ, hsat⟩, fun ⟨c, hc, σ, hsat⟩ ↦ ⟨σ, c, hc, hsat⟩⟩

/-- Conjunction of two `GroupEqFormula`s by distributing clauses over disjunction. -/
def and {ι : Type*} (f₁ f₂ : GroupEqFormula ι) : GroupEqFormula ι :=
  f₁.flatMap fun c₁ ↦ f₂.map fun c₂ ↦ ⟨c₁.eqs ++ c₂.eqs, c₁.atoms ++ c₂.atoms⟩

/-- Definitional unfolding of `GroupEqFormula.and`. -/
theorem and_def {ι : Type*} (f₁ f₂ : GroupEqFormula ι) : and f₁ f₂ =
    f₁.flatMap fun c₁ ↦ f₂.map fun c₂ ↦ ⟨c₁.eqs ++ c₂.eqs, c₁.atoms ++ c₂.atoms⟩ := rfl

@[grind =] theorem satisfies_and {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (R : List (RelSpec G)) (f₁ f₂ : GroupEqFormula ι) (σ : ℕ → G) :
    Satisfies P R (and f₁ f₂) σ ↔ Satisfies P R f₁ σ ∧ Satisfies P R f₂ σ := by
  simp only [satisfies_def, and_def, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, heqs, hatoms⟩
    exact ⟨⟨c₁, hc₁, fun w hw ↦ heqs w (by simp [hw]), fun a ha ↦ hatoms a (by simp [ha])⟩,
      ⟨c₂, hc₂, fun w hw ↦ heqs w (by simp [hw]), fun a ha ↦ hatoms a (by simp [ha])⟩⟩
  · rintro ⟨⟨c₁, hc₁, he₁, ha₁⟩, ⟨c₂, hc₂, he₂, ha₂⟩⟩
    refine ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, fun w hw ↦ ?_, fun a ha ↦ ?_⟩
    · rcases List.mem_append.mp hw with hw | hw <;> [exact he₁ w hw; exact he₂ w hw]
    · rcases List.mem_append.mp ha with ha | ha <;> [exact ha₁ a ha; exact ha₂ a ha]

/-- Rename variable indices inside a `GroupEqFormula`. -/
def renameVars {ι : Type*} (f : ℕ → ℕ) (Φ : GroupEqFormula ι) : GroupEqFormula ι :=
  Φ.map (GroupEqClause.renameVars f)

/-- Definitional unfolding of `GroupEqFormula.renameVars`. -/
theorem renameVars_def {ι : Type*} (f : ℕ → ℕ) (Φ : GroupEqFormula ι) :
    renameVars f Φ = Φ.map (GroupEqClause.renameVars f) := rfl

@[grind =] theorem satisfies_renameVars {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (R : List (RelSpec G)) (f : ℕ → ℕ) (Φ : GroupEqFormula ι) (σ : ℕ → G) :
    Satisfies P R (renameVars f Φ) σ ↔ Satisfies P R Φ (σ ∘ f) := by
  simp only [satisfies_def, renameVars_def, List.mem_map, exists_exists_and_eq_and,
    GroupEqClause.satisfies_renameVars]

/-- Strict upper bound on all variable indices occurring in `Φ`. -/
def varBound {ι : Type*} [Primcodable ι] (Φ : GroupEqFormula ι) : ℕ :=
  (Φ.map GroupEqClause.varBound).foldr max 0

/-- Definitional unfolding of `GroupEqFormula.varBound`. -/
theorem varBound_def {ι : Type*} [Primcodable ι] (Φ : GroupEqFormula ι) :
    varBound Φ = (Φ.map GroupEqClause.varBound).foldr max 0 := rfl

theorem satisfies_congr_lt {G ι : Type*} [Group G] [Primcodable ι] (P : Group.Generators G ι)
    (R : List (RelSpec G)) {σ₁ σ₂ : ℕ → G} {Φ : GroupEqFormula ι}
    (h : ∀ v < varBound Φ, σ₁ v = σ₂ v) : Satisfies P R Φ σ₁ ↔ Satisfies P R Φ σ₂ := by
  simp only [satisfies_def]
  refine exists_congr fun c ↦ and_congr_right fun hc ↦ GroupEqClause.satisfies_congr_lt P R ?_
  exact fun v hv ↦ h v (lt_of_lt_of_le hv
    (varBound_def Φ ▸ le_foldr_max (List.mem_map.mpr ⟨c, hc, rfl⟩)))

end GroupEqFormula

/-- Decidability of the Diophantine problem of `G` with generating family `P` and relations `R`. -/
def IsDecidableDP {G ι : Type*} [Group G] [Primcodable ι] (P : Group.Generators G ι)
    (R : List (RelSpec G)) : Prop :=
  ComputablePred fun c : GroupEqClause ι ↦ c.IsSatisfiable P R

/-- Definitional unfolding of `IsDecidableDP`. -/
theorem isDecidableDP_def {G ι : Type*} [Group G] [Primcodable ι] (P : Group.Generators G ι)
    (R : List (RelSpec G)) :
    IsDecidableDP P R = ComputablePred fun c : GroupEqClause ι ↦ c.IsSatisfiable P R := rfl

@[simp, grind =] theorem isDecidableDP_iff {G ι : Type*} [Group G] [Primcodable ι]
    (P : Group.Generators G ι) (R : List (RelSpec G)) :
    IsDecidableDP P R ↔ ComputablePred fun c : GroupEqClause ι ↦ c.IsSatisfiable P R := Iff.rfl

/-- Deciding clause satisfiability is equivalent to deciding formula satisfiability. -/
theorem isDecidableDP_iff_formula {G ι : Type*} [Group G] [Primcodable ι]
    (P : Group.Generators G ι) (R : List (RelSpec G)) :
    IsDecidableDP P R ↔
      ComputablePred fun f : GroupEqFormula ι ↦ GroupEqFormula.IsSatisfiable P R f :=
  computablePred_formula_iff.trans
    ⟨fun h ↦ h.of_eq fun f ↦ (GroupEqFormula.isSatisfiable_iff_exists_mem P R f).symm,
     fun h ↦ h.of_eq fun f ↦ GroupEqFormula.isSatisfiable_iff_exists_mem P R f⟩

/-- Canonical binary abelianisation-equality relation `Abelianization.of x = Abelianization.of y`
on a group `G`. -/
def abelianPredSpec (G : Type*) [Group G] : List (RelSpec G) :=
  [⟨2, fun v ↦ Group.Abelianization.of (v 0) = Group.Abelianization.of (v 1)⟩]

/-- Definitional unfolding of `abelianPredSpec`. -/
theorem abelianPredSpec_def (G : Type*) [Group G] :
    abelianPredSpec G = [⟨2, fun v ↦ Group.Abelianization.of (v 0) =
      Group.Abelianization.of (v 1)⟩] := rfl

/-- Decidability of the Diophantine problem with abelianisation constraints (`DP(G, ab)`) relative
to generating family `P`. -/
def IsDecidableDPAb {G ι : Type*} [Group G] [Primcodable ι] (P : Group.Generators G ι) : Prop :=
  IsDecidableDP P (abelianPredSpec G)

/-- Definitional unfolding of `IsDecidableDPAb`. -/
theorem isDecidableDPAb_def {G ι : Type*} [Group G] [Primcodable ι] (P : Group.Generators G ι) :
    IsDecidableDPAb P = IsDecidableDP P (abelianPredSpec G) := rfl

@[simp, grind =] theorem isDecidableDPAb_iff {G ι : Type*} [Group G] [Primcodable ι]
    (P : Group.Generators G ι) : IsDecidableDPAb P ↔ IsDecidableDP P (abelianPredSpec G) := Iff.rfl

private lemma isDecidableDP_of_generators {G ι₁ ι₂ : Type*} [Group G] [Finite ι₁] [Primcodable ι₁]
    [Primcodable ι₂] (P₁ : Group.Generators G ι₁) (P₂ : Group.Generators G ι₂)
    (R : List (RelSpec G)) (hP₂ : IsDecidableDP P₂ R) : IsDecidableDP P₁ R := by
  choose w hw using fun a : ι₁ ↦ P₂.lift_surjective (P₁.val a)
  let g : ι₁ ⊕ ℕ → FreeGroup (ι₂ ⊕ ℕ) :=
    Sum.elim (fun a ↦ FreeGroup.map Sum.inl (w a)) (fun v ↦ FreeGroup.of (Sum.inr v))
  have hg : Computable g :=
    (Computable.sumCasesOn Computable.id
      ((primrec_of_finite (fun a ↦ FreeGroup.map Sum.inl (w a))).to_comp.comp Computable.snd).to₂
      ((FreeGroup.computable_of.comp Primrec.sumInr.to_comp).comp Computable.snd).to₂).of_eq
      fun x ↦ by cases x <;> rfl
  let trW : GroupEqWord ι₁ →* GroupEqWord ι₂ := FreeGroup.lift g
  let trA : GroupRelAtom ι₁ → GroupRelAtom ι₂ := fun a ↦ ⟨a.rel, a.args.map trW⟩
  let trC : GroupEqClause ι₁ → GroupEqClause ι₂ := fun c ↦ ⟨c.eqs.map trW, c.atoms.map trA⟩
  have htrW : Computable trW := FreeGroup.computable_lift hg
  have htrA : Computable trA := GroupRelAtom.primrec₂_mk.to_comp.comp
    GroupRelAtom.primrec_rel.to_comp
    (Computable.list_map GroupRelAtom.primrec_args.to_comp (htrW.comp Computable.snd).to₂)
  have htrC : Computable trC := GroupEqClause.primrec₂_mk.to_comp.comp
    (Computable.list_map GroupEqClause.primrec_eqs.to_comp (htrW.comp Computable.snd).to₂)
    (Computable.list_map GroupEqClause.primrec_atoms.to_comp (htrA.comp Computable.snd).to₂)
  have heval (σ : ℕ → G) (u : GroupEqWord ι₁) :
      GroupEqWord.eval P₂ σ (trW u) = GroupEqWord.eval P₁ σ u := by
    change ((FreeGroup.lift (Sum.elim P₂.val σ)).comp (FreeGroup.lift g)) u =
      (FreeGroup.lift (Sum.elim P₁.val σ)) u
    congr 1; ext x; cases x with
    | inl a =>
      simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, g, Sum.elim_inl]
      rw [← hw a]
      change ((FreeGroup.lift (Sum.elim P₂.val σ)).comp (FreeGroup.map Sum.inl)) (w a) =
        P₂.lift (w a)
      congr 1; ext b; simp [FreeGroup.map.of]
    | inr v => simp [g]
  refine ComputablePred.computable_of_manyOneReducible ⟨trC, htrC, fun c ↦ ?_⟩ hP₂
  have hatom (a : GroupRelAtom ι₁) (σ : ℕ → G) : (trA a).Satisfies P₂ R σ ↔ a.Satisfies P₁ R σ := by
    simp only [GroupRelAtom.satisfies_def, trA]
    cases R[a.rel]? with | none => rfl | some sp => rcases sp with ⟨n, S⟩; simp [heval]
  exact exists_congr fun σ ↦ by
    simp only [GroupEqClause.satisfies_def, trC, List.mem_map, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, heval, hatom]

/-- Generating-set invariance: decidability of `DP(G, R)` is invariant across finite generating
families. -/
theorem isDecidableDP_iff_of_generators {G ι₁ ι₂ : Type*} [Group G] [Finite ι₁] [Primcodable ι₁]
    [Finite ι₂] [Primcodable ι₂] (P₁ : Group.Generators G ι₁) (P₂ : Group.Generators G ι₂)
    (R : List (RelSpec G)) : IsDecidableDP P₁ R ↔ IsDecidableDP P₂ R :=
  ⟨fun h ↦ isDecidableDP_of_generators P₂ P₁ R h, fun h ↦ isDecidableDP_of_generators P₁ P₂ R h⟩

/-- Generating-set invariance for `IsDecidableDPAb`. -/
theorem isDecidableDPAb_iff_of_generators {G ι₁ ι₂ : Type*} [Group G] [Finite ι₁] [Primcodable ι₁]
    [Finite ι₂] [Primcodable ι₂] (P₁ : Group.Generators G ι₁) (P₂ : Group.Generators G ι₂) :
    IsDecidableDPAb P₁ ↔ IsDecidableDPAb P₂ :=
  isDecidableDP_iff_of_generators P₁ P₂ (abelianPredSpec G)

/-! ### 2. Monoid Equations with Relations -/

/-- Syntactic monoid words over generator constants `ι` and variable indices `ℕ`. -/
abbrev MonoidEqWord (ι : Type*) := FreeMonoid (ι ⊕ ℕ)

namespace MonoidEqWord

/-- Evaluate a syntactic monoid word in `M` along `P : ι → M` and `σ : ℕ → M`. -/
def eval {M ι : Type*} [Monoid M] (P : ι → M) (σ : ℕ → M) (w : MonoidEqWord ι) : M :=
  FreeMonoid.lift (Sum.elim P σ) w

/-- Definitional unfolding of `MonoidEqWord.eval`. -/
theorem eval_def {M ι : Type*} [Monoid M] (P : ι → M) (σ : ℕ → M) (w : MonoidEqWord ι) :
    eval P σ w = FreeMonoid.lift (Sum.elim P σ) w := rfl

@[simp, grind =] theorem eval_one {M ι : Type*} [Monoid M] (P : ι → M) (σ : ℕ → M) :
    eval P σ (1 : MonoidEqWord ι) = 1 := map_one _

@[simp, grind =] theorem eval_mul {M ι : Type*} [Monoid M] (P : ι → M) (σ : ℕ → M)
    (u v : MonoidEqWord ι) : eval P σ (u * v) = eval P σ u * eval P σ v := map_mul _ u v

@[simp, grind =] theorem eval_of_inl {M ι : Type*} [Monoid M] (P : ι → M) (σ : ℕ → M) (i : ι) :
    eval P σ (FreeMonoid.of (.inl i)) = P i := rfl

@[simp, grind =] theorem eval_of_inr {M ι : Type*} [Monoid M] (P : ι → M) (σ : ℕ → M) (v : ℕ) :
    eval P σ (FreeMonoid.of (.inr v)) = σ v := rfl

end MonoidEqWord

/-- Syntactic relational constraint atom `R[rel](args)` in monoid equations. -/
@[ext]
structure MonoidRelAtom (ι : Type*) where
  /-- Index into the relation list. -/
  rel : ℕ
  /-- Argument words passed to the relation. -/
  args : List (MonoidEqWord ι)

namespace MonoidRelAtom

/-- Canonical product equivalence for `MonoidRelAtom`. -/
def equivProd (ι : Type*) : MonoidRelAtom ι ≃ ℕ × List (MonoidEqWord ι) :=
  ⟨fun a ↦ (a.rel, a.args), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical `Primcodable` instance on `MonoidRelAtom ι`. -/
instance instPrimcodable {ι : Type*} [Primcodable ι] : Primcodable (MonoidRelAtom ι) :=
  Primcodable.ofEquiv _ (equivProd ι)

/-- Satisfaction of a monoid relational atom `a` under valuation `σ`. -/
def Satisfies {M ι : Type*} [Monoid M] (P : ι → M) (R : List (RelSpec M))
    (a : MonoidRelAtom ι) (σ : ℕ → M) : Prop :=
  match R[a.rel]? with
  | none => False
  | some ⟨n, S⟩ => ∃ h : a.args.length = n,
      S (fun i : Fin n ↦ MonoidEqWord.eval P σ (a.args[i.1]'(h ▸ i.2)))

/-- Definitional unfolding of `MonoidRelAtom.Satisfies`. -/
theorem satisfies_def {M ι : Type*} [Monoid M] (P : ι → M) (R : List (RelSpec M))
    (a : MonoidRelAtom ι) (σ : ℕ → M) : a.Satisfies P R σ = (match R[a.rel]? with
    | none => False
    | some ⟨n, S⟩ => ∃ h : a.args.length = n,
        S (fun i : Fin n ↦ MonoidEqWord.eval P σ (a.args[i.1]'(h ▸ i.2)))) := rfl

end MonoidRelAtom

/-- Conjunction system of monoid word equations `u = v` and relational atoms. -/
@[ext]
structure MonoidEqClause (ι : Type*) where
  /-- Word equations `u = v`. -/
  eqs : List (MonoidEqWord ι × MonoidEqWord ι)
  /-- Relational constraint atoms. -/
  atoms : List (MonoidRelAtom ι)

namespace MonoidEqClause

/-- Canonical product equivalence for `MonoidEqClause`. -/
def equivProd (ι : Type*) :
    MonoidEqClause ι ≃ List (MonoidEqWord ι × MonoidEqWord ι) × List (MonoidRelAtom ι) :=
  ⟨fun c ↦ (c.eqs, c.atoms), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical `Primcodable` instance on `MonoidEqClause ι`. -/
instance instPrimcodable {ι : Type*} [Primcodable ι] : Primcodable (MonoidEqClause ι) :=
  Primcodable.ofEquiv _ (equivProd ι)

/-- Satisfaction of a `MonoidEqClause` under valuation `σ : ℕ → M`. -/
def Satisfies {M ι : Type*} [Monoid M] (P : ι → M) (R : List (RelSpec M))
    (c : MonoidEqClause ι) (σ : ℕ → M) : Prop :=
  (∀ p ∈ c.eqs, MonoidEqWord.eval P σ p.1 = MonoidEqWord.eval P σ p.2) ∧
    (∀ a ∈ c.atoms, a.Satisfies P R σ)

/-- Definitional unfolding of `MonoidEqClause.Satisfies`. -/
theorem satisfies_def {M ι : Type*} [Monoid M] (P : ι → M) (R : List (RelSpec M))
    (c : MonoidEqClause ι) (σ : ℕ → M) : c.Satisfies P R σ =
    ((∀ p ∈ c.eqs, MonoidEqWord.eval P σ p.1 = MonoidEqWord.eval P σ p.2) ∧
      (∀ a ∈ c.atoms, a.Satisfies P R σ)) := rfl

/-- Characterization of `MonoidEqClause.Satisfies`. -/
@[simp, grind =] theorem satisfies_iff {M ι : Type*} [Monoid M] (P : ι → M)
    (R : List (RelSpec M)) (c : MonoidEqClause ι) (σ : ℕ → M) : c.Satisfies P R σ ↔
    (∀ p ∈ c.eqs, MonoidEqWord.eval P σ p.1 = MonoidEqWord.eval P σ p.2) ∧
      (∀ a ∈ c.atoms, a.Satisfies P R σ) := Iff.rfl

/-- Satisfiability of a `MonoidEqClause` in `(P, R)`. -/
def IsSatisfiable {M ι : Type*} [Monoid M] (P : ι → M) (R : List (RelSpec M))
    (c : MonoidEqClause ι) : Prop := ∃ σ : ℕ → M, c.Satisfies P R σ

/-- Definitional unfolding of `MonoidEqClause.IsSatisfiable`. -/
theorem isSatisfiable_def {M ι : Type*} [Monoid M] (P : ι → M) (R : List (RelSpec M))
    (c : MonoidEqClause ι) : c.IsSatisfiable P R = ∃ σ : ℕ → M, c.Satisfies P R σ := rfl

/-- Characterization of `MonoidEqClause.IsSatisfiable`. -/
@[simp, grind =] theorem isSatisfiable_iff {M ι : Type*} [Monoid M] (P : ι → M)
    (R : List (RelSpec M)) (c : MonoidEqClause ι) :
    c.IsSatisfiable P R ↔ ∃ σ : ℕ → M, c.Satisfies P R σ := Iff.rfl

end MonoidEqClause

/-- Positive-existential formula (disjunction of monoid equation clauses). -/
abbrev MonoidEqFormula (ι : Type*) := List (MonoidEqClause ι)

namespace MonoidEqFormula

/-- Satisfaction of a `MonoidEqFormula` under valuation `σ : ℕ → M`. -/
def Satisfies {M ι : Type*} [Monoid M] (P : ι → M) (R : List (RelSpec M))
    (f : MonoidEqFormula ι) (σ : ℕ → M) : Prop := ∃ c ∈ f, c.Satisfies P R σ

/-- Definitional unfolding of `MonoidEqFormula.Satisfies`. -/
theorem satisfies_def {M ι : Type*} [Monoid M] (P : ι → M) (R : List (RelSpec M))
    (f : MonoidEqFormula ι) (σ : ℕ → M) : Satisfies P R f σ = ∃ c ∈ f, c.Satisfies P R σ := rfl

@[simp, grind =] theorem satisfies_iff {M ι : Type*} [Monoid M] (P : ι → M)
    (R : List (RelSpec M)) (f : MonoidEqFormula ι) (σ : ℕ → M) :
    Satisfies P R f σ ↔ ∃ c ∈ f, c.Satisfies P R σ := Iff.rfl

/-- Satisfiability of a `MonoidEqFormula` in `(P, R)`. -/
def IsSatisfiable {M ι : Type*} [Monoid M] (P : ι → M) (R : List (RelSpec M))
    (f : MonoidEqFormula ι) : Prop := ∃ σ : ℕ → M, Satisfies P R f σ

/-- Definitional unfolding of `MonoidEqFormula.IsSatisfiable`. -/
theorem isSatisfiable_def {M ι : Type*} [Monoid M] (P : ι → M) (R : List (RelSpec M))
    (f : MonoidEqFormula ι) : IsSatisfiable P R f = ∃ σ : ℕ → M, Satisfies P R f σ := rfl

@[simp, grind =] theorem isSatisfiable_iff {M ι : Type*} [Monoid M] (P : ι → M)
    (R : List (RelSpec M)) (f : MonoidEqFormula ι) :
    IsSatisfiable P R f ↔ ∃ σ : ℕ → M, Satisfies P R f σ := Iff.rfl

theorem isSatisfiable_iff_exists_mem {M ι : Type*} [Monoid M] (P : ι → M) (R : List (RelSpec M))
    (f : MonoidEqFormula ι) : IsSatisfiable P R f ↔ ∃ c ∈ f, c.IsSatisfiable P R := by
  simp only [isSatisfiable_def, satisfies_def, MonoidEqClause.isSatisfiable_def]
  exact ⟨fun ⟨σ, c, hc, hsat⟩ ↦ ⟨c, hc, σ, hsat⟩, fun ⟨c, hc, σ, hsat⟩ ↦ ⟨σ, c, hc, hsat⟩⟩

end MonoidEqFormula

/-- Decidability of the monoid Diophantine problem of `M` relative to `P` and `R`. -/
def IsDecidableMonoidDP {M ι : Type*} [Monoid M] [Primcodable ι] (P : ι → M)
    (R : List (RelSpec M)) : Prop := ComputablePred fun c : MonoidEqClause ι ↦ c.IsSatisfiable P R

/-- Definitional unfolding of `IsDecidableMonoidDP`. -/
theorem isDecidableMonoidDP_def {M ι : Type*} [Monoid M] [Primcodable ι] (P : ι → M)
    (R : List (RelSpec M)) :
    IsDecidableMonoidDP P R = ComputablePred fun c : MonoidEqClause ι ↦ c.IsSatisfiable P R := rfl

@[simp, grind =] theorem isDecidableMonoidDP_iff {M ι : Type*} [Monoid M] [Primcodable ι]
    (P : ι → M) (R : List (RelSpec M)) :
    IsDecidableMonoidDP P R ↔ ComputablePred fun c : MonoidEqClause ι ↦ c.IsSatisfiable P R :=
  Iff.rfl

/-- Deciding monoid clause satisfiability is equivalent to deciding formula satisfiability. -/
theorem isDecidableMonoidDP_iff_formula {M ι : Type*} [Monoid M] [Primcodable ι] (P : ι → M)
    (R : List (RelSpec M)) : IsDecidableMonoidDP P R ↔
      ComputablePred fun f : MonoidEqFormula ι ↦ MonoidEqFormula.IsSatisfiable P R f :=
  computablePred_formula_iff.trans
    ⟨fun h ↦ h.of_eq fun f ↦ (MonoidEqFormula.isSatisfiable_iff_exists_mem P R f).symm,
     fun h ↦ h.of_eq fun f ↦ MonoidEqFormula.isSatisfiable_iff_exists_mem P R f⟩

/-! ### 3. Ring Equations with Relations and Hilbert's Tenth Problem over `ℤ` -/

/-- Syntactic ring terms generated by variables `x_i`, integer constants `c : ℤ`, `+`, `*`, `-`. -/
inductive RingEqTerm : Type
  /-- Variable `x_i`. -/
  | var (i : ℕ)
  /-- Integer constant `c : ℤ`. -/
  | const (c : ℤ)
  /-- Sum of two terms. -/
  | add (t₁ t₂ : RingEqTerm)
  /-- Product of two terms. -/
  | mul (t₁ t₂ : RingEqTerm)
  /-- Negation `-t`. -/
  | neg (t : RingEqTerm)
  deriving DecidableEq, Repr

namespace RingEqTerm

/-- Explicit bijection `RingEqTerm → ℕ` via base-5 tag coding and Cantor pairing. -/
def encodeTerm : RingEqTerm → ℕ
  | .var i => 5 * i
  | .const c => 5 * encode c + 1
  | .add t₁ t₂ => 5 * Nat.pair (encodeTerm t₁) (encodeTerm t₂) + 2
  | .mul t₁ t₂ => 5 * Nat.pair (encodeTerm t₁) (encodeTerm t₂) + 3
  | .neg t => 5 * encodeTerm t + 4

/-- Inverse decoder `ℕ → RingEqTerm` for `encodeTerm`. -/
def ofNatTerm (n : ℕ) : RingEqTerm :=
  let q := n / 5; let r := n % 5
  if r = 0 then .var q
  else if r = 1 then .const (Denumerable.ofNat ℤ q)
  else if r = 2 then .add (ofNatTerm q.unpair.1) (ofNatTerm q.unpair.2)
  else if r = 3 then .mul (ofNatTerm q.unpair.1) (ofNatTerm q.unpair.2)
  else .neg (ofNatTerm q)
termination_by n
decreasing_by
  all_goals
    have hq : n / 5 < n := by omega
    first | exact hq | exact (Nat.unpair_left_le _).trans_lt hq |
      exact (Nat.unpair_right_le _).trans_lt hq

@[simp]
theorem encodeTerm_ofNatTerm (n : ℕ) : encodeTerm (ofNatTerm n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [ofNatTerm]
    have hmod : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    have hq : n / 5 < n ∨ n = 0 := by omega
    rcases hmod with h0 | h1 | h2 | h3 | h4
    · simp only [h0, ↓reduceIte, encodeTerm]; omega
    · simp only [h1, one_ne_zero, ↓reduceIte, encodeTerm, Denumerable.encode_ofNat]; omega
    · have hd : n / 5 < n := by omega
      simp only [h2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, encodeTerm,
        ih _ ((Nat.unpair_left_le _).trans_lt hd), ih _ ((Nat.unpair_right_le _).trans_lt hd),
        Nat.pair_unpair]; omega
    · have hd : n / 5 < n := by omega
      simp only [h3, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte,
        encodeTerm, ih _ ((Nat.unpair_left_le _).trans_lt hd),
        ih _ ((Nat.unpair_right_le _).trans_lt hd), Nat.pair_unpair]; omega
    · simp only [h4, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte,
        encodeTerm, ih _ (show n / 5 < n by omega)]; omega

@[simp]
theorem ofNatTerm_encodeTerm (t : RingEqTerm) : ofNatTerm (encodeTerm t) = t := by
  induction t with
  | var i =>
    rw [encodeTerm, ofNatTerm]; simp [show (5 * i) / 5 = i by omega, show (5 * i) % 5 = 0 by omega]
  | const c =>
    rw [encodeTerm, ofNatTerm]
    rw [show (5 * encode c + 1) / 5 = encode c by omega, show (5 * encode c + 1) % 5 = 1 by omega]
    simp only [one_ne_zero, ↓reduceIte, Denumerable.ofNat_encode]
  | add t₁ t₂ ih₁ ih₂ =>
    rw [encodeTerm, ofNatTerm]
    simp [show (5 * Nat.pair (encodeTerm t₁) (encodeTerm t₂) + 2) / 5 =
      Nat.pair (encodeTerm t₁) (encodeTerm t₂) by omega,
      show (5 * Nat.pair (encodeTerm t₁) (encodeTerm t₂) + 2) % 5 = 2 by omega, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ =>
    rw [encodeTerm, ofNatTerm]
    simp [show (5 * Nat.pair (encodeTerm t₁) (encodeTerm t₂) + 3) / 5 =
      Nat.pair (encodeTerm t₁) (encodeTerm t₂) by omega,
      show (5 * Nat.pair (encodeTerm t₁) (encodeTerm t₂) + 3) % 5 = 3 by omega, ih₁, ih₂]
  | neg t ih =>
    rw [encodeTerm, ofNatTerm]
    simp [show (5 * encodeTerm t + 4) / 5 = encodeTerm t by omega,
      show (5 * encodeTerm t + 4) % 5 = 4 by omega, ih]

/-- Canonical `Denumerable` instance on `RingEqTerm`. -/
instance instDenumerable : Denumerable RingEqTerm where
  encode := encodeTerm; decode n := some (ofNatTerm n)
  encodek t := congrArg some (ofNatTerm_encodeTerm t)
  decode_inv n := ⟨ofNatTerm n, rfl, encodeTerm_ofNatTerm n⟩

/-- Canonical `Primcodable` instance on `RingEqTerm`. -/
instance instPrimcodable : Primcodable RingEqTerm := Primcodable.ofDenumerable RingEqTerm

@[simp] theorem encode_eq_encodeTerm (t : RingEqTerm) : encode t = encodeTerm t := rfl

@[simp] theorem ofNat_eq_ofNatTerm (n : ℕ) : Denumerable.ofNat RingEqTerm n = ofNatTerm n := rfl

/-- Primitive recursiveness of `RingEqTerm.var`. -/
theorem primrec_var : Primrec RingEqTerm.var :=
  Primrec.encode_iff.mp <| (Primrec.nat_mul.comp (Primrec.const 5) Primrec.id).of_eq fun _ ↦ rfl

/-- Primitive recursiveness of `RingEqTerm.const`. -/
theorem primrec_const : Primrec RingEqTerm.const :=
  Primrec.encode_iff.mp <| (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5)
    Primrec.encode) (Primrec.const 1)).of_eq fun _ ↦ rfl

/-- Primitive recursiveness of `RingEqTerm.add`. -/
theorem primrec₂_add : Primrec₂ RingEqTerm.add :=
  Primrec.encode_iff.mp <| (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5)
    (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)))
    (Primrec.const 2)).of_eq fun _ ↦ rfl

/-- Primitive recursiveness of `RingEqTerm.mul`. -/
theorem primrec₂_mul : Primrec₂ RingEqTerm.mul :=
  Primrec.encode_iff.mp <| (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5)
    (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)))
    (Primrec.const 3)).of_eq fun _ ↦ rfl

/-- Primitive recursiveness of `RingEqTerm.neg`. -/
theorem primrec_neg : Primrec RingEqTerm.neg :=
  Primrec.encode_iff.mp <| (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5)
    Primrec.encode) (Primrec.const 4)).of_eq fun _ ↦ rfl

/-- Non-dependent primitive recursion principle on `RingEqTerm`. -/
theorem primrec_rec {α σ : Type*} [Primcodable α] [Primcodable σ]
    {t : α → RingEqTerm} (ht : Primrec t) {fv : α → ℕ → σ} (hfv : Primrec₂ fv)
    {fc : α → ℤ → σ} (hfc : Primrec₂ fc) {fa : α → σ × σ → σ} (hfa : Primrec₂ fa)
    {fm : α → σ × σ → σ} (hfm : Primrec₂ fm) {fn : α → σ → σ} (hfn : Primrec₂ fn) :
    Primrec fun a ↦ @RingEqTerm.rec (fun _ ↦ σ) (fv a) (fc a)
      (fun _ _ r₁ r₂ ↦ fa a (r₁, r₂)) (fun _ _ r₁ r₂ ↦ fm a (r₁, r₂)) (fun _ r₁ ↦ fn a r₁)
      (t a) := by
  let F (a : α) (u : RingEqTerm) : σ := @RingEqTerm.rec (fun _ ↦ σ) (fv a) (fc a)
    (fun _ _ r₁ r₂ ↦ fa a (r₁, r₂)) (fun _ _ r₁ r₂ ↦ fm a (r₁, r₂)) (fun _ r₁ ↦ fn a r₁) u
  let G (a : α) (L : List σ) : Option σ :=
    let q := L.length / 5; let r := L.length % 5
    if r = 0 then some (fv a q) else if r = 1 then some (fc a (Denumerable.ofNat ℤ q))
    else if r = 4 then (L[q]?).map (fn a)
    else (L[q.unpair.1]?).bind fun r₁ ↦ (L[q.unpair.2]?).map fun r₂ ↦
      if r = 2 then fa a (r₁, r₂) else fm a (r₁, r₂)
  have hG : Primrec₂ G := by
    have hn : Primrec fun p : α × List σ ↦ p.2.length := Primrec.list_length.comp Primrec.snd
    have hq : Primrec fun p : α × List σ ↦ p.2.length / 5 :=
      Primrec.nat_div.comp hn (Primrec.const 5)
    have hr : Primrec fun p : α × List σ ↦ p.2.length % 5 :=
      Primrec.nat_mod.comp hn (Primrec.const 5)
    have hneg : Primrec fun p : α × List σ ↦ (p.2[p.2.length / 5]?).map (fn p.1) :=
      Primrec.option_map (Primrec.list_getElem?.comp Primrec.snd hq)
        (hfn.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    have hbin : Primrec fun p : α × List σ ↦
        (p.2[(p.2.length / 5).unpair.1]?).bind fun r₁ ↦
          (p.2[(p.2.length / 5).unpair.2]?).map fun r₂ ↦
            if p.2.length % 5 = 2 then fa p.1 (r₁, r₂) else fm p.1 (r₁, r₂) := by
      refine Primrec.option_bind
        (Primrec.list_getElem?.comp Primrec.snd (Primrec.fst.comp (Primrec.unpair.comp hq)))
        (Primrec.option_map
          ((Primrec.list_getElem?.comp Primrec.snd (Primrec.snd.comp (Primrec.unpair.comp hq))).comp
            Primrec.fst) ?_)
      exact Primrec.ite (Primrec.eq.comp (hr.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const 2))
        (hfa.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
        (hfm.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
    exact Primrec.ite (Primrec.eq.comp hr (Primrec.const 0))
      (Primrec.option_some.comp (hfv.comp Primrec.fst hq))
      (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1))
        (Primrec.option_some.comp (hfc.comp Primrec.fst ((Primrec.ofNat ℤ).comp hq)))
        (Primrec.ite (Primrec.eq.comp hr (Primrec.const 4)) hneg hbin))
  have hrec : Primrec₂ fun (a : α) (n : ℕ) ↦ F a (Denumerable.ofNat RingEqTerm n) := by
    refine Primrec.nat_strong_rec (fun a n ↦ F a (Denumerable.ofNat RingEqTerm n)) hG fun a n ↦ ?_
    have hmod : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    change G a ((List.range n).map (fun m ↦ F a (Denumerable.ofNat RingEqTerm m))) =
      some (F a (ofNatTerm n))
    rw [ofNatTerm]
    rcases hmod with hr0 | hr1 | hr2 | hr3 | hr4
    · simp [G, hr0, F]
    · simp [G, hr1, F]
    · have hd : n / 5 < n := by omega
      simp [G, hr2, (Nat.unpair_left_le _).trans_lt hd, (Nat.unpair_right_le _).trans_lt hd, F]
    · have hd : n / 5 < n := by omega
      simp [G, hr3, (Nat.unpair_left_le _).trans_lt hd, (Nat.unpair_right_le _).trans_lt hd, F]
    · simp [G, hr4, show n / 5 < n by omega, F]
  exact (hrec.comp Primrec.id (Primrec.encode.comp ht)).of_eq fun a ↦ by simp [F]

/-- Evaluate a `RingEqTerm` in a ring `R` under variable assignment `σ : ℕ → R`. -/
def eval {R : Type*} [Ring R] (σ : ℕ → R) : RingEqTerm → R
  | .var i => σ i | .const c => (c : R)
  | .add t₁ t₂ => eval σ t₁ + eval σ t₂ | .mul t₁ t₂ => eval σ t₁ * eval σ t₂
  | .neg t => -eval σ t

/-- Definitional unfolding of `RingEqTerm.eval`. -/
theorem eval_def {R : Type*} [Ring R] (σ : ℕ → R) (t : RingEqTerm) :
    eval σ t = match t with
      | .var i => σ i | .const c => (c : R)
      | .add t₁ t₂ => eval σ t₁ + eval σ t₂ | .mul t₁ t₂ => eval σ t₁ * eval σ t₂
      | .neg t => -eval σ t := by cases t <;> rfl

@[simp, grind =] theorem eval_var {R : Type*} [Ring R] (σ : ℕ → R) (i : ℕ) :
    eval σ (.var i) = σ i := rfl

@[simp, grind =] theorem eval_const {R : Type*} [Ring R] (σ : ℕ → R) (c : ℤ) :
    eval σ (.const c) = (c : R) := rfl

@[simp, grind =] theorem eval_add {R : Type*} [Ring R] (σ : ℕ → R) (t₁ t₂ : RingEqTerm) :
    eval σ (.add t₁ t₂) = eval σ t₁ + eval σ t₂ := rfl

@[simp, grind =] theorem eval_mul {R : Type*} [Ring R] (σ : ℕ → R) (t₁ t₂ : RingEqTerm) :
    eval σ (.mul t₁ t₂) = eval σ t₁ * eval σ t₂ := rfl

@[simp, grind =] theorem eval_neg {R : Type*} [Ring R] (σ : ℕ → R) (t : RingEqTerm) :
    eval σ (.neg t) = -eval σ t := rfl

/-- Strict upper bound on variable indices occurring in a `RingEqTerm`. -/
def varBound : RingEqTerm → ℕ
  | .var i => i + 1 | .const _ => 0
  | .add t₁ t₂ => max t₁.varBound t₂.varBound
  | .mul t₁ t₂ => max t₁.varBound t₂.varBound | .neg t => t.varBound

/-- Definitional unfolding of `RingEqTerm.varBound`. -/
theorem varBound_def (t : RingEqTerm) : t.varBound = match t with
    | .var i => i + 1 | .const _ => 0
    | .add t₁ t₂ => max t₁.varBound t₂.varBound
    | .mul t₁ t₂ => max t₁.varBound t₂.varBound | .neg t => t.varBound := by cases t <;> rfl

@[simp, grind =] theorem varBound_var (i : ℕ) : varBound (.var i) = i + 1 := rfl

@[simp, grind =] theorem varBound_const (c : ℤ) : varBound (.const c) = 0 := rfl

@[simp, grind =] theorem varBound_add (t₁ t₂ : RingEqTerm) :
    varBound (.add t₁ t₂) = max t₁.varBound t₂.varBound := rfl

@[simp, grind =] theorem varBound_mul (t₁ t₂ : RingEqTerm) :
    varBound (.mul t₁ t₂) = max t₁.varBound t₂.varBound := rfl

@[simp, grind =] theorem varBound_neg (t : RingEqTerm) : varBound (.neg t) = t.varBound := rfl

/-- Term evaluation depends only on variable values below `t.varBound`. -/
theorem eval_congr_lt {R : Type*} [Ring R] {σ₁ σ₂ : ℕ → R} {t : RingEqTerm}
    (h : ∀ v < t.varBound, σ₁ v = σ₂ v) : eval σ₁ t = eval σ₂ t := by
  induction t with
  | var i => exact h i (Nat.lt_succ_self i)
  | const c => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    simp [ih₁ (fun v hv ↦ h v (lt_of_lt_of_le hv (le_max_left _ _))),
      ih₂ (fun v hv ↦ h v (lt_of_lt_of_le hv (le_max_right _ _)))]
  | mul t₁ t₂ ih₁ ih₂ =>
    simp [ih₁ (fun v hv ↦ h v (lt_of_lt_of_le hv (le_max_left _ _))),
      ih₂ (fun v hv ↦ h v (lt_of_lt_of_le hv (le_max_right _ _)))]
  | neg t ih => simp [ih h]

end RingEqTerm

/-- Syntactic relational constraint atom `R[rel](args)` in ring equations. -/
@[ext]
structure RingRelAtom where
  /-- Index into the relation list. -/
  rel : ℕ
  /-- Argument terms passed to the relation. -/
  args : List RingEqTerm
  deriving DecidableEq

namespace RingRelAtom

/-- Canonical product equivalence for `RingRelAtom`. -/
def equivProd : RingRelAtom ≃ ℕ × List RingEqTerm :=
  ⟨fun a ↦ (a.rel, a.args), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical `Primcodable` instance on `RingRelAtom`. -/
instance instPrimcodable : Primcodable RingRelAtom := Primcodable.ofEquiv _ equivProd

/-- Primitive recursiveness of `RingRelAtom.rel`. -/
theorem primrec_rel : Primrec RingRelAtom.rel :=
  Primrec.fst.comp (Primrec.of_equiv (e := equivProd))

/-- Primitive recursiveness of `RingRelAtom.args`. -/
theorem primrec_args : Primrec RingRelAtom.args :=
  Primrec.snd.comp (Primrec.of_equiv (e := equivProd))

/-- Satisfaction of a ring relational atom `a` under valuation `σ`. -/
def Satisfies {R : Type*} [Ring R] (R_rel : List (RelSpec R)) (a : RingRelAtom)
    (σ : ℕ → R) : Prop :=
  match R_rel[a.rel]? with
  | none => False
  | some ⟨n, S⟩ => ∃ h : a.args.length = n,
      S (fun i : Fin n ↦ RingEqTerm.eval σ (a.args[i.1]'(h ▸ i.2)))

/-- Definitional unfolding of `RingRelAtom.Satisfies`. -/
theorem satisfies_def {R : Type*} [Ring R] (R_rel : List (RelSpec R)) (a : RingRelAtom)
    (σ : ℕ → R) : a.Satisfies R_rel σ = (match R_rel[a.rel]? with
    | none => False
    | some ⟨n, S⟩ => ∃ h : a.args.length = n,
        S (fun i : Fin n ↦ RingEqTerm.eval σ (a.args[i.1]'(h ▸ i.2)))) := rfl

end RingRelAtom

/-- Conjunction system of ring equations `t₁ = t₂` and relational atoms. -/
@[ext]
structure RingEqClause where
  /-- Ring equations `t₁ = t₂`. -/
  eqs : List (RingEqTerm × RingEqTerm)
  /-- Relational constraint atoms. -/
  atoms : List RingRelAtom
  deriving DecidableEq

namespace RingEqClause

/-- Canonical product equivalence for `RingEqClause`. -/
def equivProd : RingEqClause ≃ List (RingEqTerm × RingEqTerm) × List RingRelAtom :=
  ⟨fun c ↦ (c.eqs, c.atoms), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical `Primcodable` instance on `RingEqClause`. -/
instance instPrimcodable : Primcodable RingEqClause := Primcodable.ofEquiv _ equivProd

/-- Primitive recursiveness of `RingEqClause.mk`. -/
theorem primrec₂_mk : Primrec₂
    (RingEqClause.mk : List (RingEqTerm × RingEqTerm) → List RingRelAtom → RingEqClause) :=
  Primrec₂.mk <| (Primrec.of_equiv_symm (e := equivProd)).comp Primrec.id

/-- Primitive recursiveness of `RingEqClause.eqs`. -/
theorem primrec_eqs : Primrec RingEqClause.eqs :=
  Primrec.fst.comp (Primrec.of_equiv (e := equivProd))

/-- Primitive recursiveness of `RingEqClause.atoms`. -/
theorem primrec_atoms : Primrec RingEqClause.atoms :=
  Primrec.snd.comp (Primrec.of_equiv (e := equivProd))

/-- Satisfaction of a `RingEqClause` under valuation `σ : ℕ → R`. -/
def Satisfies {R : Type*} [Ring R] (R_rel : List (RelSpec R)) (c : RingEqClause)
    (σ : ℕ → R) : Prop :=
  (∀ p ∈ c.eqs, RingEqTerm.eval σ p.1 = RingEqTerm.eval σ p.2) ∧
    (∀ a ∈ c.atoms, a.Satisfies R_rel σ)

/-- Definitional unfolding of `RingEqClause.Satisfies`. -/
theorem satisfies_def {R : Type*} [Ring R] (R_rel : List (RelSpec R)) (c : RingEqClause)
    (σ : ℕ → R) : c.Satisfies R_rel σ =
    ((∀ p ∈ c.eqs, RingEqTerm.eval σ p.1 = RingEqTerm.eval σ p.2) ∧
      (∀ a ∈ c.atoms, a.Satisfies R_rel σ)) := rfl

/-- Characterization of `RingEqClause.Satisfies`. -/
@[simp, grind =] theorem satisfies_iff {R : Type*} [Ring R] (R_rel : List (RelSpec R))
    (c : RingEqClause) (σ : ℕ → R) : c.Satisfies R_rel σ ↔
    (∀ p ∈ c.eqs, RingEqTerm.eval σ p.1 = RingEqTerm.eval σ p.2) ∧
      (∀ a ∈ c.atoms, a.Satisfies R_rel σ) := Iff.rfl

/-- Satisfiability of a `RingEqClause` in `(R, R_rel)`. -/
def IsSatisfiable (R : Type*) [Ring R] (R_rel : List (RelSpec R)) (c : RingEqClause) : Prop :=
  ∃ σ : ℕ → R, c.Satisfies R_rel σ

/-- Definitional unfolding of `RingEqClause.IsSatisfiable`. -/
theorem isSatisfiable_def (R : Type*) [Ring R] (R_rel : List (RelSpec R)) (c : RingEqClause) :
    c.IsSatisfiable R R_rel = ∃ σ : ℕ → R, c.Satisfies R_rel σ := rfl

/-- Characterization of `RingEqClause.IsSatisfiable`. -/
@[simp, grind =] theorem isSatisfiable_iff (R : Type*) [Ring R] (R_rel : List (RelSpec R))
    (c : RingEqClause) : c.IsSatisfiable R R_rel ↔ ∃ σ : ℕ → R, c.Satisfies R_rel σ := Iff.rfl

/-- Strict upper bound on variable indices occurring in a `RingEqClause`. -/
def varBound (c : RingEqClause) : ℕ :=
  max ((c.eqs.map fun p ↦ max p.1.varBound p.2.varBound).foldr max 0)
    ((c.atoms.map fun a ↦ (a.args.map RingEqTerm.varBound).foldr max 0).foldr max 0)

/-- Definitional unfolding of `RingEqClause.varBound`. -/
theorem varBound_def (c : RingEqClause) : c.varBound =
    max ((c.eqs.map fun p ↦ max p.1.varBound p.2.varBound).foldr max 0)
      ((c.atoms.map fun a ↦ (a.args.map RingEqTerm.varBound).foldr max 0).foldr max 0) := rfl

end RingEqClause

/-- Positive-existential formula (disjunction of ring equation clauses). -/
abbrev RingEqFormula := List RingEqClause

namespace RingEqFormula

/-- Satisfaction of a `RingEqFormula` under valuation `σ : ℕ → R`. -/
def Satisfies {R : Type*} [Ring R] (R_rel : List (RelSpec R)) (f : RingEqFormula)
    (σ : ℕ → R) : Prop := ∃ c ∈ f, c.Satisfies R_rel σ

/-- Definitional unfolding of `RingEqFormula.Satisfies`. -/
theorem satisfies_def {R : Type*} [Ring R] (R_rel : List (RelSpec R)) (f : RingEqFormula)
    (σ : ℕ → R) : Satisfies R_rel f σ = ∃ c ∈ f, c.Satisfies R_rel σ := rfl

@[simp, grind =] theorem satisfies_iff {R : Type*} [Ring R] (R_rel : List (RelSpec R))
    (f : RingEqFormula) (σ : ℕ → R) : Satisfies R_rel f σ ↔ ∃ c ∈ f, c.Satisfies R_rel σ := Iff.rfl

/-- Satisfiability of a `RingEqFormula` in `(R, R_rel)`. -/
def IsSatisfiable (R : Type*) [Ring R] (R_rel : List (RelSpec R)) (f : RingEqFormula) : Prop :=
  ∃ σ : ℕ → R, Satisfies R_rel f σ

/-- Definitional unfolding of `RingEqFormula.IsSatisfiable`. -/
theorem isSatisfiable_def (R : Type*) [Ring R] (R_rel : List (RelSpec R)) (f : RingEqFormula) :
    IsSatisfiable R R_rel f = ∃ σ : ℕ → R, Satisfies R_rel f σ := rfl

@[simp, grind =] theorem isSatisfiable_iff (R : Type*) [Ring R] (R_rel : List (RelSpec R))
    (f : RingEqFormula) : IsSatisfiable R R_rel f ↔ ∃ σ : ℕ → R, Satisfies R_rel f σ := Iff.rfl

theorem isSatisfiable_iff_exists_mem (R : Type*) [Ring R] (R_rel : List (RelSpec R))
    (f : RingEqFormula) : IsSatisfiable R R_rel f ↔ ∃ c ∈ f, c.IsSatisfiable R R_rel := by
  simp only [isSatisfiable_def, satisfies_def, RingEqClause.isSatisfiable_def]
  exact ⟨fun ⟨σ, c, hc, hsat⟩ ↦ ⟨c, hc, σ, hsat⟩, fun ⟨c, hc, σ, hsat⟩ ↦ ⟨σ, c, hc, hsat⟩⟩

end RingEqFormula

/-- Decidability of the ring Diophantine problem of `R` with relation list `R_rel`. -/
def IsDecidableRingDP (R : Type*) [Ring R] (R_rel : List (RelSpec R)) : Prop :=
  ComputablePred fun c : RingEqClause ↦ c.IsSatisfiable R R_rel

/-- Definitional unfolding of `IsDecidableRingDP`. -/
theorem isDecidableRingDP_def (R : Type*) [Ring R] (R_rel : List (RelSpec R)) :
    IsDecidableRingDP R R_rel = ComputablePred fun c : RingEqClause ↦ c.IsSatisfiable R R_rel := rfl

@[simp, grind =] theorem isDecidableRingDP_iff (R : Type*) [Ring R] (R_rel : List (RelSpec R)) :
    IsDecidableRingDP R R_rel ↔ ComputablePred fun c : RingEqClause ↦ c.IsSatisfiable R R_rel :=
  Iff.rfl

/-- Deciding ring clause satisfiability is equivalent to deciding formula satisfiability. -/
theorem isDecidableRingDP_iff_formula (R : Type*) [Ring R] (R_rel : List (RelSpec R)) :
    IsDecidableRingDP R R_rel ↔
      ComputablePred fun f : RingEqFormula ↦ RingEqFormula.IsSatisfiable R R_rel f :=
  computablePred_formula_iff.trans
    ⟨fun h ↦ h.of_eq fun f ↦ (RingEqFormula.isSatisfiable_iff_exists_mem R R_rel f).symm,
     fun h ↦ h.of_eq fun f ↦ RingEqFormula.isSatisfiable_iff_exists_mem R R_rel f⟩

private lemma exists_ringEqTerm_of_mvPolynomial {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) :
    ∃ t : RingEqTerm, ∀ σ : ℕ → ℤ, RingEqTerm.eval σ t =
      MvPolynomial.eval (Sum.elim ![σ 0] (fun j : Fin m ↦ σ (j.1 + 1))) P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨.const c, fun _ ↦ by simp⟩
  | add p q ihp ihq =>
    obtain ⟨tp, hp⟩ := ihp; obtain ⟨tq, hq⟩ := ihq
    exact ⟨.add tp tq, fun σ ↦ by simp [hp σ, hq σ]⟩
  | mul_X p s ih =>
    obtain ⟨tp, hp⟩ := ih
    let v : RingEqTerm := match s with | .inl _ => .var 0 | .inr j => .var (j.1 + 1)
    refine ⟨.mul tp v, fun σ ↦ ?_⟩
    have hv : RingEqTerm.eval σ v = Sum.elim ![σ 0] (fun j : Fin m ↦ σ (j.1 + 1)) s := by
      rcases s with i | j; · fin_cases i; rfl
      · rfl
    simp [hp σ, hv]

/-- **Hilbert's Tenth Problem over `ℤ`**: the ring Diophantine problem of `ℤ` (with no auxiliary
relations) is undecidable. -/
theorem not_isDecidableRingDP_int : ¬ IsDecidableRingDP ℤ [] := by
  intro hdec
  obtain ⟨m, P, hP⟩ := MvPolynomial.not_computablePred_exists_eval_int_eq_zero
  obtain ⟨tP, htP⟩ := exists_ringEqTerm_of_mvPolynomial P
  let red : ℕ → RingEqClause := fun e ↦
    ⟨[(tP, RingEqTerm.const 0), (RingEqTerm.var 0, RingEqTerm.const (e : ℤ))], []⟩
  have hred : Primrec red :=
    RingEqClause.primrec₂_mk.comp
      (Primrec.list_cons.comp (Primrec.const (tP, RingEqTerm.const 0))
        (Primrec.list_cons.comp (Primrec.pair (Primrec.const (RingEqTerm.var 0))
          (RingEqTerm.primrec_const.comp Computability.primrec_int_ofNat)) (Primrec.const [])))
      (Primrec.const [])
  refine hP (ComputablePred.computable_of_manyOneReducible ⟨red, hred.to_comp, fun e ↦ ?_⟩ hdec)
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun k ↦ match k with | 0 => (e : ℤ) | i + 1 => if hi : i < m then y ⟨i, hi⟩ else 0, ?_⟩
    simp only [RingEqClause.satisfies_def, red, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, RingEqTerm.eval_const, RingEqTerm.eval_var, Int.cast_id, htP]
    refine ⟨⟨?_, trivial⟩, fun _ ha ↦ False.elim ha⟩
    have heq : (Sum.elim ![(e : ℤ)] fun j : Fin m ↦ if hi : j.1 < m then y ⟨j.1, hi⟩ else 0) =
        Sum.elim ![(e : ℤ)] y := by
      ext s; rcases s with i | j; · fin_cases i; rfl
      · simp
    rw [heq]; exact hy
  · rintro ⟨σ, hsat, -⟩
    simp only [red, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      RingEqTerm.eval_const, RingEqTerm.eval_var, Int.cast_id] at hsat
    refine ⟨fun j : Fin m ↦ σ (j.1 + 1), ?_⟩
    have h0 : σ 0 = (e : ℤ) := hsat.2
    have h1 := hsat.1; rw [htP, h0] at h1; exact h1

/-! ### 4. Positive-Existential Definability and Interpretability -/

/-- Positive-existential definability of an `m`-ary set `S : Set (Fin m → G)` in `(P, R)`. -/
def Set.IsPEDefinableIn {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (R : List (RelSpec G)) (m : ℕ) (S : Set (Fin m → G)) : Prop :=
  ∃ Φ : GroupEqFormula ι, ∀ a : Fin m → G,
    a ∈ S ↔ ∃ σ : ℕ → G, (∀ i : Fin m, σ i.1 = a i) ∧ Φ.Satisfies P R σ

/-- Definitional unfolding of `Set.IsPEDefinableIn`. -/
theorem Set.isPEDefinableIn_def {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (R : List (RelSpec G)) (m : ℕ) (S : Set (Fin m → G)) :
    S.IsPEDefinableIn P R m = ∃ Φ : GroupEqFormula ι, ∀ a : Fin m → G,
      a ∈ S ↔ ∃ σ : ℕ → G, (∀ i : Fin m, σ i.1 = a i) ∧ Φ.Satisfies P R σ := rfl

/-- Extensionality for `Set.IsPEDefinableIn`. -/
theorem Set.IsPEDefinableIn.congr {G ι : Type*} [Group G] {P : Group.Generators G ι}
    {R : List (RelSpec G)} {m : ℕ} {S T : Set (Fin m → G)} (h : S = T)
    (hS : S.IsPEDefinableIn P R m) : T.IsPEDefinableIn P R m := h ▸ hS

/-- Finite unions of PE-definable sets are PE-definable. -/
theorem Set.IsPEDefinableIn.union {G ι : Type*} [Group G] {P : Group.Generators G ι}
    {R : List (RelSpec G)} {m : ℕ} {S₁ S₂ : Set (Fin m → G)}
    (h₁ : S₁.IsPEDefinableIn P R m) (h₂ : S₂.IsPEDefinableIn P R m) :
    (S₁ ∪ S₂).IsPEDefinableIn P R m := by
  obtain ⟨Φ₁, hΦ₁⟩ := h₁; obtain ⟨Φ₂, hΦ₂⟩ := h₂
  refine ⟨Φ₁ ++ Φ₂, fun a ↦ ?_⟩
  simp only [Set.mem_union, hΦ₁ a, hΦ₂ a, GroupEqFormula.satisfies_def, List.mem_append]
  constructor
  · rintro (⟨σ, hσ, c, hc, hsat⟩ | ⟨σ, hσ, c, hc, hsat⟩)
    · exact ⟨σ, hσ, c, Or.inl hc, hsat⟩
    · exact ⟨σ, hσ, c, Or.inr hc, hsat⟩
  · rintro ⟨σ, hσ, c, hc | hc, hsat⟩
    · exact Or.inl ⟨σ, hσ, c, hc, hsat⟩
    · exact Or.inr ⟨σ, hσ, c, hc, hsat⟩

/-- Finite intersections of PE-definable sets are PE-definable. -/
theorem Set.IsPEDefinableIn.inter {G ι : Type*} [Group G] [Primcodable ι]
    {P : Group.Generators G ι} {R : List (RelSpec G)} {m : ℕ} {S₁ S₂ : Set (Fin m → G)}
    (h₁ : S₁.IsPEDefinableIn P R m) (h₂ : S₂.IsPEDefinableIn P R m) :
    (S₁ ∩ S₂).IsPEDefinableIn P R m := by
  obtain ⟨Φ₁, hΦ₁⟩ := h₁; obtain ⟨Φ₂, hΦ₂⟩ := h₂
  let b := max m Φ₁.varBound
  let f : ℕ → ℕ := fun v ↦ if v < m then v else v + b
  refine ⟨Φ₁.and (Φ₂.renameVars f), fun a ↦ ?_⟩
  simp only [Set.mem_inter_iff, hΦ₁ a, hΦ₂ a, GroupEqFormula.satisfies_and,
    GroupEqFormula.satisfies_renameVars]
  constructor
  · rintro ⟨⟨σ₁, hσ₁, hs₁⟩, ⟨σ₂, hσ₂, hs₂⟩⟩
    let σ : ℕ → G := fun v ↦ if v < b then σ₁ v else σ₂ (v - b)
    have hσ_var : ∀ v < Φ₁.varBound, σ v = σ₁ v := fun v hv ↦ by
      dsimp only [σ]; split_ifs; · rfl
      · exact absurd (lt_of_lt_of_le hv (le_max_right _ _)) (by assumption)
    have hσ_f : σ ∘ f = σ₂ := by
      ext v; dsimp only [Function.comp_apply, f, σ]
      by_cases hv : v < m
      · have hvb : v < b := lt_of_lt_of_le hv (le_max_left _ _)
        simp [hv, hvb, hσ₁ ⟨v, hv⟩, hσ₂ ⟨v, hv⟩]
      · have hnb : ¬ (v + b < b) := by omega
        simp [hv, hnb]
    refine ⟨σ, fun i ↦ ?_, (GroupEqFormula.satisfies_congr_lt P R hσ_var).mpr hs₁,
      hσ_f ▸ hs₂⟩
    dsimp only [σ]; split_ifs; · exact hσ₁ i
    · exact absurd (lt_of_lt_of_le i.2 (le_max_left _ _)) (by assumption)
  · rintro ⟨σ, hσ, hs₁, hs₂⟩
    refine ⟨⟨σ, hσ, hs₁⟩, ⟨σ ∘ f, fun i ↦ ?_, hs₂⟩⟩
    dsimp only [Function.comp_apply, f]; split_ifs; · exact hσ i
    · exact absurd i.2 (by assumption)

/-- Centralisers are positive-existentially definable in any group with relations. -/
theorem Set.isPEDefinableIn_centralizer {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (R : List (RelSpec G)) (g : G) :
    Set.IsPEDefinableIn P R 1 {a : Fin 1 → G | a 0 * g = g * a 0} := by
  obtain ⟨w, hw⟩ := P.lift_surjective g
  let wg : GroupEqWord ι := FreeGroup.map Sum.inl w
  have hwg (σ : ℕ → G) : GroupEqWord.eval P σ wg = g := by
    rw [← hw]; change ((FreeGroup.lift (Sum.elim P.val σ)).comp (FreeGroup.map Sum.inl)) w =
      P.lift w
    congr 1; ext a; simp [FreeGroup.map.of]
  let Φ : GroupEqFormula ι :=
    [⟨[FreeGroup.of (.inr 0) * wg * (FreeGroup.of (.inr 0))⁻¹ * wg⁻¹], []⟩]
  refine ⟨Φ, fun a ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, GroupEqFormula.satisfies_def, Φ, List.mem_singleton,
    exists_eq_left, GroupEqClause.satisfies_def, forall_eq, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, GroupEqWord.eval_mul, GroupEqWord.eval_inv,
    GroupEqWord.eval_of_inr, hwg]
  constructor
  · intro h
    refine ⟨fun _ ↦ a 0, fun i ↦ by fin_cases i; rfl, ?_⟩
    rw [h, mul_assoc g, mul_inv_cancel, mul_one, mul_inv_cancel]
  · rintro ⟨σ, hσ, hEq⟩
    have h0 : σ 0 = a 0 := hσ 0
    rw [h0] at hEq
    exact eq_of_mul_inv_eq_one (by simpa [mul_assoc] using hEq)

/-- Lifted preimage of a `k`-ary predicate `S` on `M` under `φ : D → M` (`D ⊆ G^n`), viewed as a
subset of `G^{k * n}`. -/
def interpTuplePred {G M : Type*} {n k : ℕ} (D : Set (Fin n → G)) (φ : D → M)
    (S : (Fin k → M) → Prop) : Set (Fin (k * n) → G) :=
  {a | ∃ h : ∀ i : Fin k, (fun j : Fin n ↦ a (finProdFinEquiv (i, j))) ∈ D,
    S (fun i : Fin k ↦ φ ⟨fun j : Fin n ↦ a (finProdFinEquiv (i, j)), h i⟩)}

/-- Definitional unfolding of `interpTuplePred`. -/
theorem interpTuplePred_def {G M : Type*} {n k : ℕ} (D : Set (Fin n → G)) (φ : D → M)
    (S : (Fin k → M) → Prop) : interpTuplePred D φ S =
    {a | ∃ h : ∀ i : Fin k, (fun j : Fin n ↦ a (finProdFinEquiv (i, j))) ∈ D,
      S (fun i : Fin k ↦ φ ⟨fun j : Fin n ↦ a (finProdFinEquiv (i, j)), h i⟩)} := rfl

@[simp, grind =] theorem mem_interpTuplePred_iff {G M : Type*} {n k : ℕ} (D : Set (Fin n → G))
    (φ : D → M) (S : (Fin k → M) → Prop) (a : Fin (k * n) → G) : a ∈ interpTuplePred D φ S ↔
    ∃ h : ∀ i : Fin k, (fun j : Fin n ↦ a (finProdFinEquiv (i, j))) ∈ D,
      S (fun i : Fin k ↦ φ ⟨fun j : Fin n ↦ a (finProdFinEquiv (i, j)), h i⟩) := Iff.rfl

/-- Positive-existential interpretability of `(H, R_H)` in `(G, P_G, R_G)`. -/
def IsPEInterpretableGroup {H G ι_G : Type*} [Group H] [Group G]
    (R_H : List (RelSpec H)) (P_G : Group.Generators G ι_G) (R_G : List (RelSpec G)) : Prop :=
  ∃ (n : ℕ) (D : Set (Fin n → G)) (φ : D → H),
    Function.Surjective φ ∧
    Set.IsPEDefinableIn P_G R_G n D ∧
    Set.IsPEDefinableIn P_G R_G (3 * n) (interpTuplePred D φ fun v ↦ v 0 * v 1 = v 2) ∧
    Set.IsPEDefinableIn P_G R_G (2 * n) (interpTuplePred D φ fun v ↦ v 0 = v 1) ∧
    ∀ r ∈ R_H, Set.IsPEDefinableIn P_G R_G (r.1 * n) (interpTuplePred D φ r.2)

/-- Definitional unfolding of `IsPEInterpretableGroup`. -/
theorem isPEInterpretableGroup_def {H G ι_G : Type*} [Group H] [Group G]
    (R_H : List (RelSpec H)) (P_G : Group.Generators G ι_G) (R_G : List (RelSpec G)) :
    IsPEInterpretableGroup R_H P_G R_G = ∃ (n : ℕ) (D : Set (Fin n → G)) (φ : D → H),
      Function.Surjective φ ∧ Set.IsPEDefinableIn P_G R_G n D ∧
      Set.IsPEDefinableIn P_G R_G (3 * n) (interpTuplePred D φ fun v ↦ v 0 * v 1 = v 2) ∧
      Set.IsPEDefinableIn P_G R_G (2 * n) (interpTuplePred D φ fun v ↦ v 0 = v 1) ∧
      ∀ r ∈ R_H, Set.IsPEDefinableIn P_G R_G (r.1 * n) (interpTuplePred D φ r.2) := rfl

private lemma peDefinable_dimOne_lift {G M ι_G : Type*} [Group G] {P_G : Group.Generators G ι_G}
    {R_G : List (RelSpec G)} {D : Set G} {φ : D → M} {k : ℕ} {S : (Fin k → M) → Prop}
    (h : Set.IsPEDefinableIn P_G R_G k
      {a : Fin k → G | ∃ hD : ∀ i, a i ∈ D, S fun i ↦ φ ⟨a i, hD i⟩}) :
    Set.IsPEDefinableIn P_G R_G (k * 1)
      (interpTuplePred {a : Fin 1 → G | a 0 ∈ D} (fun a ↦ φ ⟨a.1 0, a.2⟩) S) := by
  obtain ⟨Φ, hΦ⟩ := h
  refine ⟨Φ, fun a ↦ ?_⟩
  have ha : (fun i : Fin k ↦ a ⟨i.1, by omega⟩) ∈
      {b : Fin k → G | ∃ hD : ∀ i, b i ∈ D, S fun i ↦ φ ⟨b i, hD i⟩} ↔
      a ∈ interpTuplePred {b : Fin 1 → G | b 0 ∈ D} (fun b ↦ φ ⟨b.1 0, b.2⟩) S := by
    simp [interpTuplePred, finProdFinEquiv]
  rw [← ha, hΦ]
  refine exists_congr fun σ ↦ and_congr_left fun _ ↦
    ⟨fun h1 p ↦ h1 ⟨p.1, by omega⟩, fun h1 i ↦ h1 ⟨i.1, by omega⟩⟩

/-- Dimension-1 constructor for `IsPEInterpretableGroup`. -/
theorem IsPEInterpretableGroup.of_dimOne {H G ι_G : Type*} [Group H] [Group G]
    (R_H : List (RelSpec H)) (P_G : Group.Generators G ι_G) (R_G : List (RelSpec G))
    (D : Set G) (φ : D → H) (hsurj : Function.Surjective φ)
    (hD : Set.IsPEDefinableIn P_G R_G 1 {a : Fin 1 → G | a 0 ∈ D})
    (hmul : Set.IsPEDefinableIn P_G R_G 3
      {a : Fin 3 → G | ∃ h : ∀ i, a i ∈ D, φ ⟨a 0, h 0⟩ * φ ⟨a 1, h 1⟩ = φ ⟨a 2, h 2⟩})
    (heq : Set.IsPEDefinableIn P_G R_G 2
      {a : Fin 2 → G | ∃ h : ∀ i, a i ∈ D, φ ⟨a 0, h 0⟩ = φ ⟨a 1, h 1⟩})
    (hrels : ∀ r ∈ R_H, Set.IsPEDefinableIn P_G R_G r.1
      {a : Fin r.1 → G | ∃ h : ∀ i, a i ∈ D, r.2 (fun i ↦ φ ⟨a i, h i⟩)}) :
    IsPEInterpretableGroup R_H P_G R_G := by
  refine ⟨1, {a : Fin 1 → G | a 0 ∈ D}, fun a ↦ φ ⟨a.1 0, a.2⟩, fun y ↦ ?_, hD,
    peDefinable_dimOne_lift (by convert hmul using 2),
    peDefinable_dimOne_lift (by convert heq using 2),
    fun r hr ↦ peDefinable_dimOne_lift (hrels r hr)⟩
  obtain ⟨⟨d, hd⟩, rfl⟩ := hsurj y
  exact ⟨⟨fun _ ↦ d, hd⟩, rfl⟩

/-- Every group with relations `(G, R)` is PE-interpretable in itself. -/
theorem IsPEInterpretableGroup.refl {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (R : List (RelSpec G)) : IsPEInterpretableGroup R P R := by
  refine .of_dimOne R P R Set.univ Subtype.val (fun y ↦ ⟨⟨y, trivial⟩, rfl⟩)
    ⟨[⟨[], []⟩], fun a ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_univ, GroupEqFormula.satisfies_def, List.mem_singleton,
        exists_eq_left, GroupEqClause.satisfies_def, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_self, and_true, true_iff]
      exact ⟨fun _ ↦ a 0, fun i ↦ by fin_cases i; rfl⟩⟩ ?_ ?_ ?_
  · refine ⟨[⟨[FreeGroup.of (.inr 0) * FreeGroup.of (.inr 1) * (FreeGroup.of (.inr 2))⁻¹], []⟩],
      fun a ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_univ, forall_const, exists_true_left,
      GroupEqFormula.satisfies_def, List.mem_singleton, exists_eq_left,
      GroupEqClause.satisfies_def, forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true, GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr]
    constructor
    · intro h; refine ⟨fun i ↦ a ⟨min i 2, by omega⟩, fun i ↦ by fin_cases i <;> rfl, ?_⟩
      simp [h]
    · rintro ⟨σ, hσ, hEq⟩
      have h0 : σ 0 = a 0 := hσ 0; have h1 : σ 1 = a 1 := hσ 1; have h2 : σ 2 = a 2 := hσ 2
      rw [h0, h1, h2] at hEq; exact eq_of_mul_inv_eq_one hEq
  · refine ⟨[⟨[FreeGroup.of (.inr 0) * (FreeGroup.of (.inr 1))⁻¹], []⟩], fun a ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_univ, forall_const, exists_true_left,
      GroupEqFormula.satisfies_def, List.mem_singleton, exists_eq_left,
      GroupEqClause.satisfies_def, forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true, GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr]
    constructor
    · intro h; refine ⟨fun i ↦ a ⟨min i 1, by omega⟩, fun i ↦ by fin_cases i <;> rfl, ?_⟩
      simp [h]
    · rintro ⟨σ, hσ, hEq⟩
      have h0 : σ 0 = a 0 := hσ 0; have h1 : σ 1 = a 1 := hσ 1
      rw [h0, h1] at hEq; exact eq_of_mul_inv_eq_one hEq
  · intro r hr
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hr
    refine ⟨[⟨[], [⟨idx, (List.finRange R[idx].1).map fun i ↦ FreeGroup.of (.inr i.1)⟩]⟩],
      fun a ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_univ, forall_const, exists_true_left,
      GroupEqFormula.satisfies_def, List.mem_singleton, exists_eq_left,
      GroupEqClause.satisfies_def, forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      true_and, GroupRelAtom.satisfies_def, List.getElem?_eq_getElem hidx, List.length_map,
      List.length_finRange, exists_true_left, List.getElem_map, List.getElem_finRange,
      GroupEqWord.eval_of_inr]
    constructor
    · intro ha; refine ⟨fun i ↦ if hi : i < R[idx].1 then a ⟨i, hi⟩ else 1, fun i ↦ ?_, ?_⟩
      · simp [i.2]
      · convert ha using 1; ext i; simp [i.2]
    · rintro ⟨σ, hσ, hS⟩; convert hS using 1; ext i; exact (hσ i).symm

/-- Positive-existential interpretability of a ring with relations `(R_ring, R_rel)` in
`(G, P_G, R_G)`. -/
def IsPEInterpretableRing (R_ring : Type*) {G ι_G : Type*} [Ring R_ring] [Group G]
    (R_rel : List (RelSpec R_ring)) (P_G : Group.Generators G ι_G) (R_G : List (RelSpec G)) :
    Prop :=
  ∃ (n : ℕ) (D : Set (Fin n → G)) (φ : D → R_ring),
    Function.Surjective φ ∧
    Set.IsPEDefinableIn P_G R_G n D ∧
    Set.IsPEDefinableIn P_G R_G (3 * n) (interpTuplePred D φ fun v ↦ v 0 + v 1 = v 2) ∧
    Set.IsPEDefinableIn P_G R_G (3 * n) (interpTuplePred D φ fun v ↦ v 0 * v 1 = v 2) ∧
    Set.IsPEDefinableIn P_G R_G (2 * n) (interpTuplePred D φ fun v ↦ v 0 = v 1) ∧
    ∀ r ∈ R_rel, Set.IsPEDefinableIn P_G R_G (r.1 * n) (interpTuplePred D φ r.2)

/-- Definitional unfolding of `IsPEInterpretableRing`. -/
theorem isPEInterpretableRing_def (R_ring : Type*) {G ι_G : Type*} [Ring R_ring] [Group G]
    (R_rel : List (RelSpec R_ring)) (P_G : Group.Generators G ι_G) (R_G : List (RelSpec G)) :
    IsPEInterpretableRing R_ring R_rel P_G R_G = ∃ (n : ℕ) (D : Set (Fin n → G)) (φ : D → R_ring),
      Function.Surjective φ ∧ Set.IsPEDefinableIn P_G R_G n D ∧
      Set.IsPEDefinableIn P_G R_G (3 * n) (interpTuplePred D φ fun v ↦ v 0 + v 1 = v 2) ∧
      Set.IsPEDefinableIn P_G R_G (3 * n) (interpTuplePred D φ fun v ↦ v 0 * v 1 = v 2) ∧
      Set.IsPEDefinableIn P_G R_G (2 * n) (interpTuplePred D φ fun v ↦ v 0 = v 1) ∧
      ∀ r ∈ R_rel, Set.IsPEDefinableIn P_G R_G (r.1 * n) (interpTuplePred D φ r.2) := rfl

/-- Dimension-1 constructor for `IsPEInterpretableRing`. -/
theorem IsPEInterpretableRing.of_dimOne (R_ring : Type*) {G ι_G : Type*} [Ring R_ring] [Group G]
    (R_rel : List (RelSpec R_ring)) (P_G : Group.Generators G ι_G) (R_G : List (RelSpec G))
    (D : Set G) (φ : D → R_ring) (hsurj : Function.Surjective φ)
    (hD : Set.IsPEDefinableIn P_G R_G 1 {a : Fin 1 → G | a 0 ∈ D})
    (hadd : Set.IsPEDefinableIn P_G R_G 3
      {a : Fin 3 → G | ∃ h : ∀ i, a i ∈ D, φ ⟨a 0, h 0⟩ + φ ⟨a 1, h 1⟩ = φ ⟨a 2, h 2⟩})
    (hmul : Set.IsPEDefinableIn P_G R_G 3
      {a : Fin 3 → G | ∃ h : ∀ i, a i ∈ D, φ ⟨a 0, h 0⟩ * φ ⟨a 1, h 1⟩ = φ ⟨a 2, h 2⟩})
    (heq : Set.IsPEDefinableIn P_G R_G 2
      {a : Fin 2 → G | ∃ h : ∀ i, a i ∈ D, φ ⟨a 0, h 0⟩ = φ ⟨a 1, h 1⟩})
    (hrels : ∀ r ∈ R_rel, Set.IsPEDefinableIn P_G R_G r.1
      {a : Fin r.1 → G | ∃ h : ∀ i, a i ∈ D, r.2 (fun i ↦ φ ⟨a i, h i⟩)}) :
    IsPEInterpretableRing R_ring R_rel P_G R_G := by
  refine ⟨1, {a : Fin 1 → G | a 0 ∈ D}, fun a ↦ φ ⟨a.1 0, a.2⟩, fun y ↦ ?_, hD,
    peDefinable_dimOne_lift (by convert hadd using 2),
    peDefinable_dimOne_lift (by convert hmul using 2),
    peDefinable_dimOne_lift (by convert heq using 2),
    fun r hr ↦ peDefinable_dimOne_lift (hrels r hr)⟩
  obtain ⟨⟨d, hd⟩, rfl⟩ := hsurj y; exact ⟨⟨fun _ ↦ d, hd⟩, rfl⟩
