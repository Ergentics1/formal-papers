module

public import PaperLib.Algebra.Semiring.AddIdempotent
public import PaperLib.GroupTheory.Semigroup.Presentation
public import Mathlib.Algebra.Free

/-!
# Distributive Word Normal Forms, Syntactic Congruences, and Word-Absorption Closure

Distributive word-support normal forms (`FirstOrder.Language.Term.wordSupport`) over `FreeSemigroup`
for the constant-free signature `FirstOrder.Language.addIdempSemiring`, the language semiring
`AddIdempSemiring.NonemptyFinLang`, syntactic derivability of normal-form equivalence from
`AddIdempSemiring.aiAxioms` (`AddIdempSemiring.derives_aiAxioms_of_wordSupport_eq`), word-absorption
decomposition of identities (`AddIdempSemiring.satisfiesEquation_iff_forall_wordSupport_absorb`),
syntactic congruences and quotients (`AddIdempSemiring.syntacticCongruence`,
`AddIdempSemiring.SyntacticQuotient`), and the semantic and syntactic word-absorption closure
theorems (`AddIdempSemiring.satisfiesEquation_absorb_iff`, `AddIdempSemiring.derives_absorb_iff`).

## Main declarations

- `FreeSemigroup.ofList`, `FreeSemigroup.last`, `FreeSemigroup.vars`,
  `FreeSemigroup.prependList`, `FreeSemigroup.appendList`, `FreeSemigroup.wrapList`,
  `FreeSemigroup.toTerm`, `FreeSemigroup.realize_toTerm`, `FreeSemigroup.varFinset_toTerm`.
- `AddIdempSemiring.mulFinset`, `AddIdempSemiring.NonemptyFinLang`,
  `FirstOrder.Language.Term.wordSupport`, `FirstOrder.Language.Term.varFinset_eq_biUnion_vars`,
  `FirstOrder.Language.Term.IsProper`, `FirstOrder.Language.Term.linearVars`,
  `FirstOrder.Language.Term.headVars`, `FirstOrder.Language.Term.headVars_nonempty`,
  `FirstOrder.Language.Term.lastVars`, `FirstOrder.Language.Term.lastVars_nonempty`.
- `AddIdempSemiring.realize_eq_finsetSum_wordSupport`,
  `AddIdempSemiring.realize_eq_of_wordSupport_eq`,
  `AddIdempSemiring.derives_aiAxioms_of_wordSupport_eq`,
  `AddIdempSemiring.derives_aiAxioms_toTerm_mul`,
  `AddIdempSemiring.satisfiesEquation_iff_forall_wordSupport_absorb`.
- `AddIdempSemiring.syntacticCongruence`, `AddIdempSemiring.SyntacticQuotient`,
  `AddIdempSemiring.WordAbsorbCl`, `AddIdempSemiring.wordAbsorbCl`,
  `AddIdempSemiring.satisfiesEquation_absorb_iff`,
  `AddIdempSemiring.satisfiesEquation_absorb_iff_fin`, `AddIdempSemiring.derives_absorb_iff`.
-/

@[expose] public section

universe u v
open FirstOrder FirstOrder.Language

/-! ### Nonempty Words (`FreeSemigroup`) and Distributive Normal Forms -/

namespace FreeSemigroup
section WordAPI
variable {α : Type*}

/-- Construct a word `FreeSemigroup α` from a nonempty list `l : List α` (`hl : l ≠ []`). -/
def ofList (l : List α) (hl : l ≠ []) : FreeSemigroup α :=
  ⟨l.head hl, l.tail⟩

theorem ofList_def (l : List α) (hl : l ≠ []) : ofList l hl = ⟨l.head hl, l.tail⟩ := rfl

@[simp, grind =] theorem toList_ofList (l : List α) (hl : l ≠ []) :
    (ofList l hl).toList = l := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons _ _ => rfl

@[simp, grind =] theorem ofList_toList (w : FreeSemigroup α) :
    ofList w.toList w.toList_ne_nil = w := toList_injective (toList_ofList _ _)

@[simp, grind =] theorem length_ofList (l : List α) (hl : l ≠ []) :
    (ofList l hl).length = l.length := by rw [← length_toList, toList_ofList]

/-- Last letter of a nonempty word `w : FreeSemigroup α`. -/
def last (w : FreeSemigroup α) : α := w.toList.getLast w.toList_ne_nil

theorem last_def (w : FreeSemigroup α) : w.last = w.toList.getLast w.toList_ne_nil := rfl

@[simp, grind =] theorem last_of (a : α) : (FreeSemigroup.of a).last = a := rfl

@[simp, grind =] theorem last_mul (u v : FreeSemigroup α) : (u * v).last = v.last := by
  simp [last_def, List.getLast_append_of_ne_nil]

@[simp, grind =] theorem head_reverse (w : FreeSemigroup α) : w.reverse.head = w.last := by
  have h1 : w.reverse.toList.head w.reverse.toList_ne_nil = w.reverse.head := rfl
  have h2 : w.reverse.toList.head w.reverse.toList_ne_nil =
      w.toList.reverse.head (List.reverse_ne_nil_iff.mpr w.toList_ne_nil) := by
    congr 1; exact toList_reverse w
  rw [← h1, h2, List.head_reverse]; rfl

@[simp, grind =] theorem last_reverse (w : FreeSemigroup α) : w.reverse.last = w.head := by
  simpa using (head_reverse w.reverse).symm

/-- Finite set of letters occurring in a nonempty word `w : FreeSemigroup α`. -/
def vars [DecidableEq α] (w : FreeSemigroup α) : Finset α := w.toList.toFinset

theorem vars_def [DecidableEq α] (w : FreeSemigroup α) : w.vars = w.toList.toFinset := rfl

@[simp, grind =] theorem mem_vars [DecidableEq α] {w : FreeSemigroup α} {a : α} :
    a ∈ w.vars ↔ a ∈ w.toList := List.mem_toFinset

@[simp, grind =] theorem vars_of [DecidableEq α] (a : α) :
    (FreeSemigroup.of a).vars = {a} := by ext; simp

@[simp, grind =] theorem vars_mul [DecidableEq α] (u v : FreeSemigroup α) :
    (u * v).vars = u.vars ∪ v.vars := by ext; simp

@[simp, grind =] theorem vars_reverse [DecidableEq α] (w : FreeSemigroup α) :
    w.reverse.vars = w.vars := by ext; simp

theorem vars_nonempty [DecidableEq α] (w : FreeSemigroup α) : w.vars.Nonempty :=
  ⟨w.head, mem_vars.mpr (by simp [toList_def])⟩

/-- Prepend a possibly empty list `l : List α` to a nonempty word `w`. -/
def prependList (l : List α) (w : FreeSemigroup α) : FreeSemigroup α :=
  match l with | [] => w | a :: t => ⟨a, t ++ w.toList⟩

theorem prependList_def (l : List α) (w : FreeSemigroup α) :
    prependList l w = match l with | [] => w | a :: t => ⟨a, t ++ w.toList⟩ := rfl

/-- Append a possibly empty list `r : List α` to a nonempty word `w`. -/
def appendList (w : FreeSemigroup α) (r : List α) : FreeSemigroup α := ⟨w.head, w.tail ++ r⟩

theorem appendList_def (w : FreeSemigroup α) (r : List α) :
    appendList w r = ⟨w.head, w.tail ++ r⟩ := rfl

/-- Surround a nonempty word `w` with left and right possibly empty word contexts `l, r`. -/
def wrapList (l : List α) (w : FreeSemigroup α) (r : List α) : FreeSemigroup α :=
  appendList (prependList l w) r

theorem wrapList_def (l : List α) (w : FreeSemigroup α) (r : List α) :
    wrapList l w r = appendList (prependList l w) r := rfl

@[simp, grind =] theorem toList_prependList (l : List α) (w : FreeSemigroup α) :
    (prependList l w).toList = l ++ w.toList := by cases l <;> rfl

@[simp, grind =] theorem toList_appendList (w : FreeSemigroup α) (r : List α) :
    (appendList w r).toList = w.toList ++ r := rfl

@[simp, grind =] theorem toList_wrapList (l : List α) (w : FreeSemigroup α) (r : List α) :
    (wrapList l w r).toList = l ++ w.toList ++ r := by simp [wrapList_def, List.append_assoc]

@[simp] theorem wrapList_nil (w : FreeSemigroup α) : wrapList [] w [] = w :=
  toList_injective (by simp)

theorem wrapList_wrapList (l₁ l₂ : List α) (w : FreeSemigroup α) (r₂ r₁ : List α) :
    wrapList l₁ (wrapList l₂ w r₂) r₁ = wrapList (l₁ ++ l₂) w (r₂ ++ r₁) :=
  toList_injective (by simp [List.append_assoc])

theorem wrapList_mul_left (l : List α) (u v : FreeSemigroup α) (r : List α) :
    wrapList l (u * v) r = wrapList l u (v.toList ++ r) :=
  toList_injective (by simp [List.append_assoc])

theorem wrapList_mul_right (l : List α) (u v : FreeSemigroup α) (r : List α) :
    wrapList l (u * v) r = wrapList (l ++ u.toList) v r :=
  toList_injective (by simp [List.append_assoc])

theorem wrapList_toList_nil (u v : FreeSemigroup α) : wrapList u.toList v [] = u * v :=
  toList_injective (by simp)

theorem wrapList_nil_toList (u v : FreeSemigroup α) : wrapList [] u v.toList = u * v :=
  toList_injective (by simp)

/-- Left-associated `addIdempSemiring`-term corresponding to a nonempty word `w`. -/
def toTerm (w : FreeSemigroup α) : addIdempSemiring.Term α :=
  w.tail.foldl (fun acc a ↦ AddIdempSemiring.mulTerm acc (.var a)) (.var w.head)

theorem toTerm_def (w : FreeSemigroup α) :
    w.toTerm = w.tail.foldl (fun acc a ↦ AddIdempSemiring.mulTerm acc (.var a)) (.var w.head) := rfl

@[simp, grind =] theorem toTerm_of (a : α) : (FreeSemigroup.of a).toTerm = .var a := rfl

private lemma realize_foldl_mulTerm {S : Type*} [Add S] [Semigroup S]
    [addIdempSemiring.Structure S] [AddIdempSemiring.CompatibleAddIdempSemiring S]
    (v : α → S) (t : addIdempSemiring.Term α) (l : List α) :
    (l.foldl (fun acc a ↦ AddIdempSemiring.mulTerm acc (.var a)) t).realize v =
      l.foldl (fun acc a ↦ acc * v a) (t.realize v) := by
  induction l generalizing t with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.foldl_cons, ih, AddIdempSemiring.realize_mulTerm, Term.realize_var]

/-- Realizing `w.toTerm` in any compatible semigroup structure equals `FreeSemigroup.lift v w`. -/
@[simp, grind =] theorem realize_toTerm {S : Type*} [Add S] [Semigroup S]
    [addIdempSemiring.Structure S] [AddIdempSemiring.CompatibleAddIdempSemiring S]
    (w : FreeSemigroup α) (v : α → S) : w.toTerm.realize v = FreeSemigroup.lift v w :=
  (realize_foldl_mulTerm v (.var w.head) w.tail).trans
    (FreeSemigroup.lift_mk_eq_foldl (f := v) (x := w.head) (xs := w.tail)).symm

private lemma varFinset_foldl_mulTerm [DecidableEq α] (t : addIdempSemiring.Term α) (l : List α) :
    (l.foldl (fun acc a ↦ AddIdempSemiring.mulTerm acc (.var a)) t).varFinset =
      t.varFinset ∪ l.toFinset := by
  induction l generalizing t with
  | nil => simp
  | cons a s ih =>
    rw [List.foldl_cons, ih, AddIdempSemiring.varFinset_mulTerm, List.toFinset_cons,
      Finset.insert_eq, Finset.union_assoc]; rfl

@[simp, grind =] theorem varFinset_toTerm [DecidableEq α] (w : FreeSemigroup α) :
    w.toTerm.varFinset = w.vars := by
  rw [toTerm_def, varFinset_foldl_mulTerm, vars_def, toList_def, List.toFinset_cons,
    Finset.insert_eq]; rfl

end WordAPI
end FreeSemigroup

/-! ### Finite Languages, `Term.wordSupport`, and Term Invariants -/

namespace AddIdempSemiring

/-- Setwise concatenation of two finite sets of nonempty words. -/
def mulFinset {α : Type*} [DecidableEq α] (s₁ s₂ : Finset (FreeSemigroup α)) :
    Finset (FreeSemigroup α) := s₁.biUnion fun u ↦ s₂.image (u * ·)

theorem mulFinset_def {α : Type*} [DecidableEq α] (s₁ s₂ : Finset (FreeSemigroup α)) :
    mulFinset s₁ s₂ = s₁.biUnion fun u ↦ s₂.image (u * ·) := rfl

@[simp, grind =] theorem mem_mulFinset {α : Type*} [DecidableEq α]
    {s₁ s₂ : Finset (FreeSemigroup α)} {w : FreeSemigroup α} :
    w ∈ mulFinset s₁ s₂ ↔ ∃ u ∈ s₁, ∃ v ∈ s₂, u * v = w := by simp [mulFinset_def]

theorem mulFinset_nonempty {α : Type*} [DecidableEq α] {s₁ s₂ : Finset (FreeSemigroup α)}
    (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) : (mulFinset s₁ s₂).Nonempty :=
  let ⟨u, hu⟩ := h₁; let ⟨v, hv⟩ := h₂; ⟨u * v, mem_mulFinset.mpr ⟨u, hu, v, hv, rfl⟩⟩

theorem mulFinset_assoc {α : Type*} [DecidableEq α] (s₁ s₂ s₃ : Finset (FreeSemigroup α)) :
    mulFinset (mulFinset s₁ s₂) s₃ = mulFinset s₁ (mulFinset s₂ s₃) := by
  ext w; simp only [mem_mulFinset]; constructor
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, x, hx, rfl⟩
    exact ⟨u, hu, v * x, ⟨v, hv, x, hx, rfl⟩, (mul_assoc u v x).symm⟩
  · rintro ⟨u, hu, _, ⟨v, hv, x, hx, rfl⟩, rfl⟩
    exact ⟨u * v, ⟨u, hu, v, hv, rfl⟩, x, hx, mul_assoc u v x⟩

theorem mulFinset_union_left {α : Type*} [DecidableEq α] (s₁ s₂ t : Finset (FreeSemigroup α)) :
    mulFinset (s₁ ∪ s₂) t = mulFinset s₁ t ∪ mulFinset s₂ t := by
  ext; simp only [mem_mulFinset, Finset.mem_union]; aesop

theorem mulFinset_union_right {α : Type*} [DecidableEq α] (s t₁ t₂ : Finset (FreeSemigroup α)) :
    mulFinset s (t₁ ∪ t₂) = mulFinset s t₁ ∪ mulFinset s t₂ := by
  ext; simp only [mem_mulFinset, Finset.mem_union]; aesop

/-- The ai-semiring of nonempty finite languages over `X`, under union and concatenation. -/
abbrev NonemptyFinLang (X : Type u) := {s : Finset (FreeSemigroup X) // s.Nonempty}

namespace NonemptyFinLang
/-- Singleton language `{of a}` of a single letter `a : X`. -/
def single {X : Type u} (a : X) : NonemptyFinLang X :=
  ⟨{FreeSemigroup.of a}, Finset.singleton_nonempty _⟩

theorem single_def {X : Type u} (a : X) :
    single a = ⟨{FreeSemigroup.of a}, Finset.singleton_nonempty _⟩ := rfl

/-- Singleton language `{w}` of a single nonempty word `w : FreeSemigroup X`. -/
def singleWord {X : Type u} (w : FreeSemigroup X) : NonemptyFinLang X :=
  ⟨{w}, Finset.singleton_nonempty w⟩

theorem singleWord_def {X : Type u} (w : FreeSemigroup X) :
    singleWord w = ⟨{w}, Finset.singleton_nonempty w⟩ := rfl

@[simp, grind =] theorem coe_single {X : Type u} (a : X) :
    (single a).1 = {FreeSemigroup.of a} := rfl

@[simp, grind =] theorem coe_singleWord {X : Type u} (w : FreeSemigroup X) :
    (singleWord w).1 = {w} := rfl

section Semiring
variable {X : Type u} [DecidableEq X]
/-- `AddIdempSemiring` instance on `NonemptyFinLang X` via union and setwise concatenation. -/
instance instAddIdempSemiring : AddIdempSemiring (NonemptyFinLang X) where
  add P Q := ⟨P.1 ∪ Q.1, P.2.mono Finset.subset_union_left⟩
  mul P Q := ⟨mulFinset P.1 Q.1, mulFinset_nonempty P.2 Q.2⟩
  add_assoc _ _ _ := Subtype.ext (Finset.union_assoc _ _ _)
  add_comm _ _ := Subtype.ext (Finset.union_comm _ _)
  add_self _ := Subtype.ext (Finset.union_idempotent _)
  mul_assoc _ _ _ := Subtype.ext (mulFinset_assoc _ _ _)
  left_distrib _ _ _ := Subtype.ext (mulFinset_union_right _ _ _)
  right_distrib _ _ _ := Subtype.ext (mulFinset_union_left _ _ _)

@[simp, grind =] theorem coe_add (P Q : NonemptyFinLang X) : (P + Q).1 = P.1 ∪ Q.1 := rfl

@[simp, grind =] theorem coe_mul (P Q : NonemptyFinLang X) :
    (P * Q).1 = mulFinset P.1 Q.1 := rfl

@[simp] theorem lift_single (w : FreeSemigroup X) :
    FreeSemigroup.lift (single (X := X)) w = singleWord w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => rfl
  | ih2 _ _ _ ih =>
    rw [map_mul, FreeSemigroup.lift_of, ih]; refine Subtype.ext (Finset.ext fun _ ↦ ?_)
    simp only [coe_mul, coe_single, coe_singleWord, mem_mulFinset, Finset.mem_singleton,
      exists_eq_left]; exact eq_comm
end Semiring
end NonemptyFinLang
end AddIdempSemiring

namespace FirstOrder.Language.Term
section NormalForm

/-- Distributive normal form support of an `addIdempSemiring`-term. -/
def wordSupport {α : Type*} [DecidableEq α] : addIdempSemiring.Term α → Finset (FreeSemigroup α)
  | .var a => {FreeSemigroup.of a}
  | .func .add ts => wordSupport (ts 0) ∪ wordSupport (ts 1)
  | .func .mul ts => AddIdempSemiring.mulFinset (wordSupport (ts 0)) (wordSupport (ts 1))

@[simp, grind =] theorem wordSupport_var {α : Type*} [DecidableEq α] (a : α) :
    (Term.var a : addIdempSemiring.Term α).wordSupport = {FreeSemigroup.of a} := rfl

@[simp, grind =] theorem wordSupport_addTerm {α : Type*} [DecidableEq α]
    (t₁ t₂ : addIdempSemiring.Term α) :
    (AddIdempSemiring.addTerm t₁ t₂).wordSupport = t₁.wordSupport ∪ t₂.wordSupport := rfl

@[simp, grind =] theorem wordSupport_mulTerm {α : Type*} [DecidableEq α]
    (t₁ t₂ : addIdempSemiring.Term α) :
    (AddIdempSemiring.mulTerm t₁ t₂).wordSupport =
      AddIdempSemiring.mulFinset t₁.wordSupport t₂.wordSupport := rfl

/-- The word support of every `addIdempSemiring`-term is nonempty. -/
theorem wordSupport_nonempty {α : Type*} [DecidableEq α] (t : addIdempSemiring.Term α) :
    t.wordSupport.Nonempty := by
  induction t using AddIdempSemiring.term_ind with
  | var _ => exact Finset.singleton_nonempty _
  | add _ _ ih₁ _ => exact ih₁.mono Finset.subset_union_left
  | mul _ _ ih₁ ih₂ => exact AddIdempSemiring.mulFinset_nonempty ih₁ ih₂

@[simp] theorem realize_nonemptyFinLang_single {α : Type*} [DecidableEq α]
    (t : addIdempSemiring.Term α) :
    (t.realize AddIdempSemiring.NonemptyFinLang.single).1 = t.wordSupport := by
  induction t using AddIdempSemiring.term_ind with
  | var _ => rfl | add _ _ ih₁ ih₂ => simp [ih₁, ih₂] | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Word support of a substituted term `t.subst σ`. -/
theorem wordSupport_subst {α β : Type*} [DecidableEq β]
    (t : addIdempSemiring.Term α) (σ : α → addIdempSemiring.Term β) :
    (t.subst σ).wordSupport =
      (t.realize (fun a ↦ (⟨(σ a).wordSupport, (σ a).wordSupport_nonempty⟩ :
        AddIdempSemiring.NonemptyFinLang β))).1 := by
  induction t using AddIdempSemiring.term_ind with
  | var _ => rfl | add _ _ ih₁ ih₂ => simp [ih₁, ih₂] | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Word support of `w.toTerm` is the singleton `{w}`. -/
@[simp, grind =] theorem wordSupport_toTerm {α : Type*} [DecidableEq α] (w : FreeSemigroup α) :
    w.toTerm.wordSupport = {w} := by
  rw [← realize_nonemptyFinLang_single, FreeSemigroup.realize_toTerm,
    AddIdempSemiring.NonemptyFinLang.lift_single, AddIdempSemiring.NonemptyFinLang.coe_singleWord]

/-- Word support of `t.reverse` is the image of `t.wordSupport` under `FreeSemigroup.reverse`. -/
@[simp, grind =] theorem wordSupport_reverse {α : Type*} [DecidableEq α]
    (t : addIdempSemiring.Term α) :
    t.reverse.wordSupport = t.wordSupport.image FreeSemigroup.reverse := by
  induction t using AddIdempSemiring.term_ind with
  | var _ => simp
  | add _ _ ih₁ ih₂ => simp [Finset.image_union, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ =>
    ext w
    simp only [reverse_mulTerm, wordSupport_mulTerm, ih₁, ih₂, AddIdempSemiring.mem_mulFinset,
      Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, _, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u * v, ⟨u, hu, v, hv, rfl⟩, FreeSemigroup.reverse_mul u v⟩
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨v.reverse, ⟨v, hv, rfl⟩, u.reverse, ⟨u, hu, rfl⟩, (FreeSemigroup.reverse_mul u v).symm⟩

/-- The variable set `t.varFinset` equals the union of `w.vars` over `w ∈ t.wordSupport`. -/
theorem varFinset_eq_biUnion_vars {α : Type*} [DecidableEq α] (t : addIdempSemiring.Term α) :
    t.varFinset = t.wordSupport.biUnion FreeSemigroup.vars := by
  induction t using AddIdempSemiring.term_ind with
  | var _ => ext; simp [Term.varFinset]
  | add _ _ ih₁ ih₂ =>
    rw [AddIdempSemiring.varFinset_addTerm, wordSupport_addTerm, Finset.union_biUnion, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ =>
    ext a
    simp only [AddIdempSemiring.varFinset_mulTerm, ih₁, ih₂, Finset.mem_union, Finset.mem_biUnion,
      wordSupport_mulTerm, AddIdempSemiring.mem_mulFinset]
    constructor
    · rintro (⟨u, hu, hau⟩ | ⟨v, hv, hav⟩)
      · rcases t₂.wordSupport_nonempty with ⟨v, hv⟩
        exact ⟨u * v, ⟨u, hu, v, hv, rfl⟩,
          (FreeSemigroup.vars_mul u v).symm ▸ Finset.mem_union.mpr (Or.inl hau)⟩
      · rcases t₁.wordSupport_nonempty with ⟨u, hu⟩
        exact ⟨u * v, ⟨u, hu, v, hv, rfl⟩,
          (FreeSemigroup.vars_mul u v).symm ▸ Finset.mem_union.mpr (Or.inr hav)⟩
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, h⟩
      rw [FreeSemigroup.vars_mul, Finset.mem_union] at h
      exact h.imp (fun hau ↦ ⟨u, hu, hau⟩) (fun hav ↦ ⟨v, hv, hav⟩)

/-- A term is *proper* if it contains at least one multiplication symbol. -/
def IsProper {α : Type*} : addIdempSemiring.Term α → Prop
  | .var _ => False | .func .add ts => IsProper (ts 0) ∨ IsProper (ts 1) | .func .mul _ => True

@[simp, grind =] theorem isProper_var {α : Type*} (a : α) :
    (Term.var a : addIdempSemiring.Term α).IsProper ↔ False := Iff.rfl

@[simp, grind =] theorem isProper_addTerm {α : Type*} (t₁ t₂ : addIdempSemiring.Term α) :
    (AddIdempSemiring.addTerm t₁ t₂).IsProper ↔ t₁.IsProper ∨ t₂.IsProper := Iff.rfl

@[simp, grind =] theorem isProper_mulTerm {α : Type*} (t₁ t₂ : addIdempSemiring.Term α) :
    (AddIdempSemiring.mulTerm t₁ t₂).IsProper ↔ True := Iff.rfl

/-- `t.IsProper` holds iff `t.wordSupport` contains a word of length at least `2`. -/
theorem isProper_iff_exists_wordSupport {α : Type*} [DecidableEq α]
    (t : addIdempSemiring.Term α) : t.IsProper ↔ ∃ w ∈ t.wordSupport, 2 ≤ w.length := by
  induction t using AddIdempSemiring.term_ind with
  | var _ => simp
  | add _ _ ih₁ ih₂ =>
    simp only [isProper_addTerm, wordSupport_addTerm, Finset.mem_union, ih₁, ih₂]; aesop
  | mul t₁ t₂ _ _ =>
    simp only [isProper_mulTerm, wordSupport_mulTerm, true_iff]
    rcases t₁.wordSupport_nonempty with ⟨u, hu⟩; rcases t₂.wordSupport_nonempty with ⟨v, hv⟩
    refine ⟨u * v, AddIdempSemiring.mem_mulFinset.mpr ⟨u, hu, v, hv, rfl⟩, ?_⟩
    rw [FreeSemigroup.length_mul]; unfold FreeSemigroup.length; omega

/-- Variables appearing as length-1 summands in `t` (its singleton-word support). -/
def linearVars {α : Type*} [DecidableEq α] : addIdempSemiring.Term α → Finset α
  | .var a => {a} | .func .add ts => linearVars (ts 0) ∪ linearVars (ts 1) | .func .mul _ => ∅

@[simp, grind =] theorem linearVars_var {α : Type*} [DecidableEq α] (a : α) :
    (Term.var a : addIdempSemiring.Term α).linearVars = {a} := rfl

@[simp, grind =] theorem linearVars_addTerm {α : Type*} [DecidableEq α]
    (t₁ t₂ : addIdempSemiring.Term α) :
    (AddIdempSemiring.addTerm t₁ t₂).linearVars = t₁.linearVars ∪ t₂.linearVars := rfl

@[simp, grind =] theorem linearVars_mulTerm {α : Type*} [DecidableEq α]
    (t₁ t₂ : addIdempSemiring.Term α) :
    (AddIdempSemiring.mulTerm t₁ t₂).linearVars = ∅ := rfl

theorem mem_linearVars_iff_of_mem_wordSupport {α : Type*} [DecidableEq α]
    (t : addIdempSemiring.Term α) (a : α) :
    a ∈ t.linearVars ↔ FreeSemigroup.of a ∈ t.wordSupport := by
  induction t using AddIdempSemiring.term_ind with
  | var _ =>
    simp only [linearVars_var, Finset.mem_singleton, wordSupport_var]
    exact ⟨fun h ↦ by subst h; rfl, congrArg FreeSemigroup.head⟩
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul _ _ _ _ =>
    simp only [linearVars_mulTerm, Finset.notMem_empty, wordSupport_mulTerm,
      AddIdempSemiring.mem_mulFinset, false_iff, not_exists, not_and]
    intro u _ v _ h; have hlen := congrArg FreeSemigroup.length h
    simp only [FreeSemigroup.length_mul, FreeSemigroup.length_of] at hlen
    unfold FreeSemigroup.length at hlen; omega

/-- First letters of all words in `t.wordSupport`. -/
def headVars {α : Type*} [DecidableEq α] : addIdempSemiring.Term α → Finset α
  | .var a => {a} | .func .add ts => headVars (ts 0) ∪ headVars (ts 1)
  | .func .mul ts => headVars (ts 0)

@[simp, grind =] theorem headVars_var {α : Type*} [DecidableEq α] (a : α) :
    (Term.var a : addIdempSemiring.Term α).headVars = {a} := rfl

@[simp, grind =] theorem headVars_addTerm {α : Type*} [DecidableEq α]
    (t₁ t₂ : addIdempSemiring.Term α) :
    (AddIdempSemiring.addTerm t₁ t₂).headVars = t₁.headVars ∪ t₂.headVars := rfl

@[simp, grind =] theorem headVars_mulTerm {α : Type*} [DecidableEq α]
    (t₁ t₂ : addIdempSemiring.Term α) :
    (AddIdempSemiring.mulTerm t₁ t₂).headVars = t₁.headVars := rfl

theorem headVars_eq_image_wordSupport {α : Type*} [DecidableEq α] (t : addIdempSemiring.Term α) :
    t.headVars = t.wordSupport.image FreeSemigroup.head := by
  induction t using AddIdempSemiring.term_ind with
  | var _ => simp
  | add _ _ ih₁ ih₂ => simp [Finset.image_union, ih₁, ih₂]
  | mul _ t₂ ih₁ _ =>
    ext a; simp only [headVars_mulTerm, wordSupport_mulTerm, ih₁, Finset.mem_image,
      AddIdempSemiring.mem_mulFinset]
    exact ⟨fun ⟨u, hu, h⟩ ↦ let ⟨v, hv⟩ := t₂.wordSupport_nonempty; ⟨u * v, ⟨u, hu, v, hv, rfl⟩, h⟩,
      fun ⟨_, ⟨u, hu, _, _, rfl⟩, h⟩ ↦ ⟨u, hu, h⟩⟩

/-- Last letters of all words in `t.wordSupport`. -/
def lastVars {α : Type*} [DecidableEq α] : addIdempSemiring.Term α → Finset α
  | .var a => {a} | .func .add ts => lastVars (ts 0) ∪ lastVars (ts 1)
  | .func .mul ts => lastVars (ts 1)

@[simp, grind =] theorem lastVars_var {α : Type*} [DecidableEq α] (a : α) :
    (Term.var a : addIdempSemiring.Term α).lastVars = {a} := rfl

@[simp, grind =] theorem lastVars_addTerm {α : Type*} [DecidableEq α]
    (t₁ t₂ : addIdempSemiring.Term α) :
    (AddIdempSemiring.addTerm t₁ t₂).lastVars = t₁.lastVars ∪ t₂.lastVars := rfl

@[simp, grind =] theorem lastVars_mulTerm {α : Type*} [DecidableEq α]
    (t₁ t₂ : addIdempSemiring.Term α) :
    (AddIdempSemiring.mulTerm t₁ t₂).lastVars = t₂.lastVars := rfl

theorem lastVars_eq_image_wordSupport {α : Type*} [DecidableEq α] (t : addIdempSemiring.Term α) :
    t.lastVars = t.wordSupport.image FreeSemigroup.last := by
  induction t using AddIdempSemiring.term_ind with
  | var _ => simp
  | add _ _ ih₁ ih₂ => simp [Finset.image_union, ih₁, ih₂]
  | mul t₁ _ _ ih₂ =>
    ext a; simp only [lastVars_mulTerm, wordSupport_mulTerm, ih₂, Finset.mem_image,
      AddIdempSemiring.mem_mulFinset]
    exact ⟨fun ⟨v, hv, h⟩ ↦ let ⟨u, hu⟩ := t₁.wordSupport_nonempty;
        ⟨u * v, ⟨u, hu, v, hv, rfl⟩, by rw [FreeSemigroup.last_mul, h]⟩,
      fun ⟨_, ⟨_, _, v, hv, rfl⟩, h⟩ ↦ ⟨v, hv, by rwa [FreeSemigroup.last_mul] at h⟩⟩

@[simp] theorem headVars_reverse {α : Type*} [DecidableEq α] (t : addIdempSemiring.Term α) :
    t.reverse.headVars = t.lastVars := by
  induction t using AddIdempSemiring.term_ind with
  | var _ => rfl | add _ _ ih₁ ih₂ => simp [ih₁, ih₂] | mul _ _ _ ih₂ => simp [ih₂]

@[simp] theorem lastVars_reverse {α : Type*} [DecidableEq α] (t : addIdempSemiring.Term α) :
    t.reverse.lastVars = t.headVars := by
  simpa using (headVars_reverse t.reverse).symm

/-- Every `addIdempSemiring`-term has at least one first letter. -/
theorem headVars_nonempty {α : Type*} [DecidableEq α] (t : addIdempSemiring.Term α) :
    t.headVars.Nonempty :=
  headVars_eq_image_wordSupport t ▸ t.wordSupport_nonempty.image _

/-- Every `addIdempSemiring`-term has at least one last letter. -/
theorem lastVars_nonempty {α : Type*} [DecidableEq α] (t : addIdempSemiring.Term α) :
    t.lastVars.Nonempty :=
  lastVars_eq_image_wordSupport t ▸ t.wordSupport_nonempty.image _

end NormalForm
end FirstOrder.Language.Term

namespace AddIdempSemiring
section NormalFormEvaluation

/-- Evaluating `t` along `σ : α → NonemptyFinLang β` and summing equals realizing `t` at the
summed valuation. -/
theorem realize_finsetSum_lang {S α β : Type*} [AddIdempSemiring S]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S] [DecidableEq β]
    (t : addIdempSemiring.Term α) (σ : α → NonemptyFinLang β) (v : β → S) :
    t.realize (fun a ↦ finsetSum (σ a).1 (σ a).2 (FreeSemigroup.lift v)) =
      finsetSum (t.realize σ).1 (t.realize σ).2 (FreeSemigroup.lift v) := by
  induction t using term_ind with
  | var _ => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    rw [realize_addTerm, ih₁, ih₂]
    have hc : ((addTerm t₁ t₂).realize σ).1 = (t₁.realize σ).1 ∪ (t₂.realize σ).1 := by
      rw [realize_addTerm]; rfl
    exact (finsetSum_union (t₁.realize σ).2 (t₂.realize σ).2 _).symm.trans
      (finsetSum_congr _ _ hc.symm fun _ _ ↦ rfl)
  | mul t₁ t₂ ih₁ ih₂ =>
    rw [realize_mulTerm, ih₁, ih₂, finsetSum_mul]
    have hc : ((mulTerm t₁ t₂).realize σ).1 = mulFinset (t₁.realize σ).1 (t₂.realize σ).1 := by
      rw [realize_mulTerm]; rfl
    refine natLE_antisymm ((finsetSum_natLE_iff _ _).mpr fun u hu ↦ ?_)
      ((finsetSum_natLE_iff _ _).mpr fun x hx ↦ ?_)
    · rw [mul_finsetSum, finsetSum_natLE_iff]; intro w hw; rw [← map_mul]
      exact natLE_finsetSum ((mulTerm t₁ t₂).realize σ).2 (FreeSemigroup.lift v)
        (hc.symm ▸ mem_mulFinset.mpr ⟨u, hu, w, hw, rfl⟩)
    · rcases mem_mulFinset.mp (hc ▸ hx) with ⟨u, hu, w, hw, rfl⟩; rw [map_mul]
      refine natLE_trans ?_ (natLE_finsetSum (t₁.realize σ).2
        (fun y ↦ FreeSemigroup.lift v y * finsetSum (t₂.realize σ).1 (t₂.realize σ).2
          (FreeSemigroup.lift v)) hu)
      rw [mul_finsetSum]
      exact natLE_finsetSum (t₂.realize σ).2 (fun z ↦ FreeSemigroup.lift v u *
        FreeSemigroup.lift v z) hw

/-- **Distributive normal form evaluation**: realizing `t` in a compatible `AddIdempSemiring S`
equals the `finsetSum` of `FreeSemigroup.lift v` over `t.wordSupport`. -/
theorem realize_eq_finsetSum_wordSupport {S α : Type*} [AddIdempSemiring S]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S] [DecidableEq α]
    (t : addIdempSemiring.Term α) (v : α → S) :
    t.realize v = finsetSum t.wordSupport t.wordSupport_nonempty (FreeSemigroup.lift v) := by
  simpa only [NonemptyFinLang.coe_single, finsetSum_singleton, FreeSemigroup.lift_of] using
    (realize_finsetSum_lang (S := S) t NonemptyFinLang.single v).trans
      (finsetSum_congr _ _ (Term.realize_nonemptyFinLang_single t) fun _ _ ↦ rfl)

/-- Two terms with identical `wordSupport` are equal in every compatible `AddIdempSemiring`. -/
theorem realize_eq_of_wordSupport_eq {S α : Type*} [AddIdempSemiring S]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S] [DecidableEq α]
    {t₁ t₂ : addIdempSemiring.Term α} (h : t₁.wordSupport = t₂.wordSupport) (v : α → S) :
    t₁.realize v = t₂.realize v := by
  rw [realize_eq_finsetSum_wordSupport, realize_eq_finsetSum_wordSupport]
  exact finsetSum_congr _ _ h fun _ _ ↦ rfl

/-- Two terms over `α` with identical `wordSupport` are syntactically derivably equal from
`aiAxioms` alone. -/
theorem derives_aiAxioms_of_wordSupport_eq {α : Type u} [DecidableEq α]
    {t₁ t₂ : addIdempSemiring.Term α} (h : t₁.wordSupport = t₂.wordSupport) :
    Derives (aiAxioms : Set addIdempSemiring.FinEquation) t₁ t₂ := by
  rw [derives_iff_forall_modelsFinEquations.{0, 0, u, u}]
  intro A hA
  have hmod := mem_modelsFinEquations_iff.mp hA
  have hai : ∀ e ∈ aiAxioms, SatisfiesEquation A e.2.1 e.2.2 :=
    fun e he ↦ hmod e (Finset.mem_coe.mpr he)
  let instA : AddIdempSemiring A := addIdempSemiringOfModels A hai
  have hcomp : @CompatibleAddIdempSemiring A instA.toAdd instA.toMul A.str :=
    compatible_addIdempSemiringOfModels A hai
  intro v; exact @realize_eq_of_wordSupport_eq A α instA A.str hcomp _ t₁ t₂ h v

/-- `aiAxioms` derives `(u * v).toTerm ≈ u.toTerm * v.toTerm` for all words `u, v`. -/
theorem derives_aiAxioms_toTerm_mul {α : Type u} {u v : FreeSemigroup α} :
    Derives (aiAxioms : Set addIdempSemiring.FinEquation)
      (u * v).toTerm (mulTerm u.toTerm v.toTerm) := by
  classical refine derives_aiAxioms_of_wordSupport_eq ?_; ext w; simp [eq_comm]

/-- Decomposition of an identity `P ≈ Q` in any compatible `AddIdempSemiring` into single-word
absorptions `w ⪯ Q` (`w ∈ P.wordSupport`) and `v ⪯ P` (`v ∈ Q.wordSupport`). -/
theorem satisfiesEquation_iff_forall_wordSupport_absorb {S α : Type*} [AddIdempSemiring S]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S] [DecidableEq α]
    (P Q : addIdempSemiring.Term α) :
    SatisfiesEquation S P Q ↔
      (∀ w ∈ P.wordSupport, SatisfiesEquation S (addTerm w.toTerm Q) Q) ∧
        (∀ w ∈ Q.wordSupport, SatisfiesEquation S (addTerm w.toTerm P) P) := by
  refine ⟨fun h ↦ ⟨fun w hw u ↦ ?_, fun w hw u ↦ ?_⟩, fun ⟨hPQ, hQP⟩ u ↦ natLE_antisymm ?_ ?_⟩
  · rw [realize_addTerm, FreeSemigroup.realize_toTerm, ← h u, ← natLE_iff,
      realize_eq_finsetSum_wordSupport]
    exact natLE_finsetSum P.wordSupport_nonempty (FreeSemigroup.lift u) hw
  · rw [realize_addTerm, FreeSemigroup.realize_toTerm, h u, ← natLE_iff,
      realize_eq_finsetSum_wordSupport]
    exact natLE_finsetSum Q.wordSupport_nonempty (FreeSemigroup.lift u) hw
  · rw [realize_eq_finsetSum_wordSupport P, finsetSum_natLE_iff]
    intro w hw; have h := hPQ w hw u
    rwa [realize_addTerm, FreeSemigroup.realize_toTerm, ← natLE_iff] at h
  · rw [realize_eq_finsetSum_wordSupport Q, finsetSum_natLE_iff]
    intro w hw; have h := hQP w hw u
    rwa [realize_addTerm, FreeSemigroup.realize_toTerm, ← natLE_iff] at h

end NormalFormEvaluation

/-! ### Syntactic Congruence on Nonempty Finite Languages -/

section SyntacticCongruence
variable {X : Type u} [DecidableEq X]

/-- The syntactic congruence `≡_K` on `NonemptyFinLang X` associated to `K`: `P ≡_K Q` iff
`l P r ⊆ K ↔ l Q r ⊆ K` for all possibly empty word contexts `l, r : List X`. -/
def syntacticCongruence (K : Set (FreeSemigroup X)) :
    addIdempSemiring.Congruence (NonemptyFinLang X) where
  r P Q := ∀ l r : List X,
    (∀ w ∈ P.1, FreeSemigroup.wrapList l w r ∈ K) ↔ (∀ w ∈ Q.1, FreeSemigroup.wrapList l w r ∈ K)
  iseqv :=
    ⟨fun _ _ _ ↦ Iff.rfl, fun h l r ↦ (h l r).symm, fun h₁ h₂ l r ↦ (h₁ l r).trans (h₂ l r)⟩
  fun_equiv' := fun {_} f {x y} hxy ↦ by
    cases f with
    | add =>
      intro l r
      change (∀ w ∈ (x 0).1 ∪ (x 1).1, FreeSemigroup.wrapList l w r ∈ K) ↔
        (∀ w ∈ (y 0).1 ∪ (y 1).1, FreeSemigroup.wrapList l w r ∈ K)
      simp only [Finset.mem_union, or_imp, forall_and]; exact and_congr (hxy 0 l r) (hxy 1 l r)
    | mul =>
      intro l r
      change (∀ w ∈ mulFinset (x 0).1 (x 1).1, FreeSemigroup.wrapList l w r ∈ K) ↔
        (∀ w ∈ mulFinset (y 0).1 (y 1).1, FreeSemigroup.wrapList l w r ∈ K)
      have hmul : ∀ A B : Finset (FreeSemigroup X),
          (∀ w ∈ mulFinset A B, FreeSemigroup.wrapList l w r ∈ K) ↔
            ∀ u ∈ A, ∀ v ∈ B, FreeSemigroup.wrapList l (u * v) r ∈ K := fun A B ↦
        ⟨fun h u hu v hv ↦ h (u * v) (mem_mulFinset.mpr ⟨u, hu, v, hv, rfl⟩),
         fun h _ hw ↦ let ⟨u, hu, v, hv, eq⟩ := mem_mulFinset.mp hw; eq ▸ h u hu v hv⟩
      rw [hmul, hmul]
      have hstep : ∀ (A₁ A₂ B₁ B₂ : Finset (FreeSemigroup X)),
          (∀ l' r', (∀ w ∈ A₁, FreeSemigroup.wrapList l' w r' ∈ K) →
            ∀ w ∈ A₂, FreeSemigroup.wrapList l' w r' ∈ K) →
          (∀ l' r', (∀ w ∈ B₁, FreeSemigroup.wrapList l' w r' ∈ K) →
            ∀ w ∈ B₂, FreeSemigroup.wrapList l' w r' ∈ K) →
          (∀ u ∈ A₁, ∀ v ∈ B₁, FreeSemigroup.wrapList l (u * v) r ∈ K) →
          ∀ u ∈ A₂, ∀ v ∈ B₂, FreeSemigroup.wrapList l (u * v) r ∈ K :=
        fun A₁ A₂ B₁ B₂ hA hB h u hu v hv ↦ by
          rw [FreeSemigroup.wrapList_mul_right]
          refine hB (l ++ u.toList) r (fun v' hv' ↦ ?_) v hv
          rw [← FreeSemigroup.wrapList_mul_right, FreeSemigroup.wrapList_mul_left]
          exact hA l (v'.toList ++ r)
            (fun u' hu' ↦ by rw [← FreeSemigroup.wrapList_mul_left]; exact h u' hu' v' hv') u hu
      exact ⟨hstep _ _ _ _ (fun l' r' ↦ (hxy 0 l' r').mp) (fun l' r' ↦ (hxy 1 l' r').mp),
        hstep _ _ _ _ (fun l' r' ↦ (hxy 0 l' r').mpr) (fun l' r' ↦ (hxy 1 l' r').mpr)⟩

theorem syntacticCongruence_def (K : Set (FreeSemigroup X)) (P Q : NonemptyFinLang X) :
    syntacticCongruence K P Q = ∀ l r : List X,
      (∀ w ∈ P.1, FreeSemigroup.wrapList l w r ∈ K) ↔
        (∀ w ∈ Q.1, FreeSemigroup.wrapList l w r ∈ K) := rfl

@[simp, grind =] theorem syntacticCongruence_rel (K : Set (FreeSemigroup X))
    (P Q : NonemptyFinLang X) :
    syntacticCongruence K P Q ↔
      ∀ l r : List X, (∀ w ∈ P.1, FreeSemigroup.wrapList l w r ∈ K) ↔
        (∀ w ∈ Q.1, FreeSemigroup.wrapList l w r ∈ K) := Iff.rfl

/-- The syntactic quotient semiring `NonemptyFinLang X / ≡_K` associated to `K`. -/
def SyntacticQuotient (K : Set (FreeSemigroup X)) : Type u := (syntacticCongruence K).Quotient

theorem SyntacticQuotient.def_eq (K : Set (FreeSemigroup X)) :
    SyntacticQuotient K = (syntacticCongruence K).Quotient := rfl

/-- First-order `addIdempSemiring.Structure` on `SyntacticQuotient K`. -/
instance instStructureSyntacticQuotient (K : Set (FreeSemigroup X)) :
    addIdempSemiring.Structure (SyntacticQuotient K) :=
  inferInstanceAs <| addIdempSemiring.Structure (syntacticCongruence K).Quotient

/-- `AddIdempSemiring` instance on `SyntacticQuotient K`. -/
noncomputable instance instAddIdempSemiringSyntacticQuotient (K : Set (FreeSemigroup X)) :
    AddIdempSemiring (SyntacticQuotient K) := addIdempSemiringOfCongruence (syntacticCongruence K)

/-- Compatibility of `SyntacticQuotient K`'s `AddIdempSemiring` and quotient structure. -/
instance instCompatibleSyntacticQuotient (K : Set (FreeSemigroup X)) :
    CompatibleAddIdempSemiring (SyntacticQuotient K) :=
  compatible_addIdempSemiringOfCongruence (syntacticCongruence K)

/-- Canonical surjective homomorphism `NonemptyFinLang X → SyntacticQuotient K`. -/
def SyntacticQuotient.mk (K : Set (FreeSemigroup X)) :
    NonemptyFinLang X →[addIdempSemiring] SyntacticQuotient K := (syntacticCongruence K).quotMk

theorem SyntacticQuotient.mk_def (K : Set (FreeSemigroup X)) :
    SyntacticQuotient.mk K = (syntacticCongruence K).quotMk := rfl

/-- `SyntacticQuotient.mk K` is surjective. -/
theorem SyntacticQuotient.mk_surjective (K : Set (FreeSemigroup X)) :
    Function.Surjective (SyntacticQuotient.mk K) := (syntacticCongruence K).quotMk_surjective

@[simp, grind =] theorem SyntacticQuotient.mk_eq_iff (K : Set (FreeSemigroup X))
    (P Q : NonemptyFinLang X) :
    SyntacticQuotient.mk K P = SyntacticQuotient.mk K Q ↔ syntacticCongruence K P Q :=
  (syntacticCongruence K).quotMk_eq_iff

@[simp] theorem SyntacticQuotient.mk_add (K : Set (FreeSemigroup X)) (P Q : NonemptyFinLang X) :
    SyntacticQuotient.mk K (P + Q) = SyntacticQuotient.mk K P + SyntacticQuotient.mk K Q := by
  simpa only [CompatibleAddIdempSemiring.funMap_add, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] using (SyntacticQuotient.mk K).map_fun addIdempAddFunc ![P, Q]

@[simp] theorem SyntacticQuotient.mk_mul (K : Set (FreeSemigroup X)) (P Q : NonemptyFinLang X) :
    SyntacticQuotient.mk K (P * Q) = SyntacticQuotient.mk K P * SyntacticQuotient.mk K Q := by
  simpa only [CompatibleAddIdempSemiring.funMap_mul, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] using (SyntacticQuotient.mk K).map_fun addIdempMulFunc ![P, Q]

end SyntacticCongruence

/-! ### Word-Absorption Closure -/

section EvalWrapHelpers
variable {α : Type u}

private def evalPrependList {S : Type*} [Semigroup S] (v : α → S) : List α → S → S
  | [], x => x | a :: t, x => FreeSemigroup.lift v ⟨a, t⟩ * x

private def evalAppendList {S : Type*} [Semigroup S] (v : α → S) (x : S) : List α → S
  | [] => x | a :: t => x * FreeSemigroup.lift v ⟨a, t⟩

private def evalWrapList {S : Type*} [Semigroup S] (v : α → S) (l : List α) (x : S)
    (r : List α) : S := evalAppendList v (evalPrependList v l x) r

private lemma evalWrapList_lift {S : Type*} [Semigroup S] (v : α → S) (l : List α)
    (w : FreeSemigroup α) (r : List α) :
    FreeSemigroup.lift v (FreeSemigroup.wrapList l w r) =
      evalWrapList v l (FreeSemigroup.lift v w) r := by
  have hp : FreeSemigroup.lift v (FreeSemigroup.prependList l w) =
      evalPrependList v l (FreeSemigroup.lift v w) := by
    cases l with | nil => rfl | cons a t => exact map_mul (FreeSemigroup.lift v) ⟨a, t⟩ w
  have ha : ∀ u : FreeSemigroup α, FreeSemigroup.lift v (FreeSemigroup.appendList u r) =
      evalAppendList v (FreeSemigroup.lift v u) r := fun u ↦ by
    cases r with
    | nil => cases u; simp [FreeSemigroup.appendList, evalAppendList]
    | cons a t => exact map_mul (FreeSemigroup.lift v) u ⟨a, t⟩
  rw [FreeSemigroup.wrapList_def, ha, hp]; rfl

private lemma evalWrapList_mono {S : Type*} [AddIdempSemiring S] (v : α → S) (l r : List α)
    {x y : S} (h : natLE x y) : natLE (evalWrapList v l x r) (evalWrapList v l y r) := by
  have h1 : natLE (evalPrependList v l x) (evalPrependList v l y) := by
    cases l with | nil => exact h | cons _ _ => exact mul_natLE_mul_left _ h
  cases r with | nil => exact h1 | cons _ _ => exact mul_natLE_mul_right h1 _

private lemma evalWrapList_finsetSum {S ι : Type*} [AddIdempSemiring S] (v : α → S)
    (l r : List α) (s : Finset ι) (hs : s.Nonempty) (f : ι → S) :
    evalWrapList v l (finsetSum s hs f) r = finsetSum s hs fun i ↦ evalWrapList v l (f i) r := by
  have h1 : evalPrependList v l (finsetSum s hs f) =
      finsetSum s hs fun i ↦ evalPrependList v l (f i) := by
    cases l with | nil => rfl | cons _ _ => exact mul_finsetSum _ hs f
  rw [evalWrapList, h1]; cases r with | nil => rfl | cons _ _ => exact finsetSum_mul hs _ _

end EvalWrapHelpers

section WordAbsorptionClosure
variable {α : Type u} [DecidableEq α]

/-- Inductive word-absorption closure of a word set `A` under finitary equations `E`. -/
inductive WordAbsorbCl (E : Set addIdempSemiring.FinEquation) (A : Set (FreeSemigroup α)) :
    FreeSemigroup α → Prop
  /-- Generators in `A` belong to the closure. -/
  | base {w : FreeSemigroup α} : w ∈ A → WordAbsorbCl E A w
  /-- Left-to-right absorption step from `e ∈ E`. -/
  | step_left {e : addIdempSemiring.FinEquation} (he : e ∈ E)
      (σ : Fin e.1 → NonemptyFinLang α) (l r : List α)
      (hprem : ∀ u ∈ (e.2.2.realize σ).1, WordAbsorbCl E A (FreeSemigroup.wrapList l u r))
      {w : FreeSemigroup α} (hw : w ∈ (e.2.1.realize σ).1) :
      WordAbsorbCl E A (FreeSemigroup.wrapList l w r)
  /-- Right-to-left absorption step from `e ∈ E`. -/
  | step_right {e : addIdempSemiring.FinEquation} (he : e ∈ E)
      (σ : Fin e.1 → NonemptyFinLang α) (l r : List α)
      (hprem : ∀ u ∈ (e.2.1.realize σ).1, WordAbsorbCl E A (FreeSemigroup.wrapList l u r))
      {w : FreeSemigroup α} (hw : w ∈ (e.2.2.realize σ).1) :
      WordAbsorbCl E A (FreeSemigroup.wrapList l w r)

/-- Set-valued word-absorption closure `cl_E(A)` of a set of nonempty words `A`. -/
def wordAbsorbCl (E : Set addIdempSemiring.FinEquation) (A : Set (FreeSemigroup α)) :
    Set (FreeSemigroup α) := {w | WordAbsorbCl E A w}

theorem wordAbsorbCl_def (E : Set addIdempSemiring.FinEquation) (A : Set (FreeSemigroup α)) :
    wordAbsorbCl E A = {w | WordAbsorbCl E A w} := rfl

@[simp, grind =] theorem mem_wordAbsorbCl_iff (E : Set addIdempSemiring.FinEquation)
    (A : Set (FreeSemigroup α)) (w : FreeSemigroup α) :
    w ∈ wordAbsorbCl E A ↔ WordAbsorbCl E A w := Iff.rfl

/-- Extensivity: `A ⊆ wordAbsorbCl E A`. -/
theorem subset_wordAbsorbCl (E : Set addIdempSemiring.FinEquation) (A : Set (FreeSemigroup α)) :
    A ⊆ wordAbsorbCl E A := fun _ hw ↦ WordAbsorbCl.base hw

/-- Monotonicity of `wordAbsorbCl E`. -/
theorem wordAbsorbCl_mono {E : Set addIdempSemiring.FinEquation}
    {A B : Set (FreeSemigroup α)} (hAB : A ⊆ B) : wordAbsorbCl E A ⊆ wordAbsorbCl E B := by
  intro w hw; induction hw with
  | base h => exact WordAbsorbCl.base (hAB h)
  | step_left he σ l r _ hw ih => exact WordAbsorbCl.step_left he σ l r ih hw
  | step_right he σ l r _ hw ih => exact WordAbsorbCl.step_right he σ l r ih hw

/-- Monotonicity of `wordAbsorbCl` in the axiom set `E`. -/
theorem wordAbsorbCl_mono_axioms {E₁ E₂ : Set addIdempSemiring.FinEquation}
    (hE : E₁ ⊆ E₂) (A : Set (FreeSemigroup α)) : wordAbsorbCl E₁ A ⊆ wordAbsorbCl E₂ A := by
  intro w hw; induction hw with
  | base h => exact WordAbsorbCl.base h
  | step_left he σ l r _ hw ih => exact WordAbsorbCl.step_left (hE he) σ l r ih hw
  | step_right he σ l r _ hw ih => exact WordAbsorbCl.step_right (hE he) σ l r ih hw

/-- Idempotence of `wordAbsorbCl E`. -/
@[simp] theorem wordAbsorbCl_idem (E : Set addIdempSemiring.FinEquation)
    (A : Set (FreeSemigroup α)) : wordAbsorbCl E (wordAbsorbCl E A) = wordAbsorbCl E A := by
  refine Set.Subset.antisymm (fun w hw ↦ ?_) (subset_wordAbsorbCl E _)
  induction hw with
  | base h => exact h
  | step_left he σ l r _ hw ih => exact WordAbsorbCl.step_left he σ l r ih hw
  | step_right he σ l r _ hw ih => exact WordAbsorbCl.step_right he σ l r ih hw

/-- Context compatibility: wrapping in `l · r` commutes with word-absorption closure. -/
theorem wrapList_mem_wordAbsorbCl {E : Set addIdempSemiring.FinEquation}
    {A : Set (FreeSemigroup α)} (l r : List α) {w : FreeSemigroup α}
    (hw : w ∈ wordAbsorbCl E A) :
    FreeSemigroup.wrapList l w r ∈ wordAbsorbCl E ((fun u ↦ FreeSemigroup.wrapList l u r) '' A) :=
  by
  induction hw with
  | base h => exact WordAbsorbCl.base ⟨_, h, rfl⟩
  | step_left he σ l' r' _ hw ih =>
    rw [FreeSemigroup.wrapList_wrapList]; exact WordAbsorbCl.step_left he σ (l ++ l') (r' ++ r)
      (fun u hu ↦ by rw [← FreeSemigroup.wrapList_wrapList]; exact ih u hu) hw
  | step_right he σ l' r' _ hw ih =>
    rw [FreeSemigroup.wrapList_wrapList]; exact WordAbsorbCl.step_right he σ (l ++ l') (r' ++ r)
      (fun u hu ↦ by rw [← FreeSemigroup.wrapList_wrapList]; exact ih u hu) hw

/-- Congruence on `NonemptyFinLang α` equating two finite languages with equal closure. -/
def wordAbsorbCongr (E : Set addIdempSemiring.FinEquation) :
    addIdempSemiring.Congruence (NonemptyFinLang α) where
  r P Q := wordAbsorbCl E (P.1 : Set (FreeSemigroup α)) =
    wordAbsorbCl E (Q.1 : Set (FreeSemigroup α))
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  fun_equiv' := fun {_} f {x y} hxy ↦ by
    cases f with
    | add =>
      change wordAbsorbCl E (((x 0).1 ∪ (x 1).1 : Finset (FreeSemigroup α)) :
        Set (FreeSemigroup α)) =
        wordAbsorbCl E (((y 0).1 ∪ (y 1).1 : Finset (FreeSemigroup α)) : Set (FreeSemigroup α))
      have hU : ∀ A B : Set (FreeSemigroup α),
          wordAbsorbCl E (A ∪ B) = wordAbsorbCl E (wordAbsorbCl E A ∪ wordAbsorbCl E B) :=
        fun A B ↦ Set.Subset.antisymm (wordAbsorbCl_mono (Set.union_subset_union
          (subset_wordAbsorbCl E A) (subset_wordAbsorbCl E B))) <| by
          rw [← wordAbsorbCl_idem E (A ∪ B)]
          exact wordAbsorbCl_mono (Set.union_subset (wordAbsorbCl_mono Set.subset_union_left)
            (wordAbsorbCl_mono Set.subset_union_right))
      simp only [Finset.coe_union]; rw [hU, hxy 0, hxy 1, ← hU]
    | mul =>
      change wordAbsorbCl E ((mulFinset (x 0).1 (x 1).1 : Finset (FreeSemigroup α)) :
        Set (FreeSemigroup α)) =
        wordAbsorbCl E ((mulFinset (y 0).1 (y 1).1 : Finset (FreeSemigroup α)) :
          Set (FreeSemigroup α))
      let setMul (A B : Set (FreeSemigroup α)) : Set (FreeSemigroup α) :=
        {w | ∃ u ∈ A, ∃ v ∈ B, u * v = w}
      have hcoe : ∀ P Q : Finset (FreeSemigroup α),
          ((mulFinset P Q : Finset (FreeSemigroup α)) : Set (FreeSemigroup α)) =
            setMul (P : Set (FreeSemigroup α)) (Q : Set (FreeSemigroup α)) := fun P Q ↦
        Set.ext fun _ ↦ by simp [setMul, mem_mulFinset]
      have hM : ∀ A B : Set (FreeSemigroup α),
          wordAbsorbCl E (setMul A B) =
            wordAbsorbCl E (setMul (wordAbsorbCl E A) (wordAbsorbCl E B)) := fun A B ↦ by
        refine Set.Subset.antisymm (wordAbsorbCl_mono fun _ ⟨u, hu, v, hv, eq⟩ ↦
          ⟨u, subset_wordAbsorbCl E A hu, v, subset_wordAbsorbCl E B hv, eq⟩) ?_
        rw [← wordAbsorbCl_idem E (setMul A B)]; refine wordAbsorbCl_mono ?_
        have hr : setMul A (wordAbsorbCl E B) ⊆ wordAbsorbCl E (setMul A B) := by
          rintro _ ⟨u, hu, v, hv, rfl⟩; rw [← FreeSemigroup.wrapList_toList_nil]
          refine wordAbsorbCl_mono ?_ (wrapList_mem_wordAbsorbCl u.toList [] hv)
          rintro _ ⟨b, hb, rfl⟩; exact ⟨u, hu, b, hb, (FreeSemigroup.wrapList_toList_nil u b).symm⟩
        rintro _ ⟨u, hu, v, hv, rfl⟩; rw [← FreeSemigroup.wrapList_nil_toList]
        refine (wordAbsorbCl_idem E (setMul A B)) ▸ wordAbsorbCl_mono ?_
          (wrapList_mem_wordAbsorbCl [] v.toList hu)
        rintro _ ⟨a, ha, rfl⟩; dsimp only; rw [FreeSemigroup.wrapList_nil_toList]
        exact hr ⟨a, ha, v, hv, rfl⟩
      rw [hcoe, hcoe, hM, hxy 0, hxy 1, ← hM]

theorem wordAbsorbCongr_def (E : Set addIdempSemiring.FinEquation) (P Q : NonemptyFinLang α) :
    wordAbsorbCongr E P Q = (wordAbsorbCl E (P.1 : Set (FreeSemigroup α)) =
      wordAbsorbCl E (Q.1 : Set (FreeSemigroup α))) := rfl

@[simp, grind =] theorem wordAbsorbCongr_rel (E : Set addIdempSemiring.FinEquation)
    (P Q : NonemptyFinLang α) :
    wordAbsorbCongr E P Q ↔
      wordAbsorbCl E (P.1 : Set (FreeSemigroup α)) =
        wordAbsorbCl E (Q.1 : Set (FreeSemigroup α)) := Iff.rfl

/-- **Word-absorption closure theorem**: for any set `E` of finitary `addIdempSemiring`
equations, any word `w : FreeSemigroup α`, and any term `P` over `α : Type u`, every
`AddIdempSemiring` `S : Type u` modeling `E` satisfies `w ⪯ P` if and only if
`w ∈ wordAbsorbCl E (P.wordSupport : Set (FreeSemigroup α))`. -/
theorem satisfiesEquation_absorb_iff (E : Set addIdempSemiring.FinEquation)
    (w : FreeSemigroup α) (P : addIdempSemiring.Term α) :
    (∀ (S : Type u) [AddIdempSemiring S],
      (∀ e ∈ E, SatisfiesEquation S e.2.1 e.2.2) →
      SatisfiesEquation S (addTerm w.toTerm P) P) ↔
    w ∈ wordAbsorbCl E (P.wordSupport : Set (FreeSemigroup α)) := by
  constructor
  · intro hAll
    let c := wordAbsorbCongr (α := α) E
    let instAI : AddIdempSemiring c.Quotient := addIdempSemiringOfCongruence c
    have hcomp : @CompatibleAddIdempSemiring c.Quotient instAI.toAdd instAI.toMul _ :=
      compatible_addIdempSemiringOfCongruence c
    have hmod_q : ∀ e ∈ E, @SatisfiesEquation _ c.Quotient c.instStructureQuotient _ e.2.1 e.2.2 :=
      fun e he v ↦ by
      choose σ hσ using fun i ↦ c.quotMk_surjective (v i)
      have hv : c.quotMk ∘ σ = v := funext hσ
      rw [← hv, c.realize_term_quotMk, c.realize_term_quotMk, c.quotMk_eq_iff]
      change wordAbsorbCl E ((e.2.1.realize σ).1 : Set (FreeSemigroup α)) =
        wordAbsorbCl E ((e.2.2.realize σ).1 : Set (FreeSemigroup α))
      refine Set.Subset.antisymm ?_ ?_
      · rw [← wordAbsorbCl_idem E ((e.2.2.realize σ).1 : Set (FreeSemigroup α))]
        exact wordAbsorbCl_mono fun u hu ↦ FreeSemigroup.wrapList_nil u ▸
          WordAbsorbCl.step_left he σ [] []
            (fun x hx ↦ by rw [FreeSemigroup.wrapList_nil]; exact WordAbsorbCl.base hx) hu
      · rw [← wordAbsorbCl_idem E ((e.2.1.realize σ).1 : Set (FreeSemigroup α))]
        exact wordAbsorbCl_mono fun u hu ↦ FreeSemigroup.wrapList_nil u ▸
          WordAbsorbCl.step_right he σ [] []
            (fun x hx ↦ by rw [FreeSemigroup.wrapList_nil]; exact WordAbsorbCl.base hx) hu
    have hmod : ∀ e ∈ E, @SatisfiesEquation _ c.Quotient (@toStructure c.Quotient instAI) _
        e.2.1 e.2.2 := fun e he ↦
      (@satisfiesEquation_iff_of_compatible (Fin e.1) c.Quotient instAI.toAdd instAI.toMul
        c.instStructureQuotient (@toStructure c.Quotient instAI) hcomp
        (@instCompatibleToStructure c.Quotient instAI) e.2.1 e.2.2).mp (hmod_q e he)
    have hsat := (@satisfiesEquation_iff_of_compatible α c.Quotient instAI.toAdd instAI.toMul
      c.instStructureQuotient (@toStructure c.Quotient instAI) hcomp
      (@instCompatibleToStructure c.Quotient instAI) _ _).mpr (hAll c.Quotient hmod)
    have hev := hsat (c.quotMk ∘ NonemptyFinLang.single)
    rw [c.realize_term_quotMk, c.realize_term_quotMk, c.quotMk_eq_iff] at hev
    change wordAbsorbCl E (((addTerm w.toTerm P).realize NonemptyFinLang.single).1 :
      Set (FreeSemigroup α)) =
      wordAbsorbCl E ((P.realize NonemptyFinLang.single).1 : Set (FreeSemigroup α)) at hev
    rw [Term.realize_nonemptyFinLang_single, Term.realize_nonemptyFinLang_single] at hev
    exact hev ▸ subset_wordAbsorbCl E _ (by simp [Term.wordSupport_addTerm])
  · intro hw S _ hS v
    rw [realize_addTerm, FreeSemigroup.realize_toTerm]
    change natLE (FreeSemigroup.lift v w) (P.realize v)
    have hstep : ∀ {n : ℕ} {t₁ t₂ : addIdempSemiring.Term (Fin n)}
        (h12 : SatisfiesEquation S t₁ t₂) (σ : Fin n → NonemptyFinLang α) (l r : List α)
        (ih : ∀ u ∈ (t₂.realize σ).1, natLE (FreeSemigroup.lift v (FreeSemigroup.wrapList l u r))
          (P.realize v)) {u : FreeSemigroup α} (hu : u ∈ (t₁.realize σ).1),
        natLE (FreeSemigroup.lift v (FreeSemigroup.wrapList l u r)) (P.realize v) := by
      intro n t₁ t₂ h12 σ l r ih u hu; rw [evalWrapList_lift]
      let v' : Fin n → S := fun i ↦ finsetSum (σ i).1 (σ i).2 (FreeSemigroup.lift v)
      have hle1 : natLE (FreeSemigroup.lift v u) (t₁.realize v') := by
        rw [realize_finsetSum_lang]; exact natLE_finsetSum (t₁.realize σ).2 _ hu
      have hle2 : natLE (evalWrapList v l (t₂.realize v') r) (P.realize v) := by
        rw [realize_finsetSum_lang, evalWrapList_finsetSum, finsetSum_natLE_iff]
        intro x hx; rw [← evalWrapList_lift]; exact ih x hx
      exact natLE_trans ((h12 v') ▸ evalWrapList_mono v l r hle1) hle2
    induction hw with
    | base h =>
      rw [realize_eq_finsetSum_wordSupport]
      exact natLE_finsetSum P.wordSupport_nonempty (FreeSemigroup.lift v) h
    | step_left he σ l r _ hw ih => exact hstep (hS _ he) σ l r ih hw
    | step_right he σ l r _ hw ih => exact hstep (hS _ he).symm σ l r ih hw

/-- Specialized `Type 0` / `Fin n` form of the word-absorption closure theorem. -/
theorem satisfiesEquation_absorb_iff_fin {n : ℕ} (E : Set addIdempSemiring.FinEquation)
    (w : FreeSemigroup (Fin n)) (P : addIdempSemiring.Term (Fin n)) :
    (∀ (S : Type) [AddIdempSemiring S],
      (∀ e ∈ E, SatisfiesEquation S e.2.1 e.2.2) →
      SatisfiesEquation S (addTerm w.toTerm P) P) ↔
    w ∈ wordAbsorbCl E (P.wordSupport : Set (FreeSemigroup (Fin n))) :=
  satisfiesEquation_absorb_iff E w P

/-- Syntactic derivability form of the word-absorption closure theorem over `Fin n`:
`aiAxioms ∪ E` derives `w ⪯ P` iff `w ∈ wordAbsorbCl E (P.wordSupport)`. -/
theorem derives_absorb_iff {n : ℕ} (E : Set addIdempSemiring.FinEquation)
    (w : FreeSemigroup (Fin n)) (P : addIdempSemiring.Term (Fin n)) :
    Derives ((aiAxioms : Set addIdempSemiring.FinEquation) ∪ E) (addTerm w.toTerm P) P ↔
      w ∈ wordAbsorbCl E (P.wordSupport : Set (FreeSemigroup (Fin n))) :=
  (derives_aiAxioms_union_iff.{0}).trans (satisfiesEquation_absorb_iff_fin E w P)

end WordAbsorptionClosure

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Positive witness for `Term.IsProper`: `x₀ * x₁` is proper. -/
theorem exists_isProper_term : ∃ t : addIdempSemiring.Term (Fin 2), t.IsProper :=
  ⟨mulTerm (.var 0) (.var 1), trivial⟩

/-- Negative witness for `Term.IsProper`: `x₀ + x₁` is not proper. -/
theorem exists_not_isProper_term : ∃ t : addIdempSemiring.Term (Fin 2), ¬ t.IsProper :=
  ⟨addTerm (.var 0) (.var 1), by simp⟩

/-- Active non-vacuity witness: `SyntacticQuotient` of `{of 0}` over `Fin 2` is nontrivial. -/
theorem nontrivial_syntacticQuotient_singleton :
    Nontrivial (SyntacticQuotient ({FreeSemigroup.of (0 : Fin 2)} : Set (FreeSemigroup (Fin 2)))) :=
  ⟨SyntacticQuotient.mk _ (NonemptyFinLang.single 0),
   SyntacticQuotient.mk _ (NonemptyFinLang.single 1), fun h ↦ by
    have h0 := ((SyntacticQuotient.mk_eq_iff _ _ _).mp h [] []).mp (by simp)
      (FreeSemigroup.of 1) (by simp)
    simpa [FreeSemigroup.wrapList_nil] using congrArg FreeSemigroup.head h0⟩

/-- Positive and negative witnesses for `wordAbsorbCl` under empty axioms `∅`. -/
theorem wordAbsorbCl_empty_eq {α : Type u} [DecidableEq α] (A : Set (FreeSemigroup α)) :
    wordAbsorbCl ∅ A = A :=
  Set.Subset.antisymm (fun _ hw ↦ by induction hw with
    | base h => exact h | step_left he => exact he.elim | step_right he => exact he.elim)
    (subset_wordAbsorbCl ∅ A)

/-- Active witness showing `wordAbsorbCl ∅` separates distinct words over `Fin 2`. -/
theorem exists_mem_and_notMem_wordAbsorbCl :
    ∃ (E : Set addIdempSemiring.FinEquation) (A : Set (FreeSemigroup (Fin 2)))
      (u v : FreeSemigroup (Fin 2)), u ∈ wordAbsorbCl E A ∧ v ∉ wordAbsorbCl E A :=
  ⟨∅, {FreeSemigroup.of 0}, FreeSemigroup.of 0, FreeSemigroup.of 1,
    WordAbsorbCl.base rfl, fun h ↦ by
      have heq := (wordAbsorbCl_empty_eq _).subset h
      cases congrArg FreeSemigroup.head heq⟩

end Witnesses
end AddIdempSemiring
