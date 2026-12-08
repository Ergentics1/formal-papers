module

public import PaperLib.Logic.Propositional.Basic

/-!
# Classical Propositional Theories and Lindenbaum–Tarski Boolean Algebras

This module develops model-theoretic valuation semantics, consistent semantically closed theories,
and the Lindenbaum–Tarski Boolean algebra `PropositionalLogic.Lindenbaum hT` of classical
propositional formulas over an arbitrary universe-polymorphic variable type `Φ : Type u`.

1. **Characteristic valuations, models, consistency, and theories**:
   characteristic Boolean valuations `PropositionalLogic.charVal`, model satisfaction
   `PropositionalLogic.IsModel`, semantic consistency `PropositionalLogic.Consistent`, semantic
   consequence `PropositionalLogic.SemConseq`, semantically closed consistent theories
   `PropositionalLogic.IsTheory`, and semantic theory closure `PropositionalLogic.theoryClosure`.
2. **Lindenbaum–Tarski Boolean algebra**:
   biconditional equivalence `PropositionalLogic.theoryRel` and `PropositionalLogic.theorySetoid`,
   the quotient type `PropositionalLogic.Lindenbaum`, quotient induction and representation API,
   a diamond-free `BooleanAlgebra` and `Nontrivial` instance, connective homomorphism lemmas, and
   model-existence separation lemmas for elements distinct from `⊥` and `⊤`.
3. **Non-degenerate separation witnesses on `Fin 2`**:
   over `Fin 2`, the theory closure of `{.var 0}` is a consistent semantically closed theory whose
   Lindenbaum–Tarski Boolean algebra satisfies `mk _ (.var 0) = ⊤`, `mk _ (.var 1) ≠ ⊥`, and
   `mk _ (.var 1) ≠ ⊤`, witnessing four pairwise distinct elements `⊥`, `x`, `xᶜ`, and `⊤`.

## Main declarations

- `PropositionalLogic.charVal`, `PropositionalLogic.IsModel`, `PropositionalLogic.Consistent`,
  `PropositionalLogic.SemConseq`, `PropositionalLogic.IsTheory`,
  `PropositionalLogic.theoryClosure`: model-theoretic valuation semantics and theory closure.
- `PropositionalLogic.theoryRel`, `PropositionalLogic.theorySetoid`,
  `PropositionalLogic.Lindenbaum`, `PropositionalLogic.Lindenbaum.mk`,
  `PropositionalLogic.Lindenbaum.ind`, `PropositionalLogic.Lindenbaum.exists_rep`,
  `PropositionalLogic.Lindenbaum.mk_eq_mk_iff`: quotient construction of the Lindenbaum algebra.
- `PropositionalLogic.Lindenbaum.instBooleanAlgebra`,
  `PropositionalLogic.Lindenbaum.instNontrivial`, `PropositionalLogic.Lindenbaum.mk_le_mk_iff`,
  `PropositionalLogic.Lindenbaum.mk_eq_top_iff`, `PropositionalLogic.Lindenbaum.mk_eq_bot_iff`,
  `PropositionalLogic.Lindenbaum.bot_ne_top`,
  `PropositionalLogic.Lindenbaum.exists_eval_eq_true_of_ne_bot`,
  `PropositionalLogic.Lindenbaum.exists_eval_eq_false_of_ne_top`: Boolean algebra structure,
  nontriviality, and model separation.
- `PropositionalLogic.consistent_singleton_var_fin2`,
  `PropositionalLogic.isTheory_theoryClosure_singleton_var_fin2`,
  `PropositionalLogic.lindenbaum_mk_var_zero_fin2`,
  `PropositionalLogic.lindenbaum_mk_var_one_ne_bot_fin2`,
  `PropositionalLogic.lindenbaum_mk_var_one_ne_top_fin2`,
  `PropositionalLogic.lindenbaum_fin2_distinct_four`: four-element separation witnesses on `Fin 2`.
-/

public section

universe u

namespace PropositionalLogic

/-! ### 1. Characteristic Valuations, Models, Consistency, and Theories -/

section ValuationSemantics

variable {Φ : Type u}

/-- Characteristic Boolean valuation `χ_M : Φ → Bool` of a variable subset `M : Set Φ`,
evaluating to `true` on `p` if and only if `p ∈ M`. -/
noncomputable def charVal (M : Set Φ) (p : Φ) : Bool := by
  classical exact decide (p ∈ M)

/-- Function-level definitional equation for `PropositionalLogic.charVal`. -/
theorem charVal_def (M : Set Φ) :
    charVal M = fun p ↦ by classical exact decide (p ∈ M) := by rfl

/-- Pointwise definitional equation for `PropositionalLogic.charVal`. -/
theorem charVal_apply (M : Set Φ) (p : Φ) :
    charVal M p = by classical exact decide (p ∈ M) := by rfl

/-- `charVal M p` equals `true` if and only if `p ∈ M`. -/
@[simp, grind =]
theorem charVal_eq_true_iff (M : Set Φ) (p : Φ) : charVal M p = true ↔ p ∈ M := by
  classical simp [charVal_apply]

/-- `charVal M p` equals `false` if and only if `p ∉ M`. -/
@[simp, grind =]
theorem charVal_eq_false_iff (M : Set Φ) (p : Φ) : charVal M p = false ↔ p ∉ M := by
  classical simp [charVal_apply]

/-- The characteristic valuation of the empty set evaluates to `false` on every variable. -/
@[simp, grind =]
theorem charVal_empty (p : Φ) : charVal (∅ : Set Φ) p = false := by
  simp

/-- Every Boolean truth assignment `v : Φ → Bool` coincides with the characteristic valuation
`charVal {p | v p = true}`. -/
theorem eq_charVal_setOf (v : Φ → Bool) : v = charVal {p : Φ | v p = true} := by
  funext p
  cases hp : v p
  · symm; simp [hp]
  · symm; simp [hp]

/-- Model satisfaction predicate `IsModel M Γ`: every formula in `Γ` evaluates to `true` under
`charVal M`. -/
def IsModel (M : Set Φ) (Γ : Set (PropFormula Φ)) : Prop :=
  ∀ φ ∈ Γ, eval (charVal M) φ = true

/-- Definitional expansion of `PropositionalLogic.IsModel`. -/
theorem isModel_def (M : Set Φ) (Γ : Set (PropFormula Φ)) :
    IsModel M Γ = (∀ φ ∈ Γ, eval (charVal M) φ = true) := by rfl

/-- Characterization of `PropositionalLogic.IsModel` via formula evaluation under `charVal M`. -/
theorem isModel_iff {M : Set Φ} {Γ : Set (PropFormula Φ)} :
    IsModel M Γ ↔ ∀ φ ∈ Γ, eval (charVal M) φ = true := by exact Iff.rfl

/-- Any subset `M : Set Φ` (including `M = ∅`) models the empty formula set `∅`. -/
theorem isModel_empty (M : Set Φ) : IsModel M (∅ : Set (PropFormula Φ)) :=
  fun _ h ↦ False.elim (Set.notMem_empty _ h)

/-- Being a model is antitone in the set of formulas. -/
theorem isModel_mono {M : Set Φ} {Γ₁ Γ₂ : Set (PropFormula Φ)} (hsub : Γ₁ ⊆ Γ₂)
    (h : IsModel M Γ₂) : IsModel M Γ₁ :=
  fun φ hφ ↦ h φ (hsub hφ)

/-- A model `M` of `Γ` evaluates every member `φ ∈ Γ` to `true`. -/
theorem IsModel.eval_eq_true {M : Set Φ} {Γ : Set (PropFormula Φ)} (hM : IsModel M Γ)
    {φ : PropFormula Φ} (hφ : φ ∈ Γ) : eval (charVal M) φ = true :=
  hM φ hφ

/-- Semantic consistency `Consistent Γ`: there exists a model `M : Set Φ` satisfying `Γ`. -/
def Consistent (Γ : Set (PropFormula Φ)) : Prop :=
  ∃ M : Set Φ, IsModel M Γ

/-- Definitional expansion of `PropositionalLogic.Consistent`. -/
theorem consistent_def (Γ : Set (PropFormula Φ)) :
    Consistent Γ = (∃ M : Set Φ, IsModel M Γ) := by rfl

/-- Characterization of `PropositionalLogic.Consistent` via existence of a model `M : Set Φ`. -/
theorem consistent_iff {Γ : Set (PropFormula Φ)} :
    Consistent Γ ↔ ∃ M : Set Φ, IsModel M Γ := by exact Iff.rfl

/-- The empty formula set is semantically consistent (witnessed by `∅`). -/
theorem consistent_empty : Consistent (∅ : Set (PropFormula Φ)) := ⟨∅, isModel_empty ∅⟩

/-- Consistency is preserved under passing to subsets. -/
theorem consistent_mono {Γ₁ Γ₂ : Set (PropFormula Φ)} (hsub : Γ₁ ⊆ Γ₂) (h : Consistent Γ₂) :
    Consistent Γ₁ :=
  let ⟨M, hM⟩ := h; ⟨M, isModel_mono hsub hM⟩

/-- Semantic consequence `SemConseq Γ φ`: every model `M : Set Φ` of `Γ` evaluates `φ` to `true`.
-/
def SemConseq (Γ : Set (PropFormula Φ)) (φ : PropFormula Φ) : Prop :=
  ∀ M : Set Φ, IsModel M Γ → eval (charVal M) φ = true

/-- Definitional expansion of `PropositionalLogic.SemConseq`. -/
theorem semConseq_def (Γ : Set (PropFormula Φ)) (φ : PropFormula Φ) :
    SemConseq Γ φ = (∀ M : Set Φ, IsModel M Γ → eval (charVal M) φ = true) := by rfl

/-- Characterization of `PropositionalLogic.SemConseq`. -/
theorem semConseq_iff {Γ : Set (PropFormula Φ)} {φ : PropFormula Φ} :
    SemConseq Γ φ ↔ ∀ M : Set Φ, IsModel M Γ → eval (charVal M) φ = true := by exact Iff.rfl

/-- Every formula in `Γ` is a semantic consequence of `Γ`. -/
theorem semConseq_mem {Γ : Set (PropFormula Φ)} {φ : PropFormula Φ} (hφ : φ ∈ Γ) :
    SemConseq Γ φ := fun _ hM ↦ hM φ hφ

/-- Semantic consequence is monotone in the premise set. -/
theorem semConseq_mono {Γ₁ Γ₂ : Set (PropFormula Φ)} {φ : PropFormula Φ} (hsub : Γ₁ ⊆ Γ₂)
    (h : SemConseq Γ₁ φ) : SemConseq Γ₂ φ := fun M hM ↦ h M (isModel_mono hsub hM)

/-- Modus ponens for semantic consequence `SemConseq`. -/
theorem semConseq_modusPonens {Γ : Set (PropFormula Φ)} {φ ψ : PropFormula Φ}
    (himp : SemConseq Γ (imp φ ψ)) (hφ : SemConseq Γ φ) : SemConseq Γ ψ := by
  intro M hM
  have h1 := himp M hM
  have h2 := hφ M hM
  simp only [eval_imp, h2, Bool.not_true, Bool.false_or] at h1
  exact h1

/-- A formula is a tautology if and only if it evaluates to `true` under `charVal M` for every
`M : Set Φ`. -/
theorem isTautology_iff_forall_charVal {φ : PropFormula Φ} :
    IsTautology φ ↔ ∀ M : Set Φ, eval (charVal M) φ = true := by
  rw [isTautology_iff]
  refine ⟨fun h M ↦ h (charVal M), fun h v ↦ ?_⟩
  rw [eq_charVal_setOf v]
  exact h {p : Φ | v p = true}

/-- Every tautology is a semantic consequence of any formula set `Γ`. -/
theorem semConseq_of_isTautology (Γ : Set (PropFormula Φ)) {φ : PropFormula Φ}
    (h : IsTautology φ) : SemConseq Γ φ := fun M _ ↦ isTautology_iff_forall_charVal.mp h M

/-- A set `T : Set (PropFormula Φ)` is a classical propositional theory if it is consistent and
closed under semantic consequence `SemConseq`. -/
def IsTheory (T : Set (PropFormula Φ)) : Prop :=
  Consistent T ∧ ∀ φ : PropFormula Φ, SemConseq T φ → φ ∈ T

/-- Definitional expansion of `PropositionalLogic.IsTheory`. -/
theorem isTheory_def (T : Set (PropFormula Φ)) :
    IsTheory T = (Consistent T ∧ ∀ φ : PropFormula Φ, SemConseq T φ → φ ∈ T) := by rfl

/-- Characterization of `PropositionalLogic.IsTheory`. -/
theorem isTheory_iff {T : Set (PropFormula Φ)} :
    IsTheory T ↔ Consistent T ∧ ∀ φ : PropFormula Φ, SemConseq T φ → φ ∈ T := by exact Iff.rfl

namespace IsTheory

variable {T : Set (PropFormula Φ)}

/-- Every theory is semantically consistent. -/
theorem consistent (hT : IsTheory T) : Consistent T := hT.1

/-- Every semantic consequence of a theory `T` belongs to `T`. -/
theorem mem_of_semConseq (hT : IsTheory T) {φ : PropFormula Φ} (h : SemConseq T φ) : φ ∈ T :=
  hT.2 φ h

/-- Every tautology belongs to every theory `T`. -/
theorem mem_of_isTautology (hT : IsTheory T) {φ : PropFormula Φ} (h : IsTautology φ) : φ ∈ T :=
  hT.mem_of_semConseq (semConseq_of_isTautology T h)

/-- Theories are closed under modus ponens. -/
theorem modus_ponens (hT : IsTheory T) {φ ψ : PropFormula Φ} (himp : imp φ ψ ∈ T)
    (hφ : φ ∈ T) : ψ ∈ T :=
  hT.mem_of_semConseq (semConseq_modusPonens (semConseq_mem himp) (semConseq_mem hφ))

/-- A theory cannot contain both a formula `φ` and its negation `.neg φ`. -/
theorem not_mem_and_neg (hT : IsTheory T) (φ : PropFormula Φ) : ¬ (φ ∈ T ∧ .neg φ ∈ T) := by
  rintro ⟨hφ, hneg⟩
  obtain ⟨M, hM⟩ := hT.consistent
  have h1 := hM φ hφ
  have h2 := hM (.neg φ) hneg
  simp [h1] at h2

/-- Verum `.top` belongs to every theory `T`. -/
theorem top_mem (hT : IsTheory T) : .top ∈ T :=
  hT.mem_of_isTautology (isTautology_iff.mpr fun _ ↦ eval_top _)

/-- Falsum `.bot` does not belong to any theory `T`. -/
theorem bot_notMem (hT : IsTheory T) : .bot ∉ T := fun hbot ↦ by
  obtain ⟨M, hM⟩ := hT.consistent; simpa using hM .bot hbot

/-- Every theory contains `imp φ φ`. -/
theorem imp_refl (hT : IsTheory T) (φ : PropFormula Φ) : imp φ φ ∈ T :=
  hT.mem_of_isTautology <| isTautology_iff.mpr fun v ↦ by
    rw [eval_imp]; cases eval v φ <;> rfl

/-- Theories are closed under transitivity of material implication. -/
theorem imp_trans (hT : IsTheory T) {φ ψ χ : PropFormula Φ} (h₁ : imp φ ψ ∈ T)
    (h₂ : imp ψ χ ∈ T) : imp φ χ ∈ T := by
  refine hT.mem_of_semConseq fun M hM ↦ ?_
  have hpq := hM _ h₁
  have hqr := hM _ h₂
  rw [eval_imp] at hpq hqr ⊢
  cases hφ : eval (charVal M) φ <;> cases hψ : eval (charVal M) ψ <;>
    cases hχ : eval (charVal M) χ <;> simp_all

/-- A biconditional `iff φ ψ` belongs to `T` iff both `imp φ ψ` and `imp ψ φ` belong to `T`. -/
theorem iff_iff_imp_and_imp (hT : IsTheory T) (φ ψ : PropFormula Φ) :
    iff φ ψ ∈ T ↔ imp φ ψ ∈ T ∧ imp ψ φ ∈ T := by
  refine ⟨fun hiff ↦ ⟨hT.mem_of_semConseq fun M hM ↦ ?_, hT.mem_of_semConseq fun M hM ↦ ?_⟩,
    fun ⟨hpq, hqp⟩ ↦ hT.mem_of_semConseq fun M hM ↦ ?_⟩
  · have h := hM _ hiff; rw [eval_iff] at h; rw [eval_imp]
    cases hφ : eval (charVal M) φ <;> cases hψ : eval (charVal M) ψ <;> simp_all
  · have h := hM _ hiff; rw [eval_iff] at h; rw [eval_imp]
    cases hφ : eval (charVal M) φ <;> cases hψ : eval (charVal M) ψ <;> simp_all
  · have h1 := hM _ hpq; have h2 := hM _ hqp; rw [eval_imp] at h1 h2; rw [eval_iff]
    cases hφ : eval (charVal M) φ <;> cases hψ : eval (charVal M) ψ <;> simp_all

/-- A conjunction `.and φ ψ` belongs to `T` iff both `φ` and `ψ` belong to `T`. -/
theorem and_mem_iff (hT : IsTheory T) (φ ψ : PropFormula Φ) :
    .and φ ψ ∈ T ↔ φ ∈ T ∧ ψ ∈ T := by
  refine ⟨fun hand ↦ ⟨hT.mem_of_semConseq fun M hM ↦ ?_, hT.mem_of_semConseq fun M hM ↦ ?_⟩,
    fun ⟨hφ, hψ⟩ ↦ hT.mem_of_semConseq fun M hM ↦ ?_⟩
  · have h := hM _ hand; simp only [eval_and, Bool.and_eq_true] at h; exact h.1
  · have h := hM _ hand; simp only [eval_and, Bool.and_eq_true] at h; exact h.2
  · simp [hM _ hφ, hM _ hψ]

/-- If `iff φ ψ ∈ T` and `φ ∈ T`, then `ψ ∈ T`. -/
theorem mem_of_mem_iff_left (hT : IsTheory T) {φ ψ : PropFormula Φ} (hiff : iff φ ψ ∈ T)
    (hφ : φ ∈ T) : ψ ∈ T :=
  hT.modus_ponens ((hT.iff_iff_imp_and_imp φ ψ).mp hiff).1 hφ

/-- If `iff φ ψ ∈ T` and `ψ ∈ T`, then `φ ∈ T`. -/
theorem mem_of_mem_iff_right (hT : IsTheory T) {φ ψ : PropFormula Φ} (hiff : iff φ ψ ∈ T)
    (hψ : ψ ∈ T) : φ ∈ T :=
  hT.modus_ponens ((hT.iff_iff_imp_and_imp φ ψ).mp hiff).2 hψ

end IsTheory

/-- The semantic theory closure `theoryClosure Ax` of an axiom set `Ax`, consisting of all
formulas semantically entailed by `Ax`. -/
def theoryClosure (Ax : Set (PropFormula Φ)) : Set (PropFormula Φ) := {φ | SemConseq Ax φ}

/-- Definitional expansion of `PropositionalLogic.theoryClosure`. -/
theorem theoryClosure_def (Ax : Set (PropFormula Φ)) :
    theoryClosure Ax = {φ | SemConseq Ax φ} := by rfl

/-- A formula belongs to `theoryClosure Ax` iff it is a semantic consequence of `Ax`. -/
@[simp, grind =]
theorem mem_theoryClosure_iff {Ax : Set (PropFormula Φ)} {φ : PropFormula Φ} :
    φ ∈ theoryClosure Ax ↔ SemConseq Ax φ := by exact Iff.rfl

/-- Every axiom in `Ax` belongs to `theoryClosure Ax`. -/
theorem subset_theoryClosure (Ax : Set (PropFormula Φ)) : Ax ⊆ theoryClosure Ax :=
  fun _ hφ ↦ semConseq_mem hφ

/-- A valuation `M : Set Φ` models `theoryClosure Ax` if and only if it models `Ax`. -/
@[grind =]
theorem isModel_theoryClosure_iff {M : Set Φ} {Ax : Set (PropFormula Φ)} :
    IsModel M (theoryClosure Ax) ↔ IsModel M Ax :=
  ⟨fun h ↦ isModel_mono (subset_theoryClosure Ax) h, fun h _ hφ ↦ hφ M h⟩

/-- `theoryClosure Ax` is consistent if and only if `Ax` is consistent. -/
theorem consistent_theoryClosure_iff {Ax : Set (PropFormula Φ)} :
    Consistent (theoryClosure Ax) ↔ Consistent Ax :=
  ⟨fun ⟨M, hM⟩ ↦ ⟨M, isModel_theoryClosure_iff.mp hM⟩,
    fun ⟨M, hM⟩ ↦ ⟨M, isModel_theoryClosure_iff.mpr hM⟩⟩

/-- Whenever `Ax` is consistent, `theoryClosure Ax` is a classical propositional theory. -/
theorem isTheory_theoryClosure {Ax : Set (PropFormula Φ)} (hAx : Consistent Ax) :
    IsTheory (theoryClosure Ax) :=
  ⟨consistent_theoryClosure_iff.mpr hAx, fun _ hφ M hM ↦ hφ M (isModel_theoryClosure_iff.mpr hM)⟩

end ValuationSemantics

/-! ### 2. The Lindenbaum–Tarski Boolean Algebra -/

section LindenbaumAlgebra

variable {Φ : Type u}

/-- Equivalence relation `theoryRel T φ ψ` modulo a formula set `T`, defined by
`iff φ ψ ∈ T`. -/
def theoryRel (T : Set (PropFormula Φ)) (φ ψ : PropFormula Φ) : Prop :=
  iff φ ψ ∈ T

/-- Definitional expansion of `PropositionalLogic.theoryRel`. -/
theorem theoryRel_def (T : Set (PropFormula Φ)) (φ ψ : PropFormula Φ) :
    theoryRel T φ ψ = (iff φ ψ ∈ T) := by rfl

/-- Characterization of `PropositionalLogic.theoryRel` via `iff φ ψ ∈ T`. -/
@[simp, grind =]
theorem theoryRel_iff {T : Set (PropFormula Φ)} {φ ψ : PropFormula Φ} :
    theoryRel T φ ψ ↔ iff φ ψ ∈ T := by exact Iff.rfl

/-- For any theory `T`, `theoryRel T` is an equivalence relation on `PropFormula Φ`. -/
theorem theoryRel_equivalence {T : Set (PropFormula Φ)} (hT : IsTheory T) :
    Equivalence (theoryRel T) where
  refl φ := (hT.iff_iff_imp_and_imp φ φ).mpr ⟨hT.imp_refl φ, hT.imp_refl φ⟩
  symm h :=
    let h' := (hT.iff_iff_imp_and_imp _ _).mp h
    (hT.iff_iff_imp_and_imp _ _).mpr ⟨h'.2, h'.1⟩
  trans h₁ h₂ :=
    let h₁' := (hT.iff_iff_imp_and_imp _ _).mp h₁
    let h₂' := (hT.iff_iff_imp_and_imp _ _).mp h₂
    (hT.iff_iff_imp_and_imp _ _).mpr
      ⟨hT.imp_trans h₁'.1 h₂'.1, hT.imp_trans h₂'.2 h₁'.2⟩

/-- The `Setoid` on `PropFormula Φ` induced by `iff φ ψ ∈ T` for a theory `T`. -/
def theorySetoid {T : Set (PropFormula Φ)} (hT : IsTheory T) : Setoid (PropFormula Φ) where
  r := theoryRel T
  iseqv := theoryRel_equivalence hT

/-- Definitional expansion of `PropositionalLogic.theorySetoid`. -/
theorem theorySetoid_def {T : Set (PropFormula Φ)} (hT : IsTheory T) :
    theorySetoid hT = ⟨theoryRel T, theoryRel_equivalence hT⟩ := by rfl

/-- Two formulas are related by `theorySetoid hT` if and only if `iff φ ψ ∈ T`. -/
@[simp]
theorem theorySetoid_r {T : Set (PropFormula Φ)} (hT : IsTheory T) {φ ψ : PropFormula Φ} :
    (theorySetoid hT).r φ ψ ↔ iff φ ψ ∈ T := by exact Iff.rfl

/-- The Lindenbaum–Tarski Boolean algebra `Lindenbaum hT` of equivalence classes of classical
propositional formulas modulo `theorySetoid hT`. -/
def Lindenbaum {T : Set (PropFormula Φ)} (hT : IsTheory T) : Type u :=
  Quotient (theorySetoid hT)

/-- Definitional expansion of `PropositionalLogic.Lindenbaum`. -/
theorem lindenbaum_def {T : Set (PropFormula Φ)} (hT : IsTheory T) :
    Lindenbaum hT = Quotient (theorySetoid hT) := by rfl

namespace Lindenbaum

variable {T : Set (PropFormula Φ)} {hT : IsTheory T}

/-- Canonical quotient projection `mk hT φ` sending a formula `φ` to its equivalence class in
`Lindenbaum hT`. -/
def mk (hT : IsTheory T) (φ : PropFormula Φ) : Lindenbaum hT :=
  Quotient.mk (theorySetoid hT) φ

/-- Canonical equivalence between `Lindenbaum hT` and `Quotient (theorySetoid hT)`. -/
def equivQuotient (hT : IsTheory T) : Lindenbaum hT ≃ Quotient (theorySetoid hT) where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl

/-- `equivQuotient hT` sends `mk hT φ` to `Quotient.mk (theorySetoid hT) φ`. -/
@[simp] theorem equivQuotient_mk (hT : IsTheory T) (φ : PropFormula Φ) :
    equivQuotient hT (mk hT φ) = Quotient.mk (theorySetoid hT) φ := by rfl

/-- `(equivQuotient hT).symm` sends `Quotient.mk (theorySetoid hT) φ` to `mk hT φ`. -/
@[simp] theorem equivQuotient_symm_mk (hT : IsTheory T) (φ : PropFormula Φ) :
    (equivQuotient hT).symm (Quotient.mk (theorySetoid hT) φ) = mk hT φ := by rfl

/-- The quotient projection `Lindenbaum.mk hT` is surjective. -/
theorem surjective_mk (hT : IsTheory T) :
    Function.Surjective (mk hT) := by exact Quotient.mk_surjective

/-- Quotient induction principle for `PropositionalLogic.Lindenbaum`. -/
@[elab_as_elim] protected theorem ind {motive : Lindenbaum hT → Prop}
    (h : ∀ φ : PropFormula Φ, motive (mk hT φ)) (a : Lindenbaum hT) :
    motive a := by exact Quotient.ind h a

/-- Two-argument quotient induction principle for `PropositionalLogic.Lindenbaum`. -/
@[elab_as_elim] protected theorem ind₂ {motive : Lindenbaum hT → Lindenbaum hT → Prop}
    (h : ∀ φ ψ : PropFormula Φ, motive (mk hT φ) (mk hT ψ)) (a b : Lindenbaum hT) :
    motive a b := by exact Quotient.ind₂ h a b

/-- Three-argument quotient induction principle for `PropositionalLogic.Lindenbaum`. -/
@[elab_as_elim]
protected theorem ind₃ {motive : Lindenbaum hT → Lindenbaum hT → Lindenbaum hT → Prop}
    (h : ∀ φ ψ χ : PropFormula Φ, motive (mk hT φ) (mk hT ψ) (mk hT χ))
    (a b c : Lindenbaum hT) : motive a b c := by
  exact Quotient.ind₂ (fun φ ψ ↦ Quotient.ind (fun χ ↦ h φ ψ χ) c) a b

/-- Every element of `Lindenbaum hT` has a representative formula `φ : PropFormula Φ`. -/
theorem exists_rep (a : Lindenbaum hT) :
    ∃ φ : PropFormula Φ, mk hT φ = a := by exact Quotient.exists_rep a

/-- Two formulas define equal classes in `Lindenbaum hT` if and only if `iff φ ψ ∈ T`. -/
@[simp, grind =] theorem mk_eq_mk_iff {φ ψ : PropFormula Φ} :
    mk hT φ = mk hT ψ ↔ iff φ ψ ∈ T := by exact Quotient.eq

private theorem imp_mem_congr {φ₁ φ₂ ψ₁ ψ₂ : PropFormula Φ}
    (hφ : (theorySetoid hT).r φ₁ φ₂) (hψ : (theorySetoid hT).r ψ₁ ψ₂) :
    (imp φ₁ ψ₁ ∈ T) = (imp φ₂ ψ₂ ∈ T) := by
  have hφ' := (hT.iff_iff_imp_and_imp φ₁ φ₂).mp hφ
  have hψ' := (hT.iff_iff_imp_and_imp ψ₁ ψ₂).mp hψ
  exact propext ⟨fun h ↦ hT.imp_trans hφ'.2 (hT.imp_trans h hψ'.1),
    fun h ↦ hT.imp_trans hφ'.1 (hT.imp_trans h hψ'.2)⟩

private theorem or_rel_congr {φ₁ φ₂ ψ₁ ψ₂ : PropFormula Φ}
    (hφ : (theorySetoid hT).r φ₁ φ₂) (hψ : (theorySetoid hT).r ψ₁ ψ₂) :
    (theorySetoid hT).r (.or φ₁ ψ₁) (.or φ₂ ψ₂) := by
  refine hT.mem_of_semConseq fun M hM ↦ ?_
  have h1 := hM _ hφ; have h2 := hM _ hψ
  simp only [eval_iff, eval_or, beq_iff_eq] at h1 h2 ⊢; rw [h1, h2]

private theorem and_rel_congr {φ₁ φ₂ ψ₁ ψ₂ : PropFormula Φ}
    (hφ : (theorySetoid hT).r φ₁ φ₂) (hψ : (theorySetoid hT).r ψ₁ ψ₂) :
    (theorySetoid hT).r (.and φ₁ ψ₁) (.and φ₂ ψ₂) := by
  refine hT.mem_of_semConseq fun M hM ↦ ?_
  have h1 := hM _ hφ; have h2 := hM _ hψ
  simp only [eval_iff, eval_and, beq_iff_eq] at h1 h2 ⊢; rw [h1, h2]

private theorem neg_rel_congr {φ₁ φ₂ : PropFormula Φ}
    (hφ : (theorySetoid hT).r φ₁ φ₂) : (theorySetoid hT).r (.neg φ₁) (.neg φ₂) := by
  refine hT.mem_of_semConseq fun M hM ↦ ?_
  have h1 := hM _ hφ
  simp only [eval_iff, eval_neg, beq_iff_eq] at h1 ⊢; rw [h1]

private theorem sdiff_rel_congr {φ₁ φ₂ ψ₁ ψ₂ : PropFormula Φ}
    (hφ : (theorySetoid hT).r φ₁ φ₂) (hψ : (theorySetoid hT).r ψ₁ ψ₂) :
    (theorySetoid hT).r (.and φ₁ (.neg ψ₁)) (.and φ₂ (.neg ψ₂)) :=
  and_rel_congr hφ (neg_rel_congr hψ)

private theorem imp_rel_congr {φ₁ φ₂ ψ₁ ψ₂ : PropFormula Φ}
    (hφ : (theorySetoid hT).r φ₁ φ₂) (hψ : (theorySetoid hT).r ψ₁ ψ₂) :
    (theorySetoid hT).r (imp φ₁ ψ₁) (imp φ₂ ψ₂) :=
  or_rel_congr (neg_rel_congr hφ) hψ

/-- Lifted order relation on `Lindenbaum hT` induced by `imp φ ψ ∈ T`. -/
def leOp (a b : Lindenbaum hT) : Prop :=
  Quotient.lift₂ (fun φ ψ ↦ imp φ ψ ∈ T) (fun _ _ _ _ hφ hψ ↦ imp_mem_congr hφ hψ) a b

/-- Lifted lattice join on `Lindenbaum hT` induced by `.or`. -/
def supOp (a b : Lindenbaum hT) : Lindenbaum hT :=
  Quotient.map₂ PropFormula.or (fun _ _ hφ _ _ hψ ↦ or_rel_congr hφ hψ) a b

/-- Lifted lattice meet on `Lindenbaum hT` induced by `.and`. -/
def infOp (a b : Lindenbaum hT) : Lindenbaum hT :=
  Quotient.map₂ PropFormula.and (fun _ _ hφ _ _ hψ ↦ and_rel_congr hφ hψ) a b

/-- Lifted Boolean complement on `Lindenbaum hT` induced by `.neg`. -/
def complOp (a : Lindenbaum hT) : Lindenbaum hT :=
  Quotient.map PropFormula.neg (fun _ _ hφ ↦ neg_rel_congr hφ) a

/-- Lifted Boolean difference on `Lindenbaum hT` induced by `fun φ ψ ↦ .and φ (.neg ψ)`. -/
def sdiffOp (a b : Lindenbaum hT) : Lindenbaum hT :=
  Quotient.map₂ (fun φ ψ : PropFormula Φ ↦ .and φ (.neg ψ))
    (fun _ _ hφ _ _ hψ ↦ sdiff_rel_congr hφ hψ) a b

/-- Lifted Heyting implication on `Lindenbaum hT` induced by `PropositionalLogic.imp`. -/
def himpOp (a b : Lindenbaum hT) : Lindenbaum hT :=
  Quotient.map₂ imp (fun _ _ hφ _ _ hψ ↦ imp_rel_congr hφ hψ) a b

private theorem mem_of_forall_eval (hT : IsTheory T) {φ : PropFormula Φ}
    (h : ∀ v : Φ → Bool, eval v φ = true) : φ ∈ T :=
  hT.mem_of_isTautology (isTautology_iff.mpr h)

/-- Canonical `BooleanAlgebra` structure on `Lindenbaum hT`, lifting order via `imp φ ψ ∈ T`
and all lattice, top/bottom, complement, difference, and Heyting implication operations from
`PropFormula Φ`. -/
instance instBooleanAlgebra : BooleanAlgebra (Lindenbaum hT) where
  le := leOp
  le_refl := Lindenbaum.ind fun φ ↦ by change imp φ φ ∈ T; exact hT.imp_refl φ
  le_trans := Lindenbaum.ind₃ fun φ ψ χ h₁ h₂ ↦ by
    change imp φ ψ ∈ T at h₁; change imp ψ χ ∈ T at h₂; change imp φ χ ∈ T
    exact hT.imp_trans h₁ h₂
  le_antisymm := Lindenbaum.ind₂ fun φ ψ h₁ h₂ ↦ by
    change imp φ ψ ∈ T at h₁; change imp ψ φ ∈ T at h₂
    exact mk_eq_mk_iff.mpr ((hT.iff_iff_imp_and_imp φ ψ).mpr ⟨h₁, h₂⟩)
  sup := supOp
  le_sup_left := Lindenbaum.ind₂ fun φ ψ ↦ by
    change imp φ (.or φ ψ) ∈ T
    exact mem_of_forall_eval hT fun v ↦ by rw [eval_imp, eval_or]; cases eval v φ <;> rfl
  le_sup_right := Lindenbaum.ind₂ fun φ ψ ↦ by
    change imp ψ (.or φ ψ) ∈ T
    exact mem_of_forall_eval hT fun v ↦ by
      rw [eval_imp, eval_or]; cases eval v φ <;> cases eval v ψ <;> rfl
  sup_le := Lindenbaum.ind₃ fun φ ψ χ h₁ h₂ ↦ by
    change imp φ χ ∈ T at h₁; change imp ψ χ ∈ T at h₂; change imp (.or φ ψ) χ ∈ T
    refine hT.mem_of_semConseq fun M hM ↦ ?_
    have hp := hM _ h₁; have hq := hM _ h₂; rw [eval_imp] at hp hq ⊢; rw [eval_or]
    cases hφ : eval (charVal M) φ <;> cases hψ : eval (charVal M) ψ <;>
      cases hχ : eval (charVal M) χ <;> simp_all
  inf := infOp
  inf_le_left := Lindenbaum.ind₂ fun φ ψ ↦ by
    change imp (.and φ ψ) φ ∈ T
    exact mem_of_forall_eval hT fun v ↦ by
      rw [eval_imp, eval_and]; cases eval v φ <;> cases eval v ψ <;> rfl
  inf_le_right := Lindenbaum.ind₂ fun φ ψ ↦ by
    change imp (.and φ ψ) ψ ∈ T
    exact mem_of_forall_eval hT fun v ↦ by
      rw [eval_imp, eval_and]; cases eval v φ <;> cases eval v ψ <;> rfl
  le_inf := Lindenbaum.ind₃ fun φ ψ χ h₁ h₂ ↦ by
    change imp φ ψ ∈ T at h₁; change imp φ χ ∈ T at h₂; change imp φ (.and ψ χ) ∈ T
    refine hT.mem_of_semConseq fun M hM ↦ ?_
    have hp := hM _ h₁; have hq := hM _ h₂; rw [eval_imp] at hp hq ⊢; rw [eval_and]
    cases hφ : eval (charVal M) φ <;> cases hψ : eval (charVal M) ψ <;>
      cases hχ : eval (charVal M) χ <;> simp_all
  le_sup_inf := Lindenbaum.ind₃ fun φ ψ χ ↦ by
    change imp (.and (.or φ ψ) (.or φ χ)) (.or φ (.and ψ χ)) ∈ T
    exact mem_of_forall_eval hT fun v ↦ by
      simp only [eval_imp, eval_and, eval_or]
      cases eval v φ <;> cases eval v ψ <;> cases eval v χ <;> rfl
  top := mk hT .top
  bot := mk hT .bot
  le_top := Lindenbaum.ind fun φ ↦ by
    change imp φ .top ∈ T
    exact mem_of_forall_eval hT fun v ↦ by rw [eval_imp, eval_top, Bool.or_true]
  bot_le := Lindenbaum.ind fun φ ↦ by
    change imp .bot φ ∈ T
    exact mem_of_forall_eval hT fun v ↦ by
      rw [eval_imp, eval_bot, Bool.not_false, Bool.true_or]
  compl := complOp
  sdiff := sdiffOp
  himp := himpOp
  inf_compl_le_bot := Lindenbaum.ind fun φ ↦ by
    change imp (.and φ (.neg φ)) .bot ∈ T
    exact mem_of_forall_eval hT fun v ↦ by
      simp only [eval_imp, eval_and, eval_neg, eval_bot]; cases eval v φ <;> rfl
  top_le_sup_compl := Lindenbaum.ind fun φ ↦ by
    change imp .top (.or φ (.neg φ)) ∈ T
    exact mem_of_forall_eval hT fun v ↦ by
      simp only [eval_imp, eval_top, eval_or, eval_neg]; cases eval v φ <;> rfl
  sdiff_eq := Lindenbaum.ind₂ fun φ ψ ↦ by
    change sdiffOp (mk hT φ) (mk hT ψ) = infOp (mk hT φ) (complOp (mk hT ψ)); rfl
  himp_eq := Lindenbaum.ind₂ fun φ ψ ↦ by
    change himpOp (mk hT φ) (mk hT ψ) = supOp (mk hT ψ) (complOp (mk hT φ))
    dsimp only [himpOp, supOp, complOp, mk]
    exact Quotient.sound <| mem_of_forall_eval hT fun v ↦ by
      simp only [eval_iff, eval_imp, eval_or, eval_neg]
      cases eval v φ <;> cases eval v ψ <;> rfl

/-- Order in `Lindenbaum hT` is characterized by membership of material implication in `T`. -/
@[simp, grind =]
theorem mk_le_mk_iff {φ ψ : PropFormula Φ} : mk hT φ ≤ mk hT ψ ↔ imp φ ψ ∈ T := by exact Iff.rfl

/-- Strict order in `Lindenbaum hT` is characterized by one-way implication in `T`. -/
theorem mk_lt_mk_iff {φ ψ : PropFormula Φ} :
    mk hT φ < mk hT ψ ↔ imp φ ψ ∈ T ∧ imp ψ φ ∉ T := by
  rw [lt_iff_le_not_ge, mk_le_mk_iff, mk_le_mk_iff]

/-- The quotient class of `.top` in `Lindenbaum hT` is `⊤`. -/
@[simp, grind =] theorem mk_top : mk hT .top = ⊤ := by rfl

/-- The quotient class of `.bot` in `Lindenbaum hT` is `⊥`. -/
@[simp, grind =] theorem mk_bot : mk hT .bot = ⊥ := by rfl

/-- Negation `.neg` on formulas corresponds to Boolean complement `ᶜ` in `Lindenbaum hT`. -/
@[simp, grind =] theorem mk_neg (φ : PropFormula Φ) : mk hT (.neg φ) = (mk hT φ)ᶜ := by rfl

/-- Conjunction `.and` on formulas corresponds to lattice meet `⊓` in `Lindenbaum hT`. -/
@[simp, grind =]
theorem mk_and (φ ψ : PropFormula Φ) : mk hT (.and φ ψ) = mk hT φ ⊓ mk hT ψ := by rfl

/-- Disjunction `.or` on formulas corresponds to lattice join `⊔` in `Lindenbaum hT`. -/
@[simp, grind =]
theorem mk_or (φ ψ : PropFormula Φ) : mk hT (.or φ ψ) = mk hT φ ⊔ mk hT ψ := by rfl

/-- Material implication `imp` on formulas corresponds to Heyting implication `⇨` in
`Lindenbaum hT`. -/
@[simp, grind =]
theorem mk_imp (φ ψ : PropFormula Φ) : mk hT (imp φ ψ) = mk hT φ ⇨ mk hT ψ := by rfl

/-- Boolean difference `mk hT φ \ mk hT ψ` in `Lindenbaum hT` is represented by
`.and φ (.neg ψ)`. -/
theorem mk_sdiff (φ ψ : PropFormula Φ) :
    mk hT φ \ mk hT ψ = mk hT (.and φ (.neg ψ)) := by rfl

/-- Excluded middle holds in `Lindenbaum hT`: `mk hT (.or (.neg φ) φ) = ⊤`. -/
theorem mk_or_neg_self (φ : PropFormula Φ) : mk hT (.or (.neg φ) φ) = ⊤ := by
  rw [mk_or, mk_neg, compl_sup_eq_top]

/-- Non-contradiction holds in `Lindenbaum hT`: `mk hT (.and (.neg φ) φ) = ⊥`. -/
theorem mk_and_neg_self (φ : PropFormula Φ) : mk hT (.and (.neg φ) φ) = ⊥ := by
  rw [mk_and, mk_neg, compl_inf_eq_bot]

/-- A formula class `mk hT φ` equals `⊤` in `Lindenbaum hT` if and only if `φ ∈ T`. -/
@[simp, grind =]
theorem mk_eq_top_iff {φ : PropFormula Φ} : mk hT φ = ⊤ ↔ φ ∈ T := by
  rw [← mk_top, mk_eq_mk_iff, hT.iff_iff_imp_and_imp]
  refine ⟨fun h ↦ hT.modus_ponens h.2 hT.top_mem, fun h ↦ ⟨?_, ?_⟩⟩
  · exact hT.mem_of_isTautology <| isTautology_iff.mpr fun v ↦ by
      rw [eval_imp, eval_top, Bool.or_true]
  · exact hT.mem_of_semConseq fun M hM ↦ by simp [hM _ h]

/-- A formula class `mk hT φ` equals `⊥` in `Lindenbaum hT` if and only if `.neg φ ∈ T`. -/
@[simp, grind =]
theorem mk_eq_bot_iff {φ : PropFormula Φ} : mk hT φ = ⊥ ↔ .neg φ ∈ T := by
  rw [← compl_inj_iff, compl_bot, ← mk_neg, mk_eq_top_iff]

/-- Every Lindenbaum–Tarski algebra `Lindenbaum hT` is inhabited by `⊤`. -/
instance instInhabited : Inhabited (Lindenbaum hT) := ⟨⊤⟩

/-- Every Lindenbaum–Tarski algebra `Lindenbaum hT` is nontrivial (`⊥ ≠ ⊤`) because `T` is
consistent. -/
instance instNontrivial : Nontrivial (Lindenbaum hT) :=
  ⟨⟨⊥, ⊤, fun h ↦ hT.bot_notMem (mk_eq_top_iff.mp (mk_bot.symm.trans h))⟩⟩

/-- In `Lindenbaum hT`, `⊥` and `⊤` are distinct. -/
theorem bot_ne_top : (⊥ : Lindenbaum hT) ≠ ⊤ := _root_.bot_ne_top

/-- A formula `φ` belongs to a theory `T` if and only if every model `M` of `T` evaluates `φ` to
`true`. -/
theorem mem_iff_forall_isModel (hT : IsTheory T) (φ : PropFormula Φ) :
    φ ∈ T ↔ ∀ M : Set Φ, IsModel M T → eval (charVal M) φ = true := by
  exact ⟨fun h M hM ↦ hM.eval_eq_true h, fun h ↦ hT.mem_of_semConseq h⟩

/-- If `mk hT φ ≠ ⊥`, there exists a model `M : Set Φ` of `T` evaluating `φ` to `true`. -/
theorem exists_eval_eq_true_of_ne_bot {φ : PropFormula Φ} (h : mk hT φ ≠ ⊥) :
    ∃ M : Set Φ, IsModel M T ∧ eval (charVal M) φ = true := by
  by_contra hex; push Not at hex; apply h; rw [mk_eq_bot_iff]
  exact hT.mem_of_semConseq fun M hM ↦ by
    simp only [eval_neg, Bool.not_eq_true']; exact Bool.eq_false_iff.mpr (hex M hM)

/-- If `mk hT φ ≠ ⊤`, there exists a model `M : Set Φ` of `T` falsifying `φ`. -/
theorem exists_eval_eq_false_of_ne_top {φ : PropFormula Φ} (h : mk hT φ ≠ ⊤) :
    ∃ M : Set Φ, IsModel M T ∧ eval (charVal M) φ = false := by
  by_contra hex; push Not at hex; apply h; rw [mk_eq_top_iff]
  exact hT.mem_of_semConseq fun M hM ↦ Bool.eq_true_of_not_eq_false (hex M hM)

end Lindenbaum

end LindenbaumAlgebra

/-! ### 3. Non-Degenerate Separation Witnesses on `Fin 2` -/

section SeparationWitnesses

/-- On `Fin 2`, the singleton axiom set `{.var 0}` is semantically consistent (modeled by
`{0}`). -/
theorem consistent_singleton_var_fin2 :
    Consistent ({PropFormula.var (0 : Fin 2)} : Set (PropFormula (Fin 2))) := by
  refine ⟨{(0 : Fin 2)}, fun φ hφ ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hφ; subst hφ; simp

/-- The semantic theory closure of `{.var 0}` over `Fin 2` is a classical propositional theory. -/
theorem isTheory_theoryClosure_singleton_var_fin2 :
    IsTheory (theoryClosure ({PropFormula.var (0 : Fin 2)} : Set (PropFormula (Fin 2)))) :=
  isTheory_theoryClosure consistent_singleton_var_fin2

/-- In the Lindenbaum–Tarski algebra of `theoryClosure {.var 0}` over `Fin 2`, the class of
`.var 0` equals `⊤`. -/
theorem lindenbaum_mk_var_zero_fin2 :
    Lindenbaum.mk isTheory_theoryClosure_singleton_var_fin2 (.var 0) = ⊤ :=
  Lindenbaum.mk_eq_top_iff.mpr (subset_theoryClosure _ (Set.mem_singleton _))

/-- In the Lindenbaum–Tarski algebra of `theoryClosure {.var 0}` over `Fin 2`, the class of
`.var 1` is not `⊥` (witnessed by the model `Set.univ`). -/
theorem lindenbaum_mk_var_one_ne_bot_fin2 :
    Lindenbaum.mk isTheory_theoryClosure_singleton_var_fin2 (.var 1) ≠ ⊥ := by
  intro hbot
  have hmem := Lindenbaum.mk_eq_bot_iff.mp hbot
  rw [mem_theoryClosure_iff] at hmem
  have hmod : IsModel (Set.univ : Set (Fin 2)) {PropFormula.var (0 : Fin 2)} := by
    intro φ hφ; rw [Set.mem_singleton_iff] at hφ; subst hφ; simp
  simpa using hmem Set.univ hmod

/-- In the Lindenbaum–Tarski algebra of `theoryClosure {.var 0}` over `Fin 2`, the class of
`.var 1` is not `⊤` (witnessed by the model `{0}`). -/
theorem lindenbaum_mk_var_one_ne_top_fin2 :
    Lindenbaum.mk isTheory_theoryClosure_singleton_var_fin2 (.var 1) ≠ ⊤ := by
  intro htop
  have hmem := Lindenbaum.mk_eq_top_iff.mp htop
  rw [mem_theoryClosure_iff] at hmem
  have hmod : IsModel ({(0 : Fin 2)} : Set (Fin 2)) {PropFormula.var (0 : Fin 2)} := by
    intro φ hφ; rw [Set.mem_singleton_iff] at hφ; subst hφ; simp
  simpa using hmem {(0 : Fin 2)} hmod

/-- The Lindenbaum–Tarski algebra of `theoryClosure {.var 0}` over `Fin 2` has strictly more than
two elements: `⊥`, `mk (.var 1)`, `(mk (.var 1))ᶜ`, and `⊤` are pairwise distinct. -/
theorem lindenbaum_fin2_distinct_four :
    let B := Lindenbaum isTheory_theoryClosure_singleton_var_fin2
    let x : B := Lindenbaum.mk isTheory_theoryClosure_singleton_var_fin2 (.var 1)
    (⊥ : B) ≠ x ∧ (⊥ : B) ≠ xᶜ ∧ (⊥ : B) ≠ ⊤ ∧ x ≠ xᶜ ∧ x ≠ ⊤ ∧ xᶜ ≠ ⊤ := by
  intro B x
  have hxbot : x ≠ ⊥ := lindenbaum_mk_var_one_ne_bot_fin2
  have hxtop : x ≠ ⊤ := lindenbaum_mk_var_one_ne_top_fin2
  refine ⟨hxbot.symm, ?_, Lindenbaum.bot_ne_top, ?_, hxtop, ?_⟩
  · intro h; exact hxtop (compl_inj_iff.mp (h.symm.trans compl_top.symm))
  · intro h
    have hinf : x ⊓ xᶜ = x := by rw [← h, inf_idem]
    rw [inf_compl_eq_bot] at hinf
    exact absurd hinf.symm hxbot
  · intro h; exact hxbot (compl_inj_iff.mp (h.trans compl_bot.symm))

end SeparationWitnesses

end PropositionalLogic
