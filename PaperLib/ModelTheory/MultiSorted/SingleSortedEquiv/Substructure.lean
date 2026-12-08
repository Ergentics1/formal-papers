module

public import PaperLib.ModelTheory.MultiSorted.SingleSortedEquiv.Basic
public import PaperLib.ModelTheory.Semantics.Preservation
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.ElementarySubstructures

/-!
# Single-Sorted Equivalence: Language Maps, Substructures, and Syntactic Fragments

This module establishes the single-sorted equivalences over `Unit` for language morphisms,
language equivalences, expansion compatibility, substructure and elementary-substructure order
isomorphisms, and syntactic formula fragments (atomic, quantifier-free, positive existential,
positive, existential, and universal).

## Main declarations

- `FirstOrder.MSLanguage.LHom.equivSingleSorted`,
  `FirstOrder.MSLanguage.LEquiv.equivSingleSorted`,
  `FirstOrder.MSLanguage.LHom.isExpansionOn_equivSingleSorted_iff`: equivalences on language
  morphisms, language equivalences, and expansion compatibility over `Unit`.
- `FirstOrder.MSLanguage.Substructure.equivSingleSortedOrderIso`,
  `FirstOrder.MSLanguage.Substructure.isElementary_equivSingleSorted_iff`,
  `FirstOrder.MSLanguage.ElementarySubstructure.equivSingleSorted`: substructure and elementary
  substructure order-isomorphism bridges.
- `FirstOrder.MSLanguage.MSBoundedFormula.isAtomic_equivSingleSorted_iff`,
  `FirstOrder.MSLanguage.MSBoundedFormula.isQF_equivSingleSorted_iff`,
  `FirstOrder.MSLanguage.MSBoundedFormula.isPositiveExistential_equivSingleSorted_iff`,
  `FirstOrder.MSLanguage.MSBoundedFormula.isPositive_equivSingleSorted_iff`,
  `FirstOrder.MSLanguage.MSBoundedFormula.isExistential_of_equivSingleSorted`,
  `FirstOrder.MSLanguage.MSBoundedFormula.isUniversal_of_equivSingleSorted`: syntactic fragment
  correspondence.
-/

@[expose] public section

section LanguageMapAndExpansionEquiv

universe u v u' v' w₁ z₁ z₂

namespace FirstOrder.MSLanguage

open scoped FirstOrder.MSLanguage

/-- Canonical equivalence between multi-sorted language morphisms
`MSLanguage.ofSingleSorted L₀ →ᴸ MSLanguage.ofSingleSorted L₁` and `L₀ →ᴸ L₁`. -/
def LHom.equivSingleSorted {L₀ : FirstOrder.Language.{u, v}} {L₁ : FirstOrder.Language.{u', v'}} :
    LHom (MSLanguage.ofSingleSorted L₀) (MSLanguage.ofSingleSorted L₁) ≃ (L₀ →ᴸ L₁) where
  toFun ϕ :=
    { onFunction := fun {n} f ↦ ϕ.onFunction (n := n) (σ := fun _ ↦ ()) (s := ()) f
      onRelation := fun {n} r ↦ ϕ.onRelation (n := n) (σ := fun _ ↦ ()) r }
  invFun ψ :=
    { onFunction := fun {_ _ _} f ↦ ψ.onFunction f
      onRelation := fun {_ _} r ↦ ψ.onRelation r }
  left_inv ϕ := by
    refine LHom.ext ?_ ?_
    · funext n σ s f; cases Subsingleton.elim σ (fun _ ↦ ()); cases s; rfl
    · funext n σ r; cases Subsingleton.elim σ (fun _ ↦ ()); rfl
  right_inv ψ := by cases ψ; rfl

/-- Action of `LHom.equivSingleSorted ϕ` on function symbols. -/
@[simp] lemma LHom.equivSingleSorted_apply_onFunction {L₀ : FirstOrder.Language.{u, v}}
    {L₁ : FirstOrder.Language.{u', v'}}
    (ϕ : LHom (MSLanguage.ofSingleSorted L₀) (MSLanguage.ofSingleSorted L₁))
    {n : ℕ} (f : L₀.Functions n) :
    (LHom.equivSingleSorted ϕ).onFunction f =
      ϕ.onFunction (n := n) (σ := fun _ ↦ ()) (s := ()) f := rfl

/-- Action of `LHom.equivSingleSorted ϕ` on relation symbols. -/
@[simp] lemma LHom.equivSingleSorted_apply_onRelation {L₀ : FirstOrder.Language.{u, v}}
    {L₁ : FirstOrder.Language.{u', v'}}
    (ϕ : LHom (MSLanguage.ofSingleSorted L₀) (MSLanguage.ofSingleSorted L₁))
    {n : ℕ} (r : L₀.Relations n) :
    (LHom.equivSingleSorted ϕ).onRelation r =
      ϕ.onRelation (n := n) (σ := fun _ ↦ ()) r := rfl

/-- Action of `LHom.equivSingleSorted.symm ψ` on function symbols. -/
@[simp] lemma LHom.equivSingleSorted_symm_apply_onFunction {L₀ : FirstOrder.Language.{u, v}}
    {L₁ : FirstOrder.Language.{u', v'}} (ψ : L₀ →ᴸ L₁) {n : ℕ} {σ : Fin n → Unit} {s : Unit}
    (f : (MSLanguage.ofSingleSorted L₀).Functions n σ s) :
    (LHom.equivSingleSorted.symm ψ).onFunction f = ψ.onFunction f := rfl

/-- Action of `LHom.equivSingleSorted.symm ψ` on relation symbols. -/
@[simp] lemma LHom.equivSingleSorted_symm_apply_onRelation {L₀ : FirstOrder.Language.{u, v}}
    {L₁ : FirstOrder.Language.{u', v'}} (ψ : L₀ →ᴸ L₁) {n : ℕ} {σ : Fin n → Unit}
    (r : (MSLanguage.ofSingleSorted L₀).Relations n σ) :
    (LHom.equivSingleSorted.symm ψ).onRelation r = ψ.onRelation r := rfl

/-- `LHom.equivSingleSorted` maps the multi-sorted identity morphism to the single-sorted
identity morphism. -/
@[simp] lemma LHom.equivSingleSorted_id {L₀ : FirstOrder.Language.{u, v}} :
    LHom.equivSingleSorted (LHom.id (MSLanguage.ofSingleSorted L₀)) =
      FirstOrder.Language.LHom.id L₀ := by
  ext <;> rfl

/-- `LHom.equivSingleSorted` preserves composition of language morphisms. -/
@[simp] lemma LHom.equivSingleSorted_comp {L₀ : FirstOrder.Language.{u, v}}
    {L₁ : FirstOrder.Language.{u', v'}} {L₂ : FirstOrder.Language.{z₁, z₂}}
    (ϕ₁ : LHom (MSLanguage.ofSingleSorted L₁) (MSLanguage.ofSingleSorted L₂))
    (ϕ₀ : LHom (MSLanguage.ofSingleSorted L₀) (MSLanguage.ofSingleSorted L₁)) :
    LHom.equivSingleSorted (ϕ₁.comp ϕ₀) =
      (LHom.equivSingleSorted ϕ₁).comp (LHom.equivSingleSorted ϕ₀) := rfl

/-- `LHom.equivSingleSorted.symm` maps the single-sorted identity morphism to the multi-sorted
identity morphism. -/
@[simp] lemma LHom.equivSingleSorted_symm_id {L₀ : FirstOrder.Language.{u, v}} :
    LHom.equivSingleSorted.symm (FirstOrder.Language.LHom.id L₀) =
      LHom.id (MSLanguage.ofSingleSorted L₀) := by
  ext <;> rfl

/-- `LHom.equivSingleSorted.symm` preserves composition of language morphisms. -/
@[simp] lemma LHom.equivSingleSorted_symm_comp {L₀ : FirstOrder.Language.{u, v}}
    {L₁ : FirstOrder.Language.{u', v'}} {L₂ : FirstOrder.Language.{z₁, z₂}}
    (ψ₁ : L₁ →ᴸ L₂) (ψ₀ : L₀ →ᴸ L₁) :
    LHom.equivSingleSorted.symm (ψ₁.comp ψ₀) =
      (LHom.equivSingleSorted.symm ψ₁).comp (LHom.equivSingleSorted.symm ψ₀) := rfl

/-- Canonical equivalence between multi-sorted language equivalences
`MSLanguage.ofSingleSorted L₀ ≃ᴸ MSLanguage.ofSingleSorted L₁` and `L₀ ≃ᴸ L₁`. -/
def LEquiv.equivSingleSorted {L₀ : FirstOrder.Language.{u, v}} {L₁ : FirstOrder.Language.{u', v'}} :
    LEquiv (MSLanguage.ofSingleSorted L₀) (MSLanguage.ofSingleSorted L₁) ≃ (L₀ ≃ᴸ L₁) where
  toFun e :=
    { toLHom := LHom.equivSingleSorted e.toLHom
      invLHom := LHom.equivSingleSorted e.invLHom
      left_inv := by
        rw [← LHom.equivSingleSorted_comp, e.left_inv, LHom.equivSingleSorted_id]
      right_inv := by
        rw [← LHom.equivSingleSorted_comp, e.right_inv, LHom.equivSingleSorted_id] }
  invFun e :=
    { toLHom := LHom.equivSingleSorted.symm e.toLHom
      invLHom := LHom.equivSingleSorted.symm e.invLHom
      left_inv := by
        rw [← LHom.equivSingleSorted_symm_comp, e.left_inv, LHom.equivSingleSorted_symm_id]
      right_inv := by
        rw [← LHom.equivSingleSorted_symm_comp, e.right_inv, LHom.equivSingleSorted_symm_id] }
  left_inv e := by cases e; dsimp only; congr 1
  right_inv e := by cases e; dsimp only; congr 1

/-- Forward morphism component of `LEquiv.equivSingleSorted e`. -/
@[simp] lemma LEquiv.equivSingleSorted_toLHom {L₀ : FirstOrder.Language.{u, v}}
    {L₁ : FirstOrder.Language.{u', v'}}
    (e : LEquiv (MSLanguage.ofSingleSorted L₀) (MSLanguage.ofSingleSorted L₁)) :
    (LEquiv.equivSingleSorted e).toLHom = LHom.equivSingleSorted e.toLHom := rfl

/-- Inverse morphism component of `LEquiv.equivSingleSorted e`. -/
@[simp] lemma LEquiv.equivSingleSorted_invLHom {L₀ : FirstOrder.Language.{u, v}}
    {L₁ : FirstOrder.Language.{u', v'}}
    (e : LEquiv (MSLanguage.ofSingleSorted L₀) (MSLanguage.ofSingleSorted L₁)) :
    (LEquiv.equivSingleSorted e).invLHom = LHom.equivSingleSorted e.invLHom := rfl

/-- Forward morphism component of `LEquiv.equivSingleSorted.symm e`. -/
@[simp] lemma LEquiv.equivSingleSorted_symm_toLHom {L₀ : FirstOrder.Language.{u, v}}
    {L₁ : FirstOrder.Language.{u', v'}} (e : L₀ ≃ᴸ L₁) :
    (LEquiv.equivSingleSorted.symm e).toLHom = LHom.equivSingleSorted.symm e.toLHom := rfl

/-- Inverse morphism component of `LEquiv.equivSingleSorted.symm e`. -/
@[simp] lemma LEquiv.equivSingleSorted_symm_invLHom {L₀ : FirstOrder.Language.{u, v}}
    {L₁ : FirstOrder.Language.{u', v'}} (e : L₀ ≃ᴸ L₁) :
    (LEquiv.equivSingleSorted.symm e).invLHom = LHom.equivSingleSorted.symm e.invLHom := rfl

/-- Language expansion compatibility over `Unit` agrees with single-sorted `IsExpansionOn`. -/
theorem LHom.isExpansionOn_equivSingleSorted_iff {L₀ : FirstOrder.Language.{u, v}}
    {L₁ : FirstOrder.Language.{u', v'}}
    (ϕ : LHom (MSLanguage.ofSingleSorted L₀) (MSLanguage.ofSingleSorted L₁))
    {M : Type w₁} [FirstOrder.Language.Structure L₀ M] [FirstOrder.Language.Structure L₁ M] :
    (LHom.equivSingleSorted ϕ).IsExpansionOn M ↔ ϕ.IsExpansionOn (fun _ : Unit ↦ M) := by
  constructor
  · intro h
    refine ⟨fun {n σ s} f x ↦ ?_, fun {n σ} r ↦ ?_⟩
    · cases Subsingleton.elim σ (fun _ ↦ ()); cases s
      exact h.map_onFunction f x
    · cases Subsingleton.elim σ (fun _ ↦ ())
      ext x
      exact Iff.of_eq (h.map_onRelation r x)
  · intro h
    refine ⟨fun f x ↦ h.map_onFunction f x, fun r x ↦ ?_⟩
    exact congrArg (fun S ↦ x ∈ S) (h.map_onRelation (n := _) (σ := fun _ ↦ ()) r)

end FirstOrder.MSLanguage

end LanguageMapAndExpansionEquiv

section SubstructureAndFragmentEquiv

universe u v w₁ z₁

namespace FirstOrder.MSLanguage

variable {L₀ : FirstOrder.Language.{u, v}} {M : Type w₁} [L₀.Structure M]

open scoped FirstOrder.MSLanguage

/-- Order isomorphism between `(MSLanguage.ofSingleSorted L₀).Substructure (fun _ : Unit ↦ M)`
and `L₀.Substructure M`, refining `Substructure.equivSingleSorted`. -/
def Substructure.equivSingleSortedOrderIso :
    (MSLanguage.ofSingleSorted L₀).Substructure (fun _ : Unit ↦ M) ≃o L₀.Substructure M where
  toEquiv := Substructure.equivSingleSorted
  map_rel_iff' {A B} := by
    constructor
    · intro h s
      cases s
      exact fun _ hx ↦ h hx
    · intro h x hx
      exact h () hx

/-- Underlying equivalence of `Substructure.equivSingleSortedOrderIso` is
`Substructure.equivSingleSorted`. -/
@[simp] lemma Substructure.equivSingleSortedOrderIso_toEquiv :
    (Substructure.equivSingleSortedOrderIso (L₀ := L₀) (M := M)).toEquiv =
      Substructure.equivSingleSorted := rfl

/-- Evaluation of `Substructure.equivSingleSortedOrderIso` agrees with
`Substructure.equivSingleSorted`. -/
@[simp] lemma Substructure.equivSingleSortedOrderIso_apply
    (A : (MSLanguage.ofSingleSorted L₀).Substructure (fun _ : Unit ↦ M)) :
    Substructure.equivSingleSortedOrderIso A = Substructure.equivSingleSorted A := rfl

/-- Inverse evaluation of `Substructure.equivSingleSortedOrderIso` agrees with
`Substructure.equivSingleSorted.symm`. -/
@[simp] lemma Substructure.equivSingleSortedOrderIso_symm_apply (B : L₀.Substructure M) :
    Substructure.equivSingleSortedOrderIso.symm B = Substructure.equivSingleSorted.symm B := rfl

/-- Membership in `Substructure.equivSingleSorted A` coincides with membership in `A.carrier ()`. -/
@[simp] lemma Substructure.mem_equivSingleSorted_iff
    {A : (MSLanguage.ofSingleSorted L₀).Substructure (fun _ : Unit ↦ M)} {x : M} :
    x ∈ Substructure.equivSingleSorted A ↔ x ∈ A.carrier () := Iff.rfl

/-- Membership in `(Substructure.equivSingleSorted.symm B).carrier s` coincides with membership
in `B`. -/
lemma Substructure.mem_equivSingleSorted_symm_iff {B : L₀.Substructure M} {s : Unit}
    {x : M} : x ∈ (Substructure.equivSingleSorted.symm B).carrier s ↔ x ∈ B := Iff.rfl

/-- Elementarity of a multi-sorted substructure over `Unit` agrees with single-sorted
`FirstOrder.Language.Substructure.IsElementary`. -/
theorem Substructure.isElementary_equivSingleSorted_iff
    (A : (MSLanguage.ofSingleSorted L₀).Substructure (fun _ : Unit ↦ M)) :
    (∀ {Δ : List Unit} (φ : (MSLanguage.ofSingleSorted L₀).MSFormula (BVar Δ))
      (v : ∀ s, BVar Δ s → A.Carrier s),
      φ.Realize (fun s u ↦ (v s u).1) ↔ φ.Realize v) ↔
      (Substructure.equivSingleSorted A).IsElementary := by
  let B : L₀.Substructure M := Substructure.equivSingleSorted A
  let _ : L₀.Structure B := inferInstance
  constructor
  · intro h n ψ x
    let φ := (MSFormula.equivSingleSorted (L₀ := L₀) (α := Fin n)).symm ψ
    have hM := MSFormula.realize_equivSingleSorted (L₀ := L₀) (M := M) φ (fun i ↦ (x i).1)
    have hS := MSFormula.realize_equivSingleSorted (L₀ := L₀) (M := B) φ x
    simp only [φ, _root_.Equiv.apply_symm_apply] at hM hS
    let Δ : List Unit := List.replicate n ()
    let eΔ : ∀ s : Unit, Fin n ≃ BVar Δ s := fun s ↦ (BVar.replicateEquivFin n s).symm
    let φ' : (MSLanguage.ofSingleSorted L₀).MSFormula (BVar Δ) :=
      φ.relabelFree (fun ⦃s⦄ i ↦ eΔ s i)
    have hφ'M : φ'.Realize (fun s u ↦ (x (BVar.replicateEquivFin n s u)).1) ↔
        φ.Realize (fun _ i ↦ (x i).1) := by
      simp only [φ', MSFormula.realize_iff, MSBoundedFormula.realize_relabelFree]
      exact Eq.to_iff (congrArg (fun f ↦ MSBoundedFormula.Realize φ f BVar.elimNil)
        (funext fun s ↦ funext fun i ↦ by cases s; simp [eΔ]))
    have hφ'S : φ'.Realize (fun s u ↦ x (BVar.replicateEquivFin n s u)) ↔
        φ.Realize (fun _ ↦ x) := by
      simp only [φ', MSFormula.realize_iff, MSBoundedFormula.realize_relabelFree]
      exact Eq.to_iff (congrArg (fun f ↦ MSBoundedFormula.Realize φ f BVar.elimNil)
        (funext fun s ↦ funext fun i ↦ by cases s; simp [eΔ]))
    have helem := h φ' (fun s u ↦ x (BVar.replicateEquivFin n s u))
    exact hM.trans (hφ'M.symm.trans (helem.trans (hφ'S.trans hS.symm)))
  · intro h Δ φ v
    let n : ℕ := Δ.length
    have hΔ : Δ = List.replicate n () :=
      List.ext_get (by simp [n]) fun i _ _ ↦ Subsingleton.elim _ _
    have hrec : ∀ {Γ : List Unit} (ψ₀ : (MSLanguage.ofSingleSorted L₀).MSFormula (BVar Γ))
        (w : ∀ s, BVar Γ s → A.Carrier s) (m : ℕ) (hΓ : Γ = List.replicate m ()),
        ψ₀.Realize (fun s u ↦ (w s u).1) ↔ ψ₀.Realize w := by
      intro Γ ψ₀ w m hΓ
      subst hΓ
      let e : ∀ s : Unit, BVar (List.replicate m ()) s ≃ Fin m := BVar.replicateEquivFin m
      let φ' : (MSLanguage.ofSingleSorted L₀).MSFormula (fun _ : Unit ↦ Fin m) :=
        ψ₀.relabelFree (fun ⦃s⦄ u ↦ e s u)
      let ψ : L₀.Formula (Fin m) := MSFormula.equivSingleSorted φ'
      let x : Fin m → B := fun i ↦ w () ((e ()).symm i)
      have hvM : φ'.Realize (fun _ i ↦ (x i).1) ↔ ψ₀.Realize (fun s u ↦ (w s u).1) := by
        simp only [φ', MSFormula.realize_iff, MSBoundedFormula.realize_relabelFree]
        exact Eq.to_iff (congrArg (fun f ↦ MSBoundedFormula.Realize ψ₀ f BVar.elimNil)
          (funext fun s ↦ funext fun u ↦ by
            cases s; change (w () ((e ()).symm (e () u))).1 = (w () u).1
            rw [(e ()).symm_apply_apply]))
      have hvS : φ'.Realize (fun _ ↦ x) ↔ ψ₀.Realize w := by
        simp only [φ', MSFormula.realize_iff, MSBoundedFormula.realize_relabelFree]
        exact Eq.to_iff (congrArg (fun f ↦ MSBoundedFormula.Realize ψ₀ f BVar.elimNil)
          (funext fun s ↦ funext fun u ↦ by
            cases s; change w () ((e ()).symm (e () u)) = w () u
            rw [(e ()).symm_apply_apply]))
      have hM := MSFormula.realize_equivSingleSorted (L₀ := L₀) (M := M) φ' (fun i ↦ (x i).1)
      have hS := MSFormula.realize_equivSingleSorted (L₀ := L₀) (M := B) φ' x
      exact hvM.symm.trans (hM.symm.trans ((h ψ x).trans (hS.trans hvS)))
    exact hrec φ v n hΔ

/-- Order isomorphism between `(MSLanguage.ofSingleSorted L₀).ElementarySubstructure` over `Unit`
and Mathlib's `L₀.ElementarySubstructure M` (ordered by inclusion of underlying substructures). -/
def ElementarySubstructure.equivSingleSorted :
    (MSLanguage.ofSingleSorted L₀).ElementarySubstructure (fun _ : Unit ↦ M) ≃o
      L₀.ElementarySubstructure M where
  toFun S :=
    ⟨Substructure.equivSingleSorted S.toSubstructure,
      (Substructure.isElementary_equivSingleSorted_iff S.toSubstructure).mp S.isElementary'⟩
  invFun S₀ :=
    ⟨Substructure.equivSingleSorted.symm S₀.toSubstructure,
      (Substructure.isElementary_equivSingleSorted_iff
        (Substructure.equivSingleSorted.symm S₀.toSubstructure)).mpr S₀.isElementary⟩
  left_inv S := by cases S; rfl
  right_inv S₀ := by cases S₀; rfl
  map_rel_iff' {S₁ S₂} := by
    change S₁.toSubstructure.carrier () ⊆ S₂.toSubstructure.carrier () ↔
      S₁.toSubstructure ≤ S₂.toSubstructure
    exact ⟨fun h s ↦ by cases s; exact h, fun h ↦ h ()⟩

/-- Underlying substructure of `ElementarySubstructure.equivSingleSorted S` is
`Substructure.equivSingleSorted S.toSubstructure`. -/
@[simp] lemma ElementarySubstructure.equivSingleSorted_toSubstructure
    (S : (MSLanguage.ofSingleSorted L₀).ElementarySubstructure (fun _ : Unit ↦ M)) :
    (ElementarySubstructure.equivSingleSorted S).toSubstructure =
      Substructure.equivSingleSorted S.toSubstructure := rfl

/-- Underlying substructure of `ElementarySubstructure.equivSingleSorted.symm S₀` is
`Substructure.equivSingleSorted.symm S₀.toSubstructure`. -/
@[simp] lemma ElementarySubstructure.equivSingleSorted_symm_toSubstructure
    (S₀ : L₀.ElementarySubstructure M) :
    (ElementarySubstructure.equivSingleSorted.symm S₀).toSubstructure =
      Substructure.equivSingleSorted.symm S₀.toSubstructure := rfl

/-- Membership in `ElementarySubstructure.equivSingleSorted S` coincides with membership in
`S.carrier ()`. -/
@[simp] lemma ElementarySubstructure.mem_equivSingleSorted_iff
    {S : (MSLanguage.ofSingleSorted L₀).ElementarySubstructure (fun _ : Unit ↦ M)} {x : M} :
    x ∈ ElementarySubstructure.equivSingleSorted S ↔ x ∈ S.carrier () := Iff.rfl

/-- Membership in `(ElementarySubstructure.equivSingleSorted.symm S₀).carrier s` coincides with
membership in `S₀`. -/
lemma ElementarySubstructure.mem_equivSingleSorted_symm_iff
    {S₀ : L₀.ElementarySubstructure M} {s : Unit} {x : M} :
    x ∈ (ElementarySubstructure.equivSingleSorted.symm S₀).carrier s ↔ x ∈ S₀ := Iff.rfl

section SyntacticFragmentEquiv

variable {α : Type z₁}

/-- `MSBoundedFormula.toSingleSorted` preserves `⊥`. -/
@[simp] lemma MSBoundedFormula.toSingleSorted_bot {n : ℕ} :
    MSBoundedFormula.toSingleSorted (L₀ := L₀) (α := α) (n := n) ⊥ = ⊥ :=
  MSBoundedFormula.toSingleSorted_falsum

/-- `MSBoundedFormula.toSingleSorted` preserves negation `∼`. -/
@[simp] lemma MSBoundedFormula.toSingleSorted_not {n : ℕ}
    (φ : (MSLanguage.ofSingleSorted L₀).MSBoundedFormula (fun _ : Unit ↦ α)
      (List.replicate n ())) :
    (∼φ).toSingleSorted = ∼φ.toSingleSorted := by
  change (φ.imp .falsum).toSingleSorted = φ.toSingleSorted.imp .falsum
  rw [MSBoundedFormula.toSingleSorted_imp, MSBoundedFormula.toSingleSorted_falsum]

/-- `MSBoundedFormula.toSingleSorted` preserves `⊤`. -/
@[simp] lemma MSBoundedFormula.toSingleSorted_top {n : ℕ} :
    MSBoundedFormula.toSingleSorted (L₀ := L₀) (α := α) (n := n) ⊤ = ⊤ := by
  change (∼(⊥ : (MSLanguage.ofSingleSorted L₀).MSBoundedFormula (fun _ : Unit ↦ α)
    (List.replicate n ()))).toSingleSorted = ∼(⊥ : L₀.BoundedFormula α n)
  rw [MSBoundedFormula.toSingleSorted_not, MSBoundedFormula.toSingleSorted_bot]

/-- `MSBoundedFormula.toSingleSorted` preserves conjunction `⊓`. -/
@[simp] lemma MSBoundedFormula.toSingleSorted_inf {n : ℕ}
    (φ ψ : (MSLanguage.ofSingleSorted L₀).MSBoundedFormula (fun _ : Unit ↦ α)
      (List.replicate n ())) :
    (φ ⊓ ψ).toSingleSorted = φ.toSingleSorted ⊓ ψ.toSingleSorted := by
  change (∼(φ.imp (∼ψ))).toSingleSorted = ∼(φ.toSingleSorted.imp (∼ψ.toSingleSorted))
  rw [MSBoundedFormula.toSingleSorted_not, MSBoundedFormula.toSingleSorted_imp,
    MSBoundedFormula.toSingleSorted_not]

/-- `MSBoundedFormula.toSingleSorted` preserves disjunction `⊔`. -/
@[simp] lemma MSBoundedFormula.toSingleSorted_sup {n : ℕ}
    (φ ψ : (MSLanguage.ofSingleSorted L₀).MSBoundedFormula (fun _ : Unit ↦ α)
      (List.replicate n ())) :
    (φ ⊔ ψ).toSingleSorted = φ.toSingleSorted ⊔ ψ.toSingleSorted := by
  change ((∼φ).imp ψ).toSingleSorted = (∼φ.toSingleSorted).imp ψ.toSingleSorted
  rw [MSBoundedFormula.toSingleSorted_imp, MSBoundedFormula.toSingleSorted_not]

/-- `MSBoundedFormula.toSingleSorted` preserves existential quantification `ex ()`. -/
@[simp] lemma MSBoundedFormula.toSingleSorted_ex {n : ℕ}
    (φ : (MSLanguage.ofSingleSorted L₀).MSBoundedFormula (fun _ : Unit ↦ α)
      (List.replicate (n + 1) ())) :
    (φ.ex ()).toSingleSorted = φ.toSingleSorted.ex := by
  change (∼((∼φ).all ())).toSingleSorted = ∼((∼φ.toSingleSorted).all)
  rw [MSBoundedFormula.toSingleSorted_not, MSBoundedFormula.toSingleSorted_all,
    MSBoundedFormula.toSingleSorted_not]

/-- `MSBoundedFormula.ofSingleSorted` preserves `⊥`. -/
@[simp] lemma MSBoundedFormula.ofSingleSorted_bot {n : ℕ} :
    MSBoundedFormula.ofSingleSorted (L₀ := L₀) (α := α) (n := n) ⊥ = ⊥ := rfl

/-- `MSBoundedFormula.ofSingleSorted` preserves negation `∼`. -/
@[simp] lemma MSBoundedFormula.ofSingleSorted_not {n : ℕ}
    (ψ : L₀.BoundedFormula α n) :
    (MSBoundedFormula.ofSingleSorted (L₀ := L₀) (∼ψ)) =
      ∼(MSBoundedFormula.ofSingleSorted (L₀ := L₀) ψ) := rfl

/-- `MSBoundedFormula.ofSingleSorted` preserves `⊤`. -/
@[simp] lemma MSBoundedFormula.ofSingleSorted_top {n : ℕ} :
    MSBoundedFormula.ofSingleSorted (L₀ := L₀) (α := α) (n := n) ⊤ = ⊤ := rfl

/-- `MSBoundedFormula.ofSingleSorted` preserves conjunction `⊓`. -/
@[simp] lemma MSBoundedFormula.ofSingleSorted_inf {n : ℕ}
    (ψ₁ ψ₂ : L₀.BoundedFormula α n) :
    MSBoundedFormula.ofSingleSorted (L₀ := L₀) (ψ₁ ⊓ ψ₂) =
      MSBoundedFormula.ofSingleSorted (L₀ := L₀) ψ₁ ⊓
        MSBoundedFormula.ofSingleSorted (L₀ := L₀) ψ₂ := rfl

/-- `MSBoundedFormula.ofSingleSorted` preserves disjunction `⊔`. -/
@[simp] lemma MSBoundedFormula.ofSingleSorted_sup {n : ℕ}
    (ψ₁ ψ₂ : L₀.BoundedFormula α n) :
    MSBoundedFormula.ofSingleSorted (L₀ := L₀) (ψ₁ ⊔ ψ₂) =
      MSBoundedFormula.ofSingleSorted (L₀ := L₀) ψ₁ ⊔
        MSBoundedFormula.ofSingleSorted (L₀ := L₀) ψ₂ := rfl

/-- `MSBoundedFormula.ofSingleSorted` preserves existential quantification `ex`. -/
@[simp] lemma MSBoundedFormula.ofSingleSorted_ex {n : ℕ}
    (ψ : L₀.BoundedFormula α (n + 1)) :
    MSBoundedFormula.ofSingleSorted (L₀ := L₀) ψ.ex =
      (MSBoundedFormula.ofSingleSorted (L₀ := L₀) ψ).ex () := rfl

/-- `MSBoundedFormula.equivSingleSorted` preserves and reflects atomicity. -/
theorem MSBoundedFormula.isAtomic_equivSingleSorted_iff {n : ℕ}
    (φ : (MSLanguage.ofSingleSorted L₀).MSBoundedFormula (fun _ : Unit ↦ α)
      (List.replicate n ())) :
    (MSBoundedFormula.equivSingleSorted n φ).IsAtomic ↔ φ.IsAtomic := by
  have hrec : ∀ {Γ : List Unit}
      (ψ : (MSLanguage.ofSingleSorted L₀).MSBoundedFormula (fun _ : Unit ↦ α) Γ)
      (m : ℕ) (hΓ : Γ = List.replicate m ()),
      (MSBoundedFormula.toSingleSorted (hΓ ▸ ψ)).IsAtomic ↔ ψ.IsAtomic := by
    intro Γ ψ
    cases ψ with
    | falsum =>
      intro m hΓ; subst hΓ; dsimp only; rw [MSBoundedFormula.toSingleSorted_falsum]
      refine ⟨fun h ↦ (by cases h), fun h ↦ ?_⟩
      rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
    | @equal _ s₀ t₁ t₂ =>
      intro m hΓ; subst hΓ; cases s₀; dsimp only; rw [MSBoundedFormula.toSingleSorted_equal]
      exact ⟨fun _ ↦ MSBoundedFormula.isAtomic_equal t₁ t₂,
        fun _ ↦ FirstOrder.Language.BoundedFormula.IsAtomic.equal _ _⟩
    | @rel _ ar σ R ts =>
      intro m hΓ; subst hΓ; cases Subsingleton.elim σ (fun _ ↦ ()); dsimp only
      rw [MSBoundedFormula.toSingleSorted_rel]
      exact ⟨fun _ ↦ MSBoundedFormula.isAtomic_rel R ts,
        fun _ ↦ FirstOrder.Language.BoundedFormula.IsAtomic.rel _ _⟩
    | imp ψ₁ ψ₂ =>
      intro m hΓ; subst hΓ; dsimp only; rw [MSBoundedFormula.toSingleSorted_imp]
      refine ⟨fun h ↦ (by cases h), fun h ↦ ?_⟩
      rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
    | all s₀ θ =>
      intro m hΓ; subst hΓ; cases s₀; dsimp only; rw [MSBoundedFormula.toSingleSorted_all]
      refine ⟨fun h ↦ (by cases h), fun h ↦ ?_⟩
      rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
  exact hrec φ n rfl

/-- `MSBoundedFormula.equivSingleSorted` preserves and reflects quantifier-freeness. -/
theorem MSBoundedFormula.isQF_equivSingleSorted_iff {n : ℕ}
    (φ : (MSLanguage.ofSingleSorted L₀).MSBoundedFormula (fun _ : Unit ↦ α)
      (List.replicate n ())) :
    (MSBoundedFormula.equivSingleSorted n φ).IsQF ↔ φ.IsQF := by
  have hrec : ∀ {Γ : List Unit}
      (ψ : (MSLanguage.ofSingleSorted L₀).MSBoundedFormula (fun _ : Unit ↦ α) Γ)
      (m : ℕ) (hΓ : Γ = List.replicate m ()),
      (MSBoundedFormula.toSingleSorted (hΓ ▸ ψ)).IsQF ↔ ψ.IsQF := by
    intro Γ ψ
    induction ψ with
    | falsum =>
      intro m hΓ; subst hΓ; dsimp only; rw [MSBoundedFormula.toSingleSorted_falsum]
      exact ⟨fun _ ↦ rfl, fun _ ↦ FirstOrder.Language.BoundedFormula.isQF_bot⟩
    | @equal _ s₀ t₁ t₂ =>
      intro m hΓ; subst hΓ; cases s₀; dsimp only; rw [MSBoundedFormula.toSingleSorted_equal]
      exact ⟨fun _ ↦ rfl, fun _ ↦ (FirstOrder.Language.BoundedFormula.IsAtomic.equal _ _).isQF⟩
    | @rel _ ar σ R ts =>
      intro m hΓ; subst hΓ; cases Subsingleton.elim σ (fun _ ↦ ()); dsimp only
      rw [MSBoundedFormula.toSingleSorted_rel]
      exact ⟨fun _ ↦ rfl, fun _ ↦ (FirstOrder.Language.BoundedFormula.IsAtomic.rel _ _).isQF⟩
    | imp ψ₁ ψ₂ ih₁ ih₂ =>
      intro m hΓ; subst hΓ; dsimp only
      simp only [MSBoundedFormula.toSingleSorted_imp, MSBoundedFormula.isQF_iff,
        MSBoundedFormula.isQFBool_imp, Bool.and_eq_true]
      refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ((ih₁ m rfl).mpr h₁).imp ((ih₂ m rfl).mpr h₂)⟩
      cases h with
      | of_isAtomic ha => cases ha
      | imp h₁ h₂ => exact ⟨(ih₁ m rfl).mp h₁, (ih₂ m rfl).mp h₂⟩
    | all s₀ θ _ =>
      intro m hΓ; subst hΓ; cases s₀; dsimp only; rw [MSBoundedFormula.toSingleSorted_all]
      exact ⟨fun h ↦ False.elim (FirstOrder.Language.BoundedFormula.not_all_isQF _ h),
        fun h ↦ False.elim (MSBoundedFormula.not_all_isQF () θ h)⟩
  exact hrec φ n rfl

/-- `MSBoundedFormula.equivSingleSorted` preserves and reflects positive existential formulas. -/
theorem MSBoundedFormula.isPositiveExistential_equivSingleSorted_iff {n : ℕ}
    (φ : (MSLanguage.ofSingleSorted L₀).MSBoundedFormula (fun _ : Unit ↦ α)
      (List.replicate n ())) :
    (MSBoundedFormula.equivSingleSorted n φ).IsPositiveExistential ↔ φ.IsPositiveExistential := by
  constructor
  · intro h
    suffices ∀ {m : ℕ} {ψ : L₀.BoundedFormula α m}, ψ.IsPositiveExistential →
        (MSBoundedFormula.ofSingleSorted (L₀ := L₀) ψ).IsPositiveExistential by
      have h' := this h
      rwa [← (MSBoundedFormula.equivSingleSorted n).left_inv φ]
    intro m ψ hψ
    induction hψ with
    | bot => exact .bot
    | top => exact .top
    | of_isAtomic ha =>
      cases ha with
      | equal _ _ => exact .equal _ _
      | rel _ _ => exact .rel _ _
    | inf _ _ ih₁ ih₂ => rw [MSBoundedFormula.ofSingleSorted_inf]; exact .inf ih₁ ih₂
    | sup _ _ ih₁ ih₂ => rw [MSBoundedFormula.ofSingleSorted_sup]; exact .sup ih₁ ih₂
    | ex _ ih => rw [MSBoundedFormula.ofSingleSorted_ex]; exact .ex () ih
  · intro h
    suffices ∀ {Γ : List Unit}
        {ψ : (MSLanguage.ofSingleSorted L₀).MSBoundedFormula (fun _ : Unit ↦ α) Γ},
        ψ.IsPositiveExistential →
        ∀ (m : ℕ) (hΓ : Γ = List.replicate m ()),
          (MSBoundedFormula.toSingleSorted (hΓ ▸ ψ)).IsPositiveExistential from
      this h n rfl
    intro Γ ψ hψ
    induction hψ with
    | bot => intro m hΓ; subst hΓ; dsimp only; rw [MSBoundedFormula.toSingleSorted_bot]; exact .bot
    | top => intro m hΓ; subst hΓ; dsimp only; rw [MSBoundedFormula.toSingleSorted_top]; exact .top
    | @equal _ s₀ t₁ t₂ =>
      intro m hΓ; subst hΓ; cases s₀; dsimp only; rw [MSBoundedFormula.toSingleSorted_equal]
      exact .of_isAtomic (.equal _ _)
    | @rel _ ar σ R ts =>
      intro m hΓ; subst hΓ; cases Subsingleton.elim σ (fun _ ↦ ()); dsimp only
      rw [MSBoundedFormula.toSingleSorted_rel]; exact .of_isAtomic (.rel _ _)
    | inf _ _ ih₁ ih₂ =>
      intro m hΓ; subst hΓ; dsimp only; rw [MSBoundedFormula.toSingleSorted_inf]
      exact .inf (ih₁ m rfl) (ih₂ m rfl)
    | sup _ _ ih₁ ih₂ =>
      intro m hΓ; subst hΓ; dsimp only; rw [MSBoundedFormula.toSingleSorted_sup]
      exact .sup (ih₁ m rfl) (ih₂ m rfl)
    | ex s₀ _ ih =>
      intro m hΓ; subst hΓ; cases s₀; dsimp only; rw [MSBoundedFormula.toSingleSorted_ex]
      exact .ex (ih (m + 1) rfl)

/-- `MSBoundedFormula.equivSingleSorted` preserves and reflects positive formulas. -/
theorem MSBoundedFormula.isPositive_equivSingleSorted_iff {n : ℕ}
    (φ : (MSLanguage.ofSingleSorted L₀).MSBoundedFormula (fun _ : Unit ↦ α)
      (List.replicate n ())) :
    (MSBoundedFormula.equivSingleSorted n φ).IsPositiveBotTop ↔ φ.IsPositive := by
  constructor
  · intro h
    suffices ∀ {m : ℕ} {ψ : L₀.BoundedFormula α m}, ψ.IsPositiveBotTop →
        (MSBoundedFormula.ofSingleSorted (L₀ := L₀) ψ).IsPositive by
      have h' := this h
      rwa [← (MSBoundedFormula.equivSingleSorted n).left_inv φ]
    intro m ψ hψ
    induction hψ with
    | bot => exact .bot
    | top => exact .top
    | of_isAtomic ha =>
      cases ha with
      | equal _ _ => exact .equal _ _
      | rel _ _ => exact .rel _ _
    | inf _ _ ih₁ ih₂ => rw [MSBoundedFormula.ofSingleSorted_inf]; exact .inf ih₁ ih₂
    | sup _ _ ih₁ ih₂ => rw [MSBoundedFormula.ofSingleSorted_sup]; exact .sup ih₁ ih₂
    | ex _ ih => rw [MSBoundedFormula.ofSingleSorted_ex]; exact .ex () ih
    | all _ ih => exact .all () ih
  · intro h
    suffices ∀ {Γ : List Unit}
        {ψ : (MSLanguage.ofSingleSorted L₀).MSBoundedFormula (fun _ : Unit ↦ α) Γ},
        ψ.IsPositive →
        ∀ (m : ℕ) (hΓ : Γ = List.replicate m ()),
          (MSBoundedFormula.toSingleSorted (hΓ ▸ ψ)).IsPositiveBotTop from
      this h n rfl
    intro Γ ψ hψ
    induction hψ with
    | bot => intro m hΓ; subst hΓ; dsimp only; rw [MSBoundedFormula.toSingleSorted_bot]; exact .bot
    | top => intro m hΓ; subst hΓ; dsimp only; rw [MSBoundedFormula.toSingleSorted_top]; exact .top
    | @equal _ s₀ t₁ t₂ =>
      intro m hΓ; subst hΓ; cases s₀; dsimp only; rw [MSBoundedFormula.toSingleSorted_equal]
      exact .of_isAtomic (.equal _ _)
    | @rel _ ar σ R ts =>
      intro m hΓ; subst hΓ; cases Subsingleton.elim σ (fun _ ↦ ()); dsimp only
      rw [MSBoundedFormula.toSingleSorted_rel]; exact .of_isAtomic (.rel _ _)
    | inf _ _ ih₁ ih₂ =>
      intro m hΓ; subst hΓ; dsimp only; rw [MSBoundedFormula.toSingleSorted_inf]
      exact .inf (ih₁ m rfl) (ih₂ m rfl)
    | sup _ _ ih₁ ih₂ =>
      intro m hΓ; subst hΓ; dsimp only; rw [MSBoundedFormula.toSingleSorted_sup]
      exact .sup (ih₁ m rfl) (ih₂ m rfl)
    | all s₀ _ ih =>
      intro m hΓ; subst hΓ; cases s₀; dsimp only; rw [MSBoundedFormula.toSingleSorted_all]
      exact .all (ih (m + 1) rfl)
    | ex s₀ _ ih =>
      intro m hΓ; subst hΓ; cases s₀; dsimp only; rw [MSBoundedFormula.toSingleSorted_ex]
      exact .ex (ih (m + 1) rfl)

/-- Every prenex single-sorted existential formula maps into `MSBoundedFormula.IsExistential`.
The converse fails in general because `MSBoundedFormula.IsExistential` closes under `⊓` and `⊔`
outside prenex normal form, whereas Mathlib's `BoundedFormula.IsExistential` is strictly prenex. -/
theorem MSBoundedFormula.isExistential_of_equivSingleSorted {n : ℕ}
    (φ : (MSLanguage.ofSingleSorted L₀).MSBoundedFormula (fun _ : Unit ↦ α)
      (List.replicate n ()))
    (h : (MSBoundedFormula.equivSingleSorted n φ).IsExistential) : φ.IsExistential := by
  suffices ∀ {m : ℕ} {ψ : L₀.BoundedFormula α m}, ψ.IsExistential →
      (MSBoundedFormula.ofSingleSorted (L₀ := L₀) ψ).IsExistential by
    have h' := this h
    rwa [← (MSBoundedFormula.equivSingleSorted n).left_inv φ]
  intro m ψ hψ
  induction hψ with
  | @of_isQF k ψ₀ hqf =>
    refine .of_isQF ((MSBoundedFormula.isQF_equivSingleSorted_iff (n := k)
      ((MSBoundedFormula.equivSingleSorted (L₀ := L₀) k).symm ψ₀)).mp ?_)
    rwa [(MSBoundedFormula.equivSingleSorted (L₀ := L₀) k).apply_symm_apply ψ₀]
  | ex _ ih => rw [MSBoundedFormula.ofSingleSorted_ex]; exact .ex () ih

/-- Every prenex single-sorted universal formula maps into `MSBoundedFormula.IsUniversal`.
The converse fails in general because `MSBoundedFormula.IsUniversal` closes under `⊓` and `⊔`
outside prenex normal form, whereas Mathlib's `BoundedFormula.IsUniversal` is strictly prenex. -/
theorem MSBoundedFormula.isUniversal_of_equivSingleSorted {n : ℕ}
    (φ : (MSLanguage.ofSingleSorted L₀).MSBoundedFormula (fun _ : Unit ↦ α)
      (List.replicate n ()))
    (h : (MSBoundedFormula.equivSingleSorted n φ).IsUniversal) : φ.IsUniversal := by
  suffices ∀ {m : ℕ} {ψ : L₀.BoundedFormula α m}, ψ.IsUniversal →
      (MSBoundedFormula.ofSingleSorted (L₀ := L₀) ψ).IsUniversal by
    have h' := this h
    rwa [← (MSBoundedFormula.equivSingleSorted n).left_inv φ]
  intro m ψ hψ
  induction hψ with
  | @of_isQF k ψ₀ hqf =>
    refine .of_isQF ((MSBoundedFormula.isQF_equivSingleSorted_iff (n := k)
      ((MSBoundedFormula.equivSingleSorted (L₀ := L₀) k).symm ψ₀)).mp ?_)
    rwa [(MSBoundedFormula.equivSingleSorted (L₀ := L₀) k).apply_symm_apply ψ₀]
  | all _ ih => exact .all () ih

end SyntacticFragmentEquiv

end FirstOrder.MSLanguage

end SubstructureAndFragmentEquiv
