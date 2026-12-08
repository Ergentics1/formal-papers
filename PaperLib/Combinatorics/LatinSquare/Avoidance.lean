module

public import PaperLib.Combinatorics.Configuration.MOLS
public import PaperLib.Combinatorics.LatinSquare.CompletionGraph
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Avoidance, Principal Isotopes, Latin Cubes, and Sparse Restricted Completion

This module develops avoidance and restricted completion infrastructure for partial Latin squares,
bundled `LatinSquare`s, forbidden-symbol list arrays, principal isotopes, and bundled `LatinCube`s:

1. **Avoidance (`PartialAvoids`, `LatinSquare.AvoidsPartial`, `LatinSquare.Avoids`,
   `LatinSquare.AvoidsArray`)**: cellwise disagreement predicates and equivalences across partial
   arrays, Latin squares, and `Finset`-valued forbidden-symbol arrays.
2. **Principal isotopisms, coordinate swap, and small-order avoidance
   (`LatinSquare.Isotopism.IsPrincipal`, `LatinSquare.PrincipallyIsotopic`,
   `LatinSquare.principalIsotope`, `partialSwapColSym`, `LatinCube`)**: equivalence-relation
   properties of principal isotopy, parastrophic column--symbol coordinate-swap duality, cyclic
   derangement self-avoidance, single principal-isotopy class for orders `n ≤ 3`, and Latin cubes.
3. **Sparsity parameters and Cambie--Wanless conjectures (`arrayRowSymCount`, `arrayColSymCount`,
   `IsSparsePartialLatinSquare`, `IsSparseForbiddenArray`, `IsBoundedForbiddenArray`,
   `IsCompatiblePartialArray`, `CambieWanlessPrincipalIsotopeConjecture`,
   `CambieWanlessSparseListIsotopeConjecture`)**: sparsity and boundedness predicates together with
   the open isotope-avoidance conjectures of Cambie and Wanless (2026) and their `(t + 1)`-layer
   cuboid stacking consequence.
4. **Base cases and sharpness obstructions (`exists_completion_avoidsArray_of_lt_one`,
   `not_exists_restricted_completion_without_symFilledCount`,
   `not_exists_isotopic_elemAbelianTwo_extends_and_avoidsArray`)**: unconditional `< 1` threshold
   completion, necessity of symbol sparsity in restricted completion, and the `3`-cell / `1`-list
   isotopy-class obstruction on elementary abelian `2`-groups `(Fin k → ZMod 2)` and `Fin (2 ^ k)`.

## Main declarations

- `PartialAvoids`, `LatinSquare.AvoidsPartial`, `LatinSquare.Avoids`, `LatinSquare.AvoidsArray`
- `LatinSquare.isotopismCongr`, `LatinSquare.Isotopism.IsPrincipal`,
  `LatinSquare.PrincipallyIsotopic`, `LatinSquare.principalIsotope`
- `partialSwapColSym`, `IsPartialLatinSquare.partialSwapColSym`,
  `IsPartialLatinSquare.partialSwapColSym_partialSwapColSym`,
  `IsPartialLatinSquare.exists_principalIsotope_avoidsPartial_iff`
- `LatinSquare.avoids_principalIsotope_of_forall_ne`,
  `LatinSquare.exists_isCycle_avoids_principalIsotope`,
  `LatinSquare.principallyIsotopic_of_le_three`,
  `LatinSquare.exists_principalIsotope_avoids_of_le_three`
- `LatinCube`, `LatinCube.layer`, `LatinCube.avoids_layer_of_ne`, `LatinCube.ofLayers`,
  `LatinCube.add`
- `arrayRowSymCount`, `arrayColSymCount`, `IsSparsePartialLatinSquare`, `IsSparseForbiddenArray`,
  `IsBoundedForbiddenArray`, `IsCompatiblePartialArray`,
  `CambieWanlessPrincipalIsotopeConjecture`, `CambieWanlessSparseListIsotopeConjecture`,
  `CambieWanlessSparseListIsotopeConjecture.exists_layers_principallyIsotopic`
- `exists_completion_avoidsArray_of_lt_one`,
  `not_exists_restricted_completion_without_symFilledCount`,
  `elemAbelianTwoObstructionPartial`, `elemAbelianTwoObstructionArray`,
  `not_exists_isotopic_elemAbelianTwo_extends_and_avoidsArray`,
  `not_exists_isotopic_finTwoPow_extends_and_avoidsArray`
-/

@[expose] public section

/-! ### Partial-array and Latin-square avoidance -/

section PartialAvoidance

/-- Two `Option`-valued partial arrays `P₁, P₂ : α → β → Option γ` avoid one another when they
disagree at every cell filled in both arrays. -/
def PartialAvoids {α β γ : Type*} (P₁ P₂ : α → β → Option γ) : Prop :=
  ∀ r c s₁ s₂, P₁ r c = some s₁ → P₂ r c = some s₂ → s₁ ≠ s₂

lemma partialAvoids_def {α β γ : Type*} (P₁ P₂ : α → β → Option γ) :
    PartialAvoids P₁ P₂ = (∀ r c s₁ s₂, P₁ r c = some s₁ → P₂ r c = some s₂ → s₁ ≠ s₂) := rfl

@[simp, grind =] lemma partialAvoids_iff {α β γ : Type*} {P₁ P₂ : α → β → Option γ} :
    PartialAvoids P₁ P₂ ↔ ∀ r c s₁ s₂, P₁ r c = some s₁ → P₂ r c = some s₂ → s₁ ≠ s₂ := Iff.rfl

/-- `PartialAvoids` is symmetric. -/
theorem PartialAvoids.symm {α β γ : Type*} {P₁ P₂ : α → β → Option γ} (h : PartialAvoids P₁ P₂) :
    PartialAvoids P₂ P₁ :=
  fun r c s₁ s₂ h₁ h₂ ↦ (h r c s₂ s₁ h₂ h₁).symm

/-- Symmetry equivalence for `PartialAvoids`. -/
theorem partialAvoids_comm {α β γ : Type*} {P₁ P₂ : α → β → Option γ} :
    PartialAvoids P₁ P₂ ↔ PartialAvoids P₂ P₁ :=
  ⟨PartialAvoids.symm, PartialAvoids.symm⟩

/-- The empty partial array avoids every partial array on the right. -/
theorem partialAvoids_none_left {α β γ : Type*} (P : α → β → Option γ) :
    PartialAvoids (fun _ _ ↦ none) P :=
  fun _ _ _ _ h _ ↦ nomatch h

/-- Every partial array avoids the empty partial array. -/
theorem partialAvoids_none_right {α β γ : Type*} (P : α → β → Option γ) :
    PartialAvoids P (fun _ _ ↦ none) :=
  fun _ _ _ _ _ h ↦ nomatch h

end PartialAvoidance

namespace LatinSquare

section Avoidance

variable {α : Type*}

/-- A Latin square `L` avoids a partial array `P` when `L r c ≠ s` whenever `P r c = some s`. -/
def AvoidsPartial (L : LatinSquare α) (P : α → α → Option α) : Prop :=
  ∀ r c s, P r c = some s → L r c ≠ s

lemma avoidsPartial_def (L : LatinSquare α) (P : α → α → Option α) :
    L.AvoidsPartial P = (∀ r c s, P r c = some s → L r c ≠ s) := rfl

@[simp, grind =] lemma avoidsPartial_iff {L : LatinSquare α} {P : α → α → Option α} :
    L.AvoidsPartial P ↔ ∀ r c s, P r c = some s → L r c ≠ s := Iff.rfl

/-- `L.AvoidsPartial P` holds iff `(fun r c ↦ some (L r c))` and `P` satisfy `PartialAvoids`. -/
theorem avoidsPartial_iff_partialAvoids_some {L : LatinSquare α} {P : α → α → Option α} :
    L.AvoidsPartial P ↔ PartialAvoids (fun r c ↦ some (L r c)) P :=
  ⟨fun h r c _ s₂ h₁ h₂ ↦ Option.some.inj h₁ ▸ h r c s₂ h₂, fun h r c s hp ↦ h r c _ s rfl hp⟩

/-- Every Latin square avoids the empty partial array. -/
theorem avoidsPartial_none (L : LatinSquare α) : L.AvoidsPartial (fun _ _ ↦ none) :=
  fun _ _ _ h ↦ nomatch h

/-- Two Latin squares `L₁, L₂` on `α` avoid one another when `L₁ r c ≠ L₂ r c` at every cell. -/
def Avoids (L₁ L₂ : LatinSquare α) : Prop :=
  ∀ r c, L₁ r c ≠ L₂ r c

lemma avoids_def (L₁ L₂ : LatinSquare α) : L₁.Avoids L₂ = (∀ r c, L₁ r c ≠ L₂ r c) := rfl

@[simp, grind =] lemma avoids_iff {L₁ L₂ : LatinSquare α} :
    L₁.Avoids L₂ ↔ ∀ r c, L₁ r c ≠ L₂ r c := Iff.rfl

/-- `LatinSquare.Avoids` is symmetric. -/
theorem Avoids.symm {L₁ L₂ : LatinSquare α} (h : L₁.Avoids L₂) : L₂.Avoids L₁ :=
  fun r c ↦ (h r c).symm

/-- Symmetry equivalence for `LatinSquare.Avoids`. -/
theorem avoids_comm {L₁ L₂ : LatinSquare α} : L₁.Avoids L₂ ↔ L₂.Avoids L₁ :=
  ⟨Avoids.symm, Avoids.symm⟩

/-- On a nonempty carrier, no Latin square avoids itself. -/
theorem not_avoids_self [Nonempty α] (L : LatinSquare α) : ¬ L.Avoids L :=
  let ⟨a⟩ := ‹Nonempty α›; fun h ↦ h a a rfl

/-- `L₁` avoids `L₂` iff `L₁` avoids `L₂` viewed as a completely filled `Option`-valued array. -/
theorem avoids_iff_avoidsPartial_some {L₁ L₂ : LatinSquare α} :
    L₁.Avoids L₂ ↔ L₁.AvoidsPartial (fun r c ↦ some (L₂ r c)) := by
  simp [avoids_iff, avoidsPartial_iff]

/-- A Latin square `L` avoids a forbidden-symbol list array `A : α → α → Finset α` when
`L r c ∉ A r c` for all `r, c : α`. -/
def AvoidsArray (L : LatinSquare α) (A : α → α → Finset α) : Prop :=
  ∀ r c, L r c ∉ A r c

lemma avoidsArray_def (L : LatinSquare α) (A : α → α → Finset α) :
    L.AvoidsArray A = (∀ r c, L r c ∉ A r c) := rfl

@[simp, grind =] lemma avoidsArray_iff {L : LatinSquare α} {A : α → α → Finset α} :
    L.AvoidsArray A ↔ ∀ r c, L r c ∉ A r c := Iff.rfl

/-- Every Latin square avoids the everywhere-empty forbidden-symbol array. -/
theorem avoidsArray_empty (L : LatinSquare α) : L.AvoidsArray (fun _ _ ↦ ∅) :=
  fun _ _ ↦ Finset.notMem_empty _

/-- `L` avoids a partial array `P` iff `L` avoids `fun r c ↦ (P r c).toFinset`. -/
theorem avoidsPartial_iff_avoidsArray_toFinset {L : LatinSquare α} {P : α → α → Option α} :
    L.AvoidsPartial P ↔ L.AvoidsArray (fun r c ↦ (P r c).toFinset) :=
  ⟨fun h r c hm ↦ h r c (L r c) (Option.mem_toFinset.mp hm) rfl,
    by rintro h r c _ hp rfl; exact h r c (Option.mem_toFinset.mpr hp)⟩

/-- `L₁` avoids `L₂` iff `L₁` avoids the singleton list array `fun r c ↦ {L₂ r c}`. -/
theorem avoids_iff_avoidsArray_singleton {L₁ L₂ : LatinSquare α} :
    L₁.Avoids L₂ ↔ L₁.AvoidsArray (fun r c ↦ {L₂ r c}) := by
  simp [avoids_iff, avoidsArray_iff]

end Avoidance

/-! ### Carrier transport and principal isotopisms -/

section PrincipalIsotopism

/-- Canonical isotopism `(e, e, e)` from `L` to `L.congr e`. -/
def isotopismCongr {α β : Type*} (e : α ≃ β) (L : LatinSquare α) : Isotopism L (L.congr e) :=
  ⟨e, e, e, fun _ _ ↦ by simp⟩

/-- Every Latin square `L` is isotopic to `L.congr e`. -/
theorem isotopic_congr {α β : Type*} (e : α ≃ β) (L : LatinSquare α) : L.Isotopic (L.congr e) :=
  ⟨L.isotopismCongr e⟩

namespace Isotopism

/-- An isotopism `φ : Isotopism L₁ L₂` between Latin squares on `α` is principal when its symbol
bijection is the identity `Equiv.refl α`. -/
def IsPrincipal {α : Type*} {L₁ L₂ : LatinSquare α} (φ : Isotopism L₁ L₂) : Prop :=
  φ.symEquiv = Equiv.refl α

lemma isPrincipal_def {α : Type*} {L₁ L₂ : LatinSquare α} (φ : Isotopism L₁ L₂) :
    φ.IsPrincipal = (φ.symEquiv = Equiv.refl α) := rfl

@[simp, grind =] lemma isPrincipal_iff {α : Type*} {L₁ L₂ : LatinSquare α}
    {φ : Isotopism L₁ L₂} : φ.IsPrincipal ↔ φ.symEquiv = Equiv.refl α := Iff.rfl

/-- The identity isotopism is principal. -/
theorem IsPrincipal.refl {α : Type*} (L : LatinSquare α) : (Isotopism.refl L).IsPrincipal := rfl

/-- The inverse of a principal isotopism is principal. -/
theorem IsPrincipal.symm {α : Type*} {L₁ L₂ : LatinSquare α} {φ : Isotopism L₁ L₂}
    (h : φ.IsPrincipal) : φ.symm.IsPrincipal := by
  rw [isPrincipal_iff, symm_symEquiv, h]; rfl

/-- The composition of two principal isotopisms is principal. -/
theorem IsPrincipal.trans {α : Type*} {L₁ L₂ L₃ : LatinSquare α} {φ : Isotopism L₁ L₂}
    {ψ : Isotopism L₂ L₃} (hφ : φ.IsPrincipal) (hψ : ψ.IsPrincipal) : (φ.trans ψ).IsPrincipal := by
  rw [isPrincipal_iff, trans_symEquiv, hφ, hψ]; rfl

end Isotopism

/-- Two Latin squares `L₁, L₂` on `α` are principally isotopic when there exists a principal
isotopism from `L₁` to `L₂`. -/
def PrincipallyIsotopic {α : Type*} (L₁ L₂ : LatinSquare α) : Prop :=
  ∃ φ : Isotopism L₁ L₂, φ.IsPrincipal

lemma principallyIsotopic_def {α : Type*} (L₁ L₂ : LatinSquare α) :
    L₁.PrincipallyIsotopic L₂ = (∃ φ : Isotopism L₁ L₂, φ.IsPrincipal) := rfl

@[simp, grind =] lemma principallyIsotopic_iff {α : Type*} {L₁ L₂ : LatinSquare α} :
    L₁.PrincipallyIsotopic L₂ ↔ ∃ φ : Isotopism L₁ L₂, φ.IsPrincipal := Iff.rfl

/-- Principal isotopy is reflexive. -/
theorem PrincipallyIsotopic.refl {α : Type*} (L : LatinSquare α) : L.PrincipallyIsotopic L :=
  ⟨Isotopism.refl L, Isotopism.IsPrincipal.refl L⟩

/-- Principal isotopy is symmetric. -/
theorem PrincipallyIsotopic.symm {α : Type*} {L₁ L₂ : LatinSquare α}
    (h : L₁.PrincipallyIsotopic L₂) : L₂.PrincipallyIsotopic L₁ :=
  let ⟨φ, hφ⟩ := h; ⟨φ.symm, hφ.symm⟩

/-- Principal isotopy is transitive. -/
theorem PrincipallyIsotopic.trans {α : Type*} {L₁ L₂ L₃ : LatinSquare α}
    (h₁₂ : L₁.PrincipallyIsotopic L₂) (h₂₃ : L₂.PrincipallyIsotopic L₃) :
    L₁.PrincipallyIsotopic L₃ :=
  let ⟨φ, hφ⟩ := h₁₂; let ⟨ψ, hψ⟩ := h₂₃; ⟨φ.trans ψ, hφ.trans hψ⟩

/-- Principal isotopy refines general isotopy. -/
theorem PrincipallyIsotopic.isotopic {α : Type*} {L₁ L₂ : LatinSquare α}
    (h : L₁.PrincipallyIsotopic L₂) : L₁.Isotopic L₂ :=
  let ⟨φ, _⟩ := h; ⟨φ⟩

/-- Principal isotopy is an equivalence relation on `LatinSquare α`. -/
theorem principallyIsotopic_equivalence (α : Type*) :
    Equivalence (PrincipallyIsotopic (α := α)) :=
  ⟨PrincipallyIsotopic.refl, PrincipallyIsotopic.symm, PrincipallyIsotopic.trans⟩

/-- The principal isotope `(r, c) ↦ L (π r) (τ c)` of `L` obtained by permuting rows by `π` and
columns by `τ` while keeping symbols fixed. -/
def principalIsotope {α : Type*} (L : LatinSquare α) (π τ : Equiv.Perm α) : LatinSquare α :=
  L.isotopicMap π⁻¹ τ⁻¹ (Equiv.refl α)

lemma principalIsotope_def {α : Type*} (L : LatinSquare α) (π τ : Equiv.Perm α) :
    L.principalIsotope π τ = L.isotopicMap π⁻¹ τ⁻¹ (Equiv.refl α) := rfl

@[simp, grind =] lemma principalIsotope_apply {α : Type*} (L : LatinSquare α)
    (π τ : Equiv.Perm α) (r c : α) : (L.principalIsotope π τ) r c = L (π r) (τ c) := rfl

/-- Every Latin square `L` is principally isotopic to `L.principalIsotope π τ`. -/
theorem principallyIsotopic_principalIsotope {α : Type*} (L : LatinSquare α)
    (π τ : Equiv.Perm α) : L.PrincipallyIsotopic (L.principalIsotope π τ) :=
  ⟨L.isotopismIsotopicMap π⁻¹ τ⁻¹ (Equiv.refl α), rfl⟩

/-- `L₁` and `L₂` are principally isotopic iff `L₂ = L₁.principalIsotope π τ` for some `π, τ`. -/
theorem principallyIsotopic_iff_exists_principalIsotope {α : Type*} {L₁ L₂ : LatinSquare α} :
    L₁.PrincipallyIsotopic L₂ ↔ ∃ π τ : Equiv.Perm α, L₂ = L₁.principalIsotope π τ := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ.rowEquiv.symm, φ.colEquiv.symm, ext fun r c ↦ ?_⟩,
    fun ⟨π, τ, h⟩ ↦ h ▸ L₁.principallyIsotopic_principalIsotope π τ⟩
  have hm := φ.map_apply (φ.rowEquiv.symm r) (φ.colEquiv.symm c)
  rw [hφ] at hm; simpa using hm.symm

/-- Applying trivial row and column permutations leaves `L` unchanged. -/
@[simp] theorem principalIsotope_one_one {α : Type*} (L : LatinSquare α) :
    L.principalIsotope 1 1 = L :=
  ext fun _ _ ↦ rfl

/-- Iterated principal isotopes compose via `(π₁ * π₂, τ₁ * τ₂)`. -/
theorem principalIsotope_comp {α : Type*} (L : LatinSquare α) (π₁ τ₁ π₂ τ₂ : Equiv.Perm α) :
    (L.principalIsotope π₁ τ₁).principalIsotope π₂ τ₂ =
      L.principalIsotope (π₁ * π₂) (τ₁ * τ₂) :=
  ext fun _ _ ↦ rfl

end PrincipalIsotopism

end LatinSquare

/-! ### Column--symbol coordinate swap on partial Latin squares -/

section PartialSwapColSym

/-- Column--symbol coordinate swap $P^{(1\,2)}$ of a partial array `P : α → α → Option α` on a
finite carrier `α`, sending `(r, s)` to `some c` when `P r c = some s` (unique when `P` is a
partial Latin square) and to `none` otherwise. -/
noncomputable def partialSwapColSym {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → α → Option α) (r s : α) : Option α :=
  if h : ∃ c, P r c = some s then some h.choose else none

lemma partialSwapColSym_def {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → α → Option α) (r s : α) :
    partialSwapColSym P r s = if h : ∃ c, P r c = some s then some h.choose else none := rfl

@[simp, grind =] lemma partialSwapColSym_eq_none_iff {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → α → Option α) (r s : α) :
    partialSwapColSym P r s = none ↔ ∀ c, P r c ≠ some s := by
  rw [partialSwapColSym_def]; split_ifs with h
  · exact ⟨fun hn ↦ (nomatch hn), fun hall ↦ (hall h.choose h.choose_spec).elim⟩
  · exact ⟨fun _ c hc ↦ h ⟨c, hc⟩, fun _ ↦ rfl⟩

/-- Swapping column and symbol coordinates of the empty partial array returns the empty array. -/
@[simp] theorem partialSwapColSym_none {α : Type*} [Fintype α] [DecidableEq α] :
    partialSwapColSym (fun _ _ : α ↦ none) = fun _ _ ↦ none :=
  funext fun r ↦ funext fun s ↦ (partialSwapColSym_eq_none_iff _ r s).mpr fun _ h ↦ nomatch h

/-- For a partial Latin square `P`, `partialSwapColSym P r s = some c` iff `P r c = some s`. -/
theorem IsPartialLatinSquare.partialSwapColSym_eq_some_iff {α : Type*} [Fintype α] [DecidableEq α]
    {P : α → α → Option α} (hP : IsPartialLatinSquare P) {r s c : α} :
    partialSwapColSym P r s = some c ↔ P r c = some s := by
  rw [partialSwapColSym_def]; split_ifs with h
  · exact Option.some_inj.trans
      ⟨fun hc ↦ hc ▸ h.choose_spec, fun hrc ↦ hP.1 r h.choose c s h.choose_spec hrc⟩
  · exact ⟨fun hs ↦ (nomatch hs), fun hrc ↦ (h ⟨c, hrc⟩).elim⟩

/-- Exchanging column and symbol coordinates preserves `IsPartialLatinSquare`. -/
theorem IsPartialLatinSquare.partialSwapColSym {α : Type*} [Fintype α] [DecidableEq α]
    {P : α → α → Option α} (hP : IsPartialLatinSquare P) :
    IsPartialLatinSquare (partialSwapColSym P) :=
  ⟨fun _ _ _ _ h₁ h₂ ↦ Option.some.inj
    ((hP.partialSwapColSym_eq_some_iff.mp h₁).symm.trans (hP.partialSwapColSym_eq_some_iff.mp h₂)),
   fun s r₁ r₂ c h₁ h₂ ↦
    hP.2 c r₁ r₂ s (hP.partialSwapColSym_eq_some_iff.mp h₁)
      (hP.partialSwapColSym_eq_some_iff.mp h₂)⟩

/-- `partialSwapColSym` is an involution on partial Latin squares. -/
theorem IsPartialLatinSquare.partialSwapColSym_partialSwapColSym {α : Type*} [Fintype α]
    [DecidableEq α] {P : α → α → Option α} (hP : IsPartialLatinSquare P) :
    _root_.partialSwapColSym (_root_.partialSwapColSym P) = P :=
  funext fun _ ↦ funext fun _ ↦ Option.ext fun _ ↦
    hP.partialSwapColSym.partialSwapColSym_eq_some_iff.trans hP.partialSwapColSym_eq_some_iff

/-- Coordinate-swap duality: a partial Latin square `P` is avoided by a principal isotope
`(r, c) ↦ L (π r) (τ c)` of `L` if and only if `partialSwapColSym P` is avoided by a
row-and-symbol isotope `(r, s) ↦ σ ((parastrophy (Equiv.swap 1 2) L) (π r) s)` of the
`(1 2)`-parastrophe of `L`. -/
theorem IsPartialLatinSquare.exists_principalIsotope_avoidsPartial_iff {α : Type*} [Fintype α]
    [DecidableEq α] {P : α → α → Option α} (hP : IsPartialLatinSquare P) (L : LatinSquare α) :
    (∃ π τ : Equiv.Perm α, (L.principalIsotope π τ).AvoidsPartial P) ↔
      ∃ π σ : Equiv.Perm α, ∀ r s c,
        _root_.partialSwapColSym P r s = some c →
          σ ((LatinSquare.parastrophy (Equiv.swap 1 2) L) (π r) s) ≠ c := by
  have hcell : ∀ (π σ : Equiv.Perm α) (r c s : α),
      σ ((LatinSquare.parastrophy (Equiv.swap 1 2) L) (π r) s) = c ↔
        (L.principalIsotope π σ⁻¹) r c = s := fun π σ r c s ↦ by
    rw [LatinSquare.parastrophy_swap_one_two_apply, LatinSquare.principalIsotope_apply,
      ← σ.eq_symm_apply, ← Equiv.Perm.inv_def, L.ldiv_eq_iff]
  refine ⟨fun ⟨π, τ, hAv⟩ ↦ ⟨π, τ⁻¹, fun r s c hswap heq ↦ ?_⟩,
    fun ⟨π, σ, hAv⟩ ↦ ⟨π, σ⁻¹, fun r c s hp heq ↦ ?_⟩⟩
  · rw [hcell, inv_inv] at heq
    exact hAv r c s (hP.partialSwapColSym_eq_some_iff.mp hswap) heq
  · exact hAv r s c (hP.partialSwapColSym_eq_some_iff.mpr hp) ((hcell π σ r c s).mpr heq)

end PartialSwapColSym

/-! ### Derangement self-avoidance and small orders `n ≤ 3` -/

namespace LatinSquare

section SelfAvoidanceAndSmallOrders

/-- Permuting the rows of any Latin square `L` by a derangement `π` (`∀ r, π r ≠ r`) produces a
principal isotope `(L.principalIsotope π 1)` that avoids `L`. -/
theorem avoids_principalIsotope_of_forall_ne {α : Type*} (L : LatinSquare α) {π : Equiv.Perm α}
    (hπ : ∀ r, π r ≠ r) : (L.principalIsotope π 1).Avoids L :=
  fun r c h ↦ hπ r (L.col_injective c h)

/-- For `1 < n`, rotating the rows of `L : LatinSquare (Fin n)` by `finRotate n` produces a
principal isotope avoiding `L`. -/
theorem avoids_principalIsotope_finRotate {n : ℕ} (hn : 1 < n) (L : LatinSquare (Fin n)) :
    (L.principalIsotope (finRotate n) 1).Avoids L :=
  L.avoids_principalIsotope_of_forall_ne fun r ↦
    Equiv.Perm.mem_support.mp <| by rw [support_finRotate_of_le hn]; exact Finset.mem_univ r

/-- For `1 < n` and any `L : LatinSquare (Fin n)`, there exists a cyclic permutation
`π : Equiv.Perm (Fin n)` such that `(L.principalIsotope π 1)` avoids `L`. -/
theorem exists_isCycle_avoids_principalIsotope {n : ℕ} (hn : 1 < n) (L : LatinSquare (Fin n)) :
    ∃ π : Equiv.Perm (Fin n), π.IsCycle ∧ (L.principalIsotope π 1).Avoids L :=
  ⟨finRotate n, isCycle_finRotate_of_le hn, avoids_principalIsotope_finRotate hn L⟩

private lemma perm_conj_pow_apply {α β : Type*} (e : α ≃ β) (f : Equiv.Perm β) :
    ∀ (k : ℕ) (x : β), ((e.trans (f.trans e.symm)) ^ k) (e.symm x) = e.symm ((f ^ k) x)
  | 0, x => rfl
  | k + 1, x => by
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      perm_conj_pow_apply e f k x]
    simp

/-- On any finite carrier `α` with `1 < Fintype.card α`, every `L : LatinSquare α` admits a cyclic
row permutation `π : Equiv.Perm α` such that `(L.principalIsotope π 1)` avoids `L`. -/
theorem exists_isCycle_avoids_principalIsotope_of_one_lt_card {α : Type*} [Fintype α]
    (hcard : 1 < Fintype.card α) (L : LatinSquare α) :
    ∃ π : Equiv.Perm α, π.IsCycle ∧ (L.principalIsotope π 1).Avoids L := by
  let e := Fintype.equivFin α
  let f := finRotate (Fintype.card α)
  let π : Equiv.Perm α := e.trans (f.trans e.symm)
  have hne : ∀ r : α, π r ≠ r := fun r h ↦ by
    have hf : f (e r) = e r := e.symm.injective (by simpa [π] using h)
    exact Equiv.Perm.mem_support.mp
      (by rw [support_finRotate_of_le hcard]; exact Finset.mem_univ (e r)) hf
  obtain ⟨x₀, hx₀, _⟩ := isCycle_finRotate_of_le hcard
  refine ⟨π, ⟨e.symm x₀, hne (e.symm x₀), fun y hy ↦ ?_⟩,
    L.avoids_principalIsotope_of_forall_ne hne⟩
  have hy' : f (e y) ≠ e y := fun hfy ↦ hy (by simp [π, hfy])
  obtain ⟨k, hk⟩ := (isCycle_finRotate_of_le hcard).exists_pow_eq hx₀ hy'
  exact ⟨k, by rw [zpow_natCast, perm_conj_pow_apply e f k x₀, hk, e.symm_apply_apply]⟩

/-- If `1 < n` and `L, L' : LatinSquare (Fin n)` are principally isotopic, then some principal
isotope of `L'` avoids `L`. -/
theorem PrincipallyIsotopic.exists_principalIsotope_avoids {n : ℕ} (hn : 1 < n)
    {L L' : LatinSquare (Fin n)} (h : L.PrincipallyIsotopic L') :
    ∃ π τ : Equiv.Perm (Fin n), (L'.principalIsotope π τ).Avoids L := by
  obtain ⟨π₀, τ₀, rfl⟩ := principallyIsotopic_iff_exists_principalIsotope.mp h.symm
  exact ⟨π₀ * finRotate n, τ₀,
    by rw [← mul_one τ₀, ← principalIsotope_comp]; exact avoids_principalIsotope_finRotate hn _⟩

/-- On any finite carrier `α` with `1 < Fintype.card α`, if `L` and `L'` are principally isotopic,
then some principal isotope of `L'` avoids `L`. -/
theorem PrincipallyIsotopic.exists_principalIsotope_avoids_of_one_lt_card {α : Type*} [Fintype α]
    (hcard : 1 < Fintype.card α) {L L' : LatinSquare α} (h : L.PrincipallyIsotopic L') :
    ∃ π τ : Equiv.Perm α, (L'.principalIsotope π τ).Avoids L := by
  obtain ⟨π₀, τ₀, rfl⟩ := principallyIsotopic_iff_exists_principalIsotope.mp h.symm
  obtain ⟨π, _, hAv⟩ := exists_isCycle_avoids_principalIsotope_of_one_lt_card hcard
    (L'.principalIsotope π₀ τ₀)
  exact ⟨π₀ * π, τ₀, by rwa [← mul_one τ₀, ← principalIsotope_comp]⟩

private lemma finTwo_eq_of_ne {x a b : Fin 2} (hab : a ≠ b) (hxa : x ≠ a) : x = b :=
  Fin.ext <| by
    have := x.2; have := a.2; have := b.2
    have : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
    have : x.1 ≠ a.1 := fun h ↦ hxa (Fin.ext h)
    omega

private lemma finThree_eq_of_ne {x a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : x ≠ a) (hxb : x ≠ b) : x = c :=
  Fin.ext <| by
    have := x.2; have := a.2; have := b.2; have := c.2
    have : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
    have : a.1 ≠ c.1 := fun h ↦ hac (Fin.ext h)
    have : b.1 ≠ c.1 := fun h ↦ hbc (Fin.ext h)
    have : x.1 ≠ a.1 := fun h ↦ hxa (Fin.ext h)
    have : x.1 ≠ b.1 := fun h ↦ hxb (Fin.ext h)
    omega

/-- Every Latin square on `Fin 3` reduced at `0` equals `LatinSquare.add (Fin 3)`. -/
theorem eq_add_of_isReducedAt_zero_finThree {L : LatinSquare (Fin 3)} (hL : L.IsReducedAt 0) :
    L = LatinSquare.add (Fin 3) := by
  have h0 : ∀ j : Fin 3, L 0 j = j := hL.1
  have hc0 : ∀ i : Fin 3, L i 0 = i := hL.2
  have h11_ne1 : L 1 1 ≠ 1 := fun h ↦
    absurd (L.row_injective 1 (h.trans (hc0 1).symm)) (by decide)
  have h11_ne0 : L 1 1 ≠ 0 := fun h ↦ by
    have h12 : L 1 2 = 2 := finThree_eq_of_ne (by decide) (by decide) (by decide)
      (fun h2 ↦ absurd (L.row_injective 1 (h2.trans h.symm)) (by decide))
      (fun h2 ↦ absurd (L.row_injective 1 (h2.trans (hc0 1).symm)) (by decide))
    exact absurd (L.col_injective 2 (h12.trans (h0 2).symm)) (by decide)
  have h11 : L 1 1 = 2 :=
    finThree_eq_of_ne (by decide) (by decide) (by decide) h11_ne0 h11_ne1
  have h12 : L 1 2 = 0 := finThree_eq_of_ne (by decide) (by decide) (by decide)
    (fun h ↦ absurd (L.row_injective 1 (h.trans (hc0 1).symm)) (by decide))
    (fun h ↦ absurd (L.row_injective 1 (h.trans h11.symm)) (by decide))
  have h21 : L 2 1 = 0 := finThree_eq_of_ne (by decide) (by decide) (by decide)
    (fun h ↦ absurd (L.col_injective 1 (h.trans (h0 1).symm)) (by decide))
    (fun h ↦ absurd (L.col_injective 1 (h.trans h11.symm)) (by decide))
  have h22 : L 2 2 = 1 := finThree_eq_of_ne (by decide) (by decide) (by decide)
    (fun h ↦ absurd (L.col_injective 2 (h.trans h12.symm)) (by decide))
    (fun h ↦ absurd (L.col_injective 2 (h.trans (h0 2).symm)) (by decide))
  refine ext fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ ?_
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 => exact h0 _
  | 1, 0 | 2, 0 => exact hc0 _
  | 1, 1 => exact h11
  | 1, 2 => exact h12
  | 2, 1 => exact h21
  | 2, 2 => exact h22
  | _ + 3, _ | _, _ + 3 => omega

private theorem principallyIsotopic_add_finTwo (L : LatinSquare (Fin 2)) :
    L.PrincipallyIsotopic (LatinSquare.add (Fin 2)) := by
  let M := L.principalIsotope 1 (L.rowEquiv 0).symm
  have h00 : M 0 0 = 0 := (L.rowEquiv 0).apply_symm_apply 0
  have h01 : M 0 1 = 1 := (L.rowEquiv 0).apply_symm_apply 1
  have h10 : M 1 0 = 1 := finTwo_eq_of_ne (by decide) fun h ↦
    absurd (M.col_injective 0 (h.trans h00.symm)) (by decide)
  have h11 : M 1 1 = 0 := finTwo_eq_of_ne (by decide) fun h ↦
    absurd (M.col_injective 1 (h.trans h01.symm)) (by decide)
  have hMeq : M = LatinSquare.add (Fin 2) := ext fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ by
    match i, j with
    | 0, 0 => exact h00
    | 0, 1 => exact h01
    | 1, 0 => exact h10
    | 1, 1 => exact h11
    | _ + 2, _ | _, _ + 2 => omega
  exact hMeq ▸ L.principallyIsotopic_principalIsotope _ _

private theorem principallyIsotopic_add_finThree (L : LatinSquare (Fin 3)) :
    L.PrincipallyIsotopic (LatinSquare.add (Fin 3)) := by
  let M₁ := L.principalIsotope 1 (L.rowEquiv 0).symm
  have hLM₁ : L.PrincipallyIsotopic M₁ := L.principallyIsotopic_principalIsotope _ _
  have hM₁_row0 : ∀ j : Fin 3, M₁ 0 j = j := fun j ↦ (L.rowEquiv 0).apply_symm_apply j
  have h10_ne0 : M₁ 1 0 ≠ 0 := fun h ↦
    absurd (M₁.col_injective 0 (h.trans (hM₁_row0 0).symm)) (by decide)
  have h20_ne0 : M₁ 2 0 ≠ 0 := fun h ↦
    absurd (M₁.col_injective 0 (h.trans (hM₁_row0 0).symm)) (by decide)
  by_cases h10 : M₁ 1 0 = 1
  · have h20 : M₁ 2 0 = 2 := finThree_eq_of_ne (by decide) (by decide) (by decide) h20_ne0 fun h ↦
      absurd (M₁.col_injective 0 (h.trans h10.symm)) (by decide)
    have hred : M₁.IsReducedAt 0 := ⟨hM₁_row0, fun ⟨i, hi⟩ ↦ by
      match i with | 0 => exact hM₁_row0 0 | 1 => exact h10 | 2 => exact h20 | _ + 3 => omega⟩
    exact eq_add_of_isReducedAt_zero_finThree hred ▸ hLM₁
  · have h10_eq2 : M₁ 1 0 = 2 :=
      finThree_eq_of_ne (by decide) (by decide) (by decide) h10_ne0 h10
    have h20_eq1 : M₁ 2 0 = 1 :=
      finThree_eq_of_ne (by decide) (by decide) (by decide) h20_ne0 fun h ↦
        absurd (M₁.col_injective 0 (h.trans h10_eq2.symm)) (by decide)
    let M₂ := M₁.principalIsotope (Equiv.swap 1 2) 1
    have hswap0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
    have hred : M₂.IsReducedAt 0 := ⟨fun j ↦ by
        change M₁ ((Equiv.swap (1 : Fin 3) 2) 0) j = j; rw [hswap0, hM₁_row0],
      fun ⟨i, hi⟩ ↦ by
        match i with
        | 0 => change M₁ ((Equiv.swap (1 : Fin 3) 2) 0) 0 = 0; rw [hswap0, hM₁_row0]
        | 1 => change M₁ ((Equiv.swap (1 : Fin 3) 2) 1) 0 = 1; simpa using h20_eq1
        | 2 => change M₁ ((Equiv.swap (1 : Fin 3) 2) 2) 0 = 2; simpa using h10_eq2
        | _ + 3 => omega⟩
    exact eq_add_of_isReducedAt_zero_finThree hred ▸
      hLM₁.trans (M₁.principallyIsotopic_principalIsotope _ _)

/-- For every `n ≤ 3`, all Latin squares on `Fin n` belong to a single principal isotopy class. -/
theorem principallyIsotopic_of_le_three {n : ℕ} (hn : n ≤ 3) (L₁ L₂ : LatinSquare (Fin n)) :
    L₁.PrincipallyIsotopic L₂ := by
  match n with
  | 0 => exact (ext fun i ↦ i.elim0 : L₁ = L₂) ▸ PrincipallyIsotopic.refl L₁
  | 1 => exact (ext fun _ _ ↦ Subsingleton.elim _ _ : L₁ = L₂) ▸ PrincipallyIsotopic.refl L₁
  | 2 => exact (principallyIsotopic_add_finTwo L₁).trans (principallyIsotopic_add_finTwo L₂).symm
  | 3 =>
    exact (principallyIsotopic_add_finThree L₁).trans (principallyIsotopic_add_finThree L₂).symm
  | _ + 4 => omega

/-- For `1 < n ≤ 3` and any two Latin squares `L, L'` on `Fin n`, there exists a principal isotope
of `L'` that avoids `L`. -/
theorem exists_principalIsotope_avoids_of_le_three {n : ℕ} (h1 : 1 < n) (h3 : n ≤ 3)
    (L L' : LatinSquare (Fin n)) :
    ∃ π τ : Equiv.Perm (Fin n), (L'.principalIsotope π τ).Avoids L :=
  (principallyIsotopic_of_le_three h3 L L').exists_principalIsotope_avoids h1

end SelfAvoidanceAndSmallOrders

end LatinSquare

/-! ### Bundled Latin cubes and layer avoidance -/

/-- A bundled Latin cube on a carrier `α`: a ternary table `α → α → α → α` whose axis-parallel
lines in all three coordinate directions are bijections on `α`. -/
structure LatinCube (α : Type*) where
  /-- The underlying ternary table `α → α → α → α`. -/
  toFun : α → α → α → α
  /-- Every first-coordinate line `i ↦ toFun i j k` is bijective. -/
  line₁_bijective : ∀ j k : α, Function.Bijective (fun i ↦ toFun i j k)
  /-- Every second-coordinate line `j ↦ toFun i j k` is bijective. -/
  line₂_bijective : ∀ i k : α, Function.Bijective (fun j ↦ toFun i j k)
  /-- Every third-coordinate line `k ↦ toFun i j k` is bijective. -/
  line₃_bijective : ∀ i j : α, Function.Bijective (fun k ↦ toFun i j k)

namespace LatinCube

section Basic

variable {α : Type*}

/-- Coercion of a `LatinCube α` to its underlying ternary function `α → α → α → α`. -/
instance instCoeFun : CoeFun (LatinCube α) (fun _ ↦ α → α → α → α) := ⟨LatinCube.toFun⟩

@[ext] lemma ext {C₁ C₂ : LatinCube α} (h : ∀ i j k, C₁ i j k = C₂ i j k) : C₁ = C₂ := by
  cases C₁; cases C₂; congr; ext i j k; exact h i j k

@[simp] lemma mk_apply (f : α → α → α → α)
    (h₁ : ∀ j k, Function.Bijective (fun i ↦ f i j k))
    (h₂ : ∀ i k, Function.Bijective (fun j ↦ f i j k))
    (h₃ : ∀ i j, Function.Bijective (fun k ↦ f i j k)) (i j k : α) :
    (⟨f, h₁, h₂, h₃⟩ : LatinCube α) i j k = f i j k := rfl

/-- Horizontal slice (`k`-th layer) of a `LatinCube α` packaged as a `LatinSquare α`. -/
def layer (C : LatinCube α) (k : α) : LatinSquare α where
  toFun i j := C i j k
  row_bijective i := C.line₂_bijective i k
  col_bijective j := C.line₁_bijective j k

lemma layer_def (C : LatinCube α) (k : α) :
    C.layer k = ⟨fun i j ↦ C i j k, fun i ↦ C.line₂_bijective i k,
      fun j ↦ C.line₁_bijective j k⟩ := rfl

@[simp, grind =] lemma layer_apply (C : LatinCube α) (k i j : α) : C.layer k i j = C i j k := rfl

/-- Distinct horizontal layers `C.layer k₁` and `C.layer k₂` (`k₁ ≠ k₂`) avoid one another. -/
theorem avoids_layer_of_ne (C : LatinCube α) {k₁ k₂ : α} (hne : k₁ ≠ k₂) :
    (C.layer k₁).Avoids (C.layer k₂) :=
  fun i j h ↦ hne ((C.line₃_bijective i j).injective h)

/-- Assemble a `LatinCube α` on a finite carrier `α` from a family `L : α → LatinSquare α` of
pairwise avoiding Latin square layers. -/
def ofLayers [Finite α] (L : α → LatinSquare α)
    (hAvoid : Pairwise fun k₁ k₂ ↦ (L k₁).Avoids (L k₂)) : LatinCube α where
  toFun i j k := L k i j
  line₁_bijective j k := (L k).col_bijective j
  line₂_bijective i k := (L k).row_bijective i
  line₃_bijective i j := Finite.injective_iff_bijective.mp fun k₁ k₂ heq ↦ by
    by_contra hne; exact hAvoid hne i j heq

lemma ofLayers_def [Finite α] (L : α → LatinSquare α)
    (hAvoid : Pairwise fun k₁ k₂ ↦ (L k₁).Avoids (L k₂)) :
    ofLayers L hAvoid =
      ⟨fun i j k ↦ L k i j, fun j k ↦ (L k).col_bijective j, fun i k ↦ (L k).row_bijective i,
        (ofLayers L hAvoid).line₃_bijective⟩ := rfl

@[simp, grind =] lemma ofLayers_apply [Finite α] (L : α → LatinSquare α)
    (hAvoid : Pairwise fun k₁ k₂ ↦ (L k₁).Avoids (L k₂)) (i j k : α) :
    ofLayers L hAvoid i j k = L k i j := rfl

@[simp] lemma layer_ofLayers [Finite α] (L : α → LatinSquare α)
    (hAvoid : Pairwise fun k₁ k₂ ↦ (L k₁).Avoids (L k₂)) (k : α) :
    (ofLayers L hAvoid).layer k = L k := rfl

end Basic

section AddGroup

/-- Ternary addition table `(x, y, z) ↦ x + y + z` of an additive group `A` as a `LatinCube A`. -/
def add (A : Type*) [AddGroup A] : LatinCube A where
  toFun x y z := x + y + z
  line₁_bijective y z := by simpa [add_assoc] using (Equiv.addRight (y + z)).bijective
  line₂_bijective x z := (Equiv.addRight z).bijective.comp (Equiv.addLeft x).bijective
  line₃_bijective x y := (Equiv.addLeft (x + y)).bijective

lemma add_def (A : Type*) [AddGroup A] :
    LatinCube.add A =
      ⟨fun x y z ↦ x + y + z, (LatinCube.add A).line₁_bijective,
        (LatinCube.add A).line₂_bijective, (LatinCube.add A).line₃_bijective⟩ := rfl

@[simp, grind =] lemma add_apply {A : Type*} [AddGroup A] (x y z : A) :
    LatinCube.add A x y z = x + y + z := rfl

/-- Canonical `Inhabited` instance on `LatinCube A` for any additive group `A`. -/
instance instInhabitedAdd {A : Type*} [AddGroup A] : Inhabited (LatinCube A) :=
  ⟨LatinCube.add A⟩

/-- Concrete non-vacuity benchmark on `ZMod 3`: layers `0` and `1` of `LatinCube.add (ZMod 3)`
avoid one another. -/
theorem avoids_layer_zero_one_add_zmodThree :
    ((LatinCube.add (ZMod 3)).layer 0).Avoids ((LatinCube.add (ZMod 3)).layer 1) :=
  (LatinCube.add (ZMod 3)).avoids_layer_of_ne (by decide)

/-- `LatinCube (ZMod 3)` has at least two distinct elements. -/
instance instNontrivialZModThree : Nontrivial (LatinCube (ZMod 3)) := by
  refine ⟨⟨LatinCube.add (ZMod 3),
    ⟨fun x y z ↦ x + y + z + 1,
      fun y z ↦ (Equiv.addRight (1 : ZMod 3)).bijective.comp
        ((LatinCube.add (ZMod 3)).line₁_bijective y z),
      fun x z ↦ (Equiv.addRight (1 : ZMod 3)).bijective.comp
        ((LatinCube.add (ZMod 3)).line₂_bijective x z),
      fun x y ↦ (Equiv.addRight (1 : ZMod 3)).bijective.comp
        ((LatinCube.add (ZMod 3)).line₃_bijective x y)⟩, fun h ↦ ?_⟩⟩
  have h0 := congrFun (congrFun (congrFun (congrArg LatinCube.toFun h) 0) 0) 0
  revert h0; decide

end AddGroup

end LatinCube

/-! ### Sparsity predicates and Cambie--Wanless isotope-avoidance conjectures -/

section SparsityAndConjectures

/-- Number $m_{\mathrm{row}}(A; r, s)$ of columns `c : α` in row `r` with `s ∈ A r c`. -/
def arrayRowSymCount {α : Type*} [Fintype α] [DecidableEq α]
    (A : α → α → Finset α) (r s : α) : ℕ :=
  (Finset.univ.filter (fun c ↦ s ∈ A r c)).card

lemma arrayRowSymCount_def {α : Type*} [Fintype α] [DecidableEq α]
    (A : α → α → Finset α) (r s : α) :
    arrayRowSymCount A r s = (Finset.univ.filter (fun c ↦ s ∈ A r c)).card := rfl

@[simp] theorem arrayRowSymCount_empty {α : Type*} [Fintype α] [DecidableEq α] (r s : α) :
    arrayRowSymCount (fun _ _ : α ↦ (∅ : Finset α)) r s = 0 := by
  simp [arrayRowSymCount_def]

/-- `arrayRowSymCount A r s` is bounded above by `Fintype.card α`. -/
theorem arrayRowSymCount_le_card {α : Type*} [Fintype α] [DecidableEq α]
    (A : α → α → Finset α) (r s : α) : arrayRowSymCount A r s ≤ Fintype.card α :=
  Finset.card_le_univ _

/-- Number $m_{\mathrm{col}}(A; c, s)$ of rows `r : α` in column `c` with `s ∈ A r c`. -/
def arrayColSymCount {α : Type*} [Fintype α] [DecidableEq α]
    (A : α → α → Finset α) (c s : α) : ℕ :=
  (Finset.univ.filter (fun r ↦ s ∈ A r c)).card

lemma arrayColSymCount_def {α : Type*} [Fintype α] [DecidableEq α]
    (A : α → α → Finset α) (c s : α) :
    arrayColSymCount A c s = (Finset.univ.filter (fun r ↦ s ∈ A r c)).card := rfl

@[simp] theorem arrayColSymCount_empty {α : Type*} [Fintype α] [DecidableEq α] (c s : α) :
    arrayColSymCount (fun _ _ : α ↦ (∅ : Finset α)) c s = 0 := by
  simp [arrayColSymCount_def]

/-- `arrayColSymCount A c s` is bounded above by `Fintype.card α`. -/
theorem arrayColSymCount_le_card {α : Type*} [Fintype α] [DecidableEq α]
    (A : α → α → Finset α) (c s : α) : arrayColSymCount A c s ≤ Fintype.card α :=
  Finset.card_le_univ _

/-- A partial array `P : α → α → Option α` on a finite carrier `α` is `αc`-sparse when `P` is a
partial Latin square and every row, column, and symbol fill count is at most
`αc * Fintype.card α`. -/
def IsSparsePartialLatinSquare {α : Type*} [Fintype α] [DecidableEq α]
    (αc : ℝ) (P : α → α → Option α) : Prop :=
  IsPartialLatinSquare P ∧
    (∀ r, (rowFilledCount P r : ℝ) ≤ αc * Fintype.card α) ∧
    (∀ c, (colFilledCount P c : ℝ) ≤ αc * Fintype.card α) ∧
    ∀ s, (symFilledCount P s : ℝ) ≤ αc * Fintype.card α

lemma isSparsePartialLatinSquare_def {α : Type*} [Fintype α] [DecidableEq α]
    (αc : ℝ) (P : α → α → Option α) :
    IsSparsePartialLatinSquare αc P =
      (IsPartialLatinSquare P ∧
        (∀ r, (rowFilledCount P r : ℝ) ≤ αc * Fintype.card α) ∧
        (∀ c, (colFilledCount P c : ℝ) ≤ αc * Fintype.card α) ∧
        ∀ s, (symFilledCount P s : ℝ) ≤ αc * Fintype.card α) := rfl

@[simp, grind =] lemma isSparsePartialLatinSquare_iff {α : Type*} [Fintype α] [DecidableEq α]
    {αc : ℝ} {P : α → α → Option α} :
    IsSparsePartialLatinSquare αc P ↔
      IsPartialLatinSquare P ∧
        (∀ r, (rowFilledCount P r : ℝ) ≤ αc * Fintype.card α) ∧
        (∀ c, (colFilledCount P c : ℝ) ≤ αc * Fintype.card α) ∧
        ∀ s, (symFilledCount P s : ℝ) ≤ αc * Fintype.card α := Iff.rfl

/-- For `0 ≤ αc`, the empty partial array is `αc`-sparse. -/
theorem isSparsePartialLatinSquare_none_of_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    {αc : ℝ} (hα : 0 ≤ αc) : IsSparsePartialLatinSquare αc (fun _ _ : α ↦ none) := by
  have h0 : (0 : ℝ) ≤ αc * Fintype.card α := mul_nonneg hα (Nat.cast_nonneg _)
  refine ⟨isPartialLatinSquare_none, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
    simpa [rowFilledCount_def, filledColsInRow_def, colFilledCount_def, filledRowsInCol_def,
      symFilledCount_def] using h0

/-- A forbidden-symbol list array `A : α → α → Finset α` on a finite carrier `α` is `βc`-sparse
when every cell list, row-symbol multiplicity, and column-symbol multiplicity has size at most
`βc * Fintype.card α`. -/
def IsSparseForbiddenArray {α : Type*} [Fintype α] [DecidableEq α]
    (βc : ℝ) (A : α → α → Finset α) : Prop :=
  (∀ r c, ((A r c).card : ℝ) ≤ βc * Fintype.card α) ∧
    (∀ r s, (arrayRowSymCount A r s : ℝ) ≤ βc * Fintype.card α) ∧
    ∀ c s, (arrayColSymCount A c s : ℝ) ≤ βc * Fintype.card α

lemma isSparseForbiddenArray_def {α : Type*} [Fintype α] [DecidableEq α]
    (βc : ℝ) (A : α → α → Finset α) :
    IsSparseForbiddenArray βc A =
      ((∀ r c, ((A r c).card : ℝ) ≤ βc * Fintype.card α) ∧
        (∀ r s, (arrayRowSymCount A r s : ℝ) ≤ βc * Fintype.card α) ∧
        ∀ c s, (arrayColSymCount A c s : ℝ) ≤ βc * Fintype.card α) := rfl

@[simp, grind =] lemma isSparseForbiddenArray_iff {α : Type*} [Fintype α] [DecidableEq α]
    {βc : ℝ} {A : α → α → Finset α} :
    IsSparseForbiddenArray βc A ↔
      (∀ r c, ((A r c).card : ℝ) ≤ βc * Fintype.card α) ∧
        (∀ r s, (arrayRowSymCount A r s : ℝ) ≤ βc * Fintype.card α) ∧
        ∀ c s, (arrayColSymCount A c s : ℝ) ≤ βc * Fintype.card α := Iff.rfl

/-- For `0 ≤ βc`, the everywhere-empty forbidden array is `βc`-sparse. -/
theorem isSparseForbiddenArray_empty_of_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    {βc : ℝ} (hβ : 0 ≤ βc) : IsSparseForbiddenArray βc (fun _ _ : α ↦ ∅) := by
  have h0 : (0 : ℝ) ≤ βc * Fintype.card α := mul_nonneg hβ (Nat.cast_nonneg _)
  exact ⟨fun _ _ ↦ by simpa using h0, fun _ _ ↦ by simpa using h0, fun _ _ ↦ by simpa using h0⟩

/-- A forbidden-symbol list array `A : α → α → Finset α` is `t`-bounded (`t : ℕ`) when every cell
list, row-symbol multiplicity, and column-symbol multiplicity has size at most `t`. -/
def IsBoundedForbiddenArray {α : Type*} [Fintype α] [DecidableEq α]
    (t : ℕ) (A : α → α → Finset α) : Prop :=
  (∀ r c, (A r c).card ≤ t) ∧
    (∀ r s, arrayRowSymCount A r s ≤ t) ∧
    ∀ c s, arrayColSymCount A c s ≤ t

lemma isBoundedForbiddenArray_def {α : Type*} [Fintype α] [DecidableEq α]
    (t : ℕ) (A : α → α → Finset α) :
    IsBoundedForbiddenArray t A =
      ((∀ r c, (A r c).card ≤ t) ∧
        (∀ r s, arrayRowSymCount A r s ≤ t) ∧
        ∀ c s, arrayColSymCount A c s ≤ t) := rfl

@[simp, grind =] lemma isBoundedForbiddenArray_iff {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℕ} {A : α → α → Finset α} :
    IsBoundedForbiddenArray t A ↔
      (∀ r c, (A r c).card ≤ t) ∧
        (∀ r s, arrayRowSymCount A r s ≤ t) ∧
        ∀ c s, arrayColSymCount A c s ≤ t := Iff.rfl

/-- Monotonicity of `IsBoundedForbiddenArray` in the bound `t`. -/
theorem IsBoundedForbiddenArray.mono {α : Type*} [Fintype α] [DecidableEq α]
    {t₁ t₂ : ℕ} {A : α → α → Finset α} (hA : IsBoundedForbiddenArray t₁ A) (hle : t₁ ≤ t₂) :
    IsBoundedForbiddenArray t₂ A :=
  ⟨fun r c ↦ (hA.1 r c).trans hle, fun r s ↦ (hA.2.1 r s).trans hle,
    fun c s ↦ (hA.2.2 c s).trans hle⟩

/-- Any `t`-bounded forbidden array with `(t : ℝ) ≤ βc * Fintype.card α` is `βc`-sparse. -/
theorem IsBoundedForbiddenArray.isSparseForbiddenArray {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℕ} {βc : ℝ} {A : α → α → Finset α} (hA : IsBoundedForbiddenArray t A)
    (ht : (t : ℝ) ≤ βc * Fintype.card α) : IsSparseForbiddenArray βc A :=
  ⟨fun r c ↦ (Nat.cast_le.mpr (hA.1 r c)).trans ht,
    fun r s ↦ (Nat.cast_le.mpr (hA.2.1 r s)).trans ht,
    fun c s ↦ (Nat.cast_le.mpr (hA.2.2 c s)).trans ht⟩

/-- The everywhere-empty forbidden array is `0`-bounded. -/
theorem isBoundedForbiddenArray_zero_empty {α : Type*} [Fintype α] [DecidableEq α] :
    IsBoundedForbiddenArray 0 (fun _ _ : α ↦ (∅ : Finset α)) := by
  simp [isBoundedForbiddenArray_iff]

/-- Viewing a partial Latin square `P` as `fun r c ↦ (P r c).toFinset` yields a `1`-bounded
forbidden array. -/
theorem IsPartialLatinSquare.isBoundedForbiddenArray_toFinset {α : Type*} [Fintype α]
    [DecidableEq α] {P : α → α → Option α} (hP : IsPartialLatinSquare P) :
    IsBoundedForbiddenArray 1 (fun r c ↦ (P r c).toFinset) := by
  refine ⟨fun r c ↦ by rcases hp : P r c with _ | s <;> simp [hp], fun r s ↦ ?_, fun c s ↦ ?_⟩
  · rw [arrayRowSymCount_def, Finset.card_le_one_iff]
    intro c₁ c₂ hc₁ hc₂
    simp only [Finset.mem_filter, Finset.mem_univ, Option.mem_toFinset, Option.mem_def,
      true_and] at hc₁ hc₂
    exact hP.1 r c₁ c₂ s hc₁ hc₂
  · rw [arrayColSymCount_def, Finset.card_le_one_iff]
    intro r₁ r₂ hr₁ hr₂
    simp only [Finset.mem_filter, Finset.mem_univ, Option.mem_toFinset, Option.mem_def,
      true_and] at hr₁ hr₂
    exact hP.2 c r₁ r₂ s hr₁ hr₂

/-- Collecting cellwise entries of an `ι`-indexed finite family `L : ι → LatinSquare α` yields a
`(Fintype.card ι)`-bounded forbidden array. -/
theorem isBoundedForbiddenArray_image_apply {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (L : ι → LatinSquare α) :
    IsBoundedForbiddenArray (Fintype.card ι)
      (fun r c ↦ Finset.univ.image (fun i : ι ↦ L i r c)) := by
  refine ⟨fun _ _ ↦ Finset.card_image_le.trans (by simp), fun r s ↦ ?_, fun c s ↦ ?_⟩
  · rw [arrayRowSymCount_def]
    have hsub : Finset.univ.filter (fun c ↦ s ∈ Finset.univ.image (fun i : ι ↦ L i r c)) ⊆
        Finset.univ.image (fun i : ι ↦ (L i).ldiv r s) := fun c hc ↦ by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hc).2 with ⟨i, _, hi⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (L i).ldiv_eq_iff.mpr hi⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  · rw [arrayColSymCount_def]
    have hsub : Finset.univ.filter (fun r ↦ s ∈ Finset.univ.image (fun i : ι ↦ L i r c)) ⊆
        Finset.univ.image (fun i : ι ↦ (L i).rdiv s c) := fun r hr ↦ by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hr).2 with ⟨i, _, hi⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (L i).rdiv_eq_iff.mpr hi⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- A partial array `P` and a forbidden-symbol array `A` are compatible when no filled cell of `P`
contains a symbol forbidden in the corresponding cell of `A`. -/
def IsCompatiblePartialArray {α : Type*} (P : α → α → Option α) (A : α → α → Finset α) : Prop :=
  ∀ r c s, P r c = some s → s ∉ A r c

lemma isCompatiblePartialArray_def {α : Type*} (P : α → α → Option α) (A : α → α → Finset α) :
    IsCompatiblePartialArray P A = (∀ r c s, P r c = some s → s ∉ A r c) := rfl

@[simp, grind =] lemma isCompatiblePartialArray_iff {α : Type*} {P : α → α → Option α}
    {A : α → α → Finset α} :
    IsCompatiblePartialArray P A ↔ ∀ r c s, P r c = some s → s ∉ A r c := Iff.rfl

/-- The empty partial array is compatible with every forbidden-symbol array. -/
theorem isCompatiblePartialArray_none {α : Type*} (A : α → α → Finset α) :
    IsCompatiblePartialArray (fun _ _ ↦ none) A :=
  fun _ _ _ h ↦ nomatch h

/-- Every partial array is compatible with the everywhere-empty forbidden-symbol array. -/
theorem isCompatiblePartialArray_empty {α : Type*} (P : α → α → Option α) :
    IsCompatiblePartialArray P (fun _ _ ↦ ∅) :=
  fun _ _ _ _ ↦ Finset.notMem_empty _

/-- **Cambie--Wanless principal isotope avoidance conjecture**
(Stijn Cambie and Ian M. Wanless, *Avoiding a partial Latin square with an isotope of a given
Latin square*, 2026, arXiv:2610.20008v1, Conjecture 4): for every integer `n > 1` and all Latin
squares `L, L'` of order `n`, there exists a principal isotope of `L'` that avoids `L`. -/
def CambieWanlessPrincipalIsotopeConjecture : Prop :=
  ∀ n : ℕ, 1 < n → ∀ L L' : LatinSquare (Fin n),
    ∃ π τ : Equiv.Perm (Fin n), (L'.principalIsotope π τ).Avoids L

lemma cambieWanlessPrincipalIsotopeConjecture_def :
    CambieWanlessPrincipalIsotopeConjecture =
      (∀ n : ℕ, 1 < n → ∀ L L' : LatinSquare (Fin n),
        ∃ π τ : Equiv.Perm (Fin n), (L'.principalIsotope π τ).Avoids L) := rfl

@[simp, grind =] lemma cambieWanlessPrincipalIsotopeConjecture_iff :
    CambieWanlessPrincipalIsotopeConjecture ↔
      ∀ n : ℕ, 1 < n → ∀ L L' : LatinSquare (Fin n),
        ∃ π τ : Equiv.Perm (Fin n), (L'.principalIsotope π τ).Avoids L := Iff.rfl

/-- **Cambie--Wanless bounded forbidden-list principal isotope conjecture**
(Stijn Cambie and Ian M. Wanless, *Avoiding a partial Latin square with an isotope of a given
Latin square*, 2026, arXiv:2610.20008v1, Conjecture 5): for every `t : ℕ`, there exists `N : ℕ`
such that for all `n ≥ N`, every Latin square `L` of order `n`, and every `t`-bounded forbidden
list array `A` of order `n`, some principal isotope of `L` avoids `A`. -/
def CambieWanlessSparseListIsotopeConjecture : Prop :=
  ∀ t : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (L : LatinSquare (Fin n)) (A : Fin n → Fin n → Finset (Fin n)),
      IsBoundedForbiddenArray t A →
      ∃ π τ : Equiv.Perm (Fin n), (L.principalIsotope π τ).AvoidsArray A

lemma cambieWanlessSparseListIsotopeConjecture_def :
    CambieWanlessSparseListIsotopeConjecture =
      (∀ t : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ (L : LatinSquare (Fin n)) (A : Fin n → Fin n → Finset (Fin n)),
          IsBoundedForbiddenArray t A →
          ∃ π τ : Equiv.Perm (Fin n), (L.principalIsotope π τ).AvoidsArray A) := rfl

@[simp, grind =] lemma cambieWanlessSparseListIsotopeConjecture_iff :
    CambieWanlessSparseListIsotopeConjecture ↔
      ∀ t : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ (L : LatinSquare (Fin n)) (A : Fin n → Fin n → Finset (Fin n)),
          IsBoundedForbiddenArray t A →
          ∃ π τ : Equiv.Perm (Fin n), (L.principalIsotope π τ).AvoidsArray A := Iff.rfl

/-- `CambieWanlessSparseListIsotopeConjecture` over `t : ℕ` is equivalent to its formulation over
arbitrary real constants `t : ℝ`. -/
theorem cambieWanlessSparseListIsotopeConjecture_iff_real :
    CambieWanlessSparseListIsotopeConjecture ↔
      ∀ t : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ (L : LatinSquare (Fin n)) (A : Fin n → Fin n → Finset (Fin n)),
          (∀ r c, ((A r c).card : ℝ) ≤ t) →
          (∀ r s, (arrayRowSymCount A r s : ℝ) ≤ t) →
          (∀ c s, (arrayColSymCount A c s : ℝ) ≤ t) →
          ∃ π τ : Equiv.Perm (Fin n), (L.principalIsotope π τ).AvoidsArray A := by
  refine ⟨fun h t ↦ ?_, fun h t ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h ⌈t⌉₊
    exact ⟨N, fun n hn L A hc hr hcol ↦ hN n hn L A
      ⟨fun r c ↦ Nat.cast_le.mp ((hc r c).trans (Nat.le_ceil t)),
       fun r s ↦ Nat.cast_le.mp ((hr r s).trans (Nat.le_ceil t)),
       fun c s ↦ Nat.cast_le.mp ((hcol c s).trans (Nat.le_ceil t))⟩⟩
  · obtain ⟨N, hN⟩ := h t
    exact ⟨N, fun n hn L A hA ↦ hN n hn L A
      (fun r c ↦ Nat.cast_le.mpr (hA.1 r c))
      (fun r s ↦ Nat.cast_le.mpr (hA.2.1 r s))
      (fun c s ↦ Nat.cast_le.mpr (hA.2.2 c s))⟩

/-- Conditional `(t + 1)`-layer cuboid stacking under `CambieWanlessSparseListIsotopeConjecture`:
for every `t : ℕ` and all sufficiently large `n`, given any `t + 1` prescribed Latin squares
`L : Fin (t + 1) → LatinSquare (Fin n)`, there exist pairwise avoiding Latin squares
`M : Fin (t + 1) → LatinSquare (Fin n)` with `M k` principally isotopic to `L k` for each `k`. -/
theorem CambieWanlessSparseListIsotopeConjecture.exists_layers_principallyIsotopic
    (h : CambieWanlessSparseListIsotopeConjecture) (t : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ L : Fin (t + 1) → LatinSquare (Fin n),
      ∃ M : Fin (t + 1) → LatinSquare (Fin n),
        (∀ k, (L k).PrincipallyIsotopic (M k)) ∧
        Pairwise fun i j ↦ (M i).Avoids (M j) := by
  induction t with
  | zero =>
    obtain ⟨N, hN⟩ := h 0
    refine ⟨N, fun n hn L ↦ ?_⟩
    obtain ⟨π, τ, _⟩ := hN n hn (L 0) (fun _ _ ↦ ∅) isBoundedForbiddenArray_zero_empty
    exact ⟨fun _ ↦ (L 0).principalIsotope π τ,
      fun k ↦ Fin.eq_zero k ▸ (L 0).principallyIsotopic_principalIsotope π τ,
      fun i j hij ↦ (hij ((Fin.eq_zero i).trans (Fin.eq_zero j).symm)).elim⟩
  | succ t ih =>
    obtain ⟨N₁, hN₁⟩ := ih
    obtain ⟨N₂, hN₂⟩ := h (t + 1)
    refine ⟨max N₁ N₂, fun n hn L ↦ ?_⟩
    obtain ⟨M', hIso', hPair'⟩ :=
      hN₁ n ((le_max_left N₁ N₂).trans hn) (fun i ↦ L i.castSucc)
    let A : Fin n → Fin n → Finset (Fin n) :=
      fun r c ↦ Finset.univ.image (fun i : Fin (t + 1) ↦ M' i r c)
    have hAbdd : IsBoundedForbiddenArray (t + 1) A := by
      simpa using isBoundedForbiddenArray_image_apply M'
    obtain ⟨π, τ, hAv⟩ :=
      hN₂ n ((le_max_right N₁ N₂).trans hn) (L (Fin.last (t + 1))) A hAbdd
    let Mlast := (L (Fin.last (t + 1))).principalIsotope π τ
    have hAvLast : ∀ i : Fin (t + 1), Mlast.Avoids (M' i) := fun i r c heq ↦
      hAv r c (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩)
    refine ⟨Fin.snoc M' Mlast, ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_)
      · simpa using (L (Fin.last (t + 1))).principallyIsotopic_principalIsotope π τ
      · simpa using hIso' i
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact (hij rfl).elim
        | cast j' => simpa using hAvLast j'
      | cast i' =>
        induction j using Fin.lastCases with
        | last => simpa using (hAvLast i').symm
        | cast j' =>
          have hij' : i' ≠ j' := fun heq ↦ hij (congrArg Fin.castSucc heq)
          simpa using hPair' hij'

end SparsityAndConjectures

/-! ### Base cases and sharpness obstructions for restricted completion -/

section BaseCasesAndObstructions

/-- Empty-support base case: on any nonempty finite carrier `α` with `αc * Fintype.card α < 1` and
`βc * Fintype.card α < 1`, every `αc`-sparse partial Latin square `P` and `βc`-sparse forbidden
array `A` admit a completion `L : LatinSquare α` avoiding `A`. -/
theorem exists_completion_avoidsArray_of_lt_one {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] {αc βc : ℝ} (hα : αc * Fintype.card α < 1) (hβ : βc * Fintype.card α < 1)
    {P : α → α → Option α} {A : α → α → Finset α}
    (hP : IsSparsePartialLatinSquare αc P) (hA : IsSparseForbiddenArray βc A) :
    ∃ L : LatinSquare α, PartialExtends P L ∧ L.AvoidsArray A := by
  have : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  refine ⟨(LatinSquare.add (Fin (Fintype.card α))).congr (Fintype.equivFin α).symm,
    fun r c s hp ↦ ?_, fun r c hm ↦ ?_⟩
  · have hc : 1 ≤ rowFilledCount P r :=
      Finset.one_le_card.mpr ⟨c, mem_filledColsInRow_iff.mpr (by simp [hp])⟩
    exact absurd ((Nat.one_le_cast.mpr hc).trans (hP.2.1 r)) (not_le_of_gt hα)
  · have hc : 1 ≤ (A r c).card := Finset.one_le_card.mpr ⟨_, hm⟩
    exact absurd ((Nat.one_le_cast.mpr hc).trans (hA.1 r c)) (not_le_of_gt hβ)

/-- Sharpness of symbol sparsity in restricted completion: if the upper bound on `symFilledCount`
is omitted from `IsSparsePartialLatinSquare`, then for **no** positive constants `αc, βc > 0` does
every row- and column-sparse partial Latin square `P` admit a completion avoiding `A`. -/
theorem not_exists_restricted_completion_without_symFilledCount :
    ¬ ∃ αc βc : ℝ, 0 < αc ∧ 0 < βc ∧
      ∀ (n : ℕ), 0 < n →
        ∀ (P : Fin n → Fin n → Option (Fin n)) (A : Fin n → Fin n → Finset (Fin n)),
          IsPartialLatinSquare P →
          (∀ r, (rowFilledCount P r : ℝ) ≤ αc * n) →
          (∀ c, (colFilledCount P c : ℝ) ≤ αc * n) →
          IsSparseForbiddenArray βc A →
          IsCompatiblePartialArray P A →
          ∃ L : LatinSquare (Fin n), PartialExtends P L ∧ L.AvoidsArray A := by
  rintro ⟨αc, βc, hα, hβ, H⟩
  let n : ℕ := max 2 ⌈1 / αc⌉₊
  have hn2 : 2 ≤ n := le_max_left 2 _
  have hn : 0 < n := by omega
  have h1le : (1 : ℝ) ≤ αc * n := by
    have hceil : 1 / αc ≤ (n : ℝ) :=
      (Nat.le_ceil (1 / αc)).trans (Nat.cast_le.mpr (le_max_right 2 _))
    calc (1 : ℝ) = αc * (1 / αc) := (mul_one_div_cancel hα.ne').symm
      _ ≤ αc * n := mul_le_mul_of_nonneg_left hceil hα.le
  let zero : Fin n := ⟨0, hn⟩
  let one : Fin n := ⟨1, by omega⟩
  let rlast : Fin n := ⟨n - 1, by omega⟩
  let P : Fin n → Fin n → Option (Fin n) := fun r c ↦
    if r = c then (if r.1 < n - 1 then some zero else some one) else none
  have hdiag : ∀ {r c : Fin n} {s : Fin n}, P r c = some s → r = c := fun {r c _} h ↦ by
    by_contra hne; simp [P, hne] at h
  have hP : IsPartialLatinSquare P :=
    ⟨fun r c₁ c₂ _ h₁ h₂ ↦ (hdiag h₁).symm.trans (hdiag h₂),
     fun c r₁ r₂ _ h₁ h₂ ↦ (hdiag h₁).trans (hdiag h₂).symm⟩
  have hrow : ∀ r : Fin n, (rowFilledCount P r : ℝ) ≤ αc * n := fun r ↦ by
    have hsub : filledColsInRow P r ⊆ {r} := fun c hc ↦ by
      rcases mem_filledColsInRow_iff_exists.mp hc with ⟨s, hs⟩
      exact Finset.mem_singleton.mpr (hdiag hs).symm
    have hle1 : rowFilledCount P r ≤ 1 := Finset.card_singleton r ▸ Finset.card_le_card hsub
    exact (Nat.cast_le_one.mpr hle1).trans h1le
  have hcol : ∀ c : Fin n, (colFilledCount P c : ℝ) ≤ αc * n := fun c ↦ by
    have hsub : filledRowsInCol P c ⊆ {c} := fun r hr ↦ by
      rcases mem_filledRowsInCol_iff_exists.mp hr with ⟨s, hs⟩
      exact Finset.mem_singleton.mpr (hdiag hs)
    have hle1 : colFilledCount P c ≤ 1 := Finset.card_singleton c ▸ Finset.card_le_card hsub
    exact (Nat.cast_le_one.mpr hle1).trans h1le
  obtain ⟨L, hExt, _⟩ := H n hn P (fun _ _ ↦ ∅) hP hrow hcol
    (isSparseForbiddenArray_empty_of_nonneg hβ.le) (isCompatiblePartialArray_empty P)
  obtain ⟨c, hc⟩ := L.row_surjective rlast zero
  by_cases hclast : c = rlast
  · subst hclast
    have hone : L rlast rlast = one := hExt rlast rlast one (by simp [P, rlast])
    have h01 : (0 : ℕ) = 1 := congrArg Fin.val (hc.symm.trans hone)
    omega
  · have hclt : c.1 < n - 1 := by
      have := c.2; have : c.1 ≠ n - 1 := fun hv ↦ hclast (Fin.ext hv); omega
    exact hclast (L.col_injective c ((hExt c c zero (by simp [P, hclt])).trans hc.symm))

/-- Three-cell partial Latin square on `Fin k → ZMod 2` placing `0` at `(0, 0)` and `(u, u)` and
`u` at `(0, u)`, where `u = fun _ ↦ 1`. -/
def elemAbelianTwoObstructionPartial (k : ℕ) :
    (Fin k → ZMod 2) → (Fin k → ZMod 2) → Option (Fin k → ZMod 2) :=
  let u : Fin k → ZMod 2 := fun _ ↦ 1
  fun r c ↦
    if r = 0 ∧ c = 0 then some 0
    else if r = u ∧ c = u then some 0
    else if r = 0 ∧ c = u then some u
    else none

lemma elemAbelianTwoObstructionPartial_def (k : ℕ) :
    elemAbelianTwoObstructionPartial k =
      let u : Fin k → ZMod 2 := fun _ ↦ 1
      fun r c ↦
        if r = 0 ∧ c = 0 then some 0
        else if r = u ∧ c = u then some 0
        else if r = 0 ∧ c = u then some u
        else none := rfl

/-- Single-singleton forbidden-symbol array on `Fin k → ZMod 2` forbidding `u = fun _ ↦ 1` at cell
`(u, 0)` and nothing elsewhere. -/
def elemAbelianTwoObstructionArray (k : ℕ) :
    (Fin k → ZMod 2) → (Fin k → ZMod 2) → Finset (Fin k → ZMod 2) :=
  let u : Fin k → ZMod 2 := fun _ ↦ 1
  fun r c ↦ if r = u ∧ c = 0 then {u} else ∅

lemma elemAbelianTwoObstructionArray_def (k : ℕ) :
    elemAbelianTwoObstructionArray k =
      let u : Fin k → ZMod 2 := fun _ ↦ 1
      fun r c ↦ if r = u ∧ c = 0 then {u} else ∅ := rfl

private lemma elemAbelianTwo_allOnes_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    (fun _ : Fin k ↦ (1 : ZMod 2)) ≠ 0 := fun h ↦
  one_ne_zero (by simpa using congrFun h ⟨0, hk⟩ : (1 : ZMod 2) = 0)

private lemma elemAbelianTwoObstructionPartial_eq_some_iff {k : ℕ} (hk : 1 ≤ k)
    {r c s : Fin k → ZMod 2} :
    elemAbelianTwoObstructionPartial k r c = some s ↔
      (r = 0 ∧ c = 0 ∧ s = 0) ∨
      (r = (fun _ ↦ 1) ∧ c = (fun _ ↦ 1) ∧ s = 0) ∨
      (r = 0 ∧ c = (fun _ ↦ 1) ∧ s = (fun _ ↦ 1)) := by
  have hu := elemAbelianTwo_allOnes_ne_zero hk
  dsimp [elemAbelianTwoObstructionPartial]
  split_ifs with ha hb hc
  · rcases ha with ⟨rfl, rfl⟩
    exact Option.some_inj.trans ⟨fun hs ↦ Or.inl ⟨rfl, rfl, hs.symm⟩,
      by rintro (⟨_, _, rfl⟩ | ⟨h0u, _, _⟩ | ⟨_, h0u, _⟩); exacts [rfl, (hu h0u.symm).elim,
        (hu h0u.symm).elim]⟩
  · rcases hb with ⟨rfl, rfl⟩
    exact Option.some_inj.trans ⟨fun hs ↦ Or.inr (Or.inl ⟨rfl, rfl, hs.symm⟩),
      by rintro (⟨hu0, _, _⟩ | ⟨_, _, rfl⟩ | ⟨hu0, _, _⟩); exacts [(hu hu0).elim, rfl,
        (hu hu0).elim]⟩
  · rcases hc with ⟨rfl, rfl⟩
    exact Option.some_inj.trans ⟨fun hs ↦ Or.inr (Or.inr ⟨rfl, rfl, hs.symm⟩),
      by rintro (⟨_, hu0, _⟩ | ⟨h0u, _, _⟩ | ⟨_, _, rfl⟩); exacts [(hu hu0).elim,
        (hu h0u.symm).elim, rfl]⟩
  · exact ⟨fun h ↦ (nomatch h), by
      rintro (⟨hr, hc0, _⟩ | ⟨hr, hcu, _⟩ | ⟨hr, hcu, _⟩)
      exacts [ha ⟨hr, hc0⟩, hb ⟨hr, hcu⟩, hc ⟨hr, hcu⟩]⟩

/-- For `1 ≤ k`, `elemAbelianTwoObstructionPartial k` is a partial Latin square. -/
theorem isPartialLatinSquare_elemAbelianTwoObstructionPartial {k : ℕ} (hk : 1 ≤ k) :
    IsPartialLatinSquare (elemAbelianTwoObstructionPartial k) := by
  have hu := elemAbelianTwo_allOnes_ne_zero hk
  refine ⟨fun r c₁ c₂ s h₁ h₂ ↦ ?_, fun c r₁ r₂ s h₁ h₂ ↦ ?_⟩
  · rcases (elemAbelianTwoObstructionPartial_eq_some_iff hk).mp h₁ with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases (elemAbelianTwoObstructionPartial_eq_some_iff hk).mp h₂ with
      ⟨hr, rfl, hs⟩ | ⟨hr, rfl, hs⟩ | ⟨hr, rfl, hs⟩ <;>
      first | rfl | exact (hu hr.symm).elim | exact (hu hr).elim |
        exact (hu hs.symm).elim | exact (hu hs).elim
  · rcases (elemAbelianTwoObstructionPartial_eq_some_iff hk).mp h₁ with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases (elemAbelianTwoObstructionPartial_eq_some_iff hk).mp h₂ with
      ⟨rfl, hc, hs⟩ | ⟨rfl, hc, hs⟩ | ⟨rfl, hc, hs⟩ <;>
      first | rfl | exact (hu hc.symm).elim | exact (hu hc).elim |
        exact (hu hs.symm).elim | exact (hu hs).elim

/-- `elemAbelianTwoObstructionArray k` is a `1`-bounded forbidden-symbol array. -/
theorem isBoundedForbiddenArray_elemAbelianTwoObstructionArray (k : ℕ) :
    IsBoundedForbiddenArray 1 (elemAbelianTwoObstructionArray k) := by
  let u : Fin k → ZMod 2 := fun _ ↦ 1
  refine ⟨fun r c ↦ by dsimp [elemAbelianTwoObstructionArray]; split_ifs <;> simp,
    fun r s ↦ ?_, fun c s ↦ ?_⟩
  · rw [arrayRowSymCount_def]
    have hsub : Finset.univ.filter (fun c ↦ s ∈ elemAbelianTwoObstructionArray k r c) ⊆ {0} :=
      fun c hc ↦ by
        have hm := (Finset.mem_filter.mp hc).2; dsimp [elemAbelianTwoObstructionArray] at hm
        split_ifs at hm with hrc
        exacts [Finset.mem_singleton.mpr hrc.2, (Finset.notMem_empty s hm).elim]
    exact (Finset.card_le_card hsub).trans (by simp)
  · rw [arrayColSymCount_def]
    have hsub : Finset.univ.filter (fun r ↦ s ∈ elemAbelianTwoObstructionArray k r c) ⊆ {u} :=
      fun r hr ↦ by
        have hm := (Finset.mem_filter.mp hr).2; dsimp [elemAbelianTwoObstructionArray] at hm
        split_ifs at hm with hrc
        exacts [Finset.mem_singleton.mpr hrc.1, (Finset.notMem_empty s hm).elim]
    exact (Finset.card_le_card hsub).trans (by simp)

/-- For `1 ≤ k`, `elemAbelianTwoObstructionPartial k` and `elemAbelianTwoObstructionArray k` are
compatible. -/
theorem isCompatiblePartialArray_elemAbelianTwoObstruction {k : ℕ} (hk : 1 ≤ k) :
    IsCompatiblePartialArray (elemAbelianTwoObstructionPartial k)
      (elemAbelianTwoObstructionArray k) := by
  have hu := elemAbelianTwo_allOnes_ne_zero hk
  intro r c s hp hm
  dsimp [elemAbelianTwoObstructionArray] at hm
  split_ifs at hm with hA
  · rcases hA with ⟨rfl, rfl⟩
    rcases (elemAbelianTwoObstructionPartial_eq_some_iff hk).mp hp with
      ⟨hr, _, _⟩ | ⟨_, hc, _⟩ | ⟨hr, _, _⟩
    exacts [hu hr, hu hc.symm, hu hr]
  · exact Finset.notMem_empty s hm

private lemma add_swap_eq_of_two_torsion {G : Type*} [AddCommGroup G] (h2 : ∀ x : G, x + x = 0)
    {r₁ r₂ c₁ c₂ : G} (h : r₁ + c₁ = r₂ + c₂) : r₁ + c₂ = r₂ + c₁ := by
  have hsum : (r₁ + c₂) + (r₂ + c₁) = 0 := by
    calc (r₁ + c₂) + (r₂ + c₁) = (r₁ + c₂) + (c₁ + r₂) := by rw [add_comm r₂ c₁]
      _ = (r₁ + c₁) + (c₂ + r₂) := add_add_add_comm r₁ c₂ c₁ r₂
      _ = (r₂ + c₂) + (r₂ + c₂) := by rw [h, add_comm c₂ r₂]
      _ = 0 := h2 (r₂ + c₂)
  calc r₁ + c₂ = (r₁ + c₂) + ((r₂ + c₁) + (r₂ + c₁)) := by rw [h2, add_zero]
    _ = ((r₁ + c₂) + (r₂ + c₁)) + (r₂ + c₁) := (add_assoc _ _ _).symm
    _ = r₂ + c₁ := by rw [hsum, zero_add]

private lemma isotopic_swap_eq_of_two_torsion {G β : Type*} [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) {L' : LatinSquare β}
    (hIso : (LatinSquare.add G).Isotopic L') {r₁ r₂ c₁ c₂ : β}
    (heq : L' r₁ c₁ = L' r₂ c₂) : L' r₁ c₂ = L' r₂ c₁ := by
  rcases hIso with ⟨φ⟩
  have hψ := φ.symm.map_apply
  have hG : φ.symm.rowEquiv r₁ + φ.symm.colEquiv c₁ =
      φ.symm.rowEquiv r₂ + φ.symm.colEquiv c₂ := by
    simpa [heq] using (hψ r₁ c₁).symm.trans (by rw [heq]; exact hψ r₂ c₂)
  exact φ.symm.symEquiv.injective
    ((hψ r₁ c₂).trans ((add_swap_eq_of_two_torsion h2 hG).trans (hψ r₂ c₁).symm))

/-- Elementary abelian `2`-group isotopy obstruction: for every `k ≥ 1`, no Latin square `L'` on
`Fin k → ZMod 2` isotopic to `LatinSquare.add (Fin k → ZMod 2)` simultaneously extends the `3`-cell
partial Latin square `elemAbelianTwoObstructionPartial k` and avoids the single-singleton array
`elemAbelianTwoObstructionArray k`. -/
theorem not_exists_isotopic_elemAbelianTwo_extends_and_avoidsArray {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ L' : LatinSquare (Fin k → ZMod 2),
      (LatinSquare.add (Fin k → ZMod 2)).Isotopic L' ∧
      PartialExtends (elemAbelianTwoObstructionPartial k) L' ∧
      L'.AvoidsArray (elemAbelianTwoObstructionArray k) := by
  rintro ⟨L', hIso, hExt, hAv⟩
  let u : Fin k → ZMod 2 := fun _ ↦ 1
  have h2 : ∀ x : Fin k → ZMod 2, x + x = 0 := fun x ↦
    funext fun i ↦ (by decide : ∀ a : ZMod 2, a + a = 0) (x i)
  have h00 : L' 0 0 = 0 := hExt 0 0 0
    ((elemAbelianTwoObstructionPartial_eq_some_iff hk).mpr (Or.inl ⟨rfl, rfl, rfl⟩))
  have huu : L' u u = 0 := hExt u u 0
    ((elemAbelianTwoObstructionPartial_eq_some_iff hk).mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  have h0u : L' 0 u = u := hExt 0 u u
    ((elemAbelianTwoObstructionPartial_eq_some_iff hk).mpr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
  have hu0 : L' u 0 = u :=
    (isotopic_swap_eq_of_two_torsion h2 hIso (h00.trans huu.symm)).symm.trans h0u
  exact hAv u 0 (by simp [elemAbelianTwoObstructionArray, u, hu0])

/-- Canonical equivalence `(Fin k → ZMod 2) ≃ Fin (2 ^ k)`. -/
noncomputable def elemAbelianTwoEquivFin (k : ℕ) : (Fin k → ZMod 2) ≃ Fin (2 ^ k) :=
  Fintype.equivOfCardEq (by simp)

/-- Cayley Latin square of `(Fin k → ZMod 2)` transported to `Fin (2 ^ k)`. -/
noncomputable def elemAbelianTwoSquareFin (k : ℕ) : LatinSquare (Fin (2 ^ k)) :=
  (LatinSquare.add (Fin k → ZMod 2)).congr (elemAbelianTwoEquivFin k)

/-- Three-cell obstruction partial Latin square transported to `Fin (2 ^ k)`. -/
noncomputable def elemAbelianTwoObstructionPartialFin (k : ℕ) :
    Fin (2 ^ k) → Fin (2 ^ k) → Option (Fin (2 ^ k)) :=
  let e := elemAbelianTwoEquivFin k
  fun r c ↦ (elemAbelianTwoObstructionPartial k (e.symm r) (e.symm c)).map e

/-- Single-singleton obstruction forbidden array transported to `Fin (2 ^ k)`. -/
noncomputable def elemAbelianTwoObstructionArrayFin (k : ℕ) :
    Fin (2 ^ k) → Fin (2 ^ k) → Finset (Fin (2 ^ k)) :=
  let e := elemAbelianTwoEquivFin k
  fun r c ↦ (elemAbelianTwoObstructionArray k (e.symm r) (e.symm c)).map e.toEmbedding

/-- For `1 ≤ k`, `elemAbelianTwoObstructionPartialFin k` is a partial Latin square on
`Fin (2 ^ k)`. -/
theorem isPartialLatinSquare_elemAbelianTwoObstructionPartialFin {k : ℕ} (hk : 1 ≤ k) :
    IsPartialLatinSquare (elemAbelianTwoObstructionPartialFin k) := by
  have hP := isPartialLatinSquare_elemAbelianTwoObstructionPartial hk
  let e := elemAbelianTwoEquivFin k
  refine ⟨fun r c₁ c₂ s h₁ h₂ ↦ ?_, fun c r₁ r₂ s h₁ h₂ ↦ ?_⟩
  · rcases Option.map_eq_some_iff.mp h₁ with ⟨s₁, hs₁, rfl⟩
    rcases Option.map_eq_some_iff.mp h₂ with ⟨s₂, hs₂, heq⟩
    obtain rfl := e.injective heq
    exact e.symm.injective (hP.1 (e.symm r) (e.symm c₁) (e.symm c₂) s₂ hs₁ hs₂)
  · rcases Option.map_eq_some_iff.mp h₁ with ⟨s₁, hs₁, rfl⟩
    rcases Option.map_eq_some_iff.mp h₂ with ⟨s₂, hs₂, heq⟩
    obtain rfl := e.injective heq
    exact e.symm.injective (hP.2 (e.symm c) (e.symm r₁) (e.symm r₂) s₂ hs₁ hs₂)

/-- `elemAbelianTwoObstructionArrayFin k` is `1`-bounded on `Fin (2 ^ k)`. -/
theorem isBoundedForbiddenArray_elemAbelianTwoObstructionArrayFin (k : ℕ) :
    IsBoundedForbiddenArray 1 (elemAbelianTwoObstructionArrayFin k) := by
  have hA := isBoundedForbiddenArray_elemAbelianTwoObstructionArray k
  let e := elemAbelianTwoEquivFin k
  refine ⟨fun r c ↦ by simpa [elemAbelianTwoObstructionArrayFin] using hA.1 (e.symm r) (e.symm c),
    fun r s ↦ ?_, fun c s ↦ ?_⟩
  · rw [arrayRowSymCount_def]
    have hbij : (Finset.univ.filter (fun c ↦ s ∈ elemAbelianTwoObstructionArrayFin k r c)).card =
        arrayRowSymCount (elemAbelianTwoObstructionArray k) (e.symm r) (e.symm s) := by
      rw [arrayRowSymCount_def]
      refine Finset.card_bij (fun c _ ↦ e.symm c) (fun c hc ↦ ?_)
        (fun _ _ _ _ h ↦ e.symm.injective h) (fun c' hc' ↦ ⟨e c', ?_, e.symm_apply_apply c'⟩)
      · have hm := (Finset.mem_filter.mp hc).2
        simp only [elemAbelianTwoObstructionArrayFin, Finset.mem_map_equiv] at hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
      · have hm := (Finset.mem_filter.mp hc').2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [elemAbelianTwoObstructionArrayFin, e, hm]⟩
    exact hbij ▸ hA.2.1 (e.symm r) (e.symm s)
  · rw [arrayColSymCount_def]
    have hbij : (Finset.univ.filter (fun r ↦ s ∈ elemAbelianTwoObstructionArrayFin k r c)).card =
        arrayColSymCount (elemAbelianTwoObstructionArray k) (e.symm c) (e.symm s) := by
      rw [arrayColSymCount_def]
      refine Finset.card_bij (fun r _ ↦ e.symm r) (fun r hr ↦ ?_)
        (fun _ _ _ _ h ↦ e.symm.injective h) (fun r' hr' ↦ ⟨e r', ?_, e.symm_apply_apply r'⟩)
      · have hm := (Finset.mem_filter.mp hr).2
        simp only [elemAbelianTwoObstructionArrayFin, Finset.mem_map_equiv] at hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
      · have hm := (Finset.mem_filter.mp hr').2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [elemAbelianTwoObstructionArrayFin, e, hm]⟩
    exact hbij ▸ hA.2.2 (e.symm c) (e.symm s)

/-- For `1 ≤ k`, `elemAbelianTwoObstructionPartialFin k` and `elemAbelianTwoObstructionArrayFin k`
are compatible on `Fin (2 ^ k)`. -/
theorem isCompatiblePartialArray_elemAbelianTwoObstructionFin {k : ℕ} (hk : 1 ≤ k) :
    IsCompatiblePartialArray (elemAbelianTwoObstructionPartialFin k)
      (elemAbelianTwoObstructionArrayFin k) := by
  have hcomp := isCompatiblePartialArray_elemAbelianTwoObstruction hk
  intro r c s hp hm
  rcases Option.map_eq_some_iff.mp hp with ⟨s', hs', rfl⟩
  simp only [elemAbelianTwoObstructionArrayFin, Finset.mem_map_equiv,
    Equiv.symm_apply_apply] at hm
  exact hcomp _ _ s' hs' hm

/-- Elementary abelian `2`-group isotopy obstruction on `Fin (2 ^ k)`: for every `k ≥ 1`, no Latin
square `L'` on `Fin (2 ^ k)` isotopic to `elemAbelianTwoSquareFin k` simultaneously extends
`elemAbelianTwoObstructionPartialFin k` and avoids `elemAbelianTwoObstructionArrayFin k`. -/
theorem not_exists_isotopic_finTwoPow_extends_and_avoidsArray {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ L' : LatinSquare (Fin (2 ^ k)),
      (elemAbelianTwoSquareFin k).Isotopic L' ∧
      PartialExtends (elemAbelianTwoObstructionPartialFin k) L' ∧
      L'.AvoidsArray (elemAbelianTwoObstructionArrayFin k) := by
  rintro ⟨L', hIso, hExt, hAv⟩
  let e := elemAbelianTwoEquivFin k
  refine not_exists_isotopic_elemAbelianTwo_extends_and_avoidsArray hk
    ⟨L'.congr e.symm, ?_, ?_, ?_⟩
  · exact ((LatinSquare.add (Fin k → ZMod 2)).isotopic_congr e).trans
      (hIso.trans (L'.isotopic_congr e.symm))
  · intro r c s hp
    have hp' : elemAbelianTwoObstructionPartialFin k (e r) (e c) = some (e s) := by
      simp [elemAbelianTwoObstructionPartialFin, e, hp]
    simpa [e] using congrArg e.symm (hExt (e r) (e c) (e s) hp')
  · intro r c hm
    simp only [LatinSquare.congr_apply, Equiv.symm_symm] at hm
    exact hAv (e r) (e c) (by simp [elemAbelianTwoObstructionArrayFin, e, hm])

end BaseCasesAndObstructions
