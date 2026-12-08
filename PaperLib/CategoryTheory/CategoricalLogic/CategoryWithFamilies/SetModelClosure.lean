module

public import PaperLib.CategoryTheory.CategoricalLogic.CategoryWithFamilies.SetModelUniverse
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Logic.Small.Set

/-!
# Strict Cumulative Closure of a Small Universe in the Set-Theoretic Natural Model

This module constructs a `Small.{v + 1}` family `closedSmallTypes.{v} : Set (Type (v + 1))` of
`Small.{v}` types closed under `PEmpty`, `PUnit`, `ULift Bool`, `ULift ℕ`, `∀`, `Σ`,
`ULift (PLift (· = ·))`, `⊕`, and `Limits.Types.Pushout` (obtained by iterating a monotone closure
step to the regular cardinal `Order.succ (max Cardinal.aleph0 Cardinal.univ.{v, v + 1})`, after
Aczel 1977), together with the natural model `closedSmallNaturalModel` and its Tarski-style
cumulative lift `closedSmallCumulativeLift : CumulativeLift closedSmallNaturalModel
setNaturalModel`.

It establishes the `Π`, `Σ`, and UIP/extensional `Id` structures and proves `CumulativePi`,
`CumulativeSigma`, `CumulativeId`, and bundled `CumulativeConnectives`. The remaining six
compatibility structures (`CumulativeEmpty`, `CumulativeUnit`, `CumulativeBool`,
`CumulativeCoprod`, `CumulativeNat`, `CumulativePushout`) and non-degeneracy witnesses are built
on top of this module in `SetModelBase.lean`.

## Main definitions

* `PaperLib.CategoryTheory.NaturalModel.closedSmallTypes`, `instSmallClosedSmallTypes`:
  `Small.{v + 1}` collection of `Small.{v}` types in `Type (v + 1)` closed under the four base
  carriers and `∀`, `Σ`, `ULift (PLift (· = ·))`, `⊕`, and `Limits.Types.Pushout`.
* `PaperLib.CategoryTheory.NaturalModel.closedSmallNaturalModel`, `closedSmallUnivPt`,
  `closedSmallCumulativeLift`: natural model of `closedSmallTypes`-valued families and its
  cumulative lift into `setNaturalModel`.
* `PaperLib.CategoryTheory.NaturalModel.csTyFn`, `csTmFn`, `mkCsTm`: fiberwise evaluation and
  section assembly for `closedSmallNaturalModel`.
* `PaperLib.CategoryTheory.NaturalModel.closedSmallPiStructure`, `closedSmallSigmaStructure`,
  `closedSmallIdFormation`, `closedSmallIdStructure`: `Π`, `Σ`, and extensional/UIP `Id` structures
  on `closedSmallNaturalModel`.

## Main results

* `PaperLib.CategoryTheory.NaturalModel.small_of_mem_closedSmallTypes`,
  `pempty_mem_closedSmallTypes`, `punit_mem_closedSmallTypes`, `ubool_mem_closedSmallTypes`,
  `unat_mem_closedSmallTypes`, `pi_mem_closedSmallTypes`, `sigma_mem_closedSmallTypes`,
  `id_mem_closedSmallTypes`, `sum_mem_closedSmallTypes`, `pushout_mem_closedSmallTypes`: smallness
  and closure lemmas for `closedSmallTypes`.
* `PaperLib.CategoryTheory.NaturalModel.csTyFn_pi`, `csTyFn_sigma`, `csTyFn_idTy`: `@[simp]`
  fiberwise characterizations for `module` importers.
* `PaperLib.CategoryTheory.NaturalModel.closedSmallCumulativePi`, `closedSmallCumulativeSigma`,
  `closedSmallCumulativeId`, `closedSmallCumulativeConnectives`: strict cumulative compatibility
  witnesses for `Π`, `Σ`, and `Id`.

## Implementation notes

* **Closure cardinal**: The transfinite iteration runs through ordinals below the initial ordinal
  of `Order.succ (max Cardinal.aleph0 Cardinal.univ.{v, v + 1})`, where `Cardinal.univ.{v, v + 1}`
  is Mathlib's cardinality of `Ordinal.{v}` / `Cardinal.{v}` (not `#(Type v)`). Because every
  member of `closedSmallTypes` is `Small.{v}`, its cardinality is strictly below this regular
  cardinal, enabling the cofinality step for `∀` and `Σ`. Only closedness and smallness (not
  minimality) are exported.
* **Extensional/UIP identity types**: `closedSmallIdStructure` realizes `Id` fiberwise by
  `ULift (PLift (a = b))` (validating UIP and equality reflection); `closedSmallCumulativeLift` is
  therefore not univalent.

## References

* P. Aczel, *An introduction to inductive definitions*, in *Handbook of Mathematical Logic*,
  Studies in Logic and the Foundations of Mathematics **90**, North-Holland, Amsterdam, 1977,
  pp. 739–782, doi:10.1016/S0049-237X(08)71120-0 (regular-cardinal closure ordinals).
* P. Martin-Löf, *Intuitionistic Type Theory*, Notes by Giovanni Sambin, Bibliopolis, Naples,
  1984, ISBN 88-7088-105-9.
* P. Dybjer, *Internal type theory*, in *Types for Proofs and Programs*, Lecture Notes in Computer
  Science **1158**, Springer, Berlin, 1996, §2.1, pp. 120–134, doi:10.1007/3-540-61780-9_66.
* M. Hofmann, *Syntax and semantics of dependent types*, in *Semantics and Logics of Computation*,
  Publications of the Newton Institute **14**, Cambridge University Press, 1997, §3.3 (Exercise
  E3.28), pp. 79–130, doi:10.1017/CBO9780511526619.004.
* S. Awodey, *Natural models of homotopy type theory*, Math. Struct. Comput. Sci. **28** (2018),
  no. 2, 241–286, doi:10.1017/S0960129516000268.
* K. Kapulkin and P. LeFanu Lumsdaine, *The simplicial model of univalent foundations (after
  Voevodsky)*, J. Eur. Math. Soc. (JEMS) **23** (2021), no. 6, 2071–2126, Def. 1.4.14 & Thm. 1.4.15,
  doi:10.4171/JEMS/1050.
-/

public section

universe v

open CategoryTheory

namespace PaperLib.CategoryTheory

namespace NaturalModel

section ClosedSmallTypes

private noncomputable def closedSmallKappa : Cardinal.{v + 1} :=
  Order.succ (max Cardinal.aleph0 Cardinal.univ.{v, v + 1})

private lemma isRegular_closedSmallKappa : closedSmallKappa.{v}.IsRegular :=
  Cardinal.isRegular_succ (le_max_left _ _)

private lemma aleph0_le_closedSmallKappa : Cardinal.aleph0 ≤ closedSmallKappa.{v} :=
  isRegular_closedSmallKappa.aleph0_le

private lemma mk_lt_closedSmallKappa (A : Type (v + 1)) [Small.{v} A] :
    Cardinal.mk A < closedSmallKappa.{v} := by
  have heq : Cardinal.mk A = Cardinal.lift.{v + 1, v} (Cardinal.mk (Shrink.{v} A)) := by
    rw [← Cardinal.mk_uLift (Shrink.{v} A)]
    exact Cardinal.mk_congr ((equivShrink A).trans Equiv.ulift.symm)
  rw [heq]
  exact lt_of_lt_of_le (Cardinal.lift_lt_univ (Cardinal.mk (Shrink.{v} A)))
    ((le_max_right _ _).trans (Order.le_succ _))

private def closedSmallBaseFn : ULift.{v + 1, 0} (Fin 4) → Type (v + 1)
  | ⟨0⟩ => PEmpty.{v + 2}
  | ⟨1⟩ => PUnit.{v + 2}
  | ⟨2⟩ => ULift.{v + 1, 0} Bool
  | ⟨3⟩ => ULift.{v + 1, 0} ℕ

private def closedSmallBase : Set (Type (v + 1)) :=
  Set.range closedSmallBaseFn.{v}

private def closedSmallStep (S : Set (Type (v + 1))) : Set (Type (v + 1)) :=
  Set.range (fun p : Σ A : S, A.val → S ↦ (∀ a : p.fst.val, (p.snd a).val)) ∪
  Set.range (fun p : Σ A : S, A.val → S ↦ (Σ a : p.fst.val, (p.snd a).val)) ∪
  Set.range (fun p : Σ A : S, A.val × A.val ↦
    ULift.{v + 1, 0} (PLift (p.snd.fst = p.snd.snd))) ∪
  Set.range (fun p : S × S ↦ (p.fst.val ⊕ p.snd.val)) ∪
  Set.range (fun p : Σ S₀ : S, Σ A : S, Σ B : S, (S₀.val → A.val) × (S₀.val → B.val) ↦
    Limits.Types.Pushout (TypeCat.ofHom p.snd.snd.snd.fst) (TypeCat.ofHom p.snd.snd.snd.snd))

private lemma small_closedSmallBase : Small.{v + 1} closedSmallBase.{v} := by
  have : Small.{v + 1} (ULift.{v + 1, 0} (Fin 4)) := small_self _
  exact @small_range _ _ closedSmallBaseFn.{v} this

private lemma small_of_mem_closedSmallBase {A : Type (v + 1)} (hA : A ∈ closedSmallBase.{v}) :
    Small.{v} A := by
  rcases hA with ⟨⟨i⟩, rfl⟩
  match i with
  | 0 => exact small_subsingleton PEmpty.{v + 2}
  | 1 => exact small_subsingleton PUnit.{v + 2}
  | 2 => exact ⟨⟨ULift.{v, 0} Bool, ⟨Equiv.ulift.trans Equiv.ulift.symm⟩⟩⟩
  | 3 => exact ⟨⟨ULift.{v, 0} ℕ, ⟨Equiv.ulift.trans Equiv.ulift.symm⟩⟩⟩

private lemma small_closedSmallStep {S : Set (Type (v + 1))} [Small.{v + 1} S] :
    Small.{v + 1} (closedSmallStep S) := by
  unfold closedSmallStep
  have : Small.{v + 1} (Σ A : S, A.val → S) := small_sigma _
  have : Small.{v + 1} (Σ A : S, A.val × A.val) := small_sigma _
  have : Small.{v + 1} (S × S) := small_prod
  have : Small.{v + 1}
      (Σ S₀ : S, Σ A : S, Σ B : S, (S₀.val → A.val) × (S₀.val → B.val)) :=
    small_sigma _
  have := small_range (fun p : Σ A : S, A.val → S ↦ (∀ a : p.fst.val, (p.snd a).val))
  have := small_range (fun p : Σ A : S, A.val → S ↦ (Σ a : p.fst.val, (p.snd a).val))
  have := small_range (fun p : Σ A : S, A.val × A.val ↦
    ULift.{v + 1, 0} (PLift (p.snd.fst = p.snd.snd)))
  have := small_range (fun p : S × S ↦ (p.fst.val ⊕ p.snd.val))
  have := small_range (fun p : Σ S₀ : S, Σ A : S, Σ B : S,
      (S₀.val → A.val) × (S₀.val → B.val) ↦
    Limits.Types.Pushout (TypeCat.ofHom p.snd.snd.snd.fst) (TypeCat.ofHom p.snd.snd.snd.snd))
  exact small_union _ _

private lemma small_of_mem_closedSmallStep {S : Set (Type (v + 1))}
    (hS : ∀ A ∈ S, Small.{v} A) {T : Type (v + 1)} (hT : T ∈ closedSmallStep S) :
    Small.{v} T := by
  rcases hT with ((((⟨⟨A, B⟩, rfl⟩ | ⟨⟨A, B⟩, rfl⟩) | ⟨⟨A, a, b⟩, rfl⟩) |
      ⟨⟨A, B⟩, rfl⟩) | ⟨⟨S₀, A, B, f, g⟩, rfl⟩)
  · have : Small.{v} A.val := hS A.val A.property
    have : ∀ a : A.val, Small.{v} (B a).val := fun a ↦ hS (B a).val (B a).property
    exact small_Pi _
  · have : Small.{v} A.val := hS A.val A.property
    have : ∀ a : A.val, Small.{v} (B a).val := fun a ↦ hS (B a).val (B a).property
    exact small_sigma _
  · exact small_subsingleton _
  · have : Small.{v} A.val := hS A.val A.property
    have : Small.{v} B.val := hS B.val B.property
    exact small_sum
  · have : Small.{v} A.val := hS A.val A.property
    have : Small.{v} B.val := hS B.val B.property
    exact @small_quot (A.val ⊕ B.val) small_sum _

private noncomputable def closedSmallStage : Ordinal.{v + 1} → Set (Type (v + 1)) :=
  WellFounded.fix Ordinal.lt_wf fun α rec ↦
    closedSmallBase.{v} ∪ ⋃ β : Set.Iio α, closedSmallStep (rec β.val β.property)

private lemma closedSmallStage_eq (α : Ordinal.{v + 1}) :
    closedSmallStage.{v} α =
      closedSmallBase.{v} ∪ ⋃ β : Set.Iio α, closedSmallStep (closedSmallStage.{v} β.val) :=
  WellFounded.fix_eq Ordinal.lt_wf _ α

private lemma closedSmallStage_mono : Monotone closedSmallStage.{v} := fun α₁ α₂ hle T hT ↦ by
  rw [closedSmallStage_eq] at hT ⊢
  rcases hT with hbase | hmem
  · exact Or.inl hbase
  · rcases Set.mem_iUnion.mp hmem with ⟨⟨β, hβ⟩, hTβ⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨⟨β, lt_of_lt_of_le hβ hle⟩, hTβ⟩)

private lemma small_closedSmallStage (α : Ordinal.{v + 1}) :
    Small.{v + 1} (closedSmallStage.{v} α) :=
  Ordinal.lt_wf.induction (motive := fun α ↦ Small.{v + 1} (closedSmallStage.{v} α)) α
    fun α ih ↦ by
      rw [closedSmallStage_eq]
      have : Small.{v + 1} closedSmallBase.{v} := small_closedSmallBase
      have : Small.{v + 1} (Set.Iio α) := Ordinal.small_Iio α
      have : ∀ β : Set.Iio α, Small.{v + 1} (closedSmallStep (closedSmallStage.{v} β.val)) :=
        fun β ↦ by
          have : Small.{v + 1} (closedSmallStage.{v} β.val) := ih β.val β.property
          exact small_closedSmallStep
      have := small_iUnion (fun β : Set.Iio α ↦ closedSmallStep (closedSmallStage.{v} β.val))
      exact small_union _ _

private lemma small_of_mem_closedSmallStage (α : Ordinal.{v + 1}) :
    ∀ A ∈ closedSmallStage.{v} α, Small.{v} A :=
  Ordinal.lt_wf.induction (motive := fun α ↦ ∀ A ∈ closedSmallStage.{v} α, Small.{v} A) α
    fun α ih ↦ fun A hA ↦ by
      rw [closedSmallStage_eq] at hA
      rcases hA with hbase | hmem
      · exact small_of_mem_closedSmallBase hbase
      · rcases Set.mem_iUnion.mp hmem with ⟨⟨β, hβ⟩, hAβ⟩
        exact small_of_mem_closedSmallStep (ih β hβ) hAβ

/-- A `Small.{v + 1}` family of `Small.{v}` types in `Type (v + 1)` closed under `PEmpty`,
`PUnit`, `ULift Bool`, `ULift ℕ`, `∀`, `Σ`, `ULift (PLift (· = ·))`, `⊕`, and
`Limits.Types.Pushout`, built by transfinite iteration up to the initial ordinal of
`Order.succ (max Cardinal.aleph0 Cardinal.univ.{v, v + 1})` (Aczel 1977). -/
noncomputable def closedSmallTypes : Set (Type (v + 1)) :=
  closedSmallStage.{v} closedSmallKappa.{v}.ord

/-- `closedSmallTypes.{v}` is `Small.{v + 1}`, so its shrinkage lives in `Type (v + 1)`. -/
instance instSmallClosedSmallTypes : Small.{v + 1} closedSmallTypes.{v} :=
  small_closedSmallStage closedSmallKappa.{v}.ord

/-- Every member of `closedSmallTypes.{v}` is `Small.{v}`. -/
lemma small_of_mem_closedSmallTypes {A : Type (v + 1)} (hA : A ∈ closedSmallTypes.{v}) :
    Small.{v} A := small_of_mem_closedSmallStage closedSmallKappa.{v}.ord A hA

private lemma exists_stage_lt_ord {T : Type (v + 1)} (hT : T ∈ closedSmallTypes.{v}) :
    ∃ α < closedSmallKappa.{v}.ord, T ∈ closedSmallStage.{v} α := by
  have hlim : Order.IsSuccLimit closedSmallKappa.{v}.ord :=
    Cardinal.isSuccLimit_ord aleph0_le_closedSmallKappa
  rw [closedSmallTypes, closedSmallStage_eq] at hT
  rcases hT with hbase | hmem
  · refine ⟨0, hlim.bot_lt, ?_⟩
    rw [closedSmallStage_eq]
    exact Or.inl hbase
  · rcases Set.mem_iUnion.mp hmem with ⟨⟨β, hβ⟩, hTβ⟩
    refine ⟨Order.succ β, hlim.succ_lt hβ, ?_⟩
    rw [closedSmallStage_eq]
    exact Or.inr (Set.mem_iUnion.mpr ⟨⟨β, Order.lt_succ β⟩, hTβ⟩)

private lemma mem_closedSmallTypes_of_step {α : Ordinal.{v + 1}}
    (hα : α < closedSmallKappa.{v}.ord) {T : Type (v + 1)}
    (hT : T ∈ closedSmallStep (closedSmallStage.{v} α)) : T ∈ closedSmallTypes.{v} := by
  rw [closedSmallTypes, closedSmallStage_eq]
  exact Or.inr (Set.mem_iUnion.mpr ⟨⟨α, hα⟩, hT⟩)

/-- `PEmpty.{v + 2}` belongs to `closedSmallTypes.{v}`. -/
lemma pempty_mem_closedSmallTypes : PEmpty.{v + 2} ∈ closedSmallTypes.{v} := by
  rw [closedSmallTypes, closedSmallStage_eq]
  exact Or.inl ⟨⟨0⟩, rfl⟩

/-- `PUnit.{v + 2}` belongs to `closedSmallTypes.{v}`. -/
lemma punit_mem_closedSmallTypes : PUnit.{v + 2} ∈ closedSmallTypes.{v} := by
  rw [closedSmallTypes, closedSmallStage_eq]
  exact Or.inl ⟨⟨1⟩, rfl⟩

/-- `ULift.{v + 1, 0} Bool` belongs to `closedSmallTypes.{v}`. -/
lemma ubool_mem_closedSmallTypes : ULift.{v + 1, 0} Bool ∈ closedSmallTypes.{v} := by
  rw [closedSmallTypes, closedSmallStage_eq]
  exact Or.inl ⟨⟨2⟩, rfl⟩

/-- `ULift.{v + 1, 0} ℕ` belongs to `closedSmallTypes.{v}`. -/
lemma unat_mem_closedSmallTypes : ULift.{v + 1, 0} ℕ ∈ closedSmallTypes.{v} := by
  rw [closedSmallTypes, closedSmallStage_eq]
  exact Or.inl ⟨⟨3⟩, rfl⟩

private lemma exists_common_stage_family {A : Type (v + 1)} (hA : A ∈ closedSmallTypes.{v})
    {B : A → Type (v + 1)} (hB : ∀ a, B a ∈ closedSmallTypes.{v}) :
    ∃ γ < closedSmallKappa.{v}.ord,
      A ∈ closedSmallStage.{v} γ ∧ ∀ a, B a ∈ closedSmallStage.{v} γ := by
  obtain ⟨α₀, hα₀, hA₀⟩ := exists_stage_lt_ord hA
  choose α hα hBα using fun a ↦ exists_stage_lt_ord (hB a)
  have : Small.{v} A := small_of_mem_closedSmallTypes hA
  have hlt_cof : Cardinal.lift.{v + 1, v + 1} (Cardinal.mk A) <
      (Ordinal.lift.{v + 1, v + 1} closedSmallKappa.{v}.ord).cof := by
    rw [Cardinal.lift_id, Ordinal.lift_id, isRegular_closedSmallKappa.cof_ord]
    exact mk_lt_closedSmallKappa A
  have hsup : ⨆ a : A, α a < closedSmallKappa.{v}.ord :=
    Ordinal.lift_iSup_lt_of_lt_cof hlt_cof hα
  let γ := max α₀ (⨆ a : A, α a)
  refine ⟨γ, max_lt hα₀ hsup, closedSmallStage_mono (le_max_left _ _) hA₀, fun a ↦ ?_⟩
  have hbdd : BddAbove (Set.range α) := ⟨closedSmallKappa.{v}.ord, by
    rintro _ ⟨x, rfl⟩
    exact le_of_lt (hα x)⟩
  exact closedSmallStage_mono ((le_ciSup hbdd a).trans (le_max_right _ _)) (hBα a)

/-- `closedSmallTypes.{v}` is closed under dependent products `∀ a : A, B a`. -/
lemma pi_mem_closedSmallTypes {A : Type (v + 1)} (hA : A ∈ closedSmallTypes.{v})
    {B : A → Type (v + 1)} (hB : ∀ a, B a ∈ closedSmallTypes.{v}) :
    (∀ a : A, B a) ∈ closedSmallTypes.{v} := by
  obtain ⟨γ, hγ, hAγ, hBγ⟩ := exists_common_stage_family hA hB
  refine mem_closedSmallTypes_of_step hγ ?_
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨⟨A, hAγ⟩, fun a ↦ ⟨B a, hBγ a⟩⟩, rfl⟩)))

/-- `closedSmallTypes.{v}` is closed under dependent sums `Σ a : A, B a`. -/
lemma sigma_mem_closedSmallTypes {A : Type (v + 1)} (hA : A ∈ closedSmallTypes.{v})
    {B : A → Type (v + 1)} (hB : ∀ a, B a ∈ closedSmallTypes.{v}) :
    (Σ a : A, B a) ∈ closedSmallTypes.{v} := by
  obtain ⟨γ, hγ, hAγ, hBγ⟩ := exists_common_stage_family hA hB
  refine mem_closedSmallTypes_of_step hγ ?_
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨⟨A, hAγ⟩, fun a ↦ ⟨B a, hBγ a⟩⟩, rfl⟩)))

/-- `closedSmallTypes.{v}` is closed under propositional identity types `ULift (PLift (a = b))`. -/
lemma id_mem_closedSmallTypes {A : Type (v + 1)} (hA : A ∈ closedSmallTypes.{v}) (a b : A) :
    ULift.{v + 1, 0} (PLift (a = b)) ∈ closedSmallTypes.{v} := by
  obtain ⟨γ, hγ, hAγ⟩ := exists_stage_lt_ord hA
  refine mem_closedSmallTypes_of_step hγ ?_
  exact Or.inl (Or.inl (Or.inr ⟨⟨⟨A, hAγ⟩, a, b⟩, rfl⟩))

/-- `closedSmallTypes.{v}` is closed under coproducts `A ⊕ B`. -/
lemma sum_mem_closedSmallTypes {A B : Type (v + 1)} (hA : A ∈ closedSmallTypes.{v})
    (hB : B ∈ closedSmallTypes.{v}) : (A ⊕ B) ∈ closedSmallTypes.{v} := by
  obtain ⟨α, hα, hAα⟩ := exists_stage_lt_ord hA
  obtain ⟨β, hβ, hBβ⟩ := exists_stage_lt_ord hB
  refine mem_closedSmallTypes_of_step (max_lt hα hβ) ?_
  exact Or.inl (Or.inr ⟨⟨⟨A, closedSmallStage_mono (le_max_left _ _) hAα⟩,
    ⟨B, closedSmallStage_mono (le_max_right _ _) hBβ⟩⟩, rfl⟩)

/-- `closedSmallTypes.{v}` is closed under set-quotient pushouts `Limits.Types.Pushout f g`. -/
lemma pushout_mem_closedSmallTypes {S A B : Type (v + 1)} (hS : S ∈ closedSmallTypes.{v})
    (hA : A ∈ closedSmallTypes.{v}) (hB : B ∈ closedSmallTypes.{v}) (f : S → A) (g : S → B) :
    Limits.Types.Pushout (TypeCat.ofHom f) (TypeCat.ofHom g) ∈ closedSmallTypes.{v} := by
  obtain ⟨α, hα, hSα⟩ := exists_stage_lt_ord hS
  obtain ⟨β, hβ, hAβ⟩ := exists_stage_lt_ord hA
  obtain ⟨δ, hδ, hBδ⟩ := exists_stage_lt_ord hB
  let γ := max α (max β δ)
  have hγ : γ < closedSmallKappa.{v}.ord := max_lt hα (max_lt hβ hδ)
  refine mem_closedSmallTypes_of_step hγ ?_
  exact Or.inr ⟨⟨⟨S, closedSmallStage_mono (le_max_left _ _) hSα⟩,
    ⟨A, closedSmallStage_mono ((le_max_left _ _).trans (le_max_right _ _)) hAβ⟩,
    ⟨B, closedSmallStage_mono ((le_max_right _ _).trans (le_max_right _ _)) hBδ⟩, f, g⟩, rfl⟩

end ClosedSmallTypes

section ClosedSmallModel

private lemma sigma_fun_ext_c {X : Type (v + 1)} {F₁ F₂ : X → Type (v + 1)} (hF : F₁ = F₂)
    {f₁ : ∀ x, F₁ x} {f₂ : ∀ x, F₂ x} (hf : ∀ x, cast (congrFun hF x) (f₁ x) = f₂ x) :
    (⟨F₁, f₁⟩ : Σ F : X → Type (v + 1), ∀ x, F x) = ⟨F₂, f₂⟩ := by
  subst hF
  exact congrArg _ (funext hf)

private lemma sigma_sub_fun_ext_c {X : Type (v + 1)} {F₁ F₂ : X → closedSmallTypes.{v}}
    (hF : F₁ = F₂) {f₁ : ∀ x, (F₁ x).val} {f₂ : ∀ x, (F₂ x).val}
    (hf : ∀ x, cast (congrArg Subtype.val (congrFun hF x)) (f₁ x) = f₂ x) :
    (⟨F₁, f₁⟩ : Σ F : X → closedSmallTypes.{v}, ∀ x, (F x).val) = ⟨F₂, f₂⟩ := by
  subst hF
  exact congrArg _ (funext hf)

private lemma sigma_mk_eq_c {α : Type (v + 1)} {β : α → Type (v + 1)} {a₁ a₂ : α} (ha : a₁ = a₂)
    {b₁ : β a₁} {b₂ : β a₂} (hb : cast (congrArg β ha) b₁ = b₂) :
    (⟨a₁, b₁⟩ : Σ x : α, β x) = ⟨a₂, b₂⟩ := by
  subst ha
  cases hb
  rfl

private lemma sigma_heq_app_c {X : Type (v + 1)} {F₁ F₂ : X → Type (v + 1)} (hF : F₁ = F₂)
    {f₁ : ∀ x, F₁ x} {f₂ : ∀ x, F₂ x} (hf : HEq f₁ f₂) (x : X) : HEq (f₁ x) (f₂ x) := by
  subst hF
  cases eq_of_heq hf
  rfl

private lemma sigma_sub_heq_app_c {X : Type (v + 1)} {F₁ F₂ : X → closedSmallTypes.{v}}
    (hF : F₁ = F₂) {f₁ : ∀ x, (F₁ x).val} {f₂ : ∀ x, (F₂ x).val} (hf : HEq f₁ f₂) (x : X) :
    HEq (f₁ x) (f₂ x) := by
  subst hF
  cases eq_of_heq hf
  rfl

/-- Presheaf of `closedSmallTypes`-valued type families over `C = Type (v + 1)`. -/
@[expose] noncomputable def closedSmallTyObj : (Type (v + 1))ᵒᵖ ⥤ Type (v + 2) where
  obj Γ := Γ.unop → closedSmallTypes.{v}
  map σ := TypeCat.ofHom fun A δ ↦ A (σ.unop δ)

/-- Presheaf of dependent sections over `closedSmallTyObj`. -/
@[expose] noncomputable def closedSmallTmObj : (Type (v + 1))ᵒᵖ ⥤ Type (v + 2) where
  obj Γ := Σ A : Γ.unop → closedSmallTypes.{v}, ∀ γ : Γ.unop, (A γ).val
  map σ := TypeCat.ofHom fun p ↦ ⟨fun δ ↦ p.fst (σ.unop δ), fun δ ↦ p.snd (σ.unop δ)⟩

/-- Typing projection `closedSmallTmObj ⟶ closedSmallTyObj`. -/
@[expose] noncomputable def closedSmallTp : closedSmallTmObj.{v} ⟶ closedSmallTyObj.{v} where
  app _ := TypeCat.ofHom Sigma.fst

/-- Natural model of `closedSmallTypes`-valued families over `C = Type (v + 1)`. -/
@[expose] noncomputable def closedSmallNaturalModel :
    NaturalModel.{v + 2, v + 1, v + 2} (Type (v + 1)) where
  tyObj := closedSmallTyObj.{v}
  tmObj := closedSmallTmObj.{v}
  tp := closedSmallTp.{v}
  pullback Γ A :=
    let Afn : Γ → closedSmallTypes.{v} := A.app (Opposite.op Γ) (ULift.up (𝟙 Γ))
    let extObj : Type (v + 1) := Σ γ : Γ, (Afn γ).val
    let projHom : extObj ⟶ Γ := TypeCat.ofHom Sigma.fst
    let varHom : uliftYoneda.{v + 2}.obj extObj ⟶ closedSmallTmObj.{v} :=
      { app := fun _ ↦ TypeCat.ofHom fun f ↦
          ⟨fun δ ↦ Afn (ConcreteCategory.hom f.down δ).fst,
           fun δ ↦ (ConcreteCategory.hom f.down δ).snd⟩ }
    have hA_app (Δ : (Type (v + 1))ᵒᵖ) (f : ULift.{v + 2} (Δ.unop ⟶ Γ)) :
        A.app Δ f = fun δ ↦ Afn (f.down δ) := ConcreteCategory.congr_hom
      (A.naturality f.down.op) (ULift.up (𝟙 Γ) : (uliftYoneda.{v + 2}.obj Γ).obj (Opposite.op Γ))
    have hw : varHom ≫ closedSmallTp.{v} = uliftYoneda.{v + 2}.map projHom ≫ A := by
      ext Δ ⟨f⟩
      exact (hA_app Δ (ULift.up (f ≫ projHom))).symm
    let sndHom (s : Limits.PullbackCone closedSmallTp.{v} A) (Δ : (Type (v + 1))ᵒᵖ)
        (x : s.pt.obj Δ) : Δ.unop ⟶ Γ := (s.snd.app Δ x).down
    have hcond (s : Limits.PullbackCone closedSmallTp.{v} A) (Δ : (Type (v + 1))ᵒᵖ)
        (x : s.pt.obj Δ) : (s.fst.app Δ x).fst = fun δ ↦ Afn (sndHom s Δ x δ) := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition Δ) x
      change (s.fst.app Δ x).fst = A.app Δ (s.snd.app Δ x) at h
      rw [hA_app] at h
      exact h
    { ext := extObj
      proj := projHom
      var := varHom
      w := hw
      isLimit := Limits.PullbackCone.IsLimit.mk hw
        (fun s ↦
          { app := fun Δ ↦ TypeCat.ofHom fun x ↦ ULift.up (TypeCat.ofHom fun δ ↦
              ⟨sndHom s Δ x δ, cast (congrArg Subtype.val (congrFun (hcond s Δ x) δ))
                ((s.fst.app Δ x).snd δ)⟩)
            naturality := fun {Δ Θ} φ ↦ by
              ext x
              apply ULift.ext
              refine ConcreteCategory.hom_ext _ _ fun θ ↦ ?_
              have hsnd : sndHom s Θ (s.pt.map φ x) = φ.unop ≫ sndHom s Δ x :=
                congrArg ULift.down (ConcreteCategory.congr_hom (s.snd.naturality φ) x)
              have hfst : s.fst.app Θ (s.pt.map φ x) =
                  ⟨fun θ' ↦ (s.fst.app Δ x).fst (φ.unop θ'),
                    fun θ' ↦ (s.fst.app Δ x).snd (φ.unop θ')⟩ :=
                ConcreteCategory.congr_hom (s.fst.naturality φ) x
              refine sigma_mk_eq_c (ConcreteCategory.congr_hom hsnd θ) ?_
              have h2θ := sigma_sub_heq_app_c (Sigma.ext_iff.mp hfst).left
                (Sigma.ext_iff.mp hfst).right θ
              exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans
                (h2θ.trans (cast_heq _ _).symm))) })
        (fun s ↦ by
          ext Δ x
          exact sigma_sub_fun_ext_c (hcond s Δ x).symm fun _ ↦
            eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)))
        (fun _ ↦ by
          ext _ _
          rfl)
        (fun s m hm₁ hm₂ ↦ by
          ext Δ x
          apply ULift.ext
          refine ConcreteCategory.hom_ext _ _ fun δ ↦ ?_
          let mf : Δ.unop ⟶ extObj := (m.app Δ x).down
          have h2 : (mf ≫ projHom) δ = sndHom s Δ x δ := ConcreteCategory.congr_hom
            (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hm₂ Δ) x)) δ
          have h1 : (⟨fun δ' ↦ Afn (mf δ').fst, fun δ' ↦ (mf δ').snd⟩ :
              Σ B : Δ.unop → closedSmallTypes.{v}, ∀ δ', (B δ').val) = s.fst.app Δ x :=
            ConcreteCategory.congr_hom (NatTrans.congr_app hm₁ Δ) x
          refine sigma_mk_eq_c h2 ?_
          have h2δ := sigma_sub_heq_app_c (Sigma.ext_iff.mp h1).left (Sigma.ext_iff.mp h1).right δ
          exact eq_of_heq ((cast_heq _ _).trans (h2δ.trans (cast_heq _ _).symm))) }

/-- Underlying `closedSmallTypes`-valued family of a type in `closedSmallNaturalModel`. -/
@[expose] noncomputable def closedSmallTyFn {Γ : Type (v + 1)}
    (A : (closedSmallNaturalModel.{v}).Ty Γ) : Γ → closedSmallTypes.{v} :=
  A.app (Opposite.op Γ) (ULift.up (𝟙 Γ))

/-- Assemble a `closedSmallTypes`-valued family into a semantic type in
`closedSmallNaturalModel`. -/
@[expose] noncomputable def mkClosedSmallTy {Γ : Type (v + 1)}
    (F : Γ → closedSmallTypes.{v}) : (closedSmallNaturalModel.{v}).Ty Γ :=
  { app := fun _ ↦ TypeCat.ofHom fun f δ ↦ F (ConcreteCategory.hom f.down δ) }

/-- Constant type family with fiber `Shrink.{v + 1} closedSmallTypes.{v}` in `setNaturalModel`,
classifying the types of `closedSmallNaturalModel`. -/
@[expose] noncomputable def closedSmallUnivPt :
    (Functor.const (Type (v + 1))ᵒᵖ).obj PUnit.{v + 3} ⟶ (setNaturalModel.{v}).tyObj where
  app _ := TypeCat.ofHom fun _ _ ↦ Shrink.{v + 1} closedSmallTypes.{v}

/-- Tarski-style cumulative universe lift `closedSmallNaturalModel.{v} → setNaturalModel.{v}` over
`Type (v + 1)`, for which strict cumulative compatibility is proved for all nine connective
structures (`Π`, `Σ`, `Id` bundled as `CumulativeConnectives`, plus six base/pushout structures in
`SetModelBase.lean`; Kapulkin–Lumsdaine 2021, Def. 1.4.14 & Thm. 1.4.15). -/
@[expose] noncomputable def closedSmallCumulativeLift :
    CumulativeLift (closedSmallNaturalModel.{v}) (setNaturalModel.{v}) where
  liftTyMor := { app := fun _ ↦ TypeCat.ofHom fun A δ ↦ (A δ).val }
  liftTmMor := { app := fun _ ↦ TypeCat.ofHom fun p ↦ ⟨fun δ ↦ (p.fst δ).val, p.snd⟩ }
  isPullback_lift :=
    IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk
      (rfl : _ ≫ setTp.{v} = closedSmallTp.{v} ≫ _)
      (fun s ↦
        ({  app := fun Δ ↦ TypeCat.ofHom fun x ↦
              let F : Δ.unop → closedSmallTypes.{v} := s.snd.app Δ x
              let p : Σ G : Δ.unop → Type (v + 1), ∀ δ, G δ := s.fst.app Δ x
              have hp : p.fst = fun δ ↦ (F δ).val := by
                have h := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition Δ) x
                exact h
              ⟨F, fun δ ↦ cast (congrFun hp δ) (p.snd δ)⟩
            naturality := fun {Δ Θ} φ ↦ by
              ext x
              have hsnd : s.snd.app Θ (s.pt.map φ x) = fun θ ↦ s.snd.app Δ x (φ.unop θ) :=
                ConcreteCategory.congr_hom (s.snd.naturality φ) x
              have hfst : s.fst.app Θ (s.pt.map φ x) =
                  ⟨fun θ ↦ (s.fst.app Δ x).fst (φ.unop θ),
                    fun θ ↦ (s.fst.app Δ x).snd (φ.unop θ)⟩ :=
                ConcreteCategory.congr_hom (s.fst.naturality φ) x
              refine sigma_sub_fun_ext_c hsnd fun θ ↦ ?_
              have h2θ := sigma_heq_app_c (Sigma.ext_iff.mp hfst).left
                (Sigma.ext_iff.mp hfst).right θ
              exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans
                (h2θ.trans (cast_heq _ _).symm))) }
          : s.pt ⟶ closedSmallTmObj.{v}))
      (fun s ↦ by
        ext Δ x
        have hp : (s.fst.app Δ x).fst = fun δ ↦ (s.snd.app Δ x δ).val := by
          have h := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition Δ) x
          exact h
        exact sigma_fun_ext_c hp.symm fun _ ↦ eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)))
      (fun _ ↦ by
        ext _ _
        rfl)
      (fun s m hm₁ hm₂ ↦ by
        ext Δ x
        have h2 : (m.app Δ x).fst = s.snd.app Δ x := by
          have h := ConcreteCategory.congr_hom (NatTrans.congr_app hm₂ Δ) x
          exact h
        have h1 : (⟨fun δ ↦ ((m.app Δ x).fst δ).val, (m.app Δ x).snd⟩ :
            Σ G : Δ.unop → Type (v + 1), ∀ δ, G δ) = s.fst.app Δ x :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hm₁ Δ) x
        refine sigma_sub_fun_ext_c h2 fun δ ↦ ?_
        have h1δ := sigma_heq_app_c (Sigma.ext_iff.mp h1).left (Sigma.ext_iff.mp h1).right δ
        exact eq_of_heq ((cast_heq _ _).trans (h1δ.trans (cast_heq _ _).symm))))
  uPt := closedSmallUnivPt.{v}
  codeEquiv Γ :=
    let U : (setNaturalModel.{v}).Ty Γ := toConstPUnit.{v + 2} Γ ≫ closedSmallUnivPt.{v}
    { toFun := fun A ↦ mkSetTm U fun γ ↦ equivShrink closedSmallTypes.{v} (closedSmallTyFn A γ)
      invFun := fun c ↦ mkClosedSmallTy fun γ ↦
        (equivShrink closedSmallTypes.{v}).symm (setTmFn c γ)
      left_inv := fun A ↦ by
        ext Δ ⟨f⟩
        have hA : A.app Δ (ULift.up f) =
            fun δ ↦ closedSmallTyFn A (ConcreteCategory.hom f δ) :=
          ConcreteCategory.congr_hom (A.naturality f.op)
            (ULift.up (𝟙 Γ) : (uliftYoneda.{v + 2}.obj Γ).obj (Opposite.op Γ))
        change (fun δ ↦ (equivShrink closedSmallTypes.{v}).symm
          (equivShrink closedSmallTypes.{v} (closedSmallTyFn A (ConcreteCategory.hom f δ)))) =
          A.app Δ (ULift.up f)
        rw [hA]
        funext δ
        exact (equivShrink closedSmallTypes.{v}).symm_apply_apply _
      right_inv := fun c ↦ Tm.ext (setTm_val_ext rfl fun γ ↦ by
        change equivShrink closedSmallTypes.{v}
          ((equivShrink closedSmallTypes.{v}).symm (setTmFn c γ)) = setTmFn c γ
        exact (equivShrink closedSmallTypes.{v}).apply_symm_apply _) }
  code_wk_val {Δ Γ} σ A := setTm_wk_val_ext σ _ _ (fun _ ↦ rfl) fun δ ↦ by
    change equivShrink closedSmallTypes.{v} (closedSmallTyFn A (σ δ)) =
      equivShrink closedSmallTypes.{v} (closedSmallTyFn ((closedSmallNaturalModel.{v}).wkTy σ A) δ)
    refine congrArg (equivShrink closedSmallTypes.{v}) ?_
    have h := congrFun (ConcreteCategory.congr_hom (A.naturality σ.op)
      (ULift.up (𝟙 Γ) : (uliftYoneda.{v + 2}.obj Γ).obj (Opposite.op Γ))) δ
    exact h.symm

end ClosedSmallModel

section FiberEngine

/-- Fiber of a type in `closedSmallNaturalModel` over `γ : Γ`. -/
noncomputable abbrev csTyFn {Γ : Type (v + 1)} (A : (closedSmallNaturalModel.{v}).Ty Γ)
    (γ : Γ) : Type (v + 1) := setTyFn (closedSmallCumulativeLift.{v}.liftTy A) γ

/-- Every fiber of a `closedSmallNaturalModel` type belongs to `closedSmallTypes`. -/
lemma csTyFn_mem {Γ : Type (v + 1)} (A : (closedSmallNaturalModel.{v}).Ty Γ) (γ : Γ) :
    csTyFn A γ ∈ closedSmallTypes.{v} := (closedSmallTyFn A γ).property

/-- Fiberwise extensionality for types in `closedSmallNaturalModel`. -/
lemma csTy_ext {Γ : Type (v + 1)} {A B : (closedSmallNaturalModel.{v}).Ty Γ}
    (h : ∀ γ, csTyFn A γ = csTyFn B γ) : A = B := by
  ext Δ ⟨f⟩
  funext δ
  have hA : A.app Δ (ULift.up f) = fun δ' ↦ closedSmallTyFn A (ConcreteCategory.hom f δ') :=
    ConcreteCategory.congr_hom (A.naturality f.op)
      (ULift.up (𝟙 Γ) : (uliftYoneda.{v + 2}.obj Γ).obj (Opposite.op Γ))
  have hB : B.app Δ (ULift.up f) = fun δ' ↦ closedSmallTyFn B (ConcreteCategory.hom f δ') :=
    ConcreteCategory.congr_hom (B.naturality f.op)
      (ULift.up (𝟙 Γ) : (uliftYoneda.{v + 2}.obj Γ).obj (Opposite.op Γ))
  change (A.app Δ (ULift.up f) δ) = (B.app Δ (ULift.up f) δ)
  rw [hA, hB]
  exact Subtype.ext (h (ConcreteCategory.hom f δ))

/-- Fiberwise substitution law for types in `closedSmallNaturalModel`. -/
lemma csTyFn_wk {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ)
    (A : (closedSmallNaturalModel.{v}).Ty Γ) (δ : Δ) :
    csTyFn ((closedSmallNaturalModel.{v}).wkTy σ A) δ = csTyFn A (σ δ) :=
  congrFun (setTyFn_wk σ (closedSmallCumulativeLift.{v}.liftTy A)) δ

/-- Pointwise value of a term in `closedSmallNaturalModel`. -/
noncomputable abbrev csTmFn {Γ : Type (v + 1)}
    {A : (closedSmallNaturalModel.{v}).Ty Γ}
    (t : (closedSmallNaturalModel.{v}).Tm Γ A) (γ : Γ) : csTyFn A γ :=
  setTmFn (closedSmallCumulativeLift.{v}.liftTm t) γ

/-- Pointwise value of the generic variable in `closedSmallNaturalModel`. -/
lemma csTmFn_var {Γ : Type (v + 1)} (A : (closedSmallNaturalModel.{v}).Ty Γ)
    (p : (closedSmallNaturalModel.{v}).ext Γ A) :
    csTmFn ((closedSmallNaturalModel.{v}).var Γ A) p =
      cast (csTyFn_wk ((closedSmallNaturalModel.{v}).proj Γ A) A p).symm p.snd := by
  change cast _ p.snd = cast _ p.snd
  exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _).symm)

/-- Assemble a fiberwise section into a term of `closedSmallNaturalModel`. -/
noncomputable def mkCsTm {Γ : Type (v + 1)} (A : (closedSmallNaturalModel.{v}).Ty Γ)
    (f : ∀ γ : Γ, csTyFn A γ) : (closedSmallNaturalModel.{v}).Tm Γ A :=
  (closedSmallCumulativeLift.{v}.liftTmEquiv Γ A).symm
    (mkSetTm (closedSmallCumulativeLift.{v}.liftTy A) f)

/-- Evaluating `mkCsTm A f` recovers `f`. -/
lemma csTmFn_mkCsTm {Γ : Type (v + 1)} (A : (closedSmallNaturalModel.{v}).Ty Γ)
    (f : ∀ γ : Γ, csTyFn A γ) (γ : Γ) : csTmFn (mkCsTm A f) γ = f γ := by
  dsimp only [csTmFn, mkCsTm]
  exact (congrFun (congrArg setTmFn
    (Tm.ext (closedSmallCumulativeLift.{v}.liftTmEquiv_symm_val_comp _))) γ).trans
    (setTmFn_mkSetTm _ f γ)

/-- Fiberwise extensionality for term morphisms in `closedSmallNaturalModel`. -/
lemma csTm_val_ext {Γ : Type (v + 1)} {A B : (closedSmallNaturalModel.{v}).Ty Γ}
    (hAB : A = B) {t : (closedSmallNaturalModel.{v}).Tm Γ A}
    {u : (closedSmallNaturalModel.{v}).Tm Γ B}
    (h : ∀ γ, cast (congrArg (fun X ↦ csTyFn X γ) hAB) (csTmFn t γ) = csTmFn u γ) :
    t.val = u.val := by
  subst hAB
  exact closedSmallCumulativeLift.{v}.isPullback_lift.hom_ext
    (setTm_val_ext rfl h) (t.over.trans u.over.symm)

/-- Fiberwise extensionality for substituted term morphisms in `closedSmallNaturalModel`. -/
lemma csTm_wk_val_ext {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ)
    {A : (closedSmallNaturalModel.{v}).Ty Γ} {B : (closedSmallNaturalModel.{v}).Ty Δ}
    (t : (closedSmallNaturalModel.{v}).Tm Γ A) (u : (closedSmallNaturalModel.{v}).Tm Δ B)
    (hAB : (closedSmallNaturalModel.{v}).wkTy σ A = B)
    (h : ∀ δ, cast ((csTyFn_wk σ A δ).symm.trans (congrArg (fun X ↦ csTyFn X δ) hAB))
      (csTmFn t (σ δ)) = csTmFn u δ) : uliftYoneda.{v + 2}.map σ ≫ t.val = u.val :=
  closedSmallCumulativeLift.{v}.isPullback_lift.hom_ext
    (by
      rw [Category.assoc]
      exact setTm_wk_val_ext σ (closedSmallCumulativeLift.{v}.liftTm t)
        (closedSmallCumulativeLift.{v}.liftTm u)
        (fun δ ↦ (congrArg (fun X ↦ csTyFn X δ) hAB).symm.trans (csTyFn_wk σ A δ) |>.symm) h)
    (by
      rw [Category.assoc, t.over, u.over]
      exact hAB)

/-- Pointwise evaluation of a substituted term in `closedSmallNaturalModel`. -/
lemma csTmFn_wk {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ)
    {A : (closedSmallNaturalModel.{v}).Ty Γ} (t : (closedSmallNaturalModel.{v}).Tm Γ A) (δ : Δ) :
    csTmFn (t.wk σ) δ = cast (csTyFn_wk σ A δ).symm (csTmFn t (σ δ)) :=
  setTmFn_wk σ (closedSmallCumulativeLift.{v}.liftTm t) δ

/-- Pointwise evaluation of a cast term in `closedSmallNaturalModel`. -/
lemma csTmFn_cast {Γ : Type (v + 1)} {A B : (closedSmallNaturalModel.{v}).Ty Γ}
    (h : A = B) (t : (closedSmallNaturalModel.{v}).Tm Γ A) (γ : Γ) :
    csTmFn (t.cast h) γ = cast (congrArg (fun X ↦ csTyFn X γ) h) (csTmFn t γ) := by
  subst h
  rfl

/-- Characterize the value of a morphism into `closedSmallNaturalModel.ext Γ A` from its
projection and variable action. -/
lemma csExt_eq_of_var {Δ Γ : Type (v + 1)} {A : (closedSmallNaturalModel.{v}).Ty Γ}
    (f : Δ ⟶ (closedSmallNaturalModel.{v}).ext Γ A) (δ : Δ) (γ : Γ) (a : csTyFn A γ)
    (h1 : (f δ).fst = γ)
    (h2 : HEq (setTmFn ((closedSmallCumulativeLift.{v}.liftTm
      ((closedSmallNaturalModel.{v}).var Γ A)).wk f) δ) a) : f δ = ⟨γ, a⟩ := by
  rw [setTmFn_wk] at h2
  have hv : HEq (csTmFn ((closedSmallNaturalModel.{v}).var Γ A) (f δ)) (f δ).snd :=
    (heq_of_eq (csTmFn_var A (f δ))).trans (cast_heq _ _)
  exact sigma_mk_eq_c h1 (eq_of_heq ((cast_heq _ _).trans (hv.symm.trans ((cast_heq _ _).symm.trans
    h2))))

/-- Pointwise action of `closedSmallNaturalModel.sec`. -/
lemma csSec_apply {Γ : Type (v + 1)} {A : (closedSmallNaturalModel.{v}).Ty Γ}
    (a : (closedSmallNaturalModel.{v}).Tm Γ A) (γ : Γ) :
    (closedSmallNaturalModel.{v}).sec a γ = ⟨γ, csTmFn a γ⟩ := by
  refine csExt_eq_of_var _ γ γ (csTmFn a γ) (by
    have h := ConcreteCategory.congr_hom ((closedSmallNaturalModel.{v}).sec_proj a) γ
    exact h) ?_
  have hv : ((closedSmallCumulativeLift.{v}.liftTm ((closedSmallNaturalModel.{v}).var Γ A)).wk
      ((closedSmallNaturalModel.{v}).sec a)).cast (by
        rw [closedSmallCumulativeLift.{v}.liftTy_wk, (closedSmallNaturalModel.{v}).wkTy_sec_proj]) =
      closedSmallCumulativeLift.{v}.liftTm a := Tm.ext <| by
    rw [Tm.cast_val, Tm.wk_val]
    change uliftYoneda.{v + 2}.map ((closedSmallNaturalModel.{v}).sec a) ≫
        ((closedSmallNaturalModel.{v}).var Γ A).val ≫ closedSmallCumulativeLift.{v}.liftTmMor = _
    rw [← Category.assoc, (closedSmallNaturalModel.{v}).sec_var_val]
    rfl
  exact (cast_heq _ _).symm.trans ((heq_of_eq (setTmFn_cast _ _ γ).symm).trans
    (heq_of_eq (congrFun (congrArg setTmFn hv) γ)))

/-- Pointwise action of `closedSmallCumulativeLift.liftExtFrom` on `setMkExt`. -/
lemma csLiftExtFrom_mkExt {Γ : Type (v + 1)} (A : (closedSmallNaturalModel.{v}).Ty Γ)
    (γ : Γ) (a : csTyFn A γ) :
    closedSmallCumulativeLift.{v}.liftExtFrom Γ A
      (setMkExt (closedSmallCumulativeLift.{v}.liftTy A) γ a) = ⟨γ, a⟩ := by
  let p := setMkExt (closedSmallCumulativeLift.{v}.liftTy A) γ a
  refine csExt_eq_of_var _ p γ a (by
    have h := ConcreteCategory.congr_hom (closedSmallCumulativeLift.{v}.liftExtFrom_proj Γ A) p
    exact h) ?_
  have hv : ((closedSmallCumulativeLift.{v}.liftTm ((closedSmallNaturalModel.{v}).var Γ A)).wk
      (closedSmallCumulativeLift.{v}.liftExtFrom Γ A)).cast (by
        rw [closedSmallCumulativeLift.{v}.liftTy_wk, ← (closedSmallNaturalModel.{v}).wkTy_comp,
          closedSmallCumulativeLift.{v}.liftExtFrom_proj,
          closedSmallCumulativeLift.{v}.liftTy_wk]) =
      (setNaturalModel.{v}).var Γ (closedSmallCumulativeLift.{v}.liftTy A) := Tm.ext <| by
    rw [Tm.cast_val, Tm.wk_val]
    exact closedSmallCumulativeLift.{v}.liftExtFrom_var_val Γ A
  exact (cast_heq _ _).symm.trans ((heq_of_eq (setTmFn_cast _ _ p).symm).trans
    ((heq_of_eq (congrFun (congrArg setTmFn hv) p)).trans
      ((heq_of_eq (setTmFn_var _ γ a)).trans (cast_heq _ _))))

/-- Pointwise action of `closedSmallCumulativeLift.liftExtFrom`. -/
lemma csLiftExtFrom_apply {Γ : Type (v + 1)} (A : (closedSmallNaturalModel.{v}).Ty Γ)
    (p : (setNaturalModel.{v}).ext Γ (closedSmallCumulativeLift.{v}.liftTy A)) :
    closedSmallCumulativeLift.{v}.liftExtFrom Γ A p = ⟨setExtBase p, setExtVal p⟩ :=
  csLiftExtFrom_mkExt A (setExtBase p) (setExtVal p)

/-- Pointwise action of `closedSmallNaturalModel.liftSub`. -/
lemma csLiftSub_apply {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ)
    (A : (closedSmallNaturalModel.{v}).Ty Γ) (δ : Δ)
    (a : csTyFn ((closedSmallNaturalModel.{v}).wkTy σ A) δ) :
    (closedSmallNaturalModel.{v}).liftSub σ A ⟨δ, a⟩ = ⟨σ δ, cast (csTyFn_wk σ A δ) a⟩ := by
  let p : (closedSmallNaturalModel.{v}).ext Δ ((closedSmallNaturalModel.{v}).wkTy σ A) := ⟨δ, a⟩
  refine csExt_eq_of_var _ p (σ δ) (cast (csTyFn_wk σ A δ) a) (by
    have h := ConcreteCategory.congr_hom ((closedSmallNaturalModel.{v}).liftSub_proj σ A) p
    exact h) ?_
  have hty : (setNaturalModel.{v}).wkTy ((closedSmallNaturalModel.{v}).liftSub σ A)
      (closedSmallCumulativeLift.{v}.liftTy ((closedSmallNaturalModel.{v}).wkTy
        ((closedSmallNaturalModel.{v}).proj Γ A) A)) =
      closedSmallCumulativeLift.{v}.liftTy ((closedSmallNaturalModel.{v}).wkTy
        ((closedSmallNaturalModel.{v}).proj Δ ((closedSmallNaturalModel.{v}).wkTy σ A))
        ((closedSmallNaturalModel.{v}).wkTy σ A)) := by
    rw [closedSmallCumulativeLift.{v}.liftTy_wk, (closedSmallNaturalModel.{v}).wkTy_liftSub_proj]
  have hv : ((closedSmallCumulativeLift.{v}.liftTm ((closedSmallNaturalModel.{v}).var Γ A)).wk
      ((closedSmallNaturalModel.{v}).liftSub σ A)).cast hty =
      closedSmallCumulativeLift.{v}.liftTm
        ((closedSmallNaturalModel.{v}).var Δ ((closedSmallNaturalModel.{v}).wkTy σ A)) := Tm.ext <|
    by
      rw [Tm.cast_val, Tm.wk_val]
      change uliftYoneda.{v + 2}.map ((closedSmallNaturalModel.{v}).liftSub σ A) ≫
          ((closedSmallNaturalModel.{v}).var Γ A).val ≫ closedSmallCumulativeLift.{v}.liftTmMor = _
      rw [← Category.assoc, (closedSmallNaturalModel.{v}).liftSub_var_val]
      rfl
  exact (cast_heq _ _).symm.trans ((heq_of_eq (setTmFn_cast hty _ p).symm).trans
    ((heq_of_eq (congrFun (congrArg setTmFn hv) p)).trans
      ((heq_of_eq (csTmFn_var _ p)).trans ((cast_heq _ _).trans (cast_heq _ _).symm))))

/-- Pointwise action of `closedSmallNaturalModel.cons`. -/
lemma csCons_apply {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ)
    {A : (closedSmallNaturalModel.{v}).Ty Γ}
    (a : (closedSmallNaturalModel.{v}).Tm Δ ((closedSmallNaturalModel.{v}).wkTy σ A)) (δ : Δ) :
    (closedSmallNaturalModel.{v}).cons σ a δ = ⟨σ δ, cast (csTyFn_wk σ A δ) (csTmFn a δ)⟩ := by
  refine csExt_eq_of_var _ δ (σ δ) (cast (csTyFn_wk σ A δ) (csTmFn a δ)) (by
    have h := ConcreteCategory.congr_hom ((closedSmallNaturalModel.{v}).proj_cons σ a) δ
    exact h) ?_
  have hv : ((closedSmallCumulativeLift.{v}.liftTm ((closedSmallNaturalModel.{v}).var Γ A)).wk
      ((closedSmallNaturalModel.{v}).cons σ a)).cast (by
        rw [closedSmallCumulativeLift.{v}.liftTy_wk, ← (closedSmallNaturalModel.{v}).wkTy_comp,
          (closedSmallNaturalModel.{v}).proj_cons]) =
      closedSmallCumulativeLift.{v}.liftTm a := Tm.ext <| by
    rw [Tm.cast_val, Tm.wk_val]
    change uliftYoneda.{v + 2}.map ((closedSmallNaturalModel.{v}).cons σ a) ≫
        ((closedSmallNaturalModel.{v}).var Γ A).val ≫ closedSmallCumulativeLift.{v}.liftTmMor = _
    rw [← Category.assoc, (closedSmallNaturalModel.{v}).var_cons_val]
    rfl
  exact (cast_heq _ _).symm.trans ((heq_of_eq (setTmFn_cast _ _ δ).symm).trans
    ((heq_of_eq (congrFun (congrArg setTmFn hv) δ)).trans (cast_heq _ _).symm))

/-- Pointwise testing principle: two terms in `setNaturalModel` over equal types have equal `.val`
if they agree after pulling back along every constant morphism `PUnit ⟶ Γ`. -/
lemma setTm_val_eq_of_const_wk {Γ : Type (v + 1)} {A₁ A₂ : (setNaturalModel.{v}).Ty Γ}
    (hA : A₁ = A₂) (t₁ : (setNaturalModel.{v}).Tm Γ A₁) (t₂ : (setNaturalModel.{v}).Tm Γ A₂)
    (h : ∀ γ : Γ, (t₁.wk (TypeCat.ofHom fun _ : PUnit.{v + 2} ↦ γ)).val =
      (t₂.wk (TypeCat.ofHom fun _ : PUnit.{v + 2} ↦ γ)).val) : t₁.val = t₂.val := by
  subst hA
  refine setTm_val_ext rfl fun γ ↦ ?_
  have h' := congrFun (congrArg setTmFn (Tm.ext (h γ))) PUnit.unit
  rw [setTmFn_wk, setTmFn_wk] at h'
  exact eq_of_heq ((cast_heq _ _).symm.trans ((heq_of_eq h').trans (cast_heq _ _)))

/-- Heterogeneous equality between a term at `σ δ` and its cast substitution at `δ`. -/
lemma csTmFn_cast_wk_heq {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ)
    {A : (closedSmallNaturalModel.{v}).Ty Γ} {B : (closedSmallNaturalModel.{v}).Ty Δ}
    (h : (closedSmallNaturalModel.{v}).wkTy σ A = B)
    (t : (closedSmallNaturalModel.{v}).Tm Γ A) (δ : Δ) :
    HEq (csTmFn t (σ δ)) (csTmFn ((t.wk σ).cast h) δ) := by
  rw [csTmFn_cast, csTmFn_wk]
  exact ((cast_heq _ _).trans (cast_heq _ _)).symm

/-- Type-level naturality of `sec` under `liftSubEq` in `closedSmallNaturalModel`. -/
lemma csSec_liftSubEq_ty {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ)
    {A : (closedSmallNaturalModel.{v}).Ty Γ} {B : (closedSmallNaturalModel.{v}).Ty Δ}
    (h : (closedSmallNaturalModel.{v}).wkTy σ A = B) (a : (closedSmallNaturalModel.{v}).Tm Γ A)
    (P : (closedSmallNaturalModel.{v}).Ty ((closedSmallNaturalModel.{v}).ext Γ A)) :
    (closedSmallNaturalModel.{v}).wkTy σ
        ((closedSmallNaturalModel.{v}).wkTy ((closedSmallNaturalModel.{v}).sec a) P) =
      (closedSmallNaturalModel.{v}).wkTy ((closedSmallNaturalModel.{v}).sec ((a.wk σ).cast h))
        ((closedSmallNaturalModel.{v}).wkTy ((closedSmallNaturalModel.{v}).liftSubEq σ h) P) :=
  (closedSmallNaturalModel.{v}).wkTy_eq_of_comp_eq
    ((closedSmallNaturalModel.{v}).sec_liftSubEq σ h a ((a.wk σ).cast h) rfl).symm P

/-- Compatibility of `liftTy` on `P[sec a]` with `castExt ≫ liftExtFrom`. -/
lemma csWkTy_sec_liftExtFrom {Γ : Type (v + 1)}
    {A : (closedSmallNaturalModel.{v}).Ty Γ} {B : (setNaturalModel.{v}).Ty Γ}
    (hAB : closedSmallCumulativeLift.{v}.liftTy A = B)
    (P : (closedSmallNaturalModel.{v}).Ty ((closedSmallNaturalModel.{v}).ext Γ A))
    (a : (closedSmallNaturalModel.{v}).Tm Γ A) :
    closedSmallCumulativeLift.{v}.liftTy ((closedSmallNaturalModel.{v}).wkTy
        ((closedSmallNaturalModel.{v}).sec a) P) =
      (setNaturalModel.{v}).wkTy ((setNaturalModel.{v}).sec
        ((closedSmallCumulativeLift.{v}.liftTm a).cast hAB))
        ((setNaturalModel.{v}).wkTy ((setNaturalModel.{v}).castExt hAB.symm ≫
          closedSmallCumulativeLift.{v}.liftExtFrom Γ A)
          (closedSmallCumulativeLift.{v}.liftTy P)) :=
  closedSmallCumulativeLift.{v}.wkTy_sec_liftExtCast hAB P rfl

/-- Compatibility of `sec ≫ liftSub ≫ liftExtFrom` across `closedSmallCumulativeLift`. -/
lemma csSec_liftSub_liftExtFrom {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ)
    {A : (closedSmallNaturalModel.{v}).Ty Γ}
    (a : (closedSmallNaturalModel.{v}).Tm Δ ((closedSmallNaturalModel.{v}).wkTy σ A)) :
    (setNaturalModel.{v}).sec ((closedSmallCumulativeLift.{v}.liftTm a).cast
      (closedSmallCumulativeLift.{v}.liftTy_wk σ A).symm) ≫
      (setNaturalModel.{v}).liftSub σ (closedSmallCumulativeLift.{v}.liftTy A) ≫
      closedSmallCumulativeLift.{v}.liftExtFrom Γ A =
      (closedSmallNaturalModel.{v}).sec a ≫ (closedSmallNaturalModel.{v}).liftSub σ A :=
  (closedSmallNaturalModel.{v}).ext_hom
    (by
      rw [Category.assoc, Category.assoc, closedSmallCumulativeLift.{v}.liftExtFrom_proj,
        (setNaturalModel.{v}).liftSub_proj, (setNaturalModel.{v}).sec_proj_assoc, Category.assoc,
        (closedSmallNaturalModel.{v}).liftSub_proj, (closedSmallNaturalModel.{v}).sec_proj_assoc])
    (closedSmallCumulativeLift.{v}.isPullback_lift.hom_ext
      (by
        simp only [CategoryTheory.Functor.map_comp, Category.assoc,
          closedSmallCumulativeLift.{v}.liftExtFrom_var_val, (setNaturalModel.{v}).liftSub_var_val,
          (setNaturalModel.{v}).sec_var_val, Tm.cast_val]
        rw [← Category.assoc (uliftYoneda.{v + 2}.map ((closedSmallNaturalModel.{v}).liftSub σ A)),
          (closedSmallNaturalModel.{v}).liftSub_var_val,
          ← Category.assoc (uliftYoneda.{v + 2}.map ((closedSmallNaturalModel.{v}).sec a)),
          (closedSmallNaturalModel.{v}).sec_var_val]
        rfl)
      (by
        rw [Category.assoc, ((closedSmallNaturalModel.{v}).var Γ A).over, Category.assoc,
          ((closedSmallNaturalModel.{v}).var Γ A).over]
        change uliftYoneda.{v + 2}.map _ ≫ uliftYoneda.{v + 2}.map _ ≫ A =
          uliftYoneda.{v + 2}.map _ ≫ uliftYoneda.{v + 2}.map _ ≫ A
        rw [← Category.assoc, ← CategoryTheory.Functor.map_comp,
          ← Category.assoc (uliftYoneda.{v + 2}.map ((closedSmallNaturalModel.{v}).sec a ≫ _)),
          ← CategoryTheory.Functor.map_comp]
        refine congrArg (fun τ ↦ uliftYoneda.{v + 2}.map τ ≫ A) ?_
        rw [Category.assoc, Category.assoc, closedSmallCumulativeLift.{v}.liftExtFrom_proj,
          (setNaturalModel.{v}).liftSub_proj, (setNaturalModel.{v}).sec_proj_assoc, Category.assoc,
          (closedSmallNaturalModel.{v}).liftSub_proj,
          (closedSmallNaturalModel.{v}).sec_proj_assoc]))

private lemma pi_eq_of_eq_c {X₁ X₂ : Type (v + 1)} (eX : X₁ = X₂) {Y₁ : X₁ → Type (v + 1)}
    {Y₂ : X₂ → Type (v + 1)} (eY : ∀ x, Y₁ x = Y₂ (cast eX x)) : (∀ x, Y₁ x) = (∀ y, Y₂ y) := by
  subst eX
  exact congrArg (fun Y : X₁ → Type (v + 1) ↦ ∀ x, Y x) (funext eY)

private lemma sigma_eq_of_eq_c {X₁ X₂ : Type (v + 1)} (eX : X₁ = X₂) {Y₁ : X₁ → Type (v + 1)}
    {Y₂ : X₂ → Type (v + 1)} (eY : ∀ x, Y₁ x = Y₂ (cast eX x)) : (Σ x, Y₁ x) = (Σ y, Y₂ y) := by
  subst eX
  exact congrArg (fun Y : X₁ → Type (v + 1) ↦ Σ x, Y x) (funext eY)

private lemma pi_heq_app_c {X₁ X₂ : Type (v + 1)} (eX : X₁ = X₂) {Y₁ : X₁ → Type (v + 1)}
    {Y₂ : X₂ → Type (v + 1)} (eY : ∀ x, Y₁ x = Y₂ (cast eX x)) {g₁ : ∀ x, Y₁ x} {g₂ : ∀ y, Y₂ y}
    (hg : HEq g₁ g₂) (x : X₁) : HEq (g₂ (cast eX x)) (g₁ x) := by
  subst eX
  have h : Y₁ = Y₂ := funext eY
  subst h
  cases eq_of_heq hg
  rfl

private lemma sigma_fst_of_heq_c {X₁ X₂ : Type (v + 1)} (eX : X₁ = X₂) {Y₁ : X₁ → Type (v + 1)}
    {Y₂ : X₂ → Type (v + 1)} (eY : ∀ x, Y₁ x = Y₂ (cast eX x)) {q₁ : Σ x, Y₁ x} {q₂ : Σ y, Y₂ y}
    (hq : HEq q₁ q₂) : cast eX.symm q₂.fst = q₁.fst := by
  subst eX
  have h : Y₁ = Y₂ := funext eY
  subst h
  cases eq_of_heq hq
  rfl

private lemma sigma_snd_of_heq_c {X₁ X₂ : Type (v + 1)} (eX : X₁ = X₂) {Y₁ : X₁ → Type (v + 1)}
    {Y₂ : X₂ → Type (v + 1)} (eY : ∀ x, Y₁ x = Y₂ (cast eX x)) {q₁ : Σ x, Y₁ x} {q₂ : Σ y, Y₂ y}
    (hq : HEq q₁ q₂) : HEq q₂.snd q₁.snd := by
  subst eX
  have h : Y₁ = Y₂ := funext eY
  subst h
  cases eq_of_heq hq
  rfl

private lemma csLiftSub_ty {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ)
    (A : (closedSmallNaturalModel.{v}).Ty Γ)
    (B : (closedSmallNaturalModel.{v}).Ty ((closedSmallNaturalModel.{v}).ext Γ A)) (δ : Δ)
    (a : csTyFn ((closedSmallNaturalModel.{v}).wkTy σ A) δ) :
    csTyFn ((closedSmallNaturalModel.{v}).wkTy ((closedSmallNaturalModel.{v}).liftSub σ A) B)
      (⟨δ, a⟩ : (closedSmallNaturalModel.{v}).ext Δ ((closedSmallNaturalModel.{v}).wkTy σ A)) =
      csTyFn B ⟨σ δ, cast (csTyFn_wk σ A δ) a⟩ :=
  (csTyFn_wk ((closedSmallNaturalModel.{v}).liftSub σ A) B
      (⟨δ, a⟩ : (closedSmallNaturalModel.{v}).ext Δ _)).trans
    (congrArg (fun p ↦ csTyFn B p) (csLiftSub_apply σ A δ a))

end FiberEngine

section ClosedSmallPiSigmaId

private noncomputable def csPiTy {Γ : Type (v + 1)} (A : (closedSmallNaturalModel.{v}).Ty Γ)
    (B : (closedSmallNaturalModel.{v}).Ty ((closedSmallNaturalModel.{v}).ext Γ A)) :
    (closedSmallNaturalModel.{v}).Ty Γ :=
  mkClosedSmallTy fun γ ↦
    ⟨∀ a : csTyFn A γ, csTyFn B ⟨γ, a⟩,
      pi_mem_closedSmallTypes (csTyFn_mem A γ) fun a ↦ csTyFn_mem B ⟨γ, a⟩⟩

private lemma csPiTy_wk {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ) (A : (closedSmallNaturalModel.{v}).Ty Γ)
    (B : (closedSmallNaturalModel.{v}).Ty ((closedSmallNaturalModel.{v}).ext Γ A)) :
    (closedSmallNaturalModel.{v}).wkTy σ (csPiTy A B) =
      csPiTy ((closedSmallNaturalModel.{v}).wkTy σ A)
        ((closedSmallNaturalModel.{v}).wkTy ((closedSmallNaturalModel.{v}).liftSub σ A) B) :=
  csTy_ext fun δ ↦ (csTyFn_wk σ _ δ).trans
    (pi_eq_of_eq_c (csTyFn_wk σ A δ).symm fun a ↦
      ((congrArg (fun x ↦ csTyFn B ⟨σ δ, x⟩) (cast_cast _ _ _)).symm.trans
        (csLiftSub_ty σ A B δ (cast (csTyFn_wk σ A δ).symm a)).symm))

/-- Strict dependent product (`Π`) structure on `closedSmallNaturalModel`. -/
noncomputable def closedSmallPiStructure : (closedSmallNaturalModel.{v}).PiStructure where
  pi := csPiTy
  pi_wk := csPiTy_wk
  equiv A B :=
    { toFun := fun f ↦ mkCsTm B fun p ↦ csTmFn f p.fst p.snd
      invFun := fun b ↦ mkCsTm (csPiTy A B) fun γ a ↦ csTmFn b ⟨γ, a⟩
      left_inv := fun f ↦ Tm.ext <| csTm_val_ext rfl fun γ ↦ funext fun a ↦
        (congrFun (csTmFn_mkCsTm (csPiTy A B) _ γ) a).trans (csTmFn_mkCsTm B _ ⟨γ, a⟩)
      right_inv := fun b ↦ Tm.ext <| csTm_val_ext rfl fun p ↦
        (csTmFn_mkCsTm B _ p).trans (congrFun (csTmFn_mkCsTm (csPiTy A B) _ p.fst) p.snd) }
  app_wk_val σ A B f := csTm_wk_val_ext ((closedSmallNaturalModel.{v}).liftSub σ A) _ _ rfl
    fun p ↦ by
      have h1 : csTmFn (mkCsTm B fun q ↦ csTmFn f q.fst q.snd)
          ((closedSmallNaturalModel.{v}).liftSub σ A p) =
          csTmFn f ((closedSmallNaturalModel.{v}).liftSub σ A p).fst
            ((closedSmallNaturalModel.{v}).liftSub σ A p).snd := csTmFn_mkCsTm B _ _
      have h2 : csTmFn (mkCsTm ((closedSmallNaturalModel.{v}).wkTy
          ((closedSmallNaturalModel.{v}).liftSub σ A) B)
          fun q ↦ csTmFn ((f.wk σ).cast (csPiTy_wk σ A B)) q.fst q.snd) p =
          csTmFn ((f.wk σ).cast (csPiTy_wk σ A B)) p.fst p.snd := csTmFn_mkCsTm _ _ p
      change cast _ (csTmFn (mkCsTm B _) _) = csTmFn (mkCsTm _ _) p
      rw [h1, h2]
      exact eq_of_heq ((cast_heq _ _).trans ((congr_arg_heq (fun q ↦ csTmFn f q.fst q.snd)
        (csLiftSub_apply σ A p.fst p.snd)).trans (pi_heq_app_c (csTyFn_wk σ A p.fst)
        (csLiftSub_ty σ A B p.fst) (csTmFn_cast_wk_heq σ (csPiTy_wk σ A B) f p.fst).symm p.snd)))

/-- Fiberwise characterization of dependent products in `closedSmallNaturalModel`. -/
@[simp] lemma csTyFn_pi {Γ : Type (v + 1)} (A : (closedSmallNaturalModel.{v}).Ty Γ)
    (B : (closedSmallNaturalModel.{v}).Ty ((closedSmallNaturalModel.{v}).ext Γ A)) (γ : Γ) :
    csTyFn (closedSmallPiStructure.{v}.pi A B) γ = ∀ a : csTyFn A γ, csTyFn B ⟨γ, a⟩ := by rfl

private lemma csLiftExtFrom_fib {Γ : Type (v + 1)} (A : (closedSmallNaturalModel.{v}).Ty Γ)
    (B : (closedSmallNaturalModel.{v}).Ty ((closedSmallNaturalModel.{v}).ext Γ A)) (γ : Γ)
    (a : csTyFn A γ) :
    csTyFn B ⟨γ, a⟩ = setTyFn ((setNaturalModel.{v}).wkTy
      (closedSmallCumulativeLift.{v}.liftExtFrom Γ A) (closedSmallCumulativeLift.{v}.liftTy B))
      (setMkExt (closedSmallCumulativeLift.{v}.liftTy A) γ a) :=
  ((congrFun (setTyFn_wk (closedSmallCumulativeLift.{v}.liftExtFrom Γ A) _) _).trans
    (congrArg (fun p ↦ csTyFn B p) (csLiftExtFrom_mkExt A γ a))).symm

private lemma csLiftTy_pi_eq {Γ : Type (v + 1)} (A : (closedSmallNaturalModel.{v}).Ty Γ)
    (B : (closedSmallNaturalModel.{v}).Ty ((closedSmallNaturalModel.{v}).ext Γ A)) :
    closedSmallCumulativeLift.{v}.liftTy (closedSmallPiStructure.pi A B) =
      setPiStructure.pi (closedSmallCumulativeLift.{v}.liftTy A)
        ((setNaturalModel.{v}).wkTy (closedSmallCumulativeLift.{v}.liftExtFrom Γ A)
          (closedSmallCumulativeLift.{v}.liftTy B)) := setTy_ext fun γ ↦ by
  rw [setTyFn_pi]
  exact pi_eq_of_eq_c rfl (csLiftExtFrom_fib A B γ)

/-- Strict `CumulativePi` compatibility of `closedSmallCumulativeLift`. -/
theorem closedSmallCumulativePi :
    CumulativePi closedSmallCumulativeLift.{v} closedSmallPiStructure.{v} setPiStructure.{v} where
  liftTy_pi := csLiftTy_pi_eq
  liftTm_app_val {Γ} {A} {B} f := by
    let A₁ := closedSmallCumulativeLift.{v}.liftTy A
    let B₁ := (setNaturalModel.{v}).wkTy (closedSmallCumulativeLift.{v}.liftExtFrom Γ A)
      (closedSmallCumulativeLift.{v}.liftTy B)
    have hpi := csLiftTy_pi_eq A B
    refine setTm_wk_val_ext (closedSmallCumulativeLift.{v}.liftExtFrom Γ A) _ _
      (fun p ↦ (congrFun (setTyFn_wk (closedSmallCumulativeLift.{v}.liftExtFrom Γ A) _) p).symm)
      fun p ↦ ?_
    rw [setTmFn_pi_app]
    have hf : HEq (csTmFn f (setExtBase p))
        (cast (setTyFn_pi A₁ B₁ (setExtBase p))
          (setTmFn ((closedSmallCumulativeLift.{v}.liftTm f).cast hpi) (setExtBase p))) :=
      ((cast_heq _ _).trans ((heq_of_eq (setTmFn_cast hpi _ (setExtBase p))).trans
        (cast_heq _ _))).symm
    change cast _ (csTmFn (closedSmallPiStructure.app f) _) = _
    rw [show csTmFn (closedSmallPiStructure.app f)
      (closedSmallCumulativeLift.{v}.liftExtFrom Γ A p) = _ from csTmFn_mkCsTm B _ _]
    exact eq_of_heq ((cast_heq _ _).trans ((congr_arg_heq (fun q ↦ csTmFn f q.fst q.snd)
      (csLiftExtFrom_apply A p)).trans ((pi_heq_app_c rfl (csLiftExtFrom_fib A B (setExtBase p))
        hf (setExtVal p)).symm)))

private noncomputable def csSigmaTy {Γ : Type (v + 1)} (A : (closedSmallNaturalModel.{v}).Ty Γ)
    (B : (closedSmallNaturalModel.{v}).Ty ((closedSmallNaturalModel.{v}).ext Γ A)) :
    (closedSmallNaturalModel.{v}).Ty Γ :=
  mkClosedSmallTy fun γ ↦
    ⟨Σ a : csTyFn A γ, csTyFn B ⟨γ, a⟩,
      sigma_mem_closedSmallTypes (csTyFn_mem A γ) fun a ↦ csTyFn_mem B ⟨γ, a⟩⟩

private lemma csSigmaTy_wk {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ)
    (A : (closedSmallNaturalModel.{v}).Ty Γ)
    (B : (closedSmallNaturalModel.{v}).Ty ((closedSmallNaturalModel.{v}).ext Γ A)) :
    (closedSmallNaturalModel.{v}).wkTy σ (csSigmaTy A B) =
      csSigmaTy ((closedSmallNaturalModel.{v}).wkTy σ A)
        ((closedSmallNaturalModel.{v}).wkTy ((closedSmallNaturalModel.{v}).liftSub σ A) B) :=
  csTy_ext fun δ ↦ (csTyFn_wk σ _ δ).trans
    (sigma_eq_of_eq_c (csTyFn_wk σ A δ).symm fun a ↦
      ((congrArg (fun x ↦ csTyFn B ⟨σ δ, x⟩) (cast_cast _ _ _)).symm.trans
        (csLiftSub_ty σ A B δ (cast (csTyFn_wk σ A δ).symm a)).symm))

private lemma csSigma_fst_wk {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ)
    (A : (closedSmallNaturalModel.{v}).Ty Γ)
    (B : (closedSmallNaturalModel.{v}).Ty ((closedSmallNaturalModel.{v}).ext Γ A))
    (p : (closedSmallNaturalModel.{v}).Tm Γ (csSigmaTy A B)) :
    uliftYoneda.{v + 2}.map σ ≫ (mkCsTm A fun γ ↦ (csTmFn p γ).fst).val =
      (mkCsTm ((closedSmallNaturalModel.{v}).wkTy σ A) fun δ ↦
        (csTmFn ((p.wk σ).cast (csSigmaTy_wk σ A B)) δ).fst).val :=
  csTm_wk_val_ext σ _ _ rfl fun δ ↦ by
    rw [csTmFn_mkCsTm, csTmFn_mkCsTm]
    exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).symm.trans
      (heq_of_eq (sigma_fst_of_heq_c (csTyFn_wk σ A δ) (csLiftSub_ty σ A B δ)
        (csTmFn_cast_wk_heq σ (csSigmaTy_wk σ A B) p δ).symm))))

/-- Dependent sum (`Σ`) structure on `closedSmallNaturalModel`. -/
noncomputable def closedSmallSigmaStructure : (closedSmallNaturalModel.{v}).SigmaStructure where
  sigma := csSigmaTy
  sigma_wk := csSigmaTy_wk
  equiv A B :=
    { toFun := fun p ↦
        let a := mkCsTm A fun γ ↦ (csTmFn p γ).fst
        ⟨a, mkCsTm _ fun γ ↦ cast (by
            rw [csTyFn_wk, csSec_apply, csTmFn_mkCsTm]
            rfl) (csTmFn p γ).snd⟩
      invFun := fun ⟨a, b⟩ ↦ mkCsTm (csSigmaTy A B) fun γ ↦
        ⟨csTmFn a γ, cast (by
            rw [csTyFn_wk, csSec_apply]
            rfl) (csTmFn b γ)⟩
      left_inv := fun p ↦ Tm.ext <| csTm_val_ext rfl fun γ ↦ by
        refine (csTmFn_mkCsTm (csSigmaTy A B) _ γ).trans ?_
        refine sigma_mk_eq_c (csTmFn_mkCsTm A _ γ) ?_
        have h2 := csTmFn_mkCsTm ((closedSmallNaturalModel.{v}).wkTy
          ((closedSmallNaturalModel.{v}).sec (mkCsTm A fun γ ↦ (csTmFn p γ).fst)) B)
          (fun γ ↦ cast (by
            rw [csTyFn_wk, csSec_apply, csTmFn_mkCsTm]
            rfl) (csTmFn p γ).snd) γ
        exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans
          ((heq_of_eq h2).trans (cast_heq _ _))))
      right_inv := fun ⟨a, b⟩ ↦ by
        let q := mkCsTm (csSigmaTy A B) fun γ' ↦
          ⟨csTmFn a γ', cast (by
            rw [csTyFn_wk, csSec_apply]
            rfl) (csTmFn b γ')⟩
        have hq (γ : _) : csTmFn q γ = ⟨csTmFn a γ, cast (by
            rw [csTyFn_wk, csSec_apply]
            rfl) (csTmFn b γ)⟩ := csTmFn_mkCsTm (csSigmaTy A B) _ γ
        have ha : mkCsTm A (fun γ ↦ (csTmFn q γ).fst) = a :=
          Tm.ext <| csTm_val_ext rfl fun γ ↦
            (csTmFn_mkCsTm A _ γ).trans (congrArg Sigma.fst (hq γ))
        refine Sigma.ext ha ?_
        have hstep : ∀ {x y : (closedSmallNaturalModel.{v}).Tm _ A} (_ : x = y)
            (u : (closedSmallNaturalModel.{v}).Tm _
              ((closedSmallNaturalModel.{v}).wkTy ((closedSmallNaturalModel.{v}).sec x) B))
            (v : (closedSmallNaturalModel.{v}).Tm _
              ((closedSmallNaturalModel.{v}).wkTy ((closedSmallNaturalModel.{v}).sec y) B)),
            (∀ γ, HEq (csTmFn u γ) (csTmFn v γ)) → HEq u v := by
          rintro _ _ rfl _ _ huv
          exact heq_of_eq (Tm.ext <| csTm_val_ext rfl fun γ ↦ eq_of_heq (huv γ))
        refine hstep ha _ b fun γ ↦ ?_
        have h1 := csTmFn_mkCsTm ((closedSmallNaturalModel.{v}).wkTy
          ((closedSmallNaturalModel.{v}).sec (mkCsTm A fun γ' ↦ (csTmFn q γ').fst)) B)
          (fun γ' ↦ cast (by
            rw [csTyFn_wk, csSec_apply, csTmFn_mkCsTm]
            rfl) (csTmFn q γ').snd) γ
        have h2 : HEq (csTmFn q γ).snd (csTmFn b γ) := by
          rw [hq γ]
          exact cast_heq _ _
        exact (heq_of_eq h1).trans ((cast_heq _ _).trans h2) }
  fst_wk_val := csSigma_fst_wk
  snd_wk_val σ A B p := by
    let fst₁ := mkCsTm A fun γ ↦ (csTmFn p γ).fst
    let fst₂ := mkCsTm ((closedSmallNaturalModel.{v}).wkTy σ A) fun δ ↦
      (csTmFn ((p.wk σ).cast (csSigmaTy_wk σ A B)) δ).fst
    have hfst : fst₁.wk σ = fst₂ := Tm.ext (csSigma_fst_wk σ A B p)
    have hty : (closedSmallNaturalModel.{v}).wkTy σ
        ((closedSmallNaturalModel.{v}).wkTy ((closedSmallNaturalModel.{v}).sec fst₁) B) =
        (closedSmallNaturalModel.{v}).wkTy ((closedSmallNaturalModel.{v}).sec fst₂)
          ((closedSmallNaturalModel.{v}).wkTy ((closedSmallNaturalModel.{v}).liftSub σ A) B) := by
      rw [(closedSmallNaturalModel.{v}).wkTy_sec_liftSub, hfst]
    refine csTm_wk_val_ext σ _ _ hty fun δ ↦ ?_
    have h1 := csTmFn_mkCsTm ((closedSmallNaturalModel.{v}).wkTy
      ((closedSmallNaturalModel.{v}).sec fst₁) B) (fun γ ↦ cast (by
        rw [csTyFn_wk, csSec_apply, csTmFn_mkCsTm]
        rfl) (csTmFn p γ).snd) (σ δ)
    have h2 := csTmFn_mkCsTm ((closedSmallNaturalModel.{v}).wkTy
      ((closedSmallNaturalModel.{v}).sec fst₂)
      ((closedSmallNaturalModel.{v}).wkTy ((closedSmallNaturalModel.{v}).liftSub σ A) B))
      (fun δ' ↦ cast (by
        have hmk := csTmFn_mkCsTm ((closedSmallNaturalModel.{v}).wkTy σ A)
          (fun δ'' ↦ (csTmFn ((p.wk σ).cast (csSigmaTy_wk σ A B)) δ'').fst) δ'
        exact (csTyFn_wk _ _ δ').trans (congrArg (fun q ↦ csTyFn _ q)
          ((csSec_apply fst₂ δ').trans (congrArg (Sigma.mk δ') hmk))) |>.symm)
        (csTmFn ((p.wk σ).cast (csSigmaTy_wk σ A B)) δ').snd) δ
    dsimp only [Equiv.coe_fn_mk]
    exact (congrArg (cast _) h1).trans ((eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans
      ((sigma_snd_of_heq_c (csTyFn_wk σ A δ) (csLiftSub_ty σ A B δ)
        (csTmFn_cast_wk_heq σ (csSigmaTy_wk σ A B) p δ).symm).trans
        (cast_heq _ _).symm)))).trans h2.symm)

private lemma csLiftTy_sigma {Γ : Type (v + 1)} (A : (closedSmallNaturalModel.{v}).Ty Γ)
    (B : (closedSmallNaturalModel.{v}).Ty ((closedSmallNaturalModel.{v}).ext Γ A)) :
    closedSmallCumulativeLift.{v}.liftTy (closedSmallSigmaStructure.sigma A B) =
      setSigmaStructure.sigma (closedSmallCumulativeLift.{v}.liftTy A)
        ((setNaturalModel.{v}).wkTy (closedSmallCumulativeLift.{v}.liftExtFrom Γ A)
          (closedSmallCumulativeLift.{v}.liftTy B)) := setTy_ext fun γ ↦ by
  rw [setTyFn_sigma]
  exact sigma_eq_of_eq_c rfl (csLiftExtFrom_fib A B γ)

private lemma csLiftTm_fst {Γ : Type (v + 1)} {A : (closedSmallNaturalModel.{v}).Ty Γ}
    {B : (closedSmallNaturalModel.{v}).Ty ((closedSmallNaturalModel.{v}).ext Γ A)}
    (p : (closedSmallNaturalModel.{v}).Tm Γ (closedSmallSigmaStructure.sigma A B)) :
    closedSmallCumulativeLift.{v}.liftTm (closedSmallSigmaStructure.fst p) =
      setSigmaStructure.fst ((closedSmallCumulativeLift.{v}.liftTm p).cast (csLiftTy_sigma A B)) :=
  Tm.ext <| setTm_val_ext rfl fun γ ↦ by
    rw [setTmFn_sigma_fst]
    have hp : HEq (csTmFn p γ) (cast (setTyFn_sigma _ _ γ)
        (setTmFn ((closedSmallCumulativeLift.{v}.liftTm p).cast (csLiftTy_sigma A B)) γ)) :=
      ((cast_heq _ _).trans ((heq_of_eq (setTmFn_cast (csLiftTy_sigma A B) _ γ)).trans
        (cast_heq _ _))).symm
    exact (csTmFn_mkCsTm A _ γ).trans (sigma_fst_of_heq_c rfl (csLiftExtFrom_fib A B γ) hp).symm

/-- Strict `CumulativeSigma` compatibility of `closedSmallCumulativeLift`. -/
theorem closedSmallCumulativeSigma :
    CumulativeSigma closedSmallCumulativeLift.{v} closedSmallSigmaStructure.{v}
      setSigmaStructure.{v} where
  liftTy_sigma := csLiftTy_sigma
  liftTm_fst := csLiftTm_fst
  liftTm_snd_val {Γ} {A} {B} p := by
    have hty : closedSmallCumulativeLift.{v}.liftTy ((closedSmallNaturalModel.{v}).wkTy
        ((closedSmallNaturalModel.{v}).sec (closedSmallSigmaStructure.fst p)) B) =
        (setNaturalModel.{v}).wkTy ((setNaturalModel.{v}).sec (setSigmaStructure.fst
          ((closedSmallCumulativeLift.{v}.liftTm p).cast (csLiftTy_sigma A B))))
          ((setNaturalModel.{v}).wkTy (closedSmallCumulativeLift.{v}.liftExtFrom Γ A)
            (closedSmallCumulativeLift.{v}.liftTy B)) := by
      rw [← csLiftTm_fst p, ← (setNaturalModel.{v}).wkTy_comp,
        closedSmallCumulativeLift.{v}.sec_liftExtFrom, closedSmallCumulativeLift.{v}.liftTy_wk]
    refine setTm_val_ext hty fun γ ↦ ?_
    have hp : HEq (csTmFn p γ) (cast (setTyFn_sigma _ _ γ)
        (setTmFn ((closedSmallCumulativeLift.{v}.liftTm p).cast (csLiftTy_sigma A B)) γ)) :=
      ((cast_heq _ _).trans ((heq_of_eq (setTmFn_cast (csLiftTy_sigma A B) _ γ)).trans
        (cast_heq _ _))).symm
    exact eq_of_heq ((cast_heq _ _).trans (((heq_of_eq (csTmFn_mkCsTm _ _ γ)).trans
      (cast_heq _ _)).trans ((sigma_snd_of_heq_c rfl (csLiftExtFrom_fib A B γ) hp).symm.trans
        (setTmFn_sigma_snd_heq _ γ).symm)))

private lemma eq_iff_cast_eq_c {α β : Type (v + 1)} (e : α = β) (x y : α) :
    (x = y) = (cast e x = cast e y) := by
  subst e
  rfl

/-- Formation and reflexivity for identity types on `closedSmallNaturalModel`. -/
noncomputable def closedSmallIdFormation : (closedSmallNaturalModel.{v}).IdFormation where
  idTy A a b := mkClosedSmallTy fun γ ↦
    ⟨ULift.{v + 1, 0} (PLift (csTmFn a γ = csTmFn b γ)),
      id_mem_closedSmallTypes (csTyFn_mem A γ) _ _⟩
  idTy_wk σ A a b := csTy_ext fun δ ↦ (csTyFn_wk σ _ δ).trans <| by
    change ULift.{v + 1, 0} (PLift (csTmFn a (σ δ) = csTmFn b (σ δ))) =
      ULift.{v + 1, 0} (PLift (csTmFn (a.wk σ) δ = csTmFn (b.wk σ) δ))
    rw [csTmFn_wk, csTmFn_wk]
    exact congrArg (ULift.{v + 1, 0} ∘ PLift) (eq_iff_cast_eq_c _ _ _)
  refl _ := mkCsTm _ fun _ ↦ ULift.up (PLift.up rfl)
  refl_wk_val σ A a := csTm_wk_val_ext σ _ _ (by
      refine csTy_ext fun δ ↦ (csTyFn_wk σ _ δ).trans ?_
      change ULift.{v + 1, 0} (PLift (csTmFn a (σ δ) = csTmFn a (σ δ))) =
        ULift.{v + 1, 0} (PLift (csTmFn (a.wk σ) δ = csTmFn (a.wk σ) δ))
      rw [csTmFn_wk]
      exact congrArg (ULift.{v + 1, 0} ∘ PLift) (eq_iff_cast_eq_c _ _ _))
    fun _ ↦ @Subsingleton.elim _ (by
      change Subsingleton (ULift.{v + 1, 0} (PLift _))
      infer_instance) _ _

/-- Extensional/UIP identity structure (`ULift (PLift (a = b))`, with `indId` given by `cast`) on
`closedSmallNaturalModel`. -/
noncomputable def closedSmallIdStructure : (closedSmallNaturalModel.{v}).IdStructure where
  toIdFormation := closedSmallIdFormation.{v}
  indId {Γ} {A} a P d x p := mkCsTm _ fun γ ↦
    have hsec : closedSmallIdFormation.basedSub a a (closedSmallIdFormation.refl a) γ =
        closedSmallIdFormation.basedSub a x p γ := by
      have hp (y : (closedSmallNaturalModel.{v}).Tm Γ A)
          (q : (closedSmallNaturalModel.{v}).Tm Γ (closedSmallIdFormation.idTy A a y)) :
          (closedSmallIdFormation.basedSub a y q γ).fst = ⟨γ, csTmFn y γ⟩ := by
        have h := ConcreteCategory.congr_hom (closedSmallIdFormation.basedSub_proj a y q) γ
        exact h.trans (csSec_apply y γ)
      have hsub (r : (closedSmallNaturalModel.{v}).ext Γ A) :
          Subsingleton (csTyFn (closedSmallIdFormation.basedFam a) r) := by
        change Subsingleton (ULift.{v + 1, 0} (PLift _))
        infer_instance
      exact sigma_mk_eq_c ((hp a _).trans ((congrArg (Sigma.mk γ)
        (csTmFn p γ).down.down).trans (hp x p).symm)) (@Subsingleton.elim _ (hsub _) _ _)
    cast (by
      rw [csTyFn_wk, csTyFn_wk]
      exact congrArg (fun q ↦ csTyFn P q) hsec) (csTmFn d γ)
  indId_refl _ _ _ := Tm.ext <| csTm_val_ext rfl fun γ ↦ by
    rw [csTmFn_mkCsTm]
    rfl
  indId_wk_val {Δ Γ} σ {A} a P d x p := csTm_wk_val_ext σ _ _
      ((closedSmallNaturalModel.{v}).wkTy_eq_of_comp_eq
        (closedSmallIdFormation.basedSub_liftBasedCtx σ a x p).symm P) fun δ ↦ by
    rw [csTmFn_mkCsTm, csTmFn_mkCsTm]
    exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans
      ((csTmFn_cast_wk_heq σ _ d δ).trans (cast_heq _ _).symm)))

/-- Fiberwise characterization of dependent sums in `closedSmallNaturalModel`. -/
@[simp] lemma csTyFn_sigma {Γ : Type (v + 1)} (A : (closedSmallNaturalModel.{v}).Ty Γ)
    (B : (closedSmallNaturalModel.{v}).Ty ((closedSmallNaturalModel.{v}).ext Γ A)) (γ : Γ) :
    csTyFn (closedSmallSigmaStructure.{v}.sigma A B) γ =
      Σ a : csTyFn A γ, csTyFn B ⟨γ, a⟩ := by rfl

/-- Fiberwise characterization of identity types in `closedSmallNaturalModel`. -/
@[simp] lemma csTyFn_idTy {Γ : Type (v + 1)} (A : (closedSmallNaturalModel.{v}).Ty Γ)
    (a b : (closedSmallNaturalModel.{v}).Tm Γ A) (γ : Γ) :
    csTyFn (closedSmallIdStructure.{v}.idTy A a b) γ =
      ULift.{v + 1, 0} (PLift (csTmFn a γ = csTmFn b γ)) := by rfl

private lemma indId_val_of_eq_refl {M : NaturalModel.{v + 2, v + 1, v + 2} (Type (v + 1))}
    (ι : M.IdStructure) {Γ : Type (v + 1)} {A : M.Ty Γ} {a x : M.Tm Γ A}
    (P : M.Ty (ι.basedCtx a)) (d : M.Tm Γ (M.wkTy (ι.basedSub a a (ι.refl a)) P))
    (p : M.Tm Γ (ι.idTy A a x)) (hax : a = x)
    (hp : p = (ι.refl a).cast (by rw [hax])) : (ι.indId a P d x p).val = d.val := by
  subst hax
  subst hp
  rw [Tm.cast_rfl, ι.indId_refl]

/-- Strict `CumulativeId` compatibility of `closedSmallCumulativeLift`. -/
theorem closedSmallCumulativeId :
    CumulativeId closedSmallCumulativeLift.{v} closedSmallIdStructure.{v} setIdStructure.{v} where
  liftTy_idTy A a b := setTy_ext fun γ ↦ (setTyFn_idTy (closedSmallCumulativeLift.{v}.liftTy A)
    (closedSmallCumulativeLift.{v}.liftTm a) (closedSmallCumulativeLift.{v}.liftTm b) γ).symm
  liftTm_refl_val {Γ} {A} a :=
    have hid : closedSmallCumulativeLift.{v}.liftTy (closedSmallIdStructure.idTy A a a) =
        setIdStructure.idTy (closedSmallCumulativeLift.{v}.liftTy A)
          (closedSmallCumulativeLift.{v}.liftTm a) (closedSmallCumulativeLift.{v}.liftTm a) :=
      setTy_ext fun γ ↦ (setTyFn_idTy (closedSmallCumulativeLift.{v}.liftTy A)
        (closedSmallCumulativeLift.{v}.liftTm a) (closedSmallCumulativeLift.{v}.liftTm a) γ).symm
    setTm_val_ext hid fun γ ↦ @Subsingleton.elim _ (setId_fiber_subsingleton _ _ γ) _ _
  liftTm_indId_val {Γ} {A} a P d x p := by
    let M₀ := closedSmallNaturalModel.{v}
    let M₁ := setNaturalModel.{v}
    let L := closedSmallCumulativeLift.{v}
    have hid (Θ : Type (v + 1)) (X : M₀.Ty Θ) (u v : M₀.Tm Θ X) :
        L.liftTy (closedSmallIdStructure.idTy X u v) =
          setIdStructure.idTy (L.liftTy X) (L.liftTm u) (L.liftTm v) :=
      setTy_ext fun θ ↦ (setTyFn_idTy (L.liftTy X) (L.liftTm u) (L.liftTm v) θ).symm
    let hFam := L.liftTy_basedFam closedSmallIdStructure.toIdFormation
      setIdStructure.toIdFormation a (hid _ _ _ _)
    let τ := L.liftBasedCtxMor closedSmallIdStructure.toIdFormation
      setIdStructure.toIdFormation a hFam
    have hSub (y : M₀.Tm Γ A) (q : M₀.Tm Γ (closedSmallIdStructure.idTy A a y)) :
        setIdStructure.basedSub (L.liftTm a) (L.liftTm y) ((L.liftTm q).cast (hid Γ A a y)) ≫ τ =
          closedSmallIdStructure.basedSub a y q := by
      have hp : (setIdStructure.basedSub (L.liftTm a) (L.liftTm y)
          ((L.liftTm q).cast (hid Γ A a y)) ≫ τ) ≫ M₀.proj _ _ =
          closedSmallIdStructure.basedSub a y q ≫ M₀.proj _ _ := by
        change (setIdStructure.basedSub (L.liftTm a) (L.liftTm y) _ ≫
            M₁.castExt hFam.symm ≫ M₁.liftSub (L.liftExtFrom Γ A) _ ≫ L.liftExtFrom _ _) ≫
            M₀.proj _ _ = _
        rw [Category.assoc, Category.assoc, Category.assoc, L.liftExtFrom_proj, M₁.liftSub_proj,
          M₁.castExt_proj_assoc, setIdStructure.basedSub_proj_assoc, L.sec_liftExtFrom,
          closedSmallIdStructure.basedSub_proj]
      refine M₀.ext_hom hp (L.isPullback_lift.hom_ext ?_ ?_)
      · change uliftYoneda.{v + 2}.map (setIdStructure.basedSub (L.liftTm a) (L.liftTm y) _ ≫
            M₁.castExt hFam.symm ≫ M₁.liftSub (L.liftExtFrom Γ A) _ ≫ L.liftExtFrom _ _) ≫
            (M₀.var _ _).val ≫ L.liftTmMor = _
        simp only [CategoryTheory.Functor.map_comp, Category.assoc]
        rw [L.liftExtFrom_var_val, M₁.liftSub_var_val, M₁.castExt_var_val,
          setIdStructure.basedSub_var_val, Tm.cast_val,
          ← Category.assoc (uliftYoneda.{v + 2}.map (closedSmallIdStructure.basedSub a y q)),
          closedSmallIdStructure.basedSub_var_val]
        rfl
      · rw [Category.assoc, (M₀.var _ _).over, Category.assoc, (M₀.var _ _).over]
        exact (M₀.wkTy_comp _ _ _).symm.trans
          ((congrArg (fun ρ ↦ M₀.wkTy ρ _) hp).trans (M₀.wkTy_comp _ _ _))
    refine setTm_val_eq_of_const_wk (by rw [← M₁.wkTy_comp, hSub x p, L.liftTy_wk]) _ _ fun γ ↦ ?_
    let σ : PUnit.{v + 2} ⟶ Γ := TypeCat.ofHom fun _ ↦ γ
    have hLwk := congrArg (· ≫ L.liftTmMor) (closedSmallIdStructure.indId_wk_val σ a P d x p)
    have hRwk := setIdStructure.indId_wk_val σ (L.liftTm a) (M₁.wkTy τ (L.liftTy P))
      ((L.liftTm d).cast (L.wkTy_basedSub_liftBasedCtxMor closedSmallIdStructure.toIdFormation
        setIdStructure.toIdFormation a P hFam (setTm_val_ext (hid Γ A a a) fun γ' ↦
          @Subsingleton.elim _ (setId_fiber_subsingleton _ _ γ') _ _)))
      (L.liftTm x) ((L.liftTm p).cast (hid Γ A a x))
    have hax : a.wk σ = x.wk σ := Tm.ext <| csTm_val_ext rfl fun _ ↦
      (csTmFn ((p.wk σ).cast (closedSmallIdStructure.idTy_wk σ A a x)) PUnit.unit).down.down
    have hp_refl : (p.wk σ).cast (closedSmallIdStructure.idTy_wk σ A a x) =
        (closedSmallIdStructure.refl (a.wk σ)).cast (by rw [hax]) := Tm.ext <| csTm_val_ext rfl
      fun _ ↦ @Subsingleton.elim _ (by
        change Subsingleton (ULift.{v + 1, 0} (PLift _))
        infer_instance) _ _
    have hax₁ : (L.liftTm a).wk σ = (L.liftTm x).wk σ := Tm.ext <| by
      change (L.liftTm (a.wk σ)).val = (L.liftTm (x.wk σ)).val
      rw [hax]
    have hp₁_refl : (((L.liftTm p).cast (hid Γ A a x)).wk σ).cast (setIdStructure.idTy_wk σ _ _ _) =
        (setIdStructure.refl ((L.liftTm a).wk σ)).cast (by rw [hax₁]) :=
      Tm.ext <| setTm_val_ext rfl fun _ ↦ @Subsingleton.elim _ (setId_fiber_subsingleton _ _ _) _ _
    change (uliftYoneda.{v + 2}.map σ ≫ (closedSmallIdStructure.indId a P d x p).val) ≫
        L.liftTmMor = _
    rw [hLwk, Tm.wk_val, hRwk, indId_val_of_eq_refl closedSmallIdStructure _ _ _ hax hp_refl,
      indId_val_of_eq_refl setIdStructure _ _ _ hax₁ hp₁_refl]
    rfl

/-- Bundled strict `CumulativeConnectives` (`Π`, `Σ`, `Id`) witness on
`closedSmallCumulativeLift`. -/
theorem closedSmallCumulativeConnectives :
    CumulativeConnectives closedSmallCumulativeLift.{v}
      closedSmallPiStructure.{v} closedSmallSigmaStructure.{v} closedSmallIdStructure.{v}
      setPiStructure.{v} setSigmaStructure.{v} setIdStructure.{v} where
  toCumulativePi := closedSmallCumulativePi.{v}
  toCumulativeSigma := closedSmallCumulativeSigma.{v}
  toCumulativeId := closedSmallCumulativeId.{v}

/-- `closedSmallCumulativeLift.liftTy` commutes strictly with non-dependent arrows `arr`. -/
lemma csLiftTy_arr {Γ : Type (v + 1)} (A B : (closedSmallNaturalModel.{v}).Ty Γ) :
    closedSmallCumulativeLift.{v}.liftTy (closedSmallPiStructure.arr A B) =
      setPiStructure.arr (closedSmallCumulativeLift.{v}.liftTy A)
        (closedSmallCumulativeLift.{v}.liftTy B) := closedSmallCumulativePi.liftTy_arr A B

/-- `closedSmallCumulativeLift.liftTy` commutes strictly with non-dependent products `prod`. -/
lemma csLiftTy_prod {Γ : Type (v + 1)} (A B : (closedSmallNaturalModel.{v}).Ty Γ) :
    closedSmallCumulativeLift.{v}.liftTy (closedSmallSigmaStructure.prod A B) =
      setSigmaStructure.prod (closedSmallCumulativeLift.{v}.liftTy A)
        (closedSmallCumulativeLift.{v}.liftTy B) := by
  change closedSmallCumulativeLift.{v}.liftTy (closedSmallSigmaStructure.sigma A _) =
    setSigmaStructure.sigma _ _
  rw [closedSmallCumulativeSigma.liftTy_sigma, closedSmallCumulativeLift.{v}.liftTy_wk,
    ← (closedSmallNaturalModel.{v}).wkTy_comp, closedSmallCumulativeLift.{v}.liftExtFrom_proj,
    closedSmallCumulativeLift.{v}.liftTy_wk]

private lemma csLiftTm_app_arr_val {Γ : Type (v + 1)} {A B : (closedSmallNaturalModel.{v}).Ty Γ}
    (f : (closedSmallNaturalModel.{v}).Tm Γ (closedSmallPiStructure.arr A B)) :
    uliftYoneda.{v + 2}.map (closedSmallCumulativeLift.{v}.liftExtFrom Γ A) ≫
        (closedSmallCumulativeLift.{v}.liftTm (closedSmallPiStructure.app f)).val =
      (setPiStructure.app ((closedSmallCumulativeLift.{v}.liftTm f).cast
        (csLiftTy_arr A B))).val := by
  have hcongr : ∀ {Y₁ Y₂ : (setNaturalModel.{v}).Ty ((setNaturalModel.{v}).ext Γ
      (closedSmallCumulativeLift.{v}.liftTy A))} (_ : Y₁ = Y₂)
      {u₁ : (setNaturalModel.{v}).Tm Γ (setPiStructure.pi _ Y₁)}
      {u₂ : (setNaturalModel.{v}).Tm Γ (setPiStructure.pi _ Y₂)} (_ : u₁.val = u₂.val),
      (setPiStructure.app u₁).val = (setPiStructure.app u₂).val := by
    rintro _ _ rfl _ _ hu
    rw [Tm.ext hu]
  refine (closedSmallCumulativePi.liftTm_app_val f).trans (hcongr ?_ rfl)
  rw [closedSmallCumulativeLift.{v}.liftTy_wk, ← (closedSmallNaturalModel.{v}).wkTy_comp,
    closedSmallCumulativeLift.{v}.liftExtFrom_proj, closedSmallCumulativeLift.{v}.liftTy_wk]

/-- `closedSmallCumulativeLift.liftTm` commutes strictly with non-dependent application `appArr`. -/
lemma csLiftTm_appArr_val {Γ : Type (v + 1)} {A B : (closedSmallNaturalModel.{v}).Ty Γ}
    (f : (closedSmallNaturalModel.{v}).Tm Γ (closedSmallPiStructure.arr A B))
    (a : (closedSmallNaturalModel.{v}).Tm Γ A) :
    (closedSmallCumulativeLift.{v}.liftTm (closedSmallPiStructure.appArr f a)).val =
      (setPiStructure.appArr ((closedSmallCumulativeLift.{v}.liftTm f).cast (csLiftTy_arr A B))
        (closedSmallCumulativeLift.{v}.liftTm a)).val := by
  change (uliftYoneda.{v + 2}.map ((closedSmallNaturalModel.{v}).sec a) ≫
      (closedSmallPiStructure.app f).val) ≫ closedSmallCumulativeLift.{v}.liftTmMor =
    uliftYoneda.{v + 2}.map ((setNaturalModel.{v}).sec (closedSmallCumulativeLift.{v}.liftTm a)) ≫
      (setPiStructure.app ((closedSmallCumulativeLift.{v}.liftTm f).cast (csLiftTy_arr A B))).val
  rw [← closedSmallCumulativeLift.{v}.sec_liftExtFrom a, CategoryTheory.Functor.map_comp,
    Category.assoc, Category.assoc]
  exact congrArg (uliftYoneda.{v + 2}.map _ ≫ ·) (csLiftTm_app_arr_val f)

/-- `closedSmallCumulativeLift.liftTm` commutes strictly with `compFunc`. -/
lemma csLiftTm_compFunc_val {Γ : Type (v + 1)} {A B D : (closedSmallNaturalModel.{v}).Ty Γ}
    (g : (closedSmallNaturalModel.{v}).Tm Γ (closedSmallPiStructure.arr B D))
    (f : (closedSmallNaturalModel.{v}).Tm Γ (closedSmallPiStructure.arr A B)) :
    (closedSmallCumulativeLift.{v}.liftTm (closedSmallPiStructure.compFunc g f)).val =
      (setPiStructure.compFunc
        ((closedSmallCumulativeLift.{v}.liftTm g).cast (csLiftTy_arr B D))
        ((closedSmallCumulativeLift.{v}.liftTm f).cast (csLiftTy_arr A B))).val := by
  refine congrArg Tm.val (show ((closedSmallCumulativeLift.{v}.liftTm
      (closedSmallPiStructure.compFunc g f)).cast (csLiftTy_arr A D)) =
      setPiStructure.compFunc ((closedSmallCumulativeLift.{v}.liftTm g).cast (csLiftTy_arr B D))
        ((closedSmallCumulativeLift.{v}.liftTm f).cast (csLiftTy_arr A B)) from
    setArr_ext fun γ a ↦ ?_)
  let σ : PUnit.{v + 2} ⟶ Γ := TypeCat.ofHom fun _ ↦ γ
  let aTm : (closedSmallNaturalModel.{v}).Tm PUnit.{v + 2}
      ((closedSmallNaturalModel.{v}).wkTy σ A) := mkCsTm _ fun _ ↦
    cast (csTyFn_wk σ A PUnit.unit).symm a
  let a₁ := (closedSmallCumulativeLift.{v}.liftTm aTm).cast
    (closedSmallCumulativeLift.{v}.liftTy_wk σ A).symm
  have h1 : setPiStructure.appArr
      (((closedSmallCumulativeLift.{v}.liftTm (closedSmallPiStructure.compFunc g f)).cast
        (csLiftTy_arr A D)).wk σ |>.cast (setPiStructure.arr_wk σ _ _)) a₁ =
      setPiStructure.appArr
        (((setPiStructure.compFunc ((closedSmallCumulativeLift.{v}.liftTm g).cast
            (csLiftTy_arr B D))
          ((closedSmallCumulativeLift.{v}.liftTm f).cast (csLiftTy_arr A B))).wk σ).cast
          (setPiStructure.arr_wk σ _ _)) a₁ := by
    rw [setPiStructure.compFunc_wk, setPiStructure.appArr_compFunc]
    refine Tm.ext ?_
    have hL' := csLiftTm_appArr_val
      (((closedSmallPiStructure.compFunc g f).wk σ).cast (closedSmallPiStructure.arr_wk σ A D)) aTm
    rw [closedSmallPiStructure.compFunc_wk, closedSmallPiStructure.appArr_compFunc,
      csLiftTm_appArr_val] at hL'
    refine (setPiStructure.appArr_val_congr (closedSmallCumulativeLift.{v}.liftTy_wk σ A)
      (closedSmallCumulativeLift.{v}.liftTy_wk σ D) (by
        change (uliftYoneda.{v + 2}.map σ ≫ (closedSmallPiStructure.compFunc g f).val) ≫
            closedSmallCumulativeLift.{v}.liftTmMor = _
        rw [closedSmallPiStructure.compFunc_wk_val]
        rfl) rfl).trans (hL'.symm.trans
      (setPiStructure.appArr_val_congr (closedSmallCumulativeLift.{v}.liftTy_wk σ B).symm
        (closedSmallCumulativeLift.{v}.liftTy_wk σ D).symm rfl
        ((csLiftTm_appArr_val ((f.wk σ).cast (closedSmallPiStructure.arr_wk σ A B)) aTm).trans
          (setPiStructure.appArr_val_congr (closedSmallCumulativeLift.{v}.liftTy_wk σ A).symm
            (closedSmallCumulativeLift.{v}.liftTy_wk σ B).symm rfl rfl))))
  have hpt := congrFun (congrArg setTmFn h1) PUnit.unit
  rw [setTmFn_appArr, setTmFn_appArr, setArrFn_wk, setArrFn_wk] at hpt
  have ha_eq : cast (congrFun (setTyFn_wk σ (closedSmallCumulativeLift.{v}.liftTy A)) PUnit.unit)
      (setTmFn a₁ PUnit.unit) = a :=
    eq_of_heq ((cast_heq _ _).trans ((heq_of_eq (setTmFn_cast _ _ _)).trans ((cast_heq _ _).trans
      ((heq_of_eq (csTmFn_mkCsTm _ _ _)).trans (cast_heq _ _)))))
  rw [ha_eq] at hpt
  exact eq_of_heq ((cast_heq _ _).symm.trans ((heq_of_eq hpt).trans (cast_heq _ _)))

/-- `closedSmallCumulativeLift.liftTm` commutes strictly with `idFunc`. -/
lemma csLiftTm_idFunc_val {Γ : Type (v + 1)} (A : (closedSmallNaturalModel.{v}).Ty Γ) :
    (closedSmallCumulativeLift.{v}.liftTm (closedSmallPiStructure.idFunc A)).val =
      (setPiStructure.idFunc (closedSmallCumulativeLift.{v}.liftTy A)).val := by
  refine congrArg Tm.val (show ((closedSmallCumulativeLift.{v}.liftTm
      (closedSmallPiStructure.idFunc A)).cast (csLiftTy_arr A A)) =
      setPiStructure.idFunc (closedSmallCumulativeLift.{v}.liftTy A) from setArr_ext fun γ a ↦ ?_)
  let σ : PUnit.{v + 2} ⟶ Γ := TypeCat.ofHom fun _ ↦ γ
  let aTm : (closedSmallNaturalModel.{v}).Tm PUnit.{v + 2}
      ((closedSmallNaturalModel.{v}).wkTy σ A) := mkCsTm _ fun _ ↦
    cast (csTyFn_wk σ A PUnit.unit).symm a
  let a₁ := (closedSmallCumulativeLift.{v}.liftTm aTm).cast
    (closedSmallCumulativeLift.{v}.liftTy_wk σ A).symm
  have h1 : setPiStructure.appArr
      (((closedSmallCumulativeLift.{v}.liftTm (closedSmallPiStructure.idFunc A)).cast
        (csLiftTy_arr A A)).wk σ |>.cast (setPiStructure.arr_wk σ _ _)) a₁ = a₁ := Tm.ext <| by
    have hL := csLiftTm_appArr_val (((closedSmallPiStructure.idFunc A).wk σ).cast
      (closedSmallPiStructure.arr_wk σ A A)) aTm
    rw [closedSmallPiStructure.idFunc_wk, closedSmallPiStructure.appArr_idFunc] at hL
    exact (setPiStructure.appArr_val_congr (closedSmallCumulativeLift.{v}.liftTy_wk σ A)
      (closedSmallCumulativeLift.{v}.liftTy_wk σ A) (by
        change (uliftYoneda.{v + 2}.map σ ≫ (closedSmallPiStructure.idFunc A).val) ≫
            closedSmallCumulativeLift.{v}.liftTmMor = _
        rw [closedSmallPiStructure.idFunc_wk_val]
        rfl) rfl).trans hL.symm
  have hpt := congrFun (congrArg setTmFn h1) PUnit.unit
  rw [setTmFn_appArr, setArrFn_wk] at hpt
  have ha_eq : cast (congrFun (setTyFn_wk σ (closedSmallCumulativeLift.{v}.liftTy A)) PUnit.unit)
      (setTmFn a₁ PUnit.unit) = a :=
    eq_of_heq ((cast_heq _ _).trans ((heq_of_eq (setTmFn_cast _ _ _)).trans ((cast_heq _ _).trans
      ((heq_of_eq (csTmFn_mkCsTm _ _ _)).trans (cast_heq _ _)))))
  rw [ha_eq] at hpt
  rw [setArrFn_idFunc]
  exact eq_of_heq ((cast_heq _ _).symm.trans ((heq_of_eq hpt).trans
    ((heq_of_eq (setTmFn_cast _ _ _)).trans ((cast_heq _ _).trans
      ((heq_of_eq (csTmFn_mkCsTm _ _ _)).trans (cast_heq _ _))))))

/-- `closedSmallCumulativeLift.liftTy` commutes strictly with `htpyArr`. -/
lemma csLiftTy_htpyArr {Γ : Type (v + 1)} {A B : (closedSmallNaturalModel.{v}).Ty Γ}
    (f g : (closedSmallNaturalModel.{v}).Tm Γ (closedSmallPiStructure.arr A B)) :
    closedSmallCumulativeLift.{v}.liftTy
      (htpyArr closedSmallPiStructure closedSmallIdStructure f g) =
      htpyArr setPiStructure setIdStructure
        ((closedSmallCumulativeLift.{v}.liftTm f).cast (csLiftTy_arr A B))
        ((closedSmallCumulativeLift.{v}.liftTm g).cast (csLiftTy_arr A B)) := by
  change closedSmallCumulativeLift.{v}.liftTy
      (closedSmallPiStructure.pi A (closedSmallIdStructure.idTy _ _ _)) =
    setPiStructure.pi _ (setIdStructure.idTy _ _ _)
  rw [closedSmallCumulativePi.liftTy_pi]
  refine congrArg (setPiStructure.pi (closedSmallCumulativeLift.{v}.liftTy A)) ?_
  rw [closedSmallCumulativeId.liftTy_idTy, setIdStructure.idTy_wk]
  refine setIdStructure.idTy_congr ?_ (csLiftTm_app_arr_val f) (csLiftTm_app_arr_val g)
  rw [closedSmallCumulativeLift.{v}.liftTy_wk, ← (closedSmallNaturalModel.{v}).wkTy_comp,
    closedSmallCumulativeLift.{v}.liftExtFrom_proj, closedSmallCumulativeLift.{v}.liftTy_wk]

end ClosedSmallPiSigmaId

end NaturalModel

end PaperLib.CategoryTheory
