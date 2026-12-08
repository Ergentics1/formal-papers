module

public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import PaperLib.SetTheory.Descriptive.EOne
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Setoid.Partition
public import Mathlib.SetTheory.Cardinal.Basic

import PaperLib.GroupTheory.Semigroup.InverseQuotient
import PaperLib.GroupTheory.Semigroup.TransformationGreen

/-!
# Unit-Regular Monoids, Transformation $\mathcal{J}$/$\mathcal{D}$, and Transversals

This module develops surjective homomorphic preservation of regularity and unique inverses, the
theory of unit-regular elements and unit-regular monoids, kernel transversals and the collapse vs.
range-deficiency cardinals of arbitrary maps, Green's $\mathcal{J}$ and $\mathcal{D}$ relations and
D'Alarcao's unit-regularity theorem on `(Function.End X)ᵐᵒᵖ`, and concrete `[Nontrivial]`
separation witnesses:

1. **Surjective homomorphic images (`Semigroup`, `MulEquiv`)**: preservation of
   `Semigroup.IsRegular` along surjective `S →ₙ* T` (`Semigroup.IsRegular.of_surjective`),
   preservation/reflection of `Semigroup.HasUniqueInverses` under `MulEquiv` and `MulOpposite`, and
   preservation of `Semigroup.HasUniqueInverses` along surjective `S →ₙ* T` via
   `Con.instInverseSemigroupQuotient` and `Con.ker` (`Semigroup.HasUniqueInverses.of_surjective`).
2. **Unit-regular elements and monoids (`Monoid`, `MulEquiv`, root)**: `Monoid.IsUnitRegularElem`
   and `Monoid.IsUnitRegular`, unit/idempotent/group criteria, functoriality under monoid
   homomorphisms and surjective images, and invariance under `MulEquiv`, `MulOpposite`, and binary
   products.
3. **Kernel transversals, collapse cardinal, and range-deficiency cardinal (`Setoid`,
   `Function`)**: characterizations of `Setoid.IsTransversal` (imported from
   `PaperLib.SetTheory.Descriptive.EOne`) via `Set.BijOn (Quotient.mk r)`,
   canonical transversal `Set.range Quotient.out`, invariance of complement cardinalities across
   transversals (`Setoid.IsTransversal.cardinal_compl_eq`), `Function.collapseCard`,
   `Function.deficitCard`, transversal criterion for `f ∘ g ∘ f = f`, equality on finite equipotent
   types, and strict separation whenever `Cardinal.mk X ≠ Cardinal.mk Y` or either type is
   infinite.
4. **Full transformation monoid `(Function.End X)ᵐᵒᵖ`**: cardinal-of-range characterizations of
   `GreenJLE`, `GreenJ`, and `GreenD` (`GreenD = GreenJ` on `(Function.End X)ᵐᵒᵖ` for any type
   `X`), the elementwise unit-regularity criterion `collapseCard α = deficitCard α`, and D'Alarcao's
   theorem `Monoid.IsUnitRegular (Function.End X)ᵐᵒᵖ ↔ Finite X`.
5. **Concrete `[Nontrivial]` separation witnesses**: `(Function.End (Fin 2))ᵐᵒᵖ` is unit-regular,
   `(Function.End ℕ)ᵐᵒᵖ` is regular but not unit-regular, and `WithOne (Multiplicative (ZMod 3))`
   is a finite commutative inverse monoid that is regular yet fails unit-regularity.

## Main declarations

- `Semigroup.IsRegular.of_surjective`, `MulEquiv.hasUniqueInverses_iff`,
  `Semigroup.hasUniqueInverses_op_iff`, `Semigroup.HasUniqueInverses.of_surjective`.
- `Monoid.IsUnitRegularElem`, `Monoid.isUnitRegularElem_iff_exists_isUnit`,
  `Monoid.IsUnitRegularElem.isVonNeumannRegularElem`, `IsUnit.isUnitRegularElem`,
  `IsIdempotentElem.isUnitRegularElem`, `Monoid.IsUnitRegularElem.map`,
  `MulEquiv.isUnitRegularElem_iff`, `Monoid.isUnitRegularElem_op_iff`,
  `Monoid.isUnitRegularElem_prod_iff`, `Monoid.IsUnitRegular`, `Monoid.IsUnitRegular.isRegular`,
  `Monoid.IsUnitRegular.of_surjective`, `MulEquiv.isUnitRegular_iff`,
  `Monoid.isUnitRegular_op_iff`, `Monoid.isUnitRegular_prod_iff`, `Group.isUnitRegular`.
- `Setoid.isTransversal_iff_existsUnique_rel`,
  `Setoid.isTransversal_iff_bijOn_mk`, `Setoid.isTransversal_range_out`,
  `Setoid.IsTransversal.cardinal_compl_eq`, `Function.collapseCard`,
  `Function.collapseCard_eq_cardinal_compl`, `Function.deficitCard`,
  `Function.range_comp_isTransversal_ker`, `Function.collapseCard_eq_deficitCard_of_finite`,
  `Function.exists_collapseCard_ne_deficitCard`.
- `Semigroup.endOp_greenJLE_iff_card_range_le`, `Semigroup.endOp_greenJ_iff_card_range_eq`,
  `Semigroup.endOp_greenD_iff_card_range_eq`, `Semigroup.endOp_greenD_iff_greenJ`,
  `Semigroup.isUnitRegularElem_endOp_iff_collapseCard_eq_deficitCard`,
  `Semigroup.isUnitRegular_endOp_iff_finite`.
- `Semigroup.isUnitRegular_endOp_fin2`,
  `Semigroup.isRegular_endOp_nat_and_not_isUnitRegular`,
  `Semigroup.withOne_zmod3_isRegular_and_not_isUnitRegular`.
-/

@[expose] public section

/-! ### 1. Surjective Homomorphic Images -/

namespace Semigroup

section SurjectiveImages

/-- Every surjective multiplicative homomorphism preserves semigroup regularity. -/
theorem IsRegular.of_surjective {S T : Type*} [Semigroup S] [Semigroup T]
    (hS : IsRegular S) (f : S →ₙ* T) (hf : Function.Surjective f) : IsRegular T :=
  fun b ↦ let ⟨a, ha⟩ := hf b; ha ▸ (hS a).map f

end SurjectiveImages

end Semigroup

namespace MulEquiv

section UniqueInversesEquiv

private lemma hasUniqueInverses_of_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (hS : Semigroup.HasUniqueInverses S) : Semigroup.HasUniqueInverses T := by
  intro b
  obtain ⟨x, hx, huniq⟩ := hS (e.symm b)
  refine ⟨e x, ?_, fun y hy ↦ ?_⟩
  · simpa only [e.apply_symm_apply] using e.isSemigroupInverse_iff.mpr hx
  · have hinv : IsSemigroupInverse (e.symm b) (e.symm y) :=
      e.symm.isSemigroupInverse_iff.mpr hy
    exact (e.apply_symm_apply y).symm.trans (congrArg e (huniq (e.symm y) hinv))

/-- Multiplicative equivalences preserve and reflect `Semigroup.HasUniqueInverses`. -/
theorem hasUniqueInverses_iff {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    Semigroup.HasUniqueInverses S ↔ Semigroup.HasUniqueInverses T :=
  ⟨hasUniqueInverses_of_mulEquiv e, hasUniqueInverses_of_mulEquiv e.symm⟩

end UniqueInversesEquiv

end MulEquiv

namespace Semigroup

section SurjectiveUniqueInverses

/-- Passing to `MulOpposite` preserves and reflects `Semigroup.HasUniqueInverses`. -/
theorem hasUniqueInverses_op_iff {S : Type*} [Semigroup S] :
    HasUniqueInverses Sᵐᵒᵖ ↔ HasUniqueInverses S := by
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨b, hb, huniq⟩ := h (MulOpposite.op a)
    refine ⟨b.unop, isSemigroupInverse_op_iff.mp (by simpa only [MulOpposite.op_unop] using hb),
      fun y hy ↦ ?_⟩
    have hop : MulOpposite.op y = b := huniq (MulOpposite.op y) (isSemigroupInverse_op_iff.mpr hy)
    exact MulOpposite.op_injective (hop.trans (MulOpposite.op_unop b).symm)
  · obtain ⟨b, hb, huniq⟩ := h a.unop
    refine ⟨MulOpposite.op b,
      by simpa only [MulOpposite.op_unop] using isSemigroupInverse_op_iff.mpr hb, fun y hy ↦ ?_⟩
    have hunop : y.unop = b :=
      huniq y.unop (isSemigroupInverse_op_iff.mp (by simpa only [MulOpposite.op_unop] using hy))
    exact MulOpposite.unop_injective hunop

/-- Every surjective multiplicative homomorphism preserves `Semigroup.HasUniqueInverses` (the
homomorphic image of an inverse semigroup is an inverse semigroup). -/
theorem HasUniqueInverses.of_surjective {S T : Type*} [Semigroup S] [Semigroup T]
    (hS : HasUniqueInverses S) (f : S →ₙ* T) (hf : Function.Surjective f) :
    HasUniqueInverses T := by
  let : InverseSemigroup S := hS.toInverseSemigroup
  let : InverseSemigroup (Con.ker f).Quotient := Con.instInverseSemigroupQuotient (Con.ker f)
  let e : (Con.ker f).Quotient ≃* T :=
    { Setoid.quotientKerEquivOfSurjective f hf with
      map_mul' := fun q₁ q₂ ↦ Con.induction_on₂ q₁ q₂ fun x y ↦ map_mul f x y }
  exact (MulEquiv.hasUniqueInverses_iff e).mp
    (InverseSemigroup.hasUniqueInverses (Con.ker f).Quotient)

end SurjectiveUniqueInverses

end Semigroup

/-! ### 2. Unit-Regular Elements and Monoids -/

namespace Monoid

section UnitRegularElems

/-- An element $a$ of a monoid $M$ is *unit-regular* if there exists a unit $u \in M^\times$
such that $a u a = a$. -/
def IsUnitRegularElem {M : Type*} [Monoid M] (a : M) : Prop :=
  ∃ u : Mˣ, a * (u : M) * a = a

/-- Definitional unfolding of `Monoid.IsUnitRegularElem`. -/
lemma isUnitRegularElem_def {M : Type*} [Monoid M] (a : M) :
    IsUnitRegularElem a = ∃ u : Mˣ, a * (u : M) * a = a := rfl

/-- Characterization of `Monoid.IsUnitRegularElem`. -/
@[simp, grind =]
theorem isUnitRegularElem_iff {M : Type*} [Monoid M] {a : M} :
    IsUnitRegularElem a ↔ ∃ u : Mˣ, a * (u : M) * a = a := Iff.rfl

/-- An element $a \in M$ is unit-regular iff there exists $u \in M$ with `IsUnit u` and
$a u a = a$. -/
theorem isUnitRegularElem_iff_exists_isUnit {M : Type*} [Monoid M] {a : M} :
    IsUnitRegularElem a ↔ ∃ u : M, IsUnit u ∧ a * u * a = a :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨u, u.isUnit, hu⟩, fun ⟨_, ⟨u, rfl⟩, hu⟩ ↦ ⟨u, hu⟩⟩

/-- Every unit-regular element of a monoid is von Neumann regular. -/
theorem IsUnitRegularElem.isVonNeumannRegularElem {M : Type*} [Monoid M] {a : M}
    (ha : IsUnitRegularElem a) : IsVonNeumannRegularElem a :=
  let ⟨u, hu⟩ := ha; ⟨u, hu⟩

/-- Every unit of a monoid is unit-regular. -/
theorem _root_.IsUnit.isUnitRegularElem {M : Type*} [Monoid M] {a : M} (ha : IsUnit a) :
    IsUnitRegularElem a :=
  let ⟨u, hu⟩ := ha; ⟨u⁻¹, by rw [← hu, Units.mul_inv, one_mul]⟩

/-- Every idempotent element of a monoid is unit-regular (via the identity unit $1$). -/
theorem _root_.IsIdempotentElem.isUnitRegularElem {M : Type*} [Monoid M] {e : M}
    (he : IsIdempotentElem e) : IsUnitRegularElem e :=
  ⟨1, by rw [Units.val_one, mul_one, he.eq]⟩

/-- Every monoid homomorphism preserves `Monoid.IsUnitRegularElem`. -/
theorem IsUnitRegularElem.map {M N F : Type*} [Monoid M] [Monoid N] [FunLike F M N]
    [MonoidHomClass F M N] (f : F) {a : M} (ha : IsUnitRegularElem a) :
    IsUnitRegularElem (f a) := by
  obtain ⟨u, hu⟩ := ha
  refine isUnitRegularElem_iff_exists_isUnit.mpr ⟨f u, u.isUnit.map f, ?_⟩
  rw [← map_mul, ← map_mul, hu]

end UnitRegularElems

end Monoid

namespace MulEquiv

section UnitRegularEquiv

/-- Multiplicative equivalences of monoids preserve and reflect `Monoid.IsUnitRegularElem`. -/
theorem isUnitRegularElem_iff {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N) {a : M} :
    Monoid.IsUnitRegularElem (e a) ↔ Monoid.IsUnitRegularElem a :=
  ⟨fun h ↦ by simpa only [MulEquiv.symm_apply_apply] using h.map e.symm, fun h ↦ h.map e⟩

end UnitRegularEquiv

end MulEquiv

namespace Monoid

section UnitRegularMonoids

/-- Passing to `MulOpposite` preserves and reflects `Monoid.IsUnitRegularElem`. -/
theorem isUnitRegularElem_op_iff {M : Type*} [Monoid M] {a : M} :
    IsUnitRegularElem (MulOpposite.op a) ↔ IsUnitRegularElem a := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · refine ⟨⟨(u : Mᵐᵒᵖ).unop, (↑u⁻¹ : Mᵐᵒᵖ).unop,
      MulOpposite.op_injective (by
        simpa only [MulOpposite.op_mul, MulOpposite.op_unop, MulOpposite.op_one] using u.inv_mul),
      MulOpposite.op_injective (by
        simpa only [MulOpposite.op_mul, MulOpposite.op_unop, MulOpposite.op_one] using
          u.mul_inv)⟩, ?_⟩
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op, mul_assoc] using
      congrArg MulOpposite.unop hu
  · refine ⟨⟨MulOpposite.op (u : M), MulOpposite.op (↑u⁻¹ : M),
      by simp only [← MulOpposite.op_mul, Units.inv_mul, MulOpposite.op_one],
      by simp only [← MulOpposite.op_mul, Units.mul_inv, MulOpposite.op_one]⟩, ?_⟩
    simpa only [← MulOpposite.op_mul, mul_assoc] using congrArg MulOpposite.op hu

/-- Coordinatewise characterization of `Monoid.IsUnitRegularElem` in a binary product. -/
theorem isUnitRegularElem_prod_iff {M N : Type*} [Monoid M] [Monoid N] {a : M × N} :
    IsUnitRegularElem a ↔ IsUnitRegularElem a.1 ∧ IsUnitRegularElem a.2 := by
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨⟨⟨u.val.1, u.inv.1, congrArg Prod.fst u.val_inv,
      congrArg Prod.fst u.inv_val⟩, congrArg Prod.fst hu⟩,
    ⟨⟨u.val.2, u.inv.2, congrArg Prod.snd u.val_inv, congrArg Prod.snd u.inv_val⟩,
      congrArg Prod.snd hu⟩⟩,
    fun ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ ↦ ⟨⟨(u₁.val, u₂.val), (u₁.inv, u₂.inv),
      Prod.ext u₁.val_inv u₂.val_inv, Prod.ext u₁.inv_val u₂.inv_val⟩,
      Prod.ext hu₁ hu₂⟩⟩

/-- A monoid $M$ is *unit-regular* if every element of $M$ is unit-regular. -/
def IsUnitRegular (M : Type*) [Monoid M] : Prop :=
  ∀ a : M, IsUnitRegularElem a

/-- Definitional unfolding of `Monoid.IsUnitRegular`. -/
lemma isUnitRegular_def (M : Type*) [Monoid M] :
    IsUnitRegular M = ∀ a : M, IsUnitRegularElem a := rfl

/-- Characterization of `Monoid.IsUnitRegular`. -/
@[simp, grind =]
theorem isUnitRegular_iff {M : Type*} [Monoid M] :
    IsUnitRegular M ↔ ∀ a : M, IsUnitRegularElem a := Iff.rfl

/-- Every unit-regular monoid is regular as a semigroup. -/
theorem IsUnitRegular.isRegular {M : Type*} [Monoid M] (hM : IsUnitRegular M) :
    Semigroup.IsRegular M :=
  fun a ↦ (hM a).isVonNeumannRegularElem

/-- Every surjective monoid homomorphism preserves `Monoid.IsUnitRegular`. -/
theorem IsUnitRegular.of_surjective {M N : Type*} [Monoid M] [Monoid N]
    (hM : IsUnitRegular M) (f : M →* N) (hf : Function.Surjective f) :
    IsUnitRegular N :=
  fun b ↦ let ⟨a, ha⟩ := hf b; ha ▸ (hM a).map f

/-- Passing to `MulOpposite` preserves and reflects `Monoid.IsUnitRegular`. -/
theorem isUnitRegular_op_iff {M : Type*} [Monoid M] :
    IsUnitRegular Mᵐᵒᵖ ↔ IsUnitRegular M := by
  simp only [isUnitRegular_iff, MulOpposite.op_surjective.forall, isUnitRegularElem_op_iff]

/-- A binary product $M \times N$ of monoids is unit-regular iff both factors are unit-regular. -/
theorem isUnitRegular_prod_iff {M N : Type*} [Monoid M] [Monoid N] :
    IsUnitRegular (M × N) ↔ IsUnitRegular M ∧ IsUnitRegular N :=
  ⟨fun h ↦ ⟨fun a ↦ (isUnitRegularElem_prod_iff.mp (h (a, 1))).1,
      fun b ↦ (isUnitRegularElem_prod_iff.mp (h (1, b))).2⟩,
    fun ⟨hM, hN⟩ a ↦ isUnitRegularElem_prod_iff.mpr ⟨hM a.1, hN a.2⟩⟩

end UnitRegularMonoids

end Monoid

namespace MulEquiv

/-- Multiplicative equivalences of monoids preserve and reflect `Monoid.IsUnitRegular`. -/
theorem isUnitRegular_iff {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N) :
    Monoid.IsUnitRegular M ↔ Monoid.IsUnitRegular N := by
  simp only [Monoid.isUnitRegular_iff, e.surjective.forall, e.isUnitRegularElem_iff]

end MulEquiv

/-- Every group is unit-regular. -/
theorem Group.isUnitRegular (G : Type*) [Group G] : Monoid.IsUnitRegular G :=
  fun a ↦ (Group.isUnit a).isUnitRegularElem

/-! ### 3. Kernel Transversals, Collapse Cardinal, and Range-Deficiency Cardinal -/

namespace Setoid

section Transversal

/-- Elementwise relational characterization of `Setoid.IsTransversal`. -/
theorem isTransversal_iff_existsUnique_rel {X : Type*} {r : Setoid X} {T : Set X} :
    r.IsTransversal T ↔ ∀ y : X, ∃! x : X, r x y ∧ x ∈ T :=
  forall_congr' fun _ ↦ existsUnique_congr fun _ ↦
    ⟨fun ⟨hxT, hyx⟩ ↦ ⟨r.symm hyx, hxT⟩, fun ⟨hxy, hxT⟩ ↦ ⟨hxT, r.symm hxy⟩⟩

/-- A subset $T \subseteq X$ is a transversal of $r$ iff `Quotient.mk r` restricts to a bijection
from $T$ onto `Quotient r`. -/
theorem isTransversal_iff_bijOn_mk {X : Type*} {r : Setoid X} {T : Set X} :
    r.IsTransversal T ↔ Set.BijOn (Quotient.mk r) T Set.univ := by
  rw [isTransversal_iff_existsUnique_rel]
  refine ⟨fun h ↦ ⟨fun _ _ ↦ trivial, fun x₁ hx₁ x₂ hx₂ heq ↦ ?_, fun q _ ↦ ?_⟩,
    fun ⟨_, hinj, hsurj⟩ y ↦ ?_⟩
  · exact (h x₂).unique ⟨Quotient.exact heq, hx₁⟩ ⟨r.refl' x₂, hx₂⟩
  · refine Quotient.inductionOn q (fun y ↦ ?_)
    obtain ⟨x, hxrel, hxT⟩ := (h y).exists
    exact ⟨x, hxT, Quotient.sound hxrel⟩
  · obtain ⟨x, hxT, hxeq⟩ := hsurj (Set.mem_univ (Quotient.mk r y))
    refine ⟨x, ⟨Quotient.exact hxeq, hxT⟩, fun z ⟨hzrel, hzT⟩ ↦ ?_⟩
    exact hinj hzT hxT ((Quotient.sound hzrel).trans hxeq.symm)

/-- The canonical choice section `Set.range (Quotient.out : Quotient r → X)` is a transversal of
$r$. -/
theorem isTransversal_range_out {X : Type*} (r : Setoid X) :
    r.IsTransversal (Set.range (Quotient.out : Quotient r → X)) := by
  rw [isTransversal_iff_existsUnique_rel]
  intro y
  refine ⟨(Quotient.mk r y).out, ⟨Quotient.exact (Quotient.out_eq _), ⟨Quotient.mk r y, rfl⟩⟩, ?_⟩
  rintro x ⟨hxy, q, rfl⟩
  have hq : q = Quotient.mk r y := (Quotient.out_eq q).symm.trans (Quotient.sound hxy)
  rw [hq]

/-- Any two transversals $T_1, T_2 \subseteq X$ of an equivalence relation $r$ have equipotent
complements $T_1^c$ and $T_2^c$, witnessed by an involution swapping their representatives in each
$r$-class. -/
theorem IsTransversal.cardinal_compl_eq {X : Type*} {r : Setoid X} {T₁ T₂ : Set X}
    (h₁ : r.IsTransversal T₁) (h₂ : r.IsTransversal T₂) :
    Cardinal.mk ↑(T₁ᶜ : Set X) = Cardinal.mk ↑(T₂ᶜ : Set X) := by
  classical
  have h₁' := isTransversal_iff_existsUnique_rel.mp h₁
  have h₂' := isTransversal_iff_existsUnique_rel.mp h₂
  let rep₁ : X → X := fun x ↦ Classical.choose (h₁' x).exists
  let rep₂ : X → X := fun x ↦ Classical.choose (h₂' x).exists
  have hrep₁_rel : ∀ x : X, r (rep₁ x) x := fun x ↦ (Classical.choose_spec (h₁' x).exists).1
  have hrep₁_mem : ∀ x : X, rep₁ x ∈ T₁ := fun x ↦ (Classical.choose_spec (h₁' x).exists).2
  have hrep₂_rel : ∀ x : X, r (rep₂ x) x := fun x ↦ (Classical.choose_spec (h₂' x).exists).1
  have hrep₂_mem : ∀ x : X, rep₂ x ∈ T₂ := fun x ↦ (Classical.choose_spec (h₂' x).exists).2
  have hrep₁_eq : ∀ {x y : X}, r y x → y ∈ T₁ → y = rep₁ x := fun {x y} hyx hyT ↦
    (h₁' x).unique ⟨hyx, hyT⟩ ⟨hrep₁_rel x, hrep₁_mem x⟩
  have hrep₂_eq : ∀ {x y : X}, r y x → y ∈ T₂ → y = rep₂ x := fun {x y} hyx hyT ↦
    (h₂' x).unique ⟨hyx, hyT⟩ ⟨hrep₂_rel x, hrep₂_mem x⟩
  have hrep₁_of_rel : ∀ {x y : X}, r x y → rep₁ x = rep₁ y := fun {x y} hxy ↦
    hrep₁_eq (r.trans' (hrep₁_rel x) hxy) (hrep₁_mem x)
  have hrep₂_of_rel : ∀ {x y : X}, r x y → rep₂ x = rep₂ y := fun {x y} hxy ↦
    hrep₂_eq (r.trans' (hrep₂_rel x) hxy) (hrep₂_mem x)
  let σ : X → X := fun x ↦
    if x = rep₁ x then rep₂ x else if x = rep₂ x then rep₁ x else x
  have hσ_pos₁ : ∀ {x : X}, x = rep₁ x → σ x = rep₂ x := fun h ↦ by
    dsimp only [σ]; split_ifs; rfl
  have hσ_pos₂ : ∀ {x : X}, x ≠ rep₁ x → x = rep₂ x → σ x = rep₁ x := fun h₁ h₂ ↦ by
    dsimp only [σ]; split_ifs <;> first | rfl | contradiction
  have hσ_neg : ∀ {x : X}, x ≠ rep₁ x → x ≠ rep₂ x → σ x = x := fun h₁ h₂ ↦ by
    dsimp only [σ]; split_ifs <;> first | rfl | contradiction
  have hσ_rel : ∀ x : X, r (σ x) x := fun x ↦ by
    by_cases hx₁ : x = rep₁ x
    · rw [hσ_pos₁ hx₁]; exact hrep₂_rel x
    · by_cases hx₂ : x = rep₂ x
      · rw [hσ_pos₂ hx₁ hx₂]; exact hrep₁_rel x
      · rw [hσ_neg hx₁ hx₂]
  have hσ_invol : Function.Involutive σ := fun x ↦ by
    by_cases hx₁ : x = rep₁ x
    · rw [hσ_pos₁ hx₁]
      have h22 : rep₂ x = rep₂ (rep₂ x) := (hrep₂_of_rel (hrep₂_rel x)).symm
      by_cases h12 : rep₂ x = rep₁ (rep₂ x)
      · rw [hσ_pos₁ h12]
        exact h22.symm.trans (h12.trans ((hrep₁_of_rel (hrep₂_rel x)).trans hx₁.symm))
      · rw [hσ_pos₂ h12 h22]
        exact (hrep₁_of_rel (hrep₂_rel x)).trans hx₁.symm
    · by_cases hx₂ : x = rep₂ x
      · rw [hσ_pos₂ hx₁ hx₂]
        have h11 : rep₁ x = rep₁ (rep₁ x) := (hrep₁_of_rel (hrep₁_rel x)).symm
        rw [hσ_pos₁ h11]
        exact (hrep₂_of_rel (hrep₁_rel x)).trans hx₂.symm
      · rw [hσ_neg hx₁ hx₂, hσ_neg hx₁ hx₂]
  have hσ_mem : ∀ x : X, x ∈ T₁ ↔ σ x ∈ T₂ := fun x ↦ by
    refine ⟨fun hx₁ ↦ ?_, fun hx₂ ↦ ?_⟩
    · rw [hσ_pos₁ (hrep₁_eq (r.refl' x) hx₁)]; exact hrep₂_mem x
    · have hσeq : σ x = rep₂ x := hrep₂_eq (hσ_rel x) hx₂
      by_contra hx₁
      have hne₁ : x ≠ rep₁ x := fun h ↦ hx₁ (h ▸ hrep₁_mem x)
      by_cases hx₂' : x = rep₂ x
      · rw [hσ_pos₂ hne₁ hx₂'] at hσeq
        exact hne₁ (hx₂'.trans hσeq.symm)
      · rw [hσ_neg hne₁ hx₂'] at hσeq
        exact hx₂' hσeq
  refine Cardinal.mk_congr
    { toFun := fun x ↦ ⟨σ x.1, fun hmem ↦ x.2 ((hσ_mem x.1).mpr hmem)⟩
      invFun := fun y ↦ ⟨σ y.1, fun hmem ↦ by
        have hσy : σ (σ y.1) ∈ T₂ := (hσ_mem (σ y.1)).mp hmem
        rw [hσ_invol y.1] at hσy
        exact y.2 hσy⟩
      left_inv := fun x ↦ Subtype.ext (hσ_invol x.1)
      right_inv := fun y ↦ Subtype.ext (hσ_invol y.1) }

end Transversal

end Setoid

namespace Function

section CollapseAndDeficit

/-- The *collapse cardinal* of a function $f : X \to Y$, defined as the cardinality of the
complement of the canonical transversal `Set.range (Quotient.out : Quotient (Setoid.ker f) → X)`
(equivalently, the number of elements removed to make $f$ injective). -/
noncomputable def collapseCard {X Y : Type*} (f : X → Y) : Cardinal :=
  Cardinal.mk ↑((Set.range (Quotient.out : Quotient (Setoid.ker f) → X))ᶜ : Set X)

/-- Definitional unfolding of `Function.collapseCard`. -/
lemma collapseCard_def {X Y : Type*} (f : X → Y) :
    collapseCard f =
      Cardinal.mk ↑((Set.range (Quotient.out : Quotient (Setoid.ker f) → X))ᶜ : Set X) := rfl

/-- The collapse cardinal of $f : X \to Y$ equals `Cardinal.mk ↑(Tᶜ : Set X)` for any transversal
$T$ of `Setoid.ker f`. -/
theorem collapseCard_eq_cardinal_compl {X Y : Type*} {f : X → Y} {T : Set X}
    (hT : (Setoid.ker f).IsTransversal T) :
    collapseCard f = Cardinal.mk ↑(Tᶜ : Set X) :=
  (Setoid.isTransversal_range_out (Setoid.ker f)).cardinal_compl_eq hT

/-- The *range-deficiency cardinal* of a function $f : X \to Y$, defined as the cardinality of the
complement `(Set.range f)ᶜ`. -/
noncomputable def deficitCard {X Y : Type*} (f : X → Y) : Cardinal :=
  Cardinal.mk ↑((Set.range f)ᶜ : Set Y)

/-- Definitional unfolding of `Function.deficitCard`. -/
lemma deficitCard_def {X Y : Type*} (f : X → Y) :
    deficitCard f = Cardinal.mk ↑((Set.range f)ᶜ : Set Y) := rfl

/-- Whenever $f : X \to Y$ and $g : Y \to X$ satisfy $f(g(f(x))) = f(x)$ for all $x \in X$, the
image `Set.range (g ∘ f)` is a transversal of `Setoid.ker f`. -/
theorem range_comp_isTransversal_ker {X Y : Type*} {f : X → Y} {g : Y → X}
    (hfg : ∀ x : X, f (g (f x)) = f x) :
    (Setoid.ker f).IsTransversal (Set.range (g ∘ f)) := by
  rw [Setoid.isTransversal_iff_existsUnique_rel]
  intro y
  refine ⟨g (f y), ⟨hfg y, y, rfl⟩, ?_⟩
  rintro x ⟨hxy, z, rfl⟩
  have hfz : f z = f y := (hfg z).symm.trans hxy
  exact congrArg g hfz

universe u in
/-- For a finite type $X$ and a type $Y$ of equal cardinality, every function $f : X \to Y$ has
equal collapse cardinal and range-deficiency cardinal. -/
theorem collapseCard_eq_deficitCard_of_finite {X Y : Type u} [Finite X]
    (hcard : Cardinal.mk X = Cardinal.mk Y) (f : X → Y) :
    collapseCard f = deficitCard f := by
  have hrange :
      Cardinal.mk ↑(Set.range (Quotient.out : Quotient (Setoid.ker f) → X)) =
        Cardinal.mk ↑(Set.range f) :=
    Cardinal.mk_congr
      ((Equiv.ofInjective (Quotient.out : Quotient (Setoid.ker f) → X)
        Quotient.out_injective).symm.trans (Setoid.quotientKerEquivRange f))
  exact Cardinal.mk_compl_eq_mk_compl_finite hcard hrange

universe u in
/-- Whenever nonempty types $X, Y$ either have unequal cardinalities or at least one of them is
infinite, there exists a map $f : X \to Y$ whose collapse cardinal differs from its
range-deficiency cardinal. -/
theorem exists_collapseCard_ne_deficitCard {X Y : Type u} [Nonempty X] [Nonempty Y]
    (h : Cardinal.mk X ≠ Cardinal.mk Y ∨ Infinite X ∨ Infinite Y) :
    ∃ f : X → Y, collapseCard f ≠ deficitCard f := by
  classical
  by_cases hcard : Cardinal.mk X = Cardinal.mk Y
  · have hinf : Infinite X ∨ Infinite Y := h.resolve_left (not_not.mpr hcard)
    obtain ⟨e⟩ := Cardinal.eq.mp hcard
    have hinfX : Infinite X := hinf.elim id fun _ ↦ Infinite.of_injective e.symm e.symm.injective
    let g : ℕ ↪ X := Infinite.natEmbedding X
    let shift : X → X := fun x ↦
      if hx : ∃ n : ℕ, g n = x then g (Classical.choose hx + 1) else x
    have hshift_on : ∀ n : ℕ, shift (g n) = g (n + 1) := fun n ↦ by
      have hex : ∃ m : ℕ, g m = g n := ⟨n, rfl⟩
      have hch : Classical.choose hex = n := g.injective (Classical.choose_spec hex)
      simp only [shift, hex, ↓reduceDIte, hch]
    have hshift_off : ∀ x : X, (¬ ∃ n : ℕ, g n = x) → shift x = x := fun x hx ↦ by
      simp only [shift, hx, ↓reduceDIte]
    have hshift_inj : Function.Injective shift := fun x₁ x₂ heq ↦ by
      by_cases h₁ : ∃ n : ℕ, g n = x₁ <;> by_cases h₂ : ∃ m : ℕ, g m = x₂
      · obtain ⟨n, rfl⟩ := h₁; obtain ⟨m, rfl⟩ := h₂
        rw [hshift_on, hshift_on] at heq
        exact congrArg g (Nat.succ_injective (g.injective heq))
      · obtain ⟨n, rfl⟩ := h₁
        rw [hshift_on, hshift_off x₂ h₂] at heq
        exact (h₂ ⟨n + 1, heq⟩).elim
      · obtain ⟨m, rfl⟩ := h₂
        rw [hshift_off x₁ h₁, hshift_on] at heq
        exact (h₁ ⟨m + 1, heq.symm⟩).elim
      · rwa [hshift_off x₁ h₁, hshift_off x₂ h₂] at heq
    have hg0 : g 0 ∉ Set.range shift := by
      rintro ⟨x, hx⟩
      by_cases h₁ : ∃ n : ℕ, g n = x
      · obtain ⟨n, rfl⟩ := h₁
        rw [hshift_on] at hx
        exact Nat.succ_ne_zero n (g.injective hx)
      · rw [hshift_off x h₁] at hx
        exact h₁ ⟨0, hx.symm⟩
    let f : X → Y := e ∘ shift
    have hf_inj : Function.Injective f := e.injective.comp hshift_inj
    have hT : (Setoid.ker f).IsTransversal Set.univ :=
      Setoid.isTransversal_iff_existsUnique_rel.mpr fun y ↦
        ⟨y, ⟨rfl, Set.mem_univ y⟩, fun z ⟨hz, _⟩ ↦ hf_inj hz⟩
    have hcol : collapseCard f = 0 := by
      rw [collapseCard_eq_cardinal_compl hT, Set.compl_univ, Cardinal.mk_eq_zero]
    have hnotmem : e (g 0) ∈ (Set.range f)ᶜ := fun ⟨x, hx⟩ ↦
      hg0 ⟨x, e.injective hx⟩
    have hne : deficitCard f ≠ 0 := by
      rw [deficitCard_def, Cardinal.mk_ne_zero_iff]
      exact ⟨⟨e (g 0), hnotmem⟩⟩
    exact ⟨f, hcol.symm ▸ hne.symm⟩
  · let x₀ : X := Classical.arbitrary X
    let y₀ : Y := Classical.arbitrary Y
    let f : X → Y := fun _ ↦ y₀
    have hT : (Setoid.ker f).IsTransversal {x₀} :=
      Setoid.isTransversal_iff_existsUnique_rel.mpr fun y ↦
        ⟨x₀, ⟨rfl, rfl⟩, fun z ⟨_, hz⟩ ↦ hz⟩
    have hcol : 1 + collapseCard f = Cardinal.mk X := by
      rw [collapseCard_eq_cardinal_compl hT, ← Cardinal.mk_singleton x₀]
      exact Cardinal.mk_sum_compl {x₀}
    have hrange : Set.range f = {y₀} :=
      Set.ext fun y ↦ ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hy ↦ ⟨x₀, hy.symm⟩⟩
    have hdef : 1 + deficitCard f = Cardinal.mk Y := by
      rw [deficitCard_def, hrange, ← Cardinal.mk_singleton y₀]
      exact Cardinal.mk_sum_compl {y₀}
    refine ⟨f, fun heq ↦ hcard ?_⟩
    exact hcol.symm.trans ((congrArg (1 + ·) heq).trans hdef)

end CollapseAndDeficit

end Function

/-! ### 4. Transformation Monoid `(Function.End X)ᵐᵒᵖ` and D'Alarcao's Theorem -/

namespace Semigroup

section EndOpGreenJDAndUnitRegular

/-- In `(Function.End X)ᵐᵒᵖ`, `GreenJLE (op α) (op β)` holds iff
`Cardinal.mk (Set.range α) ≤ Cardinal.mk (Set.range β)`. -/
theorem endOp_greenJLE_iff_card_range_le {X : Type*} {α β : Function.End X} :
    GreenJLE (MulOpposite.op α) (MulOpposite.op β) ↔
      Cardinal.mk (Set.range α) ≤ Cardinal.mk (Set.range β) := by
  classical
  rw [greenJLE_monoid_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨u, v, huv⟩
    have hcomp : ∀ x : X, v.unop (β (u.unop x)) = α x := fun x ↦
      congrArg (fun γ : (Function.End X)ᵐᵒᵖ ↦ γ.unop x) huv
    have hsub : Set.range α ⊆ v.unop '' Set.range β := by
      rintro _ ⟨x, rfl⟩
      exact ⟨β (u.unop x), ⟨u.unop x, rfl⟩, hcomp x⟩
    exact (Cardinal.mk_le_mk_of_subset hsub).trans Cardinal.mk_image_le
  · obtain ⟨ι⟩ := (Cardinal.le_def (Set.range α) (Set.range β)).mp h
    let u : Function.End X := fun x ↦ Classical.choose (ι ⟨α x, x, rfl⟩).2
    let v : Function.End X := fun z ↦
      if hz : ∃ w : Set.range α, (ι w).1 = z then (Classical.choose hz).1 else z
    refine ⟨MulOpposite.op u, MulOpposite.op v, MulOpposite.unop_injective (funext fun x ↦ ?_)⟩
    change v (β (u x)) = α x
    have hβu : β (u x) = (ι ⟨α x, x, rfl⟩).1 :=
      Classical.choose_spec (ι ⟨α x, x, rfl⟩).2
    have hex : ∃ w : Set.range α, (ι w).1 = β (u x) := ⟨⟨α x, x, rfl⟩, hβu.symm⟩
    have hch : Classical.choose hex = ⟨α x, x, rfl⟩ :=
      ι.injective (Subtype.ext ((Classical.choose_spec hex).trans hβu))
    simp only [v, hex, ↓reduceDIte, hch]

/-- In `(Function.End X)ᵐᵒᵖ`, `GreenJ (op α) (op β)` holds iff
`Cardinal.mk (Set.range α) = Cardinal.mk (Set.range β)`. -/
theorem endOp_greenJ_iff_card_range_eq {X : Type*} {α β : Function.End X} :
    GreenJ (MulOpposite.op α) (MulOpposite.op β) ↔
      Cardinal.mk (Set.range α) = Cardinal.mk (Set.range β) := by
  rw [greenJ_iff, endOp_greenJLE_iff_card_range_le, endOp_greenJLE_iff_card_range_le,
    le_antisymm_iff]

/-- In `(Function.End X)ᵐᵒᵖ` for any type `X`, `GreenD (op α) (op β)` holds iff
`Cardinal.mk (Set.range α) = Cardinal.mk (Set.range β)`. -/
theorem endOp_greenD_iff_card_range_eq {X : Type*} {α β : Function.End X} :
    GreenD (MulOpposite.op α) (MulOpposite.op β) ↔
      Cardinal.mk (Set.range α) = Cardinal.mk (Set.range β) := by
  classical
  refine ⟨fun h ↦ endOp_greenJ_iff_card_range_eq.mp h.greenJ, fun h ↦ ?_⟩
  obtain ⟨e⟩ := Cardinal.eq.mp h
  let γ : Function.End X := fun x ↦ (e.symm ⟨β x, x, rfl⟩).1
  refine ⟨MulOpposite.op γ, ?_, ?_⟩
  · rw [endOp_greenL_iff_range_eq]
    ext y
    refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ (e.symm ⟨β x, x, rfl⟩).2⟩
    obtain ⟨x, hx⟩ := (e ⟨y, hy⟩).2
    refine ⟨x, ?_⟩
    change (e.symm ⟨β x, x, rfl⟩).1 = y
    have hbx : (⟨β x, x, rfl⟩ : Set.range β) = e ⟨y, hy⟩ := Subtype.ext hx
    rw [hbx, Equiv.symm_apply_apply]
  · rw [endOp_greenR_iff_ker_eq]
    ext x₁ x₂
    change γ x₁ = γ x₂ ↔ β x₁ = β x₂
    refine ⟨fun hγ ↦ ?_, fun hβ ↦ ?_⟩
    · have heq : e.symm ⟨β x₁, x₁, rfl⟩ = e.symm ⟨β x₂, x₂, rfl⟩ := Subtype.ext hγ
      exact congrArg Subtype.val (e.symm.injective heq)
    · have heq : (⟨β x₁, x₁, rfl⟩ : Set.range β) = ⟨β x₂, x₂, rfl⟩ := Subtype.ext hβ
      exact congrArg Subtype.val (congrArg e.symm heq)

/-- In `(Function.End X)ᵐᵒᵖ` for any type `X`, Green's $\mathcal{D}$ and $\mathcal{J}$ relations
coincide. -/
theorem endOp_greenD_iff_greenJ {X : Type*} {α β : Function.End X} :
    GreenD (MulOpposite.op α) (MulOpposite.op β) ↔
      GreenJ (MulOpposite.op α) (MulOpposite.op β) :=
  endOp_greenD_iff_card_range_eq.trans endOp_greenJ_iff_card_range_eq.symm

/-- An element `MulOpposite.op α` of `(Function.End X)ᵐᵒᵖ` is unit-regular iff its collapse
cardinal equals its range-deficiency cardinal. -/
theorem isUnitRegularElem_endOp_iff_collapseCard_eq_deficitCard {X : Type*} {α : Function.End X} :
    Monoid.IsUnitRegularElem (MulOpposite.op α) ↔
      Function.collapseCard α = Function.deficitCard α := by
  classical
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hbij : Function.Bijective (u : (Function.End X)ᵐᵒᵖ).unop :=
      isUnit_endOp_iff_bijective.mp
        (by simpa only [MulOpposite.op_unop] using (u.isUnit : IsUnit (u : (Function.End X)ᵐᵒᵖ)))
    let e : X ≃ X := Equiv.ofBijective (u : (Function.End X)ᵐᵒᵖ).unop hbij
    let f : X → X := fun x ↦ α x
    have hαeα : ∀ x : X, f (e (f x)) = f x := fun x ↦
      congrArg (fun γ : (Function.End X)ᵐᵒᵖ ↦ γ.unop x) hu
    have hT : (Setoid.ker f).IsTransversal (Set.range (e ∘ f)) :=
      Function.range_comp_isTransversal_ker hαeα
    change Function.collapseCard f = Function.deficitCard f
    rw [Function.collapseCard_eq_cardinal_compl hT, Function.deficitCard_def]
    symm
    refine Cardinal.mk_congr
      { toFun := fun y ↦ ⟨e y.1, fun ⟨x, hx⟩ ↦ y.2 ⟨x, e.injective hx⟩⟩
        invFun := fun z ↦ ⟨e.symm z.1, fun ⟨x, hx⟩ ↦ z.2 ⟨x, e.eq_symm_apply.mp hx⟩⟩
        left_inv := fun y ↦ Subtype.ext (e.symm_apply_apply y.1)
        right_inv := fun z ↦ Subtype.ext (e.apply_symm_apply z.1) }
  · let T : Set X := Set.range (Quotient.out : Quotient (Setoid.ker α) → X)
    obtain ⟨eCompl⟩ := Cardinal.eq.mp h.symm
    let eRange : ↑(Set.range α) ≃ ↑T :=
      (Setoid.quotientKerEquivRange α).symm.trans
        (Equiv.ofInjective (Quotient.out : Quotient (Setoid.ker α) → X) Quotient.out_injective)
    let σ : X ≃ X :=
      (Equiv.Set.sumCompl (Set.range α)).symm.trans
        ((Equiv.sumCongr eRange eCompl).trans (Equiv.Set.sumCompl T))
    let τ : Function.End X := fun x ↦ σ x
    have hunit : IsUnit (MulOpposite.op τ) :=
      isUnit_endOp_iff_bijective.mpr σ.bijective
    obtain ⟨u, hu⟩ := hunit
    refine ⟨u, MulOpposite.unop_injective (funext fun x ↦ ?_)⟩
    have h_u_eq : (u : (Function.End X)ᵐᵒᵖ) = MulOpposite.op τ := hu
    change α (((u : (Function.End X)ᵐᵒᵖ).unop) (α x)) = α x
    rw [h_u_eq, MulOpposite.unop_op]
    have hx_mem : α x ∈ Set.range α := ⟨x, rfl⟩
    have hsum : (Equiv.Set.sumCompl (Set.range α)).symm (α x) = Sum.inl ⟨α x, hx_mem⟩ :=
      Equiv.Set.sumCompl_symm_apply_of_mem hx_mem
    have hσ_apply : σ (α x) = (eRange ⟨α x, hx_mem⟩).1 := by
      simp only [σ, Equiv.trans_apply, hsum, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.Set.sumCompl_apply_inl]
    have hq : (Setoid.quotientKerEquivRange α).symm ⟨α x, hx_mem⟩ = Quotient.mk (Setoid.ker α) x :=
      (Setoid.quotientKerEquivRange α).symm_apply_eq.mpr rfl
    have heRange : (eRange ⟨α x, hx_mem⟩).1 = (Quotient.mk (Setoid.ker α) x).out := by
      simp only [eRange, Equiv.trans_apply, hq]; rfl
    dsimp only [τ]
    rw [hσ_apply, heRange]
    exact Setoid.ker_apply_mk_out x

/-- **D'Alarcao's unit-regularity theorem**: `(Function.End X)ᵐᵒᵖ` is unit-regular if and only if
`X` is finite. -/
theorem isUnitRegular_endOp_iff_finite {X : Type*} :
    Monoid.IsUnitRegular (Function.End X)ᵐᵒᵖ ↔ Finite X := by
  refine ⟨fun h ↦ ?_, fun _ a ↦ ?_⟩
  · by_contra hnotfin
    have hinf : Infinite X := not_finite_iff_infinite.mp hnotfin
    obtain ⟨α, hne⟩ := Function.exists_collapseCard_ne_deficitCard (X := X) (Y := X)
      (Or.inr (Or.inl hinf))
    exact hne (isUnitRegularElem_endOp_iff_collapseCard_eq_deficitCard.mp (h (MulOpposite.op α)))
  · have hα := Function.collapseCard_eq_deficitCard_of_finite (rfl : Cardinal.mk X = Cardinal.mk X)
      a.unop
    simpa only [MulOpposite.op_unop] using
      isUnitRegularElem_endOp_iff_collapseCard_eq_deficitCard.mpr hα

end EndOpGreenJDAndUnitRegular

/-! ### 5. Concrete `[Nontrivial]` Separation Witnesses -/

section NontrivialWitnesses

/-- The full transformation monoid `(Function.End (Fin 2))ᵐᵒᵖ` is unit-regular. -/
theorem isUnitRegular_endOp_fin2 : Monoid.IsUnitRegular (Function.End (Fin 2))ᵐᵒᵖ :=
  isUnitRegular_endOp_iff_finite.mpr inferInstance

/-- `(Function.End ℕ)ᵐᵒᵖ` is a nontrivial regular monoid that fails to be unit-regular. -/
theorem isRegular_endOp_nat_and_not_isUnitRegular :
    IsRegular (Function.End ℕ)ᵐᵒᵖ ∧ ¬ Monoid.IsUnitRegular (Function.End ℕ)ᵐᵒᵖ :=
  ⟨isRegular_endOp ℕ, fun h ↦
    not_finite_iff_infinite.mpr inferInstance (isUnitRegular_endOp_iff_finite.mp h)⟩

/-- `WithOne (Multiplicative (ZMod 3))` is a finite commutative inverse (hence regular) monoid that
is not unit-regular. -/
theorem withOne_zmod3_isRegular_and_not_isUnitRegular :
    IsRegular (WithOne (Multiplicative (ZMod 3))) ∧
      ¬ Monoid.IsUnitRegular (WithOne (Multiplicative (ZMod 3))) := by
  refine ⟨fun a ↦ ?_, fun h ↦ ?_⟩
  · cases a with
    | one => exact ⟨1, by rw [isInnerInverse_iff, mul_one, mul_one]⟩
    | coe g =>
      refine ⟨(g⁻¹ : Multiplicative (ZMod 3)), ?_⟩
      rw [isInnerInverse_iff, ← WithOne.coe_mul, ← WithOne.coe_mul, mul_inv_cancel, one_mul]
  · let g₁ : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
    obtain ⟨u, hu⟩ := h (g₁ : WithOne (Multiplicative (ZMod 3)))
    have hu_one : (u : WithOne (Multiplicative (ZMod 3))) = 1 := by
      have hmul : (u : WithOne (Multiplicative (ZMod 3))) *
          (↑u⁻¹ : WithOne (Multiplicative (ZMod 3))) = 1 := u.val_inv
      cases h1 : (u : WithOne (Multiplicative (ZMod 3))) with
      | one => rfl
      | coe x =>
        cases h2 : (↑u⁻¹ : WithOne (Multiplicative (ZMod 3))) with
        | one => rw [h1, h2, mul_one] at hmul; exact absurd hmul WithOne.coe_ne_one
        | coe y =>
          rw [h1, h2, ← WithOne.coe_mul] at hmul
          exact absurd hmul WithOne.coe_ne_one
    rw [hu_one, mul_one, ← WithOne.coe_mul, WithOne.coe_inj] at hu
    have hadd : (1 : ZMod 3) + 1 = 1 := congrArg Multiplicative.toAdd hu
    exact absurd hadd (by decide)

end NontrivialWitnesses

end Semigroup
