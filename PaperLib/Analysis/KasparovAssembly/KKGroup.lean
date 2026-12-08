/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KasparovAssembly.Adjointable.Basic
public import PaperLib.Analysis.KasparovAssembly.Adjointable.Compact
public import PaperLib.Analysis.KasparovAssembly.Adjointable.RankOne
public import PaperLib.Analysis.KasparovAssembly.CliffordAlgebra
public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Topology.CompactOpen
public import TauCeti.Analysis.CStarAlgebra.Action.CrossedProduct.Full

import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Equivariant Kasparov Cycles, Bivariant `KK`-Groups, Homological Algebra, and Bootstrap Class

Foundations (under standard Lean axioms) of Kasparov's equivariant bivariant `K`-theory `KK^G(A, B)`
and Real
`KKR_{p, q}^G(A, B)` (with Real operator homotopy and Real `C([0,1], B)`-homotopy), together with
abelian homological algebra (`Ext¹_ℤ`, `Tor₁^ℤ`, Short Five Lemma), spatial `C*`-tensor products,
and the Rosenberg–Schochet bootstrap class `𝒩` (with full 2-out-of-3 extension closure).

## Main declarations

* Homological algebra: `PaperLib.IsAddShortExact`, `PaperLib.IsSplitAddShortExact`,
  `PaperLib.AbelianGroupExtOne`, `PaperLib.AbelianGroupTorOne`,
  `PaperLib.bijective_of_isAddShortExact_five_lemma`.
* Complex equivariant Kasparov theory: `PaperLib.EquivariantKasparovCycle`,
  `PaperLib.KasparovKK`, `PaperLib.KasparovKK.mk`, `PaperLib.KasparovKK.mk_add_opposite`,
  `PaperLib.KasparovKK.comapLeft`, `PaperLib.KasparovKKDeg`, `PaperLib.UngradedKK`,
  `PaperLib.OperatorKTheory`.
* Real equivariant Kasparov theory: `PaperLib.RealEquivariantKasparovCycle`,
  `PaperLib.RealKasparovKK`, `PaperLib.RealKasparovKKDeg`.
* Spatial tensor products & bootstrap class: `PaperLib.IsSpatialCStarTensorProduct`,
  `PaperLib.InBootstrapClass`.
-/

@[expose] public section
open Filter Topology MulOpposite CStarModule WithCStarModule
open scoped ComplexOrder ZeroAtInfty unitInterval InnerProductSpace
open TauCeti
namespace PaperLib
universe u v

/-! ### 1. Homological Algebra for the UCT and Künneth Theorems -/
section HomologicalAlgebra
open CategoryTheory MonoidalCategory Limits TensorProduct
section ShortExact
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
/-- Short exact sequence of abelian groups `0 → A →f B →g C → 0`. -/
def IsAddShortExact (f : A →+ B) (g : B →+ C) : Prop :=
  Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g

lemma isAddShortExact_def (f : A →+ B) (g : B →+ C) :
    IsAddShortExact f g = (Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g) := rfl

@[simp, grind =] lemma isAddShortExact_iff (f : A →+ B) (g : B →+ C) : IsAddShortExact f g ↔
    Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g := Iff.rfl

/-- Split short exact sequence of abelian groups admitting `s : C →+ B` with `g (s c) = c`. -/
def IsSplitAddShortExact (f : A →+ B) (g : B →+ C) : Prop :=
  IsAddShortExact f g ∧ ∃ s : C →+ B, ∀ c : C, g (s c) = c

lemma isSplitAddShortExact_def (f : A →+ B) (g : B →+ C) :
    IsSplitAddShortExact f g = (IsAddShortExact f g ∧ ∃ s : C →+ B, ∀ c : C, g (s c) = c) := rfl

@[simp, grind =] lemma isSplitAddShortExact_iff (f : A →+ B) (g : B →+ C) :
    IsSplitAddShortExact f g ↔ IsAddShortExact f g ∧ ∃ s : C →+ B, ∀ c : C, g (s c) = c := Iff.rfl

/-- If `0 → A → B → C → 0` is short exact and `A` is a subsingleton, then `g` is bijective. -/
lemma bijective_right_of_isAddShortExact_subsingleton_left {f : A →+ B} {g : B →+ C}
    (h : IsAddShortExact f g) [Subsingleton A] : Function.Bijective g := by
  refine ⟨(injective_iff_map_eq_zero g).mpr fun b hb ↦ ?_, h.2.1⟩
  obtain ⟨a, rfl⟩ := (h.2.2 b).mp hb; rw [Subsingleton.elim a 0, map_zero]

/-- If `0 → A → B → C → 0` is short exact and `C` is a subsingleton, then `f` is bijective. -/
lemma bijective_left_of_isAddShortExact_subsingleton_right {f : A →+ B} {g : B →+ C}
    (h : IsAddShortExact f g) [Subsingleton C] : Function.Bijective f :=
  ⟨h.1, fun b ↦ (h.2.2 b).mp (Subsingleton.elim (g b) 0)⟩

/-- If both outer terms of a short exact sequence are subsingletons, so is the middle term. -/
theorem subsingleton_mid_of_isAddShortExact {f : A →+ B} {g : B →+ C} (h : IsAddShortExact f g)
    [Subsingleton A] [Subsingleton C] : Subsingleton B :=
  (bijective_right_of_isAddShortExact_subsingleton_left h).injective.subsingleton
end ShortExact
/-- Positive witness: `0 → ℤ → ℤ × ℤ → ℤ → 0` is a split short exact sequence. -/
theorem isSplitAddShortExact_inl_snd_int :
    IsSplitAddShortExact (AddMonoidHom.inl ℤ ℤ) (AddMonoidHom.snd ℤ ℤ) :=
  ⟨⟨fun _ _ h ↦ (Prod.ext_iff.mp h).1, fun b ↦ ⟨(0, b), rfl⟩,
    fun x ↦ ⟨fun h ↦ ⟨x.1, Prod.ext rfl h.symm⟩, by rintro ⟨a, rfl⟩; rfl⟩⟩,
    AddMonoidHom.inr ℤ ℤ, fun _ ↦ rfl⟩

/-- `0 → ℤ →×2 ℤ → ℤ/2ℤ → 0` is a short exact sequence of abelian groups. -/
theorem isAddShortExact_zmod_two :
    IsAddShortExact (zsmulAddGroupHom (2 : ℤ) : ℤ →+ ℤ) (Int.castAddHom (ZMod 2)) := by
  refine ⟨fun a b h ↦ by change (2 : ℤ) * a = 2 * b at h; omega, fun x ↦ ⟨x.val, by simp⟩,
    fun n ↦ ?_⟩
  change (n : ZMod 2) = 0 ↔ ∃ k : ℤ, (2 : ℤ) * k = n
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩

/-- Sharpness witness: `0 → ℤ →×2 ℤ → ℤ/2ℤ → 0` does not split additively. -/
theorem not_isSplitAddShortExact_zmod_two :
    ¬ IsSplitAddShortExact (zsmulAddGroupHom (2 : ℤ) : ℤ →+ ℤ) (Int.castAddHom (ZMod 2)) := by
  rintro ⟨-, s, hs⟩
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h2 : s 1 + s 1 = 0 := by rw [← map_add, h11, map_zero]
  have hs0 : s 1 = 0 := by omega
  exact zero_ne_one (by simpa [hs0] using hs 1 : (0 : ZMod 2) = 1)

/-- Short Five Lemma for short exact sequences of abelian groups. -/
theorem bijective_of_isAddShortExact_five_lemma {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [AddCommGroup A₁] [AddCommGroup B₁] [AddCommGroup C₁]
    [AddCommGroup A₂] [AddCommGroup B₂] [AddCommGroup C₂]
    {f₁ : A₁ →+ B₁} {g₁ : B₁ →+ C₁} {f₂ : A₂ →+ B₂} {g₂ : B₂ →+ C₂}
    {α : A₁ →+ A₂} {β : B₁ →+ B₂} {γ : C₁ →+ C₂}
    (h₁ : IsAddShortExact f₁ g₁) (h₂ : IsAddShortExact f₂ g₂)
    (hcommL : ∀ a, β (f₁ a) = f₂ (α a)) (hcommR : ∀ b, g₂ (β b) = γ (g₁ b))
    (hα : Function.Bijective α) (hγ : Function.Bijective γ) : Function.Bijective β := by
  refine ⟨(injective_iff_map_eq_zero β).mpr fun b hb ↦ ?_, fun b₂ ↦ ?_⟩
  · have hg₁0 : g₁ b = 0 := (map_eq_zero_iff γ hγ.1).mp (by rw [← hcommR, hb, map_zero])
    obtain ⟨a₁, rfl⟩ := (h₁.2.2 b).mp hg₁0
    have hα0 : α a₁ = 0 := (map_eq_zero_iff f₂ h₂.1).mp (by rw [← hcommL, hb])
    rw [(map_eq_zero_iff α hα.1).mp hα0, map_zero]
  · obtain ⟨c₁, hc₁⟩ := hγ.2 (g₂ b₂); obtain ⟨b₁, rfl⟩ := h₁.2.1 c₁
    obtain ⟨a₂, ha₂⟩ := (h₂.2.2 (b₂ - β b₁)).mp (by rw [map_sub, hcommR, hc₁, sub_self])
    obtain ⟨a₁, rfl⟩ := hα.2 a₂
    exact ⟨f₁ a₁ + b₁, by rw [map_add, hcommL, ha₂, sub_add_cancel]⟩
section ExtOne
/-- First Yoneda extension group `Ext¹_ℤ(M, N)` via `CategoryTheory.Abelian.Ext`. -/
abbrev AbelianGroupExtOne (M N : Type v) [AddCommGroup M] [AddCommGroup N] : Type v :=
  Abelian.Ext.{v} (ModuleCat.of ℤ M) (ModuleCat.of ℤ N) 1
section ExtOneOps
variable {M M₁ M₂ M₃ N N₁ N₂ N₃ : Type v} [AddCommGroup M] [AddCommGroup M₁] [AddCommGroup M₂]
  [AddCommGroup M₃] [AddCommGroup N] [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃]
/-- Covariant postcomposition `Ext¹_ℤ(M, N₁) →+ Ext¹_ℤ(M, N₂)`. -/
noncomputable def abelianGroupExtOneMapRight (φ : N₁ →+ N₂) :
    AbelianGroupExtOne M N₁ →+ AbelianGroupExtOne M N₂ :=
  (Abelian.Ext.mk₀ (ModuleCat.ofHom φ.toIntLinearMap)).postcomp (ModuleCat.of ℤ M) (add_zero 1)

/-- Contravariant precomposition `Ext¹_ℤ(M₂, N) →+ Ext¹_ℤ(M₁, N)`. -/
noncomputable def abelianGroupExtOneMapLeft (ψ : M₁ →+ M₂) :
    AbelianGroupExtOne M₂ N →+ AbelianGroupExtOne M₁ N :=
  (Abelian.Ext.mk₀ (ModuleCat.ofHom ψ.toIntLinearMap)).precomp (ModuleCat.of ℤ N) (zero_add 1)

@[simp, grind =] lemma abelianGroupExtOneMapRight_zero :
    abelianGroupExtOneMapRight (M := M) (0 : N₁ →+ N₂) = 0 := by
  ext e; have h0 : ModuleCat.ofHom (0 : N₁ →+ N₂).toIntLinearMap = 0 := by ext; rfl
  change e.comp (Abelian.Ext.mk₀ _) (add_zero 1) = 0
  rw [h0, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]

@[simp, grind =] lemma abelianGroupExtOneMapRight_id :
    abelianGroupExtOneMapRight (M := M) (AddMonoidHom.id N) = AddMonoidHom.id _ := by
  ext e; have hid : ModuleCat.ofHom (AddMonoidHom.id N).toIntLinearMap = 𝟙 _ := by ext; rfl
  change e.comp (Abelian.Ext.mk₀ _) (add_zero 1) = e; rw [hid, Abelian.Ext.comp_mk₀_id]

/-- Covariant `Ext¹_ℤ(M, -)` preserves composition of group homomorphisms. -/
lemma abelianGroupExtOneMapRight_comp (ψ : N₂ →+ N₃) (φ : N₁ →+ N₂) :
    abelianGroupExtOneMapRight (M := M) (ψ.comp φ) =
      (abelianGroupExtOneMapRight ψ).comp (abelianGroupExtOneMapRight φ) := by
  ext e; have hcomp : ModuleCat.ofHom (ψ.comp φ).toIntLinearMap =
      ModuleCat.ofHom φ.toIntLinearMap ≫ ModuleCat.ofHom ψ.toIntLinearMap := by ext; rfl
  change e.comp (Abelian.Ext.mk₀ _) (add_zero 1) =
    (e.comp (Abelian.Ext.mk₀ _) (add_zero 1)).comp (Abelian.Ext.mk₀ _) (add_zero 1)
  rw [hcomp, ← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.comp_assoc_of_third_deg_zero]

@[simp, grind =] lemma abelianGroupExtOneMapLeft_id :
    abelianGroupExtOneMapLeft (N := N) (AddMonoidHom.id M) = AddMonoidHom.id _ := by
  ext e; have hid : ModuleCat.ofHom (AddMonoidHom.id M).toIntLinearMap = 𝟙 _ := by ext; rfl
  change (Abelian.Ext.mk₀ _).comp e (zero_add 1) = e; rw [hid, Abelian.Ext.mk₀_id_comp]

/-- Contravariant `Ext¹_ℤ(-, N)` reverses composition of group homomorphisms. -/
lemma abelianGroupExtOneMapLeft_comp (ψ : M₂ →+ M₃) (φ : M₁ →+ M₂) :
    abelianGroupExtOneMapLeft (N := N) (ψ.comp φ) =
      (abelianGroupExtOneMapLeft φ).comp (abelianGroupExtOneMapLeft ψ) := by
  ext e; have hcomp : ModuleCat.ofHom (ψ.comp φ).toIntLinearMap =
      ModuleCat.ofHom φ.toIntLinearMap ≫ ModuleCat.ofHom ψ.toIntLinearMap := by ext; rfl
  change (Abelian.Ext.mk₀ _).comp e (zero_add 1) =
    (Abelian.Ext.mk₀ _).comp ((Abelian.Ext.mk₀ _).comp e (zero_add 1)) (zero_add 1)
  rw [hcomp, ← Abelian.Ext.mk₀_comp_mk₀]
  exact Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1)

private lemma bijective_of_hom_inv {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {f : X →+ Y} (g : Y →+ X) (hL : g.comp f = AddMonoidHom.id X)
    (hR : f.comp g = AddMonoidHom.id Y) : Function.Bijective f :=
  ⟨Function.LeftInverse.injective (g := g) (DFunLike.congr_fun hL),
   Function.RightInverse.surjective (g := g) (DFunLike.congr_fun hR)⟩
end ExtOneOps
/-- A bijective homomorphism `N₁ →+ N₂` induces a bijection on `Ext¹_ℤ(M, -)`. -/
lemma bijective_abelianGroupExtOneMapRight_of_bijective (M : Type v) [AddCommGroup M]
    {N₁ N₂ : Type v} [AddCommGroup N₁] [AddCommGroup N₂] {φ : N₁ →+ N₂}
    (hφ : Function.Bijective φ) : Function.Bijective (abelianGroupExtOneMapRight (M := M) φ) := by
  let e := AddEquiv.ofBijective φ hφ
  refine bijective_of_hom_inv (abelianGroupExtOneMapRight e.symm.toAddMonoidHom) ?_ ?_ <;>
    rw [← abelianGroupExtOneMapRight_comp]
  · rw [show e.symm.toAddMonoidHom.comp φ = AddMonoidHom.id N₁ from AddMonoidHom.ext e.left_inv,
      abelianGroupExtOneMapRight_id]
  · rw [show φ.comp e.symm.toAddMonoidHom = AddMonoidHom.id N₂ from AddMonoidHom.ext e.right_inv,
      abelianGroupExtOneMapRight_id]

/-- A bijective homomorphism `M₁ →+ M₂` induces a bijection on `Ext¹_ℤ(-, N)`. -/
lemma bijective_abelianGroupExtOneMapLeft_of_bijective (N : Type v) [AddCommGroup N]
    {M₁ M₂ : Type v} [AddCommGroup M₁] [AddCommGroup M₂] {ψ : M₁ →+ M₂}
    (hψ : Function.Bijective ψ) : Function.Bijective (abelianGroupExtOneMapLeft (N := N) ψ) := by
  let e := AddEquiv.ofBijective ψ hψ
  refine bijective_of_hom_inv (abelianGroupExtOneMapLeft e.symm.toAddMonoidHom) ?_ ?_ <;>
    rw [← abelianGroupExtOneMapLeft_comp]
  · rw [show ψ.comp e.symm.toAddMonoidHom = AddMonoidHom.id M₂ from AddMonoidHom.ext e.right_inv,
      abelianGroupExtOneMapLeft_id]
  · rw [show e.symm.toAddMonoidHom.comp ψ = AddMonoidHom.id M₁ from AddMonoidHom.ext e.left_inv,
      abelianGroupExtOneMapLeft_id]

/-- Projective `ℤ`-modules have vanishing `Ext¹_ℤ(M, N)`. -/
theorem subsingleton_abelianGroupExtOne_of_projective (M N : Type v) [AddCommGroup M]
    [AddCommGroup N] [Module.Projective ℤ M] : Subsingleton (AbelianGroupExtOne M N) :=
  Abelian.Ext.subsingleton_of_projective (ModuleCat.of ℤ M) (ModuleCat.of ℤ N) 0

/-- Free `ℤ`-modules have vanishing `Ext¹_ℤ(M, N)`. -/
theorem subsingleton_abelianGroupExtOne_of_free (M N : Type v) [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ M] : Subsingleton (AbelianGroupExtOne M N) :=
  subsingleton_abelianGroupExtOne_of_projective M N

/-- If `N` is a subsingleton, `Ext¹_ℤ(M, N)` is a subsingleton. -/
theorem subsingleton_abelianGroupExtOne_of_subsingleton_right (M N : Type v) [AddCommGroup M]
    [AddCommGroup N] [Subsingleton N] : Subsingleton (AbelianGroupExtOne M N) :=
  subsingleton_of_forall_eq 0 fun e ↦ by
    have h0 : AddMonoidHom.id N = 0 := Subsingleton.elim _ _
    simpa [h0] using (DFunLike.congr_fun (abelianGroupExtOneMapRight_id (M := M) (N := N)) e).symm
end ExtOne
/-- Universe-lifted `ModuleCat.{v} (ULift.{v} ℤ)` object associated to an abelian group `M`. -/
noncomputable def liftIntModuleCatObj (M : Type v) [AddCommGroup M] :
    ModuleCat.{v} (ULift.{v} ℤ) :=
  let _ : Algebra (ULift.{v} ℤ) ℤ := ULift.algebra' ℤ ℤ
  let _ : Module (ULift.{v} ℤ) M := RestrictScalars.module (ULift.{v} ℤ) ℤ M
  ModuleCat.of (ULift.{v} ℤ) (RestrictScalars (ULift.{v} ℤ) ℤ M)

/-- First torsion group `Tor₁^ℤ(M, N)` via `CategoryTheory.Tor` on `ModuleCat.{v} (ULift.{v} ℤ)`. -/
abbrev AbelianGroupTorOne (M N : Type v) [AddCommGroup M] [AddCommGroup N] : Type v :=
  (((Tor (ModuleCat.{v} (ULift.{v} ℤ)) 1).obj (liftIntModuleCatObj M)).obj
    (liftIntModuleCatObj N) : ModuleCat.{v} (ULift.{v} ℤ))

private lemma lTensor_injective_of_flat_quotient {R : Type v} [CommRing R] {K P N M : Type v}
    [AddCommGroup K] [Module R K] [AddCommGroup P] [Module R P] [AddCommGroup N] [Module R N]
    [AddCommGroup M] [Module R M] [Module.Flat R N] {ι : K →ₗ[R] P} {ε : P →ₗ[R] N}
    (hι : Function.Injective ι) (hε : Function.Surjective ε) (hex : Function.Exact ι ε) :
    Function.Injective (ι.lTensor M) := by
  let F := M →₀ R; let π : F →ₗ[R] M := Finsupp.linearCombination R id
  have hπ : Function.Surjective π := Finsupp.linearCombination_id_surjective R M
  let L := LinearMap.ker π
  have hLπ : Function.Exact L.subtype π := fun x ↦ Iff.symm (by simp [L, LinearMap.mem_ker])
  rw [injective_iff_map_eq_zero]; intro x hx
  obtain ⟨xF, rfl⟩ := LinearMap.rTensor_surjective K hπ x
  obtain ⟨y, hy⟩ := (rTensor_exact P hLπ hπ (ι.lTensor F xF)).mp (by
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
      LinearMap.comp_apply, hx])
  obtain ⟨z, rfl⟩ := (lTensor_exact L hex hε y).mp
    (Module.Flat.rTensor_preserves_injective_linearMap L.subtype L.injective_subtype <| by
      rw [map_zero, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, hy, ← LinearMap.comp_apply,
        ← LinearMap.lTensor_comp, hex.linearMap_comp_eq_zero, LinearMap.lTensor_zero,
        LinearMap.zero_apply])
  have hzF : xF = L.subtype.rTensor K z :=
    Module.Flat.lTensor_preserves_injective_linearMap ι hι <| by
      rw [← hy, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply]
  rw [hzF, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hLπ.linearMap_comp_eq_zero,
    LinearMap.rTensor_zero, LinearMap.zero_apply]

private lemma isZero_tor_one_of_flat_left {R : Type v} [CommRing R] (M N : ModuleCat.{v} R)
    [Module.Flat R M] : IsZero (((Tor (ModuleCat.{v} R) 1).obj M).obj N) := by
  obtain ⟨P⟩ : Nonempty (ProjectiveResolution N) := HasProjectiveResolution.out
  refine IsZero.of_iso ?_ (P.isoLeftDerivedObj ((tensoringLeft (ModuleCat.{v} R)).obj M) 1)
  erw [← HomologicalComplex.exactAt_iff_isZero_homology]
  rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  exact Module.Flat.lTensor_exact M
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (P.exact_succ 0))

private lemma isZero_tor_one_of_flat_right {R : Type v} [CommRing R] (M N : ModuleCat.{v} R)
    [Module.Flat R N] : IsZero (((Tor (ModuleCat.{v} R) 1).obj M).obj N) := by
  obtain ⟨P⟩ : Nonempty (ProjectiveResolution N) := HasProjectiveResolution.out
  refine IsZero.of_iso ?_ (P.isoLeftDerivedObj ((tensoringLeft (ModuleCat.{v} R)).obj M) 1)
  erw [← HomologicalComplex.exactAt_iff_isZero_homology]
  rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  let d₂ := (P.complex.d 2 1).hom; let d₁ := (P.complex.d 1 0).hom
  let e₀ := (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 N).toLinearEquiv
  let ε : P.complex.X 0 →ₗ[R] N := e₀.toLinearMap.comp (P.π.f 0).hom
  have hd₁₂ : Function.Exact d₂ d₁ :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (P.exact_succ 0)
  have hd₁ε₀ : Function.Exact d₁ (P.π.f 0).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp P.exact₀
  have hε : Function.Surjective ε :=
    e₀.surjective.comp ((ModuleCat.epi_iff_surjective (P.π.f 0)).mp inferInstance)
  have hι := lTensor_injective_of_flat_quotient (LinearMap.range d₁).injective_subtype hε
    (fun y ↦ ((e₀.map_eq_zero_iff).trans (hd₁ε₀ y)).trans (by simp)) (M := M)
  have hexq :=
    lTensor_exact M (fun y ↦ (Subtype.ext_iff).trans (hd₁₂ y)) d₁.surjective_rangeRestrict
  exact fun w hw ↦ (hexq w).mp (hι (by
    rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]; exact hw))

private lemma flat_liftIntModuleCatObj_of_isTorsionFree (M : Type v) [AddCommGroup M]
    [Module.IsTorsionFree ℤ M] : Module.Flat (ULift.{v} ℤ) (liftIntModuleCatObj M) := by
  let _ : Algebra (ULift.{v} ℤ) ℤ := ULift.algebra' ℤ ℤ
  have hflatZ : Module.Flat ℤ M := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
      ← Submodule.isTorsionFree_iff_torsion_eq_bot]; infer_instance
  exact Module.Flat.ulift_left_iff.mpr hflatZ

private lemma subsingleton_of_isZero_tor {M N : Type v} [AddCommGroup M] [AddCommGroup N]
    (hz : IsZero (((Tor (ModuleCat.{v} (ULift.{v} ℤ)) 1).obj (liftIntModuleCatObj M)).obj
      (liftIntModuleCatObj N))) : Subsingleton (AbelianGroupTorOne M N) :=
  subsingleton_of_forall_eq 0 fun x ↦
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (hz.eq_of_src (𝟙 _) 0)) x

/-- If `M` is torsion-free over `ℤ`, then `Tor₁^ℤ(M, N) = 0`. -/
theorem subsingleton_abelianGroupTorOne_of_isTorsionFree_left (M N : Type v) [AddCommGroup M]
    [AddCommGroup N] [Module.IsTorsionFree ℤ M] : Subsingleton (AbelianGroupTorOne M N) :=
  have := flat_liftIntModuleCatObj_of_isTorsionFree M
  subsingleton_of_isZero_tor (isZero_tor_one_of_flat_left _ _)

/-- If `N` is torsion-free over `ℤ`, then `Tor₁^ℤ(M, N) = 0`. -/
theorem subsingleton_abelianGroupTorOne_of_isTorsionFree_right (M N : Type v) [AddCommGroup M]
    [AddCommGroup N] [Module.IsTorsionFree ℤ N] : Subsingleton (AbelianGroupTorOne M N) :=
  have := flat_liftIntModuleCatObj_of_isTorsionFree N
  subsingleton_of_isZero_tor (isZero_tor_one_of_flat_right _ _)
end HomologicalAlgebra

/-! ### 3. Equivariant Kasparov Cycles, `2 × 2` Rotation Homotopy, and `KasparovKK` -/
section ProdModuleHelpers
variable {B₀ E₁ E₂ : Type u} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
/-- Block-diagonal continuous `ℂ`-linear map on `C⋆ᵐᵒᵈ(B₀ᵐᵒᵖ, E₁ × E₂)`. -/
noncomputable def cstarProdMapCLM (T₁ : E₁ →L[ℂ] E₁) (T₂ : E₂ →L[ℂ] E₂) :
    C⋆ᵐᵒᵈ(B₀ᵐᵒᵖ, E₁ × E₂) →L[ℂ] C⋆ᵐᵒᵈ(B₀ᵐᵒᵖ, E₁ × E₂) :=
  ((equivL (R := ℂ) (A := B₀ᵐᵒᵖ) (E := E₁ × E₂)).symm.toContinuousLinearMap).comp
    ((T₁.prodMap T₂).comp (equivL (R := ℂ) (A := B₀ᵐᵒᵖ) (E := E₁ × E₂)).toContinuousLinearMap)

@[simp] lemma cstarProdMapCLM_fst (T₁ : E₁ →L[ℂ] E₁) (T₂ : E₂ →L[ℂ] E₂)
    (x : C⋆ᵐᵒᵈ(B₀ᵐᵒᵖ, E₁ × E₂)) : (cstarProdMapCLM (B₀ := B₀) T₁ T₂ x).fst = T₁ x.fst := rfl

@[simp] lemma cstarProdMapCLM_snd (T₁ : E₁ →L[ℂ] E₁) (T₂ : E₂ →L[ℂ] E₂)
    (x : C⋆ᵐᵒᵈ(B₀ᵐᵒᵖ, E₁ × E₂)) : (cstarProdMapCLM (B₀ := B₀) T₁ T₂ x).snd = T₂ x.snd := rfl

/-- Block-diagonal continuous `ℝ`-linear map on `C⋆ᵐᵒᵈ(B₀ᵐᵒᵖ, E₁ × E₂)`. -/
noncomputable def cstarProdMapRealCLM (T₁ : E₁ →L[ℝ] E₁) (T₂ : E₂ →L[ℝ] E₂) :
    C⋆ᵐᵒᵈ(B₀ᵐᵒᵖ, E₁ × E₂) →L[ℝ] C⋆ᵐᵒᵈ(B₀ᵐᵒᵖ, E₁ × E₂) :=
  ((equivL (R := ℝ) (A := B₀ᵐᵒᵖ) (E := E₁ × E₂)).symm.toContinuousLinearMap).comp
    ((T₁.prodMap T₂).comp (equivL (R := ℝ) (A := B₀ᵐᵒᵖ) (E := E₁ × E₂)).toContinuousLinearMap)

@[simp] lemma cstarProdMapRealCLM_fst (T₁ : E₁ →L[ℝ] E₁) (T₂ : E₂ →L[ℝ] E₂)
    (x : C⋆ᵐᵒᵈ(B₀ᵐᵒᵖ, E₁ × E₂)) : (cstarProdMapRealCLM (B₀ := B₀) T₁ T₂ x).fst = T₁ x.fst := rfl

@[simp] lemma cstarProdMapRealCLM_snd (T₁ : E₁ →L[ℝ] E₁) (T₂ : E₂ →L[ℝ] E₂)
    (x : C⋆ᵐᵒᵈ(B₀ᵐᵒᵖ, E₁ × E₂)) : (cstarProdMapRealCLM (B₀ := B₀) T₁ T₂ x).snd = T₂ x.snd := rfl
end ProdModuleHelpers
/-- Extensionality for elements of `C⋆ᵐᵒᵈ(B₀ᵐᵒᵖ, E₁ × E₂)` via their `.fst` and `.snd`
projections. -/
lemma cstarProd_ext {B₀ E₁ E₂ : Type u} {x y : C⋆ᵐᵒᵈ(B₀ᵐᵒᵖ, E₁ × E₂)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithCStarModule.equiv B₀ᵐᵒᵖ (E₁ × E₂)).injective (Prod.ext h₁ h₂)
section EquivariantKasparovCycles
variable {G : Type v} {A B : Type u} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
/-- Pointwise `⋆`-algebra automorphism on `C([0,1], B)` induced by `e : B ≃⋆ₐ[ℂ] B`. -/
noncomputable def intervalPointwiseStarAlgEquiv (e : B ≃⋆ₐ[ℂ] B) :
    C(unitInterval, B) ≃⋆ₐ[ℂ] C(unitInterval, B) where
  toFun f := ⟨fun t ↦ e (f t), (StarAlgEquiv.isometry e).continuous.comp f.continuous⟩
  invFun f := ⟨fun t ↦ e.symm (f t), (StarAlgEquiv.isometry e.symm).continuous.comp f.continuous⟩
  left_inv f := (by ext t; exact e.left_inv (f t))
  right_inv f := (by ext t; exact e.right_inv (f t))
  map_mul' _ _ := (by ext t; exact map_mul e _ _); map_add' _ _ := (by ext t; exact map_add e _ _)
  map_smul' _ _ := (by ext t; exact map_smul e _ _); map_star' _ := (by ext t; exact map_star e _)

/-- Pointwise `ℤ/2ℤ`-graded `G`-`C*`-algebra structure on the cylinder `C([0,1], B)`. -/
noncomputable def GradedCStarAction.intervalCylinder (β : GradedCStarAction G B) :
    GradedCStarAction G C(unitInterval, B) where
  toMonoidHom :=
    { toFun g := intervalPointwiseStarAlgEquiv (β.toCStarAction g)
      map_one' := by ext f t; simp [intervalPointwiseStarAlgEquiv]
      map_mul' g h := by ext f t; simp [intervalPointwiseStarAlgEquiv, CStarAction.mul_apply] }
  continuous_orbit f :=
    (ContinuousMap.curry ⟨fun p : G × unitInterval ↦ β.toCStarAction p.1 (f p.2),
      β.toCStarAction.continuous.comp
        (continuous_fst.prodMk (f.continuous.comp continuous_snd))⟩).continuous
  grading := intervalPointwiseStarAlgEquiv β.grading
  grading_involutive f := (by ext t; exact β.grading_involutive (f t))
  grading_comm g f := (by ext t; exact β.grading_comm g (f t))
variable [PartialOrder B]
/-- Conjugating `T ∈ 𝓛_B(E)` by an equivariant unitary `G`-action compatible with `β`. -/
def gActionAdjointable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E]
    [CStarModule Bᵐᵒᵖ E] (β : GradedCStarAction G B) (U : G → (E →L[ℂ] E))
    (hU1 : ∀ x, U 1 x = x) (hUmul : ∀ g h x, U (g * h) x = U g (U h x))
    (hUinner : ∀ g x y, unop (inner Bᵐᵒᵖ (U g x) (U g y)) =
      β.toCStarAction g (unop (inner Bᵐᵒᵖ x y)))
    (g : G) (T : AdjointableEnd Bᵐᵒᵖ E) : AdjointableEnd Bᵐᵒᵖ E where
  toContinuousLinearMap := (U g).comp (T.toContinuousLinearMap.comp (U g⁻¹))
  adjoint := (U g).comp (T.adjoint.comp (U g⁻¹))
  inner_map_left' x y := unop_injective <| by
    have hUinv : ∀ z, U g (U g⁻¹ z) = z := fun z ↦ by rw [← hUmul, mul_inv_cancel, hU1]
    calc unop (inner Bᵐᵒᵖ (U g (T (U g⁻¹ x))) y)
        = β.toCStarAction g (unop (inner Bᵐᵒᵖ (T (U g⁻¹ x)) (U g⁻¹ y))) := by
          conv_lhs => rw [← hUinv y]; exact hUinner g _ _
      _ = β.toCStarAction g (unop (inner Bᵐᵒᵖ (U g⁻¹ x) (T.adjoint (U g⁻¹ y)))) := by
          rw [T.inner_map_left]
      _ = unop (inner Bᵐᵒᵖ x (U g (T.adjoint (U g⁻¹ y)))) := by rw [← hUinner, hUinv]

@[simp] lemma gActionAdjointable_apply {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] (β : GradedCStarAction G B) (U : G → (E →L[ℂ] E))
    (hU1 hUmul hUinner) (g : G) (T : AdjointableEnd Bᵐᵒᵖ E) (x : E) :
    gActionAdjointable β U hU1 hUmul hUinner g T x = U g (T (U g⁻¹ x)) := rfl

private lemma gActionAdjointable_zero {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] (β : GradedCStarAction G B) (U : G → (E →L[ℂ] E))
    (hU1 hUmul hUinner) (g : G) :
    gActionAdjointable β U hU1 hUmul hUinner g (0 : AdjointableEnd Bᵐᵒᵖ E) = 0 :=
  AdjointableMap.ext fun _ ↦ by simp

private lemma gActionAdjointable_neg {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] (β : GradedCStarAction G B) (U : G → (E →L[ℂ] E))
    (hU1 hUmul hUinner) (g : G) (T : AdjointableEnd Bᵐᵒᵖ E) :
    gActionAdjointable β U hU1 hUmul hUinner g (-T) =
      -gActionAdjointable β U hU1 hUmul hUinner g T :=
  AdjointableMap.ext fun x ↦ map_neg (U g) (T (U g⁻¹ x))

/-- Zero right `B`-module structure on `PUnit.{u + 1}`. -/
@[instance_reducible] def instSMulPUnitZero : SMul Bᵐᵒᵖ PUnit.{u + 1} where smul _ _ := PUnit.unit

/-- Zero Hilbert `B`-module structure on `PUnit.{u + 1}`. -/
@[instance_reducible] def instCStarModulePUnitZero : CStarModule Bᵐᵒᵖ PUnit.{u + 1} where
  inner _ _ := 0; inner_add_right := (by simp); inner_self_nonneg := le_rfl
  inner_self := (by simp); inner_op_smul_right := (by simp); inner_smul_right_complex := (by simp)
  star_inner _ _ := (by simp); norm_eq_sqrt_norm_inner_self := (by simp)
variable [StarOrderedRing B]
/-- The orthogonal direct sum of two countably generated Hilbert `B`-modules is countably
generated. -/
lemma cstarProd_countablyGenerated {E₁ E₂ : Type u}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
    (h₁ : ∃ s : Set E₁, s.Countable ∧
      Dense (Submodule.span ℂ {y : E₁ | ∃ x ∈ s, y = x ∨ ∃ b : B, y = op b • x} : Set E₁))
    (h₂ : ∃ s : Set E₂, s.Countable ∧
      Dense (Submodule.span ℂ {y : E₂ | ∃ x ∈ s, y = x ∨ ∃ b : B, y = op b • x} : Set E₂)) :
    ∃ s : Set C⋆ᵐᵒᵈ(Bᵐᵒᵖ, E₁ × E₂), s.Countable ∧
      Dense (Submodule.span ℂ {y : C⋆ᵐᵒᵈ(Bᵐᵒᵖ, E₁ × E₂) |
        ∃ x ∈ s, y = x ∨ ∃ b : B, y = op b • x} : Set C⋆ᵐᵒᵈ(Bᵐᵒᵖ, E₁ × E₂)) := by
  obtain ⟨s₁, hs₁c, hs₁d⟩ := h₁; obtain ⟨s₂, hs₂c, hs₂d⟩ := h₂
  let ι₁ := AdjointableMap.inl Bᵐᵒᵖ E₁ E₂; let ι₂ := AdjointableMap.inr Bᵐᵒᵖ E₁ E₂
  refine ⟨ι₁ '' s₁ ∪ ι₂ '' s₂, (hs₁c.image _).union (hs₂c.image _), fun x ↦ ?_⟩
  set M := Submodule.span ℂ {y : C⋆ᵐᵒᵈ(Bᵐᵒᵖ, E₁ × E₂) |
    ∃ x ∈ ι₁ '' s₁ ∪ ι₂ '' s₂, y = x ∨ ∃ b : B, y = op b • x}
  have lift : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E]
      [CStarModule Bᵐᵒᵖ E] (ι : AdjointableMap Bᵐᵒᵖ E C⋆ᵐᵒᵈ(Bᵐᵒᵖ, E₁ × E₂)) (s : Set E),
      (∀ v ∈ s, ι v ∈ ι₁ '' s₁ ∪ ι₂ '' s₂) →
      Dense (Submodule.span ℂ {y : E | ∃ x ∈ s, y = x ∨ ∃ b : B, y = op b • x} : Set E) →
      ∀ z : E, ι z ∈ M.topologicalClosure := fun ι s hsub hd z ↦
    map_mem_closure (f := ι) (map_continuous ι) (hd z) fun w hw ↦
      Submodule.span_induction (fun y hy ↦ by
        rcases hy with ⟨v, hv, hEq | ⟨b, hEq⟩⟩ <;> rw [hEq]
        · exact Submodule.subset_span ⟨ι v, hsub v hv, Or.inl rfl⟩
        · exact Submodule.subset_span ⟨ι v, hsub v hv, Or.inr ⟨b, ι.map_op_smul _ _⟩⟩)
        (by rw [map_zero]; exact M.zero_mem)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact M.add_mem ha hb)
        (fun r _ _ ha ↦ by rw [map_smul]; exact M.smul_mem r ha) hw
  have hx : x = ι₁ x.fst + ι₂ x.snd := cstarProd_ext (by simp [ι₁, ι₂]) (by simp [ι₁, ι₂])
  rw [hx]
  exact M.topologicalClosure.add_mem (lift ι₁ s₁ (fun v hv ↦ Or.inl ⟨v, hv, rfl⟩) hs₁d x.fst)
    (lift ι₂ s₂ (fun v hv ↦ Or.inr ⟨v, hv, rfl⟩) hs₂d x.snd)

/-- An equivariant Kasparov `(A, B)`-cycle `(E, γ_E, U, φ, F)` between `ℤ/2ℤ`-graded
`G`-`C*`-algebras `α` and `β`. -/
structure EquivariantKasparovCycle (α : GradedCStarAction G A) (β : GradedCStarAction G B) where
  /-- The underlying carrier type of the Hilbert `B`-module. -/
  carrier : Type u
  /-- Normed additive commutative group structure on `carrier`. -/
  instNormedAddCommGroup : NormedAddCommGroup carrier
  /-- Complex normed vector space structure on `carrier`. -/
  instNormedSpace : NormedSpace ℂ carrier
  /-- Completeness of `carrier`. -/
  instCompleteSpace : CompleteSpace carrier
  /-- Right `B`-module action via `Bᵐᵒᵖ`. -/
  instSMul : SMul Bᵐᵒᵖ carrier
  /-- Hilbert `B`-module (`CStarModule Bᵐᵒᵖ`) structure on `carrier`. -/
  instCStarModule : CStarModule Bᵐᵒᵖ carrier
  /-- Countable generation of the Hilbert `B`-module. -/
  countablyGenerated : ∃ s : Set carrier, s.Countable ∧
    Dense (Submodule.span ℂ {y : carrier | ∃ x ∈ s, y = x ∨ ∃ b : B, y = op b • x} : Set carrier)
  /-- The `ℤ/2ℤ`-grading involution on the Hilbert `B`-module. -/
  grading : carrier →L[ℂ] carrier
  /-- `grading` is involutive. -/
  grading_involutive : ∀ x : carrier, grading (grading x) = x
  /-- `grading` is `β.grading`-semilinear for the right `B`-action. -/
  grading_smul : ∀ (b : B) (x : carrier), grading (op b • x) = op (β.grading b) • grading x
  /-- `grading` intertwines the `B`-valued inner product with `β.grading`. -/
  grading_inner : ∀ x y : carrier,
    unop (inner Bᵐᵒᵖ (grading x) (grading y)) = β.grading (unop (inner Bᵐᵒᵖ x y))
  /-- The strongly continuous isometric `G`-action on the Hilbert `B`-module. -/
  groupAction : G → (carrier →L[ℂ] carrier)
  /-- Identity element of `G` acts trivially. -/
  groupAction_one : ∀ x : carrier, groupAction 1 x = x
  /-- Multiplicativity of the `G`-action. -/
  groupAction_mul : ∀ (g h : G) (x : carrier),
    groupAction (g * h) x = groupAction g (groupAction h x)
  /-- Compatibility of the `G`-action with the right `B`-module action. -/
  groupAction_smul : ∀ (g : G) (b : B) (x : carrier),
    groupAction g (op b • x) = op (β.toCStarAction g b) • groupAction g x
  /-- Compatibility of the `G`-action with the `B`-valued inner product. -/
  groupAction_inner : ∀ (g : G) (x y : carrier),
    unop (inner Bᵐᵒᵖ (groupAction g x) (groupAction g y)) =
      β.toCStarAction g (unop (inner Bᵐᵒᵖ x y))
  /-- The `G`-action preserves the `ℤ/2ℤ`-grading. -/
  groupAction_grading : ∀ (g : G) (x : carrier),
    groupAction g (grading x) = grading (groupAction g x)
  /-- Strong continuity of orbit maps `g ↦ groupAction g x`. -/
  continuous_groupAction : ∀ x : carrier, Continuous fun g ↦ groupAction g x
  /-- The degree-zero `G`-equivariant `⋆`-representation of `A` as adjointable operators. -/
  rep : A →⋆ₙₐ[ℂ] AdjointableEnd Bᵐᵒᵖ carrier
  /-- `rep` has degree zero with respect to the gradings on `A` and `carrier`. -/
  rep_grading : ∀ (a : A) (x : carrier), grading (rep a x) = rep (α.grading a) (grading x)
  /-- `rep` is `G`-equivariant. -/
  rep_equivariant : ∀ (g : G) (a : A) (x : carrier),
    groupAction g (rep a x) = rep (α.toCStarAction g a) (groupAction g x)
  /-- The odd Fredholm operator `F ∈ 𝓛_B(E)` satisfying the Kasparov compactness axioms. -/
  operator : AdjointableEnd Bᵐᵒᵖ carrier
  /-- `operator` anticommutes with `grading` (odd degree). -/
  operator_odd : ∀ x : carrier, grading (operator x) = -(operator (grading x))
  /-- Graded commutators `[F, φ(a)]` lie in the compact ideal. -/
  commutator_mem_compact : ∀ a : A,
    operator * rep a - rep (α.grading a) * operator ∈ AdjointableEnd.compactIdeal Bᵐᵒᵖ carrier
  /-- `φ(a) (F - F^*)` lies in the compact ideal. -/
  skew_mem_compact : ∀ a : A,
    rep a * (operator - star operator) ∈ AdjointableEnd.compactIdeal Bᵐᵒᵖ carrier
  /-- `φ(a) (F² - 1)` lies in the compact ideal. -/
  sq_sub_one_mem_compact : ∀ a : A,
    rep a * (operator * operator - 1) ∈ AdjointableEnd.compactIdeal Bᵐᵒᵖ carrier
  /-- `φ(a) (g · F - F)` lies in the compact ideal for all `g : G` and `a : A`. -/
  gAction_sub_mem_compact : ∀ (g : G) (a : A),
    rep a * (gActionAdjointable β groupAction groupAction_one groupAction_mul
      groupAction_inner g operator - operator) ∈ AdjointableEnd.compactIdeal Bᵐᵒᵖ carrier
  /-- Norm continuity of `g ↦ φ(a) (g · F)` for every `a : A`. -/
  continuous_rep_mul_gAction : ∀ a : A,
    Continuous fun g ↦ rep a * gActionAdjointable β groupAction groupAction_one groupAction_mul
      groupAction_inner g operator
attribute [instance] EquivariantKasparovCycle.instNormedAddCommGroup
  EquivariantKasparovCycle.instNormedSpace EquivariantKasparovCycle.instCompleteSpace
  EquivariantKasparovCycle.instSMul EquivariantKasparovCycle.instCStarModule
namespace EquivariantKasparovCycle
variable {α : GradedCStarAction G A} {β : GradedCStarAction G B}
/-- The `G`-action on `AdjointableEnd Bᵐᵒᵖ c.carrier` of an equivariant Kasparov cycle. -/
def gActionOp (c : EquivariantKasparovCycle α β) (g : G)
    (T : AdjointableEnd Bᵐᵒᵖ c.carrier) : AdjointableEnd Bᵐᵒᵖ c.carrier :=
  gActionAdjointable β c.groupAction c.groupAction_one c.groupAction_mul c.groupAction_inner g T

@[simp] lemma gActionOp_apply (c : EquivariantKasparovCycle α β) (g : G)
    (T : AdjointableEnd Bᵐᵒᵖ c.carrier) (x : c.carrier) :
    c.gActionOp g T x = c.groupAction g (T (c.groupAction g⁻¹ x)) := rfl

/-- A Kasparov cycle is degenerate if all four Kasparov defects vanish identically. -/
def IsDegenerate (c : EquivariantKasparovCycle α β) : Prop :=
  (∀ a : A, c.operator * c.rep a - c.rep (α.grading a) * c.operator = 0) ∧
  (∀ a : A, c.rep a * (c.operator - star c.operator) = 0) ∧
  (∀ a : A, c.rep a * (c.operator * c.operator - 1) = 0) ∧
  (∀ (g : G) (a : A), c.rep a * (c.gActionOp g c.operator - c.operator) = 0)

@[simp, grind =] lemma isDegenerate_iff (c : EquivariantKasparovCycle α β) : c.IsDegenerate ↔
    (∀ a : A, c.operator * c.rep a - c.rep (α.grading a) * c.operator = 0) ∧
    (∀ a : A, c.rep a * (c.operator - star c.operator) = 0) ∧
    (∀ a : A, c.rep a * (c.operator * c.operator - 1) = 0) ∧
    (∀ (g : G) (a : A), c.rep a * (c.gActionOp g c.operator - c.operator) = 0) := Iff.rfl

/-- The zero equivariant Kasparov cycle on `PUnit.{u + 1}`. -/
noncomputable def zero (α : GradedCStarAction G A) (β : GradedCStarAction G B) :
    EquivariantKasparovCycle α β :=
  let _ := instSMulPUnitZero (B := B); let _ := instCStarModulePUnitZero (B := B)
  { carrier := PUnit.{u + 1}, instNormedAddCommGroup := inferInstance,
    instNormedSpace := inferInstance, instCompleteSpace := inferInstance,
    instSMul := instSMulPUnitZero, instCStarModule := instCStarModulePUnitZero,
    countablyGenerated := ⟨∅, Set.countable_empty, fun x ↦ by
      rw [Subsingleton.elim x 0]; exact subset_closure (Submodule.zero_mem _)⟩,
    grading := 0, grading_involutive := fun _ ↦ rfl, grading_smul := fun _ _ ↦ rfl,
    grading_inner := fun _ _ ↦ by change (0 : B) = β.grading 0; simp,
    groupAction := fun _ ↦ 0, groupAction_one := fun _ ↦ rfl, groupAction_mul := fun _ _ _ ↦ rfl,
    groupAction_smul := fun _ _ _ ↦ rfl,
    groupAction_inner := fun _ _ _ ↦ by change (0 : B) = β.toCStarAction _ 0; simp,
    groupAction_grading := fun _ _ ↦ rfl, continuous_groupAction := fun _ ↦ continuous_const,
    rep := 0, rep_grading := fun _ _ ↦ rfl, rep_equivariant := fun _ _ _ ↦ rfl,
    operator := 0, operator_odd := fun _ ↦ rfl,
    commutator_mem_compact := fun _ ↦ by simp, skew_mem_compact := fun _ ↦ by simp,
    sq_sub_one_mem_compact := fun _ ↦ by simp, gAction_sub_mem_compact := fun _ _ ↦ by simp,
    continuous_rep_mul_gAction := fun _ ↦ by simpa using continuous_const }

/-- The zero cycle is degenerate. -/
theorem isDegenerate_zero : (zero α β).IsDegenerate := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ _ ↦ ?_⟩ <;>
    exact AdjointableMap.ext fun _ ↦ Subsingleton.elim (α := PUnit.{u + 1}) _ _

/-- The grading-reversed opposite cycle `-(E, γ_E, U, φ, F) = (E, -γ_E, U, φ ∘ γ_A, -F)`. -/
noncomputable def opposite (c : EquivariantKasparovCycle α β) : EquivariantKasparovCycle α β :=
  { c with
    grading := -c.grading, grading_involutive := fun x ↦ by simp [c.grading_involutive x]
    grading_smul := fun b x ↦ by
      change -c.grading (op b • x) = op (β.grading b) • (-c.grading x)
      rw [c.grading_smul b x]; exact CStarModule.ext_inner_left (A := Bᵐᵒᵖ) fun _ ↦ by simp
    grading_inner := fun x y ↦ by
      change unop (inner Bᵐᵒᵖ (-c.grading x) (-c.grading y)) = β.grading (unop (inner Bᵐᵒᵖ x y))
      rw [CStarModule.inner_neg_left, CStarModule.inner_neg_right, neg_neg, c.grading_inner]
    groupAction_grading := fun g x ↦ by simp [c.groupAction_grading g x]
    rep := c.rep.comp α.grading.toNonUnitalStarAlgHom
    rep_grading := fun a x ↦ by simp [c.rep_grading (α.grading a) x]
    rep_equivariant := fun g a x ↦ by
      change c.groupAction g (c.rep (α.grading a) x) =
        c.rep (α.grading (α.toCStarAction g a)) (c.groupAction g x)
      rw [c.rep_equivariant g (α.grading a) x, α.grading_comm g a]
    operator := -c.operator, operator_odd := fun x ↦ by simp [c.operator_odd x]
    commutator_mem_compact := fun a ↦ by
      convert (AdjointableEnd.compactIdeal Bᵐᵒᵖ c.carrier).neg_mem
        (c.commutator_mem_compact (α.grading a)) using 1
      change (-c.operator) * c.rep (α.grading a) - c.rep (α.grading (α.grading a)) * (-c.operator) =
        -(c.operator * c.rep (α.grading a) - c.rep (α.grading (α.grading a)) * c.operator)
      rw [neg_mul, mul_neg, sub_neg_eq_add, neg_sub, sub_eq_neg_add, add_comm]
    skew_mem_compact := fun a ↦ by
      convert (AdjointableEnd.compactIdeal Bᵐᵒᵖ c.carrier).neg_mem
        (c.skew_mem_compact (α.grading a)) using 1
      change c.rep (α.grading a) * (-c.operator - star (-c.operator)) =
        -(c.rep (α.grading a) * (c.operator - star c.operator))
      rw [star_neg, neg_sub_neg, ← neg_sub, mul_neg]
    sq_sub_one_mem_compact := fun a ↦ by
      change c.rep (α.grading a) * ((-c.operator) * (-c.operator) - 1) ∈ _
      rw [neg_mul_neg]; exact c.sq_sub_one_mem_compact (α.grading a)
    gAction_sub_mem_compact := fun g a ↦ by
      convert (AdjointableEnd.compactIdeal Bᵐᵒᵖ c.carrier).neg_mem
        (c.gAction_sub_mem_compact g (α.grading a)) using 1
      change c.rep (α.grading a) * (gActionAdjointable β c.groupAction c.groupAction_one
        c.groupAction_mul c.groupAction_inner g (-c.operator) - (-c.operator)) = _
      rw [gActionAdjointable_neg, neg_sub_neg, ← neg_sub, mul_neg]
    continuous_rep_mul_gAction := fun a ↦ by
      have hfn : (fun g ↦ (c.rep.comp α.grading.toNonUnitalStarAlgHom) a *
          gActionAdjointable β c.groupAction c.groupAction_one c.groupAction_mul
            c.groupAction_inner g (-c.operator)) =
          fun g ↦ -(c.rep (α.grading a) * c.gActionOp g c.operator) := funext fun g ↦ by
        change c.rep (α.grading a) * gActionAdjointable _ _ _ _ _ g (-c.operator) = _
        rw [gActionAdjointable_neg, mul_neg]; rfl
      rw [hfn]; exact (c.continuous_rep_mul_gAction (α.grading a)).neg }

private lemma continuous_prodMapStarAlgHom {E₁ E₂ : Type u}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂] :
    Continuous (AdjointableMap.prodMapStarAlgHom (A := Bᵐᵒᵖ) (E₁ := E₁) (E₂ := E₂)) := by
  let inl := AdjointableMap.inl Bᵐᵒᵖ E₁ E₂; let inr := AdjointableMap.inr Bᵐᵒᵖ E₁ E₂
  let fst := AdjointableMap.fst Bᵐᵒᵖ E₁ E₂; let snd := AdjointableMap.snd Bᵐᵒᵖ E₁ E₂
  refine AddMonoidHomClass.continuous_of_bound _ (‖inl‖ * ‖fst‖ + ‖inr‖ * ‖snd‖) fun p ↦ ?_
  rw [AdjointableMap.prodMapStarAlgHom_apply, AdjointableMap.prodMap_def]
  have hbd : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E]
      [CStarModule Bᵐᵒᵖ E] (ι : AdjointableMap Bᵐᵒᵖ E C⋆ᵐᵒᵈ(Bᵐᵒᵖ, E₁ × E₂))
      (π : AdjointableMap Bᵐᵒᵖ C⋆ᵐᵒᵈ(Bᵐᵒᵖ, E₁ × E₂) E) (T : AdjointableEnd Bᵐᵒᵖ E),
      ‖T‖ ≤ ‖p‖ → ‖(ι.comp T).comp π‖ ≤ ‖ι‖ * ‖π‖ * ‖p‖ := fun ι π T hT ↦
    ((AdjointableMap.norm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
      ((AdjointableMap.norm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hT (norm_nonneg _)))
      (norm_nonneg _))).trans_eq (by ring)
  exact (norm_add_le _ _).trans ((add_le_add (hbd inl fst p.1 (norm_fst_le p))
    (hbd inr snd p.2 (norm_snd_le p))).trans_eq (by ring))

/-- Orthogonal direct sum `c₁ ⊕ c₂` of two equivariant Kasparov `(A, B)`-cycles. -/
noncomputable def directSum (c₁ c₂ : EquivariantKasparovCycle α β) :
    EquivariantKasparovCycle α β where
  carrier := C⋆ᵐᵒᵈ(Bᵐᵒᵖ, c₁.carrier × c₂.carrier)
  instNormedAddCommGroup := inferInstance; instNormedSpace := inferInstance
  instCompleteSpace := inferInstance; instSMul := inferInstance; instCStarModule := inferInstance
  countablyGenerated := cstarProd_countablyGenerated c₁.countablyGenerated c₂.countablyGenerated
  grading := cstarProdMapCLM c₁.grading c₂.grading
  grading_involutive x := cstarProd_ext (c₁.grading_involutive x.fst) (c₂.grading_involutive x.snd)
  grading_smul b x := cstarProd_ext (c₁.grading_smul b x.fst) (c₂.grading_smul b x.snd)
  grading_inner x y := by
    simp only [WithCStarModule.prod_inner, unop_add, map_add, cstarProdMapCLM_fst,
      cstarProdMapCLM_snd, c₁.grading_inner, c₂.grading_inner]
  groupAction g := cstarProdMapCLM (c₁.groupAction g) (c₂.groupAction g)
  groupAction_one x := cstarProd_ext (c₁.groupAction_one x.fst) (c₂.groupAction_one x.snd)
  groupAction_mul g h x :=
    cstarProd_ext (c₁.groupAction_mul g h x.fst) (c₂.groupAction_mul g h x.snd)
  groupAction_smul g b x :=
    cstarProd_ext (c₁.groupAction_smul g b x.fst) (c₂.groupAction_smul g b x.snd)
  groupAction_inner g x y := by
    simp only [WithCStarModule.prod_inner, unop_add, map_add, cstarProdMapCLM_fst,
      cstarProdMapCLM_snd, c₁.groupAction_inner, c₂.groupAction_inner]
  groupAction_grading g x :=
    cstarProd_ext (c₁.groupAction_grading g x.fst) (c₂.groupAction_grading g x.snd)
  continuous_groupAction x :=
    ((equivL (R := ℂ) (A := Bᵐᵒᵖ) (E := c₁.carrier × c₂.carrier)).symm).continuous.comp
      ((c₁.continuous_groupAction x.fst).prodMk (c₂.continuous_groupAction x.snd))
  rep := AdjointableMap.prodMapStarAlgHom.toNonUnitalStarAlgHom.comp (c₁.rep.prod c₂.rep)
  rep_grading a x := cstarProd_ext (by simp [c₁.rep_grading]) (by simp [c₂.rep_grading])
  rep_equivariant g a x :=
    cstarProd_ext (by simp [c₁.rep_equivariant]) (by simp [c₂.rep_equivariant])
  operator := AdjointableMap.prodMap c₁.operator c₂.operator
  operator_odd x := cstarProd_ext (by simp [c₁.operator_odd]) (by simp [c₂.operator_odd])
  commutator_mem_compact a := by
    convert AdjointableEnd.prodMap_mem_compactIdeal (c₁.commutator_mem_compact a)
      (c₂.commutator_mem_compact a) using 1
    exact AdjointableMap.ext fun _ ↦ cstarProd_ext (by simp) (by simp)
  skew_mem_compact a := by
    convert AdjointableEnd.prodMap_mem_compactIdeal (c₁.skew_mem_compact a)
      (c₂.skew_mem_compact a) using 1
    exact AdjointableMap.ext fun _ ↦
      cstarProd_ext (by simp [AdjointableMap.star_def]) (by simp [AdjointableMap.star_def])
  sq_sub_one_mem_compact a := by
    convert AdjointableEnd.prodMap_mem_compactIdeal (c₁.sq_sub_one_mem_compact a)
      (c₂.sq_sub_one_mem_compact a) using 1
    exact AdjointableMap.ext fun _ ↦ cstarProd_ext (by simp) (by simp)
  gAction_sub_mem_compact g a := by
    convert AdjointableEnd.prodMap_mem_compactIdeal (c₁.gAction_sub_mem_compact g a)
      (c₂.gAction_sub_mem_compact g a) using 1
    exact AdjointableMap.ext fun _ ↦ cstarProd_ext (by simp) (by simp)
  continuous_rep_mul_gAction a := by
    have hfn : ∀ h1 hm hi, (fun g ↦
        (AdjointableMap.prodMapStarAlgHom.toNonUnitalStarAlgHom.comp (c₁.rep.prod c₂.rep)) a *
          gActionAdjointable β (fun g ↦ cstarProdMapCLM (c₁.groupAction g) (c₂.groupAction g))
            h1 hm hi g (AdjointableMap.prodMap c₁.operator c₂.operator)) =
        fun g ↦ AdjointableMap.prodMapStarAlgHom
          (c₁.rep a * c₁.gActionOp g c₁.operator, c₂.rep a * c₂.gActionOp g c₂.operator) :=
      fun _ _ _ ↦ funext fun _ ↦ AdjointableMap.ext fun _ ↦ cstarProd_ext (by simp) (by simp)
    rw [hfn]
    exact (continuous_prodMapStarAlgHom (B := B)).comp
      ((c₁.continuous_rep_mul_gAction a).prodMk (c₂.continuous_rep_mul_gAction a))

/-- Equivariant Kasparov cycle `(B, γ_B, β, L ∘ f, 0)` induced by an equivariant degree-`0`
`⋆`-homomorphism `f : A →⋆ₙₐ[ℂ] B` into a `σ`-unital graded `G`-`C*`-algebra `B`. -/
noncomputable def ofStarHom (hB : IsSigmaUnitalCStarAlgebra B) {f : A →⋆ₙₐ[ℂ] B}
    (hf : IsEquivariantDegreeZeroStarHom α β f) : EquivariantKasparovCycle α β where
  carrier := B; instNormedAddCommGroup := inferInstance; instNormedSpace := inferInstance
  instCompleteSpace := inferInstance; instSMul := inferInstance; instCStarModule := inferInstance
  countablyGenerated := by
    obtain ⟨u, -, -, -, huL, -⟩ := hB
    exact ⟨Set.range u, Set.countable_range u, fun b ↦ mem_closure_of_tendsto (huL b)
      (Eventually.of_forall fun n ↦ Submodule.subset_span ⟨u n, ⟨n, rfl⟩, Or.inr ⟨b, rfl⟩⟩)⟩
  grading := β.gradingCLM; grading_involutive := β.grading_involutive
  grading_smul b x := map_mul β.grading x b
  grading_inner _ _ := by
    simp only [GradedCStarAction.gradingCLM_apply, CStarModule.unop_inner_mulOpposite, map_mul,
      map_star]
  groupAction := β.toCStarAction.toContinuousLinearMap
  groupAction_one _ := (by simp); groupAction_mul _ _ _ := (by simp [CStarAction.mul_apply])
  groupAction_smul _ _ _ := (by simp [MulOpposite.smul_eq_mul_unop, map_mul])
  groupAction_inner _ _ _ := by
    simp only [CStarAction.toContinuousLinearMap_apply, CStarModule.unop_inner_mulOpposite,
      map_mul, map_star]
  groupAction_grading g x := (by simp [β.grading_comm g x])
  continuous_groupAction x := by
    simpa [CStarAction.toContinuousLinearMap_apply] using β.toCStarAction.continuous_orbit x
  rep := AdjointableEnd.leftMulHom.comp f
  rep_grading a x := by
    simp only [GradedCStarAction.gradingCLM_apply, NonUnitalStarAlgHom.comp_apply,
      AdjointableEnd.leftMulHom_apply, map_mul, hf.1]
  rep_equivariant g a x := by
    simp only [CStarAction.toContinuousLinearMap_apply, NonUnitalStarAlgHom.comp_apply,
      AdjointableEnd.leftMulHom_apply, map_mul, hf.2]
  operator := 0; operator_odd _ := (by simp); commutator_mem_compact _ := (by simp)
  skew_mem_compact _ := (by simp)
  sq_sub_one_mem_compact a := by
    simp only [mul_zero, zero_sub, mul_neg, mul_one, NonUnitalStarAlgHom.comp_apply]
    exact (AdjointableEnd.compactIdeal Bᵐᵒᵖ B).neg_mem <|
      (AdjointableEnd.mem_compactSubalgebra_iff).mp
        (AdjointableEnd.leftMulHom_mem_compactSubalgebra (f a))
  gAction_sub_mem_compact g a := by
    rw [gActionAdjointable_zero, sub_self, mul_zero]; exact zero_mem _
  continuous_rep_mul_gAction a := by
    simp_rw [gActionAdjointable_zero, mul_zero]; exact continuous_const

/-- Contravariant pullback along an equivariant degree-`0` `⋆`-homomorphism `f : A' →⋆ₙₐ[ℂ] A`. -/
noncomputable def comap {A' : Type u} [NonUnitalCStarAlgebra A'] {α' : GradedCStarAction G A'}
    (c : EquivariantKasparovCycle α β) {f : A' →⋆ₙₐ[ℂ] A}
    (hf : IsEquivariantDegreeZeroStarHom α' α f) : EquivariantKasparovCycle α' β :=
  { c with
    rep := c.rep.comp f, rep_grading := fun a' x ↦ by simp [c.rep_grading (f a') x, hf.1 a']
    rep_equivariant := fun g a' x ↦ by simp [c.rep_equivariant g (f a') x, hf.2 g a']
    commutator_mem_compact := fun a' ↦ by
      change c.operator * c.rep (f a') - c.rep (f (α'.grading a')) * c.operator ∈ _
      rw [hf.1 a']; exact c.commutator_mem_compact (f a')
    skew_mem_compact := fun a' ↦ c.skew_mem_compact (f a')
    sq_sub_one_mem_compact := fun a' ↦ c.sq_sub_one_mem_compact (f a')
    gAction_sub_mem_compact := fun g a' ↦ c.gAction_sub_mem_compact g (f a')
    continuous_rep_mul_gAction := fun a' ↦ c.continuous_rep_mul_gAction (f a') }

/-- Unitary equivalence of equivariant Kasparov `(A, B)`-cycles. -/
def UnitarilyEquiv (c₁ c₂ : EquivariantKasparovCycle α β) : Prop :=
  ∃ U : UnitaryEquiv Bᵐᵒᵖ c₁.carrier c₂.carrier,
    (∀ x, U (c₁.grading x) = c₂.grading (U x)) ∧
    (∀ g x, U (c₁.groupAction g x) = c₂.groupAction g (U x)) ∧
    (∀ a x, U (c₁.rep a x) = c₂.rep a (U x)) ∧ (∀ x, U (c₁.operator x) = c₂.operator (U x))

@[simp, grind =] lemma unitarilyEquiv_iff (c₁ c₂ : EquivariantKasparovCycle α β) :
    c₁.UnitarilyEquiv c₂ ↔ ∃ U : UnitaryEquiv Bᵐᵒᵖ c₁.carrier c₂.carrier,
      (∀ x, U (c₁.grading x) = c₂.grading (U x)) ∧
      (∀ g x, U (c₁.groupAction g x) = c₂.groupAction g (U x)) ∧
      (∀ a x, U (c₁.rep a x) = c₂.rep a (U x)) ∧ (∀ x, U (c₁.operator x) = c₂.operator (U x)) :=
  Iff.rfl

/-- Operator homotopy between two equivariant Kasparov cycles. -/
def OperatorHomotopic (c₀ c₁ : EquivariantKasparovCycle α β) : Prop :=
  ∃ (F : C(unitInterval, AdjointableEnd Bᵐᵒᵖ c₀.carrier))
    (hodd : ∀ (t : unitInterval) (x : c₀.carrier), c₀.grading (F t x) = -(F t (c₀.grading x)))
    (hcomm : ∀ (t : unitInterval) (a : A),
      F t * c₀.rep a - c₀.rep (α.grading a) * F t ∈ AdjointableEnd.compactIdeal Bᵐᵒᵖ c₀.carrier)
    (hskew : ∀ (t : unitInterval) (a : A),
      c₀.rep a * (F t - star (F t)) ∈ AdjointableEnd.compactIdeal Bᵐᵒᵖ c₀.carrier)
    (hsq : ∀ (t : unitInterval) (a : A),
      c₀.rep a * (F t * F t - 1) ∈ AdjointableEnd.compactIdeal Bᵐᵒᵖ c₀.carrier)
    (hg : ∀ (t : unitInterval) (g : G) (a : A),
      c₀.rep a * (c₀.gActionOp g (F t) - F t) ∈ AdjointableEnd.compactIdeal Bᵐᵒᵖ c₀.carrier)
    (hcont : ∀ (t : unitInterval) (a : A), Continuous fun g ↦ c₀.rep a * c₀.gActionOp g (F t)),
    F 0 = c₀.operator ∧ UnitarilyEquiv
      { c₀ with operator := F 1, operator_odd := hodd 1, commutator_mem_compact := hcomm 1
                skew_mem_compact := hskew 1, sq_sub_one_mem_compact := hsq 1
                gAction_sub_mem_compact := hg 1, continuous_rep_mul_gAction := hcont 1 } c₁

/-- Fiber evaluation of a `C([0,1], B)`-cycle `cTilde` at `t ∈ [0, 1]` realizing `c`. -/
def IsFiberEvalAt (t : unitInterval)
    (cTilde : @EquivariantKasparovCycle G A C(unitInterval, B) _ _ _ _
      (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _) α β.intervalCylinder)
    (c : EquivariantKasparovCycle α β) : Prop :=
  let _ := CStarAlgebra.spectralOrder C(unitInterval, B)
  let _ := CStarAlgebra.spectralOrderedRing C(unitInterval, B)
  ∃ ev : cTilde.carrier →L[ℂ] c.carrier,
    Function.Surjective ev ∧
    (∀ (f : C(unitInterval, B)) (x : cTilde.carrier), ev (op f • x) = op (f t) • ev x) ∧
    (∀ x y : cTilde.carrier,
      unop (inner Bᵐᵒᵖ (ev x) (ev y)) = (unop (inner C(unitInterval, B)ᵐᵒᵖ x y)) t) ∧
    (∀ x : cTilde.carrier, ev (cTilde.grading x) = c.grading (ev x)) ∧
    (∀ (g : G) (x : cTilde.carrier), ev (cTilde.groupAction g x) = c.groupAction g (ev x)) ∧
    (∀ (a : A) (x : cTilde.carrier), ev (cTilde.rep a x) = c.rep a (ev x)) ∧
    (∀ x : cTilde.carrier, ev (cTilde.operator x) = c.operator (ev x))

/-- Elementary `C([0,1], B)`-homotopy (`IB`-homotopy) between two equivariant Kasparov cycles. -/
def IBHomotopic (c₀ c₁ : EquivariantKasparovCycle α β) : Prop :=
  ∃ cTilde : @EquivariantKasparovCycle G A C(unitInterval, B) _ _ _ _
      (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _) α β.intervalCylinder,
    IsFiberEvalAt 0 cTilde c₀ ∧ IsFiberEvalAt 1 cTilde c₁
end EquivariantKasparovCycle
/-- Defining subgroup of relations in `FreeAbelianGroup (EquivariantKasparovCycle α β)`. -/
noncomputable def kkRelSubgroup (α : GradedCStarAction G A) (β : GradedCStarAction G B) :
    AddSubgroup (FreeAbelianGroup (EquivariantKasparovCycle α β)) :=
  AddSubgroup.closure
    ({ z | ∃ c₁ c₂ : EquivariantKasparovCycle α β, z = FreeAbelianGroup.of (c₁.directSum c₂) -
        FreeAbelianGroup.of c₁ - FreeAbelianGroup.of c₂ } ∪
     { z | ∃ c : EquivariantKasparovCycle α β, c.IsDegenerate ∧ z = FreeAbelianGroup.of c } ∪
     { z | ∃ c₁ c₂ : EquivariantKasparovCycle α β,
        (c₁.UnitarilyEquiv c₂ ∨ c₁.OperatorHomotopic c₂ ∨ c₁.IBHomotopic c₂) ∧
        z = FreeAbelianGroup.of c₁ - FreeAbelianGroup.of c₂ })

/-- Kasparov's equivariant bivariant `K`-group `KK^G(A, B)`. -/
def KasparovKK (α : GradedCStarAction G A) (β : GradedCStarAction G B) : Type (max (u + 1) v) :=
  FreeAbelianGroup (EquivariantKasparovCycle α β) ⧸ kkRelSubgroup α β

/-- Additive commutative group structure on `KasparovKK α β`. -/
noncomputable instance instAddCommGroupKasparovKK (α : GradedCStarAction G A)
    (β : GradedCStarAction G B) : AddCommGroup (KasparovKK α β) :=
  inferInstanceAs
    (AddCommGroup (FreeAbelianGroup (EquivariantKasparovCycle α β) ⧸ kkRelSubgroup α β))
namespace KasparovKK
variable {α : GradedCStarAction G A} {β : GradedCStarAction G B}
/-- Quotient class `[c] ∈ KK^G(A, B)` of an equivariant Kasparov cycle `c`. -/
noncomputable def mk (c : EquivariantKasparovCycle α β) : KasparovKK α β :=
  QuotientAddGroup.mk (FreeAbelianGroup.of c)

/-- Direct sums correspond to addition in `KK^G(A, B)`. -/
theorem mk_directSum (c₁ c₂ : EquivariantKasparovCycle α β) :
    mk (c₁.directSum c₂) = mk c₁ + mk c₂ := by
  have h0 : mk (c₁.directSum c₂) - mk c₁ - mk c₂ = 0 := (QuotientAddGroup.eq_zero_iff _).mpr <|
    AddSubgroup.subset_closure (Or.inl (Or.inl ⟨c₁, c₂, rfl⟩))
  rw [sub_sub] at h0; exact sub_eq_zero.mp h0

/-- Degenerate cycles vanish in `KK^G(A, B)`. -/
theorem mk_eq_zero_of_isDegenerate {c : EquivariantKasparovCycle α β} (hc : c.IsDegenerate) :
    mk c = 0 := (QuotientAddGroup.eq_zero_iff _).mpr <|
  AddSubgroup.subset_closure (Or.inl (Or.inr ⟨c, hc, rfl⟩))

private lemma mk_eq_of_rel {c₁ c₂ : EquivariantKasparovCycle α β}
    (h : c₁.UnitarilyEquiv c₂ ∨ c₁.OperatorHomotopic c₂ ∨ c₁.IBHomotopic c₂) : mk c₁ = mk c₂ :=
  sub_eq_zero.mp <| (QuotientAddGroup.eq_zero_iff (FreeAbelianGroup.of c₁ -
    FreeAbelianGroup.of c₂)).mpr <| AddSubgroup.subset_closure (Or.inr ⟨c₁, c₂, h, rfl⟩)

/-- Unitarily equivalent cycles represent the same class in `KK^G(A, B)`. -/
theorem mk_eq_of_unitarilyEquiv {c₁ c₂ : EquivariantKasparovCycle α β} (h : c₁.UnitarilyEquiv c₂) :
    mk c₁ = mk c₂ := mk_eq_of_rel (Or.inl h)

/-- Operator-homotopic cycles represent the same class in `KK^G(A, B)`. -/
theorem mk_eq_of_operatorHomotopic {c₁ c₂ : EquivariantKasparovCycle α β}
    (h : c₁.OperatorHomotopic c₂) : mk c₁ = mk c₂ := mk_eq_of_rel (Or.inr (Or.inl h))

/-- `C([0,1], B)`-homotopic cycles represent the same class in `KK^G(A, B)`. -/
theorem mk_eq_of_ibHomotopic {c₁ c₂ : EquivariantKasparovCycle α β} (h : c₁.IBHomotopic c₂) :
    mk c₁ = mk c₂ := mk_eq_of_rel (Or.inr (Or.inr h))

/-- Extensionality for additive homomorphisms out of `KK^G(A, B)`. -/
@[ext] theorem hom_ext {M : Type*} [AddCommGroup M] {φ ψ : KasparovKK α β →+ M}
    (h : ∀ c : EquivariantKasparovCycle α β, φ (mk c) = ψ (mk c)) : φ = ψ :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ h)

/-- The `KK`-class `[f] ∈ KK^G(A, B)` of an equivariant degree-`0` `⋆`-homomorphism `f`. -/
noncomputable def ofStarHom (hB : IsSigmaUnitalCStarAlgebra B) {f : A →⋆ₙₐ[ℂ] B}
    (hf : IsEquivariantDegreeZeroStarHom α β f) : KasparovKK α β :=
  mk (EquivariantKasparovCycle.ofStarHom hB hf)

/-- The unit class `1_A = [id_A] ∈ KK^G(A, A)` for a `σ`-unital graded `G`-`C*`-algebra `A`. -/
noncomputable def idClass [PartialOrder A] [StarOrderedRing A] (α : GradedCStarAction G A)
    (hA : IsSigmaUnitalCStarAlgebra A) : KasparovKK α α :=
  ofStarHom hA (isEquivariantDegreeZeroStarHom_id α)

/-- Off-diagonal coordinate swap operator `(x, y) ↦ (y, x)` on `C⋆ᵐᵒᵈ(Bᵐᵒᵖ, E × E)`. -/
noncomputable def swapOp (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E]
    [CStarModule Bᵐᵒᵖ E] : AdjointableEnd Bᵐᵒᵖ C⋆ᵐᵒᵈ(Bᵐᵒᵖ, E × E) :=
  ((AdjointableMap.inl Bᵐᵒᵖ E E).comp (AdjointableMap.snd Bᵐᵒᵖ E E)) +
    ((AdjointableMap.inr Bᵐᵒᵖ E E).comp (AdjointableMap.fst Bᵐᵒᵖ E E))
section SwapOp
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
@[simp] lemma swapOp_fst (x : C⋆ᵐᵒᵈ(Bᵐᵒᵖ, E × E)) : (swapOp (B := B) E x).fst = x.snd := by
  simp [swapOp]

@[simp] lemma swapOp_snd (x : C⋆ᵐᵒᵈ(Bᵐᵒᵖ, E × E)) : (swapOp (B := B) E x).snd = x.fst := by
  simp [swapOp]

private lemma star_swapOp : star (swapOp (B := B) E) = swapOp (B := B) E := by
  rw [swapOp, star_add, AdjointableMap.star_def, AdjointableMap.star_def,
    AdjointableMap.symm_comp, AdjointableMap.symm_comp]; exact add_comm _ _

private lemma swapOp_mul_self : swapOp (B := B) E * swapOp (B := B) E = 1 :=
  AdjointableMap.ext fun _ ↦ cstarProd_ext (by simp) (by simp)
end SwapOp
/-- Kasparov's explicit `2 × 2` rotation operator homotopy `cos(π t / 2) • (F ⊕ -F) +
sin(π t / 2) • swap` proves `[c] + [c.opposite] = 0` in `KK^G(A, B)` under standard Lean axioms.
-/
theorem mk_add_opposite (c : EquivariantKasparovCycle α β) : mk c + mk c.opposite = 0 := by
  rw [← mk_directSum]
  let d := c.directSum c.opposite
  let S : AdjointableEnd Bᵐᵒᵖ d.carrier := swapOp (B := B) c.carrier
  let cc (t : unitInterval) : ℂ := Real.cos (Real.pi * (t : ℝ) / 2)
  let ss (t : unitInterval) : ℂ := Real.sin (Real.pi * (t : ℝ) / 2)
  have hSstar : star S = S := star_swapOp (B := B) (E := c.carrier)
  have hSsq : S * S = 1 := swapOp_mul_self (B := B) (E := c.carrier)
  have hsmulK : ∀ (z : ℂ) {T}, T ∈ AdjointableEnd.compactIdeal Bᵐᵒᵖ d.carrier →
      z • T ∈ AdjointableEnd.compactIdeal Bᵐᵒᵖ d.carrier := fun z _ h ↦ by
    rw [Algebra.smul_def]; exact TwoSidedIdeal.mul_mem_left _ _ _ h
  let Fpath : C(unitInterval, AdjointableEnd Bᵐᵒᵖ d.carrier) :=
    ⟨fun t ↦ cc t • d.operator + ss t • S,
      ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp
        ((continuous_const.mul continuous_subtype_val).div_const 2))).smul continuous_const).add
      ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp
        ((continuous_const.mul continuous_subtype_val).div_const 2))).smul continuous_const)⟩
  have hSodd : ∀ x : d.carrier, d.grading (S x) = -(S (d.grading x)) := fun x ↦ by
    let x' : C⋆ᵐᵒᵈ(Bᵐᵒᵖ, c.carrier × c.carrier) := x
    change cstarProdMapCLM c.grading (-c.grading) (swapOp (B := B) c.carrier x') =
      -(swapOp (B := B) c.carrier (cstarProdMapCLM c.grading (-c.grading) x'))
    exact cstarProd_ext (by rw [WithCStarModule.neg_fst]; simp)
      (by rw [WithCStarModule.neg_snd]; simp)
  have hScomm : ∀ a : A, S * d.rep a - d.rep (α.grading a) * S = 0 := fun a ↦
    AdjointableMap.ext fun x ↦ by
      let x' : C⋆ᵐᵒᵈ(Bᵐᵒᵖ, c.carrier × c.carrier) := x
      change (swapOp (B := B) c.carrier * AdjointableMap.prodMap (c.rep a) (c.rep (α.grading a)) -
          AdjointableMap.prodMap (c.rep (α.grading a)) (c.rep (α.grading (α.grading a))) *
            swapOp (B := B) c.carrier) x' = 0
      exact cstarProd_ext (by simp) (by simp [α.grading_involutive a])
  have hSg : ∀ g : G, d.gActionOp g S = S := fun g ↦ by
    have hinv : ∀ z : c.carrier, c.groupAction g (c.groupAction g⁻¹ z) = z := fun z ↦ by
      rw [← c.groupAction_mul, mul_inv_cancel, c.groupAction_one]
    exact AdjointableMap.ext fun x ↦ by
      let x' : C⋆ᵐᵒᵈ(Bᵐᵒᵖ, c.carrier × c.carrier) := x
      change cstarProdMapCLM (c.groupAction g) (c.groupAction g) (swapOp (B := B) c.carrier
        (cstarProdMapCLM (c.groupAction g⁻¹) (c.groupAction g⁻¹) x')) = swapOp (B := B) c.carrier x'
      exact cstarProd_ext (by simp [hinv]) (by simp [hinv])
  have hanti : d.operator * S + S * d.operator = 0 := AdjointableMap.ext fun x ↦ by
    let x' : C⋆ᵐᵒᵈ(Bᵐᵒᵖ, c.carrier × c.carrier) := x
    change (AdjointableMap.prodMap c.operator (-c.operator) * swapOp (B := B) c.carrier +
        swapOp (B := B) c.carrier * AdjointableMap.prodMap c.operator (-c.operator)) x' = 0
    exact cstarProd_ext (by simp) (by simp)
  have hodd : ∀ t x, d.grading (Fpath t x) = -(Fpath t (d.grading x)) := fun t x ↦ by
    simp only [Fpath, ContinuousMap.coe_mk, AdjointableMap.add_apply, AdjointableMap.smul_apply',
      map_add, map_smul, d.operator_odd x, hSodd x, smul_neg, neg_add]
  have hcomm : ∀ t a, Fpath t * d.rep a - d.rep (α.grading a) * Fpath t ∈
      AdjointableEnd.compactIdeal Bᵐᵒᵖ d.carrier := fun t a ↦ by
    convert hsmulK (cc t) (d.commutator_mem_compact a) using 1
    have h0 := congrArg (ss t • ·) (hScomm a)
    simp only [Fpath, ContinuousMap.coe_mk, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      smul_sub, smul_zero] at h0 ⊢
    calc _ = cc t • (d.operator * d.rep a) - cc t • (d.rep (α.grading a) * d.operator) +
            (ss t • (S * d.rep a) - ss t • (d.rep (α.grading a) * S)) := by abel
      _ = _ := by rw [h0, add_zero]
  have hskew : ∀ t a, d.rep a * (Fpath t - star (Fpath t)) ∈
      AdjointableEnd.compactIdeal Bᵐᵒᵖ d.carrier := fun t a ↦ by
    convert hsmulK (cc t) (d.skew_mem_compact a) using 1
    simp only [Fpath, ContinuousMap.coe_mk, cc, ss, star_add, star_smul, Complex.star_def,
      Complex.conj_ofReal, hSstar, add_sub_add_right_eq_sub, ← smul_sub, mul_smul_comm]
  have hsq : ∀ t a, d.rep a * (Fpath t * Fpath t - 1) ∈
      AdjointableEnd.compactIdeal Bᵐᵒᵖ d.carrier := fun t a ↦ by
    have hcs : cc t * cc t + ss t * ss t = 1 := by
      dsimp only [cc, ss]; norm_cast
      simpa [sq] using Real.cos_sq_add_sin_sq (Real.pi * (t : ℝ) / 2)
    have h1 : Fpath t * Fpath t = (cc t * cc t) • (d.operator * d.operator) +
        (cc t * ss t) • (d.operator * S + S * d.operator) + (ss t * ss t) • (S * S) := by
      simp only [Fpath, ContinuousMap.coe_mk, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        smul_smul, smul_add, mul_comm (ss t) (cc t)]; abel
    have hsub1 : (ss t * ss t) • (1 : AdjointableEnd Bᵐᵒᵖ d.carrier) - 1 =
        -((cc t * cc t) • (1 : AdjointableEnd Bᵐᵒᵖ d.carrier)) := by
      rw [← neg_smul, show (ss t * ss t) • (1 : AdjointableEnd Bᵐᵒᵖ d.carrier) - 1 =
        (ss t * ss t - 1) • (1 : AdjointableEnd Bᵐᵒᵖ d.carrier) by rw [sub_smul, one_smul]]
      congr 1; linear_combination hcs
    convert hsmulK (cc t * cc t) (d.sq_sub_one_mem_compact a) using 1
    rw [h1, hanti, smul_zero, add_zero, hSsq, add_sub_assoc, hsub1, ← sub_eq_add_neg,
      ← smul_sub, mul_smul_comm]
  have hgAct : ∀ t g, d.gActionOp g (Fpath t) = cc t • d.gActionOp g d.operator + ss t • S :=
    fun t g ↦ AdjointableMap.ext fun x ↦ by
      have hSx := DFunLike.congr_fun (hSg g) x
      simp only [EquivariantKasparovCycle.gActionOp_apply, Fpath, ContinuousMap.coe_mk,
        AdjointableMap.add_apply, AdjointableMap.smul_apply', map_add, map_smul] at hSx ⊢
      rw [hSx]
  have hg : ∀ t g a, d.rep a * (d.gActionOp g (Fpath t) - Fpath t) ∈
      AdjointableEnd.compactIdeal Bᵐᵒᵖ d.carrier := fun t g a ↦ by
    convert hsmulK (cc t) (d.gAction_sub_mem_compact g a) using 1
    rw [hgAct t g]
    simp only [Fpath, ContinuousMap.coe_mk, add_sub_add_right_eq_sub, ← smul_sub, mul_smul_comm]
    rfl
  have hcont : ∀ t a, Continuous fun g ↦ d.rep a * d.gActionOp g (Fpath t) := fun t a ↦ by
    have hfn : (fun g ↦ d.rep a * d.gActionOp g (Fpath t)) =
        fun g ↦ cc t • (d.rep a * d.gActionOp g d.operator) + ss t • (d.rep a * S) :=
      funext fun g ↦ by rw [hgAct t g, mul_add, mul_smul_comm, mul_smul_comm]
    rw [hfn]
    exact Continuous.add ((continuous_const (y := cc t)).smul (d.continuous_rep_mul_gAction a))
      (continuous_const (y := ss t • (d.rep a * S)))
  let d1 : EquivariantKasparovCycle α β :=
    { d with operator := Fpath 1, operator_odd := hodd 1, commutator_mem_compact := hcomm 1
             skew_mem_compact := hskew 1, sq_sub_one_mem_compact := hsq 1
             gAction_sub_mem_compact := hg 1, continuous_rep_mul_gAction := hcont 1 }
  have hF1 : Fpath 1 = S := by simp [Fpath, cc, ss]
  refine (mk_eq_of_operatorHomotopic ⟨Fpath, hodd, hcomm, hskew, hsq, hg, hcont,
    by simp [Fpath, cc, ss], ⟨UnitaryEquiv.refl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      fun _ ↦ rfl⟩⟩).trans (mk_eq_zero_of_isDegenerate (c := d1)
    ⟨fun a ↦ by change Fpath 1 * d.rep a - d.rep (α.grading a) * Fpath 1 = 0
                rw [hF1]; exact hScomm a,
     fun a ↦ by
       change d.rep a * (Fpath 1 - star (Fpath 1)) = 0; rw [hF1, hSstar, sub_self, mul_zero],
     fun a ↦ by change d.rep a * (Fpath 1 * Fpath 1 - 1) = 0; rw [hF1, hSsq, sub_self, mul_zero],
     fun g a ↦ by change d.rep a * (d.gActionOp g (Fpath 1) - Fpath 1) = 0
                  rw [hF1, hSg g, sub_self, mul_zero]⟩)

/-- Contravariant pullback homomorphism `f^* : KK^G(A, B) →+ KK^G(A', B)`. -/
noncomputable def comapLeft {A' : Type u} [NonUnitalCStarAlgebra A'] {α' : GradedCStarAction G A'}
    {f : A' →⋆ₙₐ[ℂ] A} (hf : IsEquivariantDegreeZeroStarHom α' α f) :
    KasparovKK α β →+ KasparovKK α' β :=
  QuotientAddGroup.lift (kkRelSubgroup α β) (FreeAbelianGroup.lift fun c ↦ mk (c.comap hf)) <| by
    intro z hz
    refine AddSubgroup.closure_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ AddMonoidHom.mem_ker.mpr (by
        rw [map_add, AddMonoidHom.mem_ker.mp hx, AddMonoidHom.mem_ker.mp hy, add_zero]))
      (fun _ _ hx ↦ AddMonoidHom.mem_ker.mpr (by
        rw [map_neg, AddMonoidHom.mem_ker.mp hx, neg_zero])) hz
    rintro w ((⟨c₁, c₂, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨c₁, c₂, hU | hH | hIB, rfl⟩)
    · simp only [AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of]
      rw [show (c₁.directSum c₂).comap hf = (c₁.comap hf).directSum (c₂.comap hf) by
        cases c₁; cases c₂; rfl, mk_directSum]; abel
    · rw [AddMonoidHom.mem_ker, FreeAbelianGroup.lift_apply_of]
      refine mk_eq_zero_of_isDegenerate ⟨fun a' ↦ ?_, fun a' ↦ hc.2.1 (f a'),
        fun a' ↦ hc.2.2.1 (f a'), fun g a' ↦ hc.2.2.2 g (f a')⟩
      change c.operator * c.rep (f a') - c.rep (f (α'.grading a')) * c.operator = 0
      rw [hf.1 a']; exact hc.1 (f a')
    · simp only [AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      obtain ⟨U, hgr, hact, hrep, hop⟩ := hU
      exact mk_eq_of_unitarilyEquiv ⟨U, hgr, hact, fun a' x ↦ hrep (f a') x, hop⟩
    · simp only [AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      obtain ⟨F, hodd, hcomm, hskew, hsq, hg, hcont, h0, ⟨U, hgr, hact, hrep, hop⟩⟩ := hH
      refine mk_eq_of_operatorHomotopic ⟨F, hodd, fun t a' ↦ ?_, fun t a' ↦ hskew t (f a'),
        fun t a' ↦ hsq t (f a'), fun t g a' ↦ hg t g (f a'), fun t a' ↦ hcont t (f a'), h0,
        ⟨U, hgr, hact, fun a' x ↦ hrep (f a') x, hop⟩⟩
      change F t * c₁.rep (f a') - c₁.rep (f (α'.grading a')) * F t ∈ _
      rw [hf.1 a']; exact hcomm t (f a')
    · simp only [AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      obtain ⟨cT, ⟨ev₀, hs₀, hsm₀, hin₀, hgr₀, hact₀, hrep₀, hop₀⟩,
        ⟨ev₁, hs₁, hsm₁, hin₁, hgr₁, hact₁, hrep₁, hop₁⟩⟩ := hIB
      let _ := CStarAlgebra.spectralOrder C(unitInterval, B)
      let _ := CStarAlgebra.spectralOrderedRing C(unitInterval, B)
      exact mk_eq_of_ibHomotopic ⟨cT.comap hf,
        ⟨ev₀, hs₀, hsm₀, hin₀, hgr₀, hact₀, fun a' x ↦ hrep₀ (f a') x, hop₀⟩,
        ⟨ev₁, hs₁, hsm₁, hin₁, hgr₁, hact₁, fun a' x ↦ hrep₁ (f a') x, hop₁⟩⟩

@[simp] lemma comapLeft_mk {A' : Type u} [NonUnitalCStarAlgebra A'] {α' : GradedCStarAction G A'}
    {f : A' →⋆ₙₐ[ℂ] A} (hf : IsEquivariantDegreeZeroStarHom α' α f)
    (c : EquivariantKasparovCycle α β) : comapLeft hf (mk c) = mk (c.comap hf) := rfl
end KasparovKK
/-- Degree-`i` (`i ∈ Fin 2`) equivariant Kasparov group `KK_i^G(A, B) := KK^G(A, B ⊗̂ ℂℓ_i)`. -/
abbrev KasparovKKDeg (i : Fin 2) (α : GradedCStarAction G A) (β : GradedCStarAction G B) :
    Type (max (u + 1) v) := KasparovKK α (cliffordPowAction i.val β)

/-- Contravariant pullback on `KasparovKKDeg i`. -/
noncomputable def kasparovKKDegComapLeft (i : Fin 2) {A' : Type u} [NonUnitalCStarAlgebra A']
    {α' : GradedCStarAction G A'} {α : GradedCStarAction G A} {β : GradedCStarAction G B}
    {f : A' →⋆ₙₐ[ℂ] A} (hf : IsEquivariantDegreeZeroStarHom α' α f) :
    KasparovKKDeg i α β →+ KasparovKKDeg i α' β := KasparovKK.comapLeft hf

/-! ### 4. Real Equivariant `KKR`-Groups -/

/-- A Real equivariant Kasparov `(A, B)`-cycle adding a compatible conjugate-linear involution. -/
structure RealEquivariantKasparovCycle (α : RealGradedCStarAction G A)
    (β : RealGradedCStarAction G B) extends
    EquivariantKasparovCycle α.toGradedCStarAction β.toGradedCStarAction where
  /-- Conjugate-linear isometric involution implementing the Real structure on the module. -/
  conjOp : carrier →L[ℝ] carrier
  /-- `conjOp` is conjugate-linear over `ℂ`. -/
  conjOp_smul_complex : ∀ (c : ℂ) (x : carrier), conjOp (c • x) = star c • conjOp x
  /-- `conjOp` is involutive. -/
  conjOp_involutive : ∀ x : carrier, conjOp (conjOp x) = x
  /-- `conjOp` is `β.conjAut`-semilinear for the right `B`-action. -/
  conjOp_smul : ∀ (b : B) (x : carrier), conjOp (op b • x) = op (β.conjAut b) • conjOp x
  /-- `conjOp` intertwines the `B`-valued inner product with `β.conjAut`. -/
  conjOp_inner : ∀ x y : carrier,
    unop (inner Bᵐᵒᵖ (conjOp x) (conjOp y)) = β.conjAut (unop (inner Bᵐᵒᵖ x y))
  /-- `conjOp` preserves the `ℤ/2ℤ`-grading. -/
  conjOp_grading : ∀ x : carrier, conjOp (grading x) = grading (conjOp x)
  /-- `conjOp` commutes with the `G`-action. -/
  conjOp_groupAction : ∀ (g : G) (x : carrier), conjOp (groupAction g x) = groupAction g (conjOp x)
  /-- `conjOp` intertwines `rep` with `α.conjAut`. -/
  conjOp_rep : ∀ (a : A) (x : carrier), conjOp (rep a x) = rep (α.conjAut a) (conjOp x)
  /-- `conjOp` commutes with the Fredholm operator. -/
  conjOp_operator : ∀ x : carrier, conjOp (operator x) = operator (conjOp x)

/-- Real unitary equivalence of Real equivariant Kasparov cycles. -/
def RealEquivariantKasparovCycle.UnitarilyEquiv {α : RealGradedCStarAction G A}
    {β : RealGradedCStarAction G B} (c₁ c₂ : RealEquivariantKasparovCycle α β) : Prop :=
  ∃ U : UnitaryEquiv Bᵐᵒᵖ c₁.carrier c₂.carrier,
    (∀ x, U (c₁.grading x) = c₂.grading (U x)) ∧
    (∀ g x, U (c₁.groupAction g x) = c₂.groupAction g (U x)) ∧
    (∀ a x, U (c₁.rep a x) = c₂.rep a (U x)) ∧ (∀ x, U (c₁.operator x) = c₂.operator (U x)) ∧
    (∀ x, U (c₁.conjOp x) = c₂.conjOp (U x))

/-- Real direct sum of two Real equivariant Kasparov cycles. -/
noncomputable def RealEquivariantKasparovCycle.directSum {α : RealGradedCStarAction G A}
    {β : RealGradedCStarAction G B} (c₁ c₂ : RealEquivariantKasparovCycle α β) :
    RealEquivariantKasparovCycle α β where
  toEquivariantKasparovCycle :=
    c₁.toEquivariantKasparovCycle.directSum c₂.toEquivariantKasparovCycle
  conjOp := cstarProdMapRealCLM c₁.conjOp c₂.conjOp
  conjOp_smul_complex c x := cstarProd_ext (B₀ := B)
    (c₁.conjOp_smul_complex c x.fst) (c₂.conjOp_smul_complex c x.snd)
  conjOp_involutive x := cstarProd_ext (B₀ := B)
    (c₁.conjOp_involutive x.fst) (c₂.conjOp_involutive x.snd)
  conjOp_smul b x := cstarProd_ext (B₀ := B) (c₁.conjOp_smul b x.fst) (c₂.conjOp_smul b x.snd)
  conjOp_inner x y := by
    change unop (inner Bᵐᵒᵖ (c₁.conjOp x.fst) (c₁.conjOp y.fst) +
        inner Bᵐᵒᵖ (c₂.conjOp x.snd) (c₂.conjOp y.snd)) =
      β.conjAut (unop (inner Bᵐᵒᵖ x.fst y.fst + inner Bᵐᵒᵖ x.snd y.snd))
    rw [unop_add, unop_add, map_add, c₁.conjOp_inner, c₂.conjOp_inner]
  conjOp_grading x := cstarProd_ext (B₀ := B) (c₁.conjOp_grading x.fst) (c₂.conjOp_grading x.snd)
  conjOp_groupAction g x := cstarProd_ext (B₀ := B)
    (c₁.conjOp_groupAction g x.fst) (c₂.conjOp_groupAction g x.snd)
  conjOp_rep a x := by
    let x' : C⋆ᵐᵒᵈ(Bᵐᵒᵖ, c₁.carrier × c₂.carrier) := x
    change cstarProdMapRealCLM c₁.conjOp c₂.conjOp (AdjointableMap.prodMap (c₁.rep a) (c₂.rep a) x')
      = AdjointableMap.prodMap (c₁.rep (α.conjAut a)) (c₂.rep (α.conjAut a))
        (cstarProdMapRealCLM c₁.conjOp c₂.conjOp x')
    exact cstarProd_ext (by simp [c₁.conjOp_rep]) (by simp [c₂.conjOp_rep])
  conjOp_operator x := by
    let x' : C⋆ᵐᵒᵈ(Bᵐᵒᵖ, c₁.carrier × c₂.carrier) := x
    change cstarProdMapRealCLM c₁.conjOp c₂.conjOp (AdjointableMap.prodMap c₁.operator c₂.operator
      x') = AdjointableMap.prodMap c₁.operator c₂.operator (cstarProdMapRealCLM c₁.conjOp c₂.conjOp
        x')
    exact cstarProd_ext (by simp [c₁.conjOp_operator]) (by simp [c₂.conjOp_operator])

omit [PartialOrder B] [StarOrderedRing B] in
/-- The Real involution `β.conjAut` of a `RealGradedCStarAction` is an isometry. -/
theorem isometry_realGraded_conjAut (β : RealGradedCStarAction G B) : Isometry β.conjAut := by
  have hle : ∀ w : B, ‖β.conjAut w‖ ≤ ‖w‖ := fun w ↦ by
    let ψ : Unitization ℂ B →+* Unitization ℂ B :=
      { toFun := fun x ↦ Unitization.inl (star x.fst) + Unitization.inr (β.conjAut x.snd)
        map_one' := by simp [Unitization.fst_one, Unitization.snd_one]
        map_zero' := by simp
        map_add' := fun x y ↦ by
          apply Unitization.ext
          · simp
          · simp
        map_mul' := fun x y ↦ by
          apply Unitization.ext
          · simp [Unitization.fst_mul]
          · simp [Unitization.snd_mul, map_add, map_mul, β.conjAut_smul] }
    have hψ_star : ∀ x : Unitization ℂ B, ψ (star x) = star (ψ x) := fun x ↦ by
      apply Unitization.ext
      · simp [ψ]
      · simp [ψ, map_star]
    have hspec : ∀ (s : Unitization ℂ B) (z : ℂ),
        z ∈ spectrum ℂ (ψ s) → star z ∈ spectrum ℂ s := fun s z hz hunit ↦ by
      apply hz
      have hmap : ψ (algebraMap ℂ (Unitization ℂ B) (star z) - s) =
          algebraMap ℂ (Unitization ℂ B) z - ψ s := by
        rw [map_sub]
        have h1 : ψ (algebraMap ℂ (Unitization ℂ B) (star z)) =
            algebraMap ℂ (Unitization ℂ B) z := by
          apply Unitization.ext <;> simp [ψ, Unitization.algebraMap_eq_inl]
        rw [h1]
      change IsUnit (algebraMap ℂ (Unitization ℂ B) z - ψ s)
      rw [← hmap]
      exact hunit.map ψ
    have hself : ∀ {s : Unitization ℂ B}, IsSelfAdjoint s → ‖ψ s‖₊ ≤ ‖s‖₊ := fun {s} hs ↦ by
      have hsψ : IsSelfAdjoint (ψ s) := by rw [IsSelfAdjoint, ← hψ_star, hs.star_eq]
      have hsr : spectralRadius ℂ (ψ s) ≤ spectralRadius ℂ s := by
        refine iSup₂_le fun z hz ↦ ?_
        have hsz : star z ∈ quasispectrum ℂ s := by
          rcases (quasispectrum_eq_spectrum_union_zero ℂ (ψ s) ▸ hz) with hz' | hz0
          · rw [quasispectrum_eq_spectrum_union_zero]
            exact Or.inl (hspec s z hz')
          · rw [Set.mem_singleton_iff] at hz0
            rw [hz0, star_zero, quasispectrum_eq_spectrum_union_zero]
            exact Or.inr rfl
        calc (‖z‖₊ : ENNReal) = (‖star z‖₊ : ENNReal) := by simp
          _ ≤ spectralRadius ℂ s := le_iSup₂ (f := fun (x : ℂ) (_ : x ∈ quasispectrum ℂ s) ↦
              (‖x‖₊ : ENNReal)) (star z) hsz
      rwa [hsψ.spectralRadius_eq_nnNorm, hs.spectralRadius_eq_nnNorm, ENNReal.coe_le_coe] at hsr
    have hψ_le : ∀ x : Unitization ℂ B, ‖ψ x‖₊ ≤ ‖x‖₊ := fun x ↦ by
      refine nonneg_le_nonneg_of_sq_le_sq zero_le ?_
      simp_rw [← CStarRing.nnNorm_star_mul_self, ← hψ_star, ← map_mul]
      exact hself (.star_mul_self x)
    have h1 := hψ_le (Unitization.inr w)
    have h2 : ψ (Unitization.inr w) = Unitization.inr (β.conjAut w) := by
      apply Unitization.ext <;> simp [ψ]
    rw [h2, Unitization.nnNorm_inr, Unitization.nnNorm_inr] at h1
    exact_mod_cast h1
  intro x y
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← map_sub]
  have hnorm : ∀ z : B, ‖β.conjAut z‖ = ‖z‖ := fun z ↦
    le_antisymm (hle z) (by simpa [β.conjAut_involutive z] using hle (β.conjAut z))
  rw [hnorm]

/-- Real `ℤ/2ℤ`-graded `G`-`C*`-algebra structure on the cylinder `C([0,1], B)`. -/
noncomputable def RealGradedCStarAction.intervalCylinder (β : RealGradedCStarAction G B) :
    RealGradedCStarAction G C(unitInterval, B) where
  toGradedCStarAction := β.toGradedCStarAction.intervalCylinder
  conjAut :=
    { toFun f := ⟨fun t ↦ β.conjAut (f t),
        (isometry_realGraded_conjAut β).continuous.comp f.continuous⟩
      invFun f := ⟨fun t ↦ β.conjAut (f t),
        (isometry_realGraded_conjAut β).continuous.comp f.continuous⟩
      left_inv f := by ext t; exact β.conjAut_involutive (f t)
      right_inv f := by ext t; exact β.conjAut_involutive (f t)
      map_mul' _ _ := by ext t; exact map_mul β.conjAut _ _
      map_add' _ _ := by ext t; exact map_add β.conjAut _ _
      map_star' _ := by ext t; exact map_star β.conjAut _ }
  conjAut_smul c f := by ext t; exact β.conjAut_smul c (f t)
  conjAut_involutive f := by ext t; exact β.conjAut_involutive (f t)
  conjAut_grading f := by ext t; exact β.conjAut_grading (f t)
  conjAut_comm g f := by ext t; exact β.conjAut_comm g (f t)

/-- Real operator homotopy between two Real equivariant Kasparov cycles: the operator path `F t`
commutes with `c₀.conjOp` for all `t ∈ [0, 1]` and ends in a Real unitary equivalence with `c₁`. -/
def RealEquivariantKasparovCycle.OperatorHomotopic {α : RealGradedCStarAction G A}
    {β : RealGradedCStarAction G B} (c₀ c₁ : RealEquivariantKasparovCycle α β) : Prop :=
  ∃ (F : C(unitInterval, AdjointableEnd Bᵐᵒᵖ c₀.carrier))
    (hodd : ∀ (t : unitInterval) (x : c₀.carrier), c₀.grading (F t x) = -(F t (c₀.grading x)))
    (hcomm : ∀ (t : unitInterval) (a : A),
      F t * c₀.rep a - c₀.rep (α.grading a) * F t ∈ AdjointableEnd.compactIdeal Bᵐᵒᵖ c₀.carrier)
    (hskew : ∀ (t : unitInterval) (a : A),
      c₀.rep a * (F t - star (F t)) ∈ AdjointableEnd.compactIdeal Bᵐᵒᵖ c₀.carrier)
    (hsq : ∀ (t : unitInterval) (a : A),
      c₀.rep a * (F t * F t - 1) ∈ AdjointableEnd.compactIdeal Bᵐᵒᵖ c₀.carrier)
    (hg : ∀ (t : unitInterval) (g : G) (a : A),
      c₀.rep a * (c₀.gActionOp g (F t) - F t) ∈ AdjointableEnd.compactIdeal Bᵐᵒᵖ c₀.carrier)
    (hcont : ∀ (t : unitInterval) (a : A), Continuous fun g ↦ c₀.rep a * c₀.gActionOp g (F t))
    (hconj : ∀ (t : unitInterval) (x : c₀.carrier), c₀.conjOp (F t x) = F t (c₀.conjOp x)),
    F 0 = c₀.operator ∧ RealEquivariantKasparovCycle.UnitarilyEquiv
      { c₀ with
        toEquivariantKasparovCycle :=
          { c₀.toEquivariantKasparovCycle with
            operator := F 1, operator_odd := hodd 1, commutator_mem_compact := hcomm 1,
            skew_mem_compact := hskew 1, sq_sub_one_mem_compact := hsq 1,
            gAction_sub_mem_compact := hg 1, continuous_rep_mul_gAction := hcont 1 },
        conjOp_operator := hconj 1 } c₁

/-- Real fiber evaluation of a Real `C([0,1], B)`-cycle `cTilde` at `t ∈ [0, 1]` realizing `c`. -/
def RealEquivariantKasparovCycle.IsFiberEvalAt {α : RealGradedCStarAction G A}
    {β : RealGradedCStarAction G B} (t : unitInterval)
    (cTilde : @RealEquivariantKasparovCycle G A C(unitInterval, B) _ _ _ _
      (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _) α β.intervalCylinder)
    (c : RealEquivariantKasparovCycle α β) : Prop :=
  let _ := CStarAlgebra.spectralOrder C(unitInterval, B)
  let _ := CStarAlgebra.spectralOrderedRing C(unitInterval, B)
  ∃ ev : cTilde.carrier →L[ℂ] c.carrier,
    Function.Surjective ev ∧
    (∀ (f : C(unitInterval, B)) (x : cTilde.carrier), ev (op f • x) = op (f t) • ev x) ∧
    (∀ x y : cTilde.carrier,
      unop (inner Bᵐᵒᵖ (ev x) (ev y)) = (unop (inner C(unitInterval, B)ᵐᵒᵖ x y)) t) ∧
    (∀ x : cTilde.carrier, ev (cTilde.grading x) = c.grading (ev x)) ∧
    (∀ (g : G) (x : cTilde.carrier), ev (cTilde.groupAction g x) = c.groupAction g (ev x)) ∧
    (∀ (a : A) (x : cTilde.carrier), ev (cTilde.rep a x) = c.rep a (ev x)) ∧
    (∀ x : cTilde.carrier, ev (cTilde.operator x) = c.operator (ev x)) ∧
    (∀ x : cTilde.carrier, ev (cTilde.conjOp x) = c.conjOp (ev x))

/-- Elementary Real `C([0,1], B)`-homotopy (`IB`-homotopy) between Real equivariant cycles. -/
def RealEquivariantKasparovCycle.IBHomotopic {α : RealGradedCStarAction G A}
    {β : RealGradedCStarAction G B} (c₀ c₁ : RealEquivariantKasparovCycle α β) : Prop :=
  ∃ cTilde : @RealEquivariantKasparovCycle G A C(unitInterval, B) _ _ _ _
      (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _) α β.intervalCylinder,
    RealEquivariantKasparovCycle.IsFiberEvalAt 0 cTilde c₀ ∧
    RealEquivariantKasparovCycle.IsFiberEvalAt 1 cTilde c₁

/-- Defining relation subgroup for Kasparov's Real bivariant group `KKR^G(A, B)`. -/
noncomputable def realKKRelSubgroup (α : RealGradedCStarAction G A)
    (β : RealGradedCStarAction G B) :
    AddSubgroup (FreeAbelianGroup (RealEquivariantKasparovCycle α β)) :=
  AddSubgroup.closure
    ({ z | ∃ c₁ c₂ : RealEquivariantKasparovCycle α β, z = FreeAbelianGroup.of (c₁.directSum c₂) -
        FreeAbelianGroup.of c₁ - FreeAbelianGroup.of c₂ } ∪
     { z | ∃ c : RealEquivariantKasparovCycle α β,
        c.toEquivariantKasparovCycle.IsDegenerate ∧ z = FreeAbelianGroup.of c } ∪
     { z | ∃ c₁ c₂ : RealEquivariantKasparovCycle α β,
        (c₁.UnitarilyEquiv c₂ ∨ c₁.OperatorHomotopic c₂ ∨ c₁.IBHomotopic c₂) ∧
        z = FreeAbelianGroup.of c₁ - FreeAbelianGroup.of c₂ })

/-- Kasparov's Real equivariant bivariant group `KKR^G(A, B)`. -/
def RealKasparovKK (α : RealGradedCStarAction G A) (β : RealGradedCStarAction G B) :
    Type (max (u + 1) v) :=
  FreeAbelianGroup (RealEquivariantKasparovCycle α β) ⧸ realKKRelSubgroup α β

/-- Additive commutative group structure on `RealKasparovKK α β`. -/
noncomputable instance instAddCommGroupRealKasparovKK (α : RealGradedCStarAction G A)
    (β : RealGradedCStarAction G B) : AddCommGroup (RealKasparovKK α β) :=
  inferInstanceAs (AddCommGroup (FreeAbelianGroup _ ⧸ realKKRelSubgroup α β))

/-- Real bivariant `KKR`-group `KKR_{p, q}^G(A, B) := KKR^G(A, B ⊗̂ ℂℓ_{p, q})`. -/
abbrev RealKasparovKKDeg (p q : ℕ) (α : RealGradedCStarAction G A)
    (β : RealGradedCStarAction G B) : Type (max (u + 1) v) :=
  RealKasparovKK α (realCliffordPowAction p q β)
end EquivariantKasparovCycles
/-- Ungraded non-equivariant Kasparov group `KK_i(A, B)`. -/
abbrev UngradedKK (i : Fin 2) (A B : Type u) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] : Type (u + 1) :=
  KasparovKKDeg i (GradedCStarAction.trivialGroup A) (GradedCStarAction.trivialGroup B)

/-- Operator `K`-theory `K_i(B) := KK_i(ℂ, B)` (using `PUnitComplex.{u}`). -/
abbrev OperatorKTheory (i : Fin 2) (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] : Type (u + 1) := UngradedKK i PUnitComplex.{u} B

/-! ### 5. Spatial `C*`-Tensor Products and the Rosenberg–Schochet Bootstrap Class `𝒩` -/

/-- Predicate that `(T, ι)` realizes the minimal (spatial) `C*`-tensor product `A ⊗_min B`. -/
def IsSpatialCStarTensorProduct (A B T : Type u) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra T] (ι : A →ₗ[ℂ] B →ₗ[ℂ] T) : Prop :=
  Dense (Submodule.span ℂ {t : T | ∃ (a : A) (b : B), t = ι a b} : Set T) ∧
    ∃ (HA HB H : Type u) (_ : NormedAddCommGroup HA) (_ : InnerProductSpace ℂ HA)
      (_ : CompleteSpace HA) (_ : NormedAddCommGroup HB) (_ : InnerProductSpace ℂ HB)
      (_ : CompleteSpace HB) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (πA : A →⋆ₙₐ[ℂ] (HA →L[ℂ] HA)) (πB : B →⋆ₙₐ[ℂ] (HB →L[ℂ] HB))
      (πT : T →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (τ : HA →ₗ[ℂ] HB →ₗ[ℂ] H),
      Function.Injective πA ∧ Function.Injective πB ∧ Function.Injective πT ∧
        Dense (Submodule.span ℂ {ζ : H | ∃ (ξ : HA) (η : HB), ζ = τ ξ η} : Set H) ∧
        (∀ (ξ₁ ξ₂ : HA) (η₁ η₂ : HB), ⟪τ ξ₁ η₁, τ ξ₂ η₂⟫_ℂ = ⟪ξ₁, ξ₂⟫_ℂ * ⟪η₁, η₂⟫_ℂ) ∧
        (∀ (a : A) (b : B) (ξ : HA) (η : HB), πT (ι a b) (τ ξ η) = τ (πA a ξ) (πB b η))

/-- Positive witness: multiplication `ℂ × ℂ → ℂ` realizes `ℂ ⊗_min ℂ ≅ ℂ`. -/
theorem isSpatialCStarTensorProduct_complex :
    IsSpatialCStarTensorProduct ℂ ℂ ℂ (LinearMap.mul ℂ ℂ) := by
  let π : ℂ →⋆ₙₐ[ℂ] (ℂ →L[ℂ] ℂ) := (StarAlgHom.ofId ℂ (ℂ →L[ℂ] ℂ)).toNonUnitalStarAlgHom
  have hπ : Function.Injective π := fun z₁ z₂ h ↦ by simpa [π] using DFunLike.congr_fun h 1
  have hdense : Dense (Submodule.span ℂ {z : ℂ | ∃ (a b : ℂ), z = LinearMap.mul ℂ ℂ a b} :
      Set ℂ) := dense_iff_closure_eq.mpr <|
    Set.eq_univ_of_forall fun z ↦ subset_closure (Submodule.subset_span ⟨1, z, by simp⟩)
  refine ⟨hdense, ℂ, ℂ, ℂ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, π, π, π,
    LinearMap.mul ℂ ℂ, hπ, hπ, hπ, hdense, fun _ _ _ _ ↦ by
      simp only [LinearMap.mul_apply', RCLike.inner_apply, map_mul]; ring,
    fun a b ξ η ↦ by change (a * b) * (ξ * η) = (a * ξ) * (b * η); ring⟩

/-- Sharpness witness: the zero bilinear map on `ℂ` is not a spatial `C*`-tensor product. -/
theorem not_isSpatialCStarTensorProduct_zero : ¬ IsSpatialCStarTensorProduct ℂ ℂ ℂ 0 := by
  rintro ⟨hdense, -⟩
  have hsub : (Submodule.span ℂ {z : ℂ | ∃ (a b : ℂ), z = (0 : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ) a b} :
      Set ℂ) ⊆ ({0} : Set ℂ) := fun x hx ↦ (Submodule.mem_bot ℂ).mp
    ((Submodule.span_le.mpr fun z hz ↦ by rcases hz with ⟨_, _, rfl⟩; simp) hx)
  have hcl : (1 : ℂ) ∈ closure ({0} : Set ℂ) := closure_mono hsub (hdense 1)
  rw [isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hcl; exact one_ne_zero hcl

/-- The Rosenberg–Schochet bootstrap class `𝒩` of separable `C*`-algebras in `Type u`, closed
under `⋆`-isomorphism, full 2-out-of-3 extensions, countable inductive limits, and `ℤ`-crossed
products. -/
inductive InBootstrapClass : ∀ (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A], Prop where
  | complex : InBootstrapClass PUnitComplex.{u}
  | commutative (X : Type u) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
      [SecondCountableTopology X] [PartialOrder C₀(X, ℂ)] [StarOrderedRing C₀(X, ℂ)]
      [TopologicalSpace.SeparableSpace C₀(X, ℂ)] : InBootstrapClass C₀(X, ℂ)
  | ofStarAlgEquiv {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      [TopologicalSpace.SeparableSpace B] (hA : InBootstrapClass A) (e : A ≃⋆ₐ[ℂ] B) :
      InBootstrapClass B
  | extension {J E Q : Type u} [NonUnitalCStarAlgebra J] [PartialOrder J] [StarOrderedRing J]
      [NonUnitalCStarAlgebra E] [PartialOrder E] [StarOrderedRing E]
      [NonUnitalCStarAlgebra Q] [PartialOrder Q] [StarOrderedRing Q]
      [TopologicalSpace.SeparableSpace E] (ι : J →⋆ₙₐ[ℂ] E) (π : E →⋆ₙₐ[ℂ] Q)
      (hι : Function.Injective ι) (hπ : Function.Surjective π)
      (hex : ∀ x : E, π x = 0 ↔ x ∈ Set.range ι)
      (hJ : InBootstrapClass J) (hQ : InBootstrapClass Q) : InBootstrapClass E
  | extensionLeft {J E Q : Type u} [NonUnitalCStarAlgebra J] [PartialOrder J] [StarOrderedRing J]
      [NonUnitalCStarAlgebra E] [PartialOrder E] [StarOrderedRing E]
      [NonUnitalCStarAlgebra Q] [PartialOrder Q] [StarOrderedRing Q]
      [TopologicalSpace.SeparableSpace J] (ι : J →⋆ₙₐ[ℂ] E) (π : E →⋆ₙₐ[ℂ] Q)
      (hι : Function.Injective ι) (hπ : Function.Surjective π)
      (hex : ∀ x : E, π x = 0 ↔ x ∈ Set.range ι)
      (hE : InBootstrapClass E) (hQ : InBootstrapClass Q) : InBootstrapClass J
  | extensionRight {J E Q : Type u} [NonUnitalCStarAlgebra J] [PartialOrder J] [StarOrderedRing J]
      [NonUnitalCStarAlgebra E] [PartialOrder E] [StarOrderedRing E]
      [NonUnitalCStarAlgebra Q] [PartialOrder Q] [StarOrderedRing Q]
      [TopologicalSpace.SeparableSpace Q] (ι : J →⋆ₙₐ[ℂ] E) (π : E →⋆ₙₐ[ℂ] Q)
      (hι : Function.Injective ι) (hπ : Function.Surjective π)
      (hex : ∀ x : E, π x = 0 ↔ x ∈ Set.range ι)
      (hJ : InBootstrapClass J) (hE : InBootstrapClass E) : InBootstrapClass Q
  | inductiveLimit {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      [TopologicalSpace.SeparableSpace A] (S : ℕ → NonUnitalStarSubalgebra ℂ A)
      (hclosed : ∀ n, IsClosed (S n : Set A)) (hmono : ∀ n, S n ≤ S (n + 1))
      (hdense : Dense (⋃ n : ℕ, (S n : Set A)))
      (hPO : ∀ n, PartialOrder (S n)) (hSO : ∀ n, @StarOrderedRing (S n) _ (hPO n) _)
      (hS : ∀ n, @InBootstrapClass (S n) _ (hPO n) (hSO n)) : InBootstrapClass A
  | crossedProductZ {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      [TopologicalSpace.SeparableSpace B] [TopologicalSpace (Multiplicative ℤ)]
      [DiscreteTopology (Multiplicative ℤ)] [IsTopologicalGroup (Multiplicative ℤ)]
      [MeasurableSpace (Multiplicative ℤ)] [BorelSpace (Multiplicative ℤ)]
      (μ : MeasureTheory.Measure (Multiplicative ℤ)) [μ.IsHaarMeasure]
      (hA : InBootstrapClass A) (α : CStarAction (Multiplicative ℤ) A)
      (e : CStarAction.FullCrossedProduct α μ ≃⋆ₐ[ℂ] B) : InBootstrapClass B

/-- `PUnitComplex.{u}` belongs to the Rosenberg–Schochet bootstrap class `𝒩`. -/
theorem inBootstrapClass_punitComplex :
    InBootstrapClass PUnitComplex.{u} := InBootstrapClass.complex

/-- Every `C*`-algebra in the bootstrap class `𝒩` is separable. -/
theorem InBootstrapClass.separableSpace {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (hA : InBootstrapClass A) : TopologicalSpace.SeparableSpace A := by
  cases hA <;> infer_instance

/-- Every `C*`-algebra in the bootstrap class `𝒩` is `σ`-unital. -/
theorem InBootstrapClass.isSigmaUnital {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (hA : InBootstrapClass A) : IsSigmaUnitalCStarAlgebra A :=
  let _ := hA.separableSpace; isSigmaUnitalCStarAlgebra_of_separableSpace A
end PaperLib
