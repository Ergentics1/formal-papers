module

public import PaperLib.Logic.NonClassical.EsakiaDuality
public import PaperLib.Order.Heyting.Term
public import PaperLib.Topology.Order.Nachbin
public import Mathlib.Order.Category.HeytAlg
public import Mathlib.Order.Sigma
public import Mathlib.Order.Sum.Order
public import Mathlib.Topology.Connected.Separation

import Mathlib.Data.ENat.Lattice

/-!
# Category of Esakia Spaces, Arrow Duality, Coproducts, Maximal Subspaces, and Strong Rootedness

This module develops the categorical and structural layer of Esakia duality on top of
`PaperLib.Logic.NonClassical.EsakiaDuality`: Esakia isomorphisms (`EsakiaIso`, scoped `≃ₑ`),
contravariant arrow duality (`HeytingSpectrum.comap`, `ClopenUpperSet.comapEquiv`),
injective–surjective morphism duality, the concrete category `EsakiaCat.{u}` and equivalence
`esakiaDuality : HeytAlg.{u}ᵒᵖ ≌ EsakiaCat.{u}`, closed upper subspaces, binary and sigma disjoint
unions, arbitrary categorical coproducts in `EsakiaCat.{u}`, maximal elements and their compact
Stone subspace (`EsakiaSpace.exists_le_isMax`, `EsakiaSpace.isClosed_setOf_isMax`), and strongly
rooted Esakia spaces (`EsakiaSpace.IsStronglyRooted`,
`EsakiaSpace.isStronglyRooted_iff_isSubdirectlyIrreducible`).

## Main declarations

- `EsakiaIso` (`≃ₑ`), `EsakiaHom.image_isUpperSet`, `EsakiaHom.range_isUpperSet`,
  `EsakiaHom.esakiaIsoOfBijective`, `EsakiaSpace.evalEsakiaIso`, `ClopenUpperSet.comapOrderIso`:
  Esakia isomorphisms, upper-set image preservation, and compact–Hausdorff auto-inversion.
- `HeytingSpectrum.comap`, `ClopenUpperSet.comapEquiv`,
  `EsakiaHom.injective_comapHeytingHom_iff_surjective`,
  `EsakiaHom.surjective_comapHeytingHom_iff_injective`,
  `HeytingSpectrum.surjective_comap_iff_injective`,
  `HeytingSpectrum.injective_comap_iff_surjective`: contravariant arrow and epi–mono duality.
- `EsakiaCat`, `EsakiaCat.of`, `EsakiaCat.Hom`, `EsakiaCat.ofHom`, `EsakiaCat.Iso.mk`,
  `EsakiaCat.Iso.toEsakiaIso`, `HeytAlg.toEsakiaCat`, `EsakiaCat.toHeytAlg`, `esakiaDuality`:
  concrete category of compact partially ordered Esakia spaces and equivalence
  `HeytAlg.{u}ᵒᵖ ≌ EsakiaCat.{u}`.
- `EsakiaSpace.ofIsClosedUpper`, `EsakiaHom.subtypeOfIsUpperSet`, `EsakiaCat.closedUpperSubspace`,
  `EsakiaHom.subtypeOfIsClosedUpper`, `EsakiaSpace.instSum`, `EsakiaHom.inl`, `EsakiaHom.inr`,
  `EsakiaHom.sumElim`, `EsakiaSpace.instSigma`, `EsakiaHom.sigmaMk`, `EsakiaHom.sigmaDesc`:
  closed upper subspaces and binary / sigma disjoint unions.
- `IsEsakiaCoproduct`, `EsakiaCat.coprodObj`, `EsakiaCat.coprodInj`,
  `EsakiaCat.coprodClopenUpperSetOrderIso`, `EsakiaCat.isEsakiaCoproduct_coprodObj`,
  `EsakiaCat.coprodDesc`, `EsakiaCat.isEsakiaCoproduct_sigma`: categorical coproducts in
  `EsakiaCat.{u}` and their finite disjoint-union realizations.
- `EsakiaSpace.exists_le_isMax`, `EsakiaSpace.setOf_isMax_eq_iInter`,
  `EsakiaSpace.setOf_isMax_eq_iInter_sup_compl`, `EsakiaSpace.isClosed_setOf_isMax`,
  `EsakiaSpace.instCompactSpaceMax`, `EsakiaSpace.esakiaSpace_max`: maximal-element Stone subspace.
- `EsakiaSpace.IsStronglyRooted`, `EsakiaSpace.isStronglyRooted_iff_isSubdirectlyIrreducible`,
  `HeytingAlgebra.isSubdirectlyIrreducible_iff_isStronglyRooted_spectrum`,
  `EsakiaSpace.isStronglyRooted_finTwo`, `EsakiaSpace.not_isStronglyRooted_bool_sum_bool`,
  `EsakiaSpace.exists_nontrivial_rooted_not_isStronglyRooted`: strong rootedness and witnesses.
-/

@[expose] public section

private lemma exists_clopen_sep_of_isCompact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {K₁ K₂ : Set X} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    {P : Set Y → Prop}
    (hP_biInter : ∀ (s : Finset K₂) (D : K₂ → Set Y), (∀ i ∈ s, P (D i)) → P (⋂ i ∈ s, D i))
    (hP_biUnion : ∀ (s : Finset K₁) (D : K₁ → Set Y), (∀ i ∈ s, P (D i)) → P (⋃ i ∈ s, D i))
    (hsep : ∀ x ∈ K₁, ∀ y ∈ K₂, ∃ D : Set Y, P D ∧ IsClopen D ∧ f x ∈ D ∧ f y ∉ D) :
    ∃ V : Set Y, P V ∧ IsClopen V ∧ (∀ x ∈ K₁, f x ∈ V) ∧ (∀ y ∈ K₂, f y ∉ V) := by
  have hpt : ∀ x : K₁, ∃ C : Set Y, P C ∧ IsClopen C ∧ f x.1 ∈ C ∧ ∀ y ∈ K₂, f y ∉ C := fun x ↦ by
    choose D hDP hDcl hfxD hfyD using fun y : K₂ ↦ hsep x.1 x.2 y.1 y.2
    obtain ⟨s, hs⟩ := hK₂.elim_finite_subcover (fun y : K₂ ↦ (f ⁻¹' D y)ᶜ)
      (fun y ↦ (hDcl y).compl.isOpen.preimage hf)
      (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hfyD ⟨y, hy⟩⟩)
    refine ⟨⋂ y ∈ s, D y, hP_biInter s D fun y _ ↦ hDP y, isClopen_biInter_finset fun y _ ↦ hDcl y,
      Set.mem_iInter₂.mpr fun y _ ↦ hfxD y, fun y hy hmem ↦ ?_⟩
    obtain ⟨z, hzs, hfz⟩ := Set.mem_iUnion₂.mp (hs hy)
    exact hfz (Set.mem_iInter₂.mp hmem z hzs)
  choose C hCP hCcl hfxC hfyC using hpt
  obtain ⟨t, ht⟩ := hK₁.elim_finite_subcover (fun x : K₁ ↦ f ⁻¹' C x)
    (fun x ↦ (hCcl x).isOpen.preimage hf) (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hfxC ⟨x, hx⟩⟩)
  refine ⟨⋃ x ∈ t, C x, hP_biUnion t C fun x _ ↦ hCP x, isClopen_biUnion_finset fun x _ ↦ hCcl x,
    fun x hx ↦ ?_, fun y hy hmem ↦ ?_⟩
  · obtain ⟨u, hut, hxu⟩ := Set.mem_iUnion₂.mp (ht hx); exact Set.mem_iUnion₂.mpr ⟨u, hut, hxu⟩
  · obtain ⟨u, -, hyu⟩ := Set.mem_iUnion₂.mp hmem; exact hfyC u y hy hyu

/-! ### Esakia isomorphisms -/

/-- An isomorphism of preordered topological spaces (an order isomorphism whose forward and inverse
maps are both continuous). -/
structure EsakiaIso (X Y : Type*) [Preorder X] [Preorder Y] [TopologicalSpace X]
    [TopologicalSpace Y] extends X ≃o Y where
  /-- Continuity of the forward map. -/
  continuous_toFun : Continuous toFun
  /-- Continuity of the inverse map. -/
  continuous_invFun : Continuous invFun

namespace EsakiaIso

/-- Scoped notation `X ≃ₑ Y` for `EsakiaIso X Y`. -/
scoped infixl:25 " ≃ₑ " => EsakiaIso

variable {X Y Z : Type*} [Preorder X] [Preorder Y] [Preorder Z]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Underlying `OrderIso` of an `EsakiaIso`. -/
def toOrderIso (e : X ≃ₑ Y) : X ≃o Y := e.toRelIso

/-- `EquivLike` coercion for `EsakiaIso`. -/
instance instEquivLike : EquivLike (X ≃ₑ Y) X Y where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact RelIso.ext (congrFun h₁)

/-- `OrderIsoClass` instance for `EsakiaIso`. -/
instance instOrderIsoClass : OrderIsoClass (X ≃ₑ Y) X Y where map_le_map_iff e _ _ := e.map_rel_iff'

/-- `EsakiaHomClass` instance for `EsakiaIso`. -/
instance instEsakiaHomClass : EsakiaHomClass (X ≃ₑ Y) X Y where
  map_monotone e _ _ h := e.map_rel_iff'.mpr h
  map_continuous e := e.continuous_toFun
  exists_map_eq_of_map_le e := exists_map_eq_of_map_le e.toOrderIso

@[ext] theorem ext {e₁ e₂ : X ≃ₑ Y} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

@[simp, grind =] lemma toOrderIso_apply (e : X ≃ₑ Y) (x : X) : e.toOrderIso x = e x := rfl

@[grind =] lemma map_le_map_iff (e : X ≃ₑ Y) {x₁ x₂ : X} : e x₁ ≤ e x₂ ↔ x₁ ≤ x₂ :=
  e.map_rel_iff'

/-- Underlying `Homeomorph` of an `EsakiaIso`. -/
def toHomeomorph (e : X ≃ₑ Y) : X ≃ₜ Y := ⟨e.toEquiv, e.continuous_toFun, e.continuous_invFun⟩

lemma toHomeomorph_def (e : X ≃ₑ Y) :
    e.toHomeomorph = ⟨e.toEquiv, e.continuous_toFun, e.continuous_invFun⟩ := rfl

@[simp, grind =] lemma toHomeomorph_apply (e : X ≃ₑ Y) (x : X) : e.toHomeomorph x = e x := rfl

/-- Underlying `EsakiaHom` of an `EsakiaIso`. -/
def toEsakiaHom (e : X ≃ₑ Y) : EsakiaHom X Y where
  toFun := e; monotone' _ _ h := e.map_rel_iff'.mpr h; continuous_toFun := e.continuous_toFun
  exists_map_eq_of_map_le' := exists_map_eq_of_map_le e.toOrderIso

lemma toEsakiaHom_def (e : X ≃ₑ Y) : ⇑e.toEsakiaHom = ⇑e := rfl

@[simp, grind =] lemma toEsakiaHom_apply (e : X ≃ₑ Y) (x : X) : e.toEsakiaHom x = e x := rfl

variable (X) in
/-- Identity Esakia isomorphism `X ≃ₑ X`. -/
def refl : X ≃ₑ X := ⟨OrderIso.refl X, continuous_id, continuous_id⟩

@[simp, grind =] lemma refl_apply (x : X) : refl X x = x := rfl

@[simp, grind =] lemma toEsakiaHom_refl : (refl X).toEsakiaHom = EsakiaHom.id X := rfl

/-- Inverse Esakia isomorphism `Y ≃ₑ X`. -/
def symm (e : X ≃ₑ Y) : Y ≃ₑ X := ⟨e.toRelIso.symm, e.continuous_invFun, e.continuous_toFun⟩

@[simp, grind =] lemma symm_symm (e : X ≃ₑ Y) : e.symm.symm = e := rfl

@[simp, grind =] lemma symm_apply_apply (e : X ≃ₑ Y) (x : X) : e.symm (e x) = x := e.left_inv x

@[simp, grind =] lemma apply_symm_apply (e : X ≃ₑ Y) (y : Y) : e (e.symm y) = y := e.right_inv y

@[simp, grind =] lemma toHomeomorph_symm_apply (e : X ≃ₑ Y) (y : Y) :
    e.toHomeomorph.symm y = e.symm y := rfl

@[simp, grind =] lemma toOrderIso_symm_apply (e : X ≃ₑ Y) (y : Y) :
    e.toOrderIso.symm y = e.symm y := rfl

/-- Composition of Esakia isomorphisms. -/
def trans (e₁ : X ≃ₑ Y) (e₂ : Y ≃ₑ Z) : X ≃ₑ Z :=
  ⟨e₁.toRelIso.trans e₂.toRelIso, e₂.continuous_toFun.comp e₁.continuous_toFun,
    e₁.continuous_invFun.comp e₂.continuous_invFun⟩

@[simp, grind =] lemma trans_apply (e₁ : X ≃ₑ Y) (e₂ : Y ≃ₑ Z) (x : X) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

@[simp, grind =] lemma toEsakiaHom_trans (e₁ : X ≃ₑ Y) (e₂ : Y ≃ₑ Z) :
    (e₁.trans e₂).toEsakiaHom = e₂.toEsakiaHom.comp e₁.toEsakiaHom := rfl

@[simp, grind =] lemma symm_comp_toEsakiaHom (e : X ≃ₑ Y) :
    e.symm.toEsakiaHom.comp e.toEsakiaHom = EsakiaHom.id X :=
  EsakiaHom.ext fun x ↦ e.symm_apply_apply x

@[simp, grind =] lemma toEsakiaHom_comp_symm (e : X ≃ₑ Y) :
    e.toEsakiaHom.comp e.symm.toEsakiaHom = EsakiaHom.id Y :=
  EsakiaHom.ext fun y ↦ e.apply_symm_apply y

end EsakiaIso

open scoped EsakiaIso

namespace EsakiaHom

variable {X Y : Type*} [Preorder X] [TopologicalSpace X] [Preorder Y] [TopologicalSpace Y]

/-- The image of any upper set along an Esakia morphism is an upper set. -/
theorem image_isUpperSet (f : EsakiaHom X Y) {s : Set X} (hs : IsUpperSet s) :
    IsUpperSet (f '' s) := by
  rintro _ y h ⟨x, hx, rfl⟩
  obtain ⟨x', hxx', rfl⟩ := exists_map_eq_of_map_le f h; exact ⟨x', hs hxx' hx, rfl⟩

/-- The range of any Esakia morphism is an upper set. -/
theorem range_isUpperSet (f : EsakiaHom X Y) : IsUpperSet (Set.range f) := by
  rw [← Set.image_univ]; exact f.image_isUpperSet isUpperSet_univ

/-- Any injective Esakia morphism reflects the preorder: `f x ≤ f y ↔ x ≤ y`. -/
theorem map_le_map_iff_of_injective {f : EsakiaHom X Y} (hf : Function.Injective f) {x₁ x₂ : X} :
    f x₁ ≤ f x₂ ↔ x₁ ≤ x₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ f.monotone' h⟩
  obtain ⟨x', hx', heq⟩ := exists_map_eq_of_map_le f h; exact hf heq ▸ hx'

variable [CompactSpace X] [T2Space Y]
/-- Every bijective `EsakiaHom` from a compact space into a Hausdorff space is an `EsakiaIso`. -/
noncomputable def esakiaIsoOfBijective (f : EsakiaHom X Y) (hf : Function.Bijective f) :
    X ≃ₑ Y where
  toEquiv := Equiv.ofBijective f hf
  map_rel_iff' := map_le_map_iff_of_injective hf.1
  continuous_toFun := f.continuous_toFun
  continuous_invFun :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := Equiv.ofBijective f hf)
      f.continuous_toFun

lemma esakiaIsoOfBijective_def (f : EsakiaHom X Y) (hf : Function.Bijective f) :
    ⇑(f.esakiaIsoOfBijective hf) = ⇑f := rfl

@[simp, grind =] lemma esakiaIsoOfBijective_apply (f : EsakiaHom X Y) (hf : Function.Bijective f)
    (x : X) : f.esakiaIsoOfBijective hf x = f x := rfl

@[simp, grind =] lemma toEsakiaHom_esakiaIsoOfBijective (f : EsakiaHom X Y)
    (hf : Function.Bijective f) : (f.esakiaIsoOfBijective hf).toEsakiaHom = f :=
  EsakiaHom.ext fun _ ↦ rfl

end EsakiaHom

namespace EsakiaSpace

variable (X : Type*) [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X]
/-- Spatial Esakia duality packaged as an `EsakiaIso`: `X ≃ₑ HeytingSpectrum (ClopenUpperSet X)`. -/
noncomputable def evalEsakiaIso : X ≃ₑ HeytingSpectrum (ClopenUpperSet X) :=
  ⟨evalOrderIso X, continuous_evalSpectrum, (evalHomeomorph X).symm.continuous⟩

lemma evalEsakiaIso_def : (evalEsakiaIso X).toOrderIso = evalOrderIso X := rfl

@[simp, grind =] lemma evalEsakiaIso_apply (x : X) : evalEsakiaIso X x = evalSpectrum x := rfl

@[simp, grind =] lemma evalEsakiaIso_symm_apply (P : HeytingSpectrum (ClopenUpperSet X)) :
    (evalEsakiaIso X).symm P = (evalOrderIso X).symm P := rfl

@[simp, grind =] lemma toEsakiaHom_evalEsakiaIso :
    (evalEsakiaIso X).toEsakiaHom = evalEsakiaHom X := EsakiaHom.ext fun _ ↦ rfl

@[simp, grind =] lemma toEsakiaHom_evalEsakiaIso_symm :
    (evalEsakiaIso X).symm.toEsakiaHom = evalSymmEsakiaHom X := EsakiaHom.ext fun _ ↦ rfl

@[grind =] lemma mem_evalEsakiaIso_symm_iff {P : HeytingSpectrum (ClopenUpperSet X)}
    {U : ClopenUpperSet X} : (evalEsakiaIso X).symm P ∈ U ↔ U ∈ P := by
  rw [← mem_evalSpectrum_iff, ← evalEsakiaIso_apply, EsakiaIso.apply_symm_apply]

end EsakiaSpace

namespace ClopenUpperSet

variable {X Y : Type*} [Preorder X] [TopologicalSpace X] [Preorder Y] [TopologicalSpace Y]
/-- Order isomorphism `ClopenUpperSet Y ≃o ClopenUpperSet X` induced by `e : X ≃ₑ Y`. -/
def comapOrderIso (e : X ≃ₑ Y) : ClopenUpperSet Y ≃o ClopenUpperSet X where
  toFun := comap e.toEsakiaHom
  invFun := comap e.symm.toEsakiaHom
  left_inv U := SetLike.ext fun y ↦ by change e (e.symm y) ∈ U ↔ y ∈ U; rw [e.apply_symm_apply]
  right_inv V := SetLike.ext fun x ↦ by change e.symm (e x) ∈ V ↔ x ∈ V; rw [e.symm_apply_apply]
  map_rel_iff' {U₁ U₂} :=
    ⟨fun h y hy ↦ by
      have h₁ : e.symm y ∈ comap e.toEsakiaHom U₁ := by
        change e (e.symm y) ∈ U₁; rwa [e.apply_symm_apply]
      have h₂ : e (e.symm y) ∈ U₂ := h h₁
      rwa [e.apply_symm_apply] at h₂, fun h _ hx ↦ h hx⟩

@[simp, grind =] lemma comapOrderIso_apply (e : X ≃ₑ Y) (U : ClopenUpperSet Y) :
    comapOrderIso e U = comap e.toEsakiaHom U := rfl

@[simp, grind =] lemma comapOrderIso_symm_apply (e : X ≃ₑ Y) (V : ClopenUpperSet X) :
    (comapOrderIso e).symm V = comap e.symm.toEsakiaHom V := rfl

end ClopenUpperSet

/-! ### Contravariant arrow duality and injective–surjective duality -/

namespace HeytingSpectrum

variable {A B C : Type*} [HeytingAlgebra A] [HeytingAlgebra B] [HeytingAlgebra C]

/-- Contravariant spectral pullback `f^* : HeytingSpectrum B → HeytingSpectrum A` sending a prime
filter `P` to `f ⁻¹' P`, bundled as an `EsakiaHom`. -/
def comap (f : HeytingHom A B) : EsakiaHom (HeytingSpectrum B) (HeytingSpectrum A) where
  toFun P :=
    { toPFilter := Order.IsPFilter.toPFilter <|
        Order.IsPFilter.of_def (F := {a : A | f a ∈ P})
          ⟨⊤, show f ⊤ ∈ P by rw [map_top]; exact P.top_mem⟩
          (fun a ha b hb ↦ ⟨a ⊓ b, show f (a ⊓ b) ∈ P by
            rw [map_inf]; exact P.toPFilter.inf_mem ha hb, inf_le_left, inf_le_right⟩)
          (fun {a b} hab ha ↦ P.mem_of_le (OrderHomClass.mono f hab) ha)
      isPrime' := by
        rw [Order.PFilter.isPrime_iff]
        refine ⟨fun _ _ hba hb ha ↦ hb (P.mem_of_le (OrderHomClass.mono f hba) ha),
          ⟨⊥, fun h : f ⊥ ∈ P ↦ P.bot_notMem (by rwa [map_bot] at h)⟩,
          fun a ha b hb ↦ ⟨a ⊔ b, fun hab : f (a ⊔ b) ∈ P ↦ ?_, le_sup_left, le_sup_right⟩⟩
        rw [map_sup, sup_mem_iff] at hab; exact hab.elim ha hb }
  monotone' _ _ hPQ _ ha := hPQ ha
  continuous_toFun := by
    refine continuous_induced_rng.mpr (continuous_pi fun a : A ↦ ?_)
    have hfn : (fun P : HeytingSpectrum B ↦
        @decide (f a ∈ P) (Classical.propDecidable (f a ∈ P))) =
        (fun g : B → Bool ↦ g (f a)) ∘ indicator := by
      funext P
      classical
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact (indicator_eq_true_iff (P := P) (a := f a)).symm
    change Continuous (fun P : HeytingSpectrum B ↦
      @decide (f a ∈ P) (Classical.propDecidable (f a ∈ P)))
    exact hfn ▸ (continuous_apply (f a)).comp continuous_indicator
  exists_map_eq_of_map_le' {P Q} hle := by
    let F : Order.PFilter B := Order.IsPFilter.toPFilter <|
      Order.IsPFilter.of_def (F := {b : B | ∃ p ∈ P, ∃ q ∈ Q, p ⊓ f q ≤ b})
        ⟨⊤, ⊤, P.top_mem, ⊤, Q.top_mem, le_top⟩
        (fun _ ⟨p₁, hp₁, q₁, hq₁, hx⟩ _ ⟨p₂, hp₂, q₂, hq₂, hy⟩ ↦
          ⟨_, ⟨p₁ ⊓ p₂, P.toPFilter.inf_mem hp₁ hp₂, q₁ ⊓ q₂, Q.toPFilter.inf_mem hq₁ hq₂, by
            rw [map_inf]
            exact ((by ac_rfl : (p₁ ⊓ p₂) ⊓ (f q₁ ⊓ f q₂) = (p₁ ⊓ f q₁) ⊓ (p₂ ⊓ f q₂))).trans_le
              (inf_le_inf hx hy)⟩, inf_le_left, inf_le_right⟩)
        (fun hxy ⟨p, hp, q, hq, h⟩ ↦ ⟨p, hp, q, hq, h.trans hxy⟩)
    let I : Order.Ideal B :=
      { carrier := {b : B | ∃ a : A, a ∉ Q ∧ b ≤ f a}
        lower' := fun _ _ hyx ⟨a, haQ, hxa⟩ ↦ ⟨a, haQ, hyx.trans hxa⟩
        nonempty' := ⟨⊥, ⊥, Q.bot_notMem, bot_le⟩
        directed' := fun _ ⟨a₁, ha₁, hx⟩ _ ⟨a₂, ha₂, hy⟩ ↦
          ⟨_, ⟨a₁ ⊔ a₂, fun hsup ↦ (sup_mem_iff.mp hsup).elim ha₁ ha₂,
            (sup_le_sup hx hy).trans (map_sup f a₁ a₂).ge⟩, le_sup_left, le_sup_right⟩ }
    have hdisj : Disjoint (F : Set B) (I : Set B) := by
      rw [Set.disjoint_left]; rintro _ ⟨p, hp, q, hq, hle₁⟩ ⟨a, haQ, hle₂⟩
      have hres : p ≤ f (q ⇨ a) := by rw [map_himp]; exact le_himp_iff.mpr (hle₁.trans hle₂)
      exact haQ (Q.mem_of_le inf_himp_le (Q.toPFilter.inf_mem hq (hle (P.mem_of_le hres hp))))
    obtain ⟨R₀, hR₀, hFR, hRI⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    refine ⟨⟨R₀, hR₀⟩, fun p hp ↦ hFR ⟨p, hp, ⊤, Q.top_mem, inf_le_left⟩,
      ext fun a ↦ ⟨fun haR ↦ ?_, fun haQ ↦ hFR ⟨⊤, P.top_mem, a, haQ, inf_le_right⟩⟩⟩
    by_contra haQ; exact Set.disjoint_left.mp hRI haR ⟨a, haQ, le_rfl⟩

lemma comap_def (f : HeytingHom A B) (P : HeytingSpectrum B) :
    ((comap f P : HeytingSpectrum A) : Set A) = f ⁻¹' (P : Set B) := rfl

@[simp, grind =] lemma mem_comap_iff {f : HeytingHom A B} {P : HeytingSpectrum B} {a : A} :
    a ∈ comap f P ↔ f a ∈ P := Iff.rfl

@[simp, grind =] lemma comap_id : comap (HeytingHom.id A) = EsakiaHom.id (HeytingSpectrum A) :=
  EsakiaHom.ext fun _ ↦ ext fun _ ↦ Iff.rfl

@[simp, grind =] lemma comap_comp (g : HeytingHom B C) (f : HeytingHom A B) :
    comap (g.comp f) = (comap f).comp (comap g) := EsakiaHom.ext fun _ ↦ ext fun _ ↦ Iff.rfl

@[simp, grind =] lemma preimage_basicOpen_comap (f : HeytingHom A B) (a : A) :
    comap f ⁻¹' basicOpen a = basicOpen (f a) := rfl

@[simp, grind =] lemma comapHeytingHom_comap_toClopenUpperSet (f : HeytingHom A B) (a : A) :
    (comap f).comapHeytingHom (toClopenUpperSet a) = toClopenUpperSet (f a) :=
  SetLike.ext fun _ ↦ Iff.rfl

@[grind =] lemma comapHeytingHom_comap_clopenUpperSetEquiv (f : HeytingHom A B) (a : A) :
    (comap f).comapHeytingHom (clopenUpperSetEquiv A a) = clopenUpperSetEquiv B (f a) :=
  SetLike.ext fun _ ↦ Iff.rfl

end HeytingSpectrum

/-- Naturality of point evaluation `evalSpectrum` with respect to `HeytingSpectrum.comap`. -/
@[simp, grind =] theorem EsakiaSpace.comap_comapHeytingHom_evalSpectrum {X Y : Type*}
    [PartialOrder X] [TopologicalSpace X] [EsakiaSpace X] [PartialOrder Y] [TopologicalSpace Y]
    [EsakiaSpace Y] (f : EsakiaHom X Y) (x : X) :
    HeytingSpectrum.comap f.comapHeytingHom (evalSpectrum x) = evalSpectrum (f x) :=
  HeytingSpectrum.ext fun _ ↦ Iff.rfl

section ArrowDuality

variable (X Y : Type*) [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X]
  [PartialOrder Y] [TopologicalSpace Y] [CompactSpace Y] [EsakiaSpace Y]

/-- Contravariant arrow duality bijection between Esakia morphisms `X → Y` and Heyting algebra
homomorphisms `ClopenUpperSet Y → ClopenUpperSet X`. -/
noncomputable def ClopenUpperSet.comapEquiv :
    EsakiaHom X Y ≃ HeytingHom (ClopenUpperSet Y) (ClopenUpperSet X) where
  toFun := EsakiaHom.comapHeytingHom
  invFun ψ := (EsakiaSpace.evalSymmEsakiaHom Y).comp
    ((HeytingSpectrum.comap ψ).comp (EsakiaSpace.evalEsakiaHom X))
  left_inv f := EsakiaHom.ext fun x ↦ by
    apply EsakiaSpace.evalSpectrum_injective
    change EsakiaSpace.evalSpectrum ((EsakiaSpace.evalOrderIso Y).symm
      (HeytingSpectrum.comap f.comapHeytingHom (EsakiaSpace.evalSpectrum x))) = _
    rw [EsakiaSpace.comap_comapHeytingHom_evalSpectrum]
    exact (EsakiaSpace.evalOrderIso Y).apply_symm_apply _
  right_inv ψ := HeytingHom.ext fun U ↦ SetLike.ext fun x ↦ by
    change (EsakiaSpace.evalOrderIso Y).symm
      (HeytingSpectrum.comap ψ (EsakiaSpace.evalSpectrum x)) ∈ U ↔ x ∈ ψ U
    rw [← EsakiaSpace.evalEsakiaIso_symm_apply, EsakiaSpace.mem_evalEsakiaIso_symm_iff,
      HeytingSpectrum.mem_comap_iff, EsakiaSpace.mem_evalSpectrum_iff]

/-- Underlying function of `ClopenUpperSet.comapEquiv` is `EsakiaHom.comapHeytingHom`. -/
lemma ClopenUpperSet.comapEquiv_def :
    (ClopenUpperSet.comapEquiv X Y : EsakiaHom X Y → _) = EsakiaHom.comapHeytingHom := rfl

variable {X Y}
@[simp, grind =] lemma ClopenUpperSet.comapEquiv_apply (f : EsakiaHom X Y) :
    ClopenUpperSet.comapEquiv X Y f = f.comapHeytingHom := rfl

@[simp, grind =] lemma ClopenUpperSet.comapEquiv_symm_apply
    (ψ : HeytingHom (ClopenUpperSet Y) (ClopenUpperSet X)) (x : X) :
    (ClopenUpperSet.comapEquiv X Y).symm ψ x =
      (EsakiaSpace.evalOrderIso Y).symm
        (HeytingSpectrum.comap ψ (EsakiaSpace.evalSpectrum x)) := rfl

@[simp, grind =] lemma ClopenUpperSet.comapHeytingHom_comapEquiv_symm
    (ψ : HeytingHom (ClopenUpperSet Y) (ClopenUpperSet X)) :
    ((ClopenUpperSet.comapEquiv X Y).symm ψ).comapHeytingHom = ψ :=
  (ClopenUpperSet.comapEquiv X Y).apply_symm_apply ψ

end ArrowDuality

section EpiMonoDuality

variable {X Y : Type*} [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X]
  [PartialOrder Y] [TopologicalSpace Y] [EsakiaSpace Y]

/-- Contravariant injective–surjective duality for Esakia morphisms: `f.comapHeytingHom` is
injective if and only if `f` is surjective. -/
theorem EsakiaHom.injective_comapHeytingHom_iff_surjective (f : EsakiaHom X Y) :
    Function.Injective f.comapHeytingHom ↔ Function.Surjective f := by
  refine ⟨fun hinj y ↦ ?_, fun hsurj _ _ h ↦ SetLike.ext fun y ↦ ?_⟩
  · by_contra hy
    have hsep : ∀ x : X, ∃ U : ClopenUpperSet Y, f x ∈ U ∧ y ∉ U := fun x ↦ by
      obtain ⟨s, hscl, hsup, hfx, hny⟩ := exists_isClopen_upper_of_not_le
        (fun hle ↦ hy (f.range_isUpperSet hle ⟨x, rfl⟩))
      exact ⟨ClopenUpperSet.ofIsClopen s hscl hsup, hfx, hny⟩
    choose U hfxU hyU using hsep
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ f ⁻¹' (U x : Set Y))
      (fun x ↦ (U x).isClopen.isOpen.preimage f.continuous_toFun)
      (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hfxU x⟩)
    classical
    have htop : f.comapHeytingHom (t.sup U) = f.comapHeytingHom ⊤ := SetLike.ext fun x ↦
      ⟨fun _ ↦ trivial, fun _ ↦ by
        obtain ⟨z, hzt, hxz⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
        exact ClopenUpperSet.mem_finsetSup_iff.mpr ⟨z, hzt, hxz⟩⟩
    obtain ⟨z, -, hzy⟩ := ClopenUpperSet.mem_finsetSup_iff.mp
      (by rw [hinj htop]; trivial : y ∈ t.sup U)
    exact hyU z hzy
  · obtain ⟨x, rfl⟩ := hsurj y; exact SetLike.ext_iff.mp h x

/-- Contravariant surjective–injective duality for Esakia morphisms: `f.comapHeytingHom` is
surjective if and only if `f` is injective. -/
theorem EsakiaHom.surjective_comapHeytingHom_iff_injective (f : EsakiaHom X Y) :
    Function.Surjective f.comapHeytingHom ↔ Function.Injective f := by
  refine ⟨fun hsurj x₁ x₂ hfx ↦ ?_, fun hinj U ↦ ?_⟩
  · by_contra hne
    have hsep : ∀ {a b : X}, ¬ a ≤ b → f a ≠ f b := fun {a b} hnot hfab ↦ by
      obtain ⟨s, hscl, hsup, ha, hb⟩ := exists_isClopen_upper_of_not_le hnot
      obtain ⟨V, hV⟩ := hsurj (ClopenUpperSet.ofIsClopen s hscl hsup)
      have h1 : f a ∈ V := (SetLike.ext_iff.mp hV a).mpr ha
      have h2 : f b ∈ V := hfab ▸ h1
      exact hb ((SetLike.ext_iff.mp hV b).mp h2)
    exact (show x₁ ≠ x₂ from hne).not_le_or_not_ge.elim (fun h ↦ hsep h hfx)
      (fun h ↦ hsep h hfx.symm)
  · obtain ⟨V, hVup, hVcl, hVin, hVout⟩ := exists_clopen_sep_of_isCompact f.continuous_toFun
      U.isClopen.isClosed.isCompact U.isClopen.compl.isClosed.isCompact
      (P := IsUpperSet) (fun _ _ h ↦ isUpperSet_iInter₂ h) (fun _ _ h ↦ isUpperSet_iUnion₂ h)
      fun x hx y hy ↦ by
        obtain ⟨D, hDcl, hDup, hfx, hfy⟩ := exists_isClopen_upper_of_not_le
          (fun hle ↦ hy (U.upper ((EsakiaHom.map_le_map_iff_of_injective hinj).mp hle) hx))
        exact ⟨D, hDup, hDcl, hfx, hfy⟩
    exact ⟨ClopenUpperSet.ofIsClopen V hVcl hVup, SetLike.ext fun x ↦
      ⟨fun hx ↦ Classical.not_not.mp fun hnx ↦ hVout x hnx hx, hVin x⟩⟩

end EpiMonoDuality

namespace HeytingSpectrum

variable {A B : Type*} [HeytingAlgebra A] [HeytingAlgebra B]

/-- Contravariant surjective–injective duality on prime filter spectra: `HeytingSpectrum.comap f`
is surjective if and only if `f : A → B` is injective. -/
theorem surjective_comap_iff_injective (f : HeytingHom A B) :
    Function.Surjective (comap f) ↔ Function.Injective f := by
  rw [← EsakiaHom.injective_comapHeytingHom_iff_surjective]
  have hcomp : ((comap f).comapHeytingHom : _ → _) ∘ clopenUpperSetEquiv A =
      clopenUpperSetEquiv B ∘ f := funext fun a ↦ comapHeytingHom_comap_clopenUpperSetEquiv f a
  rw [← (clopenUpperSetEquiv B).injective.of_comp_iff f, ← hcomp,
    Function.Injective.of_comp_iff' _ (clopenUpperSetEquiv A).bijective]

/-- Contravariant injective–surjective duality on prime filter spectra: `HeytingSpectrum.comap f`
is injective if and only if `f : A → B` is surjective. -/
theorem injective_comap_iff_surjective (f : HeytingHom A B) :
    Function.Injective (comap f) ↔ Function.Surjective f := by
  rw [← EsakiaHom.surjective_comapHeytingHom_iff_injective]
  refine ⟨fun h b ↦ ?_, fun h V ↦ ?_⟩
  · obtain ⟨U, hU⟩ := h (clopenUpperSetEquiv B b)
    refine ⟨(clopenUpperSetEquiv A).symm U, (clopenUpperSetEquiv B).injective ?_⟩
    rw [← comapHeytingHom_comap_clopenUpperSetEquiv, OrderIso.apply_symm_apply, hU]
  · obtain ⟨a, ha⟩ := h ((clopenUpperSetEquiv B).symm V)
    exact ⟨clopenUpperSetEquiv A a, by
      rw [comapHeytingHom_comap_clopenUpperSetEquiv, ha, OrderIso.apply_symm_apply]⟩

end HeytingSpectrum

/-! ### Concrete category `EsakiaCat` and categorical Esakia duality -/

universe u

open CategoryTheory

/-- The concrete category of compact partially ordered Esakia spaces and Esakia morphisms. -/
structure EsakiaCat where
  /-- The underlying compact partially ordered Esakia space. -/
  carrier : Type u
  [partialOrder : PartialOrder carrier]
  [topSpace : TopologicalSpace carrier]
  [compactSpace : CompactSpace carrier]
  [esakiaSpace : EsakiaSpace carrier]

attribute [instance] EsakiaCat.partialOrder EsakiaCat.topSpace EsakiaCat.compactSpace
  EsakiaCat.esakiaSpace

namespace EsakiaCat

instance : CoeSort EsakiaCat.{u} (Type u) := ⟨EsakiaCat.carrier⟩
attribute [coe] EsakiaCat.carrier

/-- Construct a bundled object of `EsakiaCat.{u}` from a carrier and its typeclass instances. -/
abbrev of (X : Type u) [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [EsakiaSpace X] : EsakiaCat.{u} := ⟨X⟩

theorem coe_of (X : Type u) [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [EsakiaSpace X] : (of X : Type u) = X := rfl

/-- Bundled morphisms in `EsakiaCat.{u}`. -/
@[ext] structure Hom (X Y : EsakiaCat.{u}) where
  /-- The underlying `EsakiaHom`. -/
  hom' : EsakiaHom X Y

instance : Category EsakiaCat.{u} where
  Hom X Y := Hom X Y; id X := ⟨EsakiaHom.id X⟩; comp f g := ⟨g.hom'.comp f.hom'⟩

instance : ConcreteCategory EsakiaCat.{u} (EsakiaHom · ·) where hom := Hom.hom'; ofHom := Hom.mk

/-- Underlying `EsakiaHom` of a morphism in `EsakiaCat.{u}`. -/
abbrev Hom.hom {X Y : EsakiaCat.{u}} (f : Hom X Y) : EsakiaHom X Y :=
  ConcreteCategory.hom (C := EsakiaCat.{u}) f

section Morphisms
variable {X Y : Type u} [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X]
  [PartialOrder Y] [TopologicalSpace Y] [CompactSpace Y] [EsakiaSpace Y]
/-- Bundle an `EsakiaHom` as a morphism in `EsakiaCat.{u}`. -/
abbrev ofHom (f : EsakiaHom X Y) : of X ⟶ of Y := ConcreteCategory.ofHom (C := EsakiaCat.{u}) f

lemma hom_ofHom (f : EsakiaHom X Y) : (ofHom f).hom = f := rfl

lemma ofHom_apply (f : EsakiaHom X Y) (x : X) : (ofHom f) x = f x := rfl
end Morphisms

@[ext] lemma ext {X Y : EsakiaCat.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w

@[ext] lemma hom_ext {X Y : EsakiaCat.{u}} {f g : X ⟶ Y} (hf : f.hom = g.hom) : f = g := Hom.ext hf

lemma hom_id {X : EsakiaCat.{u}} : (𝟙 X : X ⟶ X).hom = EsakiaHom.id X := rfl

lemma hom_comp {X Y Z : EsakiaCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

lemma ofHom_hom {X Y : EsakiaCat.{u}} (f : X ⟶ Y) : ofHom (Hom.hom f) = f := rfl

instance : Inhabited EsakiaCat.{u} := ⟨of PUnit⟩

/-- Construct a categorical isomorphism in `EsakiaCat.{u}` from an `EsakiaIso`. -/
def Iso.mk {X Y : EsakiaCat.{u}} (e : X ≃ₑ Y) : X ≅ Y where
  hom := ofHom e.toEsakiaHom; inv := ofHom e.symm.toEsakiaHom
  hom_inv_id := ext fun x ↦ e.symm_apply_apply x; inv_hom_id := ext fun y ↦ e.apply_symm_apply y

@[simp] lemma Iso.mk_hom {X Y : EsakiaCat.{u}} (e : X ≃ₑ Y) :
    (Iso.mk e).hom = ofHom e.toEsakiaHom := rfl

@[simp] lemma Iso.mk_inv {X Y : EsakiaCat.{u}} (e : X ≃ₑ Y) :
    (Iso.mk e).inv = ofHom e.symm.toEsakiaHom := rfl

/-- Extract an `EsakiaIso` from a categorical isomorphism in `EsakiaCat.{u}`. -/
noncomputable def Iso.toEsakiaIso {X Y : EsakiaCat.{u}} (e : X ≅ Y) : X ≃ₑ Y :=
  e.hom.hom.esakiaIsoOfBijective
    ⟨fun x₁ x₂ h ↦ by
      have h' : (e.hom ≫ e.inv) x₁ = (e.hom ≫ e.inv) x₂ := congrArg (fun y ↦ e.inv y) h
      simpa using h', fun y ↦ ⟨e.inv y, by simp⟩⟩

@[simp, grind =] lemma Iso.toEsakiaIso_apply {X Y : EsakiaCat.{u}} (e : X ≅ Y) (x : X) :
    Iso.toEsakiaIso e x = e.hom x := rfl

end EsakiaCat

/-- Contravariant prime-filter spectrum functor `HeytAlg.{u}ᵒᵖ ⥤ EsakiaCat.{u}`. -/
noncomputable def HeytAlg.toEsakiaCat : HeytAlg.{u}ᵒᵖ ⥤ EsakiaCat.{u} where
  obj A := EsakiaCat.of (HeytingSpectrum A.unop)
  map f := EsakiaCat.ofHom (HeytingSpectrum.comap f.unop.hom)
  map_id _ := EsakiaCat.hom_ext HeytingSpectrum.comap_id
  map_comp _ _ := EsakiaCat.hom_ext (HeytingSpectrum.comap_comp _ _)

@[simp] lemma HeytAlg.toEsakiaCat_obj (A : HeytAlg.{u}ᵒᵖ) :
    HeytAlg.toEsakiaCat.obj A = EsakiaCat.of (HeytingSpectrum A.unop) := rfl

@[simp] lemma HeytAlg.toEsakiaCat_map {A B : HeytAlg.{u}ᵒᵖ} (f : A ⟶ B) :
    HeytAlg.toEsakiaCat.map f = EsakiaCat.ofHom (HeytingSpectrum.comap f.unop.hom) := rfl

/-- Contravariant clopen-upset functor `EsakiaCat.{u} ⥤ HeytAlg.{u}ᵒᵖ`. -/
def EsakiaCat.toHeytAlg : EsakiaCat.{u} ⥤ HeytAlg.{u}ᵒᵖ where
  obj X := Opposite.op (HeytAlg.of (ClopenUpperSet X))
  map f := (HeytAlg.ofHom f.hom.comapHeytingHom).op
  map_id _ := Quiver.Hom.unop_inj (HeytAlg.hom_ext EsakiaHom.comapHeytingHom_id)
  map_comp _ _ := Quiver.Hom.unop_inj (HeytAlg.hom_ext (EsakiaHom.comapHeytingHom_comp _ _))

@[simp] lemma EsakiaCat.toHeytAlg_obj (X : EsakiaCat.{u}) :
    EsakiaCat.toHeytAlg.obj X = Opposite.op (HeytAlg.of (ClopenUpperSet X)) := rfl

@[simp] lemma EsakiaCat.toHeytAlg_map {X Y : EsakiaCat.{u}} (f : X ⟶ Y) :
    EsakiaCat.toHeytAlg.map f = (HeytAlg.ofHom f.hom.comapHeytingHom).op := rfl

/-- Categorical Esakia duality: equivalence between `HeytAlg.{u}ᵒᵖ` and `EsakiaCat.{u}`. -/
noncomputable def esakiaDuality : HeytAlg.{u}ᵒᵖ ≌ EsakiaCat.{u} where
  functor := HeytAlg.toEsakiaCat
  inverse := EsakiaCat.toHeytAlg
  unitIso := NatIso.ofComponents
    (fun A ↦ (HeytAlg.Iso.mk (HeytingSpectrum.clopenUpperSetEquiv A.unop)).op.symm)
    (fun {A B} f ↦ Quiver.Hom.unop_inj <| HeytAlg.ext fun U ↦ by
      change f.unop.hom ((HeytingSpectrum.clopenUpperSetEquiv B.unop).symm U) =
        (HeytingSpectrum.clopenUpperSetEquiv A.unop).symm
          ((HeytingSpectrum.comap f.unop.hom).comapHeytingHom U)
      apply (HeytingSpectrum.clopenUpperSetEquiv A.unop).injective
      rw [OrderIso.apply_symm_apply]
      conv_rhs => rw [← (HeytingSpectrum.clopenUpperSetEquiv B.unop).apply_symm_apply U]
      exact (HeytingSpectrum.comapHeytingHom_comap_clopenUpperSetEquiv f.unop.hom _).symm)
  counitIso := NatIso.ofComponents
    (fun X ↦ (EsakiaCat.Iso.mk (EsakiaSpace.evalEsakiaIso X)).symm)
    (fun {X Y} f ↦ EsakiaCat.ext fun P ↦ by
      let P' : HeytingSpectrum (ClopenUpperSet X) := P
      apply EsakiaSpace.evalSpectrum_injective
      have h1 : EsakiaSpace.evalSpectrum ((EsakiaSpace.evalOrderIso Y).symm
          (HeytingSpectrum.comap f.hom.comapHeytingHom P')) =
          HeytingSpectrum.comap f.hom.comapHeytingHom P' :=
        (EsakiaSpace.evalOrderIso Y).apply_symm_apply _
      have h2 : EsakiaSpace.evalSpectrum ((EsakiaSpace.evalOrderIso X).symm P') = P' :=
        (EsakiaSpace.evalOrderIso X).apply_symm_apply P'
      change EsakiaSpace.evalSpectrum ((EsakiaSpace.evalOrderIso Y).symm
          (HeytingSpectrum.comap f.hom.comapHeytingHom P')) =
        EsakiaSpace.evalSpectrum (f.hom ((EsakiaSpace.evalOrderIso X).symm P'))
      rw [h1, ← EsakiaSpace.comap_comapHeytingHom_evalSpectrum f.hom, h2])
  functor_unitIso_comp A := EsakiaCat.ext fun P ↦ by
    let P' : HeytingSpectrum A.unop := P
    let Q : HeytingSpectrum (ClopenUpperSet (HeytingSpectrum A.unop)) :=
      HeytingSpectrum.comap (HeytingSpectrum.clopenUpperSetEquiv A.unop).symm P'
    apply EsakiaSpace.evalSpectrum_injective
    have h1 : EsakiaSpace.evalSpectrum ((EsakiaSpace.evalOrderIso _).symm Q) = Q :=
      (EsakiaSpace.evalOrderIso _).apply_symm_apply Q
    change EsakiaSpace.evalSpectrum ((EsakiaSpace.evalOrderIso _).symm Q) =
      EsakiaSpace.evalSpectrum P'
    rw [h1]; ext U
    change (HeytingSpectrum.clopenUpperSetEquiv A.unop).symm U ∈ P' ↔ P' ∈ U
    rw [← HeytingSpectrum.mem_basicOpen_iff, HeytingSpectrum.basicOpen_clopenUpperSetEquiv_symm]
    rfl

/-! ### Closed upper subspaces and disjoint unions -/

/-- Every closed upper subset of a compact partially ordered Esakia space is an Esakia space. -/
theorem EsakiaSpace.ofIsClosedUpper {X : Type*} [PartialOrder X] [TopologicalSpace X]
    [CompactSpace X] [EsakiaSpace X] {s : Set X} (hs_closed : IsClosed s) (hs_up : IsUpperSet s) :
    EsakiaSpace s where
  isClopen_lowerClosure {W} hW := by
    have : CompactSpace s := isCompact_iff_compactSpace.mp hs_closed.isCompact
    obtain ⟨V, -, hVcl, hVin, hVout⟩ := exists_clopen_sep_of_isCompact
      (f := (Subtype.val : s → X)) continuous_subtype_val hW.isClosed.isCompact
      hW.compl.isClosed.isCompact (P := fun _ ↦ True) (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
      fun w hw z hz ↦ by
        obtain ⟨D, hDcl, -, hwD, hzD⟩ := exists_isClopen_upper_or_lower_of_ne
          (fun heq ↦ hz ((Subtype.ext heq) ▸ hw) : w.1 ≠ z.1)
        exact ⟨D, trivial, hDcl, hwD, hzD⟩
    have hVW : Subtype.val ⁻¹' V = W := Set.ext fun x ↦
      ⟨fun hx ↦ Classical.not_not.mp fun hnx ↦ hVout x hnx hx, hVin x⟩
    have heq : (lowerClosure W : Set s) = Subtype.val ⁻¹' (lowerClosure V : Set X) := by
      ext x; simp only [SetLike.mem_coe, mem_lowerClosure, Set.mem_preimage]
      refine ⟨fun ⟨y, hyW, hxy⟩ ↦ ⟨y.1, (hVW.symm ▸ hyW : y ∈ Subtype.val ⁻¹' V), hxy⟩,
        fun ⟨y, hyV, hxy⟩ ↦
          ⟨⟨y, hs_up hxy x.2⟩, hVW ▸ (hyV : (⟨y, hs_up hxy x.2⟩ : s) ∈ Subtype.val ⁻¹' V), hxy⟩⟩
    exact heq ▸ (isClopen_lowerClosure hVcl).preimage continuous_subtype_val

/-- Bundle a closed upper subset `s ⊆ X` of `X : EsakiaCat.{u}` as an object of `EsakiaCat.{u}`. -/
def EsakiaCat.closedUpperSubspace (X : EsakiaCat.{u}) (s : Set X)
    (hs_closed : IsClosed s) (hs_up : IsUpperSet s) : EsakiaCat.{u} :=
  let _ : CompactSpace s := isCompact_iff_compactSpace.mp hs_closed.isCompact
  let _ : EsakiaSpace s := EsakiaSpace.ofIsClosedUpper hs_closed hs_up
  of s

lemma EsakiaCat.closedUpperSubspace_def (X : EsakiaCat.{u}) (s : Set X) (hs_closed : IsClosed s)
    (hs_up : IsUpperSet s) : (closedUpperSubspace X s hs_closed hs_up : Type u) = ↥s := rfl

namespace EsakiaHom

/-- Canonical subtype inclusion `s → X` of an upper set `s ⊆ X` as an `EsakiaHom`. -/
def subtypeOfIsUpperSet {X : Type*} [Preorder X] [TopologicalSpace X] {s : Set X}
    (hs : IsUpperSet s) : EsakiaHom s X where
  toFun := Subtype.val; monotone' _ _ h := h; continuous_toFun := continuous_subtype_val
  exists_map_eq_of_map_le' {x _} h := ⟨⟨_, hs h x.2⟩, h, rfl⟩

lemma subtypeOfIsUpperSet_def {X : Type*} [Preorder X] [TopologicalSpace X] {s : Set X}
    (hs : IsUpperSet s) : ⇑(subtypeOfIsUpperSet hs) = Subtype.val := rfl

@[simp, grind =] lemma subtypeOfIsUpperSet_apply {X : Type*} [Preorder X] [TopologicalSpace X]
    {s : Set X} (hs : IsUpperSet s) (x : s) : subtypeOfIsUpperSet hs x = x.1 := rfl

/-- Subtype inclusion of a closed upper subspace into an object of `EsakiaCat.{u}`. -/
def subtypeOfIsClosedUpper (X : EsakiaCat.{u}) (s : Set X) (hs_closed : IsClosed s)
    (hs_up : IsUpperSet s) : EsakiaHom (EsakiaCat.closedUpperSubspace X s hs_closed hs_up) X :=
  subtypeOfIsUpperSet hs_up

@[simp, grind =] lemma subtypeOfIsClosedUpper_apply (X : EsakiaCat.{u}) (s : Set X)
    (hs_closed : IsClosed s) (hs_up : IsUpperSet s)
    (x : EsakiaCat.closedUpperSubspace X s hs_closed hs_up) :
    subtypeOfIsClosedUpper X s hs_closed hs_up x = x.1 := rfl

section Sum
variable {X Y Z : Type*} [Preorder X] [TopologicalSpace X] [Preorder Y] [TopologicalSpace Y]
  [Preorder Z] [TopologicalSpace Z]

/-- Left coproduct injection `X → X ⊕ Y` as an `EsakiaHom`. -/
def inl : EsakiaHom X (X ⊕ Y) where
  toFun := Sum.inl; monotone' _ _ h := Sum.inl_le_inl_iff.mpr h; continuous_toFun := continuous_inl
  exists_map_eq_of_map_le' {_ p} h := by
    cases p with
    | inl x' => exact ⟨x', Sum.inl_le_inl_iff.mp h, rfl⟩
    | inr _ => exact (Sum.not_inl_le_inr h).elim

/-- Right coproduct injection `Y → X ⊕ Y` as an `EsakiaHom`. -/
def inr : EsakiaHom Y (X ⊕ Y) where
  toFun := Sum.inr; monotone' _ _ h := Sum.inr_le_inr_iff.mpr h; continuous_toFun := continuous_inr
  exists_map_eq_of_map_le' {_ p} h := by
    cases p with
    | inl _ => exact (Sum.not_inr_le_inl h).elim
    | inr y' => exact ⟨y', Sum.inr_le_inr_iff.mp h, rfl⟩

@[simp, grind =] lemma inl_apply (x : X) : (inl (Y := Y)) x = Sum.inl x := rfl

@[simp, grind =] lemma inr_apply (y : Y) : (inr (X := X)) y = Sum.inr y := rfl

/-- Universal binary coproduct map `X ⊕ Y → Z` as an `EsakiaHom`. -/
def sumElim (f : EsakiaHom X Z) (g : EsakiaHom Y Z) : EsakiaHom (X ⊕ Y) Z where
  toFun := Sum.elim f g
  monotone' _ _ h := by cases h with | inl h => exact f.monotone' h | inr h => exact g.monotone' h
  continuous_toFun := f.continuous_toFun.sumElim g.continuous_toFun
  exists_map_eq_of_map_le' {a _} h := by
    cases a with
    | inl _ => obtain ⟨x', hxx', rfl⟩ := exists_map_eq_of_map_le f h
               exact ⟨Sum.inl x', Sum.inl_le_inl_iff.mpr hxx', rfl⟩
    | inr _ => obtain ⟨y', hyy', rfl⟩ := exists_map_eq_of_map_le g h
               exact ⟨Sum.inr y', Sum.inr_le_inr_iff.mpr hyy', rfl⟩

@[simp, grind =] lemma sumElim_inl (f : EsakiaHom X Z) (g : EsakiaHom Y Z) (x : X) :
    sumElim f g (Sum.inl x) = f x := rfl

@[simp, grind =] lemma sumElim_inr (f : EsakiaHom X Z) (g : EsakiaHom Y Z) (y : Y) :
    sumElim f g (Sum.inr y) = g y := rfl
end Sum

section Sigma
variable {ι : Type*} {X : ι → Type*} {Z : Type*} [∀ i, Preorder (X i)]
  [∀ i, TopologicalSpace (X i)] [Preorder Z] [TopologicalSpace Z]

/-- Fiber injection `X i → Σ j, X j` as an `EsakiaHom`. -/
def sigmaMk (i : ι) : EsakiaHom (X i) (Σ j, X j) where
  toFun := Sigma.mk i; monotone' _ _ h := Sigma.mk_le_mk_iff.mpr h
  continuous_toFun := continuous_sigmaMk
  exists_map_eq_of_map_le' {_ _} h := by cases h with | fiber _ _ x' hle => exact ⟨x', hle, rfl⟩

@[simp, grind =] lemma sigmaMk_apply (i : ι) (x : X i) : sigmaMk (X := X) i x = ⟨i, x⟩ := rfl

/-- Universal map `(Σ i, X i) → Z` induced by a family `f : ∀ i, EsakiaHom (X i) Z`. -/
def sigmaDesc (f : ∀ i, EsakiaHom (X i) Z) : EsakiaHom (Σ i, X i) Z where
  toFun p := f p.1 p.2
  monotone' _ _ h := by cases h with | fiber i _ _ hxy => exact (f i).monotone' hxy
  continuous_toFun := continuous_sigma fun i ↦ (f i).continuous_toFun
  exists_map_eq_of_map_le' {p _} h := by
    obtain ⟨i, _⟩ := p; obtain ⟨x', hxx', rfl⟩ := exists_map_eq_of_map_le (f i) h
    exact ⟨⟨i, x'⟩, Sigma.mk_le_mk_iff.mpr hxx', rfl⟩

@[simp, grind =] lemma sigmaDesc_apply (f : ∀ i, EsakiaHom (X i) Z) (i : ι) (x : X i) :
    sigmaDesc f ⟨i, x⟩ = f i x := rfl

@[simp, grind =] lemma sigmaDesc_comp_sigmaMk (f : ∀ i, EsakiaHom (X i) Z) (i : ι) :
    (sigmaDesc f).comp (sigmaMk i) = f i := EsakiaHom.ext fun _ ↦ rfl
end Sigma

end EsakiaHom

namespace EsakiaSpace

/-- Binary disjoint union of Priestley spaces is a Priestley space. -/
instance instPriestleySpaceSum {X Y : Type*} [Preorder X] [TopologicalSpace X] [PriestleySpace X]
    [Preorder Y] [TopologicalSpace Y] [PriestleySpace Y] : PriestleySpace (X ⊕ Y) where
  priestley {a b} hnot := by
    cases a with
    | inl x =>
      cases b with
      | inl x' =>
        obtain ⟨U, hUcl, hUup, hxU, hx'U⟩ := exists_isClopen_upper_of_not_le
          (show ¬ x ≤ x' from fun h ↦ hnot (Sum.inl_le_inl_iff.mpr h))
        exact ⟨Sum.inl '' U, ⟨isClosedMap_inl _ hUcl.isClosed, isOpenMap_inl _ hUcl.isOpen⟩,
          (EsakiaHom.inl (X := X) (Y := Y)).image_isUpperSet hUup, ⟨x, hxU, rfl⟩,
          fun ⟨_, hz, h⟩ ↦ hx'U (Sum.inl.inj h ▸ hz)⟩
      | inr _ =>
        exact ⟨Set.range Sum.inl, ⟨isClosed_range_inl, isOpen_range_inl⟩,
          (EsakiaHom.inl (X := X) (Y := Y)).range_isUpperSet, ⟨x, rfl⟩,
          fun ⟨_, h⟩ ↦ Sum.inl_ne_inr h⟩
    | inr y =>
      cases b with
      | inl _ =>
        exact ⟨Set.range Sum.inr, ⟨isClosed_range_inr, isOpen_range_inr⟩,
          (EsakiaHom.inr (X := X) (Y := Y)).range_isUpperSet, ⟨y, rfl⟩,
          fun ⟨_, h⟩ ↦ Sum.inr_ne_inl h⟩
      | inr y' =>
        obtain ⟨V, hVcl, hVup, hyV, hy'V⟩ := exists_isClopen_upper_of_not_le
          (show ¬ y ≤ y' from fun h ↦ hnot (Sum.inr_le_inr_iff.mpr h))
        exact ⟨Sum.inr '' V, ⟨isClosedMap_inr _ hVcl.isClosed, isOpenMap_inr _ hVcl.isOpen⟩,
          (EsakiaHom.inr (X := X) (Y := Y)).image_isUpperSet hVup, ⟨y, hyV, rfl⟩,
          fun ⟨_, hz, h⟩ ↦ hy'V (Sum.inr.inj h ▸ hz)⟩

/-- Binary disjoint union of Esakia spaces is an Esakia space. -/
instance instSum {X Y : Type*} [Preorder X] [TopologicalSpace X] [EsakiaSpace X]
    [Preorder Y] [TopologicalSpace Y] [EsakiaSpace Y] : EsakiaSpace (X ⊕ Y) where
  isClopen_lowerClosure {s} hs := by
    have hl := isClopen_lowerClosure (hs.preimage continuous_inl)
    have hr := isClopen_lowerClosure (hs.preimage continuous_inr)
    have hinl := (EsakiaHom.inl (X := X) (Y := Y)).preimage_lowerClosure s
    have hinr := (EsakiaHom.inr (X := X) (Y := Y)).preimage_lowerClosure s
    exact ⟨isClosed_sum_iff.mpr ⟨hinl ▸ hl.isClosed, hinr ▸ hr.isClosed⟩,
      isOpen_sum_iff.mpr ⟨hinl ▸ hl.isOpen, hinr ▸ hr.isOpen⟩⟩

/-- Disjoint sigma union of Priestley spaces is a Priestley space. -/
instance instPriestleySpaceSigma {ι : Type*} {X : ι → Type*} [∀ i, Preorder (X i)]
    [∀ i, TopologicalSpace (X i)] [∀ i, PriestleySpace (X i)] : PriestleySpace (Σ i, X i) where
  priestley {a b} hnot := by
    obtain ⟨i, x⟩ := a; obtain ⟨j, y⟩ := b
    by_cases hij : i = j
    · subst hij
      obtain ⟨U, hUcl, hUup, hxU, hyU⟩ := exists_isClopen_upper_of_not_le
        (show ¬ x ≤ y from fun h ↦ hnot (Sigma.mk_le_mk_iff.mpr h))
      exact ⟨Sigma.mk i '' U, ⟨isClosedMap_sigmaMk _ hUcl.isClosed,
        isOpenMap_sigmaMk _ hUcl.isOpen⟩, (EsakiaHom.sigmaMk (X := X) i).image_isUpperSet hUup,
        ⟨x, hxU, rfl⟩, fun ⟨_, hw, heq⟩ ↦ by cases heq; exact hyU hw⟩
    · exact ⟨Set.range (Sigma.mk i), ⟨isClosed_range_sigmaMk, isOpen_range_sigmaMk⟩,
        (EsakiaHom.sigmaMk (X := X) i).range_isUpperSet, ⟨x, rfl⟩,
        fun ⟨_, heq⟩ ↦ hij (congrArg Sigma.fst heq)⟩

/-- Disjoint sigma union of Esakia spaces is an Esakia space. -/
instance instSigma {ι : Type*} {X : ι → Type*} [∀ i, Preorder (X i)]
    [∀ i, TopologicalSpace (X i)] [∀ i, EsakiaSpace (X i)] : EsakiaSpace (Σ i, X i) where
  isClopen_lowerClosure {s} hs :=
    ⟨isClosed_sigma_iff.mpr fun i ↦ ((EsakiaHom.sigmaMk (X := X) i).preimage_lowerClosure s).symm ▸
        (isClopen_lowerClosure (hs.preimage continuous_sigmaMk)).isClosed,
      isOpen_sigma_iff.mpr fun i ↦ ((EsakiaHom.sigmaMk (X := X) i).preimage_lowerClosure s).symm ▸
        (isClopen_lowerClosure (hs.preimage continuous_sigmaMk)).isOpen⟩

end EsakiaSpace

/-! ### Arbitrary categorical coproducts in `EsakiaCat` -/

section Coproducts

variable {ι : Type u}

/-- Universal property characterizing a categorical coproduct of `X : ι → EsakiaCat.{u}` with
injections `in_ : ∀ i, EsakiaHom (X i) Y` in `EsakiaCat.{u}`. -/
def IsEsakiaCoproduct (X : ι → EsakiaCat.{u}) (Y : EsakiaCat.{u})
    (in_ : ∀ i, EsakiaHom (X i) Y) : Prop :=
  ∀ (Z : EsakiaCat.{u}) (f : ∀ i, EsakiaHom (X i) Z),
    ∃! g : EsakiaHom Y Z, ∀ i, g.comp (in_ i) = f i

lemma isEsakiaCoproduct_def (X : ι → EsakiaCat.{u}) (Y : EsakiaCat.{u})
    (in_ : ∀ i, EsakiaHom (X i) Y) :
    IsEsakiaCoproduct X Y in_ =
      (∀ (Z : EsakiaCat.{u}) (f : ∀ i, EsakiaHom (X i) Z),
        ∃! g : EsakiaHom Y Z, ∀ i, g.comp (in_ i) = f i) := rfl

@[simp, grind =] lemma isEsakiaCoproduct_iff {X : ι → EsakiaCat.{u}} {Y : EsakiaCat.{u}}
    {in_ : ∀ i, EsakiaHom (X i) Y} :
    IsEsakiaCoproduct X Y in_ ↔
      ∀ (Z : EsakiaCat.{u}) (f : ∀ i, EsakiaHom (X i) Z),
        ∃! g : EsakiaHom Y Z, ∀ i, g.comp (in_ i) = f i := Iff.rfl

/-- Sufficient criterion for `IsEsakiaCoproduct`: if the product pullback homomorphism
`ClopenUpperSet Y → ∀ i, ClopenUpperSet (X i)` is bijective, then `(Y, in_)` is a coproduct. -/
theorem isEsakiaCoproduct_of_bijective_pi_comap {X : ι → EsakiaCat.{u}} {Y : EsakiaCat.{u}}
    {in_ : ∀ i, EsakiaHom (X i) Y}
    (hbij : Function.Bijective (HeytingHom.pi fun i ↦ (in_ i).comapHeytingHom)) :
    IsEsakiaCoproduct X Y in_ := by
  intro Z f
  let Φ := HeytingHom.pi fun i ↦ (in_ i).comapHeytingHom
  have hle : ∀ {U₁ U₂ : ClopenUpperSet Y}, Φ U₁ ≤ Φ U₂ ↔ U₁ ≤ U₂ := fun {U₁ U₂} ↦
    ⟨fun h ↦ inf_eq_left.mp (hbij.1 (by rw [map_inf, inf_eq_left.mpr h])),
      fun h ↦ OrderHomClass.mono Φ h⟩
  let isoΦ : ClopenUpperSet Y ≃o ∀ i, ClopenUpperSet (X i) :=
    { toEquiv := Equiv.ofBijective Φ hbij, map_rel_iff' := hle }
  let ψ : HeytingHom (ClopenUpperSet Z) (ClopenUpperSet Y) :=
    (isoΦ.symm : HeytingHom _ _).comp (HeytingHom.pi fun i ↦ (f i).comapHeytingHom)
  refine ⟨(ClopenUpperSet.comapEquiv Y Z).symm ψ, fun i ↦ ?_, fun g hg ↦ ?_⟩
  · apply (ClopenUpperSet.comapEquiv (X i) Z).injective
    simp only [ClopenUpperSet.comapEquiv_apply, EsakiaHom.comapHeytingHom_comp,
      ClopenUpperSet.comapHeytingHom_comapEquiv_symm]
    ext U x
    have happ : isoΦ (ψ U) = HeytingHom.pi (fun j ↦ (f j).comapHeytingHom) U :=
      isoΦ.apply_symm_apply _
    exact SetLike.ext_iff.mp (congrFun happ i) x
  · apply (ClopenUpperSet.comapEquiv Y Z).injective
    rw [ClopenUpperSet.comapEquiv_apply, ClopenUpperSet.comapEquiv_apply,
      ClopenUpperSet.comapHeytingHom_comapEquiv_symm]
    ext U y
    suffices hEq : g.comapHeytingHom U = ψ U from SetLike.ext_iff.mp hEq y
    apply hbij.1; ext i x
    have hgi := congrArg (fun k ↦ k.comapHeytingHom U) (hg i)
    rw [EsakiaHom.comapHeytingHom_comp] at hgi
    have hψi : isoΦ (ψ U) = HeytingHom.pi (fun j ↦ (f j).comapHeytingHom) U :=
      isoΦ.apply_symm_apply _
    exact SetLike.ext_iff.mp (hgi.trans (congrFun hψi i).symm) x

namespace IsEsakiaCoproduct

variable {X : ι → EsakiaCat.{u}} {Y Z Y₁ Y₂ : EsakiaCat.{u}} {in_ : ∀ i, EsakiaHom (X i) Y}
  {in₁ : ∀ i, EsakiaHom (X i) Y₁} {in₂ : ∀ i, EsakiaHom (X i) Y₂}

/-- Universal comparison morphism `Y → Z` out of any categorical coproduct `(Y, in_)`. -/
noncomputable def desc (h : IsEsakiaCoproduct X Y in_) (f : ∀ i, EsakiaHom (X i) Z) :
    EsakiaHom Y Z := (h Z f).choose

@[simp] lemma desc_comp (h : IsEsakiaCoproduct X Y in_) (f : ∀ i, EsakiaHom (X i) Z) (i : ι) :
    (h.desc f).comp (in_ i) = f i := (h Z f).choose_spec.1 i

@[simp] lemma desc_apply_in (h : IsEsakiaCoproduct X Y in_) (f : ∀ i, EsakiaHom (X i) Z) (i : ι)
    (x : X i) : h.desc f (in_ i x) = f i x := DFunLike.congr_fun (h.desc_comp f i) x

lemma desc_unique (h : IsEsakiaCoproduct X Y in_) {f : ∀ i, EsakiaHom (X i) Z}
    {g : EsakiaHom Y Z} (hg : ∀ i, g.comp (in_ i) = f i) : g = h.desc f :=
  (h Z f).choose_spec.2 g hg

/-- Canonical Esakia isomorphism between any two categorical coproducts of the same family. -/
noncomputable def esakiaIso (h₁ : IsEsakiaCoproduct X Y₁ in₁)
    (h₂ : IsEsakiaCoproduct X Y₂ in₂) : Y₁ ≃ₑ Y₂ :=
  (h₁.desc in₂).esakiaIsoOfBijective <| by
    have h₁₂ : (h₂.desc in₁).comp (h₁.desc in₂) = EsakiaHom.id Y₁ :=
      (h₁.desc_unique fun i ↦ by rw [EsakiaHom.comp_assoc, h₁.desc_comp, h₂.desc_comp]).trans
        (h₁.desc_unique fun _ ↦ EsakiaHom.id_comp _).symm
    have h₂₁ : (h₁.desc in₂).comp (h₂.desc in₁) = EsakiaHom.id Y₂ :=
      (h₂.desc_unique fun i ↦ by rw [EsakiaHom.comp_assoc, h₂.desc_comp, h₁.desc_comp]).trans
        (h₂.desc_unique fun _ ↦ EsakiaHom.id_comp _).symm
    exact ⟨fun a b hab ↦ (DFunLike.congr_fun h₁₂ a).symm.trans
        ((congrArg (h₂.desc in₁) hab).trans (DFunLike.congr_fun h₁₂ b)),
      fun y ↦ ⟨h₂.desc in₁ y, DFunLike.congr_fun h₂₁ y⟩⟩

@[simp, grind =] lemma esakiaIso_apply (h₁ : IsEsakiaCoproduct X Y₁ in₁)
    (h₂ : IsEsakiaCoproduct X Y₂ in₂) (y : Y₁) : h₁.esakiaIso h₂ y = h₁.desc in₂ y := rfl

end IsEsakiaCoproduct

namespace EsakiaCat

/-- Canonical categorical coproduct object in `EsakiaCat.{u}`, realized as the prime filter spectrum
of the direct product `∀ i, ClopenUpperSet (X i)`. -/
noncomputable abbrev coprodObj (X : ι → EsakiaCat.{u}) : EsakiaCat.{u} :=
  EsakiaCat.of (HeytingSpectrum (∀ i, ClopenUpperSet (X i)))

lemma coprodObj_def (X : ι → EsakiaCat.{u}) :
    coprodObj X = EsakiaCat.of (HeytingSpectrum (∀ i, ClopenUpperSet (X i))) := rfl

/-- Canonical `i`-th coproduct injection `X i → coprodObj X`. -/
noncomputable def coprodInj (X : ι → EsakiaCat.{u}) (i : ι) : EsakiaHom (X i) (coprodObj X) :=
  (HeytingSpectrum.comap (HeytingHom.eval (fun j ↦ ClopenUpperSet (X j)) i)).comp
    (EsakiaSpace.evalEsakiaHom (X i))

@[simp, grind =] lemma mem_coprodInj_iff {X : ι → EsakiaCat.{u}} {i : ι} {x : X i}
    {U : ∀ j, ClopenUpperSet (X j)} : U ∈ coprodInj X i x ↔ x ∈ U i := Iff.rfl

private lemma coprodInj_comap_eq_symm (X : ι → EsakiaCat.{u})
    (W : ClopenUpperSet (coprodObj X)) :
    HeytingHom.pi (fun i ↦ (coprodInj X i).comapHeytingHom) W =
      (HeytingSpectrum.clopenUpperSetEquiv (∀ i, ClopenUpperSet (X i))).symm W := by
  ext i x; change x ∈ (coprodInj X i).comapHeytingHom W ↔ _
  rw [EsakiaHom.mem_comapHeytingHom_iff]
  conv_lhs =>
    rw [← (HeytingSpectrum.clopenUpperSetEquiv (∀ j, ClopenUpperSet (X j))).apply_symm_apply W]
  rfl

/-- Canonical Heyting order isomorphism `ClopenUpperSet (coprodObj X) ≃o ∀ i, ClopenUpperSet (X i)`
induced by `EsakiaCat.coprodInj`. -/
noncomputable def coprodClopenUpperSetOrderIso (X : ι → EsakiaCat.{u}) :
    ClopenUpperSet (coprodObj X) ≃o ∀ i, ClopenUpperSet (X i) where
  toFun := HeytingHom.pi fun i ↦ (coprodInj X i).comapHeytingHom
  invFun := HeytingSpectrum.clopenUpperSetEquiv (∀ i, ClopenUpperSet (X i))
  left_inv W := by rw [coprodInj_comap_eq_symm, OrderIso.apply_symm_apply]
  right_inv _ := funext fun _ ↦ SetLike.ext fun _ ↦ Iff.rfl
  map_rel_iff' {W₁ W₂} := by
    simp only [Equiv.coe_fn_mk]; rw [coprodInj_comap_eq_symm, coprodInj_comap_eq_symm]
    exact (HeytingSpectrum.clopenUpperSetEquiv (∀ i, ClopenUpperSet (X i))).symm.map_rel_iff'

@[simp, grind =] lemma coprodClopenUpperSetOrderIso_apply (X : ι → EsakiaCat.{u})
    (W : ClopenUpperSet (coprodObj X)) (i : ι) :
    coprodClopenUpperSetOrderIso X W i = (coprodInj X i).comapHeytingHom W := rfl

@[simp, grind =] lemma coprodClopenUpperSetOrderIso_symm_apply (X : ι → EsakiaCat.{u})
    (U : ∀ i, ClopenUpperSet (X i)) :
    (coprodClopenUpperSetOrderIso X).symm U =
      HeytingSpectrum.clopenUpperSetEquiv (∀ i, ClopenUpperSet (X i)) U := rfl

/-- `(coprodObj X, coprodInj X)` is a categorical coproduct of `X` in `EsakiaCat.{u}`. -/
theorem isEsakiaCoproduct_coprodObj (X : ι → EsakiaCat.{u}) :
    IsEsakiaCoproduct X (coprodObj X) (coprodInj X) :=
  isEsakiaCoproduct_of_bijective_pi_comap (coprodClopenUpperSetOrderIso X).bijective

/-- Universal coproduct map `coprodObj X → Z` induced by a family of Esakia morphisms. -/
noncomputable def coprodDesc {X : ι → EsakiaCat.{u}} {Z : EsakiaCat.{u}}
    (f : ∀ i, EsakiaHom (X i) Z) : EsakiaHom (coprodObj X) Z :=
  (isEsakiaCoproduct_coprodObj X).desc f

@[simp, grind =] lemma coprodDesc_comp_coprodInj {X : ι → EsakiaCat.{u}} {Z : EsakiaCat.{u}}
    (f : ∀ i, EsakiaHom (X i) Z) (i : ι) :
    (coprodDesc f).comp (coprodInj X i) = f i := (isEsakiaCoproduct_coprodObj X).desc_comp f i

/-- For a finite index type `ι`, the sigma disjoint union `Σ i, X i` realizes the categorical
coproduct in `EsakiaCat.{u}`. -/
theorem isEsakiaCoproduct_sigma [Finite ι] (X : ι → EsakiaCat.{u}) :
    IsEsakiaCoproduct X (EsakiaCat.of (Σ i, X i))
      (fun i ↦ EsakiaHom.sigmaMk (X := fun j ↦ (X j : Type u)) i) := fun _ f ↦
  ⟨EsakiaHom.sigmaDesc f, fun i ↦ EsakiaHom.sigmaDesc_comp_sigmaMk f i, fun _ hg ↦
    EsakiaHom.ext fun ⟨i, x⟩ ↦ DFunLike.congr_fun (hg i) x⟩

end EsakiaCat

end Coproducts

/-! ### Maximal elements, Stone subspace of maximal elements, and strong rootedness -/

namespace EsakiaSpace

/-- Every point of a compact preordered Priestley (in particular Esakia) space lies below a
maximal element. -/
theorem exists_le_isMax {X : Type*} [Preorder X] [TopologicalSpace X] [CompactSpace X]
    [PriestleySpace X] (x : X) : ∃ m : X, x ≤ m ∧ IsMax m := by
  refine zorn_le_nonempty_Ici₀ x (fun c _ hc y hy ↦ ?_) x le_rfl
  have : Nonempty c := ⟨⟨y, hy⟩⟩
  have hdir : Directed (· ⊇ ·) (fun z : c ↦ Set.Ici z.1) := fun z₁ z₂ ↦ by
    rcases hc.total z₁.2 z₂.2 with h | h
    · exact ⟨z₂, fun _ hw ↦ h.trans hw, subset_rfl⟩
    · exact ⟨z₁, subset_rfl, fun _ hw ↦ h.trans hw⟩
  obtain ⟨ub, hub⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun z : c ↦ Set.Ici z.1) hdir (fun z ↦ ⟨z.1, le_rfl⟩)
    (fun z ↦ (PriestleySpace.isClosed_Ici z.1).isCompact) (fun z ↦ PriestleySpace.isClosed_Ici z.1)
  exact ⟨ub, fun z hz ↦ Set.mem_iInter.mp hub ⟨z, hz⟩⟩

/-- Intersection characterization of maximal points in any Priestley space. -/
theorem setOf_isMax_eq_iInter {X : Type*} [Preorder X] [TopologicalSpace X] [PriestleySpace X] :
    {x : X | IsMax x} =
      ⋂ (U : ClopenUpperSet X), (U : Set X) ∪ (lowerClosure (U : Set X) : Set X)ᶜ := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, SetLike.mem_coe, Set.mem_compl_iff,
    mem_lowerClosure]
  refine ⟨fun hx U ↦ ?_, fun h y hxy ↦ ?_⟩
  · by_cases hxU : x ∈ U
    · exact Or.inl hxU
    · exact Or.inr fun ⟨y, hyU, hxy⟩ ↦ hxU (U.upper (hx hxy) hyU)
  · by_contra hnot
    obtain ⟨s, hscl, hsup, hy, hx⟩ := exists_isClopen_upper_of_not_le hnot
    exact (h (ClopenUpperSet.ofIsClopen s hscl hsup)).elim hx fun hlow ↦ hlow ⟨y, hy, hxy⟩

/-- Heyting-algebraic intersection characterization: `{x | IsMax x} = ⋂ U, U ⊔ Uᶜ`. -/
theorem setOf_isMax_eq_iInter_sup_compl {X : Type*} [Preorder X] [TopologicalSpace X]
    [EsakiaSpace X] :
    {x : X | IsMax x} = ⋂ (U : ClopenUpperSet X), ((U ⊔ Uᶜ : ClopenUpperSet X) : Set X) := by
  rw [setOf_isMax_eq_iInter]; congr 1; funext U; ext x
  change x ∈ (U : Set X) ∨ x ∈ (lowerClosure (U : Set X) : Set X)ᶜ ↔
    x ∈ (U : Set X) ∨ x ∈ ((Uᶜ : ClopenUpperSet X) : Set X)
  rw [ClopenUpperSet.coe_compl]

/-- In any Esakia space, the set of maximal elements is closed. -/
theorem isClosed_setOf_isMax {X : Type*} [Preorder X] [TopologicalSpace X] [EsakiaSpace X] :
    IsClosed {x : X | IsMax x} := by
  rw [setOf_isMax_eq_iInter]
  exact isClosed_iInter fun U ↦
    U.isClopen.isClosed.union (isClopen_lowerClosure U.isClopen).compl.isClosed

/-- In any preorder, the set of maximal elements is upward closed. -/
theorem isUpperSet_setOf_isMax {X : Type*} [Preorder X] : IsUpperSet {x : X | IsMax x} :=
  fun _ _ hxy hx _ hyz ↦ (hx (hxy.trans hyz)).trans hxy

@[simp, grind =] lemma max_le_iff_eq {X : Type*} [PartialOrder X] {x y : {z : X // IsMax z}} :
    x ≤ y ↔ x = y := ⟨fun h ↦ Subtype.ext (le_antisymm h (x.2 h)), fun h ↦ h ▸ le_rfl⟩

/-- The subspace of maximal elements of a compact Esakia space is compact (hence a Stone space:
compact, Hausdorff, and totally disconnected). -/
instance instCompactSpaceMax {X : Type*} [Preorder X] [TopologicalSpace X] [CompactSpace X]
    [EsakiaSpace X] : CompactSpace {x : X // IsMax x} :=
  isCompact_iff_compactSpace.mp isClosed_setOf_isMax.isCompact

/-- Bundled Esakia space instance on the maximal-element subspace of a compact partially ordered
Esakia space (which is automatically compact, Hausdorff, and totally disconnected). -/
instance esakiaSpace_max {X : Type*} [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [EsakiaSpace X] : EsakiaSpace {x : X // IsMax x} :=
  ofIsClosedUpper isClosed_setOf_isMax isUpperSet_setOf_isMax

/-- An ordered topological space `X` is *strongly rooted* if it has a least element `r` whose
singleton `{r}` is open. -/
def IsStronglyRooted (X : Type*) [PartialOrder X] [TopologicalSpace X] : Prop :=
  ∃ r : X, (∀ x : X, r ≤ x) ∧ IsOpen ({r} : Set X)

lemma isStronglyRooted_def (X : Type*) [PartialOrder X] [TopologicalSpace X] :
    IsStronglyRooted X = ∃ r : X, (∀ x : X, r ≤ x) ∧ IsOpen ({r} : Set X) := rfl

@[simp, grind =] lemma isStronglyRooted_iff {X : Type*} [PartialOrder X] [TopologicalSpace X] :
    IsStronglyRooted X ↔ ∃ r : X, (∀ x : X, r ≤ x) ∧ IsOpen ({r} : Set X) := Iff.rfl

/-- Least elements in a partially ordered space are unique. -/
theorem IsStronglyRooted.root_unique {X : Type*} [PartialOrder X] {r₁ r₂ : X}
    (h₁ : ∀ x : X, r₁ ≤ x) (h₂ : ∀ x : X, r₂ ≤ x) : r₁ = r₂ := le_antisymm (h₁ r₂) (h₂ r₁)

/-- On any discrete partially ordered space, strong rootedness reduces to having a least element. -/
theorem isStronglyRooted_iff_exists_bot_of_discreteTopology (X : Type*) [PartialOrder X]
    [TopologicalSpace X] [DiscreteTopology X] :
    IsStronglyRooted X ↔ ∃ r : X, ∀ x : X, r ≤ x :=
  ⟨fun ⟨r, hr, _⟩ ↦ ⟨r, hr⟩, fun ⟨r, hr⟩ ↦ ⟨r, hr, isOpen_discrete _⟩⟩

private lemma isStronglyRooted_of_esakiaIso {A B : Type*} [PartialOrder A] [TopologicalSpace A]
    [PartialOrder B] [TopologicalSpace B] (f : A ≃ₑ B) (hA : IsStronglyRooted A) :
    IsStronglyRooted B := by
  obtain ⟨r, hr, hopen⟩ := hA
  refine ⟨f r, fun b ↦ ?_, ?_⟩
  · have : f r ≤ f (f.symm b) := f.map_le_map_iff.mpr (hr (f.symm b))
    rwa [f.apply_symm_apply] at this
  · have hpre : f.toHomeomorph.symm ⁻¹' ({r} : Set A) = {f r} := by
      ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff, EsakiaIso.toHomeomorph_symm_apply]
      exact ⟨fun h ↦ by rw [← h, f.apply_symm_apply], fun h ↦ by rw [h, f.symm_apply_apply]⟩
    exact hpre ▸ hopen.preimage f.toHomeomorph.symm.continuous

/-- Strong rootedness is invariant under Esakia isomorphisms. -/
theorem isStronglyRooted_congr {X Y : Type*} [PartialOrder X] [TopologicalSpace X]
    [PartialOrder Y] [TopologicalSpace Y] (e : X ≃ₑ Y) :
    IsStronglyRooted X ↔ IsStronglyRooted Y :=
  ⟨isStronglyRooted_of_esakiaIso e, isStronglyRooted_of_esakiaIso e.symm⟩

/-- Duality between strong rootedness and subdirect irreducibility: a partially ordered Esakia space
`X` is strongly rooted if and only if `ClopenUpperSet X` is subdirectly irreducible. -/
theorem isStronglyRooted_iff_isSubdirectlyIrreducible (X : Type*) [PartialOrder X]
    [TopologicalSpace X] [EsakiaSpace X] :
    IsStronglyRooted X ↔ HeytingAlgebra.IsSubdirectlyIrreducible (ClopenUpperSet X) := by
  rw [isStronglyRooted_iff, HeytingAlgebra.isSubdirectlyIrreducible_iff]
  refine ⟨fun ⟨r, hr_le, hr_open⟩ ↦ ?_, fun ⟨S, hS_lt, hS_max⟩ ↦ ?_⟩
  · have hcl : IsClopen ({r} : Set X) := ⟨isClosed_singleton, hr_open⟩
    have hup : IsUpperSet ({r}ᶜ : Set X) := fun a _ hab ha hb ↦
      ha (le_antisymm (hb ▸ hab) (hr_le a))
    let S : ClopenUpperSet X := ClopenUpperSet.ofIsClopen ({r}ᶜ) hcl.compl hup
    exact ⟨S, ⟨lt_of_le_of_ne le_top fun htop ↦ (by rw [htop]; trivial : r ∈ S) rfl,
      fun U hUlt _ hxU hxr ↦ hUlt.ne (SetLike.ext fun y ↦
        ⟨fun _ ↦ trivial, fun _ ↦ U.upper (hr_le y) (hxr ▸ hxU)⟩)⟩⟩
  · have hex : ∃ r : X, r ∉ S := by
      by_contra hall; push Not at hall
      exact hS_lt.ne (SetLike.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ hall x⟩)
    obtain ⟨r, hrS⟩ := hex
    have hr_le : ∀ x : X, r ≤ x := fun x ↦ by
      by_contra hnot
      obtain ⟨s, hscl, hsup, hr, hx⟩ := exists_isClopen_upper_of_not_le hnot
      let U : ClopenUpperSet X := ClopenUpperSet.ofIsClopen s hscl hsup
      exact hrS (hS_max U (lt_of_le_of_ne le_top fun htop ↦
        hx (show x ∈ U by rw [htop]; trivial)) hr)
    have hSc : ({r} : Set X) = (S : Set X)ᶜ := by
      ext x; simp only [Set.mem_singleton_iff, Set.mem_compl_iff, SetLike.mem_coe]
      refine ⟨fun h ↦ h ▸ hrS, fun hxS ↦ ?_⟩
      by_contra hne
      obtain ⟨s, hscl, hsup, hx, hr⟩ := exists_isClopen_upper_of_not_le
        (fun hxr ↦ hne (le_antisymm hxr (hr_le x)))
      let V : ClopenUpperSet X := ClopenUpperSet.ofIsClopen s hscl hsup
      exact hxS (hS_max V (lt_of_le_of_ne le_top fun htop ↦
        hr (show r ∈ V by rw [htop]; trivial)) hx)
    exact ⟨r, hr_le, hSc ▸ S.isClopen.compl.isOpen⟩

/-- Algebraic form of strong-rootedness duality: a Heyting algebra `H` is subdirectly irreducible if
and only if its prime filter spectrum `HeytingSpectrum H` is strongly rooted. -/
theorem _root_.HeytingAlgebra.isSubdirectlyIrreducible_iff_isStronglyRooted_spectrum (H : Type*)
    [HeytingAlgebra H] :
    HeytingAlgebra.IsSubdirectlyIrreducible H ↔ IsStronglyRooted (HeytingSpectrum H) := by
  rw [isStronglyRooted_iff_isSubdirectlyIrreducible]
  let e := HeytingSpectrum.clopenUpperSetEquiv H
  simp only [HeytingAlgebra.isSubdirectlyIrreducible_iff, HeytingAlgebra.isOpremum_iff]
  refine ⟨fun ⟨s, hs_lt, hs_max⟩ ↦ ⟨e s, by simpa only [map_top] using e.strictMono hs_lt,
      fun U hU ↦ by
        have hlt : e.symm U < ⊤ := by simpa only [map_top] using e.symm.strictMono hU
        simpa only [OrderIso.apply_symm_apply] using e.monotone (hs_max (e.symm U) hlt)⟩,
    fun ⟨S, hS_lt, hS_max⟩ ↦ ⟨e.symm S, by simpa only [map_top] using e.symm.strictMono hS_lt,
      fun x hx ↦ by
        have hlt : e x < ⊤ := by simpa only [map_top] using e.strictMono hx
        simpa only [OrderIso.symm_apply_apply] using e.symm.monotone (hS_max (e x) hlt)⟩⟩

/-! ### Nontrivial witnesses and sharpness counterexamples -/

/-- Positive witness: discrete `Fin 2` is a nontrivial compact Esakia space that is strongly
rooted (with least element `0`). -/
theorem isStronglyRooted_finTwo : IsStronglyRooted (Fin 2) :=
  ⟨0, fun x ↦ Fin.zero_le x, isOpen_discrete _⟩

/-- Negative witness: discrete `Bool ⊕ Bool` is a nontrivial compact Esakia space that is not
strongly rooted (it has no least element). -/
theorem not_isStronglyRooted_bool_sum_bool : ¬ IsStronglyRooted (Bool ⊕ Bool) := by
  rintro ⟨r, hr, -⟩
  cases r with
  | inl _ => exact Sum.not_inl_le_inr (hr (Sum.inr false))
  | inr _ => exact Sum.not_inr_le_inl (hr (Sum.inl false))

/-- Sharpness witness: `HeytingSpectrum (WithTop ℕ)` is a nontrivial compact partially ordered
Esakia space that possesses a least element `r`, yet is NOT strongly rooted (`{r}` is not open). -/
theorem exists_nontrivial_rooted_not_isStronglyRooted :
    ∃ (X : Type) (_ : PartialOrder X) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : EsakiaSpace X) (_ : Nontrivial X),
      (∃ r : X, ∀ x : X, r ≤ x) ∧ ¬ IsStronglyRooted X := by
  let r₀ : Order.PFilter (WithTop ℕ) := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {(⊤ : WithTop ℕ)}) ⟨⊤, rfl⟩
      (fun _ hx _ hy ↦ ⟨⊤, rfl, le_of_eq (Set.mem_singleton_iff.mp hx).symm,
        le_of_eq (Set.mem_singleton_iff.mp hy).symm⟩)
      (fun {_ _} hxy hx ↦ Set.mem_singleton_iff.mpr
        (top_unique ((Set.mem_singleton_iff.mp hx) ▸ hxy)))
  have hr₀_prime : r₀.IsPrime := by
    rw [Order.PFilter.isPrime_iff]
    refine ⟨fun _ _ hxy hy hx ↦ hy (Set.mem_singleton_iff.mpr
        (top_unique ((Set.mem_singleton_iff.mp hx) ▸ hxy))),
      ⟨(0 : ℕ), WithTop.coe_ne_top⟩, fun x hx y hy ↦ ⟨x ⊔ y, fun hsup ↦ (max_choice x y).elim
        (fun h ↦ hx (Set.mem_singleton_iff.mpr (h.symm.trans (Set.mem_singleton_iff.mp hsup))))
        (fun h ↦ hy (Set.mem_singleton_iff.mpr (h.symm.trans (Set.mem_singleton_iff.mp hsup)))),
        le_sup_left, le_sup_right⟩⟩
  let r : HeytingSpectrum (WithTop ℕ) := ⟨r₀, hr₀_prime⟩
  obtain ⟨P₀, hP₀, h1P, -⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le
    (WithTop.coe_le_coe.not.mpr (show ¬ (1 : ℕ) ≤ 0 by decide))
  have hnt : Nontrivial (HeytingSpectrum (WithTop ℕ)) :=
    ⟨⟨r, ⟨P₀, hP₀⟩, fun heq ↦ WithTop.coe_ne_top
      (Set.mem_singleton_iff.mp (show ((1 : ℕ) : WithTop ℕ) ∈ r from heq ▸ h1P))⟩⟩
  refine ⟨HeytingSpectrum (WithTop ℕ), inferInstance, inferInstance, inferInstance, inferInstance,
    hnt, ⟨r, fun Q a ha ↦ (Set.mem_singleton_iff.mp ha) ▸ Q.top_mem⟩, fun hsr ↦ ?_⟩
  obtain ⟨s, hs_lt, hs_max⟩ :=
    (HeytingAlgebra.isSubdirectlyIrreducible_iff_isStronglyRooted_spectrum (WithTop ℕ)).mpr hsr
  cases s with
  | top => exact hs_lt.ne rfl
  | coe n =>
    exact Nat.not_succ_le_self n
      (WithTop.coe_le_coe.mp (hs_max ((n + 1 : ℕ) : WithTop ℕ) (WithTop.coe_lt_top (n + 1))))

/-- Nontrivial maximal-element witness on `Fin 3`: the maximal subspace is `{2}`, nonempty and
strictly smaller than `Set.univ`. -/
theorem setOf_isMax_finThree : {x : Fin 3 | IsMax x} = {2} := by
  ext x; exact isMax_iff_eq_top

end EsakiaSpace
