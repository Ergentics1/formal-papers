module

public import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Hartogs
public import TauCeti.AlgebraicGeometry.CartierDivisor.ClassGroup
public import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Basic
public import TauCeti.AlgebraicGeometry.CartierDivisor.Factorial
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Cartier.Inverse

/-!
# Weil–Cartier Comparison on Normal and Locally Factorial Schemes

On a Noetherian normal integral scheme $X$, Cartier divisors agree with locally principal Weil
divisors with matching associated sheaves $\mathcal{O}_X(D) \cong \mathcal{O}_X(D_{\mathrm{Weil}})$
and effectivity, yielding injections $\mathrm{Pic}(X) \simeq \mathrm{CaCl}(X) \hookrightarrow
\mathrm{Cl}(X)$. On locally factorial schemes—and in particular on regular schemes of codimension at
most two—every Weil divisor is locally principal, upgrading these maps to isomorphisms
$\mathrm{CaDiv}(X) \simeq \mathrm{Div}(X)$ and $\mathrm{Cl}(X) \simeq \mathrm{CaCl}(X) \simeq
\mathrm{Pic}(X)$.

## Main declarations

- `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.sections_eq_toWeilDivisor_of_isNormalScheme`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.sheafIsoToWeilDivisorOfIsNormalScheme`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_of_isNormalScheme`.
- `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.cartierDivisorOfIsNormalScheme_toWeilDivisor`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.locallyPrincipalEquivCartierDivisor`.
- `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.classGroupToWeilClassGroupHom`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.lineBundleClassToWeilClassGroupHom`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.range_toWeilDivisorHom`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.classGroupToWeilClassGroupHom_injective`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.lineBundleClassToWeilClassGroupHom_injective`.
- `TauCeti.AlgebraicGeometry.isNormalScheme_of_uniqueFactorizationMonoid_stalk`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.isLocallyPrincipal_ofPoint_of_locallyFactorial`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.isLocallyPrincipal_of_locallyFactorial`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.locallyPrincipalSubgroup_eq_top_of_locallyFactorial`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.equivWeilDivisorOfLocallyFactorial`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.isEffective_iff_equivWeilOfLocallyFactorial`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.weilClassGroupEquivOfLocallyFactorial`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.weilClassGroupEquivLineBundleClass`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.equivWeilDivisorOfIsRegular`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.weilClassGroupEquivLineBundleClassOfIsRegular`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite Order TopologicalSpace

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace Scheme.CartierDivisor

section NormalComparison

variable {X : Scheme.{u}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] [IsNormalScheme X]

private lemma sections_subset_toWeilDivisor_of_isNormalScheme
    (D : CartierDivisor X) (U : X.Opens) :
    D.sections U ≤ SchemeWeilDivisor.sections D.toWeilDivisor U := by
  intro s hs
  refine SchemeWeilDivisor.mem_sections.mpr fun y hy ↦ ?_
  have : Nonempty U := ⟨⟨y, hy⟩⟩
  by_cases hq : rationalFunctionsEquiv U s = 0
  · exact Or.inl hq
  right
  obtain ⟨f, hf⟩ := D.exists_isLocalEquationAt (y : X)
  obtain ⟨V, hyV, hV⟩ := isLocalEquationAt_iff.mp hf
  have : Nonempty V := ⟨⟨y, hyV⟩⟩
  let W : X.Opens := U ⊓ V
  have : Nonempty W := ⟨⟨y, hy, hyV⟩⟩
  obtain ⟨a, ha⟩ := (mem_sections_iff_of_rationalUnitClass_eq (W := W) inf_le_right hV).mp
    (sections_map (homOfLE inf_le_left) hs)
  rw [rationalFunctionsEquiv_map (homOfLE inf_le_left) s] at ha
  have hreg : 0 ≤ X.ord ((f : X.functionField) * rationalFunctionsEquiv U s) y :=
    ha ▸ ord_germToFunctionField_nonneg a ⟨hy, hyV⟩
  rw [X.ord_mul (Units.ne_zero f) hq, ← coeff_toWeilDivisor_eq_ord D y hyV f hV] at hreg
  omega

private lemma toWeilDivisor_sections_subset_of_isNormalScheme
    (D : CartierDivisor X) (U : X.Opens) :
    SchemeWeilDivisor.sections D.toWeilDivisor U ≤ D.sections U := by
  intro s hs
  refine mem_sections_iff_exists.mpr fun x hx ↦ ?_
  obtain ⟨f, hf⟩ := D.exists_isLocalEquationAt x
  obtain ⟨V, hxV, hV⟩ := isLocalEquationAt_iff.mp hf
  let W : X.Opens := U ⊓ V
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have : Nonempty W := ⟨⟨x, hx, hxV⟩⟩
  have hord : ∀ y : CodimensionOnePoint X, (y : X) ∈ W →
      0 ≤ X.ord ((f : X.functionField) * rationalFunctionsEquiv U s) y := fun y hyW ↦ by
    have : Nonempty V := ⟨⟨y, hyW.2⟩⟩
    by_cases hq : rationalFunctionsEquiv U s = 0
    · simp [hq]
    have hbound := (SchemeWeilDivisor.mem_sections.mp hs y hyW.1).resolve_left hq
    rw [coeff_toWeilDivisor_eq_ord D y hyW.2 f hV] at hbound
    rw [X.ord_mul (Units.ne_zero f) hq]
    omega
  obtain ⟨a, ha⟩ :=
    exists_germToFunctionField_eq_of_ord_nonneg_of_isNormalScheme_hartogs (U := W) hord
  have hxW : x ∈ W := ⟨hx, hxV⟩
  exact ⟨f, hf, ⟨X.presheaf.germ W x hxW a,
    (X.algebraMap_germ_eq_germToFunctionField hxW a).trans ha⟩⟩

/-- **Equality of Cartier and Weil sections on normal schemes.** -/
theorem sections_eq_toWeilDivisor_of_isNormalScheme (D : CartierDivisor X) (U : X.Opens) :
    D.sections U = SchemeWeilDivisor.sections D.toWeilDivisor U :=
  le_antisymm (sections_subset_toWeilDivisor_of_isNormalScheme D U)
    (toWeilDivisor_sections_subset_of_isNormalScheme D U)

/-- **Sheaf comparison on normal schemes:**
$\mathcal{O}_X(D) \cong \mathcal{O}_X(D_{\mathrm{Weil}})$. -/
def sheafIsoToWeilDivisorOfIsNormalScheme (D : CartierDivisor X) :
    D.sheaf ≅ SchemeWeilDivisor.sheaf D.toWeilDivisor :=
  let φ := SchemeWeilDivisor.sheafι D.toWeilDivisor
  have hφ : ∀ (U : X.Opens) (s : Γ(SchemeWeilDivisor.sheaf D.toWeilDivisor, U)),
      _root_.AlgebraicGeometry.Scheme.Modules.Hom.app φ U s ∈ D.sections U := fun U s ↦
    (sections_eq_toWeilDivisor_of_isNormalScheme D U).symm ▸
      SchemeWeilDivisor.sheafι_app_mem D.toWeilDivisor U s
  have : IsIso (D.sheafLift φ hφ) :=
    D.isIso_sheafLift φ hφ
      (SchemeWeilDivisor.sheafι_app_injective D.toWeilDivisor)
      (fun U s hs ↦ ⟨SchemeWeilDivisor.sectionMk s
        (sections_eq_toWeilDivisor_of_isNormalScheme D U ▸ hs),
          SchemeWeilDivisor.sheafι_app_sectionMk s _⟩)
  (asIso (D.sheafLift φ hφ)).symm

/-- Compatibility of the inverse of `sheafIsoToWeilDivisorOfIsNormalScheme` with the inclusions
into $\mathcal{K}_X$. -/
@[reassoc (attr := simp)]
lemma sheafIsoToWeilDivisorOfIsNormalScheme_inv_ι (D : CartierDivisor X) :
    D.sheafIsoToWeilDivisorOfIsNormalScheme.inv ≫ D.sheafι =
      SchemeWeilDivisor.sheafι D.toWeilDivisor := by
  simp [sheafIsoToWeilDivisorOfIsNormalScheme, sheafLift_ι]

/-- Compatibility of the forward morphism of `sheafIsoToWeilDivisorOfIsNormalScheme` with the
inclusions into $\mathcal{K}_X$. -/
@[reassoc (attr := simp)]
lemma sheafIsoToWeilDivisorOfIsNormalScheme_hom_ι (D : CartierDivisor X) :
    D.sheafIsoToWeilDivisorOfIsNormalScheme.hom ≫ SchemeWeilDivisor.sheafι D.toWeilDivisor =
      D.sheafι := by
  rw [← sheafIsoToWeilDivisorOfIsNormalScheme_inv_ι, ← Category.assoc, Iso.hom_inv_id,
    Category.id_comp]

/-- **Effectivity comparison on normal schemes:** $D$ is effective iff $0 \le D_{\mathrm{Weil}}$. -/
@[simp, grind =]
theorem isEffective_iff_toWeilDivisor_of_isNormalScheme (D : CartierDivisor X) :
    D.IsEffective ↔ 0 ≤ D.toWeilDivisor := by
  rw [isEffective_iff_one_mem_sections, SchemeWeilDivisor.nonneg_iff_one_mem_sections,
    sections_eq_toWeilDivisor_of_isNormalScheme]

end NormalComparison

end Scheme.CartierDivisor

namespace SchemeWeilDivisor

section NormalEquivLocallyPrincipal

variable {X : Scheme.{u}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] [IsNormalScheme X]

/-- Gluing a principal Weil divisor $\mathrm{div}(g)$ on a normal scheme yields the principal
Cartier divisor of $g$. -/
@[simp, grind =]
lemma cartierDivisorOfIsNormalScheme_principalDivisor (g : Additive X.functionFieldˣ) :
    (isLocallyPrincipal_principalDivisor (X := X) g).cartierDivisorOfIsNormalScheme =
      Scheme.principalCartierDivisorAddHom X g := by
  refine (IsLocallyPrincipal.eq_cartierDivisorOfIsNormalScheme _ fun x ↦ ?_).symm
  refine ⟨⊤, ⟨⟨x, trivial⟩⟩, g, trivial, fun y _ ↦ ?_,
    Scheme.principalCartierDivisorAddHom_restrict X g ⊤⟩
  rw [WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord]

/-- Taking local orders of the glued Cartier divisor recovers the locally principal Weil divisor. -/
@[simp, grind =]
theorem toWeilDivisor_cartierDivisorOfIsNormalScheme {D : SchemeWeilDivisor X}
    (hD : IsLocallyPrincipal D) :
    hD.cartierDivisorOfIsNormalScheme.toWeilDivisor = D := by
  refine WeilDivisor.ext fun x ↦ ?_
  obtain ⟨U, hxU, g, hg⟩ := isLocallyPrincipal_iff.mp hD x
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  rw [Scheme.CartierDivisor.coeff_toWeilDivisor,
    Scheme.CartierDivisor.orderAt_eq_of_restrict_eq_rationalUnitClass _ x U hxU g
      (hD.cartierDivisorOfIsNormalScheme_restrict U g hg),
    hg x hxU]

/-- Gluing the local equations of $D_{\mathrm{Weil}}$ on a normal scheme recovers $D$. -/
@[simp, grind =]
theorem cartierDivisorOfIsNormalScheme_toWeilDivisor (D : Scheme.CartierDivisor X) :
    (Scheme.CartierDivisor.isLocallyPrincipal_toWeilDivisor D).cartierDivisorOfIsNormalScheme =
      D := by
  refine (IsLocallyPrincipal.eq_cartierDivisorOfIsNormalScheme
    (Scheme.CartierDivisor.isLocallyPrincipal_toWeilDivisor D) fun x ↦ ?_).symm
  obtain ⟨U, _, hxU, f, hf⟩ := Scheme.exists_local_equation X D x (by simp)
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  let g := Scheme.rationalUnitSectionsEquiv X U f
  have hDg : D |_ U = Scheme.rationalUnitClass X U g := by
    rw [Scheme.rationalUnitClass_apply]; simpa only [g, AddEquiv.symm_apply_apply] using hf.symm
  refine ⟨U, inferInstance, g, hxU, fun y hy ↦ ?_, hDg⟩
  rw [Scheme.CartierDivisor.coeff_toWeilDivisor,
    Scheme.CartierDivisor.orderAt_eq_of_restrict_eq_rationalUnitClass D y U hy g hDg]

/-- **Equivalence between locally principal Weil divisors and Cartier divisors** on normal
schemes. -/
def locallyPrincipalEquivCartierDivisor :
    locallyPrincipalSubgroup X ≃+ Scheme.CartierDivisor X where
  toFun := locallyPrincipalToCartierDivisorHom
  invFun D := ⟨D.toWeilDivisor,
    mem_locallyPrincipalSubgroup.mpr (Scheme.CartierDivisor.isLocallyPrincipal_toWeilDivisor D)⟩
  left_inv D := Subtype.ext <|
    toWeilDivisor_cartierDivisorOfIsNormalScheme (mem_locallyPrincipalSubgroup.mp D.2)
  right_inv := cartierDivisorOfIsNormalScheme_toWeilDivisor
  map_add' := map_add locallyPrincipalToCartierDivisorHom

/-- Definitional unfolding of `locallyPrincipalEquivCartierDivisor`. -/
theorem locallyPrincipalEquivCartierDivisor_def (D : locallyPrincipalSubgroup X) :
    locallyPrincipalEquivCartierDivisor D = locallyPrincipalToCartierDivisorHom D := rfl

/-- Evaluation of `locallyPrincipalEquivCartierDivisor` via `cartierDivisorOfIsNormalScheme`. -/
@[simp, grind =]
lemma locallyPrincipalEquivCartierDivisor_apply (D : locallyPrincipalSubgroup X) :
    locallyPrincipalEquivCartierDivisor D =
      (mem_locallyPrincipalSubgroup.mp D.2).cartierDivisorOfIsNormalScheme := rfl

/-- The underlying Weil divisor of `(locallyPrincipalEquivCartierDivisor).symm D` is
`D.toWeilDivisor`. -/
@[simp, grind =]
lemma coe_locallyPrincipalEquivCartierDivisor_symm_apply (D : Scheme.CartierDivisor X) :
    ((locallyPrincipalEquivCartierDivisor (X := X)).symm D : SchemeWeilDivisor X) =
      D.toWeilDivisor := rfl

end NormalEquivLocallyPrincipal

end SchemeWeilDivisor

namespace Scheme.CartierDivisor

section ClassGroupHom

variable {Y : Scheme.{u}} [IsIntegral Y] [AlgebraicGeometry.IsNoetherian Y]

/-- Natural homomorphism $\mathrm{CaCl}(Y) \to \mathrm{Cl}(Y)$ on a Noetherian integral scheme. -/
def classGroupToWeilClassGroupHom :
    ClassGroup Y →+ (WeilDivisor.OrderSystem.ofScheme Y).ClassGroup :=
  ClassGroup.lift
    ((WeilDivisor.OrderSystem.ofScheme Y).divisorClass.comp (toWeilDivisorHom (X := Y)))
    fun f ↦ by
      simp only [AddMonoidHom.comp_apply, toWeilDivisorHom_apply]
      rw [show f = Additive.toMul (Additive.ofMul f) from rfl,
        toWeilDivisor_principalCartierDivisor,
        WeilDivisor.OrderSystem.divisorClass_principalDivisor]

/-- Evaluation of `classGroupToWeilClassGroupHom` on the class of a Cartier divisor `D`. -/
@[simp, grind =]
lemma classGroupToWeilClassGroupHom_divisorClass (D : CartierDivisor Y) :
    classGroupToWeilClassGroupHom (divisorClass D) =
      (WeilDivisor.OrderSystem.ofScheme Y).divisorClass D.toWeilDivisor :=
  (ClassGroup.lift_divisorClass _ _ D).trans
    (congrArg (WeilDivisor.OrderSystem.ofScheme Y).divisorClass (toWeilDivisorHom_apply D))

/-- Natural homomorphism $\mathrm{Pic}(Y) \to \mathrm{Cl}(Y)$ on a Noetherian integral scheme. -/
def lineBundleClassToWeilClassGroupHom :
    Additive (LineBundleClass Y) →+ (WeilDivisor.OrderSystem.ofScheme Y).ClassGroup :=
  classGroupToWeilClassGroupHom.comp (classGroupAddEquivLineBundleClass Y).symm.toAddMonoidHom

/-- Definitional unfolding of `lineBundleClassToWeilClassGroupHom`. -/
theorem lineBundleClassToWeilClassGroupHom_def (L : Additive (LineBundleClass Y)) :
    lineBundleClassToWeilClassGroupHom L =
      classGroupToWeilClassGroupHom ((classGroupAddEquivLineBundleClass Y).symm L) := rfl

/-- Evaluation of `lineBundleClassToWeilClassGroupHom` on the line bundle class of a Cartier
divisor `D`. -/
@[simp, grind =]
lemma lineBundleClassToWeilClassGroupHom_toLineBundleClass (D : CartierDivisor Y) :
    lineBundleClassToWeilClassGroupHom (Additive.ofMul D.toLineBundleClass) =
      (WeilDivisor.OrderSystem.ofScheme Y).divisorClass D.toWeilDivisor := by
  rw [lineBundleClassToWeilClassGroupHom_def,
    classGroupAddEquivLineBundleClass_symm_toLineBundleClass,
    classGroupToWeilClassGroupHom_divisorClass]

end ClassGroupHom

section NormalInjectivity

variable {X : Scheme.{u}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] [IsNormalScheme X]

/-- Range of `toWeilDivisorHom` on a Noetherian normal integral scheme. -/
theorem range_toWeilDivisorHom :
    (toWeilDivisorHom (X := X)).range = SchemeWeilDivisor.locallyPrincipalSubgroup X := by
  ext D
  rw [AddMonoidHom.mem_range, SchemeWeilDivisor.mem_locallyPrincipalSubgroup]
  refine ⟨fun ⟨E, hE⟩ ↦ ?_, fun hD ↦ ⟨hD.cartierDivisorOfIsNormalScheme, ?_⟩⟩
  · rw [← hE, toWeilDivisorHom_apply]; exact isLocallyPrincipal_toWeilDivisor E
  · rw [toWeilDivisorHom_apply]
    exact SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hD

/-- On a normal scheme, $D_{\mathrm{Weil}}$ is principal iff $D$ is principal. -/
theorem toWeilDivisor_mem_principalSubgroup_iff (D : CartierDivisor X) :
    D.toWeilDivisor ∈ (WeilDivisor.OrderSystem.ofScheme X).principalSubgroup ↔
      D ∈ principalSubgroup X := by
  rw [WeilDivisor.OrderSystem.mem_principalSubgroup, mem_principalSubgroup]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨Additive.toMul g, toWeilDivisorHom_injective ?_⟩,
    fun ⟨f, hf⟩ ↦ ⟨Additive.ofMul f, by
      rw [← hf, ← toWeilDivisor_principalCartierDivisor (Additive.ofMul f)]; rfl⟩⟩
  rw [toWeilDivisorHom_apply, toWeilDivisorHom_apply, toWeilDivisor_principalCartierDivisor, hg]

/-- **Injectivity of $\mathrm{CaCl}(X) \hookrightarrow \mathrm{Cl}(X)$ on normal schemes.** -/
theorem classGroupToWeilClassGroupHom_injective :
    Function.Injective (classGroupToWeilClassGroupHom (Y := X)) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨D, rfl⟩ := divisorClass_surjective c
  rw [classGroupToWeilClassGroupHom_divisorClass,
    WeilDivisor.OrderSystem.divisorClass_eq_zero_iff,
    toWeilDivisor_mem_principalSubgroup_iff] at hc
  exact divisorClass_eq_zero_iff.mpr (mem_principalSubgroup.mp hc)

/-- **Injectivity of $\mathrm{Pic}(X) \hookrightarrow \mathrm{Cl}(X)$ on normal schemes.** -/
theorem lineBundleClassToWeilClassGroupHom_injective :
    Function.Injective (lineBundleClassToWeilClassGroupHom (Y := X)) :=
  classGroupToWeilClassGroupHom_injective.comp
    (classGroupAddEquivLineBundleClass X).symm.injective

end NormalInjectivity

end Scheme.CartierDivisor

section LocallyFactorial

/-- A scheme whose stalks are domains and unique factorization monoids is normal. -/
theorem isNormalScheme_of_uniqueFactorizationMonoid_stalk {X : Scheme.{u}}
    [∀ x : X, IsDomain (X.presheaf.stalk x)]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] :
    IsNormalScheme X :=
  isNormalScheme_iff_forall_stalk.mpr fun _ ↦
    ⟨inferInstance, UniqueFactorizationMonoid.instIsIntegrallyClosed⟩

namespace SchemeWeilDivisor

section LocallyNoetherianFactorial

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

open _root_.AlgebraicGeometry.Scheme.IdealSheafData

/-- On a locally factorial scheme, every prime Weil divisor `[η]` is locally principal. -/
theorem isLocallyPrincipal_ofPoint_of_locallyFactorial (η : CodimensionOnePoint X) :
    IsLocallyPrincipal (WeilDivisor.ofPoint η) := by
  have hEC := isEffectiveCartier_vanishingIdeal_closure_singleton (X := X) η.2
  rw [isLocallyPrincipal_iff]
  intro x
  obtain ⟨U, hxU, a, haReg, hUa⟩ := (isEffectiveCartier_iff _).mp hEC x
  have : Nonempty U.1 := ⟨⟨x, hxU⟩⟩
  have ha0 : a ≠ 0 := fun h0 ↦ one_ne_zero (α := Γ(X, U))
    (haReg (by change a • (1 : Γ(X, U)) = a • 0; rw [h0, zero_smul, zero_smul]))
  have hfa : X.germToFunctionField U.1 a ≠ 0 :=
    (map_ne_zero_iff _ (X.germToFunctionField_injective U.1)).mpr ha0
  refine ⟨U.1, hxU, Additive.ofMul (Units.mk0 _ hfa), fun y hy ↦ ?_⟩
  rw [orderAt_apply, toMul_ofMul, Units.val_mk0, ← X.algebraMap_germ_eq_germToFunctionField hy a]
  have hygerm0 : X.presheaf.germ U.1 y.1 hy a ≠ 0 :=
    (map_ne_zero_iff _ (germ_injective_of_isIntegral X y.1 hy)).mpr ha0
  have hmap := congrArg (_root_.Ideal.map (X.presheaf.germ U.1 y.1 hy).hom) hUa
  rw [_root_.Ideal.map_span, Set.image_singleton] at hmap
  by_cases hyη : y = η
  · subst hyη
    rw [WeilDivisor.coeff_ofPoint_self]
    rw [map_ideal_vanishingIdeal_closure_singleton_of_specializes hy specializes_rfl] at hmap
    exact (Scheme.ord_algebraMap_stalk_eq_one y.2 specializes_rfl hmap).symm
  · rw [WeilDivisor.coeff_ofPoint_of_ne hyη]
    have hnot : ¬ (η : X) ⤳ (y : X) :=
      fun hsp ↦ hyη (CodimensionOnePoint.eq_of_specializes hsp).symm
    rw [map_ideal_vanishingIdeal_closure_singleton_of_not_specializes hy hnot] at hmap
    symm
    rw [Scheme.ord_algebraMap_stalk_eq_zero_iff y.2 specializes_rfl hygerm0, _root_.Ideal.mem_comap,
      TopCat.Presheaf.stalkSpecializes_refl, CommRingCat.hom_id, RingHom.id_apply,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact _root_.Ideal.span_singleton_eq_top.mp hmap.symm

/-- **Every Weil divisor on a locally factorial scheme is locally principal.** -/
theorem isLocallyPrincipal_of_locallyFactorial (D : SchemeWeilDivisor X) :
    IsLocallyPrincipal D := by
  refine mem_locallyPrincipalSubgroup.mp ?_
  induction D using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add _ _ hD hE => exact add_mem hD hE
  | single η n =>
      rw [WeilDivisor.single_eq_zsmul_ofPoint]
      exact (locallyPrincipalSubgroup X).zsmul_mem
        (mem_locallyPrincipalSubgroup.mpr (isLocallyPrincipal_ofPoint_of_locallyFactorial η)) n

/-- On a locally factorial scheme, `locallyPrincipalSubgroup X = ⊤`. -/
theorem locallyPrincipalSubgroup_eq_top_of_locallyFactorial :
    locallyPrincipalSubgroup X = ⊤ :=
  eq_top_iff.mpr fun D _ ↦
    mem_locallyPrincipalSubgroup.mpr (isLocallyPrincipal_of_locallyFactorial D)

end LocallyNoetherianFactorial

end SchemeWeilDivisor

namespace Scheme.CartierDivisor

section LocallyFactorialEquiv

variable (X : Scheme.{u}) [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- **Full Weil–Cartier isomorphism on locally factorial schemes** of arbitrary Krull dimension. -/
def equivWeilDivisorOfLocallyFactorial :
    CartierDivisor X ≃+ SchemeWeilDivisor X :=
  have : IsNormalScheme X := isNormalScheme_of_uniqueFactorizationMonoid_stalk
  { toFun := toWeilDivisor
    invFun := fun D ↦
      (SchemeWeilDivisor.isLocallyPrincipal_of_locallyFactorial D).cartierDivisorOfIsNormalScheme
    left_inv := fun D ↦
      (SchemeWeilDivisor.IsLocallyPrincipal.cartierDivisorOfIsNormalScheme_congr _
        (isLocallyPrincipal_toWeilDivisor D) rfl).trans
          (SchemeWeilDivisor.cartierDivisorOfIsNormalScheme_toWeilDivisor D)
    right_inv := fun D ↦
      SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme
        (SchemeWeilDivisor.isLocallyPrincipal_of_locallyFactorial D)
    map_add' := fun D E ↦ by
      rw [← toWeilDivisorHom_apply, ← toWeilDivisorHom_apply, ← toWeilDivisorHom_apply, map_add] }

variable {X}

/-- Definitional unfolding of `equivWeilDivisorOfLocallyFactorial`. -/
theorem equivWeilDivisorOfLocallyFactorial_def (D : CartierDivisor X) :
    equivWeilDivisorOfLocallyFactorial X D = D.toWeilDivisor := rfl

/-- The forward map of `equivWeilDivisorOfLocallyFactorial` sends a Cartier divisor to its
associated Weil divisor. -/
@[simp, grind =]
lemma equivWeilDivisorOfLocallyFactorial_apply (D : CartierDivisor X) :
    equivWeilDivisorOfLocallyFactorial X D = D.toWeilDivisor := rfl

/-- The inverse map of `equivWeilDivisorOfLocallyFactorial` glues a Weil divisor into a Cartier
divisor via normality. -/
@[simp, grind =]
lemma equivWeilDivisorOfLocallyFactorial_symm_apply (D : SchemeWeilDivisor X) :
    (equivWeilDivisorOfLocallyFactorial X).symm D =
      (let _ : IsNormalScheme X := isNormalScheme_of_uniqueFactorizationMonoid_stalk
       (SchemeWeilDivisor.isLocallyPrincipal_of_locallyFactorial D)
         |>.cartierDivisorOfIsNormalScheme) := rfl

/-- The locally factorial Weil–Cartier equivalence preserves effectivity in both directions. -/
@[grind =]
theorem isEffective_iff_equivWeilOfLocallyFactorial (D : CartierDivisor X) :
    0 ≤ equivWeilDivisorOfLocallyFactorial X D ↔ D.IsEffective := by
  have : IsNormalScheme X := isNormalScheme_of_uniqueFactorizationMonoid_stalk
  rw [equivWeilDivisorOfLocallyFactorial_apply, isEffective_iff_toWeilDivisor_of_isNormalScheme]

/-- Surjectivity of $\mathrm{CaCl}(X) \to \mathrm{Cl}(X)$ on locally factorial schemes. -/
theorem classGroupToWeilClassGroupHom_surjective_of_locallyFactorial :
    Function.Surjective (classGroupToWeilClassGroupHom (Y := X)) := by
  intro c
  obtain ⟨D, rfl⟩ := (WeilDivisor.OrderSystem.ofScheme X).divisorClass_surjective c
  refine ⟨divisorClass ((equivWeilDivisorOfLocallyFactorial X).symm D), ?_⟩
  rw [classGroupToWeilClassGroupHom_divisorClass, ← equivWeilDivisorOfLocallyFactorial_apply,
    AddEquiv.apply_symm_apply]

variable (X) in
/-- **Equivalence $\mathrm{Cl}(X) \simeq \mathrm{CaCl}(X)$ on locally factorial schemes.** -/
def weilClassGroupEquivOfLocallyFactorial :
    (WeilDivisor.OrderSystem.ofScheme X).ClassGroup ≃+ ClassGroup X :=
  have : IsNormalScheme X := isNormalScheme_of_uniqueFactorizationMonoid_stalk
  (AddEquiv.ofBijective (classGroupToWeilClassGroupHom (Y := X))
    ⟨classGroupToWeilClassGroupHom_injective,
      classGroupToWeilClassGroupHom_surjective_of_locallyFactorial⟩).symm

/-- Definitional unfolding of `weilClassGroupEquivOfLocallyFactorial`. -/
theorem weilClassGroupEquivOfLocallyFactorial_def :
    (weilClassGroupEquivOfLocallyFactorial X).symm.toAddMonoidHom =
      classGroupToWeilClassGroupHom (Y := X) := rfl

/-- The inverse of `weilClassGroupEquivOfLocallyFactorial` is `classGroupToWeilClassGroupHom`. -/
@[simp, grind =]
lemma weilClassGroupEquivOfLocallyFactorial_symm_apply (c : ClassGroup X) :
    (weilClassGroupEquivOfLocallyFactorial X).symm c = classGroupToWeilClassGroupHom c := rfl

/-- Evaluation of `weilClassGroupEquivOfLocallyFactorial` on the class of a Weil divisor `D`. -/
@[simp, grind =]
lemma weilClassGroupEquivOfLocallyFactorial_divisorClass (D : SchemeWeilDivisor X) :
    weilClassGroupEquivOfLocallyFactorial X ((WeilDivisor.OrderSystem.ofScheme X).divisorClass D) =
      divisorClass ((equivWeilDivisorOfLocallyFactorial X).symm D) := by
  apply (weilClassGroupEquivOfLocallyFactorial X).symm.injective
  rw [AddEquiv.symm_apply_apply, weilClassGroupEquivOfLocallyFactorial_symm_apply,
    classGroupToWeilClassGroupHom_divisorClass, ← equivWeilDivisorOfLocallyFactorial_apply,
    AddEquiv.apply_symm_apply]

variable (X) in
/-- **Picard–class-group isomorphism $\mathrm{Cl}(X) \simeq \mathrm{Pic}(X)$ on locally factorial
schemes** of arbitrary Krull dimension. -/
def weilClassGroupEquivLineBundleClass :
    (WeilDivisor.OrderSystem.ofScheme X).ClassGroup ≃+ Additive (LineBundleClass X) :=
  (weilClassGroupEquivOfLocallyFactorial X).trans (classGroupAddEquivLineBundleClass X)

/-- Definitional unfolding of `weilClassGroupEquivLineBundleClass`. -/
theorem weilClassGroupEquivLineBundleClass_def
    (c : (WeilDivisor.OrderSystem.ofScheme X).ClassGroup) :
    weilClassGroupEquivLineBundleClass X c =
      classGroupAddEquivLineBundleClass X (weilClassGroupEquivOfLocallyFactorial X c) := rfl

/-- The inverse of `weilClassGroupEquivLineBundleClass` is `lineBundleClassToWeilClassGroupHom`. -/
@[simp, grind =]
lemma weilClassGroupEquivLineBundleClass_symm_apply (L : Additive (LineBundleClass X)) :
    (weilClassGroupEquivLineBundleClass X).symm L = lineBundleClassToWeilClassGroupHom L := rfl

/-- Evaluation of `weilClassGroupEquivLineBundleClass` on the Weil divisor class of a Cartier
divisor `D`. -/
@[simp, grind =]
lemma weilClassGroupEquivLineBundleClass_divisorClass (D : CartierDivisor X) :
    weilClassGroupEquivLineBundleClass X
        ((WeilDivisor.OrderSystem.ofScheme X).divisorClass D.toWeilDivisor) =
      Additive.ofMul D.toLineBundleClass := by
  apply (weilClassGroupEquivLineBundleClass X).symm.injective
  rw [AddEquiv.symm_apply_apply, weilClassGroupEquivLineBundleClass_symm_apply,
    lineBundleClassToWeilClassGroupHom_toLineBundleClass]

end LocallyFactorialEquiv

section RegularCodimTwo

variable {X : Scheme.{u}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] [IsRegular X]

/-- **Weil–Cartier isomorphism on regular schemes of codimension at most two.** -/
def equivWeilDivisorOfIsRegular (hX : ∀ x : X, coheight x ≤ 2) :
    CartierDivisor X ≃+ SchemeWeilDivisor X :=
  have := fun x ↦ IsRegular.uniqueFactorizationMonoid_stalk x (hX x)
  equivWeilDivisorOfLocallyFactorial X

/-- The forward map of `equivWeilDivisorOfIsRegular` sends a Cartier divisor to its associated Weil
divisor. -/
@[simp, grind =]
lemma equivWeilDivisorOfIsRegular_apply (hX : ∀ x : X, coheight x ≤ 2) (D : CartierDivisor X) :
    equivWeilDivisorOfIsRegular hX D = D.toWeilDivisor := by
  let _ := fun x ↦ IsRegular.uniqueFactorizationMonoid_stalk x (hX x)
  exact equivWeilDivisorOfLocallyFactorial_apply D

/-- **Picard–class-group isomorphism $\mathrm{Cl}(X) \simeq \mathrm{Pic}(X)$ on regular schemes of
codimension at most two.** -/
def weilClassGroupEquivLineBundleClassOfIsRegular (hX : ∀ x : X, coheight x ≤ 2) :
    (WeilDivisor.OrderSystem.ofScheme X).ClassGroup ≃+ Additive (LineBundleClass X) :=
  have := fun x ↦ IsRegular.uniqueFactorizationMonoid_stalk x (hX x)
  weilClassGroupEquivLineBundleClass X

/-- The inverse of `weilClassGroupEquivLineBundleClassOfIsRegular` is
`lineBundleClassToWeilClassGroupHom`. -/
@[simp, grind =]
lemma weilClassGroupEquivLineBundleClassOfIsRegular_symm_apply
    (hX : ∀ x : X, coheight x ≤ 2) (L : Additive (LineBundleClass X)) :
    (weilClassGroupEquivLineBundleClassOfIsRegular hX).symm L =
      lineBundleClassToWeilClassGroupHom L := rfl

end RegularCodimTwo

end Scheme.CartierDivisor

end LocallyFactorial

end

end TauCeti.AlgebraicGeometry
