module

public import PaperLib.AlgebraicGeometry.Analytification.Projective
public import PaperLib.AlgebraicGeometry.Morphisms.Projective
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.QuadricSegreSharpness
public import PaperLib.AlgebraicGeometry.Picard.Ample
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Basic
public import TauCeti.AlgebraicTopology.Singular.Relative
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocallyFinite.Functoriality
public import TauCeti.Topology.ComplexProjectiveSpace.Basic
public import TauCeti.Topology.Sheaves.SupportedCohomology

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Basic
import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# Relative Blowup Twist Ampleness, Supported Localization, and Stratified Lefschetz Theory

When a variety `Y` or a hypersurface section acquires singularities, passing to a projective
resolution or blowup `μ : Z ⟶ Y` introduces exceptional divisors, while topological Lefschetz
arguments pass to smooth complements `Y \ T` and relative/Borel–Moore homology sequences. This
module establishes unconditional scheme-theoretic relative ampleness and uniform twist ampleness
along compositions of morphisms, projective bundles, and finite-type blowups, together with
supported cohomology localization and Goresky–MacPherson / Borel–Moore stratified Lefschetz
consequences:

* a Picard class `a ∈ Pic(Y)` is `f`-ample (`LineBundleClass.IsRelativelyAmple f a`) if its
  pullback to `f ⁻¹ᵁ U` is ample for every affine open `U ⊆ S`; relative ampleness implies
  quasi-compactness of `f`, agrees with absolute ampleness over an affine base, holds for every
  pulled-back class along an affine morphism (since every Picard class on an affine scheme is
  ample), and is closed under products, positive powers, globally generated twists, precomposition
  with affine morphisms, and base restriction to open subschemes;
* for any quasi-separated morphism `μ : Z ⟶ Y`, ample class `b ∈ Pic(Y)`, and `μ`-ample class
  `m ∈ Pic(Z)`, there exists `a₀ ≥ 1` such that `m * (pullback μ b) ^ a` is ample on `Z` for all
  `a ≥ a₀`; in particular `[𝒪(1)]` is relatively ample on every finite-type projective bundle
  `ℙ_Y(E) ⟶ Y` and finite-type blowup `Bl_I(Y) ⟶ Y`, making `[𝒪_{Bl_I(Y)}(1)] * (π^* b) ^ a`
  ample for all sufficiently large `a`;
* on any topological space `X`, vanishing of cohomology with closed supports `H_S^n(W, F)` and
  `H_S^{n+1}(W, F)` makes restriction `H^n(W, F) →+ H^n(W \ S, F)` bijective, surjectivity of
  restriction plus `H^{n+1}(W, F) = 0` forces `H_S^{n+1}(W, F) = 0`, and vanishing of
  `H_S^m(W \ T, F)` makes support enlargement `H_T^{m+1}(W, F) →+ H_S^{m+1}(W, F)` injective;
* for proper continuous maps `j : X ⟶ Y` and continuous maps `f : X ⟶ Y`, the complement Lefschetz
  property (`AlgebraicGeometry.HasComplementLefschetz`) on compactly supported integral singular
  cohomology `H_c^k(-; ℤ)` transfers vanishing across `j^*` for `k + 1 < N`, while the section
  Lefschetz property (`AlgebraicGeometry.HasSectionLefschetz`) on integral singular homology
  `H_k(-; ℤ)` gives sub-middle kernel vanishing, cycle-class rigidity below degree `d`, and
  equivalence with relative singular homology vanishing for topological pairs;
* for any closed immersion `i : T ⟶ Y` of `ℂ`-schemes, the analytified topological pair
  `(Y^{an}, T^{an})` carries an unconditional exact localization sequence
  `H_{k+1}(Y^{an}, T^{an}; ℤ) → H_k(T^{an}; ℤ) → H_k(Y^{an}; ℤ)`, forcing injectivity and
  `ℤ`-linear independence of pushed-forward homology bases (and of Borel–Moore homology pushforwards
  when `T` and `Y` are projective over `ℂ`) whenever `H_{k+1}(Y^{an}, T^{an}; ℤ)` vanishes;
* the actual Segre closed embedding `quadricSegreEmbedding : ℂℙ¹ × ℂℙ¹ ↪ ℂℙ³` onto the smooth
  quadric surface `{[z₀ : z₁ : z₂ : z₃] ∈ ℂℙ³ | z₀ z₃ = z₁ z₂}` satisfies both
  `HasComplementLefschetz 3` and `HasSectionLefschetz 3 2` yet fails injectivity in middle degree
  `2r = d = 2 ≤ N = 3`: under `H_2(ℂℙ¹ × ℂℙ¹; ℤ) ≃+ ℤ × ℤ` and `H_2(ℂℙ³; ℤ) ≃+ ℤ`, its
  pushforward is `(a, b) ↦ a + b`, sending the two distinct ruling classes `(1, 0) ≠ (0, 1)` to `1`.

## Main declarations

* `LineBundleClass.IsRelativelyAmple`, `LineBundleClass.isAmple_of_isAffine`,
  `LineBundleClass.IsRelativelyAmple.quasiCompact`,
  `LineBundleClass.isRelativelyAmple_iff_isAmple_of_isAffine`,
  `LineBundleClass.IsRelativelyAmple.pullback_of_isAffineHom`:
  relative ampleness on `Pic(Y)` and affine/open permanence laws.
* `LineBundleClass.IsRelativelyAmple.exists_forall_ge_mul_pullback_pow_isAmple`,
  `Scheme.isRelativelyAmple_projectiveBundleTwistingSheaf_one`,
  `Scheme.IdealSheafData.isRelativelyAmple_blowup_twistingSheaf_one`,
  `Scheme.IdealSheafData.exists_forall_ge_blowup_twist_isAmple`:
  uniform twist ampleness over an ample base, projective bundles, and finite-type blowups.
* `CategoryTheory.Sheaf.bijective_cohomologyPresheaf_map_of_subsingleton_supportedH`,
  `CategoryTheory.Sheaf.cohomologyPresheafMapAddEquivOfSubsingletonSupportedH`,
  `CategoryTheory.Sheaf.subsingleton_supportedH_succ_of_surjective`,
  `CategoryTheory.Sheaf.supportedHMap_succ_injective_of_subsingleton`:
  supported sheaf cohomology localization and nested-support injectivity.
* `AlgebraicGeometry.HasComplementLefschetz`, `AlgebraicGeometry.HasSectionLefschetz`,
  `AlgebraicGeometry.subsingleton_compactSupportCohomology_of_hasComplementLefschetz`,
  `AlgebraicGeometry.isZero_relative_singularHomology_of_hasSectionLefschetz`,
  `AlgebraicGeometry.closedImmersionTopPair`,
  `AlgebraicGeometry.exact_closedImmersion_singularHomologyδ_pushforward`,
  `AlgebraicGeometry.injective_borelMooreHomologyMap_of_subsingleton_relative`,
  `AlgebraicGeometry.linearIndependent_pushforward_basis`,
  `AlgebraicGeometry.ker_eq_bot_of_hasSectionLefschetz`,
  `AlgebraicGeometry.eq_of_pushforward_eq_of_two_mul_lt`,
  `AlgebraicGeometry.quadricSegreEmbedding`,
  `AlgebraicGeometry.exists_quadric_middle_dimension_sharpness`,
  `AlgebraicGeometry.infinitySection_complex_localization_zero`:
  genuine stratified Lefschetz properties, analytified closed-immersion & Borel–Moore localization,
  and middle-dimension sharpness on the smooth quadric surface `ℂℙ¹ × ℂℙ¹ ↪ ℂℙ³`.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

universe u

/-! ### Relatively ample Picard classes and permanence properties -/

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry

section RelativeAmpleness

variable {Z Y S : Scheme.{u}}

/-- A Picard class `a ∈ Pic(Y)` is **relatively ample** along a morphism of schemes `f : Y ⟶ S`
(or `f`-ample) if for every affine open subscheme `U ⊆ S`, the restricted Picard class
`LineBundleClass.pullback (f ⁻¹ᵁ U.1).ι a` is ample on the open subscheme `f ⁻¹ᵁ U.1`. -/
def IsRelativelyAmple (f : Y ⟶ S) (a : LineBundleClass Y) : Prop :=
  ∀ U : S.affineOpens, (LineBundleClass.pullback (f ⁻¹ᵁ U.1).ι a).IsAmple

/-- Definitional expansion of `LineBundleClass.IsRelativelyAmple`. -/
theorem isRelativelyAmple_def (f : Y ⟶ S) (a : LineBundleClass Y) :
    a.IsRelativelyAmple f =
      ∀ U : S.affineOpens, (LineBundleClass.pullback (f ⁻¹ᵁ U.1).ι a).IsAmple := by rfl

/-- Unpacking characterization of `LineBundleClass.IsRelativelyAmple`. -/
@[grind =]
theorem isRelativelyAmple_iff {f : Y ⟶ S} {a : LineBundleClass Y} :
    a.IsRelativelyAmple f ↔
      ∀ U : S.affineOpens, (LineBundleClass.pullback (f ⁻¹ᵁ U.1).ι a).IsAmple := Iff.rfl

/-- Any morphism `f : Y ⟶ S` carrying an `f`-ample Picard class `a ∈ Pic(Y)` is quasi-compact. -/
theorem IsRelativelyAmple.quasiCompact {f : Y ⟶ S} {a : LineBundleClass Y}
    (ha : a.IsRelativelyAmple f) : QuasiCompact f :=
  quasiCompact_iff_forall_isAffineOpen.mpr fun U hU ↦
    isCompact_iff_compactSpace.mpr (ha ⟨U, hU⟩).compactSpace

/-- When the base scheme `S` is affine, a Picard class `a ∈ Pic(Y)` is `f`-ample if and only if
`a` is ample on `Y`. -/
@[simp]
theorem isRelativelyAmple_iff_isAmple_of_isAffine [IsAffine S] {f : Y ⟶ S}
    {a : LineBundleClass Y} :
    a.IsRelativelyAmple f ↔ a.IsAmple := by
  constructor
  · intro ha
    have htop := ha ⟨⊤, isAffineOpen_top S⟩
    have hrange : Set.range ⇑(f ⁻¹ᵁ (⊤ : S.Opens)).ι = Set.range ⇑(𝟙 Y) := by
      rw [Scheme.Opens.range_ι, f.preimage_top, Opens.coe_top, Scheme.Hom.id_base, TopCat.coe_id,
        Set.range_id]
    let e := IsOpenImmersion.isoOfRangeEq (𝟙 Y) (f ⁻¹ᵁ (⊤ : S.Opens)).ι hrange.symm
    have he : e.hom ≫ (f ⁻¹ᵁ (⊤ : S.Opens)).ι = 𝟙 Y :=
      IsOpenImmersion.isoOfRangeEq_hom_fac (𝟙 Y) (f ⁻¹ᵁ (⊤ : S.Opens)).ι hrange.symm
    simpa only [pullback_comp, he, pullback_id] using htop.pullback_of_isAffineHom e.hom
  · intro ha U
    have : CompactSpace Y := ha.compactSpace
    have : QuasiSeparatedSpace Y := ha.quasiSeparatedSpace
    have : CompactSpace (f ⁻¹ᵁ U.1) :=
      isCompact_iff_compactSpace.mp
        ((quasiCompact_of_compactSpace f).isCompact_preimage _ U.1.isOpen U.2.isCompact)
    exact ha.pullback_of_isOpenImmersion (f ⁻¹ᵁ U.1).ι

/-- On any affine scheme `X`, every Picard class `c ∈ Pic(X)` is ample: asymptotic global
generation for the ample unit class `1 ∈ Pic(X)` makes `1 ^ N * c = c` globally generated, hence
`c = 1 * c` is ample. -/
theorem isAmple_of_isAffine {X : Scheme.{u}} [IsAffine X] (c : LineBundleClass X) : c.IsAmple := by
  obtain ⟨F, rfl⟩ := mk_surjective c
  obtain ⟨N, -, hgen⟩ := (isAmple_one (X := X)).exists_forall_ge_isGloballyGenerated F
  have hFgen : F.IsGloballyGenerated :=
    (hgen N le_rfl F (by rw [one_pow, one_mul])).1
  simpa only [one_mul] using (isAmple_one (X := X)).mul_of_isGloballyGenerated hFgen

/-- Along an affine morphism `f : Y ⟶ S`, the trivial class `1 ∈ Pic(Y)` is `f`-ample. -/
theorem isRelativelyAmple_one_of_isAffineHom (f : Y ⟶ S) [IsAffineHom f] :
    (1 : LineBundleClass Y).IsRelativelyAmple f := by
  intro U
  have : IsAffine (f ⁻¹ᵁ U.1) := U.2.preimage f
  rw [pullback_one]
  exact isAmple_one

/-- Along an affine morphism `f : Y ⟶ S`, the pullback `pullback f c` of every Picard class
`c ∈ Pic(S)` is `f`-ample. -/
theorem isRelativelyAmple_pullback_of_isAffineHom (f : Y ⟶ S) [IsAffineHom f]
    (c : LineBundleClass S) :
    (LineBundleClass.pullback f c).IsRelativelyAmple f := by
  intro U
  have : IsAffine (f ⁻¹ᵁ U.1) := U.2.preimage f
  exact isAmple_of_isAffine _

/-- Precomposing with an affine morphism `g : Z ⟶ Y` preserves relative ampleness: if `a ∈ Pic(Y)`
is `f`-ample, then `pullback g a ∈ Pic(Z)` is `(g ≫ f)`-ample. -/
theorem IsRelativelyAmple.pullback_of_isAffineHom {f : Y ⟶ S} {a : LineBundleClass Y}
    (ha : a.IsRelativelyAmple f) (g : Z ⟶ Y) [IsAffineHom g] :
    (LineBundleClass.pullback g a).IsRelativelyAmple (g ≫ f) := by
  intro U
  let V : Y.Opens := f ⁻¹ᵁ U.1
  have : IsAffineHom (g ∣_ V) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict g V).flip ‹_›
  have hrange : Set.range ⇑((g ≫ f) ⁻¹ᵁ U.1).ι = Set.range ⇑(g ⁻¹ᵁ V).ι := by
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    rfl
  let e := IsOpenImmersion.isoOfRangeEq ((g ≫ f) ⁻¹ᵁ U.1).ι (g ⁻¹ᵁ V).ι hrange
  have he : e.hom ≫ (g ⁻¹ᵁ V).ι ≫ g = ((g ≫ f) ⁻¹ᵁ U.1).ι ≫ g := by
    rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac]
  rw [pullback_comp, ← he, ← morphismRestrict_ι g V, ← Category.assoc, ← pullback_comp,
    ← pullback_comp]
  exact ((ha U).pullback_of_isAffineHom (g ∣_ V)).pullback_of_isAffineHom e.hom

/-- Relative ampleness along `f` is closed under multiplication in `Pic(Y)`. -/
theorem IsRelativelyAmple.mul {f : Y ⟶ S} {a b : LineBundleClass Y}
    (ha : a.IsRelativelyAmple f) (hb : b.IsRelativelyAmple f) :
    (a * b).IsRelativelyAmple f := fun U ↦ by
  rw [pullback_mul]
  exact (ha U).mul (hb U)

/-- Every positive power `a ^ n` (`0 < n`) of an `f`-ample class `a ∈ Pic(Y)` is `f`-ample. -/
theorem IsRelativelyAmple.pow {f : Y ⟶ S} {a : LineBundleClass Y} {n : ℕ} (hn : 0 < n)
    (ha : a.IsRelativelyAmple f) :
    (a ^ n).IsRelativelyAmple f := fun U ↦ by
  rw [← pullbackHom_apply, map_pow, pullbackHom_apply]
  exact (ha U).pow hn

private lemma isGloballyGenerated_pullback {M : InvertibleSheaf Y} (hM : M.IsGloballyGenerated)
    (g : Z ⟶ Y) :
    ((InvertibleSheaf.pullback g).obj M).IsGloballyGenerated := by
  rw [InvertibleSheaf.isGloballyGenerated_iff]
  intro z
  obtain ⟨s, hs⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hM (g.base z)
  have htop : (⊤ : Z.Opens) ≤ g ⁻¹ᵁ ⊤ := g.preimage_top.symm.le
  refine ⟨g.pullbackSectionsLE M.obj ⊤ ⊤ htop s, ?_⟩
  rw [InvertibleSheaf.nonvanishingLocus_pullbackSectionsLE g M ⊤ ⊤ htop s, top_inf_eq]
  exact hs

/-- Tensoring an `f`-ample class `a ∈ Pic(Y)` with the class of a globally generated invertible
sheaf `M` on `Y` yields an `f`-ample class `a * mk M`. -/
theorem IsRelativelyAmple.mul_of_isGloballyGenerated {f : Y ⟶ S} {a : LineBundleClass Y}
    (ha : a.IsRelativelyAmple f) {M : InvertibleSheaf Y} (hM : M.IsGloballyGenerated) :
    (a * LineBundleClass.mk M).IsRelativelyAmple f := fun U ↦ by
  rw [pullback_mul, pullback_mk]
  exact (ha U).mul_of_isGloballyGenerated (isGloballyGenerated_pullback hM (f ⁻¹ᵁ U.1).ι)

/-- Relative ampleness is preserved under restriction over any open subscheme `U ⊆ S`: if
`a ∈ Pic(Y)` is `f`-ample, then `pullback (f ⁻¹ᵁ U).ι a` is `(f ∣_ U)`-ample. -/
theorem IsRelativelyAmple.morphismRestrict {f : Y ⟶ S} {a : LineBundleClass Y}
    (ha : a.IsRelativelyAmple f) (U : S.Opens) :
    (LineBundleClass.pullback (f ⁻¹ᵁ U).ι a).IsRelativelyAmple (f ∣_ U) := by
  intro V
  let W : S.affineOpens := ⟨U.ι ''ᵁ V.1, (U.ι.isAffineOpen_iff_of_isOpenImmersion).mpr V.2⟩
  have hrange : Set.range ⇑(((f ∣_ U) ⁻¹ᵁ V.1).ι ≫ (f ⁻¹ᵁ U).ι) =
      Set.range ⇑(f ⁻¹ᵁ W.1).ι := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι,
      Scheme.Opens.range_ι]
    ext y
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨⟨z, hzU⟩, hzV, rfl⟩
      refine ⟨(f ∣_ U).base ⟨z, hzU⟩, hzV, ?_⟩
      exact congrArg (fun k : (f ⁻¹ᵁ U).toScheme ⟶ S ↦ k.base ⟨z, hzU⟩) (morphismRestrict_ι f U)
    · rintro ⟨w, hwV, hfw⟩
      have hyU : y ∈ f ⁻¹ᵁ U := by
        change f.base y ∈ U
        rw [← hfw]
        exact w.2
      refine ⟨⟨y, hyU⟩, ?_, rfl⟩
      have hwu : U.ι.base ((f ∣_ U).base ⟨y, hyU⟩) = U.ι.base w := by
        have hpt :=
          congrArg (fun k : (f ⁻¹ᵁ U).toScheme ⟶ S ↦ k.base ⟨y, hyU⟩) (morphismRestrict_ι f U)
        exact hpt.trans hfw.symm
      have heqw : (f ∣_ U).base ⟨y, hyU⟩ = w := Subtype.ext hwu
      change (f ∣_ U).base ⟨y, hyU⟩ ∈ V.1
      rw [heqw]
      exact hwV
  let eOpen := IsOpenImmersion.isoOfRangeEq (((f ∣_ U) ⁻¹ᵁ V.1).ι ≫ (f ⁻¹ᵁ U).ι)
    (f ⁻¹ᵁ W.1).ι hrange
  have heOpen : eOpen.hom ≫ (f ⁻¹ᵁ W.1).ι = ((f ∣_ U) ⁻¹ᵁ V.1).ι ≫ (f ⁻¹ᵁ U).ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange
  rw [pullback_comp, ← heOpen, ← pullback_comp]
  exact (ha W).pullback_of_isAffineHom eOpen.hom

end RelativeAmpleness

/-! ### Uniform twist ampleness over an ample base -/

section UniformTwistAmpleness

private lemma exists_section_nonvanishingLocus_eq_image {Z : Scheme.{u}} (V : Z.Opens)
    (N : InvertibleSheaf Z) (w₀ : Γ(((InvertibleSheaf.pullback V.ι).obj N).obj, ⊤)) :
    ∃ w : Γ(N.obj, V),
      N.obj.nonvanishingLocus w =
        V.ι ''ᵁ (((InvertibleSheaf.pullback V.ι).obj N).obj.nonvanishingLocus w₀) := by
  let φ : N.obj.restrict V.ι ≅ ((InvertibleSheaf.pullback V.ι).obj N).obj :=
    (Scheme.Modules.restrictFunctorIsoPullback V.ι).app N.obj
  let hpre : V.ι ⁻¹ᵁ V = ⊤ := eq_top_iff.mpr fun z _ ↦ z.2
  let w₁ : Γ(N.obj.restrict V.ι, V.ι ⁻¹ᵁ V) :=
    (N.obj.restrict V.ι).presheaf.map (eqToHom hpre).op (φ.inv.app ⊤ w₀)
  have : IsIso (((Scheme.Modules.restrictAdjunction V.ι).unit.app N.obj).app V) :=
    Scheme.Modules.isIso_restrictAdjunction_unit_app_app V N.obj le_rfl
  obtain ⟨w', hw⟩ :=
    (ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.restrictAdjunction V.ι).unit.app N.obj).app V)).2 w₁
  let w : Γ(N.obj, V) := w'
  have hp : V.ι.pullbackSections N.obj V w =
      ((InvertibleSheaf.pullback V.ι).obj N).obj.presheaf.map (eqToHom hpre).op w₀ := by
    have hu₀ := congr($((Scheme.Modules.restrictAdjunction V.ι).unit_leftAdjointUniq_hom_app
      (Scheme.Modules.pullbackPushforwardAdjunction V.ι) N.obj).app V w)
    have hφ : φ.hom.app (V.ι ⁻¹ᵁ V) w₁ =
        ((InvertibleSheaf.pullback V.ι).obj N).obj.presheaf.map (eqToHom hpre).op w₀ := by
      dsimp only [w₁]
      have hnat := φ.hom.mapPresheaf.naturality_apply (eqToHom hpre).op (φ.inv.app ⊤ w₀)
      exact hnat.trans (congrArg _ (congr($(φ.inv_hom_id).app ⊤ w₀)))
    exact (V.ι.pullbackSections_apply N.obj V w).trans
      (hu₀.symm.trans ((congrArg (φ.hom.app _) hw).trans hφ))
  have hnv : V.ι ⁻¹ᵁ N.obj.nonvanishingLocus w =
      ((InvertibleSheaf.pullback V.ι).obj N).obj.nonvanishingLocus w₀ := by
    rw [← InvertibleSheaf.nonvanishingLocus_pullbackSections V.ι N V w, hp,
      Scheme.Modules.nonvanishingLocus_map, hpre, top_inf_eq]
  refine ⟨w, ?_⟩
  rw [← hnv, V.ι.image_preimage_eq_opensRange_inf, V.opensRange_ι,
    inf_eq_right.mpr (Scheme.Modules.nonvanishingLocus_le w)]

/-- **Uniform twist ampleness over an ample base.** Let `μ : Z ⟶ Y` be a quasi-separated morphism
of schemes, let `b ∈ Pic(Y)` be ample on `Y`, and let `m ∈ Pic(Z)` be `μ`-ample. Then there exists
an integer threshold `a₀ ≥ 1` such that `m * (pullback μ b) ^ a` is ample on `Z` for all `a ≥ a₀`.
-/
theorem IsRelativelyAmple.exists_forall_ge_mul_pullback_pow_isAmple {Z Y : Scheme.{u}}
    {μ : Z ⟶ Y} [QuasiSeparated μ] {b : LineBundleClass Y} (hb : b.IsAmple)
    {m : LineBundleClass Z} (hm : m.IsRelativelyAmple μ) :
    ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ ⦃a : ℕ⦄, a₀ ≤ a → (m * (LineBundleClass.pullback μ b) ^ a).IsAmple := by
  classical
  have : QuasiCompact μ := hm.quasiCompact
  have : CompactSpace Y := hb.compactSpace
  have : QuasiSeparatedSpace Y := hb.quasiSeparatedSpace
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace μ
  have : QuasiSeparatedSpace Z := quasiSeparatedSpace_of_quasiSeparated μ
  obtain ⟨M, rfl⟩ := mk_surjective m
  choose nBy hnBy By hBy ty hyt hUaff using hb.exists_isAffineOpen_nonvanishingLocus
  let Uy (y : Y) : Y.affineOpens := ⟨(By y).obj.nonvanishingLocus (ty y), hUaff y⟩
  let Bpull (y : Y) : InvertibleSheaf Z := (InvertibleSheaf.pullback μ).obj (By y)
  let sy (y : Y) : Γ((Bpull y).obj, ⊤) := μ.pullbackSections (By y).obj ⊤ (ty y)
  let Vy (y : Y) : Z.Opens := (Bpull y).obj.nonvanishingLocus (sy y)
  have hVy_eq (y : Y) : Vy y = μ ⁻¹ᵁ (Uy y).1 :=
    InvertibleSheaf.nonvanishingLocus_pullbackSections μ (By y) ⊤ (ty y)
  have hmVy (y : Y) : (LineBundleClass.pullback (Vy y).ι (LineBundleClass.mk M)).IsAmple :=
    hVy_eq y ▸ hm (Uy y)
  have hZpt (z : Z) : ∃ (W : Z.Opens) (_ : z ∈ W) (_ : IsAffineOpen W)
      (y : Y) (_ : W ≤ Vy y) (kz : ℕ) (_ : 0 < kz)
      (wz : Γ((InvertibleSheaf.npow M kz).obj, Vy y)),
      (InvertibleSheaf.npow M kz).obj.nonvanishingLocus wz = W := by
    let y : Y := μ.base z
    have hzV : z ∈ Vy y := (hVy_eq y).symm ▸ hyt y
    obtain ⟨kz, hkz, hsec⟩ := (hmVy y).exists_pos_forall_mk_eq ⟨z, hzV⟩
    let Mkz : InvertibleSheaf Z := InvertibleSheaf.npow M kz
    let MkzV : InvertibleSheaf (Vy y).toScheme := (InvertibleSheaf.pullback (Vy y).ι).obj Mkz
    have hmkV : LineBundleClass.mk MkzV =
        (LineBundleClass.pullback (Vy y).ι (LineBundleClass.mk M)) ^ kz := by
      rw [← pullback_mk, InvertibleSheaf.mk_npow, ← pullbackHom_apply, map_pow, pullbackHom_apply]
    obtain ⟨w₀, hzw₀, hw₀aff⟩ := hsec MkzV hmkV
    obtain ⟨wz, hwz⟩ := exists_section_nonvanishingLocus_eq_image (Vy y) Mkz w₀
    have hWaff : IsAffineOpen (Mkz.obj.nonvanishingLocus wz) := by
      rw [hwz]
      exact ((Vy y).ι.isAffineOpen_iff_of_isOpenImmersion).mpr hw₀aff
    have hzW : z ∈ Mkz.obj.nonvanishingLocus wz := by
      rw [hwz]
      exact ⟨⟨z, hzV⟩, hzw₀, rfl⟩
    exact ⟨Mkz.obj.nonvanishingLocus wz, hzW, hWaff, y,
      Scheme.Modules.nonvanishingLocus_le wz, kz, hkz, wz, rfl⟩
  choose Wz hzw hWaff yz hWle kz hkz wz hwz using hZpt
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun z : Z ↦ (Wz z : Set Z))
    (fun z ↦ (Wz z).isOpen) (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, hzw z⟩)
  have hext (α : F) : ∃ (q : ℕ) (_ : 1 ≤ q)
      (u₀ : Γ((InvertibleSheaf.tensorPowLeft (Bpull (yz α.1))
        (InvertibleSheaf.npow M (nBy (yz α.1) * kz α.1)) q).obj, ⊤)),
      (InvertibleSheaf.tensorPowLeft (Bpull (yz α.1))
        (InvertibleSheaf.npow M (nBy (yz α.1) * kz α.1)) q).obj.nonvanishingLocus u₀ = Wz α.1 := by
    let z := α.1
    let nα := nBy (yz z)
    let kα := kz z
    let wpow : Γ((InvertibleSheaf.npow (InvertibleSheaf.npow M kα) nα).obj, Vy (yz z)) :=
      InvertibleSheaf.npowSection (InvertibleSheaf.npow M kα) nα (Vy (yz z)) (wz z)
    have hwpow : (InvertibleSheaf.npow (InvertibleSheaf.npow M kα) nα).obj.nonvanishingLocus wpow =
        Wz z :=
      (InvertibleSheaf.nonvanishingLocus_npowSection_of_pos _ (hnBy (yz z)) _ _).trans (hwz z)
    have hmk_pow : LineBundleClass.mk (InvertibleSheaf.npow (InvertibleSheaf.npow M kα) nα) =
        LineBundleClass.mk (InvertibleSheaf.npow M (nα * kα)) := by
      rw [InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, ← pow_mul,
        mul_comm]
    obtain ⟨ePow⟩ := mk_eq_mk_iff.mp hmk_pow
    let w' : Γ((InvertibleSheaf.npow M (nα * kα)).obj, Vy (yz z)) := ePow.hom.app (Vy (yz z)) wpow
    have hw' : (InvertibleSheaf.npow M (nα * kα)).obj.nonvanishingLocus w' = Wz z :=
      (Scheme.Modules.nonvanishingLocus_hom_app ePow wpow).trans hwpow
    obtain ⟨q, hq, u₀, -, hu₀⟩ :=
      InvertibleSheaf.exists_tensorPowLeftSection_nonvanishingLocus_eq
        (Bpull (yz z)) (InvertibleSheaf.npow M (nα * kα)) (sy (yz z)) w'
    exact ⟨q, hq, u₀, hu₀.trans hw'⟩
  choose qα hqα u₀ hu₀ using hext
  let a₀ : ℕ := max 1 (Finset.univ.sup qα)
  refine ⟨a₀, le_max_left _ _, fun {a} ha ↦ ⟨inferInstance, fun x ↦ ?_⟩⟩
  obtain ⟨z, hzF, hxz⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
  let α : F := ⟨z, hzF⟩
  let nα := nBy (yz z)
  let kα := kz z
  have hqa : qα α ≤ a * kα := by
    have hq_le : qα α ≤ a :=
      (Finset.le_sup (f := qα) (Finset.mem_univ α)).trans ((le_max_right 1 _).trans ha)
    exact hq_le.trans (Nat.le_mul_of_pos_right a (hkz z))
  let r : ℕ := a * kα - qα α
  let Kα := InvertibleSheaf.tensorPowLeft (Bpull (yz z))
    (InvertibleSheaf.npow M (nα * kα)) (qα α)
  let Lfin := InvertibleSheaf.tensorProduct (InvertibleSheaf.npow (Bpull (yz z)) r) Kα
  let u : Γ(Lfin.obj, ⊤) :=
    InvertibleSheaf.tmulSection (InvertibleSheaf.npow (Bpull (yz z)) r) Kα ⊤
      (InvertibleSheaf.npowSection (Bpull (yz z)) r ⊤ (sy (yz z))) (u₀ α)
  have hu : Lfin.obj.nonvanishingLocus u = Wz z := by
    dsimp only [Lfin, u]
    rw [InvertibleSheaf.nonvanishingLocus_tmulSection, hu₀ α]
    rcases r.eq_zero_or_pos with hr0 | hrpos
    · rw [hr0, InvertibleSheaf.nonvanishingLocus_npowSection_zero]
      exact top_inf_eq _
    · rw [InvertibleSheaf.nonvanishingLocus_npowSection_of_pos _ hrpos]
      exact inf_eq_right.mpr (hWle z)
  have hmkL : LineBundleClass.mk Lfin =
      (LineBundleClass.mk M * (LineBundleClass.pullback μ b) ^ a) ^ (nα * kα) := by
    dsimp only [Lfin, Kα]
    rw [mk_tensorProduct, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_tensorPowLeft,
      InvertibleSheaf.mk_npow, ← mul_assoc, ← pow_add, add_comm r (qα α), Nat.add_sub_of_le hqa]
    have hBp : LineBundleClass.mk (Bpull (yz z)) = (LineBundleClass.pullback μ b) ^ nα := by
      dsimp only [Bpull, nα]
      rw [← pullback_mk, hBy (yz z), ← pullbackHom_apply, map_pow, pullbackHom_apply]
    rw [hBp, ← pow_mul, mul_comm (LineBundleClass.pullback μ b ^ (nα * (a * kα))),
      mul_pow, ← pow_mul, show a * (nα * kα) = nα * (a * kα) by ring]
  exact ⟨nα * kα, Nat.mul_pos (hnBy (yz z)) (hkz z), Lfin, hmkL, u, hu.symm ▸ hxz,
    hu.symm ▸ hWaff z⟩

end UniformTwistAmpleness

end TauCeti.AlgebraicGeometry.LineBundleClass

/-! ### Relative ampleness on projective bundles, blowups, and projective-line witnesses -/

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry

private theorem isRelativelyAmple_relativeProjTwistingSheaf_one {Y : Scheme.{u}}
    (A : CommMon (GradedObject ℕ Y.Modules)) [∀ n, (A.X n).IsQuasicoherent]
    (hqc : QuasiCompact A.relativeProjToBase) (hA : A.IsGeneratedInDegreeOne) :
    (LineBundleClass.mk
      ⟨A.relativeProjTwistingSheaf 1, A.isInvertible_relativeProjTwistingSheaf hA 1⟩
      ).IsRelativelyAmple A.relativeProjToBase := by
  intro U
  let U' : Y.AffineZariskiSite := ⟨U.1, U.2⟩
  have : IsOpenImmersion (A.relativeProjCover.f U') := A.isOpenImmersion_relativeProjCover_f U'
  have hrange : A.relativeProjToBase ⁻¹ᵁ U.1 = (A.relativeProjCover.f U').opensRange :=
    A.relativeProjToBase_preimage U'
  have hcov : ⨆ b : A.gradedSectionsGrading U'.toOpens 1,
      Proj.basicOpen (A.gradedSectionsGrading U'.toOpens) (b : DirectSum _ _) = ⊤ :=
    Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top _
      (CommMon.isGeneratedInDegreeOne_iff.mp hA U'.toOpens U'.2)
  have hcomp_pre : CompactSpace (A.relativeProjToBase ⁻¹ᵁ U.1).toScheme :=
    isCompact_iff_compactSpace.mp
      (@QuasiCompact.isCompact_preimage _ _ A.relativeProjToBase hqc _ U.1.isOpen U.2.isCompact)
  have : CompactSpace (A.relativeProjCover.f U').opensRange.toScheme := hrange ▸ hcomp_pre
  have : CompactSpace (Proj (A.gradedSectionsGrading U'.toOpens)) :=
    (A.relativeProjCover.f U').isoOpensRange.inv.homeomorph.compactSpace
  let Lrel : InvertibleSheaf A.relativeProj :=
    ⟨A.relativeProjTwistingSheaf 1, A.isInvertible_relativeProjTwistingSheaf hA 1⟩
  let Lchart : InvertibleSheaf (Proj (A.gradedSectionsGrading U'.toOpens)) :=
    ⟨Proj.twistingSheaf (A.gradedSectionsGrading U'.toOpens) 1,
      Proj.isInvertible_twistingSheaf_of_iSup_eq_top
        (fun b : A.gradedSectionsGrading U'.toOpens 1 ↦ (b : DirectSum _ _)) (fun b ↦ b.2) hcov 1⟩
  have hample_chart : (LineBundleClass.mk Lchart).IsAmple :=
    Proj.isAmple_twistingSheaf
      (fun b : A.gradedSectionsGrading U'.toOpens 1 ↦ (b : DirectSum _ _)) (fun b ↦ b.2) hcov
      Nat.one_pos
  let Lcov : InvertibleSheaf (A.relativeProjCover.X U') :=
    (InvertibleSheaf.pullback (A.relativeProjCover.f U')).obj Lrel
  have hpb_f : LineBundleClass.pullback (A.relativeProjCover.f U') (LineBundleClass.mk Lrel) =
      LineBundleClass.mk Lchart :=
    (LineBundleClass.pullback_mk (A.relativeProjCover.f U') Lrel).trans <|
      (@LineBundleClass.mk_eq_mk_iff (Proj (A.gradedSectionsGrading U'.toOpens)) Lcov Lchart).mpr
        ⟨((Scheme.Modules.restrictFunctorIsoPullback (A.relativeProjCover.f U')).app
          Lrel.obj).symm ≪≫ A.restrictRelativeProjTwistingSheafIso 1 U'⟩
  have hrange_set :
      Set.range ⇑(A.relativeProjToBase ⁻¹ᵁ U.1).ι = Set.range ⇑(A.relativeProjCover.f U') := by
    rw [Scheme.Opens.range_ι, ← Scheme.Hom.coe_opensRange, ← hrange]
  let eOpen :=
    IsOpenImmersion.isoOfRangeEq (A.relativeProjToBase ⁻¹ᵁ U.1).ι (A.relativeProjCover.f U')
      hrange_set
  have heOpen : eOpen.hom ≫ A.relativeProjCover.f U' = (A.relativeProjToBase ⁻¹ᵁ U.1).ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac (A.relativeProjToBase ⁻¹ᵁ U.1).ι
      (A.relativeProjCover.f U') hrange_set
  rw [← heOpen, ← LineBundleClass.pullback_comp, hpb_f]
  exact hample_chart.pullback_of_isAffineHom eOpen.hom

/-- On the relative projective bundle `ℙ_Y(E) ⟶ Y` of any finite-type quasi-coherent `𝒪_Y`-module
`E`, the canonical twisting class `[𝒪_{ℙ_Y(E)}(1)]` is relatively ample along
`Y.projectiveBundleToBase E`. -/
theorem Scheme.isRelativelyAmple_projectiveBundleTwistingSheaf_one (Y : Scheme.{u})
    (E : QuasicoherentSheaf Y) [E.obj.IsFiniteType] :
    (LineBundleClass.mk
      (⟨Y.projectiveBundleTwistingSheaf E 1, inferInstance⟩ :
        InvertibleSheaf (Y.projectiveBundle E))).IsRelativelyAmple
      (Y.projectiveBundleToBase E) :=
  isRelativelyAmple_relativeProjTwistingSheaf_one ((gradedSymmetricAlgebra Y).obj E).obj
    (inferInstanceAs (QuasiCompact (Y.projectiveBundleToBase E)))
    (Y.isGeneratedInDegreeOne_gradedSymmetricAlgebra E)

namespace Scheme.IdealSheafData

/-- On the blowup `Bl_I(Y) ⟶ Y` along any quasi-coherent ideal sheaf `I` of finite type, the
anti-exceptional blowup twisting class `[𝒪_{Bl_I(Y)}(1)]` is relatively ample along
`I.blowupToBase`. -/
theorem isRelativelyAmple_blowup_twistingSheaf_one {Y : Scheme.{u}} (I : Y.IdealSheafData)
    [I.sheaf.IsFiniteType] :
    (LineBundleClass.mk
      (⟨I.reesAlgebra.obj.relativeProjTwistingSheaf 1, inferInstance⟩ :
        InvertibleSheaf I.blowup)).IsRelativelyAmple I.blowupToBase :=
  isRelativelyAmple_relativeProjTwistingSheaf_one I.reesAlgebra.obj
    (inferInstanceAs (QuasiCompact I.blowupToBase)) I.isGeneratedInDegreeOne_reesAlgebra

/-- **Anti-exceptional blowup twist ampleness.** For any scheme `Y`, ample Picard class
`b ∈ Pic(Y)`, and finite-type quasi-coherent ideal sheaf `I` on `Y`, there exists `a₀ ≥ 1` such
that `[𝒪_{Bl_I(Y)}(1)] * (pullback I.blowupToBase b) ^ a` is ample on `Bl_I(Y)` for all `a ≥ a₀`.
-/
theorem exists_forall_ge_blowup_twist_isAmple {Y : Scheme.{u}} (I : Y.IdealSheafData)
    [I.sheaf.IsFiniteType] {b : LineBundleClass Y} (hb : b.IsAmple) :
    ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ ⦃a : ℕ⦄, a₀ ≤ a →
      (LineBundleClass.mk
        (⟨I.reesAlgebra.obj.relativeProjTwistingSheaf 1, inferInstance⟩ :
          InvertibleSheaf I.blowup) *
        (LineBundleClass.pullback I.blowupToBase b) ^ a).IsAmple :=
  (I.isRelativelyAmple_blowup_twistingSheaf_one).exists_forall_ge_mul_pullback_pow_isAmple hb

end Scheme.IdealSheafData

end AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.projectiveLine

section RelativeWitnesses

variable (K : Type u) [Field K]

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)

/-- Over any field `K`, `[𝒪(1)] ∈ Pic(ℙ¹_K)` is relatively ample along `ℙ¹_K ↘ Spec K`. -/
theorem isRelativelyAmple_twistingSheaf_one :
    (LineBundleClass.mk
      (⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩ :
        InvertibleSheaf (projectiveLine K))).IsRelativelyAmple
      (projectiveLine K ↘ Spec (.of K)) :=
  (LineBundleClass.isRelativelyAmple_iff_isAmple_of_isAffine).mpr (isAmple_twistingSheaf_one K)

/-- Over any field `K`, the trivial class `1 = [𝒪] ∈ Pic(ℙ¹_K)` is not relatively ample along
`ℙ¹_K ↘ Spec K`. -/
theorem not_isRelativelyAmple_one :
    ¬ (1 : LineBundleClass (projectiveLine K)).IsRelativelyAmple
      (projectiveLine K ↘ Spec (.of K)) := by
  rw [LineBundleClass.isRelativelyAmple_iff_isAmple_of_isAffine]
  exact not_isAmple_one K

/-- Positive `[Nontrivial]` witness on `ℙ¹_ℚ`: `Pic(ℙ¹_ℚ)` is nontrivial and `[𝒪(1)]` is
relatively ample along `ℙ¹_ℚ ↘ Spec ℚ`. -/
theorem exists_isRelativelyAmple_projectiveLine_rat :
    Nontrivial (projectiveLine ℚ) ∧ Nontrivial (LineBundleClass (projectiveLine ℚ)) ∧
      ∃ a : LineBundleClass (projectiveLine ℚ),
        a.IsRelativelyAmple (projectiveLine ℚ ↘ Spec (.of ℚ)) :=
  ⟨inferInstance, inferInstance,
    LineBundleClass.mk
      ⟨Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) 1, inferInstance⟩,
    isRelativelyAmple_twistingSheaf_one ℚ⟩

/-- Negative `[Nontrivial]` witness on `ℙ¹_ℚ`: `1 = [𝒪] ∈ Pic(ℙ¹_ℚ)` is not relatively ample along
`ℙ¹_ℚ ↘ Spec ℚ`. -/
theorem exists_not_isRelativelyAmple_projectiveLine_rat :
    Nontrivial (projectiveLine ℚ) ∧ Nontrivial (LineBundleClass (projectiveLine ℚ)) ∧
      ∃ a : LineBundleClass (projectiveLine ℚ),
        ¬ a.IsRelativelyAmple (projectiveLine ℚ ↘ Spec (.of ℚ)) :=
  ⟨inferInstance, inferInstance, 1, not_isRelativelyAmple_one ℚ⟩

end RelativeWitnesses

end TauCeti.AlgebraicGeometry.projectiveLine

/-! ### Supported sheaf cohomology localization and stratum pushforward injectivity -/

namespace CategoryTheory.Sheaf

section SupportedLocalization

variable {X : TopCat.{u}} (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
  {T S : Closeds X}

/-- **Supported cohomology localization isomorphism (bijectivity form).** If `H_S^n(W, F) = 0` and
`H_S^{n+1}(W, F) = 0`, then restriction `H^n(W, F) →+ H^n(W \ S, F)` is bijective. -/
theorem bijective_cohomologyPresheaf_map_of_subsingleton_supportedH (S : Closeds X)
    (W : Opens X) (n : ℕ) [Subsingleton (F.supportedH S W n)]
    [Subsingleton (F.supportedH S W (n + 1))] :
    Function.Bijective (((F.cohomologyPresheaf n).map (S.complInclusion W).op).hom :
      F.H' n W →+ F.H' n (W ⊓ S.compl)) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨z, rfl⟩ :=
      (relativeH'.exact_toH'_cohomologyPresheaf_map F (S.complInclusion W) n x).mp hx
    rw [Subsingleton.elim z 0, map_zero]
  · exact (relativeH'.exact_cohomologyPresheaf_map_δ F (S.complInclusion W) (add_comm 1 n) y).mp
      (Subsingleton.elim _ 0)

/-- **Supported cohomology localization isomorphism (bundled `AddEquiv`).** When `H_S^n(W, F)` and
`H_S^{n+1}(W, F)` vanish, restriction induces an isomorphism of abelian groups
`H^n(W, F) ≃+ H^n(W \ S, F)`. -/
noncomputable def cohomologyPresheafMapAddEquivOfSubsingletonSupportedH (S : Closeds X)
    (W : Opens X) (n : ℕ) [Subsingleton (F.supportedH S W n)]
    [Subsingleton (F.supportedH S W (n + 1))] :
    F.H' n W ≃+ F.H' n (W ⊓ S.compl) :=
  AddEquiv.ofBijective (((F.cohomologyPresheaf n).map (S.complInclusion W).op).hom :
    F.H' n W →+ F.H' n (W ⊓ S.compl))
    (F.bijective_cohomologyPresheaf_map_of_subsingleton_supportedH S W n)

/-- Evaluation of `cohomologyPresheafMapAddEquivOfSubsingletonSupportedH` is the cohomology
restriction map `H^n(W, F) →+ H^n(W \ S, F)`. -/
@[simp, grind =]
theorem cohomologyPresheafMapAddEquivOfSubsingletonSupportedH_apply (S : Closeds X)
    (W : Opens X) (n : ℕ) [Subsingleton (F.supportedH S W n)]
    [Subsingleton (F.supportedH S W (n + 1))] (x : F.H' n W) :
    F.cohomologyPresheafMapAddEquivOfSubsingletonSupportedH S W n x =
      ((F.cohomologyPresheaf n).map (S.complInclusion W).op).hom x := by rfl

/-- **Supported cohomology vanishing from surjective restriction.** If restriction
`H^n(W, F) → H^n(W \ S, F)` is surjective and `H^{n+1}(W, F) = 0`, then `H_S^{n+1}(W, F) = 0`. -/
theorem subsingleton_supportedH_succ_of_surjective {S : Closeds X} {W : Opens X} {n : ℕ}
    (hsurj : Function.Surjective (((F.cohomologyPresheaf n).map (S.complInclusion W).op).hom :
      F.H' n W →+ F.H' n (W ⊓ S.compl)))
    [Subsingleton (F.H' (n + 1) W)] :
    Subsingleton (F.supportedH S W (n + 1)) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨y, rfl⟩ :=
    (relativeH'.exact_δ_toH' F (S.complInclusion W) (add_comm 1 n) x).mp (Subsingleton.elim _ 0)
  obtain ⟨z, rfl⟩ := hsurj y
  exact (relativeH'.exact_cohomologyPresheaf_map_δ F (S.complInclusion W)
    (add_comm 1 n)).apply_apply_eq_zero z

/-- **Nested-support pushforward injectivity.** For closed subsets `T ≤ S` in `X`, if
`H_S^m(W \ T, F) = 0`, then the support-enlargement homomorphism
`H_T^{m+1}(W, F) →+ H_S^{m+1}(W, F)` is injective. -/
theorem supportedHMap_succ_injective_of_subsingleton (hTS : T ≤ S) (W : Opens X) (m : ℕ)
    [Subsingleton (F.supportedH S (W ⊓ T.compl) m)] :
    Function.Injective (F.supportedHMap hTS W (m + 1)) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := (F.exact_supportedHδ_supportedHMap hTS W (add_comm 1 m) x).mp hx
  rw [Subsingleton.elim y 0, map_zero]

end SupportedLocalization

end CategoryTheory.Sheaf

/-! ### Stratified Lefschetz properties, analytified localization, and quadric sharpness -/

namespace AlgebraicGeometry

section StratifiedLefschetz

open AlgebraicTopology MonoidalCategory

local notation3 "ℤₘ" => ModuleCat.of ℤ ℤ

/-- A proper continuous map `j : X ⟶ Y` satisfies the **complement Lefschetz property** of
ambient dimension `N` if its pullback on compactly supported integral singular cohomology
`j^* : H_c^k(Y; ℤ) ⟶ H_c^k(X; ℤ)` is bijective for every `k : ℕ` with `k + 1 < N`. -/
def HasComplementLefschetz (N : ℕ) {X Y : TopCat.{0}} (j : X ⟶ Y) (hj : IsProperMap j) : Prop :=
  ∀ ⦃k : ℕ⦄, k + 1 < N →
    Function.Bijective
      (TopCat.compactSupportCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ) j hj k)

/-- Definitional expansion of `AlgebraicGeometry.HasComplementLefschetz`. -/
theorem hasComplementLefschetz_def (N : ℕ) {X Y : TopCat.{0}} (j : X ⟶ Y) (hj : IsProperMap j) :
    HasComplementLefschetz N j hj =
      ∀ ⦃k : ℕ⦄, k + 1 < N →
        Function.Bijective
          (TopCat.compactSupportCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ) j hj k) := by
  rfl

/-- Unpacking characterization of `AlgebraicGeometry.HasComplementLefschetz`. -/
@[grind =]
theorem hasComplementLefschetz_iff {N : ℕ} {X Y : TopCat.{0}} {j : X ⟶ Y} {hj : IsProperMap j} :
    HasComplementLefschetz N j hj ↔
      ∀ ⦃k : ℕ⦄, k + 1 < N →
        Function.Bijective
          (TopCat.compactSupportCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ) j hj k) :=
  Iff.rfl

/-- Below ambient dimension `N` (`k + 1 < N`), `HasComplementLefschetz N j hj` promotes
`j^* : H_c^k(Y; ℤ) ⟶ H_c^k(X; ℤ)` to an additive equivalence. -/
noncomputable def compactSupportCohomologyAddEquivOfHasComplementLefschetz {N : ℕ}
    {X Y : TopCat.{0}} {j : X ⟶ Y} {hj : IsProperMap j} (hLef : HasComplementLefschetz N j hj)
    {k : ℕ} (hk : k + 1 < N) :
    Y.compactSupportCohomology ℤₘ ℤ ℤₘ k ≃+ X.compactSupportCohomology ℤₘ ℤ ℤₘ k :=
  AddEquiv.ofBijective
    (TopCat.compactSupportCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ) j hj k).hom.toAddMonoidHom
    (hLef hk)

/-- **Complement Lefschetz vanishing transfer.** If `j : X ⟶ Y` satisfies
`HasComplementLefschetz N j hj` and `H_c^k(Y; ℤ)` vanishes in degree `k + 1 < N`, then
`H_c^k(X; ℤ)` also vanishes. -/
theorem subsingleton_compactSupportCohomology_of_hasComplementLefschetz {N : ℕ}
    {X Y : TopCat.{0}} {j : X ⟶ Y} {hj : IsProperMap j} (hLef : HasComplementLefschetz N j hj)
    {k : ℕ} (hk : k + 1 < N) [Subsingleton (Y.compactSupportCohomology ℤₘ ℤ ℤₘ k)] :
    Subsingleton (X.compactSupportCohomology ℤₘ ℤ ℤₘ k) :=
  (compactSupportCohomologyAddEquivOfHasComplementLefschetz hLef hk).symm.injective.subsingleton

/-- Categorical `IsZero` transfer for `HasComplementLefschetz` in degrees `k + 1 < N`. -/
theorem isZero_compactSupportCohomology_of_hasComplementLefschetz {N : ℕ}
    {X Y : TopCat.{0}} {j : X ⟶ Y} {hj : IsProperMap j} (hLef : HasComplementLefschetz N j hj)
    {k : ℕ} (hk : k + 1 < N) (hY : Limits.IsZero (Y.compactSupportCohomology ℤₘ ℤ ℤₘ k)) :
    Limits.IsZero (X.compactSupportCohomology ℤₘ ℤ ℤₘ k) := by
  have : Subsingleton (Y.compactSupportCohomology ℤₘ ℤ ℤₘ k) :=
    ModuleCat.subsingleton_of_isZero hY
  have : Subsingleton (X.compactSupportCohomology ℤₘ ℤ ℤₘ k) :=
    subsingleton_compactSupportCohomology_of_hasComplementLefschetz hLef hk
  exact ModuleCat.isZero_of_subsingleton _

/-- A continuous map `f : X ⟶ Y` satisfies the **section Lefschetz property** of section
dimension `d` in ambient dimension `N` if `d ≤ N` and its pushforward on integral singular
homology `f_* : H_k(X; ℤ) ⟶ H_k(Y; ℤ)` is bijective for every `k < d`. -/
def HasSectionLefschetz (N d : ℕ) {X Y : TopCat.{0}} (f : X ⟶ Y) : Prop :=
  d ≤ N ∧ ∀ ⦃k : ℕ⦄, k < d →
    Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).map f)

/-- Definitional expansion of `AlgebraicGeometry.HasSectionLefschetz`. -/
theorem hasSectionLefschetz_def (N d : ℕ) {X Y : TopCat.{0}} (f : X ⟶ Y) :
    HasSectionLefschetz N d f =
      (d ≤ N ∧ ∀ ⦃k : ℕ⦄, k < d →
        Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).map f)) := by
  rfl

/-- Unpacking characterization of `AlgebraicGeometry.HasSectionLefschetz`. -/
@[grind =]
theorem hasSectionLefschetz_iff {N d : ℕ} {X Y : TopCat.{0}} {f : X ⟶ Y} :
    HasSectionLefschetz N d f ↔
      d ≤ N ∧ ∀ ⦃k : ℕ⦄, k < d →
        Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).map f) :=
  Iff.rfl

/-- **Sub-middle section kernel vanishing.** If `f : X ⟶ Y` satisfies `HasSectionLefschetz N d f`,
then `ker(f_* : H_k(X; ℤ) →+ H_k(Y; ℤ)) = ⊥` for every degree `k < d`. -/
theorem ker_eq_bot_of_hasSectionLefschetz {N d : ℕ} {X Y : TopCat.{0}} {f : X ⟶ Y}
    (hSec : HasSectionLefschetz N d f) {k : ℕ} (hk : k < d) :
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).map f).hom.toAddMonoidHom).ker =
      ⊥ :=
  (AddMonoidHom.ker_eq_bot_iff _).mpr (hSec.2 hk).injective

/-- **Sub-middle cycle-class rigidity.** If `f : X ⟶ Y` satisfies `HasSectionLefschetz N d f`,
any two classes `c₁, c₂ ∈ H_{2r}(X; ℤ)` in even degree `2 * r < d` with equal pushforward in
`H_{2r}(Y; ℤ)` are equal. -/
theorem eq_of_pushforward_eq_of_two_mul_lt {N d r : ℕ} {X Y : TopCat.{0}} {f : X ⟶ Y}
    (hSec : HasSectionLefschetz N d f) (hr : 2 * r < d)
    {c₁ c₂ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * r)).obj ℤₘ).obj X}
    (heq : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * r)).obj ℤₘ).map f c₁ =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * r)).obj ℤₘ).map f c₂) :
    c₁ = c₂ :=
  (hSec.2 hr).injective heq

/-- **Relative homology vanishing from section Lefschetz.** For a topological pair `P : TopPair`,
if `P.map : P.snd ⟶ P.fst` satisfies `HasSectionLefschetz N d P.map`, then the relative integral
singular homology `H_k(P.fst, P.snd; ℤ)` vanishes for every `k < d`. -/
theorem isZero_relative_singularHomology_of_hasSectionLefschetz {N d : ℕ} (P : TopPair.{0})
    (hSec : HasSectionLefschetz N d P.map) {k : ℕ} (hk : k < d) :
    Limits.IsZero (P.singularHomology (C := ModuleCat.{0} ℤ) ℤₘ k) := by
  cases k with
  | zero =>
    have he : Epi (SSet.homologyMap (TopCat.toSSet.map P.map) ℤₘ 0) :=
      (ModuleCat.epi_iff_surjective _).mpr (hSec.2 hk).surjective
    exact P.isZero_singularHomology_zero_of_epi ℤₘ he
  | succ m =>
    have he : Epi (SSet.homologyMap (TopCat.toSSet.map P.map) ℤₘ (m + 1)) :=
      (ModuleCat.epi_iff_surjective _).mpr (hSec.2 hk).surjective
    have hm : Mono (SSet.homologyMap (TopCat.toSSet.map P.map) ℤₘ m) :=
      (ModuleCat.mono_iff_injective _).mpr (hSec.2 (Nat.lt_of_succ_lt hk)).injective
    exact P.isZero_singularHomology_of_epi_of_mono ℤₘ rfl he hm

/-- **Section Lefschetz from relative homology vanishing.** For a topological pair `P : TopPair`
with `d ≤ N`, if `H_k(P.fst, P.snd; ℤ) = 0` for all `k ≤ d`, then `P.map` satisfies
`HasSectionLefschetz N d P.map`. -/
theorem hasSectionLefschetz_of_isZero_relative_singularHomology {N d : ℕ} (P : TopPair.{0})
    (hdN : d ≤ N)
    (hrel : ∀ ⦃k : ℕ⦄, k ≤ d → Limits.IsZero (P.singularHomology (C := ModuleCat.{0} ℤ) ℤₘ k)) :
    HasSectionLefschetz N d P.map := by
  refine ⟨hdN, fun k hk ↦ ?_⟩
  have hIso : IsIso (SSet.homologyMap (TopCat.toSSet.map P.map) ℤₘ k) :=
    P.isIso_homologyMap_map_of_isZero ℤₘ (hrel hk) (hrel hk.le)
  exact (ConcreteCategory.isIso_iff_bijective _).mp hIso

/-! #### Analytified closed-immersion localization and Borel–Moore pushforward -/

section AnalytifiedLocalization

variable {T Y : Scheme.{0}} [T.Over (Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
  (i : T ⟶ Y) [i.IsOver (Spec (.of ℂ))] [IsClosedImmersion i]

/-- The continuous map `T^{an} ⟶ Y^{an}` in `TopCat` induced by a closed immersion `i : T ⟶ Y`
of `ℂ`-schemes. -/
@[expose] noncomputable def closedImmersionAnalytificationHom :
    TopCat.of (T.Analytification ℂ) ⟶ TopCat.of (Y.Analytification ℂ) :=
  TopCat.ofHom ⟨i.analytificationMap (K := ℂ), i.continuous_analytificationMap (K := ℂ)⟩

/-- A closed immersion `i : T ⟶ Y` of `ℂ`-schemes induces a closed topological embedding on
complex analytifications. -/
theorem isClosedEmbedding_closedImmersionAnalytificationHom :
    Topology.IsClosedEmbedding (closedImmersionAnalytificationHom i) :=
  i.isClosedEmbedding_analytificationMap (K := ℂ)

/-- A closed immersion `i : T ⟶ Y` of `ℂ`-schemes induces a proper map on complex
analytifications. -/
theorem isProperMap_closedImmersionAnalytificationHom :
    IsProperMap (closedImmersionAnalytificationHom i) :=
  (isClosedEmbedding_closedImmersionAnalytificationHom i).isProperMap

/-- The topological pair `(Y^{an}, T^{an})` attached to a closed immersion `i : T ⟶ Y` of
`ℂ`-schemes. -/
@[expose] noncomputable def closedImmersionTopPair : TopPair.{0} :=
  TopPair.of (closedImmersionAnalytificationHom i)
    (isClosedEmbedding_closedImmersionAnalytificationHom i).isEmbedding

/-- **Exactness of the relative singular homology localization sequence**
`H_{k+1}(X, A; ℤ) → H_k(A; ℤ) → H_k(X; ℤ)` for any topological pair `P = (X, A)`. -/
theorem exact_singularHomologyδ_pushforward (P : TopPair.{0}) (k : ℕ) :
    Function.Exact
      (P.singularHomologyδ (A := ModuleCat.{0} ℤ) ℤₘ (k + 1) k)
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).map P.map) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (P.singularHomology_exact_subspace (A := ModuleCat.{0} ℤ) ℤₘ (k + 1) k)

/-- **Exactness of the analytified closed-immersion localization sequence**
`H_{k+1}(Y^{an}, T^{an}; ℤ) → H_k(T^{an}; ℤ) → H_k(Y^{an}; ℤ)` for any closed immersion
`i : T ⟶ Y` of `ℂ`-schemes. -/
theorem exact_closedImmersion_singularHomologyδ_pushforward (k : ℕ) :
    Function.Exact
      ((closedImmersionTopPair i).singularHomologyδ (A := ModuleCat.{0} ℤ) ℤₘ (k + 1) k)
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).map
        (closedImmersionAnalytificationHom i)) :=
  exact_singularHomologyδ_pushforward (closedImmersionTopPair i) k

/-- For any topological pair `P = (X, A)`, vanishing of `H_{k+1}(X, A; ℤ)` forces the homology
pushforward `H_k(A; ℤ) ⟶ H_k(X; ℤ)` to be injective. -/
theorem injective_pushforward_of_subsingleton_relative (P : TopPair.{0}) (k : ℕ)
    [Subsingleton ((P.singularHomology (C := ModuleCat.{0} ℤ) ℤₘ (k + 1) : ModuleCat.{0} ℤ))] :
    Function.Injective (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).map P.map) := by
  have : Mono (SSet.homologyMap (TopCat.toSSet.map P.map) ℤₘ k) :=
    P.mono_homologyMap_map_of_isZero ℤₘ (ModuleCat.isZero_of_subsingleton _)
  exact (ModuleCat.mono_iff_injective _).mp this

/-- For any closed immersion `i : T ⟶ Y` of `ℂ`-schemes, vanishing of `H_{k+1}(Y^{an}, T^{an}; ℤ)`
forces the singular homology pushforward `H_k(T^{an}; ℤ) ⟶ H_k(Y^{an}; ℤ)` to be injective. -/
theorem injective_closedImmersion_pushforward_of_subsingleton_relative (k : ℕ)
    [Subsingleton (((closedImmersionTopPair i).singularHomology (C := ModuleCat.{0} ℤ) ℤₘ
      (k + 1) : ModuleCat.{0} ℤ))] :
    Function.Injective (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).map
      (closedImmersionAnalytificationHom i)) :=
  injective_pushforward_of_subsingleton_relative (closedImmersionTopPair i) k

/-- **Linear independence of pushed-forward integral homology bases.** Along any closed immersion
`i : T ⟶ Y` of `ℂ`-schemes, if `H_{k+1}(Y^{an}, T^{an}; ℤ)` vanishes, then pushing forward any
`ℤ`-basis `b` of `H_k(T^{an}; ℤ)` produces a `ℤ`-linearly independent family in `H_k(Y^{an}; ℤ)`. -/
theorem linearIndependent_pushforward_basis (k : ℕ)
    [Subsingleton (((closedImmersionTopPair i).singularHomology (C := ModuleCat.{0} ℤ) ℤₘ
      (k + 1) : ModuleCat.{0} ℤ))]
    {ι : Type*}
    (b : Module.Basis ι ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).obj
      (TopCat.of (T.Analytification ℂ)))) :
    LinearIndependent ℤ
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).map
        (closedImmersionAnalytificationHom i)).hom ∘ b) :=
  b.linearIndependent.map' _ <|
    LinearMap.ker_eq_bot.mpr <|
      injective_closedImmersion_pushforward_of_subsingleton_relative i k

/-- Distinct basis elements `b α` and `b β` (`α ≠ β`) of `H_k(T^{an}; ℤ)` have nonzero
pushed-forward difference in `H_k(Y^{an}; ℤ)` whenever `H_{k+1}(Y^{an}, T^{an}; ℤ)` vanishes. -/
theorem pushforward_basis_sub_ne_zero (k : ℕ)
    [Subsingleton (((closedImmersionTopPair i).singularHomology (C := ModuleCat.{0} ℤ) ℤₘ
      (k + 1) : ModuleCat.{0} ℤ))]
    {ι : Type*}
    (b : Module.Basis ι ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).obj
      (TopCat.of (T.Analytification ℂ)))) {α β : ι} (hαβ : α ≠ β) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).map
      (closedImmersionAnalytificationHom i) (b α - b β) ≠ 0 := by
  have hinj := injective_closedImmersion_pushforward_of_subsingleton_relative i k
  intro hzero
  have hbeq : b α = b β := sub_eq_zero.mp (hinj (hzero.trans (map_zero _).symm))
  exact hαβ (b.injective hbeq)

/-- **Borel–Moore pushforward injectivity for compact analytifications.** For a closed immersion
`i : T ⟶ Y` of `ℂ`-schemes whose complex analytifications are compact (in particular, projective
`ℂ`-schemes), vanishing of `H_{k+1}(Y^{an}, T^{an}; ℤ)` forces the genuine Borel–Moore homology
pushforward `i_*^{BM} : H_k^{BM}(T^{an}; ℤ) ⟶ H_k^{BM}(Y^{an}; ℤ)` to be injective. -/
theorem injective_borelMooreHomologyMap_of_subsingleton_relative (k : ℕ)
    [CompactSpace (T.Analytification ℂ)] [CompactSpace (Y.Analytification ℂ)]
    [Subsingleton (((closedImmersionTopPair i).singularHomology (C := ModuleCat.{0} ℤ) ℤₘ
      (k + 1) : ModuleCat.{0} ℤ))] :
    Function.Injective (TauCeti.LocalCoefficientSystem.borelMooreHomologyMap
      (closedImmersionAnalytificationHom i)
      (isProperMap_closedImmersionAnalytificationHom i)
      ((TauCeti.LocalCoefficientSystem.constantFunctor
        (TopCat.of (Y.Analytification ℂ))).obj ℤₘ) k) := by
  let f := closedImmersionAnalytificationHom i
  let hf := isProperMap_closedImmersionAnalytificationHom i
  let L := (TauCeti.LocalCoefficientSystem.constantFunctor
    (TopCat.of (Y.Analytification ℂ))).obj ℤₘ
  let eSrc := TauCeti.LocalCoefficientSystem.twistedHomologyIsoBorelMooreHomology
    ((TauCeti.LocalCoefficientSystem.pullback f.hom).obj L) k
  let eTgt := TauCeti.LocalCoefficientSystem.twistedHomologyIsoBorelMooreHomology L k
  have hchain :
      eSrc.hom ≫ TauCeti.LocalCoefficientSystem.borelMooreHomologyMap f hf L k =
      TauCeti.LocalCoefficientSystem.twistedHomologyMap f L k ≫ eTgt.hom := by
    simp only [eSrc, eTgt, TauCeti.LocalCoefficientSystem.twistedHomologyIsoBorelMooreHomology_hom]
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      TauCeti.LocalCoefficientSystem.toLocallyFiniteChainComplex_comp_locallyFiniteChainComplexMap]
  have hconst :=
    TauCeti.LocalCoefficientSystem.twistedHomologyConstantIso_hom_space_naturality f ℤₘ k
  have hmonoSing : Mono (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).map f) :=
    (ModuleCat.mono_iff_injective _).mpr
      (injective_closedImmersion_pushforward_of_subsingleton_relative i k)
  have hmonoTw : Mono (TauCeti.LocalCoefficientSystem.twistedHomologyMap f L k) := by
    have hcoeffIso : IsIso (TauCeti.LocalCoefficientSystem.twistedHomologyCoefficientMap
        (TauCeti.LocalCoefficientSystem.pullbackConstantIso f.hom ℤₘ).hom k) := by
      let e := TauCeti.LocalCoefficientSystem.pullbackConstantIso f.hom ℤₘ
      refine ⟨TauCeti.LocalCoefficientSystem.twistedHomologyCoefficientMap e.inv k, ?_, ?_⟩
      · rw [← TauCeti.LocalCoefficientSystem.twistedHomologyCoefficientMap_comp,
          Iso.hom_inv_id, TauCeti.LocalCoefficientSystem.twistedHomologyCoefficientMap_id]
      · rw [← TauCeti.LocalCoefficientSystem.twistedHomologyCoefficientMap_comp,
          Iso.inv_hom_id, TauCeti.LocalCoefficientSystem.twistedHomologyCoefficientMap_id]
    have hcompMono : Mono (TauCeti.LocalCoefficientSystem.twistedHomologyMap f L k ≫
        (TauCeti.LocalCoefficientSystem.twistedHomologyConstantIso
          (TopCat.of (Y.Analytification ℂ)) ℤₘ k).hom) := by
      rw [hconst]
      infer_instance
    exact mono_of_mono _ (TauCeti.LocalCoefficientSystem.twistedHomologyConstantIso
      (TopCat.of (Y.Analytification ℂ)) ℤₘ k).hom
  have hcompMono :
      Mono (eSrc.hom ≫ TauCeti.LocalCoefficientSystem.borelMooreHomologyMap f hf L k) := by
    rw [hchain]
    infer_instance
  have hmonoBM : Mono (TauCeti.LocalCoefficientSystem.borelMooreHomologyMap f hf L k) := by
    have hfac :
        eSrc.inv ≫ eSrc.hom ≫ TauCeti.LocalCoefficientSystem.borelMooreHomologyMap f hf L k =
        TauCeti.LocalCoefficientSystem.borelMooreHomologyMap f hf L k := by
      rw [Iso.inv_hom_id_assoc]
    rw [← hfac]
    infer_instance
  exact (ModuleCat.mono_iff_injective _).mp hmonoBM

end AnalytifiedLocalization

/-! #### Smooth quadric surface `ℂℙ¹ × ℂℙ¹ ↪ ℂℙ³` and middle-dimension sharpness -/

section SmoothQuadricSharpness

open TauCeti

/-- The smooth quadric embedding `quadricSegreEmbedding : ℂℙ¹ × ℂℙ¹ ↪ ℂℙ³` satisfies the section
Lefschetz property `HasSectionLefschetz 3 2` (bijective on `H_0` and `H_1`). -/
theorem hasSectionLefschetz_quadricSegreEmbedding :
    HasSectionLefschetz 3 2 quadricSegreEmbedding :=
  ⟨by decide, fun _ hk ↦ quadricSegre_singularHomology_bijective hk⟩

/-- The smooth quadric embedding `quadricSegreEmbedding : ℂℙ¹ × ℂℙ¹ ↪ ℂℙ³` satisfies the
complement Lefschetz property `HasComplementLefschetz 3` (bijective on `H_c^0` and `H_c^1`). -/
theorem hasComplementLefschetz_quadricSegreEmbedding :
    HasComplementLefschetz 3 quadricSegreEmbedding isProperMap_quadricSegreEmbedding :=
  fun _ hk ↦ quadricSegre_compactSupportCohomology_bijective hk

/-- **Middle-dimension sharpness at `2r = d = 2 ≤ N = 3` on the smooth quadric surface
`ℂℙ¹ × ℂℙ¹ ↪ ℂℙ³`.** The Segre closed embedding `quadricSegreEmbedding` satisfies both
`HasComplementLefschetz 3` and `HasSectionLefschetz 3 2`, yet its degree-`2` integral singular
homology pushforward `H_2(ℂℙ¹ × ℂℙ¹; ℤ) ⟶ H_2(ℂℙ³; ℤ)` fails injectivity: under genuine
identifications `eSec₂ : (ℤ × ℤ) ≃+ H_2(ℂℙ¹ × ℂℙ¹; ℤ)` and `eAmb₂ : H_2(ℂℙ³; ℤ) ≃+ ℤ`, it sends
`(a, b) ↦ a + b`, mapping the two distinct ruling classes `eSec₂ (1, 0) ≠ eSec₂ (0, 1)` to the
same ambient line class `1`. -/
theorem exists_quadric_middle_dimension_sharpness :
    HasComplementLefschetz 3 quadricSegreEmbedding isProperMap_quadricSegreEmbedding ∧
      HasSectionLefschetz 3 2 quadricSegreEmbedding ∧
      ¬ Function.Injective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).map
        quadricSegreEmbedding) ∧
      ∃ (eSec₂ : (ℤ × ℤ) ≃+
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).obj
            (TopCat.of (ComplexProjectiveSpace 1 × ComplexProjectiveSpace 1)))
        (eAmb₂ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).obj
            (TopCat.of (ComplexProjectiveSpace 3)) ≃+ ℤ),
        (∀ a b : ℤ, eAmb₂ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).map
          quadricSegreEmbedding (eSec₂ (a, b))) = a + b) ∧
        eSec₂ (1, 0) ≠ eSec₂ (0, 1) ∧
        eAmb₂ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).map
          quadricSegreEmbedding (eSec₂ (1, 0))) = 1 ∧
        eAmb₂ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).map
          quadricSegreEmbedding (eSec₂ (0, 1))) = 1 ∧
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).map
          quadricSegreEmbedding (eSec₂ (1, 0)) =
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).map
          quadricSegreEmbedding (eSec₂ (0, 1)) :=
  ⟨hasComplementLefschetz_quadricSegreEmbedding, hasSectionLefschetz_quadricSegreEmbedding,
    quadricSegre_middle_dimension_sharpness_core⟩

end SmoothQuadricSharpness

/-! #### Concrete `ℙ¹_ℂ` localization witnesses along `infinitySection ℂ` -/

section ProjectiveLineWitnesses

/-- `TauCeti.AlgebraicGeometry.projectiveLine.infinitySection ℂ` is a morphism over `Spec ℂ`. -/
instance instIsOverInfinitySectionComplex :
    Scheme.Hom.IsOver (TauCeti.AlgebraicGeometry.projectiveLine.infinitySection ℂ)
      (Spec (.of ℂ)) where
  comp_over := by
    rw [TauCeti.AlgebraicGeometry.projectiveLine.infinitySection_over ℂ]
    simp [specOverSpec_over]

private noncomputable def projectiveLineComplexHomeomorph :
    (TauCeti.AlgebraicGeometry.projectiveLine ℂ).Analytification ℂ ≃ₜ
      TauCeti.ComplexProjectiveSpace 1 :=
  (Scheme.Iso.analytificationHomeomorph
      (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun ℂ (Fin 2)))).trans
    (complexProjectiveSpaceAnalytificationHomeomorph 1)

private lemma pathConnectedSpace_spec_complex :
    PathConnectedSpace ((Spec (.of ℂ)).Analytification ℂ) := by
  let x₀ : (Spec (.of ℂ)).Analytification ℂ :=
    Spec.analytificationEquivAlgHom.symm (AlgHom.id ℂ ℂ)
  have : Subsingleton ((Spec (.of ℂ)).Analytification ℂ) :=
    Spec.analytificationEquivAlgHom.injective.subsingleton
  exact ⟨⟨x₀⟩, fun x y ↦ by rw [Subsingleton.elim x y]⟩

private lemma pathConnectedSpace_projectiveLine_complex :
    PathConnectedSpace ((TauCeti.AlgebraicGeometry.projectiveLine ℂ).Analytification ℂ) :=
  projectiveLineComplexHomeomorph.symm.surjective.pathConnectedSpace
    projectiveLineComplexHomeomorph.symm.continuous

private lemma bijective_singularHomologyZero_of_pathConnected' {X Y : TopCat.{0}}
    [PathConnectedSpace X] [PathConnectedSpace Y] (f : X ⟶ Y) :
    Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj ℤₘ).map f) := by
  have hcomp := TauCeti.singularHomologyMap_singularHomology₀ε (C := ModuleCat.{0} ℤ) ℤₘ f
  have hcompIso : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj ℤₘ).map f ≫
      Y.singularHomology₀ε ℤₘ) := by
    rw [hcomp]
    infer_instance
  have hIso : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj ℤₘ).map f) :=
    IsIso.of_isIso_comp_right _ (Y.singularHomology₀ε ℤₘ)
  exact (ConcreteCategory.isIso_iff_bijective _).mp hIso

/-- **Concrete `ℙ¹_ℂ` localization witness (`k = 0`).** Along the genuine closed immersion
`i = infinitySection ℂ : Spec ℂ ⟶ ℙ¹_ℂ`, the relative homology groups `H_0(ℙ¹_ℂ^{an}, {∞}; ℤ)`
and `H_1(ℙ¹_ℂ^{an}, {∞}; ℤ)` both vanish and `i_* : H_0(Spec ℂ^{an}; ℤ) ⟶ H_0(ℙ¹_ℂ^{an}; ℤ)` is
bijective (hence injective by `injective_closedImmersion_pushforward_of_subsingleton_relative`). -/
theorem infinitySection_complex_localization_zero :
    Limits.IsZero ((closedImmersionTopPair
        (TauCeti.AlgebraicGeometry.projectiveLine.infinitySection ℂ)).singularHomology
          (C := ModuleCat.{0} ℤ) ℤₘ 0) ∧
      Limits.IsZero ((closedImmersionTopPair
        (TauCeti.AlgebraicGeometry.projectiveLine.infinitySection ℂ)).singularHomology
          (C := ModuleCat.{0} ℤ) ℤₘ 1) ∧
      Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj ℤₘ).map
        (closedImmersionAnalytificationHom
          (TauCeti.AlgebraicGeometry.projectiveLine.infinitySection ℂ))) := by
  let i := TauCeti.AlgebraicGeometry.projectiveLine.infinitySection ℂ
  let P := closedImmersionTopPair i
  have := pathConnectedSpace_spec_complex
  have := pathConnectedSpace_projectiveLine_complex
  have h0bij : Function.Bijective
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj ℤₘ).map
        (closedImmersionAnalytificationHom i)) :=
    bijective_singularHomologyZero_of_pathConnected' (closedImmersionAnalytificationHom i)
  have h0zero : Limits.IsZero (P.singularHomology (C := ModuleCat.{0} ℤ) ℤₘ 0) :=
    P.isZero_singularHomology_zero_of_epi ℤₘ ((ModuleCat.epi_iff_surjective _).mpr h0bij.surjective)
  have h1amb : Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj ℤₘ).obj
      (TopCat.of ((TauCeti.AlgebraicGeometry.projectiveLine ℂ).Analytification ℂ))) :=
    (TauCeti.ComplexProjectiveSpace.isZero_singularHomology_of_odd (n := 1) ℤₘ ⟨0, rfl⟩).of_iso
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj ℤₘ).mapIso
        (TopCat.isoOfHomeo projectiveLineComplexHomeomorph))
  have h1epi : Epi (SSet.homologyMap (TopCat.toSSet.map P.map) ℤₘ 1) := by
    have : Subsingleton (((TopCat.toSSet.obj P.fst).homology
        (C := ModuleCat.{0} ℤ) ℤₘ 1 : ModuleCat.{0} ℤ)) :=
      ModuleCat.subsingleton_of_isZero h1amb
    exact (ModuleCat.epi_iff_surjective _).mpr fun y ↦ ⟨0, Subsingleton.elim _ y⟩
  have h0mono : Mono (SSet.homologyMap (TopCat.toSSet.map P.map) ℤₘ 0) :=
    (ModuleCat.mono_iff_injective _).mpr h0bij.injective
  have h1zero : Limits.IsZero (P.singularHomology (C := ModuleCat.{0} ℤ) ℤₘ 1) :=
    P.isZero_singularHomology_of_epi_of_mono ℤₘ rfl h1epi h0mono
  exact ⟨h0zero, h1zero, h0bij⟩

/-- **Concrete `ℙ¹_ℂ` non-vanishing witness (`k = 2`).** Along
`i = infinitySection ℂ : Spec ℂ ⟶ ℙ¹_ℂ`, the fundamental class of `ℙ¹_ℂ` produces a nontrivial
relative group `H_2(ℙ¹_ℂ^{an}, {∞}; ℤ)` and the pushforward
`i_* : H_2(Spec ℂ^{an}; ℤ) ⟶ H_2(ℙ¹_ℂ^{an}; ℤ)` is not surjective. -/
theorem infinitySection_complex_not_surjective_two :
    Nontrivial (((closedImmersionTopPair
        (TauCeti.AlgebraicGeometry.projectiveLine.infinitySection ℂ)).singularHomology
          (C := ModuleCat.{0} ℤ) ℤₘ 2 : ModuleCat.{0} ℤ)) ∧
      ¬ Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).map
        (closedImmersionAnalytificationHom
          (TauCeti.AlgebraicGeometry.projectiveLine.infinitySection ℂ))) := by
  let i := TauCeti.AlgebraicGeometry.projectiveLine.infinitySection ℂ
  let P := closedImmersionTopPair i
  have : Nonempty ((Spec (.of ℂ)).Analytification ℂ) :=
    ⟨Spec.analytificationEquivAlgHom.symm (AlgHom.id ℂ ℂ)⟩
  have : Subsingleton ((Spec (.of ℂ)).Analytification ℂ) :=
    Spec.analytificationEquivAlgHom.injective.subsingleton
  let ePt : TopCat.of ((Spec (.of ℂ)).Analytification ℂ) ≅
      TopCat.of (TauCeti.ComplexProjectiveSpace 0) :=
    TopCat.isoOfHomeo
      { toFun := fun _ ↦ Classical.arbitrary _
        invFun := fun _ ↦ Classical.arbitrary _
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const }
  have hsrcZero : Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).obj
      (TopCat.of ((Spec (.of ℂ)).Analytification ℂ))) :=
    (TauCeti.ComplexProjectiveSpace.isZero_singularHomology_of_lt (n := 0) ℤₘ (by decide)).of_iso
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).mapIso ePt)
  have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).obj P.snd) :=
    ModuleCat.subsingleton_of_isZero hsrcZero
  let eAmb : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).obj
      (TopCat.of ((TauCeti.AlgebraicGeometry.projectiveLine ℂ).Analytification ℂ)) ≅ ℤₘ :=
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).mapIso
      (TopCat.isoOfHomeo projectiveLineComplexHomeomorph)) ≪≫
    TauCeti.ComplexProjectiveSpace.singularHomologyIso (n := 1) (A := ModuleCat.{0} ℤ) ℤₘ
      (i := 1) le_rfl
  have hnotSurj : ¬ Function.Surjective
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).map
        (closedImmersionAnalytificationHom i)) := by
    intro hsurj
    obtain ⟨x, hx⟩ := hsurj (eAmb.inv (1 : ℤ))
    have h0 : eAmb.inv (1 : ℤ) = 0 := by
      rw [← hx, Subsingleton.elim x 0, map_zero]
    have h1 : (1 : ℤ) = 0 := by
      have := congrArg eAmb.hom h0
      simp at this
    exact one_ne_zero h1
  have hrelNontriv : Nontrivial ((P.singularHomology (C := ModuleCat.{0} ℤ) ℤₘ 2 :
      ModuleCat.{0} ℤ)) := by
    by_contra hnot
    have : Subsingleton ((P.singularHomology (C := ModuleCat.{0} ℤ) ℤₘ 2 : ModuleCat.{0} ℤ)) :=
      not_nontrivial_iff_subsingleton.mp hnot
    have hepi : Epi (SSet.homologyMap (TopCat.toSSet.map P.map) ℤₘ 2) :=
      P.epi_homologyMap_map_of_isZero ℤₘ (ModuleCat.isZero_of_subsingleton _)
    exact hnotSurj ((ModuleCat.epi_iff_surjective _).mp hepi)
  exact ⟨hrelNontriv, hnotSurj⟩

end ProjectiveLineWitnesses

end StratifiedLefschetz

end AlgebraicGeometry

end
