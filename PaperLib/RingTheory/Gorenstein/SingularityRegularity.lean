/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.MatrixFactorization.Singularity.Orlov
public import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Functor
public import TauCeti.Algebra.Homology.GorensteinProjective.Buchweitz
public import TauCeti.RingTheory.QuotSMulTop
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

import PaperLib.AlgebraicGeometry.DerivedCategory.RegularSingularity
import PaperLib.RingTheory.Gorenstein.Ischebeck
import TauCeti.RingTheory.Flat.NonZeroDivisors
import TauCeti.RingTheory.Regular.ProjectiveDimension

/-!
# Singularity-category criteria for Iwanaga--Gorenstein and regular local rings

This file develops the reduction of Gorenstein-projective modules modulo a nonzerodivisor, the
projectivity of Gorenstein-projective modules of finite projective dimension, the converse of
Buchweitz's theorem detecting the Iwanaga--Gorenstein property from the singularity category, and
regularity detection for a local ring from its hypersurface singularity category, all proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `TauCeti.IsGorensteinProjective.extendScalars_quotient_span_singleton`: reduction modulo a
  nonzerodivisor via `ModuleCat.extendScalars` preserves Gorenstein-projectivity.
* `TauCeti.IsGorensteinProjective.quotSMulTop`: reduction `G ⧸ ω G` modulo a nonzerodivisor
  preserves Gorenstein-projectivity.
* `TauCeti.IsGorensteinProjective.projective_of_hasProjectiveDimensionLE_of_small`: a
  Gorenstein-projective module of finite projective dimension is projective.
* `TauCeti.IsGorensteinProjective.projective_of_isRegularLocalRing`: over a regular local ring,
  every Gorenstein-projective module is projective.
* `TauCeti.SingularityCategory.exists_forall_subsingleton_ext_of_iso_isGorensteinProjective`: a
  finitely generated module isomorphic in the singularity category to a Gorenstein-projective module
  has eventually vanishing `Ext^i(-, A)`.
* `IsLocalRing.isIwanagaGorenstein_of_exists_iso_residue_in_singularityCategory`: a Noetherian
  local ring whose residue field is isomorphic in the singularity category to a
  Gorenstein-projective module is Iwanaga--Gorenstein.
* `IsLocalRing.isIwanagaGorenstein_iff_essSurj_toSingularityCategory` and
  `IsLocalRing.isIwanagaGorenstein_iff_essSurj_gorensteinProjectiveModuleCat_toSingularityCategory`:
  exact equivalence between being Iwanaga--Gorenstein and essential surjectivity of Chen's functor.
* `FGModuleCat.restrictScalarsQuotient`: exact restriction-of-scalars functor
  `FGModuleCat (S ⧸ (ω)) ⥤ FGModuleCat S`.
* `TauCeti.DerivedCategory.Bounded.restrictScalars_preserves_perfect`: for a nonzerodivisor `ω`,
  restriction of scalars on bounded derived categories preserves perfection.
* `IsLocalRing.isRegularLocalRing_of_perfect_singleFunctor_residue`: perfection of the residue
  field in `D^b(mod-S)` implies regularity of the Noetherian local ring `S`.
* `IsLocalRing.isRegularLocalRing_of_exists_pdLE_iso_residue_in_singularityCategory`: regularity
  detection for `S` from a hypersurface `S ⧸ (ω)` singularity-category isomorphism.
* `RingTheory.Gorenstein.essSurj_toSingularityCategory_zmod_four` and
  `RingTheory.Gorenstein.projective_of_isGorensteinProjective_localization_atPrime_span_two_int`:
  concrete witnesses on `ZMod 4` and `ℤ_{(2)}`.

## References

* R.-O. Buchweitz, *Maximal Cohen--Macaulay Modules and Tate-Cohomology Over Gorenstein Rings*,
  1986.
* D. Orlov, *Triangulated categories of singularities and D-branes in Landau-Ginzburg models*,
  Proc. Steklov Inst. Math. 246 (2004), 227--249.
* X.-W. Chen, *The singularity category of an algebra with radical square zero*, Documenta Math. 16
  (2011), 921--936.
* G. J. Leuschke and R. Wiegand, *Cohen--Macaulay Representations*, Mathematical Surveys and
  Monographs 181, AMS, 2012.
* P. A. Bergh, D. A. Jørgensen, and S. Oppermann, *The cone conjecture implies regularity*,
  Selecta Math. (N.S.) 21 (2015), 1197--1209.
-/

public section

open CategoryTheory Limits Pretriangulated Abelian TauCeti

universe w v u

section QuotientAndProjectiveDimension

section QuotientReduction

open Pointwise
open scoped ChangeOfRings

variable {S : Type u} [CommRing S] {ω : S}

/-- The `(S ⧸ (ω))`-linear equivalence `QuotSMulTop ω M ≅ (S ⧸ (ω)) ⊗[S] M`. -/
private noncomputable def quotSMulTopEquivExtendScalars (ω : S) (M : ModuleCat.{u} S) :
    ModuleCat.of (S ⧸ Ideal.span {ω}) (QuotSMulTop ω M) ≅
      (ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {ω}))).obj M := by
  let f : S →+* (S ⧸ Ideal.span {ω}) := Ideal.Quotient.mk (Ideal.span {ω})
  let unitM : M ⟶ (ModuleCat.restrictScalars f).obj ((ModuleCat.extendScalars f).obj M) :=
    (ModuleCat.extendRestrictScalarsAdj f).unit.app M
  let toFunS : QuotSMulTop ω M →ₗ[S]
      (ModuleCat.restrictScalars f).obj ((ModuleCat.extendScalars f).obj M) :=
    Submodule.liftQ (ω • (⊤ : Submodule S M)) unitM.hom (by
      rintro _ ⟨m, _, rfl⟩
      change unitM (ω • m) = 0
      rw [show unitM (ω • m) = (1 : S ⧸ Ideal.span {ω}) ⊗ₜ[S, f] (ω • m) from
        ModuleCat.extendRestrictScalarsAdj_unit_app_apply f M (ω • m)]
      have hsmul : (1 : S ⧸ Ideal.span {ω}) ⊗ₜ[S, f] (ω • m) =
          (f ω * (1 : S ⧸ Ideal.span {ω})) ⊗ₜ[S, f] m := by
        let := f.toAlgebra
        change (1 : S ⧸ Ideal.span {ω}) ⊗ₜ[S] (ω • m) = (ω • (1 : S ⧸ Ideal.span {ω})) ⊗ₜ[S] m
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      have h0 : f ω * (1 : S ⧸ Ideal.span {ω}) = 0 := by
        rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span rfl
      rw [hsmul, h0]
      exact TensorProduct.zero_tmul _ _)
  let toFun : ModuleCat.of (S ⧸ Ideal.span {ω}) (QuotSMulTop ω M) ⟶
      (ModuleCat.extendScalars f).obj M :=
    ModuleCat.ofHom (X := ModuleCat.of (S ⧸ Ideal.span {ω}) (QuotSMulTop ω M))
      (Y := (ModuleCat.extendScalars f).obj M)
      { toFun := fun x ↦ toFunS x
        map_add' := fun x y ↦ toFunS.map_add x y
        map_smul' := fun r x ↦ by
          obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
          exact toFunS.map_smul s x }
  let mkQHom : M ⟶ (ModuleCat.restrictScalars f).obj
      (ModuleCat.of (S ⧸ Ideal.span {ω}) (QuotSMulTop ω M)) :=
    ModuleCat.ofHom (X := M)
      (Y := (ModuleCat.restrictScalars f).obj (ModuleCat.of (S ⧸ Ideal.span {ω}) (QuotSMulTop ω M)))
      { toFun := fun m ↦ (Submodule.Quotient.mk m : QuotSMulTop ω M)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun s x ↦ rfl }
  let invFun : (ModuleCat.extendScalars f).obj M ⟶
      ModuleCat.of (S ⧸ Ideal.span {ω}) (QuotSMulTop ω M) :=
    ((ModuleCat.extendRestrictScalarsAdj f).homEquiv M
      (ModuleCat.of (S ⧸ Ideal.span {ω}) (QuotSMulTop ω M))).symm mkQHom
  have hinv_tmul (m : M) :
      invFun ((1 : S ⧸ Ideal.span {ω}) ⊗ₜ[S, f] m) = Submodule.Quotient.mk m := by
    have h := ModuleCat.extendRestrictScalarsAdj_homEquiv_apply invFun m
    have h2 : ((ModuleCat.extendRestrictScalarsAdj f).homEquiv M
        (ModuleCat.of (S ⧸ Ideal.span {ω}) (QuotSMulTop ω M))) invFun = mkQHom :=
      Equiv.apply_symm_apply _ _
    rw [h2] at h
    exact h.symm
  refine
    { hom := toFun
      inv := invFun
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change invFun (toFun (Submodule.Quotient.mk m)) = Submodule.Quotient.mk m
    have h1 : toFun (Submodule.Quotient.mk m) = (1 : S ⧸ Ideal.span {ω}) ⊗ₜ[S, f] m :=
      ModuleCat.extendRestrictScalarsAdj_unit_app_apply f M m
    exact (congrArg invFun h1).trans (hinv_tmul m)
  · apply ModuleCat.ExtendScalars.hom_ext
    intro m
    change toFun (invFun ((1 : S ⧸ Ideal.span {ω}) ⊗ₜ[S, f] m)) =
      (1 : S ⧸ Ideal.span {ω}) ⊗ₜ[S, f] m
    rw [hinv_tmul m]
    exact ModuleCat.extendRestrictScalarsAdj_unit_app_apply f M m

/-- For a projective `S`-module `P`, the quotient `QuotSMulTop ω P` is projective
over `S ⧸ (ω)`. -/
private theorem projective_quotSMulTop_of_projective (ω : S) {P : ModuleCat.{u} S}
    [Projective P] :
    Projective (ModuleCat.of (S ⧸ Ideal.span {ω}) (QuotSMulTop ω P)) := by
  have hExt : Projective
      ((ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {ω}))).obj P) :=
    (ModuleCat.extendRestrictScalarsAdj
      (Ideal.Quotient.mk (Ideal.span {ω}))).map_projective P inferInstance
  exact Projective.of_iso (quotSMulTopEquivExtendScalars ω P).symm hExt

/-- For a finitely generated `S`-module `M`, the quotient `QuotSMulTop ω M` is finitely generated
over `S ⧸ (ω)`. -/
private theorem finite_quotSMulTop_of_finite (ω : S) {M : Type v} [AddCommGroup M] [Module S M]
    [Module.Finite S M] :
    Module.Finite (S ⧸ Ideal.span {ω}) (QuotSMulTop ω M) := by
  have : Module.Finite S (QuotSMulTop ω M) := Module.Finite.of_surjective
    (Submodule.mkQ (ω • (⊤ : Submodule S M))) (Submodule.mkQ_surjective _)
  exact Module.Finite.of_restrictScalars_finite S (S ⧸ Ideal.span {ω}) (QuotSMulTop ω M)

/-- The `(S ⧸ (ω))`-linear map on `QuotSMulTop ω` induced by an `S`-linear map. -/
private noncomputable def quotSMulTopMap (ω : S) {M N : ModuleCat.{u} S} (f : M ⟶ N) :
    ModuleCat.of (S ⧸ Ideal.span {ω}) (QuotSMulTop ω M) ⟶
      ModuleCat.of (S ⧸ Ideal.span {ω}) (QuotSMulTop ω N) :=
  ModuleCat.ofHom
    (LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective (QuotSMulTop.map ω f.hom))

/-- Termwise reduction modulo `ω` of a cochain complex of `S`-modules. -/
private noncomputable def quotSMulTopComplex (ω : S)
    (P : CochainComplex (ModuleCat.{u} S) ℤ) :
    CochainComplex (ModuleCat.{u} (S ⧸ Ideal.span {ω})) ℤ where
  X n := ModuleCat.of (S ⧸ Ideal.span {ω}) (QuotSMulTop ω (P.X n))
  d i j := quotSMulTopMap ω (P.d i j)
  shape i j h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk ((P.d i j).hom m) = 0
    rw [P.shape i j h]
    simp
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk ((P.d j k).hom ((P.d i j).hom m)) = 0
    have h := congrArg (fun f : P.X i ⟶ P.X k ↦ f.hom m) (P.d_comp_d i j k)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at h
    rw [h, Submodule.Quotient.mk_zero]

/-- Helper: exactness of a cochain complex `P` of `S`-modules at degree `j` in terms of
`Function.Exact` on the differentials `P.d i j` and `P.d j k`. -/
private lemma function_exact_of_acyclic {P : CochainComplex (ModuleCat.{u} S) ℤ}
    (hP : P.Acyclic) {i j k : ℤ} (hij : i + 1 = j) (hjk : j + 1 = k) :
    Function.Exact (P.d i j).hom (P.d j k).hom := by
  have hprev : (ComplexShape.up ℤ).prev j = i := (ComplexShape.up ℤ).prev_eq' hij
  have hnext : (ComplexShape.up ℤ).next j = k := (ComplexShape.up ℤ).next_eq' hjk
  have h := (HomologicalComplex.exactAt_iff' P i j k hprev hnext).mp (hP j)
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp h

/-- Helper: if `ω` is a nonzerodivisor and `P` is a cochain complex of projective `S`-modules,
then `ω • z = d x` forces the next differential `d z` to vanish. -/
private lemma d_eq_zero_of_smul_eq_d {P : CochainComplex (ModuleCat.{u} S) ℤ}
    (hω : ω ∈ nonZeroDivisors S) {i j k : ℤ} [Projective (P.X k)]
    {x : P.X i} {z : P.X j} (hz : ω • z = (P.d i j).hom x) :
    (P.d j k).hom z = 0 := by
  have : Module.Projective S (P.X k) := ModuleCat.projective_of_module_projective (P.X k)
  have : Module.Flat S (P.X k) := inferInstance
  have hreg : IsSMulRegular (P.X k) ω := Module.Flat.isSMulRegular_of_nonZeroDivisors hω
  apply hreg
  change ω • (P.d j k).hom z = ω • (0 : P.X k)
  rw [smul_zero, ← map_smul, hz]
  exact congrArg (fun f : P.X i ⟶ P.X k ↦ f.hom x) (P.d_comp_d i j k)

/-- Reducing a totally acyclic complex modulo a nonzerodivisor `ω` yields a totally acyclic complex
over `S ⧸ (ω)`. -/
private theorem isTotallyAcyclic_quotSMulTopComplex {P : CochainComplex (ModuleCat.{u} S) ℤ}
    (hP : P.IsTotallyAcyclic) (hω : ω ∈ nonZeroDivisors S) :
    (quotSMulTopComplex ω P).IsTotallyAcyclic where
  finite n := by
    have := hP.finite n
    exact finite_quotSMulTop_of_finite ω
  projective n := by
    have := hP.projective n
    exact projective_quotSMulTop_of_projective ω
  acyclic n := by
    rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1)
      ((ComplexShape.up ℤ).prev_eq' (show (n - 1) + 1 = n by omega))
      ((ComplexShape.up ℤ).next_eq' rfl)]
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    intro y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    constructor
    · intro hx
      change Submodule.Quotient.mk ((P.d n (n + 1)).hom x) = 0 at hx
      rw [Submodule.Quotient.mk_eq_zero] at hx
      obtain ⟨z, _, hz⟩ := hx
      change ω • z = (P.d n (n + 1)).hom x at hz
      have hdz0 : (P.d (n + 1) (n + 2)).hom z = 0 :=
        have := hP.projective (n + 2)
        d_eq_zero_of_smul_eq_d hω hz
      have hEx1 := function_exact_of_acyclic hP.acyclic (i := n) (j := n + 1) (k := n + 2)
        (by omega) (by omega)
      obtain ⟨w, hw⟩ := (hEx1 z).mp hdz0
      have hdxw : (P.d n (n + 1)).hom (x - ω • w) = 0 := by
        rw [map_sub, map_smul, hw, ← hz, sub_self]
      have hEx0 := function_exact_of_acyclic hP.acyclic (i := n - 1) (j := n) (k := n + 1)
        (by omega) (by omega)
      obtain ⟨u, hu⟩ := (hEx0 (x - ω • w)).mp hdxw
      refine ⟨Submodule.Quotient.mk u, ?_⟩
      change Submodule.Quotient.mk ((P.d (n - 1) n).hom u) = Submodule.Quotient.mk x
      rw [Submodule.Quotient.eq, hu, sub_sub_cancel_left]
      exact Submodule.neg_mem _ ⟨w, trivial, rfl⟩
    · rintro ⟨u, hu⟩
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      change Submodule.Quotient.mk ((P.d (n - 1) n).hom u) = Submodule.Quotient.mk x at hu
      rw [Submodule.Quotient.eq] at hu
      obtain ⟨w, _, hw⟩ := hu
      change ω • w = (P.d (n - 1) n).hom u - x at hw
      have hx_eq : x = (P.d (n - 1) n).hom u - ω • w :=
        eq_sub_of_add_eq (by rw [add_comm]; exact (sub_eq_iff_eq_add.mp hw.symm).symm)
      change Submodule.Quotient.mk ((P.d n (n + 1)).hom x) = 0
      rw [hx_eq, map_sub, map_smul, Submodule.Quotient.mk_eq_zero]
      have hdd := congrArg (fun f : P.X (n - 1) ⟶ P.X (n + 1) ↦ f.hom u)
        (P.d_comp_d (n - 1) n (n + 1))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply] at hdd
      rw [hdd, zero_sub]
      exact Submodule.neg_mem _ ⟨(P.d n (n + 1)).hom w, trivial, rfl⟩
  exact_dual i j k hij hjk := by
    intro φ
    constructor
    · intro hφ
      have : Projective (P.X j) := hP.projective j
      have : Module.Projective S (P.X j) := ModuleCat.projective_of_module_projective (P.X j)
      let πj : P.X j →ₗ[S] QuotSMulTop ω (P.X j) := Submodule.mkQ (ω • (⊤ : Submodule S (P.X j)))
      let qS : S →ₗ[S] (S ⧸ Ideal.span {ω}) :=
        (Ideal.Quotient.mkₐ S (Ideal.span {ω})).toLinearMap
      have hqS_surj : Function.Surjective qS := Ideal.Quotient.mk_surjective
      let φ' : QuotSMulTop ω (P.X j) →ₗ[S ⧸ Ideal.span {ω}] (S ⧸ Ideal.span {ω}) := φ
      let φS : P.X j →ₗ[S] (S ⧸ Ideal.span {ω}) := (φ'.restrictScalars S).comp πj
      obtain ⟨ϕ, hϕ⟩ := Module.projective_lifting_property qS φS hqS_surj
      have hdiv : ∀ x : P.X i, ∃ s : S, ϕ ((P.d i j).hom x) = ω * s := by
        intro x
        have hx0 : φ' (Submodule.Quotient.mk ((P.d i j).hom x)) = 0 :=
          LinearMap.congr_fun hφ (Submodule.Quotient.mk x)
        have hq0 : qS (ϕ ((P.d i j).hom x)) = 0 :=
          (LinearMap.congr_fun hϕ ((P.d i j).hom x)).trans hx0
        rw [show qS (ϕ ((P.d i j).hom x)) = Ideal.Quotient.mk (Ideal.span {ω}) _ from rfl,
          Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq0
        exact hq0
      have hregS : IsSMulRegular S ω := Module.Flat.isSMulRegular_of_nonZeroDivisors hω
      choose ψFun hψFun using hdiv
      let ψ : P.X i →ₗ[S] S :=
        { toFun := ψFun
          map_add' := fun x y ↦ hregS <| by
            change ω * ψFun (x + y) = ω * (ψFun x + ψFun y)
            rw [mul_add, ← hψFun x, ← hψFun y, ← hψFun (x + y), map_add, map_add]
          map_smul' := fun r x ↦ hregS <| by
            change ω * ψFun (r • x) = ω * (r * ψFun x)
            rw [← mul_assoc, mul_comm ω r, mul_assoc, ← hψFun x, ← hψFun (r • x),
              map_smul, map_smul, smul_eq_mul] }
      have hψd : LinearMap.lcomp Sᵐᵒᵖ S (P.d (i - 1) i).hom ψ = 0 := by
        ext x
        apply hregS
        change ω * ψFun ((P.d (i - 1) i).hom x) = ω * 0
        rw [mul_zero, ← hψFun ((P.d (i - 1) i).hom x)]
        have hdd := congrArg (fun f : P.X (i - 1) ⟶ P.X j ↦ f.hom x) (P.d_comp_d (i - 1) i j)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
          LinearMap.zero_apply] at hdd
        rw [hdd, map_zero]
      obtain ⟨θ, hθ⟩ := (hP.exact_dual (i - 1) i j (by omega) hij ψ).mp hψd
      have hcorr : LinearMap.lcomp Sᵐᵒᵖ S (P.d i j).hom (ϕ - ω • θ) = 0 := by
        ext x
        change ϕ ((P.d i j).hom x) - ω * θ ((P.d i j).hom x) = 0
        have hθx : θ ((P.d i j).hom x) = ψFun x := LinearMap.congr_fun hθ x
        rw [hθx, hψFun x, sub_self]
      obtain ⟨η, hη⟩ := (hP.exact_dual i j k hij hjk (ϕ - ω • θ)).mp hcorr
      let ηBarS : QuotSMulTop ω (P.X k) →ₗ[S] (S ⧸ Ideal.span {ω}) :=
        Submodule.liftQ (ω • (⊤ : Submodule S (P.X k))) (qS.comp η) (by
          rintro _ ⟨z, _, rfl⟩
          simp only [LinearMap.mem_ker, LinearMap.comp_apply]
          change qS (η (ω • z)) = 0
          rw [map_smul]
          change Ideal.Quotient.mk (Ideal.span {ω}) (ω * η z) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          exact dvd_mul_right ω _)
      let ηBar : QuotSMulTop ω (P.X k) →ₗ[S ⧸ Ideal.span {ω}] (S ⧸ Ideal.span {ω}) :=
        LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective ηBarS
      refine ⟨ηBar, ?_⟩
      ext y
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      change qS (η ((P.d j k).hom x)) = φ' (Submodule.Quotient.mk x)
      have hηx : η ((P.d j k).hom x) = ϕ x - ω * θ x := LinearMap.congr_fun hη x
      rw [hηx, map_sub]
      have hωθ : qS (ω * θ x) = 0 := by
        change Ideal.Quotient.mk (Ideal.span {ω}) (ω * θ x) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact dvd_mul_right ω _
      rw [hωθ, sub_zero]
      exact LinearMap.congr_fun hϕ x
    · rintro ⟨ψ, rfl⟩
      ext y
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      let ψ' : QuotSMulTop ω (P.X k) →ₗ[S ⧸ Ideal.span {ω}] (S ⧸ Ideal.span {ω}) := ψ
      change ψ' (Submodule.Quotient.mk ((P.d j k).hom ((P.d i j).hom x))) = 0
      have hdd := congrArg (fun f : P.X i ⟶ P.X k ↦ f.hom x) (P.d_comp_d i j k)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply] at hdd
      rw [hdd, Submodule.Quotient.mk_zero, map_zero]

/-- The degree-zero cycles of `quotSMulTopComplex ω P` are isomorphic to
`QuotSMulTop ω (P.cycles 0)` when `P` is totally acyclic and `ω` is a nonzerodivisor. -/
private noncomputable def quotSMulTopComplexCyclesIso {P : CochainComplex (ModuleCat.{u} S) ℤ}
    (hP : P.IsTotallyAcyclic) (hω : ω ∈ nonZeroDivisors S) :
    (quotSMulTopComplex ω P).cycles 0 ≅
      ModuleCat.of (S ⧸ Ideal.span {ω}) (QuotSMulTop ω (P.cycles 0)) := by
  have hS01 :
      (ShortComplex.mk (P.iCycles 0) (P.toCycles 0 1) (P.iCycles_toCycles 0 1)).ShortExact :=
    P.shortExact_mk_iCycles_toCycles 0 1 (by simp) (hP.acyclic 1)
  have : Projective (P.X 1) := hP.projective 1
  have : Module.Projective S (P.X 1) := ModuleCat.projective_of_module_projective (P.X 1)
  have : Module.Flat S (P.X 1) := inferInstance
  have hreg1 : IsSMulRegular (P.X 1) ω := Module.Flat.isSMulRegular_of_nonZeroDivisors hω
  have hmono1 : Function.Injective (P.iCycles 1).hom :=
    (ModuleCat.mono_iff_injective (P.iCycles 1)).mp inferInstance
  have hregZ1 : IsSMulRegular (P.cycles 1) ω := fun a b hab ↦
    hmono1 (hreg1 (by simpa [map_smul] using congrArg (P.iCycles 1).hom hab))
  have hf_inj : Function.Injective (P.iCycles 0).hom :=
    (ModuleCat.mono_iff_injective (P.iCycles 0)).mp inferInstance
  have hfg_ex : Function.Exact (P.iCycles 0).hom (P.toCycles 0 1).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hS01.exact
  have hbar_inj : Function.Injective (quotSMulTopMap ω (P.iCycles 0)).hom := by
    have hinj' := Ideal.mapQSMulTop_span_singleton_injective hfg_ex hf_inj hregZ1
    have hcomp := congrArg DFunLike.coe (QuotSMulTop.map_comp_quotEquivOfEq ω (P.iCycles 0).hom)
    rw [LinearMap.coe_comp, LinearMap.coe_comp] at hcomp
    let e0 := Submodule.quotEquivOfEq _ _
      (Submodule.ideal_span_singleton_smul ω (⊤ : Submodule S (P.cycles 0)))
    let e1 := Submodule.quotEquivOfEq _ _
      (Submodule.ideal_span_singleton_smul ω (⊤ : Submodule S (P.X 0)))
    intro a b hab
    apply e0.symm.injective
    apply hinj'
    apply e1.injective
    have ha := congrFun hcomp (e0.symm a)
    have hb := congrFun hcomp (e0.symm b)
    simp only [Function.comp_apply, LinearEquiv.coe_toLinearMap] at ha hb
    change QuotSMulTop.map ω (P.iCycles 0).hom a = QuotSMulTop.map ω (P.iCycles 0).hom b at hab
    have ha' : e1 (((Ideal.span {ω}).mapQSMulTop (P.iCycles 0).hom) (e0.symm a)) =
        QuotSMulTop.map ω (P.iCycles 0).hom a := by
      simpa [e0, e1] using ha.symm
    have hb' : e1 (((Ideal.span {ω}).mapQSMulTop (P.iCycles 0).hom) (e0.symm b)) =
        QuotSMulTop.map ω (P.iCycles 0).hom b := by
      simpa [e0, e1] using hb.symm
    exact ha'.trans (hab.trans hb'.symm)
  let iBar : ModuleCat.of (S ⧸ Ideal.span {ω}) (QuotSMulTop ω (P.cycles 0)) ⟶
      (quotSMulTopComplex ω P).X 0 := quotSMulTopMap ω (P.iCycles 0)
  have hiBar_d : iBar ≫ (quotSMulTopComplex ω P).d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk ((P.d 0 1).hom ((P.iCycles 0).hom z)) = 0
    have hz := congrArg (fun f : P.cycles 0 ⟶ P.X 1 ↦ f.hom z) (P.iCycles_d 0 1)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at hz
    rw [hz, Submodule.Quotient.mk_zero]
  let f : ModuleCat.of (S ⧸ Ideal.span {ω}) (QuotSMulTop ω (P.cycles 0)) ⟶
      (quotSMulTopComplex ω P).cycles 0 :=
    (quotSMulTopComplex ω P).liftCycles iBar 1 (by simp) hiBar_d
  have hf_comp : f ≫ (quotSMulTopComplex ω P).iCycles 0 = iBar :=
    (quotSMulTopComplex ω P).liftCycles_i _ _ _ _
  have hf_inj' : Function.Injective f.hom := by
    intro a b hab
    apply hbar_inj
    have ha : ((quotSMulTopComplex ω P).iCycles 0).hom (f.hom a) = iBar.hom a :=
      congrArg (fun g : _ ⟶ (quotSMulTopComplex ω P).X 0 ↦ g.hom a) hf_comp
    have hb : ((quotSMulTopComplex ω P).iCycles 0).hom (f.hom b) = iBar.hom b :=
      congrArg (fun g : _ ⟶ (quotSMulTopComplex ω P).X 0 ↦ g.hom b) hf_comp
    exact ha.symm.trans ((congrArg ((quotSMulTopComplex ω P).iCycles 0).hom hab).trans hb)
  have hf_surj' : Function.Surjective f.hom := by
    intro c
    let y : QuotSMulTop ω (P.X 0) := ((quotSMulTopComplex ω P).iCycles 0).hom c
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ y
    have hy0 : ((quotSMulTopComplex ω P).d 0 1).hom y = 0 :=
      congrArg
        (fun g : (quotSMulTopComplex ω P).cycles 0 ⟶ (quotSMulTopComplex ω P).X 1 ↦ g.hom c)
        ((quotSMulTopComplex ω P).iCycles_d 0 1)
    rw [← hx] at hy0
    change Submodule.Quotient.mk ((P.d 0 1).hom x) = 0 at hy0
    rw [Submodule.Quotient.mk_eq_zero] at hy0
    obtain ⟨w, _, hw⟩ := hy0
    change ω • w = (P.d 0 1).hom x at hw
    have hdw0 : (P.d 1 2).hom w = 0 :=
      have := hP.projective 2
      d_eq_zero_of_smul_eq_d hω hw
    have hEx1 := function_exact_of_acyclic hP.acyclic (i := 0) (j := 1) (k := 2)
      (by omega) (by omega)
    obtain ⟨u, hu⟩ := (hEx1 w).mp hdw0
    have hdxu : (P.d 0 1).hom (x - ω • u) = 0 := by
      rw [map_sub, map_smul, hu, ← hw, sub_self]
    have hto0 : (P.toCycles 0 1).hom (x - ω • u) = 0 := by
      apply hmono1
      have hfac : (P.iCycles 1).hom ((P.toCycles 0 1).hom (x - ω • u)) =
          (P.d 0 1).hom (x - ω • u) :=
        congrArg (fun g : P.X 0 ⟶ P.X 1 ↦ g.hom (x - ω • u)) (P.toCycles_i 0 1)
      rw [hfac, hdxu, map_zero]
    obtain ⟨z, hz⟩ := (hfg_ex (x - ω • u)).mp hto0
    refine ⟨Submodule.Quotient.mk z, ?_⟩
    have hmonoC : Function.Injective ((quotSMulTopComplex ω P).iCycles 0).hom :=
      (ModuleCat.mono_iff_injective ((quotSMulTopComplex ω P).iCycles 0)).mp inferInstance
    apply hmonoC
    have h1 : ((quotSMulTopComplex ω P).iCycles 0).hom (f.hom (Submodule.Quotient.mk z)) =
        iBar.hom (Submodule.Quotient.mk z) :=
      congrArg (fun g : _ ⟶ (quotSMulTopComplex ω P).X 0 ↦ g.hom (Submodule.Quotient.mk z)) hf_comp
    rw [h1]
    change Submodule.Quotient.mk ((P.iCycles 0).hom z) = y
    rw [← hx, hz, Submodule.Quotient.eq, sub_sub_cancel_left]
    exact Submodule.neg_mem _ ⟨u, trivial, rfl⟩
  have : IsIso f := (ConcreteCategory.isIso_iff_bijective f).mpr ⟨hf_inj', hf_surj'⟩
  exact (asIso f).symm

namespace TauCeti.IsGorensteinProjective

/-- Reducing a Gorenstein-projective module modulo a nonzerodivisor `ω` via `QuotSMulTop` preserves
Gorenstein-projectivity. -/
theorem quotSMulTop {G : ModuleCat.{u} S}
    (hG : IsGorensteinProjective S G) (hω : ω ∈ nonZeroDivisors S) :
    IsGorensteinProjective (S ⧸ Ideal.span {ω})
      (ModuleCat.of (S ⧸ Ideal.span {ω}) (QuotSMulTop ω G)) := by
  obtain ⟨P, hP, ⟨e⟩⟩ := (isGorensteinProjective_iff G).mp hG
  refine (isGorensteinProjective_iff _).mpr
    ⟨quotSMulTopComplex ω P, isTotallyAcyclic_quotSMulTopComplex hP hω, ⟨?_⟩⟩
  let eBar : ModuleCat.of (S ⧸ Ideal.span {ω}) (QuotSMulTop ω (P.cycles 0)) ≅
      ModuleCat.of (S ⧸ Ideal.span {ω}) (QuotSMulTop ω G) :=
    (LinearEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
      (QuotSMulTop.congr ω e.toLinearEquiv)).toModuleIso
  exact quotSMulTopComplexCyclesIso hP hω ≪≫ eBar

/-- Reducing a Gorenstein-projective module modulo a nonzerodivisor `ω` via
`ModuleCat.extendScalars` preserves Gorenstein-projectivity. -/
theorem extendScalars_quotient_span_singleton {G : ModuleCat.{u} S}
    (hG : IsGorensteinProjective S G) (hω : ω ∈ nonZeroDivisors S) :
    IsGorensteinProjective (S ⧸ Ideal.span {ω})
      ((ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {ω}))).obj G) := by
  obtain ⟨P, hP, ⟨e⟩⟩ := (isGorensteinProjective_iff _).mp (hG.quotSMulTop hω)
  exact (isGorensteinProjective_iff _).mpr ⟨P, hP, ⟨e ≪≫ quotSMulTopEquivExtendScalars ω G⟩⟩

end TauCeti.IsGorensteinProjective

end QuotientReduction

section FiniteProjectiveDimension

namespace TauCeti.IsGorensteinProjective

/-- A Gorenstein-projective module of finite projective dimension is projective. -/
theorem projective_of_hasProjectiveDimensionLE_of_small
    {A : Type u} [Ring A] [Small.{v} A] {M : ModuleCat.{v} A} (hM : IsGorensteinProjective A M) :
    ∀ n : ℕ, HasProjectiveDimensionLE M n → Projective M
  | 0, h0 => (projective_iff_hasProjectiveDimensionLE_zero M).mpr h0
  | n + 1, hn => by
    obtain ⟨S, hS, ⟨e⟩, _, hP, hK⟩ := hM.exists_projectivePresentation
    have : Projective S.X₂ := hP
    have hX₃ : HasProjectiveDimensionLE S.X₃ (n + 1) :=
      hasProjectiveDimensionLT_of_iso e.symm (n + 2)
    have hX₂ : HasProjectiveDimensionLT S.X₂ (n + 1) :=
      hasProjectiveDimensionLT_of_ge S.X₂ 1 (n + 1) (by omega)
    have hKdim : HasProjectiveDimensionLE S.X₁ n := hS.hasProjectiveDimensionLT_X₁ (n + 1) hX₂ hX₃
    have : Projective S.X₁ := hK.projective_of_hasProjectiveDimensionLE_of_small n hKdim
    have : Module.Projective A S.X₁ := ModuleCat.projective_of_module_projective S.X₁
    have hX₃G : IsGorensteinProjective A S.X₃ := by
      obtain ⟨P, hP', ⟨eP⟩⟩ := (isGorensteinProjective_iff M).mp hM
      exact (isGorensteinProjective_iff S.X₃).mpr ⟨P, hP', ⟨eP ≪≫ e.symm⟩⟩
    obtain ⟨sp⟩ := IsGorensteinProjective.nonempty_splitting_of_projective hX₃G hS
    have hX₃proj : Projective S.X₃ := (Retract.mk sp.s S.g sp.s_g).projective
    exact Projective.of_iso e hX₃proj

/-- Over a regular local ring, every Gorenstein-projective module is projective. -/
theorem projective_of_isRegularLocalRing
    {S : Type u} [CommRing S] [IsRegularLocalRing S]
    {M : ModuleCat.{u} S} (hM : IsGorensteinProjective S M) :
    Projective M :=
  hM.projective_of_hasProjectiveDimensionLE_of_small (IsLocalRing.maximalIdeal S).spanFinrank
    (IsRegularLocalRing.hasProjectiveDimensionLE
      (IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).ge M)

end TauCeti.IsGorensteinProjective

end FiniteProjectiveDimension

end QuotientAndProjectiveDimension

/-- In `DerivedCategory.Bounded C`, if `f : X ⟶ Y` becomes an isomorphism in
`SingularityCategory C`, then `f` lies in `(DerivedCategory.Bounded.perfect C).trW`. -/
private theorem perfect_trW_of_isIso_Q_map {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory.{w} C] {X Y : _root_.DerivedCategory.Bounded C} (f : X ⟶ Y)
    (hf : IsIso ((SingularityCategory.Q C).map f)) :
    (DerivedCategory.Bounded.perfect C).trW f := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
  have hTQ := (SingularityCategory.Q C).map_distinguished _ hT
  have hZ0 : IsZero ((SingularityCategory.Q C).obj Z) :=
    (Triangle.isZero₃_iff_isIso₁ _ hTQ).mpr hf
  exact ObjectProperty.trW.mk _ hT ((SingularityCategory.isZero_Q_obj_iff Z).mp hZ0)

/-- If a right fraction `φ` represents an isomorphism `e` in `SingularityCategory C`, then its
numerator `φ.f` also lies in `(DerivedCategory.Bounded.perfect C).trW`. -/
private theorem trW_f_of_rightFraction_iso {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory.{w} C] {X Y : _root_.DerivedCategory.Bounded C}
    {e : (SingularityCategory.Q C).obj X ≅ (SingularityCategory.Q C).obj Y}
    (φ : (DerivedCategory.Bounded.perfect C).trW.RightFraction X Y)
    {hinv : (DerivedCategory.Bounded.perfect C).trW.IsInvertedBy (SingularityCategory.Q C)}
    (hφ : e.hom = φ.map (SingularityCategory.Q C) hinv) :
    (DerivedCategory.Bounded.perfect C).trW φ.f := by
  have hQf_iso : IsIso ((SingularityCategory.Q C).map φ.f) := by
    have hcomp : (SingularityCategory.Q C).map φ.f =
        (SingularityCategory.Q C).map φ.s ≫ e.hom := by
      rw [hφ, MorphismProperty.RightFraction.map_s_comp_map]
    have : IsIso ((SingularityCategory.Q C).map φ.s) :=
      Localization.inverts (SingularityCategory.Q C) _ _ φ.hs
    rw [hcomp]
    infer_instance
  exact perfect_trW_of_isIso_Q_map φ.f hQf_iso

section BuchweitzConverse

section ExtVanishing

variable {A : Type u} [Ring A] [IsNoetherianRing A]

omit [IsNoetherianRing A] in
/-- The forgetful functor `FGModuleCat A ⥤ ModuleCat A` preserves projective objects. -/
private theorem preservesProjectiveObjects_forget₂_fgModuleCat :
    (forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A)).PreservesProjectiveObjects where
  projective_obj {P} _ := by
    have hP : Module.Projective A P := FGModuleCat.moduleProjective_of_projective P
    exact @ModuleCat.projective_of_categoryTheory_projective A _ P.obj hP

/-- If a morphism `s : X ⟶ Y` in `DerivedCategory.Bounded C` has perfect cone, then vanishing of
`Hom_D(X, W[-i])` for sufficiently large `i` implies vanishing of `Hom_D(Y, W[-i])` for
sufficiently large `i`, and conversely. -/
private theorem exists_homSingle_eq_zero_iff_of_trW {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory.{w} C] {X Y : _root_.DerivedCategory.Bounded C} {s : X ⟶ Y}
    (hs : (DerivedCategory.Bounded.perfect C).trW s) (W : C) :
    (∃ N : ℕ, ∀ i ≥ N, ∀ f : _root_.DerivedCategory.Bounded.ι.obj X ⟶
        (_root_.DerivedCategory.singleFunctor C (-(i : ℤ))).obj W, f = 0) ↔
      (∃ N : ℕ, ∀ i ≥ N, ∀ f : _root_.DerivedCategory.Bounded.ι.obj Y ⟶
        (_root_.DerivedCategory.singleFunctor C (-(i : ℤ))).obj W, f = 0) := by
  obtain ⟨Z, g, h, hT, hZ⟩ := hs
  obtain ⟨n₀, hn₀⟩ := _root_.DerivedCategory.exists_homSingle_eq_zero_of_perfect hZ
  have hTι := _root_.DerivedCategory.Bounded.ι.map_distinguished _ hT
  let M₀ : ℕ := (-n₀).toNat + 1
  have hZ_zero : ∀ i ≥ M₀, ∀ f : _root_.DerivedCategory.Bounded.ι.obj Z ⟶
      (_root_.DerivedCategory.singleFunctor C (-(i : ℤ))).obj W, f = 0 :=
    fun i hi f ↦ hn₀ (-(i : ℤ)) (by omega) W f
  have hZ1_zero : ∀ i ≥ M₀ + 1, ∀ f : (_root_.DerivedCategory.Bounded.ι.obj Z)⟦(-1 : ℤ)⟧ ⟶
      (_root_.DerivedCategory.singleFunctor C (-(i : ℤ))).obj W, f = 0 := by
    intro i hi f
    -- `((singleFunctor (-i)) W)⟦1⟧ ≅ (singleFunctor (-i - 1)) W` via `shiftIso 1 (-i - 1) (-i)`.
    let shIso := ((_root_.DerivedCategory.singleFunctors C).shiftIso (1 : ℤ)
      (-(i : ℤ) - 1) (-(i : ℤ)) (by omega)).app W
    have h0 : ((shiftFunctor (_root_.DerivedCategory C) (1 : ℤ)).map f) ≫ shIso.hom = 0 := by
      let cIso := (shiftFunctorCompIsoId (_root_.DerivedCategory C) (-1 : ℤ) (1 : ℤ)
        (by omega)).app (_root_.DerivedCategory.Bounded.ι.obj Z)
      have hz := hn₀ (-(i : ℤ) - 1) (by omega) W
        (cIso.inv ≫ (shiftFunctor (_root_.DerivedCategory C) (1 : ℤ)).map f ≫ shIso.hom)
      exact (cancel_epi cIso.inv).mp (by simpa [Category.assoc] using hz)
    have h1 : (shiftFunctor (_root_.DerivedCategory C) (1 : ℤ)).map f = 0 :=
      (cancel_mono shIso.hom).mp (by simpa using h0)
    exact (shiftFunctor (_root_.DerivedCategory C) (1 : ℤ)).map_injective (by simpa using h1)
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨max N M₀, fun i hi f ↦ ?_⟩
    have hsf : (_root_.DerivedCategory.Bounded.ι.map s) ≫ f = 0 :=
      hN i (le_trans (le_max_left _ _) hi) _
    obtain ⟨u, rfl⟩ := Triangle.yoneda_exact₂ _ hTι f hsf
    rw [hZ_zero i (le_trans (le_max_right _ _) hi) u, comp_zero]
  · rintro ⟨N, hN⟩
    refine ⟨max N (M₀ + 1), fun i hi f ↦ ?_⟩
    have hTrot := inv_rot_of_distTriang _ hTι
    have hf' :
        (_root_.DerivedCategory.Bounded.ι.mapTriangle.obj (Triangle.mk s g h)).invRotate.mor₁ ≫
          f = 0 :=
      hZ1_zero i (le_trans (le_max_right _ _) hi) _
    obtain ⟨u, rfl⟩ := Triangle.yoneda_exact₂ _ hTrot f hf'
    have hu0 : u = 0 := hN i (le_trans (le_max_left _ _) hi) u
    rw [hu0, comp_zero]
    rfl

namespace TauCeti.SingularityCategory

/-- If a finitely generated `A`-module `Y` is isomorphic in `SingularityCategory (FGModuleCat A)`
to a Gorenstein-projective module `M`, then `Ext^i(Y, A)` vanishes for all large `i`. -/
theorem exists_forall_subsingleton_ext_of_iso_isGorensteinProjective
    [HasDerivedCategory.{w} (FGModuleCat.{u} A)]
    {M Y : FGModuleCat.{u} A} (hM : IsGorensteinProjective A M.obj)
    (e : (SingularityCategory.Q (FGModuleCat.{u} A)).obj
        ((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} A) 0).obj M) ≅
      (SingularityCategory.Q (FGModuleCat.{u} A)).obj
        ((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} A) 0).obj Y)) :
    ∃ N : ℕ, ∀ i ≥ N, Subsingleton (Ext.{u} Y.obj (ModuleCat.of A A) i) := by
  let _ : HasExt.{w} (FGModuleCat.{u} A) := hasExt_of_hasDerivedCategory.{w} (FGModuleCat.{u} A)
  let _ : (forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A)).Additive := { map_add := rfl }
  let _ : (forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A)).PreservesProjectiveObjects :=
    preservesProjectiveObjects_forget₂_fgModuleCat
  let A_fg : FGModuleCat.{u} A := FGModuleCat.of A A
  let S₀M := (DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} A) 0).obj M
  -- Represent `e.hom` by a right fraction `S₀M ←[φ.s]— φ.Y —[φ.f]→ S₀Y`.
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction
    (SingularityCategory.Q (FGModuleCat.{u} A))
    (DerivedCategory.Bounded.perfect (FGModuleCat.{u} A)).trW e.hom
  -- Since `Q.map φ.f = Q.map φ.s ≫ e.hom` and both factors are isos, `φ.f` also lies in `trW`.
  have hφf_trW : (DerivedCategory.Bounded.perfect (FGModuleCat.{u} A)).trW φ.f :=
    trW_f_of_rightFraction_iso φ hφ
  -- Bridge `Hom_{D(FG)}(S₀ Z, single (-i) A_fg)` and `Ext^i(Z.obj, A)` for any `Z : FGModuleCat A`.
  have hHomBridge : ∀ (Z : FGModuleCat.{u} A) (i : ℕ),
      (∀ f : _root_.DerivedCategory.Bounded.ι.obj
          ((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} A) 0).obj Z) ⟶
          (_root_.DerivedCategory.singleFunctor (FGModuleCat.{u} A) (-(i : ℤ))).obj A_fg,
          f = 0) ↔
        Subsingleton (Ext.{u} Z.obj (ModuleCat.of A A) i) := by
    intro Z i
    -- Identify `single (-i) A_fg ≅ (single 0 A_fg)⟦i⟧`.
    let shA : (_root_.DerivedCategory.singleFunctor (FGModuleCat.{u} A) (-(i : ℤ))).obj A_fg ≅
        ((_root_.DerivedCategory.singleFunctor (FGModuleCat.{u} A) 0).obj A_fg)⟦(i : ℤ)⟧ :=
      ((( _root_.DerivedCategory.singleFunctors (FGModuleCat.{u} A)).shiftIso (i : ℤ)
        (-(i : ℤ)) 0 (by omega)).app A_fg).symm
    have hbij := Functor.mapExt_bijective_of_preservesProjectiveObjects
      (forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A)) Z A_fg i
    have hsub_ext : Subsingleton (Ext.{w} Z A_fg i) ↔
        Subsingleton (Ext.{u} Z.obj (ModuleCat.of A A) i) :=
      (Equiv.ofBijective _ hbij).subsingleton_congr
    rw [← hsub_ext]
    have hsub_hom : Subsingleton (Ext.{w} Z A_fg i) ↔
        Subsingleton (((_root_.DerivedCategory.singleFunctor (FGModuleCat.{u} A) 0).obj Z) ⟶
          ((_root_.DerivedCategory.singleFunctor (FGModuleCat.{u} A) 0).obj A_fg)⟦(i : ℤ)⟧) :=
      Ext.homEquiv.subsingleton_congr
    rw [hsub_hom]
    let eHom : (_root_.DerivedCategory.Bounded.ι.obj
          ((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} A) 0).obj Z) ⟶
          (_root_.DerivedCategory.singleFunctor (FGModuleCat.{u} A) (-(i : ℤ))).obj A_fg) ≃
        (((_root_.DerivedCategory.singleFunctor (FGModuleCat.{u} A) 0).obj Z) ⟶
          ((_root_.DerivedCategory.singleFunctor (FGModuleCat.{u} A) 0).obj A_fg)⟦(i : ℤ)⟧) :=
      { toFun := fun f ↦ f ≫ shA.hom
        invFun := fun g ↦ g ≫ shA.inv
        left_inv := fun f ↦ by simp
        right_inv := fun g ↦ by simp }
    rw [← eHom.subsingleton_congr]
    exact ⟨fun h ↦ ⟨fun a b ↦ by rw [h a, h b]⟩, fun h f ↦ h.elim f 0⟩
  -- For `M`, `Ext^i(M, A) = 0` for all `i ≥ 1`.
  have hM_vanish : ∃ N : ℕ, ∀ i ≥ N, ∀ f : _root_.DerivedCategory.Bounded.ι.obj S₀M ⟶
      (_root_.DerivedCategory.singleFunctor (FGModuleCat.{u} A) (-(i : ℤ))).obj A_fg, f = 0 := by
    refine ⟨1, fun i hi ↦ (hHomBridge M i).mpr ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 1 := ⟨i - 1, by omega⟩
    exact ⟨fun a b ↦ by
      rw [hM.ext_eq_zero (ModuleCat.of A A) a, hM.ext_eq_zero (ModuleCat.of A A) b]⟩
  -- Transfer along `φ.s : φ.Y ⟶ S₀M` and `φ.f : φ.Y ⟶ S₀Y`.
  have hφY_vanish := (exists_homSingle_eq_zero_iff_of_trW φ.hs A_fg).mpr hM_vanish
  obtain ⟨N, hN⟩ := (exists_homSingle_eq_zero_iff_of_trW hφf_trW A_fg).mp hφY_vanish
  exact ⟨N, fun i hi ↦ (hHomBridge Y i).mp (hN i hi)⟩

end TauCeti.SingularityCategory

end ExtVanishing

section LocalConverse

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

namespace IsLocalRing

/-- **Converse of Buchweitz's theorem (residue-field detection)**: if a Noetherian local ring `R`
admits a finitely generated Gorenstein-projective module isomorphic in `SingularityCategory` to the
residue field `R ⧸ maximalIdeal R`, then `R` is Iwanaga--Gorenstein. -/
theorem isIwanagaGorenstein_of_exists_iso_residue_in_singularityCategory
    [HasDerivedCategory.{w} (FGModuleCat.{u} R)]
    (h : ∃ M : FGModuleCat.{u} R, IsGorensteinProjective R M.obj ∧
      Nonempty ((SingularityCategory.Q (FGModuleCat.{u} R)).obj
          ((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} R) 0).obj M) ≅
        (SingularityCategory.Q (FGModuleCat.{u} R)).obj
          ((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} R) 0).obj
            (FGModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R))))) :
    IsIwanagaGorenstein R := by
  obtain ⟨M, hM, ⟨e⟩⟩ := h
  obtain ⟨N, hN⟩ :=
    SingularityCategory.exists_forall_subsingleton_ext_of_iso_isGorensteinProjective hM e
  have hinj : HasInjectiveDimensionLE (ModuleCat.of R R) N :=
    (ModuleCat.hasInjectiveDimensionLE_iff_forall_gt_subsingleton_ext_quotient_maximalIdeal R N).mpr
      fun j hj ↦ hN j (le_of_lt hj)
  exact isIwanagaGorenstein_commRing_iff.mpr ⟨inferInstance, N, hinj⟩

/-- **Bergh--Jørgensen--Oppermann converse of Buchweitz's theorem**: a Noetherian local ring `R` is
Iwanaga--Gorenstein if and only if Chen's functor from the stable category of Gorenstein-projective
objects of `FGModuleCat R` to the singularity category is essentially surjective. -/
theorem isIwanagaGorenstein_iff_essSurj_toSingularityCategory
    [HasDerivedCategory.{w} (FGModuleCat.{u} R)] :
    IsIwanagaGorenstein R ↔
      (GorensteinProjective.toSingularityCategory (FGModuleCat.{u} R)).EssSurj := by
  constructor
  · intro _
    infer_instance
  · intro hEss
    let kR : FGModuleCat.{u} R := FGModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R)
    let QkR := (SingularityCategory.Q (FGModuleCat.{u} R)).obj
      ((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} R) 0).obj kR)
    let X := (GorensteinProjective.toSingularityCategory (FGModuleCat.{u} R)).objPreimage QkR
    let e := (GorensteinProjective.toSingularityCategory (FGModuleCat.{u} R)).objObjPreimageIso QkR
    let M : FGModuleCat.{u} R := X.as.obj
    have hM : IsGorensteinProjective R M.obj :=
      (FGModuleCat.isGorensteinProjective_iff M).mp X.as.property
    have e' : (SingularityCategory.Q (FGModuleCat.{u} R)).obj
        ((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} R) 0).obj M) ≅ QkR := e
    exact isIwanagaGorenstein_of_exists_iso_residue_in_singularityCategory ⟨M, hM, ⟨e'⟩⟩

/-- **Converse of Buchweitz's theorem on `GorensteinProjectiveModuleCat`**: a Noetherian local ring
`R` is Iwanaga--Gorenstein if and only if
`GorensteinProjectiveModuleCat.toSingularityCategory R` is essentially surjective. -/
theorem isIwanagaGorenstein_iff_essSurj_gorensteinProjectiveModuleCat_toSingularityCategory
    [HasDerivedCategory.{w} (FGModuleCat.{u} R)] :
    IsIwanagaGorenstein R ↔
      (GorensteinProjectiveModuleCat.toSingularityCategory.{w, u} R).EssSurj := by
  rw [isIwanagaGorenstein_iff_essSurj_toSingularityCategory]
  constructor
  · intro _
    rw [GorensteinProjectiveModuleCat.toSingularityCategory_def]
    infer_instance
  · intro hEss
    rw [GorensteinProjectiveModuleCat.toSingularityCategory_def] at hEss
    refine ⟨fun Y ↦ ?_⟩
    obtain ⟨X, ⟨e⟩⟩ := hEss.mem_essImage Y
    exact ⟨(GorensteinProjectiveModuleCat.stableEquivalenceFGModuleCat.{u} R).functor.obj X, ⟨e⟩⟩

end IsLocalRing

end LocalConverse

end BuchweitzConverse

section SingularityRegularityDetection

section RestrictScalarsQuotient

variable {S : Type u} [CommRing S]

namespace FGModuleCat

/-- A finitely generated module over a quotient `S ⧸ Ideal.span {ω}` is finitely generated over `S`
along restriction of scalars, because `Ideal.Quotient.mk` is surjective. -/
theorem module_finite_restrictScalars_quotient (ω : S)
    (M : FGModuleCat.{u} (S ⧸ Ideal.span {ω})) :
    Module.Finite S
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {ω}))).obj M.obj) := by
  let f : S →+* (S ⧸ Ideal.span {ω}) := Ideal.Quotient.mk (Ideal.span {ω})
  let N := (ModuleCat.restrictScalars f).obj M.obj
  have hfin : Module.Finite (S ⧸ Ideal.span {ω}) M.obj := M.property
  obtain ⟨s, hs⟩ := hfin.fg_top
  refine ⟨⟨s, ?_⟩⟩
  let P : Submodule S N := Submodule.span S (s : Set M.obj)
  change P = ⊤
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Submodule.span (S ⧸ Ideal.span {ω}) (s : Set M.obj) := hs.symm ▸ trivial
  refine Submodule.span_induction (p := fun y _ ↦ y ∈ P)
    (fun y hy ↦ Submodule.subset_span hy) P.zero_mem
    (fun y z _ _ hy hz ↦ P.add_mem hy hz) (fun r y _ hy ↦ ?_) hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
  exact P.smul_mem a hy

/-- Exact restriction-of-scalars functor `FGModuleCat (S ⧸ (ω)) ⥤ FGModuleCat S` induced by
`Ideal.Quotient.mk (Ideal.span {ω})`. -/
@[expose] noncomputable def restrictScalarsQuotient (ω : S) :
    FGModuleCat.{u} (S ⧸ Ideal.span {ω}) ⥤ FGModuleCat.{u} S :=
  ObjectProperty.lift (ModuleCat.isFG S)
    (forget₂ (FGModuleCat.{u} (S ⧸ Ideal.span {ω})) (ModuleCat.{u} (S ⧸ Ideal.span {ω})) ⋙
      ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {ω})))
    (fun M ↦ (ModuleCat.isFG_iff _).mpr (module_finite_restrictScalars_quotient ω M))

/-- The underlying `S`-module of `(FGModuleCat.restrictScalarsQuotient ω).obj M` is
`(ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {ω}))).obj M.obj`. -/
@[simp, grind =]
theorem restrictScalarsQuotient_obj_obj (ω : S)
    (M : FGModuleCat.{u} (S ⧸ Ideal.span {ω})) :
    ((restrictScalarsQuotient ω).obj M).obj =
      (ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {ω}))).obj M.obj :=
  rfl

/-- The underlying `S`-linear map of `(FGModuleCat.restrictScalarsQuotient ω).map g` is
`(ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {ω}))).map g.hom`. -/
@[simp, grind =]
theorem restrictScalarsQuotient_map_hom (ω : S)
    {M N : FGModuleCat.{u} (S ⧸ Ideal.span {ω})} (g : M ⟶ N) :
    ((restrictScalarsQuotient ω).map g).hom =
      (ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {ω}))).map g.hom :=
  rfl

/-- Restriction of scalars `FGModuleCat.restrictScalarsQuotient ω` is an additive functor. -/
instance instAdditiveRestrictScalarsQuotient (ω : S) :
    (restrictScalarsQuotient ω).Additive where
  map_add := rfl

section Exactness

variable [IsNoetherianRing S]

/-- Restriction of scalars `FGModuleCat.restrictScalarsQuotient ω` preserves finite limits. -/
instance instPreservesFiniteLimitsRestrictScalarsQuotient (ω : S) :
    PreservesFiniteLimits (restrictScalarsQuotient ω) := by
  have : PreservesFiniteLimits
      (restrictScalarsQuotient ω ⋙ forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S)) :=
    inferInstanceAs (PreservesFiniteLimits
      (forget₂ (FGModuleCat.{u} (S ⧸ Ideal.span {ω})) (ModuleCat.{u} (S ⧸ Ideal.span {ω})) ⋙
        ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {ω}))))
  exact preservesFiniteLimits_of_reflects_of_preserves
    (restrictScalarsQuotient ω) (forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S))

/-- Restriction of scalars `FGModuleCat.restrictScalarsQuotient ω` preserves finite colimits. -/
instance instPreservesFiniteColimitsRestrictScalarsQuotient (ω : S) :
    PreservesFiniteColimits (restrictScalarsQuotient ω) := by
  have : PreservesFiniteColimits
      (restrictScalarsQuotient ω ⋙ forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S)) :=
    inferInstanceAs (PreservesFiniteColimits
      (forget₂ (FGModuleCat.{u} (S ⧸ Ideal.span {ω})) (ModuleCat.{u} (S ⧸ Ideal.span {ω})) ⋙
        ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {ω}))))
  exact preservesFiniteColimits_of_reflects_of_preserves
    (restrictScalarsQuotient ω) (forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S))

end Exactness

end FGModuleCat

section PerfectPreservation

variable [IsNoetherianRing S]

namespace TauCeti.DerivedCategory.Bounded

/-- For a nonzerodivisor `ω` of a Noetherian ring `S`, restriction of scalars
`(FGModuleCat.restrictScalarsQuotient ω).mapBoundedDerivedCategory` sends perfect complexes over
`S ⧸ (ω)` to perfect complexes over `S`. -/
theorem restrictScalars_preserves_perfect {ω : S}
    (hω : ω ∈ nonZeroDivisors S)
    [HasDerivedCategory.{w} (FGModuleCat.{u} (S ⧸ Ideal.span {ω}))]
    [HasDerivedCategory.{v} (FGModuleCat.{u} S)]
    {X : _root_.DerivedCategory.Bounded (FGModuleCat.{u} (S ⧸ Ideal.span {ω}))}
    (hX : DerivedCategory.Bounded.perfect (FGModuleCat.{u} (S ⧸ Ideal.span {ω})) X) :
    DerivedCategory.Bounded.perfect (FGModuleCat.{u} S)
      ((FGModuleCat.restrictScalarsQuotient ω).mapBoundedDerivedCategory.obj X) := by
  let F := FGModuleCat.restrictScalarsQuotient ω
  let Q : ObjectProperty (_root_.DerivedCategory.Bounded (FGModuleCat.{u} (S ⧸ Ideal.span {ω}))) :=
    (DerivedCategory.Bounded.perfect (FGModuleCat.{u} S)).inverseImage F.mapBoundedDerivedCategory
  have hle : DerivedCategory.Bounded.perfect (FGModuleCat.{u} (S ⧸ Ideal.span {ω})) ≤ Q := by
    rw [DerivedCategory.Bounded.perfect_eq, ObjectProperty.triangEnvelope_le_iff]
    intro Y hY
    obtain ⟨P, hP, ⟨e⟩⟩ := (DerivedCategory.Bounded.projectiveSingle_iff _ Y).mp hY
    have hPmod : Projective P.obj := by
      have : Module.Projective (S ⧸ Ideal.span {ω}) P :=
        FGModuleCat.moduleProjective_of_projective P
      exact @ModuleCat.projective_of_categoryTheory_projective (S ⧸ Ideal.span {ω}) _ P.obj this
    have hpdMod : HasProjectiveDimensionLT ((F.obj P).obj) 2 :=
      ModuleCat.hasProjectiveDimensionLT_restrictScalars_of_projective hω P.obj
    have hpdFG : HasProjectiveDimensionLT (F.obj P) 2 :=
      FGModuleCat.hasProjectiveDimensionLE_of_forget₂ 1 (F.obj P) hpdMod
    have hPerfFP : DerivedCategory.Bounded.perfect (FGModuleCat.{u} S)
        ((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} S) 0).obj (F.obj P)) :=
      DerivedCategory.Bounded.perfect_singleFunctor_obj_of_hasProjectiveDimensionLT 0 (F.obj P) 2
    have eIso : F.mapBoundedDerivedCategory.obj Y ≅
        (DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} S) 0).obj (F.obj P) :=
      F.mapBoundedDerivedCategory.mapIso e ≪≫ (F.mapBoundedDerivedCategorySingleFunctor 0).app P
    exact (DerivedCategory.Bounded.perfect (FGModuleCat.{u} S)).prop_of_iso eIso.symm hPerfFP
  exact hle X hX

end TauCeti.DerivedCategory.Bounded

end PerfectPreservation

end RestrictScalarsQuotient

section RegularityDetection

variable {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]

/-- If an object `M` of `FGModuleCat S` is perfect in degree zero of
`DerivedCategory.Bounded (FGModuleCat S)`, then `M.obj` has finite projective dimension in
`ModuleCat S`. -/
private theorem exists_hasProjectiveDimensionLE_of_perfect_singleFunctor
    {A : Type u} [Ring A] [IsNoetherianRing A] [HasDerivedCategory.{w} (FGModuleCat.{u} A)]
    {M : FGModuleCat.{u} A}
    (hPerf : DerivedCategory.Bounded.perfect (FGModuleCat.{u} A)
      ((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} A) 0).obj M)) :
    ∃ d : ℕ, HasProjectiveDimensionLE M.obj d := by
  let _ : HasExt.{w} (FGModuleCat.{u} A) := hasExt_of_hasDerivedCategory.{w} (FGModuleCat.{u} A)
  let _ : (forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A)).Additive := { map_add := rfl }
  let _ : (forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A)).PreservesProjectiveObjects :=
    preservesProjectiveObjects_forget₂_fgModuleCat
  obtain ⟨n₀, hn₀⟩ := _root_.DerivedCategory.exists_homSingle_eq_zero_of_perfect hPerf
  let d : ℕ := (-n₀).toNat + 1
  refine ⟨d, ?_⟩
  have hlt : HasProjectiveDimensionLT M.obj (d + 1) := by
    apply M.obj.hasProjectiveDimensionLT_of_subsingleton_ext_finite (d + 1)
    intro L hL
    let Lfg : FGModuleCat.{u} A := ⟨L, (ModuleCat.isFG_iff L).mpr hL⟩
    have hbij := Functor.mapExt_bijective_of_preservesProjectiveObjects
      (forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A)) M Lfg (d + 1)
    have hsub_ext : Subsingleton (Ext.{w} M Lfg (d + 1)) ↔
        Subsingleton (Ext.{u} M.obj L (d + 1)) :=
      (Equiv.ofBijective _ hbij).subsingleton_congr
    rw [← hsub_ext, Ext.homEquiv.subsingleton_congr]
    let shL : (_root_.DerivedCategory.singleFunctor (FGModuleCat.{u} A) (-((d + 1 : ℕ) : ℤ))).obj
          Lfg ≅
        ((_root_.DerivedCategory.singleFunctor (FGModuleCat.{u} A) 0).obj Lfg)⟦((d + 1 : ℕ) : ℤ)⟧ :=
      (((_root_.DerivedCategory.singleFunctors (FGModuleCat.{u} A)).shiftIso ((d + 1 : ℕ) : ℤ)
        (-((d + 1 : ℕ) : ℤ)) 0 (by omega)).app Lfg).symm
    refine ⟨fun f g ↦ ?_⟩
    have hf0 : f ≫ shL.inv = 0 :=
      hn₀ (-((d + 1 : ℕ) : ℤ)) (by omega) Lfg (f ≫ shL.inv)
    have hg0 : g ≫ shL.inv = 0 :=
      hn₀ (-((d + 1 : ℕ) : ℤ)) (by omega) Lfg (g ≫ shL.inv)
    exact (cancel_mono shL.inv).mp (hf0.trans hg0.symm)
  exact hlt

namespace IsLocalRing

/-- **Regularity from perfection of the residue field**: if the residue field `S ⧸ maximalIdeal S`
placed in degree zero is perfect in `DerivedCategory.Bounded (FGModuleCat S)`, then `S` is a
regular local ring. -/
theorem isRegularLocalRing_of_perfect_singleFunctor_residue
    [HasDerivedCategory.{w} (FGModuleCat.{u} S)]
    (hPerf : DerivedCategory.Bounded.perfect (FGModuleCat.{u} S)
      ((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} S) 0).obj
        (FGModuleCat.of S (S ⧸ IsLocalRing.maximalIdeal S)))) :
    IsRegularLocalRing S := by
  obtain ⟨d, hd⟩ := exists_hasProjectiveDimensionLE_of_perfect_singleFunctor hPerf
  have hShr : HasProjectiveDimensionLE
      (ModuleCat.of S (Shrink.{u} (S ⧸ IsLocalRing.maximalIdeal S))) d :=
    hasProjectiveDimensionLT_of_iso
      (Shrink.linearEquiv.{u} S (S ⧸ IsLocalRing.maximalIdeal S)).symm.toModuleIso (d + 1)
  exact IsRegularLocalRing.of_hasProjectiveDimensionLE d

/-- **Singularity-category regularity detection over a hypersurface**: let `S` be a Noetherian
local ring and `ω ∈ maximalIdeal S` a nonzerodivisor. If the residue field of `S ⧸ (ω)` is
isomorphic in `SingularityCategory (FGModuleCat (S ⧸ (ω)))` to a finitely generated
`(S ⧸ (ω))`-module `M` of finite projective dimension over `S`, then `S` is a regular local ring. -/
theorem isRegularLocalRing_of_exists_pdLE_iso_residue_in_singularityCategory
    {ω : S} (hω : ω ∈ nonZeroDivisors S) (hωm : ω ∈ IsLocalRing.maximalIdeal S)
    [HasDerivedCategory.{w} (FGModuleCat.{u} (S ⧸ Ideal.span {ω}))]
    (h : ∃ (M : FGModuleCat.{u} (S ⧸ Ideal.span {ω})) (d : ℕ),
      HasProjectiveDimensionLE
        ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {ω}))).obj M.obj) d ∧
      let _ : Nontrivial (S ⧸ Ideal.span {ω}) :=
        Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
          (IsLocalRing.maximalIdeal.isMaximal S).ne_top
            (top_le_iff.mp (htop ▸ (Ideal.span_singleton_le_iff_mem _).mpr hωm))
      let _ : IsLocalRing (S ⧸ Ideal.span {ω}) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {ω})) Ideal.Quotient.mk_surjective
      Nonempty
        ((SingularityCategory.Q (FGModuleCat.{u} (S ⧸ Ideal.span {ω}))).obj
            ((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} (S ⧸ Ideal.span {ω})) 0).obj
              M) ≅
          (SingularityCategory.Q (FGModuleCat.{u} (S ⧸ Ideal.span {ω}))).obj
            ((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} (S ⧸ Ideal.span {ω})) 0).obj
              (FGModuleCat.of (S ⧸ Ideal.span {ω})
                ((S ⧸ Ideal.span {ω}) ⧸ IsLocalRing.maximalIdeal (S ⧸ Ideal.span {ω})))))) :
    IsRegularLocalRing S := by
  let _ : HasDerivedCategory (FGModuleCat.{u} S) := HasDerivedCategory.standard (FGModuleCat.{u} S)
  let _ : Nontrivial (S ⧸ Ideal.span {ω}) :=
    Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
      (IsLocalRing.maximalIdeal.isMaximal S).ne_top
        (top_le_iff.mp (htop ▸ (Ideal.span_singleton_le_iff_mem _).mpr hωm))
  let _ : IsLocalRing (S ⧸ Ideal.span {ω}) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {ω})) Ideal.Quotient.mk_surjective
  obtain ⟨M, d, hMd, ⟨e⟩⟩ := h
  let R := S ⧸ Ideal.span {ω}
  let F := FGModuleCat.restrictScalarsQuotient ω
  let kR : FGModuleCat.{u} R := FGModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R)
  let S₀M := (DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} R) 0).obj M
  let S₀kR := (DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} R) 0).obj kR
  -- Represent `e.hom` as a right fraction `S₀M ←[φ.s]— φ.X' —[φ.f]→ S₀kR` with `φ.s, φ.f ∈ trW`.
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction
    (SingularityCategory.Q (FGModuleCat.{u} R))
    (DerivedCategory.Bounded.perfect (FGModuleCat.{u} R)).trW e.hom
  have hφf_trW : (DerivedCategory.Bounded.perfect (FGModuleCat.{u} R)).trW φ.f :=
    trW_f_of_rightFraction_iso φ hφ
  -- Since `F.obj M` has finite projective dimension in `FGModuleCat S`, `F(S₀M)` is perfect.
  have hFM_pd : HasProjectiveDimensionLE (F.obj M) d :=
    FGModuleCat.hasProjectiveDimensionLE_of_forget₂ d (F.obj M) hMd
  have hFM_perf : DerivedCategory.Bounded.perfect (FGModuleCat.{u} S)
      (F.mapBoundedDerivedCategory.obj S₀M) :=
    (DerivedCategory.Bounded.perfect (FGModuleCat.{u} S)).prop_of_iso
      ((F.mapBoundedDerivedCategorySingleFunctor 0).app M).symm
      (DerivedCategory.Bounded.perfect_singleFunctor_obj_of_hasProjectiveDimensionLT
        0 (F.obj M) (d + 1))
  -- Apply `F.mapBoundedDerivedCategory` to the distinguished triangles of `φ.s` and `φ.f`.
  obtain ⟨Z₁, g₁, h₁, hT₁, hZ₁⟩ := φ.hs
  obtain ⟨Z₂, g₂, h₂, hT₂, hZ₂⟩ := hφf_trW
  have hFZ₁ : DerivedCategory.Bounded.perfect (FGModuleCat.{u} S)
      (F.mapBoundedDerivedCategory.obj Z₁) :=
    DerivedCategory.Bounded.restrictScalars_preserves_perfect hω hZ₁
  have hFZ₂ : DerivedCategory.Bounded.perfect (FGModuleCat.{u} S)
      (F.mapBoundedDerivedCategory.obj Z₂) :=
    DerivedCategory.Bounded.restrictScalars_preserves_perfect hω hZ₂
  have hFφX : DerivedCategory.Bounded.perfect (FGModuleCat.{u} S)
      (F.mapBoundedDerivedCategory.obj φ.X') :=
    (DerivedCategory.Bounded.perfect (FGModuleCat.{u} S)).ext_of_isTriangulatedClosed₁ _
      (F.mapBoundedDerivedCategory.map_distinguished _ hT₁) hFM_perf hFZ₁
  have hFkR : DerivedCategory.Bounded.perfect (FGModuleCat.{u} S)
      (F.mapBoundedDerivedCategory.obj S₀kR) :=
    (DerivedCategory.Bounded.perfect (FGModuleCat.{u} S)).ext_of_isTriangulatedClosed₂ _
      (F.mapBoundedDerivedCategory.map_distinguished _ hT₂) hFφX hFZ₂
  -- Identify `F.obj kR ≅ FGModuleCat.of S (S ⧸ maximalIdeal S)`.
  let qR : S →+* (R ⧸ IsLocalRing.maximalIdeal R) :=
    (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)).comp (Ideal.Quotient.mk (Ideal.span {ω}))
  have hqR_surj : Function.Surjective qR :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hmax_ker : (RingHom.ker qR).IsMaximal := by
    have hcomap : RingHom.ker qR =
        (IsLocalRing.maximalIdeal R).comap (Ideal.Quotient.mk (Ideal.span {ω})) := by
      ext s
      simp [qR, Ideal.Quotient.eq_zero_iff_mem]
    rw [hcomap]
    exact Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk (Ideal.span {ω}))
      Ideal.Quotient.mk_surjective
  have hker_qR : RingHom.ker qR = IsLocalRing.maximalIdeal S :=
    IsLocalRing.eq_maximalIdeal hmax_ker
  let eRing : (S ⧸ IsLocalRing.maximalIdeal S) ≃+* (R ⧸ IsLocalRing.maximalIdeal R) :=
    (Ideal.quotEquivOfEq hker_qR.symm).trans (RingHom.quotientKerEquivOfSurjective hqR_surj)
  let eModLin : (S ⧸ IsLocalRing.maximalIdeal S) ≃ₗ[S] (F.obj kR).obj :=
    { toFun := fun x ↦ eRing x
      invFun := fun y ↦ eRing.symm y
      left_inv := eRing.left_inv
      right_inv := eRing.right_inv
      map_add' := fun x y ↦ eRing.map_add x y
      map_smul' := fun s x ↦ by
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
        change eRing (Ideal.Quotient.mk (IsLocalRing.maximalIdeal S) (s * t)) =
          qR s * eRing (Ideal.Quotient.mk (IsLocalRing.maximalIdeal S) t)
        have h1 : eRing (Ideal.Quotient.mk (IsLocalRing.maximalIdeal S) s) = qR s := rfl
        rw [map_mul, map_mul, h1] }
  let eMod : FGModuleCat.of S (S ⧸ IsLocalRing.maximalIdeal S) ≅ F.obj kR :=
    ObjectProperty.isoMk (ModuleCat.isFG S) eModLin.toModuleIso
  have hPerfS : DerivedCategory.Bounded.perfect (FGModuleCat.{u} S)
      ((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} S) 0).obj
        (FGModuleCat.of S (S ⧸ IsLocalRing.maximalIdeal S))) := by
    have eSingle :
        (DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} S) 0).obj
            (FGModuleCat.of S (S ⧸ IsLocalRing.maximalIdeal S)) ≅
          F.mapBoundedDerivedCategory.obj S₀kR :=
      (DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} S) 0).mapIso eMod ≪≫
        ((F.mapBoundedDerivedCategorySingleFunctor 0).app kR).symm
    exact (DerivedCategory.Bounded.perfect (FGModuleCat.{u} S)).prop_of_iso eSingle.symm hFkR
  exact isRegularLocalRing_of_perfect_singleFunctor_residue hPerfS

end IsLocalRing

end RegularityDetection

end SingularityRegularityDetection

section ConcreteWitnesses

namespace RingTheory.Gorenstein

/-- Concrete witness of Buchweitz's converse on `ZMod 4`: Chen's functor into the singularity
category of `ZMod 4` is essentially surjective. -/
theorem essSurj_toSingularityCategory_zmod_four
    [HasDerivedCategory.{w} (FGModuleCat.{0} (ZMod 4))] :
    (GorensteinProjective.toSingularityCategory (FGModuleCat.{0} (ZMod 4))).EssSurj :=
  have := instIsIwanagaGorensteinZModFour
  (IsLocalRing.isIwanagaGorenstein_iff_essSurj_toSingularityCategory (R := ZMod 4)).mp
    inferInstance

/-- Concrete witness on the regular local ring `ℤ_{(2)}`: every Gorenstein-projective module
over `ℤ_{(2)}` is projective. -/
theorem projective_of_isGorensteinProjective_localization_atPrime_span_two_int
    {M : ModuleCat.{0} (Localization.AtPrime (Ideal.span {(2 : ℤ)}))}
    (hM : IsGorensteinProjective (Localization.AtPrime (Ideal.span {(2 : ℤ)})) M) :
    Projective M := by
  have : IsDomain (Localization.AtPrime (Ideal.span {(2 : ℤ)})) :=
    IsLocalization.isDomain_localization (Ideal.span {(2 : ℤ)}).primeCompl_le_nonZeroDivisors
  have hReg : IsRegularLocalRing (Localization.AtPrime (Ideal.span {(2 : ℤ)})) := by
    refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
    rw [Localization.AtPrime.ringKrullDim_span_two_int]
    have hprinc :
        (IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)}))).IsPrincipal :=
      IsPrincipalIdealRing.principal _
    have hle : (IsLocalRing.maximalIdeal
        (Localization.AtPrime (Ideal.span {(2 : ℤ)}))).spanFinrank ≤ 1 := by
      rw [hprinc.span_singleton_generator.symm]
      exact Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton _) |>.trans
        (by simp)
    exact_mod_cast hle
  exact hM.projective_of_isRegularLocalRing

end RingTheory.Gorenstein

end ConcreteWitnesses

section CompatShims

-- Compat shim (since := "2026-11-23")
/-- Backward-compatible alias for
`IsLocalRing.isIwanagaGorenstein_of_exists_iso_residue_in_singularityCategory`. -/
alias TauCeti.IsLocalRing.isIwanagaGorenstein_of_exists_iso_residue_in_singularityCategory :=
  IsLocalRing.isIwanagaGorenstein_of_exists_iso_residue_in_singularityCategory

-- Compat shim (since := "2026-11-23")
/-- Backward-compatible alias for
`IsLocalRing.isIwanagaGorenstein_iff_essSurj_toSingularityCategory`. -/
alias TauCeti.IsLocalRing.isIwanagaGorenstein_iff_essSurj_toSingularityCategory :=
  IsLocalRing.isIwanagaGorenstein_iff_essSurj_toSingularityCategory

-- Compat shim (since := "2026-11-23")
/-- Backward-compatible alias for `FGModuleCat.module_finite_restrictScalars_quotient`. -/
alias TauCeti.module_finite_restrictScalars_quotient :=
  FGModuleCat.module_finite_restrictScalars_quotient

-- Compat shim (since := "2026-11-23")
/-- Backward-compatible alias for `FGModuleCat.restrictScalarsQuotient`. -/
@[reducible] alias TauCeti.FGModuleCat.restrictScalarsQuotient :=
  FGModuleCat.restrictScalarsQuotient

-- Compat shim (since := "2026-11-23")
/-- Backward-compatible alias for `FGModuleCat.restrictScalarsQuotient_obj_obj`. -/
alias TauCeti.FGModuleCat.restrictScalarsQuotient_obj_obj :=
  FGModuleCat.restrictScalarsQuotient_obj_obj

-- Compat shim (since := "2026-11-23")
/-- Backward-compatible alias for `FGModuleCat.restrictScalarsQuotient_map_hom`. -/
alias TauCeti.FGModuleCat.restrictScalarsQuotient_map_hom :=
  FGModuleCat.restrictScalarsQuotient_map_hom

-- Compat shim (since := "2026-11-23")
/-- Backward-compatible alias for
`IsLocalRing.isRegularLocalRing_of_perfect_singleFunctor_residue`. -/
alias TauCeti.IsLocalRing.isRegularLocalRing_of_perfect_singleFunctor_residue :=
  IsLocalRing.isRegularLocalRing_of_perfect_singleFunctor_residue

-- Compat shim (since := "2026-11-23")
/-- Backward-compatible alias for
`IsLocalRing.isRegularLocalRing_of_exists_pdLE_iso_residue_in_singularityCategory`. -/
alias TauCeti.IsLocalRing.isRegularLocalRing_of_exists_pdLE_iso_residue_in_singularityCategory :=
  IsLocalRing.isRegularLocalRing_of_exists_pdLE_iso_residue_in_singularityCategory

-- Compat shim (since := "2026-11-23")
/-- Backward-compatible alias for
`RingTheory.Gorenstein.essSurj_toSingularityCategory_zmod_four`. -/
alias TauCeti.essSurj_toSingularityCategory_zmod_four :=
  RingTheory.Gorenstein.essSurj_toSingularityCategory_zmod_four

-- Compat shim (since := "2026-11-23")
/-- Backward-compatible alias for
`RingTheory.Gorenstein.projective_of_isGorensteinProjective_localization_atPrime_span_two_int`. -/
alias TauCeti.projective_of_isGorensteinProjective_localization_atPrime_span_two_int :=
  RingTheory.Gorenstein.projective_of_isGorensteinProjective_localization_atPrime_span_two_int

-- Compat shim (since := "2026-11-23")
/-- Backward-compatible alias for `FGModuleCat.instAdditiveRestrictScalarsQuotient`. -/
alias TauCeti.instAdditiveRestrictScalarsQuotient :=
  FGModuleCat.instAdditiveRestrictScalarsQuotient

-- Compat shim (since := "2026-11-23")
/-- Backward-compatible alias for
`FGModuleCat.instPreservesFiniteLimitsRestrictScalarsQuotient`. -/
alias TauCeti.instPreservesFiniteLimitsRestrictScalarsQuotient :=
  FGModuleCat.instPreservesFiniteLimitsRestrictScalarsQuotient

-- Compat shim (since := "2026-11-23")
/-- Backward-compatible alias for
`FGModuleCat.instPreservesFiniteColimitsRestrictScalarsQuotient`. -/
alias TauCeti.instPreservesFiniteColimitsRestrictScalarsQuotient :=
  FGModuleCat.instPreservesFiniteColimitsRestrictScalarsQuotient

end CompatShims
