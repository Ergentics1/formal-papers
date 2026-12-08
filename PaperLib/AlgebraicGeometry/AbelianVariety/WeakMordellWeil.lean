module

public import PaperLib.AlgebraicGeometry.AbelianVariety.EtaleIsogeny
public import PaperLib.AlgebraicGeometry.AbelianVariety.RationalPoints
public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.VeryAmple

import PaperLib.AlgebraicGeometry.AbelianVariety.ChevalleyWeil
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.AlgebraicGeometry.AbelianVariety.End.BaseChange
import TauCeti.AlgebraicGeometry.FiniteEtale.Splitting
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
import TauCeti.NumberTheory.NumberField.Kummer.SelmerGroup

/-!
# Weak Mordell–Weil Theorem for Abelian Varieties over Number Fields

This module proves the prime-`2` weak Mordell–Weil theorem over a finite extension for any
projectively embedded abelian variety `A` over a number field `K` carrying a very ample line
bundle `M` satisfying the cube identity: there exists a finite field extension `L / K` such that
`A_L(L) / [2](A_L(L))` is finite (`exists_finiteExtension_weakMordellWeil_two`).

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianVariety.exists_finiteExtension_weakMordellWeil_two`:
  for any abelian variety `A` over a number field `K` equipped with a very ample line bundle class
  `M` satisfying the theorem-of-the-cube identity `SatisfiesCubeIdentity A M`, there exists a
  finite extension `L / K` such that
  `RationalPoints (A.baseChange L) ⧸ (RationalPoints.map (mulBy (A.baseChange L) 2)).range`
  is finite.

## Proof overview

1. By `isIsogeny_and_etale_mulBy_of_isAmple_of_satisfiesCubeIdentity`, `[2]_A` is a finite étale
   isogeny and `A[2] ⟶ Spec K` is finite étale.
2. By `AlgebraicGeometry.Scheme.Hom.exists_split_of_isFinite_of_etale`, there exists a finite
   Galois extension `L / K` splitting `A[2]` into a finite constant scheme `Spec (Fin d → L)`.
3. Base-changing the very ample closed immersion of `A` into `ℙ^{N-1}_K` yields a closed immersion
   of `B := A.baseChange L` into `ℙ^{N-1}_L` over `Spec L`.
4. Over `L`, the `2`-torsion `B(Lˢ)[2]` is finite with trivial `G_L`-action, hence embeds into
   `Fin r → KummerCoeff L 2`. The Kummer coboundary map `P ↦ (g ↦ g(Q) - Q)` (for `2 • Q = P`)
   has kernel `[2](B(L))` by Galois descent and lands in finitely many copies of
   `unramifiedOutsideKummerCohomology τ S 2` by `exists_finite_badPrimes_inertia_fix`.
   Finiteness follows from `TauCeti.finite_unramifiedOutsideKummerCohomology`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open scoped Hom TensorProduct

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open PaperLib.AlgebraicGeometry.AbelianVariety

universe u

noncomputable section

/-! ### Algebraic and Galois helpers -/

section AlgebraicHelpers

/-- `AbsoluteGaloisGroup K` acts trivially on `KummerCoeff K 2` for any field `K`. -/
private lemma smul_kummerCoeff_two_eq_self {K : Type*} [Field K]
    (g : AbsoluteGaloisGroup K) (x : KummerCoeff K 2) : g • x = x := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  have hsq : (((x.toMul : (SeparableClosure K)ˣ) : SeparableClosure K)) ^ 2 = 1 := by
    have hmem := (mem_rootsOfUnity 2 (x.toMul : (SeparableClosure K)ˣ)).mp x.toMul.2
    simpa using congrArg Units.val hmem
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · change g (((x.toMul : (SeparableClosure K)ˣ) : SeparableClosure K)) = _
    rw [h1, map_one]
  · change g (((x.toMul : (SeparableClosure K)ˣ) : SeparableClosure K)) = _
    rw [hm1, map_neg, map_one]

/-- Every finite abelian `2`-torsion group injects additively into `Fin r → KummerCoeff L 2` for
some `r : ℕ`, when `CharZero L`. -/
private lemma exists_injective_addMonoidHom_kummerCoeff_two {L : Type u} [Field L] [CharZero L]
    {T : Type*} [AddCommGroup T] [Finite T] (hT : ∀ t : T, 2 • t = 0) :
    ∃ (r : ℕ) (φ : T →+ (Fin r → KummerCoeff L 2)), Function.Injective φ := by
  classical
  have hmod2 : ∀ n : ℕ, ∀ t : T, (n % 2) • t = n • t := fun n t ↦ by
    conv_rhs => rw [← Nat.div_add_mod n 2]
    rw [add_nsmul, mul_nsmul, hT, smul_zero, zero_add]
  let _ : Module (ZMod 2) T :=
    { smul := fun a t ↦ a.val • t
      one_smul := fun t ↦ by change (1 : ℕ) • t = t; exact one_nsmul t
      mul_smul := fun a b t ↦ by
        change (a * b).val • t = a.val • b.val • t
        rw [ZMod.val_mul, hmod2, mul_comm a.val b.val, mul_nsmul]
      smul_zero := fun a ↦ smul_zero a.val
      smul_add := fun a x y ↦ smul_add a.val x y
      add_smul := fun a b t ↦ by
        change (a + b).val • t = a.val • t + b.val • t
        rw [ZMod.val_add, hmod2, add_nsmul]
      zero_smul := fun t ↦ by change (0 : ℕ) • t = 0; exact zero_nsmul t }
  have _ : Module.Finite (ZMod 2) T := Module.Finite.of_finite
  let b := Module.finBasis (ZMod 2) T
  let r := Module.finrank (ZMod 2) T
  let negOneUnit : rootsOfUnity 2 (SeparableClosure L) :=
    ⟨-1, by rw [mem_rootsOfUnity]; norm_num⟩
  let negOne : KummerCoeff L 2 := Additive.ofMul negOneUnit
  have h2negOne : 2 • negOne = 0 := by
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    change ((-1 : SeparableClosure L) ^ 2) = 1
    norm_num
  have hnegOne_ne : negOne ≠ 0 := by
    intro h
    have hv := congrArg (fun z : KummerCoeff L 2 ↦
      ((z.toMul : (SeparableClosure L)ˣ) : SeparableClosure L)) h
    change (-1 : SeparableClosure L) = 1 at hv
    have h2 : (2 : SeparableClosure L) = 0 := by
      calc (2 : SeparableClosure L) = 1 + 1 := by norm_num
        _ = 1 + (-1) := by rw [hv]
        _ = 0 := add_neg_cancel 1
    exact (by norm_num : (2 : SeparableClosure L) ≠ 0) h2
  have hmod_neg : ∀ n : ℕ, (n % 2) • negOne = n • negOne := fun n ↦ by
    conv_rhs => rw [← Nat.div_add_mod n 2]
    rw [add_nsmul, mul_nsmul, h2negOne, smul_zero, zero_add]
  let e2 : ZMod 2 →+ KummerCoeff L 2 :=
    { toFun := fun a ↦ a.val • negOne
      map_zero' := by change (0 : ℕ) • negOne = 0; simp
      map_add' := fun a b ↦ by
        change (a + b).val • negOne = a.val • negOne + b.val • negOne
        rw [ZMod.val_add, hmod_neg, add_nsmul] }
  have he2_inj : Function.Injective e2 := by
    have h0 : ZMod.val (0 : ZMod 2) = 0 := rfl
    have h1 : ZMod.val (1 : ZMod 2) = 1 := rfl
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso
      change (0 : ZMod 2).val • negOne = (1 : ZMod 2).val • negOne at hab
      rw [h0, h1, zero_nsmul, one_nsmul] at hab
      exact hnegOne_ne hab.symm
    · exfalso
      change (1 : ZMod 2).val • negOne = (0 : ZMod 2).val • negOne at hab
      rw [h0, h1, zero_nsmul, one_nsmul] at hab
      exact hnegOne_ne hab
    · rfl
  let φ : T →+ (Fin r → KummerCoeff L 2) :=
    { toFun := fun t j ↦ e2 (b.equivFun t j)
      map_zero' := by ext j; simp
      map_add' := fun x y ↦ by ext j; simp }
  refine ⟨r, φ, fun x y hxy ↦ b.equivFun.injective (funext fun j ↦ he2_inj ?_)⟩
  exact congrFun hxy j

/-- An element of `SeparableClosure L` fixed by all of `AbsoluteGaloisGroup L` lies in `L`. -/
private lemma exists_algebraMap_eq_of_forall_gal_eq {L : Type*} [Field L]
    {y : SeparableClosure L} (hy : ∀ g : AbsoluteGaloisGroup L, g y = y) :
    ∃ c : L, algebraMap L (SeparableClosure L) c = y := by
  have hmem : y ∈ IntermediateField.fixedField (⊤ : Subgroup (AbsoluteGaloisGroup L)) := by
    intro g
    exact hy g.1
  have hbot : (⊥ : IntermediateField L (SeparableClosure L)).fixingSubgroup = ⊤ := by
    ext g
    simp
  have htop : IntermediateField.fixedField (⊤ : Subgroup (AbsoluteGaloisGroup L)) = ⊥ := by
    rw [← hbot]
    exact InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField L (SeparableClosure L))
  rw [htop] at hmem
  exact IntermediateField.mem_bot.mp hmem

/-- Every `L`-algebra homomorphism `(Fin d → L) →ₐ[L] E` (into a field `E`) is evaluation at a
unique index `k : Fin d`. -/
private lemma exists_eval_eq_of_algHom_pi {L E : Type*} [Field L] [Field E] [Algebra L E]
    {d : ℕ} (φ : (Fin d → L) →ₐ[L] E) :
    ∃ k : Fin d, ∀ v : Fin d → L, φ v = algebraMap L E (v k) := by
  classical
  have hsum : (∑ k : Fin d, φ (Pi.single k (1 : L))) = 1 := by
    rw [← map_sum]
    have h1 : (∑ k : Fin d, Pi.single k (1 : L)) = (1 : Fin d → L) := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    rw [h1, map_one]
  obtain ⟨k, -, hk_ne⟩ : ∃ k ∈ (Finset.univ : Finset (Fin d)), φ (Pi.single k (1 : L)) ≠ 0 := by
    by_contra! hall
    have h0 : (∑ k : Fin d, φ (Pi.single k (1 : L))) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hall k hk
    exact one_ne_zero (hsum.symm.trans h0)
  have hk_one : φ (Pi.single k (1 : L)) = 1 := by
    have hmul : (Pi.single k (1 : L) : Fin d → L) * Pi.single k (1 : L) = Pi.single k (1 : L) := by
      ext j; simp [Pi.single_apply]
    have hsq : φ (Pi.single k (1 : L)) * φ (Pi.single k (1 : L)) = φ (Pi.single k (1 : L)) := by
      rw [← map_mul, hmul]
    exact mul_right_cancel₀ hk_ne (hsq.trans (_root_.one_mul _).symm)
  have hk_zero : ∀ m : Fin d, m ≠ k → φ (Pi.single m (1 : L)) = 0 := by
    intro m hm
    have hmul : (Pi.single m (1 : L) : Fin d → L) * Pi.single k (1 : L) = 0 := by
      ext j
      by_cases hjm : j = m
      · subst hjm; simp [hm]
      · simp [Pi.single_apply, hjm]
    have h0 : φ (Pi.single m (1 : L)) * φ (Pi.single k (1 : L)) = 0 := by
      rw [← map_mul, hmul, map_zero]
    rwa [hk_one, _root_.mul_one] at h0
  refine ⟨k, fun v ↦ ?_⟩
  have hv : v = ∑ m : Fin d, v m • Pi.single m (1 : L) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  rw [Finset.sum_eq_single k (fun m _ hm ↦ by
      rw [Algebra.smul_def, map_mul, hk_zero m hm, mul_zero])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, hk_one, _root_.mul_one]

end AlgebraicHelpers

/-! ### Galois action, lifting, and descent on `B(Lˢ)` -/

section GaloisAction

/-- The morphism `Spec (SeparableClosure L) ⟶ Spec L` induced by `algebraMap`. -/
private abbrev sepSpecMap (L : Type u) [Field L] :
    Spec (.of (SeparableClosure L)) ⟶ Spec (.of L) :=
  Spec.map (CommRingCat.ofHom (algebraMap L (SeparableClosure L)))

/-- The object `Spec (SeparableClosure L)` over `Spec L`. -/
private abbrev sepOver (L : Type u) [Field L] : Over (Spec (.of L)) :=
  Over.mk (sepSpecMap L)

/-- Canonical isomorphism `Over.mk (𝟙 (Spec L)) ≅ 𝟙_ (Over (Spec L))`. -/
private def unitOverIso (L : Type u) [Field L] :
    Over.mk (𝟙 (Spec (.of L))) ≅ 𝟙_ (Over (Spec (.of L))) :=
  (Over.mkIdTerminal (X := Spec (.of L))).uniqueUpToIso
    CartesianMonoidalCategory.isTerminalTensorUnit

/-- The canonical morphism `sepOver L ⟶ 𝟙_ (Over (Spec L))`. -/
private def sepToUnit (L : Type u) [Field L] : sepOver L ⟶ 𝟙_ (Over (Spec (.of L))) :=
  Over.homMk (V := Over.mk (𝟙 (Spec (.of L)))) (sepSpecMap L) (by simp) ≫ (unitOverIso L).hom

variable {L : Type u} [Field L]

/-- Underlying scheme section `Spec L ⟶ B` of a rational point `P : RationalPoints B`. -/
private def ratToScheme {B : AbelianVariety L} (P : RationalPoints B) :
    Spec (.of L) ⟶ B.toScheme :=
  ((unitOverIso L).hom ≫ PointGroup.toPoint P).left

private lemma ratToScheme_comp_hom {B : AbelianVariety L} (P : RationalPoints B) :
    ratToScheme P ≫ B.toOver.hom = 𝟙 (Spec (.of L)) := by
  simpa [ratToScheme] using Over.w ((unitOverIso L).hom ≫ PointGroup.toPoint P)

/-- Construct a `K`-rational point from a section `Spec L ⟶ B` of `B.toOver.hom`. -/
private def schemeToRat {B : AbelianVariety L} (r : Spec (.of L) ⟶ B.toScheme)
    (hr : r ≫ B.toOver.hom = 𝟙 (Spec (.of L))) : RationalPoints B :=
  PointGroup.ofPoint ((unitOverIso L).inv ≫ Over.homMk r (by simpa using hr))

/-- Base change of rational points `B(L) →+ B(Lˢ)`. -/
private def baseChangeRat (B : AbelianVariety L) :
    RationalPoints B →+ PointGroup B (sepOver L) where
  toFun P := PointGroup.ofPoint (sepToUnit L ≫ PointGroup.toPoint P)
  map_zero' := PointGroup.ext (by
    rw [PointGroup.toPoint_ofPoint, PointGroup.toPoint_zero, PointGroup.toPoint_zero,
      MonObj.comp_one])
  map_add' P₁ P₂ := PointGroup.ext (by
    rw [PointGroup.toPoint_ofPoint, PointGroup.toPoint_add, PointGroup.toPoint_add,
      PointGroup.toPoint_ofPoint, PointGroup.toPoint_ofPoint, MonObj.comp_mul])

private lemma baseChangeRat_left {B : AbelianVariety L} (P : RationalPoints B) :
    (PointGroup.toPoint (baseChangeRat B P)).left = sepSpecMap L ≫ ratToScheme P := by
  change (PointGroup.toPoint (PointGroup.ofPoint (sepToUnit L ≫ PointGroup.toPoint P))).left = _
  rw [PointGroup.toPoint_ofPoint]
  simp [sepToUnit, ratToScheme, Category.assoc]

private lemma baseChangeRat_injective (B : AbelianVariety L) :
    Function.Injective (baseChangeRat B) := by
  intro P₁ P₂ hP
  have hleft : sepSpecMap L ≫ ratToScheme P₁ = sepSpecMap L ≫ ratToScheme P₂ := by
    rw [← baseChangeRat_left, ← baseChangeRat_left, hP]
  let x := ratToScheme P₁ (IsLocalRing.closedPoint L)
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := B.toScheme) (U := ⊤) (x := x)
      (TopologicalSpace.Opens.mem_top x)
  have hP1_in : ∀ z : Spec (.of L), ratToScheme P₁ z ∈ hU.fromSpec.opensRange := fun z ↦ by
    rw [IsAffineOpen.opensRange_fromSpec, Subsingleton.elim z (IsLocalRing.closedPoint L)]
    exact hxU
  have hP2_in : ∀ z : Spec (.of L), ratToScheme P₂ z ∈ hU.fromSpec.opensRange := fun z ↦ by
    rw [IsAffineOpen.opensRange_fromSpec, Subsingleton.elim z (IsLocalRing.closedPoint L)]
    have hpt : ratToScheme P₂ (IsLocalRing.closedPoint L) = x := by
      let ptS : Spec (.of (SeparableClosure L)) := IsLocalRing.closedPoint (SeparableClosure L)
      have h := congrArg (fun g : Spec (.of (SeparableClosure L)) ⟶ B.toScheme ↦ g ptS) hleft
      have h1 : (sepSpecMap L ≫ ratToScheme P₁) ptS = ratToScheme P₁ (sepSpecMap L ptS) := rfl
      have h2 : (sepSpecMap L ≫ ratToScheme P₂) ptS = ratToScheme P₂ (sepSpecMap L ptS) := rfl
      rw [h1, h2, Subsingleton.elim (sepSpecMap L ptS) (IsLocalRing.closedPoint L)] at h
      exact h.symm
    rw [hpt]
    exact hxU
  let q1 := IsOpenImmersion.lift hU.fromSpec (ratToScheme P₁) (by rintro _ ⟨z, rfl⟩; exact hP1_in z)
  let q2 := IsOpenImmersion.lift hU.fromSpec (ratToScheme P₂) (by rintro _ ⟨z, rfl⟩; exact hP2_in z)
  have hq1 : q1 ≫ hU.fromSpec = ratToScheme P₁ := IsOpenImmersion.lift_fac _ _ _
  have hq2 : q2 ≫ hU.fromSpec = ratToScheme P₂ := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨f1, hf1⟩ := Spec.map_surjective q1
  obtain ⟨f2, hf2⟩ := Spec.map_surjective q2
  have hsq : sepSpecMap L ≫ Spec.map f1 = sepSpecMap L ≫ Spec.map f2 := by
    rw [← cancel_mono hU.fromSpec, Category.assoc, Category.assoc, hf1, hf2, hq1, hq2, hleft]
  rw [← Spec.map_comp, ← Spec.map_comp] at hsq
  have hfeq := Spec.map_injective hsq
  have hf12 : f1 = f2 := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact (algebraMap L (SeparableClosure L)).injective
      (congrArg (fun g : Γ(B.toScheme, U) ⟶ CommRingCat.of (SeparableClosure L) ↦ g a) hfeq)
  have hrat : ratToScheme P₁ = ratToScheme P₂ := by
    rw [← hq1, ← hq2, ← hf1, ← hf2, hf12]
  apply PointGroup.ext
  rw [← cancel_epi (unitOverIso L).hom]
  exact Over.OverMorphism.ext hrat

/-- Automorphism of `sepOver L` induced by `g : AbsoluteGaloisGroup L`. -/
private def galOver (g : AbsoluteGaloisGroup L) : sepOver L ⟶ sepOver L :=
  Over.homMk (Spec.map (CommRingCat.ofHom g.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom g.toRingHom) ≫ sepSpecMap L = sepSpecMap L
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    exact g.commutes c)

private lemma galOver_mul (g h : AbsoluteGaloisGroup L) :
    galOver (g * h) = galOver g ≫ galOver h := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (g * h).toRingHom) =
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Spec.map (CommRingCat.ofHom h.toRingHom)
  rw [← Spec.map_comp]
  congr 1

/-- Additive action of `AbsoluteGaloisGroup L` on `PointGroup B (sepOver L)`. -/
private def galAct (B : AbelianVariety L) (g : AbsoluteGaloisGroup L) :
    PointGroup B (sepOver L) →+ PointGroup B (sepOver L) where
  toFun Q := PointGroup.ofPoint (galOver g ≫ PointGroup.toPoint Q)
  map_zero' := PointGroup.ext (by
    rw [PointGroup.toPoint_ofPoint, PointGroup.toPoint_zero, MonObj.comp_one])
  map_add' Q₁ Q₂ := PointGroup.ext (by
    rw [PointGroup.toPoint_ofPoint, PointGroup.toPoint_add, PointGroup.toPoint_add,
      PointGroup.toPoint_ofPoint, PointGroup.toPoint_ofPoint, MonObj.comp_mul])

private lemma galAct_toPoint {B : AbelianVariety L} (g : AbsoluteGaloisGroup L)
    (Q : PointGroup B (sepOver L)) :
    PointGroup.toPoint (galAct B g Q) = galOver g ≫ PointGroup.toPoint Q :=
  PointGroup.toPoint_ofPoint _

private lemma galAct_left {B : AbelianVariety L} (g : AbsoluteGaloisGroup L)
    (Q : PointGroup B (sepOver L)) :
    (PointGroup.toPoint (galAct B g Q)).left =
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ (PointGroup.toPoint Q).left := by
  rw [galAct_toPoint]
  rfl

private lemma galAct_mul (B : AbelianVariety L) (g h : AbsoluteGaloisGroup L)
    (Q : PointGroup B (sepOver L)) :
    galAct B (g * h) Q = galAct B g (galAct B h Q) := by
  apply PointGroup.ext
  rw [galAct_toPoint, galAct_toPoint, galAct_toPoint, galOver_mul, Category.assoc]

private lemma galAct_baseChangeRat (B : AbelianVariety L) (g : AbsoluteGaloisGroup L)
    (P : RationalPoints B) :
    galAct B g (baseChangeRat B P) = baseChangeRat B P := by
  apply PointGroup.ext
  apply Over.OverMorphism.ext
  rw [galAct_left, baseChangeRat_left, ← Category.assoc]
  congr 1
  exact Over.w (galOver g)

/-- When `B[2]` splits over `L` as `Spec (Fin d → L)`, the `2`-torsion subgroup of `B(Lˢ)` is
finite and fixed pointwise by `AbsoluteGaloisGroup L`. -/
private lemma torsion_two_finite_and_galFixed (B : AbelianVariety L) {d : ℕ}
    (eSplit : (torsion B 2).X ≅ Over.mk (Spec.algebraMap L (Fin d → L))) :
    let T : AddSubgroup (PointGroup B (sepOver L)) :=
      (PointGroup.map (mulBy B 2) (sepOver L)).ker
    Finite T ∧ ∀ (g : AbsoluteGaloisGroup L) (t : T), galAct B g t.1 = t.1 := by
  intro T
  have hT_mem (Q : PointGroup B (sepOver L)) : Q ∈ T ↔ 2 • Q = 0 := by
    change PointGroup.map (mulBy B 2) (sepOver L) Q = 0 ↔ _
    rw [PointGroup.map_mulBy]
    change (2 : ℤ) • Q = 0 ↔ (2 : ℕ) • Q = 0
    rw [← natCast_zsmul]
    rfl
  let eTor := torsionPointsMulEquiv B 2 (sepOver L)
  let toHomT (t : T) : sepOver L ⟶ (torsion B 2).X :=
    eTor.symm ⟨PointGroup.toPoint t.1, by
      change (PointGroup.toPoint t.1) ^ (2 : ℤ) = 1
      have h2 : (2 : ℕ) • t.1 = 0 := (hT_mem t.1).mp t.2
      rw [two_nsmul] at h2
      have hpt : PointGroup.toPoint t.1 * PointGroup.toPoint t.1 = 1 := by
        rw [← PointGroup.toPoint_add, h2, PointGroup.toPoint_zero]
      rw [zpow_two]
      exact hpt⟩
  have htoHomT_comp (t : T) : toHomT t ≫ torsionι B 2 = PointGroup.toPoint t.1 :=
    torsionPointsMulEquiv_symm_apply_torsionι B 2 (sepOver L) _
  have htoHomT_inj : Function.Injective toHomT := by
    intro t₁ t₂ ht
    apply Subtype.ext
    apply PointGroup.ext
    rw [← htoHomT_comp t₁, ← htoHomT_comp t₂, ht]
  have halgHom (t : T) : ∃ φ : (Fin d → L) →ₐ[L] SeparableClosure L,
      Spec.map (CommRingCat.ofHom φ.toRingHom) = (toHomT t ≫ eSplit.hom).left := by
    obtain ⟨f, hf⟩ := Spec.map_surjective (toHomT t ≫ eSplit.hom).left
    have hcomm : CommRingCat.ofHom (algebraMap L (Fin d → L)) ≫ f =
        CommRingCat.ofHom (algebraMap L (SeparableClosure L)) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hf]
      exact Over.w (toHomT t ≫ eSplit.hom)
    refine ⟨{ toRingHom := f.hom
              commutes' := fun c ↦
                congrArg (fun h : CommRingCat.of L ⟶ CommRingCat.of (SeparableClosure L) ↦ h c)
                  hcomm }, hf⟩
  choose φT hφT using halgHom
  choose idxT hidxT using fun t : T ↦ exists_eval_eq_of_algHom_pi (φT t)
  have hidxT_inj : Function.Injective idxT := by
    intro t₁ t₂ hidx
    apply htoHomT_inj
    rw [← cancel_mono eSplit.hom]
    apply Over.OverMorphism.ext
    rw [← hφT t₁, ← hφT t₂]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro v
    exact (hidxT t₁ v).trans
      ((congrArg (fun k ↦ algebraMap L (SeparableClosure L) (v k)) hidx).trans (hidxT t₂ v).symm)
  refine ⟨Finite.of_injective idxT hidxT_inj, fun g t ↦ ?_⟩
  apply PointGroup.ext
  rw [galAct_toPoint, ← htoHomT_comp t, ← Category.assoc]
  congr 1
  rw [← cancel_mono eSplit.hom, Category.assoc]
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom g.toRingHom) ≫ (toHomT t ≫ eSplit.hom).left =
    (toHomT t ≫ eSplit.hom).left
  rw [← hφT t, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro v
  change g (φT t v) = φT t v
  rw [hidxT t v, g.commutes]

/-- Over a characteristic-`0` field `L`, if `[2]_B` is finite and surjective, every `P ∈ B(L)`
admits a lift `Q ∈ B(Lˢ)` with `2 • Q = P` that is fixed by an open subgroup `E.fixingSubgroup`
for a finite intermediate field `E / L`. -/
private lemma exists_two_smul_lift [CharZero L] (B : AbelianVariety L)
    [IsFinite (Hom.toSchemeHom (mulBy B 2))]
    [Surjective (Hom.toSchemeHom (mulBy B 2))]
    (P : RationalPoints B) :
    ∃ Q : PointGroup B (sepOver L), 2 • Q = baseChangeRat B P ∧
      ∃ (E : IntermediateField L (SeparableClosure L)), Module.Finite L E ∧
        ∀ g ∈ E.fixingSubgroup, galAct B g Q = Q := by
  let f2 := Hom.toSchemeHom (mulBy B 2)
  have hf2_over : f2 ≫ B.toOver.hom = B.toOver.hom := Over.w (Hom.toOverHom (mulBy B 2))
  let pP := ratToScheme P
  have hpP : pP ≫ B.toOver.hom = 𝟙 (Spec (.of L)) := ratToScheme_comp_hom P
  let F := pullback f2 pP
  have _ : IsFinite (pullback.snd f2 pP) := inferInstance
  have _ : Surjective (pullback.snd f2 pP) := inferInstance
  have _ : IsAffine F := isAffine_of_isAffineHom (pullback.snd f2 pP)
  let algF : CommRingCat.of L ⟶ Γ(F, ⊤) :=
    (Scheme.ΓSpecIso (.of L)).inv ≫
      (pullback.snd f2 pP).appLE ⊤ ⊤ (show ⊤ ≤ (pullback.snd f2 pP) ⁻¹ᵁ ⊤ by simp)
  let _ : Algebra L Γ(F, ⊤) := algF.hom.toAlgebra
  have hfin_algF : algF.hom.Finite := by
    have h1 : ((pullback.snd f2 pP).appLE ⊤ ⊤
        (show ⊤ ≤ (pullback.snd f2 pP) ⁻¹ᵁ ⊤ by simp)).hom.Finite := by
      have hfin := IsFinite.finite_app (pullback.snd f2 pP) ⊤ (isAffineOpen_top _)
      have hiso : IsIso (F.presheaf.map
          (homOfLE (show ⊤ ≤ (pullback.snd f2 pP) ⁻¹ᵁ ⊤ by simp)).op) := by
        have htop : (pullback.snd f2 pP) ⁻¹ᵁ ⊤ = ⊤ := Scheme.Hom.preimage_top _
        refine ⟨F.presheaf.map (homOfLE (le_of_eq htop)).op, ?_, ?_⟩
        · rw [← Functor.map_comp, ← op_comp]
          exact F.presheaf.map_id _
        · rw [← Functor.map_comp, ← op_comp]
          exact F.presheaf.map_id _
      have hres : ((F.presheaf.map
          (homOfLE (show ⊤ ≤ (pullback.snd f2 pP) ⁻¹ᵁ ⊤ by simp)).op)).hom.Finite :=
        RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2
      exact hres.comp hfin
    have h2 : ((Scheme.ΓSpecIso (.of L)).inv).hom.Finite :=
      RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2
    exact h1.comp h2
  have _ : Module.Finite L Γ(F, ⊤) := RingHom.finite_algebraMap.mp hfin_algF
  have _ : Nontrivial Γ(F, ⊤) := by
    obtain ⟨y, _⟩ := (pullback.snd f2 pP).surjective (IsLocalRing.closedPoint L)
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact (F.isoSpec.hom y).isPrime.ne_top (Subsingleton.elim _ _)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal Γ(F, ⊤)
  let κ := Γ(F, ⊤) ⧸ m
  let _ : Field κ := Ideal.Quotient.field m
  have _ : Module.Finite L κ :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ L m).toLinearMap
      Ideal.Quotient.mk_surjective
  have _ : Algebra.IsSeparable L κ := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let φ : Γ(F, ⊤) →ₐ[L] SeparableClosure L :=
    (IsSepClosed.lift : κ →ₐ[L] SeparableClosure L).comp (Ideal.Quotient.mkₐ L m)
  let qF : Spec (.of (SeparableClosure L)) ⟶ F :=
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ F.isoSpec.inv
  have hqF_snd : qF ≫ pullback.snd f2 pP = sepSpecMap L := by
    have htop := (isAffineOpen_top (Spec (.of L))).SpecMap_appLE_fromSpec (pullback.snd f2 pP)
      (isAffineOpen_top F) (show ⊤ ≤ (pullback.snd f2 pP) ⁻¹ᵁ ⊤ by simp)
    rw [IsAffineOpen.fromSpec_top, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at htop
    dsimp only [qF]
    rw [Category.assoc, ← htop, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    exact φ.commutes c
  let qB : Spec (.of (SeparableClosure L)) ⟶ B.toScheme := qF ≫ pullback.fst f2 pP
  have hqB_f2 : qB ≫ f2 = sepSpecMap L ≫ pP := by
    dsimp only [qB]
    rw [Category.assoc, pullback.condition, ← Category.assoc, hqF_snd]
  have hqB_over : qB ≫ B.toOver.hom = sepSpecMap L := by
    rw [← hf2_over, ← Category.assoc, hqB_f2, Category.assoc, hpP, Category.comp_id]
  let Q : PointGroup B (sepOver L) := PointGroup.ofPoint (Over.homMk qB hqB_over)
  have hQ_toPoint : PointGroup.toPoint Q = Over.homMk qB hqB_over :=
    PointGroup.toPoint_ofPoint _
  have h2Q : 2 • Q = baseChangeRat B P := by
    have hm2 : 2 • Q = PointGroup.map (mulBy B 2) (sepOver L) Q := by
      rw [PointGroup.map_mulBy]
      simp [two_nsmul, two_zsmul]
    rw [hm2]
    apply PointGroup.ext
    apply Over.OverMorphism.ext
    rw [PointGroup.toPoint_map, baseChangeRat_left, Over.comp_left, hQ_toPoint]
    exact hqB_f2
  have hfin_range : Module.Finite L φ.range :=
    Module.Finite.of_surjective φ.rangeRestrict.toLinearMap φ.rangeRestrict_surjective
  have hfield : IsField φ.range :=
    (Algebra.IsIntegral.isField_iff_isField (R := L) (S := φ.range)
      (FaithfulSMul.algebraMap_injective L _)).mp (Field.toIsField L)
  let E : IntermediateField L (SeparableClosure L) :=
    { φ.range with
      inv_mem' := fun a ha ↦ by
        by_cases ha0 : a = 0
        · subst ha0; rw [inv_zero]; exact ⟨0, map_zero _⟩
        · have ha_ne : (⟨a, ha⟩ : φ.range) ≠ 0 := fun h ↦ ha0 (congrArg Subtype.val h)
          obtain ⟨⟨b, hb⟩, hba⟩ := hfield.mul_inv_cancel ha_ne
          rw [inv_eq_of_mul_eq_one_right (congrArg Subtype.val hba)]
          exact hb }
  refine ⟨Q, h2Q, E, hfin_range, fun g hg ↦ ?_⟩
  apply PointGroup.ext
  apply Over.OverMorphism.ext
  rw [galAct_left, hQ_toPoint]
  change Spec.map (CommRingCat.ofHom g.toRingHom) ≫ qF ≫ pullback.fst f2 pP =
    qF ≫ pullback.fst f2 pP
  rw [← Category.assoc]
  congr 1
  dsimp only [qF]
  rw [← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact (IntermediateField.mem_fixingSubgroup_iff E g).mp hg (φ a) ⟨a, rfl⟩

/-- Galois descent for points in `B(Lˢ)`: any point fixed by all of `AbsoluteGaloisGroup L` comes
from a rational point in `B(L)`. -/
private lemma exists_baseChangeRat_eq_of_galFixed (B : AbelianVariety L)
    (Q : PointGroup B (sepOver L))
    (hfix : ∀ g : AbsoluteGaloisGroup L, galAct B g Q = Q) :
    ∃ R : RationalPoints B, baseChangeRat B R = Q := by
  let q := (PointGroup.toPoint Q).left
  let x := q (IsLocalRing.closedPoint (SeparableClosure L))
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := B.toScheme) (U := ⊤) (x := x)
      (TopologicalSpace.Opens.mem_top x)
  have hq_in : ∀ z : Spec (.of (SeparableClosure L)), q z ∈ hU.fromSpec.opensRange := fun z ↦ by
    rw [IsAffineOpen.opensRange_fromSpec,
      Subsingleton.elim z (IsLocalRing.closedPoint (SeparableClosure L))]
    exact hxU
  let qU := IsOpenImmersion.lift hU.fromSpec q (by rintro _ ⟨z, rfl⟩; exact hq_in z)
  have hqU : qU ≫ hU.fromSpec = q := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨φQ, hφQ⟩ := Spec.map_surjective qU
  have hφQ_fix (g : AbsoluteGaloisGroup L) (a : Γ(B.toScheme, U)) :
      g (φQ.hom a) = φQ.hom a := by
    have hspec : Spec.map (φQ ≫ CommRingCat.ofHom g.toRingHom) = Spec.map φQ := by
      rw [← cancel_mono hU.fromSpec, Spec.map_comp, hφQ, Category.assoc, hqU, ← galAct_left,
        hfix g]
    exact congrArg (fun h : Γ(B.toScheme, U) ⟶ CommRingCat.of (SeparableClosure L) ↦ h a)
      (Spec.map_injective hspec)
  choose valR hvalR using fun a : Γ(B.toScheme, U) ↦
    exists_algebraMap_eq_of_forall_gal_eq (fun g ↦ hφQ_fix g a)
  let φR : Γ(B.toScheme, U) →+* L :=
    { toFun := valR
      map_one' := (algebraMap L (SeparableClosure L)).injective (by rw [hvalR, map_one, map_one])
      map_mul' := fun a b ↦ (algebraMap L (SeparableClosure L)).injective (by
        rw [hvalR, map_mul, map_mul, hvalR, hvalR])
      map_zero' := (algebraMap L (SeparableClosure L)).injective (by rw [hvalR, map_zero, map_zero])
      map_add' := fun a b ↦ (algebraMap L (SeparableClosure L)).injective (by
        rw [hvalR, map_add, map_add, hvalR, hvalR]) }
  let rSch : Spec (.of L) ⟶ B.toScheme := Spec.map (CommRingCat.ofHom φR) ≫ hU.fromSpec
  have hsL_rSch : sepSpecMap L ≫ rSch = q := by
    dsimp only [rSch, sepSpecMap]
    rw [← Category.assoc, ← Spec.map_comp, ← hqU, ← hφQ]
    congr 2
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact hvalR a
  have hrSch_over : rSch ≫ B.toOver.hom = 𝟙 (Spec (.of L)) := by
    obtain ⟨fR, hfR⟩ := Spec.map_surjective (rSch ≫ B.toOver.hom)
    have hspec : Spec.map (fR ≫ CommRingCat.ofHom (algebraMap L (SeparableClosure L))) =
        Spec.map (CommRingCat.ofHom (algebraMap L (SeparableClosure L))) := by
      rw [Spec.map_comp, hfR, ← Category.assoc, hsL_rSch]
      exact Over.w (PointGroup.toPoint Q)
    have hfeq := Spec.map_injective hspec
    have hfR_id : fR = 𝟙 (CommRingCat.of L) := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      exact (algebraMap L (SeparableClosure L)).injective
        (congrArg (fun h : CommRingCat.of L ⟶ CommRingCat.of (SeparableClosure L) ↦ h c) hfeq)
    rw [← hfR, hfR_id, Spec.map_id]
  refine ⟨schemeToRat rSch hrSch_over, ?_⟩
  apply PointGroup.ext
  apply Over.OverMorphism.ext
  rw [baseChangeRat_left]
  have hrat : ratToScheme (schemeToRat rSch hrSch_over) = rSch := by
    rw [ratToScheme, schemeToRat, PointGroup.toPoint_ofPoint, Iso.hom_inv_id_assoc]
    rfl
  rw [hrat]
  exact hsL_rSch

end GaloisAction

/-! ### Weak Mordell–Weil when `B[2]` is split -/

section SplitWeakMordellWeil

/-- A `1`-cocycle `c : Z¹(G_L, μ₂)` that vanishes on every local inertia image
`absoluteGaloisGroupMap (τ v) σ` for `v ∉ S` defines a class in
`unramifiedOutsideKummerCohomology τ S 2`. -/
private lemma h1pi_mem_unramifiedOutsideKummerCohomology
    {L : Type u} [Field L] [NumberField L]
    (τ : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L),
      SeparableClosure L →ₐ[L] SeparableClosure (v.adicCompletion L))
    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)))
    (c : ContCohomology.Z1 (AbsoluteGaloisGroup L) (KummerCoeff L 2))
    (hvan : ∀ v ∉ S, ∀ (σ : AbsoluteGaloisGroup (v.adicCompletion L)),
      σ ∈ (inertiaSubgroup (v.adicCompletion L)).map
        (absoluteGaloisGroupRestrictEquiv (v.adicCompletion L)).toMonoidHom →
      c.1 (absoluteGaloisGroupMap (τ v) σ) = 0) :
    ContCohomology.H1pi (AbsoluteGaloisGroup L) (KummerCoeff L 2) c ∈
      unramifiedOutsideKummerCohomology τ S 2 := by
  rw [mem_unramifiedOutsideKummerCohomology_iff]
  intro v hv
  change ContCohomology.explicitRes1 _ _ _ (ContCohomology.explicitMap1 _ _ _ _ _ _ _ _
    (c : ContCohomology.H1 (AbsoluteGaloisGroup L) (KummerCoeff L 2))) = 0
  rw [ContCohomology.explicitMap1_mk, ContCohomology.explicitRes1_mk]
  refine Eq.trans (congrArg (QuotientAddGroup.mk (s := _)) ?_) rfl
  apply Subtype.ext
  funext ⟨σ, hσ⟩
  rw [ContCohomology.cocyclesMap1_apply, ContCohomology.cocyclesMap1_apply]
  change kummerCoeffBaseChange 2 (τ v) (c.1 (absoluteGaloisGroupMap (τ v) σ)) = 0
  rw [hvan v hv σ hσ, map_zero]

/-- **Weak Mordell–Weil at `2` when `B[2]` is split.** Let `B` be an abelian variety over a number
field `L` admitting a closed immersion into `ℙ^{N-1}_L`, with `[2]_B` a finite étale isogeny whose
`2`-torsion `B[2]` splits over `L` as `Spec (Fin d → L)`. Then `B(L) / [2](B(L))` is finite. -/
private theorem finite_weakMordellWeil_two_of_split
    {L : Type u} [Field L] [NumberField L] (B : AbelianVariety L)
    [IsFinite (Hom.toSchemeHom (mulBy B 2))]
    [Surjective (Hom.toSchemeHom (mulBy B 2))]
    [Etale (Hom.toSchemeHom (mulBy B 2))]
    {N d : ℕ}
    (i : B.toScheme ⟶ Proj (homogeneousSubmodule L (Fin N → L))) [IsClosedImmersion i]
    (hi : i ≫ projToSpec L (Fin N → L) = B.toOver.hom)
    (hsplit : Nonempty ((torsion B 2).X ≅ Over.mk (Spec.algebraMap L (Fin d → L)))) :
    Finite (RationalPoints B ⧸ (RationalPoints.map (mulBy B 2)).range) := by
  classical
  let T : AddSubgroup (PointGroup B (sepOver L)) :=
    (PointGroup.map (mulBy B 2) (sepOver L)).ker
  have hT_mem (Q : PointGroup B (sepOver L)) : Q ∈ T ↔ 2 • Q = 0 := by
    change PointGroup.map (mulBy B 2) (sepOver L) Q = 0 ↔ _
    rw [PointGroup.map_mulBy]
    change (2 : ℤ) • Q = 0 ↔ (2 : ℕ) • Q = 0
    rw [← natCast_zsmul]
    rfl
  obtain ⟨eSplit⟩ := hsplit
  obtain ⟨hT_fin, hT_fixed⟩ := torsion_two_finite_and_galFixed B eSplit
  have _ : Finite T := hT_fin
  have hT_two (t : T) : 2 • t = 0 := Subtype.ext ((hT_mem t.1).mp t.2)
  choose Q_of hQ_of_two E_of hE_of_fin hE_of_fix using fun P : RationalPoints B ↦
    exists_two_smul_lift B P
  -- Build the Kummer cocycle `cocT : B(L) → (G_L → T)` and verify its properties.
  have hcoc_mem (P : RationalPoints B) (g : AbsoluteGaloisGroup L) :
      galAct B g (Q_of P) - Q_of P ∈ T := by
    rw [hT_mem, smul_sub, ← map_nsmul, hQ_of_two P, galAct_baseChangeRat B g P, sub_self]
  let cocT (P : RationalPoints B) (g : AbsoluteGaloisGroup L) : T :=
    ⟨galAct B g (Q_of P) - Q_of P, hcoc_mem P g⟩
  have hcocT_indep (P : RationalPoints B) {Q' : PointGroup B (sepOver L)}
      (hQ' : 2 • Q' = baseChangeRat B P) (g : AbsoluteGaloisGroup L) :
      (cocT P g : PointGroup B (sepOver L)) = galAct B g Q' - Q' := by
    have hdiff : Q_of P - Q' ∈ T := by
      rw [hT_mem, smul_sub, hQ_of_two P, hQ', sub_self]
    have hfix := hT_fixed g ⟨Q_of P - Q', hdiff⟩
    change galAct B g (Q_of P - Q') = Q_of P - Q' at hfix
    rw [map_sub] at hfix
    change galAct B g (Q_of P) - Q_of P = galAct B g Q' - Q'
    rw [sub_eq_sub_iff_sub_eq_sub]
    exact hfix
  have hcocT_mul (P : RationalPoints B) (g h : AbsoluteGaloisGroup L) :
      cocT P (g * h) = cocT P g + cocT P h := by
    apply Subtype.ext
    change galAct B (g * h) (Q_of P) - Q_of P =
      (galAct B g (Q_of P) - Q_of P) + (galAct B h (Q_of P) - Q_of P)
    have hfix := hT_fixed g (cocT P h)
    change galAct B g (galAct B h (Q_of P) - Q_of P) = galAct B h (Q_of P) - Q_of P at hfix
    rw [map_sub, ← galAct_mul] at hfix
    calc galAct B (g * h) (Q_of P) - Q_of P
        = (galAct B g (Q_of P) - Q_of P) +
            (galAct B (g * h) (Q_of P) - galAct B g (Q_of P)) := by abel
      _ = (galAct B g (Q_of P) - Q_of P) + (galAct B h (Q_of P) - Q_of P) := by rw [hfix]
  have hcocT_add (P₁ P₂ : RationalPoints B) (g : AbsoluteGaloisGroup L) :
      cocT (P₁ + P₂) g = cocT P₁ g + cocT P₂ g := by
    apply Subtype.ext
    have h2 : 2 • (Q_of P₁ + Q_of P₂) = baseChangeRat B (P₁ + P₂) := by
      rw [smul_add, hQ_of_two P₁, hQ_of_two P₂, map_add]
    rw [hcocT_indep (P₁ + P₂) h2 g]
    change galAct B g (Q_of P₁ + Q_of P₂) - (Q_of P₁ + Q_of P₂) =
      (galAct B g (Q_of P₁) - Q_of P₁) + (galAct B g (Q_of P₂) - Q_of P₂)
    rw [map_add]
    abel
  have hcocT_zero (g : AbsoluteGaloisGroup L) : cocT 0 g = 0 := by
    apply Subtype.ext
    have h0 : 2 • (0 : PointGroup B (sepOver L)) = baseChangeRat B 0 := by simp
    rw [hcocT_indep 0 h0 g]
    simp
  let _ : TopologicalSpace T := ⊥
  have _ : DiscreteTopology T := ⟨rfl⟩
  have hcocT_cont (P : RationalPoints B) : Continuous (cocT P) := by
    have _ : Module.Finite L (E_of P) := hE_of_fin P
    have hopen : IsOpen ((E_of P).fixingSubgroup : Set (AbsoluteGaloisGroup L)) :=
      IntermediateField.fixingSubgroup_isOpen (E_of P)
    rw [continuous_discrete_rng]
    intro t
    rw [isOpen_iff_mem_nhds]
    intro g hg
    refine Filter.mem_of_superset
      (IsOpen.mem_nhds (hopen.leftCoset g) ⟨1, (E_of P).fixingSubgroup.one_mem, mul_one g⟩) ?_
    rintro x ⟨h, hh, rfl⟩
    change cocT P (g * h) = t
    rw [hcocT_mul]
    have hzero : cocT P h = 0 := by
      apply Subtype.ext
      change galAct B h (Q_of P) - Q_of P = 0
      rw [hE_of_fix P h hh, sub_self]
    rw [hzero, add_zero]
    exact hg
  -- Embed `T ↪ (Fin r → KummerCoeff L 2)` and map into unramified `H¹(G_L, μ₂)^r`.
  obtain ⟨r, embedT, hembedT_inj⟩ := exists_injective_addMonoidHom_kummerCoeff_two (L := L) hT_two
  let τ : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L),
      SeparableClosure L →ₐ[L] SeparableClosure (v.adicCompletion L) :=
    fun _ ↦ IsSepClosed.lift
  let f2 := Hom.toSchemeHom (mulBy B 2)
  have hf2_over : f2 ≫ B.toOver.hom = B.toOver.hom := Over.w (Hom.toOverHom (mulBy B 2))
  obtain ⟨S, hS_fin, hS_inertia⟩ :=
    exists_finite_badPrimes_inertia_fix B.toOver.hom B.toOver.hom f2 hf2_over i hi
  let cocK (P : RationalPoints B) (j : Fin r) :
      ContCohomology.Z1 (AbsoluteGaloisGroup L) (KummerCoeff L 2) :=
    ⟨fun g ↦ embedT (cocT P g) j,
      ContCohomology.mem_Z1_iff.mpr
        ⟨(continuous_apply j).comp ((continuous_of_discreteTopology (f := embedT)).comp
            (hcocT_cont P)),
          fun g h ↦ by
            dsimp only
            rw [smul_kummerCoeff_two_eq_self, hcocT_mul, map_add, Pi.add_apply, add_comm]⟩⟩
  have hκ_mem (P : RationalPoints B) (j : Fin r) :
      ContCohomology.H1pi (AbsoluteGaloisGroup L) (KummerCoeff L 2) (cocK P j) ∈
        unramifiedOutsideKummerCohomology τ S 2 := by
    refine h1pi_mem_unramifiedOutsideKummerCohomology τ S (cocK P j) fun v hv σ hσ ↦ ?_
    change embedT (cocT P (absoluteGaloisGroupMap (τ v) σ)) j = 0
    have hQ_eq : (PointGroup.toPoint (Q_of P)).left ≫ f2 =
        sepSpecMap L ≫ ratToScheme P := by
      have h2 := hQ_of_two P
      have hm2 : 2 • Q_of P = PointGroup.map (mulBy B 2) (sepOver L) (Q_of P) := by
        rw [PointGroup.map_mulBy]
        change (2 : ℕ) • Q_of P = (2 : ℤ) • Q_of P
        rw [two_nsmul, two_zsmul]
      rw [hm2] at h2
      rw [← baseChangeRat_left, ← h2, PointGroup.toPoint_map]
      rfl
    have hfix_left := hS_inertia v hv (τ v) (ratToScheme P) (ratToScheme_comp_hom P)
      (PointGroup.toPoint (Q_of P)).left hQ_eq σ hσ
    have hfix_Q : galAct B (absoluteGaloisGroupMap (τ v) σ) (Q_of P) = Q_of P := by
      apply PointGroup.ext
      apply Over.OverMorphism.ext
      rw [galAct_left]
      exact hfix_left
    have hcoc0 : cocT P (absoluteGaloisGroupMap (τ v) σ) = 0 := by
      apply Subtype.ext
      change galAct B (absoluteGaloisGroupMap (τ v) σ) (Q_of P) - Q_of P = 0
      rw [hfix_Q, sub_self]
    rw [hcoc0, map_zero, Pi.zero_apply]
  let κ : RationalPoints B →+ (Fin r → unramifiedOutsideKummerCohomology τ S 2) :=
    { toFun := fun P j ↦
        ⟨ContCohomology.H1pi (AbsoluteGaloisGroup L) (KummerCoeff L 2) (cocK P j), hκ_mem P j⟩
      map_zero' := by
        funext j
        apply Subtype.ext
        have h0 : cocK 0 j = 0 := by
          apply Subtype.ext; funext g
          change embedT (cocT 0 g) j = 0
          rw [hcocT_zero, map_zero, Pi.zero_apply]
        change ContCohomology.H1pi (AbsoluteGaloisGroup L) (KummerCoeff L 2) (cocK 0 j) = 0
        rw [h0]
        exact (ContCohomology.H1pi (AbsoluteGaloisGroup L) (KummerCoeff L 2)).map_zero
      map_add' := fun P₁ P₂ ↦ by
        funext j
        apply Subtype.ext
        have hadd : cocK (P₁ + P₂) j = cocK P₁ j + cocK P₂ j := by
          apply Subtype.ext; funext g
          change embedT (cocT (P₁ + P₂) g) j = embedT (cocT P₁ g) j + embedT (cocT P₂ g) j
          rw [hcocT_add, map_add, Pi.add_apply]
        change ContCohomology.H1pi (AbsoluteGaloisGroup L) (KummerCoeff L 2) (cocK (P₁ + P₂) j) =
          ContCohomology.H1pi (AbsoluteGaloisGroup L) (KummerCoeff L 2) (cocK P₁ j) +
            ContCohomology.H1pi (AbsoluteGaloisGroup L) (KummerCoeff L 2) (cocK P₂ j)
        rw [hadd]
        exact (ContCohomology.H1pi (AbsoluteGaloisGroup L) (KummerCoeff L 2)).map_add _ _ }
  have hker_iff (P : RationalPoints B) :
      κ P = 0 ↔ P ∈ (RationalPoints.map (mulBy B 2)).range := by
    constructor
    · intro hκP
      have hfix_all : ∀ g : AbsoluteGaloisGroup L, galAct B g (Q_of P) = Q_of P := by
        intro g
        have hcoc0 : cocT P g = 0 := by
          apply hembedT_inj
          funext j
          have hj := congrArg (fun f : Fin r → unramifiedOutsideKummerCohomology τ S 2 ↦
            (f j).1) hκP
          change (cocK P j :
            ContCohomology.H1 (AbsoluteGaloisGroup L) (KummerCoeff L 2)) = 0 at hj
          obtain ⟨m, hm⟩ :=
            ContCohomology.mem_B1_iff.mp (ContCohomology.H1pi_eq_zero_iff.mp hj)
          have hmg := hm g
          rw [smul_kummerCoeff_two_eq_self, sub_self] at hmg
          rw [map_zero, Pi.zero_apply]
          exact hmg.symm
        have hsub : galAct B g (Q_of P) - Q_of P = 0 := congrArg Subtype.val hcoc0
        exact sub_eq_zero.mp hsub
      obtain ⟨R, hR⟩ := exists_baseChangeRat_eq_of_galFixed B (Q_of P) hfix_all
      refine ⟨R, baseChangeRat_injective B ?_⟩
      rw [RationalPoints.map_mulBy]
      change baseChangeRat B ((2 : ℤ) • R) = baseChangeRat B P
      rw [two_zsmul, map_add, hR, ← two_nsmul, hQ_of_two P]
    · rintro ⟨R, rfl⟩
      funext j
      apply Subtype.ext
      have h0 : cocK (RationalPoints.map (mulBy B 2) R) j = 0 := by
        apply Subtype.ext; funext g
        change embedT (cocT (RationalPoints.map (mulBy B 2) R) g) j = 0
        have h2R : 2 • baseChangeRat B R = baseChangeRat B (RationalPoints.map (mulBy B 2) R) := by
          rw [RationalPoints.map_mulBy]
          change (2 : ℕ) • baseChangeRat B R = baseChangeRat B ((2 : ℤ) • R)
          rw [two_nsmul, two_zsmul, map_add]
        have hcoc0 : cocT (RationalPoints.map (mulBy B 2) R) g = 0 := by
          apply Subtype.ext
          rw [hcocT_indep _ h2R g, galAct_baseChangeRat B g R, sub_self]
          rfl
        rw [hcoc0, map_zero, Pi.zero_apply]
      change ContCohomology.H1pi (AbsoluteGaloisGroup L) (KummerCoeff L 2) (cocK _ j) = 0
      rw [h0]
      exact (ContCohomology.H1pi (AbsoluteGaloisGroup L) (KummerCoeff L 2)).map_zero
  have _ : Finite (unramifiedOutsideKummerCohomology τ S 2) :=
    finite_unramifiedOutsideKummerCohomology hS_fin (by norm_num : IsUnit ((2 : ℕ) : L))
  have _ : Finite (Fin r → unramifiedOutsideKummerCohomology τ S 2) := inferInstance
  let desc := QuotientAddGroup.lift (RationalPoints.map (mulBy B 2)).range κ
    (fun P hP ↦ (hker_iff P).mpr hP)
  have hdesc_inj : Function.Injective desc := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    induction q using QuotientAddGroup.induction_on with
    | H P =>
      rw [QuotientAddGroup.eq_zero_iff]
      exact (hker_iff P).mp hq
  exact Finite.of_injective desc hdesc_inj

end SplitWeakMordellWeil

/-! ### Base change of projective embedding and the main theorem -/

section MainTheorem

private lemma eqToHom_over_left_comp_hom {S : Scheme.{u}} {X Y : Over S} (h : X = Y) :
    eqToHom (congrArg Comma.left h) ≫ Y.hom = X.hom := by
  subst h
  simp

private lemma eqToHom_pullback_snd {X Y Z : Scheme.{u}} {f₁ f₂ : X ⟶ Z} (g : Y ⟶ Z)
    (h : f₁ = f₂) :
    eqToHom (congrArg (fun f ↦ pullback f g) h) ≫ pullback.snd f₂ g = pullback.snd f₁ g := by
  subst h
  simp

/-- Base-changing a closed immersion `A ⟶ Proj (Sym_K (Fin N → K))` along a field extension
`K → L` produces a closed immersion `(A.baseChange L) ⟶ Proj (Sym_L (Fin N → L))` over `Spec L`. -/
private lemma exists_baseChange_proj_closedImmersion
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    (A : AbelianVariety K) {N : ℕ}
    (i : A.toScheme ⟶ Proj (homogeneousSubmodule K (Fin N → K))) [IsClosedImmersion i]
    (hi : i ≫ projToSpec K (Fin N → K) = A.toOver.hom) :
    ∃ (iL : (A.baseChange L).toScheme ⟶ Proj (homogeneousSubmodule L (Fin N → L))),
      IsClosedImmersion iL ∧
      iL ≫ projToSpec L (Fin N → L) = (A.baseChange L).toOver.hom := by
  let s := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let f1 : (A.baseChange L).toScheme ⟶ pullback A.toOver.hom s :=
    eqToHom (congrArg Comma.left (baseChange_toOver A L))
  have hf1_snd : f1 ≫ pullback.snd A.toOver.hom s = (A.baseChange L).toOver.hom :=
    eqToHom_over_left_comp_hom (baseChange_toOver A L)
  let iOver : A.toOver ⟶ Over.mk (projToSpec K (Fin N → K)) := Over.homMk i hi
  let f2Over := (Over.pullback s).map iOver
  let f2 : pullback A.toOver.hom s ⟶ pullback (projToSpec K (Fin N → K)) s := f2Over.left
  have hf2_closed : IsClosedImmersion f2 :=
    MorphismProperty.overPullbackMap (P := @IsClosedImmersion) s iOver ‹IsClosedImmersion i›
  have hf2_snd : f2 ≫ pullback.snd (projToSpec K (Fin N → K)) s = pullback.snd A.toOver.hom s :=
    Over.w f2Over
  let hcoeffK := (Proj.toSpecCoeff_homogeneousSubmodule K (Fin N → K)).symm
  let f3 : pullback (projToSpec K (Fin N → K)) s ⟶
      Proj (homogeneousSubmodule L (L ⊗[K] (Fin N → K))) :=
    eqToHom (congrArg (fun f ↦ pullback f s) hcoeffK) ≫
      (Proj.symmetricAlgebraBaseChangeIso K L (Fin N → K)).inv
  have hf3_proj : f3 ≫ projToSpec L (L ⊗[K] (Fin N → K)) =
      pullback.snd (projToSpec K (Fin N → K)) s := by
    dsimp only [f3]
    rw [Category.assoc, ← Proj.toSpecCoeff_homogeneousSubmodule L (L ⊗[K] (Fin N → K)),
      Proj.symmetricAlgebraBaseChangeIso_inv_toSpecCoeff]
    exact eqToHom_pullback_snd s hcoeffK
  let eLin : (L ⊗[K] (Fin N → K)) ≃ₗ[L] (Fin N → L) := TensorProduct.piScalarRight K L L (Fin N)
  let f4 : Proj (homogeneousSubmodule L (L ⊗[K] (Fin N → K))) ⟶
      Proj (homogeneousSubmodule L (Fin N → L)) :=
    (Proj.symmetricAlgebraMapIso L eLin).inv
  have hf4_proj : f4 ≫ projToSpec L (Fin N → L) = projToSpec L (L ⊗[K] (Fin N → K)) := by
    dsimp only [f4]
    rw [← Proj.symmetricAlgebraMapIso_hom_projToSpec L eLin, Iso.inv_hom_id_assoc]
  refine ⟨f1 ≫ f2 ≫ f3 ≫ f4, ?_, ?_⟩
  · have _ : IsClosedImmersion f1 := inferInstance
    have _ : IsClosedImmersion f2 := hf2_closed
    have _ : IsClosedImmersion f3 := inferInstance
    have _ : IsClosedImmersion f4 := inferInstance
    exact inferInstance
  · rw [Category.assoc, Category.assoc, Category.assoc, hf4_proj, hf3_proj, hf2_snd, hf1_snd]

/-- **Prime-`2` Weak Mordell–Weil theorem over a finite extension for projectively embedded abelian
varieties satisfying the theorem of the cube.**

Let `A` be an abelian variety over a number field `K`, and let `M : LineBundleClass A.toScheme` be
a very ample line bundle class satisfying `SatisfiesCubeIdentity A M`. Then there exists a finite
field extension `L / K` such that the quotient group `A_L(L) / [2](A_L(L))` is finite. -/
theorem exists_finiteExtension_weakMordellWeil_two
    {K : Type u} [Field K] [NumberField K] (A : AbelianVariety K)
    {M : LineBundleClass A.toScheme}
    (hM_va : M.IsVeryAmpleOver K)
    (hM_cube : SatisfiesCubeIdentity A M) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Module.Finite K L),
      Finite (RationalPoints (A.baseChange L) ⧸
        (RationalPoints.map (mulBy (A.baseChange L) 2)).range) := by
  have h2ne : ((2 : ℤ) : K) ≠ 0 := by norm_num
  have _ : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  have _ : CompactSpace A.toScheme := (quasiCompact_iff_compactSpace A.toOver.hom).mp inferInstance
  obtain ⟨hisog, het_mul, hfin_tor, het_tor⟩ :=
    isIsogeny_and_etale_mulBy_of_isAmple_of_satisfiesCubeIdentity hM_va.isAmple hM_cube h2ne
  obtain ⟨L, _, _, hfin_KL, _, d, _, ⟨eSplit0⟩⟩ :=
    Scheme.Hom.exists_split_of_isFinite_of_etale (torsion A 2).X.hom
  have _ : NumberField L := NumberField.of_module_finite (K := K) (L := L)
  let B := A.baseChange L
  have hmul2 : Hom.baseChange (mulBy A 2) L = mulBy B 2 := A.baseChange_mulBy (L := L) 2
  have hisogB : IsIsogeny (mulBy B 2) := by
    rw [← hmul2]
    exact hisog.baseChange L
  have _ : IsFinite (Hom.toSchemeHom (mulBy B 2)) := hisogB.isFinite
  have _ : Surjective (Hom.toSchemeHom (mulBy B 2)) := hisogB.surjective
  have _ : Etale (Hom.toSchemeHom (mulBy B 2)) := by
    rw [← hmul2, Hom.toSchemeHom_baseChange]
    simp only [Over.comp_left, Over.eqToHom_left]
    have hpb : Etale ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).map
        (Hom.toOverHom (mulBy A 2))).left :=
      MorphismProperty.overPullbackMap (P := @Etale) _ _ het_mul
    exact Etale.etale_comp _ _
  have hsplitB : Nonempty ((torsion B 2).X ≅ Over.mk (Spec.algebraMap L (Fin d → L))) := by
    let eBC := torsionBaseChangeIso A L 2
    exact ⟨((Grp.forget (Over (Spec (.of L)))).mapIso eBC).symm ≪≫ eSplit0⟩
  obtain ⟨N, i, hi_closed, hi_over, -⟩ :=
    (LineBundleClass.isVeryAmpleOver_iff_exists_fin_isClosedImmersion (R := K) (a := M)).mp hM_va
  have hi_eq : i ≫ projToSpec K (Fin N → K) = A.toOver.hom := by
    simpa [over_eq_projToSpec] using hi_over.comp_over
  obtain ⟨iL, hiL_closed, hiL_eq⟩ := exists_baseChange_proj_closedImmersion (L := L) A i hi_eq
  exact ⟨L, inferInstance, inferInstance, hfin_KL,
    finite_weakMordellWeil_two_of_split B iL hiL_eq hsplitB⟩

end MainTheorem

end

end TauCeti.AlgebraicGeometry.AbelianVariety
