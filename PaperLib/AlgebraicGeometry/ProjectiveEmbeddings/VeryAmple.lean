module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.AlgebraicGeometry.Group.Affine
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

import Mathlib.Algebra.MvPolynomial.Variables
import PaperLib.AlgebraicGeometry.Picard.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-!
# Very Ample Line-Bundle Classes and Invertible Sheaves

This module defines relative very ampleness over a commutative ring `R` for line-bundle classes
`TauCeti.AlgebraicGeometry.LineBundleClass` and invertible sheaves
`TauCeti.AlgebraicGeometry.InvertibleSheaf` via (locally closed) immersions into `Proj (Sym_R M)`
(EGA II 4.4.2 / Stacks 01VM), proves the free-coordinate characterization via
`Proj (Sym_R (Fin N → R))`, establishes the closed-immersion upgrade on proper `R`-schemes and the
characterization of projectivity as properness plus existence of a very ample line-bundle class,
establishes ampleness (on quasi-compact schemes), global generation, and immersion pullback
permanence (reusing `PaperLib.AlgebraicGeometry.Picard.Ample`), and exhibits concrete non-vacuity
and strict separation witnesses on `ℙ¹_ℚ`, `𝔸¹_ℚ`, and `Spec ℚ[X₀, X₁, …]`.

## Main declarations

- `TauCeti.AlgebraicGeometry.LineBundleClass.IsVeryAmpleOver`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsVeryAmpleOver`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.isVeryAmpleOver_iff_exists_fin`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.isVeryAmpleOver_iff_exists_isClosedImmersion`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.isVeryAmpleOver_iff_exists_fin_isClosedImmersion`:
  relative very ample line-bundle classes and invertible sheaves over `Spec R`, their
  free-coordinate equivalence, and their closed-immersion upgrade on proper `R`-schemes.
- `AlgebraicGeometry.Scheme.isProjectiveOver_iff_exists_isVeryAmpleOver`,
  `TauCeti.SymmetricAlgebra.isVeryAmpleOver_twistingSheaf_one`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.IsVeryAmpleOver.isProjectiveOver`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.IsVeryAmpleOver.isAmple`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsVeryAmpleOver.isAmple`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsVeryAmpleOver.isGloballyGenerated`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.IsVeryAmpleOver.pullback_of_isImmersion`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.IsVeryAmpleOver.pullback_of_isClosedImmersion`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsVeryAmpleOver.pullback_of_isImmersion`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsVeryAmpleOver.pullback_of_isClosedImmersion`:
  projectivity characterization, positivity, and pullback permanence.
- `TauCeti.AlgebraicGeometry.projectiveLine.isVeryAmpleOver_twistingSheaf_one`,
  `TauCeti.AlgebraicGeometry.projectiveLine.not_isVeryAmpleOver_one`,
  `TauCeti.AlgebraicGeometry.exists_isVeryAmpleOver_projectiveLine_rat`,
  `TauCeti.AlgebraicGeometry.not_isVeryAmpleOver_one_projectiveLine_rat`,
  `TauCeti.AlgebraicGeometry.isVeryAmpleOver_one_affineLine`,
  `TauCeti.AlgebraicGeometry.isVeryAmpleOver_one_affineLine_rat`,
  `TauCeti.AlgebraicGeometry.not_isProjectiveOver_affineLine_rat`,
  `TauCeti.AlgebraicGeometry.exists_isVeryAmpleOver_and_not_isProjectiveOver_rat`,
  `TauCeti.AlgebraicGeometry.not_isVeryAmpleOver_one_mvPolynomial_nat_rat`,
  `TauCeti.AlgebraicGeometry.exists_isAmple_and_isGloballyGenerated_and_not_isVeryAmpleOver_rat`:
  concrete non-vacuity and strict separation witnesses over `ℚ`.
-/

public section
open CategoryTheory AlgebraicGeometry TopologicalSpace

/-! ### Part 1: Very ample line-bundle classes and invertible sheaves -/

namespace TauCeti.AlgebraicGeometry
section VeryAmple
universe u

private theorem isClosedImmersion_of_isImmersion_of_isProper_projSym {R M : Type u} [CommRing R]
    [AddCommMonoid M] [Module R M] [Module.Finite R M] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (f : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M))
    [IsImmersion f] [f.IsOver (Spec (.of R))] : IsClosedImmersion f := by
  have _ : IsProper (f ≫ (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) ↘
      Spec (.of R))) := by
    rw [comp_over f (Spec (.of R))]; infer_instance
  have _ : IsProper f := IsProper.of_comp f
    (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) ↘ Spec (.of R))
  refine IsClosedImmersion.of_isPreimmersion f ?_
  rw [← Set.image_univ]; exact f.isClosedMap _ isClosed_univ

namespace LineBundleClass

/-- A line-bundle class `a ∈ Pic(X)` on `X` over `Spec R` is **very ample over `R`** if there exist
a finite `R`-module `M` and a (locally closed) immersion `f : X ⟶ Proj (Sym_R M)` over `Spec R`
with `a = f^* [𝒪(1)]` (EGA II 4.4.2 / Stacks 01VM). -/
def IsVeryAmpleOver (R : Type u) [CommRing R] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    (a : LineBundleClass X) : Prop :=
  ∃ (M : Type u) (_ : AddCommMonoid M) (_ : Module R M) (_ : Module.Finite R M)
    (f : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)),
    IsImmersion f ∧ f.IsOver (Spec (.of R)) ∧
      a = pullback f (mk ⟨Proj.twistingSheaf
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) 1, inferInstance⟩)

/-- Unfolding equation for `LineBundleClass.IsVeryAmpleOver`. -/
theorem isVeryAmpleOver_def (R : Type u) [CommRing R] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of R))] (a : LineBundleClass X) :
    a.IsVeryAmpleOver R =
      ∃ (M : Type u) (_ : AddCommMonoid M) (_ : Module R M) (_ : Module.Finite R M)
        (f : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)),
        IsImmersion f ∧ f.IsOver (Spec (.of R)) ∧
          a = pullback f (mk ⟨Proj.twistingSheaf
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) 1, inferInstance⟩) := by rfl

@[simp, grind =] theorem isVeryAmpleOver_iff (R : Type u) [CommRing R] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of R))] {a : LineBundleClass X} :
    a.IsVeryAmpleOver R ↔
      ∃ (M : Type u) (_ : AddCommMonoid M) (_ : Module R M) (_ : Module.Finite R M)
        (f : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)),
        IsImmersion f ∧ f.IsOver (Spec (.of R)) ∧
          a = pullback f (mk ⟨Proj.twistingSheaf
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) 1, inferInstance⟩) := by rfl

/-- **Free-coordinate characterization of very ampleness.** `a ∈ Pic(X)` is very ample over `R` iff
it pulls back `[𝒪(1)]` along an immersion over `Spec R` into `Proj (Sym_R (Fin N → R))`. -/
theorem isVeryAmpleOver_iff_exists_fin (R : Type u) [CommRing R] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of R))] {a : LineBundleClass X} :
    a.IsVeryAmpleOver R ↔
      ∃ (N : ℕ) (f : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin N → R))),
        IsImmersion f ∧ f.IsOver (Spec (.of R)) ∧
          a = pullback f (mk ⟨Proj.twistingSheaf
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin N → R)) 1, inferInstance⟩) := by
  refine ⟨fun ⟨M, _, _, _, f, _, _, ha⟩ ↦ ?_, fun ⟨N, f, hfI, hfO, ha⟩ ↦
    ⟨Fin N → R, inferInstance, inferInstance, inferInstance, f, hfI, hfO, ha⟩⟩
  obtain ⟨N, g, hg⟩ := Module.Finite.exists_fin' R M
  let φ := _root_.SymmetricAlgebra.gradedMap R g
  have hφ_surj : Function.Surjective φ := fun x ↦ by
    obtain ⟨y, rfl⟩ := _root_.SymmetricAlgebra.map_surjective R g hg x
    exact ⟨y, _root_.SymmetricAlgebra.gradedMap_apply R g y⟩
  have hφ_irrel := HomogeneousIdeal.irrelevant_le_map_of_surjective φ hφ_surj
  let j : Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) ⟶
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin N → R)) := Proj.map φ hφ_irrel
  have _ : IsClosedImmersion j := Proj.isClosedImmersion_map φ hφ_irrel hφ_surj
  have _ : j.IsOver (Spec (.of R)) := ⟨by
    rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec, TauCeti.SymmetricAlgebra.over_eq_projToSpec,
      TauCeti.SymmetricAlgebra.projToSpec_def, TauCeti.SymmetricAlgebra.projToSpec_def,
      ← Proj.toSpecCoeff_def, ← Proj.toSpecCoeff_def]
    refine Proj.map_toSpecCoeff _ φ hφ_irrel fun r ↦ Subtype.ext ?_
    change φ (algebraMap R _ r) = algebraMap R _ r
    rw [_root_.SymmetricAlgebra.gradedMap_apply, AlgHom.commutes]⟩
  have hpull : pullback j (mk ⟨Proj.twistingSheaf
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin N → R)) 1, inferInstance⟩) =
      mk ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) 1,
        inferInstance⟩ := by
    rw [pullback_mk, mk_eq_mk_iff]
    exact ⟨Proj.pullbackTwistingSheafIso φ hφ_irrel (_root_.SymmetricAlgebra.ι R (Fin N → R))
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R (Fin N → R))
      (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R (Fin N → R) id (by simp)) 1⟩
  exact ⟨N, f ≫ j, inferInstance, inferInstance, by rw [ha, ← hpull, pullback_comp]⟩

/-- When `X` is proper over `Spec R`, `a ∈ Pic(X)` is very ample over `R` iff it pulls back `[𝒪(1)]`
along a **closed** immersion over `Spec R` into `Proj (Sym_R M)` for some finite `R`-module `M`. -/
theorem isVeryAmpleOver_iff_exists_isClosedImmersion (R : Type u) [CommRing R] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of R))] [IsProper (X ↘ Spec (.of R))] {a : LineBundleClass X} :
    a.IsVeryAmpleOver R ↔
      ∃ (M : Type u) (_ : AddCommMonoid M) (_ : Module R M) (_ : Module.Finite R M)
        (f : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)),
        IsClosedImmersion f ∧ f.IsOver (Spec (.of R)) ∧
          a = pullback f (mk ⟨Proj.twistingSheaf
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) 1, inferInstance⟩) := by
  refine ⟨fun ⟨M, _, _, _, f, _, _, ha⟩ ↦
      ⟨M, inferInstance, inferInstance, inferInstance, f,
        isClosedImmersion_of_isImmersion_of_isProper_projSym f, inferInstance, ha⟩,
    fun ⟨M, _, _, _, f, _, _, ha⟩ ↦
      ⟨M, inferInstance, inferInstance, inferInstance, f, inferInstance, inferInstance, ha⟩⟩

/-- When `X` is proper over `Spec R`, `a ∈ Pic(X)` is very ample over `R` iff it pulls back `[𝒪(1)]`
along a **closed** immersion over `Spec R` into `Proj (Sym_R (Fin N → R))`. -/
theorem isVeryAmpleOver_iff_exists_fin_isClosedImmersion (R : Type u) [CommRing R] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of R))] [IsProper (X ↘ Spec (.of R))] {a : LineBundleClass X} :
    a.IsVeryAmpleOver R ↔
      ∃ (N : ℕ) (f : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin N → R))),
        IsClosedImmersion f ∧ f.IsOver (Spec (.of R)) ∧
          a = pullback f (mk ⟨Proj.twistingSheaf
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin N → R)) 1, inferInstance⟩) := by
  rw [isVeryAmpleOver_iff_exists_fin]
  exact exists_congr fun _ ↦ exists_congr fun f ↦
    ⟨fun ⟨_, _, ha⟩ ↦ ⟨isClosedImmersion_of_isImmersion_of_isProper_projSym f, inferInstance, ha⟩,
      fun ⟨_, _, ha⟩ ↦ ⟨inferInstance, inferInstance, ha⟩⟩

/-- Any proper scheme `X` over `Spec R` carrying a very ample line-bundle class is projective over
`R`. -/
theorem IsVeryAmpleOver.isProjectiveOver {R : Type u} [CommRing R] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of R))] [IsProper (X ↘ Spec (.of R))] {a : LineBundleClass X}
    (ha : a.IsVeryAmpleOver R) : X.IsProjectiveOver R := by
  obtain ⟨M, _, _, _, f, hfClosed, hfOver, -⟩ :=
    (isVeryAmpleOver_iff_exists_isClosedImmersion R).mp ha
  exact ⟨⟨M, inferInstance, inferInstance, inferInstance, f, hfClosed, hfOver⟩⟩

/-- Very ampleness over `R` is preserved by pullback along immersions over `Spec R`. -/
theorem IsVeryAmpleOver.pullback_of_isImmersion {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))] (g : Y ⟶ X)
    [IsImmersion g] [g.IsOver (Spec (.of R))] {a : LineBundleClass X}
    (ha : a.IsVeryAmpleOver R) : (pullback g a).IsVeryAmpleOver R := by
  obtain ⟨M, _, _, _, f, _, _, rfl⟩ := ha
  exact ⟨M, inferInstance, inferInstance, inferInstance, g ≫ f, inferInstance, inferInstance,
    pullback_comp g f _⟩

/-- Very ampleness over `R` is preserved by pullback along closed immersions over `Spec R`. -/
theorem IsVeryAmpleOver.pullback_of_isClosedImmersion {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))] (g : Y ⟶ X)
    [IsClosedImmersion g] [g.IsOver (Spec (.of R))] {a : LineBundleClass X}
    (ha : a.IsVeryAmpleOver R) : (pullback g a).IsVeryAmpleOver R :=
  ha.pullback_of_isImmersion g

/-- On a quasi-compact `R`-scheme `X`, every very ample line-bundle class over `R` is ample on
`X`. -/
theorem IsVeryAmpleOver.isAmple {R : Type u} [CommRing R] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of R))] [CompactSpace X] {a : LineBundleClass X}
    (ha : a.IsVeryAmpleOver R) : a.IsAmple := by
  obtain ⟨M, _, _, _, f, _, -, rfl⟩ := ha
  exact LineBundleClass.IsAmple.pullback_of_isImmersion f
    (TauCeti.SymmetricAlgebra.isAmple_twistingSheaf R M Nat.one_pos)

end LineBundleClass

namespace InvertibleSheaf

/-- An invertible sheaf `L` on `X` over `Spec R` is **very ample over `R`** if `[L] ∈ Pic(X)` is
very ample over `R` (EGA II 4.4.2 / Stacks 01VM). -/
def IsVeryAmpleOver (R : Type u) [CommRing R] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    (L : InvertibleSheaf X) : Prop := (LineBundleClass.mk L).IsVeryAmpleOver R

/-- Unfolding equation for `InvertibleSheaf.IsVeryAmpleOver`. -/
theorem isVeryAmpleOver_def (R : Type u) [CommRing R] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of R))] (L : InvertibleSheaf X) :
    L.IsVeryAmpleOver R = (LineBundleClass.mk L).IsVeryAmpleOver R := by rfl

@[simp, grind =] theorem isVeryAmpleOver_iff (R : Type u) [CommRing R] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of R))] {L : InvertibleSheaf X} :
    L.IsVeryAmpleOver R ↔ (LineBundleClass.mk L).IsVeryAmpleOver R := by rfl

/-- On a quasi-compact `R`-scheme `X`, every invertible sheaf very ample over `R` has ample Picard
class on `X`. -/
theorem IsVeryAmpleOver.isAmple {R : Type u} [CommRing R] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of R))] [CompactSpace X] {L : InvertibleSheaf X}
    (hL : L.IsVeryAmpleOver R) : (LineBundleClass.mk L).IsAmple :=
  LineBundleClass.IsVeryAmpleOver.isAmple hL

/-- Every invertible sheaf very ample over `R` is globally generated. -/
theorem IsVeryAmpleOver.isGloballyGenerated {R : Type u} [CommRing R] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of R))] {L : InvertibleSheaf X} (hL : L.IsVeryAmpleOver R) :
    L.IsGloballyGenerated := by
  obtain ⟨M, _, _, _, f, _, -, hmk⟩ := hL
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R M
  let O1 : InvertibleSheaf (Proj 𝒜) := ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩
  have hO1_gen : O1.IsGloballyGenerated :=
    Proj.isGloballyGenerated_twistingSheaf (_root_.SymmetricAlgebra.ι R M)
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M)
      (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M id (by simp)) 1
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff] at hmk; obtain ⟨e⟩ := hmk
  refine (isGloballyGenerated_iff_of_iso e.symm).mp (isGloballyGenerated_iff.mpr fun x ↦ ?_)
  obtain ⟨s, hfx⟩ := isGloballyGenerated_iff.mp hO1_gen (f.base x)
  exact ⟨f.pullbackSections O1.obj ⊤ s,
    (nonvanishingLocus_pullbackSections f O1 ⊤ s).symm ▸ hfx⟩

/-- Very ampleness of invertible sheaves over `R` is preserved under pullback along immersions over
`Spec R`. -/
theorem IsVeryAmpleOver.pullback_of_isImmersion {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))] (g : Y ⟶ X)
    [IsImmersion g] [g.IsOver (Spec (.of R))] {L : InvertibleSheaf X}
    (hL : L.IsVeryAmpleOver R) : ((InvertibleSheaf.pullback g).obj L).IsVeryAmpleOver R := by
  rw [isVeryAmpleOver_iff, ← LineBundleClass.pullback_mk]
  exact LineBundleClass.IsVeryAmpleOver.pullback_of_isImmersion g hL

/-- Very ampleness of invertible sheaves over `R` is preserved under pullback along closed
immersions over `Spec R`. -/
theorem IsVeryAmpleOver.pullback_of_isClosedImmersion {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))] (g : Y ⟶ X)
    [IsClosedImmersion g] [g.IsOver (Spec (.of R))] {L : InvertibleSheaf X}
    (hL : L.IsVeryAmpleOver R) : ((InvertibleSheaf.pullback g).obj L).IsVeryAmpleOver R :=
  hL.pullback_of_isImmersion g

end InvertibleSheaf
end VeryAmple
end TauCeti.AlgebraicGeometry

namespace TauCeti.SymmetricAlgebra
universe u

/-- On `Proj (Sym_R M)` for any finite `R`-module `M`, `[𝒪(1)]` is very ample over `R`. -/
theorem isVeryAmpleOver_twistingSheaf_one (R M : Type u) [CommRing R] [AddCommMonoid M]
    [Module R M] [Module.Finite R M] :
    (TauCeti.AlgebraicGeometry.LineBundleClass.mk
      ⟨Proj.twistingSheaf (homogeneousSubmodule R M) 1, inferInstance⟩).IsVeryAmpleOver R :=
  ⟨M, inferInstance, inferInstance, inferInstance, 𝟙 _, inferInstance, inferInstance,
    (TauCeti.AlgebraicGeometry.LineBundleClass.pullback_id _).symm⟩

end TauCeti.SymmetricAlgebra

namespace AlgebraicGeometry.Scheme
universe u

/-- **Projectivity characterization via very ample line bundles.** A scheme `X` over `Spec R` is
projective over `R` if and only if `X` is proper over `Spec R` and carries a line-bundle class very
ample over `R`. -/
theorem isProjectiveOver_iff_exists_isVeryAmpleOver (R : Type u) [CommRing R] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of R))] :
    X.IsProjectiveOver R ↔
      IsProper (X ↘ Spec (.of R)) ∧
        ∃ a : TauCeti.AlgebraicGeometry.LineBundleClass X, a.IsVeryAmpleOver R := by
  refine ⟨fun hX ↦ ?_, fun ⟨_, _, ha⟩ ↦ ha.isProjectiveOver⟩
  obtain ⟨M, _, _, _, f, _, hfOver⟩ := hX.exists_isClosedImmersion
  exact ⟨inferInstance, _, M, inferInstance, inferInstance, inferInstance, f, inferInstance,
    hfOver, rfl⟩

end AlgebraicGeometry.Scheme

/-! ### Part 2: Concrete `[Nontrivial]` witnesses and strict separation over `ℚ` -/

namespace TauCeti.AlgebraicGeometry
section Witnesses
universe u

namespace projectiveLine

/-- On `ℙ¹_K` over any field `K`, `[𝒪(1)]` is very ample over `K`. -/
theorem isVeryAmpleOver_twistingSheaf_one (K : Type u) [Field K] :
    (LineBundleClass.mk
      (⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) 1,
        inferInstance⟩ : InvertibleSheaf (projectiveLine K))).IsVeryAmpleOver K :=
  TauCeti.SymmetricAlgebra.isVeryAmpleOver_twistingSheaf_one K (Fin 2 → K)

/-- On `ℙ¹_K` over any field `K`, the trivial class `1 = [𝒪]` is not very ample over `K`. -/
theorem not_isVeryAmpleOver_one (K : Type u) [Field K] :
    ¬ (1 : LineBundleClass (projectiveLine K)).IsVeryAmpleOver K := fun h ↦ by
  have _ : CompactSpace (projectiveLine K) := (isAmple_twistingSheaf_one K).compactSpace
  exact not_isAmple_one K h.isAmple

end projectiveLine

/-- Positive non-vacuity witness on `ℙ¹_ℚ`: `[𝒪(1)] ∈ Pic(ℙ¹_ℚ)` is very ample over `ℚ`. -/
theorem exists_isVeryAmpleOver_projectiveLine_rat :
    ∃ a : LineBundleClass (projectiveLine ℚ), a.IsVeryAmpleOver ℚ :=
  ⟨LineBundleClass.mk
    ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) 1,
      inferInstance⟩, projectiveLine.isVeryAmpleOver_twistingSheaf_one ℚ⟩

/-- Negative non-tautology witness on `ℙ¹_ℚ`: `1 = [𝒪] ∈ Pic(ℙ¹_ℚ)` is not very ample over `ℚ`. -/
theorem not_isVeryAmpleOver_one_projectiveLine_rat :
    ¬ (1 : LineBundleClass (projectiveLine ℚ)).IsVeryAmpleOver ℚ :=
  projectiveLine.not_isVeryAmpleOver_one ℚ

/-- On `𝔸¹_R = Spec R[T]` over `Spec R`, the trivial class `1 = [𝒪]` is very ample over `R` via
the standard open immersion `𝔸¹_R ↪ ℙ¹_R`. -/
theorem isVeryAmpleOver_one_affineLine (R : Type u) [CommRing R] :
    (1 : LineBundleClass (Spec (.of (Polynomial R)))).IsVeryAmpleOver R := by
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
  let O1 : InvertibleSheaf (projectiveLine R) := ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩
  let j : Spec (.of (Polynomial R)) ⟶ projectiveLine R := projectiveLine.polynomialChartι R 0
  have hjOver : j.IsOver (Spec (.of R)) := ⟨projectiveLine.polynomialChartι_over R 0⟩
  refine ⟨Fin 2 → R, inferInstance, inferInstance, inferInstance, j, inferInstance, hjOver, ?_⟩
  change (1 : LineBundleClass _) = LineBundleClass.pullback j (LineBundleClass.mk O1)
  rw [LineBundleClass.pullback_mk]
  symm
  rw [LineBundleClass.mk_eq_one_iff_exists_nonvanishingLocus_eq_top]
  let s : Γ(O1.obj, ⊤) := Proj.toTwistingSheaf 𝒜 rfl ⊤
    ⟨projectiveLine.coord R 0, projectiveLine.coord_mem R 0⟩
  refine ⟨j.pullbackSections O1.obj ⊤ s,
    (InvertibleSheaf.nonvanishingLocus_pullbackSections j O1 ⊤ s).trans ?_⟩
  have hnv : O1.obj.nonvanishingLocus s = Proj.basicOpen 𝒜 (projectiveLine.coord R 0) :=
    Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
      (fun i : ULift.{u} (Fin 2) ↦ projectiveLine.coord R i.down)
      (fun i ↦ projectiveLine.coord_mem R i.down)
      (by simpa only [iSup_ulift] using projectiveLine.iSup_basicOpen_coord_eq_top R) 1
      ⟨projectiveLine.coord R 0, projectiveLine.coord_mem R 0⟩
  rw [hnv, ← projectiveLine.opensRange_polynomialChartι R 0]
  ext x
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩

/-- On `𝔸¹_ℚ = Spec ℚ[T]` over `Spec ℚ`, the trivial class `1 = [𝒪]` is very ample over `ℚ`. -/
theorem isVeryAmpleOver_one_affineLine_rat :
    (1 : LineBundleClass (Spec (.of (Polynomial ℚ)))).IsVeryAmpleOver ℚ :=
  isVeryAmpleOver_one_affineLine ℚ

/-- `𝔸¹_ℚ = Spec ℚ[T]` is not projective over `ℚ` (since it is affine and not finite over `ℚ`). -/
theorem not_isProjectiveOver_affineLine_rat :
    ¬ (Spec (.of (Polynomial ℚ))).IsProjectiveOver ℚ := by
  intro hproj
  have hProper_over : IsProper (Spec (.of (Polynomial ℚ)) ↘ Spec (.of ℚ)) :=
    Scheme.IsProjectiveOver.isProper ℚ
  let φ : CommRingCat.of ℚ ⟶ CommRingCat.of (Polynomial ℚ) :=
    CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ))
  have _ : IsFinite (Spec.map φ) :=
    IsFinite.iff_isProper_and_isAffineHom.mpr ⟨hProper_over, inferInstance⟩
  obtain ⟨p, hp, hpX⟩ := ((IsIntegralHom.SpecMap_iff (φ := φ)).mp inferInstance) Polynomial.X
  change Polynomial.eval₂ (algebraMap ℚ (Polynomial ℚ)) Polynomial.X p = 0 at hpX
  rw [← Polynomial.aeval_def, Polynomial.aeval_X_left_apply] at hpX; exact hp.ne_zero hpX

/-- **Strict separation over `ℚ` between very ampleness and projectivity.** On the nontrivial
scheme `𝔸¹_ℚ = Spec ℚ[T]` over `Spec ℚ`, `1 = [𝒪]` is very ample over `ℚ` (via `𝔸¹_ℚ ↪ ℙ¹_ℚ`),
yet `𝔸¹_ℚ` is not projective over `ℚ`. -/
theorem exists_isVeryAmpleOver_and_not_isProjectiveOver_rat :
    Nontrivial (Spec (.of (Polynomial ℚ))) ∧
      (1 : LineBundleClass (Spec (.of (Polynomial ℚ)))).IsVeryAmpleOver ℚ ∧
      ¬ (Spec (.of (Polynomial ℚ))).IsProjectiveOver ℚ := by
  refine ⟨?_, isVeryAmpleOver_one_affineLine_rat, not_isProjectiveOver_affineLine_rat⟩
  refine ⟨⟨PrimeSpectrum.comap (Polynomial.evalRingHom 0) ⊥,
    PrimeSpectrum.comap (Polynomial.evalRingHom 1) ⊥, fun h ↦ one_ne_zero (α := ℚ) ?_⟩⟩
  have hX : (Polynomial.X : Polynomial ℚ) ∈
      (PrimeSpectrum.comap (Polynomial.evalRingHom 0) (⊥ : PrimeSpectrum ℚ)).asIdeal := by
    change Polynomial.evalRingHom 0 Polynomial.X ∈ (⊥ : Ideal ℚ); simp
  rw [h] at hX; simp [PrimeSpectrum.comap_asIdeal] at hX

/-- On `Spec ℚ[X₀, X₁, …]` over `Spec ℚ`, the trivial class `1 = [𝒪]` is not very ample over `ℚ`,
because any `ℚ`-scheme admitting an immersion into `Proj (Sym_ℚ M)` is locally of finite type over
`Spec ℚ`. -/
theorem not_isVeryAmpleOver_one_mvPolynomial_nat_rat :
    ¬ (1 : LineBundleClass (Spec (.of (MvPolynomial ℕ ℚ)))).IsVeryAmpleOver ℚ := by
  classical
  intro hvery
  obtain ⟨M, _, _, _, f, _, hfOver, -⟩ := hvery
  have hLFT : LocallyOfFiniteType (Spec (.of (MvPolynomial ℕ ℚ)) ↘ Spec (.of ℚ)) := by
    rw [← comp_over f (Spec (.of ℚ))]
    infer_instance
  have hFT : Algebra.FiniteType ℚ (MvPolynomial ℕ ℚ) :=
    RingHom.finiteType_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hLFT)
  obtain ⟨S, hS⟩ := hFT.out
  let N : ℕ := (S.biUnion MvPolynomial.vars).sup id + 1
  let ev₀ : MvPolynomial ℕ ℚ →ₐ[ℚ] ℚ := MvPolynomial.aeval (fun _ : ℕ ↦ (0 : ℚ))
  let ev₁ : MvPolynomial ℕ ℚ →ₐ[ℚ] ℚ := MvPolynomial.aeval (fun n : ℕ ↦ if n = N then 1 else 0)
  have heq : ev₀ = ev₁ := by
    refine AlgHom.ext fun p ↦ ?_
    have hp : p ∈ Algebra.adjoin ℚ (S : Set (MvPolynomial ℕ ℚ)) := hS.symm ▸ trivial
    refine Algebra.adjoin_induction (fun q hq ↦ ?_) (fun r ↦ by simp [ev₀, ev₁])
      (fun x y _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
      (fun x y _ _ hx hy ↦ by rw [map_mul, map_mul, hx, hy]) hp
    dsimp only [ev₀, ev₁]
    rw [MvPolynomial.aeval_eq_constantCoeff_of_vars (fun _ _ ↦ rfl),
      MvPolynomial.aeval_eq_constantCoeff_of_vars]
    intro n hn
    have hlt : n < N := Nat.lt_succ_of_le <|
      Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨q, hq, hn⟩)
    simp [hlt.ne]
  have h01 := AlgHom.congr_fun heq (MvPolynomial.X N)
  simp [ev₀, ev₁] at h01

/-- **Strict separation over `ℚ` between ampleness + global generation and very ampleness.** On
the nontrivial `ℚ`-scheme `Spec ℚ[X₀, X₁, …]` (which is not of finite type over `ℚ`), `𝒪` has ample
class and is globally generated, yet is not very ample over `ℚ`. -/
theorem exists_isAmple_and_isGloballyGenerated_and_not_isVeryAmpleOver_rat :
    Nontrivial (Spec (.of (MvPolynomial ℕ ℚ))) ∧
      (LineBundleClass.mk (InvertibleSheaf.trivial (Spec (.of (MvPolynomial ℕ ℚ))))).IsAmple ∧
      (InvertibleSheaf.trivial (Spec (.of (MvPolynomial ℕ ℚ)))).IsGloballyGenerated ∧
      ¬ (InvertibleSheaf.trivial (Spec (.of (MvPolynomial ℕ ℚ)))).IsVeryAmpleOver ℚ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨⟨PrimeSpectrum.comap (MvPolynomial.eval (fun _ : ℕ ↦ (0 : ℚ))) ⊥,
      PrimeSpectrum.comap (MvPolynomial.eval (fun _ : ℕ ↦ (1 : ℚ))) ⊥,
      fun h ↦ one_ne_zero (α := ℚ) ?_⟩⟩
    have hX : (MvPolynomial.X 0 : MvPolynomial ℕ ℚ) ∈
        (PrimeSpectrum.comap (MvPolynomial.eval (fun _ : ℕ ↦ (0 : ℚ)))
          (⊥ : PrimeSpectrum ℚ)).asIdeal := by
      change MvPolynomial.eval (fun _ : ℕ ↦ (0 : ℚ)) (MvPolynomial.X 0) ∈ (⊥ : Ideal ℚ); simp
    rw [h] at hX; simp [PrimeSpectrum.comap_asIdeal] at hX
  · rw [LineBundleClass.mk_trivial]; exact LineBundleClass.isAmple_one
  · obtain ⟨s, hs⟩ := LineBundleClass.mk_eq_one_iff_exists_nonvanishingLocus_eq_top.mp
      (LineBundleClass.mk_trivial (X := Spec (.of (MvPolynomial ℕ ℚ))))
    exact InvertibleSheaf.isGloballyGenerated_iff.mpr fun x ↦ ⟨s, hs.symm ▸ Opens.mem_top x⟩
  · rw [InvertibleSheaf.isVeryAmpleOver_iff, LineBundleClass.mk_trivial]
    exact not_isVeryAmpleOver_one_mvPolynomial_nat_rat

end Witnesses
end TauCeti.AlgebraicGeometry
