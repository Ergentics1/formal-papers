module

public import PaperLib.RingTheory.GradedResolution.BettiTable
public import PaperLib.RingTheory.GradedResolution.KoszulResolution
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import TauCeti.Algebra.Category.GradedModuleCat.Abelian
public import TauCeti.Algebra.Category.GradedModuleCat.FiniteLength
public import TauCeti.Algebra.Category.GradedModuleCat.Ideal
public import TauCeti.Algebra.Category.GradedModuleCat.Shift
public import TauCeti.Algebra.Homology.Ext.Equivalence

import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.MinimalResolution
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Castelnuovo–Mumford Regularity: Foundations, Finite-Dimensional Modules, and Short Exact Sequences

This module develops canonical Castelnuovo–Mumford regularity for `ℤ`-graded modules and
homogeneous ideals over the standard `ℤ`-graded polynomial ring `R = MvPolynomial (Fin n) K` over
a field `K` (`𝒜 = TauCeti.mvPolynomialIntegerGrade K n`).

## Main declarations

- `TauCeti.mvPolynomialKoszulResidueObj`, `TauCeti.instHasExtGradedModuleCatMvPolynomial`:
  the degree-`0` residue field object `R ⧸ 𝔪` and canonical `HasExt` instance.
- `TauCeti.IsCastelnuovoMumfordRegular`, `TauCeti.castelnuovoMumfordReg`:
  canonical Castelnuovo–Mumford regularity via `GradedExt` against `R ⧸ 𝔪`, together with
  invariance under isomorphism, shift translation, and agreement with minimal free resolutions.
- `TauCeti.ext_eq_zero_of_gt_of_finite`, `TauCeti.not_subsingleton_gradedExt_top_of_finite`,
  `TauCeti.castelnuovoMumfordReg_eq_maxDeg_of_finite`:
  projective-dimension vanishing, top-degree `Ext^n` nonvanishing, and maximal-degree regularity
  formula for finite-dimensional graded modules.
- `TauCeti.castelnuovoMumfordReg_le_max_of_shortExact₂`,
  `TauCeti.castelnuovoMumfordReg_le_max_of_shortExact₁`,
  `TauCeti.castelnuovoMumfordReg_le_max_of_shortExact₃`, `Ideal.quotientObj`,
  `Ideal.castelnuovoMumfordReg`, `Ideal.castelnuovoMumfordReg_eq_quotient_add_one`,
  `Ideal.castelnuovoMumfordReg_span_X`:
  short-exact-sequence regularity inequalities, the ideal–quotient shift law, and regularity of the
  irrelevant maximal ideal.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped DirectSum BigOperators

namespace TauCeti

universe u

attribute [local instance] mvPolynomialIntegerGradedAlgebra

/-! ### 1. Residue Field Object, `HasExt`, and Canonical Castelnuovo–Mumford Regularity -/

section GradeHelpers

variable {K : Type u} [Field K] {n : ℕ}

private theorem eq_C_constantCoeff_of_mem_grade_zero
    {a : MvPolynomial (Fin n) K} (ha : a ∈ mvPolynomialIntegerGrade K n 0) :
    a = MvPolynomial.C (MvPolynomial.constantCoeff a) := by
  rw [← Nat.cast_zero, mvPolynomialIntegerGrade_natCast,
    MvPolynomial.mem_homogeneousSubmodule] at ha
  ext s
  rw [MvPolynomial.coeff_C]
  split_ifs with hs
  · subst hs; exact (MvPolynomial.constantCoeff_eq a).symm
  · refine ha.coeff_eq_zero fun hdeg ↦ hs (Finsupp.ext fun i ↦ ?_).symm
    by_contra hi
    exact hi ((Finset.sum_eq_zero_iff.mp hdeg) i (Finsupp.mem_support_iff.mpr hi))

private theorem constantCoeff_eq_zero_of_mem_grade_pos
    {q : ℤ} (hq : 0 < q) {a : MvPolynomial (Fin n) K} (ha : a ∈ mvPolynomialIntegerGrade K n q) :
    MvPolynomial.constantCoeff a = 0 := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hq.le
  have hm : m ≠ 0 := by omega
  rw [mvPolynomialIntegerGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at ha
  rw [MvPolynomial.constantCoeff_eq]
  exact ha.coeff_eq_zero (by simp [hm.symm])

end GradeHelpers

section Setup

variable (K : Type u) [Field K] (n : ℕ)

/-- The canonical residue field object `R ⧸ 𝔪` (`R = MvPolynomial (Fin n) K`,
`𝔪 = Ideal.span (Set.range MvPolynomial.X)`) concentrated in internal degree `0`. -/
noncomputable abbrev mvPolynomialKoszulResidueObj :
    GradedModuleCat.{u} (mvPolynomialIntegerGrade K n) :=
  koszulQuotientObj (mvPolynomialIntegerGrade K n) (fun _ : Fin n ↦ 1)
    (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) (X_mem_mvPolynomialIntegerGrade_one K n)

/-- Canonical `HasExt` instance on `GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)` from
`GradedModuleCat.enoughProjectives`. -/
instance instHasExtGradedModuleCatMvPolynomial :
    HasExt.{u} (GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) :=
  CategoryTheory.hasExt_of_enoughProjectives.{u}
    (GradedModuleCat.{u} (mvPolynomialIntegerGrade K n))

/-- The residue field object `mvPolynomialKoszulResidueObj K n` is concentrated in internal
degree `0`. -/
theorem mvPolynomialKoszulResidueObj_piece_eq_bot {q : ℤ} (hq : q ≠ 0) :
    (mvPolynomialKoszulResidueObj K n).grading.piece q = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨a, ha, rfl⟩ := (mem_koszulQuotientGrading_piece_iff _ _ _ _).mp hy
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · rw [mvPolynomialIntegerGrade_of_neg K n hlt] at ha
    have ha0 : a = 0 := ha
    simp [ha0]
  · have hmem : a ∈ Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) := by
      change a ∈ MvPolynomial.idealOfVars (Fin n) K
      rw [← MvPolynomial.ker_constantCoeff]
      exact RingHom.mem_ker.mpr (constantCoeff_eq_zero_of_mem_grade_pos hgt ha)
    exact (Submodule.mem_bot K).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)

/-- The residue field object `mvPolynomialKoszulResidueObj K n` is finite-dimensional over `K`. -/
instance instFiniteMvPolynomialResidueObj : Module.Finite K (mvPolynomialKoszulResidueObj K n) :=
  Module.Finite.equiv (mvPolynomialQuotientVarsAlgEquiv K n).toLinearEquiv.symm

/-- The residue field object `mvPolynomialKoszulResidueObj K n` has `K`-dimension `1`. -/
theorem finrank_mvPolynomialKoszulResidueObj :
    Module.finrank K (mvPolynomialKoszulResidueObj K n) = 1 := by
  rw [(mvPolynomialQuotientVarsAlgEquiv K n).toLinearEquiv.finrank_eq, Module.finrank_self]

/-- The degree-`0` piece of `mvPolynomialKoszulResidueObj K n` is nonzero (`≠ ⊥`). -/
theorem mvPolynomialResidueObj_piece_zero_ne_bot :
    (mvPolynomialKoszulResidueObj K n).grading.piece 0 ≠ ⊥ := by
  have : Nontrivial (mvPolynomialKoszulResidueObj K n) :=
    (mvPolynomialQuotientVarsAlgEquiv K n).toEquiv.nontrivial
  rw [GradedModuleCat.piece_eq_top_of_concentrated (fun _ hq ↦
    mvPolynomialKoszulResidueObj_piece_eq_bot K n hq)]
  exact top_ne_bot

end Setup

section WithTopWithBotHelpers

private theorem withTop_withBot_add_cancel (x : WithTop (WithBot ℤ)) (d : ℤ) :
    x + ((d : WithBot ℤ) : WithTop (WithBot ℤ)) + (((-d : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) =
      x := by
  cases x with
  | top => rfl
  | coe r =>
    cases r with
    | bot => rfl
    | coe a => change (((a + d + -d : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) = _; simp

private theorem withTop_withBot_le_add_iff {x y : WithTop (WithBot ℤ)} {d : ℤ} :
    x ≤ y + ((d : WithBot ℤ) : WithTop (WithBot ℤ)) ↔
      x + (((-d : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤ y := by
  cases x with
  | top =>
    cases y with
    | top => simp
    | coe r =>
      cases r with
      | bot => rfl
      | coe b =>
        change (⊤ : WithTop (WithBot ℤ)) ≤ (((b + d : ℤ) : WithBot ℤ) : _) ↔
          (⊤ : WithTop (WithBot ℤ)) ≤ ((b : WithBot ℤ) : _); simp
  | coe rx =>
    cases rx with
    | bot => change (⊥ : WithTop (WithBot ℤ)) ≤ _ ↔ (⊥ : WithTop (WithBot ℤ)) ≤ _; simp
    | coe a =>
      cases y with
      | top => simp
      | coe ry =>
        cases ry with
        | bot =>
          change (((a : WithBot ℤ) : WithTop (WithBot ℤ)) ≤ ((⊥ : WithBot ℤ) : _)) ↔
            (((a + -d : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤ ((⊥ : WithBot ℤ) : _)
          simp only [WithTop.coe_le_coe, le_bot_iff, WithBot.coe_ne_bot]
        | coe b =>
          change (((a : WithBot ℤ) : WithTop (WithBot ℤ)) ≤ (((b + d : ℤ) : WithBot ℤ) : _)) ↔
            (((a + -d : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤ ((b : WithBot ℤ) : _)
          simp only [WithTop.coe_le_coe, WithBot.coe_le_coe]; omega

private theorem withTop_withBot_add_le_iff {x y : WithTop (WithBot ℤ)} {d : ℤ} :
    x + ((d : WithBot ℤ) : WithTop (WithBot ℤ)) ≤ y ↔
      x ≤ y + (((-d : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
  simpa [neg_neg] using (withTop_withBot_le_add_iff (x := x) (y := y) (d := -d)).symm

private theorem withTop_withBot_add_le_add_right {x y : WithTop (WithBot ℤ)} (h : x ≤ y) (d : ℤ) :
    x + ((d : WithBot ℤ) : WithTop (WithBot ℤ)) ≤ y + ((d : WithBot ℤ) : WithTop (WithBot ℤ)) := by
  rw [withTop_withBot_le_add_iff, withTop_withBot_add_cancel]; exact h

private theorem withTop_withBot_le_add_one (x : WithTop (WithBot ℤ)) :
    x ≤ x + (((1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
  cases x with
  | top => rfl
  | coe r =>
    cases r with
    | bot => rfl
    | coe a =>
      change (((a : WithBot ℤ) : WithTop (WithBot ℤ)) ≤ (((a + 1 : ℤ) : WithBot ℤ) : _))
      simp only [WithTop.coe_le_coe, WithBot.coe_le_coe]; omega

end WithTopWithBotHelpers

section RegularityDef

variable {K : Type u} [Field K] {n : ℕ}

/-- A graded `MvPolynomial (Fin n) K`-module `M` is **`r`-regular** (`r : WithBot ℤ`) in the sense
of Castelnuovo–Mumford when `Ext^i(M, (R ⧸ 𝔪){j}) = 0` for all `i : ℕ` and `j : ℤ` with
`j - i > r`. -/
def IsCastelnuovoMumfordRegular
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) (r : WithBot ℤ) : Prop :=
  ∀ (i : ℕ) (j : ℤ), r < ((j - i : ℤ) : WithBot ℤ) →
    Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialIntegerGrade K n))
      M (mvPolynomialKoszulResidueObj K n) i j)

/-- Defining equation for `IsCastelnuovoMumfordRegular`. -/
theorem isCastelnuovoMumfordRegular_def
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) (r : WithBot ℤ) :
    IsCastelnuovoMumfordRegular M r =
      ∀ (i : ℕ) (j : ℤ), r < ((j - i : ℤ) : WithBot ℤ) →
        Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialIntegerGrade K n))
          M (mvPolynomialKoszulResidueObj K n) i j) := rfl

/-- Characterization of `IsCastelnuovoMumfordRegular` via vanishing of `GradedExt`. -/
@[grind =]
theorem isCastelnuovoMumfordRegular_iff
    {M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)} {r : WithBot ℤ} :
    IsCastelnuovoMumfordRegular M r ↔
      ∀ (i : ℕ) (j : ℤ), r < ((j - i : ℤ) : WithBot ℤ) →
        Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialIntegerGrade K n))
          M (mvPolynomialKoszulResidueObj K n) i j) := Iff.rfl

/-- The **canonical Castelnuovo–Mumford regularity** of a graded `MvPolynomial (Fin n) K`-module
`M`, defined in `WithTop (WithBot ℤ)` as `sup {j - i | Ext^i(M, (R ⧸ 𝔪){j}) ≠ 0}`. -/
noncomputable def castelnuovoMumfordReg
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) : WithTop (WithBot ℤ) :=
  sSup ((fun p : ℕ × ℤ ↦ (((p.2 - p.1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ))) ''
    {p | ¬ Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialIntegerGrade K n))
      M (mvPolynomialKoszulResidueObj K n) p.1 p.2)})

/-- Defining equation for `castelnuovoMumfordReg`. -/
theorem castelnuovoMumfordReg_def
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) :
    castelnuovoMumfordReg M =
      sSup ((fun p : ℕ × ℤ ↦ (((p.2 - p.1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ))) ''
        {p | ¬ Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialIntegerGrade K n))
          M (mvPolynomialKoszulResidueObj K n) p.1 p.2)}) := rfl

/-- `castelnuovoMumfordReg M ≤ r` (`r : WithBot ℤ`) holds if and only if `M` is `r`-regular. -/
@[simp, grind =]
theorem castelnuovoMumfordReg_le_coe_iff
    {M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)} {r : WithBot ℤ} :
    castelnuovoMumfordReg M ≤ (r : WithTop (WithBot ℤ)) ↔ IsCastelnuovoMumfordRegular M r := by
  rw [castelnuovoMumfordReg_def, sSup_le_iff, isCastelnuovoMumfordRegular_iff]
  refine ⟨fun h i j hlt ↦ by_contra fun hns ↦ not_lt_of_ge
      (WithTop.coe_le_coe.mp (h _ ⟨(i, j), hns, rfl⟩)) hlt, ?_⟩
  rintro h _ ⟨⟨i, j⟩, hns, rfl⟩
  exact WithTop.coe_le_coe.mpr (by_contra fun hgt ↦ hns (h i j (lt_of_not_ge hgt)))

/-- Every bidegree `(i, j)` with nonzero `GradedExt` bounds `castelnuovoMumfordReg M` below by
`j - i`. -/
theorem le_castelnuovoMumfordReg_of_not_subsingleton
    {M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)} {i : ℕ} {j : ℤ}
    (h : ¬ Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialIntegerGrade K n))
      M (mvPolynomialKoszulResidueObj K n) i j)) :
    (((j - i : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤ castelnuovoMumfordReg M :=
  le_sSup ⟨(i, j), h, rfl⟩

/-- A zero graded module has Castelnuovo–Mumford regularity `⊥` (`-∞`). -/
theorem castelnuovoMumfordReg_of_isZero
    {M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)} (hM : IsZero M) :
    castelnuovoMumfordReg M = ⊥ :=
  le_bot_iff.mp (castelnuovoMumfordReg_le_coe_iff.mpr fun i _ _ ↦
    subsingleton_ext_of_isZero_left hM _ i)

/-- Castelnuovo–Mumford regularity is invariant under isomorphism in `GradedModuleCat`. -/
theorem castelnuovoMumfordReg_eq_of_iso
    {M N : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)} (e : M ≅ N) :
    castelnuovoMumfordReg M = castelnuovoMumfordReg N := by
  rw [castelnuovoMumfordReg_def, castelnuovoMumfordReg_def]
  congr 2; ext ⟨i, j⟩
  exact not_congr (extAddEquivOfIso e (Iso.refl _) i).toEquiv.subsingleton_congr

/-- Grading shift equivalence on `GradedExt`: shifting the first argument by `d : ℤ` shifts the
internal degree `j` by `- d`. -/
noncomputable def gradedExtShiftObjAddEquiv
    (M N : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) (d : ℤ) (i : ℕ) (j : ℤ) :
    GradedExt.{u} (GradedModuleCat.shift (mvPolynomialIntegerGrade K n)) (M.shiftObj d) N i j ≃+
      GradedExt.{u} (GradedModuleCat.shift (mvPolynomialIntegerGrade K n)) M N i (j - d) := by
  let 𝒜 := mvPolynomialIntegerGrade K n
  let e := (GradedModuleCat.shift 𝒜) ^ (-d)
  have : e.functor.Additive := e.functor.additive_of_preserves_binary_products
  refine (e.extAddEquiv (M.shiftObj d) _ i).trans (extAddEquivOfIso
    ((GradedModuleCat.shiftPowIso 𝒜 (-d)).app (M.shiftObj d) ≪≫
      (GradedModuleCat.shiftFunctorAddIso 𝒜 d (-d)).app M ≪≫
      eqToIso (by simp [GradedModuleCat.shiftObj]) ≪≫ (GradedModuleCat.shiftFunctorZeroIso 𝒜).app M)
    ((GradedModuleCat.shiftPowIso 𝒜 (-d)).app _ ≪≫
      (GradedModuleCat.shiftFunctor (𝒜 := 𝒜) (-d)).mapIso
        ((GradedModuleCat.shiftPowIso 𝒜 j).app N) ≪≫
      (GradedModuleCat.shiftFunctorAddIso 𝒜 j (-d)).app N ≪≫
      eqToIso (by rw [sub_eq_add_neg]) ≪≫ ((GradedModuleCat.shiftPowIso 𝒜 (j - d)).app N).symm) i)

/-- Shifting a graded module by `d : ℤ` (`(M.shiftObj d)_p = M_{p - d}`) shifts its
Castelnuovo–Mumford regularity by `+ d`. -/
@[simp]
theorem castelnuovoMumfordReg_shiftObj
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) (d : ℤ) :
    castelnuovoMumfordReg (M.shiftObj d) =
      castelnuovoMumfordReg M + ((d : WithBot ℤ) : WithTop (WithBot ℤ)) := by
  have hle (X : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) (c : ℤ) :
      castelnuovoMumfordReg (X.shiftObj c) ≤
        castelnuovoMumfordReg X + ((c : WithBot ℤ) : WithTop (WithBot ℤ)) := by
    cases hX : castelnuovoMumfordReg X with
    | top => simp
    | coe r =>
      have hreg := castelnuovoMumfordReg_le_coe_iff.mp hX.le
      change castelnuovoMumfordReg (X.shiftObj c) ≤
        ((r + (c : WithBot ℤ) : WithBot ℤ) : WithTop (WithBot ℤ))
      rw [castelnuovoMumfordReg_le_coe_iff]
      refine fun i j hlt ↦ (gradedExtShiftObjAddEquiv X _ c i j).toEquiv.subsingleton_congr.mpr
        (hreg i (j - c) ?_)
      cases r with
      | bot => exact WithBot.bot_lt_coe _
      | coe a => rw [← WithBot.coe_add, WithBot.coe_lt_coe] at hlt; rw [WithBot.coe_lt_coe]; omega
  refine le_antisymm (hle M d) (withTop_withBot_add_le_iff.mpr ?_)
  have hiso : (M.shiftObj d).shiftObj (-d) ≅ M :=
    (GradedModuleCat.shiftFunctorAddIso (mvPolynomialIntegerGrade K n) d (-d)).app M ≪≫
      eqToIso (by simp [GradedModuleCat.shiftObj]) ≪≫
      (GradedModuleCat.shiftFunctorZeroIso (mvPolynomialIntegerGrade K n)).app M
  rw [← castelnuovoMumfordReg_eq_of_iso hiso]; exact hle (M.shiftObj d) (-d)

/-- **Agreement with minimal graded free resolutions**: if `r` is a minimal graded projective
resolution of `M` whose `i`-th term is isomorphic to a finite graded free module `free 𝒜 (d i)`
and vanishes for `i > N`, then `castelnuovoMumfordReg M` equals
`sup_{i ≤ N, α : I i} (d i α - i)`. -/
theorem castelnuovoMumfordReg_eq_of_isMinimal_free
    {M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)}
    {r : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialIntegerGrade K n) M.grading}
    (hr : r.IsMinimal) {N : ℕ} {I : ℕ → Type u} [∀ i, Fintype (I i)] {d : ∀ i, I i → ℤ}
    (e : ∀ i, r.termObj i ≅ GradedModuleCat.free (mvPolynomialIntegerGrade K n) (d i))
    (hN : ∀ i > N, IsEmpty (I i)) :
    castelnuovoMumfordReg M =
      WithTop.some ((Finset.Iic N).sup fun i ↦
        Finset.univ.sup fun α : I i ↦ ((d i α - i : ℤ) : WithBot ℤ)) := by
  classical
  have hKconc : ∀ q, q ≠ 0 → (mvPolynomialKoszulResidueObj K n).grading.piece q = ⊥ :=
    fun _ hq ↦ mvPolynomialKoszulResidueObj_piece_eq_bot K n hq
  have hns_iff (i : ℕ) (j : ℤ) :
      ¬ Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialIntegerGrade K n))
          M (mvPolynomialKoszulResidueObj K n) i j) ↔ ∃ α : I i, d i α = j := by
    have hann :=
      ((mvPolynomialKoszulResidueObj K n).shiftObj j).positive_smul_top_eq_bot_of_concentrated
      j fun q hq ↦ (Submodule.eq_bot_iff _).mpr fun y hy ↦ (Submodule.eq_bot_iff _).mp
        (hKconc (q - j) (sub_ne_zero.mpr hq)) y ((GradedModuleCat.mem_shiftObj_piece_iff ..).mp hy)
    have : ∀ α : I i, Module.Finite K
        (((mvPolynomialKoszulResidueObj K n).shiftObj j).grading.piece (d i α)) := fun α ↦
      Module.Finite.of_injective (Submodule.subtype _) Subtype.val_injective
    have : Module.Finite K (Ext.{u} M ((mvPolynomialKoszulResidueObj K n).shiftObj j) i) :=
      Module.Finite.equiv (((GradedModuleCat.freeHomEquiv _).symm.trans
        (Linear.homCongr K (e i).symm (Iso.refl _))).trans (hr.extLinearEquiv hann i))
    have hEq : GradedExt.{u} (GradedModuleCat.shift (mvPolynomialIntegerGrade K n))
        M (mvPolynomialKoszulResidueObj K n) i j ≃ₗ[K]
        Ext.{u} M ((mvPolynomialKoszulResidueObj K n).shiftObj j) i :=
      extLinearEquivOfIso K (Iso.refl M)
        ((GradedModuleCat.shiftPowIso (mvPolynomialIntegerGrade K n) j).app
          (mvPolynomialKoszulResidueObj K n)) i
    rw [hEq.toEquiv.subsingleton_congr, ← Module.finrank_zero_iff (R := K),
      hr.finrank_ext_shiftObj_of_iso_free_one (e i) hKconc
        (finrank_mvPolynomialKoszulResidueObj K n) j,
      Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    simp
  refine le_antisymm (castelnuovoMumfordReg_le_coe_iff.mpr fun i j hlt ↦ by_contra fun hns ↦ ?_)
    (WithTop.coe_le_iff.mpr fun r hr_eq ↦ Finset.sup_le fun i _ ↦ Finset.sup_le fun α _ ↦
      by_contra fun hgt ↦ ((hns_iff i (d i α)).mpr ⟨α, rfl⟩)
        (castelnuovoMumfordReg_le_coe_iff.mp (by rw [hr_eq]) i (d i α) (lt_of_not_ge hgt)))
  obtain ⟨α, rfl⟩ := (hns_iff i j).mp hns
  have hiN : i ≤ N := by_contra fun hgt ↦ (hN i (lt_of_not_ge hgt)).false α
  exact not_lt_of_ge (le_trans
    (Finset.le_sup (f := fun α : I i ↦ ((d i α - i : ℤ) : WithBot ℤ)) (Finset.mem_univ α))
    (Finset.le_sup (f := fun i ↦ Finset.univ.sup fun α : I i ↦ ((d i α - i : ℤ) : WithBot ℤ))
      (Finset.mem_Iic.mpr hiN))) hlt

private noncomputable def freeEquivIso {I : Type u} {J : Type 0} (e : I ≃ J) (d : J → ℤ) :
    GradedModuleCat.free (mvPolynomialIntegerGrade K n) (d ∘ e) ≅
      GradedModuleCat.free (mvPolynomialIntegerGrade K n) d := by
  classical
  refine GradedModuleCat.isoMk (DirectSum.lequivCongrLeft (MvPolynomial (Fin n) K) e) fun p x ↦ ?_
  rw [GradedModuleCat.mem_free_piece_iff, GradedModuleCat.mem_free_piece_iff]
  exact ⟨fun hx j ↦ by simpa [Function.comp] using hx (e.symm j),
    fun hx i ↦ by simpa [Function.comp] using hx (e i)⟩

end RegularityDef

section ResidueReg

variable (K : Type u) [Field K] (n : ℕ)

/-- The residue field object `mvPolynomialKoszulResidueObj K n` has Castelnuovo–Mumford
regularity `0`. -/
@[simp]
theorem castelnuovoMumfordReg_residue :
    castelnuovoMumfordReg (mvPolynomialKoszulResidueObj K n) =
      (((0 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
  have he (i : ℕ) : (mvPolynomialKoszulResolution K n).termObj
        (M := mvPolynomialKoszulResidueObj K n) i ≅
      GradedModuleCat.free (mvPolynomialIntegerGrade K n)
        (fun _ : ULift.{u} (Set.powersetCard (Fin n) i) ↦ (i : ℤ)) :=
    mvPolynomialKoszulTermIsoFree K n i ≪≫
      (freeEquivIso (Equiv.ulift : ULift.{u} _ ≃ _) (fun _ ↦ (i : ℤ))).symm
  have hN (i : ℕ) (hi : i > n) : IsEmpty (ULift.{u} (Set.powersetCard (Fin n) i)) :=
    ⟨fun s ↦ by
      have := Finset.card_le_univ s.down.val
      rw [Set.powersetCard.card_eq, Fintype.card_fin] at this; omega⟩
  rw [castelnuovoMumfordReg_eq_of_isMinimal_free (isMinimal_mvPolynomialKoszulResolution K n) he hN]
  congr 1
  refine le_antisymm (Finset.sup_le fun i _ ↦ Finset.sup_le fun _ _ ↦ by simp) ?_
  have h0 : (0 : WithBot ℤ) ≤ Finset.univ.sup (fun _ : ULift.{u} (Set.powersetCard (Fin n) 0) ↦
      ((((0 : ℕ) : ℤ) - (0 : ℕ) : ℤ) : WithBot ℤ)) := by
    have := Finset.le_sup (f := fun _ : ULift.{u} (Set.powersetCard (Fin n) 0) ↦
      ((((0 : ℕ) : ℤ) - (0 : ℕ) : ℤ) : WithBot ℤ))
      (Finset.mem_univ (⟨⟨∅, Finset.card_empty⟩⟩ : ULift.{u} _))
    simp
  exact h0.trans (Finset.le_sup (f := fun i ↦ Finset.univ.sup
    fun _ : ULift.{u} (Set.powersetCard (Fin n) i) ↦ (((i : ℤ) - i : ℤ) : WithBot ℤ))
    (Finset.mem_Iic.mpr (Nat.zero_le n)))

end ResidueReg

/-! ### 2. Finite-Dimensional Graded Modules -/

section FiniteLength

variable {K : Type u} [Field K] {n : ℕ}

private noncomputable def residueShiftHomOfTopDeg
    {M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)} {d₀ : ℤ}
    (htop : ∀ q > d₀, M.grading.piece q = ⊥) (x : M) (hx : x ∈ M.grading.piece d₀) :
    (mvPolynomialKoszulResidueObj K n).shiftObj d₀ ⟶ M := by
  let R := MvPolynomial (Fin n) K
  let 𝔪 : Ideal R := Ideal.span (Set.range (MvPolynomial.X : Fin n → R))
  have hker : 𝔪 ≤ LinearMap.ker (LinearMap.toSpanSingleton R M x) := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
    have hmem := SetLike.GradedSMul.smul_mem (X_mem_mvPolynomialIntegerGrade_one K n i) hx
    rw [vadd_eq_add, htop (1 + d₀) (by omega)] at hmem; exact hmem
  refine GradedModuleCat.ofHom (𝔪.liftQ (LinearMap.toSpanSingleton R M x) hker)
    (LinearMap.isHomogeneous_def.mpr fun p y hy ↦ ?_)
  rw [add_zero]; rw [GradedModuleCat.mem_shiftObj_piece_iff] at hy
  by_cases hp : p = d₀
  · subst hp; obtain ⟨a, ha, rfl⟩ := (mem_koszulQuotientGrading_piece_iff _ _ _ _).mp hy
    change a • x ∈ M.grading.piece p
    simpa [sub_self] using SetLike.GradedSMul.smul_mem ha hx
  · rw [mvPolynomialKoszulResidueObj_piece_eq_bot K n (sub_ne_zero.mpr hp)] at hy
    rw [show y = 0 from hy, map_zero]; exact Submodule.zero_mem _

private theorem mono_residueShiftHomOfTopDeg
    {M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)} {d₀ : ℤ}
    (htop : ∀ q > d₀, M.grading.piece q = ⊥) {x : M} (hx : x ∈ M.grading.piece d₀)
    (hx0 : x ≠ 0) : Mono (residueShiftHomOfTopDeg htop x hx) := by
  rw [GradedModuleCat.mono_iff_injective, ← LinearMap.ker_eq_bot]
  have hne : LinearMap.ker ((residueShiftHomOfTopDeg htop x hx).hom.restrictScalars K) ≠ ⊤ := by
    intro htop_ker
    have h1 : Ideal.Quotient.mk
        (Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K))) (1 : _) ∈
        LinearMap.ker ((residueShiftHomOfTopDeg htop x hx).hom.restrictScalars K) :=
      htop_ker ▸ Submodule.mem_top
    change (1 : MvPolynomial (Fin n) K) • x = 0 at h1
    exact hx0 (by rwa [one_smul] at h1)
  have hbotK := Submodule.finrank_eq_zero.mp (Nat.lt_one_iff.mp
    ((finrank_mvPolynomialKoszulResidueObj K n) ▸ Submodule.finrank_lt hne))
  ext y; exact SetLike.ext_iff.mp hbotK y

/-- Every finite-dimensional simple graded `MvPolynomial (Fin n) K`-module is isomorphic to a
grading shift `(mvPolynomialKoszulResidueObj K n).shiftObj d` of the residue field. -/
theorem exists_iso_residueObj_shiftObj_of_simple
    (S : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) [Module.Finite K S] [Simple S] :
    ∃ d : ℤ, Nonempty (S ≅ (mvPolynomialKoszulResidueObj K n).shiftObj d) := by
  classical
  have hne : S.grading.finite_piece_ne_bot.toFinset.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    refine Simple.not_isZero S ((IsZero.iff_id_eq_zero S).mpr (GradedModuleCat.hom_ext
      (LinearMap.ext fun x ↦ ?_)))
    have htop : (⊤ : Submodule K S) = ⊥ := by
      rw [← S.grading.isInternal.submodule_iSup_eq_top]
      exact iSup_eq_bot.mpr fun p ↦ by_contra fun hp ↦
        Finset.notMem_empty p (hempty ▸ S.grading.finite_piece_ne_bot.mem_toFinset.mpr hp)
    have hx : x ∈ (⊥ : Submodule K S) := htop ▸ Submodule.mem_top
    exact hx
  obtain ⟨d₀, hd₀_mem, hd₀_max⟩ :=
    Finset.exists_mem_eq_sup _ hne (fun p : ℤ ↦ (p : WithBot ℤ))
  have htop (q : ℤ) (hq : q > d₀) : S.grading.piece q = ⊥ := by_contra fun hqne ↦
    not_lt_of_ge (WithBot.coe_le_coe.mp (hd₀_max ▸ Finset.le_sup
      (f := fun p : ℤ ↦ (p : WithBot ℤ))
      (S.grading.finite_piece_ne_bot.mem_toFinset.mpr hqne))) hq
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (S.grading.finite_piece_ne_bot.mem_toFinset.mp hd₀_mem)
  let φ := residueShiftHomOfTopDeg htop x hx
  have : Mono φ := mono_residueShiftHomOfTopDeg htop hx hx0
  have hφ0 : φ ≠ 0 := fun h0 ↦ hx0 <| by
    have := LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom h0)
      (Ideal.Quotient.mk _ (1 : MvPolynomial (Fin n) K))
    change (1 : MvPolynomial (Fin n) K) • x = 0 at this
    rwa [one_smul] at this
  have : IsIso φ := isIso_of_mono_of_ne_zero hφ0
  exact ⟨d₀, ⟨(asIso φ).symm⟩⟩

/-- Every finite-dimensional graded `MvPolynomial (Fin n) K`-module has vanishing `GradedExt`
against `mvPolynomialKoszulResidueObj K n` in all homological degrees `i > n`. -/
theorem ext_eq_zero_of_gt_of_finite
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) [Module.Finite K M] :
    ∀ i > n, ∀ j : ℤ,
      Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialIntegerGrade K n))
        M (mvPolynomialKoszulResidueObj K n) i j) := by
  let P : ObjectProperty (GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) :=
    fun X ↦ ∀ i > n, ∀ j : ℤ,
      Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialIntegerGrade K n))
        X (mvPolynomialKoszulResidueObj K n) i j)
  change P M
  refine GradedModuleCat.finite_induction M P
    (fun _ hX i _ _ ↦ subsingleton_ext_of_isZero_left hX _ i)
    (fun S hSfin hSsimple i hi j ↦ ?_) (fun {S} _ _ hS h₁ h₃ i hi j ↦ ?_)
  · have := hSfin; have := hSsimple
    obtain ⟨d, ⟨e⟩⟩ := exists_iso_residueObj_shiftObj_of_simple S
    refine ((extAddEquivOfIso e (Iso.refl _) i).trans
      (gradedExtShiftObjAddEquiv _ _ d i j)).toEquiv.subsingleton_congr.mpr ?_
    let r := mvPolynomialKoszulResolution K n
    have hsubX := subsingleton_gradedKoszulResolution_X_of_lt
      (mvPolynomialIntegerGrade K n) (fun _ ↦ 1) MvPolynomial.X
      (X_mem_mvPolynomialIntegerGrade_one K n) (isWeaklyRegular_mvPolynomial_X K n) hi
    let Y := ((GradedModuleCat.shift (mvPolynomialIntegerGrade K n)) ^ (j - d)).functor.obj
      (mvPolynomialKoszulResidueObj K n)
    have : Subsingleton (r.termObj (M := mvPolynomialKoszulResidueObj K n) i ⟶ Y) :=
      subsingleton_of_forall_eq 0 fun f ↦ GradedModuleCat.hom_ext (LinearMap.ext fun y ↦ by
        rw [hsubX.elim y 0, map_zero, GradedModuleCat.hom_zero, LinearMap.zero_apply])
    have : Subsingleton
        ((r.toProjectiveResolution (M := mvPolynomialKoszulResidueObj K n)).complex.X i ⟶ Y) :=
      ((r.toProjectiveResolutionXIso (M := mvPolynomialKoszulResidueObj K n) i).homCongr
        (Iso.refl Y)).injective.subsingleton
    exact (r.toProjectiveResolution
      (M := mvPolynomialKoszulResidueObj K n)).subsingleton_ext_of_subsingleton_hom i
  · have := h₁ i hi j; have := h₃ i hi j
    exact subsingleton_of_exact (exact_precomp hS _ i)

/-- **Top-degree `Ext^n` nonvanishing for finite-dimensional graded modules**: if `M` is
finite-dimensional over `K` with top nonzero homogeneous degree `d₀`, then
`GradedExt^n(M, R ⧸ 𝔪)_{d₀ + n}` is nonzero. -/
theorem not_subsingleton_gradedExt_top_of_finite
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) [Module.Finite K M]
    {d₀ : ℤ} (hd₀ : M.grading.piece d₀ ≠ ⊥) (htop : ∀ q > d₀, M.grading.piece q = ⊥) :
    ¬ Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialIntegerGrade K n))
      M (mvPolynomialKoszulResidueObj K n) n (d₀ + n)) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hd₀
  let φ := residueShiftHomOfTopDeg htop x hx
  have : Mono φ := mono_residueShiftHomOfTopDeg htop hx hx0
  have hS := GradedModuleCat.shortExact_cokernelπ φ
  have : Module.Finite K (GradedModuleCat.cokernelObj φ) :=
    Module.Finite.of_surjective ((GradedModuleCat.cokernelπ φ).hom.restrictScalars K)
      (Submodule.mkQ_surjective _)
  have hQ := ext_eq_zero_of_gt_of_finite (GradedModuleCat.cokernelObj φ) (n + 1)
    (Nat.lt_succ_self n) (d₀ + n)
  have hKns : ¬ Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialIntegerGrade K n))
      ((mvPolynomialKoszulResidueObj K n).shiftObj d₀)
      (mvPolynomialKoszulResidueObj K n) n (d₀ + n)) := by
    have hEq := (gradedExtShiftObjAddEquiv (mvPolynomialKoszulResidueObj K n)
      (mvPolynomialKoszulResidueObj K n) d₀ n (d₀ + n)).trans
      (extAddEquivOfIso (Iso.refl _)
        ((GradedModuleCat.shiftPowIso (mvPolynomialIntegerGrade K n) ((d₀ + n) - d₀)).app
          (mvPolynomialKoszulResidueObj K n)) n)
    intro hsub
    have : Subsingleton (Ext.{u} (mvPolynomialKoszulResidueObj K n)
        ((mvPolynomialKoszulResidueObj K n).shiftObj ((d₀ + n) - d₀)) n) :=
      hEq.toEquiv.subsingleton_congr.mp hsub
    have hdim := (isMinimal_mvPolynomialKoszulResolution K n).finrank_ext_shiftObj_of_iso_free_one
      (mvPolynomialKoszulTermIsoFree K n n)
      (fun _ hq ↦ mvPolynomialKoszulResidueObj_piece_eq_bot K n hq)
      (finrank_mvPolynomialKoszulResidueObj K n) ((d₀ + n) - d₀)
    rw [Module.finrank_zero_of_subsingleton (R := K)] at hdim
    have hfilt : (Finset.univ.filter fun _ : Set.powersetCard (Fin n) n ↦
        (n : ℤ) = (d₀ + n) - d₀) = Finset.univ := by ext s; simp
    rw [hfilt, Finset.card_univ, fintype_card_powersetCard_fin, Nat.choose_self] at hdim; omega
  intro hMsub
  exact hKns (subsingleton_of_forall_eq 0 fun y ↦ by
    obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₁ hS _ y (add_comm 1 n) (hQ.elim _ 0)
    rw [hMsub.elim z 0, Ext.comp_zero])

/-- **Regularity of finite-dimensional graded modules**: for any finite-dimensional graded
`MvPolynomial (Fin n) K`-module `M`, `castelnuovoMumfordReg M` equals the supremum of the degrees
of its nonzero homogeneous pieces (`⊥` if `M = 0`, and its top nonzero degree otherwise). -/
theorem castelnuovoMumfordReg_eq_maxDeg_of_finite
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) [Module.Finite K M] :
    castelnuovoMumfordReg M =
      WithTop.some (M.grading.finite_piece_ne_bot.toFinset.sup fun d : ℤ ↦ (d : WithBot ℤ)) := by
  classical
  apply le_antisymm
  · rw [castelnuovoMumfordReg_le_coe_iff]
    let P : ObjectProperty (GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) :=
      fun X ↦ ∀ r : WithBot ℤ, (∀ d : ℤ, X.grading.piece d ≠ ⊥ → (d : WithBot ℤ) ≤ r) →
        IsCastelnuovoMumfordRegular X r
    have hP : P M := GradedModuleCat.finite_induction M P
      (fun _ hX _ _ i _ _ ↦ subsingleton_ext_of_isZero_left hX _ i)
      (fun S hSfin hSsimple r hr ↦ by
        have := hSfin; have := hSsimple
        obtain ⟨d, ⟨e⟩⟩ := exists_iso_residueObj_shiftObj_of_simple S
        have hSd : S.grading.piece d ≠ ⊥ := fun hbot ↦ mvPolynomialResidueObj_piece_zero_ne_bot K n
          ((Submodule.eq_bot_iff _).mpr fun y hy ↦ (Submodule.mem_bot K).mpr <|
            ((GradedModuleCat.mono_iff_injective e.inv).mp inferInstance) <| by
              have hmap := GradedModuleCat.map_mem e.inv
                ((GradedModuleCat.mem_shiftObj_piece_iff _ d d y).mpr (by simpa using hy))
              rw [hbot] at hmap; exact (show e.inv.hom y = 0 from hmap).trans (map_zero _).symm)
        have hreg : castelnuovoMumfordReg S = (((d : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
          rw [castelnuovoMumfordReg_eq_of_iso e, castelnuovoMumfordReg_shiftObj,
            castelnuovoMumfordReg_residue]
          change (((0 + d : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) = _; simp
        exact castelnuovoMumfordReg_le_coe_iff.mp
          (hreg.le.trans (WithTop.coe_le_coe.mpr (hr d hSd))))
      (fun {S} _ _ hS h₁ h₃ r hr ↦
        fun i j hlt ↦ subsingleton_gradedExt_withBot_of_shortExact₂' hS
          (h₁ r fun d hd ↦ hr d fun hbot ↦ hd ((Submodule.eq_bot_iff _).mpr fun y hy ↦
            (Submodule.mem_bot K).mpr <|
              ((GradedModuleCat.mono_iff_injective S.f).mp hS.mono_f) <| by
                have hmap := GradedModuleCat.map_mem S.f hy; rw [hbot] at hmap
                exact (show S.f.hom y = 0 from hmap).trans (map_zero _).symm))
          (h₃ r fun d hd ↦ hr d fun hbot ↦ hd (GradedModuleCat.piece_eq_bot_of_surjective S.g
            ((GradedModuleCat.epi_iff_surjective S.g).mp hS.epi_g) d hbot))
          i j (by simpa [max_self] using hlt))
    exact hP _ fun d hd ↦ Finset.le_sup (f := fun p : ℤ ↦ (p : WithBot ℤ))
      (M.grading.finite_piece_ne_bot.mem_toFinset.mpr hd)
  · by_cases hne : M.grading.finite_piece_ne_bot.toFinset.Nonempty
    · obtain ⟨d₀, hd₀_mem, hd₀_max⟩ :=
        Finset.exists_mem_eq_sup _ hne (fun p : ℤ ↦ (p : WithBot ℤ))
      rw [hd₀_max]
      have htop (q : ℤ) (hq : q > d₀) : M.grading.piece q = ⊥ := by_contra fun hqne ↦
        not_lt_of_ge (WithBot.coe_le_coe.mp (hd₀_max ▸ Finset.le_sup
          (f := fun p : ℤ ↦ (p : WithBot ℤ))
          (M.grading.finite_piece_ne_bot.mem_toFinset.mpr hqne))) hq
      simpa [add_sub_cancel_right] using le_castelnuovoMumfordReg_of_not_subsingleton
        (not_subsingleton_gradedExt_top_of_finite M
          (M.grading.finite_piece_ne_bot.mem_toFinset.mp hd₀_mem) htop)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]; exact bot_le

end FiniteLength

/-! ### 3. Short Exact Sequence Laws and Ideal–Quotient Regularity -/

section ShortExactLaws

variable {K : Type u} [Field K] {n : ℕ}

/-- **Middle-term regularity bound** along a short exact sequence `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0`:
`castelnuovoMumfordReg S.X₂ ≤ max (castelnuovoMumfordReg S.X₁) (castelnuovoMumfordReg S.X₃)`. -/
theorem castelnuovoMumfordReg_le_max_of_shortExact₂
    {S : ShortComplex (GradedModuleCat.{u} (mvPolynomialIntegerGrade K n))} (hS : S.ShortExact) :
    castelnuovoMumfordReg S.X₂ ≤
      max (castelnuovoMumfordReg S.X₁) (castelnuovoMumfordReg S.X₃) := by
  cases h₁ : castelnuovoMumfordReg S.X₁ with
  | top => simp
  | coe r₁ =>
    cases h₃ : castelnuovoMumfordReg S.X₃ with
    | top => simp
    | coe r₃ =>
      rw [← WithTop.coe_max, castelnuovoMumfordReg_le_coe_iff]
      exact fun i j hlt ↦ subsingleton_gradedExt_withBot_of_shortExact₂' hS
        (castelnuovoMumfordReg_le_coe_iff.mp h₁.le)
        (castelnuovoMumfordReg_le_coe_iff.mp h₃.le) i j hlt

/-- **Subobject regularity bound** along a short exact sequence `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0`:
`castelnuovoMumfordReg S.X₁ ≤ max (castelnuovoMumfordReg S.X₂) (castelnuovoMumfordReg S.X₃ + 1)`. -/
theorem castelnuovoMumfordReg_le_max_of_shortExact₁
    {S : ShortComplex (GradedModuleCat.{u} (mvPolynomialIntegerGrade K n))} (hS : S.ShortExact) :
    castelnuovoMumfordReg S.X₁ ≤
      max (castelnuovoMumfordReg S.X₂)
        (castelnuovoMumfordReg S.X₃ + (((1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ))) := by
  cases h₂ : castelnuovoMumfordReg S.X₂ with
  | top => simp
  | coe r₂ =>
    cases h₃ : castelnuovoMumfordReg S.X₃ with
    | top => simp
    | coe r₃ =>
      change castelnuovoMumfordReg S.X₁ ≤ ((max r₂ (r₃ + 1) : WithBot ℤ) : WithTop (WithBot ℤ))
      rw [castelnuovoMumfordReg_le_coe_iff]
      exact fun i j hlt ↦ subsingleton_gradedExt_withBot_of_shortExact₁' hS
        (castelnuovoMumfordReg_le_coe_iff.mp h₂.le)
        (castelnuovoMumfordReg_le_coe_iff.mp h₃.le) i j hlt

/-- **Quotient regularity bound** along a short exact sequence `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0`:
`castelnuovoMumfordReg S.X₃ ≤ max (castelnuovoMumfordReg S.X₁ + (-1)) (castelnuovoMumfordReg S.X₂)`.
-/
theorem castelnuovoMumfordReg_le_max_of_shortExact₃
    {S : ShortComplex (GradedModuleCat.{u} (mvPolynomialIntegerGrade K n))} (hS : S.ShortExact) :
    castelnuovoMumfordReg S.X₃ ≤
      max (castelnuovoMumfordReg S.X₁ + (((-1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)))
        (castelnuovoMumfordReg S.X₂) := by
  cases h₁ : castelnuovoMumfordReg S.X₁ with
  | top => simp
  | coe r₁ =>
    cases h₂ : castelnuovoMumfordReg S.X₂ with
    | top => simp
    | coe r₂ =>
      change castelnuovoMumfordReg S.X₃ ≤
        ((max (r₁ + (-1 : ℤ)) r₂ : WithBot ℤ) : WithTop (WithBot ℤ))
      rw [castelnuovoMumfordReg_le_coe_iff]
      exact fun i j hlt ↦ subsingleton_gradedExt_withBot_of_shortExact₃' hS
        (castelnuovoMumfordReg_le_coe_iff.mp h₁.le)
        (castelnuovoMumfordReg_le_coe_iff.mp h₂.le) i j hlt

/-- Every nonzero bounded-below graded `MvPolynomial (Fin n) K`-module admits a nonzero graded
morphism into a shift of `mvPolynomialKoszulResidueObj K n` at its minimal nonzero degree. -/
theorem exists_hom_residueObj_ne_zero_of_boundedBelow
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) (b : ℤ)
    (hb : ∀ p < b, M.grading.piece p = ⊥) (hM : ¬ Subsingleton M) :
    ∃ p₀ : ℤ, b ≤ p₀ ∧ M.grading.piece p₀ ≠ ⊥ ∧ (∀ q < p₀, M.grading.piece q = ⊥) ∧
      ∃ φ : M ⟶ (mvPolynomialKoszulResidueObj K n).shiftObj p₀, φ ≠ 0 := by
  classical
  have hex : ∃ m : ℕ, M.grading.piece (b + m) ≠ ⊥ := by
    by_contra h; push Not at h; apply hM
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    have htop : (⊤ : Submodule K M) = ⊥ := by
      rw [← M.grading.isInternal.submodule_iSup_eq_top]
      exact iSup_eq_bot.mpr fun p ↦ if hpb : p < b then hb p hpb
        else (show b + (p - b).toNat = p by omega) ▸ h (p - b).toNat
    have hx : x ∈ (⊥ : Submodule K M) := htop ▸ Submodule.mem_top
    exact hx
  let p₀ : ℤ := b + Nat.find hex
  have hp₀_ne : M.grading.piece p₀ ≠ ⊥ := Nat.find_spec hex
  have hp₀_min (q : ℤ) (hq : q < p₀) : M.grading.piece q = ⊥ := if hqb : q < b then hb q hqb
    else (show b + (q - b).toNat = q by omega) ▸ not_not.mp (Nat.find_min hex (by omega))
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp₀_ne
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (Submodule.span K {(⟨v, hv⟩ : M.grading.piece p₀)})
  have hv' : (⟨v, hv⟩ : M.grading.piece p₀) ≠ 0 := fun h ↦ hv0 (congrArg Subtype.val h)
  let ℓ : M.grading.piece p₀ →ₗ[K] K :=
    (LinearEquiv.toSpanNonzeroSingleton K _ _ hv').symm.toLinearMap.comp
      (Submodule.projectionOnto _ _ hU)
  have hℓv : ℓ ⟨v, hv⟩ ≠ 0 := by
    have h1 : (LinearEquiv.toSpanNonzeroSingleton K _ _ hv').symm
        ⟨⟨v, hv⟩, Submodule.mem_span_singleton_self _⟩ = 1 :=
      (LinearEquiv.toSpanNonzeroSingleton K _ _ hv').injective (by simp)
    simp [ℓ, Submodule.projectionOnto_apply_left hU ⟨⟨v, hv⟩, Submodule.mem_span_singleton_self _⟩,
      h1]
  let ψ : M →ₗ[K] mvPolynomialKoszulResidueObj K n :=
    (mvPolynomialQuotientVarsAlgEquiv K n).symm.toLinearMap.comp (ℓ.comp
      ((DirectSum.component K ℤ (fun p ↦ M.grading.piece p) p₀).comp
        (DirectSum.decomposeLinearEquiv M.grading.piece).toLinearMap))
  have hψ_smul (a : MvPolynomial (Fin n) K) (x : M) : ψ (a • x) = a • ψ x := by
    induction a using DirectSum.Decomposition.inductionOn (mvPolynomialIntegerGrade K n) with
    | zero => simp
    | add _ _ ha₁ ha₂ => simp [add_smul, map_add, ha₁, ha₂]
    | @homogeneous d a =>
      obtain ⟨a, ha⟩ := a
      rcases lt_trichotomy d 0 with hd | rfl | hd
      · rw [mvPolynomialIntegerGrade_of_neg K n hd] at ha; simp [show a = 0 from ha]
      · have hsmul {N : Type u} [AddCommGroup N] [Module K N] [Module (MvPolynomial (Fin n) K) N]
            [IsScalarTower K (MvPolynomial (Fin n) K) N] (y : N) :
            a • y = (MvPolynomial.constantCoeff a) • y := by
          conv_lhs => rw [eq_C_constantCoeff_of_mem_grade_zero ha]
          rw [← MvPolynomial.algebraMap_eq, algebraMap_smul]
        rw [hsmul x, hsmul (ψ x), map_smul]
      · have hrhs : a • ψ x = 0 := by
          obtain ⟨c, hc⟩ := (mvPolynomialQuotientVarsAlgEquiv K n).symm.surjective (ψ x)
          rw [← hc, mvPolynomialQuotientVarsAlgEquiv_symm_apply]
          refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ ?_)
          change a ∈ MvPolynomial.idealOfVars (Fin n) K
          rw [← MvPolynomial.ker_constantCoeff]
          exact RingHom.mem_ker.mpr (constantCoeff_eq_zero_of_mem_grade_pos hd ha)
        have hlhs : DirectSum.decompose M.grading.piece (a • x) p₀ = 0 := by
          clear hrhs
          induction x using DirectSum.Decomposition.inductionOn M.grading.piece with
          | zero => simp
          | add _ _ hx₁ hx₂ => simp [smul_add, hx₁, hx₂]
          | @homogeneous q x =>
            obtain ⟨x, hx⟩ := x
            by_cases hq : d + q = p₀
            · rw [hp₀_min q (by omega)] at hx; simp [show x = 0 from hx]
            · exact Subtype.ext (DirectSum.decompose_of_mem_ne M.grading.piece
                (SetLike.GradedSMul.smul_mem ha hx) hq)
        rw [hrhs]; change (mvPolynomialQuotientVarsAlgEquiv K n).symm
          (ℓ (DirectSum.decompose M.grading.piece (a • x) p₀)) = 0; simp [hlhs]
  let φ : M ⟶ (mvPolynomialKoszulResidueObj K n).shiftObj p₀ :=
    GradedModuleCat.ofHom ⟨⟨ψ, ψ.map_add⟩, hψ_smul⟩
      (LinearMap.isHomogeneous_def.mpr fun p y hy ↦ by
        rw [add_zero, GradedModuleCat.mem_shiftObj_piece_iff]
        by_cases hp : p = p₀
        · subst hp; rw [sub_self, GradedModuleCat.piece_eq_top_of_concentrated
            (fun _ hq ↦ mvPolynomialKoszulResidueObj_piece_eq_bot K n hq)]; exact Submodule.mem_top
        · change (mvPolynomialQuotientVarsAlgEquiv K n).symm
            (ℓ (DirectSum.decompose M.grading.piece y p₀)) ∈ _
          rw [show DirectSum.decompose M.grading.piece y p₀ = 0 from
            Subtype.ext (DirectSum.decompose_of_mem_ne M.grading.piece hy hp),
            map_zero, map_zero]; exact Submodule.zero_mem _)
  refine ⟨p₀, by omega, hp₀_ne, hp₀_min, φ, fun h0 ↦ hℓv ?_⟩
  have hv_eq := LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom h0) v
  change (mvPolynomialQuotientVarsAlgEquiv K n).symm
    (ℓ (DirectSum.decompose M.grading.piece v p₀)) = 0 at hv_eq
  rw [map_eq_zero_iff _ (mvPolynomialQuotientVarsAlgEquiv K n).symm.injective,
    show DirectSum.decompose M.grading.piece v p₀ = ⟨v, hv⟩ from
      Subtype.ext (DirectSum.decompose_of_mem_same M.grading.piece hv)] at hv_eq
  exact hv_eq

end ShortExactLaws

section RegularReg

variable (K : Type u) [Field K] (n : ℕ)

/-- The regular graded module `R = MvPolynomial (Fin n) K` has Castelnuovo–Mumford regularity `0`.
-/
@[simp]
theorem castelnuovoMumfordReg_regular :
    castelnuovoMumfordReg (GradedModuleCat.regular (𝒜 := mvPolynomialIntegerGrade K n)) =
      (((0 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
  let R_obj := GradedModuleCat.regular (𝒜 := mvPolynomialIntegerGrade K n)
  have : Projective R_obj := GradedModuleCat.projective_of_module_projective R_obj
  refine le_antisymm (castelnuovoMumfordReg_le_coe_iff.mpr fun i j hlt ↦ ?_) ?_
  · cases i with
    | succ m => exact Ext.subsingleton_of_projective R_obj _ m
    | zero =>
      have hj : 0 < j := by rw [Nat.cast_zero, sub_zero, WithBot.coe_lt_coe] at hlt; exact hlt
      have hEq := (Ext.linearEquiv₀ (R := K)).trans
        ((GradedModuleCat.homShiftPowEquiv (mvPolynomialIntegerGrade K n) R_obj
          (mvPolynomialKoszulResidueObj K n) j).trans
          ((Linear.homCongr K ((GradedModuleCat.shiftFunctorZeroIso _).app R_obj).symm
            (Iso.refl _)).trans (GradedModuleCat.regularShiftHomEquiv
              ((mvPolynomialKoszulResidueObj K n).shiftObj j) 0)))
      refine hEq.toEquiv.subsingleton_congr.mpr ?_
      have hpiece : ((mvPolynomialKoszulResidueObj K n).shiftObj j).grading.piece 0 = ⊥ :=
        (Submodule.eq_bot_iff _).mpr fun y hy ↦ (Submodule.eq_bot_iff _).mp
          (mvPolynomialKoszulResidueObj_piece_eq_bot K n (neg_ne_zero.mpr hj.ne')) y
          (by simpa [GradedModuleCat.mem_shiftObj_piece_iff] using hy)
      rw [hpiece]; infer_instance
  · have hns : ¬ Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialIntegerGrade K n))
        R_obj (mvPolynomialKoszulResidueObj K n) 0 0) := by
      have hEq := (Ext.linearEquiv₀ (R := K)).trans
        (GradedModuleCat.homShiftPowEquiv (mvPolynomialIntegerGrade K n) R_obj
          (mvPolynomialKoszulResidueObj K n) 0)
      intro hsub
      let π : R_obj ⟶ (mvPolynomialKoszulResidueObj K n).shiftObj 0 :=
        GradedModuleCat.ofHom (Ideal.Quotient.mkₐ (MvPolynomial (Fin n) K) _).toLinearMap
          (LinearMap.isHomogeneous_def.mpr fun p a ha ↦ by
            rw [InternalGrading.ofDecomposition_piece] at ha
            rw [add_zero, GradedModuleCat.mem_shiftObj_piece_iff, sub_zero,
              mem_koszulQuotientGrading_piece_iff]
            exact ⟨a, ha, rfl⟩)
      have h1 : (1 : mvPolynomialKoszulResidueObj K n) = 0 := LinearMap.congr_fun
        (congrArg GradedModuleCat.Hom.hom ((hEq.toEquiv.subsingleton_congr.mp hsub).elim π 0)) 1
      have : Nontrivial (mvPolynomialKoszulResidueObj K n) :=
        (mvPolynomialQuotientVarsAlgEquiv K n).toEquiv.nontrivial
      exact one_ne_zero h1
    simpa using le_castelnuovoMumfordReg_of_not_subsingleton hns

end RegularReg

end TauCeti

namespace Ideal

open TauCeti CategoryTheory

universe u

attribute [local instance] mvPolynomialIntegerGradedAlgebra

variable {K : Type u} [Field K] {n : ℕ}

/-- A homogeneous ideal of `MvPolynomial (Fin n) K` is homogeneous as a submodule for
`(InternalGrading.ofDecomposition (mvPolynomialIntegerGrade K n)).piece`. -/
theorem isHomogeneous_ofDecomposition_piece
    {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (mvPolynomialIntegerGrade K n)) :
    DirectSum.SetLike.IsHomogeneous
      (InternalGrading.ofDecomposition (mvPolynomialIntegerGrade K n)).piece I :=
  (InternalGrading.isHomogeneous_ofDecomposition_piece_iff
    (mvPolynomialIntegerGrade K n) (I.restrictScalars K)).2 hI

/-- The quotient `R ⧸ I` of the standard `ℤ`-graded polynomial ring `R = MvPolynomial (Fin n) K`
by a homogeneous ideal `I`, as an object of `GradedModuleCat (mvPolynomialIntegerGrade K n)`. -/
noncomputable abbrev quotientObj
    (I : Ideal (MvPolynomial (Fin n) K))
    (hI : I.IsHomogeneous (mvPolynomialIntegerGrade K n)) :
    GradedModuleCat.{u} (mvPolynomialIntegerGrade K n) where
  carrier := MvPolynomial (Fin n) K ⧸ I
  grading := (InternalGrading.ofDecomposition (mvPolynomialIntegerGrade K n)).quotient I
    (isHomogeneous_ofDecomposition_piece hI)
  gradedSMul := ⟨fun {_ _} a y ha hy ↦ by
    rw [InternalGrading.mem_quotient_piece_iff, InternalGrading.ofDecomposition_piece] at hy ⊢
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a * b, SetLike.mul_mem_graded ha hb, rfl⟩⟩

/-- A residue class in `Ideal.quotientObj I hI` lies in degree `p` iff it has a representative in
degree `p`. -/
theorem mem_quotientObj_piece_iff
    (I : Ideal (MvPolynomial (Fin n) K))
    (hI : I.IsHomogeneous (mvPolynomialIntegerGrade K n))
    {p : ℤ} {y : MvPolynomial (Fin n) K ⧸ I} :
    y ∈ (Ideal.quotientObj I hI).grading.piece p ↔
      ∃ a ∈ mvPolynomialIntegerGrade K n p, Ideal.Quotient.mk I a = y := by
  rw [InternalGrading.mem_quotient_piece_iff, InternalGrading.ofDecomposition_piece]; rfl

/-- The canonical short exact sequence `0 ⟶ I ⟶ R ⟶ R ⧸ I ⟶ 0` in `GradedModuleCat`. -/
noncomputable def shortComplexOfIdeal
    (I : Ideal (MvPolynomial (Fin n) K))
    (hI : I.IsHomogeneous (mvPolynomialIntegerGrade K n)) :
    ShortComplex (GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) :=
  ShortComplex.mk
    (GradedModuleCat.ofHom
      (M := GradedModuleCat.ofIdeal (mvPolynomialIntegerGrade K n) I hI)
      (N := GradedModuleCat.regular (𝒜 := mvPolynomialIntegerGrade K n)) I.subtype
      (LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
        rw [add_zero, InternalGrading.ofDecomposition_piece]
        exact (GradedModuleCat.mem_ofIdeal_piece_iff hI).mp hx))
    (GradedModuleCat.ofHom
      (M := GradedModuleCat.regular (𝒜 := mvPolynomialIntegerGrade K n))
      (N := Ideal.quotientObj I hI)
      (Ideal.Quotient.mkₐ (MvPolynomial (Fin n) K) I).toLinearMap
      (LinearMap.isHomogeneous_def.mpr fun _ a ha ↦ by
        rw [InternalGrading.ofDecomposition_piece] at ha
        rw [add_zero, mem_quotientObj_piece_iff]; exact ⟨a, ha, rfl⟩))
    (GradedModuleCat.hom_ext (LinearMap.ext fun x ↦ Ideal.Quotient.eq_zero_iff_mem.mpr x.2))

/-- The canonical sequence `0 ⟶ I ⟶ R ⟶ R ⧸ I ⟶ 0` is short exact in `GradedModuleCat`. -/
theorem shortExact_shortComplexOfIdeal
    (I : Ideal (MvPolynomial (Fin n) K))
    (hI : I.IsHomogeneous (mvPolynomialIntegerGrade K n)) :
    (Ideal.shortComplexOfIdeal I hI).ShortExact where
  exact := GradedModuleCat.exact_iff.mpr (LinearMap.exact_subtype_mkQ I)
  mono_f := (GradedModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  epi_g := (GradedModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective I)

/-- The **Castelnuovo–Mumford regularity** of a homogeneous ideal `I` of `MvPolynomial (Fin n) K`,
defined as the regularity of `I` viewed as a graded module. -/
noncomputable def castelnuovoMumfordReg
    (I : Ideal (MvPolynomial (Fin n) K))
    (hI : I.IsHomogeneous (mvPolynomialIntegerGrade K n)) : WithTop (WithBot ℤ) :=
  TauCeti.castelnuovoMumfordReg (GradedModuleCat.ofIdeal (mvPolynomialIntegerGrade K n) I hI)

/-- Defining equation for `Ideal.castelnuovoMumfordReg`. -/
theorem castelnuovoMumfordReg_def
    (I : Ideal (MvPolynomial (Fin n) K))
    (hI : I.IsHomogeneous (mvPolynomialIntegerGrade K n)) :
    Ideal.castelnuovoMumfordReg I hI =
      TauCeti.castelnuovoMumfordReg (GradedModuleCat.ofIdeal (mvPolynomialIntegerGrade K n) I hI) :=
  rfl

/-- The zero ideal `⊥` has Castelnuovo–Mumford regularity `⊥` (`-∞`). -/
@[simp]
theorem castelnuovoMumfordReg_bot
    (hbot : (⊥ : Ideal (MvPolynomial (Fin n) K)).IsHomogeneous (mvPolynomialIntegerGrade K n)) :
    Ideal.castelnuovoMumfordReg (⊥ : Ideal (MvPolynomial (Fin n) K)) hbot = ⊥ :=
  castelnuovoMumfordReg_of_isZero ((IsZero.iff_id_eq_zero _).mpr
    (GradedModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext x.2)))

/-- The unit ideal `⊤` has Castelnuovo–Mumford regularity `0`. -/
@[simp]
theorem castelnuovoMumfordReg_top
    (htop : (⊤ : Ideal (MvPolynomial (Fin n) K)).IsHomogeneous (mvPolynomialIntegerGrade K n)) :
    Ideal.castelnuovoMumfordReg (⊤ : Ideal (MvPolynomial (Fin n) K)) htop =
      (((0 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
  let e : GradedModuleCat.ofIdeal (mvPolynomialIntegerGrade K n) ⊤ htop ≅
      GradedModuleCat.regular (𝒜 := mvPolynomialIntegerGrade K n) :=
    GradedModuleCat.isoMk Submodule.topEquiv fun p x ↦ by
      rw [GradedModuleCat.mem_ofIdeal_piece_iff, InternalGrading.ofDecomposition_piece]; rfl
  rw [castelnuovoMumfordReg_def, castelnuovoMumfordReg_eq_of_iso e, castelnuovoMumfordReg_regular]

private theorem le_span_X_of_isHomogeneous_ne_top
    {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (mvPolynomialIntegerGrade K n)) (hItop : I ≠ ⊤) :
    I ≤ Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) := by
  classical
  intro f hf
  change f ∈ MvPolynomial.idealOfVars (Fin n) K
  rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker]
  have hf0 : (DirectSum.decompose (mvPolynomialIntegerGrade K n) f 0 :
      MvPolynomial (Fin n) K) ∈ I := hI 0 hf
  have hconst_eq : MvPolynomial.constantCoeff
      (DirectSum.decompose (mvPolynomialIntegerGrade K n) f 0 : MvPolynomial (Fin n) K) =
      MvPolynomial.constantCoeff f := by
    have hsum := congrArg MvPolynomial.constantCoeff
      (DirectSum.sum_support_decompose (mvPolynomialIntegerGrade K n) f)
    rw [map_sum] at hsum; rw [← hsum]; symm
    refine Finset.sum_eq_single 0 (fun p _ hp ↦ ?_) (fun hnot ↦ by
      rw [DFinsupp.notMem_support_iff.mp hnot, ZeroMemClass.coe_zero, map_zero])
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · rcases DirectSum.decompose (mvPolynomialIntegerGrade K n) f p with ⟨c, hc⟩
      rw [mvPolynomialIntegerGrade_of_neg K n hlt] at hc; simp [show c = 0 from hc]
    · exact constantCoeff_eq_zero_of_mem_grade_pos hgt
        (DirectSum.decompose (mvPolynomialIntegerGrade K n) f p).2
  have hdec0 := eq_C_constantCoeff_of_mem_grade_zero
    (DirectSum.decompose (mvPolynomialIntegerGrade K n) f 0).2
  rw [hconst_eq] at hdec0; rw [hdec0] at hf0
  by_contra hc
  apply hItop; rw [Ideal.eq_top_iff_one]
  simpa [← map_mul, inv_mul_cancel₀ hc] using Ideal.mul_mem_left I
    (MvPolynomial.C (MvPolynomial.constantCoeff f)⁻¹) hf0

/-- **Ideal–quotient regularity law**: for every proper nonzero homogeneous ideal `I` of
`MvPolynomial (Fin n) K`, `reg I = reg (R ⧸ I) + 1`. -/
theorem castelnuovoMumfordReg_eq_quotient_add_one
    (I : Ideal (MvPolynomial (Fin n) K))
    (hI : I.IsHomogeneous (mvPolynomialIntegerGrade K n))
    (hIbot : I ≠ ⊥) (hItop : I ≠ ⊤) :
    Ideal.castelnuovoMumfordReg I hI =
      TauCeti.castelnuovoMumfordReg (Ideal.quotientObj I hI) +
        (((1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
  have hS := shortExact_shortComplexOfIdeal I hI
  have hle_m := le_span_X_of_isHomogeneous_ne_top hI hItop
  have h0_le_quot : (((0 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤
      TauCeti.castelnuovoMumfordReg (Ideal.quotientObj I hI) := by
    have hns : ¬ Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialIntegerGrade K n))
        (Ideal.quotientObj I hI) (mvPolynomialKoszulResidueObj K n) 0 0) := by
      have hEq := (Ext.linearEquiv₀ (R := K)).trans
        (GradedModuleCat.homShiftPowEquiv (mvPolynomialIntegerGrade K n) (Ideal.quotientObj I hI)
          (mvPolynomialKoszulResidueObj K n) 0)
      intro hsub
      let π : Ideal.quotientObj I hI ⟶ (mvPolynomialKoszulResidueObj K n).shiftObj 0 :=
        GradedModuleCat.ofHom (Submodule.factor hle_m)
          (LinearMap.isHomogeneous_def.mpr fun p y hy ↦ by
            rw [add_zero, GradedModuleCat.mem_shiftObj_piece_iff, sub_zero,
              mem_koszulQuotientGrading_piece_iff]
            obtain ⟨a, ha, rfl⟩ := (mem_quotientObj_piece_iff I hI).mp hy
            exact ⟨a, ha, rfl⟩)
      have h1 : (1 : mvPolynomialKoszulResidueObj K n) = 0 := LinearMap.congr_fun
        (congrArg GradedModuleCat.Hom.hom ((hEq.toEquiv.subsingleton_congr.mp hsub).elim π 0))
        (Ideal.Quotient.mk I 1)
      have : Nontrivial (mvPolynomialKoszulResidueObj K n) :=
        (mvPolynomialQuotientVarsAlgEquiv K n).toEquiv.nontrivial
      exact one_ne_zero h1
    simpa using le_castelnuovoMumfordReg_of_not_subsingleton hns
  have h1_le_I : (((1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤
      Ideal.castelnuovoMumfordReg I hI := by
    have hbelow (p : ℤ) (hp : p < 1) :
        (GradedModuleCat.ofIdeal (mvPolynomialIntegerGrade K n) I hI).grading.piece p = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro x hx; rw [GradedModuleCat.mem_ofIdeal_piece_iff] at hx
      rcases lt_or_eq_of_le (show p ≤ 0 by omega) with hlt | rfl
      · rw [mvPolynomialIntegerGrade_of_neg K n hlt] at hx
        exact (Submodule.mem_bot K).mpr (Subtype.ext hx)
      · have hconst : MvPolynomial.constantCoeff x.1 = 0 :=
          RingHom.mem_ker.mp ((MvPolynomial.ker_constantCoeff (σ := Fin n) (R := K)) ▸ hle_m x.2)
        have hxC := eq_C_constantCoeff_of_mem_grade_zero hx
        rw [hconst, map_zero] at hxC; exact (Submodule.mem_bot K).mpr (Subtype.ext hxC)
    have hnsub : ¬ Subsingleton (GradedModuleCat.ofIdeal (mvPolynomialIntegerGrade K n) I hI) :=
      fun hsub ↦ hIbot ((Submodule.eq_bot_iff _).mpr fun x hx ↦
        (Submodule.mem_bot (MvPolynomial (Fin n) K)).mpr
          (congrArg Subtype.val (hsub.elim ⟨x, hx⟩ 0)))
    obtain ⟨p₀, hp₀_ge, _, _, φ, hφ0⟩ :=
      exists_hom_residueObj_ne_zero_of_boundedBelow _ 1 hbelow hnsub
    have hns : ¬ Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialIntegerGrade K n))
        (GradedModuleCat.ofIdeal (mvPolynomialIntegerGrade K n) I hI)
        (mvPolynomialKoszulResidueObj K n) 0 p₀) := fun hsub ↦
      hφ0 ((((Ext.linearEquiv₀ (R := K)).trans (GradedModuleCat.homShiftPowEquiv _ _ _ p₀)).toEquiv
        |>.subsingleton_congr.mp hsub).elim φ 0)
    have hle := le_castelnuovoMumfordReg_of_not_subsingleton hns
    simp only [Nat.cast_zero, sub_zero] at hle
    exact le_trans (WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mpr hp₀_ge)) hle
  refine le_antisymm ?_ (withTop_withBot_add_le_iff.mpr ?_)
  · have h1 := castelnuovoMumfordReg_le_max_of_shortExact₁ hS
    dsimp [shortComplexOfIdeal] at h1
    rw [← Ideal.castelnuovoMumfordReg_def, castelnuovoMumfordReg_regular] at h1
    exact h1.trans (max_le (h0_le_quot.trans (withTop_withBot_le_add_one _)) le_rfl)
  · have h3 := castelnuovoMumfordReg_le_max_of_shortExact₃ hS
    dsimp [shortComplexOfIdeal] at h3
    rw [← Ideal.castelnuovoMumfordReg_def, castelnuovoMumfordReg_regular] at h3
    have h0_le : (((0 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤
        Ideal.castelnuovoMumfordReg I hI + (((-1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) :=
      (show (((0 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤
          (((1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) +
            (((-1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) by
        rw [← WithTop.coe_add, ← WithBot.coe_add]; simp).trans
        (withTop_withBot_add_le_add_right h1_le_I (-1))
    exact h3.trans (max_le le_rfl h0_le)

/-- For `0 < n`, the irrelevant maximal ideal `Ideal.span (Set.range MvPolynomial.X)` has
Castelnuovo–Mumford regularity `1`. -/
theorem castelnuovoMumfordReg_span_X (hn : 0 < n) :
    Ideal.castelnuovoMumfordReg
      (Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)))
      (Ideal.homogeneous_span (mvPolynomialIntegerGrade K n) _ (by
        rintro _ ⟨i, rfl⟩; exact ⟨1, X_mem_mvPolynomialIntegerGrade_one K n i⟩)) =
      (((1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
  let 𝔪 : Ideal (MvPolynomial (Fin n) K) :=
    Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K))
  have h𝔪 : 𝔪.IsHomogeneous (mvPolynomialIntegerGrade K n) :=
    Ideal.homogeneous_span (mvPolynomialIntegerGrade K n) _ (by
      rintro _ ⟨i, rfl⟩; exact ⟨1, X_mem_mvPolynomialIntegerGrade_one K n i⟩)
  have hbot : 𝔪 ≠ ⊥ := fun h ↦ MvPolynomial.X_ne_zero (⟨0, hn⟩ : Fin n) <| by
    have hx : (MvPolynomial.X (⟨0, hn⟩ : Fin n) : MvPolynomial (Fin n) K) ∈ 𝔪 :=
      Ideal.subset_span (Set.mem_range_self _)
    rw [h] at hx; exact hx
  have htop : 𝔪 ≠ ⊤ := fun h ↦ one_ne_zero (α := K) <| by
    have h1 : (1 : MvPolynomial (Fin n) K) ∈ 𝔪 := h ▸ Submodule.mem_top
    have hc : MvPolynomial.constantCoeff (1 : MvPolynomial (Fin n) K) = 0 :=
      RingHom.mem_ker.mp ((MvPolynomial.ker_constantCoeff (σ := Fin n) (R := K)) ▸ h1)
    rwa [map_one] at hc
  rw [castelnuovoMumfordReg_eq_quotient_add_one 𝔪 h𝔪 hbot htop]
  have hiso : Ideal.quotientObj 𝔪 h𝔪 ≅ mvPolynomialKoszulResidueObj K n :=
    GradedModuleCat.isoMk (LinearEquiv.refl _ _) fun p y ↦ by
      rw [mem_quotientObj_piece_iff, mem_koszulQuotientGrading_piece_iff]; rfl
  rw [castelnuovoMumfordReg_eq_of_iso hiso, castelnuovoMumfordReg_residue]; rfl

end Ideal
