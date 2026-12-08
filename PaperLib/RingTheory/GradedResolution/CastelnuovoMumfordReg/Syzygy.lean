module

public import PaperLib.RingTheory.GradedResolution.CastelnuovoMumfordReg.Basic
public import PaperLib.RingTheory.GradedResolution.CastelnuovoMumfordReg.Hyperplane
public import Mathlib.LinearAlgebra.Matrix.Invertible
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Data.Rat.Init
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Algebra.Category.GradedModuleCat.Concentrated
import TauCeti.Algebra.Category.GradedModuleCat.Ext.Finite
import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.MinimalResolution
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.SimpleModule.Basic

/-!
# Hilbert's Syzygy Theorem, Coordinate Change Invariance, and Quasi-Regular Linear Forms

This module extends `PaperLib.RingTheory.GradedResolution.CastelnuovoMumfordReg.Basic` and
`Hyperplane` with:

1. The Graded Hilbert Syzygy Theorem and finiteness of Castelnuovo–Mumford regularity for finitely
   generated graded modules over `MvPolynomial (Fin n) K`.
2. Invariance of Castelnuovo–Mumford regularity under invertible linear coordinate changes
   `MvPolynomial.linearSubst A` (`IsUnit A.det`).
3. Quasi-regular degree-1 linear forms (`TauCeti.IsQuasiRegularElem`), their characterization by
   finitely many nonzero graded pieces of the annihilator, and Eisenbud's regularity reduction
   theorem `reg M = max (reg (M ⧸ ℓM)) (reg (0 :_M ℓ))`.
4. Nontrivial positive and negative witnesses over `MvPolynomial (Fin 2) ℚ`.

## Main declarations

- `TauCeti.subsingleton_gradedExt_of_gt`, `TauCeti.exists_boundedBelow_of_finite`,
  `TauCeti.castelnuovoMumfordReg_ne_top_of_finite`:
  Graded Hilbert Syzygy Theorem, lower degree bound, and finiteness of regularity for finitely
  generated graded modules.
- `TauCeti.isHomogeneous_map_linearSubst`,
  `TauCeti.castelnuovoMumfordReg_quotientObj_linearSubstMap`,
  `Ideal.castelnuovoMumfordReg_linearSubstMap`:
  invariance of Castelnuovo–Mumford regularity under invertible linear coordinate changes.
- `TauCeti.annElemObj`, `TauCeti.mem_annElemObj_piece_iff`, `TauCeti.smul_annElemObj`,
  `TauCeti.quotByElemObj`, `TauCeti.mem_quotByElemObj_piece_iff`, `TauCeti.smul_quotByElemObj`,
  `TauCeti.IsQuasiRegularElem`, `TauCeti.isQuasiRegularElem_def`, `TauCeti.isQuasiRegularElem_iff`,
  `TauCeti.isQuasiRegularElem_iff_finite_piece_ne_bot`,
  `TauCeti.castelnuovoMumfordReg_eq_max_quot_ann_of_isQuasiRegularElem`:
  quasi-regular degree-1 linear forms and Eisenbud's regularity reduction theorem.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped DirectSum BigOperators

namespace TauCeti

universe u

attribute [local instance] mvPolynomialIntegerGradedAlgebra

/-! ### 1. Graded Hilbert Syzygy Theorem and Finiteness of Regularity -/

section HilbertSyzygy

variable {K : Type u} [Field K]

private instance instIsSemisimpleRing_grade_zero (n : ℕ) :
    IsSemisimpleRing (mvPolynomialIntegerGrade K n 0) := by
  have hC {a : MvPolynomial (Fin n) K} (ha : a ∈ mvPolynomialIntegerGrade K n 0) :
      a = MvPolynomial.C (MvPolynomial.constantCoeff a) := by
    rw [← Nat.cast_zero, mvPolynomialIntegerGrade_natCast,
      MvPolynomial.mem_homogeneousSubmodule] at ha
    ext s; rw [MvPolynomial.coeff_C]
    split_ifs with hs
    · subst hs; exact (MvPolynomial.constantCoeff_eq a).symm
    · refine ha.coeff_eq_zero fun hdeg ↦ hs (Finsupp.ext fun i ↦ ?_).symm
      by_contra hi
      exact hi ((Finset.sum_eq_zero_iff.mp hdeg) i (Finsupp.mem_support_iff.mpr hi))
  let e : K ≃+* mvPolynomialIntegerGrade K n 0 :=
    { toFun := fun c ↦ ⟨MvPolynomial.C c, by
        rw [← Nat.cast_zero, mvPolynomialIntegerGrade_natCast,
          MvPolynomial.mem_homogeneousSubmodule]
        exact MvPolynomial.isHomogeneous_C _ c⟩
      invFun := fun a ↦ MvPolynomial.constantCoeff a.1
      left_inv := fun c ↦ by simp
      right_inv := fun a ↦ Subtype.ext (hC a.2).symm
      map_mul' := fun a b ↦ Subtype.ext (map_mul MvPolynomial.C a b)
      map_add' := fun a b ↦ Subtype.ext (map_add MvPolynomial.C a b) }
  exact e.isSemisimpleRing

private theorem smul_X_zero_injective_of_projective {n : ℕ}
    {P : Type u} [AddCommGroup P] [Module (MvPolynomial (Fin (n + 1)) K) P]
    [Module.Projective (MvPolynomial (Fin (n + 1)) K) P] :
    Function.Injective (fun x : P ↦ (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) K) • x) := by
  let R := MvPolynomial (Fin (n + 1)) K
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (Finsupp.linearCombination R (id : P → P)) LinearMap.id (fun x ↦ ⟨Finsupp.single x 1, by simp⟩)
  intro x y hxy; change (MvPolynomial.X 0 : R) • x = (MvPolynomial.X 0 : R) • y at hxy
  have hsub : (MvPolynomial.X 0 : R) • (x - y) = 0 := by rw [smul_sub, hxy, sub_self]
  have hs0 : s (x - y) = 0 := Finsupp.ext fun p ↦ (mul_eq_zero.mp (congrArg (fun f : P →₀ R ↦ f p)
    (by rw [← map_smul, hsub, map_zero] : (MvPolynomial.X 0 : R) • s (x - y) = 0))).resolve_left
    (MvPolynomial.X_ne_zero 0)
  exact sub_eq_zero.mp (by simpa [hs0] using (LinearMap.congr_fun hs (x - y)).symm)

private noncomputable def modXZeroSubmodule {n : ℕ}
    (N : GradedModuleCat.{u} (mvPolynomialIntegerGrade K (n + 1))) :
    Submodule (MvPolynomial (Fin (n + 1)) K) N :=
  LinearMap.range (LinearMap.lsmul (MvPolynomial (Fin (n + 1)) K) N (MvPolynomial.X 0))

private theorem isHomogeneous_modXZeroSubmodule {n : ℕ}
    (N : GradedModuleCat.{u} (mvPolynomialIntegerGrade K (n + 1))) :
    DirectSum.SetLike.IsHomogeneous N.grading.piece (modXZeroSubmodule N) := by
  rintro p _ ⟨y, rfl⟩
  have hf : LinearMap.IsHomogeneous
      ((LinearMap.lsmul (MvPolynomial (Fin (n + 1)) K) N (MvPolynomial.X 0)).restrictScalars K)
      N.grading.piece N.grading.piece 1 := LinearMap.isHomogeneous_def.mpr fun _ _ hz ↦ by
    simpa [add_comm] using SetLike.GradedSMul.smul_mem (X_mem_mvPolynomialIntegerGrade_one K _ 0) hz
  have h := hf.map_decompose (p - 1) y; rw [sub_add_cancel] at h
  exact ⟨DirectSum.decompose N.grading.piece y (p - 1), by simpa using h⟩

private noncomputable def modXZeroObj {n : ℕ}
    (N : GradedModuleCat.{u} (mvPolynomialIntegerGrade K (n + 1))) :
    GradedModuleCat.{u} (mvPolynomialIntegerGrade K n) :=
  let _ : Module (MvPolynomial (Fin n) K) (N ⧸ modXZeroSubmodule N) :=
    Module.compHom _ (MvPolynomial.rename Fin.succ).toRingHom
  { carrier := N ⧸ modXZeroSubmodule N
    isModule := inferInstance
    isScalarTower := ⟨fun c a x ↦ by
      change MvPolynomial.rename Fin.succ (c • a) • x = c • (MvPolynomial.rename Fin.succ a • x)
      rw [map_smul, smul_assoc]⟩
    grading := N.grading.quotient (modXZeroSubmodule N) (isHomogeneous_modXZeroSubmodule N)
    gradedSMul := ⟨fun {_ _} a y ha hy ↦ by
      rw [InternalGrading.mem_quotient_piece_iff] at hy ⊢
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨MvPolynomial.rename Fin.succ a • x,
        SetLike.GradedSMul.smul_mem (rename_succ_mem_grade ha) hx, rfl⟩⟩ }

private theorem projective_modXZeroObj {n : ℕ}
    (P : GradedModuleCat.{u} (mvPolynomialIntegerGrade K (n + 1)))
    [Module.Projective (MvPolynomial (Fin (n + 1)) K) P] :
    Module.Projective (MvPolynomial (Fin n) K) (modXZeroObj P) := by
  let R := MvPolynomial (Fin (n + 1)) K; let R' := MvPolynomial (Fin n) K
  let U := modXZeroSubmodule P
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (Finsupp.linearCombination R (id : P → P)) LinearMap.id (fun x ↦ ⟨Finsupp.single x 1, by simp⟩)
  let sbar_fun : P ⧸ U → (P →₀ R') := Quotient.lift
    (fun x ↦ (s x).mapRange (mvPolynomialEvalZero K n) (map_zero _)) fun x y hxy ↦ by
    obtain ⟨z, hz⟩ := (Submodule.quotientRel_def U).mp hxy
    have hdiff : x - y = (MvPolynomial.X 0 : R) • z := hz.symm
    exact sub_eq_zero.mp (Finsupp.ext fun p ↦ by
      change mvPolynomialEvalZero K n (s x p) - mvPolynomialEvalZero K n (s y p) = 0
      rw [← map_sub, ← Finsupp.sub_apply, ← map_sub, hdiff, map_smul, Finsupp.smul_apply,
        smul_eq_mul, map_mul, mvPolynomialEvalZero_X_zero, zero_mul])
  let sbar : modXZeroObj P →ₗ[R'] (P →₀ R') :=
    { toFun := sbar_fun
      map_add' := fun q₁ q₂ ↦ by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U q₁
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective U q₂
        exact Finsupp.ext fun p ↦ by
          change mvPolynomialEvalZero K n (s (x + y) p) =
            mvPolynomialEvalZero K n (s x p) + mvPolynomialEvalZero K n (s y p)
          simp
      map_smul' := fun b q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U q
        exact Finsupp.ext fun p ↦ by
          change mvPolynomialEvalZero K n (s (MvPolynomial.rename Fin.succ b • x) p) =
            b * mvPolynomialEvalZero K n (s x p)
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul,
            mvPolynomialEvalZero_rename_succ] }
  let lbar : (P →₀ R') →ₗ[R'] modXZeroObj P :=
    Finsupp.linearCombination R' (fun p : P ↦ (Submodule.mkQ U p : modXZeroObj P))
  refine Module.Projective.of_split sbar lbar (LinearMap.ext fun q ↦ ?_)
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U q
  let g : R → R := fun a ↦ MvPolynomial.rename Fin.succ (mvPolynomialEvalZero K n a)
  have hg0 : g 0 = 0 := by simp [g]
  let lhsP : P := Finsupp.linearCombination R (id : P → P) ((s x).mapRange g hg0)
  have hdiff : lhsP - x ∈ U := by
    have hx : x = Finsupp.linearCombination R (id : P → P) (s x) :=
      (LinearMap.congr_fun hs x).symm
    have hdiff' : lhsP - Finsupp.linearCombination R (id : P → P) (s x) ∈ U := by
      dsimp only [lhsP]
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
        Finsupp.sum_mapRange_index (h := fun i a ↦ a • id i) (fun _ ↦ zero_smul _ _),
        Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem U fun p _ ↦ ?_
      rw [← sub_smul]
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (mvPolynomialEvalZero_eq_zero_iff.mp
        (by simp [g] : mvPolynomialEvalZero K n (g (s x p) - s x p) = 0))
      exact ⟨c • p, by rw [LinearMap.lsmul_apply, ← mul_smul, ← hc]; rfl⟩
    rwa [← hx] at hdiff'
  have hlbar_eq : lbar (sbar (Submodule.mkQ U x)) = (Submodule.mkQ U lhsP : modXZeroObj P) := by
    let _ : Module R' (P ⧸ U) := (modXZeroObj P).isModule
    have h1 : lbar (sbar (Submodule.mkQ U x)) =
        ((s x).mapRange (mvPolynomialEvalZero K n) (map_zero _)).sum
          (fun i (b : R') ↦ b • Submodule.mkQ U i) :=
      Finsupp.linearCombination_apply R' _
    have h2 : lhsP = ((s x).mapRange g hg0).sum (fun i a ↦ a • id i) :=
      Finsupp.linearCombination_apply R _
    rw [h1, h2,
      Finsupp.sum_mapRange_index (h := fun i (b : R') ↦ b • Submodule.mkQ U i)
        (fun _ ↦ zero_smul _ _),
      Finsupp.sum_mapRange_index (h := fun i a ↦ a • id i) (fun _ ↦ zero_smul _ _),
      Finsupp.sum, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  change lbar (sbar (Submodule.mkQ U x)) = Submodule.mkQ U x
  rw [hlbar_eq]
  exact (Submodule.Quotient.eq U).mpr hdiff

private noncomputable def modXZeroMap {n : ℕ}
    {A B : GradedModuleCat.{u} (mvPolynomialIntegerGrade K (n + 1))}
    (f : A →ₗ[MvPolynomial (Fin (n + 1)) K] B) :
    modXZeroObj A →ₗ[MvPolynomial (Fin n) K] modXZeroObj B :=
  let g := Submodule.mapQ (modXZeroSubmodule A) (modXZeroSubmodule B) f
    (by rintro _ ⟨y, rfl⟩; exact ⟨f y, (f.map_smul _ y).symm⟩)
  { toFun := g, map_add' := g.map_add
    map_smul' := fun b q ↦ g.map_smul (MvPolynomial.rename Fin.succ b) q }

private theorem exact_modXZeroMap {n : ℕ}
    {A B C : GradedModuleCat.{u} (mvPolynomialIntegerGrade K (n + 1))}
    (f : A →ₗ[MvPolynomial (Fin (n + 1)) K] B) (g : B →ₗ[MvPolynomial (Fin (n + 1)) K] C)
    (hex : Function.Exact f g)
    (hdiv : ∀ (b : B) (c : C), g b = (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) K) • c →
      ∃ b', g b' = c) :
    Function.Exact (modXZeroMap f) (modXZeroMap g) := by
  intro q; obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective (modXZeroSubmodule B) q
  constructor
  · intro hg
    change Submodule.mkQ (modXZeroSubmodule C) (g b) = 0 at hg
    obtain ⟨c, hc⟩ := (Submodule.Quotient.mk_eq_zero _).mp hg
    change (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) K) • c = g b at hc
    obtain ⟨b', hb'⟩ := hdiv b c hc.symm
    obtain ⟨a, ha⟩ := (hex _).mp (show g (b - (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) K) •
        b') = 0 by
      rw [map_sub, g.map_smul, hb', hc, sub_self])
    refine ⟨Submodule.mkQ (modXZeroSubmodule A) a, ?_⟩
    change Submodule.mkQ (modXZeroSubmodule B) (f a) = Submodule.mkQ (modXZeroSubmodule B) b
    rw [ha, ← sub_eq_zero, ← map_sub, sub_sub_cancel_left, map_neg, neg_eq_zero,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨b', rfl⟩
  · rintro ⟨p, hp⟩
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective (modXZeroSubmodule A) p
    rw [← hp]; change Submodule.mkQ (modXZeroSubmodule C) (g (f a)) = 0
    rw [hex.apply_apply_eq_zero, map_zero]

private theorem mem_positive_smul_modXZeroObj {n : ℕ}
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K (n + 1)))
    {a : MvPolynomial (Fin (n + 1)) K}
    (ha : a ∈ ⨆ (q : ℤ) (_ : 0 < q), mvPolynomialIntegerGrade K (n + 1) q) (y : M) :
    (Submodule.mkQ (modXZeroSubmodule M) (a • y) : modXZeroObj M) ∈
      (⨆ (q : ℤ) (_ : 0 < q), mvPolynomialIntegerGrade K n q) • (⊤ : Submodule K (modXZeroObj M)) :=
  by
  let mk : M →ₗ[K] modXZeroObj M := (Submodule.mkQ (modXZeroSubmodule M)).restrictScalars K
  change mk (a • y) ∈ _
  refine Submodule.iSup_induction _ (motive := fun r ↦ mk (r • y) ∈
      (⨆ (q : ℤ) (_ : 0 < q), mvPolynomialIntegerGrade K n q) • (⊤ : Submodule K (modXZeroObj M)))
    ha (fun d r hr ↦ ?_)
    (by rw [zero_smul, map_zero]; exact Submodule.zero_mem _)
    (fun _ _ h₁ h₂ ↦ by rw [add_smul, map_add]; exact Submodule.add_mem _ h₁ h₂)
  refine Submodule.iSup_induction _ (motive := fun r ↦ mk (r • y) ∈
      (⨆ (q : ℤ) (_ : 0 < q), mvPolynomialIntegerGrade K n q) • (⊤ : Submodule K (modXZeroObj M)))
    hr (fun hd r hr ↦ ?_)
    (by rw [zero_smul, map_zero]; exact Submodule.zero_mem _)
    (fun _ _ h₁ h₂ ↦ by rw [add_smul, map_add]; exact Submodule.add_mem _ h₁ h₂)
  have heq : mk (r • y) = (mvPolynomialEvalZero K n r) • mk y := by
    rw [← sub_eq_zero]
    change Submodule.mkQ (modXZeroSubmodule M)
      (r • y - MvPolynomial.rename Fin.succ (mvPolynomialEvalZero K n r) • y) = 0
    rw [← sub_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (mvPolynomialEvalZero_eq_zero_iff.mp
      (by simp : mvPolynomialEvalZero K n
        (r - MvPolynomial.rename Fin.succ (mvPolynomialEvalZero K n r)) = 0))
    exact ⟨c • y, by rw [LinearMap.lsmul_apply, ← mul_smul, ← hc]⟩
  rw [heq]
  exact Submodule.smul_mem_smul
    (Submodule.mem_iSup_of_mem d (Submodule.mem_iSup_of_mem hd (mvPolynomialEvalZero_mem_grade hr)))
    Submodule.mem_top

private theorem subsingleton_of_isMinimal_of_gt :
    ∀ (n : ℕ) (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) (b : ℤ)
      (r : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialIntegerGrade K n) M.grading),
      r.IsMinimal → (∀ k p, p < b → (r.grading k).piece p = ⊥) →
      ∀ i > n, Subsingleton (r.X i)
  | 0, M, _, r, hr, _, i, hi => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hpos : (⨆ (q : ℤ) (_ : 0 < q), mvPolynomialIntegerGrade K 0 q) = ⊥ :=
      iSup_eq_bot.mpr fun q ↦ iSup_eq_bot.mpr fun hq ↦ (Submodule.eq_bot_iff _).mpr fun a ha ↦ by
        obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hq.le
        rw [mvPolynomialIntegerGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at ha
        ext s; have hs : s = 0 := Finsupp.ext fun j ↦ Fin.elim0 j
        subst hs; exact ha.coeff_eq_zero (by simp; omega)
    have hd0 (m : ℕ) (x : r.X (m + 1)) : r.d m x = 0 := by
      have hm := (GradedProjectiveResolution.isMinimal_iff.mp hr) m x
      rw [hpos, Submodule.bot_smul] at hm; exact hm
    exact subsingleton_of_forall_eq 0 fun x ↦ by
      obtain ⟨y, rfl⟩ := (r.exact_d_d k x).mp (hd0 k x); exact hd0 (k + 1) y
  | n + 1, M, b, r, hr, hbelow, i, hi => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hk : k > n := by omega
    let R := MvPolynomial (Fin (n + 1)) K
    have hZhom : DirectSum.SetLike.IsHomogeneous (r.grading 0).piece (LinearMap.range (r.d 0)) :=
      fun p _ hx ↦ LinearMap.IsHomogeneous.isHomogeneous_range (r.isHomogeneous_d 0) p hx
    let Z₁ : GradedModuleCat.{u} (mvPolynomialIntegerGrade K (n + 1)) :=
      { carrier := LinearMap.range (r.d 0)
        grading := (r.grading 0).submodule (LinearMap.range (r.d 0)) hZhom
        gradedSMul := ⟨fun {_ _} _ _ ha hx ↦ (InternalGrading.mem_submodule_piece ..).mpr
          (SetLike.GradedSMul.smul_mem ha ((InternalGrading.mem_submodule_piece ..).mp hx))⟩ }
    let π₁ : r.termObj 1 →ₗ[R] Z₁ := (r.d 0).rangeRestrict
    let rbar : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialIntegerGrade K n)
        (modXZeroObj Z₁).grading :=
      { X := fun m ↦ modXZeroObj (r.termObj (m + 1))
        grading := fun m ↦ (modXZeroObj (r.termObj (m + 1))).grading
        projective := fun m ↦ @projective_modXZeroObj K _ n (r.termObj (m + 1)) (r.projective _)
        d := fun m ↦ modXZeroMap (A := r.termObj (m + 2)) (B := r.termObj (m + 1)) (r.d (m + 1))
        π := modXZeroMap (A := r.termObj 1) (B := Z₁) π₁
        isHomogeneous_d := fun m ↦ LinearMap.isHomogeneous_def.mpr fun p y hy ↦ by
          rw [add_zero]
          obtain ⟨x, hx, rfl⟩ := (InternalGrading.mem_quotient_piece_iff ..).mp hy
          exact (InternalGrading.mem_quotient_piece_iff ..).mpr
            ⟨r.d (m + 1) x, by simpa using (r.isHomogeneous_d (m + 1)).map_mem hx, rfl⟩
        isHomogeneous_π := LinearMap.isHomogeneous_def.mpr fun p y hy ↦ by
          rw [add_zero]
          obtain ⟨x, hx, rfl⟩ := (InternalGrading.mem_quotient_piece_iff ..).mp hy
          exact (InternalGrading.mem_quotient_piece_iff ..).mpr
            ⟨π₁ x, (InternalGrading.mem_submodule_piece ..).mpr
              (show (r.d 0) x ∈ (r.grading 0).piece p by
                simpa using (r.isHomogeneous_d 0).map_mem hx), rfl⟩
        surjective_π := fun q ↦ by
          obtain ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩ := Submodule.mkQ_surjective (modXZeroSubmodule Z₁) q
          exact ⟨Submodule.mkQ (modXZeroSubmodule (r.termObj 1)) x, rfl⟩
        exact_d_π := exact_modXZeroMap (A := r.termObj 2) (B := r.termObj 1) (C := Z₁)
          (r.d 1) π₁ (fun x ↦ by
            rw [← r.exact_d_d 0 x]; exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩)
          (fun _ c _ ↦ by obtain ⟨_, ⟨x, rfl⟩⟩ := c; exact ⟨x, rfl⟩)
        exact_d_d := fun m ↦ exact_modXZeroMap (A := r.termObj (m + 3)) (B := r.termObj (m + 2))
          (C := r.termObj (m + 1)) (r.d (m + 2)) (r.d (m + 1)) (r.exact_d_d (m + 1))
          (fun b y hby ↦ (r.exact_d_d m y).mp <|
            (@smul_X_zero_injective_of_projective K _ n (r.X m) _ _ (r.projective m)) <| by
              change (MvPolynomial.X 0 : R) • r.d m y = (MvPolynomial.X 0 : R) • 0
              rw [smul_zero, ← map_smul, ← hby, (r.exact_d_d m).apply_apply_eq_zero]) }
    have hrbar_min : rbar.IsMinimal := GradedProjectiveResolution.isMinimal_iff.mpr fun m q ↦ by
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (modXZeroSubmodule (r.termObj (m + 2))) q
      have hmem := (GradedProjectiveResolution.isMinimal_iff.mp hr) (m + 1) x
      change (Submodule.mkQ (modXZeroSubmodule (r.termObj (m + 1))) (r.d (m + 1) x) :
          modXZeroObj (r.termObj (m + 1))) ∈ _
      refine Submodule.smul_induction_on hmem
        (fun a ha y _ ↦ mem_positive_smul_modXZeroObj (r.termObj (m + 1)) ha y)
        (fun u v hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
    have hrbar_below (m : ℕ) (p : ℤ) (hp : p < b) : (rbar.grading m).piece p = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun q hq ↦ by
        obtain ⟨x, hx, rfl⟩ := (InternalGrading.mem_quotient_piece_iff ..).mp hq
        have hx0 : x = 0 := by
          rw [show (r.termObj (m + 1)).grading = r.grading (m + 1) from rfl,
            hbelow (m + 1) p hp] at hx; exact hx
        exact (Submodule.mem_bot K).mpr (by rw [hx0]; rfl)
    have hsub_bar : Subsingleton (modXZeroObj (r.termObj (k + 1))).carrier :=
      subsingleton_of_isMinimal_of_gt n (modXZeroObj Z₁) b rbar hrbar_min hrbar_below k hk
    refine InternalGrading.subsingleton_of_positive_smul_top_eq_top
      (mvPolynomialIntegerGrade K (n + 1)) (G := r.grading (k + 1)) b (hbelow (k + 1)) ?_
    refine top_unique fun x _ ↦ ?_
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp
      (hsub_bar.elim (Submodule.mkQ (modXZeroSubmodule (r.termObj (k + 1))) x) 0)
    rw [← hy]
    exact Submodule.smul_mem_smul (Submodule.mem_iSup_of_mem 1
      (Submodule.mem_iSup_of_mem (by omega) (X_mem_mvPolynomialIntegerGrade_one K (n + 1) 0)))
      Submodule.mem_top

/-- **Graded Hilbert Syzygy Theorem**: for every bounded-below graded
`MvPolynomial (Fin n) K`-module `M`, `GradedExt` against `mvPolynomialKoszulResidueObj K n`
vanishes in all homological degrees `i > n`. -/
theorem subsingleton_gradedExt_of_gt {n : ℕ}
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) (b : ℤ)
    (hb : ∀ p < b, M.grading.piece p = ⊥) :
    ∀ i > n, ∀ j : ℤ,
      Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialIntegerGrade K n))
        M (mvPolynomialKoszulResidueObj K n) i j) := by
  obtain ⟨r, hr, hbelow⟩ := GradedProjectiveResolution.exists_isMinimal
    (fun p hp ↦ mvPolynomialIntegerGrade_of_neg K n hp) M b hb
  intro i hi j
  have hsub := subsingleton_of_isMinimal_of_gt n M b r hr hbelow i hi
  let Y := ((GradedModuleCat.shift (mvPolynomialIntegerGrade K n)) ^ j).functor.obj
    (mvPolynomialKoszulResidueObj K n)
  have : Subsingleton (r.termObj i ⟶ Y) := subsingleton_of_forall_eq 0 fun f ↦
    GradedModuleCat.hom_ext (LinearMap.ext fun y ↦ by
      rw [hsub.elim y 0, map_zero, GradedModuleCat.hom_zero, LinearMap.zero_apply])
  have : Subsingleton (r.toProjectiveResolution.complex.X i ⟶ Y) :=
    ((r.toProjectiveResolutionXIso i).homCongr (Iso.refl Y)).injective.subsingleton
  exact r.toProjectiveResolution.subsingleton_ext_of_subsingleton_hom i

/-- Every finitely generated graded `MvPolynomial (Fin n) K`-module is bounded below in internal
degree. -/
theorem exists_boundedBelow_of_finite {n : ℕ}
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n))
    [Module.Finite (MvPolynomial (Fin n) K) M] :
    ∃ b : ℤ, ∀ p < b, M.grading.piece p = ⊥ := by
  classical
  obtain ⟨I, hIfin, d, f, hf⟩ := GradedModuleCat.exists_finite_free_surjection M
  let : Fintype I := Fintype.ofFinite I
  refine ⟨if hne : (Finset.univ : Finset I).Nonempty then Finset.univ.inf' hne d else 0,
    fun p hp ↦ GradedModuleCat.piece_eq_bot_of_surjective f hf p ((Submodule.eq_bot_iff _).mpr
      fun x hx ↦ (Submodule.mem_bot K).mpr (DFinsupp.ext fun α ↦ ?_))⟩
  have hne : (Finset.univ : Finset I).Nonempty := ⟨α, Finset.mem_univ α⟩
  simp only [hne, ↓reduceDIte] at hp
  have hlt : p - d α < 0 :=
    sub_lt_zero.mpr (lt_of_lt_of_le hp (Finset.inf'_le d (Finset.mem_univ α)))
  have hxα := (GradedModuleCat.mem_free_piece_iff _ _ p x).mp hx α
  rw [mvPolynomialIntegerGrade_of_neg K n hlt] at hxα; exact hxα

/-- **Finiteness of regularity**: every finitely generated graded `MvPolynomial (Fin n) K`-module
has finite (i.e. `≠ ⊤`) Castelnuovo–Mumford regularity. -/
theorem castelnuovoMumfordReg_ne_top_of_finite {n : ℕ}
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n))
    [Module.Finite (MvPolynomial (Fin n) K) M] :
    castelnuovoMumfordReg M ≠ ⊤ := by
  classical
  obtain ⟨b, hb⟩ := exists_boundedBelow_of_finite M
  have hfin := GradedModuleCat.isGradedExtInternallyFinite_of_finite
    (𝒜 := mvPolynomialIntegerGrade K n) M (mvPolynomialKoszulResidueObj K n)
  choose S hS using fun i : ℕ ↦ (hfin.finiteLaurentSupport i).exists_finset
  let r : WithBot ℤ := (Finset.Iic n).sup fun i ↦ (S i).sup fun j ↦ ((j - i : ℤ) : WithBot ℤ)
  have hle : castelnuovoMumfordReg M ≤ (r : WithTop (WithBot ℤ)) := by
    rw [castelnuovoMumfordReg_le_coe_iff]
    intro i j hlt
    by_cases hi : i ≤ n
    · by_cases hj : j ∈ S i
      · exfalso
        exact not_lt_of_ge (le_trans (Finset.le_sup (f := fun j ↦ ((j - i : ℤ) : WithBot ℤ)) hj)
          (Finset.le_sup (f := fun i ↦ (S i).sup fun j ↦ ((j - i : ℤ) : WithBot ℤ))
            (Finset.mem_Iic.mpr hi))) hlt
      · exact hS i j hj
    · exact subsingleton_gradedExt_of_gt M b hb i (lt_of_not_ge hi) j
  exact ne_top_of_le_ne_top WithTop.coe_ne_top hle

end HilbertSyzygy

/-! ### 2. Linear Coordinate Change Invariance -/

section LinearCoordChange

variable {K : Type u} [Field K] {n : ℕ}

private theorem constantCoeff_linearSubst (A : Matrix (Fin n) (Fin n) K)
    (a : MvPolynomial (Fin n) K) :
    MvPolynomial.constantCoeff (MvPolynomial.linearSubst A a) = MvPolynomial.constantCoeff a := by
  induction a using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.linearSubst_eq_aeval]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.linearSubst_X]

private theorem linearSubst_mem_grade (A : Matrix (Fin n) (Fin n) K) {p : ℤ}
    {a : MvPolynomial (Fin n) K} (ha : a ∈ mvPolynomialIntegerGrade K n p) :
    MvPolynomial.linearSubst A a ∈ mvPolynomialIntegerGrade K n p := by
  rcases lt_or_ge p 0 with hp | hp
  · rw [mvPolynomialIntegerGrade_of_neg K n hp] at ha
    rw [show a = 0 from ha, map_zero]; exact Submodule.zero_mem _
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    rw [mvPolynomialIntegerGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at ha ⊢
    exact ha.linearSubst A

private noncomputable def linearSubstAlgEquiv (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A.det) :
    MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K :=
  AlgEquiv.ofAlgHom (MvPolynomial.linearSubst A) (MvPolynomial.linearSubst A⁻¹)
    (by
      rw [← MvPolynomial.linearSubst_mul, Matrix.nonsing_inv_mul _ hA,
        MvPolynomial.linearSubst_one])
    (by
      rw [← MvPolynomial.linearSubst_mul, Matrix.mul_nonsing_inv _ hA,
        MvPolynomial.linearSubst_one])

private theorem linearSubstAlgEquiv_mem_grade_iff (A : Matrix (Fin n) (Fin n) K)
    (hA : IsUnit A.det) ⦃p : ℤ⦄ ⦃a : MvPolynomial (Fin n) K⦄ :
    linearSubstAlgEquiv A hA a ∈ mvPolynomialIntegerGrade K n p ↔
      a ∈ mvPolynomialIntegerGrade K n p :=
  ⟨fun h ↦ by
    have h' := linearSubst_mem_grade A⁻¹ h
    change MvPolynomial.linearSubst A⁻¹ (MvPolynomial.linearSubst A a) ∈ _ at h'
    rwa [← MvPolynomial.linearSubst_mul_apply, Matrix.mul_nonsing_inv _ hA,
      MvPolynomial.linearSubst_one, AlgHom.id_apply] at h',
   fun h ↦ linearSubst_mem_grade A h⟩

/-- The image of a homogeneous ideal under `MvPolynomial.linearSubst A` is homogeneous. -/
theorem isHomogeneous_map_linearSubst (A : Matrix (Fin n) (Fin n) K)
    {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (mvPolynomialIntegerGrade K n)) :
    (Ideal.map (MvPolynomial.linearSubst A).toRingHom I).IsHomogeneous
      (mvPolynomialIntegerGrade K n) := by
  classical
  have hgen : Ideal.map (MvPolynomial.linearSubst A).toRingHom I =
      Ideal.span (MvPolynomial.linearSubst A ''
        {a ∈ I | ∃ p : ℤ, a ∈ mvPolynomialIntegerGrade K n p}) := by
    refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
    · rw [Ideal.map_le_iff_le_comap]; intro a ha
      rw [← DirectSum.sum_support_decompose (mvPolynomialIntegerGrade K n) a, Ideal.mem_comap,
        map_sum]
      exact Submodule.sum_mem _ fun p _ ↦ Ideal.subset_span
        ⟨_, ⟨hI p ha, p, (DirectSum.decompose _ a p).2⟩, rfl⟩
    · rintro _ ⟨a, ⟨ha, _⟩, rfl⟩; exact Ideal.mem_map_of_mem _ ha
  rw [hgen]
  refine Ideal.homogeneous_span (mvPolynomialIntegerGrade K n) _ ?_
  rintro _ ⟨_, ⟨_, p, hp⟩, rfl⟩
  exact ⟨p, linearSubst_mem_grade A hp⟩

private theorem castelnuovoMumfordReg_restrictScalarsObj_linearSubst
    (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A.det)
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) :
    castelnuovoMumfordReg
        (GradedModuleCat.restrictScalarsObj (linearSubstAlgEquiv A hA).toAlgHom
          (GradedModuleCat.map_mem_of_algEquiv (linearSubstAlgEquiv_mem_grade_iff A hA)) M) =
      castelnuovoMumfordReg M := by
  let eA := linearSubstAlgEquiv A hA
  have heA := linearSubstAlgEquiv_mem_grade_iff A hA
  let E := GradedModuleCat.restrictScalarsEquivalenceOfAlgEquiv.{u} eA heA
  let hf := GradedModuleCat.map_mem_of_algEquiv heA
  let R_fun := GradedModuleCat.restrictScalars.{u} eA.toAlgHom hf
  have hEfun : E.functor = R_fun :=
    GradedModuleCat.restrictScalarsEquivalenceOfAlgEquiv_functor eA heA
  let toRes : R_fun.obj (mvPolynomialKoszulResidueObj K n) → mvPolynomialKoszulResidueObj K n :=
    fun x ↦ x
  let ofRes : mvPolynomialKoszulResidueObj K n → R_fun.obj (mvPolynomialKoszulResidueObj K n) :=
    fun x ↦ x
  have hres : R_fun.obj (mvPolynomialKoszulResidueObj K n) ≅ mvPolynomialKoszulResidueObj K n := by
    refine GradedModuleCat.isoMk
      (M := R_fun.obj (mvPolynomialKoszulResidueObj K n))
      (N := mvPolynomialKoszulResidueObj K n)
      { toFun := toRes
        invFun := ofRes
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun a y ↦ by
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (toRes y)
          change Ideal.Quotient.mk (Ideal.span (Set.range (MvPolynomial.X : Fin n → _)))
              (MvPolynomial.linearSubst A a * b) =
            Ideal.Quotient.mk (Ideal.span (Set.range (MvPolynomial.X : Fin n → _))) (a * b)
          rw [Ideal.Quotient.eq]
          have hker : MvPolynomial.linearSubst A a - a ∈ MvPolynomial.idealOfVars (Fin n) K := by
            rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker, map_sub,
              constantCoeff_linearSubst, sub_self]
          simpa [sub_mul] using Ideal.mul_mem_right _ _ hker }
      (fun _ _ ↦ Iff.rfl)
  have : E.functor.Additive := E.functor.additive_of_preserves_binary_products
  have hExt (i : ℕ) (j : ℤ) :
      GradedExt.{u} (GradedModuleCat.shift (mvPolynomialIntegerGrade K n))
        M (mvPolynomialKoszulResidueObj K n) i j ≃+
      GradedExt.{u} (GradedModuleCat.shift (mvPolynomialIntegerGrade K n))
        (E.functor.obj M) (mvPolynomialKoszulResidueObj K n) i j := by
    let Y := ((GradedModuleCat.shift (mvPolynomialIntegerGrade K n)) ^ j).functor.obj
      (mvPolynomialKoszulResidueObj K n)
    have hYiso : E.functor.obj Y ≅ Y :=
      eqToIso (congrArg (fun F ↦ F.obj Y) hEfun) ≪≫
        R_fun.mapIso ((GradedModuleCat.shiftPowIso (mvPolynomialIntegerGrade K n) j).app _) ≪≫
        GradedModuleCat.isoMk (LinearEquiv.refl _ _) (fun _ _ ↦ Iff.rfl) ≪≫
        (GradedModuleCat.shiftFunctor (𝒜 := mvPolynomialIntegerGrade K n) j).mapIso hres ≪≫
        ((GradedModuleCat.shiftPowIso (mvPolynomialIntegerGrade K n) j).app _).symm
    exact (E.extAddEquiv M Y i).trans (extAddEquivOfIso (Iso.refl _) hYiso i)
  have hEM : GradedModuleCat.restrictScalarsObj eA.toAlgHom hf M = E.functor.obj M :=
    (GradedModuleCat.restrictScalars_obj eA.toAlgHom hf M).symm.trans
      (congrArg (fun F ↦ F.obj M) hEfun.symm)
  rw [hEM]
  refine eq_of_forall_ge_iff fun c ↦ ?_
  cases c with
  | top => simp
  | coe r =>
    simp only [castelnuovoMumfordReg_le_coe_iff, isCastelnuovoMumfordRegular_iff]
    exact forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦
      (hExt i j).toEquiv.subsingleton_congr.symm

/-- **Linear coordinate change invariance for quotients**: for any invertible matrix
`A : Matrix (Fin n) (Fin n) K` (`IsUnit A.det`) and homogeneous ideal `I`, the coordinate change
`I.map (MvPolynomial.linearSubst A).toRingHom` has the same quotient regularity as `I`. -/
theorem castelnuovoMumfordReg_quotientObj_linearSubstMap
    (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A.det)
    (I : Ideal (MvPolynomial (Fin n) K))
    (hI : I.IsHomogeneous (mvPolynomialIntegerGrade K n))
    (hIA : (I.map (MvPolynomial.linearSubst A).toRingHom).IsHomogeneous
      (mvPolynomialIntegerGrade K n)) :
    castelnuovoMumfordReg (Ideal.quotientObj (I.map (MvPolynomial.linearSubst A).toRingHom) hIA) =
      castelnuovoMumfordReg (Ideal.quotientObj I hI) := by
  let R := MvPolynomial (Fin n) K
  let I' := I.map (MvPolynomial.linearSubst A).toRingHom
  let eA := linearSubstAlgEquiv A hA
  have heA := linearSubstAlgEquiv_mem_grade_iff A hA
  let φ : R ⧸ I →+* R ⧸ I' := Ideal.Quotient.lift I
    ((Ideal.Quotient.mk I').comp (MvPolynomial.linearSubst A).toRingHom)
    (fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))
  have hker_ψ : I' ≤ RingHom.ker
      ((Ideal.Quotient.mk I).comp (MvPolynomial.linearSubst A⁻¹).toRingHom) :=
    Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        ← MvPolynomial.linearSubst_mul_apply, Matrix.mul_nonsing_inv _ hA,
        MvPolynomial.linearSubst_one, AlgHom.id_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  let ψ : R ⧸ I' →+* R ⧸ I := Ideal.Quotient.lift I'
    ((Ideal.Quotient.mk I).comp (MvPolynomial.linearSubst A⁻¹).toRingHom)
    (fun _ ha ↦ RingHom.mem_ker.mp (hker_ψ ha))
  have hleft : Function.LeftInverse ψ φ := fun q ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk I (MvPolynomial.linearSubst A⁻¹ (MvPolynomial.linearSubst A a)) =
      Ideal.Quotient.mk I a
    rw [← MvPolynomial.linearSubst_mul_apply, Matrix.mul_nonsing_inv _ hA,
      MvPolynomial.linearSubst_one, AlgHom.id_apply]
  have hright : Function.RightInverse ψ φ := fun q ↦ by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk I' (MvPolynomial.linearSubst A (MvPolynomial.linearSubst A⁻¹ b)) =
      Ideal.Quotient.mk I' b
    rw [← MvPolynomial.linearSubst_mul_apply, Matrix.nonsing_inv_mul _ hA,
      MvPolynomial.linearSubst_one, AlgHom.id_apply]
  let Q' := (GradedModuleCat.restrictScalars eA.toAlgHom
    (GradedModuleCat.map_mem_of_algEquiv heA)).obj (Ideal.quotientObj I' hIA)
  let toQ' : Ideal.quotientObj I' hIA → Q' := fun x ↦ x
  let ofQ' : Q' → Ideal.quotientObj I' hIA := fun x ↦ x
  let e : Ideal.quotientObj I hI ≅ Q' :=
    GradedModuleCat.isoMk (M := Ideal.quotientObj I hI) (N := Q')
      { toFun := fun q ↦ toQ' (φ q)
        invFun := fun q ↦ ψ (ofQ' q)
        left_inv := hleft
        right_inv := hright
        map_add' := fun x y ↦ φ.map_add x y
        map_smul' := fun a q ↦ by
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (q : R ⧸ I)
          have hmul : φ (a • Ideal.Quotient.mk I b) =
              MvPolynomial.linearSubst A a • φ (Ideal.Quotient.mk I b) := by
            change Ideal.Quotient.mk I' (MvPolynomial.linearSubst A (a * b)) =
              Ideal.Quotient.mk I' (MvPolynomial.linearSubst A a * MvPolynomial.linearSubst A b)
            rw [map_mul]
          exact hmul }
      fun p q ↦ by
        change q ∈ (Ideal.quotientObj I hI).grading.piece p ↔
          φ q ∈ (Ideal.quotientObj I' hIA).grading.piece p
        rw [Ideal.mem_quotientObj_piece_iff, Ideal.mem_quotientObj_piece_iff]
        refine ⟨fun ⟨a, ha, haq⟩ ↦ ⟨MvPolynomial.linearSubst A a, linearSubst_mem_grade A ha,
            haq ▸ rfl⟩,
          fun ⟨b, hb, hbq⟩ ↦ ⟨MvPolynomial.linearSubst A⁻¹ b, linearSubst_mem_grade A⁻¹ hb,
            hleft.injective (by
              rw [← hbq]
              change Ideal.Quotient.mk I'
                  (MvPolynomial.linearSubst A (MvPolynomial.linearSubst A⁻¹ b)) =
                Ideal.Quotient.mk I' b
              rw [← MvPolynomial.linearSubst_mul_apply, Matrix.nonsing_inv_mul _ hA,
                MvPolynomial.linearSubst_one, AlgHom.id_apply])⟩⟩
  rw [← castelnuovoMumfordReg_restrictScalarsObj_linearSubst A hA (Ideal.quotientObj I' hIA),
    ← GradedModuleCat.restrictScalars_obj]
  exact (castelnuovoMumfordReg_eq_of_iso e).symm

end LinearCoordChange

/-! ### 3. Quasi-Regular Linear Forms and Eisenbud's Regularity Reduction -/

section QuasiRegular

variable {K : Type u} [Field K] {n : ℕ}

/-- The kernel `ker (ℓ • -)` of scalar multiplication by a homogeneous degree-1 element `ℓ` is a
homogeneous submodule of `M`. -/
theorem isHomogeneous_ker_lsmul
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n))
    (ℓ : MvPolynomial (Fin n) K) (hℓ : ℓ ∈ mvPolynomialIntegerGrade K n 1) :
    DirectSum.SetLike.IsHomogeneous M.grading.piece
      (LinearMap.ker (LinearMap.lsmul (MvPolynomial (Fin n) K) M ℓ)) := by
  have hhom : LinearMap.IsHomogeneous
      ((LinearMap.lsmul (MvPolynomial (Fin n) K) M ℓ).restrictScalars K)
      M.grading.piece M.grading.piece 1 := LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
    simpa [add_comm] using SetLike.GradedSMul.smul_mem hℓ hx
  intro p x hx
  have hdec := hhom.map_decompose p x
  have h0 : ℓ • (DirectSum.decompose M.grading.piece x p : M) =
      (DirectSum.decompose M.grading.piece (ℓ • x) (p + 1) : M) := hdec
  have hx0 : ℓ • x = 0 := hx
  rw [hx0, DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero] at h0
  exact h0

/-- The image `range (ℓ • -)` of scalar multiplication by a homogeneous degree-1 element `ℓ` is a
homogeneous submodule of `M`. -/
theorem isHomogeneous_range_lsmul
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n))
    (ℓ : MvPolynomial (Fin n) K) (hℓ : ℓ ∈ mvPolynomialIntegerGrade K n 1) :
    DirectSum.SetLike.IsHomogeneous M.grading.piece
      (LinearMap.range (LinearMap.lsmul (MvPolynomial (Fin n) K) M ℓ)) := by
  rintro p _ ⟨y, rfl⟩
  have hhom : LinearMap.IsHomogeneous
      ((LinearMap.lsmul (MvPolynomial (Fin n) K) M ℓ).restrictScalars K)
      M.grading.piece M.grading.piece 1 := LinearMap.isHomogeneous_def.mpr fun _ _ hz ↦ by
    simpa [add_comm] using SetLike.GradedSMul.smul_mem hℓ hz
  have h := hhom.map_decompose (p - 1) y; rw [sub_add_cancel] at h
  exact ⟨DirectSum.decompose M.grading.piece y (p - 1), by simpa using h⟩

/-- The graded annihilator submodule `0 :_M ℓ = ker (ℓ • -)` of a homogeneous degree-1 element
`ℓ` on a graded `MvPolynomial (Fin n) K`-module `M`. -/
noncomputable def annElemObj
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n))
    (ℓ : MvPolynomial (Fin n) K) (hℓ : ℓ ∈ mvPolynomialIntegerGrade K n 1) :
    GradedModuleCat.{u} (mvPolynomialIntegerGrade K n) where
  carrier := LinearMap.ker (LinearMap.lsmul (MvPolynomial (Fin n) K) M ℓ)
  grading := M.grading.submodule _ (isHomogeneous_ker_lsmul M ℓ hℓ)
  gradedSMul := ⟨fun {_ _} _ _ ha hx ↦ (InternalGrading.mem_submodule_piece ..).mpr
    (SetLike.GradedSMul.smul_mem ha ((InternalGrading.mem_submodule_piece ..).mp hx))⟩

/-- Defining equation for `annElemObj`. -/
theorem annElemObj_def
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n))
    (ℓ : MvPolynomial (Fin n) K) (hℓ : ℓ ∈ mvPolynomialIntegerGrade K n 1) :
    annElemObj M ℓ hℓ =
      { carrier := LinearMap.ker (LinearMap.lsmul (MvPolynomial (Fin n) K) M ℓ)
        grading := M.grading.submodule _ (isHomogeneous_ker_lsmul M ℓ hℓ)
        gradedSMul := ⟨fun {_ _} _ _ ha hx ↦ (InternalGrading.mem_submodule_piece ..).mpr
          (SetLike.GradedSMul.smul_mem ha ((InternalGrading.mem_submodule_piece ..).mp hx))⟩ } :=
  rfl

/-- An element of `annElemObj M ℓ hℓ` lies in internal degree `p` iff its underlying element of
`M` lies in `M.grading.piece p`. -/
@[simp, grind =]
theorem mem_annElemObj_piece_iff
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n))
    (ℓ : MvPolynomial (Fin n) K) (hℓ : ℓ ∈ mvPolynomialIntegerGrade K n 1)
    {p : ℤ} {x : annElemObj M ℓ hℓ} :
    x ∈ (annElemObj M ℓ hℓ).grading.piece p ↔ (x.1 : M) ∈ M.grading.piece p :=
  InternalGrading.mem_submodule_piece ..

/-- `ℓ` acts as `0` on `annElemObj M ℓ hℓ`. -/
@[simp, grind =]
theorem smul_annElemObj
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n))
    (ℓ : MvPolynomial (Fin n) K) (hℓ : ℓ ∈ mvPolynomialIntegerGrade K n 1)
    (x : annElemObj M ℓ hℓ) :
    ℓ • x = 0 :=
  Subtype.ext x.2

/-- The graded quotient `M ⧸ ℓM` of a graded `MvPolynomial (Fin n) K`-module `M` by a homogeneous
degree-1 element `ℓ`. -/
noncomputable def quotByElemObj
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n))
    (ℓ : MvPolynomial (Fin n) K) (hℓ : ℓ ∈ mvPolynomialIntegerGrade K n 1) :
    GradedModuleCat.{u} (mvPolynomialIntegerGrade K n) where
  carrier := M ⧸ LinearMap.range (LinearMap.lsmul (MvPolynomial (Fin n) K) M ℓ)
  grading := M.grading.quotient _ (isHomogeneous_range_lsmul M ℓ hℓ)
  gradedSMul := ⟨fun {_ _} a y ha hy ↦ by
    rw [InternalGrading.mem_quotient_piece_iff] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨a • x, SetLike.GradedSMul.smul_mem ha hx, rfl⟩⟩

/-- Defining equation for `quotByElemObj`. -/
theorem quotByElemObj_def
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n))
    (ℓ : MvPolynomial (Fin n) K) (hℓ : ℓ ∈ mvPolynomialIntegerGrade K n 1) :
    quotByElemObj M ℓ hℓ =
      { carrier := M ⧸ LinearMap.range (LinearMap.lsmul (MvPolynomial (Fin n) K) M ℓ)
        grading := M.grading.quotient _ (isHomogeneous_range_lsmul M ℓ hℓ)
        gradedSMul := ⟨fun {_ _} a y ha hy ↦ by
          rw [InternalGrading.mem_quotient_piece_iff] at hy ⊢
          obtain ⟨x, hx, rfl⟩ := hy
          exact ⟨a • x, SetLike.GradedSMul.smul_mem ha hx, rfl⟩⟩ } :=
  rfl

/-- A class in `quotByElemObj M ℓ hℓ` lies in internal degree `p` iff it has a representative in
`M.grading.piece p`. -/
@[simp, grind =]
theorem mem_quotByElemObj_piece_iff
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n))
    (ℓ : MvPolynomial (Fin n) K) (hℓ : ℓ ∈ mvPolynomialIntegerGrade K n 1)
    {p : ℤ} {y : quotByElemObj M ℓ hℓ} :
    y ∈ (quotByElemObj M ℓ hℓ).grading.piece p ↔
      ∃ x ∈ M.grading.piece p,
        (Submodule.mkQ (LinearMap.range (LinearMap.lsmul (MvPolynomial (Fin n) K) M ℓ)) x :
          quotByElemObj M ℓ hℓ) = y :=
  InternalGrading.mem_quotient_piece_iff ..

/-- `ℓ` acts as `0` on `quotByElemObj M ℓ hℓ`. -/
@[simp, grind =]
theorem smul_quotByElemObj
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n))
    (ℓ : MvPolynomial (Fin n) K) (hℓ : ℓ ∈ mvPolynomialIntegerGrade K n 1)
    (y : quotByElemObj M ℓ hℓ) :
    ℓ • y = 0 := by
  obtain ⟨x, rfl⟩ :=
    Submodule.mkQ_surjective (LinearMap.range (LinearMap.lsmul (MvPolynomial (Fin n) K) M ℓ)) y
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩

private noncomputable def imElemObj
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n))
    (ℓ : MvPolynomial (Fin n) K) (hℓ : ℓ ∈ mvPolynomialIntegerGrade K n 1) :
    GradedModuleCat.{u} (mvPolynomialIntegerGrade K n) where
  carrier := LinearMap.range (LinearMap.lsmul (MvPolynomial (Fin n) K) M ℓ)
  grading := M.grading.submodule _ (isHomogeneous_range_lsmul M ℓ hℓ)
  gradedSMul := ⟨fun {_ _} _ _ ha hx ↦ (InternalGrading.mem_submodule_piece ..).mpr
    (SetLike.GradedSMul.smul_mem ha ((InternalGrading.mem_submodule_piece ..).mp hx))⟩

/-- A homogeneous degree-1 element `ℓ` of `MvPolynomial (Fin n) K` is **quasi-regular** for a
graded module `M` if its annihilator `0 :_M ℓ` (`annElemObj M ℓ hℓ`) is finite-dimensional over
`K` (equivalently, of finite length). -/
def IsQuasiRegularElem
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n))
    (ℓ : MvPolynomial (Fin n) K) (hℓ : ℓ ∈ mvPolynomialIntegerGrade K n 1) : Prop :=
  Module.Finite K (annElemObj M ℓ hℓ)

/-- Defining equation for `IsQuasiRegularElem`. -/
theorem isQuasiRegularElem_def
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n))
    (ℓ : MvPolynomial (Fin n) K) (hℓ : ℓ ∈ mvPolynomialIntegerGrade K n 1) :
    IsQuasiRegularElem M ℓ hℓ = Module.Finite K (annElemObj M ℓ hℓ) := rfl

/-- Characterization of `IsQuasiRegularElem` via `K`-finite-dimensionality of `annElemObj`. -/
@[simp, grind =]
theorem isQuasiRegularElem_iff
    {M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)}
    {ℓ : MvPolynomial (Fin n) K} {hℓ : ℓ ∈ mvPolynomialIntegerGrade K n 1} :
    IsQuasiRegularElem M ℓ hℓ ↔ Module.Finite K (annElemObj M ℓ hℓ) := Iff.rfl

private theorem finite_piece_of_finite
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n))
    [Module.Finite (MvPolynomial (Fin n) K) M] (p : ℤ) :
    Module.Finite K (M.grading.piece p) := by
  classical
  obtain ⟨I, hIfin, d, f, hf⟩ := GradedModuleCat.exists_finite_free_surjection M
  let : Fintype I := Fintype.ofFinite I
  let F := GradedModuleCat.free (mvPolynomialIntegerGrade K n) d
  have hpiece_free : Module.Finite K (F.grading.piece p) := by
    let e : F.grading.piece p ≃ₗ[K] ∀ i : I, mvPolynomialIntegerGrade K n (p - d i) :=
      { toFun := fun x i ↦ ⟨x.1 i, (GradedModuleCat.mem_free_piece_iff _ _ p x.1).mp x.2 i⟩
        invFun := fun g ↦
          ⟨∑ i : I, DirectSum.of (fun _ : I ↦ MvPolynomial (Fin n) K) i (g i).1,
            (GradedModuleCat.mem_free_piece_iff _ _ p _).mpr fun i ↦ by
              have hsum : (∑ j : I, DirectSum.of (fun _ : I ↦ MvPolynomial (Fin n) K) j (g j).1) i =
                  (g i).1 := by
                rw [DirectSum.sum_apply, Finset.sum_eq_single i
                  (fun j _ hji ↦ DirectSum.of_eq_of_ne (β := fun _ : I ↦ _) j i _ (Ne.symm hji))
                  (fun hi ↦ absurd (Finset.mem_univ i) hi)]
                simp
              rw [hsum]; exact (g i).2⟩
        left_inv := fun x ↦ Subtype.ext (DFinsupp.ext fun i ↦ by
          rw [DirectSum.sum_apply, Finset.sum_eq_single i
            (fun j _ hji ↦ DirectSum.of_eq_of_ne (β := fun _ : I ↦ _) j i _ (Ne.symm hji))
            (fun hi ↦ absurd (Finset.mem_univ i) hi)]
          simp)
        right_inv := fun g ↦ funext fun i ↦ Subtype.ext (by
          change (∑ j : I, DirectSum.of (fun _ : I ↦ MvPolynomial (Fin n) K) j (g j).1) i = (g i).1
          rw [DirectSum.sum_apply, Finset.sum_eq_single i
            (fun j _ hji ↦ DirectSum.of_eq_of_ne (β := fun _ : I ↦ _) j i _ (Ne.symm hji))
            (fun hi ↦ absurd (Finset.mem_univ i) hi)]
          simp)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hfin_i (i : I) : Module.Finite K (mvPolynomialIntegerGrade K n (p - d i)) := by
      rcases lt_or_ge (p - d i) 0 with hlt | hge
      · rw [mvPolynomialIntegerGrade_of_neg K n hlt]; infer_instance
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hge
        rw [hm, mvPolynomialIntegerGrade_natCast]
        exact Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin n) K m)
    exact Module.Finite.equiv e.symm
  let fp : F.grading.piece p →ₗ[K] M.grading.piece p :=
    (f.hom.restrictScalars K).restrict fun _ hx ↦ GradedModuleCat.map_mem f hx
  have hfp_surj : Function.Surjective fp := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, hx⟩ := hf y
    let x' := DirectSum.decompose F.grading.piece x p
    refine ⟨⟨x'.1, x'.2⟩, Subtype.ext ?_⟩
    have hdec := f.isHomogeneous.map_decompose p x
    rw [add_zero, hx, DirectSum.decompose_of_mem_same M.grading.piece hy] at hdec
    exact hdec
  exact Module.Finite.of_surjective fp hfp_surj

/-- For a finitely generated graded `MvPolynomial (Fin n) K`-module `M`, a degree-1 form `ℓ` is
quasi-regular iff its annihilator `0 :_M ℓ` has only finitely many nonzero graded pieces. -/
theorem isQuasiRegularElem_iff_finite_piece_ne_bot
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n))
    [Module.Finite (MvPolynomial (Fin n) K) M]
    (ℓ : MvPolynomial (Fin n) K) (hℓ : ℓ ∈ mvPolynomialIntegerGrade K n 1) :
    IsQuasiRegularElem M ℓ hℓ ↔
      {p : ℤ | (annElemObj M ℓ hℓ).grading.piece p ≠ ⊥}.Finite := by
  classical
  let K₀ := annElemObj M ℓ hℓ
  refine ⟨fun hfin ↦ ?_, fun hfin ↦ ?_⟩
  · have : Module.Finite K K₀ := hfin
    exact K₀.grading.finite_piece_ne_bot
  let S := hfin.toFinset
  have hpiece_fin (p : S) : Module.Finite K (K₀.grading.piece p.1) := by
    have : Module.Finite K (M.grading.piece p.1) := finite_piece_of_finite M p.1
    refine Module.Finite.of_injective
      ({ toFun := fun x ↦ ⟨x.1.1, (mem_annElemObj_piece_iff M ℓ hℓ).mp x.2⟩
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : K₀.grading.piece p.1 →ₗ[K] M.grading.piece p.1)
      fun x₁ x₂ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : M.grading.piece p.1 ↦ z.1) h))
  let ψ : (∀ p : S, K₀.grading.piece p.1) →ₗ[K] K₀ :=
    { toFun := fun g ↦ ∑ p : S, (g p : K₀)
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c g ↦ by simp [Finset.smul_sum] }
  have hψ_surj : Function.Surjective ψ := fun x ↦ by
    refine ⟨fun p ↦ DirectSum.decompose K₀.grading.piece x p.1, ?_⟩
    change ∑ p : S, (DirectSum.decompose K₀.grading.piece x p.1 : K₀) = x
    rw [Finset.sum_coe_sort S (fun q ↦ (DirectSum.decompose K₀.grading.piece x q : K₀))]
    conv_rhs => rw [← DirectSum.sum_support_decompose K₀.grading.piece x]
    symm
    refine Finset.sum_subset (fun q hq ↦ hfin.mem_toFinset.mpr fun hbot ↦ ?_)
      (fun q _ hq ↦ by rw [DFinsupp.notMem_support_iff.mp hq]; rfl)
    apply DFinsupp.mem_support_iff.mp hq
    apply Subtype.ext
    exact (Submodule.eq_bot_iff _).mp hbot _ (DirectSum.decompose K₀.grading.piece x q).2
  exact Module.Finite.of_surjective ψ hψ_surj

/-- **Eisenbud's regularity reduction theorem**: for a finitely generated graded
`MvPolynomial (Fin n) K`-module `M` and a quasi-regular degree-1 linear form `ℓ` on `M`,
`reg M = max (reg (M ⧸ ℓM)) (reg (0 :_M ℓ))`. -/
theorem castelnuovoMumfordReg_eq_max_quot_ann_of_isQuasiRegularElem
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n))
    [Module.Finite (MvPolynomial (Fin n) K) M]
    (ℓ : MvPolynomial (Fin n) K) (hℓ : ℓ ∈ mvPolynomialIntegerGrade K n 1)
    (hqr : IsQuasiRegularElem M ℓ hℓ) :
    castelnuovoMumfordReg M =
      max (castelnuovoMumfordReg (quotByElemObj M ℓ hℓ))
        (castelnuovoMumfordReg (annElemObj M ℓ hℓ)) := by
  classical
  let R := MvPolynomial (Fin n) K
  let K₀ := annElemObj M ℓ hℓ
  let N := imElemObj M ℓ hℓ
  let Q := quotByElemObj M ℓ hℓ
  let incK : K₀.shiftObj 1 ⟶ M.shiftObj 1 :=
    GradedModuleCat.ofHom (M := K₀.shiftObj 1) (N := M.shiftObj 1)
      { toFun := fun (x : K₀.shiftObj 1) ↦ ((x : K₀).1 : M.shiftObj 1)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
        rw [add_zero]
        have hx' : (x : K₀) ∈ K₀.grading.piece (p - 1) :=
          (GradedModuleCat.mem_shiftObj_piece_iff ..).mp hx
        change (x : K₀).1 ∈ (M.shiftObj 1).grading.piece p
        rw [GradedModuleCat.mem_shiftObj_piece_iff]
        exact (mem_annElemObj_piece_iff M ℓ hℓ).mp hx')
  let mulN : M.shiftObj 1 ⟶ N :=
    GradedModuleCat.ofHom (M := M.shiftObj 1) (N := N)
      { toFun := fun (x : M.shiftObj 1) ↦
          (⟨ℓ • (x : M), ⟨(x : M), rfl⟩⟩ : N)
        map_add' := fun x y ↦ Subtype.ext (smul_add ℓ (x : M) (y : M))
        map_smul' := fun a x ↦ Subtype.ext (by
          change ℓ • (a • (x : M)) = a • (ℓ • (x : M))
          rw [smul_comm]) }
      (LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
        rw [add_zero]
        have hx' : (x : M) ∈ M.grading.piece (p - 1) :=
          (GradedModuleCat.mem_shiftObj_piece_iff ..).mp hx
        have hsmul : ℓ • (x : M) ∈ M.grading.piece p := by
          simpa [add_sub_cancel] using SetLike.GradedSMul.smul_mem hℓ hx'
        exact (InternalGrading.mem_submodule_piece ..).mpr hsmul)
  let S₁ : ShortComplex (GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) :=
    ShortComplex.mk incK mulN (GradedModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext x.2))
  have hS₁ : S₁.ShortExact :=
    { exact := GradedModuleCat.exact_iff.mpr fun x ↦ by
        constructor
        · intro hx
          have hx0 : ℓ • (x : M) = 0 := congrArg Subtype.val hx
          exact ⟨(⟨(x : M), hx0⟩ : K₀), rfl⟩
        · rintro ⟨y, hy⟩
          have h1 : mulN.hom x = mulN.hom (incK.hom y) := congrArg mulN.hom hy.symm
          exact h1.trans (Subtype.ext y.2)
      mono_f := (GradedModuleCat.mono_iff_injective _).mpr Subtype.val_injective
      epi_g := (GradedModuleCat.epi_iff_surjective _).mpr fun y ↦ by
        rcases y with ⟨_, ⟨x, rfl⟩⟩
        exact ⟨x, rfl⟩ }
  let incN : N ⟶ M :=
    GradedModuleCat.ofHom (M := N) (N := M)
      (LinearMap.range (LinearMap.lsmul R M ℓ)).subtype
      (LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
        rw [add_zero]
        exact (InternalGrading.mem_submodule_piece ..).mp hx)
  let mkQ : M ⟶ Q :=
    GradedModuleCat.ofHom (M := M) (N := Q)
      { toFun := fun x ↦ Submodule.mkQ (LinearMap.range (LinearMap.lsmul R M ℓ)) x
        map_add' := fun x y ↦ (Submodule.mkQ _).map_add x y
        map_smul' := fun a x ↦ (Submodule.mkQ _).map_smul a x }
      (LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
        rw [add_zero]
        exact (mem_quotByElemObj_piece_iff M ℓ hℓ).mpr ⟨x, hx, rfl⟩)
  let S₂ : ShortComplex (GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) :=
    ShortComplex.mk incN mkQ (GradedModuleCat.hom_ext (LinearMap.ext fun x ↦
      (Submodule.Quotient.mk_eq_zero _).mpr x.2))
  have hS₂ : S₂.ShortExact :=
    { exact := GradedModuleCat.exact_iff.mpr (LinearMap.exact_subtype_mkQ _)
      mono_f := (GradedModuleCat.mono_iff_injective _).mpr Subtype.val_injective
      epi_g := (GradedModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _) }
  have hadd_cancel (x : WithTop (WithBot ℤ)) (d : ℤ) :
      x + ((d : WithBot ℤ) : WithTop (WithBot ℤ)) +
        (((-d : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) = x := by
    cases x with
    | top => rfl
    | coe r =>
      cases r with
      | bot => rfl
      | coe z =>
        change ((((z + d + -d : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ))) = _
        congr 2; omega
  have hadd_mono {x y : WithTop (WithBot ℤ)} (h : x ≤ y) (d : ℤ) :
      x + ((d : WithBot ℤ) : WithTop (WithBot ℤ)) ≤
        y + ((d : WithBot ℤ) : WithTop (WithBot ℤ)) := by
    cases x with
    | top => rw [top_le_iff.mp h]
    | coe rx =>
      cases y with
      | top => exact le_top
      | coe ry =>
        cases rx with
        | bot => exact WithTop.coe_le_coe.mpr bot_le
        | coe zx =>
          cases ry with
          | bot => exact absurd (WithTop.coe_le_coe.mp h) (not_le_of_gt (WithBot.bot_lt_coe zx))
          | coe zy =>
            exact WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mpr
              (Int.add_le_add_right (WithBot.coe_le_coe.mp (WithTop.coe_le_coe.mp h)) d))
  have hadd_le_self_of_neg (x : WithTop (WithBot ℤ)) :
      x + (((-1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤ x := by
    cases x with
    | top => exact le_top
    | coe r =>
      cases r with
      | bot => exact le_rfl
      | coe z =>
        exact WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mpr (by change z + (-1) ≤ z; omega))
  -- Step 1: `reg K₀ ≤ reg M` via `not_subsingleton_gradedExt_top_of_finite` and Hilbert Syzygy.
  have hK₀_le_M : castelnuovoMumfordReg K₀ ≤ castelnuovoMumfordReg M := by
    have : Module.Finite K K₀ := hqr
    rw [castelnuovoMumfordReg_eq_maxDeg_of_finite K₀]
    by_cases hne : K₀.grading.finite_piece_ne_bot.toFinset.Nonempty
    · obtain ⟨d₀, hd₀_mem, hd₀_max⟩ :=
        Finset.exists_mem_eq_sup _ hne (fun p : ℤ ↦ (p : WithBot ℤ))
      rw [hd₀_max]
      have htop (q : ℤ) (hq : q > d₀) : K₀.grading.piece q = ⊥ := by_contra fun hqne ↦
        not_lt_of_ge (WithBot.coe_le_coe.mp (hd₀_max ▸ Finset.le_sup
          (f := fun p : ℤ ↦ (p : WithBot ℤ))
          (K₀.grading.finite_piece_ne_bot.mem_toFinset.mpr hqne))) hq
      have hnsK : ¬ Subsingleton (GradedExt.{u}
          (GradedModuleCat.shift (mvPolynomialIntegerGrade K n))
          K₀ (mvPolynomialKoszulResidueObj K n) n (d₀ + n)) :=
        not_subsingleton_gradedExt_top_of_finite K₀
          (K₀.grading.finite_piece_ne_bot.mem_toFinset.mp hd₀_mem) htop
      let MK : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n) :=
        { carrier := M ⧸ LinearMap.ker (LinearMap.lsmul R M ℓ)
          grading := M.grading.quotient _ (isHomogeneous_ker_lsmul M ℓ hℓ)
          gradedSMul := ⟨fun {_ _} a y ha hy ↦ by
            rw [InternalGrading.mem_quotient_piece_iff] at hy ⊢
            obtain ⟨x, hx, rfl⟩ := hy
            exact ⟨a • x, SetLike.GradedSMul.smul_mem ha hx, rfl⟩⟩ }
      have : Module.Finite R MK :=
        Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
      obtain ⟨b, hb⟩ := exists_boundedBelow_of_finite MK
      have hsubMK : Subsingleton (GradedExt.{u}
          (GradedModuleCat.shift (mvPolynomialIntegerGrade K n))
          MK (mvPolynomialKoszulResidueObj K n) (n + 1) (d₀ + n)) :=
        subsingleton_gradedExt_of_gt MK b hb (n + 1) (Nat.lt_succ_self n) (d₀ + n)
      let S₃ : ShortComplex (GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) :=
        ShortComplex.mk
          (GradedModuleCat.ofHom (M := K₀) (N := M)
            (LinearMap.ker (LinearMap.lsmul R M ℓ)).subtype
            (LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
              rw [add_zero]; exact (mem_annElemObj_piece_iff M ℓ hℓ).mp hx))
          (GradedModuleCat.ofHom (M := M) (N := MK)
            (Submodule.mkQ (LinearMap.ker (LinearMap.lsmul R M ℓ)))
            (LinearMap.isHomogeneous_def.mpr fun _ x hx ↦ by
              rw [add_zero, InternalGrading.mem_quotient_piece_iff]; exact ⟨x, hx, rfl⟩))
          (GradedModuleCat.hom_ext (LinearMap.ext fun x ↦
            (Submodule.Quotient.mk_eq_zero _).mpr x.2))
      have hS₃ : S₃.ShortExact :=
        { exact := GradedModuleCat.exact_iff.mpr (LinearMap.exact_subtype_mkQ _)
          mono_f := (GradedModuleCat.mono_iff_injective _).mpr Subtype.val_injective
          epi_g := (GradedModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _) }
      let Y := ((GradedModuleCat.shift (mvPolynomialIntegerGrade K n)) ^ (d₀ + n)).functor.obj
        (mvPolynomialKoszulResidueObj K n)
      have hnsM : ¬ Subsingleton (GradedExt.{u}
          (GradedModuleCat.shift (mvPolynomialIntegerGrade K n))
          M (mvPolynomialKoszulResidueObj K n) n (d₀ + n)) := fun hsubM ↦ hnsK <|
        subsingleton_of_forall_eq 0 fun x₁ ↦ by
          obtain ⟨x₂, rfl⟩ := Ext.contravariant_sequence_exact₁ hS₃ Y x₁
            (add_comm 1 n) (hsubMK.elim _ 0)
          rw [hsubM.elim x₂ 0, Ext.comp_zero]
      simpa [add_sub_cancel_right] using le_castelnuovoMumfordReg_of_not_subsingleton hnsM
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]; exact bot_le
  -- Step 2: `reg Q ≤ max (reg K₀) (reg M) = reg M`.
  have hQ_le_M : castelnuovoMumfordReg Q ≤ castelnuovoMumfordReg M := by
    have hN : castelnuovoMumfordReg N ≤
        max (castelnuovoMumfordReg K₀)
          (castelnuovoMumfordReg M + (((1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ))) := by
      have h := castelnuovoMumfordReg_le_max_of_shortExact₃ hS₁
      dsimp [S₁] at h
      rwa [castelnuovoMumfordReg_shiftObj, castelnuovoMumfordReg_shiftObj, hadd_cancel] at h
    have hQ := castelnuovoMumfordReg_le_max_of_shortExact₃ hS₂
    dsimp [S₂] at hQ
    have hN_dec : castelnuovoMumfordReg N + (((-1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤
        max (castelnuovoMumfordReg K₀ + (((-1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)))
          (castelnuovoMumfordReg M) := by
      rcases le_total (castelnuovoMumfordReg K₀)
          (castelnuovoMumfordReg M + (((1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ))) with hle | hle
      · rw [max_eq_right hle] at hN
        exact (hadd_mono hN (-1)).trans (by rw [hadd_cancel]; exact le_max_right _ _)
      · rw [max_eq_left hle] at hN
        exact (hadd_mono hN (-1)).trans (le_max_left _ _)
    exact hQ.trans (max_le (hN_dec.trans (max_le ((hadd_le_self_of_neg _).trans hK₀_le_M) le_rfl))
      le_rfl)
  -- Step 3: `reg M ≤ max (reg Q) (reg K₀)` using `reg M ≠ ⊤`.
  have hM_le :
      castelnuovoMumfordReg M ≤ max (castelnuovoMumfordReg Q) (castelnuovoMumfordReg K₀) := by
    have hN : castelnuovoMumfordReg N ≤
        max (castelnuovoMumfordReg M)
          (castelnuovoMumfordReg Q + (((1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ))) :=
      castelnuovoMumfordReg_le_max_of_shortExact₁ hS₂
    have hM1 : castelnuovoMumfordReg M + (((1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤
        max (castelnuovoMumfordReg K₀ + (((1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)))
          (castelnuovoMumfordReg N) := by
      have h := castelnuovoMumfordReg_le_max_of_shortExact₂ hS₁
      dsimp [S₁] at h
      rwa [castelnuovoMumfordReg_shiftObj, castelnuovoMumfordReg_shiftObj] at h
    have hcomb := hM1.trans (max_le (le_max_left _ _)
      (hN.trans (max_le (le_max_right _ _ |>.trans (le_max_right _ _))
        (le_max_left _ _ |>.trans (le_max_right _ _)))))
    have hne_top : castelnuovoMumfordReg M ≠ ⊤ := castelnuovoMumfordReg_ne_top_of_finite M
    cases hMval : castelnuovoMumfordReg M with
    | top => exact absurd hMval hne_top
    | coe rM =>
      cases rM with
      | bot => exact bot_le
      | coe zM =>
        rw [hMval] at hcomb
        have hnot : ¬ ((((zM : WithBot ℤ) : WithTop (WithBot ℤ)) +
            (((1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ))) ≤
            (((zM : WithBot ℤ) : WithTop (WithBot ℤ)))) := by
          intro hle
          have : zM + 1 ≤ zM := WithBot.coe_le_coe.mp (WithTop.coe_le_coe.mp hle)
          omega
        rcases le_max_iff.mp hcomb with h1 | h2
        · have h1' := hadd_mono h1 (-1)
          rw [hadd_cancel, hadd_cancel] at h1'
          exact h1'.trans (le_max_right _ _)
        · rcases le_max_iff.mp h2 with h2a | h2b
          · have h2a' := hadd_mono h2a (-1)
            rw [hadd_cancel, hadd_cancel] at h2a'
            exact h2a'.trans (le_max_left _ _)
          · exact absurd h2b hnot
  exact le_antisymm hM_le (max_le hQ_le_M hK₀_le_M)

end QuasiRegular

end TauCeti

namespace Ideal

open TauCeti CategoryTheory

universe u

attribute [local instance] mvPolynomialIntegerGradedAlgebra

/-! ### 4. Linear Coordinate Change Invariance for Homogeneous Ideals -/

section LinearCoordChangeIdeal

variable {K : Type u} [Field K] {n : ℕ}

/-- **Linear coordinate change invariance for ideals**: for any invertible matrix
`A : Matrix (Fin n) (Fin n) K` (`IsUnit A.det`) and homogeneous ideal `I`, the coordinate change
`I.map (MvPolynomial.linearSubst A).toRingHom` has the same Castelnuovo–Mumford regularity as `I`.
-/
theorem castelnuovoMumfordReg_linearSubstMap
    (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A.det)
    (I : Ideal (MvPolynomial (Fin n) K))
    (hI : I.IsHomogeneous (mvPolynomialIntegerGrade K n))
    (hIA : (I.map (MvPolynomial.linearSubst A).toRingHom).IsHomogeneous
      (mvPolynomialIntegerGrade K n)) :
    Ideal.castelnuovoMumfordReg (I.map (MvPolynomial.linearSubst A).toRingHom) hIA =
      Ideal.castelnuovoMumfordReg I hI := by
  let I' := I.map (MvPolynomial.linearSubst A).toRingHom
  have hbot_iff : I' = ⊥ ↔ I = ⊥ := by
    refine ⟨fun h ↦ (Submodule.eq_bot_iff I).mpr fun a ha ↦ ?_,
      fun h ↦ by simp [I', h]⟩
    have hm : MvPolynomial.linearSubst A a ∈ I' := Ideal.mem_map_of_mem _ ha
    rw [h] at hm
    have h0 : MvPolynomial.linearSubst A a = 0 := hm
    have := congrArg (MvPolynomial.linearSubst A⁻¹) h0
    rw [← MvPolynomial.linearSubst_mul_apply, Matrix.mul_nonsing_inv _ hA,
      MvPolynomial.linearSubst_one, AlgHom.id_apply, map_zero] at this
    exact this
  have htop_iff : I' = ⊤ ↔ I = ⊤ := by
    rw [Ideal.eq_top_iff_one, Ideal.eq_top_iff_one]
    refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
    · have hinv : ∀ b ∈ I', MvPolynomial.linearSubst A⁻¹ b ∈ I := fun b hb ↦
        Submodule.span_induction (p := fun b _ ↦ MvPolynomial.linearSubst A⁻¹ b ∈ I)
          (by rintro _ ⟨a, ha, rfl⟩
              change MvPolynomial.linearSubst A⁻¹ (MvPolynomial.linearSubst A a) ∈ I
              rwa [← MvPolynomial.linearSubst_mul_apply, Matrix.mul_nonsing_inv _ hA,
                MvPolynomial.linearSubst_one, AlgHom.id_apply])
          (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact I.add_mem hx hy)
          (fun c x _ hx ↦ by
            rw [smul_eq_mul, map_mul]; exact I.mul_mem_left _ hx) hb
      simpa using hinv 1 h1
    · simpa [I'] using Ideal.mem_map_of_mem (MvPolynomial.linearSubst A).toRingHom h1
  by_cases hIbot : I = ⊥
  · have hI'bot : I' = ⊥ := hbot_iff.mpr hIbot
    have hreg_bot {L : Ideal (MvPolynomial (Fin n) K)}
        (hL : L.IsHomogeneous (mvPolynomialIntegerGrade K n)) (hLb : L = ⊥) :
        Ideal.castelnuovoMumfordReg L hL = ⊥ := by
      have hbot : (⊥ : Ideal (MvPolynomial (Fin n) K)).IsHomogeneous
          (mvPolynomialIntegerGrade K n) := by
        intro p a ha
        rw [Ideal.mem_bot.mp ha, DirectSum.decompose_zero, DirectSum.zero_apply,
          ZeroMemClass.coe_zero]
        exact Submodule.zero_mem _
      let e : GradedModuleCat.ofIdeal (mvPolynomialIntegerGrade K n) L hL ≅
          GradedModuleCat.ofIdeal (mvPolynomialIntegerGrade K n) ⊥ hbot :=
        GradedModuleCat.isoMk
          { toFun := fun x ↦ ⟨x.1, by rw [← hLb]; exact x.2⟩
            invFun := fun x ↦ ⟨x.1, by rw [hLb]; exact x.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
          fun _ _ ↦ by
            rw [GradedModuleCat.mem_ofIdeal_piece_iff, GradedModuleCat.mem_ofIdeal_piece_iff]; rfl
      rw [Ideal.castelnuovoMumfordReg_def, castelnuovoMumfordReg_eq_of_iso e,
        ← Ideal.castelnuovoMumfordReg_def, Ideal.castelnuovoMumfordReg_bot]
    exact (hreg_bot hIA hI'bot).trans (hreg_bot hI hIbot).symm
  · by_cases hItop : I = ⊤
    · have hI'top : I' = ⊤ := htop_iff.mpr hItop
      have hreg_top {L : Ideal (MvPolynomial (Fin n) K)}
          (hL : L.IsHomogeneous (mvPolynomialIntegerGrade K n)) (hLt : L = ⊤) :
          Ideal.castelnuovoMumfordReg L hL = (((0 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
        have htop : (⊤ : Ideal (MvPolynomial (Fin n) K)).IsHomogeneous
            (mvPolynomialIntegerGrade K n) := fun _ _ ↦ by simp
        let e : GradedModuleCat.ofIdeal (mvPolynomialIntegerGrade K n) L hL ≅
            GradedModuleCat.ofIdeal (mvPolynomialIntegerGrade K n) ⊤ htop :=
          GradedModuleCat.isoMk (LinearEquiv.ofEq L ⊤ hLt) fun _ _ ↦ by
            rw [GradedModuleCat.mem_ofIdeal_piece_iff, GradedModuleCat.mem_ofIdeal_piece_iff]; rfl
        rw [Ideal.castelnuovoMumfordReg_def, castelnuovoMumfordReg_eq_of_iso e,
          ← Ideal.castelnuovoMumfordReg_def, Ideal.castelnuovoMumfordReg_top]
      exact (hreg_top hIA hI'top).trans (hreg_top hI hItop).symm
    · rw [Ideal.castelnuovoMumfordReg_eq_quotient_add_one I' hIA (mt hbot_iff.mp hIbot)
          (mt htop_iff.mp hItop),
        Ideal.castelnuovoMumfordReg_eq_quotient_add_one I hI hIbot hItop,
        castelnuovoMumfordReg_quotientObj_linearSubstMap A hA I hI hIA]

end LinearCoordChangeIdeal

end Ideal

/-! ### 5. Nontrivial Witnesses over `MvPolynomial (Fin 2) ℚ` -/

namespace TauCeti

section Witnesses

attribute [local instance] mvPolynomialIntegerGradedAlgebra

/-- Positive regularity witness: the residue field `mvPolynomialKoszulResidueObj ℚ 2` is
`0`-regular. -/
theorem witness_isCastelnuovoMumfordRegular_residue_zero :
    IsCastelnuovoMumfordRegular (mvPolynomialKoszulResidueObj ℚ 2) (0 : ℤ) :=
  castelnuovoMumfordReg_le_coe_iff.mp (by rw [castelnuovoMumfordReg_residue])

/-- Negative regularity witness: `mvPolynomialKoszulResidueObj ℚ 2` is not `(-1)`-regular. -/
theorem witness_not_isCastelnuovoMumfordRegular_residue_neg_one :
    ¬ IsCastelnuovoMumfordRegular (mvPolynomialKoszulResidueObj ℚ 2) (-1 : ℤ) := by
  intro h
  have hle := castelnuovoMumfordReg_le_coe_iff.mpr h
  rw [castelnuovoMumfordReg_residue] at hle
  have : (0 : ℤ) ≤ -1 := WithBot.coe_le_coe.mp (WithTop.coe_le_coe.mp hle)
  omega

/-- Positive quasi-regularity witness: `MvPolynomial.X 0` is quasi-regular for the residue field
`mvPolynomialKoszulResidueObj ℚ 2` (with nontrivial finite-dimensional annihilator). -/
theorem witness_isQuasiRegularElem_residue :
    IsQuasiRegularElem (mvPolynomialKoszulResidueObj ℚ 2)
      (MvPolynomial.X 0) (X_mem_mvPolynomialIntegerGrade_one ℚ 2 0) := by
  rw [isQuasiRegularElem_iff]
  exact Module.Finite.of_injective
    ((LinearMap.ker (LinearMap.lsmul (MvPolynomial (Fin 2) ℚ)
      (mvPolynomialKoszulResidueObj ℚ 2) (MvPolynomial.X 0))).subtype.restrictScalars ℚ)
    Subtype.val_injective

/-- The principal ideal `⟨X₀ X₁⟩` in `ℚ[X₀, X₁]` is homogeneous. -/
theorem isHomogeneous_span_X0_mul_X1 :
    (Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)}).IsHomogeneous
      (mvPolynomialIntegerGrade ℚ 2) :=
  Ideal.homogeneous_span (mvPolynomialIntegerGrade ℚ 2) _ (by
    rintro _ hx
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨2, by
      simpa using SetLike.mul_mem_graded (X_mem_mvPolynomialIntegerGrade_one ℚ 2 0)
        (X_mem_mvPolynomialIntegerGrade_one ℚ 2 1)⟩)

/-- Negative quasi-regularity witness: `MvPolynomial.X 0` is not quasi-regular for
`ℚ[X₀, X₁] ⧸ ⟨X₀ X₁⟩`, since every positive power `X₁ᵏ` (`k ≥ 1`) annihilates `X₀` in distinct
degrees. -/
theorem witness_not_isQuasiRegularElem_quotient_mul :
    ¬ IsQuasiRegularElem
      (Ideal.quotientObj
        (Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)})
        isHomogeneous_span_X0_mul_X1)
      (MvPolynomial.X 0) (X_mem_mvPolynomialIntegerGrade_one ℚ 2 0) := by
  let R := MvPolynomial (Fin 2) ℚ
  let I : Ideal R := Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : R)}
  let M := Ideal.quotientObj I isHomogeneous_span_X0_mul_X1
  have : Module.Finite R M :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R I).toLinearMap Ideal.Quotient.mk_surjective
  rw [isQuasiRegularElem_iff_finite_piece_ne_bot M]
  intro hfin
  have hsub : Set.range (fun k : ℕ ↦ ((k + 1 : ℕ) : ℤ)) ⊆
      {p : ℤ | (annElemObj M (MvPolynomial.X 0)
        (X_mem_mvPolynomialIntegerGrade_one ℚ 2 0)).grading.piece p ≠ ⊥} := by
    rintro _ ⟨k, rfl⟩ hbot
    let y : M := Ideal.Quotient.mk I ((MvPolynomial.X 1 : R) ^ (k + 1))
    have hy_ann : y ∈ LinearMap.ker (LinearMap.lsmul R M (MvPolynomial.X 0)) := by
      change (MvPolynomial.X 0 : R) • Ideal.Quotient.mk I ((MvPolynomial.X 1 : R) ^ (k + 1)) = 0
      change Ideal.Quotient.mk I ((MvPolynomial.X 0 : R) * (MvPolynomial.X 1 : R) ^ (k + 1)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, pow_succ', ← mul_assoc]
      exact Ideal.mul_mem_right _ I (Ideal.subset_span rfl)
    let yAnn : annElemObj M (MvPolynomial.X 0) (X_mem_mvPolynomialIntegerGrade_one ℚ 2 0) :=
      ⟨y, hy_ann⟩
    have hy_deg : yAnn ∈ (annElemObj M (MvPolynomial.X 0)
        (X_mem_mvPolynomialIntegerGrade_one ℚ 2 0)).grading.piece ((k + 1 : ℕ) : ℤ) := by
      rw [mem_annElemObj_piece_iff, Ideal.mem_quotientObj_piece_iff]
      refine ⟨(MvPolynomial.X 1 : R) ^ (k + 1), ?_, rfl⟩
      rw [mvPolynomialIntegerGrade_natCast, MvPolynomial.mem_homogeneousSubmodule]
      simpa using (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2)).pow (k + 1)
    have hyAnn0 : yAnn = 0 := (Submodule.eq_bot_iff _).mp hbot yAnn hy_deg
    have hy0 : y = 0 := congrArg Subtype.val hyAnn0
    have hmem : (MvPolynomial.X 1 : R) ^ (k + 1) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hy0
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    have hev := congrArg (MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (0 : ℚ) else 1)) hq
    simp at hev
  exact (Set.infinite_range_of_injective fun a b (hab : ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ)) ↦
    by omega) (hfin.subset hsub)

end Witnesses

end TauCeti
