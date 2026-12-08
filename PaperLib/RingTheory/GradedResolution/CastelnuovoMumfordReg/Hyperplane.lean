module

public import PaperLib.RingTheory.GradedResolution.CastelnuovoMumfordReg.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.RestrictScalars

import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Algebra.Category.GradedModuleCat.Concentrated
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Hyperplane Section Invariance for Castelnuovo–Mumford Regularity

This module proves that restricting scalars along the hyperplane evaluation map
`mvPolynomialEvalZero K n` (`X 0 ↦ 0`, `X i.succ ↦ X i`) preserves Castelnuovo–Mumford regularity,
and deduces the hyperplane section equalities for quotient modules and homogeneous ideals.

## Main declarations

- `TauCeti.mvPolynomialEvalZero`: evaluation `X 0 ↦ 0`, `X i.succ ↦ X i` from `n + 1` to `n`
  variables, with `_def`, `_X_zero`, `_X_succ`, `_rename_succ`, `_surjective`,
  `mvPolynomialEvalZero_eq_zero_iff`, `rename_succ_mem_grade`, and `mvPolynomialEvalZero_mem_grade`.
- `TauCeti.pushForwardEvalZeroObj`: restriction of scalars of a graded `MvPolynomial (Fin n) K`-
  module along `mvPolynomialEvalZero K n`.
- `TauCeti.castelnuovoMumfordReg_pushForwardEvalZeroObj`: pushforward along
  `mvPolynomialEvalZero K n` preserves Castelnuovo–Mumford regularity.
- `TauCeti.isHomogeneous_map_mvPolynomialEvalZero`: the image of a homogeneous ideal under
  `mvPolynomialEvalZero K n` is homogeneous.
- `TauCeti.castelnuovoMumfordReg_quotient_add_X_zero`, `Ideal.castelnuovoMumfordReg_add_X_zero`,
  `Ideal.castelnuovoMumfordReg_add_X_zero_of_eq_bot`:
  hyperplane section equalities for quotient modules and homogeneous ideals.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped DirectSum BigOperators

namespace TauCeti

universe u

attribute [local instance] mvPolynomialIntegerGradedAlgebra

/-! ### 1. Hyperplane Evaluation `X 0 ↦ 0` -/

section EvalZero

variable (K : Type u) [Field K] (n : ℕ)

/-- The `K`-algebra homomorphism `MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin n) K`
evaluating `X 0 ↦ 0` and `X i.succ ↦ X i`. -/
noncomputable def mvPolynomialEvalZero :
    MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval (Fin.cases (0 : MvPolynomial (Fin n) K) MvPolynomial.X)

/-- Defining equation for `mvPolynomialEvalZero`. -/
theorem mvPolynomialEvalZero_def :
    mvPolynomialEvalZero K n =
      MvPolynomial.aeval (Fin.cases (0 : MvPolynomial (Fin n) K) MvPolynomial.X) := rfl

@[simp]
theorem mvPolynomialEvalZero_X_zero :
    mvPolynomialEvalZero K n (MvPolynomial.X 0) = 0 := by
  simp [mvPolynomialEvalZero]

@[simp]
theorem mvPolynomialEvalZero_X_succ (i : Fin n) :
    mvPolynomialEvalZero K n (MvPolynomial.X i.succ) = MvPolynomial.X i := by
  simp [mvPolynomialEvalZero]

@[simp]
theorem mvPolynomialEvalZero_rename_succ (f : MvPolynomial (Fin n) K) :
    mvPolynomialEvalZero K n (MvPolynomial.rename Fin.succ f) = f := by
  change ((mvPolynomialEvalZero K n).comp (MvPolynomial.rename Fin.succ)) f = (AlgHom.id K _) f
  congr 1; exact MvPolynomial.algHom_ext fun i ↦ by simp

/-- `mvPolynomialEvalZero K n` is surjective, with right inverse `MvPolynomial.rename Fin.succ`. -/
theorem mvPolynomialEvalZero_surjective : Function.Surjective (mvPolynomialEvalZero K n) :=
  fun f ↦ ⟨MvPolynomial.rename Fin.succ f, mvPolynomialEvalZero_rename_succ K n f⟩

variable {K n}

private theorem mvPolynomialEvalZero_eq_coeff_finSuccEquiv (a : MvPolynomial (Fin (n + 1)) K) :
    mvPolynomialEvalZero K n a = (MvPolynomial.finSuccEquiv K n a).coeff 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  induction a using MvPolynomial.induction_on with
  | C c =>
    have hC : MvPolynomial.finSuccEquiv K n (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) :=
      (MvPolynomial.finSuccEquiv K n).toEquiv.eq_symm_apply.mp
        (RingHom.congr_fun (MvPolynomial.finSuccEquiv_comp_C_eq_C (R := K) n) c).symm
    rw [mvPolynomialEvalZero, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hC,
      Polynomial.eval_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    refine Fin.cases ?_ (fun j ↦ ?_) i <;>
      simp [hp, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]

/-- The kernel of `mvPolynomialEvalZero K n` is the principal ideal `Ideal.span {MvPolynomial.X 0}`.
-/
theorem mvPolynomialEvalZero_eq_zero_iff {a : MvPolynomial (Fin (n + 1)) K} :
    mvPolynomialEvalZero K n a = 0 ↔ a ∈ Ideal.span {MvPolynomial.X (0 : Fin (n + 1))} := by
  rw [mvPolynomialEvalZero_eq_coeff_finSuccEquiv, ← Polynomial.X_dvd_iff, Ideal.mem_span_singleton]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨(MvPolynomial.finSuccEquiv K n).symm q,
      (MvPolynomial.finSuccEquiv K n).injective (by simp [hq, MvPolynomial.finSuccEquiv_X_zero])⟩,
    fun ⟨b, hb⟩ ↦ ⟨MvPolynomial.finSuccEquiv K n b, by simp [hb, MvPolynomial.finSuccEquiv_X_zero]⟩⟩

/-- Renaming variables via `Fin.succ` preserves the `ℤ`-grading on `MvPolynomial`. -/
theorem rename_succ_mem_grade {p : ℤ} {a : MvPolynomial (Fin n) K}
    (ha : a ∈ mvPolynomialIntegerGrade K n p) :
    MvPolynomial.rename Fin.succ a ∈ mvPolynomialIntegerGrade K (n + 1) p := by
  rcases lt_or_ge p 0 with hp | hp
  · rw [mvPolynomialIntegerGrade_of_neg K n hp] at ha
    rw [show a = 0 from ha, map_zero]; exact Submodule.zero_mem _
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    rw [mvPolynomialIntegerGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at ha ⊢
    rw [MvPolynomial.rename_eq_aeval, ← one_mul m]
    exact ha.aeval _ fun i ↦ MvPolynomial.isHomogeneous_X K i.succ

/-- Evaluating `X 0 ↦ 0` preserves the `ℤ`-grading on `MvPolynomial`. -/
theorem mvPolynomialEvalZero_mem_grade {p : ℤ} {a : MvPolynomial (Fin (n + 1)) K}
    (ha : a ∈ mvPolynomialIntegerGrade K (n + 1) p) :
    mvPolynomialEvalZero K n a ∈ mvPolynomialIntegerGrade K n p := by
  rcases lt_or_ge p 0 with hp | hp
  · rw [mvPolynomialIntegerGrade_of_neg K (n + 1) hp] at ha
    rw [show a = 0 from ha, map_zero]; exact Submodule.zero_mem _
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    rw [mvPolynomialIntegerGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at ha ⊢
    rw [mvPolynomialEvalZero, ← one_mul m]
    exact ha.aeval _ (Fin.cases (MvPolynomial.isHomogeneous_zero _ _ 1)
      (MvPolynomial.isHomogeneous_X K))

end EvalZero

/-! ### 2. Hyperplane Section Pushforward Invariance -/

section HyperplaneSection

variable {K : Type u} [Field K]

/-- Restriction of scalars of a graded `MvPolynomial (Fin n) K`-module along
`mvPolynomialEvalZero K n` (so `X 0` acts by `0` and `X i.succ` acts by `X i`). -/
noncomputable def pushForwardEvalZeroObj {n : ℕ}
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) :
    GradedModuleCat.{u} (mvPolynomialIntegerGrade K (n + 1)) :=
  GradedModuleCat.restrictScalarsObj (mvPolynomialEvalZero K n)
    (fun _ _ ha ↦ mvPolynomialEvalZero_mem_grade ha) M

private def toPush {n : ℕ} {M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)}
    (x : M) : pushForwardEvalZeroObj M := x

private def ofPush {n : ℕ} {M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)}
    (x : pushForwardEvalZeroObj M) : M := x

private noncomputable abbrev polyRestrictFunctor (n : ℕ) :
    GradedModuleCat.{u} (mvPolynomialIntegerGrade K (n + 1)) ⥤
      GradedModuleCat.{u} (mvPolynomialIntegerGrade K n) :=
  GradedModuleCat.restrictScalars (MvPolynomial.rename Fin.succ)
    (fun _ _ ha ↦ rename_succ_mem_grade ha)

private instance instPreservesHomology_polyRestrictFunctor (n : ℕ) :
    (polyRestrictFunctor (K := K) n).PreservesHomology :=
  Functor.preservesHomology_of_map_exact (polyRestrictFunctor n) fun S hS ↦ by
    have hS' := GradedModuleCat.exact_iff.mp hS
    exact GradedModuleCat.exact_iff.mpr hS'

private instance instPreservesFiniteLimits_polyRestrictFunctor (n : ℕ) :
    PreservesFiniteLimits (polyRestrictFunctor (K := K) n) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

private instance instPreservesFiniteColimits_polyRestrictFunctor (n : ℕ) :
    PreservesFiniteColimits (polyRestrictFunctor (K := K) n) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

private noncomputable def polyExtendBaseAct {n : ℕ}
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) :
    MvPolynomial (Fin n) K →+* Module.End K (⨁ _ : ℕ, M) where
  toFun b := DirectSum.lmap fun _ ↦
    (LinearMap.lsmul (MvPolynomial (Fin n) K) M b).restrictScalars K
  map_one' := DirectSum.linearMap_ext K fun _ ↦ LinearMap.ext fun _ ↦ by simp
  map_mul' b₁ b₂ := DirectSum.linearMap_ext K fun _ ↦ LinearMap.ext fun _ ↦ by
    simp [mul_smul, mul_comm b₁ b₂]
  map_zero' := DirectSum.linearMap_ext K fun _ ↦ LinearMap.ext fun _ ↦ by simp
  map_add' _ _ := DirectSum.linearMap_ext K fun _ ↦ LinearMap.ext fun _ ↦ by simp

private noncomputable def polyExtendShiftEnd {n : ℕ}
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) :
    Module.End K (⨁ _ : ℕ, M) :=
  DirectSum.toModule K ℕ (⨁ _ : ℕ, M) fun k ↦ DirectSum.lof K ℕ (fun _ ↦ M) (k + 1)

private theorem polyExtendBaseAct_commute_shiftEnd {n : ℕ}
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) (b : MvPolynomial (Fin n) K) :
    Commute (polyExtendBaseAct M b) (polyExtendShiftEnd M) :=
  DirectSum.linearMap_ext K fun _ ↦ LinearMap.ext fun _ ↦ by
    simp [polyExtendBaseAct, polyExtendShiftEnd]

private noncomputable def polyExtendRingHom {n : ℕ}
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) :
    MvPolynomial (Fin (n + 1)) K →+* Module.End K (⨁ _ : ℕ, M) :=
  (Polynomial.eval₂RingHom' (polyExtendBaseAct M) (polyExtendShiftEnd M)
    (polyExtendBaseAct_commute_shiftEnd M)).comp (MvPolynomial.finSuccEquiv K n).toRingHom

private theorem polyExtendRingHom_X_zero {n : ℕ}
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) :
    polyExtendRingHom M (MvPolynomial.X 0) = polyExtendShiftEnd M := by
  simp [polyExtendRingHom, MvPolynomial.finSuccEquiv_X_zero]

private theorem finSuccEquiv_rename_succ {n : ℕ} (b : MvPolynomial (Fin n) K) :
    MvPolynomial.finSuccEquiv K n (MvPolynomial.rename Fin.succ b) = Polynomial.C b := by
  induction b using MvPolynomial.induction_on with
  | C c =>
    have hC : MvPolynomial.finSuccEquiv K n (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) :=
      (MvPolynomial.finSuccEquiv K n).toEquiv.eq_symm_apply.mp
        (RingHom.congr_fun (MvPolynomial.finSuccEquiv_comp_C_eq_C (R := K) n) c).symm
    simpa using hC
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.finSuccEquiv_X_succ]

private theorem polyExtendRingHom_rename_succ {n : ℕ}
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) (b : MvPolynomial (Fin n) K) :
    polyExtendRingHom M (MvPolynomial.rename Fin.succ b) = polyExtendBaseAct M b := by
  simp [polyExtendRingHom, finSuccEquiv_rename_succ]

private theorem polyExtendShiftEnd_of {n : ℕ}
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) (k : ℕ) (x : M) :
    polyExtendShiftEnd M (DirectSum.of (fun _ : ℕ ↦ M) k x) =
      DirectSum.of (fun _ : ℕ ↦ M) (k + 1) x := by
  rw [← DirectSum.lof_eq_of K, polyExtendShiftEnd, DirectSum.toModule_lof, DirectSum.lof_eq_of]

private theorem polyExtendBaseAct_of {n : ℕ}
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n))
    (b : MvPolynomial (Fin n) K) (k : ℕ) (x : M) :
    polyExtendBaseAct M b (DirectSum.of (fun _ : ℕ ↦ M) k x) =
      DirectSum.of (fun _ : ℕ ↦ M) k (b • x) := by
  rw [← DirectSum.lof_eq_of K]
  simp [polyExtendBaseAct, DirectSum.lof_eq_of]

private theorem polyExtendShiftEnd_apply_zero {n : ℕ}
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) (v : ⨁ _ : ℕ, M) :
    polyExtendShiftEnd M v 0 = 0 := by
  refine DirectSum.induction_on v (by simp) (fun k x ↦ ?_) (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂])
  rw [polyExtendShiftEnd_of, DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ M) (k + 1) 0 x
    (Nat.zero_ne_add_one k)]

private theorem polyExtendShiftEnd_apply_succ {n : ℕ}
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) (v : ⨁ _ : ℕ, M) (k : ℕ) :
    polyExtendShiftEnd M v (k + 1) = v k := by
  refine DirectSum.induction_on v (by simp) (fun j x ↦ ?_) (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂])
  rw [polyExtendShiftEnd_of]
  by_cases hjk : j = k
  · subst hjk; simp
  · rw [DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ M) (j + 1) (k + 1) x (by omega),
      DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ M) j k x (Ne.symm hjk)]

private theorem polyExtendBaseAct_apply {n : ℕ}
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n))
    (b : MvPolynomial (Fin n) K) (v : ⨁ _ : ℕ, M) (k : ℕ) :
    polyExtendBaseAct M b v k = b • v k := by
  refine DirectSum.induction_on v (by simp) (fun j x ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂, smul_add])
  rw [polyExtendBaseAct_of]
  by_cases hjk : j = k
  · subst hjk; simp
  · rw [DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ M) j k _ (Ne.symm hjk),
      DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ M) j k _ (Ne.symm hjk), smul_zero]

private theorem polyExtendRingHom_smul_mem {n : ℕ}
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) :
    ∀ {d p : ℤ} (a : MvPolynomial (Fin (n + 1)) K) (u : ⨁ _ : ℕ, M),
      a ∈ mvPolynomialIntegerGrade K (n + 1) d →
      u ∈ (InternalGrading.directSum (fun k : ℕ ↦ (M.shiftObj (k : ℤ)).grading)).piece p →
      polyExtendRingHom M a u ∈
        (InternalGrading.directSum (fun k : ℕ ↦ (M.shiftObj (k : ℤ)).grading)).piece (d + p) := by
  intro d p a u ha hu
  let G := InternalGrading.directSum (fun k : ℕ ↦ (M.shiftObj (k : ℤ)).grading)
  have hmem_iff (q : ℤ) (v : ⨁ _ : ℕ, M) :
      v ∈ G.piece q ↔ ∀ k : ℕ, v k ∈ M.grading.piece (q - k) := by
    rw [InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff]
    exact forall_congr' fun _ ↦ GradedModuleCat.mem_shiftObj_piece_iff _ _ _ _
  have hshift_pow (m : ℕ) : ∀ (q : ℤ) (v : ⨁ _ : ℕ, M), v ∈ G.piece q →
      polyExtendRingHom M ((MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) K) ^ m) v ∈
        G.piece (q + m) := by
    induction m with
    | zero => intro _ _ hv; simpa using hv
    | succ m ih =>
      intro q v hv
      rw [pow_succ', map_mul, mul_apply_eq_comp, polyExtendRingHom_X_zero]
      have hv' := (hmem_iff _ _).mp (ih q v hv)
      refine (hmem_iff _ _).mpr fun j ↦ ?_
      cases j with
      | zero => rw [polyExtendShiftEnd_apply_zero]; exact Submodule.zero_mem _
      | succ k =>
        rw [polyExtendShiftEnd_apply_succ,
          show q + ((m + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = q + (m : ℤ) - (k : ℤ) by omega]
        exact hv' k
  have hbase (r q : ℤ) (b : MvPolynomial (Fin n) K) (hb : b ∈ mvPolynomialIntegerGrade K n r)
      (v : ⨁ _ : ℕ, M) (hv : v ∈ G.piece q) :
      polyExtendRingHom M (MvPolynomial.rename Fin.succ b) v ∈ G.piece (r + q) := by
    rw [polyExtendRingHom_rename_succ, hmem_iff]
    intro k; rw [polyExtendBaseAct_apply, show r + q - (k : ℤ) = r + (q - (k : ℤ)) by omega]
    exact SetLike.GradedSMul.smul_mem hb ((hmem_iff q v).mp hv k)
  rcases lt_or_ge d 0 with hd | hd
  · rw [mvPolynomialIntegerGrade_of_neg K (n + 1) hd] at ha
    rw [show a = 0 from ha, map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hd
    rw [mvPolynomialIntegerGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at ha
    rw [MvPolynomial.as_sum a, map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun s hs ↦ ?_
    have hdeg : ∑ i : Fin (n + 1), s i = m := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using
        ha (MvPolynomial.mem_support_iff.mp hs)
    let b : MvPolynomial (Fin n) K :=
      MvPolynomial.C (a.coeff s) * ∏ i : Fin n, (MvPolynomial.X i) ^ s i.succ
    have hmon : MvPolynomial.monomial s (a.coeff s) =
        (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) K) ^ s 0 *
          MvPolynomial.rename Fin.succ b := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_succ, map_mul, MvPolynomial.rename_C, map_prod]
      simp only [map_pow, MvPolynomial.rename_X]; ring
    have hb_deg : b ∈ mvPolynomialIntegerGrade K n (∑ i : Fin n, s i.succ : ℕ) := by
      rw [mvPolynomialIntegerGrade_natCast, MvPolynomial.mem_homogeneousSubmodule]
      have hprod : (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ s i.succ
          ).IsHomogeneous (∑ i : Fin n, s i.succ) := by
        simpa [mul_one] using MvPolynomial.IsHomogeneous.prod Finset.univ
          (fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ s i.succ) (fun i ↦ s i.succ)
          (fun i _ ↦ by simpa using (MvPolynomial.isHomogeneous_X K i).pow (s i.succ))
      simpa [b] using (MvPolynomial.isHomogeneous_C (Fin n) (a.coeff s)).mul hprod
    rw [hmon, map_mul, mul_apply_eq_comp]
    have h2 := hshift_pow (s 0) _ _ (hbase _ p b hb_deg u hu)
    rwa [show ((∑ i : Fin n, s i.succ : ℕ) : ℤ) + p + (s 0 : ℤ) = (m : ℤ) + p by
      rw [Fin.sum_univ_succ] at hdeg; omega] at h2

private theorem polyExtendRingHom_smul_scalar {n : ℕ}
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n))
    (c : K) (a : MvPolynomial (Fin (n + 1)) K) (u : ⨁ _ : ℕ, M) :
    polyExtendRingHom M (c • a) u = c • polyExtendRingHom M a u := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, mul_apply_eq_comp,
    show MvPolynomial.C c = MvPolynomial.rename Fin.succ (MvPolynomial.C c) by simp,
    polyExtendRingHom_rename_succ]
  refine DFinsupp.ext fun k ↦ ?_
  rw [polyExtendBaseAct_apply, DirectSum.smul_apply, ← MvPolynomial.algebraMap_eq, algebraMap_smul]

private noncomputable def polyExtendObj {n : ℕ}
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) :
    GradedModuleCat.{u} (mvPolynomialIntegerGrade K (n + 1)) :=
  let _ : Module (MvPolynomial (Fin (n + 1)) K) (⨁ _ : ℕ, M) :=
    Module.compHom (⨁ _ : ℕ, M) (polyExtendRingHom M)
  { carrier := ⨁ _ : ℕ, M
    isModule := inferInstance
    isScalarTower := ⟨fun c a u ↦ polyExtendRingHom_smul_scalar M c a u⟩
    grading := InternalGrading.directSum (fun k : ℕ ↦ (M.shiftObj (k : ℤ)).grading)
    gradedSMul := ⟨fun {_ _} a u ha hu ↦ polyExtendRingHom_smul_mem M a u ha hu⟩ }

private def toSum {n : ℕ} {M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)}
    (u : polyExtendObj M) : ⨁ _ : ℕ, M := u

private def ofSum {n : ℕ} {M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)}
    (u : ⨁ _ : ℕ, M) : polyExtendObj M := u

private theorem polyExtendMap_smul_comm {n : ℕ}
    {M₁ M₂ : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)} (f : M₁ ⟶ M₂)
    (a : MvPolynomial (Fin (n + 1)) K) (u : ⨁ _ : ℕ, M₁) :
    (DirectSum.lmap fun _ : ℕ ↦ f.hom.restrictScalars K) (polyExtendRingHom M₁ a u) =
      polyExtendRingHom M₂ a ((DirectSum.lmap fun _ : ℕ ↦ f.hom.restrictScalars K) u) := by
  let g : (⨁ _ : ℕ, M₁) →ₗ[K] (⨁ _ : ℕ, M₂) :=
    DirectSum.lmap fun _ ↦ f.hom.restrictScalars K
  have hgk (v : ⨁ _ : ℕ, M₁) (k : ℕ) : g v k = f.hom (v k) := by
    refine DirectSum.induction_on v (by simp) (fun j x ↦ ?_) (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂])
    rw [show g (DirectSum.of (fun _ : ℕ ↦ M₁) j x) = DirectSum.of (fun _ : ℕ ↦ M₂) j (f.hom x) by
      rw [← DirectSum.lof_eq_of K]; simp [g, DirectSum.lof_eq_of]]
    by_cases hjk : j = k
    · subst hjk; simp
    · rw [DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ M₂) j k _ (Ne.symm hjk),
        DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ M₁) j k _ (Ne.symm hjk), map_zero]
  induction a using MvPolynomial.induction_on generalizing u with
  | C c =>
    rw [show MvPolynomial.C c = MvPolynomial.rename Fin.succ (MvPolynomial.C c) by simp,
      polyExtendRingHom_rename_succ, polyExtendRingHom_rename_succ]
    refine DFinsupp.ext fun k ↦ by
      rw [hgk, polyExtendBaseAct_apply, polyExtendBaseAct_apply, hgk, f.hom.map_smul]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hp]
    congr 1
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [polyExtendRingHom_X_zero, polyExtendRingHom_X_zero]
      refine DFinsupp.ext fun k ↦ ?_
      cases k with
      | zero => rw [hgk, polyExtendShiftEnd_apply_zero, polyExtendShiftEnd_apply_zero, map_zero]
      | succ m => rw [hgk, polyExtendShiftEnd_apply_succ, polyExtendShiftEnd_apply_succ, hgk]
    · rw [show (MvPolynomial.X j.succ : MvPolynomial (Fin (n + 1)) K) =
          MvPolynomial.rename Fin.succ (MvPolynomial.X j) by simp,
        polyExtendRingHom_rename_succ, polyExtendRingHom_rename_succ]
      refine DFinsupp.ext fun k ↦ by
        rw [hgk, polyExtendBaseAct_apply, polyExtendBaseAct_apply, hgk, f.hom.map_smul]

private noncomputable def polyExtendMap {n : ℕ}
    {M₁ M₂ : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)} (f : M₁ ⟶ M₂) :
    polyExtendObj M₁ ⟶ polyExtendObj M₂ :=
  let g : (⨁ _ : ℕ, M₁) →ₗ[K] (⨁ _ : ℕ, M₂) := DirectSum.lmap fun _ ↦ f.hom.restrictScalars K
  GradedModuleCat.ofHom (M := polyExtendObj M₁) (N := polyExtendObj M₂)
    { toFun := fun u ↦ ofSum (g (toSum u))
      map_add' := fun u v ↦ g.map_add (toSum u) (toSum v)
      map_smul' := fun a u ↦ polyExtendMap_smul_comm f a (toSum u) }
    (LinearMap.isHomogeneous_def.mpr fun p u hu ↦ by
      change toSum u ∈
        (InternalGrading.directSum (fun k : ℕ ↦ (M₁.shiftObj (k : ℤ)).grading)).piece p at hu
      change g (toSum u) ∈
        (InternalGrading.directSum (fun k : ℕ ↦ (M₂.shiftObj (k : ℤ)).grading)).piece (p + 0)
      rw [add_zero]
      rw [InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff] at hu ⊢
      intro k
      have huk := (GradedModuleCat.mem_shiftObj_piece_iff ..).mp (hu k)
      rw [GradedModuleCat.mem_shiftObj_piece_iff]
      have hgk : g (toSum u) k = f.hom (toSum u k) := by
        refine DirectSum.induction_on (toSum u) (by simp) (fun j x ↦ ?_)
          (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂])
        rw [show g (DirectSum.of (fun _ : ℕ ↦ M₁) j x) =
            DirectSum.of (fun _ : ℕ ↦ M₂) j (f.hom x) by
          rw [← DirectSum.lof_eq_of K]; simp [g, DirectSum.lof_eq_of]]
        by_cases hjk : j = k
        · subst hjk; simp
        · rw [DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ M₂) j k _ (Ne.symm hjk),
            DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ M₁) j k _ (Ne.symm hjk), map_zero]
      rw [hgk]; exact GradedModuleCat.map_mem f huk)

private theorem polyExtendMap_toSum {n : ℕ}
    {M₁ M₂ : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)}
    (f : M₁ ⟶ M₂) (u : ⨁ _ : ℕ, M₁) :
    toSum ((polyExtendMap f).hom (ofSum u)) =
      (DirectSum.lmap fun _ : ℕ ↦ f.hom.restrictScalars K) u := rfl

private theorem polyExtendMap_apply_coord {n : ℕ}
    {M₁ M₂ : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)}
    (f : M₁ ⟶ M₂) (u : ⨁ _ : ℕ, M₁) (k : ℕ) :
    toSum ((polyExtendMap f).hom (ofSum u)) k = f.hom (u k) := by
  simp only [polyExtendMap_toSum]
  refine DirectSum.induction_on u (by simp) (fun j x ↦ ?_) (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂])
  rw [← DirectSum.lof_eq_of K, DirectSum.lmap_lof, LinearMap.restrictScalars_apply,
    DirectSum.lof_eq_of, DirectSum.lof_eq_of]
  by_cases hjk : j = k
  · subst hjk; simp
  · rw [DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ M₂) j k _ (Ne.symm hjk),
      DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ M₁) j k _ (Ne.symm hjk), map_zero]

private noncomputable def polyExtendFunctor (n : ℕ) :
    GradedModuleCat.{u} (mvPolynomialIntegerGrade K n) ⥤
      GradedModuleCat.{u} (mvPolynomialIntegerGrade K (n + 1)) where
  obj := polyExtendObj
  map := polyExtendMap
  map_id M := GradedModuleCat.hom_ext (LinearMap.ext fun u ↦
    DFinsupp.ext fun k ↦ by
      change toSum ((polyExtendMap (𝟙 M)).hom (ofSum (toSum u))) k = toSum u k
      rw [polyExtendMap_apply_coord]; rfl)
  map_comp f g := GradedModuleCat.hom_ext (LinearMap.ext fun u ↦
    DFinsupp.ext fun k ↦ by
      change toSum ((polyExtendMap (f ≫ g)).hom (ofSum (toSum u))) k =
        toSum ((polyExtendMap g).hom (ofSum (toSum ((polyExtendMap f).hom (ofSum (toSum u)))))) k
      rw [polyExtendMap_apply_coord, polyExtendMap_apply_coord, polyExtendMap_apply_coord]; rfl)

private instance instAdditive_polyExtendFunctor (n : ℕ) :
    (polyExtendFunctor (K := K) n).Additive where
  map_add {_ _} f g := GradedModuleCat.hom_ext (LinearMap.ext fun u ↦
    DFinsupp.ext fun k ↦ by
      change toSum ((polyExtendMap (f + g)).hom (ofSum (toSum u))) k =
        (toSum ((polyExtendMap f).hom (ofSum (toSum u))) +
          toSum ((polyExtendMap g).hom (ofSum (toSum u)))) k
      rw [DirectSum.add_apply, polyExtendMap_apply_coord, polyExtendMap_apply_coord,
        polyExtendMap_apply_coord]; rfl)

private instance instPreservesHomology_polyExtendFunctor (n : ℕ) :
    (polyExtendFunctor (K := K) n).PreservesHomology :=
  Functor.preservesHomology_of_map_exact (polyExtendFunctor n) fun S hS ↦ by
    classical
    rw [GradedModuleCat.exact_iff] at hS ⊢
    intro u
    change toSum ((polyExtendMap S.g).hom (ofSum (toSum u))) = 0 ↔
      ∃ v : polyExtendObj S.X₁,
        toSum ((polyExtendMap S.f).hom (ofSum (toSum v))) = toSum u
    have hsum_apply (s : Finset ℕ) (w : ℕ → ⨁ _ : ℕ, S.X₁) (k : ℕ) :
        (∑ j ∈ s, w j) k = ∑ j ∈ s, w j k :=
      map_sum (DirectSum.component K ℕ (fun _ ↦ S.X₁) k) w s
    constructor
    · intro hu
      have hk : ∀ k : ℕ, ∃ a : S.X₁, S.f.hom a = toSum u k := fun k ↦
        (hS (toSum u k)).mp (by
          rw [← polyExtendMap_apply_coord S.g (toSum u) k]
          exact congrArg (fun w : ⨁ _ : ℕ, S.X₃ ↦ w k) hu)
      choose a ha using hk
      refine ⟨ofSum (∑ k ∈ (toSum u).support, DirectSum.of (fun _ : ℕ ↦ S.X₁) k (a k)),
        DFinsupp.ext fun k ↦ ?_⟩
      change toSum ((polyExtendMap S.f).hom
        (ofSum (∑ k ∈ (toSum u).support, DirectSum.of (fun _ : ℕ ↦ S.X₁) k (a k)))) k = toSum u k
      rw [polyExtendMap_apply_coord, hsum_apply]
      by_cases hks : k ∈ (toSum u).support
      · rw [Finset.sum_eq_single k
          (fun j _ hjk ↦ DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ S.X₁) j k _ (Ne.symm hjk))
          (fun h ↦ absurd hks h), DirectSum.of_eq_same, ha k]
      · rw [Finset.sum_eq_zero fun j hj ↦
          DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ S.X₁) j k _ (fun h ↦ hks (h ▸ hj)),
          map_zero, DFinsupp.notMem_support_iff.mp hks]
    · rintro ⟨v, hv⟩
      exact DFinsupp.ext fun k ↦ by
        rw [← hv]
        change toSum ((polyExtendMap S.g).hom
          (ofSum (toSum ((polyExtendMap S.f).hom (ofSum (toSum v)))))) k = 0
        rw [polyExtendMap_apply_coord, polyExtendMap_apply_coord]
        exact (hS _).mpr ⟨toSum v k, rfl⟩

private instance instPreservesFiniteLimits_polyExtendFunctor (n : ℕ) :
    PreservesFiniteLimits (polyExtendFunctor (K := K) n) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

private instance instPreservesFiniteColimits_polyExtendFunctor (n : ℕ) :
    PreservesFiniteColimits (polyExtendFunctor (K := K) n) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

private theorem polyExtendRingHom_X_zero_pow_of_zero {n : ℕ}
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) (k : ℕ) (x : M) :
    polyExtendRingHom M ((MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) K) ^ k)
        (DirectSum.of (fun _ : ℕ ↦ M) 0 x) =
      DirectSum.of (fun _ : ℕ ↦ M) k x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', map_mul, mul_apply_eq_comp, ih, polyExtendRingHom_X_zero, polyExtendShiftEnd_of]

private noncomputable def polyExtendHomTo {n : ℕ}
    {M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)}
    {N : GradedModuleCat.{u} (mvPolynomialIntegerGrade K (n + 1))}
    (F : polyExtendObj M ⟶ N) : M ⟶ (polyRestrictFunctor n).obj N :=
  GradedModuleCat.ofHom (M := M) (N := (polyRestrictFunctor n).obj N)
    { toFun := fun m ↦ F.hom (ofSum (DirectSum.of (fun _ : ℕ ↦ M) 0 m))
      map_add' := fun x y ↦ by
        change F.hom (ofSum (DirectSum.of (fun _ : ℕ ↦ M) 0 (x + y))) =
          F.hom (ofSum (DirectSum.of (fun _ : ℕ ↦ M) 0 x)) +
            F.hom (ofSum (DirectSum.of (fun _ : ℕ ↦ M) 0 y))
        rw [map_add (DirectSum.of (fun _ : ℕ ↦ M) 0)]
        exact F.hom.map_add (ofSum (DirectSum.of (fun _ : ℕ ↦ M) 0 x))
          (ofSum (DirectSum.of (fun _ : ℕ ↦ M) 0 y))
      map_smul' := fun b x ↦ by
        have h := F.hom.map_smul (MvPolynomial.rename Fin.succ b)
          (ofSum (DirectSum.of (fun _ : ℕ ↦ M) 0 x))
        change F.hom (ofSum (polyExtendRingHom M (MvPolynomial.rename Fin.succ b)
            (DirectSum.of (fun _ : ℕ ↦ M) 0 x))) =
          MvPolynomial.rename Fin.succ b • F.hom (ofSum (DirectSum.of (fun _ : ℕ ↦ M) 0 x)) at h
        rw [polyExtendRingHom_rename_succ, polyExtendBaseAct_of] at h
        exact h }
    (LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
      rw [add_zero]
      refine GradedModuleCat.map_mem F ?_
      change DirectSum.of (fun _ : ℕ ↦ M) 0 x ∈
        (InternalGrading.directSum (fun k : ℕ ↦ (M.shiftObj (k : ℤ)).grading)).piece p
      rw [InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff]
      intro k; rw [GradedModuleCat.mem_shiftObj_piece_iff]
      by_cases hk : k = 0
      · subst hk; simpa using hx
      · rw [DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ M) 0 k x hk]; exact Submodule.zero_mem _)

private noncomputable def polyExtendHomInvLin {n : ℕ}
    {M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)}
    {N : GradedModuleCat.{u} (mvPolynomialIntegerGrade K (n + 1))}
    (G : M ⟶ (polyRestrictFunctor n).obj N) : (⨁ _ : ℕ, M) →ₗ[K] N :=
  let gK : M →ₗ[K] N :=
    { toFun := fun x ↦ G.hom x
      map_add' := fun x y ↦ G.hom.map_add x y
      map_smul' := fun c x ↦ by
        have h := G.hom.map_smul (MvPolynomial.C c) x
        change (G.hom (MvPolynomial.C c • x) : N) = MvPolynomial.C c • (G.hom x : N) at h
        change (G.hom (c • x) : N) = c • (G.hom x : N)
        simpa only [← MvPolynomial.algebraMap_eq, algebraMap_smul] using h }
  DirectSum.toModule K ℕ N fun k ↦
    ((LinearMap.lsmul (MvPolynomial (Fin (n + 1)) K) N
      ((MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) K) ^ k)).restrictScalars K).comp gK

private def ofRestrict {n : ℕ} {N : GradedModuleCat.{u} (mvPolynomialIntegerGrade K (n + 1))}
    (y : (polyRestrictFunctor n).obj N) : N := y

private theorem polyExtendHomInvLin_of {n : ℕ}
    {M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)}
    {N : GradedModuleCat.{u} (mvPolynomialIntegerGrade K (n + 1))}
    (G : M ⟶ (polyRestrictFunctor n).obj N) (k : ℕ) (x : M) :
    polyExtendHomInvLin G (DirectSum.of (fun _ : ℕ ↦ M) k x) =
      (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) K) ^ k • ofRestrict (G.hom x) := by
  rw [← DirectSum.lof_eq_of K, polyExtendHomInvLin, DirectSum.toModule_lof]; rfl

private theorem polyExtendHomInvLin_smul {n : ℕ}
    {M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)}
    {N : GradedModuleCat.{u} (mvPolynomialIntegerGrade K (n + 1))}
    (G : M ⟶ (polyRestrictFunctor n).obj N)
    (a : MvPolynomial (Fin (n + 1)) K) (u : ⨁ _ : ℕ, M) :
    polyExtendHomInvLin G (polyExtendRingHom M a u) = a • polyExtendHomInvLin G u := by
  induction a using MvPolynomial.induction_on generalizing u with
  | C c =>
    rw [show MvPolynomial.C c = MvPolynomial.rename Fin.succ (MvPolynomial.C c) by simp,
      polyExtendRingHom_rename_succ]
    refine DirectSum.induction_on u (by simp) (fun k x ↦ ?_)
      (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂, smul_add])
    rw [polyExtendBaseAct_of, polyExtendHomInvLin_of, polyExtendHomInvLin_of]
    have hGc : ofRestrict (G.hom ((MvPolynomial.C c : MvPolynomial (Fin n) K) • x)) =
        (MvPolynomial.C c : MvPolynomial (Fin (n + 1)) K) • ofRestrict (G.hom x) := by
      have h := G.hom.map_smul (MvPolynomial.C c) x
      change ofRestrict (G.hom ((MvPolynomial.C c : MvPolynomial (Fin n) K) • x)) =
        (MvPolynomial.rename Fin.succ (MvPolynomial.C c) : MvPolynomial (Fin (n + 1)) K) •
          ofRestrict (G.hom x) at h
      simpa using h
    rw [hGc, smul_comm, MvPolynomial.rename_C]
  | add p q hp hq => simp [map_add, add_smul, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, mul_apply_eq_comp, hp, mul_smul]
    congr 1
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [polyExtendRingHom_X_zero]
      refine DirectSum.induction_on u (by simp) (fun k x ↦ ?_)
        (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂, smul_add])
      rw [polyExtendShiftEnd_of, polyExtendHomInvLin_of, polyExtendHomInvLin_of, pow_succ',
        mul_smul]
    · rw [show (MvPolynomial.X j.succ : MvPolynomial (Fin (n + 1)) K) =
          MvPolynomial.rename Fin.succ (MvPolynomial.X j) by simp,
        polyExtendRingHom_rename_succ]
      refine DirectSum.induction_on u (by simp) (fun k x ↦ ?_)
        (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂, smul_add])
      rw [polyExtendBaseAct_of, polyExtendHomInvLin_of, polyExtendHomInvLin_of]
      have hGj : ofRestrict (G.hom ((MvPolynomial.X j : MvPolynomial (Fin n) K) • x)) =
          (MvPolynomial.X j.succ : MvPolynomial (Fin (n + 1)) K) • ofRestrict (G.hom x) := by
        have h := G.hom.map_smul (MvPolynomial.X j) x
        change ofRestrict (G.hom ((MvPolynomial.X j : MvPolynomial (Fin n) K) • x)) =
          (MvPolynomial.rename Fin.succ (MvPolynomial.X j) : MvPolynomial (Fin (n + 1)) K) •
            ofRestrict (G.hom x) at h
        simpa using h
      rw [hGj, smul_comm, MvPolynomial.rename_X]

private noncomputable def polyExtendHomInv {n : ℕ}
    {M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)}
    {N : GradedModuleCat.{u} (mvPolynomialIntegerGrade K (n + 1))}
    (G : M ⟶ (polyRestrictFunctor n).obj N) : polyExtendObj M ⟶ N :=
  GradedModuleCat.ofHom (M := polyExtendObj M) (N := N)
    { toFun := fun u ↦ polyExtendHomInvLin G (toSum u)
      map_add' := fun u v ↦ (polyExtendHomInvLin G).map_add (toSum u) (toSum v)
      map_smul' := fun a u ↦ polyExtendHomInvLin_smul G a (toSum u) }
    (LinearMap.isHomogeneous_def.mpr fun p u hu ↦ by
      classical
      rw [add_zero]
      change toSum u ∈
        (InternalGrading.directSum (fun k : ℕ ↦ (M.shiftObj (k : ℤ)).grading)).piece p at hu
      rw [InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff] at hu
      change polyExtendHomInvLin G (toSum u) ∈ N.grading.piece p
      rw [← DirectSum.sum_support_of (toSum u), map_sum]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      have hk : ofRestrict (G.hom (toSum u k)) ∈ N.grading.piece (p - k) :=
        GradedModuleCat.map_mem G ((GradedModuleCat.mem_shiftObj_piece_iff ..).mp (hu k))
      have hXk : (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) K) ^ k ∈
          mvPolynomialIntegerGrade K (n + 1) (k : ℤ) := by
        rw [mvPolynomialIntegerGrade_natCast, MvPolynomial.mem_homogeneousSubmodule]
        simpa using (MvPolynomial.isHomogeneous_X K (0 : Fin (n + 1))).pow k
      rw [polyExtendHomInvLin_of]
      simpa [show (k : ℤ) + (p - (k : ℤ)) = p by omega] using SetLike.GradedSMul.smul_mem hXk hk)

private theorem polyExtendHomInv_apply {n : ℕ}
    {M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)}
    {N : GradedModuleCat.{u} (mvPolynomialIntegerGrade K (n + 1))}
    (G : M ⟶ (polyRestrictFunctor n).obj N) (u : polyExtendObj M) :
    (polyExtendHomInv G).hom u = polyExtendHomInvLin G (toSum u) := rfl

private theorem polyExtendHomTo_apply {n : ℕ}
    {M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)}
    {N : GradedModuleCat.{u} (mvPolynomialIntegerGrade K (n + 1))}
    (F : polyExtendObj M ⟶ N) (x : M) :
    ofRestrict ((polyExtendHomTo F).hom x) = F.hom (ofSum (DirectSum.of (fun _ : ℕ ↦ M) 0 x)) := rfl

private theorem polyExtendAdj_left_inv {n : ℕ}
    {M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)}
    {N : GradedModuleCat.{u} (mvPolynomialIntegerGrade K (n + 1))}
    (F : polyExtendObj M ⟶ N) :
    polyExtendHomInv (polyExtendHomTo F) = F :=
  GradedModuleCat.hom_ext (LinearMap.ext fun u ↦ by
    rw [polyExtendHomInv_apply]
    change polyExtendHomInvLin (polyExtendHomTo F) (toSum u) = F.hom (ofSum (toSum u))
    refine DirectSum.induction_on (toSum u) ?_ (fun k x ↦ ?_) (fun v w h₁ h₂ ↦ ?_)
    · rw [map_zero]; exact (F.hom.map_zero).symm
    · rw [polyExtendHomInvLin_of, polyExtendHomTo_apply]
      have hF := F.hom.map_smul ((MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) K) ^ k)
        (ofSum (DirectSum.of (fun _ : ℕ ↦ M) 0 x))
      change F.hom (ofSum (polyExtendRingHom M
          ((MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) K) ^ k)
          (DirectSum.of (fun _ : ℕ ↦ M) 0 x))) =
        (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) K) ^ k •
          F.hom (ofSum (DirectSum.of (fun _ : ℕ ↦ M) 0 x)) at hF
      rw [polyExtendRingHom_X_zero_pow_of_zero] at hF
      exact hF.symm
    · rw [map_add, h₁, h₂]; exact (F.hom.map_add (ofSum v) (ofSum w)).symm)

private theorem polyExtendAdj_right_inv {n : ℕ}
    {M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)}
    {N : GradedModuleCat.{u} (mvPolynomialIntegerGrade K (n + 1))}
    (G : M ⟶ (polyRestrictFunctor n).obj N) :
    polyExtendHomTo (polyExtendHomInv G) = G :=
  GradedModuleCat.hom_ext (LinearMap.ext fun x ↦ by
    change ofRestrict ((polyExtendHomTo (polyExtendHomInv G)).hom x) = ofRestrict (G.hom x)
    rw [polyExtendHomTo_apply, polyExtendHomInv_apply]
    change polyExtendHomInvLin G (DirectSum.of (fun _ : ℕ ↦ M) 0 x) = ofRestrict (G.hom x)
    rw [polyExtendHomInvLin_of]; simp)

private theorem polyExtendAdj_nat_left {n : ℕ}
    {M₁ M₂ : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)}
    {N : GradedModuleCat.{u} (mvPolynomialIntegerGrade K (n + 1))}
    (f : M₁ ⟶ M₂) (G : M₂ ⟶ (polyRestrictFunctor n).obj N) :
    polyExtendHomInv (f ≫ G) = polyExtendMap f ≫ polyExtendHomInv G :=
  GradedModuleCat.hom_ext (LinearMap.ext fun u ↦ by
    change (polyExtendHomInv (f ≫ G)).hom u = (polyExtendHomInv G).hom ((polyExtendMap f).hom u)
    rw [polyExtendHomInv_apply, polyExtendHomInv_apply]
    change polyExtendHomInvLin (f ≫ G) (toSum u) =
      polyExtendHomInvLin G (toSum ((polyExtendMap f).hom (ofSum (toSum u))))
    refine DirectSum.induction_on (toSum u) ?_ (fun k x ↦ ?_) (fun v w h₁ h₂ ↦ ?_)
    · rw [map_zero, show toSum ((polyExtendMap f).hom (ofSum 0)) = 0 from
        (polyExtendMap f).hom.map_zero, map_zero]
    · have hfx : toSum ((polyExtendMap f).hom (ofSum (DirectSum.of (fun _ : ℕ ↦ M₁) k x))) =
          DirectSum.of (fun _ : ℕ ↦ M₂) k (f.hom x) := by
        rw [polyExtendMap_toSum, ← DirectSum.lof_eq_of K, DirectSum.lmap_lof,
          LinearMap.restrictScalars_apply, DirectSum.lof_eq_of]
      rw [hfx, polyExtendHomInvLin_of, polyExtendHomInvLin_of]; rfl
    · rw [map_add, h₁, h₂]
      rw [show (polyExtendMap f).hom (ofSum (v + w)) =
          (polyExtendMap f).hom (ofSum v) + (polyExtendMap f).hom (ofSum w) from
        (polyExtendMap f).hom.map_add (ofSum v) (ofSum w)]
      change polyExtendHomInvLin G (toSum ((polyExtendMap f).hom (ofSum v))) +
          polyExtendHomInvLin G (toSum ((polyExtendMap f).hom (ofSum w))) =
        polyExtendHomInvLin G (toSum ((polyExtendMap f).hom (ofSum v)) +
          toSum ((polyExtendMap f).hom (ofSum w)))
      exact (map_add (polyExtendHomInvLin G) _ _).symm)

private noncomputable def polyExtendAdj (n : ℕ) :
    polyExtendFunctor (K := K) n ⊣ polyRestrictFunctor (K := K) n :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := polyExtendHomTo
          invFun := polyExtendHomInv
          left_inv := polyExtendAdj_left_inv
          right_inv := polyExtendAdj_right_inv }
      homEquiv_naturality_left_symm := polyExtendAdj_nat_left
      homEquiv_naturality_right := fun _ _ ↦ GradedModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl) }

private noncomputable def mulXZeroNatTrans (n : ℕ) :
    GradedModuleCat.shiftFunctor (𝒜 := mvPolynomialIntegerGrade K (n + 1)) 1 ⟶
      𝟭 (GradedModuleCat.{u} (mvPolynomialIntegerGrade K (n + 1))) where
  app M :=
    GradedModuleCat.ofHom
      (LinearMap.lsmul (MvPolynomial (Fin (n + 1)) K) M (MvPolynomial.X 0))
      (LinearMap.isHomogeneous_def.mpr fun p (x : M.shiftObj 1) hx ↦ by
        rw [add_zero]
        change x ∈ (M.shiftObj 1).grading.piece p at hx
        rw [GradedModuleCat.mem_shiftObj_piece_iff] at hx
        simpa [add_sub_cancel] using SetLike.GradedSMul.smul_mem
          (X_mem_mvPolynomialIntegerGrade_one K (n + 1) 0) hx)
  naturality _ _ f := GradedModuleCat.hom_ext (LinearMap.ext fun x ↦ (f.hom.map_smul _ x).symm)

private theorem precomp_mulXZero_ext_eq_zero {n : ℕ}
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K (n + 1))) (i : ℕ) (j : ℤ)
    (α : GradedExt.{u} (GradedModuleCat.shift (mvPolynomialIntegerGrade K (n + 1)))
      M (mvPolynomialKoszulResidueObj K (n + 1)) i j) :
    (Ext.mk₀ ((mulXZeroNatTrans (K := K) n).app M)).comp α (zero_add i) = 0 := by
  let Y := ((GradedModuleCat.shift (mvPolynomialIntegerGrade K (n + 1))) ^ j).functor.obj
    (mvPolynomialKoszulResidueObj K (n + 1))
  let F := GradedModuleCat.shiftFunctor (𝒜 := mvPolynomialIntegerGrade K (n + 1)) 1
  have : F.Additive :=
    ((GradedModuleCat.shift (mvPolynomialIntegerGrade K (n + 1))) ^ (1 : ℤ)).functor
      |>.additive_of_preserves_binary_products
  have hF_iso : F ≅
      ((GradedModuleCat.shift (mvPolynomialIntegerGrade K (n + 1))) ^ (1 : ℤ)).functor :=
    (GradedModuleCat.shiftPowIso (mvPolynomialIntegerGrade K (n + 1)) 1).symm
  have : PreservesFiniteLimits F := preservesFiniteLimits_of_natIso hF_iso.symm
  have : PreservesFiniteColimits F := preservesFiniteColimits_of_natIso hF_iso.symm
  have hY0 : (mulXZeroNatTrans (K := K) n).app Y = 0 := by
    let eY : Y ≅ (mvPolynomialKoszulResidueObj K (n + 1)).shiftObj j :=
      (GradedModuleCat.shiftPowIso (mvPolynomialIntegerGrade K (n + 1)) j).app _
    refine (cancel_mono eY.hom).mp ?_
    rw [zero_comp]
    refine GradedModuleCat.hom_ext (LinearMap.ext fun (y : Y) ↦ ?_)
    change eY.hom.hom ((MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) K) • y) = 0
    rw [eY.hom.hom.map_smul]
    obtain ⟨a, ha⟩ :=
      Ideal.Quotient.mk_surjective (eY.hom.hom y : mvPolynomialKoszulResidueObj K (n + 1))
    change (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) K) •
      (eY.hom.hom y : mvPolynomialKoszulResidueObj K (n + 1)) = 0
    rw [← ha]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self (0 : Fin (n + 1)))))
  have hnat := Ext.mapExactFunctor_comp_mk₀_natTransApp α (mulXZeroNatTrans (K := K) n)
  rw [Ext.id_mapExactFunctor, hY0, Ext.mk₀_zero, Ext.comp_zero] at hnat
  exact hnat.symm

private noncomputable def polyExtendShiftDown {n : ℕ}
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) :
    (⨁ _ : ℕ, M) →ₗ[K] (⨁ _ : ℕ, M) :=
  DirectSum.toModule K ℕ (⨁ _ : ℕ, M) fun k ↦ match k with
    | 0 => 0
    | j + 1 => DirectSum.lof K ℕ (fun _ ↦ M) j

private theorem polyExtendShiftDown_apply {n : ℕ}
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) (w : ⨁ _ : ℕ, M) (j : ℕ) :
    polyExtendShiftDown M w j = w (j + 1) := by
  refine DirectSum.induction_on w (by simp) (fun m x ↦ ?_) (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂])
  cases m with
  | zero =>
    rw [← DirectSum.lof_eq_of K, polyExtendShiftDown, DirectSum.toModule_lof, DirectSum.lof_eq_of,
      LinearMap.zero_apply, DirectSum.zero_apply,
      DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ M) 0 (j + 1) x (Nat.succ_ne_zero j)]
  | succ m =>
    rw [← DirectSum.lof_eq_of K, polyExtendShiftDown, DirectSum.toModule_lof, DirectSum.lof_eq_of,
      DirectSum.lof_eq_of]
    by_cases hmj : m = j
    · subst hmj; simp
    · rw [DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ M) m j x (Ne.symm hmj),
        DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ M) (m + 1) (j + 1) x (by omega)]

/-- **Hyperplane-section pushforward invariance**: for every graded `MvPolynomial (Fin n) K`-module
`M`, viewing `M` as a graded `MvPolynomial (Fin (n + 1)) K`-module with `X 0` acting as `0`
preserves its Castelnuovo–Mumford regularity. -/
theorem castelnuovoMumfordReg_pushForwardEvalZeroObj {n : ℕ}
    (M : GradedModuleCat.{u} (mvPolynomialIntegerGrade K n)) :
    castelnuovoMumfordReg (pushForwardEvalZeroObj M) = castelnuovoMumfordReg M := by
  let R := MvPolynomial (Fin (n + 1)) K
  let TM := polyExtendObj M
  let ε : TM ⟶ pushForwardEvalZeroObj M :=
    GradedModuleCat.ofHom (M := TM) (N := pushForwardEvalZeroObj M)
      { toFun := fun u ↦ toPush (toSum u 0)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun a u ↦ by
          have hsmul (a : R) (w : ⨁ _ : ℕ, M) :
              polyExtendRingHom M a w 0 = mvPolynomialEvalZero K n a • w 0 := by
            induction a using MvPolynomial.induction_on generalizing w with
            | C c =>
              rw [show MvPolynomial.C c = MvPolynomial.rename Fin.succ (MvPolynomial.C c) by simp,
                polyExtendRingHom_rename_succ, polyExtendBaseAct_apply,
                mvPolynomialEvalZero_rename_succ]
            | add p q hp hq => simp [map_add, add_smul, hp, hq]
            | mul_X p i hp =>
              refine Fin.cases ?_ (fun j ↦ ?_) i
              · rw [map_mul, mul_apply_eq_comp, map_mul, mvPolynomialEvalZero_X_zero, mul_zero,
                  zero_smul]
                have hcomm : polyExtendRingHom M p (polyExtendRingHom M (MvPolynomial.X 0) w) =
                    polyExtendRingHom M (MvPolynomial.X 0) (polyExtendRingHom M p w) := by
                  change (polyExtendRingHom M p * polyExtendRingHom M (MvPolynomial.X 0)) w =
                    (polyExtendRingHom M (MvPolynomial.X 0) * polyExtendRingHom M p) w
                  rw [← map_mul, mul_comm, map_mul]
                rw [hcomm, polyExtendRingHom_X_zero, polyExtendShiftEnd_apply_zero]
              · rw [map_mul, mul_apply_eq_comp,
                  show (MvPolynomial.X j.succ : R) = MvPolynomial.rename Fin.succ (MvPolynomial.X j)
                    by simp,
                  polyExtendRingHom_rename_succ, hp, polyExtendBaseAct_apply, map_mul,
                  mvPolynomialEvalZero_rename_succ, mul_smul]
          exact hsmul a (toSum u) }
      (LinearMap.isHomogeneous_def.mpr fun p u hu ↦ by
        rw [add_zero]
        change toSum u ∈
          (InternalGrading.directSum (fun k : ℕ ↦ (M.shiftObj (k : ℤ)).grading)).piece p at hu
        rw [InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff] at hu
        change toSum u 0 ∈ M.grading.piece p
        simpa using (GradedModuleCat.mem_shiftObj_piece_iff ..).mp (hu 0))
  let S : ShortComplex (GradedModuleCat.{u} (mvPolynomialIntegerGrade K (n + 1))) :=
    ShortComplex.mk ((mulXZeroNatTrans (K := K) n).app TM) ε <|
      GradedModuleCat.hom_ext (LinearMap.ext fun u ↦ by
        change polyExtendRingHom M (MvPolynomial.X 0) (toSum u) 0 = 0
        rw [polyExtendRingHom_X_zero, polyExtendShiftEnd_apply_zero])
  have hS : S.ShortExact :=
    { exact := GradedModuleCat.exact_iff.mpr fun u ↦ by
        constructor
        · intro hu0
          refine ⟨ofSum (polyExtendShiftDown M (toSum u)), DFinsupp.ext fun k ↦ ?_⟩
          change polyExtendRingHom M (MvPolynomial.X 0) (polyExtendShiftDown M (toSum u)) k =
            toSum u k
          rw [polyExtendRingHom_X_zero]
          cases k with
          | zero =>
            rw [polyExtendShiftEnd_apply_zero]
            change (0 : M) = toPush (toSum u 0)
            exact hu0.symm
          | succ j => rw [polyExtendShiftEnd_apply_succ, polyExtendShiftDown_apply]
        · rintro ⟨v, hv⟩
          have h1 : ε.hom u = ε.hom (((mulXZeroNatTrans (K := K) n).app TM).hom v) :=
            congrArg ε.hom hv.symm
          rw [h1]
          change toPush (polyExtendRingHom M (MvPolynomial.X 0) (toSum v) 0) = 0
          rw [polyExtendRingHom_X_zero, polyExtendShiftEnd_apply_zero]; rfl
      mono_f := (GradedModuleCat.mono_iff_injective _).mpr fun u v huv ↦
        DFinsupp.ext fun k ↦ by
          have h := congrArg (fun w : polyExtendObj M ↦ toSum w (k + 1)) huv
          change polyExtendRingHom M (MvPolynomial.X 0) (toSum u) (k + 1) =
            polyExtendRingHom M (MvPolynomial.X 0) (toSum v) (k + 1) at h
          rwa [polyExtendRingHom_X_zero, polyExtendShiftEnd_apply_succ,
            polyExtendShiftEnd_apply_succ] at h
      epi_g := (GradedModuleCat.epi_iff_surjective _).mpr fun m ↦
        ⟨ofSum (DirectSum.of (fun _ : ℕ ↦ M) 0 (ofPush m)), by
          change toPush (DirectSum.of (fun _ : ℕ ↦ M) 0 (ofPush m) 0) = m
          rw [DirectSum.of_eq_same]; rfl⟩ }
  have hres_iso : (polyRestrictFunctor (K := K) n).obj (mvPolynomialKoszulResidueObj K (n + 1)) ≅
      mvPolynomialKoszulResidueObj K n := by
    let eK : mvPolynomialKoszulResidueObj K (n + 1) ≃ₗ[K] mvPolynomialKoszulResidueObj K n :=
      (mvPolynomialQuotientVarsAlgEquiv K (n + 1)).toLinearEquiv.trans
        (mvPolynomialQuotientVarsAlgEquiv K n).symm.toLinearEquiv
    have heK_smul (b : MvPolynomial (Fin n) K) (y : mvPolynomialKoszulResidueObj K (n + 1)) :
        eK (MvPolynomial.rename Fin.succ b • y) = b • eK y := by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hconst : MvPolynomial.constantCoeff (MvPolynomial.rename Fin.succ b) =
          MvPolynomial.constantCoeff b := by
        induction b using MvPolynomial.induction_on with
        | C _ => simp
        | add _ _ hp hq => simp [hp, hq]
        | mul_X _ _ hp => simp [hp]
      have hsmul_mk : MvPolynomial.rename Fin.succ b •
            Ideal.Quotient.mk (Ideal.span (Set.range (MvPolynomial.X : Fin (n + 1) → _))) a =
          Ideal.Quotient.mk _ (MvPolynomial.rename Fin.succ b * a) := rfl
      have heK_apply (z : mvPolynomialKoszulResidueObj K (n + 1)) :
          eK z = (mvPolynomialQuotientVarsAlgEquiv K n).symm
            ((mvPolynomialQuotientVarsAlgEquiv K (n + 1)) z) := rfl
      rw [hsmul_mk, heK_apply, heK_apply, mvPolynomialQuotientVarsAlgEquiv_mk,
        mvPolynomialQuotientVarsAlgEquiv_mk, map_mul, hconst,
        mvPolynomialQuotientVarsAlgEquiv_symm_apply,
        mvPolynomialQuotientVarsAlgEquiv_symm_apply, map_mul]
      change Ideal.Quotient.mk (Ideal.span (Set.range (MvPolynomial.X : Fin n → _)))
          (MvPolynomial.C (MvPolynomial.constantCoeff b) *
            MvPolynomial.C (MvPolynomial.constantCoeff a)) =
        Ideal.Quotient.mk (Ideal.span (Set.range (MvPolynomial.X : Fin n → _)))
          (b * MvPolynomial.C (MvPolynomial.constantCoeff a))
      rw [Ideal.Quotient.eq]
      have hker : MvPolynomial.C (MvPolynomial.constantCoeff b) - b ∈
          MvPolynomial.idealOfVars (Fin n) K := by
        rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker, map_sub,
          MvPolynomial.constantCoeff_C, sub_self]
      simpa [sub_mul] using Ideal.mul_mem_right _ _ hker
    refine GradedModuleCat.isoMk
      (M := (polyRestrictFunctor n).obj (mvPolynomialKoszulResidueObj K (n + 1)))
      (N := mvPolynomialKoszulResidueObj K n)
      { toFun := fun y ↦ eK y
        map_add' := fun x y ↦ eK.map_add x y
        map_smul' := fun b y ↦ heK_smul b y
        invFun := fun y ↦ eK.symm y
        left_inv := eK.left_inv
        right_inv := eK.right_inv }
      fun p y ↦ by
        change y ∈ (mvPolynomialKoszulResidueObj K (n + 1)).grading.piece p ↔
          eK y ∈ (mvPolynomialKoszulResidueObj K n).grading.piece p
        by_cases hp : p = 0
        · subst hp
          rw [GradedModuleCat.piece_eq_top_of_concentrated
              (fun _ hq ↦ mvPolynomialKoszulResidueObj_piece_eq_bot K n hq),
            GradedModuleCat.piece_eq_top_of_concentrated
              (fun _ hq ↦ mvPolynomialKoszulResidueObj_piece_eq_bot K (n + 1) hq)]
          exact iff_of_true trivial trivial
        · rw [mvPolynomialKoszulResidueObj_piece_eq_bot K n hp,
            mvPolynomialKoszulResidueObj_piece_eq_bot K (n + 1) hp]
          simp only [Submodule.mem_bot]
          exact (map_eq_zero_iff eK eK.injective).symm
  have hTM_ext (i : ℕ) (j : ℤ) :
      GradedExt.{u} (GradedModuleCat.shift (mvPolynomialIntegerGrade K (n + 1)))
        TM (mvPolynomialKoszulResidueObj K (n + 1)) i j ≃+
      GradedExt.{u} (GradedModuleCat.shift (mvPolynomialIntegerGrade K n))
        M (mvPolynomialKoszulResidueObj K n) i j := by
    let Y₁ := ((GradedModuleCat.shift (mvPolynomialIntegerGrade K (n + 1))) ^ j).functor.obj
      (mvPolynomialKoszulResidueObj K (n + 1))
    let Y₂ := ((GradedModuleCat.shift (mvPolynomialIntegerGrade K n)) ^ j).functor.obj
      (mvPolynomialKoszulResidueObj K n)
    have hYiso : (polyRestrictFunctor (K := K) n).obj Y₁ ≅ Y₂ :=
      (polyRestrictFunctor n).mapIso
        ((GradedModuleCat.shiftPowIso (mvPolynomialIntegerGrade K (n + 1)) j).app _) ≪≫
        GradedModuleCat.isoMk (LinearEquiv.refl _ _) (fun _ _ ↦ Iff.rfl) ≪≫
        (GradedModuleCat.shiftFunctor (𝒜 := mvPolynomialIntegerGrade K n) j).mapIso hres_iso ≪≫
        ((GradedModuleCat.shiftPowIso (mvPolynomialIntegerGrade K n) j).app _).symm
    exact ((polyExtendAdj (K := K) n).extEquiv (X := M) (Y := Y₁) (n := i)).trans
      (extAddEquivOfIso (Iso.refl M) hYiso i)
  have hreg_iff (r : WithBot ℤ) :
      IsCastelnuovoMumfordRegular (pushForwardEvalZeroObj M) r ↔
        IsCastelnuovoMumfordRegular M r := by
    refine ⟨fun h i j hlt ↦ (hTM_ext i j).toEquiv.subsingleton_congr.mp
        (subsingleton_of_forall_eq 0 fun x₂ ↦ ?_), fun h i j hlt ↦ ?_⟩
    · obtain ⟨x₃, rfl⟩ := Ext.contravariant_sequence_exact₂ hS _ x₂
        (precomp_mulXZero_ext_eq_zero TM i j x₂)
      rw [(h i j hlt).elim x₃ 0, Ext.comp_zero]
    · cases i with
      | zero =>
        have hsub₂ := (hTM_ext 0 j).toEquiv.subsingleton_congr.mpr (h 0 j hlt)
        have hinj := Ext.precomp_mk₀_injective_of_epi
          (((GradedModuleCat.shift (mvPolynomialIntegerGrade K (n + 1))) ^ j).functor.obj
            (mvPolynomialKoszulResidueObj K (n + 1))) S.g (hg := hS.epi_g)
        exact subsingleton_of_forall_eq 0 fun x₃ ↦ hinj (by
          change (Ext.mk₀ S.g).precomp _ (zero_add 0) x₃ =
            (Ext.mk₀ S.g).precomp _ (zero_add 0) 0
          rw [map_zero]; exact hsub₂.elim _ 0)
      | succ m =>
        have hsub₂ := (hTM_ext (m + 1) j).toEquiv.subsingleton_congr.mpr (h (m + 1) j hlt)
        have hsub₁ : Subsingleton (GradedExt.{u}
            (GradedModuleCat.shift (mvPolynomialIntegerGrade K (n + 1)))
            (TM.shiftObj 1) (mvPolynomialKoszulResidueObj K (n + 1)) m j) :=
          (gradedExtShiftObjAddEquiv TM _ 1 m j).toEquiv.subsingleton_congr.mpr
            ((hTM_ext m (j - 1)).toEquiv.subsingleton_congr.mpr
              (h m (j - 1) (by simpa [Nat.cast_succ, sub_sub, add_comm] using hlt)))
        exact subsingleton_of_forall_eq 0 fun x₃ ↦ by
          obtain ⟨x₁, rfl⟩ := Ext.contravariant_sequence_exact₃ hS _ x₃ (hsub₂.elim _ 0)
            (add_comm 1 m)
          rw [hsub₁.elim x₁ 0, Ext.comp_zero]
  exact eq_of_forall_ge_iff fun c ↦ by
    cases c with
    | top => simp
    | coe r => simp only [castelnuovoMumfordReg_le_coe_iff, hreg_iff]

/-- The image of a homogeneous ideal under `mvPolynomialEvalZero K n` is homogeneous. -/
theorem isHomogeneous_map_mvPolynomialEvalZero {n : ℕ}
    {I : Ideal (MvPolynomial (Fin (n + 1)) K)}
    (hI : I.IsHomogeneous (mvPolynomialIntegerGrade K (n + 1))) :
    (Ideal.map (mvPolynomialEvalZero K n).toRingHom I).IsHomogeneous
      (mvPolynomialIntegerGrade K n) := by
  classical
  have hgen : Ideal.map (mvPolynomialEvalZero K n).toRingHom I =
      Ideal.span (mvPolynomialEvalZero K n ''
        {a ∈ I | ∃ p : ℤ, a ∈ mvPolynomialIntegerGrade K (n + 1) p}) := by
    refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
    · rw [Ideal.map_le_iff_le_comap]; intro a ha
      rw [← DirectSum.sum_support_decompose (mvPolynomialIntegerGrade K (n + 1)) a, Ideal.mem_comap,
        map_sum]
      exact Submodule.sum_mem _ fun p _ ↦ Ideal.subset_span
        ⟨_, ⟨hI p ha, p, (DirectSum.decompose _ a p).2⟩, rfl⟩
    · rintro _ ⟨a, ⟨ha, _⟩, rfl⟩
      exact Ideal.mem_map_of_mem _ ha
  rw [hgen]
  refine Ideal.homogeneous_span (mvPolynomialIntegerGrade K n) _ ?_
  rintro _ ⟨_, ⟨_, p, hp⟩, rfl⟩
  exact ⟨p, mvPolynomialEvalZero_mem_grade hp⟩

/-- **Hyperplane section equality for quotients**: for any homogeneous ideal `I` of
`MvPolynomial (Fin (n + 1)) K`, `reg (R ⧸ (I ⊔ ⟨X 0⟩)) = reg (R' ⧸ I|_{X 0 = 0})`. -/
theorem castelnuovoMumfordReg_quotient_add_X_zero {n : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : (I ⊔ Ideal.span {MvPolynomial.X (0 : Fin (n + 1))}).IsHomogeneous
      (mvPolynomialIntegerGrade K (n + 1)))
    (hI₀ : (Ideal.map (mvPolynomialEvalZero K n).toRingHom I).IsHomogeneous
      (mvPolynomialIntegerGrade K n)) :
    castelnuovoMumfordReg (Ideal.quotientObj (I ⊔ Ideal.span {MvPolynomial.X 0}) hJ) =
      castelnuovoMumfordReg
        (Ideal.quotientObj (Ideal.map (mvPolynomialEvalZero K n).toRingHom I) hI₀) := by
  let R := MvPolynomial (Fin (n + 1)) K
  let R' := MvPolynomial (Fin n) K
  let J : Ideal R := I ⊔ Ideal.span {MvPolynomial.X 0}
  let I₀ : Ideal R' := Ideal.map (mvPolynomialEvalZero K n).toRingHom I
  have hker_to : J ≤ RingHom.ker
      ((Ideal.Quotient.mk I₀).comp (mvPolynomialEvalZero K n).toRingHom) :=
    sup_le (fun _ ha ↦ RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_map_of_mem _ ha)))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by simp)))
  let toRing : R ⧸ J →+* R' ⧸ I₀ := Ideal.Quotient.lift J
    ((Ideal.Quotient.mk I₀).comp (mvPolynomialEvalZero K n).toRingHom)
    (fun _ ha ↦ RingHom.mem_ker.mp (hker_to ha))
  have hker_inv : I₀ ≤ RingHom.ker
      ((Ideal.Quotient.mk J).comp (MvPolynomial.rename Fin.succ).toRingHom) :=
    Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, Ideal.Quotient.eq_zero_iff_mem]
      have hdiff : MvPolynomial.rename Fin.succ (mvPolynomialEvalZero K n a) - a ∈ J :=
        Ideal.mem_sup_right (mvPolynomialEvalZero_eq_zero_iff.mp (by simp))
      simpa using J.add_mem hdiff (Ideal.mem_sup_left ha)
  let invRing : R' ⧸ I₀ →+* R ⧸ J := Ideal.Quotient.lift I₀
    ((Ideal.Quotient.mk J).comp (MvPolynomial.rename Fin.succ).toRingHom)
    (fun _ ha ↦ RingHom.mem_ker.mp (hker_inv ha))
  have hleft : Function.LeftInverse invRing toRing := fun q ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk J (MvPolynomial.rename Fin.succ (mvPolynomialEvalZero K n a)) =
      Ideal.Quotient.mk J a
    rw [Ideal.Quotient.eq]
    exact Ideal.mem_sup_right (mvPolynomialEvalZero_eq_zero_iff.mp (by simp))
  have hright : Function.RightInverse invRing toRing := fun q ↦ by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk I₀ (mvPolynomialEvalZero K n (MvPolynomial.rename Fin.succ b)) =
      Ideal.Quotient.mk I₀ b
    rw [mvPolynomialEvalZero_rename_succ]
  let e : Ideal.quotientObj J hJ ≅ pushForwardEvalZeroObj (Ideal.quotientObj I₀ hI₀) :=
    GradedModuleCat.isoMk (M := Ideal.quotientObj J hJ)
      (N := pushForwardEvalZeroObj (Ideal.quotientObj I₀ hI₀))
      { toFun := fun q ↦ toPush (toRing q)
        invFun := fun q ↦ invRing (ofPush q)
        left_inv := hleft
        right_inv := hright
        map_add' := fun x y ↦ toRing.map_add x y
        map_smul' := fun a q ↦ by
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (q : R ⧸ J)
          have h1 : toRing (a • Ideal.Quotient.mk J b) =
              Ideal.Quotient.mk I₀ (mvPolynomialEvalZero K n (a * b)) := rfl
          change toRing (a • Ideal.Quotient.mk J b) =
            mvPolynomialEvalZero K n a • toRing (Ideal.Quotient.mk J b)
          rw [h1, map_mul]; rfl }
      fun p q ↦ by
        change q ∈ (Ideal.quotientObj J hJ).grading.piece p ↔
          toRing q ∈ (Ideal.quotientObj I₀ hI₀).grading.piece p
        rw [Ideal.mem_quotientObj_piece_iff, Ideal.mem_quotientObj_piece_iff]
        refine ⟨fun ⟨a, ha, haq⟩ ↦ ⟨mvPolynomialEvalZero K n a, mvPolynomialEvalZero_mem_grade ha,
            haq ▸ rfl⟩,
          fun ⟨b, hb, hbq⟩ ↦ ⟨MvPolynomial.rename Fin.succ b, rename_succ_mem_grade hb,
            hleft.injective (by
              rw [← hbq]
              change Ideal.Quotient.mk I₀
                (mvPolynomialEvalZero K n (MvPolynomial.rename Fin.succ b)) = Ideal.Quotient.mk I₀ b
              rw [mvPolynomialEvalZero_rename_succ])⟩⟩
  rw [castelnuovoMumfordReg_eq_of_iso e, castelnuovoMumfordReg_pushForwardEvalZeroObj]

end HyperplaneSection

end TauCeti

namespace Ideal

open TauCeti CategoryTheory

universe u

attribute [local instance] mvPolynomialIntegerGradedAlgebra

/-! ### 3. Hyperplane Section Equality for Homogeneous Ideals -/

section HyperplaneIdeal

variable {K : Type u} [Field K] {n : ℕ}

/-- **Hyperplane section equality for ideals**: for a homogeneous ideal `I` of
`MvPolynomial (Fin (n + 1)) K` whose hyperplane section `I|_{X 0 = 0}` is nonzero,
`reg (I ⊔ ⟨X 0⟩) = reg (I|_{X 0 = 0})`. -/
theorem castelnuovoMumfordReg_add_X_zero
    (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : (I ⊔ Ideal.span {MvPolynomial.X (0 : Fin (n + 1))}).IsHomogeneous
      (mvPolynomialIntegerGrade K (n + 1)))
    (hI₀ : (Ideal.map (mvPolynomialEvalZero K n).toRingHom I).IsHomogeneous
      (mvPolynomialIntegerGrade K n))
    (hne : Ideal.map (mvPolynomialEvalZero K n).toRingHom I ≠ ⊥) :
    Ideal.castelnuovoMumfordReg (I ⊔ Ideal.span {MvPolynomial.X 0}) hJ =
      Ideal.castelnuovoMumfordReg (Ideal.map (mvPolynomialEvalZero K n).toRingHom I) hI₀ := by
  let J : Ideal (MvPolynomial (Fin (n + 1)) K) := I ⊔ Ideal.span {MvPolynomial.X 0}
  let I₀ : Ideal (MvPolynomial (Fin n) K) := Ideal.map (mvPolynomialEvalZero K n).toRingHom I
  have hJbot : J ≠ ⊥ := fun h ↦ MvPolynomial.X_ne_zero (0 : Fin (n + 1)) <| by
    have hx : (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) K) ∈ J :=
      Ideal.mem_sup_right (Ideal.subset_span rfl)
    rwa [h] at hx
  by_cases hI₀top : I₀ = ⊤
  · have hJtop : J = ⊤ := (Ideal.eq_top_iff_one J).mpr <| by
      have hmem : ∀ b ∈ I₀, MvPolynomial.rename Fin.succ b ∈ J := fun b hb ↦
        Submodule.span_induction (p := fun b _ ↦ MvPolynomial.rename Fin.succ b ∈ J)
          (by rintro _ ⟨a, ha, rfl⟩
              have hd : MvPolynomial.rename Fin.succ (mvPolynomialEvalZero K n a) - a ∈ J :=
                Ideal.mem_sup_right (mvPolynomialEvalZero_eq_zero_iff.mp (by simp))
              simpa using J.add_mem hd (Ideal.mem_sup_left ha))
          (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact J.add_mem hx hy)
          (fun _ _ _ hx ↦ by rw [smul_eq_mul, map_mul]; exact J.mul_mem_left _ hx) hb
      simpa using hmem 1 ((Ideal.eq_top_iff_one I₀).mp hI₀top)
    have hreg_top {m : ℕ} {L : Ideal (MvPolynomial (Fin m) K)}
        (hL : L.IsHomogeneous (mvPolynomialIntegerGrade K m)) (hLt : L = ⊤) :
        Ideal.castelnuovoMumfordReg L hL = (((0 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
      have htop : (⊤ : Ideal (MvPolynomial (Fin m) K)).IsHomogeneous
          (mvPolynomialIntegerGrade K m) := fun _ _ ↦ by simp
      let e : GradedModuleCat.ofIdeal (mvPolynomialIntegerGrade K m) L hL ≅
          GradedModuleCat.ofIdeal (mvPolynomialIntegerGrade K m) ⊤ htop :=
        GradedModuleCat.isoMk (LinearEquiv.ofEq _ _ (by ext; simp [hLt])) fun _ _ ↦ by
          rw [GradedModuleCat.mem_ofIdeal_piece_iff, GradedModuleCat.mem_ofIdeal_piece_iff]; rfl
      rw [Ideal.castelnuovoMumfordReg_def, castelnuovoMumfordReg_eq_of_iso e,
        ← Ideal.castelnuovoMumfordReg_def, Ideal.castelnuovoMumfordReg_top]
    exact (hreg_top hJ hJtop).trans (hreg_top hI₀ hI₀top).symm
  · have hJtop : J ≠ ⊤ := fun h ↦ hI₀top <| (Ideal.eq_top_iff_one I₀).mpr <| by
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one J).mp h)
      have h1 := congrArg (mvPolynomialEvalZero K n) hab
      rw [map_add, map_one, mvPolynomialEvalZero_eq_zero_iff.mpr hb, add_zero] at h1
      rw [← h1]; exact Ideal.mem_map_of_mem _ ha
    rw [Ideal.castelnuovoMumfordReg_eq_quotient_add_one J hJ hJbot hJtop,
      Ideal.castelnuovoMumfordReg_eq_quotient_add_one I₀ hI₀ hne hI₀top,
      castelnuovoMumfordReg_quotient_add_X_zero I hJ hI₀]

/-- When the hyperplane section `I|_{X 0 = 0}` vanishes (`= ⊥`), the ideal `I ⊔ ⟨X 0⟩` has
Castelnuovo–Mumford regularity `1`. -/
theorem castelnuovoMumfordReg_add_X_zero_of_eq_bot
    (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : (I ⊔ Ideal.span {MvPolynomial.X (0 : Fin (n + 1))}).IsHomogeneous
      (mvPolynomialIntegerGrade K (n + 1)))
    (hI₀ : (Ideal.map (mvPolynomialEvalZero K n).toRingHom I).IsHomogeneous
      (mvPolynomialIntegerGrade K n))
    (hbot : Ideal.map (mvPolynomialEvalZero K n).toRingHom I = ⊥) :
    Ideal.castelnuovoMumfordReg (I ⊔ Ideal.span {MvPolynomial.X 0}) hJ =
      (((1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
  let J : Ideal (MvPolynomial (Fin (n + 1)) K) := I ⊔ Ideal.span {MvPolynomial.X 0}
  have hJbot : J ≠ ⊥ := fun h ↦ MvPolynomial.X_ne_zero (0 : Fin (n + 1)) <| by
    have hx : (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) K) ∈ J :=
      Ideal.mem_sup_right (Ideal.subset_span rfl)
    rwa [h] at hx
  have hJtop : J ≠ ⊤ := fun h ↦ one_ne_zero (α := MvPolynomial (Fin n) K) <| by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one J).mp h)
    have h1 := congrArg (mvPolynomialEvalZero K n) hab
    rw [map_add, map_one, mvPolynomialEvalZero_eq_zero_iff.mpr hb, add_zero] at h1
    have ha0 : mvPolynomialEvalZero K n a = 0 := by
      have hm := Ideal.mem_map_of_mem (mvPolynomialEvalZero K n).toRingHom ha
      rwa [hbot] at hm
    exact h1.symm.trans ha0
  rw [Ideal.castelnuovoMumfordReg_eq_quotient_add_one J hJ hJbot hJtop,
    castelnuovoMumfordReg_quotient_add_X_zero I hJ hI₀]
  let I₀ := Ideal.map (mvPolynomialEvalZero K n).toRingHom I
  let eR : (MvPolynomial (Fin n) K ⧸ I₀) ≃ₗ[MvPolynomial (Fin n) K] MvPolynomial (Fin n) K :=
    (Submodule.quotEquivOfEq I₀ ⊥ hbot).trans (Submodule.quotEquivOfEqBot ⊥ rfl)
  have hiso : Ideal.quotientObj I₀ hI₀ ≅
      GradedModuleCat.regular (𝒜 := mvPolynomialIntegerGrade K n) :=
    GradedModuleCat.isoMk eR fun p q ↦ by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [Ideal.mem_quotientObj_piece_iff, InternalGrading.ofDecomposition_piece]
      change (∃ a ∈ mvPolynomialIntegerGrade K n p, Ideal.Quotient.mk I₀ a = Ideal.Quotient.mk I₀ b)
        ↔ b ∈ mvPolynomialIntegerGrade K n p
      refine ⟨fun ⟨a, ha, hab⟩ ↦ ?_, fun hb ↦ ⟨b, hb, rfl⟩⟩
      have hdiff : a - b = 0 := by
        have hm : a - b ∈ Ideal.map (mvPolynomialEvalZero K n).toRingHom I :=
          (Submodule.Quotient.eq I₀).mp hab
        rwa [hbot] at hm
      rwa [sub_eq_zero.mp hdiff] at ha
  rw [castelnuovoMumfordReg_eq_of_iso hiso, castelnuovoMumfordReg_regular]; rfl

end HyperplaneIdeal

end Ideal
