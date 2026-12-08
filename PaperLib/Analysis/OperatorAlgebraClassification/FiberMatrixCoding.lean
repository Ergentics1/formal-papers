/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.FiberInjectivity
public import PaperLib.Analysis.OperatorAlgebraClassification.FiberMatrixUnits

import TauCeti.Analysis.VonNeumannAlgebra.Adjoin
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Borel Coding of Adapted Matrix-Unit Towers on Fibers

This module defines the Borel predicate `IsFiberAFDTowerMatrix sk x c` encoding an adapted
finite-dimensional matrix-unit tower generating `fiberAlg sk x`, proves its Borel measurability
`measurableSet_isFiberAFDTowerMatrix`, and reconstructs bounded fiber operators `fiberMatOp`
from Gram-bounded matrix coefficients.
-/

@[expose] public section

open scoped CompactlySupported ENNReal InnerProductSpace Topology
open Filter MeasureTheory TopologicalSpace

namespace VonNeumannAlgebra

section FiberMatrixOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

private lemma gramForm_sub_left' (G : ℕ → ℕ → ℂ) (f₁ f₂ g : ℕ →₀ ℂ) :
    gramForm G (f₁ - f₂) g = gramForm G f₁ g - gramForm G f₂ g := by
  simp_rw [gramForm_def]
  have e0 : ∑ i ∈ (f₁ - f₂).support, ∑ j ∈ g.support,
        star ((f₁ - f₂) i) * g j * G i j =
      ∑ i ∈ f₁.support ∪ f₂.support, ∑ j ∈ g.support,
        star ((f₁ - f₂) i) * g j * G i j :=
    Finset.sum_subset Finsupp.support_sub fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]
  have e1 : ∑ i ∈ f₁.support, ∑ j ∈ g.support, star (f₁ i) * g j * G i j =
      ∑ i ∈ f₁.support ∪ f₂.support, ∑ j ∈ g.support, star (f₁ i) * g j * G i j :=
    Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]
  have e2 : ∑ i ∈ f₂.support, ∑ j ∈ g.support, star (f₂ i) * g j * G i j =
      ∑ i ∈ f₁.support ∪ f₂.support, ∑ j ∈ g.support, star (f₂ i) * g j * G i j :=
    Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]
  rw [e0, e1, e2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs : ∀ h : ℕ →₀ ℂ,
      (∑ j ∈ g.support, star (h i) * g j * G i j) =
        star (h i) * ∑ j ∈ g.support, g j * G i j := fun h ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hs (f₁ - f₂), hs f₁, hs f₂, Finsupp.sub_apply, star_sub, sub_mul]

private lemma gramForm_add_left' (G : ℕ → ℕ → ℂ) (f₁ f₂ g : ℕ →₀ ℂ) :
    gramForm G (f₁ + f₂) g = gramForm G f₁ g + gramForm G f₂ g := by
  simp_rw [gramForm_def]
  have e0 : ∑ i ∈ (f₁ + f₂).support, ∑ j ∈ g.support,
        star ((f₁ + f₂) i) * g j * G i j =
      ∑ i ∈ f₁.support ∪ f₂.support, ∑ j ∈ g.support,
        star ((f₁ + f₂) i) * g j * G i j :=
    Finset.sum_subset Finsupp.support_add fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]
  have e1 : ∑ i ∈ f₁.support, ∑ j ∈ g.support, star (f₁ i) * g j * G i j =
      ∑ i ∈ f₁.support ∪ f₂.support, ∑ j ∈ g.support, star (f₁ i) * g j * G i j :=
    Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]
  have e2 : ∑ i ∈ f₂.support, ∑ j ∈ g.support, star (f₂ i) * g j * G i j =
      ∑ i ∈ f₁.support ∪ f₂.support, ∑ j ∈ g.support, star (f₂ i) * g j * G i j :=
    Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]
  rw [e0, e1, e2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs : ∀ h : ℕ →₀ ℂ,
      (∑ j ∈ g.support, star (h i) * g j * G i j) =
        star (h i) * ∑ j ∈ g.support, g j * G i j := fun h ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hs (f₁ + f₂), hs f₁, hs f₂, Finsupp.add_apply, star_add, add_mul]

private lemma gramForm_smul_left' (G : ℕ → ℕ → ℂ) (c : ℂ) (f g : ℕ →₀ ℂ) :
    gramForm G (c • f) g = star c * gramForm G f g := by
  simp_rw [gramForm_def]
  have hsm : (c • f).support ⊆ f.support := Finsupp.support_smul
  rw [Finset.sum_subset hsm (fun i _ hi ↦ by
    simp [Finsupp.notMem_support_iff.mp hi]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, star_mul']
  ring

/-- Cauchy-Schwarz bound on complex finitely supported vectors from rational test bound. -/
lemma gramForm_cs_of_cond {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {mat : ℕ → ℕ → ℂ}
    (h1 : ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm mat (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (f g : ℕ →₀ ℂ) :
    ‖gramForm mat f g‖ ≤ ‖fiberSpanVec sk x f‖ * ‖fiberSpanVec sk x g‖ := by
  have htL := (continuous_norm.pow 2).continuousAt.tendsto.comp
    (gramForm_approxRatFinsupp_tendsto mat f g)
  have htR1 := Complex.continuous_re.continuousAt.tendsto.comp
    (gramForm_approxRatFinsupp_tendsto (fiberKernel sk x) f f)
  have htR2 := Complex.continuous_re.continuousAt.tendsto.comp
    (gramForm_approxRatFinsupp_tendsto (fiberKernel sk x) g g)
  have hsq : ‖gramForm mat f g‖ ^ 2 ≤
      (gramForm (fiberKernel sk x) f f).re * (gramForm (fiberKernel sk x) g g).re :=
    le_of_tendsto_of_tendsto htL (htR1.mul htR2)
      (Eventually.of_forall fun k ↦ h1 (approxRatFinsupp f k) (approxRatFinsupp g k))
  have hf_norm : (gramForm (fiberKernel sk x) f f).re = ‖fiberSpanVec sk x f‖ ^ 2 := by
    change _ = ‖fiberSpanMap sk x f‖ ^ 2
    exact (norm_sq_fiberSpanMap hgood f).symm
  have hg_norm : (gramForm (fiberKernel sk x) g g).re = ‖fiberSpanVec sk x g‖ ^ 2 := by
    change _ = ‖fiberSpanMap sk x g‖ ^ 2
    exact (norm_sq_fiberSpanMap hgood g).symm
  rw [hf_norm, hg_norm, ← mul_pow] at hsq
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Dense-subspace linear functional on `fiberSubspace sk x` induced by matrix `mat`. -/
noncomputable def fiberMatDualPre {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {mat : ℕ → ℕ → ℂ}
    (h1 : ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm mat (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (f : ℕ →₀ ℂ) : fiberDenseSubmodule sk x →L[ℂ] ℂ :=
  let φ0 : fiberDenseSubmodule sk x →ₗ[ℂ] ℂ :=
    { toFun := fun u ↦ gramForm mat f (fiberSubWitness sk x u)
      map_add' := fun u₁ u₂ ↦ by
        have hsum : fiberSpanVec sk x (fiberSubWitness sk x (u₁ + u₂) -
            (fiberSubWitness sk x u₁ + fiberSubWitness sk x u₂)) = 0 := by
          ext1
          change fiberSpanMap sk x (fiberSubWitness sk x (u₁ + u₂) -
            (fiberSubWitness sk x u₁ + fiberSubWitness sk x u₂)) = 0
          rw [map_sub, map_add, fiberSpanMap_fiberSubWitness, fiberSpanMap_fiberSubWitness,
            fiberSpanMap_fiberSubWitness]
          simp [sub_self]
        have hbd := gramForm_cs_of_cond hgood h1 f
          (fiberSubWitness sk x (u₁ + u₂) -
            (fiberSubWitness sk x u₁ + fiberSubWitness sk x u₂))
        rw [hsum, norm_zero, mul_zero, norm_le_zero_iff] at hbd
        rw [gramForm_sub_right, gramForm_add_right, sub_eq_zero] at hbd
        exact hbd
      map_smul' := fun r u ↦ by
        have hsm : fiberSpanVec sk x (fiberSubWitness sk x (r • u) -
            r • fiberSubWitness sk x u) = 0 := by
          ext1
          change fiberSpanMap sk x (fiberSubWitness sk x (r • u) -
            r • fiberSubWitness sk x u) = 0
          rw [map_sub, map_smul, fiberSpanMap_fiberSubWitness, fiberSpanMap_fiberSubWitness]
          simp [sub_self]
        have hbd := gramForm_cs_of_cond hgood h1 f
          (fiberSubWitness sk x (r • u) - r • fiberSubWitness sk x u)
        rw [hsm, norm_zero, mul_zero, norm_le_zero_iff] at hbd
        rw [gramForm_sub_right, gramForm_smul_right, sub_eq_zero] at hbd
        exact hbd }
  φ0.mkContinuous ‖fiberSpanVec sk x f‖ fun u ↦ by
    have hnorm : ‖fiberSpanVec sk x (fiberSubWitness sk x u)‖ = ‖u‖ := by
      change ‖fiberSpanMap sk x (fiberSubWitness sk x u)‖ =
        ‖(u : lp (fun _ : ℕ ↦ ℂ) 2)‖
      rw [fiberSpanMap_fiberSubWitness]
    simpa [φ0, hnorm] using gramForm_cs_of_cond hgood h1 f (fiberSubWitness sk x u)

/-- Bounded linear functional on `fiberSubspace sk x` extending `fiberMatDualPre`. -/
noncomputable def fiberMatDual {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {mat : ℕ → ℕ → ℂ}
    (h1 : ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm mat (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (f : ℕ →₀ ℂ) : StrongDual ℂ (fiberSubspace sk x) :=
  (fiberMatDualPre hgood h1 f).extend (fiberDenseSubmodule sk x).subtypeL

private lemma fiberMatDual_apply_spanVec {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {mat : ℕ → ℕ → ℂ}
    (h1 : ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm mat (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (f g : ℕ →₀ ℂ) :
    fiberMatDual hgood h1 f (fiberSpanVec sk x g) = gramForm mat f g := by
  let u : fiberDenseSubmodule sk x :=
    ⟨fiberSpanVec sk x g, fiberSpanMap_mem_fiberFinSpan sk x g⟩
  have hui : IsUniformInducing (fiberDenseSubmodule sk x).subtypeL :=
    Isometry.isUniformInducing fun _ _ ↦ rfl
  have hsub : fiberSpanVec sk x (fiberSubWitness sk x u - g) = 0 := by
    ext1
    change fiberSpanMap sk x (fiberSubWitness sk x u - g) = 0
    rw [map_sub, fiberSpanMap_fiberSubWitness]
    change (fiberSpanMap sk x g) - fiberSpanMap sk x g = 0
    exact sub_self _
  have hbd := gramForm_cs_of_cond hgood h1 f (fiberSubWitness sk x u - g)
  rw [hsub, norm_zero, mul_zero, norm_le_zero_iff, gramForm_sub_right, sub_eq_zero] at hbd
  dsimp only [fiberMatDual]
  change (fiberMatDualPre hgood h1 f).extend (fiberDenseSubmodule sk x).subtypeL
    ((fiberDenseSubmodule sk x).subtypeL u) = _
  rw [ContinuousLinearMap.extend_eq _ (denseRange_fiberDenseSubmodule_subtype sk x) hui u]
  exact hbd

private lemma norm_fiberMatDual_le {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {mat : ℕ → ℕ → ℂ}
    (h1 : ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm mat (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (f : ℕ →₀ ℂ) :
    ‖fiberMatDual hgood h1 f‖ ≤ ‖fiberSpanVec sk x f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
  have hcont : Continuous fun v : fiberSubspace sk x ↦
      ‖fiberMatDual hgood h1 f v‖ - ‖fiberSpanVec sk x f‖ * ‖v‖ :=
    ((fiberMatDual hgood h1 f).continuous.norm).sub (continuous_const.mul continuous_norm)
  have hle0 : ∀ v : fiberSubspace sk x,
      ‖fiberMatDual hgood h1 f v‖ - ‖fiberSpanVec sk x f‖ * ‖v‖ ≤ 0 := fun v ↦ by
    refine DenseRange.induction_on (denseRange_fiberDenseSubmodule_subtype sk x) v
      (isClosed_le hcont continuous_const) fun u ↦ ?_
    obtain ⟨g, hg⟩ := exists_fiberSpanMap_eq_of_mem_fiberFinSpan sk x u.2
    have hu_eq : (fiberDenseSubmodule sk x).subtypeL u = fiberSpanVec sk x g := by
      ext1; exact hg.symm
    rw [hu_eq, fiberMatDual_apply_spanVec hgood h1 f g]
    exact sub_nonpos.mpr (gramForm_cs_of_cond hgood h1 f g)
  exact sub_nonpos.mp (hle0 w)

/-- Pre-operator on `fiberDenseSubmodule sk x` induced by `fiberMatDual`. -/
noncomputable def fiberMatOpPre {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {mat : ℕ → ℕ → ℂ}
    (h1 : ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm mat (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re) :
    fiberDenseSubmodule sk x →L[ℂ] fiberSubspace sk x :=
  let L : fiberDenseSubmodule sk x →ₗ[ℂ] fiberSubspace sk x :=
    { toFun := fun u ↦
        (InnerProductSpace.toDual ℂ (fiberSubspace sk x)).symm
          (fiberMatDual hgood h1 (fiberSubWitness sk x u))
      map_add' := fun u₁ u₂ ↦ by
        apply (InnerProductSpace.toDual ℂ (fiberSubspace sk x)).injective
        ext w
        simp only [LinearIsometryEquiv.apply_symm_apply, map_add, add_apply]
        refine DenseRange.induction_on (denseRange_fiberDenseSubmodule_subtype sk x) w
          (isClosed_eq (fiberMatDual hgood h1 _).continuous
            ((fiberMatDual hgood h1 _).continuous.add
              (fiberMatDual hgood h1 _).continuous)) fun v ↦ ?_
        obtain ⟨g, hg⟩ := exists_fiberSpanMap_eq_of_mem_fiberFinSpan sk x v.2
        have hv_eq : (fiberDenseSubmodule sk x).subtypeL v = fiberSpanVec sk x g := by
          ext1; exact hg.symm
        change (fiberMatDual hgood h1 _) _ =
          (fiberMatDual hgood h1 _) _ + (fiberMatDual hgood h1 _) _
        rw [hv_eq, fiberMatDual_apply_spanVec hgood h1,
          fiberMatDual_apply_spanVec hgood h1, fiberMatDual_apply_spanVec hgood h1]
        have hsum : fiberSpanVec sk x (fiberSubWitness sk x (u₁ + u₂) -
            (fiberSubWitness sk x u₁ + fiberSubWitness sk x u₂)) = 0 := by
          ext1
          change fiberSpanMap sk x (fiberSubWitness sk x (u₁ + u₂) -
            (fiberSubWitness sk x u₁ + fiberSubWitness sk x u₂)) = 0
          rw [map_sub, map_add, fiberSpanMap_fiberSubWitness, fiberSpanMap_fiberSubWitness,
            fiberSpanMap_fiberSubWitness]
          simp [sub_self]
        have hbd := gramForm_cs_of_cond hgood h1
          (fiberSubWitness sk x (u₁ + u₂) -
            (fiberSubWitness sk x u₁ + fiberSubWitness sk x u₂)) g
        rw [hsum, norm_zero, zero_mul, norm_le_zero_iff] at hbd
        rw [gramForm_sub_left', gramForm_add_left', sub_eq_zero] at hbd
        exact hbd
      map_smul' := fun r u ↦ by
        apply (InnerProductSpace.toDual ℂ (fiberSubspace sk x)).injective
        ext w
        have hsymm : (InnerProductSpace.toDual ℂ (fiberSubspace sk x))
            (r • (InnerProductSpace.toDual ℂ (fiberSubspace sk x)).symm
              (fiberMatDual hgood h1 (fiberSubWitness sk x u))) w =
            star r * fiberMatDual hgood h1 (fiberSubWitness sk x u) w := by
          change ⟪r • (InnerProductSpace.toDual ℂ (fiberSubspace sk x)).symm
            (fiberMatDual hgood h1 (fiberSubWitness sk x u)), w⟫_ℂ = _
          rw [inner_smul_left, InnerProductSpace.toDual_symm_apply]
          rfl
        simp only [LinearIsometryEquiv.apply_symm_apply, RingHom.id_apply]
        rw [hsymm]
        refine DenseRange.induction_on (denseRange_fiberDenseSubmodule_subtype sk x) w
          (isClosed_eq (fiberMatDual hgood h1 _).continuous
            (continuous_const.mul (fiberMatDual hgood h1 _).continuous)) fun v ↦ ?_
        obtain ⟨g, hg⟩ := exists_fiberSpanMap_eq_of_mem_fiberFinSpan sk x v.2
        have hv_eq : (fiberDenseSubmodule sk x).subtypeL v = fiberSpanVec sk x g := by
          ext1; exact hg.symm
        change (fiberMatDual hgood h1 _) _ = star r * (fiberMatDual hgood h1 _) _
        rw [hv_eq, fiberMatDual_apply_spanVec hgood h1, fiberMatDual_apply_spanVec hgood h1]
        have hsm : fiberSpanVec sk x (fiberSubWitness sk x (r • u) -
            r • fiberSubWitness sk x u) = 0 := by
          ext1
          change fiberSpanMap sk x (fiberSubWitness sk x (r • u) -
            r • fiberSubWitness sk x u) = 0
          rw [map_sub, map_smul, fiberSpanMap_fiberSubWitness, fiberSpanMap_fiberSubWitness]
          simp [sub_self]
        have hbd := gramForm_cs_of_cond hgood h1
          (fiberSubWitness sk x (r • u) - r • fiberSubWitness sk x u) g
        rw [hsm, norm_zero, zero_mul, norm_le_zero_iff] at hbd
        rw [gramForm_sub_left', gramForm_smul_left', sub_eq_zero] at hbd
        exact hbd }
  L.mkContinuous 1 fun u ↦ by
    rw [one_mul]
    change ‖(InnerProductSpace.toDual ℂ (fiberSubspace sk x)).symm
      (fiberMatDual hgood h1 (fiberSubWitness sk x u))‖ ≤ ‖u‖
    rw [LinearIsometryEquiv.norm_map]
    have hnorm : ‖fiberSpanVec sk x (fiberSubWitness sk x u)‖ = ‖u‖ := by
      change ‖fiberSpanMap sk x (fiberSubWitness sk x u)‖ =
        ‖(u : lp (fun _ : ℕ ↦ ℂ) 2)‖
      rw [fiberSpanMap_fiberSubWitness]
    exact (norm_fiberMatDual_le hgood h1 _).trans_eq hnorm

/-- Bounded operator on `fiberSubspace sk x` reconstructed from any Gram-bounded matrix `mat`. -/
noncomputable def fiberMatOp {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {mat : ℕ → ℕ → ℂ}
    (h1 : ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm mat (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re) :
    fiberSubspace sk x →L[ℂ] fiberSubspace sk x :=
  (fiberMatOpPre hgood h1).extend (fiberDenseSubmodule sk x).subtypeL

lemma inner_fiberMatOp_spanVec {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {mat : ℕ → ℕ → ℂ}
    (h1 : ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm mat (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (f g : ℕ →₀ ℂ) :
    ⟪fiberMatOp hgood h1 (fiberSpanVec sk x f), fiberSpanVec sk x g⟫_ℂ =
      gramForm mat f g := by
  let u : fiberDenseSubmodule sk x :=
    ⟨fiberSpanVec sk x f, fiberSpanMap_mem_fiberFinSpan sk x f⟩
  have hui : IsUniformInducing (fiberDenseSubmodule sk x).subtypeL :=
    Isometry.isUniformInducing fun _ _ ↦ rfl
  have hext : fiberMatOp hgood h1 (fiberSpanVec sk x f) =
      (InnerProductSpace.toDual ℂ (fiberSubspace sk x)).symm
        (fiberMatDual hgood h1 (fiberSubWitness sk x u)) := by
    dsimp only [fiberMatOp]
    change (fiberMatOpPre hgood h1).extend (fiberDenseSubmodule sk x).subtypeL
      ((fiberDenseSubmodule sk x).subtypeL u) = _
    rw [ContinuousLinearMap.extend_eq _ (denseRange_fiberDenseSubmodule_subtype sk x) hui u]
    rfl
  rw [hext, InnerProductSpace.toDual_symm_apply, fiberMatDual_apply_spanVec hgood h1]
  have hsub : fiberSpanVec sk x (fiberSubWitness sk x u - f) = 0 := by
    ext1
    change fiberSpanMap sk x (fiberSubWitness sk x u - f) = 0
    rw [map_sub, fiberSpanMap_fiberSubWitness]
    change (fiberSpanMap sk x f) - fiberSpanMap sk x f = 0
    exact sub_self _
  have hbd := gramForm_cs_of_cond hgood h1 (fiberSubWitness sk x u - f) g
  rw [hsub, norm_zero, zero_mul, norm_le_zero_iff] at hbd
  rw [gramForm_sub_left', sub_eq_zero] at hbd
  exact hbd

lemma inner_fiberMatOp_single {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {mat : ℕ → ℕ → ℂ}
    (h1 : ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm mat (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (m n : ℕ) :
    ⟪fiberMatOp hgood h1 (fiberSpanVec sk x (Finsupp.single m 1)),
      fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ = mat m n := by
  rw [inner_fiberMatOp_spanVec hgood h1, gramForm_single]

lemma norm_fiberMatOp_le {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {mat : ℕ → ℕ → ℂ}
    (h1 : ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm mat (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re) :
    ‖fiberMatOp hgood h1‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  rw [one_mul]
  have hcont : Continuous fun v : fiberSubspace sk x ↦ ‖fiberMatOp hgood h1 v‖ - ‖v‖ :=
    ((fiberMatOp hgood h1).continuous.norm).sub continuous_norm
  have hle0 : ∀ v : fiberSubspace sk x,
      ‖fiberMatOp hgood h1 v‖ - ‖v‖ ≤ 0 := fun v ↦ by
    refine DenseRange.induction_on (denseRange_fiberDenseSubmodule_subtype sk x) v
      (isClosed_le hcont continuous_const) fun u ↦ ?_
    obtain ⟨f, hf⟩ := exists_fiberSpanMap_eq_of_mem_fiberFinSpan sk x u.2
    have hu_eq : (fiberDenseSubmodule sk x).subtypeL u = fiberSpanVec sk x f := by
      ext1; exact hf.symm
    have hnorm : ‖fiberMatOp hgood h1 (fiberSpanVec sk x f)‖ ≤ ‖fiberSpanVec sk x f‖ := by
      dsimp only [fiberMatOp]
      let uf : fiberDenseSubmodule sk x :=
        ⟨fiberSpanVec sk x f, fiberSpanMap_mem_fiberFinSpan sk x f⟩
      have hui : IsUniformInducing (fiberDenseSubmodule sk x).subtypeL :=
        Isometry.isUniformInducing fun _ _ ↦ rfl
      have hext : (fiberMatOpPre hgood h1).extend (fiberDenseSubmodule sk x).subtypeL
            (fiberSpanVec sk x f) =
          (InnerProductSpace.toDual ℂ (fiberSubspace sk x)).symm
            (fiberMatDual hgood h1 (fiberSubWitness sk x uf)) := by
        change (fiberMatOpPre hgood h1).extend (fiberDenseSubmodule sk x).subtypeL
          ((fiberDenseSubmodule sk x).subtypeL uf) = _
        rw [ContinuousLinearMap.extend_eq _ (denseRange_fiberDenseSubmodule_subtype sk x) hui uf]
        rfl
      rw [hext, LinearIsometryEquiv.norm_map]
      have hsub_eq : ‖fiberSpanVec sk x (fiberSubWitness sk x uf)‖ =
          ‖fiberSpanVec sk x f‖ := by
        change ‖fiberSpanMap sk x (fiberSubWitness sk x uf)‖ = ‖fiberSpanMap sk x f‖
        rw [fiberSpanMap_fiberSubWitness]
        rfl
      exact (norm_fiberMatDual_le hgood h1 _).trans_eq hsub_eq
    rw [hu_eq]
    exact sub_nonpos.mpr hnorm
  exact sub_nonpos.mp (hle0 w)

end FiberMatrixOperator

section FiberTowerCoding

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

/-- Column index in row `0` storing `R n`. -/
def codeR (n : ℕ) : ℕ := 4 * n

/-- Column index in row `0` storing `d n r`. -/
def codeD (n r : ℕ) : ℕ := 4 * Nat.pair n r + 1

/-- Column index in row `0` storing the `{0, 1}` inclusion indicator `incl n r i j s a b`. -/
def codeIncl (n r i j s a b : ℕ) : ℕ :=
  4 * Nat.pair n (Nat.pair (Nat.pair r (Nat.pair i j)) (Nat.pair s (Nat.pair a b))) + 2

/-- Row index (`≥ 1`) storing `⟪e_{n, r, i, j} v_m, v_l⟫_ℂ` in `c (rowMat n r i j m) l`. -/
def rowMat (n r i j m : ℕ) : ℕ :=
  Nat.pair n (Nat.pair r (Nat.pair i (Nat.pair j m))) + 1

/-- Matrix entry extracted from `c : ℕ → ℕ → ℂ` for level `n` matrix unit `(r, i, j)`. -/
def matEntry (c : ℕ → ℕ → ℂ) (n r i j m l : ℕ) : ℂ :=
  c (rowMat n r i j m) l

/-- Pairing code for a matrix-unit triple `(r, i, j)`. -/
def triCode (r i j : ℕ) : ℕ := Nat.pair r (Nat.pair i j)

theorem codeR_def (n : ℕ) : codeR n = 4 * n := rfl

@[simp] theorem codeR_zero : codeR 0 = 0 := rfl

theorem codeD_def (n r : ℕ) : codeD n r = 4 * Nat.pair n r + 1 := rfl

theorem codeIncl_def (n r i j s a b : ℕ) : codeIncl n r i j s a b =
    4 * Nat.pair n (Nat.pair (Nat.pair r (Nat.pair i j)) (Nat.pair s (Nat.pair a b))) + 2 := rfl

theorem matEntry_def (c : ℕ → ℕ → ℂ) (n r i j m l : ℕ) :
    matEntry c n r i j m l = c (rowMat n r i j m) l := rfl

theorem triCode_def (r i j : ℕ) : triCode r i j = Nat.pair r (Nat.pair i j) := rfl

private lemma codeR_ne_codeD (n n' r : ℕ) : codeR n ≠ codeD n' r := by
  dsimp only [codeR, codeD]; omega

private lemma codeR_ne_codeIncl (n n' r i j s a b : ℕ) :
    codeR n ≠ codeIncl n' r i j s a b := by
  dsimp only [codeR, codeIncl]; omega

private lemma codeD_ne_codeIncl (n r n' r' i j s a b : ℕ) :
    codeD n r ≠ codeIncl n' r' i j s a b := by
  dsimp only [codeD, codeIncl]; omega

private lemma codeR_inj {n₁ n₂ : ℕ} (h : codeR n₁ = codeR n₂) : n₁ = n₂ := by
  dsimp only [codeR] at h; omega

private lemma codeD_inj {n₁ r₁ n₂ r₂ : ℕ} (h : codeD n₁ r₁ = codeD n₂ r₂) :
    n₁ = n₂ ∧ r₁ = r₂ := by
  dsimp only [codeD] at h
  have hp : Nat.pair n₁ r₁ = Nat.pair n₂ r₂ := by omega
  have hu := congrArg Nat.unpair hp
  simpa only [Nat.unpair_pair] using Prod.ext_iff.mp hu

private lemma codeIncl_inj
    {n₁ r₁ i₁ j₁ s₁ a₁ b₁ n₂ r₂ i₂ j₂ s₂ a₂ b₂ : ℕ}
    (h : codeIncl n₁ r₁ i₁ j₁ s₁ a₁ b₁ =
      codeIncl n₂ r₂ i₂ j₂ s₂ a₂ b₂) :
    n₁ = n₂ ∧ r₁ = r₂ ∧ i₁ = i₂ ∧ j₁ = j₂ ∧
      s₁ = s₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  dsimp only [codeIncl] at h
  have hp : Nat.pair n₁ (Nat.pair (Nat.pair r₁ (Nat.pair i₁ j₁))
        (Nat.pair s₁ (Nat.pair a₁ b₁))) =
      Nat.pair n₂ (Nat.pair (Nat.pair r₂ (Nat.pair i₂ j₂))
        (Nat.pair s₂ (Nat.pair a₂ b₂))) := by
    omega
  have h1 := Prod.ext_iff.mp (by simpa only [Nat.unpair_pair] using congrArg Nat.unpair hp)
  have h2 := Prod.ext_iff.mp (by simpa only [Nat.unpair_pair] using congrArg Nat.unpair h1.2)
  have h3 := Prod.ext_iff.mp (by simpa only [Nat.unpair_pair] using congrArg Nat.unpair h2.1)
  have h4 := Prod.ext_iff.mp (by simpa only [Nat.unpair_pair] using congrArg Nat.unpair h3.2)
  have h5 := Prod.ext_iff.mp (by simpa only [Nat.unpair_pair] using congrArg Nat.unpair h2.2)
  have h6 := Prod.ext_iff.mp (by simpa only [Nat.unpair_pair] using congrArg Nat.unpair h5.2)
  exact ⟨h1.1, h3.1, h4.1, h4.2, h5.1, h6.1, h6.2⟩

private lemma rowMat_pos (n r i j m : ℕ) : 0 < rowMat n r i j m :=
  Nat.succ_pos _

private lemma rowMat_inj {n₁ r₁ i₁ j₁ m₁ n₂ r₂ i₂ j₂ m₂ : ℕ}
    (h : rowMat n₁ r₁ i₁ j₁ m₁ = rowMat n₂ r₂ i₂ j₂ m₂) :
    n₁ = n₂ ∧ r₁ = r₂ ∧ i₁ = i₂ ∧ j₁ = j₂ ∧ m₁ = m₂ := by
  dsimp only [rowMat] at h
  have hp : Nat.pair n₁ (Nat.pair r₁ (Nat.pair i₁ (Nat.pair j₁ m₁))) =
      Nat.pair n₂ (Nat.pair r₂ (Nat.pair i₂ (Nat.pair j₂ m₂))) := by omega
  have h1 := Prod.ext_iff.mp (by simpa only [Nat.unpair_pair] using congrArg Nat.unpair hp)
  have h2 := Prod.ext_iff.mp (by simpa only [Nat.unpair_pair] using congrArg Nat.unpair h1.2)
  have h3 := Prod.ext_iff.mp (by simpa only [Nat.unpair_pair] using congrArg Nat.unpair h2.2)
  have h4 := Prod.ext_iff.mp (by simpa only [Nat.unpair_pair] using congrArg Nat.unpair h3.2)
  exact ⟨h1.1, h2.1, h3.1, h4.1, h4.2⟩

/-- Borel matrix characterization of an adapted matrix-unit tower generating `fiberAlg sk x`. -/
def IsFiberAFDTowerMatrix (sk : CountableSkeleton H N) (x : CantorSpace)
    (c : ℕ → ℕ → ℂ) : Prop :=
  (∀ n : ℕ, ∃ R : ℕ, 1 ≤ R ∧ c 0 (codeR n) = (R : ℂ)) ∧
  (∀ n r : ℕ, ∃ d : ℕ, 1 ≤ d ∧ c 0 (codeD n r) = (d : ℂ)) ∧
  (∀ n r i j s a b : ℕ,
    c 0 (codeIncl n r i j s a b) = 0 ∨ c 0 (codeIncl n r i j s a b) = 1) ∧
  (∀ n r i j : ℕ, ∀ f g : ℕ →₀ ℚ × ℚ,
    ‖gramForm (matEntry c n r i j) (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
      (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
        (ratToComplexFinsupp f)).re *
      (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
        (ratToComplexFinsupp g)).re) ∧
  (∀ n r i j m l : ℕ, matEntry c n r i j m l = star (matEntry c n r j i l m)) ∧
  (∀ (n R : ℕ) (d : Fin R → ℕ), c 0 (codeR n) = (R : ℂ) →
    (∀ r : Fin R, c 0 (codeD n r) = (d r : ℂ)) →
      ∀ (r₁ r₂ : Fin R) (i₁ : Fin (d r₁)) (j₁ : Fin (d r₁))
        (i₂ : Fin (d r₂)) (j₂ : Fin (d r₂)) (m l res : ℕ), ∃ K : ℕ, ∀ K' ≥ K,
        ‖(∑ k ∈ Finset.range K',
            gramForm (matEntry c n r₂ i₂ j₂) (Finsupp.single m 1)
              (gramBasis (fiberKernel sk x) k) *
            star (gramForm (matEntry c n r₁ j₁ i₁) (Finsupp.single l 1)
              (gramBasis (fiberKernel sk x) k))) -
          (if r₁.1 = r₂.1 ∧ j₁.1 = i₂.1 then matEntry c n r₁ i₁ j₂ m l else 0)‖ <
          (res + 1 : ℝ)⁻¹) ∧
  (∀ (n R : ℕ) (d : Fin R → ℕ), c 0 (codeR n) = (R : ℂ) →
    (∀ r : Fin R, c 0 (codeD n r) = (d r : ℂ)) →
      ∀ m l : ℕ,
        (∑ r : Fin R, ∑ i : Fin (d r), matEntry c n r i i m l) = fiberKernel sk x m l) ∧
  (∀ (n R₁ R₂ : ℕ) (d₁ : Fin R₁ → ℕ) (d₂ : Fin R₂ → ℕ),
    c 0 (codeR n) = (R₁ : ℂ) → c 0 (codeR (n + 1)) = (R₂ : ℂ) →
    (∀ r : Fin R₁, c 0 (codeD n r) = (d₁ r : ℂ)) →
    (∀ s : Fin R₂, c 0 (codeD (n + 1) s) = (d₂ s : ℂ)) →
      ∀ (r : Fin R₁) (i j : Fin (d₁ r)) (m l : ℕ),
        matEntry c n r i j m l =
          ∑ s : Fin R₂, ∑ a : Fin (d₂ s), ∑ b : Fin (d₂ s),
            c 0 (codeIncl n r i j s a b) * matEntry c (n + 1) s a b m l) ∧
  (∀ (n R : ℕ) (d : Fin R → ℕ), c 0 (codeR n) = (R : ℂ) →
    (∀ r : Fin R, c 0 (codeD n r) = (d r : ℂ)) →
      ∀ (r : Fin R) (i j : Fin (d r)) (M res : ℕ), ∃ a : ℕ,
        (∀ f : ℕ →₀ ℚ × ℚ,
          (gramForm (fiberKernel sk x)
            ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))
            ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))).re ≤
            4 * (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
              (ratToComplexFinsupp f)).re) ∧
        (∀ m < M,
          (fiberKernel sk x (sk.actIdx a m) (sk.actIdx a m)).re -
            2 * (matEntry c n r i j m (sk.actIdx a m)).re +
            (matEntry c n r j j m m).re < (res + 1 : ℝ)⁻¹)) ∧
  (∀ k M res : ℕ, ∃ (n R : ℕ) (d : Fin R → ℕ) (q : ℕ →₀ ℚ × ℚ),
    c 0 (codeR n) = (R : ℂ) ∧
    (∀ r : Fin R, c 0 (codeD n r) = (d r : ℂ)) ∧
    (∀ f : ℕ →₀ ℚ × ℚ,
      (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r), ∑ j' : Fin (d r),
        star (complexRat (q (triCode r i j))) * complexRat (q (triCode r i j')) *
          gramForm (matEntry c n r j' j) (ratToComplexFinsupp f)
            (ratToComplexFinsupp f)).re ≤
        4 * (‖sk.a₀ k‖ + 1) ^ 2 *
          (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
            (ratToComplexFinsupp f)).re) ∧
    (∀ m < M,
      (fiberKernel sk x (sk.actIdx k m) (sk.actIdx k m)).re -
        2 * (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r),
          star (complexRat (q (triCode r i j))) *
            matEntry c n r i j m (sk.actIdx k m)).re +
        (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r), ∑ j' : Fin (d r),
          star (complexRat (q (triCode r i j))) *
            complexRat (q (triCode r i j')) *
            matEntry c n r j' j m m).re < (res + 1 : ℝ)⁻¹))

private lemma countable_finsupp_rat_pair : Countable (ℕ →₀ ℚ × ℚ) := by
  refine Function.Injective.countable
    (f := fun f : ℕ →₀ ℚ × ℚ ↦ (f.support.sort (· ≤ ·)).map fun n ↦ (n, f n)) ?_
  intro f g hfg
  dsimp only at hfg
  have hmem : ∀ n : ℕ,
      (n ∈ f.support → f n = g n) ∧ (n ∈ g.support → g n = f n) := fun n ↦ by
    refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
    · have h1 : (n, f n) ∈ (f.support.sort (· ≤ ·)).map fun k ↦ (k, f k) :=
        List.mem_map.mpr ⟨n, (Finset.mem_sort (· ≤ ·)).mpr hn, rfl⟩
      rw [hfg] at h1
      obtain ⟨k, _, hk⟩ := List.mem_map.mp h1
      obtain ⟨rfl, hval⟩ := Prod.mk.inj hk
      exact hval.symm
    · have h1 : (n, g n) ∈ (g.support.sort (· ≤ ·)).map fun k ↦ (k, g k) :=
        List.mem_map.mpr ⟨n, (Finset.mem_sort (· ≤ ·)).mpr hn, rfl⟩
      rw [← hfg] at h1
      obtain ⟨k, _, hk⟩ := List.mem_map.mp h1
      obtain ⟨rfl, hval⟩ := Prod.mk.inj hk
      exact hval.symm
  ext n
  · by_cases hnf : n ∈ f.support
    · exact congrArg Prod.fst ((hmem n).1 hnf)
    · by_cases hng : n ∈ g.support
      · exact congrArg Prod.fst ((hmem n).2 hng).symm
      · simp [Finsupp.notMem_support_iff.mp hnf, Finsupp.notMem_support_iff.mp hng]
  · by_cases hnf : n ∈ f.support
    · exact congrArg Prod.snd ((hmem n).1 hnf)
    · by_cases hng : n ∈ g.support
      · exact congrArg Prod.snd ((hmem n).2 hng).symm
      · simp [Finsupp.notMem_support_iff.mp hnf, Finsupp.notMem_support_iff.mp hng]

private lemma countable_finShape : Countable (Σ R : ℕ, (Fin R → ℕ)) :=
  inferInstance

private lemma gramRem_apply_eq_zero_of_lt' {G : ℕ → ℕ → ℂ} :
    ∀ n i : ℕ, n < i → (gramRem G n) i = 0 ∧ (gramBasis G n) i = 0 := by
  have hstrong : ∀ N : ℕ, ∀ n ≤ N, ∀ i : ℕ, n < i →
      (gramRem G n) i = 0 ∧ (gramBasis G n) i = 0 := by
    intro N
    induction N with
    | zero =>
        intro n hn i hi
        obtain rfl : n = 0 := Nat.le_zero.mp hn
        have hrem : (gramRem G 0) i = 0 := by simp [gramRem_def, (Nat.ne_of_lt hi).symm]
        refine ⟨hrem, ?_⟩
        rw [gramBasis_eq]; split_ifs <;> simp [hrem]
    | succ N ih =>
        intro n hn i hi
        rcases Nat.le_succ_iff.mp hn with hn' | rfl
        · exact ih n hn' i hi
        · have hrem : (gramRem G (N + 1)) i = 0 := by
            rw [gramRem_def]
            have hsum : (∑ k ∈ Finset.range (N + 1),
                gramForm G (gramBasis G k) (Finsupp.single (N + 1) 1) • gramBasis G k) i =
                ∑ k ∈ Finset.range (N + 1),
                  (gramForm G (gramBasis G k) (Finsupp.single (N + 1) 1) •
                    gramBasis G k) i :=
              map_sum (Finsupp.applyAddHom (ι := ℕ) (M := ℂ) i) _ _
            rw [Finsupp.sub_apply, Finsupp.single_apply,
              ite_eq_right_iff.mpr fun h ↦ by omega, zero_sub, neg_eq_zero, hsum]
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            change (gramForm G (gramBasis G k) (Finsupp.single (N + 1) 1) • gramBasis G k) i = 0
            rw [Finsupp.smul_apply, smul_eq_mul, (ih k hk_le i (by omega)).2, mul_zero]
          refine ⟨hrem, ?_⟩
          rw [gramBasis_eq]; split_ifs <;> simp [hrem]
  exact fun n ↦ hstrong n n le_rfl

private lemma measurable_gramForm_mat_fst (sk : CountableSkeleton H N)
    (n r i j k m : ℕ) :
    Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦
      gramForm (matEntry p.2 n r i j) (Finsupp.single m 1)
        (gramBasis (fiberKernel sk p.1) k)) := by
  have heq : (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦
      gramForm (matEntry p.2 n r i j) (Finsupp.single m 1)
        (gramBasis (fiberKernel sk p.1) k)) = fun p ↦
        ∑ b ∈ Finset.range (k + 1),
          (gramBasis (fiberKernel sk p.1) k) b * matEntry p.2 n r i j m b := by
    ext p
    rw [gramForm_eq_sum_range (matEntry p.2 n r i j) _ _ (N := max (k + 1) (m + 1))
      (fun a ha ↦ by
        have ham := Finsupp.support_single_subset ha
        rw [Finset.mem_singleton] at ham; omega)
      (fun b hb ↦ by
        by_contra hlt
        exact Finsupp.mem_support_iff.mp hb
          ((gramRem_apply_eq_zero_of_lt' k b (by omega)).2))]
    have hsum : ∀ a ∈ Finset.range (max (k + 1) (m + 1)),
        (∑ b ∈ Finset.range (max (k + 1) (m + 1)),
          star ((Finsupp.single m (1 : ℂ)) a) * (gramBasis (fiberKernel sk p.1) k) b *
            matEntry p.2 n r i j a b) =
          if a = m then
            ∑ b ∈ Finset.range (k + 1),
              (gramBasis (fiberKernel sk p.1) k) b * matEntry p.2 n r i j m b
          else 0 := fun a _ ↦ by
      by_cases ham : a = m
      · subst ham
        simp only [↓reduceIte, Finsupp.single_eq_same, star_one, one_mul]
        refine (Finset.sum_subset (Finset.range_mono (le_max_left (k + 1) (a + 1)))
          (fun b _ hb ↦ ?_)).symm
        rw [Finset.mem_range] at hb
        simp [(gramRem_apply_eq_zero_of_lt' k b (by omega)).2]
      · simp [ham]
    rw [Finset.sum_congr rfl hsum, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h]
  rw [heq]
  refine Finset.measurable_sum _ fun b _ ↦ ?_
  have hm_b : Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦
      (gramBasis (fiberKernel sk p.1) k) b) :=
    ((measurable_gramBasis_coord (fiberKernel sk) (measurable_fiberKernel sk) k).1 b).comp
      measurable_fst
  have hm_m : Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦
      matEntry p.2 n r i j m b) :=
    (measurable_pi_apply b).comp ((measurable_pi_apply (rowMat n r i j m)).comp measurable_snd)
  exact hm_b.mul hm_m

private lemma measurableSet_tower_discrete :
    MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
      (∀ n : ℕ, ∃ R : ℕ, 1 ≤ R ∧ p.2 0 (codeR n) = (R : ℂ)) ∧
      (∀ n r : ℕ, ∃ d : ℕ, 1 ≤ d ∧ p.2 0 (codeD n r) = (d : ℂ)) ∧
      (∀ n r i j s a b : ℕ,
        p.2 0 (codeIncl n r i j s a b) = 0 ∨ p.2 0 (codeIncl n r i j s a b) = 1)} := by
  have hm0 : ∀ col : ℕ,
      Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦ p.2 0 col) :=
    fun col ↦ (measurable_pi_apply col).comp ((measurable_pi_apply 0).comp measurable_snd)
  have h1 : MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
      ∀ n : ℕ, ∃ R : ℕ, 1 ≤ R ∧ p.2 0 (codeR n) = (R : ℂ)} := by
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun n ↦ ?_
    rw [Set.ofPred_exists]; refine MeasurableSet.iUnion fun R ↦ ?_
    by_cases hR : 1 ≤ R
    · simp only [hR, true_and]; exact measurableSet_eq_fun (hm0 (codeR n)) measurable_const
    · simp [hR]
  have h2 : MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
      ∀ n r : ℕ, ∃ d : ℕ, 1 ≤ d ∧ p.2 0 (codeD n r) = (d : ℂ)} := by
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun n ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun r ↦ ?_
    rw [Set.ofPred_exists]; refine MeasurableSet.iUnion fun d ↦ ?_
    by_cases hd : 1 ≤ d
    · simp only [hd, true_and]; exact measurableSet_eq_fun (hm0 (codeD n r)) measurable_const
    · simp [hd]
  have h3 : MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
      ∀ n r i j s a b : ℕ,
        p.2 0 (codeIncl n r i j s a b) = 0 ∨ p.2 0 (codeIncl n r i j s a b) = 1} := by
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun n ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun r ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun i ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun j ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun s ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun a ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun b ↦ ?_
    rw [Set.ofPred_or]
    exact (measurableSet_eq_fun (hm0 _) measurable_const).union
      (measurableSet_eq_fun (hm0 _) measurable_const)
  rw [Set.ofPred_and, Set.ofPred_and]
  exact h1.inter (h2.inter h3)

private lemma measurableSet_tower_cs_star (sk : CountableSkeleton H N) :
    MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
      (∀ n r i j : ℕ, ∀ f g : ℕ →₀ ℚ × ℚ,
        ‖gramForm (matEntry p.2 n r i j)
          (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
          (gramForm (fiberKernel sk p.1) (ratToComplexFinsupp f)
            (ratToComplexFinsupp f)).re *
          (gramForm (fiberKernel sk p.1) (ratToComplexFinsupp g)
            (ratToComplexFinsupp g)).re) ∧
      (∀ n r i j m l : ℕ, matEntry p.2 n r i j m l = star (matEntry p.2 n r j i l m))} := by
  have hm_m : ∀ n r i j m l : ℕ,
      Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦ matEntry p.2 n r i j m l) :=
    fun n r i j m l ↦ (measurable_pi_apply l).comp
      ((measurable_pi_apply (rowMat n r i j m)).comp measurable_snd)
  have hm_gf : ∀ n r i j : ℕ, ∀ f g : ℕ →₀ ℂ,
      Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦
        gramForm (matEntry p.2 n r i j) f g) := fun n r i j f g ↦ by
    simp_rw [gramForm_def]
    refine Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦ ?_
    exact measurable_const.mul (hm_m n r i j a b)
  have hm_gf_k : ∀ f g : ℕ →₀ ℂ,
      Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦
        gramForm (fiberKernel sk p.1) f g) := fun f g ↦
    (measurable_gramForm_of_measurable (fiberKernel sk)
      (measurable_fiberKernel sk) f g).comp measurable_fst
  have h1 : MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
      ∀ n r i j : ℕ, ∀ f g : ℕ →₀ ℚ × ℚ,
        ‖gramForm (matEntry p.2 n r i j)
          (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
          (gramForm (fiberKernel sk p.1) (ratToComplexFinsupp f)
            (ratToComplexFinsupp f)).re *
          (gramForm (fiberKernel sk p.1) (ratToComplexFinsupp g)
            (ratToComplexFinsupp g)).re} := by
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun n ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun r ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun i ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun j ↦ ?_
    rw [Set.ofPred_forall]
    refine @MeasurableSet.iInter _ (ℕ →₀ ℚ × ℚ) _
      countable_finsupp_rat_pair _ fun f ↦ ?_
    rw [Set.ofPred_forall]
    refine @MeasurableSet.iInter _ (ℕ →₀ ℚ × ℚ) _ countable_finsupp_rat_pair _ fun g ↦
      measurableSet_le ?_ ?_
    · exact ((hm_gf n r i j _ _).norm).pow_const 2
    · exact (Complex.continuous_re.measurable.comp (hm_gf_k _ _)).mul
        (Complex.continuous_re.measurable.comp (hm_gf_k _ _))
  have h2 : MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
      ∀ n r i j m l : ℕ, matEntry p.2 n r i j m l = star (matEntry p.2 n r j i l m)} := by
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun n ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun r ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun i ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun j ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun m ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun l ↦ ?_
    exact measurableSet_eq_fun (hm_m n r i j m l)
      (continuous_star.measurable.comp (hm_m n r j i l m))
  rw [Set.ofPred_and]
  exact h1.inter h2

private lemma measurableSet_shapeGuard {R : ℕ} (n : ℕ) (d : Fin R → ℕ) :
    MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
      p.2 0 (codeR n) = (R : ℂ) ∧ ∀ r : Fin R, p.2 0 (codeD n r) = (d r : ℂ)} := by
  have hm0 : ∀ col : ℕ,
      Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦ p.2 0 col) :=
    fun col ↦ (measurable_pi_apply col).comp ((measurable_pi_apply 0).comp measurable_snd)
  rw [Set.ofPred_and]
  refine (measurableSet_eq_fun (hm0 (codeR n)) measurable_const).inter ?_
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun r ↦ measurableSet_eq_fun (hm0 (codeD n r)) measurable_const

private lemma measurableSet_tower_mul_one_incl (sk : CountableSkeleton H N) :
    MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
      (∀ (n R : ℕ) (d : Fin R → ℕ), p.2 0 (codeR n) = (R : ℂ) →
        (∀ r : Fin R, p.2 0 (codeD n r) = (d r : ℂ)) →
          ∀ (r₁ r₂ : Fin R) (i₁ : Fin (d r₁)) (j₁ : Fin (d r₁))
            (i₂ : Fin (d r₂)) (j₂ : Fin (d r₂)) (m l res : ℕ), ∃ K : ℕ, ∀ K' ≥ K,
            ‖(∑ k ∈ Finset.range K',
                gramForm (matEntry p.2 n r₂ i₂ j₂) (Finsupp.single m 1)
                  (gramBasis (fiberKernel sk p.1) k) *
                star (gramForm (matEntry p.2 n r₁ j₁ i₁) (Finsupp.single l 1)
                  (gramBasis (fiberKernel sk p.1) k))) -
              (if r₁.1 = r₂.1 ∧ j₁.1 = i₂.1
                then matEntry p.2 n r₁ i₁ j₂ m l else 0)‖ <
              (res + 1 : ℝ)⁻¹) ∧
      (∀ (n R : ℕ) (d : Fin R → ℕ), p.2 0 (codeR n) = (R : ℂ) →
        (∀ r : Fin R, p.2 0 (codeD n r) = (d r : ℂ)) →
          ∀ m l : ℕ,
            (∑ r : Fin R, ∑ i : Fin (d r), matEntry p.2 n r i i m l) =
              fiberKernel sk p.1 m l) ∧
      (∀ (n R₁ R₂ : ℕ) (d₁ : Fin R₁ → ℕ) (d₂ : Fin R₂ → ℕ),
        p.2 0 (codeR n) = (R₁ : ℂ) → p.2 0 (codeR (n + 1)) = (R₂ : ℂ) →
        (∀ r : Fin R₁, p.2 0 (codeD n r) = (d₁ r : ℂ)) →
        (∀ s : Fin R₂, p.2 0 (codeD (n + 1) s) = (d₂ s : ℂ)) →
          ∀ (r : Fin R₁) (i j : Fin (d₁ r)) (m l : ℕ),
            matEntry p.2 n r i j m l =
              ∑ s : Fin R₂, ∑ a : Fin (d₂ s), ∑ b : Fin (d₂ s),
                p.2 0 (codeIncl n r i j s a b) * matEntry p.2 (n + 1) s a b m l)} := by
  have hm0 : ∀ col : ℕ,
      Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦ p.2 0 col) :=
    fun col ↦ (measurable_pi_apply col).comp ((measurable_pi_apply 0).comp measurable_snd)
  have hm_m : ∀ n r i j m l : ℕ,
      Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦ matEntry p.2 n r i j m l) :=
    fun n r i j m l ↦ (measurable_pi_apply l).comp
      ((measurable_pi_apply (rowMat n r i j m)).comp measurable_snd)
  have hm_k : ∀ m l : ℕ,
      Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦ fiberKernel sk p.1 m l) :=
    fun m l ↦ (measurable_fiberKernel sk m l).comp measurable_fst
  have h1 : MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
      ∀ (n R : ℕ) (d : Fin R → ℕ), p.2 0 (codeR n) = (R : ℂ) →
        (∀ r : Fin R, p.2 0 (codeD n r) = (d r : ℂ)) →
          ∀ (r₁ r₂ : Fin R) (i₁ : Fin (d r₁)) (j₁ : Fin (d r₁))
            (i₂ : Fin (d r₂)) (j₂ : Fin (d r₂)) (m l res : ℕ), ∃ K : ℕ, ∀ K' ≥ K,
            ‖(∑ k ∈ Finset.range K',
                gramForm (matEntry p.2 n r₂ i₂ j₂) (Finsupp.single m 1)
                  (gramBasis (fiberKernel sk p.1) k) *
                star (gramForm (matEntry p.2 n r₁ j₁ i₁) (Finsupp.single l 1)
                  (gramBasis (fiberKernel sk p.1) k))) -
              (if r₁.1 = r₂.1 ∧ j₁.1 = i₂.1
                then matEntry p.2 n r₁ i₁ j₂ m l else 0)‖ <
              (res + 1 : ℝ)⁻¹} := by
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun n ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun R ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun d ↦ ?_
    simp_rw [imp_iff_not_or, Set.ofPred_or]
    refine (measurableSet_eq_fun (hm0 (codeR n)) measurable_const).compl.union ?_
    have hd_m : MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
        ∀ r : Fin R, p.2 0 (codeD n r) = (d r : ℂ)} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun r ↦ measurableSet_eq_fun (hm0 (codeD n r)) measurable_const
    refine hd_m.compl.union ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun r₁ ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun r₂ ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun i₁ ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun j₁ ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun i₂ ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun j₂ ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun m ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun l ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun res ↦ ?_
    rw [Set.ofPred_exists]; refine MeasurableSet.iUnion fun K ↦ ?_
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun K' ↦ ?_
    by_cases hK : K' ≥ K
    · simp only [hK, not_true_eq_false, false_or]
      refine measurableSet_lt ?_ measurable_const
      refine ((Finset.measurable_sum _ fun k _ ↦ ?_).sub ?_).norm
      · exact (measurable_gramForm_mat_fst sk n r₂ i₂ j₂ k m).mul
          (continuous_star.measurable.comp
            (measurable_gramForm_mat_fst sk n r₁ j₁ i₁ k l))
      · by_cases h : r₁.1 = r₂.1 ∧ j₁.1 = i₂.1
        · simp [h, hm_m]
        · simp [h]
    · simp [hK]
  have h2 : MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
      ∀ (n R : ℕ) (d : Fin R → ℕ), p.2 0 (codeR n) = (R : ℂ) →
        (∀ r : Fin R, p.2 0 (codeD n r) = (d r : ℂ)) →
          ∀ m l : ℕ,
            (∑ r : Fin R, ∑ i : Fin (d r), matEntry p.2 n r i i m l) =
              fiberKernel sk p.1 m l} := by
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun n ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun R ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun d ↦ ?_
    simp_rw [imp_iff_not_or, Set.ofPred_or]
    refine (measurableSet_eq_fun (hm0 (codeR n)) measurable_const).compl.union ?_
    have hd_m : MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
        ∀ r : Fin R, p.2 0 (codeD n r) = (d r : ℂ)} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun r ↦ measurableSet_eq_fun (hm0 (codeD n r)) measurable_const
    refine hd_m.compl.union ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun m ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun l ↦ ?_
    refine measurableSet_eq_fun ?_ (hm_k m l)
    exact Finset.measurable_sum _ fun r _ ↦ Finset.measurable_sum _ fun i _ ↦ hm_m n r i i m l
  have h3 : MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
      ∀ (n R₁ R₂ : ℕ) (d₁ : Fin R₁ → ℕ) (d₂ : Fin R₂ → ℕ),
        p.2 0 (codeR n) = (R₁ : ℂ) → p.2 0 (codeR (n + 1)) = (R₂ : ℂ) →
        (∀ r : Fin R₁, p.2 0 (codeD n r) = (d₁ r : ℂ)) →
        (∀ s : Fin R₂, p.2 0 (codeD (n + 1) s) = (d₂ s : ℂ)) →
          ∀ (r : Fin R₁) (i j : Fin (d₁ r)) (m l : ℕ),
            matEntry p.2 n r i j m l =
              ∑ s : Fin R₂, ∑ a : Fin (d₂ s), ∑ b : Fin (d₂ s),
                p.2 0 (codeIncl n r i j s a b) * matEntry p.2 (n + 1) s a b m l} := by
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun n ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun R₁ ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun R₂ ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun d₁ ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun d₂ ↦ ?_
    simp_rw [imp_iff_not_or, Set.ofPred_or]
    refine (measurableSet_eq_fun (hm0 (codeR n)) measurable_const).compl.union ?_
    refine (measurableSet_eq_fun (hm0 (codeR (n + 1))) measurable_const).compl.union ?_
    have hd1 : MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
        ∀ r : Fin R₁, p.2 0 (codeD n r) = (d₁ r : ℂ)} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun r ↦ measurableSet_eq_fun (hm0 (codeD n r)) measurable_const
    have hd2 : MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
        ∀ s : Fin R₂, p.2 0 (codeD (n + 1) s) = (d₂ s : ℂ)} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun s ↦
        measurableSet_eq_fun (hm0 (codeD (n + 1) s)) measurable_const
    refine hd1.compl.union (hd2.compl.union ?_)
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun r ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun i ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun j ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun m ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun l ↦ ?_
    refine measurableSet_eq_fun (hm_m n r i j m l) ?_
    exact Finset.measurable_sum _ fun s _ ↦ Finset.measurable_sum _ fun a _ ↦
      Finset.measurable_sum _ fun b _ ↦ (hm0 (codeIncl n r i j s a b)).mul
        (hm_m (n + 1) s a b m l)
  rw [Set.ofPred_and, Set.ofPred_and]
  exact h1.inter (h2.inter h3)

private lemma measurableSet_tower_approx (sk : CountableSkeleton H N) :
    MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
      (∀ (n R : ℕ) (d : Fin R → ℕ), p.2 0 (codeR n) = (R : ℂ) →
        (∀ r : Fin R, p.2 0 (codeD n r) = (d r : ℂ)) →
          ∀ (r : Fin R) (i j : Fin (d r)) (M res : ℕ), ∃ a : ℕ,
            (∀ f : ℕ →₀ ℚ × ℚ,
              (gramForm (fiberKernel sk p.1)
                ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))
                ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))).re ≤
                4 * (gramForm (fiberKernel sk p.1) (ratToComplexFinsupp f)
                  (ratToComplexFinsupp f)).re) ∧
            (∀ m < M,
              (fiberKernel sk p.1 (sk.actIdx a m) (sk.actIdx a m)).re -
                2 * (matEntry p.2 n r i j m (sk.actIdx a m)).re +
                (matEntry p.2 n r j j m m).re < (res + 1 : ℝ)⁻¹)) ∧
      (∀ k M res : ℕ, ∃ (n R : ℕ) (d : Fin R → ℕ) (q : ℕ →₀ ℚ × ℚ),
        p.2 0 (codeR n) = (R : ℂ) ∧
        (∀ r : Fin R, p.2 0 (codeD n r) = (d r : ℂ)) ∧
        (∀ f : ℕ →₀ ℚ × ℚ,
          (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r), ∑ j' : Fin (d r),
            star (complexRat (q (triCode r i j))) * complexRat (q (triCode r i j')) *
              gramForm (matEntry p.2 n r j' j) (ratToComplexFinsupp f)
                (ratToComplexFinsupp f)).re ≤
            4 * (‖sk.a₀ k‖ + 1) ^ 2 *
              (gramForm (fiberKernel sk p.1) (ratToComplexFinsupp f)
                (ratToComplexFinsupp f)).re) ∧
        (∀ m < M,
          (fiberKernel sk p.1 (sk.actIdx k m) (sk.actIdx k m)).re -
            2 * (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r),
              star (complexRat (q (triCode r i j))) *
                matEntry p.2 n r i j m (sk.actIdx k m)).re +
            (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r), ∑ j' : Fin (d r),
              star (complexRat (q (triCode r i j))) *
                complexRat (q (triCode r i j')) *
                matEntry p.2 n r j' j m m).re < (res + 1 : ℝ)⁻¹))} := by
  have hm0 : ∀ col : ℕ,
      Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦ p.2 0 col) :=
    fun col ↦ (measurable_pi_apply col).comp ((measurable_pi_apply 0).comp measurable_snd)
  have hm_m : ∀ n r i j m l : ℕ,
      Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦ matEntry p.2 n r i j m l) :=
    fun n r i j m l ↦ (measurable_pi_apply l).comp
      ((measurable_pi_apply (rowMat n r i j m)).comp measurable_snd)
  have hm_k : ∀ m l : ℕ,
      Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦ fiberKernel sk p.1 m l) :=
    fun m l ↦ (measurable_fiberKernel sk m l).comp measurable_fst
  have hm_gf_k : ∀ f g : ℕ →₀ ℂ,
      Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦
        gramForm (fiberKernel sk p.1) f g) :=
    fun f g ↦ (measurable_gramForm_of_measurable (fiberKernel sk)
      (measurable_fiberKernel sk) f g).comp measurable_fst
  have hm_gf_m : ∀ n r j' j : ℕ, ∀ f g : ℕ →₀ ℂ,
      Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦
        gramForm (matEntry p.2 n r j' j) f g) := fun n r j' j f g ↦ by
    simp_rw [gramForm_def]
    exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun l _ ↦
      measurable_const.mul (hm_m n r j' j i l)
  have h1 : MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
      ∀ (n R : ℕ) (d : Fin R → ℕ), p.2 0 (codeR n) = (R : ℂ) →
        (∀ r : Fin R, p.2 0 (codeD n r) = (d r : ℂ)) →
          ∀ (r : Fin R) (i j : Fin (d r)) (M res : ℕ), ∃ a : ℕ,
            (∀ f : ℕ →₀ ℚ × ℚ,
              (gramForm (fiberKernel sk p.1)
                ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))
                ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))).re ≤
                4 * (gramForm (fiberKernel sk p.1) (ratToComplexFinsupp f)
                  (ratToComplexFinsupp f)).re) ∧
            (∀ m < M,
              (fiberKernel sk p.1 (sk.actIdx a m) (sk.actIdx a m)).re -
                2 * (matEntry p.2 n r i j m (sk.actIdx a m)).re +
                (matEntry p.2 n r j j m m).re < (res + 1 : ℝ)⁻¹)} := by
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun n ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun R ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun d ↦ ?_
    simp_rw [imp_iff_not_or, Set.ofPred_or]
    refine (measurableSet_eq_fun (hm0 (codeR n)) measurable_const).compl.union ?_
    have hd_m : MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
        ∀ r : Fin R, p.2 0 (codeD n r) = (d r : ℂ)} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun r ↦ measurableSet_eq_fun (hm0 (codeD n r)) measurable_const
    refine hd_m.compl.union ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun r ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun i ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun j ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun M ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun res ↦ ?_
    rw [Set.ofPred_exists]; refine MeasurableSet.iUnion fun a ↦ ?_
    rw [Set.ofPred_and]; refine MeasurableSet.inter ?_ ?_
    · rw [Set.ofPred_forall]
      refine @MeasurableSet.iInter _ (ℕ →₀ ℚ × ℚ) _
          countable_finsupp_rat_pair _ fun f ↦
        measurableSet_le ?_ ?_
      · exact Complex.continuous_re.measurable.comp (hm_gf_k _ _)
      · exact measurable_const.mul (Complex.continuous_re.measurable.comp (hm_gf_k _ _))
    · rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun m ↦ ?_
      by_cases hm : m < M
      · simp only [hm, not_true_eq_false, false_or]
        refine measurableSet_lt ?_ measurable_const
        refine ((Complex.continuous_re.measurable.comp (hm_k _ _)).sub
          (measurable_const.mul
            (Complex.continuous_re.measurable.comp (hm_m _ _ _ _ _ _)))).add
          (Complex.continuous_re.measurable.comp (hm_m _ _ _ _ _ _))
      · simp [hm]
  have h2 : MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
      ∀ k M res : ℕ, ∃ (n R : ℕ) (d : Fin R → ℕ) (q : ℕ →₀ ℚ × ℚ),
        p.2 0 (codeR n) = (R : ℂ) ∧
        (∀ r : Fin R, p.2 0 (codeD n r) = (d r : ℂ)) ∧
        (∀ f : ℕ →₀ ℚ × ℚ,
          (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r), ∑ j' : Fin (d r),
            star (complexRat (q (triCode r i j))) * complexRat (q (triCode r i j')) *
              gramForm (matEntry p.2 n r j' j) (ratToComplexFinsupp f)
                (ratToComplexFinsupp f)).re ≤
            4 * (‖sk.a₀ k‖ + 1) ^ 2 *
              (gramForm (fiberKernel sk p.1) (ratToComplexFinsupp f)
                (ratToComplexFinsupp f)).re) ∧
        (∀ m < M,
          (fiberKernel sk p.1 (sk.actIdx k m) (sk.actIdx k m)).re -
            2 * (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r),
              star (complexRat (q (triCode r i j))) *
                matEntry p.2 n r i j m (sk.actIdx k m)).re +
            (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r), ∑ j' : Fin (d r),
              star (complexRat (q (triCode r i j))) *
                complexRat (q (triCode r i j')) *
                matEntry p.2 n r j' j m m).re < (res + 1 : ℝ)⁻¹)} := by
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun k ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun M ↦ ?_
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun res ↦ ?_
    rw [Set.ofPred_exists]; refine MeasurableSet.iUnion fun n ↦ ?_
    rw [Set.ofPred_exists]; refine MeasurableSet.iUnion fun R ↦ ?_
    rw [Set.ofPred_exists]; refine MeasurableSet.iUnion fun d ↦ ?_
    rw [Set.ofPred_exists]
    refine @MeasurableSet.iUnion _ (ℕ →₀ ℚ × ℚ) _
      countable_finsupp_rat_pair _ fun q ↦ ?_
    rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_and]
    refine (measurableSet_eq_fun (hm0 (codeR n)) measurable_const).inter ?_
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
    · rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun r ↦ measurableSet_eq_fun (hm0 (codeD n r)) measurable_const
    · rw [Set.ofPred_forall]
      refine @MeasurableSet.iInter _ (ℕ →₀ ℚ × ℚ) _
          countable_finsupp_rat_pair _ fun f ↦ measurableSet_le ?_ ?_
      · have hsn : Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦
            ∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r), ∑ j' : Fin (d r),
              star (complexRat (q (triCode r i j))) * complexRat (q (triCode r i j')) *
                gramForm (matEntry p.2 n r j' j) (ratToComplexFinsupp f)
                  (ratToComplexFinsupp f)) :=
          Finset.measurable_sum _ fun r _ ↦ Finset.measurable_sum _ fun i _ ↦
            Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun j' _ ↦
              measurable_const.mul (hm_gf_m n r j' j _ _)
        exact Complex.continuous_re.measurable.comp hsn
      · exact measurable_const.mul (Complex.continuous_re.measurable.comp (hm_gf_k _ _))
    · simp_rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt ?_ measurable_const
      have hs1 : Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦
          ∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r),
            star (complexRat (q (triCode r i j))) *
              matEntry p.2 n r i j m (sk.actIdx k m)) :=
        Finset.measurable_sum _ fun r _ ↦ Finset.measurable_sum _ fun i _ ↦
          Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hm_m n r i j m (sk.actIdx k m))
      have hs2 : Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦
          ∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r), ∑ j' : Fin (d r),
            star (complexRat (q (triCode r i j))) * complexRat (q (triCode r i j')) *
              matEntry p.2 n r j' j m m) :=
        Finset.measurable_sum _ fun r _ ↦ Finset.measurable_sum _ fun i _ ↦
          Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun j' _ ↦
            measurable_const.mul (hm_m n r j' j m m)
      exact ((Complex.continuous_re.measurable.comp (hm_k _ _)).sub
        (measurable_const.mul (Complex.continuous_re.measurable.comp hs1))).add
        (Complex.continuous_re.measurable.comp hs2)
  rw [Set.ofPred_and]
  exact h1.inter h2

/-- Borel measurability of `IsFiberAFDTowerMatrix`. -/
lemma measurableSet_isFiberAFDTowerMatrix (sk : CountableSkeleton H N) :
    MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
      IsFiberAFDTowerMatrix sk p.1 p.2} := by
  let S1 := {p : CantorSpace × (ℕ → ℕ → ℂ) |
    (∀ n : ℕ, ∃ R : ℕ, 1 ≤ R ∧ p.2 0 (codeR n) = (R : ℂ)) ∧
    (∀ n r : ℕ, ∃ d : ℕ, 1 ≤ d ∧ p.2 0 (codeD n r) = (d : ℂ)) ∧
    (∀ n r i j s a b : ℕ,
      p.2 0 (codeIncl n r i j s a b) = 0 ∨ p.2 0 (codeIncl n r i j s a b) = 1)}
  let S2 := {p : CantorSpace × (ℕ → ℕ → ℂ) |
    (∀ n r i j : ℕ, ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm (matEntry p.2 n r i j) (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk p.1) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk p.1) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re) ∧
    (∀ n r i j m l : ℕ, matEntry p.2 n r i j m l = star (matEntry p.2 n r j i l m))}
  let S3 := {p : CantorSpace × (ℕ → ℕ → ℂ) |
    (∀ (n R : ℕ) (d : Fin R → ℕ), p.2 0 (codeR n) = (R : ℂ) →
      (∀ r : Fin R, p.2 0 (codeD n r) = (d r : ℂ)) →
        ∀ (r₁ r₂ : Fin R) (i₁ : Fin (d r₁)) (j₁ : Fin (d r₁))
          (i₂ : Fin (d r₂)) (j₂ : Fin (d r₂)) (m l res : ℕ), ∃ K : ℕ, ∀ K' ≥ K,
          ‖(∑ k ∈ Finset.range K',
              gramForm (matEntry p.2 n r₂ i₂ j₂) (Finsupp.single m 1)
                (gramBasis (fiberKernel sk p.1) k) *
              star (gramForm (matEntry p.2 n r₁ j₁ i₁) (Finsupp.single l 1)
                (gramBasis (fiberKernel sk p.1) k))) -
            (if r₁.1 = r₂.1 ∧ j₁.1 = i₂.1
              then matEntry p.2 n r₁ i₁ j₂ m l else 0)‖ <
            (res + 1 : ℝ)⁻¹) ∧
    (∀ (n R : ℕ) (d : Fin R → ℕ), p.2 0 (codeR n) = (R : ℂ) →
      (∀ r : Fin R, p.2 0 (codeD n r) = (d r : ℂ)) →
        ∀ m l : ℕ,
          (∑ r : Fin R, ∑ i : Fin (d r), matEntry p.2 n r i i m l) =
            fiberKernel sk p.1 m l) ∧
    (∀ (n R₁ R₂ : ℕ) (d₁ : Fin R₁ → ℕ) (d₂ : Fin R₂ → ℕ),
      p.2 0 (codeR n) = (R₁ : ℂ) → p.2 0 (codeR (n + 1)) = (R₂ : ℂ) →
      (∀ r : Fin R₁, p.2 0 (codeD n r) = (d₁ r : ℂ)) →
      (∀ s : Fin R₂, p.2 0 (codeD (n + 1) s) = (d₂ s : ℂ)) →
        ∀ (r : Fin R₁) (i j : Fin (d₁ r)) (m l : ℕ),
          matEntry p.2 n r i j m l =
            ∑ s : Fin R₂, ∑ a : Fin (d₂ s), ∑ b : Fin (d₂ s),
              p.2 0 (codeIncl n r i j s a b) * matEntry p.2 (n + 1) s a b m l)}
  let S4 := {p : CantorSpace × (ℕ → ℕ → ℂ) |
    (∀ (n R : ℕ) (d : Fin R → ℕ), p.2 0 (codeR n) = (R : ℂ) →
      (∀ r : Fin R, p.2 0 (codeD n r) = (d r : ℂ)) →
        ∀ (r : Fin R) (i j : Fin (d r)) (M res : ℕ), ∃ a : ℕ,
          (∀ f : ℕ →₀ ℚ × ℚ,
            (gramForm (fiberKernel sk p.1)
              ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))
              ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))).re ≤
              4 * (gramForm (fiberKernel sk p.1) (ratToComplexFinsupp f)
                (ratToComplexFinsupp f)).re) ∧
          (∀ m < M,
            (fiberKernel sk p.1 (sk.actIdx a m) (sk.actIdx a m)).re -
              2 * (matEntry p.2 n r i j m (sk.actIdx a m)).re +
              (matEntry p.2 n r j j m m).re < (res + 1 : ℝ)⁻¹)) ∧
    (∀ k M res : ℕ, ∃ (n R : ℕ) (d : Fin R → ℕ) (q : ℕ →₀ ℚ × ℚ),
      p.2 0 (codeR n) = (R : ℂ) ∧
      (∀ r : Fin R, p.2 0 (codeD n r) = (d r : ℂ)) ∧
      (∀ f : ℕ →₀ ℚ × ℚ,
        (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r), ∑ j' : Fin (d r),
          star (complexRat (q (triCode r i j))) * complexRat (q (triCode r i j')) *
            gramForm (matEntry p.2 n r j' j) (ratToComplexFinsupp f)
              (ratToComplexFinsupp f)).re ≤
          4 * (‖sk.a₀ k‖ + 1) ^ 2 *
            (gramForm (fiberKernel sk p.1) (ratToComplexFinsupp f)
              (ratToComplexFinsupp f)).re) ∧
      (∀ m < M,
        (fiberKernel sk p.1 (sk.actIdx k m) (sk.actIdx k m)).re -
          2 * (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r),
            star (complexRat (q (triCode r i j))) *
              matEntry p.2 n r i j m (sk.actIdx k m)).re +
          (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r), ∑ j' : Fin (d r),
            star (complexRat (q (triCode r i j))) *
              complexRat (q (triCode r i j')) *
              matEntry p.2 n r j' j m m).re < (res + 1 : ℝ)⁻¹))}
  have heq : {p : CantorSpace × (ℕ → ℕ → ℂ) |
      IsFiberAFDTowerMatrix sk p.1 p.2} = S1 ∩ S2 ∩ S3 ∩ S4 := by
    ext p
    simp only [IsFiberAFDTowerMatrix, S1, S2, S3, S4,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [heq]
  exact ((measurableSet_tower_discrete.inter (measurableSet_tower_cs_star sk)).inter
    (measurableSet_tower_mul_one_incl sk)).inter (measurableSet_tower_approx sk)
end FiberTowerCoding

end VonNeumannAlgebra
