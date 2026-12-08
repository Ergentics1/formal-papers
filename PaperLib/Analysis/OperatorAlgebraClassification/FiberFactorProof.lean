/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.FiberAFDGluing
public import PaperLib.Analysis.VonNeumannAlgebra.TracialSubadditivity

import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Fiber and Global Central Operators for Direct-Integral Decomposition

This module constructs fiberwise and global operators from central matrices satisfying
`IsFiberCentralMatrix`:

* `fiberCentralOp`: given a good fiber `x` and a central matrix `c`, constructs a bounded
  self-adjoint idempotent operator on `fiberSubspace sk x` (`fiberCentralOp_star`,
  `fiberCentralOp_mul`, `norm_fiberCentralOp_le`).
* `globalCentralOp`: given a measurable selection `σ` of fiber central matrices over a
  measurable set `E : Set CantorSpace`, integrates `gramForm (σ x)` against `skMeasure sk`
  to obtain a bounded self-adjoint operator `P : H →L[ℂ] H` satisfying `0 ≤ P ≤ 1`
  (`globalCentralOp_nonneg_and_le_one`) and commuting with every operator in `N`
  (`globalCentralOp_comm_N`).
-/

@[expose] public section

open scoped CompactlySupported ENNReal InnerProductSpace Topology
open Filter MeasureTheory TopologicalSpace

namespace VonNeumannAlgebra

section FiberFactorProof

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

private lemma gramForm_cs_of_cond1 {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {c : ℕ → ℕ → ℂ}
    (h1 : ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm c (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (f g : ℕ →₀ ℂ) :
    ‖gramForm c f g‖ ≤ ‖fiberSpanVec sk x f‖ * ‖fiberSpanVec sk x g‖ := by
  have htL := (continuous_norm.pow 2).continuousAt.tendsto.comp
    (gramForm_approxRatFinsupp_tendsto c f g)
  have htR1 := Complex.continuous_re.continuousAt.tendsto.comp
    (gramForm_approxRatFinsupp_tendsto (fiberKernel sk x) f f)
  have htR2 := Complex.continuous_re.continuousAt.tendsto.comp
    (gramForm_approxRatFinsupp_tendsto (fiberKernel sk x) g g)
  have hsq : ‖gramForm c f g‖ ^ 2 ≤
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

/-- Dense-subspace linear functional on `fiberSubspace sk x` induced by central matrix `c`. -/
noncomputable def fiberCentralDualPre {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {c : ℕ → ℕ → ℂ}
    (h1 : ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm c (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (f : ℕ →₀ ℂ) : fiberDenseSubmodule sk x →L[ℂ] ℂ :=
  let φ0 : fiberDenseSubmodule sk x →ₗ[ℂ] ℂ :=
    { toFun := fun u ↦ gramForm c f (fiberSubWitness sk x u)
      map_add' := fun u₁ u₂ ↦ by
        have hsum : fiberSpanVec sk x (fiberSubWitness sk x (u₁ + u₂) -
            (fiberSubWitness sk x u₁ + fiberSubWitness sk x u₂)) = 0 := by
          ext1
          change fiberSpanMap sk x (fiberSubWitness sk x (u₁ + u₂) -
            (fiberSubWitness sk x u₁ + fiberSubWitness sk x u₂)) = 0
          rw [map_sub, map_add, fiberSpanMap_fiberSubWitness, fiberSpanMap_fiberSubWitness,
            fiberSpanMap_fiberSubWitness]
          simp [sub_self]
        have hbd := gramForm_cs_of_cond1 hgood h1 f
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
        have hbd := gramForm_cs_of_cond1 hgood h1 f
          (fiberSubWitness sk x (r • u) - r • fiberSubWitness sk x u)
        rw [hsm, norm_zero, mul_zero, norm_le_zero_iff] at hbd
        rw [gramForm_sub_right, gramForm_smul_right, sub_eq_zero] at hbd
        exact hbd }
  φ0.mkContinuous ‖fiberSpanVec sk x f‖ fun u ↦ by
    have hnorm : ‖fiberSpanVec sk x (fiberSubWitness sk x u)‖ = ‖u‖ := by
      change ‖fiberSpanMap sk x (fiberSubWitness sk x u)‖ =
        ‖(u : lp (fun _ : ℕ ↦ ℂ) 2)‖
      rw [fiberSpanMap_fiberSubWitness]
    simpa [φ0, hnorm] using gramForm_cs_of_cond1 hgood h1 f (fiberSubWitness sk x u)

/-- Bounded linear functional on `fiberSubspace sk x` extending `fiberCentralDualPre`. -/
noncomputable def fiberCentralDual {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {c : ℕ → ℕ → ℂ}
    (h1 : ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm c (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (f : ℕ →₀ ℂ) : StrongDual ℂ (fiberSubspace sk x) :=
  (fiberCentralDualPre hgood h1 f).extend (fiberDenseSubmodule sk x).subtypeL

theorem fiberCentralDual_def {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {c : ℕ → ℕ → ℂ}
    (h1 : ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm c (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (f : ℕ →₀ ℂ) :
    fiberCentralDual hgood h1 f =
      (fiberCentralDualPre hgood h1 f).extend (fiberDenseSubmodule sk x).subtypeL := rfl

private lemma fiberCentralDual_apply_spanVec {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {c : ℕ → ℕ → ℂ}
    (h1 : ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm c (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (f g : ℕ →₀ ℂ) :
    fiberCentralDual hgood h1 f (fiberSpanVec sk x g) = gramForm c f g := by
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
  have hbd := gramForm_cs_of_cond1 hgood h1 f (fiberSubWitness sk x u - g)
  rw [hsub, norm_zero, mul_zero, norm_le_zero_iff, gramForm_sub_right, sub_eq_zero] at hbd
  dsimp only [fiberCentralDual]
  change (fiberCentralDualPre hgood h1 f).extend (fiberDenseSubmodule sk x).subtypeL
    ((fiberDenseSubmodule sk x).subtypeL u) = _
  rw [ContinuousLinearMap.extend_eq _ (denseRange_fiberDenseSubmodule_subtype sk x) hui u]
  exact hbd

private lemma norm_fiberCentralDual_le {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {c : ℕ → ℕ → ℂ}
    (h1 : ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm c (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (f : ℕ →₀ ℂ) :
    ‖fiberCentralDual hgood h1 f‖ ≤ ‖fiberSpanVec sk x f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
  have hcont : Continuous fun v : fiberSubspace sk x ↦
      ‖fiberCentralDual hgood h1 f v‖ - ‖fiberSpanVec sk x f‖ * ‖v‖ :=
    ((fiberCentralDual hgood h1 f).continuous.norm).sub (continuous_const.mul continuous_norm)
  have hle0 : ∀ v : fiberSubspace sk x,
      ‖fiberCentralDual hgood h1 f v‖ -
        ‖fiberSpanVec sk x f‖ * ‖v‖ ≤ 0 := fun v ↦ by
    refine DenseRange.induction_on (denseRange_fiberDenseSubmodule_subtype sk x) v
      (isClosed_le hcont continuous_const) fun u ↦ ?_
    obtain ⟨g, hg⟩ := exists_fiberSpanMap_eq_of_mem_fiberFinSpan sk x u.2
    have hu_eq : (fiberDenseSubmodule sk x).subtypeL u = fiberSpanVec sk x g := by
      ext1; exact hg.symm
    rw [hu_eq, fiberCentralDual_apply_spanVec hgood h1 f g]
    exact sub_nonpos.mpr (gramForm_cs_of_cond1 hgood h1 f g)
  exact sub_nonpos.mp (hle0 w)

/-- Pre-operator on `fiberDenseSubmodule sk x` induced by `fiberCentralDual`. -/
noncomputable def fiberCentralOpPre {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {c : ℕ → ℕ → ℂ} (hc : IsFiberCentralMatrix sk x c) :
    fiberDenseSubmodule sk x →L[ℂ] fiberSubspace sk x :=
  let L : fiberDenseSubmodule sk x →ₗ[ℂ] fiberSubspace sk x :=
    { toFun := fun u ↦
        (InnerProductSpace.toDual ℂ (fiberSubspace sk x)).symm
          (fiberCentralDual hgood hc.1 (fiberSubWitness sk x u))
      map_add' := fun u₁ u₂ ↦ by
        apply (InnerProductSpace.toDual ℂ (fiberSubspace sk x)).injective
        ext w
        simp only [LinearIsometryEquiv.apply_symm_apply, map_add, add_apply]
        refine DenseRange.induction_on (denseRange_fiberDenseSubmodule_subtype sk x) w
          (isClosed_eq (fiberCentralDual hgood hc.1 _).continuous
            ((fiberCentralDual hgood hc.1 _).continuous.add
              (fiberCentralDual hgood hc.1 _).continuous)) fun v ↦ ?_
        obtain ⟨g, hg⟩ := exists_fiberSpanMap_eq_of_mem_fiberFinSpan sk x v.2
        have hv_eq : (fiberDenseSubmodule sk x).subtypeL v = fiberSpanVec sk x g := by
          ext1; exact hg.symm
        change (fiberCentralDual hgood hc.1 _) _ =
          (fiberCentralDual hgood hc.1 _) _ + (fiberCentralDual hgood hc.1 _) _
        rw [hv_eq, fiberCentralDual_apply_spanVec hgood hc.1,
          fiberCentralDual_apply_spanVec hgood hc.1, fiberCentralDual_apply_spanVec hgood hc.1]
        have hsum : fiberSpanVec sk x (fiberSubWitness sk x (u₁ + u₂) -
            (fiberSubWitness sk x u₁ + fiberSubWitness sk x u₂)) = 0 := by
          ext1
          change fiberSpanMap sk x (fiberSubWitness sk x (u₁ + u₂) -
            (fiberSubWitness sk x u₁ + fiberSubWitness sk x u₂)) = 0
          rw [map_sub, map_add, fiberSpanMap_fiberSubWitness, fiberSpanMap_fiberSubWitness,
            fiberSpanMap_fiberSubWitness]
          simp [sub_self]
        have hbd := gramForm_cs_of_cond1 hgood hc.1
          (fiberSubWitness sk x (u₁ + u₂) -
            (fiberSubWitness sk x u₁ + fiberSubWitness sk x u₂)) g
        rw [hsum, norm_zero, zero_mul, norm_le_zero_iff] at hbd
        have hconj : ∀ m n, c m n = star (c n m) := hc.2.1
        rw [gramForm_sub_left _ hconj, gramForm_add_left _ hconj, sub_eq_zero] at hbd
        exact hbd
      map_smul' := fun r u ↦ by
        apply (InnerProductSpace.toDual ℂ (fiberSubspace sk x)).injective
        ext w
        have hsymm : (InnerProductSpace.toDual ℂ (fiberSubspace sk x))
            (r • (InnerProductSpace.toDual ℂ (fiberSubspace sk x)).symm
              (fiberCentralDual hgood hc.1 (fiberSubWitness sk x u))) w =
            star r * fiberCentralDual hgood hc.1 (fiberSubWitness sk x u) w := by
          change ⟪r • (InnerProductSpace.toDual ℂ (fiberSubspace sk x)).symm
            (fiberCentralDual hgood hc.1 (fiberSubWitness sk x u)), w⟫_ℂ = _
          rw [inner_smul_left, InnerProductSpace.toDual_symm_apply]
          rfl
        simp only [LinearIsometryEquiv.apply_symm_apply, RingHom.id_apply]
        rw [hsymm]
        refine DenseRange.induction_on (denseRange_fiberDenseSubmodule_subtype sk x) w
          (isClosed_eq (fiberCentralDual hgood hc.1 _).continuous
            (continuous_const.mul (fiberCentralDual hgood hc.1 _).continuous)) fun v ↦ ?_
        obtain ⟨g, hg⟩ := exists_fiberSpanMap_eq_of_mem_fiberFinSpan sk x v.2
        have hv_eq : (fiberDenseSubmodule sk x).subtypeL v = fiberSpanVec sk x g := by
          ext1; exact hg.symm
        change (fiberCentralDual hgood hc.1 _) _ = star r * (fiberCentralDual hgood hc.1 _) _
        rw [hv_eq, fiberCentralDual_apply_spanVec hgood hc.1,
          fiberCentralDual_apply_spanVec hgood hc.1]
        have hsm : fiberSpanVec sk x (fiberSubWitness sk x (r • u) -
            r • fiberSubWitness sk x u) = 0 := by
          ext1
          change fiberSpanMap sk x (fiberSubWitness sk x (r • u) -
            r • fiberSubWitness sk x u) = 0
          rw [map_sub, map_smul, fiberSpanMap_fiberSubWitness, fiberSpanMap_fiberSubWitness]
          simp [sub_self]
        have hbd := gramForm_cs_of_cond1 hgood hc.1
          (fiberSubWitness sk x (r • u) - r • fiberSubWitness sk x u) g
        rw [hsm, norm_zero, zero_mul, norm_le_zero_iff] at hbd
        have hconj : ∀ m n, c m n = star (c n m) := hc.2.1
        rw [gramForm_sub_left _ hconj, gramForm_smul_left _ hconj, sub_eq_zero] at hbd
        exact hbd }
  L.mkContinuous 1 fun u ↦ by
    rw [one_mul]
    change ‖(InnerProductSpace.toDual ℂ (fiberSubspace sk x)).symm
      (fiberCentralDual hgood hc.1 (fiberSubWitness sk x u))‖ ≤ ‖u‖
    rw [LinearIsometryEquiv.norm_map]
    have hnorm : ‖fiberSpanVec sk x (fiberSubWitness sk x u)‖ = ‖u‖ := by
      change ‖fiberSpanMap sk x (fiberSubWitness sk x u)‖ =
        ‖(u : lp (fun _ : ℕ ↦ ℂ) 2)‖
      rw [fiberSpanMap_fiberSubWitness]
    exact (norm_fiberCentralDual_le hgood hc.1 _).trans_eq hnorm

/-- Bounded linear operator on `fiberSubspace sk x` defined by central matrix `c`. -/
noncomputable def fiberCentralOp {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {c : ℕ → ℕ → ℂ} (hc : IsFiberCentralMatrix sk x c) :
    fiberSubspace sk x →L[ℂ] fiberSubspace sk x :=
  (fiberCentralOpPre hgood hc).extend (fiberDenseSubmodule sk x).subtypeL

lemma inner_fiberCentralOp_spanVec {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {c : ℕ → ℕ → ℂ} (hc : IsFiberCentralMatrix sk x c)
    (f g : ℕ →₀ ℂ) :
    ⟪fiberCentralOp hgood hc (fiberSpanVec sk x f), fiberSpanVec sk x g⟫_ℂ =
      gramForm c f g := by
  let u : fiberDenseSubmodule sk x :=
    ⟨fiberSpanVec sk x f, fiberSpanMap_mem_fiberFinSpan sk x f⟩
  have hui : IsUniformInducing (fiberDenseSubmodule sk x).subtypeL :=
    Isometry.isUniformInducing fun _ _ ↦ rfl
  have hext : fiberCentralOp hgood hc (fiberSpanVec sk x f) =
      (InnerProductSpace.toDual ℂ (fiberSubspace sk x)).symm
        (fiberCentralDual hgood hc.1 (fiberSubWitness sk x u)) := by
    dsimp only [fiberCentralOp]
    change (fiberCentralOpPre hgood hc).extend (fiberDenseSubmodule sk x).subtypeL
      ((fiberDenseSubmodule sk x).subtypeL u) = _
    rw [ContinuousLinearMap.extend_eq _ (denseRange_fiberDenseSubmodule_subtype sk x) hui u]
    rfl
  rw [hext, InnerProductSpace.toDual_symm_apply, fiberCentralDual_apply_spanVec hgood hc.1]
  have hsub : fiberSpanVec sk x (fiberSubWitness sk x u - f) = 0 := by
    ext1
    change fiberSpanMap sk x (fiberSubWitness sk x u - f) = 0
    rw [map_sub, fiberSpanMap_fiberSubWitness]
    change (fiberSpanMap sk x f) - fiberSpanMap sk x f = 0
    exact sub_self _
  have hbd := gramForm_cs_of_cond1 hgood hc.1 (fiberSubWitness sk x u - f) g
  rw [hsub, norm_zero, zero_mul, norm_le_zero_iff] at hbd
  rw [gramForm_sub_left _ hc.2.1, sub_eq_zero] at hbd
  exact hbd

lemma inner_fiberCentralOp_single {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {c : ℕ → ℕ → ℂ} (hc : IsFiberCentralMatrix sk x c)
    (m n : ℕ) :
    ⟪fiberCentralOp hgood hc (fiberSpanVec sk x (Finsupp.single m 1)),
      fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ = c m n := by
  rw [inner_fiberCentralOp_spanVec hgood hc, gramForm_single]

lemma norm_fiberCentralOp_le {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {c : ℕ → ℕ → ℂ} (hc : IsFiberCentralMatrix sk x c) :
    ‖fiberCentralOp hgood hc‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  rw [one_mul]
  have hcont : Continuous fun v : fiberSubspace sk x ↦
      ‖fiberCentralOp hgood hc v‖ - ‖v‖ :=
    ((fiberCentralOp hgood hc).continuous.norm).sub continuous_norm
  have hle0 : ∀ v : fiberSubspace sk x,
      ‖fiberCentralOp hgood hc v‖ - ‖v‖ ≤ 0 := fun v ↦ by
    refine DenseRange.induction_on (denseRange_fiberDenseSubmodule_subtype sk x) v
      (isClosed_le hcont continuous_const) fun u ↦ ?_
    obtain ⟨f, hf⟩ := exists_fiberSpanMap_eq_of_mem_fiberFinSpan sk x u.2
    have hu_eq : (fiberDenseSubmodule sk x).subtypeL u = fiberSpanVec sk x f := by
      ext1; exact hf.symm
    have hnorm : ‖fiberCentralOp hgood hc (fiberSpanVec sk x f)‖ ≤
        ‖fiberSpanVec sk x f‖ := by
      dsimp only [fiberCentralOp]
      let uf : fiberDenseSubmodule sk x :=
        ⟨fiberSpanVec sk x f, fiberSpanMap_mem_fiberFinSpan sk x f⟩
      have hui : IsUniformInducing (fiberDenseSubmodule sk x).subtypeL :=
        Isometry.isUniformInducing fun _ _ ↦ rfl
      have hext : (fiberCentralOpPre hgood hc).extend (fiberDenseSubmodule sk x).subtypeL
            (fiberSpanVec sk x f) =
          (InnerProductSpace.toDual ℂ (fiberSubspace sk x)).symm
            (fiberCentralDual hgood hc.1 (fiberSubWitness sk x uf)) := by
        change (fiberCentralOpPre hgood hc).extend (fiberDenseSubmodule sk x).subtypeL
          ((fiberDenseSubmodule sk x).subtypeL uf) = _
        rw [ContinuousLinearMap.extend_eq _ (denseRange_fiberDenseSubmodule_subtype sk x) hui uf]
        rfl
      rw [hext, LinearIsometryEquiv.norm_map]
      have hsub_eq : ‖fiberSpanVec sk x (fiberSubWitness sk x uf)‖ =
          ‖fiberSpanVec sk x f‖ := by
        change ‖fiberSpanMap sk x (fiberSubWitness sk x uf)‖ = ‖fiberSpanMap sk x f‖
        rw [fiberSpanMap_fiberSubWitness]
        rfl
      exact (norm_fiberCentralDual_le hgood hc.1 _).trans_eq hsub_eq
    rw [hu_eq]
    exact sub_nonpos.mpr hnorm
  exact sub_nonpos.mp (hle0 w)

lemma fiberCentralOp_star {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {c : ℕ → ℕ → ℂ} (hc : IsFiberCentralMatrix sk x c) :
    star (fiberCentralOp hgood hc) = fiberCentralOp hgood hc := by
  refine fiberOp_ext_single fun m n ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    ← inner_conj_symm, inner_fiberCentralOp_single hgood hc,
    inner_fiberCentralOp_single hgood hc]
  exact (hc.2.1 m n).symm

lemma fiberCentralOp_mul {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {c : ℕ → ℕ → ℂ} (hc : IsFiberCentralMatrix sk x c) :
    fiberCentralOp hgood hc * fiberCentralOp hgood hc = fiberCentralOp hgood hc := by
  refine fiberOp_ext_single fun m n ↦ ?_
  change ⟪fiberCentralOp hgood hc (fiberCentralOp hgood hc
        (fiberSpanVec sk x (Finsupp.single m 1))),
      fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ =
    ⟪fiberCentralOp hgood hc (fiberSpanVec sk x (Finsupp.single m 1)),
      fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ
  have hadj : ⟪fiberCentralOp hgood hc (fiberCentralOp hgood hc
        (fiberSpanVec sk x (Finsupp.single m 1))),
        fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ =
      ⟪fiberCentralOp hgood hc (fiberSpanVec sk x (Finsupp.single m 1)),
        fiberCentralOp hgood hc (fiberSpanVec sk x (Finsupp.single n 1))⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      fiberCentralOp_star hgood hc]
  rw [hadj, inner_fiberCentralOp_single hgood hc]
  have hpars := parseval_fiberOrthoSeq hgood
    (fiberCentralOp hgood hc (fiberSpanVec sk x (Finsupp.single m 1)))
    (fiberCentralOp hgood hc (fiberSpanVec sk x (Finsupp.single n 1)))
  have hterm : ∀ k : ℕ,
      ⟪fiberCentralOp hgood hc (fiberSpanVec sk x (Finsupp.single m 1)),
          fiberOrthoSeq sk x k⟫_ℂ *
        ⟪fiberOrthoSeq sk x k,
          fiberCentralOp hgood hc (fiberSpanVec sk x (Finsupp.single n 1))⟫_ℂ =
      star (gramForm c (gramBasis (fiberKernel sk x) k) (Finsupp.single m 1)) *
        gramForm c (gramBasis (fiberKernel sk x) k) (Finsupp.single n 1) := fun k ↦ by
    have hk1 : ⟪fiberOrthoSeq sk x k,
        fiberCentralOp hgood hc (fiberSpanVec sk x (Finsupp.single n 1))⟫_ℂ =
        gramForm c (gramBasis (fiberKernel sk x) k) (Finsupp.single n 1) := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        fiberCentralOp_star hgood hc]
      exact inner_fiberCentralOp_spanVec hgood hc _ _
    have hk2 : ⟪fiberCentralOp hgood hc (fiberSpanVec sk x (Finsupp.single m 1)),
        fiberOrthoSeq sk x k⟫_ℂ =
        star (gramForm c (gramBasis (fiberKernel sk x) k) (Finsupp.single m 1)) := by
      rw [← inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, fiberCentralOp_star hgood hc]
      exact congrArg star (inner_fiberCentralOp_spanVec hgood hc _ _)
    rw [hk1, hk2]
  simp_rw [hterm] at hpars
  have hlim4 : Tendsto (fun K ↦ ∑ k ∈ Finset.range K,
      star (gramForm c (gramBasis (fiberKernel sk x) k) (Finsupp.single m 1)) *
        gramForm c (gramBasis (fiberKernel sk x) k) (Finsupp.single n 1))
      atTop (𝓝 (c m n)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
    obtain ⟨K₀, hK₀⟩ := hc.2.2.2.1 m n r
    refine ⟨K₀, fun K hK ↦ ?_⟩
    rw [dist_eq_norm]
    exact (hK₀ K hK).trans (by simpa [one_div] using hr)
  exact tendsto_nhds_unique hpars hlim4

lemma norm_sq_fiberCentralOp_spanVec {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {c : ℕ → ℕ → ℂ} (hc : IsFiberCentralMatrix sk x c)
    (f : ℕ →₀ ℂ) :
    ((gramForm c f f).re : ℂ) = gramForm c f f ∧
      0 ≤ (gramForm c f f).re ∧
      (gramForm c f f).re ≤ (gramForm (fiberKernel sk x) f f).re := by
  have heq : gramForm c f f =
      ⟪fiberCentralOp hgood hc (fiberSpanVec sk x f),
        fiberCentralOp hgood hc (fiberSpanVec sk x f)⟫_ℂ := by
    rw [← inner_fiberCentralOp_spanVec hgood hc f f]
    have hq2 : fiberCentralOp hgood hc (fiberCentralOp hgood hc (fiberSpanVec sk x f)) =
        fiberCentralOp hgood hc (fiberSpanVec sk x f) :=
      congrArg (fun T : fiberSubspace sk x →L[ℂ] fiberSubspace sk x ↦
        T (fiberSpanVec sk x f)) (fiberCentralOp_mul hgood hc)
    calc ⟪fiberCentralOp hgood hc (fiberSpanVec sk x f), fiberSpanVec sk x f⟫_ℂ
        = ⟪fiberCentralOp hgood hc (fiberCentralOp hgood hc (fiberSpanVec sk x f)),
            fiberSpanVec sk x f⟫_ℂ := by rw [hq2]
      _ = ⟪fiberCentralOp hgood hc (fiberSpanVec sk x f),
            fiberCentralOp hgood hc (fiberSpanVec sk x f)⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            fiberCentralOp_star hgood hc]
  have hre : (gramForm c f f).re = ‖fiberCentralOp hgood hc (fiberSpanVec sk x f)‖ ^ 2 := by
    rw [heq]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (fiberCentralOp hgood hc (fiberSpanVec sk x f))
  have hreal : ((gramForm c f f).re : ℂ) = gramForm c f f := by
    rw [heq]
    have hs := inner_self_eq_norm_sq (𝕜 := ℂ) (fiberCentralOp hgood hc (fiberSpanVec sk x f))
    change ((RCLike.re ⟪fiberCentralOp hgood hc (fiberSpanVec sk x f),
      fiberCentralOp hgood hc (fiberSpanVec sk x f)⟫_ℂ : ℝ) : ℂ) = _
    rw [hs, Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
      (fiberCentralOp hgood hc (fiberSpanVec sk x f))).symm
  have hnn : 0 ≤ (gramForm c f f).re := by rw [hre]; exact sq_nonneg _
  have hle : (gramForm c f f).re ≤ (gramForm (fiberKernel sk x) f f).re := by
    rw [hre, ← norm_sq_fiberSpanMap hgood f]
    have hq := (fiberCentralOp hgood hc).le_opNorm (fiberSpanVec sk x f)
    have hq1 : ‖fiberCentralOp hgood hc (fiberSpanVec sk x f)‖ ≤
        ‖fiberSpanMap sk x f‖ :=
      hq.trans (mul_le_of_le_one_left (norm_nonneg _) (norm_fiberCentralOp_le hgood hc))
    exact pow_le_pow_left₀ (norm_nonneg _) hq1 2
  exact ⟨hreal, hnn, hle⟩

/-- Linear combination of skeleton vectors `sk.v₀` indexed by `ℕ →₀ ℂ`. -/
noncomputable def skSpanVec (sk : CountableSkeleton H N) : (ℕ →₀ ℂ) →ₗ[ℂ] H :=
  Finsupp.linearCombination ℂ sk.v₀

theorem skSpanVec_def (sk : CountableSkeleton H N) :
    skSpanVec sk = Finsupp.linearCombination ℂ sk.v₀ := rfl

@[simp] lemma skSpanVec_single {sk : CountableSkeleton H N} (m : ℕ) :
    skSpanVec sk (Finsupp.single m 1) = sk.v₀ m := by
  simp [skSpanVec]

lemma denseRange_skSpanSubmodule (sk : CountableSkeleton H N) :
    DenseRange (Submodule.span ℂ (Set.range sk.v₀)).subtypeL := by
  rw [denseRange_iff_closure_range]
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro w _
  have hcl : w ∈ closure (Set.range (TopologicalSpace.denseSeq H)) := by
    rw [(TopologicalSpace.denseRange_denseSeq H).closure_eq]
    exact Set.mem_univ w
  have hsub : Set.range (TopologicalSpace.denseSeq H) ⊆
      Set.range (Submodule.span ℂ (Set.range sk.v₀)).subtypeL := by
    rintro _ ⟨k, rfl⟩
    rw [← sk.hdenseIdx k]
    exact ⟨⟨sk.v₀ (sk.denseIdx k), Submodule.subset_span ⟨sk.denseIdx k, rfl⟩⟩, rfl⟩
  exact closure_mono hsub hcl

lemma fiberDensity_skSpanVec (sk : CountableSkeleton H N) (f g : ℕ →₀ ℂ) :
    fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk)
        (skSpanVec sk f) (skSpanVec sk g) =ᵐ[skMeasure sk]
      fun x ↦ gramForm (fiberKernel sk x) f g := by
  classical
  rw [skMeasure_def]
  let μ := domMeasure sk.z sk.hz_proj sk.hz_comm
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have hl : ∀ (u : H) (g : ℕ →₀ ℂ),
      fiberDensity sk.z sk.hz_proj sk.hz_comm μ u (skSpanVec sk g) =ᵐ[μ]
        fun x ↦ ∑ j ∈ g.support, g j *
          fiberDensity sk.z sk.hz_proj sk.hz_comm μ u (sk.v₀ j) x := by
    intro u g
    have hg : skSpanVec sk g = ∑ j ∈ g.support, g j • sk.v₀ j := by
      simp [skSpanVec, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [hg]
    induction g.support using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        have hu := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u
        have h0 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (0 : H)
        refine ae_eq_of_forall_cantorCyl_setIntegral_eq
          (integrable_fiberDensity sk.z sk.hz_proj sk.hz_comm hu h0) (integrable_zero _ _ _)
          fun m b ↦ ?_
        rw [setIntegral_fiberDensity_cyl sk.z sk.hz_proj sk.hz_comm hu h0 m b]
        simp
    | @insert a s has ih =>
        rw [Finset.sum_insert has]
        have hrhs : (fun x ↦ ∑ j ∈ insert a s, g j *
            fiberDensity sk.z sk.hz_proj sk.hz_comm μ u (sk.v₀ j) x) =
            fun x ↦ g a * fiberDensity sk.z sk.hz_proj sk.hz_comm μ u (sk.v₀ a) x +
              ∑ j ∈ s, g j * fiberDensity sk.z sk.hz_proj sk.hz_comm μ u (sk.v₀ j) x := by
          ext x; rw [Finset.sum_insert has]
        rw [hrhs]
        have hu := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u
        have ha_ac := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (g a • sk.v₀ a)
        have hs_ac := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm
          (∑ j ∈ s, g j • sk.v₀ j)
        have ha0 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ a)
        filter_upwards [fiberDensity_add_right sk.z sk.hz_proj sk.hz_comm hu ha_ac hs_ac,
          fiberDensity_smul_right sk.z sk.hz_proj sk.hz_comm (g a) hu ha0, ih] with x h1 h2 h3
        rw [h1, h2, h3]
  have hf : skSpanVec sk f = ∑ i ∈ f.support, f i • sk.v₀ i := by
    simp [skSpanVec, Finsupp.linearCombination_apply, Finsupp.sum]
  have hr : ∀ i ∈ f.support,
      fiberDensity sk.z sk.hz_proj sk.hz_comm μ (sk.v₀ i) (skSpanVec sk g) =ᵐ[μ]
        fun x ↦ ∑ j ∈ g.support, g j * fiberKernel sk x i j := fun i _ ↦
    hl (sk.v₀ i) g
  have hall_r : ∀ᵐ x ∂μ, ∀ i ∈ f.support,
      fiberDensity sk.z sk.hz_proj sk.hz_comm μ (sk.v₀ i) (skSpanVec sk g) x =
        ∑ j ∈ g.support, g j * fiberKernel sk x i j :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun hi ↦ hr i hi
  have hleft : fiberDensity sk.z sk.hz_proj sk.hz_comm μ (∑ i ∈ f.support, f i • sk.v₀ i)
        (skSpanVec sk g) =ᵐ[μ]
      fun x ↦ ∑ i ∈ f.support, star (f i) *
        fiberDensity sk.z sk.hz_proj sk.hz_comm μ (sk.v₀ i) (skSpanVec sk g) x := by
    induction f.support using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        have h0 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (0 : H)
        have hv := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (skSpanVec sk g)
        refine ae_eq_of_forall_cantorCyl_setIntegral_eq
          (integrable_fiberDensity sk.z sk.hz_proj sk.hz_comm h0 hv) (integrable_zero _ _ _)
          fun m b ↦ ?_
        rw [setIntegral_fiberDensity_cyl sk.z sk.hz_proj sk.hz_comm h0 hv m b]
        simp
    | @insert a s has ih =>
        rw [Finset.sum_insert has]
        have hrhs : (fun x ↦ ∑ i ∈ insert a s, star (f i) *
            fiberDensity sk.z sk.hz_proj sk.hz_comm μ (sk.v₀ i) (skSpanVec sk g) x) =
            fun x ↦ star (f a) *
              fiberDensity sk.z sk.hz_proj sk.hz_comm μ (sk.v₀ a) (skSpanVec sk g) x +
              ∑ i ∈ s, star (f i) *
                fiberDensity sk.z sk.hz_proj sk.hz_comm μ (sk.v₀ i) (skSpanVec sk g) x := by
          ext x; rw [Finset.sum_insert has]
        rw [hrhs]
        have hv := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (skSpanVec sk g)
        have ha_ac := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (f a • sk.v₀ a)
        have hs_ac := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm
          (∑ i ∈ s, f i • sk.v₀ i)
        have ha0 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ a)
        filter_upwards [fiberDensity_add_left sk.z sk.hz_proj sk.hz_comm ha_ac hs_ac hv,
          fiberDensity_smul_left sk.z sk.hz_proj sk.hz_comm (f a) ha0 hv, ih] with x h1 h2 h3
        rw [h1, h2, h3]
  rw [hf]
  filter_upwards [hleft, hall_r] with x h1 h2
  rw [h1]
  rw [gramForm_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [h2 i hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

lemma cantorRealDensity_skSpanVec (sk : CountableSkeleton H N) (f : ℕ →₀ ℂ) :
    (fun x ↦ (cantorRealDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk)
        (skSpanVec sk f) x : ℂ)) =ᵐ[skMeasure sk]
      fun x ↦ gramForm (fiberKernel sk x) f f := by
  rw [skMeasure_def]
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have hu := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (skSpanVec sk f)
  filter_upwards [fiberDensity_self_eq sk.z sk.hz_proj sk.hz_comm hu,
    fiberDensity_skSpanVec sk f f] with x h1 h2
  exact h1.symm.trans h2

lemma integral_gramForm_fiberKernel_eq (sk : CountableSkeleton H N) (f : ℕ →₀ ℂ) :
    ∫ x, (gramForm (fiberKernel sk x) f f).re ∂skMeasure sk = ‖skSpanVec sk f‖ ^ 2 := by
  rw [skMeasure_def]
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have hu := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (skSpanVec sk f)
  have hae : (fun x ↦ cantorRealDensity sk.z sk.hz_proj sk.hz_comm
      (domMeasure sk.z sk.hz_proj sk.hz_comm) (skSpanVec sk f) x) =ᵐ[
      domMeasure sk.z sk.hz_proj sk.hz_comm]
      fun x ↦ (gramForm (fiberKernel sk x) f f).re := by
    filter_upwards [cantorRealDensity_skSpanVec sk f] with x hx
    exact congrArg Complex.re hx
  rw [← integral_congr_ae hae]
  have huniv : (Set.univ : Set CantorSpace) = cantorCyl 0 Fin.elim0 :=
    (cantorCyl_zero Fin.elim0).symm
  rw [← setIntegral_univ, huniv,
    setIntegral_cantorRealDensity_cyl sk.z sk.hz_proj sk.hz_comm (skSpanVec sk f) hu 0 Fin.elim0,
    cylProj_zero]
  rfl

lemma measurable_gramForm_sigma {σ : CantorSpace → ℕ → ℕ → ℂ}
    (hσ : Measurable σ) (f g : ℕ →₀ ℂ) :
    Measurable (fun x ↦ gramForm (σ x) f g) := by
  simp_rw [gramForm_def]
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  exact measurable_const.mul ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hσ))

lemma integrable_gramForm_fiberKernel (sk : CountableSkeleton H N) (f g : ℕ →₀ ℂ) :
    Integrable (fun x ↦ gramForm (fiberKernel sk x) f g) (skMeasure sk) := by
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have hf := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (skSpanVec sk f)
  have hg := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (skSpanVec sk g)
  exact (integrable_fiberDensity sk.z sk.hz_proj sk.hz_comm hf hg).congr
    (fiberDensity_skSpanVec sk f g)

lemma integrableOn_gramForm_sigma (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ E, IsFiberCentralMatrix sk x (σ x)) (f g : ℕ →₀ ℂ) :
    IntegrableOn (fun x ↦ gramForm (σ x) f g) E (skMeasure sk) := by
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have hf := integrable_gramForm_fiberKernel sk f f
  have hg := integrable_gramForm_fiberKernel sk g g
  have hdom : IntegrableOn (fun x ↦ (‖gramForm (fiberKernel sk x) f f‖ +
      ‖gramForm (fiberKernel sk x) g g‖) / 2) E (skMeasure sk) :=
    ((hf.norm.add hg.norm).div_const 2).integrableOn
  refine Integrable.mono' hdom (measurable_gramForm_sigma hσ f g).aestronglyMeasurable.restrict ?_
  rw [ae_restrict_iff' hE]
  filter_upwards [ae_goodFiber sk] with x hgood hxE
  have hcs := gramForm_cs_of_cond1 hgood (hσ_mem x hxE).1 f g
  have hf_n : ‖fiberSpanVec sk x f‖ ^ 2 = (gramForm (fiberKernel sk x) f f).re := by
    change ‖fiberSpanMap sk x f‖ ^ 2 = _; exact norm_sq_fiberSpanMap hgood f
  have hg_n : ‖fiberSpanVec sk x g‖ ^ 2 = (gramForm (fiberKernel sk x) g g).re := by
    change ‖fiberSpanMap sk x g‖ ^ 2 = _; exact norm_sq_fiberSpanMap hgood g
  have ham : ‖fiberSpanVec sk x f‖ * ‖fiberSpanVec sk x g‖ ≤
      (‖fiberSpanVec sk x f‖ ^ 2 + ‖fiberSpanVec sk x g‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖fiberSpanVec sk x f‖ - ‖fiberSpanVec sk x g‖)]
  have h1 : (gramForm (fiberKernel sk x) f f).re ≤ ‖gramForm (fiberKernel sk x) f f‖ :=
    Complex.re_le_norm _
  have h2 : (gramForm (fiberKernel sk x) g g).re ≤ ‖gramForm (fiberKernel sk x) g g‖ :=
    Complex.re_le_norm _
  linarith [hcs, ham, hf_n, hg_n, h1, h2]

lemma integral_norm_gramForm_sigma_le (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ E, IsFiberCentralMatrix sk x (σ x)) (f g : ℕ →₀ ℂ) :
    ‖∫ x in E, gramForm (σ x) f g ∂skMeasure sk‖ ≤
      ‖skSpanVec sk f‖ * ‖skSpanVec sk g‖ := by
  have hint := integrableOn_gramForm_sigma sk hE hσ hσ_mem f g
  have hint_f := (integrable_gramForm_fiberKernel sk f f).re.integrableOn (s := E)
  have hint_g := (integrable_gramForm_fiberKernel sk g g).re.integrableOn (s := E)
  have hf_le : ∫ x in E, (gramForm (fiberKernel sk x) f f).re ∂skMeasure sk ≤
      ‖skSpanVec sk f‖ ^ 2 := by
    rw [← integral_gramForm_fiberKernel_eq sk f]
    refine setIntegral_le_integral (integrable_gramForm_fiberKernel sk f f).re ?_
    filter_upwards [ae_goodFiber sk] with x hgood
    exact hgood.psd f
  have hg_le : ∫ x in E, (gramForm (fiberKernel sk x) g g).re ∂skMeasure sk ≤
      ‖skSpanVec sk g‖ ^ 2 := by
    rw [← integral_gramForm_fiberKernel_eq sk g]
    refine setIntegral_le_integral (integrable_gramForm_fiberKernel sk g g).re ?_
    filter_upwards [ae_goodFiber sk] with x hgood
    exact hgood.psd g
  have hbd : ∀ t : ℝ, 0 < t →
      ∫ x in E, ‖gramForm (σ x) f g‖ ∂skMeasure sk ≤
        (2 * t)⁻¹ * ‖skSpanVec sk f‖ ^ 2 +
          (t / 2) * ‖skSpanVec sk g‖ ^ 2 := fun t ht ↦ by
    have hpt : ∀ᵐ x ∂(skMeasure sk).restrict E,
        ‖gramForm (σ x) f g‖ ≤
          (2 * t)⁻¹ * (gramForm (fiberKernel sk x) f f).re +
            (t / 2) * (gramForm (fiberKernel sk x) g g).re := by
      rw [ae_restrict_iff' hE]
      filter_upwards [ae_goodFiber sk] with x hgood hxE
      have hcs := gramForm_cs_of_cond1 hgood (hσ_mem x hxE).1 f g
      have hsq : ‖fiberSpanVec sk x f‖ * ‖fiberSpanVec sk x g‖ ≤
          (2 * t)⁻¹ * ‖fiberSpanVec sk x f‖ ^ 2 +
            (t / 2) * ‖fiberSpanVec sk x g‖ ^ 2 := by
        have h4 : 0 ≤ t⁻¹ * ‖fiberSpanVec sk x f‖ ^ 2 -
            2 * (‖fiberSpanVec sk x f‖ * ‖fiberSpanVec sk x g‖) +
            t * ‖fiberSpanVec sk x g‖ ^ 2 := by
          have hid : t * (t⁻¹ * ‖fiberSpanVec sk x f‖ - ‖fiberSpanVec sk x g‖) ^ 2 =
              t⁻¹ * ‖fiberSpanVec sk x f‖ ^ 2 -
                2 * (‖fiberSpanVec sk x f‖ * ‖fiberSpanVec sk x g‖) +
                t * ‖fiberSpanVec sk x g‖ ^ 2 := by
            field_simp [ht.ne']; ring
          rw [← hid]
          exact mul_nonneg ht.le (sq_nonneg _)
        have h1 : 2 * ((2 * t)⁻¹ * ‖fiberSpanVec sk x f‖ ^ 2 +
            (t / 2) * ‖fiberSpanVec sk x g‖ ^ 2) =
            t⁻¹ * ‖fiberSpanVec sk x f‖ ^ 2 + t * ‖fiberSpanVec sk x g‖ ^ 2 := by
          field_simp [ht.ne']
        linarith
      have hf_n : ‖fiberSpanVec sk x f‖ ^ 2 = (gramForm (fiberKernel sk x) f f).re := by
        change ‖fiberSpanMap sk x f‖ ^ 2 = _; exact norm_sq_fiberSpanMap hgood f
      have hg_n : ‖fiberSpanVec sk x g‖ ^ 2 = (gramForm (fiberKernel sk x) g g).re := by
        change ‖fiberSpanMap sk x g‖ ^ 2 = _; exact norm_sq_fiberSpanMap hgood g
      rw [← hf_n, ← hg_n]
      exact hcs.trans hsq
    have hint_rhs := (hint_f.const_mul (2 * t)⁻¹).add (hint_g.const_mul (t / 2))
    have hsplit : ∫ x in E, ((2 * t)⁻¹ * (gramForm (fiberKernel sk x) f f).re +
          (t / 2) * (gramForm (fiberKernel sk x) g g).re) ∂skMeasure sk =
        (2 * t)⁻¹ * (∫ x in E, (gramForm (fiberKernel sk x) f f).re ∂skMeasure sk) +
          (t / 2) * (∫ x in E, (gramForm (fiberKernel sk x) g g).re ∂skMeasure sk) := by
      have hadd := integral_add (hint_f.const_mul (2 * t)⁻¹) (hint_g.const_mul (t / 2))
      rw [integral_const_mul, integral_const_mul] at hadd
      exact hadd
    calc ∫ x in E, ‖gramForm (σ x) f g‖ ∂skMeasure sk
        ≤ ∫ x in E, ((2 * t)⁻¹ * (gramForm (fiberKernel sk x) f f).re +
            (t / 2) * (gramForm (fiberKernel sk x) g g).re) ∂skMeasure sk :=
          integral_mono_ae hint.norm hint_rhs hpt
      _ = (2 * t)⁻¹ * (∫ x in E, (gramForm (fiberKernel sk x) f f).re ∂skMeasure sk) +
            (t / 2) * (∫ x in E, (gramForm (fiberKernel sk x) g g).re ∂skMeasure sk) := hsplit
      _ ≤ (2 * t)⁻¹ * ‖skSpanVec sk f‖ ^ 2 + (t / 2) * ‖skSpanVec sk g‖ ^ 2 := by
          gcongr
  refine (norm_integral_le_integral_norm _).trans ?_
  by_cases hu0 : ‖skSpanVec sk f‖ = 0
  · rw [hu0, zero_mul]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have ht : 0 < ε / (‖skSpanVec sk g‖ ^ 2 + 1) := by positivity
    refine (hbd _ ht).trans ?_
    simp only [hu0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    calc (ε / (‖skSpanVec sk g‖ ^ 2 + 1) / 2) * ‖skSpanVec sk g‖ ^ 2
        ≤ (ε / (‖skSpanVec sk g‖ ^ 2 + 1)) * (‖skSpanVec sk g‖ ^ 2 + 1) := by
          have hden : 0 ≤ ‖skSpanVec sk g‖ ^ 2 + 1 := by positivity
          exact mul_le_mul (by linarith [div_nonneg hε.le hden])
            (by linarith) (sq_nonneg _) (div_nonneg hε.le hden)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  · by_cases hv0 : ‖skSpanVec sk g‖ = 0
    · rw [hv0, mul_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have ht : 0 < ‖skSpanVec sk f‖ ^ 2 / ε := by positivity
      refine (hbd _ ht).trans ?_
      simp only [hv0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      have heq : (2 * (‖skSpanVec sk f‖ ^ 2 / ε))⁻¹ *
          ‖skSpanVec sk f‖ ^ 2 = ε / 2 := by
        field_simp [hu0, hε.ne']
      linarith
    · have hu_pos : 0 < ‖skSpanVec sk f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
      have hv_pos : 0 < ‖skSpanVec sk g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
      refine (hbd (‖skSpanVec sk f‖ / ‖skSpanVec sk g‖) (div_pos hu_pos hv_pos)).trans_eq ?_
      field_simp [hu0, hv0]
      ring

/-- Chosen finite linear-combination witness for a vector in the skeleton span. -/
noncomputable def skSpanWitness (sk : CountableSkeleton H N)
    (u : Submodule.span ℂ (Set.range sk.v₀)) : ℕ →₀ ℂ :=
  Classical.choose (Finsupp.mem_span_range_iff_exists_finsupp.mp u.2)

lemma skSpanVec_witness (sk : CountableSkeleton H N)
    (u : Submodule.span ℂ (Set.range sk.v₀)) :
    skSpanVec sk (skSpanWitness sk u) = (u : H) := by
  exact Classical.choose_spec (Finsupp.mem_span_range_iff_exists_finsupp.mp u.2)

/-- Dense-domain dual functional integrating `gramForm (σ x)` over `E`. -/
noncomputable def globalCentralDualPre (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ E, IsFiberCentralMatrix sk x (σ x))
    (f : ℕ →₀ ℂ) : Submodule.span ℂ (Set.range sk.v₀) →L[ℂ] ℂ :=
  let φ0 : Submodule.span ℂ (Set.range sk.v₀) →ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ ∫ x in E, gramForm (σ x) f (skSpanWitness sk v) ∂skMeasure sk
      map_add' := fun v₁ v₂ ↦ by
        have hsum : skSpanVec sk (skSpanWitness sk (v₁ + v₂) -
            (skSpanWitness sk v₁ + skSpanWitness sk v₂)) = 0 := by
          rw [map_sub, map_add, skSpanVec_witness, skSpanVec_witness, skSpanVec_witness]
          simp [sub_self]
        have hbd := integral_norm_gramForm_sigma_le sk hE hσ hσ_mem f
          (skSpanWitness sk (v₁ + v₂) - (skSpanWitness sk v₁ + skSpanWitness sk v₂))
        rw [hsum, norm_zero, mul_zero, norm_le_zero_iff] at hbd
        have hi1 := integrableOn_gramForm_sigma sk hE hσ hσ_mem f (skSpanWitness sk (v₁ + v₂))
        have hi2 := integrableOn_gramForm_sigma sk hE hσ hσ_mem f (skSpanWitness sk v₁)
        have hi3 := integrableOn_gramForm_sigma sk hE hσ hσ_mem f (skSpanWitness sk v₂)
        have hae : (fun x ↦ gramForm (σ x) f
            (skSpanWitness sk (v₁ + v₂) - (skSpanWitness sk v₁ + skSpanWitness sk v₂))) =
            fun x ↦ gramForm (σ x) f (skSpanWitness sk (v₁ + v₂)) -
              (gramForm (σ x) f (skSpanWitness sk v₁) +
                gramForm (σ x) f (skSpanWitness sk v₂)) := by
          ext x; rw [gramForm_sub_right, gramForm_add_right]
        rw [hae] at hbd
        have hsub : ∫ x in E, gramForm (σ x) f (skSpanWitness sk (v₁ + v₂)) -
              (gramForm (σ x) f (skSpanWitness sk v₁) +
                gramForm (σ x) f (skSpanWitness sk v₂)) ∂skMeasure sk =
            (∫ x in E, gramForm (σ x) f (skSpanWitness sk (v₁ + v₂)) ∂skMeasure sk) -
              ((∫ x in E, gramForm (σ x) f (skSpanWitness sk v₁) ∂skMeasure sk) +
                (∫ x in E, gramForm (σ x) f (skSpanWitness sk v₂) ∂skMeasure sk)) := by
          have hs := integral_sub hi1 (hi2.add hi3)
          dsimp only [Pi.add_apply] at hs
          rw [integral_add hi2 hi3] at hs
          exact hs
        rw [hsub, sub_eq_zero] at hbd
        exact hbd
      map_smul' := fun r v ↦ by
        have hsm : skSpanVec sk (skSpanWitness sk (r • v) - r • skSpanWitness sk v) = 0 := by
          rw [map_sub, map_smul, skSpanVec_witness, skSpanVec_witness]
          simp [sub_self]
        have hbd := integral_norm_gramForm_sigma_le sk hE hσ hσ_mem f
          (skSpanWitness sk (r • v) - r • skSpanWitness sk v)
        rw [hsm, norm_zero, mul_zero, norm_le_zero_iff] at hbd
        have hi1 := integrableOn_gramForm_sigma sk hE hσ hσ_mem f (skSpanWitness sk (r • v))
        have hi2 := integrableOn_gramForm_sigma sk hE hσ hσ_mem f (skSpanWitness sk v)
        have hae : ∀ x,
            gramForm (σ x) f (skSpanWitness sk (r • v) - r • skSpanWitness sk v) =
            gramForm (σ x) f (skSpanWitness sk (r • v)) -
              r * gramForm (σ x) f (skSpanWitness sk v) := fun x ↦ by
          rw [gramForm_sub_right, gramForm_smul_right]
        simp_rw [hae] at hbd
        rw [integral_sub hi1 (hi2.const_mul r), integral_const_mul, sub_eq_zero] at hbd
        exact hbd }
  φ0.mkContinuous ‖skSpanVec sk f‖ fun v ↦ by
    simpa [φ0, skSpanVec_witness] using
      integral_norm_gramForm_sigma_le sk hE hσ hσ_mem f (skSpanWitness sk v)

/-- Continuous dual extension of `globalCentralDualPre` to `H`. -/
noncomputable def globalCentralDual (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ E, IsFiberCentralMatrix sk x (σ x))
    (f : ℕ →₀ ℂ) : StrongDual ℂ H :=
  (globalCentralDualPre sk hE hσ hσ_mem f).extend
    (Submodule.span ℂ (Set.range sk.v₀)).subtypeL

private lemma globalCentralDual_apply_skSpanVec (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ E, IsFiberCentralMatrix sk x (σ x))
    (f g : ℕ →₀ ℂ) :
    globalCentralDual sk hE hσ hσ_mem f (skSpanVec sk g) =
      ∫ x in E, gramForm (σ x) f g ∂skMeasure sk := by
  have hg_mem : skSpanVec sk g ∈ Submodule.span ℂ (Set.range sk.v₀) := by
    simp only [skSpanVec, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let u : Submodule.span ℂ (Set.range sk.v₀) := ⟨skSpanVec sk g, hg_mem⟩
  have hui : IsUniformInducing (Submodule.span ℂ (Set.range sk.v₀)).subtypeL :=
    Isometry.isUniformInducing fun _ _ ↦ rfl
  have hsub : skSpanVec sk (skSpanWitness sk u - g) = 0 := by
    rw [map_sub, skSpanVec_witness]
    exact sub_self _
  have hbd := integral_norm_gramForm_sigma_le sk hE hσ hσ_mem f (skSpanWitness sk u - g)
  rw [hsub, norm_zero, mul_zero, norm_le_zero_iff] at hbd
  have hi1 := integrableOn_gramForm_sigma sk hE hσ hσ_mem f (skSpanWitness sk u)
  have hi2 := integrableOn_gramForm_sigma sk hE hσ hσ_mem f g
  have hae : ∀ x, gramForm (σ x) f (skSpanWitness sk u - g) =
      gramForm (σ x) f (skSpanWitness sk u) - gramForm (σ x) f g := fun x ↦
    gramForm_sub_right _ _ _ _
  simp_rw [hae] at hbd
  rw [integral_sub hi1 hi2, sub_eq_zero] at hbd
  dsimp only [globalCentralDual]
  change (globalCentralDualPre sk hE hσ hσ_mem f).extend
    (Submodule.span ℂ (Set.range sk.v₀)).subtypeL
    ((Submodule.span ℂ (Set.range sk.v₀)).subtypeL u) = _
  rw [ContinuousLinearMap.extend_eq _ (denseRange_skSpanSubmodule sk) hui u]
  exact hbd

private lemma norm_globalCentralDual_le (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ E, IsFiberCentralMatrix sk x (σ x))
    (f : ℕ →₀ ℂ) :
    ‖globalCentralDual sk hE hσ hσ_mem f‖ ≤ ‖skSpanVec sk f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
  have hcont : Continuous fun v : H ↦
      ‖globalCentralDual sk hE hσ hσ_mem f v‖ - ‖skSpanVec sk f‖ * ‖v‖ :=
    ((globalCentralDual sk hE hσ hσ_mem f).continuous.norm).sub
      (continuous_const.mul continuous_norm)
  have hle0 : ∀ v : H,
      ‖globalCentralDual sk hE hσ hσ_mem f v‖ -
        ‖skSpanVec sk f‖ * ‖v‖ ≤ 0 := fun v ↦ by
    refine DenseRange.induction_on (denseRange_skSpanSubmodule sk) v
      (isClosed_le hcont continuous_const) fun u ↦ ?_
    have hu_eq : (Submodule.span ℂ (Set.range sk.v₀)).subtypeL u =
        skSpanVec sk (skSpanWitness sk u) :=
      (skSpanVec_witness sk u).symm
    rw [hu_eq, globalCentralDual_apply_skSpanVec sk hE hσ hσ_mem f (skSpanWitness sk u)]
    exact sub_nonpos.mpr (integral_norm_gramForm_sigma_le sk hE hσ hσ_mem f (skSpanWitness sk u))
  exact sub_nonpos.mp (hle0 w)

/-- Dense-domain bounded operator defined from `globalCentralDual`. -/
noncomputable def globalCentralOpPre (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ E, IsFiberCentralMatrix sk x (σ x)) :
    Submodule.span ℂ (Set.range sk.v₀) →L[ℂ] H :=
  let L : Submodule.span ℂ (Set.range sk.v₀) →ₗ[ℂ] H :=
    { toFun := fun u ↦
        (InnerProductSpace.toDual ℂ H).symm
          (globalCentralDual sk hE hσ hσ_mem (skSpanWitness sk u))
      map_add' := fun u₁ u₂ ↦ by
        apply (InnerProductSpace.toDual ℂ H).injective
        ext w
        simp only [LinearIsometryEquiv.apply_symm_apply, map_add, add_apply]
        refine DenseRange.induction_on (denseRange_skSpanSubmodule sk) w
          (isClosed_eq (globalCentralDual sk hE hσ hσ_mem _).continuous
            ((globalCentralDual sk hE hσ hσ_mem _).continuous.add
              (globalCentralDual sk hE hσ hσ_mem _).continuous)) fun v ↦ ?_
        have hv_eq : (Submodule.span ℂ (Set.range sk.v₀)).subtypeL v =
            skSpanVec sk (skSpanWitness sk v) := (skSpanVec_witness sk v).symm
        change (globalCentralDual sk hE hσ hσ_mem _) _ =
          (globalCentralDual sk hE hσ hσ_mem _) _ + (globalCentralDual sk hE hσ hσ_mem _) _
        rw [hv_eq, globalCentralDual_apply_skSpanVec, globalCentralDual_apply_skSpanVec,
          globalCentralDual_apply_skSpanVec]
        have hsum : skSpanVec sk (skSpanWitness sk (u₁ + u₂) -
            (skSpanWitness sk u₁ + skSpanWitness sk u₂)) = 0 := by
          rw [map_sub, map_add, skSpanVec_witness, skSpanVec_witness, skSpanVec_witness]
          simp [sub_self]
        have hbd := integral_norm_gramForm_sigma_le sk hE hσ hσ_mem
          (skSpanWitness sk (u₁ + u₂) - (skSpanWitness sk u₁ + skSpanWitness sk u₂))
          (skSpanWitness sk v)
        rw [hsum, norm_zero, zero_mul, norm_le_zero_iff] at hbd
        have hi1 := integrableOn_gramForm_sigma sk hE hσ hσ_mem
          (skSpanWitness sk (u₁ + u₂)) (skSpanWitness sk v)
        have hi2 := integrableOn_gramForm_sigma sk hE hσ hσ_mem
          (skSpanWitness sk u₁) (skSpanWitness sk v)
        have hi3 := integrableOn_gramForm_sigma sk hE hσ hσ_mem
          (skSpanWitness sk u₂) (skSpanWitness sk v)
        have hae : ∀ᵐ x ∂(skMeasure sk).restrict E,
            gramForm (σ x) (skSpanWitness sk (u₁ + u₂) -
              (skSpanWitness sk u₁ + skSpanWitness sk u₂)) (skSpanWitness sk v) =
            gramForm (σ x) (skSpanWitness sk (u₁ + u₂)) (skSpanWitness sk v) -
              (gramForm (σ x) (skSpanWitness sk u₁) (skSpanWitness sk v) +
                gramForm (σ x) (skSpanWitness sk u₂) (skSpanWitness sk v)) := by
          rw [ae_restrict_iff' hE]
          refine Eventually.of_forall fun x hxE ↦ ?_
          have hconj := (hσ_mem x hxE).2.1
          rw [gramForm_sub_left _ hconj, gramForm_add_left _ hconj]
        rw [integral_congr_ae hae] at hbd
        have hsub : ∫ x in E,
              gramForm (σ x) (skSpanWitness sk (u₁ + u₂)) (skSpanWitness sk v) -
              (gramForm (σ x) (skSpanWitness sk u₁) (skSpanWitness sk v) +
                gramForm (σ x) (skSpanWitness sk u₂) (skSpanWitness sk v)) ∂skMeasure sk =
            (∫ x in E, gramForm (σ x) (skSpanWitness sk (u₁ + u₂)) (skSpanWitness sk v)
              ∂skMeasure sk) -
              ((∫ x in E, gramForm (σ x) (skSpanWitness sk u₁) (skSpanWitness sk v)
                ∂skMeasure sk) +
                (∫ x in E, gramForm (σ x) (skSpanWitness sk u₂) (skSpanWitness sk v)
                  ∂skMeasure sk)) := by
          have hs := integral_sub hi1 (hi2.add hi3)
          dsimp only [Pi.add_apply] at hs
          rw [integral_add hi2 hi3] at hs
          exact hs
        rw [hsub, sub_eq_zero] at hbd
        exact hbd
      map_smul' := fun r u ↦ by
        apply (InnerProductSpace.toDual ℂ H).injective
        ext w
        have hsymm : (InnerProductSpace.toDual ℂ H)
            (r • (InnerProductSpace.toDual ℂ H).symm
              (globalCentralDual sk hE hσ hσ_mem (skSpanWitness sk u))) w =
            star r * globalCentralDual sk hE hσ hσ_mem (skSpanWitness sk u) w := by
          change ⟪r • (InnerProductSpace.toDual ℂ H).symm
            (globalCentralDual sk hE hσ hσ_mem (skSpanWitness sk u)), w⟫_ℂ = _
          rw [inner_smul_left, InnerProductSpace.toDual_symm_apply]
          rfl
        simp only [LinearIsometryEquiv.apply_symm_apply, RingHom.id_apply]
        rw [hsymm]
        refine DenseRange.induction_on (denseRange_skSpanSubmodule sk) w
          (isClosed_eq (globalCentralDual sk hE hσ hσ_mem _).continuous
            (continuous_const.mul (globalCentralDual sk hE hσ hσ_mem _).continuous)) fun v ↦ ?_
        have hv_eq : (Submodule.span ℂ (Set.range sk.v₀)).subtypeL v =
            skSpanVec sk (skSpanWitness sk v) := (skSpanVec_witness sk v).symm
        change (globalCentralDual sk hE hσ hσ_mem _) _ =
          star r * (globalCentralDual sk hE hσ hσ_mem _) _
        rw [hv_eq, globalCentralDual_apply_skSpanVec, globalCentralDual_apply_skSpanVec]
        have hsm : skSpanVec sk (skSpanWitness sk (r • u) - r • skSpanWitness sk u) = 0 := by
          rw [map_sub, map_smul, skSpanVec_witness, skSpanVec_witness]
          simp [sub_self]
        have hbd := integral_norm_gramForm_sigma_le sk hE hσ hσ_mem
          (skSpanWitness sk (r • u) - r • skSpanWitness sk u) (skSpanWitness sk v)
        rw [hsm, norm_zero, zero_mul, norm_le_zero_iff] at hbd
        have hi1 := integrableOn_gramForm_sigma sk hE hσ hσ_mem
          (skSpanWitness sk (r • u)) (skSpanWitness sk v)
        have hi2 := integrableOn_gramForm_sigma sk hE hσ hσ_mem
          (skSpanWitness sk u) (skSpanWitness sk v)
        have hae : ∀ᵐ x ∂(skMeasure sk).restrict E,
            gramForm (σ x) (skSpanWitness sk (r • u) - r • skSpanWitness sk u)
              (skSpanWitness sk v) =
            gramForm (σ x) (skSpanWitness sk (r • u)) (skSpanWitness sk v) -
              star r * gramForm (σ x) (skSpanWitness sk u) (skSpanWitness sk v) := by
          rw [ae_restrict_iff' hE]
          refine Eventually.of_forall fun x hxE ↦ ?_
          have hconj := (hσ_mem x hxE).2.1
          rw [gramForm_sub_left _ hconj, gramForm_smul_left _ hconj]
        rw [integral_congr_ae hae, integral_sub hi1 (hi2.const_mul (star r)),
          integral_const_mul, sub_eq_zero] at hbd
        exact hbd }
  L.mkContinuous 1 fun u ↦ by
    rw [one_mul]
    change ‖(InnerProductSpace.toDual ℂ H).symm
      (globalCentralDual sk hE hσ hσ_mem (skSpanWitness sk u))‖ ≤ ‖u‖
    rw [LinearIsometryEquiv.norm_map]
    exact (norm_globalCentralDual_le sk hE hσ hσ_mem _).trans_eq (by
      rw [skSpanVec_witness]; rfl)

/-- Continuous extension of `globalCentralOpPre` to `H →L[ℂ] H`. -/
noncomputable def globalCentralOp (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ E, IsFiberCentralMatrix sk x (σ x)) : H →L[ℂ] H :=
  (globalCentralOpPre sk hE hσ hσ_mem).extend (Submodule.span ℂ (Set.range sk.v₀)).subtypeL

lemma inner_globalCentralOp_skSpanVec (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ E, IsFiberCentralMatrix sk x (σ x)) (f g : ℕ →₀ ℂ) :
    ⟪globalCentralOp sk hE hσ hσ_mem (skSpanVec sk f), skSpanVec sk g⟫_ℂ =
      ∫ x in E, gramForm (σ x) f g ∂skMeasure sk := by
  have hf_mem : skSpanVec sk f ∈ Submodule.span ℂ (Set.range sk.v₀) := by
    simp only [skSpanVec, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let u : Submodule.span ℂ (Set.range sk.v₀) := ⟨skSpanVec sk f, hf_mem⟩
  have hui : IsUniformInducing (Submodule.span ℂ (Set.range sk.v₀)).subtypeL :=
    Isometry.isUniformInducing fun _ _ ↦ rfl
  have hext : globalCentralOp sk hE hσ hσ_mem (skSpanVec sk f) =
      (InnerProductSpace.toDual ℂ H).symm
        (globalCentralDual sk hE hσ hσ_mem (skSpanWitness sk u)) := by
    dsimp only [globalCentralOp]
    change (globalCentralOpPre sk hE hσ hσ_mem).extend
      (Submodule.span ℂ (Set.range sk.v₀)).subtypeL
      ((Submodule.span ℂ (Set.range sk.v₀)).subtypeL u) = _
    rw [ContinuousLinearMap.extend_eq _ (denseRange_skSpanSubmodule sk) hui u]
    rfl
  rw [hext, InnerProductSpace.toDual_symm_apply, globalCentralDual_apply_skSpanVec]
  have hsub : skSpanVec sk (skSpanWitness sk u - f) = 0 := by
    rw [map_sub, skSpanVec_witness]; exact sub_self _
  have hbd := integral_norm_gramForm_sigma_le sk hE hσ hσ_mem (skSpanWitness sk u - f) g
  rw [hsub, norm_zero, zero_mul, norm_le_zero_iff] at hbd
  have hi1 := integrableOn_gramForm_sigma sk hE hσ hσ_mem (skSpanWitness sk u) g
  have hi2 := integrableOn_gramForm_sigma sk hE hσ hσ_mem f g
  have hae : ∀ᵐ x ∂(skMeasure sk).restrict E,
      gramForm (σ x) (skSpanWitness sk u - f) g =
        gramForm (σ x) (skSpanWitness sk u) g - gramForm (σ x) f g := by
    rw [ae_restrict_iff' hE]
    refine Eventually.of_forall fun x hxE ↦ gramForm_sub_left _ (hσ_mem x hxE).2.1 _ _ _
  rw [integral_congr_ae hae, integral_sub hi1 hi2, sub_eq_zero] at hbd
  exact hbd

lemma inner_globalCentralOp_v0 (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ E, IsFiberCentralMatrix sk x (σ x)) (m n : ℕ) :
    ⟪globalCentralOp sk hE hσ hσ_mem (sk.v₀ m), sk.v₀ n⟫_ℂ =
      ∫ x in E, σ x m n ∂skMeasure sk := by
  have h := inner_globalCentralOp_skSpanVec sk hE hσ hσ_mem (Finsupp.single m 1)
    (Finsupp.single n 1)
  simpa [skSpanVec_single, gramForm_single] using h

lemma norm_globalCentralOp_le (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ E, IsFiberCentralMatrix sk x (σ x)) :
    ‖globalCentralOp sk hE hσ hσ_mem‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  rw [one_mul]
  have hcont : Continuous fun v : H ↦
      ‖globalCentralOp sk hE hσ hσ_mem v‖ - ‖v‖ :=
    ((globalCentralOp sk hE hσ hσ_mem).continuous.norm).sub continuous_norm
  have hle0 : ∀ v : H, ‖globalCentralOp sk hE hσ hσ_mem v‖ - ‖v‖ ≤ 0 := fun v ↦ by
    refine DenseRange.induction_on (denseRange_skSpanSubmodule sk) v
      (isClosed_le hcont continuous_const) fun u ↦ ?_
    let Ppre := globalCentralOp sk hE hσ hσ_mem
    have hui : IsUniformInducing (Submodule.span ℂ (Set.range sk.v₀)).subtypeL :=
      Isometry.isUniformInducing fun _ _ ↦ rfl
    have hext : Ppre ((Submodule.span ℂ (Set.range sk.v₀)).subtypeL u) =
        (InnerProductSpace.toDual ℂ H).symm
          (globalCentralDual sk hE hσ hσ_mem (skSpanWitness sk u)) := by
      change (globalCentralOpPre sk hE hσ hσ_mem).extend
        (Submodule.span ℂ (Set.range sk.v₀)).subtypeL
        ((Submodule.span ℂ (Set.range sk.v₀)).subtypeL u) = _
      rw [ContinuousLinearMap.extend_eq _ (denseRange_skSpanSubmodule sk) hui u]
      rfl
    change ‖Ppre ((Submodule.span ℂ (Set.range sk.v₀)).subtypeL u)‖ -
      ‖((Submodule.span ℂ (Set.range sk.v₀)).subtypeL u)‖ ≤ 0
    rw [hext, LinearIsometryEquiv.norm_map]
    refine sub_nonpos.mpr ((norm_globalCentralDual_le sk hE hσ hσ_mem _).trans_eq ?_)
    rw [skSpanVec_witness]; rfl
  exact sub_nonpos.mp (hle0 w)

lemma globalCentralOp_star (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ E, IsFiberCentralMatrix sk x (σ x)) :
    star (globalCentralOp sk hE hσ hσ_mem) = globalCentralOp sk hE hσ hσ_mem := by
  let P := globalCentralOp sk hE hσ hσ_mem
  have hv_eq : ∀ m n : ℕ,
      ⟪star P (sk.v₀ m), sk.v₀ n⟫_ℂ = ⟪P (sk.v₀ m), sk.v₀ n⟫_ℂ := fun m n ↦ by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      ← inner_conj_symm]
    change star ⟪P (sk.v₀ n), sk.v₀ m⟫_ℂ = ⟪P (sk.v₀ m), sk.v₀ n⟫_ℂ
    rw [inner_globalCentralOp_v0, inner_globalCentralOp_v0]
    have hcomp := ContinuousLinearMap.integral_comp_comm (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      (integrableOn_gramForm_sigma sk hE hσ hσ_mem (Finsupp.single n 1) (Finsupp.single m 1))
    simp only [gramForm_single] at hcomp
    have hconj_eq : ∀ᵐ x ∂(skMeasure sk).restrict E,
        (Complex.conjCLE : ℂ →L[ℝ] ℂ) (σ x n m) = σ x m n := by
      rw [ae_restrict_iff' hE]
      refine Eventually.of_forall fun x hxE ↦ ?_
      change star (σ x n m) = σ x m n
      exact ((hσ_mem x hxE).2.1 m n).symm
    have hcomp' : (Complex.conjCLE : ℂ →L[ℝ] ℂ) (∫ x in E, σ x n m ∂skMeasure sk) =
        ∫ x in E, (Complex.conjCLE : ℂ →L[ℝ] ℂ) (σ x n m) ∂skMeasure sk := by
      simpa using hcomp.symm
    exact hcomp'.trans (integral_congr_ae hconj_eq)
  have hdense_v0 : DenseRange (fun k : ℕ ↦ sk.v₀ (sk.denseIdx k)) := by
    have heq : (fun k : ℕ ↦ sk.v₀ (sk.denseIdx k)) = TopologicalSpace.denseSeq H := by
      ext k; exact sk.hdenseIdx k
    rw [heq]; exact TopologicalSpace.denseRange_denseSeq H
  ext u
  refine ext_inner_right ℂ fun v ↦ ?_
  have h1 : ∀ m : ℕ, ⟪star P (sk.v₀ m), v⟫_ℂ = ⟪P (sk.v₀ m), v⟫_ℂ :=
    fun m ↦ by
    have heq_f := hdense_v0.equalizer (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id) (funext fun k ↦ hv_eq m (sk.denseIdx k))
    exact congrFun heq_f v
  have heq_u := hdense_v0.equalizer
    (((star P).continuous).inner continuous_const)
    ((P.continuous).inner continuous_const) (funext fun k ↦ h1 (sk.denseIdx k))
  exact congrFun heq_u u

lemma globalCentralOp_nonneg_and_le_one (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ E, IsFiberCentralMatrix sk x (σ x)) :
    0 ≤ globalCentralOp sk hE hσ hσ_mem ∧
      globalCentralOp sk hE hσ hσ_mem ≤ 1 := by
  let P := globalCentralOp sk hE hσ hσ_mem
  have hP_sa : IsSelfAdjoint P := globalCentralOp_star sk hE hσ hσ_mem
  have hspan_bd : ∀ u : Submodule.span ℂ (Set.range sk.v₀),
      0 ≤ (⟪(u : H), P (u : H)⟫_ℂ).re ∧
        (⟪(u : H), P (u : H)⟫_ℂ).re ≤ ‖(u : H)‖ ^ 2 := fun u ↦ by
    let f := skSpanWitness sk u
    have hu : (u : H) = skSpanVec sk f := (skSpanVec_witness sk u).symm
    have heq : ⟪(u : H), P (u : H)⟫_ℂ = ⟪P (skSpanVec sk f), skSpanVec sk f⟫_ℂ := by
      rw [hu, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        hP_sa.star_eq]
    rw [heq, inner_globalCentralOp_skSpanVec sk hE hσ hσ_mem f f]
    have hae_nn : ∀ᵐ x ∂(skMeasure sk).restrict E,
        ((0 : ℝ) ≤ (gramForm (σ x) f f).re) ∧
          ((gramForm (σ x) f f).re ≤ (gramForm (fiberKernel sk x) f f).re) := by
      rw [ae_restrict_iff' hE]
      filter_upwards [ae_goodFiber sk] with x hgood hxE
      have h := norm_sq_fiberCentralOp_spanVec hgood (hσ_mem x hxE) f
      exact ⟨h.2.1, h.2.2⟩
    have hint := integrableOn_gramForm_sigma sk hE hσ hσ_mem f f
    have hint_re : Integrable (fun x ↦ (gramForm (σ x) f f).re) ((skMeasure sk).restrict E) :=
      hint.re
    have hre_int : (∫ x in E, gramForm (σ x) f f ∂skMeasure sk).re =
        ∫ x in E, (gramForm (σ x) f f).re ∂skMeasure sk := by
      have hcomp := ContinuousLinearMap.integral_comp_comm (Complex.reCLM : ℂ →L[ℝ] ℝ) hint
      simpa using hcomp.symm
    rw [hre_int]
    refine ⟨integral_nonneg_of_ae (hae_nn.mono fun _ h ↦ h.1), ?_⟩
    have hk_int := (integrable_gramForm_fiberKernel sk f f).re
    calc ∫ x in E, (gramForm (σ x) f f).re ∂skMeasure sk
        ≤ ∫ x in E, (gramForm (fiberKernel sk x) f f).re ∂skMeasure sk :=
          integral_mono_ae hint_re hk_int.integrableOn (hae_nn.mono fun _ h ↦ h.2)
      _ ≤ ∫ x, (gramForm (fiberKernel sk x) f f).re ∂skMeasure sk :=
          setIntegral_le_integral hk_int (by
            filter_upwards [ae_goodFiber sk] with x hgood; exact hgood.psd f)
      _ = ‖skSpanVec sk f‖ ^ 2 := integral_gramForm_fiberKernel_eq sk f
      _ = ‖(u : H)‖ ^ 2 := by rw [hu]
  have hall_bd : ∀ w : H,
      0 ≤ (⟪w, P w⟫_ℂ).re ∧ (⟪w, P w⟫_ℂ).re ≤ ‖w‖ ^ 2 := fun w ↦ by
    have hc_re : Continuous fun v : H ↦ (⟪v, P v⟫_ℂ).re :=
      Complex.continuous_re.comp (continuous_id.inner P.continuous)
    have h1 : 0 ≤ (⟪w, P w⟫_ℂ).re := by
      have hle : ∀ v : H, 0 ≤ (⟪v, P v⟫_ℂ).re := fun v ↦
        DenseRange.induction_on (denseRange_skSpanSubmodule sk) v
          (isClosed_le continuous_const hc_re) fun u ↦ (hspan_bd u).1
      exact hle w
    have h2 : (⟪w, P w⟫_ℂ).re ≤ ‖w‖ ^ 2 := by
      have hle : ∀ v : H, (⟪v, P v⟫_ℂ).re ≤ ‖v‖ ^ 2 := fun v ↦
        DenseRange.induction_on (denseRange_skSpanSubmodule sk) v
          (isClosed_le hc_re (continuous_norm.pow 2)) fun u ↦ (hspan_bd u).2
      exact hle w
    exact ⟨h1, h2⟩
  have hP_symm : (P : H →ₗ[ℂ] H).IsSymmetric := fun u v ↦ by
    change ⟪P u, v⟫_ℂ = ⟪u, P v⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hP_sa.star_eq]
  have hre_self : ∀ w : H, P.reApplyInnerSelf w = (⟪w, P w⟫_ℂ).re := fun w ↦ by
    change (⟪P w, w⟫_ℂ).re = (⟪w, P w⟫_ℂ).re
    exact congrArg Complex.re (hP_symm w w)
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.nonneg_iff_isPositive]
    exact ⟨hP_symm, fun w ↦ by rw [hre_self]; exact (hall_bd w).1⟩
  · rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive]
    have hsub_symm : ((1 - P : H →L[ℂ] H) : H →ₗ[ℂ] H).IsSymmetric := fun u v ↦ by
      change ⟪(1 - P) u, v⟫_ℂ = ⟪u, (1 - P) v⟫_ℂ
      simp only [sub_apply, one_apply_eq_self, inner_sub_left, inner_sub_right]
      exact congrArg (fun z ↦ ⟪u, v⟫_ℂ - z) (hP_symm u v)
    refine ⟨hsub_symm, fun w ↦ ?_⟩
    change 0 ≤ (⟪(1 - P) w, w⟫_ℂ).re
    rw [sub_apply, one_apply_eq_self, inner_sub_left, Complex.sub_re]
    have hPw : (⟪P w, w⟫_ℂ).re = (⟪w, P w⟫_ℂ).re := congrArg Complex.re (hP_symm w w)
    have hww : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) w
    linarith [(hall_bd w).2, hww, hPw]

lemma globalCentralOp_comm_N (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ E, IsFiberCentralMatrix sk x (σ x))
    {T : H →L[ℂ] H} (hT : T ∈ N) :
    globalCentralOp sk hE hσ hσ_mem * T = T * globalCentralOp sk hE hσ hσ_mem := by
  let P := globalCentralOp sk hE hσ hσ_mem
  have hdense_v0 : DenseRange (fun k : ℕ ↦ sk.v₀ (sk.denseIdx k)) := by
    have heq : (fun k : ℕ ↦ sk.v₀ (sk.denseIdx k)) = TopologicalSpace.denseSeq H := by
      ext k; exact sk.hdenseIdx k
    rw [heq]; exact TopologicalSpace.denseRange_denseSeq H
  have ha_comm : ∀ a : ℕ, P * sk.a₀ a = sk.a₀ a * P := fun a ↦ by
    have hv_eq : ∀ m n : ℕ,
        ⟪(P * sk.a₀ a) (sk.v₀ m), sk.v₀ n⟫_ℂ =
          ⟪(sk.a₀ a * P) (sk.v₀ m), sk.v₀ n⟫_ℂ :=
      fun m n ↦ by
      have hL1 : (P * sk.a₀ a) (sk.v₀ m) = P (sk.v₀ (sk.actIdx a m)) := by
        change P (sk.a₀ a (sk.v₀ m)) = _; rw [sk.hactIdx]
      have hL2 : sk.v₀ (sk.actIdx a m) =
          sk.v₀ (sk.actIdx (sk.starIdx (sk.starIdx a)) m) := by
        rw [sk.hactIdx, sk.hactIdx, sk.hstarIdx, sk.hstarIdx, star_star]
      have hR1 : ⟪(sk.a₀ a * P) (sk.v₀ m), sk.v₀ n⟫_ℂ =
          ⟪P (sk.v₀ m), sk.v₀ (sk.actIdx (sk.starIdx a) n)⟫_ℂ := by
        change ⟪sk.a₀ a (P (sk.v₀ m)), sk.v₀ n⟫_ℂ = _
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          ← sk.hstarIdx, ← sk.hactIdx]
      rw [hL1, hL2, hR1, inner_globalCentralOp_v0, inner_globalCentralOp_v0]
      refine setIntegral_congr_fun hE fun x hxE ↦ ?_
      exact (hσ_mem x hxE).2.2.1 (sk.starIdx a) m n
    ext u
    refine ext_inner_right ℂ fun v ↦ ?_
    have h1 : ∀ m : ℕ,
        ⟪(P * sk.a₀ a) (sk.v₀ m), v⟫_ℂ = ⟪(sk.a₀ a * P) (sk.v₀ m), v⟫_ℂ :=
      fun m ↦ by
      have heq_f := hdense_v0.equalizer (continuous_const.inner continuous_id)
        (continuous_const.inner continuous_id) (funext fun k ↦ hv_eq m (sk.denseIdx k))
      exact congrFun heq_f v
    have heq_u := hdense_v0.equalizer
      (((P * sk.a₀ a).continuous).inner continuous_const)
      (((sk.a₀ a * P).continuous).inner continuous_const) (funext fun k ↦ h1 (sk.denseIdx k))
    exact congrFun heq_u u
  by_cases hT0 : T = 0
  · subst hT0; simp
  · have hnorm_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT0
    let T₁ : H →L[ℂ] H := ((‖T‖⁻¹ : ℝ) : ℂ) • T
    have hT₁_mem : T₁ ∈ N := Subalgebra.smul_mem _ hT _
    have hT₁_norm : ‖T₁‖ ≤ 1 := by
      dsimp only [T₁]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg T)),
        inv_mul_cancel₀ hnorm_pos.ne']
    obtain ⟨idx, -, hidx_tend⟩ := sk.ha₀_dense T₁ hT₁_mem hT₁_norm
    have hT₁_comm : P * T₁ = T₁ * P := by
      ext u
      refine ext_inner_right ℂ fun v ↦ ?_
      have hL : Tendsto (fun k ↦ ⟪(P * sk.a₀ (idx k)) u, v⟫_ℂ) atTop
          (𝓝 ⟪(P * T₁) u, v⟫_ℂ) := by
        change Tendsto (fun k ↦ ⟪P (sk.a₀ (idx k) u), v⟫_ℂ)
          atTop (𝓝 ⟪P (T₁ u), v⟫_ℂ)
        exact ((P.continuous.tendsto (T₁ u)).comp (hidx_tend u)).inner tendsto_const_nhds
      have hR : Tendsto (fun k ↦ ⟪(sk.a₀ (idx k) * P) u, v⟫_ℂ) atTop
          (𝓝 ⟪(T₁ * P) u, v⟫_ℂ) := by
        change Tendsto (fun k ↦ ⟪sk.a₀ (idx k) (P u), v⟫_ℂ)
          atTop (𝓝 ⟪T₁ (P u), v⟫_ℂ)
        exact (hidx_tend (P u)).inner tendsto_const_nhds
      have heq_seq : (fun k ↦ ⟪(P * sk.a₀ (idx k)) u, v⟫_ℂ) =
          fun k ↦ ⟪(sk.a₀ (idx k) * P) u, v⟫_ℂ := by
        ext k; rw [ha_comm (idx k)]
      rw [heq_seq] at hL
      exact tendsto_nhds_unique hL hR
    have hTeq : T = (‖T‖ : ℂ) • T₁ := by
      dsimp only [T₁]
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hnorm_pos.ne',
        Complex.ofReal_one, one_smul]
    rw [hTeq, mul_smul_comm, smul_mul_assoc, hT₁_comm]

end FiberFactorProof

end VonNeumannAlgebra
