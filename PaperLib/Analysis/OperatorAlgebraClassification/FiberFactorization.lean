/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.FiberDisintegration

/-!
# Fiber von Neumann Algebras and Measurability

This module constructs the bounded *-representation `fiberOp` of the countable skeleton `sk.a₀`
on `fiberSubspace sk x` for `GoodFiber sk x`, defines the fiber von Neumann algebra
`fiberAlg sk x`, develops the Gram-Schmidt orthonormal sequence `fiberOrthoSeq` and its Parseval
identity, and proves the measurability of `fiberKernel`, the Gram-Schmidt data, and the central
matrix condition `IsFiberCentralMatrix`.
-/

@[expose] public section

open scoped CompactlySupported ENNReal InnerProductSpace Topology
open Filter MeasureTheory TopologicalSpace

namespace VonNeumannAlgebra

section FiberOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

/-- Dense finite-span subspace inside `fiberSubspace sk x`. -/
noncomputable def fiberFinSpan (sk : CountableSkeleton H N) (x : CantorSpace) :
    Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  Submodule.span ℂ (Set.range (gramSchmidtVec (fiberKernel sk x)))

lemma fiberFinSpan_le_fiberSubspace (sk : CountableSkeleton H N) (x : CantorSpace) :
    fiberFinSpan sk x ≤ fiberSubspace sk x :=
  Submodule.le_topologicalClosure _

lemma fiberSpanMap_mem_fiberFinSpan (sk : CountableSkeleton H N) (x : CantorSpace)
    (f : ℕ →₀ ℂ) : fiberSpanMap sk x f ∈ fiberFinSpan sk x := by
  dsimp only [fiberFinSpan]; rw [fiberSpanMap_def, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨i, rfl⟩

lemma fiberSpanMap_mem_fiberSubspace (sk : CountableSkeleton H N) (x : CantorSpace)
    (f : ℕ →₀ ℂ) : fiberSpanMap sk x f ∈ fiberSubspace sk x :=
  fiberFinSpan_le_fiberSubspace sk x (fiberSpanMap_mem_fiberFinSpan sk x f)

lemma exists_fiberSpanMap_eq_of_mem_fiberFinSpan (sk : CountableSkeleton H N) (x : CantorSpace)
    {u : lp (fun _ : ℕ ↦ ℂ) 2} (hu : u ∈ fiberFinSpan sk x) :
    ∃ f : ℕ →₀ ℂ, fiberSpanMap sk x f = u := by
  dsimp only [fiberFinSpan] at hu
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hu
  obtain ⟨f, hf⟩ := hu
  exact ⟨f, by simpa [fiberSpanMap_def, Finsupp.linearCombination_apply, Finsupp.sum] using hf⟩

/-- Auxiliary element of `fiberSubspace sk x` corresponding to `f : ℕ →₀ ℂ`. -/
noncomputable def fiberSpanVec (sk : CountableSkeleton H N) (x : CantorSpace) (f : ℕ →₀ ℂ) :
    fiberSubspace sk x :=
  ⟨fiberSpanMap sk x f, fiberSpanMap_mem_fiberSubspace sk x f⟩

lemma norm_fiberSpanVec_mapDomain_le {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) (a : ℕ) (f : ℕ →₀ ℂ) :
    ‖fiberSpanVec sk x (f.mapDomain (sk.actIdx a))‖ ≤
      ‖sk.a₀ a‖ * ‖fiberSpanVec sk x f‖ := by
  change ‖fiberSpanMap sk x (f.mapDomain (sk.actIdx a))‖ ≤
    ‖sk.a₀ a‖ * ‖fiberSpanMap sk x f‖
  have h1 : ‖fiberSpanMap sk x (f.mapDomain (sk.actIdx a))‖ ^ 2 ≤
      (‖sk.a₀ a‖ * ‖fiberSpanMap sk x f‖) ^ 2 := by
    rw [norm_sq_fiberSpanMap hgood, mul_pow, norm_sq_fiberSpanMap hgood]
    exact hgood.act_bound a f
  exact le_of_sq_le_sq h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))

lemma fiberSpanVec_mapDomain_eq_of_eq {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) (a : ℕ) {f g : ℕ →₀ ℂ}
    (hfg : fiberSpanMap sk x f = fiberSpanMap sk x g) :
    fiberSpanVec sk x (f.mapDomain (sk.actIdx a)) =
      fiberSpanVec sk x (g.mapDomain (sk.actIdx a)) := by
  rw [← sub_eq_zero]
  have hsub_map : fiberSpanVec sk x (f.mapDomain (sk.actIdx a)) -
      fiberSpanVec sk x (g.mapDomain (sk.actIdx a)) =
      fiberSpanVec sk x ((f - g).mapDomain (sk.actIdx a)) := by
    ext1
    change fiberSpanMap sk x (f.mapDomain (sk.actIdx a)) -
        fiberSpanMap sk x (g.mapDomain (sk.actIdx a)) =
      fiberSpanMap sk x ((f - g).mapDomain (sk.actIdx a))
    rw [Finsupp.mapDomain_sub, map_sub]
  rw [hsub_map, ← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg _)
  calc ‖fiberSpanVec sk x ((f - g).mapDomain (sk.actIdx a))‖
      ≤ ‖sk.a₀ a‖ * ‖fiberSpanVec sk x (f - g)‖ :=
        norm_fiberSpanVec_mapDomain_le hgood a (f - g)
    _ = ‖sk.a₀ a‖ * ‖fiberSpanMap sk x f - fiberSpanMap sk x g‖ := by
        change ‖sk.a₀ a‖ * ‖fiberSpanMap sk x (f - g)‖ = _
        rw [map_sub]
    _ = 0 := by rw [hfg, sub_self, norm_zero, mul_zero]

/-- Dense submodule of `fiberSubspace sk x` spanned by `gramSchmidtVec`. -/
noncomputable def fiberDenseSubmodule (sk : CountableSkeleton H N) (x : CantorSpace) :
    Submodule ℂ (fiberSubspace sk x) :=
  (fiberFinSpan sk x).comap (fiberSubspace sk x).subtype

lemma denseRange_fiberDenseSubmodule_subtype (sk : CountableSkeleton H N) (x : CantorSpace) :
    DenseRange (fiberDenseSubmodule sk x).subtypeL := by
  rw [denseRange_iff_closure_range]
  apply Set.Subset.antisymm (Set.subset_univ _)
  rintro ⟨u, hu⟩ _
  change u ∈ (fiberSubspace sk x : Set (lp (fun _ : ℕ ↦ ℂ) 2)) at hu
  change u ∈ closure ((fiberFinSpan sk x : Set (lp (fun _ : ℕ ↦ ℂ) 2))) at hu
  rw [Metric.mem_closure_iff] at hu ⊢
  intro ε hε
  obtain ⟨v, hv, huv⟩ := hu ε hε
  let vsub : fiberSubspace sk x := ⟨v, fiberFinSpan_le_fiberSubspace sk x hv⟩
  refine ⟨vsub, Set.mem_range.mpr ⟨⟨vsub, hv⟩, rfl⟩, ?_⟩
  simpa [Subtype.dist_eq] using huv

/-- Choice of finitely supported witness representing `u : fiberDenseSubmodule sk x`. -/
noncomputable def fiberSubWitness (sk : CountableSkeleton H N) (x : CantorSpace)
    (u : fiberDenseSubmodule sk x) : ℕ →₀ ℂ :=
  Classical.choose (exists_fiberSpanMap_eq_of_mem_fiberFinSpan sk x u.2)

lemma fiberSpanMap_fiberSubWitness (sk : CountableSkeleton H N) (x : CantorSpace)
    (u : fiberDenseSubmodule sk x) :
    fiberSpanMap sk x (fiberSubWitness sk x u) = (u : lp (fun _ : ℕ ↦ ℂ) 2) :=
  Classical.choose_spec (exists_fiberSpanMap_eq_of_mem_fiberFinSpan sk x u.2)

/-- Pre-operator on the dense fiber subspace induced by skeleton generator `sk.a₀ a`. -/
noncomputable def fiberPreOpLM {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) (a : ℕ) :
    fiberDenseSubmodule sk x →ₗ[ℂ] fiberSubspace sk x where
  toFun u := fiberSpanVec sk x ((fiberSubWitness sk x u).mapDomain (sk.actIdx a))
  map_add' u v := by
    have hsum : fiberSpanMap sk x (fiberSubWitness sk x (u + v)) =
        fiberSpanMap sk x (fiberSubWitness sk x u + fiberSubWitness sk x v) := by
      rw [map_add, fiberSpanMap_fiberSubWitness, fiberSpanMap_fiberSubWitness,
        fiberSpanMap_fiberSubWitness]
      rfl
    rw [fiberSpanVec_mapDomain_eq_of_eq hgood a hsum]
    ext1
    change fiberSpanMap sk x ((fiberSubWitness sk x u + fiberSubWitness sk x v).mapDomain
      (sk.actIdx a)) = fiberSpanMap sk x ((fiberSubWitness sk x u).mapDomain (sk.actIdx a)) +
      fiberSpanMap sk x ((fiberSubWitness sk x v).mapDomain (sk.actIdx a))
    rw [Finsupp.mapDomain_add, map_add]
  map_smul' c u := by
    have hsm : fiberSpanMap sk x (fiberSubWitness sk x (c • u)) =
        fiberSpanMap sk x (c • fiberSubWitness sk x u) := by
      rw [map_smul, fiberSpanMap_fiberSubWitness, fiberSpanMap_fiberSubWitness]
      rfl
    rw [fiberSpanVec_mapDomain_eq_of_eq hgood a hsm]
    ext1
    change fiberSpanMap sk x ((c • fiberSubWitness sk x u).mapDomain (sk.actIdx a)) =
      c • fiberSpanMap sk x ((fiberSubWitness sk x u).mapDomain (sk.actIdx a))
    rw [Finsupp.mapDomain_smul, map_smul]

/-- Continuous linear extension of `fiberPreOpLM` on `fiberDenseSubmodule sk x`. -/
noncomputable def fiberPreOpCLM {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) (a : ℕ) :
    fiberDenseSubmodule sk x →L[ℂ] fiberSubspace sk x :=
  (fiberPreOpLM hgood a).mkContinuous ‖sk.a₀ a‖ fun u ↦ by
    have hle := norm_fiberSpanVec_mapDomain_le hgood a (fiberSubWitness sk x u)
    have hnorm : ‖fiberSpanVec sk x (fiberSubWitness sk x u)‖ = ‖u‖ := by
      change ‖fiberSpanMap sk x (fiberSubWitness sk x u)‖ =
        ‖(u : lp (fun _ : ℕ ↦ ℂ) 2)‖
      rw [fiberSpanMap_fiberSubWitness]
    simpa [fiberPreOpLM, hnorm] using hle

/-- Bounded operator on `fiberSubspace sk x` representing `sk.a₀ a` for `GoodFiber sk x`. -/
noncomputable def fiberOp (sk : CountableSkeleton H N) (x : CantorSpace)
    (hgood : GoodFiber sk x) (a : ℕ) :
    fiberSubspace sk x →L[ℂ] fiberSubspace sk x :=
  (fiberPreOpCLM hgood a).extend (fiberDenseSubmodule sk x).subtypeL

lemma fiberOp_apply_spanVec {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) (a : ℕ) (f : ℕ →₀ ℂ) :
    fiberOp sk x hgood a (fiberSpanVec sk x f) =
      fiberSpanVec sk x (f.mapDomain (sk.actIdx a)) := by
  let u : fiberDenseSubmodule sk x :=
    ⟨fiberSpanVec sk x f, fiberSpanMap_mem_fiberFinSpan sk x f⟩
  have hui : IsUniformInducing (fiberDenseSubmodule sk x).subtypeL :=
    Isometry.isUniformInducing fun _ _ ↦ rfl
  have hext := ContinuousLinearMap.extend_eq (fiberPreOpCLM hgood a)
    (denseRange_fiberDenseSubmodule_subtype sk x) hui u
  change fiberOp sk x hgood a ((fiberDenseSubmodule sk x).subtypeL u) = _
  rw [fiberOp, hext]
  refine fiberSpanVec_mapDomain_eq_of_eq hgood a ?_
  rw [fiberSpanMap_fiberSubWitness]
  rfl

lemma norm_fiberOp_le {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) (a : ℕ) :
    ‖fiberOp sk x hgood a‖ ≤ ‖sk.a₀ a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have hcont : Continuous fun w : fiberSubspace sk x ↦
      ‖fiberOp sk x hgood a w‖ - ‖sk.a₀ a‖ * ‖w‖ :=
    ((fiberOp sk x hgood a).continuous.norm).sub (continuous_const.mul continuous_norm)
  have hle0 : ∀ w : fiberSubspace sk x,
      ‖fiberOp sk x hgood a w‖ - ‖sk.a₀ a‖ * ‖w‖ ≤ 0 := by
    intro w
    refine DenseRange.induction_on (denseRange_fiberDenseSubmodule_subtype sk x) w
      (isClosed_le hcont continuous_const) fun u ↦ ?_
    obtain ⟨f, hf⟩ := exists_fiberSpanMap_eq_of_mem_fiberFinSpan sk x u.2
    have hu_eq : (fiberDenseSubmodule sk x).subtypeL u = fiberSpanVec sk x f := by
      ext1; exact hf.symm
    rw [hu_eq, fiberOp_apply_spanVec hgood a f]
    exact sub_nonpos.mpr (norm_fiberSpanVec_mapDomain_le hgood a f)
  exact sub_nonpos.mp (hle0 v)

lemma inner_fiberSpanVec_eq_kernel {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) (m n : ℕ) :
    ⟪fiberSpanVec sk x (Finsupp.single m 1), fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ =
      fiberKernel sk x m n := by
  change ⟪fiberSpanMap sk x (Finsupp.single m 1),
    fiberSpanMap sk x (Finsupp.single n 1)⟫_ℂ = _
  rw [inner_fiberSpanMap hgood, gramForm_single]

lemma fiberOp_one {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) :
    fiberOp sk x hgood sk.oneIdx = 1 := by
  have hdense := denseRange_fiberDenseSubmodule_subtype sk x
  refine ContinuousLinearMap.coeFn_injective
    (hdense.equalizer (fiberOp sk x hgood sk.oneIdx).continuous continuous_id (funext fun u ↦ ?_))
  obtain ⟨f, hf⟩ := exists_fiberSpanMap_eq_of_mem_fiberFinSpan sk x u.2
  have hu_eq : (fiberDenseSubmodule sk x).subtypeL u = fiberSpanVec sk x f := by
    ext1; exact hf.symm
  change fiberOp sk x hgood sk.oneIdx ((fiberDenseSubmodule sk x).subtypeL u) =
    (fiberDenseSubmodule sk x).subtypeL u
  rw [hu_eq, fiberOp_apply_spanVec hgood sk.oneIdx f]
  rw [← sub_eq_zero, ← norm_eq_zero]
  have hsub : fiberSpanVec sk x (f.mapDomain (sk.actIdx sk.oneIdx)) - fiberSpanVec sk x f =
      fiberSpanVec sk x (f.mapDomain (sk.actIdx sk.oneIdx) - f) := by
    ext1
    change fiberSpanMap sk x (f.mapDomain (sk.actIdx sk.oneIdx)) - fiberSpanMap sk x f =
      fiberSpanMap sk x (f.mapDomain (sk.actIdx sk.oneIdx) - f)
    rw [map_sub]
  rw [hsub]
  have hsq : ‖fiberSpanVec sk x (f.mapDomain (sk.actIdx sk.oneIdx) - f)‖ ^ 2 = 0 := by
    change ‖fiberSpanMap sk x (f.mapDomain (sk.actIdx sk.oneIdx) - f)‖ ^ 2 = 0
    rw [norm_sq_fiberSpanMap hgood]
    have hzero : gramForm (fiberKernel sk x) (f.mapDomain (sk.actIdx sk.oneIdx) - f)
        (f.mapDomain (sk.actIdx sk.oneIdx) - f) = 0 := by
      rw [gramForm_sub_left _ hgood.conj, gramForm_sub_right, gramForm_sub_right]
      have hL : ∀ g : ℕ →₀ ℂ,
          gramForm (fiberKernel sk x) (f.mapDomain (sk.actIdx sk.oneIdx)) g =
            gramForm (fiberKernel sk x) f g := fun g ↦ by
        change gramForm (fiberKernel sk x)
          (f.sum fun i c ↦ Finsupp.single (sk.actIdx sk.oneIdx i) c) g =
          gramForm (fiberKernel sk x) f g
        simp only [Finsupp.sum, gramForm_sum_left _ _ hgood.conj]
        conv_rhs => rw [← Finsupp.sum_single f]
        simp only [Finsupp.sum, gramForm_sum_left _ _ hgood.conj]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show Finsupp.single (sk.actIdx sk.oneIdx i) (f i) =
            f i • Finsupp.single (sk.actIdx sk.oneIdx i) (1 : ℂ) by simp,
          show Finsupp.single i (f i) = f i • Finsupp.single i (1 : ℂ) by simp,
          gramForm_smul_left _ hgood.conj, gramForm_smul_left _ hgood.conj]
        congr 1
        have hgl : ∀ a : ℕ, gramForm (fiberKernel sk x) (Finsupp.single a 1) g =
            ∑ j ∈ g.support, g j * fiberKernel sk x a j := fun a ↦ by
          simp [gramForm_def]
        rw [hgl, hgl]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hgood.one_act]
      have hR : ∀ g : ℕ →₀ ℂ,
          gramForm (fiberKernel sk x) g (f.mapDomain (sk.actIdx sk.oneIdx)) =
            gramForm (fiberKernel sk x) g f := fun g ↦ by
        rw [gramForm_conj _ hgood.conj, hL, ← gramForm_conj _ hgood.conj]
      rw [hL, hL, hR]
      ring
    rw [hzero, Complex.zero_re]
  exact sq_eq_zero_iff.mp hsq

lemma fiberOp_apply_single {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) (a m : ℕ) :
    fiberOp sk x hgood a (fiberSpanVec sk x (Finsupp.single m 1)) =
      fiberSpanVec sk x (Finsupp.single (sk.actIdx a m) 1) := by
  rw [fiberOp_apply_spanVec, Finsupp.mapDomain_single]

lemma fiberSpanVec_eq_sum {sk : CountableSkeleton H N} {x : CantorSpace} (f : ℕ →₀ ℂ) :
    fiberSpanVec sk x f =
      ∑ i ∈ f.support, f i • fiberSpanVec sk x (Finsupp.single i 1) := by
  ext1
  rw [Submodule.coe_sum]
  simp_rw [SetLike.val_smul]
  change fiberSpanMap sk x f =
    ∑ i ∈ f.support, f i • fiberSpanMap sk x (Finsupp.single i 1)
  rw [fiberSpanMap_def]
  simp only [Finsupp.linearCombination_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsing :
      (Finsupp.single i (1 : ℂ)).sum (fun j a ↦ a • gramSchmidtVec (fiberKernel sk x) j) =
        gramSchmidtVec (fiberKernel sk x) i := by
    rw [Finsupp.sum_single_index (by simp), one_smul]
  dsimp only
  rw [hsing]

lemma fiberOp_ext_single {sk : CountableSkeleton H N} {x : CantorSpace}
    {S T : fiberSubspace sk x →L[ℂ] fiberSubspace sk x}
    (h : ∀ m n : ℕ,
      ⟪S (fiberSpanVec sk x (Finsupp.single m 1)),
        fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ =
      ⟪T (fiberSpanVec sk x (Finsupp.single m 1)),
        fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ) :
    S = T := by
  have he_m : ∀ m : ℕ,
      S (fiberSpanVec sk x (Finsupp.single m 1)) =
        T (fiberSpanVec sk x (Finsupp.single m 1)) := fun m ↦ by
    set d := S (fiberSpanVec sk x (Finsupp.single m 1)) -
      T (fiberSpanVec sk x (Finsupp.single m 1))
    have hd_span : ∀ f : ℕ →₀ ℂ, ⟪d, fiberSpanVec sk x f⟫_ℂ = 0 := fun f ↦ by
      rw [fiberSpanVec_eq_sum, inner_sum]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [inner_smul_right]
      have h0 : ⟪d, fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ = 0 := by
        dsimp only [d]; rw [inner_sub_left, h m n, sub_self]
      rw [h0, mul_zero]
    have hd_all : ∀ w : fiberSubspace sk x, ⟪d, w⟫_ℂ = 0 := fun w ↦ by
      refine DenseRange.induction_on (denseRange_fiberDenseSubmodule_subtype sk x) w
        (isClosed_eq (continuous_const.inner continuous_id) continuous_const) fun u ↦ ?_
      obtain ⟨f, hf⟩ := exists_fiberSpanMap_eq_of_mem_fiberFinSpan sk x u.2
      have hu : (fiberDenseSubmodule sk x).subtypeL u = fiberSpanVec sk x f := by
        ext1; exact hf.symm
      rw [hu, hd_span]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hd_all d))
  refine ContinuousLinearMap.coeFn_injective
    ((denseRange_fiberDenseSubmodule_subtype sk x).equalizer S.continuous T.continuous
      (funext fun u ↦ ?_))
  obtain ⟨f, hf⟩ := exists_fiberSpanMap_eq_of_mem_fiberFinSpan sk x u.2
  have hu : (fiberDenseSubmodule sk x).subtypeL u = fiberSpanVec sk x f := by
    ext1; exact hf.symm
  dsimp only [Function.comp_def]
  rw [hu, fiberSpanVec_eq_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, map_smul, he_m m]

lemma fiberOp_add {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) (a b : ℕ) :
    fiberOp sk x hgood (sk.addAIdx a b) =
      fiberOp sk x hgood a + fiberOp sk x hgood b := by
  refine fiberOp_ext_single fun m n ↦ ?_
  rw [add_apply]
  change ⟪fiberOp sk x hgood (sk.addAIdx a b) (fiberSpanVec sk x (Finsupp.single m 1)),
      fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ =
    ⟪fiberOp sk x hgood a (fiberSpanVec sk x (Finsupp.single m 1)) +
        fiberOp sk x hgood b (fiberSpanVec sk x (Finsupp.single m 1)),
      fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ
  rw [inner_add_left, fiberOp_apply_single, fiberOp_apply_single, fiberOp_apply_single,
    inner_fiberSpanVec_eq_kernel hgood, inner_fiberSpanVec_eq_kernel hgood,
    inner_fiberSpanVec_eq_kernel hgood]
  exact hgood.act_add_op a b m n

lemma fiberOp_smul {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) (q : ℚ × ℚ) (a : ℕ) :
    fiberOp sk x hgood (sk.smulAIdx q a) =
      complexRat q • fiberOp sk x hgood a := by
  refine fiberOp_ext_single fun m n ↦ ?_
  rw [smul_apply]
  change ⟪fiberOp sk x hgood (sk.smulAIdx q a) (fiberSpanVec sk x (Finsupp.single m 1)),
      fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ =
    ⟪complexRat q • fiberOp sk x hgood a (fiberSpanVec sk x (Finsupp.single m 1)),
      fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ
  rw [inner_smul_left, fiberOp_apply_single, fiberOp_apply_single,
    inner_fiberSpanVec_eq_kernel hgood, inner_fiberSpanVec_eq_kernel hgood]
  simpa only [starRingEnd_apply] using hgood.act_smul_op q a m n

lemma fiberOp_mul {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) (a b : ℕ) :
    fiberOp sk x hgood (sk.mulAIdx a b) =
      fiberOp sk x hgood a * fiberOp sk x hgood b := by
  refine fiberOp_ext_single fun m n ↦ ?_
  change ⟪fiberOp sk x hgood (sk.mulAIdx a b) (fiberSpanVec sk x (Finsupp.single m 1)),
      fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ =
    ⟪fiberOp sk x hgood a (fiberOp sk x hgood b (fiberSpanVec sk x (Finsupp.single m 1))),
      fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ
  rw [fiberOp_apply_single, fiberOp_apply_single,
    fiberOp_apply_single, inner_fiberSpanVec_eq_kernel hgood,
    inner_fiberSpanVec_eq_kernel hgood]
  exact hgood.act_mul_op a b m n

lemma fiberOp_adjoint {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) (a : ℕ) :
    star (fiberOp sk x hgood a) = fiberOp sk x hgood (sk.starIdx a) := by
  refine fiberOp_ext_single fun m n ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    fiberOp_apply_single, fiberOp_apply_single, ← inner_conj_symm,
    inner_fiberSpanVec_eq_kernel hgood, inner_fiberSpanVec_eq_kernel hgood]
  have h1 : star (fiberKernel sk x (sk.actIdx a n) m) = fiberKernel sk x m (sk.actIdx a n) :=
    (hgood.conj m (sk.actIdx a n)).symm
  rw [show (starRingEnd ℂ) (fiberKernel sk x (sk.actIdx a n) m) =
      star (fiberKernel sk x (sk.actIdx a n) m) from rfl, h1]
  have h2 : fiberKernel sk x (sk.actIdx (sk.starIdx a) m) n =
      fiberKernel sk x m (sk.actIdx (sk.starIdx (sk.starIdx a)) n) :=
    hgood.act_adj (sk.starIdx a) m n
  have hss : sk.a₀ (sk.starIdx (sk.starIdx a)) = sk.a₀ a := by
    rw [sk.hstarIdx, sk.hstarIdx, star_star]
  have heq_k : fiberKernel sk x m (sk.actIdx (sk.starIdx (sk.starIdx a)) n) =
      fiberKernel sk x m (sk.actIdx a n) := by
    rw [fiberKernel_def, fiberKernel_def, sk.hactIdx, sk.hactIdx, hss]
  exact (h2.trans heq_k).symm

/-- Fiber von Neumann algebra `N_x` on `fiberSubspace sk x`. -/
noncomputable def fiberAlg {sk : CountableSkeleton H N} (x : CantorSpace) :
    VonNeumannAlgebra (fiberSubspace sk x) := by
  classical
  exact if h : GoodFiber sk x then VonNeumannAlgebra.adjoin (Set.range (fiberOp sk x h)) else ⊥

theorem fiberAlg_def {sk : CountableSkeleton H N} (x : CantorSpace) :
    fiberAlg (sk := sk) x = @dite _ (GoodFiber sk x) (Classical.propDecidable _)
      (fun h ↦ VonNeumannAlgebra.adjoin (Set.range (fiberOp sk x h))) (fun _ ↦ ⊥) := rfl

end FiberOperators

section FiberMeasurability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

omit [SeparableSpace H] in
lemma measurable_cantorRealDensity (z : ℕ → H →L[ℂ] H) (hz : ∀ n, IsStarProjection (z n))
    (hcomm : ∀ i j, z i * z j = z j * z i) (μ : Measure CantorSpace) (w : H) :
    Measurable (cantorRealDensity z hz hcomm μ w) :=
  (Measure.measurable_rnDeriv (cantorMeasure z hz hcomm w) μ).ennreal_toReal

omit [SeparableSpace H] in
lemma measurable_fiberDensity (z : ℕ → H →L[ℂ] H) (hz : ∀ n, IsStarProjection (z n))
    (hcomm : ∀ i j, z i * z j = z j * z i) (μ : Measure CantorSpace) (u v : H) :
    Measurable (fiberDensity z hz hcomm μ u v) := by
  have h1 := Complex.continuous_ofReal.measurable.comp
    ((measurable_cantorRealDensity z hz hcomm μ (u + v)).sub
      (measurable_cantorRealDensity z hz hcomm μ (u - v)))
  have h2 : Measurable (fun x ↦ Complex.I * ((Complex.ofReal ∘
      (cantorRealDensity z hz hcomm μ (u - Complex.I • v) -
        cantorRealDensity z hz hcomm μ (u + Complex.I • v))) x)) :=
    measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      ((measurable_cantorRealDensity z hz hcomm μ (u - Complex.I • v)).sub
        (measurable_cantorRealDensity z hz hcomm μ (u + Complex.I • v))))
  exact (h1.add h2).div_const 4

lemma measurable_fiberKernel (sk : CountableSkeleton H N) (m n : ℕ) :
    Measurable (fun x ↦ fiberKernel sk x m n) :=
  measurable_fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (sk.v₀ m) (sk.v₀ n)

lemma measurable_gramForm_of_measurable (G : CantorSpace → ℕ → ℕ → ℂ)
    (hG : ∀ m n, Measurable (fun x ↦ G x m n)) (f g : ℕ →₀ ℂ) :
    Measurable (fun x ↦ gramForm (G x) f g) := by
  simp_rw [gramForm_def]
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  exact measurable_const.mul (hG i j)

private lemma gramRem_apply_eq_zero_of_lt {G : ℕ → ℕ → ℂ} :
    ∀ n i : ℕ, n < i → (gramRem G n) i = 0 ∧ (gramBasis G n) i = 0 := by
  have hstrong : ∀ N : ℕ, ∀ n ≤ N, ∀ i : ℕ, n < i →
      (gramRem G n) i = 0 ∧ (gramBasis G n) i = 0 := by
    intro N
    induction N with
    | zero =>
        intro n hn i hi
        obtain rfl : n = 0 := Nat.le_zero.mp hn
        have hrem : (gramRem G 0) i = 0 := by
          simp [gramRem_def, (Nat.ne_of_lt hi).symm]
        refine ⟨hrem, ?_⟩
        rw [gramBasis_eq]
        split_ifs
        · simp
        · simp [hrem]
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
          rw [gramBasis_eq]
          split_ifs
          · simp
          · simp [hrem]
  exact fun n ↦ hstrong n n le_rfl

private lemma measurable_gramForm_eval (G : CantorSpace → ℕ → ℕ → ℂ)
    (hG : ∀ m n, Measurable (fun x ↦ G x m n))
    (f g : CantorSpace → ℕ →₀ ℂ) (M : ℕ)
    (hf : ∀ x i, M ≤ i → f x i = 0) (hg : ∀ x j, M ≤ j → g x j = 0)
    (hmf : ∀ i, Measurable (fun x ↦ f x i)) (hmg : ∀ j, Measurable (fun x ↦ g x j)) :
    Measurable (fun x ↦ gramForm (G x) (f x) (g x)) := by
  have heq : (fun x ↦ gramForm (G x) (f x) (g x)) = fun x ↦
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        star (f x i) * g x j * G x i j := by
    ext x
    refine gramForm_eq_sum_range (G x) (f x) (g x) (fun i hi ↦ ?_) (fun j hj ↦ ?_)
    · by_contra hle; exact Finsupp.mem_support_iff.mp hi (hf x i (not_lt.mp hle))
    · by_contra hle; exact Finsupp.mem_support_iff.mp hj (hg x j (not_lt.mp hle))
  rw [heq]
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  exact ((continuous_star.measurable.comp (hmf i)).mul (hmg j)).mul (hG i j)

lemma measurable_gramBasis_coord (G : CantorSpace → ℕ → ℕ → ℂ)
    (hG : ∀ m n, Measurable (fun x ↦ G x m n)) :
    ∀ n : ℕ, (∀ i : ℕ, Measurable (fun x ↦ (gramBasis (G x) n) i)) ∧
      Measurable (fun x ↦ gramNorm (G x) n) := by
  have hstrong : ∀ N : ℕ, ∀ n ≤ N,
      (∀ i : ℕ, Measurable (fun x ↦ (gramBasis (G x) n) i)) ∧
      Measurable (fun x ↦ gramNorm (G x) n) := by
    intro N
    induction N with
    | zero =>
        intro n hn
        obtain rfl : n = 0 := Nat.le_zero.mp hn
        have hrem : ∀ i : ℕ, Measurable (fun x ↦ (gramRem (G x) 0) i) := fun i ↦ by
          have heq : (fun x ↦ (gramRem (G x) 0) i) =
              fun _ ↦ (Finsupp.single 0 (1 : ℂ)) i := by
            ext x; simp [gramRem_def]
          rw [heq]; exact measurable_const
        have hrem_form : Measurable (fun x ↦
            (gramForm (G x) (gramRem (G x) 0) (gramRem (G x) 0)).re) :=
          Complex.continuous_re.measurable.comp
            (measurable_gramForm_eval G hG (fun x ↦ gramRem (G x) 0) (fun x ↦ gramRem (G x) 0)
              1 (fun x i hi ↦ (gramRem_apply_eq_zero_of_lt 0 i hi).1)
              (fun x j hj ↦ (gramRem_apply_eq_zero_of_lt 0 j hj).1) hrem hrem)
        have hnorm : Measurable (fun x ↦ gramNorm (G x) 0) :=
          Real.continuous_sqrt.measurable.comp (measurable_const.max hrem_form)
        refine ⟨fun i ↦ ?_, hnorm⟩
        have heq : (fun x ↦ (gramBasis (G x) 0) i) = fun x ↦
            if gramNorm (G x) 0 = 0 then 0
            else (((gramNorm (G x) 0)⁻¹ : ℝ) : ℂ) * (gramRem (G x) 0) i := by
          ext x
          rw [gramBasis_eq]
          split_ifs <;> simp
        rw [heq]
        refine Measurable.ite (measurableSet_eq_fun hnorm measurable_const) measurable_const ?_
        exact (Complex.continuous_ofReal.measurable.comp hnorm.inv).mul (hrem i)
    | succ N ih =>
        intro n hn
        rcases Nat.le_succ_iff.mp hn with hn' | rfl
        · exact ih n hn'
        · have hc : ∀ k ∈ Finset.range (N + 1),
              Measurable (fun x ↦ gramForm (G x) (gramBasis (G x) k)
                (Finsupp.single (N + 1) 1)) := fun k hk ↦ by
            have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            refine measurable_gramForm_eval G hG (fun x ↦ gramBasis (G x) k)
              (fun _ ↦ Finsupp.single (N + 1) 1) (N + 2)
              (fun x i hi ↦ (gramRem_apply_eq_zero_of_lt k i (by omega)).2)
              (fun _ j hj ↦ by rw [Finsupp.single_apply, ite_eq_right_iff]; intro h; omega)
              (ih k hk_le).1 (fun _ ↦ measurable_const)
          have hrem : ∀ i : ℕ, Measurable (fun x ↦ (gramRem (G x) (N + 1)) i) := fun i ↦ by
            have heq : (fun x ↦ (gramRem (G x) (N + 1)) i) = fun x ↦
                (Finsupp.single (N + 1) (1 : ℂ)) i -
                  ∑ k ∈ Finset.range (N + 1),
                    gramForm (G x) (gramBasis (G x) k) (Finsupp.single (N + 1) 1) *
                      (gramBasis (G x) k) i := by
              ext x
              rw [gramRem_def]
              have hsum : (∑ k ∈ Finset.range (N + 1),
                  gramForm (G x) (gramBasis (G x) k) (Finsupp.single (N + 1) 1) •
                    gramBasis (G x) k) i =
                  ∑ k ∈ Finset.range (N + 1),
                    (gramForm (G x) (gramBasis (G x) k) (Finsupp.single (N + 1) 1) •
                      gramBasis (G x) k) i :=
                map_sum (Finsupp.applyAddHom (ι := ℕ) (M := ℂ) i) _ _
              rw [Finsupp.sub_apply, hsum]
              simp only [Finsupp.smul_apply, smul_eq_mul]
            rw [heq]
            refine measurable_const.sub (Finset.measurable_sum _ fun k hk ↦ ?_)
            have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            exact (hc k hk).mul ((ih k hk_le).1 i)
          have hrem_form : Measurable (fun x ↦
              (gramForm (G x) (gramRem (G x) (N + 1)) (gramRem (G x) (N + 1))).re) :=
            Complex.continuous_re.measurable.comp
              (measurable_gramForm_eval G hG (fun x ↦ gramRem (G x) (N + 1))
                (fun x ↦ gramRem (G x) (N + 1)) (N + 2)
                (fun x i hi ↦ (gramRem_apply_eq_zero_of_lt (N + 1) i (by omega)).1)
                (fun x j hj ↦ (gramRem_apply_eq_zero_of_lt (N + 1) j (by omega)).1) hrem hrem)
          have hnorm : Measurable (fun x ↦ gramNorm (G x) (N + 1)) :=
            Real.continuous_sqrt.measurable.comp (measurable_const.max hrem_form)
          refine ⟨fun i ↦ ?_, hnorm⟩
          have heq : (fun x ↦ (gramBasis (G x) (N + 1)) i) = fun x ↦
              if gramNorm (G x) (N + 1) = 0 then 0
              else (((gramNorm (G x) (N + 1))⁻¹ : ℝ) : ℂ) * (gramRem (G x) (N + 1)) i := by
            ext x
            rw [gramBasis_eq]
            split_ifs <;> simp
          rw [heq]
          refine Measurable.ite (measurableSet_eq_fun hnorm measurable_const) measurable_const ?_
          exact (Complex.continuous_ofReal.measurable.comp hnorm.inv).mul (hrem i)
  exact fun n ↦ hstrong n n le_rfl

lemma measurable_gramSchmidtSeq (G : CantorSpace → ℕ → ℕ → ℂ)
    (hG : ∀ m n, Measurable (fun x ↦ G x m n)) (n k : ℕ) :
    Measurable (fun x ↦ gramSchmidtSeq (G x) n k) := by
  simp_rw [gramSchmidtSeq_def]
  split_ifs with hkn hkeq
  · refine measurable_gramForm_eval G hG (fun x ↦ gramBasis (G x) k)
      (fun _ ↦ Finsupp.single n 1) (max k n + 1)
      (fun x i hi ↦ (gramRem_apply_eq_zero_of_lt k i (by omega)).2)
      (fun _ j hj ↦ by rw [Finsupp.single_apply, ite_eq_right_iff]; intro h; omega)
      (measurable_gramBasis_coord G hG k).1 (fun _ ↦ measurable_const)
  · exact Complex.continuous_ofReal.measurable.comp (measurable_gramBasis_coord G hG n).2
  · exact measurable_const

end FiberMeasurability

section FiberOrtho

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

/-- Gram-Schmidt orthonormal sequence inside `fiberSubspace sk x`. -/
noncomputable def fiberOrthoSeq (sk : CountableSkeleton H N) (x : CantorSpace) (k : ℕ) :
    fiberSubspace sk x :=
  fiberSpanVec sk x (gramBasis (fiberKernel sk x) k)

lemma inner_fiberOrthoSeq {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) (m n : ℕ) :
    ⟪fiberOrthoSeq sk x m, fiberOrthoSeq sk x n⟫_ℂ =
      if m = n ∧ gramNorm (fiberKernel sk x) n ≠ 0 then 1 else 0 := by
  change ⟪fiberSpanMap sk x (gramBasis (fiberKernel sk x) m),
    fiberSpanMap sk x (gramBasis (fiberKernel sk x) n)⟫_ℂ = _
  rw [inner_fiberSpanMap hgood]
  exact gramBasis_orth (fiberKernel sk x) hgood.conj

lemma fiberOrthoSeq_zero_of_gramNorm_eq_zero {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {k : ℕ} (hk : gramNorm (fiberKernel sk x) k = 0) :
    fiberOrthoSeq sk x k = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℂ)]
  rw [inner_fiberOrthoSeq hgood k k]
  simp [hk]

/-- Finite-rank orthogonal projection onto `span {fiberOrthoSeq sk x k | k < K}`. -/
noncomputable def fiberOrthoProj (sk : CountableSkeleton H N) (x : CantorSpace) (K : ℕ) :
    fiberSubspace sk x →L[ℂ] fiberSubspace sk x :=
  ∑ k ∈ Finset.range K,
    (innerSL ℂ (fiberOrthoSeq sk x k)).smulRight (fiberOrthoSeq sk x k)

lemma fiberOrthoProj_apply (sk : CountableSkeleton H N) (x : CantorSpace) (K : ℕ)
    (u : fiberSubspace sk x) :
    fiberOrthoProj sk x K u =
      ∑ k ∈ Finset.range K, ⟪fiberOrthoSeq sk x k, u⟫_ℂ • fiberOrthoSeq sk x k := by
  dsimp only [fiberOrthoProj]
  simp [sum_apply, ContinuousLinearMap.smulRight_apply]

@[simp] theorem fiberOrthoProj_zero (sk : CountableSkeleton H N) (x : CantorSpace)
    (u : fiberSubspace sk x) : fiberOrthoProj sk x 0 u = 0 := by
  simp [fiberOrthoProj_apply]

lemma inner_fiberOrthoProj_eq {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) (K : ℕ) (u v : fiberSubspace sk x) :
    ⟪fiberOrthoProj sk x K u, fiberOrthoProj sk x K v⟫_ℂ =
      ∑ k ∈ Finset.range K,
        ⟪u, fiberOrthoSeq sk x k⟫_ℂ * ⟪fiberOrthoSeq sk x k, v⟫_ℂ := by
  rw [fiberOrthoProj_apply, fiberOrthoProj_apply, sum_inner]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [inner_sum]
  simp_rw [inner_smul_left]
  have hsing : ∀ j ∈ Finset.range K,
      starRingEnd ℂ ⟪fiberOrthoSeq sk x k, u⟫_ℂ *
        ⟪fiberOrthoSeq sk x k, ⟪fiberOrthoSeq sk x j, v⟫_ℂ • fiberOrthoSeq sk x j⟫_ℂ =
      if j = k then
        starRingEnd ℂ ⟪fiberOrthoSeq sk x k, u⟫_ℂ * ⟪fiberOrthoSeq sk x k, v⟫_ℂ
      else 0 := fun j _ ↦ by
    rw [inner_smul_right, inner_fiberOrthoSeq hgood]
    by_cases hjk : j = k
    · subst hjk
      by_cases hn : gramNorm (fiberKernel sk x) j = 0
      · have hz := fiberOrthoSeq_zero_of_gramNorm_eq_zero hgood hn
        simp [hz]
      · simp [hn]
    · simp [hjk, Ne.symm hjk]
  rw [Finset.sum_congr rfl hsing, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ (h hk).elim,
    inner_conj_symm]

lemma inner_sub_fiberOrthoProj {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) (K : ℕ) (u v : fiberSubspace sk x) :
    ⟪u - fiberOrthoProj sk x K u, fiberOrthoProj sk x K v⟫_ℂ = 0 := by
  rw [inner_sub_left]
  conv_lhs => lhs; rw [fiberOrthoProj_apply, inner_sum]
  have h1 :
      (∑ k ∈ Finset.range K,
          ⟪u, ⟪fiberOrthoSeq sk x k, v⟫_ℂ • fiberOrthoSeq sk x k⟫_ℂ) =
      ∑ k ∈ Finset.range K,
        ⟪u, fiberOrthoSeq sk x k⟫_ℂ * ⟪fiberOrthoSeq sk x k, v⟫_ℂ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, mul_comm]
  rw [h1, ← inner_fiberOrthoProj_eq hgood, sub_self]

lemma norm_fiberOrthoProj_le {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) (K : ℕ) :
    ‖fiberOrthoProj sk x K‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [one_mul]
  have hsq : ‖fiberOrthoProj sk x K u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have hpyth : (‖u‖ ^ 2 : ℝ) = ‖u - fiberOrthoProj sk x K u‖ ^ 2 +
        ‖fiberOrthoProj sk x K u‖ ^ 2 := by
      have hu : u = (u - fiberOrthoProj sk x K u) + fiberOrthoProj sk x K u := by abel
      have hc : ⟪u, u⟫_ℂ =
          ⟪u - fiberOrthoProj sk x K u, u - fiberOrthoProj sk x K u⟫_ℂ +
          ⟪fiberOrthoProj sk x K u, fiberOrthoProj sk x K u⟫_ℂ := by
        conv_lhs => rw [hu]
        rw [inner_add_left, inner_add_right, inner_add_right,
          inner_sub_fiberOrthoProj hgood K u u, ← inner_conj_symm (fiberOrthoProj sk x K u),
          inner_sub_fiberOrthoProj hgood K u u, starRingEnd_apply, star_zero, add_zero, zero_add]
      simp only [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal] at hc
      have hcr : (‖u‖ : ℝ) ^ 2 = ‖u - fiberOrthoProj sk x K u‖ ^ 2 +
          ‖fiberOrthoProj sk x K u‖ ^ 2 := by
        exact_mod_cast hc
      exact hcr
    linarith [sq_nonneg ‖u - fiberOrthoProj sk x K u‖]
  exact le_of_sq_le_sq hsq (norm_nonneg u)

lemma fiberOrthoProj_single_eq {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {n K : ℕ} (hnK : n < K) :
    fiberOrthoProj sk x K (fiberSpanVec sk x (Finsupp.single n 1)) =
      fiberSpanVec sk x (Finsupp.single n 1) := by
  have hdecomp : ∀ n : ℕ,
      fiberSpanVec sk x (Finsupp.single n 1) =
        (gramNorm (fiberKernel sk x) n : ℂ) • fiberOrthoSeq sk x n +
          ∑ k ∈ Finset.range n,
            gramForm (fiberKernel sk x) (gramBasis (fiberKernel sk x) k) (Finsupp.single n 1) •
              fiberOrthoSeq sk x k := fun n ↦ by
    have hrem0 : fiberSpanVec sk x (gramRem (fiberKernel sk x) n) =
        (gramNorm (fiberKernel sk x) n : ℂ) • fiberOrthoSeq sk x n := by
      dsimp only [fiberOrthoSeq]
      by_cases hn0 : gramNorm (fiberKernel sk x) n = 0
      · rw [hn0, Complex.ofReal_zero, zero_smul, ← norm_eq_zero]
        have hsq : ‖fiberSpanVec sk x (gramRem (fiberKernel sk x) n)‖ ^ 2 = 0 := by
          change ‖fiberSpanMap sk x (gramRem (fiberKernel sk x) n)‖ ^ 2 = 0
          rw [norm_sq_fiberSpanMap hgood]
          have hle : (gramForm (fiberKernel sk x) (gramRem (fiberKernel sk x) n)
              (gramRem (fiberKernel sk x) n)).re ≤ 0 := by
            by_contra hgt
            push Not at hgt
            have hpos : 0 < gramNorm (fiberKernel sk x) n := by
              rw [gramNorm_def]
              rw [max_eq_right hgt.le]
              exact Real.sqrt_pos.mpr hgt
            linarith
          exact le_antisymm hle (hgood.psd _)
        exact sq_eq_zero_iff.mp hsq
      · ext1
        change fiberSpanMap sk x (gramRem (fiberKernel sk x) n) =
          (gramNorm (fiberKernel sk x) n : ℂ) •
            fiberSpanMap sk x (gramBasis (fiberKernel sk x) n)
        rw [gramBasis_eq]
        split_ifs
        rw [map_smul, smul_smul]
        have hmul : ((gramNorm (fiberKernel sk x) n : ℂ) *
            (((gramNorm (fiberKernel sk x) n)⁻¹ : ℝ) : ℂ)) = 1 := by
          norm_cast; exact mul_inv_cancel₀ hn0
        rw [hmul, one_smul]
    have hsingle : Finsupp.single n (1 : ℂ) =
        gramRem (fiberKernel sk x) n +
          ∑ k ∈ Finset.range n,
            gramForm (fiberKernel sk x) (gramBasis (fiberKernel sk x) k) (Finsupp.single n 1) •
              gramBasis (fiberKernel sk x) k := by
      rw [gramRem_def]; abel
    rw [← hrem0]
    ext1
    rw [Submodule.coe_add, Submodule.coe_sum]
    simp_rw [SetLike.val_smul]
    change fiberSpanMap sk x (Finsupp.single n 1) =
      fiberSpanMap sk x (gramRem (fiberKernel sk x) n) +
        ∑ k ∈ Finset.range n,
          gramForm (fiberKernel sk x) (gramBasis (fiberKernel sk x) k) (Finsupp.single n 1) •
            fiberSpanMap sk x (gramBasis (fiberKernel sk x) k)
    conv_lhs => rw [hsingle, map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul]
  have hproj_ortho : ∀ k < K, fiberOrthoProj sk x K (fiberOrthoSeq sk x k) =
      fiberOrthoSeq sk x k := fun k hk ↦ by
    rw [fiberOrthoProj_apply]
    have hterm : ∀ j ∈ Finset.range K,
        ⟪fiberOrthoSeq sk x j, fiberOrthoSeq sk x k⟫_ℂ • fiberOrthoSeq sk x j =
          if j = k then fiberOrthoSeq sk x k else 0 := fun j _ ↦ by
      rw [inner_fiberOrthoSeq hgood]
      by_cases hjk : j = k
      · subst hjk
        by_cases hn : gramNorm (fiberKernel sk x) j = 0
        · simp [hn, fiberOrthoSeq_zero_of_gramNorm_eq_zero hgood hn]
        · simp [hn]
      · simp [hjk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mpr hk)).elim]
  rw [hdecomp n, map_add, map_smul, map_sum, hproj_ortho n hnK]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [map_smul, hproj_ortho k ((Finset.mem_range.mp hk).trans hnK)]

lemma tendsto_fiberOrthoProj {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) (u : fiberSubspace sk x) :
    Tendsto (fun K ↦ fiberOrthoProj sk x K u) atTop (𝓝 u) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨v, hv_sub, huv⟩ := Metric.mem_closure_iff.mp
    ((denseRange_fiberDenseSubmodule_subtype sk x).closure_range ▸ Set.mem_univ u)
    (ε / 3) (by positivity)
  rcases hv_sub with ⟨w, rfl⟩
  obtain ⟨f, hf⟩ := exists_fiberSpanMap_eq_of_mem_fiberFinSpan sk x w.2
  have hw_eq : (fiberDenseSubmodule sk x).subtypeL w = fiberSpanVec sk x f := by
    ext1; exact hf.symm
  let K₀ := f.support.sup (· + 1)
  refine ⟨K₀, fun K hK ↦ ?_⟩
  have hfix : fiberOrthoProj sk x K (fiberSpanVec sk x f) = fiberSpanVec sk x f := by
    rw [fiberSpanVec_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [map_smul, fiberOrthoProj_single_eq hgood
      (lt_of_lt_of_le (Nat.lt_succ_self n) ((Finset.le_sup (f := (· + 1)) hn).trans hK))]
  have hle : ‖fiberOrthoProj sk x K u - u‖ ≤ 2 * ‖u - fiberSpanVec sk x f‖ := by
    have hsplit : fiberOrthoProj sk x K u - u =
        fiberOrthoProj sk x K (u - fiberSpanVec sk x f) - (u - fiberSpanVec sk x f) := by
      rw [map_sub, hfix]; abel
    rw [hsplit]
    calc ‖fiberOrthoProj sk x K (u - fiberSpanVec sk x f) - (u - fiberSpanVec sk x f)‖
        ≤ ‖fiberOrthoProj sk x K (u - fiberSpanVec sk x f)‖ + ‖u - fiberSpanVec sk x f‖ :=
          norm_sub_le _ _
      _ ≤ 1 * ‖u - fiberSpanVec sk x f‖ + ‖u - fiberSpanVec sk x f‖ :=
          add_le_add ((fiberOrthoProj sk x K).le_opNorm _ |>.trans
            (mul_le_mul_of_nonneg_right (norm_fiberOrthoProj_le hgood K) (norm_nonneg _))) le_rfl
      _ = 2 * ‖u - fiberSpanVec sk x f‖ := by ring
  rw [dist_eq_norm]
  rw [hw_eq, dist_eq_norm] at huv
  calc ‖fiberOrthoProj sk x K u - u‖ ≤ 2 * ‖u - fiberSpanVec sk x f‖ := hle
    _ < 2 * (ε / 3) := by linarith
    _ < ε := by linarith

lemma parseval_fiberOrthoSeq {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) (u v : fiberSubspace sk x) :
    Tendsto (fun K ↦ ∑ k ∈ Finset.range K,
        ⟪u, fiberOrthoSeq sk x k⟫_ℂ * ⟪fiberOrthoSeq sk x k, v⟫_ℂ)
      atTop (𝓝 ⟪u, v⟫_ℂ) := by
  have heq : (fun K ↦ ∑ k ∈ Finset.range K,
      ⟪u, fiberOrthoSeq sk x k⟫_ℂ * ⟪fiberOrthoSeq sk x k, v⟫_ℂ) =
      fun K ↦ ⟪fiberOrthoProj sk x K u, fiberOrthoProj sk x K v⟫_ℂ := by
    ext K; exact (inner_fiberOrthoProj_eq hgood K u v).symm
  rw [heq]
  exact (tendsto_fiberOrthoProj hgood u).inner (tendsto_fiberOrthoProj hgood v)

end FiberOrtho

section FiberCentralMeasurability

lemma exists_isStarProjection_center_of_not_isFactor {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {M : VonNeumannAlgebra K}
    (hnot : ¬ M.IsFactor) :
    ∃ q : M, IsStarProjection q ∧ (q : K →L[ℂ] K) ∈ M.center ∧ q ≠ 0 ∧ q ≠ 1 := by
  have h10 : (1 : M) ≠ 0 := by
    intro h10
    apply hnot
    rw [isFactor_iff, eq_bot_iff]
    intro z hz
    have h1z : ((1 : M) : K →L[ℂ] K) = 0 := congrArg Subtype.val h10
    have h0 : (z : K →L[ℂ] K) = 0 := by
      calc (z : K →L[ℂ] K) = ((1 : M) : K →L[ℂ] K) * z := by simp
        _ = 0 * z := by rw [h1z]
        _ = 0 := zero_mul z
    rw [h0]
    exact zero_mem ⊥
  by_contra hall
  push Not at hall
  have hcenter_sa_bot : ∀ a : M, (a : K →L[ℂ] K) ∈ M.center → IsSelfAdjoint a →
      (a : K →L[ℂ] K) ∈ (⊥ : VonNeumannAlgebra K) := by
    intro a hac hsa
    let x : M := a + ((‖a‖ : ℝ) : ℂ) • (1 : M)
    have hx_sa : IsSelfAdjoint x := hsa.add (by
      rw [IsSelfAdjoint, star_smul, star_one]; simp)
    have hx_nonneg : 0 ≤ x := by
      have hle_norm : -((‖a‖ : ℝ) : ℂ) • (1 : M) ≤ a := by
        have h1 : -a ≤ ((‖a‖ : ℝ) : ℂ) • (1 : M) := by
          simpa [Algebra.algebraMap_eq_smul_one, Complex.real_smul, norm_neg] using
            hsa.neg.le_algebraMap_norm_self
        simpa [neg_le, neg_smul] using h1
      rw [neg_smul, neg_le_iff_add_nonneg] at hle_norm
      simpa [x] using hle_norm
    have hproj_bot : ∀ q : M, IsStarProjection q → (q : K →L[ℂ] K) ∈ M.center →
        q = 0 ∨ q = 1 := fun q hq hqc ↦ by
      by_contra hnot01
      push Not at hnot01
      exact absurd (hall q hq hqc hnot01.1) hnot01.2
    have hx_comm : ∀ y : M, Commute y x := fun y ↦ by
      have ha_comm : Commute y a :=
        Subtype.ext (mem_commutant_iff.mp ((mem_center_iff.mp hac).2) y.1 y.2)
      exact ha_comm.add_right ((Commute.one_right y).smul_right ((‖a‖ : ℝ) : ℂ))
    let S : Set ℝ := {lam : ℝ | spectralProjLe x hx_nonneg lam = 1}
    have hS_ne : S.Nonempty := ⟨‖x‖, spectralProjLe_eq_one_of_le hx_nonneg
      (by simpa [Algebra.algebraMap_eq_smul_one, Complex.real_smul] using
        hx_sa.le_algebraMap_norm_self)⟩
    have hS_bdd : BddBelow S := ⟨-1, fun lam hlam ↦ by
      by_contra hlt
      push Not at hlt
      have hlam_nn : (0 : M) ≤ ((lam : ℝ) : ℂ) • (1 : M) := by
        have h1 := spectralProjLe_mul_le x hx_nonneg lam
        rw [show spectralProjLe x hx_nonneg lam = 1 from hlam, one_mul, mul_one] at h1
        exact hx_nonneg.trans h1
      have hneg_le : ((-lam : ℝ) : ℂ) • (1 : M) ≤ 0 := by
        rw [Complex.ofReal_neg, neg_smul, neg_nonpos]
        exact hlam_nn
      have h0le : (0 : M) ≤ ((-lam : ℝ) : ℂ) • (1 : M) := by
        change (0 : M) ≤ algebraMap ℝ M (-lam)
        rw [Algebra.algebraMap_eq_smul_one]
        exact smul_nonneg (by linarith) zero_le_one
      have hzero : ((-lam : ℝ) : ℂ) • (1 : M) = 0 := le_antisymm hneg_le h0le
      have h1z : (1 : M) = 0 := by
        have hinv : (((-lam : ℝ)⁻¹ : ℝ) : ℂ) •
            (((-lam : ℝ) : ℂ) • (1 : M)) = 0 := by
          rw [hzero, smul_zero]
        rwa [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (by linarith),
          Complex.ofReal_one, one_smul] at hinv
      exact h10 h1z⟩
    let s₀ := sInf S
    have happrox : ∀ ε : ℝ, 0 < ε →
        ‖x - ((s₀ : ℝ) : ℂ) • (1 : M)‖ ≤ 3 * ε := by
      intro ε hε
      have hnotS : s₀ - ε ∉ S := notMem_of_lt_csInf (by linarith) hS_bdd
      have hq0 : spectralProjLe x hx_nonneg (s₀ - ε) = 0 := by
        have hcent : (spectralProjLe x hx_nonneg (s₀ - ε) : K →L[ℂ] K) ∈ M.center :=
          mem_center_iff.mpr ⟨(spectralProjLe x hx_nonneg (s₀ - ε)).2,
            mem_commutant_iff.mpr fun y hy ↦
              congrArg Subtype.val ((commute_spectralProjLe_of_commute hx_nonneg
                (hx_comm ⟨y, hy⟩) (s₀ - ε)).eq)⟩
        rcases hproj_bot _ (isStarProjection_spectralProjLe x hx_nonneg (s₀ - ε)) hcent with
          h0 | h1
        · exact h0
        · exact False.elim (hnotS h1)
      have hlow : ((s₀ - ε : ℝ) : ℂ) • (1 : M) ≤ x := by
        have hgt := le_spectralProjGt_mul x hx_nonneg (s₀ - ε)
        rw [spectralProjGt_def, hq0, sub_zero, one_mul, mul_one] at hgt
        exact hgt
      obtain ⟨lam, hlamS, hlam_lt⟩ :=
        exists_lt_of_csInf_lt hS_ne (by linarith : s₀ < s₀ + ε)
      have hhigh : x ≤ ((s₀ + ε : ℝ) : ℂ) • (1 : M) := by
        have hle := spectralProjLe_mul_le x hx_nonneg lam
        rw [show spectralProjLe x hx_nonneg lam = 1 from hlamS, one_mul, mul_one] at hle
        have hmono : ((lam : ℝ) : ℂ) • (1 : M) ≤ ((s₀ + ε : ℝ) : ℂ) • (1 : M) := by
          have hd : (0 : M) ≤ ((s₀ + ε - lam : ℝ) : ℂ) • (1 : M) := by
            change (0 : M) ≤ algebraMap ℝ M (s₀ + ε - lam)
            rw [Algebra.algebraMap_eq_smul_one]
            exact smul_nonneg (by linarith) zero_le_one
          simpa [sub_smul, Complex.ofReal_sub, sub_nonneg] using hd
        exact hle.trans hmono
      have hdiff_nn : 0 ≤ x - ((s₀ - ε : ℝ) : ℂ) • (1 : M) := sub_nonneg.mpr hlow
      have hdiff_le : x - ((s₀ - ε : ℝ) : ℂ) • (1 : M) ≤ algebraMap ℝ M (2 * ε) := by
        have hsub : x - ((s₀ - ε : ℝ) : ℂ) • (1 : M) ≤
            ((s₀ + ε : ℝ) : ℂ) • (1 : M) - ((s₀ - ε : ℝ) : ℂ) • (1 : M) :=
          sub_le_sub_right hhigh _
        have heq : ((s₀ + ε : ℝ) : ℂ) • (1 : M) - ((s₀ - ε : ℝ) : ℂ) • (1 : M) =
            algebraMap ℝ M (2 * ε) := by
          rw [← sub_smul, ← Complex.ofReal_sub,
            show (s₀ + ε) - (s₀ - ε) = 2 * ε by ring,
            Algebra.algebraMap_eq_smul_one, ← IsScalarTower.algebraMap_smul ℂ (2 * ε) (1 : M)]
          rfl
        exact hsub.trans_eq heq
      have hnorm_1 : ‖(1 : M)‖ ≤ 1 := by
        change ‖(1 : K →L[ℂ] K)‖ ≤ 1
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
      have hn1 : ‖x - ((s₀ - ε : ℝ) : ℂ) • (1 : M)‖ ≤ 2 * ε := by
        have h1 := CStarAlgebra.norm_le_norm_of_le_of_nonneg hdiff_le hdiff_nn
        have h2 : ‖algebraMap ℝ M (2 * ε)‖ ≤ 2 * ε := by
          rw [Algebra.algebraMap_eq_smul_one, norm_smul,
            Real.norm_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) hnorm_1
        exact h1.trans h2
      have hsplit : x - ((s₀ : ℝ) : ℂ) • (1 : M) =
          (x - ((s₀ - ε : ℝ) : ℂ) • (1 : M)) - ((ε : ℝ) : ℂ) • (1 : M) := by
        simp only [Complex.ofReal_sub, sub_smul]; abel
      have hn2 : ‖((ε : ℝ) : ℂ) • (1 : M)‖ ≤ ε := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
        exact mul_le_of_le_one_right hε.le hnorm_1
      rw [hsplit]
      exact (norm_sub_le _ _).trans (by linarith)
    have hx_eq : x = ((s₀ : ℝ) : ℂ) • (1 : M) := by
      rw [← sub_eq_zero, ← norm_eq_zero]
      refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (norm_nonneg _)
      rw [zero_add]
      exact (happrox (δ / 3) (by positivity)).trans_eq (by ring)
    have ha_eq : (a : K →L[ℂ] K) =
        (((s₀ - ‖a‖ : ℝ) : ℂ)) • (1 : K →L[ℂ] K) := by
      have h1 : a = ((s₀ - ‖a‖ : ℝ) : ℂ) • (1 : M) := by
        have hsub : a = x - ((‖a‖ : ℝ) : ℂ) • (1 : M) := by dsimp only [x]; abel
        nth_rw 1 [hsub]
        rw [hx_eq, Complex.ofReal_sub, sub_smul]
      exact congrArg Subtype.val h1
    rw [ha_eq]
    exact (⊥ : VonNeumannAlgebra K).toSubalgebra.smul_mem (one_mem _) _
  apply hnot
  rw [isFactor_iff, eq_bot_iff]
  intro z hz
  have hzM : z ∈ M := (mem_center_iff.mp hz).1
  have hz_star : star z ∈ M.center := mem_center_iff.mpr
    ⟨star_mem hzM, mem_commutant_iff.mpr fun y hy ↦ by
      have h := congrArg star (mem_commutant_iff.mp (mem_center_iff.mp hz).2 (star y) (star_mem hy))
      simpa using h.symm⟩
  let zM : M := ⟨z, hzM⟩
  let zRe : M := ((2 : ℂ)⁻¹) • (zM + star zM)
  let zIm : M := ((-Complex.I / 2 : ℂ)) • (zM - star zM)
  have hzRe_sa : IsSelfAdjoint zRe := by
    rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]
    congr 1; simp
  have hzIm_sa : IsSelfAdjoint zIm := by
    rw [IsSelfAdjoint, star_smul, star_sub, star_star]
    have hst : star (-Complex.I / 2 : ℂ) = Complex.I / 2 := by
      simp [star_div₀]
    rw [hst, ← neg_sub zM (star zM), smul_neg, ← neg_smul]
    congr 1; ring
  have hzRe_cent : (zRe : K →L[ℂ] K) ∈ M.center := by
    change (((2 : ℂ)⁻¹) • (z + star z)) ∈ M.center
    exact Subalgebra.smul_mem _ (add_mem hz hz_star) _
  have hzIm_cent : (zIm : K →L[ℂ] K) ∈ M.center := by
    change ((-Complex.I / 2 : ℂ) • (z - star z)) ∈ M.center
    exact Subalgebra.smul_mem _ (sub_mem hz hz_star) _
  have hz_eq : z = (zRe : K →L[ℂ] K) + Complex.I • (zIm : K →L[ℂ] K) := by
    change z = ((2 : ℂ)⁻¹) • (z + star z) +
      Complex.I • ((-Complex.I / 2 : ℂ) • (z - star z))
    rw [smul_smul, show Complex.I * (-Complex.I / 2 : ℂ) = (2 : ℂ)⁻¹ by
      calc Complex.I * (-Complex.I / 2 : ℂ) = -(Complex.I * Complex.I) / 2 := by ring
        _ = -(-1) / 2 := by rw [Complex.I_mul_I]
        _ = (2 : ℂ)⁻¹ := by ring]
    rw [smul_add, smul_sub, add_add_sub_cancel, ← two_smul ℂ, smul_smul]
    norm_num
  rw [hz_eq]
  exact add_mem (hcenter_sa_bot zRe hzRe_cent hzRe_sa)
    ((⊥ : VonNeumannAlgebra K).toSubalgebra.smul_mem (hcenter_sa_bot zIm hzIm_cent hzIm_sa) _)

private lemma measurable_gramForm_eval_gen {Ω : Type*} [MeasurableSpace Ω]
    (G : Ω → ℕ → ℕ → ℂ) (hG : ∀ m n, Measurable (fun ω ↦ G ω m n))
    (f g : Ω → ℕ →₀ ℂ) (M : ℕ)
    (hf : ∀ ω i, M ≤ i → f ω i = 0) (hg : ∀ ω j, M ≤ j → g ω j = 0)
    (hmf : ∀ i, Measurable (fun ω ↦ f ω i)) (hmg : ∀ j, Measurable (fun ω ↦ g ω j)) :
    Measurable (fun ω ↦ gramForm (G ω) (f ω) (g ω)) := by
  have heq : (fun ω ↦ gramForm (G ω) (f ω) (g ω)) = fun ω ↦
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, star (f ω i) * g ω j * G ω i j := by
    ext ω
    refine gramForm_eq_sum_range (G ω) (f ω) (g ω) (fun i hi ↦ ?_) (fun j hj ↦ ?_)
    · by_contra hle; exact Finsupp.mem_support_iff.mp hi (hf ω i (not_lt.mp hle))
    · by_contra hle; exact Finsupp.mem_support_iff.mp hj (hg ω j (not_lt.mp hle))
  rw [heq]
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  exact ((continuous_star.measurable.comp (hmf i)).mul (hmg j)).mul (hG i j)

/-- Borel matrix characterization of a nontrivial central projection in `fiberAlg sk x`. -/
def IsFiberCentralMatrix {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}
    (sk : CountableSkeleton H N) (x : CantorSpace) (c : ℕ → ℕ → ℂ) : Prop :=
  (∀ f g : ℕ →₀ ℚ × ℚ,
    ‖gramForm c (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
      (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
        (ratToComplexFinsupp f)).re *
      (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
        (ratToComplexFinsupp g)).re) ∧
  (∀ m n : ℕ, c m n = star (c n m)) ∧
  (∀ a m n : ℕ, c (sk.actIdx (sk.starIdx a) m) n = c m (sk.actIdx a n)) ∧
  (∀ m n r : ℕ, ∃ K : ℕ, ∀ K' ≥ K,
    ‖(∑ k ∈ Finset.range K',
        star (gramForm c (gramBasis (fiberKernel sk x) k) (Finsupp.single m 1)) *
        gramForm c (gramBasis (fiberKernel sk x) k) (Finsupp.single n 1)) - c m n‖ <
      (r + 1 : ℝ)⁻¹) ∧
  (∀ M r : ℕ, ∃ a : ℕ,
    (∀ f : ℕ →₀ ℚ × ℚ,
      (gramForm (fiberKernel sk x)
        ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))
        ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))).re ≤
        4 * (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re) ∧
    (∀ m < M,
      (fiberKernel sk x (sk.actIdx a m) (sk.actIdx a m)).re -
        2 * (c (sk.actIdx a m) m).re + (c m m).re < (r + 1 : ℝ)⁻¹)) ∧
  (∃ m : ℕ, c m m ≠ 0) ∧
  (∃ m : ℕ, c m m ≠ fiberKernel sk x m m)

private lemma measurable_gramForm_snd_gb (G : CantorSpace → ℕ → ℕ → ℂ)
    (hG : ∀ m n, Measurable (fun x ↦ G x m n)) (k m : ℕ) :
    Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦
      gramForm p.2 (gramBasis (G p.1) k) (Finsupp.single m 1)) := by
  have heq : (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦
      gramForm p.2 (gramBasis (G p.1) k) (Finsupp.single m 1)) = fun p ↦
        ∑ i ∈ Finset.range (k + 1), star ((gramBasis (G p.1) k) i) * p.2 i m := by
    ext p
    have hs : (gramBasis (G p.1) k).support ⊆ Finset.range (k + 1) := by
      intro i hi
      rw [Finset.mem_range]
      by_contra hlt
      exact Finsupp.mem_support_iff.mp hi
        ((gramRem_apply_eq_zero_of_lt k i (by omega)).2)
    rw [gramForm_eq_sum_range p.2 _ _ (N := max (k + 1) (m + 1))
      (fun i hi ↦ by
        by_contra hlt
        exact Finsupp.mem_support_iff.mp hi ((gramRem_apply_eq_zero_of_lt k i (by omega)).2))
      (fun j hj ↦ by
        have hjm := Finsupp.support_single_subset hj
        rw [Finset.mem_singleton] at hjm
        omega)]
    have hsum : ∀ i ∈ Finset.range (k + 1),
        (∑ j ∈ Finset.range (max (k + 1) (m + 1)),
          star ((gramBasis (G p.1) k) i) * (Finsupp.single m (1 : ℂ)) j * p.2 i j) =
          star ((gramBasis (G p.1) k) i) * p.2 i m := fun i _ ↦ by
      rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hjm
        simp [hjm]
      · intro hm
        exfalso
        exact hm (Finset.mem_range.mpr (by omega))
    rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ max (k + 1) (m + 1)))]
    · exact Finset.sum_congr rfl hsum
    · intro i _ hi
      have hzero : (gramBasis (G p.1) k) i = 0 := by
        rw [Finset.mem_range] at hi
        exact (gramRem_apply_eq_zero_of_lt k i (by omega)).2
      simp [hzero]
  rw [heq]
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  have hm_b : Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦
      (gramBasis (G p.1) k) i) :=
    ((measurable_gramBasis_coord G hG k).1 i).comp measurable_fst
  have hm_c : Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦ p.2 i m) :=
    (measurable_pi_apply m).comp ((measurable_pi_apply i).comp measurable_snd)
  exact (continuous_star.measurable.comp hm_b).mul hm_c

private lemma countable_finsupp_rat : Countable (ℕ →₀ ℚ × ℚ) := by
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
  refine Finsupp.ext fun n ↦ ?_
  by_cases hnf : n ∈ f.support
  · exact (hmem n).1 hnf
  · by_cases hng : n ∈ g.support
    · exact ((hmem n).2 hng).symm
    · rw [Finsupp.notMem_support_iff.mp hnf, Finsupp.notMem_support_iff.mp hng]

private lemma measurableSet_fiberCentral_1 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}
    (sk : CountableSkeleton H N) :
    MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
      ∀ f g : ℕ →₀ ℚ × ℚ,
        ‖gramForm p.2 (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
          (gramForm (fiberKernel sk p.1) (ratToComplexFinsupp f)
            (ratToComplexFinsupp f)).re *
          (gramForm (fiberKernel sk p.1) (ratToComplexFinsupp g)
            (ratToComplexFinsupp g)).re} := by
  have hm_c : ∀ m n : ℕ,
      Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦ p.2 m n) := fun m n ↦
    (measurable_pi_apply n).comp ((measurable_pi_apply m).comp measurable_snd)
  have hm_gf_c : ∀ f g : ℕ →₀ ℂ,
      Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦ gramForm p.2 f g) :=
    fun f g ↦ by
      simp_rw [gramForm_def]
      refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
      exact measurable_const.mul (hm_c i j)
  have hm_gf_k : ∀ f g : ℕ →₀ ℂ,
      Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦
        gramForm (fiberKernel sk p.1) f g) := fun f g ↦
    (measurable_gramForm_of_measurable (fun x ↦ fiberKernel sk x)
      (measurable_fiberKernel sk) f g).comp measurable_fst
  rw [Set.ofPred_forall]
  refine @MeasurableSet.iInter _ (ℕ →₀ ℚ × ℚ) _ countable_finsupp_rat _ fun f ↦ ?_
  rw [Set.ofPred_forall]
  refine @MeasurableSet.iInter _ (ℕ →₀ ℚ × ℚ) _ countable_finsupp_rat _ fun g ↦
    measurableSet_le ?_ ?_
  · exact ((hm_gf_c _ _).norm).pow_const 2
  · exact (Complex.continuous_re.measurable.comp (hm_gf_k _ _)).mul
      (Complex.continuous_re.measurable.comp (hm_gf_k _ _))

private lemma measurableSet_fiberCentral_4 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}
    (sk : CountableSkeleton H N) :
    MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
      ∀ m n r : ℕ, ∃ K : ℕ, ∀ K' ≥ K,
        ‖(∑ k ∈ Finset.range K',
            star (gramForm p.2 (gramBasis (fiberKernel sk p.1) k) (Finsupp.single m 1)) *
            gramForm p.2 (gramBasis (fiberKernel sk p.1) k) (Finsupp.single n 1)) -
            p.2 m n‖ < (r + 1 : ℝ)⁻¹} := by
  have hm_c : ∀ m n : ℕ,
      Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦ p.2 m n) := fun m n ↦
    (measurable_pi_apply n).comp ((measurable_pi_apply m).comp measurable_snd)
  rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun m ↦ ?_
  rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun n ↦ ?_
  rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun r ↦ ?_
  rw [Set.ofPred_exists]; refine MeasurableSet.iUnion fun K ↦ ?_
  simp_rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun K' ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt ?_ measurable_const
  refine (((Finset.measurable_sum _ fun k _ ↦ ?_).sub (hm_c m n))).norm
  exact (continuous_star.measurable.comp
    (measurable_gramForm_snd_gb (fiberKernel sk) (measurable_fiberKernel sk) k m)).mul
    (measurable_gramForm_snd_gb (fiberKernel sk) (measurable_fiberKernel sk) k n)

private lemma measurableSet_fiberCentral_5 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}
    (sk : CountableSkeleton H N) :
    MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
      ∀ M r : ℕ, ∃ a : ℕ,
        (∀ f : ℕ →₀ ℚ × ℚ,
          (gramForm (fiberKernel sk p.1)
            ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))
            ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))).re ≤
            4 * (gramForm (fiberKernel sk p.1) (ratToComplexFinsupp f)
              (ratToComplexFinsupp f)).re) ∧
        (∀ m < M,
          (fiberKernel sk p.1 (sk.actIdx a m) (sk.actIdx a m)).re -
            2 * (p.2 (sk.actIdx a m) m).re + (p.2 m m).re < (r + 1 : ℝ)⁻¹)} := by
  have hm_c : ∀ m n : ℕ,
      Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦ p.2 m n) := fun m n ↦
    (measurable_pi_apply n).comp ((measurable_pi_apply m).comp measurable_snd)
  have hm_k : ∀ m n : ℕ,
      Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦ fiberKernel sk p.1 m n) :=
    fun m n ↦ (measurable_fiberKernel sk m n).comp measurable_fst
  have hm_gf_k : ∀ f g : ℕ →₀ ℂ,
      Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦
        gramForm (fiberKernel sk p.1) f g) := fun f g ↦
    (measurable_gramForm_of_measurable (fun x ↦ fiberKernel sk x)
      (measurable_fiberKernel sk) f g).comp measurable_fst
  rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun M ↦ ?_
  rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun r ↦ ?_
  rw [Set.ofPred_exists]; refine MeasurableSet.iUnion fun a ↦ ?_
  rw [Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · rw [Set.ofPred_forall]
    refine @MeasurableSet.iInter _ (ℕ →₀ ℚ × ℚ) _ countable_finsupp_rat _ fun f ↦
      measurableSet_le ?_ ?_
    · exact Complex.continuous_re.measurable.comp (hm_gf_k _ _)
    · exact measurable_const.mul (Complex.continuous_re.measurable.comp (hm_gf_k _ _))
  · simp_rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt ?_ measurable_const
    refine ((Complex.continuous_re.measurable.comp (hm_k _ _)).sub
      (measurable_const.mul (Complex.continuous_re.measurable.comp (hm_c _ _)))).add
      (Complex.continuous_re.measurable.comp (hm_c _ _))

lemma measurableSet_isFiberCentralMatrix {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}
    (sk : CountableSkeleton H N) :
    MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) | IsFiberCentralMatrix sk p.1 p.2} := by
  have hm_c : ∀ m n : ℕ,
      Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦ p.2 m n) := fun m n ↦
    (measurable_pi_apply n).comp ((measurable_pi_apply m).comp measurable_snd)
  have hm_k : ∀ m n : ℕ,
      Measurable (fun p : CantorSpace × (ℕ → ℕ → ℂ) ↦ fiberKernel sk p.1 m n) :=
    fun m n ↦ (measurable_fiberKernel sk m n).comp measurable_fst
  have h2 : MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
      ∀ m n : ℕ, p.2 m n = star (p.2 n m)} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun m ↦ ?_
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n ↦
      measurableSet_eq_fun (hm_c m n) (continuous_star.measurable.comp (hm_c n m))
  have h3 : MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
      ∀ a m n : ℕ, p.2 (sk.actIdx (sk.starIdx a) m) n = p.2 m (sk.actIdx a n)} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun a ↦ ?_
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun m ↦ ?_
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n ↦
      measurableSet_eq_fun (hm_c _ _) (hm_c _ _)
  have h6 : MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
      ∃ m : ℕ, p.2 m m ≠ 0} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun m ↦ (measurableSet_eq_fun (hm_c m m) measurable_const).compl
  have h7 : MeasurableSet {p : CantorSpace × (ℕ → ℕ → ℂ) |
      ∃ m : ℕ, p.2 m m ≠ fiberKernel sk p.1 m m} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun m ↦ (measurableSet_eq_fun (hm_c m m) (hm_k m m)).compl
  simp only [IsFiberCentralMatrix, Set.ofPred_and]
  exact (measurableSet_fiberCentral_1 sk).inter
    (h2.inter (h3.inter ((measurableSet_fiberCentral_4 sk).inter
      ((measurableSet_fiberCentral_5 sk).inter (h6.inter h7)))))

end FiberCentralMeasurability

end VonNeumannAlgebra

