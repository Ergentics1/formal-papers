module

public import PaperLib.Analysis.FredholmDeterminant.Perturbation
public import PaperLib.Probability.PointProcess.MercerKernel
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic

import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.HilbertSchmidt
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Mercer Trace-Class Theorem and Spectral Eigenexpansion

This module proves that for any locally continuous Hermitian positive-semidefinite contraction
kernel `K : X → X → ℂ` on a proper metric Borel measure space `(X, μ)` and any bounded nonnegative
Borel weight `φ : X → ℝ` with `∫ x, φ x * (K x x).re ∂μ < ∞`, the sandwiched `L^2(μ; ℂ)` operator
`√φ · K_op · √φ` is Hilbert–Schmidt, compact, and trace-class (`nuclearENorm < ∞`), and admits a
countable orthonormal spectral eigenexpansion whose Fredholm determinant, diagonal series, and
product almost-everywhere kernel series all converge to the expected values under standard Lean
axioms.

## Main declarations

* `PaperLib.ProbabilityTheory.isHilbertSchmidt_mercerSandwich`
* `PaperLib.ProbabilityTheory.isCompactOperator_mercerSandwich`
* `PaperLib.ProbabilityTheory.mercer_nuclearENorm_lt_top_proof`
* `PaperLib.ProbabilityTheory.exists_mercer_eigenexpansion`
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal NNReal Topology

universe u

namespace PaperLib.ProbabilityTheory

/-! ### 1. Positive compact spectral decomposition and diagonal Fredholm product -/

section PositiveCompactSpectral

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma exists_orthonormal_pos_eigen_hasSum_rankOne
    {A : H →L[ℂ] H} (hpos : A.IsPositive) (hcomp : IsCompactOperator A) :
    ∃ (ι : Type u) (_ : Countable ι) (e : ι → H) (lam : ι → ℝ),
      Orthonormal ℂ e ∧ (∀ i, 0 < lam i) ∧ (∀ i, lam i ≤ ‖A‖) ∧
      (∀ i, A (e i) = (lam i : ℂ) • e i) ∧
      HasSum (fun i ↦ (lam i : ℂ) • InnerProductSpace.rankOne ℂ (e i) (e i)) A := by
  obtain ⟨ι, e, f, σ, hcnt, he_on, hf_on, hσ_pos, _, hsum, _⟩ :=
    hcomp.exists_orthonormal_hasSum_rankOne
  have hAe (i : ι) : A (e i) = (σ i : ℂ) • f i := by
    have h1 : HasSum
        (fun j ↦ ((σ j : ℂ) • InnerProductSpace.rankOne ℂ (f j) (e j)) (e i)) (A (e i)) :=
      hsum.map (ContinuousLinearMap.apply ℂ H (e i))
        (ContinuousLinearMap.apply ℂ H (e i)).continuous
    have hsingle : HasSum
        (fun j ↦ ((σ j : ℂ) • InnerProductSpace.rankOne ℂ (f j) (e j)) (e i))
        (((σ i : ℂ) • InnerProductSpace.rankOne ℂ (f i) (e i)) (e i)) :=
      hasSum_single i fun j hji ↦ by
        simp only [smul_apply, InnerProductSpace.rankOne_apply, he_on.2 hji, zero_smul, smul_zero]
    exact h1.unique (by
      simpa only [smul_apply, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K,
        he_on.1 i, one_pow, Complex.coe_algebraMap, Complex.ofReal_one, one_smul] using hsingle)
  have hAf (i : ι) : A (f i) = (σ i : ℂ) • e i := by
    apply ext_inner_right ℂ; intro x
    rw [show ⟪A (f i), x⟫_ℂ = ⟪f i, A x⟫_ℂ from
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hpos.isSelfAdjoint (f i) x]
    have hx : HasSum (fun j ↦ (σ j : ℂ) • (⟪e j, x⟫_ℂ • f j)) (A x) :=
      (hsum.map (ContinuousLinearMap.apply ℂ H x)
        (ContinuousLinearMap.apply ℂ H x).continuous).congr_fun fun j ↦ by
          simp only [Function.comp_apply, ContinuousLinearMap.apply_apply,
            smul_apply, InnerProductSpace.rankOne_apply]
          rfl
    have h0 : HasSum (fun j ↦ ⟪f i, (σ j : ℂ) • (⟪e j, x⟫_ℂ • f j)⟫_ℂ)
        ⟪f i, (σ i : ℂ) • (⟪e i, x⟫_ℂ • f i)⟫_ℂ :=
      hasSum_single i fun j hji ↦ by
        rw [inner_smul_right, inner_smul_right, hf_on.2 hji.symm, mul_zero, mul_zero]
    rw [inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hf_on.1 i] at h0
    have hin : HasSum (fun j ↦ ⟪f i, (σ j : ℂ) • (⟪e j, x⟫_ℂ • f j)⟫_ℂ) ⟪f i, A x⟫_ℂ :=
      hx.map (innerSL ℂ (f i)) (innerSL ℂ (f i)).continuous
    rw [hin.unique (by simpa using h0), inner_smul_left, Complex.conj_ofReal]
  have hfe (i : ι) : f i = e i := by
    let v : H := e i - f i
    have hnn : 0 ≤ (⟪A v, v⟫_ℂ).re := by
      simpa only [RCLike.re_to_complex] using
        ((ContinuousLinearMap.isPositive_iff_complex A).mp hpos v).2
    rw [show A v = -((σ i : ℂ) • v) by simp only [v, map_sub, hAe i, hAf i, smul_sub, neg_sub],
      inner_neg_left, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K] at hnn
    have hnn' : 0 ≤ -(σ i * ‖v‖ ^ 2) := by
      have h1 : (-((σ i : ℂ) * (‖v‖ : ℂ) ^ 2)).re = -(σ i * ‖v‖ ^ 2) := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_re]
      rw [← h1]; exact hnn
    have hnorm0 : ‖v‖ = 0 := by
      by_contra hne
      linarith [mul_pos (hσ_pos i) (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg v) (Ne.symm hne)))]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
  refine ⟨ι, hcnt, e, σ, he_on, hσ_pos, fun i ↦ ?_, fun i ↦ by rw [hAe i, hfe i], ?_⟩
  · have h1 := A.le_opNorm (e i)
    rwa [hAe i, hfe i, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hσ_pos i).le,
      he_on.1 i, mul_one, mul_one] at h1
  · refine hsum.congr_fun fun i ↦ ?_
    rw [hfe i]; ext x; simp only [smul_apply, InnerProductSpace.rankOne_apply]; rfl

private lemma nuclearENorm_lt_top_of_pos_eigen
    {ι : Type u} {e : ι → H} {lam : ι → ℝ} {A : H →L[ℂ] H}
    (he_on : Orthonormal ℂ e) (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : Summable lam)
    (hsum : HasSum (fun i ↦ (lam i : ℂ) • InnerProductSpace.rankOne ℂ (e i) (e i)) A) :
    A.nuclearENorm < ∞ := by
  have hle := ContinuousLinearMap.nuclearENorm_le_tsum_of_hasSum hsum
  have hterm (i : ι) : ((lam i : ℂ) •
      InnerProductSpace.rankOne ℂ (e i) (e i)).nuclearENorm = ENNReal.ofReal (lam i) := by
    rw [ContinuousLinearMap.nuclearENorm_smul, ContinuousLinearMap.nuclearENorm_rankOne,
      ← ofReal_norm, ← ofReal_norm, he_on.1 i, Complex.norm_real,
      Real.norm_of_nonneg (hlam_pos i).le]; simp
  simp_rw [hterm] at hle
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ (hlam_pos i).le) hlam_sum] at hle
  exact hle.trans_lt ENNReal.ofReal_lt_top

private lemma exists_hilbertBasis_extending_orthonormal
    {ι : Type u} {e : ι → H} (he_on : Orthonormal ℂ e) :
    ∃ (κ : Type u) (b : HilbertBasis (ι ⊕ κ) ℂ H),
      (∀ i, b (Sum.inl i) = e i) ∧
      (∀ k, b (Sum.inr k) ∈ (Submodule.span ℂ (Set.range e))ᗮ) := by
  let K : Submodule ℂ H := Submodule.span ℂ (Set.range e)
  obtain ⟨κ, b_orth, _⟩ := exists_hilbertBasis ℂ (Kᗮ)
  let v : ι ⊕ κ → H := Sum.elim e (fun k ↦ (b_orth k : H))
  have hv_on : Orthonormal ℂ v := by
    refine ⟨Sum.rec (fun i ↦ he_on.1 i) (fun k ↦ b_orth.orthonormal.1 k), fun j₁ j₂ hne ↦ ?_⟩
    rcases j₁ with i₁ | k₁ <;> rcases j₂ with i₂ | k₂
    · exact he_on.2 fun h ↦ hne (congrArg Sum.inl h)
    · exact (Submodule.mem_orthogonal K _).mp (b_orth k₂).2 (e i₁)
        (Submodule.subset_span ⟨i₁, rfl⟩)
    · rw [← inner_conj_symm]; dsimp only [v, Sum.elim_inl, Sum.elim_inr]
      rw [(Submodule.mem_orthogonal K _).mp (b_orth k₁).2 (e i₂)
        (Submodule.subset_span ⟨i₂, rfl⟩), map_zero]
    · exact b_orth.orthonormal.2 fun h ↦ hne (congrArg Sum.inr h)
  have hv_orth : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    have hxK : x ∈ Kᗮ := (Submodule.mem_orthogonal K x).mpr fun y hy ↦
      (Submodule.mem_orthogonal _ _).mp hx y
        (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩) hy)
    have hzero : (⟨x, hxK⟩ : Kᗮ) = 0 := by
      apply b_orth.repr.injective; ext k
      rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply]
      exact (Submodule.mem_orthogonal _ _).mp hx (b_orth k : H)
        (Submodule.subset_span ⟨Sum.inr k, rfl⟩)
    exact congrArg Subtype.val hzero
  refine ⟨κ, HilbertBasis.mkOfOrthogonalEqBot hv_on hv_orth,
    fun i ↦ congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv_on hv_orth) (Sum.inl i),
    fun k ↦ by
      rw [congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv_on hv_orth) (Sum.inr k)]
      exact (b_orth k).2⟩

private lemma summable_norm_sum_elim_neg_zero {ι κ : Type u} {lam : ι → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : Summable lam) :
    Summable (fun j : ι ⊕ κ ↦ ‖Sum.elim (fun i ↦ -(lam i : ℂ)) (fun _ ↦ (0 : ℂ)) j‖) := by
  classical
  refine summable_of_sum_le (fun _ ↦ norm_nonneg _) (c := ∑' i, lam i) fun F ↦ ?_
  let Finl : Finset ι := F.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h)
  have hsub : Finl.image Sum.inl ⊆ F := fun j hj ↦ by
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩; exact Finset.mem_preimage.mp hi
  have hle1 : ∑ j ∈ F, ‖Sum.elim (fun i ↦ -(lam i : ℂ)) (fun _ ↦ (0 : ℂ)) j‖ =
      ∑ i ∈ Finl, lam i := by
    rw [← Finset.sum_subset hsub (fun j hj hnot ↦ by
      rcases j with i | k
      · exact (hnot (Finset.mem_image.mpr ⟨i, Finset.mem_preimage.mpr hj, rfl⟩)).elim
      · simp only [Sum.elim_inr, norm_zero]),
      Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Sum.elim_inl, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hlam_pos i).le]
  exact hle1.le.trans (hlam_sum.sum_le_tsum Finl fun i _ ↦ (hlam_pos i).le)

omit [CompleteSpace H] in
private lemma apply_eq_zero_of_mem_orthogonal_rankOne
    {ι : Type u} {e : ι → H} {lam : ι → ℝ} {A : H →L[ℂ] H}
    (hsum : HasSum (fun i ↦ (lam i : ℂ) • InnerProductSpace.rankOne ℂ (e i) (e i)) A)
    {x : H} (hx : x ∈ (Submodule.span ℂ (Set.range e))ᗮ) : A x = 0 := by
  have h1 := hsum.map (ContinuousLinearMap.apply ℂ H x)
    (ContinuousLinearMap.apply ℂ H x).continuous
  refine h1.unique (hasSum_zero.congr_fun fun i ↦ ?_)
  simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, smul_apply,
    InnerProductSpace.rankOne_apply]
  rw [(Submodule.mem_orthogonal _ _).mp hx (e i) (Submodule.subset_span ⟨i, rfl⟩), zero_smul,
    smul_zero]

private lemma tprod_one_add_sum_elim_neg_zero {ι κ : Type u} {lam : ι → ℝ} :
    (∏' j : ι ⊕ κ, ((1 : ℂ) + Sum.elim (fun i ↦ -(lam i : ℂ)) (fun _ ↦ (0 : ℂ)) j)) =
      ∏' i : ι, (1 - (lam i : ℂ)) := by
  have heq := Function.Injective.tprod_eq (g := Sum.inl (α := ι) (β := κ)) Sum.inl_injective
    (f := fun j : ι ⊕ κ ↦ (1 : ℂ) + Sum.elim (fun i ↦ -(lam i : ℂ)) (fun _ ↦ (0 : ℂ)) j)
    (fun j hj ↦ by
      rw [Function.mem_mulSupport] at hj
      rcases j with i | k
      · exact ⟨i, rfl⟩
      · simp only [Sum.elim_inr, add_zero, ne_eq, not_true_eq_false] at hj)
  simpa only [Sum.elim_inl, sub_eq_add_neg] using heq.symm

private lemma fredholmDet_of_pos_eigen
    {ι : Type u} {e : ι → H} {lam : ι → ℝ} {A : H →L[ℂ] H}
    (he_on : Orthonormal ℂ e) (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : Summable lam)
    (hAe : ∀ i, A (e i) = (lam i : ℂ) • e i)
    (hsum : HasSum (fun i ↦ (lam i : ℂ) • InnerProductSpace.rankOne ℂ (e i) (e i)) A) :
    (-A).hilbertFredholmDet = ∏' i, (1 - (lam i : ℂ)) := by
  obtain ⟨κ, b, hb_inl, hb_inr⟩ := exists_hilbertBasis_extending_orthonormal he_on
  have hdiag (j : ι ⊕ κ) : (-A) (b j) =
      Sum.elim (fun i ↦ -(lam i : ℂ)) (fun _ ↦ (0 : ℂ)) j • b j := by
    rcases j with i | k
    · simp only [neg_apply, hb_inl i, hAe i, Sum.elim_inl, neg_smul]
    · simp only [neg_apply, apply_eq_zero_of_mem_orthogonal_rankOne hsum (hb_inr k), neg_zero,
        Sum.elim_inr, zero_smul]
  exact (ContinuousLinearMap.fredholmDet_eq_tprod_of_hilbertBasis_diagonal b
    (summable_norm_sum_elim_neg_zero (κ := κ) hlam_pos hlam_sum) hdiag).2.2.trans
      tprod_one_add_sum_elim_neg_zero

end PositiveCompactSpectral

/-! ### 2. Integral representation, Hilbert–Schmidt bound, and compactness -/

section MercerSandwichHS

variable {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}

omit [BorelSpace X] [IsLocallyFiniteMeasure μ] in
private lemma ae_mem_support' (μ : Measure X) : ∀ᵐ z ∂μ, z ∈ μ.support :=
  ae_iff.mpr μ.measure_compl_support

private lemma ae_prod_mem_support' :
    ∀ᵐ p : X × X ∂(μ.prod μ), p.1 ∈ μ.support ∧ p.2 ∈ μ.support := by
  have hsm := Measure.isClosed_support (μ := μ).measurableSet
  have hpm : MeasurableSet {p : X × X | p.1 ∈ μ.support ∧ p.2 ∈ μ.support} :=
    (hsm.preimage measurable_fst).inter (hsm.preimage measurable_snd)
  rw [Measure.ae_prod_iff_ae_ae hpm]
  filter_upwards [ae_mem_support' μ] with u hu
  filter_upwards [ae_mem_support' μ] with v hv using ⟨hu, hv⟩

omit [MetricSpace X] [ProperSpace X] [BorelSpace X] [IsLocallyFiniteMeasure μ] in
private lemma integral_norm_sq_eq_lp_norm_sq' (g : Lp ℂ 2 μ) :
    ∫ x, ‖g x‖ ^ 2 ∂μ = ‖g‖ ^ 2 := by
  have h1 : (inner ℂ g g).re = ‖g‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h2 : (inner ℂ g g).re = ∫ x, (starRingEnd ℂ (g x) * g x).re ∂μ := by
    rw [L2.inner_def]
    exact (Complex.reCLM.integral_comp_comm (L2.integrable_inner g g)).symm.trans
      (integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only [Function.comp_apply, Complex.reCLM_apply]
        rw [RCLike.inner_apply, mul_comm]))
  rw [← h1, h2]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [RCLike.conj_mul]; norm_cast

private def mercerKernelScaled (K : X → X → ℂ) (φ : X → ℝ) (u v : X) : ℂ :=
  (Real.sqrt (φ u) : ℂ) * K u v * (Real.sqrt (φ v) : ℂ)

private abbrev mercerSandwich (hK : IsMercerContractionKernel μ K) (φ : X → ℝ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x)) ∘L mercerKernelOp hK ∘L
    l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x))

private lemma isPositive_mercerSandwich (hK : IsMercerContractionKernel μ K) (φ : X → ℝ) :
    (mercerSandwich hK φ).IsPositive := by
  let S := l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x))
  have hS_sym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x)))
  rw [ContinuousLinearMap.isPositive_iff_complex]; intro f
  rw [show ⟪(S ∘L mercerKernelOp hK ∘L S) f, f⟫_ℂ = ⟪mercerKernelOp hK (S f), S f⟫_ℂ from
    hS_sym (mercerKernelOp hK (S f)) f]
  exact (ContinuousLinearMap.isPositive_iff_complex (mercerKernelOp hK)).mp
    (isPositive_mercerKernelOp hK) (S f)

omit [ProperSpace X] [BorelSpace X] [IsLocallyFiniteMeasure μ] in
private lemma measurable_mercerKernelScaled (hK : IsMercerContractionKernel μ K)
    {φ : X → ℝ} (hφ_meas : Measurable φ) :
    Measurable (Function.uncurry (mercerKernelScaled K φ)) :=
  ((Complex.continuous_ofReal.measurable.comp (hφ_meas.sqrt.comp measurable_fst)).mul
    (isMercerContractionKernel_iff.mp hK).1).mul
    (Complex.continuous_ofReal.measurable.comp (hφ_meas.sqrt.comp measurable_snd))

private lemma integrable_mercerKernelScaled_norm_sq (hK : IsMercerContractionKernel μ K)
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_int : Integrable (fun x ↦ φ x * (K x x).re) μ) :
    Integrable (fun p : X × X ↦ ‖mercerKernelScaled K φ p.1 p.2‖ ^ 2) (μ.prod μ) := by
  have hprod : Integrable (fun p : X × X ↦ (φ p.1 * (K p.1 p.1).re) * (φ p.2 * (K p.2 p.2).re))
      (μ.prod μ) := hφ_int.mul_prod hφ_int
  refine hprod.mono'
    ((measurable_mercerKernelScaled hK hφ_meas).norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_prod_mem_support' (μ := μ)] with p hp
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  dsimp only [mercerKernelScaled]
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, mul_pow, Real.sq_sqrt (hφ_nn p.1), Real.sq_sqrt (hφ_nn p.2)]
  have hcs := hK.norm_sq_le_re_diag_mul hp.1 hp.2
  have hnn : 0 ≤ φ p.1 * φ p.2 := mul_nonneg (hφ_nn p.1) (hφ_nn p.2)
  calc φ p.1 * ‖K p.1 p.2‖ ^ 2 * φ p.2
      = (φ p.1 * φ p.2) * ‖K p.1 p.2‖ ^ 2 := by ring
    _ ≤ (φ p.1 * φ p.2) * ((K p.1 p.1).re * (K p.2 p.2).re) :=
        mul_le_mul_of_nonneg_left hcs hnn
    _ = (φ p.1 * (K p.1 p.1).re) * (φ p.2 * (K p.2 p.2).re) := by ring

private lemma memLp_integral_mercerKernelScaled (hK : IsMercerContractionKernel μ K)
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_int : Integrable (fun x ↦ φ x * (K x x).re) μ) (f : Lp ℂ 2 μ) :
    MemLp (fun x ↦ ∫ y, mercerKernelScaled K φ x y * f y ∂μ) 2 μ ∧
      ∫ x, ‖∫ y, mercerKernelScaled K φ x y * f y ∂μ‖ ^ 2 ∂μ ≤
        (∫ p : X × X, ‖mercerKernelScaled K φ p.1 p.2‖ ^ 2 ∂(μ.prod μ)) * ‖f‖ ^ 2 := by
  let L := mercerKernelScaled K φ
  have hL_meas : Measurable (Function.uncurry L) := measurable_mercerKernelScaled hK hφ_meas
  have hL_int := integrable_mercerKernelScaled_norm_sq hK hφ_meas hφ_nn hφ_int
  have hTf_meas : AEStronglyMeasurable (fun x ↦ ∫ y, L x y * f y ∂μ) μ :=
    (hL_meas.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)))).integral_prod_right'
  have hpt : ∀ᵐ x ∂μ, ‖∫ y, L x y * f y ∂μ‖ ^ 2 ≤ (∫ y, ‖L x y‖ ^ 2 ∂μ) * ‖f‖ ^ 2 := by
    filter_upwards [hL_int.prod_right_ae] with x hx
    have hLx_meas : Measurable (fun y ↦ starRingEnd ℂ (L x y)) :=
      Complex.conjCLE.continuous.measurable.comp
        (hL_meas.comp (measurable_const.prodMk measurable_id))
    have hLx_mem : MemLp (fun y ↦ starRingEnd ℂ (L x y)) 2 μ :=
      (memLp_two_iff_integrable_sq_norm hLx_meas.aestronglyMeasurable).mpr
        (by simpa only [RCLike.norm_conj] using hx)
    have hin : ⟪hLx_mem.toLp (fun y ↦ starRingEnd ℂ (L x y)), f⟫_ℂ = ∫ y, L x y * f y ∂μ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hLx_mem.coeFn_toLp] with y hy
      rw [hy, RCLike.inner_apply, mul_comm, RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hin ▸ norm_inner_le_norm _ f) 2
    rw [mul_pow, ← integral_norm_sq_eq_lp_norm_sq' (hLx_mem.toLp _)] at hsq
    have hnorm_eq : ∫ y, ‖(hLx_mem.toLp (fun y ↦ starRingEnd ℂ (L x y)) : X → ℂ) y‖ ^ 2 ∂μ =
        ∫ y, ‖L x y‖ ^ 2 ∂μ := integral_congr_ae (by
      filter_upwards [hLx_mem.coeFn_toLp] with y hy; rw [hy, RCLike.norm_conj])
    rwa [hnorm_eq] at hsq
  have hdom : Integrable (fun x ↦ (∫ y, ‖L x y‖ ^ 2 ∂μ) * ‖f‖ ^ 2) μ :=
    hL_int.integral_prod_left.mul_const _
  have hint_Tf : Integrable (fun x ↦ ‖∫ y, L x y * f y ∂μ‖ ^ 2) μ :=
    hdom.mono' (hTf_meas.norm.pow 2) (by
      filter_upwards [hpt] with x hx; rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨(memLp_two_iff_integrable_sq_norm hTf_meas).mpr hint_Tf, ?_⟩
  calc ∫ x, ‖∫ y, L x y * f y ∂μ‖ ^ 2 ∂μ
      ≤ ∫ x, (∫ y, ‖L x y‖ ^ 2 ∂μ) * ‖f‖ ^ 2 ∂μ := integral_mono_ae hint_Tf hdom hpt
    _ = (∫ x, ∫ y, ‖L x y‖ ^ 2 ∂μ ∂μ) * ‖f‖ ^ 2 := integral_mul_const _ _
    _ = (∫ p : X × X, ‖L p.1 p.2‖ ^ 2 ∂(μ.prod μ)) * ‖f‖ ^ 2 := by rw [integral_prod _ hL_int]

private lemma coeFn_mercerSandwich (hK : IsMercerContractionKernel μ K)
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_bdd : ∃ C : ℝ, ∀ x, φ x ≤ C)
    (hφ_int : Integrable (fun x ↦ φ x * (K x x).re) μ) (f : Lp ℂ 2 μ) :
    (mercerSandwich hK φ f : X → ℂ) =ᵐ[μ] fun x ↦ ∫ y, mercerKernelScaled K φ x y * f y ∂μ := by
  let S := l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x))
  let L := mercerKernelScaled K φ
  have hsqrt_bdd : ∃ M : ℝ, ∀ x, |Real.sqrt (φ x)| ≤ M :=
    ⟨Real.sqrt (max hφ_bdd.choose 0), fun x ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((hφ_bdd.choose_spec x).trans (le_max_left _ _))⟩
  let hmem (g : Lp ℂ 2 μ) := (memLp_integral_mercerKernelScaled hK hφ_meas hφ_nn hφ_int g).1
  let T_op (g : Lp ℂ 2 μ) : Lp ℂ 2 μ := (hmem g).toLp (fun x ↦ ∫ y, L x y * g y ∂μ)
  have hT_sub (g₁ g₂ : Lp ℂ 2 μ) : T_op g₁ - T_op g₂ = T_op (g₁ - g₂) := by
    ext1
    filter_upwards [Lp.coeFn_sub (T_op g₁) (T_op g₂), (hmem g₁).coeFn_toLp,
      (hmem g₂).coeFn_toLp, (hmem (g₁ - g₂)).coeFn_toLp,
      (integrable_mercerKernelScaled_norm_sq hK hφ_meas hφ_nn hφ_int).prod_right_ae]
      with x hsub h1 h2 h12 hLx
    rw [hsub, Pi.sub_apply, h1, h2, h12]
    have hLx_mem : MemLp (L x) 2 μ := (memLp_two_iff_integrable_sq_norm
      ((measurable_mercerKernelScaled hK hφ_meas).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hLx
    rw [← integral_sub (show Integrable (fun y ↦ L x y * g₁ y) μ from hLx_mem.integrable_mul
        (Lp.memLp g₁)) (show Integrable (fun y ↦ L x y * g₂ y) μ from hLx_mem.integrable_mul
        (Lp.memLp g₂))]
    exact integral_congr_ae (by filter_upwards [Lp.coeFn_sub g₁ g₂] with y hy; rw [hy, Pi.sub_apply,
      mul_sub])
  have hT_norm (g : Lp ℂ 2 μ) :
      ‖T_op g‖ ^ 2 ≤ (∫ p : X × X, ‖L p.1 p.2‖ ^ 2 ∂(μ.prod μ)) * ‖g‖ ^ 2 := by
    rw [← integral_norm_sq_eq_lp_norm_sq' (T_op g), integral_congr_ae (by
      filter_upwards [(hmem g).coeFn_toLp] with x hx; rw [hx])]
    exact (memLp_integral_mercerKernelScaled hK hφ_meas hφ_nn hφ_int g).2
  have hA_eq_T_bdd {h : X → ℂ} (hh_meas : Measurable h) (hh_bdd : ∃ C : ℝ, ∀ x, ‖h x‖ ≤ C)
      (hh_supp : IsBounded (Function.support h)) (hh_lp : MemLp h 2 μ) :
      mercerSandwich hK φ (hh_lp.toLp h) = T_op (hh_lp.toLp h) := by
    let g : X → ℂ := fun x ↦ (Real.sqrt (φ x) : ℂ) * h x
    have hg_meas : Measurable g :=
      (Complex.continuous_ofReal.measurable.comp hφ_meas.sqrt).mul hh_meas
    have hg_bdd : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C :=
      ⟨max hsqrt_bdd.choose 0 * max hh_bdd.choose 0, fun x ↦ by
        dsimp only [g]; rw [norm_mul, Complex.norm_real]
        exact mul_le_mul ((hsqrt_bdd.choose_spec x).trans (le_max_left _ _))
          ((hh_bdd.choose_spec x).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)⟩
    have hg_supp : IsBounded (Function.support g) := hh_supp.subset fun x hx ↦ by
      by_contra h0; exact hx (by dsimp only [g]; rw [Function.notMem_support.mp h0, mul_zero])
    have hg_lp : MemLp g 2 μ := (Lp.memLp (S (hh_lp.toLp h))).ae_eq (by
      filter_upwards [coeFn_l2BoundedRealMul hφ_meas.sqrt hsqrt_bdd (hh_lp.toLp h),
        hh_lp.coeFn_toLp] with x hx1 hx2; rw [hx1, hx2])
    have hS_eq : S (hh_lp.toLp h) = hg_lp.toLp g := by
      ext1; filter_upwards [coeFn_l2BoundedRealMul hφ_meas.sqrt hsqrt_bdd (hh_lp.toLp h),
        hh_lp.coeFn_toLp, hg_lp.coeFn_toLp] with x hx1 hx2 hx3; rw [hx1, hx2, hx3]
    ext1
    filter_upwards [coeFn_l2BoundedRealMul hφ_meas.sqrt hsqrt_bdd
        (mercerKernelOp hK (S (hh_lp.toLp h))),
      coeFn_mercerKernelOp_of_isBounded_support hK hg_meas hg_bdd hg_supp hg_lp,
      (hmem (hh_lp.toLp h)).coeFn_toLp] with x hS2 hK2 hT2
    simp only [mercerSandwich, ContinuousLinearMap.comp_apply] at hS2 ⊢
    rw [hS2, hS_eq, hK2, hT2, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hh_lp.coeFn_toLp] with y hy; rw [hy]; dsimp only [L, mercerKernelScaled,
      g]; ring
  suffices hEq : mercerSandwich hK φ f = T_op f by
    filter_upwards [(hmem f).coeFn_toLp] with x hx; rw [hEq, hx]
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    let frep : X → ℂ := (Lp.aestronglyMeasurable f).mk f
    have hfm : Measurable frep := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
    have hae : (f : X → ℂ) =ᵐ[μ] frep := (Lp.aestronglyMeasurable f).ae_eq_mk
    let trunc (n : ℕ) : X → ℂ :=
      {x : X | x ∈ closedBall x₀ (n : ℝ) ∧ ‖frep x‖ ≤ (n : ℝ)}.indicator frep
    have htr_meas (n : ℕ) : Measurable (trunc n) :=
      hfm.indicator (measurableSet_closedBall.inter (measurableSet_le hfm.norm measurable_const))
    have htr_bdd (n : ℕ) : ∃ C : ℝ, ∀ x, ‖trunc n x‖ ≤ C := ⟨(n : ℝ), fun x ↦ by
      dsimp only [trunc]; by_cases hm : x ∈ closedBall x₀ (n : ℝ) ∧ ‖frep x‖ ≤ (n : ℝ)
      · rw [indicator_of_mem hm]; exact hm.2
      · rw [indicator_of_notMem hm, norm_zero]; exact Nat.cast_nonneg n⟩
    have htr_supp (n : ℕ) : IsBounded (Function.support (trunc n)) :=
      (isBounded_closedBall (x := x₀) (r := (n : ℝ))).subset fun x hx ↦ by
        by_contra hnot
        exact hx (indicator_of_notMem (fun h : x ∈ closedBall x₀ (n : ℝ) ∧ ‖frep x‖ ≤ (n : ℝ) ↦
          hnot h.1) _)
    have htr_lp (n : ℕ) : MemLp (trunc n) 2 μ := (Lp.memLp f).mono (htr_meas n).aestronglyMeasurable
      (by filter_upwards [hae] with x hx; rw [hx]; dsimp only [trunc]
          by_cases hm : x ∈ closedBall x₀ (n : ℝ) ∧ ‖frep x‖ ≤ (n : ℝ)
          · rw [indicator_of_mem hm]
          · rw [indicator_of_notMem hm, norm_zero]; exact norm_nonneg _)
    let fn (n : ℕ) : Lp ℂ 2 μ := (htr_lp n).toLp (trunc n)
    have hfn_lim : Tendsto (fun n : ℕ ↦ ‖fn n - f‖ ^ 2) atTop (𝓝 0) := by
      have heq (n : ℕ) : ‖fn n - f‖ ^ 2 = ∫ x, ‖trunc n x - f x‖ ^ 2 ∂μ := by
        rw [← integral_norm_sq_eq_lp_norm_sq' (fn n - f)]
        exact integral_congr_ae (by
          filter_upwards [Lp.coeFn_sub (fn n) f, (htr_lp n).coeFn_toLp] with x h1 h2
          rw [h1, Pi.sub_apply, h2])
      simp_rw [heq]; rw [show (0 : ℝ) = ∫ _ : X, (0 : ℝ) ∂μ by simp]
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖ ^ 2)
        (fun n ↦ (((htr_lp n).sub (Lp.memLp f)).aestronglyMeasurable.norm).pow 2)
        (by simpa using (Lp.memLp f).integrable_norm_pow two_ne_zero) (fun n ↦ ?_) ?_
      · filter_upwards [hae] with x hx; rw [hx]; dsimp only [trunc]
        by_cases hm : x ∈ closedBall x₀ (n : ℝ) ∧ ‖frep x‖ ≤ (n : ℝ)
        · rw [indicator_of_mem hm]; simp
        · rw [indicator_of_notMem hm, zero_sub, norm_neg, Real.norm_of_nonneg (sq_nonneg _)]
      · filter_upwards [hae] with x hx; rw [hx]; refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (Nat.ceil (max (dist x x₀) ‖frep x‖))] with n hn
        have hle := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
        have hm : x ∈ closedBall x₀ (n : ℝ) ∧ ‖frep x‖ ≤ (n : ℝ) :=
          ⟨mem_closedBall.mpr ((le_max_left _ _).trans hle), (le_max_right _ _).trans hle⟩
        dsimp only [trunc]; rw [indicator_of_mem hm]; simp
    have hfn_tendsto : Tendsto fn atTop (𝓝 f) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hfn_lim).congr
        fun n ↦ Real.sqrt_sq (norm_nonneg _)
    have hA_lim : Tendsto (fun n ↦ T_op (fn n)) atTop (𝓝 (mercerSandwich hK φ f)) :=
      (((mercerSandwich hK φ).continuous.tendsto f).comp hfn_tendsto).congr fun n ↦
        hA_eq_T_bdd (htr_meas n) (htr_bdd n) (htr_supp n) (htr_lp n)
    have hT_lim : Tendsto (fun n ↦ T_op (fn n)) atTop (𝓝 (T_op f)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq : Tendsto (fun n ↦ ‖T_op (fn n) - T_op f‖ ^ 2) atTop (𝓝 0) :=
        squeeze_zero (g := fun n ↦ (∫ p : X × X, ‖L p.1 p.2‖ ^ 2 ∂(μ.prod μ)) * ‖fn n - f‖ ^ 2)
          (fun _ ↦ sq_nonneg _) (fun n ↦ by rw [hT_sub]; exact hT_norm (fn n - f))
          (by simpa using hfn_lim.const_mul (∫ p : X × X, ‖L p.1 p.2‖ ^ 2 ∂(μ.prod μ)))
      simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hsq).congr
        fun n ↦ Real.sqrt_sq (norm_nonneg _)
    exact tendsto_nhds_unique hA_lim hT_lim
  · ext1; exact Eventually.of_forall fun x ↦ (hX ⟨x⟩).elim

end MercerSandwichHS

/-- The sandwiched Mercer operator `√φ · mercerKernelOp hK · √φ` is Hilbert–Schmidt on
`Lp ℂ 2 μ`. -/
theorem isHilbertSchmidt_mercerSandwich
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K)
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_bdd : ∃ C : ℝ, ∀ x, φ x ≤ C)
    (hφ_int : Integrable (fun x ↦ φ x * (K x x).re) μ) :
    (l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x)) ∘L mercerKernelOp hK ∘L
      l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x))).IsHilbertSchmidt := by
  let A := mercerSandwich hK φ
  let L := mercerKernelScaled K φ
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top A b,
    ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have hL_meas := measurable_mercerKernelScaled hK hφ_meas
  have hL_int := integrable_mercerKernelScaled_norm_sq hK hφ_meas hφ_nn hφ_int
  have hbound : ∑' j : ι, ‖A (b j)‖ₑ ^ 2 ≤
      ENNReal.ofReal (∫ p : X × X, ‖L p.1 p.2‖ ^ 2 ∂(μ.prod μ)) := by
    rw [tsum_eq_iSup_sum]; refine iSup_le fun F ↦ ?_
    have hterm (j : ι) : ‖A (b j)‖ₑ ^ 2 = ENNReal.ofReal (‖A (b j)‖ ^ 2) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hint_j (j : ι) : Integrable (fun x ↦ ‖∫ y, L x y * b j y ∂μ‖ ^ 2) μ := by
      have hm := (memLp_integral_mercerKernelScaled hK hφ_meas hφ_nn hφ_int (b j)).1
      simpa using hm.integrable_norm_pow two_ne_zero
    have hsum_eq : ∑ j ∈ F, ‖A (b j)‖ ^ 2 = ∫ x, ∑ j ∈ F, ‖∫ y, L x y * b j y ∂μ‖ ^ 2 ∂μ := by
      rw [integral_finsetSum F (fun j _ ↦ hint_j j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← integral_norm_sq_eq_lp_norm_sq' (A (b j))]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_mercerSandwich hK hφ_meas hφ_nn hφ_bdd hφ_int (b j)] with x hx
      rw [hx]
    rw [hsum_eq, integral_prod _ hL_int]
    refine integral_mono_ae (integrable_finsetSum F fun j _ ↦ hint_j j)
      hL_int.integral_prod_left ?_
    filter_upwards [hL_int.prod_right_ae] with x hx
    have hLx_meas : Measurable (fun y ↦ starRingEnd ℂ (L x y)) :=
      Complex.conjCLE.continuous.measurable.comp
        (hL_meas.comp (measurable_const.prodMk measurable_id))
    have hLx_mem : MemLp (fun y ↦ starRingEnd ℂ (L x y)) 2 μ :=
      (memLp_two_iff_integrable_sq_norm hLx_meas.aestronglyMeasurable).mpr
        (by simpa only [RCLike.norm_conj] using hx)
    let gx : Lp ℂ 2 μ := hLx_mem.toLp (fun y ↦ starRingEnd ℂ (L x y))
    have hgx_norm : ‖gx‖ ^ 2 = ∫ y, ‖L x y‖ ^ 2 ∂μ := by
      rw [← integral_norm_sq_eq_lp_norm_sq' gx]
      exact integral_congr_ae (by
        filter_upwards [hLx_mem.coeFn_toLp] with y hy; rw [hy, RCLike.norm_conj])
    have hinner (j : ι) : ‖∫ y, L x y * b j y ∂μ‖ = ‖⟪b j, gx⟫_ℂ‖ := by
      have hin : ⟪gx, b j⟫_ℂ = ∫ y, L x y * b j y ∂μ := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hLx_mem.coeFn_toLp] with y hy
        rw [hy, RCLike.inner_apply, mul_comm, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [← hin, ← inner_conj_symm, RCLike.norm_conj]
    calc ∑ j ∈ F, ‖∫ y, L x y * b j y ∂μ‖ ^ 2
        = ∑ j ∈ F, ‖⟪b j, gx⟫_ℂ‖ ^ 2 := by simp_rw [hinner]
      _ ≤ ‖gx‖ ^ 2 := Orthonormal.sum_inner_products_le gx b.orthonormal
      _ = ∫ y, ‖L x y‖ ^ 2 ∂μ := hgx_norm
  exact (hbound.trans_lt ENNReal.ofReal_lt_top).ne

/-- The sandwiched Mercer operator `√φ · mercerKernelOp hK · √φ` is compact on `Lp ℂ 2 μ`. -/
theorem isCompactOperator_mercerSandwich
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K)
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_bdd : ∃ C : ℝ, ∀ x, φ x ≤ C)
    (hφ_int : Integrable (fun x ↦ φ x * (K x x).re) μ) :
    IsCompactOperator (l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x)) ∘L mercerKernelOp hK ∘L
      l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x))) := by
  let A := mercerSandwich hK φ
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  have hHS := isHilbertSchmidt_mercerSandwich μ hK hφ_meas hφ_nn hφ_bdd hφ_int
  have h0 : Tendsto (fun n ↦ (A.singularValue n : ℝ) ^ 2) atTop (𝓝 0) :=
    ((ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable_singularValue_sq A b).mp
      (hHS.hilbertSchmidtEnergy_ne_top b)).tendsto_atTop_zero
  have h1 : Tendsto (fun n ↦ (A.singularValue n : ℝ)) atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp h0).congr
      fun n ↦ Real.sqrt_sq (NNReal.coe_nonneg _)
  exact ContinuousLinearMap.isCompactOperator_of_tendsto_singularValue
    (NNReal.tendsto_coe.mp (by simpa using h1))

/-! ### 3. Mercer trace-class theorem and spectral eigenexpansion -/

section MercerTraceAndExpansion

variable {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}

private lemma tendsto_ballAvg_integral_of_continuousOn
    {Y : Type u} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {ρ : Measure Y} [IsLocallyFiniteMeasure ρ] {f : Y → ℂ}
    (hf_meas : Measurable f) (hf_cont : ContinuousOn f ρ.support)
    {y₀ : Y} (hy₀ : y₀ ∈ ρ.support) :
    Tendsto (fun n : ℕ ↦ ((ρ.real (ball y₀ (1 / ((n : ℝ) + 1))))⁻¹ : ℂ) *
        ∫ y in ball y₀ (1 / ((n : ℝ) + 1)), f y ∂ρ) atTop (𝓝 (f y₀)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := (Metric.tendsto_nhdsWithin_nhds.mp (hf_cont y₀ hy₀))
    (ε / 2) (half_pos hε)
  refine ⟨Nat.ceil (δ⁻¹), fun n hn ↦ ?_⟩
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt : r < δ := by
    dsimp [r]; rw [div_lt_iff₀ (by positivity)]
    have h2 := (inv_le_iff_one_le_mul₀' hδ).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
    nlinarith
  have hρB : ρ (ball y₀ r) < ∞ := isBounded_ball.measure_lt_top
  have hpos : 0 < ρ.real (ball y₀ r) := ENNReal.toReal_pos (pos_iff_ne_zero.mpr fun h0 ↦
    Measure.subset_compl_support_of_isOpen isOpen_ball h0 (mem_ball_self hr_pos) hy₀).ne' hρB.ne
  have h_ae_close : ∀ᵐ y ∂(ρ.restrict (ball y₀ r)), ‖f y - f y₀‖ ≤ ε / 2 := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (ae_mem_support' ρ)]
      with y hyB hyS
    exact (dist_eq_norm (f y) (f y₀) ▸ hclose hyS ((mem_ball.mp hyB).trans hr_lt)).le
  have hsub_int : IntegrableOn (fun y ↦ f y - f y₀) (ball y₀ r) ρ :=
    Integrable.mono' (integrableOn_const hρB.ne (C := ε / 2))
      (hf_meas.sub measurable_const).aestronglyMeasurable h_ae_close
  have hf_int : IntegrableOn f (ball y₀ r) ρ :=
    (hsub_int.add (integrableOn_const hρB.ne)).congr_fun
      (fun _ _ ↦ sub_add_cancel _ _) measurableSet_ball
  have hdiff : ((ρ.real (ball y₀ r))⁻¹ : ℂ) * (∫ y in ball y₀ r, f y ∂ρ) - f y₀ =
      ((ρ.real (ball y₀ r))⁻¹ : ℂ) * ∫ y in ball y₀ r, (f y - f y₀) ∂ρ := by
    rw [integral_sub hf_int (integrableOn_const hρB.ne), setIntegral_const, Complex.real_smul,
      mul_sub, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'), one_mul]
  rw [dist_eq_norm, hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have hbound : ‖∫ y in ball y₀ r, (f y - f y₀) ∂ρ‖ ≤ (ε / 2) * ρ.real (ball y₀ r) :=
    (norm_integral_le_integral_norm _).trans ((integral_mono_ae hsub_int.norm
      (integrableOn_const hρB.ne) h_ae_close).trans (by rw [setIntegral_const, smul_eq_mul,
        mul_comm]))
  have hle : (ρ.real (ball y₀ r))⁻¹ * ‖∫ y in ball y₀ r, (f y - f y₀) ∂ρ‖ ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hpos.le)).trans
      (by field_simp [hpos.ne']; exact le_rfl)
  linarith [half_lt_self hε]

private def psiRep (μ : Measure X) (K : X → X → ℂ) (φ : X → ℝ) (c : ℝ)
    (f : Lp ℂ 2 μ) (x : X) : ℂ :=
  (c⁻¹ : ℂ) * ∫ y, K x y * (Real.sqrt (φ y) : ℂ) * ((Lp.aestronglyMeasurable f).mk f y) ∂μ

omit [BorelSpace X] in
private lemma measurable_psiRep (hK : IsMercerContractionKernel μ K)
    {φ : X → ℝ} (hφ_meas : Measurable φ) (c : ℝ) (f : Lp ℂ 2 μ) :
    Measurable (psiRep μ K φ c f) := by
  have hm : Measurable (fun p : X × X ↦
      K p.1 p.2 * (Real.sqrt (φ p.2) : ℂ) * ((Lp.aestronglyMeasurable f).mk f p.2)) :=
    ((isMercerContractionKernel_iff.mp hK).1.mul
      (Complex.continuous_ofReal.measurable.comp (hφ_meas.sqrt.comp measurable_snd))).mul
      ((Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable.comp measurable_snd)
  exact measurable_const.mul (hm.stronglyMeasurable.integral_prod_right').measurable

private lemma memLp_sqrt_phi_mul_re_diag (hK : IsMercerContractionKernel μ K)
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_int : Integrable (fun x ↦ φ x * (K x x).re) μ) :
    MemLp (fun y ↦ Real.sqrt (φ y * (K y y).re)) 2 μ := by
  have hm : Measurable (fun y ↦ Real.sqrt (φ y * (K y y).re)) :=
    (hφ_meas.mul (Complex.continuous_re.measurable.comp
      ((isMercerContractionKernel_iff.mp hK).1.comp (measurable_id.prodMk measurable_id)))).sqrt
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr (hφ_int.congr ?_)
  filter_upwards [ae_mem_support' μ] with y hy
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (mul_nonneg (hφ_nn y) (hK.re_diag_nonneg hy))]

private lemma continuousOn_psiRep (hK : IsMercerContractionKernel μ K)
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_int : Integrable (fun x ↦ φ x * (K x x).re) μ) (c : ℝ) (f : Lp ℂ 2 μ) :
    ContinuousOn (psiRep μ K φ c f) μ.support := by
  intro x₀ hx₀
  let B : Set X := closedBall x₀ 1 ∩ μ.support
  have hB_comp : IsCompact B := (isCompact_closedBall x₀ 1).inter_right Measure.isClosed_support
  have hK_cont := (isMercerContractionKernel_iff.mp hK).2.1
  have hdiag_cont : ContinuousOn (fun x ↦ (K x x).re) B :=
    Complex.continuous_re.comp_continuousOn (hK_cont.comp
      (continuous_id.prodMk continuous_id).continuousOn fun x hx ↦ ⟨hx.2, hx.2⟩)
  obtain ⟨M₀, hM₀⟩ := hB_comp.exists_bound_of_continuousOn hdiag_cont
  let M : ℝ := max M₀ 0
  have hdiag_le (x : X) (hx : x ∈ B) : (K x x).re ≤ M :=
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM₀ x hx).trans (le_max_left _ _))
  let frep : X → ℂ := (Lp.aestronglyMeasurable f).mk f
  have hfm : Measurable frep := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hbound_int : Integrable
      (fun y ↦ Real.sqrt M * (Real.sqrt (φ y * (K y y).re) * ‖frep y‖)) μ :=
    ((memLp_sqrt_phi_mul_re_diag hK hφ_meas hφ_nn hφ_int).integrable_mul
      ((Lp.memLp f).norm.ae_eq ((Lp.aestronglyMeasurable f).ae_eq_mk.mono fun _ h ↦
        congrArg norm h))).const_mul _
  have hcontB : ContinuousOn (fun x ↦ ∫ y, K x y * (Real.sqrt (φ y) : ℂ) * frep y ∂μ) B := by
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun y ↦ Real.sqrt M * (Real.sqrt (φ y * (K y y).re) * ‖frep y‖))
      (fun x _ ↦ (((isMercerContractionKernel_iff.mp hK).1.comp
        (measurable_const.prodMk measurable_id)).mul
        (Complex.continuous_ofReal.measurable.comp hφ_meas.sqrt)).mul hfm |>.aestronglyMeasurable)
      (fun x hx ↦ ?_) hbound_int ?_
    · filter_upwards [ae_mem_support' μ] with y hy
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hcs : ‖K x y‖ ≤ Real.sqrt M * Real.sqrt (K y y).re := by
        have hsq : ‖K x y‖ ^ 2 ≤ M * (K y y).re :=
          (hK.norm_sq_le_re_diag_mul hx.2 hy).trans
            (mul_le_mul_of_nonneg_right (hdiag_le x hx) (hK.re_diag_nonneg hy))
        calc ‖K x y‖ = Real.sqrt (‖K x y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (M * (K y y).re) := Real.sqrt_le_sqrt hsq
          _ = Real.sqrt M * Real.sqrt (K y y).re := Real.sqrt_mul (le_max_right _ _) _
      have hrt : Real.sqrt (K y y).re * Real.sqrt (φ y) = Real.sqrt (φ y * (K y y).re) := by
        rw [mul_comm, ← Real.sqrt_mul (hφ_nn y)]
      calc ‖K x y‖ * Real.sqrt (φ y) * ‖frep y‖
          ≤ (Real.sqrt M * Real.sqrt (K y y).re) * Real.sqrt (φ y) * ‖frep y‖ := by gcongr
        _ = Real.sqrt M * (Real.sqrt (φ y * (K y y).re) * ‖frep y‖) := by rw [← hrt]; ring
    · filter_upwards [ae_mem_support' μ] with y hy
      exact ((hK_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun (x : X) (hx : x ∈ B) ↦ ⟨hx.2, hy⟩).mul continuousOn_const).mul continuousOn_const
  have hnhds : B ∈ 𝓝[μ.support] x₀ := Filter.mem_of_superset
    (inter_mem_nhdsWithin μ.support (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)))
    fun (x : X) (hx : x ∈ μ.support ∩ ball x₀ 1) ↦ ⟨ball_subset_closedBall hx.2, hx.1⟩
  exact ((continuousOn_const.mul hcontB) x₀
    ⟨mem_closedBall_self zero_le_one, hx₀⟩).mono_of_mem_nhdsWithin hnhds

private lemma ae_eq_sqrt_mul_psiRep (hK : IsMercerContractionKernel μ K)
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_bdd : ∃ C : ℝ, ∀ x, φ x ≤ C)
    (hφ_int : Integrable (fun x ↦ φ x * (K x x).re) μ)
    {c : ℝ} (hc : 0 < c) {f : Lp ℂ 2 μ} (hAf : mercerSandwich hK φ f = (c : ℂ) • f) :
    (fun x ↦ (Real.sqrt (φ x) : ℂ) * psiRep μ K φ c f x) =ᵐ[μ] (f : X → ℂ) := by
  have h1 := coeFn_mercerSandwich hK hφ_meas hφ_nn hφ_bdd hφ_int f
  rw [hAf] at h1
  filter_upwards [h1, Lp.coeFn_smul (c : ℂ) f] with x hx1 hx2
  rw [hx2, Pi.smul_apply, smul_eq_mul] at hx1
  have hint_eq : ∫ y, mercerKernelScaled K φ x y * f y ∂μ =
      (Real.sqrt (φ x) : ℂ) * ∫ y, K x y * (Real.sqrt (φ y) : ℂ) *
        ((Lp.aestronglyMeasurable f).mk f y) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.aestronglyMeasurable f).ae_eq_mk] with y hy
    rw [hy]; dsimp only [mercerKernelScaled]; ring
  rw [hint_eq] at hx1
  dsimp only [psiRep]
  have hne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [mul_left_comm, ← hx1, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

omit [ProperSpace X] in
private lemma isLocallyFiniteMeasure_withDensity_of_bdd
    {φ : X → ℝ} (hφ_bdd : ∃ C : ℝ, ∀ x, φ x ≤ C) :
    IsLocallyFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (φ x)) := by
  obtain ⟨C, hC⟩ := hφ_bdd
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, hxU, hU_open, hμU⟩ := μ.exists_isOpen_measure_lt_top x
  refine ⟨U, hU_open.mem_nhds hxU, ?_⟩
  rw [withDensity_apply _ hU_open.measurableSet]
  have hle : ∫⁻ y in U, ENNReal.ofReal (φ y) ∂μ ≤
      ∫⁻ _ in U, ENNReal.ofReal (max C 0) ∂μ :=
    lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ((hC y).trans (le_max_left _ _))
  rw [setLIntegral_const] at hle
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμU)

omit [IsLocallyFiniteMeasure μ] in
private lemma support_withDensity_subset (φ : X → ℝ) :
    (μ.withDensity fun x ↦ ENNReal.ofReal (φ x)).support ⊆ μ.support := by
  have hopen : IsOpen μ.supportᶜ := Measure.isClosed_support.isOpen_compl
  have hzero : (μ.withDensity fun x ↦ ENNReal.ofReal (φ x)) μ.supportᶜ = 0 := by
    rw [withDensity_apply _ hopen.measurableSet,
      setLIntegral_measure_zero μ.supportᶜ _ μ.measure_compl_support]
  intro x hx; by_contra hnot
  exact Measure.subset_compl_support_of_isOpen hopen hzero hnot hx

omit [IsLocallyFiniteMeasure μ] in
private lemma ae_eq_zero_of_notMem_support_withDensity
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x) :
    ∀ᵐ x ∂μ, x ∉ (μ.withDensity fun y ↦ ENNReal.ofReal (φ y)).support → φ x = 0 := by
  let ν := μ.withDensity fun y ↦ ENNReal.ofReal (φ y)
  have hzero : ∫⁻ x in ν.supportᶜ, ENNReal.ofReal (φ x) ∂μ = 0 := by
    rw [← withDensity_apply _ Measure.isClosed_support.isOpen_compl.measurableSet]
    exact ν.measure_compl_support
  have hae := (ae_restrict_iff' Measure.isClosed_support.isOpen_compl.measurableSet).mp
    ((lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hφ_meas)).mp hzero)
  filter_upwards [hae] with x hx hnot
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp (hx hnot)) (hφ_nn x)

omit [BorelSpace X] in
private lemma mem_support_prod_self {ρ : Measure X} [IsLocallyFiniteMeasure ρ]
    {x : X} (hx : x ∈ ρ.support) : (x, x) ∈ (ρ.prod ρ).support := by
  by_contra hnot
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Measure.isClosed_support.isOpen_compl (x, x) hnot
  have hsub : ball x r ×ˢ ball x r ⊆ (ρ.prod ρ).supportᶜ := fun p hp ↦ hball (by
    rw [mem_ball, Prod.dist_eq]; exact max_lt (mem_ball.mp hp.1) (mem_ball.mp hp.2))
  have hprod0 := measure_mono_null hsub (ρ.prod ρ).measure_compl_support
  rw [Measure.prod_prod] at hprod0
  have hρ0 : ρ (ball x r) = 0 := by rcases mul_eq_zero.mp hprod0 with h | h <;> exact h
  exact Measure.subset_compl_support_of_isOpen isOpen_ball hρ0 (mem_ball_self hr) hx

private lemma support_prod_subset {ρ : Measure X} [IsLocallyFiniteMeasure ρ] :
    (ρ.prod ρ).support ⊆ ρ.support ×ˢ ρ.support := by
  have hopen : IsOpen (ρ.support ×ˢ ρ.support)ᶜ :=
    (Measure.isClosed_support.prod Measure.isClosed_support).isOpen_compl
  have hzero : (ρ.prod ρ) (ρ.support ×ˢ ρ.support)ᶜ = 0 := by
    have hpm : MeasurableSet {p : X × X | p.1 ∈ ρ.support ∧ p.2 ∈ ρ.support} :=
      (Measure.isClosed_support.measurableSet.preimage measurable_fst).inter
        (Measure.isClosed_support.measurableSet.preimage measurable_snd)
    change (ρ.prod ρ) {p : X × X | ¬(p.1 ∈ ρ.support ∧ p.2 ∈ ρ.support)} = 0
    rw [← ae_iff, Measure.ae_prod_iff_ae_ae hpm]
    filter_upwards [ae_mem_support' ρ] with u hu
    filter_upwards [ae_mem_support' ρ] with v hv using ⟨hu, hv⟩
  intro p hp; by_contra hnot
  exact Measure.subset_compl_support_of_isOpen hopen hzero hnot hp

omit [MetricSpace X] [ProperSpace X] [BorelSpace X] [IsLocallyFiniteMeasure μ] in
private lemma integral_withDensity_ofReal_eq {φ : X → ℝ} (hφ_meas : Measurable φ)
    (hφ_nn : ∀ x, 0 ≤ φ x) (f : X → ℂ) :
    ∫ x, f x ∂(μ.withDensity fun z ↦ ENNReal.ofReal (φ z)) = ∫ x, (φ x : ℂ) * f x ∂μ := by
  let φ_nn : X → ℝ≥0 := fun z ↦ ⟨φ z, hφ_nn z⟩
  have hfun : (fun z ↦ ENNReal.ofReal (φ z)) = fun z ↦ (φ_nn z : ℝ≥0∞) := by
    funext z; exact ENNReal.ofReal_eq_coe_nnreal (hφ_nn z)
  rw [hfun, integral_withDensity_eq_integral_smul hφ_meas.subtype_mk]; rfl

private lemma sum_lam_mul_norm_sq_inner_le
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type u} {e : ι → H} {lam : ι → ℝ} {A : H →L[ℂ] H}
    (hlam_pos : ∀ i, 0 < lam i)
    (hsum : HasSum (fun i ↦ (lam i : ℂ) • InnerProductSpace.rankOne ℂ (e i) (e i)) A)
    (F : Finset ι) (g : H) :
    ∑ i ∈ F, lam i * ‖⟪e i, g⟫_ℂ‖ ^ 2 ≤ (⟪g, A g⟫_ℂ).re := by
  have h3 := ((hsum.map (ContinuousLinearMap.apply ℂ H g)
    (ContinuousLinearMap.apply ℂ H g).continuous).map (innerSL ℂ g)
    (innerSL ℂ g).continuous).map Complex.reCLM Complex.reCLM.continuous
  have h3' : HasSum (fun i ↦ lam i * ‖⟪e i, g⟫_ℂ‖ ^ 2) (⟪g, A g⟫_ℂ).re := by
    refine h3.congr_fun fun i ↦ ?_
    simp only [Function.comp_apply, Complex.reCLM_apply, innerSL_apply_apply,
      ContinuousLinearMap.apply_apply, smul_apply, InnerProductSpace.rankOne_apply,
      inner_smul_right]
    have heq : (lam i : ℂ) * (⟪e i, g⟫_ℂ * ⟪g, e i⟫_ℂ) =
        ((lam i * ‖⟪e i, g⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm ⟪e i, g⟫_ℂ, ← inner_conj_symm (e i) g, RCLike.mul_conj, RCLike.norm_conj]
      simp only [Complex.coe_algebraMap, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [heq, Complex.ofReal_re]
  rw [← h3'.tsum_eq]
  exact h3'.summable.sum_le_tsum F fun i _ ↦ mul_nonneg (hlam_pos i).le (sq_nonneg _)

private lemma memLp_sqrt_mul_ballInd {φ : X → ℝ} (hφ_meas : Measurable φ)
    (hφ_bdd : ∃ C : ℝ, ∀ x, φ x ≤ C) (x : X) (r : ℝ) (c : ℂ) :
    MemLp (fun z ↦ (Real.sqrt (φ z) : ℂ) * (ball x r).indicator (fun _ ↦ c) z) 2 μ := by
  have hm : Measurable (fun z ↦ (Real.sqrt (φ z) : ℂ) * (ball x r).indicator (fun _ ↦ c) z) :=
    (Complex.continuous_ofReal.measurable.comp hφ_meas.sqrt).mul
      (measurable_const.indicator measurableSet_ball)
  obtain ⟨C, hC⟩ := hφ_bdd
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr ?_
  refine ((integrableOn_const (isBounded_ball (x := x) (r := r)).measure_lt_top.ne
    (C := (Real.sqrt (max C 0) * ‖c‖) ^ 2)).integrable_indicator measurableSet_ball).mono'
    (hm.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hz : z ∈ ball x r
  · rw [indicator_of_mem hz, indicator_of_mem hz, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt ((hC z).trans (le_max_left _ _))) (norm_nonneg _)) 2
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero, norm_zero, zero_pow two_ne_zero]

private lemma inner_eigen_ballAvg_eq (hK : IsMercerContractionKernel μ K)
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_bdd : ∃ C : ℝ, ∀ x, φ x ≤ C)
    (hφ_int : Integrable (fun x ↦ φ x * (K x x).re) μ)
    {c : ℝ} (hc : 0 < c) {f : Lp ℂ 2 μ} (hAf : mercerSandwich hK φ f = (c : ℂ) • f)
    (x : X) (r : ℝ) (a : ℂ) :
    ⟪f, (memLp_sqrt_mul_ballInd (μ := μ) hφ_meas hφ_bdd x r a).toLp
      (fun z ↦ (Real.sqrt (φ z) : ℂ) * (ball x r).indicator (fun _ ↦ a) z)⟫_ℂ =
      a * ∫ u in ball x r, starRingEnd ℂ (psiRep μ K φ c f u)
        ∂(μ.withDensity fun z ↦ ENNReal.ofReal (φ z)) := by
  let hg := memLp_sqrt_mul_ballInd (μ := μ) hφ_meas hφ_bdd x r a
  rw [L2.inner_def]
  have h1 : ∫ u, ⟪f u, (hg.toLp _ : X → ℂ) u⟫_ℂ ∂μ =
      ∫ u, (φ u : ℂ) * (starRingEnd ℂ (psiRep μ K φ c f u) *
        (ball x r).indicator (fun _ ↦ a) u) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_sqrt_mul_psiRep hK hφ_meas hφ_nn hφ_bdd hφ_int hc hAf,
      hg.coeFn_toLp] with u hu1 hu2
    rw [← hu1, hu2, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    have hsq : (Real.sqrt (φ u) : ℂ) * (Real.sqrt (φ u) : ℂ) = (φ u : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hφ_nn u)]
    rw [← hsq]; ring
  rw [h1, ← integral_withDensity_ofReal_eq hφ_meas hφ_nn]
  have h2 : (fun u ↦ starRingEnd ℂ (psiRep μ K φ c f u) * (ball x r).indicator (fun _ ↦ a) u) =
      (ball x r).indicator (fun u ↦ a * starRingEnd ℂ (psiRep μ K φ c f u)) := by
    funext u; by_cases hu : u ∈ ball x r <;> simp [hu, mul_comm]
  rw [h2, integral_indicator measurableSet_ball, integral_const_mul]

private lemma inner_mercerSandwich_ballAvg_eq (hK : IsMercerContractionKernel μ K)
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_bdd : ∃ C : ℝ, ∀ x, φ x ≤ C)
    (hφ_int : Integrable (fun x ↦ φ x * (K x x).re) μ) (x : X) (r a : ℝ) :
    let ν := μ.withDensity fun z ↦ ENNReal.ofReal (φ z)
    let g := (memLp_sqrt_mul_ballInd (μ := μ) hφ_meas hφ_bdd x r (a : ℂ)).toLp
      (fun z ↦ (Real.sqrt (φ z) : ℂ) * (ball x r).indicator (fun _ ↦ (a : ℂ)) z)
    ⟪g, mercerSandwich hK φ g⟫_ℂ =
      ((a * a : ℝ) : ℂ) * ∫ p in ball (x, x) r, Function.uncurry K p ∂(ν.prod ν) := by
  intro ν g
  have : IsLocallyFiniteMeasure ν := isLocallyFiniteMeasure_withDensity_of_bdd hφ_bdd
  let hg := memLp_sqrt_mul_ballInd (μ := μ) hφ_meas hφ_bdd x r (a : ℂ)
  let h_fn : X → ℂ := (ball x r).indicator fun _ ↦ (a : ℂ)
  have hsq (z : X) : (Real.sqrt (φ z) : ℂ) * (Real.sqrt (φ z) : ℂ) = (φ z : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hφ_nn z)]
  rw [L2.inner_def]
  have hstep1 : ∫ u, ⟪g u, (mercerSandwich hK φ g : X → ℂ) u⟫_ℂ ∂μ =
      ∫ u, (φ u : ℂ) * (starRingEnd ℂ (h_fn u) *
        ∫ v, (φ v : ℂ) * (K u v * h_fn v) ∂μ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp,
      coeFn_mercerSandwich hK hφ_meas hφ_nn hφ_bdd hφ_int g] with u hu1 hu2
    rw [hu1, hu2, RCLike.inner_apply, mul_comm, map_mul, Complex.conj_ofReal]
    have hinner : ∫ v, mercerKernelScaled K φ u v * g v ∂μ =
        (Real.sqrt (φ u) : ℂ) * ∫ v, (φ v : ℂ) * (K u v * h_fn v) ∂μ := by
      rw [← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with v hv
      rw [hv]; dsimp only [mercerKernelScaled, h_fn]; rw [← hsq v]; ring
    rw [hinner]; dsimp only [h_fn]; rw [← hsq u]; ring
  rw [hstep1, ← integral_withDensity_ofReal_eq hφ_meas hφ_nn]
  simp_rw [← integral_withDensity_ofReal_eq hφ_meas hφ_nn, ← integral_const_mul]
  have hball_prod : ball (x, x) r = ball x r ×ˢ ball x r := by
    ext p; simp only [mem_ball, mem_prod, Prod.dist_eq, max_lt_iff]
  have hprod_int : Integrable (fun p : X × X ↦
      starRingEnd ℂ (h_fn p.1) * (K p.1 p.2 * h_fn p.2)) (ν.prod ν) := by
    have hm : Measurable (fun p : X × X ↦
        starRingEnd ℂ (h_fn p.1) * (K p.1 p.2 * h_fn p.2)) :=
      ((Complex.conjCLE.continuous.measurable.comp
        (measurable_const.indicator measurableSet_ball)).comp measurable_fst).mul
        ((isMercerContractionKernel_iff.mp hK).1.mul
          ((measurable_const.indicator measurableSet_ball).comp measurable_snd))
    have hB_comp : IsCompact (closedBall x r ∩ μ.support) :=
      (isCompact_closedBall x r).inter_right Measure.isClosed_support
    obtain ⟨MK, hMK⟩ := (hB_comp.prod hB_comp).exists_bound_of_continuousOn
      ((isMercerContractionKernel_iff.mp hK).2.1.mono fun p hp ↦ ⟨hp.1.2, hp.2.2⟩)
    refine ((integrableOn_const (isBounded_ball (x := (x, x)) (r := r)).measure_lt_top.ne
      (C := ‖(a : ℂ)‖ * (max MK 0 * ‖(a : ℂ)‖))).integrable_indicator measurableSet_ball).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_mem_support' (ν.prod ν)] with p hp
    have hpS : p ∈ μ.support ×ˢ μ.support :=
      ⟨support_withDensity_subset φ (support_prod_subset hp).1,
       support_withDensity_subset φ (support_prod_subset hp).2⟩
    by_cases hpB : p ∈ ball (x, x) r
    · rw [indicator_of_mem hpB]; rw [hball_prod] at hpB; dsimp only [h_fn]
      rw [indicator_of_mem hpB.1, indicator_of_mem hpB.2, norm_mul, norm_mul, RCLike.norm_conj]
      have hK_le : ‖K p.1 p.2‖ ≤ max MK 0 :=
        (hMK p ⟨⟨ball_subset_closedBall hpB.1, hpS.1⟩,
          ⟨ball_subset_closedBall hpB.2, hpS.2⟩⟩).trans (le_max_left _ _)
      gcongr
    · rw [indicator_of_notMem hpB]; rw [hball_prod] at hpB; dsimp only [h_fn]
      by_cases h1 : p.1 ∈ ball x r
      · rw [indicator_of_notMem (fun h2 ↦ hpB ⟨h1, h2⟩), mul_zero, mul_zero, norm_zero]
      · rw [indicator_of_notMem h1, map_zero, zero_mul, norm_zero]
  rw [← integral_prod _ hprod_int]
  have hfun : (fun p : X × X ↦ starRingEnd ℂ (h_fn p.1) * (K p.1 p.2 * h_fn p.2)) =
      (ball (x, x) r).indicator (fun p ↦ ((a * a : ℝ) : ℂ) * Function.uncurry K p) := by
    funext p; by_cases hp : p ∈ ball (x, x) r
    · rw [indicator_of_mem hp]; have hp' := hball_prod ▸ hp; dsimp only [h_fn, Function.uncurry]
      rw [indicator_of_mem hp'.1, indicator_of_mem hp'.2, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    · rw [indicator_of_notMem hp]; have hp' : p ∉ ball x r ×ˢ ball x r :=
      fun h ↦ hp (hball_prod ▸ h)
      dsimp only [h_fn]
      by_cases h1 : p.1 ∈ ball x r
      · rw [indicator_of_notMem (fun h2 ↦ hp' ⟨h1, h2⟩), mul_zero, mul_zero]
      · rw [indicator_of_notMem h1, map_zero, zero_mul]
  rw [hfun, integral_indicator measurableSet_ball, integral_const_mul]

private lemma sum_lam_mul_norm_sq_psiRep_le (hK : IsMercerContractionKernel μ K)
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_bdd : ∃ C : ℝ, ∀ x, φ x ≤ C)
    (hφ_int : Integrable (fun x ↦ φ x * (K x x).re) μ)
    {ι : Type u} {e : ι → Lp ℂ 2 μ} {lam : ι → ℝ} (hlam_pos : ∀ i, 0 < lam i)
    (hAe : ∀ i, mercerSandwich hK φ (e i) = (lam i : ℂ) • e i)
    (hsum : HasSum (fun i ↦ (lam i : ℂ) • InnerProductSpace.rankOne ℂ (e i) (e i))
      (mercerSandwich hK φ))
    (F : Finset ι) {x : X}
    (hx : x ∈ (μ.withDensity fun z ↦ ENNReal.ofReal (φ z)).support) :
    ∑ i ∈ F, lam i * ‖psiRep μ K φ (lam i) (e i) x‖ ^ 2 ≤ (K x x).re := by
  let ν : Measure X := μ.withDensity fun z ↦ ENNReal.ofReal (φ z)
  have : IsLocallyFiniteMeasure ν := isLocallyFiniteMeasure_withDensity_of_bdd hφ_bdd
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let a (n : ℕ) : ℝ := (ν.real (ball x (r n)))⁻¹
  let g (n : ℕ) : Lp ℂ 2 μ :=
    (memLp_sqrt_mul_ballInd (μ := μ) hφ_meas hφ_bdd x (r n) (a n : ℂ)).toLp
      (fun z ↦ (Real.sqrt (φ z) : ℂ) * (ball x (r n)).indicator (fun _ ↦ (a n : ℂ)) z)
  have hterm_lim (i : ι) : Tendsto (fun n : ℕ ↦ lam i * ‖⟪e i, g n⟫_ℂ‖ ^ 2) atTop
      (𝓝 (lam i * ‖psiRep μ K φ (lam i) (e i) x‖ ^ 2)) := by
    have hpsi_t : Tendsto (fun n : ℕ ↦ ⟪e i, g n⟫_ℂ) atTop
        (𝓝 (starRingEnd ℂ (psiRep μ K φ (lam i) (e i) x))) := by
      have heq (n : ℕ) : ⟪e i, g n⟫_ℂ = ((ν.real (ball x (r n)))⁻¹ : ℂ) *
          ∫ u in ball x (r n), starRingEnd ℂ (psiRep μ K φ (lam i) (e i) u) ∂ν := by
        rw [inner_eigen_ballAvg_eq hK hφ_meas hφ_nn hφ_bdd hφ_int (hlam_pos i) (hAe i) x (r n)
          (a n)]; dsimp only [a]; rw [Complex.ofReal_inv]
      simp_rw [heq]
      exact tendsto_ballAvg_integral_of_continuousOn
        (Complex.conjCLE.continuous.measurable.comp (measurable_psiRep hK hφ_meas (lam i) (e i)))
        (Complex.conjCLE.continuous.comp_continuousOn
          ((continuousOn_psiRep hK hφ_meas hφ_nn hφ_int (lam i) (e i)).mono
            (support_withDensity_subset φ))) hx
    simpa only [RCLike.norm_conj] using ((hpsi_t.norm).pow 2).const_mul (lam i)
  have hlim_lhs : Tendsto (fun n : ℕ ↦ ∑ i ∈ F, lam i * ‖⟪e i, g n⟫_ℂ‖ ^ 2) atTop
      (𝓝 (∑ i ∈ F, lam i * ‖psiRep μ K φ (lam i) (e i) x‖ ^ 2)) := by
    classical
    induction F using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hterm_lim i).add ih
  have hlim_rhs : Tendsto (fun n : ℕ ↦ (⟪g n, mercerSandwich hK φ (g n)⟫_ℂ).re) atTop
      (𝓝 (K x x).re) := by
    have hK_t : Tendsto (fun n : ℕ ↦ ⟪g n, mercerSandwich hK φ (g n)⟫_ℂ) atTop (𝓝 (K x x)) := by
      have heq (n : ℕ) : ⟪g n, mercerSandwich hK φ (g n)⟫_ℂ =
          (((ν.prod ν).real (ball (x, x) (r n)))⁻¹ : ℂ) *
            ∫ p in ball (x, x) (r n), Function.uncurry K p ∂(ν.prod ν) := by
        rw [inner_mercerSandwich_ballAvg_eq hK hφ_meas hφ_nn hφ_bdd hφ_int x (r n) (a n)]
        have hball : ball (x, x) (r n) = ball x (r n) ×ˢ ball x (r n) := by
          ext p; simp only [mem_ball, mem_prod, Prod.dist_eq, max_lt_iff]
        congr 1; dsimp only [a]
        rw [hball, Measure.real_def, Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul,
          ← mul_inv, Complex.ofReal_inv]
      simp_rw [heq]
      exact tendsto_ballAvg_integral_of_continuousOn (isMercerContractionKernel_iff.mp hK).1
        ((isMercerContractionKernel_iff.mp hK).2.1.mono fun p hp ↦
          ⟨support_withDensity_subset φ (support_prod_subset hp).1,
           support_withDensity_subset φ (support_prod_subset hp).2⟩) (mem_support_prod_self hx)
    exact Complex.continuous_re.continuousAt.tendsto.comp hK_t
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (Eventually.of_forall fun n ↦ sum_lam_mul_norm_sq_inner_le hlam_pos hsum F (g n))

private lemma ae_sum_lam_mul_norm_sq_eigenRep_le (hK : IsMercerContractionKernel μ K)
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_bdd : ∃ C : ℝ, ∀ x, φ x ≤ C)
    (hφ_int : Integrable (fun x ↦ φ x * (K x x).re) μ)
    {ι : Type u} {e : ι → Lp ℂ 2 μ} {lam : ι → ℝ} (hlam_pos : ∀ i, 0 < lam i)
    (hAe : ∀ i, mercerSandwich hK φ (e i) = (lam i : ℂ) • e i)
    (hsum : HasSum (fun i ↦ (lam i : ℂ) • InnerProductSpace.rankOne ℂ (e i) (e i))
      (mercerSandwich hK φ)) (F : Finset ι) :
    ∀ᵐ x ∂μ, ∑ i ∈ F, lam i * ‖(Real.sqrt (φ x) : ℂ) * psiRep μ K φ (lam i) (e i) x‖ ^ 2 ≤
      φ x * (K x x).re := by
  filter_upwards [ae_eq_zero_of_notMem_support_withDensity hφ_meas hφ_nn] with x hx0
  have hterm (i : ι) :
      lam i * ‖(Real.sqrt (φ x) : ℂ) * psiRep μ K φ (lam i) (e i) x‖ ^ 2 =
        φ x * (lam i * ‖psiRep μ K φ (lam i) (e i) x‖ ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hφ_nn x)]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hmem : x ∈ (μ.withDensity fun z ↦ ENNReal.ofReal (φ z)).support
  · exact mul_le_mul_of_nonneg_left
      (sum_lam_mul_norm_sq_psiRep_le hK hφ_meas hφ_nn hφ_bdd hφ_int hlam_pos hAe hsum F hmem)
      (hφ_nn x)
  · rw [hx0 hmem, zero_mul, zero_mul]

private lemma summable_lam_of_mercer_eigen (hK : IsMercerContractionKernel μ K)
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_bdd : ∃ C : ℝ, ∀ x, φ x ≤ C)
    (hφ_int : Integrable (fun x ↦ φ x * (K x x).re) μ)
    {ι : Type u} {e : ι → Lp ℂ 2 μ} {lam : ι → ℝ}
    (he_on : Orthonormal ℂ e) (hlam_pos : ∀ i, 0 < lam i)
    (hAe : ∀ i, mercerSandwich hK φ (e i) = (lam i : ℂ) • e i)
    (hsum : HasSum (fun i ↦ (lam i : ℂ) • InnerProductSpace.rankOne ℂ (e i) (e i))
      (mercerSandwich hK φ)) :
    Summable lam := by
  refine summable_of_sum_le (fun i ↦ (hlam_pos i).le)
    (c := ∫ x, φ x * (K x x).re ∂μ) fun F ↦ ?_
  have hint_i (i : ι) :
      Integrable (fun x ↦ lam i * ‖(Real.sqrt (φ x) : ℂ) * psiRep μ K φ (lam i) (e i) x‖ ^ 2)
        μ := by
    refine ((by simpa using (Lp.memLp (e i)).integrable_norm_pow two_ne_zero :
      Integrable (fun x ↦ ‖e i x‖ ^ 2) μ).const_mul (lam i)).congr ?_
    filter_upwards [ae_eq_sqrt_mul_psiRep hK hφ_meas hφ_nn hφ_bdd hφ_int (hlam_pos i) (hAe i)]
      with x hx; rw [hx]
  have heq_F : ∑ i ∈ F, lam i =
      ∫ x, ∑ i ∈ F, lam i * ‖(Real.sqrt (φ x) : ℂ) * psiRep μ K φ (lam i) (e i) x‖ ^ 2 ∂μ := by
    rw [integral_finsetSum F (fun i _ ↦ hint_i i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul]
    have h1 : ∫ x, ‖(Real.sqrt (φ x) : ℂ) * psiRep μ K φ (lam i) (e i) x‖ ^ 2 ∂μ = 1 := by
      have heq : ∫ x, ‖(Real.sqrt (φ x) : ℂ) * psiRep μ K φ (lam i) (e i) x‖ ^ 2 ∂μ =
          ∫ x, ‖e i x‖ ^ 2 ∂μ := integral_congr_ae (by
        filter_upwards [ae_eq_sqrt_mul_psiRep hK hφ_meas hφ_nn hφ_bdd hφ_int (hlam_pos i) (hAe i)]
          with x hx; rw [hx])
      rw [heq, integral_norm_sq_eq_lp_norm_sq' (e i), he_on.1 i, one_pow]
    rw [h1, mul_one]
  rw [heq_F]
  exact integral_mono_ae (integrable_finsetSum F fun i _ ↦ hint_i i) hφ_int
    (ae_sum_lam_mul_norm_sq_eigenRep_le hK hφ_meas hφ_nn hφ_bdd hφ_int hlam_pos hAe hsum F)

end MercerTraceAndExpansion

/-- **Mercer's local trace-class theorem**: for any locally continuous Hermitian
positive-semidefinite contraction kernel `K` on a proper metric Borel space `(X, μ)` and any
bounded nonnegative Borel weight `φ` with `∫ x, φ x * (K x x).re ∂μ < ∞`, the sandwiched operator
`√φ · mercerKernelOp hK · √φ` has finite nuclear norm under standard Lean axioms. -/
theorem mercer_nuclearENorm_lt_top_proof
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K)
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_bdd : ∃ C : ℝ, ∀ x, φ x ≤ C)
    (hφ_int : Integrable (fun x ↦ φ x * (K x x).re) μ) :
    (l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x)) ∘L mercerKernelOp hK ∘L
      l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x))).nuclearENorm < ∞ := by
  obtain ⟨ι, _, e, lam, he_on, hlam_pos, _, hAe, hsum⟩ :=
    exists_orthonormal_pos_eigen_hasSum_rankOne (isPositive_mercerSandwich hK φ)
      (isCompactOperator_mercerSandwich μ hK hφ_meas hφ_nn hφ_bdd hφ_int)
  exact nuclearENorm_lt_top_of_pos_eigen he_on hlam_pos
    (summable_lam_of_mercer_eigen hK hφ_meas hφ_nn hφ_bdd hφ_int he_on hlam_pos hAe hsum) hsum

section MercerExpansionHelpers

variable {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}

private lemma memLp_two_integrableOn_of_measure_lt_top {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {ρ : Measure α} {f : α → E} {s : Set α}
    (hf : MemLp f 2 ρ) (hs : ρ s < ∞) : IntegrableOn f s ρ := by
  have : IsFiniteMeasure (ρ.restrict s) := ⟨by rw [Measure.restrict_apply_univ]; exact hs⟩
  exact (hf.restrict s).integrable one_le_two

private lemma ae_eq_zero_of_forall_rect_setIntegral_eq_zero
    {D : X × X → ℂ}
    (hD_int : ∀ s : Set X, MeasurableSet s → μ s < ∞ → IntegrableOn D (s ×ˢ s) (μ.prod μ))
    (hrect : ∀ U V : Set X, MeasurableSet U → MeasurableSet V → μ U < ∞ → μ V < ∞ →
      ∫ p in U ×ˢ V, D p ∂(μ.prod μ) = 0) :
    D =ᵐ[μ.prod μ] 0 := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    have hpi : IsPiSystem (Set.image2 (· ×ˢ ·)
        {s : Set X | MeasurableSet s} {t : Set X | MeasurableSet t}) := by
      rintro _ ⟨U₁, hU₁, V₁, hV₁, rfl⟩ _ ⟨U₂, hU₂, V₂, hV₂, rfl⟩ _
      exact ⟨U₁ ∩ U₂, hU₁.inter hU₂, V₁ ∩ V₂, hV₁.inter hV₂, prod_inter_prod.symm⟩
    have hball_ae (n : ℕ) : ∀ᵐ p : X × X ∂(μ.prod μ),
        p ∈ closedBall x₀ (n : ℝ) ×ˢ closedBall x₀ (n : ℝ) → D p = 0 := by
      let B : Set X := closedBall x₀ (n : ℝ)
      have hBm : MeasurableSet B := measurableSet_closedBall
      have hμB : μ B < ∞ := isBounded_closedBall.measure_lt_top
      have hBBm : MeasurableSet (B ×ˢ B) := hBm.prod hBm
      have hD_B : IntegrableOn D (B ×ˢ B) (μ.prod μ) := hD_int B hBm hμB
      have hzero (E : Set (X × X)) (hE : MeasurableSet E) :
          ∫ p in E, D p ∂((μ.prod μ).restrict (B ×ˢ B)) = 0 := by
        rw [Measure.restrict_restrict hE]
        refine MeasurableSpace.induction_on_inter generateFrom_prod.symm hpi (by simp)
          (by rintro _ ⟨U, hU, V, hV, rfl⟩; rw [prod_inter_prod]
              exact hrect (U ∩ B) (V ∩ B) (hU.inter hBm) (hV.inter hBm)
                ((measure_mono inter_subset_right).trans_lt hμB)
                ((measure_mono inter_subset_right).trans_lt hμB))
          (fun S hS ih ↦ by
            have hunion := setIntegral_union (μ := μ.prod μ) (f := D)
              (Disjoint.mono inter_subset_left inter_subset_left disjoint_compl_right)
              (hS.compl.inter hBBm) (hD_B.mono_set inter_subset_right)
              (hD_B.mono_set inter_subset_right)
            rw [show S ∩ (B ×ˢ B) ∪ Sᶜ ∩ (B ×ˢ B) = B ×ˢ B by ext p; simp; tauto,
              hrect B B hBm hBm hμB hμB, ih, zero_add] at hunion
            exact hunion.symm)
          (fun f hdisj hf ih ↦ by
            rw [iUnion_inter, integral_iUnion (fun k ↦ (hf k).inter hBBm)
              (hdisj.mono fun k l h ↦ h.mono inter_subset_left inter_subset_left)
              (hD_B.mono_set (iUnion_subset fun _ ↦ inter_subset_right))]
            simp [ih]) E hE
      exact (ae_restrict_iff' hBBm).mp
        (hD_B.ae_eq_zero_of_forall_setIntegral_eq_zero fun E hE _ ↦ hzero E hE)
    filter_upwards [ae_all_iff.mpr hball_ae] with p hp
    have hle := Nat.le_ceil (max (dist p.1 x₀) (dist p.2 x₀))
    exact hp (Nat.ceil (max (dist p.1 x₀) (dist p.2 x₀)))
      ⟨mem_closedBall.mpr ((le_max_left _ _).trans hle),
       mem_closedBall.mpr ((le_max_right _ _).trans hle)⟩
  · exact Eventually.of_forall fun p ↦ (hX ⟨p.1⟩).elim

private lemma cs_finset_sum_norm_le {ι : Type u} {lam : ι → ℝ} (hlam_pos : ∀ i, 0 < lam i)
    (a b : ι → ℂ) (F : Finset ι) :
    ∑ i ∈ F, ‖(lam i : ℂ) * a i * starRingEnd ℂ (b i)‖ ≤
      Real.sqrt (∑ i ∈ F, lam i * ‖a i‖ ^ 2) * Real.sqrt (∑ i ∈ F, lam i * ‖b i‖ ^ 2) := by
  have hterm (i : ι) : ‖(lam i : ℂ) * a i * starRingEnd ℂ (b i)‖ =
      (Real.sqrt (lam i) * ‖a i‖) * (Real.sqrt (lam i) * ‖b i‖) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam_pos i).le,
      RCLike.norm_conj]
    nth_rw 1 [← Real.mul_self_sqrt (hlam_pos i).le]; ring
  simp_rw [hterm]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq F (fun i ↦ Real.sqrt (lam i) * ‖a i‖)
    (fun i ↦ Real.sqrt (lam i) * ‖b i‖)
  have hsq (c : ι → ℂ) : ∑ i ∈ F, (Real.sqrt (lam i) * ‖c i‖) ^ 2 =
      ∑ i ∈ F, lam i * ‖c i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hlam_pos i).le]
  rw [hsq a, hsq b] at hcs
  calc ∑ i ∈ F, (Real.sqrt (lam i) * ‖a i‖) * (Real.sqrt (lam i) * ‖b i‖)
      = Real.sqrt ((∑ i ∈ F, (Real.sqrt (lam i) * ‖a i‖) * (Real.sqrt (lam i) * ‖b i‖)) ^ 2) :=
        (Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ by positivity)).symm
    _ ≤ Real.sqrt ((∑ i ∈ F, lam i * ‖a i‖ ^ 2) * ∑ i ∈ F, lam i * ‖b i‖ ^ 2) :=
        Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (∑ i ∈ F, lam i * ‖a i‖ ^ 2) * Real.sqrt (∑ i ∈ F, lam i * ‖b i‖ ^ 2) :=
        Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam_pos i).le (sq_nonneg _)) _

private lemma summable_norm_mercerTerm {ι : Type u} {lam : ι → ℝ} (hlam_pos : ∀ i, 0 < lam i)
    {a b : ι → ℂ} {c₁ c₂ : ℝ} (h₁ : ∀ F : Finset ι, ∑ i ∈ F, lam i * ‖a i‖ ^ 2 ≤ c₁)
    (h₂ : ∀ F : Finset ι, ∑ i ∈ F, lam i * ‖b i‖ ^ 2 ≤ c₂) :
    Summable (fun i ↦ ‖(lam i : ℂ) * a i * starRingEnd ℂ (b i)‖) ∧
      ‖∑' i, (lam i : ℂ) * a i * starRingEnd ℂ (b i)‖ ≤ Real.sqrt c₁ * Real.sqrt c₂ := by
  have hle (F : Finset ι) : ∑ i ∈ F, ‖(lam i : ℂ) * a i * starRingEnd ℂ (b i)‖ ≤
      Real.sqrt c₁ * Real.sqrt c₂ :=
    (cs_finset_sum_norm_le hlam_pos a b F).trans
      (mul_le_mul (Real.sqrt_le_sqrt (h₁ F)) (Real.sqrt_le_sqrt (h₂ F))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hs := summable_of_sum_le (fun _ ↦ norm_nonneg _) hle
  exact ⟨hs, (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_of_sum_le hle)⟩

private lemma exists_finset_exhaustion {ι : Type u} [Countable ι] :
    ∃ F : ℕ → Finset ι, Tendsto F atTop atTop := by
  classical
  let enc : Encodable ι := Encodable.ofCountable ι
  refine ⟨fun n ↦ (Finset.range n).biUnion fun k ↦ (enc.decode k).toFinset, ?_⟩
  rw [tendsto_atTop_atTop]; intro s
  refine ⟨(s.image enc.encode).sup id + 1, fun n hn i hi ↦ ?_⟩
  refine Finset.mem_biUnion.mpr ⟨enc.encode i, Finset.mem_range.mpr ?_, by simp [enc.encodek i]⟩
  have hle : enc.encode i ≤ (s.image enc.encode).sup id :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem enc.encode hi)
  omega

private lemma hasSum_rect_mercerTerms (hK : IsMercerContractionKernel μ K)
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_bdd : ∃ C : ℝ, ∀ x, φ x ≤ C)
    (hφ_int : Integrable (fun x ↦ φ x * (K x x).re) μ)
    {ι : Type u} {e : ι → Lp ℂ 2 μ} {lam : ι → ℝ} (hlam_pos : ∀ i, 0 < lam i)
    (hAe : ∀ i, mercerSandwich hK φ (e i) = (lam i : ℂ) • e i)
    (hsum : HasSum (fun i ↦ (lam i : ℂ) • InnerProductSpace.rankOne ℂ (e i) (e i))
      (mercerSandwich hK φ))
    {U V : Set X} (hU : MeasurableSet U) (hV : MeasurableSet V) (hμU : μ U < ∞) (hμV : μ V < ∞) :
    let eR (i : ι) (x : X) : ℂ := (Real.sqrt (φ x) : ℂ) * psiRep μ K φ (lam i) (e i) x
    HasSum (fun i ↦ ∫ p in U ×ˢ V,
        (lam i : ℂ) * eR i p.1 * starRingEnd ℂ (eR i p.2) ∂(μ.prod μ))
      (∫ p in U ×ˢ V, mercerKernelScaled K φ p.1 p.2 ∂(μ.prod μ)) := by
  intro eR
  have heR_ae (i : ι) : eR i =ᵐ[μ] (e i : X → ℂ) :=
    ae_eq_sqrt_mul_psiRep hK hφ_meas hφ_nn hφ_bdd hφ_int (hlam_pos i) (hAe i)
  have hL_int : IntegrableOn (fun p : X × X ↦ mercerKernelScaled K φ p.1 p.2)
      (U ×ˢ V) (μ.prod μ) := memLp_two_integrableOn_of_measure_lt_top
    ((memLp_two_iff_integrable_sq_norm
      (measurable_mercerKernelScaled hK hφ_meas).aestronglyMeasurable).mpr
      (integrable_mercerKernelScaled_norm_sq hK hφ_meas hφ_nn hφ_int))
    (by rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hμU hμV)
  let uLp : Lp ℂ 2 μ := indicatorConstLp 2 hU hμU.ne (1 : ℂ)
  let vLp : Lp ℂ 2 μ := indicatorConstLp 2 hV hμV.ne (1 : ℂ)
  have hinner_A : ⟪uLp, mercerSandwich hK φ vLp⟫_ℂ =
      ∫ p in U ×ˢ V, mercerKernelScaled K φ p.1 p.2 ∂(μ.prod μ) := by
    rw [L2.inner_def]
    have h1 : ∫ u, ⟪uLp u, mercerSandwich hK φ vLp u⟫_ℂ ∂μ =
        ∫ u, U.indicator (fun u ↦ ∫ v, V.indicator (fun v ↦ mercerKernelScaled K φ u v) v ∂μ) u
          ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hU) (hμs := hμU.ne) (c := (1 : ℂ)),
        coeFn_mercerSandwich hK hφ_meas hφ_nn hφ_bdd hφ_int vLp] with u hu hAv
      rw [hu, hAv, RCLike.inner_apply, mul_comm]
      by_cases hmem : u ∈ U
      · rw [indicator_of_mem hmem, indicator_of_mem hmem, map_one, one_mul]
        refine integral_congr_ae ?_
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hV) (hμs := hμV.ne) (c := (1 : ℂ))]
          with v hv
        rw [hv]; by_cases hv' : v ∈ V <;> simp [hv']
      · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, map_zero, zero_mul]
    rw [h1, integral_indicator hU]; simp_rw [integral_indicator hV]
    have hL_prod : Integrable (fun p : X × X ↦ mercerKernelScaled K φ p.1 p.2)
        ((μ.restrict U).prod (μ.restrict V)) := by rwa [Measure.prod_restrict]
    rw [← integral_prod _ hL_prod, Measure.prod_restrict]
  have h1 := (hsum.map (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μ) vLp)
    (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μ) vLp).continuous).map
    (innerSL ℂ uLp) (innerSL ℂ uLp).continuous
  rw [← hinner_A]; refine h1.congr_fun fun i ↦ ?_
  simp only [Function.comp_apply, innerSL_apply_apply, ContinuousLinearMap.apply_apply,
    smul_apply, InnerProductSpace.rankOne_apply, inner_smul_right]
  have hIu : ⟪uLp, e i⟫_ℂ = ∫ u in U, eR i u ∂μ := by
    rw [L2.inner_def, ← integral_indicator hU]; refine integral_congr_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hU) (hμs := hμU.ne) (c := (1 : ℂ)),
      heR_ae i] with u hu he
    rw [hu, ← he, RCLike.inner_apply]; by_cases hmem : u ∈ U <;> simp [hmem]
  have hIv : ⟪e i, vLp⟫_ℂ = ∫ v in V, starRingEnd ℂ (eR i v) ∂μ := by
    rw [L2.inner_def, ← integral_indicator hV]; refine integral_congr_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hV) (hμs := hμV.ne) (c := (1 : ℂ)),
      heR_ae i] with v hv he
    rw [hv, ← he, RCLike.inner_apply]; by_cases hmem : v ∈ V <;> simp [hmem]
  rw [hIu, hIv]
  have hpm := setIntegral_prod_mul (μ := μ) (ν := μ) (fun u ↦ (lam i : ℂ) * eR i u)
    (fun v ↦ starRingEnd ℂ (eR i v)) U V
  rw [integral_const_mul] at hpm; rw [hpm]; ring

private lemma mercerKernelSeries_integrableOn_and_rect_eq (hK : IsMercerContractionKernel μ K)
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_bdd : ∃ C : ℝ, ∀ x, φ x ≤ C)
    (hφ_int : Integrable (fun x ↦ φ x * (K x x).re) μ)
    {ι : Type u} [Countable ι] {e : ι → Lp ℂ 2 μ} {lam : ι → ℝ} (hlam_pos : ∀ i, 0 < lam i)
    (hAe : ∀ i, mercerSandwich hK φ (e i) = (lam i : ℂ) • e i)
    (hsum : HasSum (fun i ↦ (lam i : ℂ) • InnerProductSpace.rankOne ℂ (e i) (e i))
      (mercerSandwich hK φ))
    {U V : Set X} (hU : MeasurableSet U) (hV : MeasurableSet V) (hμU : μ U < ∞) (hμV : μ V < ∞) :
    let eR (i : ι) (x : X) : ℂ := (Real.sqrt (φ x) : ℂ) * psiRep μ K φ (lam i) (e i) x
    let D (p : X × X) : ℂ := mercerKernelScaled K φ p.1 p.2 -
      ∑' i, (lam i : ℂ) * eR i p.1 * starRingEnd ℂ (eR i p.2)
    IntegrableOn D (U ×ˢ V) (μ.prod μ) ∧ ∫ p in U ×ˢ V, D p ∂(μ.prod μ) = 0 := by
  classical
  intro eR D
  obtain ⟨F_seq, hF_tendsto⟩ := exists_finset_exhaustion (ι := ι)
  have heR_meas (i : ι) : Measurable (eR i) :=
    (Complex.continuous_ofReal.measurable.comp hφ_meas.sqrt).mul
      (measurable_psiRep hK hφ_meas (lam i) (e i))
  have heR_ae (i : ι) : eR i =ᵐ[μ] (e i : X → ℂ) :=
    ae_eq_sqrt_mul_psiRep hK hφ_meas hφ_nn hφ_bdd hφ_int (hlam_pos i) (hAe i)
  have hL_int_UV : IntegrableOn (fun p : X × X ↦ mercerKernelScaled K φ p.1 p.2)
      (U ×ˢ V) (μ.prod μ) := memLp_two_integrableOn_of_measure_lt_top
    ((memLp_two_iff_integrable_sq_norm
      (measurable_mercerKernelScaled hK hφ_meas).aestronglyMeasurable).mpr
      (integrable_mercerKernelScaled_norm_sq hK hφ_meas hφ_nn hφ_int))
    (by rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hμU hμV)
  have hlim1 : Tendsto (fun n ↦ ∫ p in U ×ˢ V,
      ∑ i ∈ F_seq n, (lam i : ℂ) * eR i p.1 * starRingEnd ℂ (eR i p.2) ∂(μ.prod μ)) atTop
      (𝓝 (∫ p in U ×ˢ V, mercerKernelScaled K φ p.1 p.2 ∂(μ.prod μ))) := by
    refine ((hasSum_rect_mercerTerms hK hφ_meas hφ_nn hφ_bdd hφ_int hlam_pos hAe hsum hU hV hμU
      hμV).comp hF_tendsto).congr fun n ↦ (integral_finsetSum (F_seq n) fun i _ ↦ ?_).symm
    have hm0 : MemLp (eR i) 2 μ := (Lp.memLp (e i)).ae_eq (heR_ae i).symm
    have hm_c : MemLp (fun v ↦ starRingEnd ℂ (eR i v)) 2 μ :=
      hm0.mono (Complex.conjCLE.continuous.measurable.comp (heR_meas i)).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ by simp)
    change Integrable (fun p : X × X ↦ ((lam i : ℂ) * eR i p.1) * starRingEnd ℂ (eR i p.2))
      ((μ.prod μ).restrict (U ×ˢ V))
    rw [← Measure.prod_restrict]
    exact ((memLp_two_integrableOn_of_measure_lt_top hm0 hμU).const_mul _).mul_prod
      (memLp_two_integrableOn_of_measure_lt_top hm_c hμV)
  have hS_ae : ∀ᵐ x ∂μ, ∀ F : Finset ι, ∑ i ∈ F, lam i * ‖eR i x‖ ^ 2 ≤ φ x * (K x x).re :=
    ae_all_iff.mpr fun F ↦
      ae_sum_lam_mul_norm_sq_eigenRep_le hK hφ_meas hφ_nn hφ_bdd hφ_int hlam_pos hAe hsum F
  have hprod_S : ∀ᵐ p : X × X ∂(μ.prod μ),
      (∀ F : Finset ι, ∑ i ∈ F, lam i * ‖eR i p.1‖ ^ 2 ≤ φ p.1 * (K p.1 p.1).re) ∧
      (∀ F : Finset ι, ∑ i ∈ F, lam i * ‖eR i p.2‖ ^ 2 ≤ φ p.2 * (K p.2 p.2).re) := by
    let S := {x : X | ∀ F : Finset ι, ∑ i ∈ F, lam i * ‖eR i x‖ ^ 2 ≤ φ x * (K x x).re}
    have hm1 : MeasurableSet S := by
      have : S = ⋂ F : Finset ι, {x : X | ∑ i ∈ F, lam i * ‖eR i x‖ ^ 2 ≤ φ x * (K x x).re} := by
        ext x; simp [S]
      rw [this]
      refine MeasurableSet.iInter fun F ↦ measurableSet_le
        (Finset.measurable_sum F fun i _ ↦ measurable_const.mul ((heR_meas i).norm.pow_const 2))
        (hφ_meas.mul (Complex.continuous_re.measurable.comp
          ((isMercerContractionKernel_iff.mp hK).1.comp (measurable_id.prodMk measurable_id))))
    change ∀ᵐ p : X × X ∂(μ.prod μ), p ∈ Prod.fst ⁻¹' S ∧ p ∈ Prod.snd ⁻¹' S
    rw [Measure.ae_prod_iff_ae_ae
      ((hm1.preimage measurable_fst).inter (hm1.preimage measurable_snd))]
    filter_upwards [hS_ae] with u hu; filter_upwards [hS_ae] with v hv using ⟨hu, hv⟩
  let dom (p : X × X) : ℝ :=
    Real.sqrt (φ p.1 * (K p.1 p.1).re) * Real.sqrt (φ p.2 * (K p.2 p.2).re)
  have hdom_int : IntegrableOn dom (U ×ˢ V) (μ.prod μ) := by
    have hsq := memLp_sqrt_phi_mul_re_diag hK hφ_meas hφ_nn hφ_int
    change Integrable dom ((μ.prod μ).restrict (U ×ˢ V)); rw [← Measure.prod_restrict]
    exact (memLp_two_integrableOn_of_measure_lt_top hsq hμU).mul_prod
      (memLp_two_integrableOn_of_measure_lt_top hsq hμV)
  have hpart_meas (n : ℕ) : AEStronglyMeasurable (fun p : X × X ↦
      ∑ i ∈ F_seq n, (lam i : ℂ) * eR i p.1 * starRingEnd ℂ (eR i p.2))
      ((μ.prod μ).restrict (U ×ˢ V)) :=
    (Finset.measurable_sum (F_seq n) fun i _ ↦
      (measurable_const.mul ((heR_meas i).comp measurable_fst)).mul
        (Complex.conjCLE.continuous.measurable.comp
          ((heR_meas i).comp measurable_snd))).aestronglyMeasurable
  have hpart_lim : ∀ᵐ p : X × X ∂((μ.prod μ).restrict (U ×ˢ V)),
      Tendsto (fun n ↦ ∑ i ∈ F_seq n, (lam i : ℂ) * eR i p.1 * starRingEnd ℂ (eR i p.2)) atTop
        (𝓝 (∑' i, (lam i : ℂ) * eR i p.1 * starRingEnd ℂ (eR i p.2))) := by
    filter_upwards [ae_restrict_of_ae hprod_S] with p hp
    exact (summable_norm_mercerTerm hlam_pos hp.1 hp.2).1.of_norm.hasSum.comp hF_tendsto
  have hlim2 : Tendsto (fun n ↦ ∫ p in U ×ˢ V,
      ∑ i ∈ F_seq n, (lam i : ℂ) * eR i p.1 * starRingEnd ℂ (eR i p.2) ∂(μ.prod μ)) atTop
      (𝓝 (∫ p in U ×ˢ V, ∑' i, (lam i : ℂ) * eR i p.1 * starRingEnd ℂ (eR i p.2)
        ∂(μ.prod μ))) := by
    refine tendsto_integral_of_dominated_convergence dom hpart_meas hdom_int (fun n ↦ ?_) hpart_lim
    filter_upwards [ae_restrict_of_ae hprod_S] with p hp
    calc ‖∑ i ∈ F_seq n, (lam i : ℂ) * eR i p.1 * starRingEnd ℂ (eR i p.2)‖
        ≤ ∑ i ∈ F_seq n, ‖(lam i : ℂ) * eR i p.1 * starRingEnd ℂ (eR i p.2)‖ := norm_sum_le _ _
      _ ≤ Real.sqrt (∑ i ∈ F_seq n, lam i * ‖eR i p.1‖ ^ 2) *
            Real.sqrt (∑ i ∈ F_seq n, lam i * ‖eR i p.2‖ ^ 2) :=
          cs_finset_sum_norm_le hlam_pos (fun i ↦ eR i p.1) (fun i ↦ eR i p.2) (F_seq n)
      _ ≤ dom p := mul_le_mul (Real.sqrt_le_sqrt (hp.1 (F_seq n)))
          (Real.sqrt_le_sqrt (hp.2 (F_seq n))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hLinf_int : IntegrableOn
      (fun p : X × X ↦ ∑' i, (lam i : ℂ) * eR i p.1 * starRingEnd ℂ (eR i p.2))
      (U ×ˢ V) (μ.prod μ) :=
    hdom_int.mono' (aestronglyMeasurable_of_tendsto_ae atTop hpart_meas hpart_lim) (by
      filter_upwards [ae_restrict_of_ae hprod_S] with p hp
      exact (summable_norm_mercerTerm hlam_pos hp.1 hp.2).2)
  refine ⟨hL_int_UV.sub hLinf_int, ?_⟩
  dsimp only [D]; rw [integral_sub hL_int_UV hLinf_int, tendsto_nhds_unique hlim1 hlim2, sub_self]

end MercerExpansionHelpers

/-- **Mercer spectral eigenexpansion**: for any locally continuous Hermitian positive-semidefinite
contraction kernel `K` on a proper metric Borel space `(X, μ)` and any bounded nonnegative Borel
weight `φ` with `∫ x, φ x * (K x x).re ∂μ < ∞`, the sandwiched operator `√φ · mercerKernelOp hK ·
√φ` admits a countable orthonormal Borel spectral eigenexpansion matching its Fredholm determinant,
diagonal series almost everywhere, and weighted kernel series almost everywhere on `X × X` under
standard Lean axioms. -/
theorem exists_mercer_eigenexpansion
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K)
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_bdd : ∃ C : ℝ, ∀ x, φ x ≤ C)
    (hφ_int : Integrable (fun x ↦ φ x * (K x x).re) μ) :
    ∃ (ι : Type u) (_ : Countable ι) (lam : ι → ℝ) (e : ι → X → ℂ),
      (∀ i, 0 < lam i) ∧
      (∀ i, lam i ≤ ‖l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x)) ∘L mercerKernelOp hK ∘L
        l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x))‖) ∧
      Summable lam ∧
      (∀ i, Measurable (e i)) ∧
      (∀ i, MemLp (e i) 2 μ) ∧
      (∀ i x, φ x = 0 → e i x = 0) ∧
      (∀ [DecidableEq ι] (i j : ι),
        ∫ x, starRingEnd ℂ (e i x) * e j x ∂μ = if i = j then 1 else 0) ∧
      (-(l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x)) ∘L mercerKernelOp hK ∘L
          l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x)))).hilbertFredholmDet =
        ∏' i, (1 - (lam i : ℂ)) ∧
      (∀ᵐ x ∂μ, HasSum (fun i ↦ lam i * ‖e i x‖ ^ 2) (φ x * (K x x).re)) ∧
      (∀ᵐ u ∂μ, ∀ᵐ v ∂μ,
        HasSum (fun i ↦ (lam i : ℂ) * e i u * starRingEnd ℂ (e i v))
          ((Real.sqrt (φ u) : ℂ) * K u v * (Real.sqrt (φ v) : ℂ))) := by
  obtain ⟨ι, hcnt, e, lam, he_on, hlam_pos, hlam_le, hAe, hsum⟩ :=
    exists_orthonormal_pos_eigen_hasSum_rankOne (isPositive_mercerSandwich hK φ)
      (isCompactOperator_mercerSandwich μ hK hφ_meas hφ_nn hφ_bdd hφ_int)
  have hlam_sum := summable_lam_of_mercer_eigen hK hφ_meas hφ_nn hφ_bdd hφ_int he_on hlam_pos hAe
    hsum
  let eR (i : ι) (x : X) : ℂ := (Real.sqrt (φ x) : ℂ) * psiRep μ K φ (lam i) (e i) x
  have heR_meas (i : ι) : Measurable (eR i) :=
    (Complex.continuous_ofReal.measurable.comp hφ_meas.sqrt).mul
      (measurable_psiRep hK hφ_meas (lam i) (e i))
  have heR_ae (i : ι) : eR i =ᵐ[μ] (e i : X → ℂ) :=
    ae_eq_sqrt_mul_psiRep hK hφ_meas hφ_nn hφ_bdd hφ_int (hlam_pos i) (hAe i)
  have hS_ae : ∀ᵐ x ∂μ, ∀ F : Finset ι, ∑ i ∈ F, lam i * ‖eR i x‖ ^ 2 ≤ φ x * (K x x).re :=
    ae_all_iff.mpr fun F ↦
      ae_sum_lam_mul_norm_sq_eigenRep_le hK hφ_meas hφ_nn hφ_bdd hφ_int hlam_pos hAe hsum F
  let s_meas (x : X) : ℝ :=
    (⨆ F : Finset ι, ENNReal.ofReal (∑ i ∈ F, lam i * ‖eR i x‖ ^ 2)).toReal
  have hs_meas : Measurable s_meas :=
    ENNReal.measurable_toReal.comp (Measurable.iSup fun F ↦
      ENNReal.measurable_ofReal.comp (Finset.measurable_sum F fun i _ ↦
        measurable_const.mul ((heR_meas i).norm.pow_const 2)))
  have hs_good (x : X) (hx : ∀ F : Finset ι, ∑ i ∈ F, lam i * ‖eR i x‖ ^ 2 ≤ φ x * (K x x).re) :
      HasSum (fun i ↦ lam i * ‖eR i x‖ ^ 2) (s_meas x) ∧ s_meas x ≤ φ x * (K x x).re ∧
      ∀ F : Finset ι, ∑ i ∈ F, lam i * ‖eR i x‖ ^ 2 ≤ s_meas x := by
    have hsumm : Summable (fun i ↦ lam i * ‖eR i x‖ ^ 2) :=
      summable_of_sum_le (fun i ↦ mul_nonneg (hlam_pos i).le (sq_nonneg _)) hx
    have heq : ENNReal.ofReal (∑' i, lam i * ‖eR i x‖ ^ 2) =
        ⨆ F : Finset ι, ENNReal.ofReal (∑ i ∈ F, lam i * ‖eR i x‖ ^ 2) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (hlam_pos i).le (sq_nonneg _)) hsumm,
        tsum_eq_iSup_sum]
      congr 1; funext F
      exact (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hlam_pos i).le (sq_nonneg _)).symm
    have hval : s_meas x = ∑' i, lam i * ‖eR i x‖ ^ 2 := by
      dsimp only [s_meas]; rw [← heq, ENNReal.toReal_ofReal (tsum_nonneg fun i ↦
        mul_nonneg (hlam_pos i).le (sq_nonneg _))]
    rw [hval]
    exact ⟨hsumm.hasSum, hsumm.tsum_le_of_sum_le hx,
      fun F ↦ hsumm.sum_le_tsum F fun i _ ↦ mul_nonneg (hlam_pos i).le (sq_nonneg _)⟩
  have hD_ae0 : (fun p : X × X ↦ mercerKernelScaled K φ p.1 p.2 -
      ∑' i, (lam i : ℂ) * eR i p.1 * starRingEnd ℂ (eR i p.2)) =ᵐ[μ.prod μ] 0 :=
    ae_eq_zero_of_forall_rect_setIntegral_eq_zero
      (fun s hs hμs ↦ (mercerKernelSeries_integrableOn_and_rect_eq hK hφ_meas hφ_nn hφ_bdd hφ_int
        hlam_pos hAe hsum hs hs hμs hμs).1)
      (fun U V hU hV hμU hμV ↦ (mercerKernelSeries_integrableOn_and_rect_eq hK hφ_meas hφ_nn hφ_bdd
        hφ_int hlam_pos hAe hsum hU hV hμU hμV).2)
  have hker_ae : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ,
      HasSum (fun i ↦ (lam i : ℂ) * eR i u * starRingEnd ℂ (eR i v))
        ((Real.sqrt (φ u) : ℂ) * K u v * (Real.sqrt (φ v) : ℂ)) := by
    filter_upwards [hS_ae, Measure.ae_ae_of_ae_prod hD_ae0] with u hu hDu
    filter_upwards [hS_ae, hDu] with v hv hDuv
    have hsn := (summable_norm_mercerTerm hlam_pos (hs_good u hu).2.2 (hs_good v hv).2.2).1
    have heq : ∑' i, (lam i : ℂ) * eR i u * starRingEnd ℂ (eR i v) =
        (Real.sqrt (φ u) : ℂ) * K u v * (Real.sqrt (φ v) : ℂ) := (sub_eq_zero.mp hDuv).symm
    rw [← heq]; exact hsn.of_norm.hasSum
  have hdiag_ge : ∀ᵐ u ∂μ, φ u * (K u u).re ≤ s_meas u := by
    have hdom_prod : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ,
        Real.sqrt (φ u) * ‖K u v‖ * Real.sqrt (φ v) ≤
          Real.sqrt (s_meas u) * Real.sqrt (s_meas v) := by
      filter_upwards [hS_ae, hker_ae] with u hu hku
      filter_upwards [hS_ae, hku] with v hv hkuv
      have hnorm_eq : Real.sqrt (φ u) * ‖K u v‖ * Real.sqrt (φ v) =
          ‖(Real.sqrt (φ u) : ℂ) * K u v * (Real.sqrt (φ v) : ℂ)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      rw [hnorm_eq, ← hkuv.tsum_eq]
      exact (summable_norm_mercerTerm hlam_pos (hs_good u hu).2.2 (hs_good v hv).2.2).2
    have hdiag := hK.ae_diag_le_of_ae_prod_le hφ_meas hφ_nn hs_meas.sqrt hs_meas.sqrt
      (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _) hdom_prod
    filter_upwards [hdiag] with u hu; rwa [Real.mul_self_sqrt ENNReal.toReal_nonneg] at hu
  refine ⟨ι, hcnt, lam, eR, hlam_pos, hlam_le, hlam_sum, heR_meas,
    fun i ↦ (Lp.memLp (e i)).ae_eq (heR_ae i).symm,
    fun i x hx ↦ by dsimp only [eR]; rw [hx, Real.sqrt_zero, Complex.ofReal_zero, zero_mul],
    fun {inst} i j ↦ ?_,
    fredholmDet_of_pos_eigen he_on hlam_pos hlam_sum hAe hsum, ?_, hker_ae⟩
  · have hin : ∫ x, starRingEnd ℂ (eR i x) * eR j x ∂μ = ⟪e i, e j⟫_ℂ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [heR_ae i, heR_ae j] with x hxi hxj
      rw [hxi, hxj, RCLike.inner_apply, mul_comm]
    rw [hin]
    split_ifs with h
    · subst h; rw [inner_self_eq_norm_sq_to_K, he_on.1 i]; norm_cast
    · exact he_on.2 h
  · filter_upwards [hS_ae, hdiag_ge] with x hx hge
    have hgood := hs_good x hx
    rw [← le_antisymm hgood.2.1 hge]; exact hgood.1

end PaperLib.ProbabilityTheory
