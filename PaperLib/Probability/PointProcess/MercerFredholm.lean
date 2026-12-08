module

public import PaperLib.Probability.PointProcess.ComplexProjectionDPP
public import PaperLib.Probability.PointProcess.MercerExpansion
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mercer Plemelj–Fredholm Identity and Finite-Rank Bernoulli DPP Bounds

This module proves the Mercer Plemelj–Fredholm determinant identity equating the Hilbert-space
operator Fredholm determinant `(-√φ K_op √φ).hilbertFredholmDet` with the measure-theoretic complex
Plemelj–Fredholm series `measureFredholmDetC μ (√φ K √φ)` under standard Lean axioms, and
develops the finite-rank Bernoulli-mixture determinantal point process `finiteRankMercerDppLaw`
together with its normalization, simplicity, support localization, determinantal probability
generating functional (PGF), first-moment intensity identity, second-factorial-moment pair-event
bound, and exponential Laplace functional upper bound.

## Main declarations

* `PaperLib.ProbabilityTheory.mercer_fredholmDet_eq_measureFredholmDetC_proof`
* `PaperLib.ProbabilityTheory.finiteRankMercerDppLaw`,
  `PaperLib.ProbabilityTheory.finiteRankMercerDppLaw_def`
* `PaperLib.ProbabilityTheory.isProbabilityMeasure_finiteRankMercerDppLaw`
* `PaperLib.ProbabilityTheory.finiteRankMercerDppLaw_simple_and_supported`
* `PaperLib.ProbabilityTheory.integral_pgf_finiteRankMercerDppLaw`
* `PaperLib.ProbabilityTheory.lintegral_measure_eq_finiteRankMercerDppLaw`
* `PaperLib.ProbabilityTheory.measure_one_lt_le_second_factorial_finiteRankMercerDppLaw`
* `PaperLib.ProbabilityTheory.lintegral_exp_integral_le_finiteRankMercerDppLaw`
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped BigOperators CompactlySupported ENNReal Matrix NNReal Polynomial Topology

universe u

namespace PaperLib.ProbabilityTheory

/-! ### 1. Helpers for Mercer Plemelj–Fredholm convergence -/

section MercerFredholmHelpers

private lemma exists_finset_exhaustion_mf {ι : Type u} [Countable ι] :
    ∃ F : ℕ → Finset ι, Tendsto F atTop atTop := by
  classical
  let enc : Encodable ι := Encodable.ofCountable ι
  refine ⟨fun n ↦ (Finset.range n).biUnion fun k ↦ (enc.decode k).toFinset,
    tendsto_atTop_atTop.mpr fun s ↦ ⟨(s.image enc.encode).sup id + 1, fun n hn i hi ↦ ?_⟩⟩
  have hle : enc.encode i ≤ (s.image enc.encode).sup id :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem enc.encode hi)
  exact Finset.mem_biUnion.mpr ⟨enc.encode i, Finset.mem_range.mpr (by omega),
    by simp [enc.encodek i]⟩

private lemma cs_finset_sum_norm_le_mf {ι : Type u} {lam : ι → ℝ} (hlam_pos : ∀ i, 0 < lam i)
    (a b : ι → ℂ) (F : Finset ι) :
    ∑ i ∈ F, ‖(lam i : ℂ) * a i * starRingEnd ℂ (b i)‖ ≤
      Real.sqrt (∑ i ∈ F, lam i * ‖a i‖ ^ 2) * Real.sqrt (∑ i ∈ F, lam i * ‖b i‖ ^ 2) := by
  have hterm (i : ι) : ‖(lam i : ℂ) * a i * starRingEnd ℂ (b i)‖ =
      (Real.sqrt (lam i) * ‖a i‖) * (Real.sqrt (lam i) * ‖b i‖) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam_pos i).le,
      RCLike.norm_conj]
    nth_rw 1 [← Real.mul_self_sqrt (hlam_pos i).le]; ring
  simp_rw [hterm]
  have hsq (c : ι → ℂ) : ∑ i ∈ F, (Real.sqrt (lam i) * ‖c i‖) ^ 2 = ∑ i ∈ F, lam i * ‖c i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hlam_pos i).le]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq F (fun i ↦ Real.sqrt (lam i) * ‖a i‖)
    (fun i ↦ Real.sqrt (lam i) * ‖b i‖)
  rw [hsq a, hsq b] at hcs
  calc ∑ i ∈ F, (Real.sqrt (lam i) * ‖a i‖) * (Real.sqrt (lam i) * ‖b i‖)
      = Real.sqrt ((∑ i ∈ F, (Real.sqrt (lam i) * ‖a i‖) * (Real.sqrt (lam i) * ‖b i‖)) ^ 2) :=
        (Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ by positivity)).symm
    _ ≤ Real.sqrt ((∑ i ∈ F, lam i * ‖a i‖ ^ 2) * ∑ i ∈ F, lam i * ‖b i‖ ^ 2) :=
        Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (∑ i ∈ F, lam i * ‖a i‖ ^ 2) * Real.sqrt (∑ i ∈ F, lam i * ‖b i‖ ^ 2) :=
        Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam_pos i).le (sq_nonneg _)) _

private lemma ae_pi_pair_of_ae_prod_mf {X : Type u} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {P : X → X → Prop} (hPm : MeasurableSet {p : X × X | P p.1 p.2})
    (hP_prod : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, P u v) (hP_diag : ∀ᵐ u ∂μ, P u u) (k : ℕ) :
    ∀ᵐ x : Fin k → X ∂(Measure.pi fun _ : Fin k ↦ μ), ∀ i j : Fin k, P (x i) (x j) := by
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
  by_cases hij : i = j
  · subst hij
    exact (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin k ↦ μ) i).ae hP_diag
  · have hqmp : QuasiMeasurePreserving (fun x : Fin k → X ↦ (x i, x j))
        (Measure.pi fun _ : Fin k ↦ μ) (μ.prod μ) := by
      refine ⟨((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable,
        Measure.AbsolutelyContinuous.mk fun s hsm hs0 ↦ ?_⟩
      rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hsm]
      let e₁ : ({r : Fin k // r = i ∨ r = j} → X) ≃ᵐ X × X :=
        { toFun := fun f ↦ (f ⟨i, Or.inl rfl⟩, f ⟨j, Or.inr rfl⟩)
          invFun := fun p r ↦ if r.1 = i then p.1 else p.2
          left_inv := fun f ↦ by ext ⟨r, hr⟩; rcases hr with rfl | rfl <;> simp [Ne.symm hij]
          right_inv := fun ⟨a, b⟩ ↦ by simp [Ne.symm hij]
          measurable_toFun := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
          measurable_invFun := Measurable.of_eval fun ⟨r, _⟩ ↦ by
            by_cases hri : r = i <;> simp [hri, measurable_fst, measurable_snd] }
      have hmp₁ : MeasurePreserving e₁
          (Measure.pi fun _ : {r : Fin k // r = i ∨ r = j} ↦ μ) (μ.prod μ) := by
        refine ⟨e₁.measurable, (Measure.prod_eq fun A B hAm hBm ↦ ?_).symm⟩
        rw [Measure.map_apply e₁.measurable (hAm.prod hBm)]
        have hpre : e₁ ⁻¹' (A ×ˢ B) = Set.univ.pi fun r : {r : Fin k // r = i ∨ r = j} ↦
            if r.1 = i then A else B := by
          ext f; constructor
          · rintro ⟨hA, hB⟩ ⟨r, hr⟩ _; rcases hr with rfl | rfl <;> simpa [e₁, Ne.symm hij]
          · intro hf; exact ⟨by simpa [e₁] using hf ⟨i, Or.inl rfl⟩ (mem_univ _),
              by simpa [e₁, Ne.symm hij] using hf ⟨j, Or.inr rfl⟩ (mem_univ _)⟩
        have hfin : (Finset.univ : Finset {r : Fin k // r = i ∨ r = j}) =
            {⟨i, Or.inl rfl⟩, ⟨j, Or.inr rfl⟩} := by
          ext ⟨r, hr⟩; simp [hr]
        rw [hpre, Measure.pi_pi, hfin,
          Finset.prod_pair (fun h ↦ hij (congrArg Subtype.val h))]; simp [Ne.symm hij]
      have hmp := (hmp₁.prod (MeasurePreserving.id _)).comp
        (measurePreserving_piEquivPiSubtypeProd (α := fun _ : Fin k ↦ X) (fun _ ↦ μ)
          (fun r : Fin k ↦ r = i ∨ r = j))
      have hcomp : (fun x : Fin k → X ↦ (x i, x j)) =
          Prod.fst ∘ (Prod.map e₁ id) ∘ MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ X)
            (fun r : Fin k ↦ r = i ∨ r = j) := by ext x <;> rfl
      rw [hcomp, Set.preimage_comp, hmp.measure_preimage (measurable_fst hsm).nullMeasurableSet,
        show (Prod.fst : (X × X) × ({r : Fin k // ¬(r = i ∨ r = j)} → X) → X × X) ⁻¹' s =
          s ×ˢ Set.univ by ext p; simp, Measure.prod_prod, hs0, zero_mul]
    exact hqmp.ae ((Measure.ae_prod_iff_ae_ae hPm).mpr hP_prod)

private lemma measurable_matrix_det_comp_mf {X : Type u} [MeasurableSpace X] {m : ℕ}
    {M : X → X → ℂ} (hM : Measurable (Function.uncurry M)) :
    Measurable (fun x : Fin m → X ↦ (Matrix.of fun i j : Fin m ↦ M (x i) (x j)).det) := by
  simp_rw [Matrix.det_apply]
  refine Finset.measurable_sum _ fun σ _ ↦ (Finset.measurable_prod _ fun i _ ↦ ?_).const_smul _
  have hp : Measurable (fun x : Fin m → X ↦ (x (σ i), x i)) :=
    (measurable_pi_apply (σ i)).prodMk (measurable_pi_apply i)
  simpa [Function.comp_def, Function.uncurry] using hM.comp hp

private lemma measurableSet_tendsto_complex {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℂ} {g : α → ℂ} (hf : ∀ n, Measurable (f n)) (hg : Measurable g) :
    MeasurableSet {p : α | Tendsto (fun n ↦ f n p) atTop (𝓝 (g p))} := by
  have heq : {p : α | Tendsto (fun n ↦ f n p) atTop (𝓝 (g p))} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ (n : ℕ) (_ : N ≤ n), {p : α | ‖f n p - g p‖ < ((k : ℝ) + 1)⁻¹} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, Metric.tendsto_atTop, dist_eq_norm]
    refine ⟨fun h k ↦ h ((k : ℝ) + 1)⁻¹ (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun n hn ↦ (hN n hn).trans (by simpa [one_div] using hk)⟩
  rw [heq]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt ((hf n).sub hg).norm measurable_const

private lemma integrable_conj_mul_of_memLp_mf {X : Type u} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun u ↦ starRingEnd ℂ (f u) * g u) μ :=
  (hf.mono (Complex.conjCLE.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ by simp)).integrable_mul hg

end MercerFredholmHelpers

/-! ### 2. Mercer Plemelj–Fredholm determinant identity -/

/-- **Mercer's Plemelj–Fredholm determinant identity**: for any locally continuous Hermitian
positive-semidefinite contraction kernel `K` on a proper metric Borel measure space `(X, μ)` and
any bounded nonnegative Borel weight `φ` with `∫ x, φ x * (K x x).re ∂μ < ∞`, the operator
Fredholm determinant `(-(√φ · mercerKernelOp hK · √φ)).hilbertFredholmDet` equals the complex
Plemelj–Fredholm series `measureFredholmDetC μ (√φ K √φ)` under standard Lean axioms. -/
theorem mercer_fredholmDet_eq_measureFredholmDetC_proof
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K)
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_bdd : ∃ C : ℝ, ∀ x, φ x ≤ C)
    (hφ_int : Integrable (fun x ↦ φ x * (K x x).re) μ) :
    (-(l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x)) ∘L mercerKernelOp hK ∘L
      l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x)))).hilbertFredholmDet =
      measureFredholmDetC μ
        (fun u v ↦ (Real.sqrt (φ u) : ℂ) * K u v * (Real.sqrt (φ v) : ℂ)) := by
  classical
  obtain ⟨ι, hcnt, lam, e, hlam_pos, _, hlam_sum, he_meas, he_L2, _, hortho, hfred_prod,
    hdiag_sum, hker_sum⟩ :=
    exists_mercer_eigenexpansion μ hK hφ_meas hφ_nn hφ_bdd hφ_int
  have _ : Countable ι := hcnt
  obtain ⟨F, hF_tendsto⟩ := exists_finset_exhaustion_mf (ι := ι)
  let L_seq : ℕ → X → X → ℂ := fun n u v ↦ ∑ i ∈ F n, (lam i : ℂ) * e i u * starRingEnd ℂ (e i v)
  let L : X → X → ℂ := fun u v ↦ (Real.sqrt (φ u) : ℂ) * K u v * (Real.sqrt (φ v) : ℂ)
  let s : X → ℝ := fun x ↦ φ x * (K x x).re
  have hL_meas : Measurable (Function.uncurry L) :=
    (((Complex.continuous_ofReal.measurable.comp hφ_meas.sqrt).comp measurable_fst).mul
      (isMercerContractionKernel_iff.mp hK).1).mul
      ((Complex.continuous_ofReal.measurable.comp hφ_meas.sqrt).comp measurable_snd)
  have hL_seq_meas (n : ℕ) : Measurable (Function.uncurry (L_seq n)) :=
    Finset.measurable_sum (F n) fun i _ ↦
      (measurable_const.mul ((he_meas i).comp measurable_fst)).mul
        (Complex.conjCLE.continuous.measurable.comp ((he_meas i).comp measurable_snd))
  have hdet_eq (n : ℕ) : measureFredholmDetC μ (L_seq n) = ∏ i ∈ F n, (1 - (lam i : ℂ)) := by
    have hab : ∀ i ∈ F n, ∀ j ∈ F n,
        Integrable (fun u ↦ ((lam i : ℂ) * e i u) * starRingEnd ℂ (e j u)) μ := fun i _ j _ ↦ by
      rw [show (fun u ↦ ((lam i : ℂ) * e i u) * starRingEnd ℂ (e j u)) =
        fun u ↦ (lam i : ℂ) * (starRingEnd ℂ (e j u) * e i u) by ext u; ring]
      exact (integrable_conj_mul_of_memLp_mf (he_L2 j) (he_L2 i)).const_mul _
    rw [measureFredholmDetC_finset_sum_rankOne (F n) hab]
    have hmat : (1 - Matrix.of fun i j : F n ↦
        ∫ u, ((lam i.1 : ℂ) * e i.1 u) * starRingEnd ℂ (e j.1 u) ∂μ) =
        Matrix.diagonal (fun i : F n ↦ 1 - (lam i.1 : ℂ)) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Matrix.diagonal_apply]
      rw [show (fun u ↦ ((lam i.1 : ℂ) * e i.1 u) * starRingEnd ℂ (e j.1 u)) =
        fun u ↦ (lam i.1 : ℂ) * (starRingEnd ℂ (e j.1 u) * e i.1 u) by ext u; ring,
        integral_const_mul, hortho j.1 i.1]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, show j.1 ≠ i.1 from fun h ↦ hij (Subtype.ext h.symm)]
    rw [hmat, Matrix.det_diagonal, Finset.prod_coe_sort (F n) (fun i ↦ 1 - (lam i : ℂ))]
  have hLHS_lim : Tendsto (fun n ↦ measureFredholmDetC μ (L_seq n)) atTop
      (𝓝 (-(l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x)) ∘L mercerKernelOp hK ∘L
        l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x)))).hilbertFredholmDet) := by
    rw [hfred_prod]
    have hsum_neg : Summable (fun i : ι ↦ -(lam i : ℂ)) :=
      (Complex.ofRealCLM.summable hlam_sum).neg
    have hmp : Multipliable (fun i : ι ↦ 1 - (lam i : ℂ)) := by
      simpa only [sub_eq_add_neg] using Complex.multipliable_one_add_of_summable hsum_neg
    exact (hmp.hasProd.comp hF_tendsto).congr fun n ↦ (hdet_eq n).symm
  have hs_ae_nn : ∀ᵐ x ∂μ, 0 ≤ s x :=
    (ae_iff.mpr μ.measure_compl_support).mono fun x hx ↦ mul_nonneg (hφ_nn x) (hK.re_diag_nonneg hx)
  have hbound_ae : ∀ᵐ x ∂μ, 0 ≤ s x ∧ ∀ n : ℕ, ∑ i ∈ F n, lam i * ‖e i x‖ ^ 2 ≤ s x := by
    filter_upwards [hs_ae_nn, hdiag_sum] with x hnn hsum
    refine ⟨hnn, fun n ↦ ?_⟩
    rw [show s x = ∑' i, lam i * ‖e i x‖ ^ 2 from hsum.tsum_eq.symm]
    exact hsum.summable.sum_le_tsum (F n) fun i _ ↦ mul_nonneg (hlam_pos i).le (sq_nonneg _)
  have hdiag_lim : ∀ᵐ u ∂μ, Tendsto (fun n ↦ L_seq n u u) atTop (𝓝 (L u u)) := by
    filter_upwards [ae_iff.mpr μ.measure_compl_support, hdiag_sum] with u hu hsum
    have hLuu : L u u = (s u : ℂ) := by
      dsimp only [L, s]
      nth_rw 1 [show K u u =
        ((K u u).re : ℂ) from Complex.ext rfl (by simp [hK.im_diag_eq_zero hu])]
      rw [mul_right_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (hφ_nn u), Complex.ofReal_mul]
    rw [hLuu]
    exact ((hsum.map Complex.ofRealCLM Complex.ofRealCLM.continuous).congr_fun fun i ↦ by
      simp only [Function.comp_apply, Complex.ofRealCLM_apply]
      rw [Complex.ofReal_mul, mul_assoc, Complex.mul_conj', Complex.ofReal_pow]).comp hF_tendsto
  have hprod_lim : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, Tendsto (fun n ↦ L_seq n u v) atTop (𝓝 (L u v)) :=
    hker_sum.mono fun _ hu ↦ hu.mono fun _ huv ↦ huv.comp hF_tendsto
  have hpt_ae (m n : ℕ) : ∀ᵐ x : Fin m → X ∂(Measure.pi fun _ : Fin m ↦ μ),
      ‖(Matrix.of fun i j : Fin m ↦ L_seq n (x i) (x j)).det‖ ≤
        (m : ℝ) ^ ((m : ℝ) / 2) * ∏ i : Fin m, s (x i) := by
    have hxi : ∀ᵐ x : Fin m → X ∂(Measure.pi fun _ : Fin m ↦ μ),
        ∀ i : Fin m, 0 ≤ s (x i) ∧ ∀ k : ℕ, ∑ r ∈ F k, lam r * ‖e r (x i)‖ ^ 2 ≤ s (x i) :=
      ae_all_iff.mpr fun i ↦
        (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin m ↦ μ) i).ae hbound_ae
    filter_upwards [hxi] with x hx
    have hb := norm_det_le_of_le_mul_complex
      (M := Matrix.of fun i j : Fin m ↦ L_seq n (x i) (x j))
      (a := fun i ↦ Real.sqrt (s (x i))) (b := fun j ↦ Real.sqrt (s (x j)))
      (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _) fun i j ↦
        (norm_sum_le _ _).trans <|
          (cs_finset_sum_norm_le_mf hlam_pos (fun r ↦ e r (x i)) (fun r ↦ e r (x j)) (F n)).trans <|
            mul_le_mul (Real.sqrt_le_sqrt ((hx i).2 n)) (Real.sqrt_le_sqrt ((hx j).2 n))
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rwa [mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun i _ ↦ Real.mul_self_sqrt (hx i).1] at hb
  have hdom_pi (m : ℕ) : Integrable
      (fun x : Fin m → X ↦ (m : ℝ) ^ ((m : ℝ) / 2) * ∏ i : Fin m, s (x i))
      (Measure.pi fun _ : Fin m ↦ μ) :=
    (Integrable.fintype_prod (f := fun _ : Fin m ↦ s) (fun _ ↦ hφ_int)).const_mul _
  have hRHS_lim : Tendsto (fun n ↦ measureFredholmDetC μ (L_seq n)) atTop
      (𝓝 (measureFredholmDetC μ L)) := by
    have hterm (m : ℕ) : Tendsto (fun n ↦ measureFredholmTermC μ (L_seq n) m) atTop
        (𝓝 (measureFredholmTermC μ L m)) := by
      simp_rw [measureFredholmTermC_def]
      refine tendsto_integral_of_dominated_convergence _
        (fun n ↦ (measurable_matrix_det_comp_mf (hL_seq_meas n)).aestronglyMeasurable)
        (hdom_pi m) (hpt_ae m) ?_
      filter_upwards [ae_pi_pair_of_ae_prod_mf
        (measurableSet_tendsto_complex hL_seq_meas hL_meas) hprod_lim hdiag_lim m] with x hx
      simp_rw [Matrix.det_apply]
      have hcont : Continuous (fun M : Fin m → Fin m → ℂ ↦
          ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, M (σ i) i) := by fun_prop
      exact (hcont.tendsto _).comp (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hx i j)
    simp_rw [measureFredholmDetC_def]
    refine tendsto_tsum_of_dominated_convergence
      (summable_pow_mul_rpow_div_factorial (∫ x, s x ∂μ))
      (fun m ↦ (hterm m).const_mul _) (Eventually.of_forall fun n m ↦ ?_)
    have hnorm_term : ‖measureFredholmTermC μ (L_seq n) m‖ ≤
        (m : ℝ) ^ ((m : ℝ) / 2) * (∫ x, s x ∂μ) ^ m := by
      rw [measureFredholmTermC_def]
      calc _ ≤ ∫ x : Fin m → X, ‖(Matrix.of fun i j : Fin m ↦ L_seq n (x i) (x j)).det‖
              ∂(Measure.pi fun _ : Fin m ↦ μ) := norm_integral_le_integral_norm _
        _ ≤ ∫ x : Fin m → X, (m : ℝ) ^ ((m : ℝ) / 2) * ∏ i : Fin m, s (x i)
              ∂(Measure.pi fun _ : Fin m ↦ μ) :=
            integral_mono_ae
              ((hdom_pi m).mono'
                (measurable_matrix_det_comp_mf (hL_seq_meas n)).aestronglyMeasurable
                (hpt_ae m n)).norm (hdom_pi m) (hpt_ae m n)
        _ = (m : ℝ) ^ ((m : ℝ) / 2) * (∫ x, s x ∂μ) ^ m := by
            rw [integral_const_mul, integral_fintype_prod_eq_pow (f := s)]; simp
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
      abs_of_nonneg (integral_nonneg_of_ae hs_ae_nn)]
    calc 1 / (m.factorial : ℝ) * ‖measureFredholmTermC μ (L_seq n) m‖
        ≤ 1 / (m.factorial : ℝ) * ((m : ℝ) ^ ((m : ℝ) / 2) * (∫ x, s x ∂μ) ^ m) :=
          mul_le_mul_of_nonneg_left hnorm_term (by positivity)
      _ = (∫ x, s x ∂μ) ^ m * (m : ℝ) ^ ((m : ℝ) / 2) / (m.factorial : ℝ) := by ring
  exact tendsto_nhds_unique hLHS_lim hRHS_lim

/-! ### 3. Finite-rank Bernoulli mixture determinantal point process law -/

section FiniteRankMercerDpp

/-- The **finite-rank Bernoulli-mixture determinantal point process law** on
`LocallyFiniteMeasure X` associated with eigenvalues `lam : ι → ℝ` and functions `e : ι → X → ℂ`
indexed by `F : Finset ι`: independently include each mode `i ∈ F` with probability `lam i` and
sample the corresponding complex projection DPP `complexProjDppLawFinset μ S e`. -/
def finiteRankMercerDppLaw
    {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    {ι : Type*} [DecidableEq ι] (μ : Measure X) (F : Finset ι)
    (lam : ι → ℝ) (e : ι → X → ℂ) : Measure (LocallyFiniteMeasure X) :=
  ∑ S ∈ F.powerset,
    ENNReal.ofReal ((∏ i ∈ S, lam i) * (∏ i ∈ F \ S, (1 - lam i))) •
      complexProjDppLawFinset μ S e

/-- Definitional unfolding of `finiteRankMercerDppLaw`. -/
theorem finiteRankMercerDppLaw_def
    {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    {ι : Type*} [DecidableEq ι] (μ : Measure X) (F : Finset ι)
    (lam : ι → ℝ) (e : ι → X → ℂ) :
    finiteRankMercerDppLaw μ F lam e =
      ∑ S ∈ F.powerset,
        ENNReal.ofReal ((∏ i ∈ S, lam i) * (∏ i ∈ F \ S, (1 - lam i))) •
          complexProjDppLawFinset μ S e := (rfl)

private lemma finset_sum_measure_apply_mf {α β : Type*} [MeasurableSpace α]
    (s : Finset β) (ν : β → Measure α) (A : Set α) :
    (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma integrable_finset_sum_measure_mf {α β E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {s : Finset β} {ν : β → Measure α} {f : α → E}
    (hf : ∀ i ∈ s, Integrable f (ν i)) : Integrable f (∑ i ∈ s, ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure_mf {α β E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset β} {ν : β → Measure α} {f : α → E}
    (hf : ∀ i ∈ s, Integrable f (ν i)) :
    ∫ x, f x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫ x, f x ∂(ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, integral_add_measure (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_measure_mf fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma ae_of_finset_sum_measure_mf {α β : Type*} [MeasurableSpace α]
    {s : Finset β} {ν : β → Measure α} {p : α → Prop}
    (hp : ∀ i ∈ s, ∀ᵐ x ∂(ν i), p x) : ∀ᵐ x ∂(∑ i ∈ s, ν i), p x := by
  rw [ae_iff]
  change (∑ i ∈ s, ν i) {x | ¬p x} = 0
  rw [finset_sum_measure_apply_mf]
  exact Finset.sum_eq_zero fun i hi ↦ ae_iff.mp (hp i hi)

private lemma bernoulli_weight_nonneg {ι : Type*} [DecidableEq ι] {F S : Finset ι}
    {lam : ι → ℝ} (hlam : ∀ i ∈ F, 0 ≤ lam i ∧ lam i ≤ 1) (hSF : S ⊆ F) :
    0 ≤ (∏ i ∈ S, lam i) * (∏ i ∈ F \ S, (1 - lam i)) :=
  mul_nonneg (Finset.prod_nonneg fun i hi ↦ (hlam i (hSF hi)).1)
    (Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hlam i (Finset.mem_sdiff.mp hi).1).2)

/-- Normalization of `finiteRankMercerDppLaw`: for eigenvalues `lam i ∈ [0, 1]` and an
`L²(μ)`-orthonormal family `e` on `F`, `finiteRankMercerDppLaw μ F lam e` is a probability
measure on `LocallyFiniteMeasure X`. -/
theorem isProbabilityMeasure_finiteRankMercerDppLaw
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} [DecidableEq ι] {μ : Measure X} [SigmaFinite μ] (F : Finset ι)
    {lam : ι → ℝ} {e : ι → X → ℂ}
    (hlam : ∀ i ∈ F, 0 ≤ lam i ∧ lam i ≤ 1)
    (he_L2 : ∀ i ∈ F, MemLp (e i) 2 μ)
    (hortho : ∀ i ∈ F, ∀ j ∈ F,
      ∫ u, starRingEnd ℂ (e i u) * e j u ∂μ = if i = j then 1 else 0) :
    IsProbabilityMeasure (finiteRankMercerDppLaw μ F lam e) := by
  refine ⟨?_⟩
  rw [finiteRankMercerDppLaw_def, finset_sum_measure_apply_mf]
  have hterm (S : Finset ι) (hS : S ∈ F.powerset) :
      (ENNReal.ofReal ((∏ i ∈ S, lam i) * (∏ i ∈ F \ S, (1 - lam i))) •
        complexProjDppLawFinset μ S e) Set.univ =
      ENNReal.ofReal ((∏ i ∈ S, lam i) * (∏ i ∈ F \ S, (1 - lam i))) := by
    have hSF : S ⊆ F := Finset.mem_powerset.mp hS
    have hprob := isProbabilityMeasure_complexProjDppLawFinset (μ := μ) S
      (fun i hi ↦ he_L2 i (hSF hi)) (fun i hi j hj ↦ hortho i (hSF hi) j (hSF hj))
    rw [smul_apply, smul_eq_mul, hprob.measure_univ, mul_one]
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg fun S hS ↦
    bernoulli_weight_nonneg hlam (Finset.mem_powerset.mp hS)]
  have hpa := Finset.prod_add (s := F) (f := lam) (g := fun i ↦ 1 - lam i)
  rw [Finset.prod_eq_one fun i _ ↦ by ring] at hpa
  rw [← hpa, ENNReal.ofReal_one]

/-- Simplicity and support localization of `finiteRankMercerDppLaw`: configurations are almost
surely simple integer-valued measures supported in any measurable set `B` outside which every
`e i` (`i ∈ F`) vanishes. -/
theorem finiteRankMercerDppLaw_simple_and_supported
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} [DecidableEq ι] {μ : Measure X} (F : Finset ι)
    {lam : ι → ℝ} {e : ι → X → ℂ} {B : Set X}
    (hB_meas : MeasurableSet B) (he_supp : ∀ i ∈ F, ∀ x, x ∉ B → e i x = 0) :
    finiteRankMercerDppLaw μ F lam e
      {η : LocallyFiniteMeasure X |
        (η : Measure X).IsIntegerValued ∧ (∀ x : X, (η : Measure X) {x} ≤ 1) ∧
          (η : Measure X) Bᶜ = 0}ᶜ = 0 := by
  rw [finiteRankMercerDppLaw_def, finset_sum_measure_apply_mf]
  refine Finset.sum_eq_zero fun S hS ↦ by
    rw [smul_apply, smul_eq_mul, complexProjDppLawFinset_simple_and_supported S hB_meas
      (fun i hi ↦ he_supp i (Finset.mem_powerset.mp hS hi)), mul_zero]

private lemma ae_simple_finiteRankMercerDppLaw
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} [DecidableEq ι] {μ : Measure X} (F : Finset ι)
    {lam : ι → ℝ} {e : ι → X → ℂ} :
    ∀ᵐ (η : LocallyFiniteMeasure X) ∂(finiteRankMercerDppLaw μ F lam e),
      (η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1 := by
  have h0 := finiteRankMercerDppLaw_simple_and_supported (μ := μ) F (lam := lam) (e := e)
    (B := Set.univ) MeasurableSet.univ (fun _ _ _ h ↦ False.elim (h trivial))
  have hsub : {η : LocallyFiniteMeasure X |
      ¬((η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1)} ⊆
    {η : LocallyFiniteMeasure X |
      (η : Measure X).IsIntegerValued ∧ (∀ x : X, (η : Measure X) {x} ≤ 1) ∧
        (η : Measure X) Set.univᶜ = 0}ᶜ := fun _ hη ⟨h1, h2, _⟩ ↦ hη ⟨h1, h2⟩
  exact ae_iff.mpr (measure_mono_null hsub h0)

private lemma integral_pgf_finiteRankMercerDppLaw_det
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} [DecidableEq ι] {μ : Measure X} [SigmaFinite μ] (F : Finset ι)
    {lam : ι → ℝ} {e : ι → X → ℂ}
    (hlam : ∀ i ∈ F, 0 ≤ lam i ∧ lam i ≤ 1)
    (he_meas : ∀ i ∈ F, Measurable (e i)) (he_L2 : ∀ i ∈ F, MemLp (e i) 2 μ)
    (hortho : ∀ i ∈ F, ∀ j ∈ F,
      ∫ u, starRingEnd ℂ (e i u) * e j u ∂μ = if i = j then 1 else 0)
    {g : X → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (hbdd : Bornology.IsBounded (Function.support g)) :
    Integrable
      (fun η : LocallyFiniteMeasure X ↦
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x))
      (finiteRankMercerDppLaw μ F lam e) ∧
    ((∫ η : LocallyFiniteMeasure X,
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x)
      ∂(finiteRankMercerDppLaw μ F lam e) : ℝ) : ℂ) =
      (1 - Matrix.of fun i j : F ↦
        (lam i.1 : ℂ) * ∫ u, (g u : ℂ) * starRingEnd ℂ (e i.1 u) * e j.1 u ∂μ).det := by
  let pgf (η : LocallyFiniteMeasure X) : ℝ :=
    ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x)
  have hint_S (S : Finset ι) (hS : S ∈ F.powerset) :
      Integrable pgf (ENNReal.ofReal ((∏ i ∈ S, lam i) * (∏ i ∈ F \ S, (1 - lam i))) •
        complexProjDppLawFinset μ S e) := by
    have hSF : S ⊆ F := Finset.mem_powerset.mp hS
    exact (integrable_pgf_complexProjDppLawFinset S
      (fun i hi ↦ he_L2 i (hSF hi))
      (fun i hi j hj ↦ hortho i (hSF hi) j (hSF hj))
      hg_meas hg_bdd hbdd).smul_measure ENNReal.ofReal_ne_top
  refine ⟨by rw [finiteRankMercerDppLaw_def]; exact integrable_finset_sum_measure_mf hint_S, ?_⟩
  rw [finiteRankMercerDppLaw_def, integral_finset_sum_measure_mf hint_S, Complex.ofReal_sum]
  have hterm (S : Finset ι) (hS : S ∈ F.powerset) :
      ((∫ η, pgf η ∂(ENNReal.ofReal ((∏ i ∈ S, lam i) * (∏ i ∈ F \ S, (1 - lam i))) •
          complexProjDppLawFinset μ S e) : ℝ) : ℂ) =
      ((∏ i ∈ S, (lam i : ℂ)) * (∏ i ∈ F \ S, (1 - (lam i : ℂ)))) *
        (1 - Matrix.of fun i j : S ↦
          ∫ u, (g u : ℂ) * starRingEnd ℂ (e i.1 u) * e j.1 u ∂μ).det := by
    have hSF : S ⊆ F := Finset.mem_powerset.mp hS
    rw [integral_smul_measure, ENNReal.toReal_ofReal (bernoulli_weight_nonneg hlam hSF),
      smul_eq_mul, Complex.ofReal_mul,
      integral_pgf_complexProjDppLawFinset S
        (fun i hi ↦ he_meas i (hSF hi)) (fun i hi ↦ he_L2 i (hSF hi))
        (fun i hi j hj ↦ hortho i (hSF hi) j (hSF hj)) hg_meas hg_bdd hbdd]
    congr 1; rw [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod]
    simp_rw [Complex.ofReal_sub, Complex.ofReal_one]
  rw [Finset.sum_congr rfl hterm]
  exact sum_bernoulli_det_one_sub_submatrix F lam
    (fun i j ↦ ∫ u, (g u : ℂ) * starRingEnd ℂ (e i u) * e j u ∂μ)

/-- **Determinantal PGF identity for `finiteRankMercerDppLaw`**: for any bounded measurable
`g : X → ℝ` with bounded support, the PGF functional is integrable and its expectation equals
`measureFredholmDetC μ (fun u v ↦ (g u : ℂ) * ∑ i ∈ F, (lam i : ℂ) * e i u * conj (e i v))`. -/
theorem integral_pgf_finiteRankMercerDppLaw
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} [DecidableEq ι] {μ : Measure X} [SigmaFinite μ] (F : Finset ι)
    {lam : ι → ℝ} {e : ι → X → ℂ}
    (hlam : ∀ i ∈ F, 0 ≤ lam i ∧ lam i ≤ 1)
    (he_meas : ∀ i ∈ F, Measurable (e i)) (he_L2 : ∀ i ∈ F, MemLp (e i) 2 μ)
    (hortho : ∀ i ∈ F, ∀ j ∈ F,
      ∫ u, starRingEnd ℂ (e i u) * e j u ∂μ = if i = j then 1 else 0)
    {g : X → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (hbdd : Bornology.IsBounded (Function.support g)) :
    Integrable
      (fun η : LocallyFiniteMeasure X ↦
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x))
      (finiteRankMercerDppLaw μ F lam e) ∧
    ((∫ η : LocallyFiniteMeasure X,
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x)
      ∂(finiteRankMercerDppLaw μ F lam e) : ℝ) : ℂ) =
      measureFredholmDetC μ
        (fun u v ↦ (g u : ℂ) * ∑ i ∈ F, (lam i : ℂ) * e i u * starRingEnd ℂ (e i v)) := by
  obtain ⟨hint, hdet⟩ := integral_pgf_finiteRankMercerDppLaw_det F hlam he_meas he_L2 hortho
    hg_meas hg_bdd hbdd
  refine ⟨hint, hdet.trans ?_⟩
  obtain ⟨C, hC⟩ := hg_bdd
  rw [show (fun u v ↦ (g u : ℂ) * ∑ i ∈ F, (lam i : ℂ) * e i u * starRingEnd ℂ (e i v)) =
      fun u v ↦ ∑ i ∈ F, ((g u : ℂ) * e i u) * ((lam i : ℂ) * starRingEnd ℂ (e i v)) by
    ext u v; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hab : ∀ i ∈ F, ∀ j ∈ F,
      Integrable (fun u ↦ ((g u : ℂ) * e i u) * ((lam j : ℂ) * starRingEnd ℂ (e j u))) μ :=
    fun i hi j hj ↦ by
      rw [show (fun u ↦ ((g u : ℂ) * e i u) * ((lam j : ℂ) * starRingEnd ℂ (e j u))) =
        fun u ↦ (lam j : ℂ) * ((g u : ℂ) * (starRingEnd ℂ (e j u) * e i u)) by ext u; ring]
      exact ((integrable_conj_mul_of_memLp_mf (he_L2 j hj) (he_L2 i hi)).bdd_mul
        (Complex.continuous_ofReal.measurable.comp hg_meas).aestronglyMeasurable
        (Eventually.of_forall fun u ↦ by simpa [Complex.norm_real] using hC u)).const_mul _
  rw [measureFredholmDetC_finset_sum_rankOne F hab, ← Matrix.det_transpose]
  congr 1; ext i j
  simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
  rw [show (fun u ↦ ((g u : ℂ) * e i.1 u) * ((lam j.1 : ℂ) * starRingEnd ℂ (e j.1 u))) =
      fun u ↦ (lam j.1 : ℂ) * ((g u : ℂ) * starRingEnd ℂ (e j.1 u) * e i.1 u) by ext u; ring,
    integral_const_mul]
  by_cases hij : i = j <;> simp [hij, eq_comm]

/-! ### 4. Factorial moments, intensity identity, and pair-event bound -/

private lemma measurable_card_inter_mf
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Set X} (hA_meas : MeasurableSet A) (hA_bdd : IsBounded A) :
    Measurable fun η : LocallyFiniteMeasure X ↦
      ((PointConfig.ofMeasure (η : Measure X)).finite_inter hA_bdd).toFinset.card := by
  rw [show (fun η : LocallyFiniteMeasure X ↦
      ((PointConfig.ofMeasure (η : Measure X)).finite_inter hA_bdd).toFinset.card) =
      (fun ω : PointConfig X ↦ (ω.pts ∩ A).ncard) ∘ PointConfig.ofMeasure ∘
        LocallyFiniteMeasure.toMeasure from funext fun η ↦
      (Set.ncard_eq_toFinset_card _
        ((PointConfig.ofMeasure (η : Measure X)).finite_inter hA_bdd)).symm]
  exact (measurable_ncard_inter_of_isBounded hA_bdd hA_meas).comp
    (PointConfig.measurable_ofMeasure.comp LocallyFiniteMeasure.measurable_toMeasure)

private lemma prod_one_sub_indicator_eq_pow {X : Type u} [Bornology X]
    (ω : PointConfig X) {A : Set X} (hA_bdd : IsBounded A) (t : ℝ)
    (hbdd : IsBounded (Function.support (A.indicator fun _ ↦ t))) :
    ∏ x ∈ (ω.finite_inter hbdd).toFinset, (1 - A.indicator (fun _ ↦ t) x) =
      (1 - t) ^ (ω.finite_inter hA_bdd).toFinset.card := by
  have hsub : (ω.finite_inter hbdd).toFinset ⊆ (ω.finite_inter hA_bdd).toFinset := fun x hx ↦ by
    rw [Set.Finite.mem_toFinset] at hx ⊢; exact ⟨hx.1, Set.support_indicator_subset hx.2⟩
  rw [Finset.prod_subset hsub]
  · rw [Finset.prod_congr rfl fun x hx ↦ by
      rw [indicator_of_mem ((Set.Finite.mem_toFinset _).mp hx).2], Finset.prod_const]
  · intro x hxA hnot
    have hns : x ∉ Function.support (A.indicator fun _ ↦ t) := fun hs ↦
      hnot ((Set.Finite.mem_toFinset _).mpr ⟨((Set.Finite.mem_toFinset _).mp hxA).1, hs⟩)
    rw [Function.notMem_support.mp hns, sub_zero]

private lemma ae_card_inter_le_finiteRankMercerDppLaw
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} [DecidableEq ι] {μ : Measure X} (F : Finset ι)
    {lam : ι → ℝ} {e : ι → X → ℂ} {A : Set X}
    (hA_meas : MeasurableSet A) (hA_bdd : IsBounded A) :
    ∀ᵐ (η : LocallyFiniteMeasure X) ∂(finiteRankMercerDppLaw μ F lam e),
      ((PointConfig.ofMeasure (η : Measure X)).finite_inter hA_bdd).toFinset.card ≤ F.card := by
  let g : X → ℝ := A.indicator fun _ ↦ (-1 : ℝ)
  have hbdd : IsBounded (Function.support g) := hA_bdd.subset Set.support_indicator_subset
  rw [finiteRankMercerDppLaw_def]
  refine ae_of_finset_sum_measure_mf fun S hS ↦ ?_
  have hae := ae_abs_pgf_le_complexProjDppLawFinset (μ := μ) (e := e) (C := (1 : ℝ)) S
    (measurable_const.indicator hA_meas) (fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]) hbdd
  refine (Measure.ae_smul_measure hae _).mono fun η hη ↦ ?_
  rw [prod_one_sub_indicator_eq_pow _ hA_bdd (-1) hbdd] at hη
  norm_num at hη
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
    (hη.trans (pow_le_pow_right₀ (by norm_num) (Finset.card_le_card (Finset.mem_powerset.mp hS))))

private lemma integral_choose_card_eq_sum_minors
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} [DecidableEq ι] {μ : Measure X} [SigmaFinite μ] (F : Finset ι)
    {lam : ι → ℝ} {e : ι → X → ℂ}
    (hlam : ∀ i ∈ F, 0 ≤ lam i ∧ lam i ≤ 1)
    (he_meas : ∀ i ∈ F, Measurable (e i)) (he_L2 : ∀ i ∈ F, MemLp (e i) 2 μ)
    (hortho : ∀ i ∈ F, ∀ j ∈ F,
      ∫ u, starRingEnd ℂ (e i u) * e j u ∂μ = if i = j then 1 else 0)
    {A : Set X} (hA_meas : MeasurableSet A) (hA_bdd : IsBounded A) (k : ℕ)
    (hk : k ≤ F.card) :
    ((∫ η : LocallyFiniteMeasure X,
        (Nat.choose ((PointConfig.ofMeasure (η : Measure X)).finite_inter hA_bdd).toFinset.card k :
          ℝ) ∂(finiteRankMercerDppLaw μ F lam e) : ℝ) : ℂ) =
      ∑ S ∈ (Finset.univ : Finset F).powersetCard k,
        ((Matrix.of fun i j : F ↦
            (lam i.1 : ℂ) * ∫ u in A, starRingEnd ℂ (e i.1 u) * e j.1 u ∂μ).submatrix
          (Subtype.val : S → F) (Subtype.val : S → F)).det := by
  let P := finiteRankMercerDppLaw μ F lam e
  have _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_finiteRankMercerDppLaw F hlam he_L2 hortho
  let N : LocallyFiniteMeasure X → ℕ := fun η ↦
    ((PointConfig.ofMeasure (η : Measure X)).finite_inter hA_bdd).toFinset.card
  have hN_ae_le : ∀ᵐ η ∂P, N η ≤ F.card :=
    ae_card_inter_le_finiteRankMercerDppLaw F hA_meas hA_bdd
  have hint_choose (j : ℕ) : Integrable (fun η : LocallyFiniteMeasure X ↦ (Nat.choose (N η) j : ℝ))
      P :=
    (integrable_const ((Nat.choose F.card j : ℕ) : ℝ)).mono'
      ((Measurable.of_discrete (f := fun n : ℕ ↦ (Nat.choose n j : ℝ))).comp
        (measurable_card_inter_mf hA_meas hA_bdd)).aestronglyMeasurable
      (hN_ae_le.mono fun _ hη ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast Nat.choose_le_choose j hη)
  let H : Matrix F F ℂ := Matrix.of fun i j : F ↦
    (lam i.1 : ℂ) * ∫ u in A, starRingEnd ℂ (e i.1 u) * e j.1 u ∂μ
  let lhsC : ℕ → ℂ := fun j ↦ ((∫ η, (Nat.choose (N η) j : ℝ) ∂P : ℝ) : ℂ)
  let rhsC : ℕ → ℂ := fun j ↦ ∑ S ∈ (Finset.univ : Finset F).powersetCard j,
    (H.submatrix (Subtype.val : S → F) (Subtype.val : S → F)).det
  let mkPoly (c : ℕ → ℂ) : ℂ[X] := ∑ j ∈ Finset.range (F.card + 1),
    Polynomial.C (c j) * (-Polynomial.X) ^ j
  have heval_sum (c : ℕ → ℂ) (z : ℂ) :
      Polynomial.eval z (mkPoly c) = ∑ j ∈ Finset.range (F.card + 1), c j * (-z) ^ j := by
    change Polynomial.evalRingHom z _ = _
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have heval_eq (t : ℝ) : Polynomial.eval (t : ℂ) (mkPoly lhsC) =
      Polynomial.eval (t : ℂ) (mkPoly rhsC) := by
    let g_t : X → ℝ := A.indicator fun _ ↦ t
    have hgt_supp : IsBounded (Function.support g_t) := hA_bdd.subset Set.support_indicator_subset
    have hpgf := (integral_pgf_finiteRankMercerDppLaw_det F hlam he_meas he_L2 hortho
      (measurable_const.indicator hA_meas)
      ⟨|t|, fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]⟩ hgt_supp).2
    have hlhs_t : Polynomial.eval (t : ℂ) (mkPoly lhsC) =
        ((∫ η : LocallyFiniteMeasure X,
          ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hgt_supp).toFinset,
            (1 - g_t x) ∂P : ℝ) : ℂ) := by
      rw [heval_sum lhsC (t : ℂ), show ∑ j ∈ Finset.range (F.card + 1), lhsC j * (-(t : ℂ)) ^ j =
          ((∫ η, ∑ j ∈ Finset.range (F.card + 1), (Nat.choose (N η) j : ℝ) * (-t) ^ j ∂P :
            ℝ) : ℂ) by
        rw [integral_finsetSum _ fun j _ ↦ (hint_choose j).mul_const _, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [lhsC]
        rw [integral_mul_const, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg]]
      congr 1; refine integral_congr_ae (hN_ae_le.mono fun η hη ↦ ?_)
      dsimp only
      rw [prod_one_sub_indicator_eq_pow _ hA_bdd t hgt_supp]
      have hbin : (1 - t) ^ N η = ∑ j ∈ Finset.range (N η + 1),
          (Nat.choose (N η) j : ℝ) * (-t) ^ j := by
        rw [sub_eq_add_neg, add_comm, add_pow]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
      rw [hbin]
      refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hη)) fun j _ hj ↦ ?_).symm
      rw [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le hj), Nat.cast_zero, zero_mul]
    have hrhs_t : Polynomial.eval (t : ℂ) (mkPoly rhsC) =
        (1 - Matrix.of fun i j : F ↦
          (lam i.1 : ℂ) * ∫ u, (g_t u : ℂ) * starRingEnd ℂ (e i.1 u) * e j.1 u ∂μ).det := by
      have hmat_t : (Matrix.of fun i j : F ↦
          (lam i.1 : ℂ) * ∫ u, (g_t u : ℂ) * starRingEnd ℂ (e i.1 u) * e j.1 u ∂μ) =
          (t : ℂ) • H := by
        ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, H]
        rw [show (fun u ↦ (g_t u : ℂ) * starRingEnd ℂ (e i.1 u) * e j.1 u) =
            A.indicator (fun u ↦ (t : ℂ) * (starRingEnd ℂ (e i.1 u) * e j.1 u)) by
          ext u; dsimp only [g_t]; by_cases hu : u ∈ A <;> simp [hu, mul_assoc],
          integral_indicator hA_meas, integral_const_mul]; ring
      have hpart : (Finset.univ : Finset (Finset F)) =
          (Finset.range (F.card + 1)).biUnion fun j ↦ (Finset.univ : Finset F).powersetCard j := by
        ext S
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
          Finset.subset_univ, true_and, true_iff]
        exact ⟨S.card, Nat.lt_succ_of_le (by simpa [Fintype.card_coe] using Finset.card_le_univ S),
          rfl⟩
      rw [hmat_t, det_one_sub_eq_sum_minors, heval_sum rhsC (t : ℂ), hpart, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [rhsC]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hsub : (((t : ℂ) • H).submatrix (Subtype.val : S → F) (Subtype.val : S → F)) =
            (t : ℂ) • (H.submatrix (Subtype.val : S → F) (Subtype.val : S → F)) := rfl
        rw [hsub, Matrix.det_smul, Fintype.card_coe, (Finset.mem_powersetCard.mp hS).2,
          show (-(t : ℂ)) ^ j = (-1 : ℂ) ^ j * (t : ℂ) ^ j by rw [neg_eq_neg_one_mul, mul_pow]]
        ring
      · intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro S hS₁ hS₂
        exact hne ((Finset.mem_powersetCard.mp hS₁).2.symm.trans (Finset.mem_powersetCard.mp hS₂).2)
    rw [hlhs_t, hrhs_t]; exact hpgf
  have hpq : mkPoly lhsC = mkPoly rhsC := Polynomial.eq_of_infinite_eval_eq _ _ <|
    (Set.infinite_range_of_injective Complex.ofReal_injective).mono
      (by rintro _ ⟨t, rfl⟩; exact heval_eq t)
  have hcoeff_form (c : ℕ → ℂ) : (mkPoly c).coeff k = c k * (-1 : ℂ) ^ k := by
    change Polynomial.lcoeff ℂ k _ = _
    rw [map_sum, Finset.sum_eq_single k]
    · simp only [Polynomial.lcoeff_apply]
      rw [neg_eq_neg_one_mul, mul_pow, ← mul_assoc, ← map_one Polynomial.C, ← map_neg Polynomial.C,
        ← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]; simp
    · intro j _ hjk
      simp only [Polynomial.lcoeff_apply]
      rw [neg_eq_neg_one_mul, mul_pow, ← mul_assoc, ← map_one Polynomial.C, ← map_neg Polynomial.C,
        ← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hjk]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  have hcoeff := congrArg (fun r : ℂ[X] ↦ r.coeff k) hpq
  rw [hcoeff_form lhsC, hcoeff_form rhsC] at hcoeff
  exact mul_right_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℂ) ≠ 0)) hcoeff

/-- **First-moment intensity identity for `finiteRankMercerDppLaw`**: for any bounded measurable
set `A`, the expected count `∫⁻ η, (η : Measure X) A ∂(finiteRankMercerDppLaw μ F lam e)` equals
`ENNReal.ofReal (∫ x in A, ∑ i ∈ F, lam i * ‖e i x‖ ^ 2 ∂μ)`. -/
theorem lintegral_measure_eq_finiteRankMercerDppLaw
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} [DecidableEq ι] {μ : Measure X} [SigmaFinite μ] (F : Finset ι)
    {lam : ι → ℝ} {e : ι → X → ℂ}
    (hlam : ∀ i ∈ F, 0 ≤ lam i ∧ lam i ≤ 1)
    (he_meas : ∀ i ∈ F, Measurable (e i)) (he_L2 : ∀ i ∈ F, MemLp (e i) 2 μ)
    (hortho : ∀ i ∈ F, ∀ j ∈ F,
      ∫ u, starRingEnd ℂ (e i u) * e j u ∂μ = if i = j then 1 else 0)
    {A : Set X} (hA_meas : MeasurableSet A) (hA_bdd : IsBounded A) :
    ∫⁻ η : LocallyFiniteMeasure X, (η : Measure X) A ∂(finiteRankMercerDppLaw μ F lam e) =
      ENNReal.ofReal (∫ x in A, ∑ i ∈ F, lam i * ‖e i x‖ ^ 2 ∂μ) := by
  let P := finiteRankMercerDppLaw μ F lam e
  let N : LocallyFiniteMeasure X → ℕ := fun η ↦
    ((PointConfig.ofMeasure (η : Measure X)).finite_inter hA_bdd).toFinset.card
  have hae_eq : (fun η : LocallyFiniteMeasure X ↦ (η : Measure X) A) =ᵐ[P]
      fun η : LocallyFiniteMeasure X ↦ ENNReal.ofReal (N η : ℝ) := by
    filter_upwards [ae_simple_finiteRankMercerDppLaw (μ := μ) F (lam := lam) (e := e)]
      with η ⟨hint, hsimp⟩
    rw [← PointConfig.toMeasure_ofMeasure hint hsimp, PointConfig.toMeasure_apply _ hA_meas]
    have hfin := (PointConfig.ofMeasure (η : Measure X)).finite_inter hA_bdd
    rw [← hfin.cast_ncard_eq, Set.ncard_eq_toFinset_card _ hfin, ENat.toENNReal_coe,
      ENNReal.ofReal_natCast]
  rw [lintegral_congr_ae hae_eq]
  have hN_ae_le : ∀ᵐ η ∂P, N η ≤ F.card :=
    ae_card_inter_le_finiteRankMercerDppLaw F hA_meas hA_bdd
  by_cases hF : F = ∅
  · subst hF
    have hN0 : (fun η : LocallyFiniteMeasure X ↦ ENNReal.ofReal (N η : ℝ)) =ᵐ[P] fun _ ↦ 0 :=
      hN_ae_le.mono fun _ hη ↦ by simp [Nat.eq_zero_of_le_zero hη]
    rw [lintegral_congr_ae hN0, lintegral_zero]; simp
  · have hF_pos : 1 ≤ F.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hF)
    have _ : IsProbabilityMeasure P :=
      isProbabilityMeasure_finiteRankMercerDppLaw F hlam he_L2 hortho
    have hint_N : Integrable (fun η ↦ (N η : ℝ)) P :=
      (integrable_const (F.card : ℝ)).mono'
        ((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
          (measurable_card_inter_mf hA_meas hA_bdd)).aestronglyMeasurable
        (hN_ae_le.mono fun _ hη ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hη)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_N
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
    congr 1; apply Complex.ofReal_injective
    have h1 := integral_choose_card_eq_sum_minors F hlam he_meas he_L2 hortho
      hA_meas hA_bdd 1 hF_pos
    simp only [Nat.choose_one_right] at h1
    rw [h1]
    let H : Matrix F F ℂ := Matrix.of fun i j : F ↦
      (lam i.1 : ℂ) * ∫ u in A, starRingEnd ℂ (e i.1 u) * e j.1 u ∂μ
    have hsum1 : ∑ S ∈ (Finset.univ : Finset F).powersetCard 1,
        (H.submatrix (Subtype.val : S → F) (Subtype.val : S → F)).det = ∑ i : F, H i i := by
      rw [Finset.powersetCard_one, Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let _ : Unique ({i} : Finset F) :=
        { default := ⟨i, Finset.mem_singleton_self i⟩
          uniq := fun ⟨x, hx⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hx) }
      rw [Matrix.det_unique]; rfl
    rw [hsum1]; simp only [H, Matrix.of_apply]
    rw [Finset.sum_coe_sort F (fun i ↦
      (lam i : ℂ) * ∫ u in A, starRingEnd ℂ (e i u) * e i u ∂μ)]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum F fun i hi ↦
        ((integrable_conj_mul_of_memLp_mf (he_L2 i hi) (he_L2 i hi)).const_mul _).integrableOn,
      show (fun a : X ↦ ∑ i ∈ F, (lam i : ℂ) * (starRingEnd ℂ (e i a) * e i a)) =
        fun a ↦ ((∑ i ∈ F, lam i * ‖e i a‖ ^ 2 : ℝ) : ℂ) from funext fun a ↦ by
          rw [Complex.ofReal_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Complex.ofReal_mul, Complex.ofReal_pow, mul_comm (starRingEnd ℂ (e i a)),
              Complex.mul_conj']]
    exact integral_ofReal (𝕜 := ℂ)

private lemma integrableOn_prod_rankOne_mf {X : Type u} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {U : Set X} {a b c d : X → ℂ} {s t : ℂ}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (hc : MemLp c 2 μ) (hd : MemLp d 2 μ) :
    IntegrableOn (fun p : X × X ↦
      (s * a p.1 * starRingEnd ℂ (b p.1)) * (t * c p.2 * starRingEnd ℂ (d p.2)))
      (U ×ˢ U) (μ.prod μ) := by
  change Integrable _ ((μ.prod μ).restrict (U ×ˢ U))
  rw [← Measure.prod_restrict]
  exact ((((integrable_conj_mul_of_memLp_mf hb ha).const_mul s).integrableOn).mul_prod
    (((integrable_conj_mul_of_memLp_mf hd hc).const_mul t).integrableOn)).congr
    (Eventually.of_forall fun _ ↦ by ring)

/-- **Second-factorial-moment pair-event bound for `finiteRankMercerDppLaw`**: for any bounded
measurable set `U`, the probability that `U` contains more than one point is bounded above by half
the `U × U` integral of `Re (K_F(u, u) K_F(v, v) - K_F(u, v) K_F(v, u))`. -/
theorem measure_one_lt_le_second_factorial_finiteRankMercerDppLaw
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} [DecidableEq ι] {μ : Measure X} [SigmaFinite μ] (F : Finset ι)
    {lam : ι → ℝ} {e : ι → X → ℂ}
    (hlam : ∀ i ∈ F, 0 ≤ lam i ∧ lam i ≤ 1)
    (he_meas : ∀ i ∈ F, Measurable (e i)) (he_L2 : ∀ i ∈ F, MemLp (e i) 2 μ)
    (hortho : ∀ i ∈ F, ∀ j ∈ F,
      ∫ u, starRingEnd ℂ (e i u) * e j u ∂μ = if i = j then 1 else 0)
    {U : Set X} (hU_meas : MeasurableSet U) (hU_bdd : IsBounded U) :
    let K_F : X → X → ℂ := fun u v ↦ ∑ i ∈ F, (lam i : ℂ) * e i u * starRingEnd ℂ (e i v)
    (finiteRankMercerDppLaw μ F lam e) {η : LocallyFiniteMeasure X | 1 < (η : Measure X) U} ≤
      ENNReal.ofReal ((1 / 2 : ℝ) *
        ∫ p in U ×ˢ U, (K_F p.1 p.1 * K_F p.2 p.2 - K_F p.1 p.2 * K_F p.2 p.1).re
          ∂(μ.prod μ)) := by
  intro K_F
  let P := finiteRankMercerDppLaw μ F lam e
  let N : LocallyFiniteMeasure X → ℕ := fun η ↦
    ((PointConfig.ofMeasure (η : Measure X)).finite_inter hU_bdd).toFinset.card
  have hN_ae_le : ∀ᵐ η ∂P, N η ≤ F.card :=
    ae_card_inter_le_finiteRankMercerDppLaw F hU_meas hU_bdd
  have _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_finiteRankMercerDppLaw F hlam he_L2 hortho
  have hmeas_event : MeasurableSet {η : LocallyFiniteMeasure X | 1 < (η : Measure X) U} :=
    measurableSet_lt measurable_const
      ((Measure.measurable_coe hU_meas).comp LocallyFiniteMeasure.measurable_toMeasure)
  have hle_lint : P {η : LocallyFiniteMeasure X | 1 < (η : Measure X) U} ≤
      ∫⁻ η, ENNReal.ofReal (Nat.choose (N η) 2 : ℝ) ∂P := by
    rw [← lintegral_indicator_one hmeas_event]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_simple_finiteRankMercerDppLaw (μ := μ) F (lam := lam) (e := e)]
      with η ⟨hint, hsimp⟩
    by_cases hgt : 1 < (η : Measure X) U
    · rw [indicator_of_mem hgt, Pi.one_apply, ← ENNReal.ofReal_one]
      rw [← PointConfig.toMeasure_ofMeasure hint hsimp,
        PointConfig.toMeasure_apply _ hU_meas] at hgt
      have hfin := (PointConfig.ofMeasure (η : Measure X)).finite_inter hU_bdd
      rw [← hfin.cast_ncard_eq, Set.ncard_eq_toFinset_card _ hfin, ENat.toENNReal_coe] at hgt
      have hN_ge2 : 2 ≤ N η := by
        have h1lt : 1 < N η := by exact_mod_cast hgt
        omega
      exact ENNReal.ofReal_le_ofReal (by exact_mod_cast (show 1 ≤ Nat.choose (N η) 2 by
        simpa using Nat.choose_le_choose 2 hN_ge2))
    · rw [indicator_of_notMem hgt]; exact bot_le
  have hint_ch2 : Integrable (fun η ↦ (Nat.choose (N η) 2 : ℝ)) P :=
    (integrable_const ((Nat.choose F.card 2 : ℕ) : ℝ)).mono'
      ((Measurable.of_discrete (f := fun n : ℕ ↦ (Nat.choose n 2 : ℝ))).comp
        (measurable_card_inter_mf hU_meas hU_bdd)).aestronglyMeasurable
      (hN_ae_le.mono fun _ hη ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast Nat.choose_le_choose 2 hη)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_ch2
    (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)] at hle_lint
  refine hle_lint.trans_eq ?_; congr 1
  have hK_expand (p : X × X) :
      K_F p.1 p.1 * K_F p.2 p.2 - K_F p.1 p.2 * K_F p.2 p.1 =
        ∑ i ∈ F, ∑ j ∈ F,
          (((lam i : ℂ) * e i p.1 * starRingEnd ℂ (e i p.1)) *
              ((lam j : ℂ) * e j p.2 * starRingEnd ℂ (e j p.2)) -
            ((lam i : ℂ) * e i p.1 * starRingEnd ℂ (e j p.1)) *
              ((lam j : ℂ) * e j p.2 * starRingEnd ℂ (e i p.2))) := by
    dsimp only [K_F]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint_pair (i : ι) (hi : i ∈ F) (j : ι) (hj : j ∈ F) :
      IntegrableOn (fun p : X × X ↦
        ((lam i : ℂ) * e i p.1 * starRingEnd ℂ (e i p.1)) *
          ((lam j : ℂ) * e j p.2 * starRingEnd ℂ (e j p.2)) -
        ((lam i : ℂ) * e i p.1 * starRingEnd ℂ (e j p.1)) *
          ((lam j : ℂ) * e j p.2 * starRingEnd ℂ (e i p.2))) (U ×ˢ U) (μ.prod μ) :=
    (integrableOn_prod_rankOne_mf (he_L2 i hi) (he_L2 i hi) (he_L2 j hj) (he_L2 j hj)).sub
      (integrableOn_prod_rankOne_mf (he_L2 i hi) (he_L2 j hj) (he_L2 j hj) (he_L2 i hi))
  have hK_int : IntegrableOn
      (fun p : X × X ↦ K_F p.1 p.1 * K_F p.2 p.2 - K_F p.1 p.2 * K_F p.2 p.1)
      (U ×ˢ U) (μ.prod μ) := by
    rw [show (fun p : X × X ↦ K_F p.1 p.1 * K_F p.2 p.2 - K_F p.1 p.2 * K_F p.2 p.1) = _ from
      funext hK_expand]
    exact integrable_finsetSum F fun i hi ↦ integrable_finsetSum F fun j hj ↦ hint_pair i hi j hj
  let H : Matrix F F ℂ := Matrix.of fun i j : F ↦
    (lam i.1 : ℂ) * ∫ u in U, starRingEnd ℂ (e i.1 u) * e j.1 u ∂μ
  have hsum_prod :
      ∫ p in U ×ˢ U, (K_F p.1 p.1 * K_F p.2 p.2 - K_F p.1 p.2 * K_F p.2 p.1) ∂(μ.prod μ) =
        ∑ i : F, ∑ j : F, (H i i * H j j - H i j * H j i) := by
    rw [show (fun p : X × X ↦ K_F p.1 p.1 * K_F p.2 p.2 - K_F p.1 p.2 * K_F p.2 p.1) = _ from
      funext hK_expand,
      integral_finsetSum F fun i hi ↦ integrable_finsetSum F fun j hj ↦ hint_pair i hi j hj,
      ← Finset.sum_coe_sort F]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum F fun j hj ↦ hint_pair i.1 i.2 j hj, ← Finset.sum_coe_sort F]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_sub
        (integrableOn_prod_rankOne_mf (he_L2 i.1 i.2) (he_L2 i.1 i.2) (he_L2 j.1 j.2)
          (he_L2 j.1 j.2))
        (integrableOn_prod_rankOne_mf (he_L2 i.1 i.2) (he_L2 j.1 j.2) (he_L2 j.1 j.2)
          (he_L2 i.1 i.2)),
      setIntegral_prod_mul (fun u ↦ (lam i.1 : ℂ) * e i.1 u * starRingEnd ℂ (e i.1 u))
        (fun v ↦ (lam j.1 : ℂ) * e j.1 v * starRingEnd ℂ (e j.1 v)) U U,
      setIntegral_prod_mul (fun u ↦ (lam i.1 : ℂ) * e i.1 u * starRingEnd ℂ (e j.1 u))
        (fun v ↦ (lam j.1 : ℂ) * e j.1 v * starRingEnd ℂ (e i.1 v)) U U]
    simp only [H, Matrix.of_apply]
    have hmul (a b : ι) (c : ℂ) : ∫ u in U, c * e a u * starRingEnd ℂ (e b u) ∂μ =
        c * ∫ u in U, starRingEnd ℂ (e b u) * e a u ∂μ := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun hU_meas fun _ _ ↦ by ring
    rw [hmul i.1 i.1 (lam i.1 : ℂ), hmul j.1 j.1 (lam j.1 : ℂ),
      hmul i.1 j.1 (lam i.1 : ℂ), hmul j.1 i.1 (lam j.1 : ℂ)]; ring
  have h2minors : 2 * ∑ S ∈ (Finset.univ : Finset F).powersetCard 2,
        (H.submatrix (Subtype.val : S → F) (Subtype.val : S → F)).det =
      ∑ i : F, ∑ j : F, (H i i * H j j - H i j * H j i) := by
    rw [← Finset.sum_product',
      (Finset.sum_filter_of_ne (p := fun p : F × F ↦ p.1 ≠ p.2) fun p _ hne heq ↦
        hne (by rw [heq, sub_self])).symm,
      ← Finset.sum_fiberwise_of_maps_to (g := fun p : F × F ↦ ({p.1, p.2} : Finset F))
        (t := (Finset.univ : Finset F).powersetCard 2) fun p hp ↦
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
            Finset.card_pair (Finset.mem_filter.mp hp).2⟩, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
    have hfib : (((Finset.univ : Finset F) ×ˢ (Finset.univ : Finset F)).filter
        (fun p ↦ p.1 ≠ p.2)).filter (fun p ↦ ({p.1, p.2} : Finset F) = {a, b}) =
        {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨hxy, hset⟩ ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        first | exact ⟨hab, rfl⟩ | exact ⟨hab.symm, Finset.pair_comm x y⟩⟩
      have hx : x ∈ ({a, b} : Finset F) := hset ▸ Finset.mem_insert_self x {y}
      have hy : y ∈ ({a, b} : Finset F) :=
        hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact (hxy rfl).elim
        · exact Or.inl ⟨rfl, Finset.mem_singleton.mp hy'⟩
      · obtain rfl : x = b := Finset.mem_singleton.mp hx'
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hxy (Finset.mem_singleton.mp hy').symm).elim
    let e2 : Fin 2 ≃ ({a, b} : Finset F) :=
      { toFun := fun k ↦ if k = 0 then ⟨a, Finset.mem_insert_self a {b}⟩
          else ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
        invFun := fun x ↦ if x.1 = a then 0 else 1
        left_inv := fun k ↦ by fin_cases k <;> simp [hab.symm]
        right_inv := fun ⟨x, hx⟩ ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · simp
          · obtain rfl : x = b := Finset.mem_singleton.mp hx'; simp [hab.symm] }
    rw [hfib, Finset.sum_pair (fun h ↦ hab (congrArg Prod.fst h)),
      ← Matrix.det_reindex_self e2.symm, Matrix.det_fin_two]; simp [e2]; ring
  have hre_eq : (∫ η, (Nat.choose (N η) 2 : ℝ) ∂P) =
      ((1 / 2 : ℂ) * ∫ p in U ×ˢ U, (K_F p.1 p.1 * K_F p.2 p.2 - K_F p.1 p.2 * K_F p.2 p.1)
        ∂(μ.prod μ)).re := by
    rw [hsum_prod, ← h2minors, ← mul_assoc, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_mul]
    by_cases hF2 : 2 ≤ F.card
    · rw [← integral_choose_card_eq_sum_minors F hlam he_meas he_L2 hortho hU_meas hU_bdd 2 hF2,
        Complex.ofReal_re]
    · push Not at hF2
      rw [Finset.powersetCard_eq_empty.mpr (by simpa [Fintype.card_coe] using hF2),
        Finset.sum_empty, Complex.zero_re]
      exact integral_eq_zero_of_ae (hN_ae_le.mono fun _ hη ↦ by
        simp [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt hη hF2)])
  have hre_int :
      (∫ p in U ×ˢ U, (K_F p.1 p.1 * K_F p.2 p.2 - K_F p.1 p.2 * K_F p.2 p.1).re ∂(μ.prod μ)) =
        (∫ p in U ×ˢ U, (K_F p.1 p.1 * K_F p.2 p.2 - K_F p.1 p.2 * K_F p.2 p.1)
          ∂(μ.prod μ)).re :=
    Complex.reCLM.integral_comp_comm hK_int
  rw [hre_eq, hre_int, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]

/-! ### 5. Exponential Laplace functional bound -/

section ExponentialBound

open scoped ComplexOrder

private lemma re_det_one_add_le_exp_re_trace_of_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M.PosSemidef) :
    ((1 + M).det).re ≤ Real.exp M.trace.re := by
  let U : Matrix α α ℂ := (hM.1.eigenvectorUnitary : Matrix α α ℂ)
  let D : Matrix α α ℂ := Matrix.diagonal (fun i : α ↦ (hM.1.eigenvalues i : ℂ))
  have hspec : M = U * D * Uᴴ := by
    have hs := hM.1.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hs; exact hs
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.1.eigenvectorUnitary
  have hdet_eq : (1 + M).det = ∏ i : α, ((1 + hM.1.eigenvalues i : ℝ) : ℂ) := by
    rw [show (1 : Matrix α α ℂ) + M = U * (1 + D) * Uᴴ by
        rw [hspec, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hUU],
      Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUU,
      Matrix.det_one, one_mul,
      show (1 : Matrix α α ℂ) + D = Matrix.diagonal fun i : α ↦
        ((1 + hM.1.eigenvalues i : ℝ) : ℂ) by
          ext i j; by_cases hij : i = j <;> simp [D, hij],
      Matrix.det_diagonal]
  rw [hdet_eq, ← Complex.ofReal_prod, Complex.ofReal_re,
    show M.trace.re = ∑ i : α, hM.1.eigenvalues i by
      rw [hM.1.trace_eq_sum_eigenvalues, Complex.re_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Complex.ofReal_re _,
    Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ ↦ by linarith [hM.eigenvalues_nonneg i])
    (fun i _ ↦ by linarith [Real.add_one_le_exp (hM.1.eigenvalues i)])

/-- **Exponential Laplace functional upper bound for `finiteRankMercerDppLaw`**: for any
nonnegative compactly supported continuous function `f : C_c(X, ℝ)`,
`E[exp(∫ f dη)] ≤ exp(∫ (exp(f(x)) - 1) · ∑_{i ∈ F} lam_i ‖e_i(x)‖^2 dμ(x))`. -/
theorem lintegral_exp_integral_le_finiteRankMercerDppLaw
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} [DecidableEq ι] {μ : Measure X} [SigmaFinite μ] (F : Finset ι)
    {lam : ι → ℝ} {e : ι → X → ℂ}
    (hlam : ∀ i ∈ F, 0 ≤ lam i ∧ lam i ≤ 1)
    (he_meas : ∀ i ∈ F, Measurable (e i)) (he_L2 : ∀ i ∈ F, MemLp (e i) 2 μ)
    (hortho : ∀ i ∈ F, ∀ j ∈ F,
      ∫ u, starRingEnd ℂ (e i u) * e j u ∂μ = if i = j then 1 else 0)
    (f : C_c(X, ℝ)) (hf_nn : ∀ x, 0 ≤ f x) :
    ∫⁻ η : LocallyFiniteMeasure X, ENNReal.ofReal (Real.exp (∫ x, f x ∂(η : Measure X)))
      ∂(finiteRankMercerDppLaw μ F lam e) ≤
      ENNReal.ofReal (Real.exp (∫ x, (Real.exp (f x) - 1) *
        (∑ i ∈ F, lam i * ‖e i x‖ ^ 2) ∂μ)) := by
  let P := finiteRankMercerDppLaw μ F lam e
  let w : X → ℝ := fun x ↦ Real.exp (f x) - 1
  let g : X → ℝ := fun x ↦ -w x
  have hw_nn (x : X) : 0 ≤ w x := sub_nonneg.mpr (Real.one_le_exp (hf_nn x))
  have hw_cont : Continuous w := (Real.continuous_exp.comp f.continuous).sub continuous_const
  have hg_cont : Continuous g := hw_cont.neg
  have hsupp_eq : Function.support g = Function.support f := by
    ext x
    simp only [Function.mem_support, ne_eq, g, w, neg_eq_zero, sub_eq_zero, Real.exp_eq_one_iff]
  have hsupp_sub : Function.support g ⊆ tsupport f := hsupp_eq ▸ subset_tsupport f
  have hbdd : IsBounded (Function.support g) :=
    f.hasCompactSupport.isCompact.isBounded.subset hsupp_sub
  have hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C := by
    obtain ⟨C, hC⟩ := hg_cont.bounded_above_of_compact_support
      (HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport.isCompact hsupp_sub)
    exact ⟨C, fun x ↦ by simpa [Real.norm_eq_abs] using hC x⟩
  have hf_meas : Measurable (f : X → ℝ) := f.continuous.measurable
  have hae_exp :
      (fun η : LocallyFiniteMeasure X ↦ ENNReal.ofReal (Real.exp (∫ x, f x ∂(η : Measure X)))) =ᵐ[P]
        fun η : LocallyFiniteMeasure X ↦ ENNReal.ofReal
          (∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset,
            (1 - g x)) := by
    filter_upwards [ae_simple_finiteRankMercerDppLaw (μ := μ) F (lam := lam) (e := e)]
      with η ⟨hint, hsimp⟩
    congr 1
    let ω := PointConfig.ofMeasure (η : Measure X)
    have hto : ω.toMeasure = (η : Measure X) := PointConfig.toMeasure_ofMeasure hint hsimp
    rw [← hto, PointConfig.integral_toMeasure ω hf_meas
      (by rw [hto]; exact f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)]
    let S_η : Finset X := (ω.finite_inter hbdd).toFinset
    let emb : S_η ↪ ω.pts :=
      ⟨fun x : S_η ↦ ⟨x.1, ((Set.Finite.mem_toFinset (ω.finite_inter hbdd)).mp x.2).1⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ω.pts → X) h)⟩
    have htsum : (∑' x : ω.pts, f x.1) = ∑ x ∈ S_η, f x := by
      rw [tsum_eq_sum (s := S_η.attach.map emb) fun x hx ↦ by
        by_contra hfx; apply hx
        exact Finset.mem_map.mpr ⟨⟨x.1, (Set.Finite.mem_toFinset (ω.finite_inter hbdd)).mpr
          ⟨x.2, hsupp_eq ▸ hfx⟩⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩, Finset.sum_map]
      exact (Finset.sum_congr rfl fun _ _ ↦ rfl).trans (Finset.sum_attach S_η fun x ↦ f x)
    rw [htsum, Real.exp_sum]
    exact Finset.prod_congr (by ext x; simp [S_η, ω]) fun x _ ↦ by simp [g, w]
  obtain ⟨hint_pgf, hdet_pgf⟩ := integral_pgf_finiteRankMercerDppLaw_det F hlam he_meas he_L2 hortho
    hg_cont.measurable hg_bdd hbdd
  rw [lintegral_congr_ae hae_exp, ← ofReal_integral_eq_lintegral_ofReal hint_pgf
    (Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun x _ ↦ by
      rw [show 1 - g x = Real.exp (f x) by simp [g, w]]; exact (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  let H : Matrix F F ℂ := Matrix.of fun i j : F ↦
    ∫ u, (w u : ℂ) * starRingEnd ℂ (e i.1 u) * e j.1 u ∂μ
  let D : Matrix F F ℂ := Matrix.diagonal fun i : F ↦ (lam i.1 : ℂ)
  let D_s : Matrix F F ℂ := Matrix.diagonal fun i : F ↦ (Real.sqrt (lam i.1) : ℂ)
  let M : Matrix F F ℂ := D_s * H * D_s
  have hdet_M : ((∫ η : LocallyFiniteMeasure X,
      ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x)
      ∂P : ℝ) : ℂ) = (1 + M).det := by
    have h1sub : (1 - Matrix.of fun i j : F ↦
        (lam i.1 : ℂ) * ∫ u, (g u : ℂ) * starRingEnd ℂ (e i.1 u) * e j.1 u ∂μ) = 1 + D * H := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
        Matrix.diagonal_mul, D, H]
      rw [show ∫ u, (g u : ℂ) * starRingEnd ℂ (e i.1 u) * e j.1 u ∂μ =
        -(∫ u, (w u : ℂ) * starRingEnd ℂ (e i.1 u) * e j.1 u ∂μ) by
          rw [← integral_neg]; congr 1; ext u; simp [g]]; ring
    have hD_sq : D = D_s * D_s := by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [D, D_s, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
          ← Complex.ofReal_mul, Real.mul_self_sqrt (hlam i.1 i.2).1]
      · simp [D, D_s, hij]
    rw [hdet_pgf, h1sub, hD_sq, Matrix.mul_assoc, Matrix.det_one_add_mul_comm D_s (D_s * H)]
  obtain ⟨C, hC⟩ := hg_bdd
  have hint_w (i j : F) : Integrable (fun u ↦ (w u : ℂ) * starRingEnd ℂ (e i.1 u) * e j.1 u) μ := by
    rw [show (fun u ↦ (w u : ℂ) * starRingEnd ℂ (e i.1 u) * e j.1 u) =
      fun u ↦ (w u : ℂ) * (starRingEnd ℂ (e i.1 u) * e j.1 u) by ext u; ring]
    exact (integrable_conj_mul_of_memLp_mf (he_L2 i.1 i.2) (he_L2 j.1 j.2)).bdd_mul
      (Complex.continuous_ofReal.measurable.comp hw_cont.measurable).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, ← abs_neg]; exact hC u)
  have hM_psd : M.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, M, D_s, H, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.of_apply, Complex.star_def, map_mul, Complex.conj_ofReal]
      rw [← integral_conj, show ∫ x, starRingEnd ℂ ((w x : ℂ) * starRingEnd ℂ (e j.1 x) * e i.1 x)
          ∂μ = ∫ u, (w u : ℂ) * starRingEnd ℂ (e i.1 u) * e j.1 u ∂μ by
        congr 1; ext u
        simp only [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
        ring]; ring
    · have hquad : star v ⬝ᵥ M *ᵥ v =
          ∫ u, ((w u * ‖∑ j : F, (Real.sqrt (lam j.1) : ℂ) * e j.1 u * v j‖ ^ 2 : ℝ) : ℂ) ∂μ := by
        simp only [dotProduct, Matrix.mulVec, M, D_s, H, Matrix.diagonal_mul, Matrix.mul_diagonal,
          Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
        have hterm (i j : F) :
            star (v i) * ((Real.sqrt (lam i.1) : ℂ) *
              (∫ u, (w u : ℂ) * starRingEnd ℂ (e i.1 u) * e j.1 u ∂μ) *
              (Real.sqrt (lam j.1) : ℂ) * v j) =
            ∫ u, (star (v i) * (Real.sqrt (lam i.1) : ℂ) * (Real.sqrt (lam j.1) : ℂ) * v j) *
              ((w u : ℂ) * starRingEnd ℂ (e i.1 u) * e j.1 u) ∂μ := by
          rw [integral_const_mul]; ring
        simp_rw [hterm]
        simp_rw [show ∀ i : F, (∑ j : F, ∫ u, (star (v i) * (Real.sqrt (lam i.1) : ℂ) *
              (Real.sqrt (lam j.1) : ℂ) * v j) *
              ((w u : ℂ) * starRingEnd ℂ (e i.1 u) * e j.1 u) ∂μ) =
            ∫ u, ∑ j : F, (star (v i) * (Real.sqrt (lam i.1) : ℂ) *
              (Real.sqrt (lam j.1) : ℂ) * v j) *
              ((w u : ℂ) * starRingEnd ℂ (e i.1 u) * e j.1 u) ∂μ from
          fun i ↦ (integral_finsetSum Finset.univ fun j _ ↦ (hint_w i j).const_mul _).symm]
        rw [← integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ (hint_w i j).const_mul _]
        congr 1; ext u
        rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj',
          mul_comm (∑ j : F, _), map_sum]
        simp only [map_mul, Complex.conj_ofReal]
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Complex.star_def]; ring
      rw [hquad, show (∫ u, ((w u * ‖∑ j : F, (Real.sqrt (lam j.1) : ℂ) * e j.1 u * v j‖ ^ 2 :
          ℝ) : ℂ) ∂μ) = ((∫ u, w u * ‖∑ j : F, (Real.sqrt (lam j.1) : ℂ) * e j.1 u * v j‖ ^ 2 ∂μ :
          ℝ) : ℂ) from integral_ofReal (𝕜 := ℂ)]
      have hnn : 0 ≤ ∫ u, w u * ‖∑ j : F, (Real.sqrt (lam j.1) : ℂ) * e j.1 u * v j‖ ^ 2 ∂μ :=
        integral_nonneg fun u ↦ mul_nonneg (hw_nn u) (sq_nonneg _)
      exact Complex.le_def.mpr ⟨by simpa using hnn, by simp⟩
  rw [← Complex.ofReal_re (∫ η : LocallyFiniteMeasure X,
      ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x) ∂P),
    hdet_M]
  refine (re_det_one_add_le_exp_re_trace_of_posSemidef hM_psd).trans_eq ?_
  congr 1
  have htr_eq : M.trace = ((∫ x, w x * (∑ i ∈ F, lam i * ‖e i x‖ ^ 2) ∂μ : ℝ) : ℂ) := by
    rw [Matrix.trace]; simp_rw [Matrix.diag_apply]
    have hfn (i : F) : (fun x ↦ ((w x * (lam i.1 * ‖e i.1 x‖ ^ 2) : ℝ) : ℂ)) =
        fun x ↦ (lam i.1 : ℂ) * ((w x : ℂ) * starRingEnd ℂ (e i.1 x) * e i.1 x) := funext fun x ↦ by
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']; ring
    have hdiag (i : F) : M i i = ∫ x, ((w x * (lam i.1 * ‖e i.1 x‖ ^ 2) : ℝ) : ℂ) ∂μ := by
      simp only [M, D_s, H, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
      rw [mul_right_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (hlam i.1 i.2).1,
        ← integral_const_mul, hfn i]
    simp_rw [hdiag]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ by rw [hfn i]; exact (hint_w i i).const_mul _,
      show (fun x : X ↦ ∑ i : F, ((w x * (lam i.1 * ‖e i.1 x‖ ^ 2) : ℝ) : ℂ)) =
        fun x ↦ ((w x * ∑ i ∈ F, lam i * ‖e i x‖ ^ 2 : ℝ) : ℂ) from funext fun x ↦ by
          rw [Finset.sum_coe_sort F (fun i ↦ ((w x * (lam i * ‖e i x‖ ^ 2) : ℝ) : ℂ)),
            Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.ofReal_mul]]
    exact integral_ofReal (𝕜 := ℂ)
  rw [htr_eq, Complex.ofReal_re]

end ExponentialBound

end FiniteRankMercerDpp

end PaperLib.ProbabilityTheory
