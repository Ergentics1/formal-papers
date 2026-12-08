module

public import PaperLib.Analysis.FredholmDeterminant.FiniteMinorSeries
public import PaperLib.Analysis.FredholmDeterminant.Perturbation
public import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace
public import Mathlib.MeasureTheory.Constructions.Pi

import PaperLib.Analysis.FredholmDeterminant.Carleman
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.Basic
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Fredholm Kernel Series Expansion, Positive Log-Determinant, and Nyström Comparison

This file develops the Fredholm (1903) determinant series expansion for trace-class integral
operators on finite measure spaces `(X, μ)`, Bornemann's (2010) Nyström determinant comparison
formula, positive trace-class log-determinant formulas, and a mean-value Lipschitz bound for
`Real.log`.
-/

public section

open Filter Finset Function MeasureTheory Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

/-! ### Positive Trace-Class Log-Det API -/

namespace ContinuousLinearMap

section PositiveLogDet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) {u : ι → ℝ}
    (hu : ∀ i ∈ s, 0 ≤ u i) : 1 + ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 + u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ u a := hu a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg fun i hi ↦
      hu i (Finset.mem_insert_of_mem hi)
    have ih' := ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- For a positive trace-class operator `T : H →L[ℂ] H` and `x ≥ 0`,
`1 + x * T.operatorTrace.re ≤ ((x : ℂ) • T).hilbertFredholmDet.re`. -/
theorem re_fredholmDet_smul_ge_one_add_trace {T : H →L[ℂ] H}
    (hT_pos : T.IsPositive) (hT_tc : T.nuclearENorm < ∞) {x : ℝ} (hx : 0 ≤ x) :
    1 + x * T.operatorTrace.re ≤ ((x : ℂ) • T).hilbertFredholmDet.re := by
  have hTc : IsCompactOperator T := T.isCompactOperator_of_nuclearENorm_ne_top hT_tc.ne
  obtain ⟨s, b, nu, hb_coe, hev⟩ :=
    exists_hilbertBasis_forall_hasEigenvector hTc hT_pos.isSymmetric
  let lam : s → ℝ := fun i ↦ (nu i).re
  have hTb (i : s) : T (b i) = (lam i : ℂ) • b i := by
    have hnu : nu i = ((nu i).re : ℂ) := (Complex.conj_eq_iff_re.1
      (hT_pos.isSymmetric.conj_eigenvalue_eq_self
        (Module.End.hasEigenvalue_of_hasEigenvector (hev i)))).symm
    have : T (b i) = nu i • b i := by rw [hb_coe]; exact (hev i).apply_eq_smul
    rwa [hnu] at this
  have hlam_nn (i : s) : 0 ≤ lam i := by
    have h1 := hT_pos.re_inner_nonneg_right (b i)
    rw [hTb i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at h1
    simpa [lam] using h1
  have hT_mem :
      T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    TauCeti.mem_nuclearOperators_iff_mem_traceClass.1
      (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.2 hT_tc)
  have hdiag (i : s) : ⟪b i, T (b i)⟫_ℂ = (lam i : ℂ) := by
    rw [hTb i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
  have hlam_sum : Summable lam := by
    have hs := T.summable_norm_inner_apply_of_mem_traceClass hT_mem b
    refine hs.congr fun i ↦ ?_
    rw [hdiag i, Complex.norm_real, Real.norm_of_nonneg (hlam_nn i)]
  have htr_re : ∑' i : s, lam i = T.operatorTrace.re := by
    have htr := T.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hT_mem b
    simp_rw [hdiag] at htr
    have htr_c : ((∑' i : s, lam i : ℝ) : ℂ) = T.operatorTrace := by
      rw [← Complex.ofRealCLM_apply, Complex.ofRealCLM.map_tsum hlam_sum]; exact htr
    rw [← htr_c, Complex.ofReal_re]
  have hsmul_diag (i : s) : ((x : ℂ) • T) (b i) = ((x * lam i : ℝ) : ℂ) • b i := by
    rw [smul_apply, hTb i, smul_smul, Complex.ofReal_mul]
  have hsmul_sum : Summable fun i : s ↦ ‖((x * lam i : ℝ) : ℂ)‖ :=
    (hlam_sum.mul_left x).congr fun i ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hx (hlam_nn i))]
  obtain ⟨_, _, hdet_prod⟩ :=
    fredholmDet_eq_tprod_of_hilbertBasis_diagonal b hsmul_sum hsmul_diag
  have hmult_real : Multipliable fun i : s ↦ 1 + x * lam i :=
    Real.multipliable_one_add_of_summable (hlam_sum.mul_left x)
  have hprod_eq : ((x : ℂ) • T).hilbertFredholmDet.re = ∏' i : s, (1 + x * lam i) := by
    have hmap : HasProd (fun i : s ↦ (1 + ((x * lam i : ℝ) : ℂ)))
        (((∏' i : s, (1 + x * lam i)) : ℝ) : ℂ) :=
      (hmult_real.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).congr_fun
        fun i ↦ by simp
    rw [hdet_prod, hmap.tprod_eq, Complex.ofReal_re]
  rw [hprod_eq, ← htr_re]
  have hsum_tend : Tendsto (fun F : Finset s ↦ 1 + ∑ i ∈ F, x * lam i) atTop
      (𝓝 (1 + x * ∑' i : s, lam i)) := by
    have h1 := ((hlam_sum.mul_left x).hasSum).const_add 1
    simpa [tsum_mul_left] using h1
  refine le_of_tendsto_of_tendsto hsum_tend hmult_real.hasProd (Eventually.of_forall fun F ↦ ?_)
  exact one_add_sum_le_prod_one_add F fun i _ ↦ mul_nonneg hx (hlam_nn i)

/-- Eigenvalue log-sum formula for a positive diagonal trace-class operator `T` with eigenvalues
`lam`: `Real.log (((x : ℂ) • T).hilbertFredholmDet.re) = ∑' i, Real.log (1 + x * lam i)` for
`x ≥ 0`. -/
theorem log_re_fredholmDet_eq_tsum_log {ι : Type*} (b : HilbertBasis ι ℂ H)
    {T : H →L[ℂ] H} {lam : ι → ℝ} (hlam_nonneg : ∀ i, 0 ≤ lam i) (hlam_sum : Summable lam)
    (hT_diag : ∀ i, T (b i) = (lam i : ℂ) • b i) {x : ℝ} (hx : 0 ≤ x) :
    Real.log (((x : ℂ) • T).hilbertFredholmDet.re) = ∑' i : ι, Real.log (1 + x * lam i) := by
  have hsmul_diag (i : ι) : ((x : ℂ) • T) (b i) = ((x * lam i : ℝ) : ℂ) • b i := by
    rw [smul_apply, hT_diag i, smul_smul, Complex.ofReal_mul]
  have hsmul_sum : Summable fun i : ι ↦ ‖((x * lam i : ℝ) : ℂ)‖ :=
    (hlam_sum.mul_left x).congr fun i ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hx (hlam_nonneg i))]
  obtain ⟨_, _, hdet_prod⟩ :=
    fredholmDet_eq_tprod_of_hilbertBasis_diagonal b hsmul_sum hsmul_diag
  have hmult_real : Multipliable fun i : ι ↦ 1 + x * lam i :=
    Real.multipliable_one_add_of_summable (hlam_sum.mul_left x)
  have hlog_sum : Summable fun i : ι ↦ Real.log (1 + x * lam i) :=
    Real.summable_log_one_add_of_summable (hlam_sum.mul_left x)
  have hprod_re : ((x : ℂ) • T).hilbertFredholmDet.re = ∏' i : ι, (1 + x * lam i) := by
    have hmap : HasProd (fun i : ι ↦ (1 + ((x * lam i : ℝ) : ℂ)))
        (((∏' i : ι, (1 + x * lam i)) : ℝ) : ℂ) :=
      (hmult_real.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).congr_fun
        fun i ↦ by simp
    rw [hdet_prod, hmap.tprod_eq, Complex.ofReal_re]
  rw [hprod_re, ← Real.rexp_tsum_eq_tprod
    (fun i ↦ by linarith [mul_nonneg hx (hlam_nonneg i)]) hlog_sum, Real.log_exp]

end PositiveLogDet

end ContinuousLinearMap

namespace Real

/-- Mean-value Lipschitz bound for `Real.log` on `(0, ∞)`:
`|Real.log a - Real.log b| ≤ |a - b| / min a b`. -/
theorem abs_log_sub_log_le_div_min {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log a - Real.log b| ≤ |a - b| / min a b := by
  have hm : 0 < min a b := lt_min ha hb
  have hmvt := (convex_Ici (min a b)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.log)
    (fun t ht ↦ (Real.hasDerivAt_log (hm.trans_le ht).ne').hasDerivWithinAt)
    (fun t ht ↦ by
      have ht0 : 0 < t := hm.trans_le ht
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
      exact inv_anti₀ hm ht)
    (min_le_right a b) (min_le_left a b)
  simpa [Real.norm_eq_abs, div_eq_inv_mul] using hmvt

end Real

/-! ### Iterated Kernel Cycle Traces -/

namespace MeasureTheory

section CycleTraces

/-- Cyclic `n`-fold kernel integral `∫ K(x₀, x₁) ⋯ K(x_{n-1}, x₀) dμ^n`,
with `cycleIntegral K μ 0 = 1` and `cycleIntegral K μ 1 = ∫ x, K (x, x) ∂μ`. -/
noncomputable def cycleIntegral {X : Type*} [MeasurableSpace X] (K : X × X → ℂ) (μ : Measure X) :
    ℕ → ℂ
  | 0 => 1
  | 1 => ∫ x, K (x, x) ∂μ
  | k + 2 => ∫ x : Fin (k + 2) → X,
      ∏ i : Fin (k + 2), K (x i, x ⟨(i.1 + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩)
        ∂(Measure.pi fun _ ↦ μ)

/-- Definitional characterization of `MeasureTheory.cycleIntegral`. -/
theorem cycleIntegral_def {X : Type*} [MeasurableSpace X] (K : X × X → ℂ) (μ : Measure X)
    (n : ℕ) :
    cycleIntegral K μ n = match n with
      | 0 => 1
      | 1 => ∫ x, K (x, x) ∂μ
      | k + 2 => ∫ x : Fin (k + 2) → X,
          ∏ i : Fin (k + 2), K (x i, x ⟨(i.1 + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩)
            ∂(Measure.pi fun _ ↦ μ) := by
  cases n with
  | zero => rw [cycleIntegral]
  | succ m => cases m <;> rw [cycleIntegral]

/-- Zero-order cyclic kernel integral equals `1`. -/
@[simp]
theorem cycleIntegral_zero {X : Type*} [MeasurableSpace X] (K : X × X → ℂ) (μ : Measure X) :
    cycleIntegral K μ 0 = 1 := by
  rw [cycleIntegral]

/-- First-order cyclic kernel integral equals the diagonal integral `∫ x, K (x, x) ∂μ`. -/
theorem cycleIntegral_one {X : Type*} [MeasurableSpace X] (K : X × X → ℂ) (μ : Measure X) :
    cycleIntegral K μ 1 = ∫ x, K (x, x) ∂μ := by
  rw [cycleIntegral]

/-- Cyclic kernel integral of order `k + 2`. -/
theorem cycleIntegral_succ_succ {X : Type*} [MeasurableSpace X] (K : X × X → ℂ) (μ : Measure X)
    (k : ℕ) :
    cycleIntegral K μ (k + 2) = ∫ x : Fin (k + 2) → X,
      ∏ i : Fin (k + 2), K (x i, x ⟨(i.1 + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩)
        ∂(Measure.pi fun _ ↦ μ) := by
  rw [cycleIntegral]

private lemma finRotate_apply_eq_mod (n : ℕ) (i : Fin (n + 1)) :
    finRotate (n + 1) i = ⟨(i.1 + 1) % (n + 1), Nat.mod_lt _ (by omega)⟩ := by
  ext
  rw [coe_finRotate]
  split_ifs with h
  · have hi : i.1 = n := congrArg Fin.val h
    simp [hi]
  · have hi : i.1 < n := lt_of_le_of_ne (Nat.lt_succ_iff.1 i.isLt) fun heq ↦ h (Fin.ext heq)
    exact (Nat.mod_eq_of_lt (by omega)).symm

private lemma cycleIntegral_succ_eq_finRotate {X : Type*} [MeasurableSpace X] (K : X × X → ℂ)
    (μ : Measure X) (n : ℕ) :
    cycleIntegral K μ (n + 1) = ∫ x : Fin (n + 1) → X,
      ∏ i : Fin (n + 1), K (x i, x (finRotate (n + 1) i)) ∂(Measure.pi fun _ ↦ μ) := by
  cases n with
  | zero =>
    rw [cycleIntegral_one, ← (measurePreserving_funUnique μ (Fin 1)).integral_comp']
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp
  | succ k =>
    rw [cycleIntegral_succ_succ]
    refine integral_congr_ae (.of_forall fun x ↦ Finset.prod_congr rfl fun i _ ↦ ?_)
    rw [finRotate_apply_eq_mod]

private noncomputable def iteratedKernelFun {X : Type*} [MeasurableSpace X]
    (K : X × X → ℂ) (μ : Measure X) : ℕ → X × X → ℂ
  | 0 => K
  | m + 1 => fun p ↦ ∫ y, K (p.1, y) * iteratedKernelFun K μ m (y, p.2) ∂μ

private lemma iteratedKernelFun_measurable {X : Type*} [MeasurableSpace X]
    {K : X × X → ℂ} (hK : Measurable K) (μ : Measure X) [SFinite μ] :
    ∀ m : ℕ, Measurable (iteratedKernelFun K μ m)
  | 0 => hK
  | m + 1 => by
    have ih := iteratedKernelFun_measurable hK μ m
    have hprod : StronglyMeasurable (fun q : (X × X) × X ↦
        K (q.1.1, q.2) * iteratedKernelFun K μ m (q.2, q.1.2)) :=
      ((hK.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (ih.comp (measurable_snd.prodMk measurable_fst.snd))).stronglyMeasurable
    exact hprod.integral_prod_right'.measurable

private lemma iteratedKernelL2_ae_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {K : X × X → ℂ}
    (K_Lp : Lp ℂ 2 (μ.prod μ)) (hK_ae : (K_Lp : X × X → ℂ) =ᵐ[μ.prod μ] K) :
    ∀ m : ℕ, (iteratedKernelL2 K_Lp m : X × X → ℂ) =ᵐ[μ.prod μ] iteratedKernelFun K μ m
  | 0 => hK_ae
  | m + 1 => by
    have ih := iteratedKernelL2_ae_eq K_Lp hK_ae m
    have hfst : ∀ᵐ q : X × X ∂(μ.prod μ), ∀ᵐ y ∂μ, K_Lp (q.1, y) = K (q.1, y) :=
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae.eventually
        (Measure.ae_ae_of_ae_prod hK_ae)
    have hsnd : ∀ᵐ q : X × X ∂(μ.prod μ), ∀ᵐ y ∂μ,
        iteratedKernelL2 K_Lp m (y, q.2) = iteratedKernelFun K μ m (y, q.2) :=
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually
        (Measure.ae_ae_of_ae_prod
          ((Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae_eq_comp
            ih))
    filter_upwards [coeFn_compKernelL2 K_Lp (iteratedKernelL2 K_Lp m), hfst, hsnd]
      with q hq hf hs
    rw [iteratedKernelL2_succ, hq]
    exact integral_congr_ae ((hf.and hs).mono fun y ⟨hy1, hy2⟩ ↦ by dsimp only; rw [hy1, hy2])

private lemma iteratedKernelFun_eq_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {K : X × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hM : 0 ≤ M) (hK_bd : ∀ p, ‖K p‖ ≤ M) :
    ∀ (m : ℕ) (a b : X),
      iteratedKernelFun K μ (m + 1) (a, b) = ∫ y : Fin (m + 1) → X,
        K (a, y 0) * (∏ j : Fin m, K (y j.castSucc, y j.succ)) * K (y (Fin.last m), b)
          ∂(Measure.pi fun _ ↦ μ)
  | 0, a, b => by
    dsimp only [iteratedKernelFun]
    rw [← (measurePreserving_funUnique μ (Fin 1)).integral_comp']
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp
  | m + 1, a, b => by
    let F : (Fin (m + 2) → X) → ℂ := fun y ↦
      K (a, y 0) * (∏ j : Fin (m + 1), K (y j.castSucc, y j.succ)) * K (y (Fin.last (m + 1)), b)
    have hF_meas : Measurable F := by
      have hm1 : Measurable fun y : Fin (m + 2) → X ↦ K (a, y 0) :=
        hK.comp (measurable_const.prodMk (measurable_pi_apply 0))
      have hm2 : Measurable fun y : Fin (m + 2) → X ↦
          ∏ j : Fin (m + 1), K (y j.castSucc, y j.succ) :=
        Finset.measurable_prod _ fun j _ ↦
          hK.comp ((measurable_pi_apply j.castSucc).prodMk (measurable_pi_apply j.succ))
      have hm3 : Measurable fun y : Fin (m + 2) → X ↦ K (y (Fin.last (m + 1)), b) :=
        hK.comp ((measurable_pi_apply (Fin.last (m + 1))).prodMk measurable_const)
      exact (hm1.mul hm2).mul hm3
    have hcons_meas : Measurable (fun p : X × (Fin (m + 1) → X) ↦
        Fin.cons (α := fun _ ↦ X) p.1 p.2) :=
      measurable_pi_iff.2 fun i ↦
        Fin.cases measurable_fst (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i
    have hF_int : Integrable (fun p : X × (Fin (m + 1) → X) ↦
        F (Fin.cons (α := fun _ ↦ X) p.1 p.2))
        (μ.prod (Measure.pi fun _ : Fin (m + 1) ↦ μ)) := by
      refine Integrable.of_bound (hF_meas.comp hcons_meas).aestronglyMeasurable
        (M ^ (m + 3)) (ae_of_all _ fun p ↦ ?_)
      let y : Fin (m + 2) → X := Fin.cons (α := fun _ ↦ X) p.1 p.2
      change ‖F y‖ ≤ M ^ (m + 3)
      dsimp only [F]
      rw [norm_mul, norm_mul, norm_prod]
      have hp1 : ‖K (a, y 0)‖ ≤ M := hK_bd _
      have hp2 : (∏ j : Fin (m + 1), ‖K (y j.castSucc, y j.succ)‖) ≤ M ^ (m + 1) := by
        calc (∏ j : Fin (m + 1), ‖K (y j.castSucc, y j.succ)‖)
            ≤ ∏ _j : Fin (m + 1), M := by gcongr; exact hK_bd _
          _ = M ^ (m + 1) := by simp
      have hp3 : ‖K (y (Fin.last (m + 1)), b)‖ ≤ M := hK_bd _
      calc ‖K (a, y 0)‖ * (∏ j : Fin (m + 1), ‖K (y j.castSucc, y j.succ)‖) *
              ‖K (y (Fin.last (m + 1)), b)‖
          ≤ M * M ^ (m + 1) * M := by gcongr
        _ = M ^ (m + 3) := by ring
    change (∫ y₀, K (a, y₀) * iteratedKernelFun K μ (m + 1) (y₀, b) ∂μ) =
      ∫ y : Fin (m + 2) → X, F y ∂(Measure.pi fun _ ↦ μ)
    have hmp0 := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ μ) 0).symm
    rw [← hmp0.integral_comp']
    have hpi_eq (p : X × (Fin (m + 1) → X)) :
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ X) 0).symm p =
          Fin.cons (α := fun _ ↦ X) p.1 p.2 := by
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp_rw [hpi_eq]
    rw [integral_prod _ hF_int]
    refine integral_congr_ae (.of_forall fun y₀ ↦ ?_)
    dsimp only
    rw [iteratedKernelFun_eq_integral hK hM hK_bd m y₀ b, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only [F]
    have h0 : Fin.cons (α := fun _ ↦ X) y₀ w 0 = y₀ := by simp
    have hs (i : Fin (m + 1)) : Fin.cons (α := fun _ ↦ X) y₀ w i.succ = w i := by simp
    have h1 : Fin.cons (α := fun _ ↦ X) y₀ w 1 = w 0 := by simp
    have hlast : Fin.cons (α := fun _ ↦ X) y₀ w (Fin.last (m + 1)) = w (Fin.last m) :=
      hs (Fin.last m)
    rw [Fin.prod_univ_succ]
    simp_rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, h0, h1, hlast, Fin.castSucc_succ, hs]
    ring

private def cycleSplitEquiv (k : ℕ) : (Fin 2 ⊕ Fin (k + 1)) ≃ Fin (k + 3) where
  toFun := Sum.elim (Fin.cases 1 fun _ ↦ 0) (fun j : Fin (k + 1) ↦ j.succ.succ)
  invFun := Fin.cases (.inl 1) (Fin.cases (.inl 0) .inr)
  left_inv x := by
    rcases x with i | j
    · fin_cases i <;> rfl
    · rfl
  right_inv i := Fin.cases rfl (Fin.cases rfl fun _ ↦ rfl) i

private lemma cycleSplitEquiv_inl_zero (k : ℕ) :
    cycleSplitEquiv k (.inl 0) = 1 := rfl

private lemma cycleSplitEquiv_inl_one (k : ℕ) :
    cycleSplitEquiv k (.inl 1) = 0 := rfl

private lemma cycleSplitEquiv_inr (k : ℕ) (j : Fin (k + 1)) :
    cycleSplitEquiv k (.inr j) = j.succ.succ := rfl

private noncomputable def cycleSplitMeasEquiv (X : Type*) [MeasurableSpace X] (k : ℕ) :
    (Fin (k + 3) → X) ≃ᵐ ((X × X) × (Fin (k + 1) → X)) :=
  ((MeasurableEquiv.piCongrLeft (fun _ ↦ X) (cycleSplitEquiv k)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin (k + 1) ↦ X))).trans
    (MeasurableEquiv.finTwoArrow.prodCongr (MeasurableEquiv.refl (Fin (k + 1) → X)))

private lemma cycleSplitMeasEquiv_apply {X : Type*} [MeasurableSpace X] (k : ℕ)
    (x : Fin (k + 3) → X) :
    cycleSplitMeasEquiv X k x =
      ((x (cycleSplitEquiv k (.inl 0)), x (cycleSplitEquiv k (.inl 1))),
        fun j : Fin (k + 1) ↦ x (cycleSplitEquiv k (.inr j))) := rfl

private lemma integral_swap_mul_iteratedKernelFun {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {K : X × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hM : 0 ≤ M) (hK_bd : ∀ p, ‖K p‖ ≤ M) (m : ℕ) :
    ∫ p : X × X, K p.swap * iteratedKernelFun K μ m p ∂(μ.prod μ) =
      cycleIntegral K μ (m + 2) := by
  rw [cycleIntegral_succ_eq_finRotate]
  cases m with
  | zero =>
    rw [iteratedKernelFun, ← (measurePreserving_finTwoArrow μ).integral_comp']
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [Fin.prod_univ_two, mul_comm]
  | succ k =>
    let z₂ : Fin (k + 3) := ((0 : Fin (k + 1)).succ).succ
    have hprod_eq (x : Fin (k + 3) → X) :
        K (x 0, x 1) * (K (x 1, x z₂) *
          (∏ j : Fin k, K (x j.castSucc.succ.succ, x j.succ.succ.succ)) *
          K (x (Fin.last k).succ.succ, x 0)) =
          ∏ i : Fin (k + 3), K (x i, x (finRotate (k + 3) i)) := by
      have hr0 : finRotate (k + 3) 0 = 1 := by
        ext; rw [finRotate_apply_eq_mod]; simp [Nat.mod_eq_of_lt (by omega : 1 < k + 3)]
      have hr1 : finRotate (k + 3) 1 = z₂ := by
        ext; rw [finRotate_apply_eq_mod]; simp [z₂, Nat.mod_eq_of_lt (by omega : 2 < k + 3)]
      have hrj (j : Fin k) : finRotate (k + 3) j.castSucc.succ.succ = j.succ.succ.succ := by
        ext; rw [finRotate_apply_eq_mod]; simp [Nat.mod_eq_of_lt (by omega : j.1 + 3 < k + 3)]
      have hrl : finRotate (k + 3) (Fin.last k).succ.succ = 0 := by
        have hl : (Fin.last k).succ.succ = Fin.last (k + 2) := by ext; simp
        rw [hl, finRotate_last]
      symm
      rw [Fin.prod_univ_succ, hr0, Fin.prod_univ_succ]
      change K (x 0, x 1) * (K (x 1, x (finRotate (k + 3) 1)) *
          ∏ j : Fin (k + 1), K (x j.succ.succ, x (finRotate (k + 3) j.succ.succ))) = _
      rw [hr1, Fin.prod_univ_castSucc, hrl]
      have hprod_mid : (∏ j : Fin k,
          K (x j.castSucc.succ.succ, x (finRotate (k + 3) j.castSucc.succ.succ))) =
          ∏ j : Fin k, K (x j.castSucc.succ.succ, x j.succ.succ.succ) :=
        Finset.prod_congr rfl fun j _ ↦ by rw [hrj j]
      rw [hprod_mid]; ring
    let G : X × X → (Fin (k + 1) → X) → ℂ := fun p y ↦
      K (p.1, y 0) * (∏ j : Fin k, K (y j.castSucc, y j.succ)) * K (y (Fin.last k), p.2)
    have hG_int : Integrable (fun q : (X × X) × (Fin (k + 1) → X) ↦ K q.1.swap * G q.1 q.2)
        ((μ.prod μ).prod (Measure.pi fun _ : Fin (k + 1) ↦ μ)) := by
      have hm_swap : Measurable fun q : (X × X) × (Fin (k + 1) → X) ↦ K q.1.swap :=
        hK.comp (measurable_swap.comp measurable_fst)
      have hm1 : Measurable fun q : (X × X) × (Fin (k + 1) → X) ↦ K (q.1.1, q.2 0) :=
        hK.comp (measurable_fst.fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
      have hm2 : Measurable fun q : (X × X) × (Fin (k + 1) → X) ↦
          ∏ j : Fin k, K (q.2 j.castSucc, q.2 j.succ) :=
        Finset.measurable_prod _ fun j _ ↦ hK.comp
          (((measurable_pi_apply j.castSucc).comp measurable_snd).prodMk
            ((measurable_pi_apply j.succ).comp measurable_snd))
      have hm3 : Measurable fun q : (X × X) × (Fin (k + 1) → X) ↦
          K (q.2 (Fin.last k), q.1.2) :=
        hK.comp (((measurable_pi_apply (Fin.last k)).comp measurable_snd).prodMk
          measurable_fst.snd)
      refine Integrable.of_bound ((hm_swap.mul ((hm1.mul hm2).mul hm3)).aestronglyMeasurable)
        (M ^ (k + 3)) (ae_of_all _ fun q ↦ ?_)
      dsimp only [G]
      rw [norm_mul, norm_mul, norm_mul, norm_prod]
      have h1 : ‖K q.1.swap‖ ≤ M := hK_bd _
      have h2 : ‖K (q.1.1, q.2 0)‖ ≤ M := hK_bd _
      have h3 : (∏ j : Fin k, ‖K (q.2 j.castSucc, q.2 j.succ)‖) ≤ M ^ k := by
        calc (∏ j : Fin k, ‖K (q.2 j.castSucc, q.2 j.succ)‖)
            ≤ ∏ _j : Fin k, M := by gcongr; exact hK_bd _
          _ = M ^ k := by simp
      have h4 : ‖K (q.2 (Fin.last k), q.1.2)‖ ≤ M := hK_bd _
      calc ‖K q.1.swap‖ * (‖K (q.1.1, q.2 0)‖ *
              (∏ j : Fin k, ‖K (q.2 j.castSucc, q.2 j.succ)‖) * ‖K (q.2 (Fin.last k), q.1.2)‖)
          ≤ M * (M * M ^ k * M) := by gcongr
        _ = M ^ (k + 3) := by ring
    have hmp : MeasurePreserving (cycleSplitMeasEquiv X k)
        (Measure.pi fun _ : Fin (k + 3) ↦ μ)
        ((μ.prod μ).prod (Measure.pi fun _ : Fin (k + 1) ↦ μ)) :=
      ((measurePreserving_finTwoArrow μ).prod (MeasurePreserving.id _)).comp
        ((measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin (k + 1) ↦ μ)).comp
          (measurePreserving_piCongrLeft (fun _ : Fin (k + 3) ↦ μ) (cycleSplitEquiv k)).symm)
    calc ∫ p : X × X, K p.swap * iteratedKernelFun K μ (k + 1) p ∂(μ.prod μ)
        = ∫ p : X × X, ∫ y : Fin (k + 1) → X, K p.swap * G p y ∂(Measure.pi fun _ ↦ μ)
            ∂(μ.prod μ) := by
          refine integral_congr_ae (.of_forall fun p ↦ ?_)
          dsimp only
          rw [← Prod.eta p, iteratedKernelFun_eq_integral hK hM hK_bd k p.1 p.2,
            integral_const_mul]
      _ = ∫ q : (X × X) × (Fin (k + 1) → X), K q.1.swap * G q.1 q.2
            ∂((μ.prod μ).prod (Measure.pi fun _ ↦ μ)) := (integral_prod _ hG_int).symm
      _ = ∫ x : Fin (k + 3) → X,
            K (x (cycleSplitEquiv k (.inl 1)), x (cycleSplitEquiv k (.inl 0))) *
              G (x (cycleSplitEquiv k (.inl 0)), x (cycleSplitEquiv k (.inl 1)))
                (fun j ↦ x (cycleSplitEquiv k (.inr j))) ∂(Measure.pi fun _ ↦ μ) := by
          rw [← hmp.integral_comp']
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only; rw [cycleSplitMeasEquiv_apply]; rfl
      _ = ∫ x : Fin (k + 3) → X, ∏ i : Fin (k + 3), K (x i, x (finRotate (k + 3) i))
            ∂(Measure.pi fun _ ↦ μ) := by
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          simp_rw [cycleSplitEquiv_inl_zero, cycleSplitEquiv_inl_one, cycleSplitEquiv_inr, G]
          exact hprod_eq x

/-- **Operator power cyclic trace identity.** If `T := hilbertSchmidtIntegralCLM K_Lp` has
`T.operatorTrace = ∫ x, K (x, x) ∂μ`, then
`(T ^ (k + 1)).operatorTrace = cycleIntegral K μ (k + 1)` for all `k : ℕ`. -/
theorem operatorTrace_pow_hilbertSchmidtIntegralCLM
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {K : X × X → ℂ} (hK_meas : Measurable K) (hK_bd : ∃ C : ℝ, ∀ p, ‖K p‖ ≤ C)
    (K_Lp : Lp ℂ 2 (μ.prod μ)) (hK_ae : (K_Lp : X × X → ℂ) =ᵐ[μ.prod μ] K)
    (hK_tr : (hilbertSchmidtIntegralCLM K_Lp).operatorTrace = ∫ x, K (x, x) ∂μ) (k : ℕ) :
    ((hilbertSchmidtIntegralCLM K_Lp) ^ (k + 1)).operatorTrace = cycleIntegral K μ (k + 1) := by
  cases k with
  | zero => simpa [cycleIntegral_one] using hK_tr
  | succ m =>
    obtain ⟨C, hC⟩ := hK_bd
    have hM_bd : ∀ p, ‖K p‖ ≤ max C 0 := fun p ↦ (hC p).trans (le_max_left _ _)
    rw [pow_succ', ContinuousLinearMap.mul_def,
      ← hilbertSchmidtIntegralCLM_iteratedKernelL2 K_Lp m,
      PaperLib.MeasureTheory.operatorTrace_comp_hilbertSchmidtIntegralCLM]
    have hswap_ae : (fun p : X × X ↦ K_Lp p.swap) =ᵐ[μ.prod μ] fun p ↦ K p.swap :=
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae_eq_comp hK_ae
    have hint_eq : (∫ p : X × X, K_Lp p.swap * iteratedKernelL2 K_Lp m p ∂(μ.prod μ)) =
        ∫ p : X × X, K p.swap * iteratedKernelFun K μ m p ∂(μ.prod μ) := by
      refine integral_congr_ae ?_
      filter_upwards [hswap_ae, iteratedKernelL2_ae_eq K_Lp hK_ae m] with p hp1 hp2
      rw [hp1, hp2]
    rw [hint_eq]
    exact integral_swap_mul_iteratedKernelFun hK_meas (le_max_right C 0) hM_bd m

/-- **Trace-class membership and diagonal trace for factorized integral operators**
`T_A ∘L T_A†` where `T_A = hilbertSchmidtIntegralCLM A_Lp`. -/
theorem operatorTrace_comp_adjoint_hilbertSchmidtIntegralCLM
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    (A_Lp : Lp ℂ 2 (μ.prod ν)) :
    (hilbertSchmidtIntegralCLM A_Lp ∘L
        ContinuousLinearMap.adjoint (hilbertSchmidtIntegralCLM A_Lp)).nuclearENorm < ∞ ∧
    (hilbertSchmidtIntegralCLM A_Lp ∘L
        ContinuousLinearMap.adjoint (hilbertSchmidtIntegralCLM A_Lp)).operatorTrace =
      ∫ x : X, ∫ y : Y, A_Lp (x, y) * conj (A_Lp (x, y)) ∂ν ∂μ := by
  have hA : (hilbertSchmidtIntegralCLM A_Lp).IsHilbertSchmidt :=
    PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM A_Lp
  refine ⟨hA.nuclearENorm_comp_lt_top hA.adjoint, ?_⟩
  rw [hA.operatorTrace_comp_comm hA.adjoint]
  have htr : (ContinuousLinearMap.adjoint (hilbertSchmidtIntegralCLM A_Lp) ∘L
      hilbertSchmidtIntegralCLM A_Lp).operatorTrace =
      PaperLib.ContinuousLinearMap.hilbertSchmidtInner
        (hilbertSchmidtIntegralCLM A_Lp) (hilbertSchmidtIntegralCLM A_Lp) := by
    simp only [ContinuousLinearMap.operatorTrace_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, PaperLib.ContinuousLinearMap.hilbertSchmidtInner_def]
  rw [htr, PaperLib.MeasureTheory.hilbertSchmidtInner_hilbertSchmidtIntegralCLM, L2.inner_def]
  have hint : Integrable (fun p : X × Y ↦ A_Lp p * conj (A_Lp p)) (μ.prod ν) := by
    have hmem : MemLp (fun p : X × Y ↦ A_Lp p * conj (A_Lp p)) 1 (μ.prod ν) :=
      (Lp.memLp A_Lp).mul (Lp.memLp A_Lp).star
    exact memLp_one_iff_integrable.1 hmem
  rw [← integral_prod _ hint]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, mul_comm]

/-- Diagonal integral trace formula for a factorized kernel operator `T_A ∘L T_A†` whose kernel
diagonal satisfies `K (x, x) = ∫ y, A (x, y) * conj (A (x, y)) ∂ν`. -/
theorem operatorTrace_comp_adjoint_eq_integral_diag
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    {A : X × Y → ℂ} (A_Lp : Lp ℂ 2 (μ.prod ν))
    (hA_ae : (A_Lp : X × Y → ℂ) =ᵐ[μ.prod ν] A)
    {K : X × X → ℂ}
    (hK_diag : ∀ᵐ x ∂μ, K (x, x) = ∫ y, A (x, y) * conj (A (x, y)) ∂ν) :
    (hilbertSchmidtIntegralCLM A_Lp ∘L
        ContinuousLinearMap.adjoint (hilbertSchmidtIntegralCLM A_Lp)).nuclearENorm < ∞ ∧
    (hilbertSchmidtIntegralCLM A_Lp ∘L
        ContinuousLinearMap.adjoint (hilbertSchmidtIntegralCLM A_Lp)).operatorTrace =
      ∫ x, K (x, x) ∂μ := by
  obtain ⟨htc, htr⟩ := operatorTrace_comp_adjoint_hilbertSchmidtIntegralCLM A_Lp
  refine ⟨htc, htr.trans (integral_congr_ae ?_)⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hA_ae, hK_diag] with x hxa hkx
  rw [hkx]
  exact integral_congr_ae (hxa.mono fun y hy ↦ by dsimp only; rw [hy])

end CycleTraces

/-! ### Fredholm Kernel Series Expansion and Bornemann Nyström Comparison -/

section FredholmSeries

/-- Fredholm `n`-th kernel determinant integral
`∫ x : Fin n → X, (Matrix.of fun i j ↦ K (x i, x j)).det ∂(Measure.pi fun _ ↦ μ)`. -/
noncomputable def kernelDetIntegral {X : Type*} [MeasurableSpace X] (K : X × X → ℂ)
    (μ : Measure X) (n : ℕ) : ℂ :=
  ∫ x : Fin n → X, (Matrix.of fun i j ↦ K (x i, x j)).det ∂(Measure.pi fun _ ↦ μ)

/-- Definitional characterization of `MeasureTheory.kernelDetIntegral`. -/
theorem kernelDetIntegral_def {X : Type*} [MeasurableSpace X] (K : X × X → ℂ) (μ : Measure X)
    (n : ℕ) : kernelDetIntegral K μ n =
      ∫ x : Fin n → X, (Matrix.of fun i j ↦ K (x i, x j)).det ∂(Measure.pi fun _ ↦ μ) := by
  rw [kernelDetIntegral]

/-- Zero-order kernel determinant integral equals `1`. -/
@[simp]
theorem kernelDetIntegral_zero {X : Type*} [MeasurableSpace X] (K : X × X → ℂ) (μ : Measure X) :
    kernelDetIntegral K μ 0 = 1 := by
  simp [kernelDetIntegral_def, measureReal_def]

private lemma det_kernel_eq_sum_perm {X : Type*} {n : ℕ} (K : X × X → ℂ) (x : Fin n → X) :
    (Matrix.of fun i j ↦ K (x i, x j)).det =
      ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℂ) * ∏ i : Fin n, K (x i, x (π i)) := by
  rw [Matrix.det_apply']
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun π ↦ ?_
  rw [Equiv.inv_apply, Equiv.Perm.sign_inv]
  congr 1
  exact Fintype.prod_equiv π _ _ fun i ↦ by simp

private lemma integrable_perm_prod {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {K : X × X → ℂ} (hK : Measurable K) {M : ℝ} (hM : ∀ p, ‖K p‖ ≤ M)
    {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Integrable (fun x : Fin n → X ↦ (Equiv.Perm.sign π : ℂ) * ∏ i : Fin n, K (x i, x (π i)))
      (Measure.pi fun _ ↦ μ) := by
  have hmeas : Measurable fun x : Fin n → X ↦
      (Equiv.Perm.sign π : ℂ) * ∏ i : Fin n, K (x i, x (π i)) :=
    measurable_const.mul (Finset.measurable_prod _ fun i _ ↦
      hK.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply (π i))))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (M ^ n) (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, show ‖(Equiv.Perm.sign π : ℂ)‖ = 1 by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h], one_mul, norm_prod]
  calc (∏ i : Fin n, ‖K (x i, x (π i))‖) ≤ ∏ _i : Fin n, M := by gcongr; exact hM _
    _ = M ^ n := by simp

private def cycleEmb {n : ℕ} (k : Fin (n + 1)) (c : Fin k.1 ↪ Fin n) :
    Fin (k.1 + 1) ↪ Fin (n + 1) where
  toFun := Fin.cases 0 fun j ↦ (c j).succ
  inj' i₁ i₂ h := by
    induction i₁ using Fin.cases with
    | zero =>
      induction i₂ using Fin.cases with
      | zero => rfl
      | succ j₂ => exact absurd h.symm (Fin.succ_ne_zero _)
    | succ j₁ =>
      induction i₂ using Fin.cases with
      | zero => exact absurd h (Fin.succ_ne_zero _)
      | succ j₂ => exact congrArg Fin.succ (c.injective (Fin.succ_injective _ h))

private lemma card_compl_range_cycleEmb {n : ℕ} (k : Fin (n + 1)) (c : Fin k.1 ↪ Fin n) :
    Fintype.card { i : Fin (n + 1) // i ∉ Set.range (cycleEmb k c) } = n - k.1 := by
  classical
  have hsum := (Fintype.card_congr (Equiv.sumCompl (· ∈ Set.range (cycleEmb k c)))).symm
  rw [Fintype.card_sum, Fintype.card_fin,
    ← Fintype.card_congr (cycleEmb k c).toEquivRange, Fintype.card_fin] at hsum
  omega

private noncomputable def permSplitEquiv {n : ℕ} (k : Fin (n + 1)) (c : Fin k.1 ↪ Fin n) :
    (Fin (k.1 + 1) ⊕ Fin (n - k.1)) ≃ Fin (n + 1) :=
  (Equiv.sumCongr (cycleEmb k c).toEquivRange
    (Fintype.equivFinOfCardEq (card_compl_range_cycleEmb k c)).symm).trans
    (Equiv.sumCompl (· ∈ Set.range (cycleEmb k c)))

private lemma permSplitEquiv_inl_zero {n : ℕ} (k : Fin (n + 1)) (c : Fin k.1 ↪ Fin n) :
    permSplitEquiv k c (.inl 0) = 0 := rfl

private lemma permSplitEquiv_inl_succ {n : ℕ} (k : Fin (n + 1)) (c : Fin k.1 ↪ Fin n)
    (j : Fin k.1) : permSplitEquiv k c (.inl j.succ) = (c j).succ := rfl

private noncomputable def buildPerm {n : ℕ}
    (d : Σ k : Fin (n + 1), (Fin k.1 ↪ Fin n) × Equiv.Perm (Fin (n - k.1))) :
    Equiv.Perm (Fin (n + 1)) :=
  (permSplitEquiv d.1 d.2.1).permCongr (Equiv.Perm.sumCongr (finRotate (d.1.1 + 1)) d.2.2)

private lemma buildPerm_apply_inl {n : ℕ} (k : Fin (n + 1)) (c : Fin k.1 ↪ Fin n)
    (σ : Equiv.Perm (Fin (n - k.1))) (j : Fin (k.1 + 1)) :
    buildPerm ⟨k, c, σ⟩ (permSplitEquiv k c (.inl j)) =
      permSplitEquiv k c (.inl (finRotate (k.1 + 1) j)) := by
  simp [buildPerm]

private lemma buildPerm_iterate_zero {n : ℕ} (k : Fin (n + 1)) (c : Fin k.1 ↪ Fin n)
    (σ : Equiv.Perm (Fin (n - k.1))) :
    ∀ m : ℕ, ((buildPerm ⟨k, c, σ⟩)^[m]) 0 =
      permSplitEquiv k c (.inl ((finRotate (k.1 + 1))^[m] 0))
  | 0 => by simp [permSplitEquiv_inl_zero]
  | m + 1 => by
    rw [Function.iterate_succ_apply', buildPerm_iterate_zero k c σ m, buildPerm_apply_inl,
      ← Function.iterate_succ_apply' (finRotate (k.1 + 1)) m 0]

private lemma finRotate_iterate_zero {k : ℕ} :
    ∀ m : ℕ, m ≤ k → ((finRotate (k + 1))^[m] 0 : ℕ) = m
  | 0, _ => rfl
  | m + 1, hm => by
    rw [Function.iterate_succ_apply', finRotate_apply_eq_mod]
    change (((finRotate (k + 1))^[m] 0 : ℕ) + 1) % (k + 1) = m + 1
    rw [finRotate_iterate_zero m (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma buildPerm_injective {n : ℕ} :
    Function.Injective (buildPerm (n := n)) := by
  rintro ⟨k₁, c₁, σ₁⟩ ⟨k₂, c₂, σ₂⟩ h
  have hk : k₁ = k₂ := by
    have hlt_absurd : ∀ {a b : Fin (n + 1)} {ca : Fin a.1 ↪ Fin n} {cb : Fin b.1 ↪ Fin n}
        {σa : Equiv.Perm (Fin (n - a.1))} {σb : Equiv.Perm (Fin (n - b.1))},
        a.1 < b.1 → buildPerm ⟨a, ca, σa⟩ ≠ buildPerm ⟨b, cb, σb⟩ := by
      intro a b ca cb σa σb hlt heq
      have h0 : ((buildPerm ⟨a, ca, σa⟩)^[a.1 + 1]) 0 = 0 := by
        rw [buildPerm_iterate_zero, Function.iterate_succ_apply',
          show (finRotate (a.1 + 1))^[a.1] 0 = Fin.last a.1 from
            Fin.ext (finRotate_iterate_zero a.1 le_rfl),
          finRotate_last, permSplitEquiv_inl_zero]
      have h1 : ((buildPerm ⟨b, cb, σb⟩)^[a.1 + 1]) 0 ≠ 0 := by
        rw [buildPerm_iterate_zero]
        have hm : (finRotate (b.1 + 1))^[a.1 + 1] 0 =
            (⟨a.1, hlt⟩ : Fin b.1).succ := by
          ext; exact finRotate_iterate_zero (a.1 + 1) (by omega)
        rw [hm, permSplitEquiv_inl_succ]
        exact Fin.succ_ne_zero _
      exact h1 (by rw [← heq, h0])
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with hlt | hlt
    · exact hlt_absurd hlt h
    · exact hlt_absurd hlt h.symm
  subst hk
  have hc : c₁ = c₂ := by
    ext j
    have hj := congrArg (fun π : Equiv.Perm (Fin (n + 1)) ↦ π^[j.1 + 1] 0) h
    rw [buildPerm_iterate_zero, buildPerm_iterate_zero] at hj
    have hrot : (finRotate (k₁.1 + 1))^[j.1 + 1] 0 = j.succ := by
      ext; exact finRotate_iterate_zero (j.1 + 1) (by omega)
    rw [hrot, permSplitEquiv_inl_succ, permSplitEquiv_inl_succ] at hj
    exact congrArg Fin.val (Fin.succ_injective _ hj)
  subst hc
  have hσ : σ₁ = σ₂ := by
    have hsum := (permSplitEquiv k₁ c₁).permCongr.injective h
    ext j
    have hj := congrArg (fun p : Equiv.Perm (Fin (k₁.1 + 1) ⊕ Fin (n - k₁.1)) ↦
      p (.inr j)) hsum
    exact congrArg Fin.val (by simpa using hj)
  subst hσ; rfl

private lemma card_cyclePermData (n : ℕ) :
    Fintype.card (Σ k : Fin (n + 1), (Fin k.1 ↪ Fin n) × Equiv.Perm (Fin (n - k.1))) =
      Fintype.card (Equiv.Perm (Fin (n + 1))) := by
  classical
  rw [Fintype.card_sigma, Fintype.card_perm, Fintype.card_fin]
  have hterm (k : Fin (n + 1)) :
      Fintype.card ((Fin k.1 ↪ Fin n) × Equiv.Perm (Fin (n - k.1))) = n.factorial := by
    rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin, mul_comm]
    exact Nat.factorial_mul_descFactorial (Nat.lt_succ_iff.1 k.isLt)
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.factorial_succ]

private lemma integral_buildPerm_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (K : X × X → ℂ) {n : ℕ} (k : Fin (n + 1)) (c : Fin k.1 ↪ Fin n)
    (σ : Equiv.Perm (Fin (n - k.1))) :
    (∫ x : Fin (n + 1) → X, ∏ i : Fin (n + 1), K (x i, x (buildPerm ⟨k, c, σ⟩ i))
        ∂(Measure.pi fun _ ↦ μ)) =
      cycleIntegral K μ (k.1 + 1) *
        ∫ v : Fin (n - k.1) → X, ∏ j : Fin (n - k.1), K (v j, v (σ j))
          ∂(Measure.pi fun _ ↦ μ) := by
  have hmp := (measurePreserving_piCongrLeft (fun _ : Fin (n + 1) ↦ μ)
    (permSplitEquiv k c)).integral_comp'
    (g := fun x : Fin (n + 1) → X ↦ ∏ i : Fin (n + 1), K (x i, x (buildPerm ⟨k, c, σ⟩ i)))
  rw [← hmp]
  have heq (y : Fin (k.1 + 1) ⊕ Fin (n - k.1) → X) :
      (∏ i : Fin (n + 1), K (MeasurableEquiv.piCongrLeft (fun _ ↦ X) (permSplitEquiv k c) y i,
          MeasurableEquiv.piCongrLeft (fun _ ↦ X) (permSplitEquiv k c) y
            (buildPerm ⟨k, c, σ⟩ i))) =
        (∏ j : Fin (k.1 + 1), K (y (.inl j), y (.inl (finRotate (k.1 + 1) j)))) *
          (∏ j : Fin (n - k.1), K (y (.inr j), y (.inr (σ j)))) := by
    rw [← (permSplitEquiv k c).prod_comp, Fintype.prod_sum_type, MeasurableEquiv.coe_piCongrLeft]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
      (Finset.prod_congr rfl fun j _ ↦ ?_)
    · rw [buildPerm_apply_inl, Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
    · have hrinr : buildPerm ⟨k, c, σ⟩ (permSplitEquiv k c (.inr j)) =
          permSplitEquiv k c (.inr (σ j)) := by simp [buildPerm]
      rw [hrinr, Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
  simp_rw [heq]
  rw [TauCeti.integral_pi_sum_mul (fun _ ↦ μ)
    (fun u : Fin (k.1 + 1) → X ↦ ∏ j : Fin (k.1 + 1), K (u j, u (finRotate (k.1 + 1) j)))
    (fun v : Fin (n - k.1) → X ↦ ∏ j : Fin (n - k.1), K (v j, v (σ j)))]
  rw [cycleIntegral_succ_eq_finRotate]

private lemma kernelDetIntegral_recurrence {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {K : X × X → ℂ} (hK : Measurable K) {M : ℝ} (hM : ∀ p, ‖K p‖ ≤ M)
    (n : ℕ) :
    ((n + 1 : ℂ)) * (kernelDetIntegral K μ (n + 1) / ((n + 1).factorial : ℂ)) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * cycleIntegral K μ (k + 1) *
        (kernelDetIntegral K μ (n - k) / ((n - k).factorial : ℂ)) := by
  classical
  let e : (Σ k : Fin (n + 1), (Fin k.1 ↪ Fin n) × Equiv.Perm (Fin (n - k.1))) ≃
      Equiv.Perm (Fin (n + 1)) :=
    Equiv.ofBijective buildPerm ((Fintype.bijective_iff_injective_and_card buildPerm).2
      ⟨buildPerm_injective, card_cyclePermData n⟩)
  have hker : kernelDetIntegral K μ (n + 1) =
      ∑ k : Fin (n + 1), (-1 : ℂ) ^ k.1 * (n.descFactorial k.1 : ℂ) *
        cycleIntegral K μ (k.1 + 1) * kernelDetIntegral K μ (n - k.1) := by
    rw [kernelDetIntegral_def]
    simp_rw [det_kernel_eq_sum_perm]
    rw [integral_finsetSum _ fun π _ ↦ integrable_perm_prod hK hM π]
    simp_rw [integral_const_mul]
    have hsum_e :
        (∑ π : Equiv.Perm (Fin (n + 1)), (Equiv.Perm.sign π : ℂ) *
          ∫ x : Fin (n + 1) → X, ∏ i : Fin (n + 1), K (x i, x (π i)) ∂(Measure.pi fun _ ↦ μ)) =
          ∑ d, (Equiv.Perm.sign (e d) : ℂ) *
            ∫ x : Fin (n + 1) → X, ∏ i : Fin (n + 1), K (x i, x (e d i))
              ∂(Measure.pi fun _ ↦ μ) :=
      (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
    rw [hsum_e, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_prod_type]
    have hinner (c : Fin k.1 ↪ Fin n) :
        (∑ σ : Equiv.Perm (Fin (n - k.1)),
          (Equiv.Perm.sign (e ⟨k, c, σ⟩) : ℂ) *
            ∫ x : Fin (n + 1) → X, ∏ i : Fin (n + 1), K (x i, x (e ⟨k, c, σ⟩ i))
              ∂(Measure.pi fun _ ↦ μ)) =
          (-1 : ℂ) ^ k.1 * cycleIntegral K μ (k.1 + 1) * kernelDetIntegral K μ (n - k.1) := by
      have hterm (σ : Equiv.Perm (Fin (n - k.1))) :
          (Equiv.Perm.sign (e ⟨k, c, σ⟩) : ℂ) *
            ∫ x : Fin (n + 1) → X, ∏ i : Fin (n + 1), K (x i, x (e ⟨k, c, σ⟩ i))
              ∂(Measure.pi fun _ ↦ μ) =
            ((-1 : ℂ) ^ k.1 * cycleIntegral K μ (k.1 + 1)) *
              ((Equiv.Perm.sign σ : ℂ) *
                ∫ v : Fin (n - k.1) → X, ∏ j : Fin (n - k.1), K (v j, v (σ j))
                  ∂(Measure.pi fun _ ↦ μ)) := by
        have he_app : e ⟨k, c, σ⟩ = buildPerm ⟨k, c, σ⟩ := rfl
        have hsign : (Equiv.Perm.sign (e ⟨k, c, σ⟩) : ℂ) =
            (-1 : ℂ) ^ k.1 * (Equiv.Perm.sign σ : ℂ) := by
          rw [he_app]; simp [buildPerm]
        rw [hsign, he_app, integral_buildPerm_eq K k c σ]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      rw [kernelDetIntegral_def]
      simp_rw [det_kernel_eq_sum_perm]
      rw [integral_finsetSum _ fun σ _ ↦ integrable_perm_prod hK hM σ]
      simp_rw [integral_const_mul]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hfact_n : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hlhs : ((n + 1 : ℂ)) * (kernelDetIntegral K μ (n + 1) / ((n + 1).factorial : ℂ)) =
      kernelDetIntegral K μ (n + 1) / (n.factorial : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp [hfact_n, h1]
  rw [hlhs, hker, Finset.sum_div, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdesc : (((n - k.1).factorial : ℂ) * (n.descFactorial k.1 : ℂ)) = (n.factorial : ℂ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial (Nat.lt_succ_iff.1 k.isLt)
  have hnk : ((n - k.1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp [hfact_n, hnk]
  rw [← hdesc]; ring

private lemma norm_kernelDetIntegral_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (K : X × X → ℂ) {M : ℝ} (hM : 0 ≤ M) (hK_bd : ∀ p, ‖K p‖ ≤ M)
    (n : ℕ) :
    ‖kernelDetIntegral K μ n‖ ≤ (n : ℝ) ^ ((n : ℝ) / 2) * (M * μ.real Set.univ) ^ n := by
  rw [kernelDetIntegral_def]
  have hvol : (Measure.pi fun _ : Fin n ↦ μ).real Set.univ = (μ.real Set.univ) ^ n := by
    simp [Measure.real, Measure.pi_univ, ENNReal.toReal_pow]
  calc ‖∫ x : Fin n → X, (Matrix.of fun i j ↦ K (x i, x j)).det ∂(Measure.pi fun _ ↦ μ)‖
      ≤ ((n : ℝ) ^ ((n : ℝ) / 2) * M ^ n) * (Measure.pi fun _ : Fin n ↦ μ).real Set.univ :=
        norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦
          Matrix.norm_det_le_rpow_of_le hM fun i j ↦ hK_bd (x i, x j))
    _ = (n : ℝ) ^ ((n : ℝ) / 2) * (M * μ.real Set.univ) ^ n := by
        rw [hvol, mul_pow]; ring

private lemma summable_kernelDetSeries {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (K : X × X → ℂ) {M : ℝ} (hM : 0 ≤ M) (hK_bd : ∀ p, ‖K p‖ ≤ M)
    (R : ℝ) (hR : 0 ≤ R) :
    Summable fun n : ℕ ↦ ‖kernelDetIntegral K μ n / (n.factorial : ℂ)‖ * R ^ n := by
  let B : ℝ := M * μ.real Set.univ
  have hB : 0 ≤ B := mul_nonneg hM ENNReal.toReal_nonneg
  let C : ℝ := max (Real.exp 1 * B * R) 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let N : ℕ := Nat.ceil ((2 * C) ^ 2) + 1
  rw [← summable_nat_add_iff N]
  have hgeom : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + N) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
      (add_left_injective N)
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR _))
    (fun m ↦ ?_) hgeom
  have hn1 : 1 ≤ m + N := by omega
  have hn_pos : (0 : ℝ) < ((m + N : ℕ) : ℝ) := Nat.cast_pos.2 hn1
  have hpow_fac : ((m + N : ℕ) : ℝ) ^ (m + N) / ((m + N).factorial : ℝ) ≤
      Real.exp ((m + N : ℕ) : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg hn_pos.le (m + N + 1)
    exact (Finset.single_le_sum (fun j _ ↦ by positivity)
      (Finset.mem_range.2 (Nat.lt_succ_self (m + N)))).trans hsum
  have hsqrt_ge : 2 * C ≤ Real.sqrt ((m + N : ℕ) : ℝ) := by
    rw [Real.le_sqrt (by positivity) hn_pos.le]
    have hceil : (2 * C) ^ 2 ≤ (N : ℝ) := by
      have : (2 * C) ^ 2 ≤ (Nat.ceil ((2 * C) ^ 2) : ℝ) := Nat.le_ceil _
      have hN : (Nat.ceil ((2 * C) ^ 2) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ _
      exact this.trans hN
    exact hceil.trans (by exact_mod_cast (by omega : N ≤ m + N))
  have hrpow_sq : ((m + N : ℕ) : ℝ) ^ (((m + N : ℕ) : ℝ) / 2) *
      ((m + N : ℕ) : ℝ) ^ (((m + N : ℕ) : ℝ) / 2) = ((m + N : ℕ) : ℝ) ^ (m + N) := by
    rw [← Real.rpow_add hn_pos, add_halves, Real.rpow_natCast]
  have hrpow_sqrt : ((m + N : ℕ) : ℝ) ^ (((m + N : ℕ) : ℝ) / 2) =
      (Real.sqrt ((m + N : ℕ) : ℝ)) ^ (m + N) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (((m + N : ℕ) : ℝ) ^ (1 / 2 : ℝ)) (m + N),
      ← Real.rpow_mul hn_pos.le]; ring_nf
  have hterm_le : ‖kernelDetIntegral K μ (m + N) / ((m + N).factorial : ℂ)‖ * R ^ (m + N) ≤
      (C / Real.sqrt ((m + N : ℕ) : ℝ)) ^ (m + N) := by
    have hdet := norm_kernelDetIntegral_le μ K hM hK_bd (m + N)
    rw [norm_div, Complex.norm_natCast]
    have hfac_pos : (0 : ℝ) < ((m + N).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
    have hdiv_le : ((m + N : ℕ) : ℝ) ^ (((m + N : ℕ) : ℝ) / 2) / ((m + N).factorial : ℝ) ≤
        Real.exp ((m + N : ℕ) : ℝ) / ((m + N : ℕ) : ℝ) ^ (((m + N : ℕ) : ℝ) / 2) := by
      rw [div_le_div_iff₀ hfac_pos (Real.rpow_pos_of_pos hn_pos _), hrpow_sq]
      exact (div_le_iff₀ hfac_pos).1 hpow_fac
    have hexp : Real.exp ((m + N : ℕ) : ℝ) = (Real.exp 1) ^ (m + N) := by
      rw [← Real.exp_nat_mul, mul_one]
    calc (‖kernelDetIntegral K μ (m + N)‖ / ((m + N).factorial : ℝ)) * R ^ (m + N)
        ≤ ((((m + N : ℕ) : ℝ) ^ (((m + N : ℕ) : ℝ) / 2) * B ^ (m + N)) /
            ((m + N).factorial : ℝ)) * R ^ (m + N) := by gcongr
      _ = (((m + N : ℕ) : ℝ) ^ (((m + N : ℕ) : ℝ) / 2) / ((m + N).factorial : ℝ)) *
            (B * R) ^ (m + N) := by rw [mul_pow]; ring
      _ ≤ (Real.exp ((m + N : ℕ) : ℝ) / ((m + N : ℕ) : ℝ) ^ (((m + N : ℕ) : ℝ) / 2)) *
            (B * R) ^ (m + N) := by gcongr
      _ = ((Real.exp 1 * B * R) / Real.sqrt ((m + N : ℕ) : ℝ)) ^ (m + N) := by
          rw [hrpow_sqrt, hexp, mul_pow, mul_pow, div_pow]; ring
      _ ≤ (C / Real.sqrt ((m + N : ℕ) : ℝ)) ^ (m + N) := by gcongr; exact le_max_left _ _
  have hhalf : C / Real.sqrt ((m + N : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hn_pos)]; linarith
  exact hterm_le.trans (pow_le_pow_left₀ (div_nonneg hC.le (Real.sqrt_nonneg _)) hhalf _)

private lemma norm_cycleIntegral_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (K : X × X → ℂ) {M : ℝ} (hK_bd : ∀ p, ‖K p‖ ≤ M) (k : ℕ) :
    ‖cycleIntegral K μ (k + 1)‖ ≤ (M * μ.real Set.univ) ^ (k + 1) := by
  rw [cycleIntegral_succ_eq_finRotate]
  have hvol :
      (Measure.pi fun _ : Fin (k + 1) ↦ μ).real Set.univ = (μ.real Set.univ) ^ (k + 1) := by
    simp [Measure.real, Measure.pi_univ, ENNReal.toReal_pow]
  calc ‖∫ x : Fin (k + 1) → X, ∏ i : Fin (k + 1), K (x i, x (finRotate (k + 1) i))
          ∂(Measure.pi fun _ ↦ μ)‖
      ≤ M ^ (k + 1) * (Measure.pi fun _ : Fin (k + 1) ↦ μ).real Set.univ :=
        norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ by
          rw [norm_prod]
          calc (∏ i : Fin (k + 1), ‖K (x i, x (finRotate (k + 1) i))‖)
              ≤ ∏ _i : Fin (k + 1), M := by gcongr; exact hK_bd _
            _ = M ^ (k + 1) := by simp)
    _ = (M * μ.real Set.univ) ^ (k + 1) := by rw [hvol, mul_pow]

private lemma mem_traceClass_comp_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A B : H →L[ℂ] H) (hB : B.nuclearENorm < ∞) :
    (A ∘L B) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
    TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]
  calc (A ∘L B).nuclearENorm
      = (A ∘L B ∘L ContinuousLinearMap.id ℂ H).nuclearENorm := rfl
    _ ≤ ‖A‖ₑ * B.nuclearENorm * ‖ContinuousLinearMap.id ℂ H‖ₑ :=
        ContinuousLinearMap.nuclearENorm_comp_comp_le _ _ _
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hB) eNorm_lt_top

private lemma kernelDetSeries_differentiable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (K : X × X → ℂ) {M : ℝ} (hM : 0 ≤ M) (hK_bd : ∀ p, ‖K p‖ ≤ M) :
    Differentiable ℂ fun w : ℂ ↦
      ∑' n : ℕ, (kernelDetIntegral K μ n / (n.factorial : ℂ)) * w ^ n := by
  intro w
  let a : ℕ → ℂ := fun n ↦ kernelDetIntegral K μ n / (n.factorial : ℂ)
  have hball : DifferentiableOn ℂ (fun u ↦ ∑' n : ℕ, a n * u ^ n) (Metric.ball 0 (‖w‖ + 1)) :=
    Complex.differentiableOn_tsum_of_summable_norm
      (summable_kernelDetSeries μ K hM hK_bd (‖w‖ + 1) (by positivity))
      (fun n ↦ ((differentiable_const (a n)).mul (differentiable_id.pow n)).differentiableOn)
      Metric.isOpen_ball
      fun n u hu ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg u) (mem_ball_zero_iff.1 hu).le n) (norm_nonneg _)
  exact hball.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [Metric.mem_ball]))

private lemma norm_cycleSeries_summable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (K : X × X → ℂ) {M : ℝ} (hM : 0 ≤ M) (hK_bd : ∀ p, ‖K p‖ ≤ M)
    {r₀ : ℝ} (hBr₀ : M * μ.real Set.univ * r₀ < 1) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) r₀) :
    Summable fun k : ℕ ↦ ‖(-1 : ℂ) ^ k * cycleIntegral K μ (k + 1) * w ^ k‖ := by
  let B : ℝ := M * μ.real Set.univ
  have hB : 0 ≤ B := mul_nonneg hM ENNReal.toReal_nonneg
  have hw_lt : B * ‖w‖ < 1 :=
    (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hw).le hB).trans_lt hBr₀
  refine ((summable_geometric_of_lt_one (by positivity) hw_lt).mul_left B).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  calc ‖cycleIntegral K μ (k + 1)‖ * ‖w‖ ^ k ≤ B ^ (k + 1) * ‖w‖ ^ k :=
        mul_le_mul_of_nonneg_right (norm_cycleIntegral_le μ K hK_bd k)
          (pow_nonneg (norm_nonneg w) _)
    _ = B * (B * ‖w‖) ^ k := by rw [pow_succ', mul_pow]; ring

private lemma cycleSeries_antideriv_hasDerivAt {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (K : X × X → ℂ) {M : ℝ} (hM : 0 ≤ M) (hK_bd : ∀ p, ‖K p‖ ≤ M)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hBr₀ : M * μ.real Set.univ * r₀ < 1)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) r₀) :
    HasDerivAt (fun u : ℂ ↦ - ∑' k : ℕ, (-1 : ℂ) ^ k * cycleIntegral K μ (k + 1) *
        (u ^ (k + 1) / ((k + 1 : ℕ) : ℂ)))
      (- ∑' k : ℕ, (-1 : ℂ) ^ k * cycleIntegral K μ (k + 1) * w ^ k) w := by
  let B : ℝ := M * μ.real Set.univ
  have hB : 0 ≤ B := mul_nonneg hM ENNReal.toReal_nonneg
  let term : ℕ → ℂ → ℂ := fun k u ↦ (-1 : ℂ) ^ k * cycleIntegral K μ (k + 1) *
    (u ^ (k + 1) / ((k + 1 : ℕ) : ℂ))
  have hu_sum : Summable fun k : ℕ ↦ B * r₀ * (B * r₀) ^ k :=
    (summable_geometric_of_lt_one (mul_nonneg hB hr₀.le) hBr₀).mul_left (B * r₀)
  have hterm_diff (k : ℕ) : DifferentiableOn ℂ (term k) (Metric.ball 0 r₀) :=
    ((differentiable_const _).mul ((differentiable_id.pow (k + 1)).div_const _)).differentiableOn
  have hterm_le (k : ℕ) (u : ℂ) (hu : u ∈ Metric.ball (0 : ℂ) r₀) :
      ‖term k u‖ ≤ B * r₀ * (B * r₀) ^ k := by
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    dsimp only [term]
    simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
    calc ‖cycleIntegral K μ (k + 1)‖ * (‖u‖ ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
        ≤ B ^ (k + 1) * (r₀ ^ (k + 1) / 1) := by
          gcongr
          · exact norm_cycleIntegral_le μ K hK_bd k
          · exact (mem_ball_zero_iff.1 hu).le
      _ = B * r₀ * (B * r₀) ^ k := by rw [div_one, pow_succ', pow_succ', mul_pow]; ring
  have hsum_deriv :=
    Complex.hasSum_deriv_of_summable_norm hu_sum hterm_diff Metric.isOpen_ball hterm_le hw
  have hterm_deriv (k : ℕ) :
      deriv (term k) w = (-1 : ℂ) ^ k * cycleIntegral K μ (k + 1) * w ^ k := by
    have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
    have hd : HasDerivAt (term k) ((-1 : ℂ) ^ k * cycleIntegral K μ (k + 1) * w ^ k) w :=
      (((hasDerivAt_pow (k + 1) w).div_const ((k + 1 : ℕ) : ℂ)).const_mul
        ((-1 : ℂ) ^ k * cycleIntegral K μ (k + 1))).congr_deriv (by
        simp only [Nat.cast_succ, Nat.add_sub_cancel]
        field_simp [hne])
    exact hd.deriv
  simp_rw [hterm_deriv] at hsum_deriv
  have hpos_diff : DifferentiableOn ℂ (fun u ↦ ∑' k, term k u) (Metric.ball 0 r₀) :=
    Complex.differentiableOn_tsum_of_summable_norm hu_sum hterm_diff Metric.isOpen_ball hterm_le
  have hderiv_eq : deriv (fun u ↦ ∑' k, term k u) w =
      ∑' k : ℕ, (-1 : ℂ) ^ k * cycleIntegral K μ (k + 1) * w ^ k :=
    hsum_deriv.tsum_eq.symm
  have hpos_hasDeriv : HasDerivAt (fun u ↦ ∑' k, term k u)
      (∑' k : ℕ, (-1 : ℂ) ^ k * cycleIntegral K μ (k + 1) * w ^ k) w := by
    rw [← hderiv_eq]
    exact (hpos_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
  exact hpos_hasDeriv.neg

private lemma kernelDetSeries_hasDerivAt {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {K : X × X → ℂ} (hK_meas : Measurable K) {M : ℝ} (hM : 0 ≤ M)
    (hK_bd : ∀ p, ‖K p‖ ≤ M) {r₀ : ℝ} (hr₀ : 0 < r₀) (hBr₀ : M * μ.real Set.univ * r₀ < 1)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) r₀) :
    HasDerivAt (fun u : ℂ ↦ ∑' n : ℕ, (kernelDetIntegral K μ n / (n.factorial : ℂ)) * u ^ n)
      ((∑' k : ℕ, (-1 : ℂ) ^ k * cycleIntegral K μ (k + 1) * w ^ k) *
        (∑' n : ℕ, (kernelDetIntegral K μ n / (n.factorial : ℂ)) * w ^ n)) w := by
  let a : ℕ → ℂ := fun n ↦ kernelDetIntegral K μ n / (n.factorial : ℂ)
  let F : ℂ → ℂ := fun u ↦ ∑' n : ℕ, a n * u ^ n
  let g : ℂ := ∑' k : ℕ, (-1 : ℂ) ^ k * cycleIntegral K μ (k + 1) * w ^ k
  have hterm_diff (n : ℕ) : DifferentiableOn ℂ (fun u ↦ a n * u ^ n) (Metric.ball 0 r₀) :=
    ((differentiable_const _).mul (differentiable_id.pow n)).differentiableOn
  have hsum_deriv := Complex.hasSum_deriv_of_summable_norm
    (summable_kernelDetSeries μ K hM hK_bd r₀ hr₀.le) hterm_diff Metric.isOpen_ball
    (fun n u hu ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg u) (mem_ball_zero_iff.1 hu).le n) (norm_nonneg _)) hw
  have hderiv_val : deriv F w = ∑' n : ℕ, ((n + 1 : ℂ) * a (n + 1)) * w ^ n := by
    have h0 : deriv (fun u : ℂ ↦ a 0 * u ^ 0) w = 0 := by simp
    have hs (n : ℕ) : deriv (fun u : ℂ ↦ a (n + 1) * u ^ (n + 1)) w =
        ((n + 1 : ℂ) * a (n + 1)) * w ^ n := by
      have hd : HasDerivAt (fun u : ℂ ↦ a (n + 1) * u ^ (n + 1))
          (((n + 1 : ℂ) * a (n + 1)) * w ^ n) w :=
        ((hasDerivAt_pow (n + 1) w).const_mul (a (n + 1))).congr_deriv (by
          simp only [Nat.cast_succ, Nat.add_sub_cancel]; ring)
      exact hd.deriv
    rw [← hsum_deriv.tsum_eq, hsum_deriv.summable.tsum_eq_zero_add, h0, zero_add]
    exact tsum_congr hs
  have hF_norm_sum : Summable fun n : ℕ ↦ ‖a n * w ^ n‖ := by
    refine (summable_kernelDetSeries μ K hM hK_bd ‖w‖ (norm_nonneg w)).congr fun n ↦ ?_
    rw [norm_mul, norm_pow]
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (norm_cycleSeries_summable μ K hM hK_bd hBr₀ hw) hF_norm_sum
  have hrec_eq : deriv F w = g * F w := by
    rw [hderiv_val, hcauchy]
    refine tsum_congr fun n ↦ ?_
    rw [kernelDetIntegral_recurrence hK_meas hK_bd n, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hpow : w ^ k * w ^ (n - k) = w ^ n := by rw [← pow_add, Nat.add_sub_cancel' hkn]
    dsimp only [a]
    calc (-1 : ℂ) ^ k * cycleIntegral K μ (k + 1) *
            (kernelDetIntegral K μ (n - k) / ((n - k).factorial : ℂ)) * w ^ n
        = (-1 : ℂ) ^ k * cycleIntegral K μ (k + 1) *
            (kernelDetIntegral K μ (n - k) / ((n - k).factorial : ℂ)) *
              (w ^ k * w ^ (n - k)) := by rw [hpow]
      _ = (-1 : ℂ) ^ k * cycleIntegral K μ (k + 1) * w ^ k *
            (kernelDetIntegral K μ (n - k) / ((n - k).factorial : ℂ) * w ^ (n - k)) := by ring
  rw [← hrec_eq]
  exact (kernelDetSeries_differentiable μ K hM hK_bd w).hasDerivAt

private lemma fredholmDet_smul_hasDerivAt_cycleSeries {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {K : X × X → ℂ} (hK_meas : Measurable K)
    (hK_bd : ∃ C : ℝ, ∀ p, ‖K p‖ ≤ C) (K_Lp : Lp ℂ 2 (μ.prod μ))
    (hK_ae : (K_Lp : X × X → ℂ) =ᵐ[μ.prod μ] K)
    (hT_tc : (hilbertSchmidtIntegralCLM K_Lp).nuclearENorm < ∞)
    (hT_tr : (hilbertSchmidtIntegralCLM K_Lp).operatorTrace = ∫ x, K (x, x) ∂μ)
    {M r₀ : ℝ} (hM : 0 ≤ M) (hK_M : ∀ p, ‖K p‖ ≤ M) (hBr₀ : M * μ.real Set.univ * r₀ < 1)
    (hTr₀ : ‖hilbertSchmidtIntegralCLM K_Lp‖ * r₀ < 1)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) r₀) :
    HasDerivAt (fun u : ℂ ↦ (u • hilbertSchmidtIntegralCLM K_Lp).hilbertFredholmDet)
      ((w • hilbertSchmidtIntegralCLM K_Lp).hilbertFredholmDet *
        ∑' k : ℕ, (-1 : ℂ) ^ k * cycleIntegral K μ (k + 1) * w ^ k) w := by
  let T := hilbertSchmidtIntegralCLM K_Lp
  have hnorm_lt : ‖-(w • T)‖ < 1 := by
    rw [norm_neg, norm_smul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hw).le (norm_nonneg T)).trans_lt hTr₀
  let u := Units.oneSub (-(w • T)) hnorm_lt
  have hu : (u : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = 1 + w • T := by simp [u, sub_neg_eq_add]
  have hjac := ContinuousLinearMap.hasDerivAt_fredholmDet_of_tendsto_nuclearENorm
    (A := fun z : ℂ ↦ z • T) (A' := T) (z₀ := w)
    (by rw [ContinuousLinearMap.nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hT_tc)
    hT_tc
    (Eventually.of_forall fun z ↦ by
      rw [ContinuousLinearMap.nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hT_tc)
    (by
      have hzero :
          (fun z : ℂ ↦ (z⁻¹ • ((w + z) • T - w • T) - T).nuclearENorm.toReal) =ᶠ[𝓝[≠] 0] 0 := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hz0 : z ≠ 0 := Set.mem_compl_singleton_iff.1 hz
        rw [← sub_smul, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hz0, one_smul, sub_self,
          ContinuousLinearMap.nuclearENorm_zero, ENNReal.toReal_zero, Pi.zero_apply]
      exact tendsto_const_nhds.congr' hzero.symm)
    hu
  have hu_inv_tr : (u.inv ∘L T).operatorTrace =
      ∑' k : ℕ, (-1 : ℂ) ^ k * cycleIntegral K μ (k + 1) * w ^ k := by
    have hgeom := (summable_geometric_of_norm_lt_one hnorm_lt).hasSum
    have hu_inv : (∑' k : ℕ, (-(w • T)) ^ k) = u.inv := rfl
    rw [hu_inv] at hgeom
    have hdiff_tend : Tendsto (fun N : ℕ ↦ ‖(u.inv ∘L T).operatorTrace -
        ∑ k ∈ Finset.range N, ((-1 : ℂ) ^ k * cycleIntegral K μ (k + 1) * w ^ k)‖)
        atTop (𝓝 0) := by
      have hpart_lim : Tendsto (fun N : ℕ ↦
          ‖u.inv - ∑ k ∈ Finset.range N, (-(w • T)) ^ k‖ * T.nuclearENorm.toReal)
          atTop (𝓝 0) := by
        have h1 := tendsto_iff_norm_sub_tendsto_zero.1 hgeom.tendsto_sum_nat
        have h3 :
            Tendsto (fun N : ℕ ↦ ‖u.inv - ∑ k ∈ Finset.range N, (-(w • T)) ^ k‖) atTop (𝓝 0) :=
          h1.congr fun N ↦ norm_sub_rev _ _
        simpa using h3.mul_const T.nuclearENorm.toReal
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hpart_lim
      let S_N : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := ∑ k ∈ Finset.range N, (-(w • T)) ^ k
      let R_N := u.inv - S_N
      have hRN_mem := mem_traceClass_comp_left R_N T hT_tc
      have hsum_tr : (∑ k ∈ Finset.range N, ((-1 : ℂ) ^ k * cycleIntegral K μ (k + 1) * w ^ k)) =
          (S_N ∘L T).operatorTrace := by
        have hcomp_sum : S_N ∘L T = ∑ k ∈ Finset.range N, (((-(w • T)) ^ k) ∘L T) := by
          ext v; simp [S_N]
        rw [hcomp_sum]
        have hadd_sum : (∑ k ∈ Finset.range N, (((-(w • T)) ^ k) ∘L T)).operatorTrace =
            ∑ k ∈ Finset.range N, (((-(w • T)) ^ k) ∘L T).operatorTrace := by
          have hcarrier : (⟨∑ k ∈ Finset.range N, (((-(w • T)) ^ k) ∘L T),
              by rw [← hcomp_sum]; exact mem_traceClass_comp_left S_N T hT_tc⟩ :
              ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge (Lp ℂ 2 μ)
                (Lp ℂ 2 μ)).Carrier) =
              ∑ k ∈ Finset.range N,
                ⟨((-(w • T)) ^ k) ∘L T, mem_traceClass_comp_left _ T hT_tc⟩ := by
            apply TauCeti.OperatorGauge.Carrier.ext
            conv_rhs =>
              rw [← TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply, map_sum]
            simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply]
          have htr := congrArg (TauCeti.traceClassTraceCLM ℂ (Lp ℂ 2 μ)) hcarrier
          rw [map_sum] at htr
          simpa only [TauCeti.traceClassTraceCLM_apply] using htr
        rw [hadd_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hpow_eq : ((-(w • T)) ^ k) ∘L T = ((-1 : ℂ) ^ k * w ^ k) • (T ^ (k + 1)) := by
          have hpowk : (-(w • T)) ^ k = ((-1 : ℂ) ^ k * w ^ k) • (T ^ k) := by
            rw [← neg_smul, smul_pow, neg_eq_neg_one_mul, mul_pow]
          rw [← ContinuousLinearMap.mul_def, hpowk, smul_mul_assoc, ← pow_succ]
        rw [hpow_eq, ContinuousLinearMap.operatorTrace_smul,
          operatorTrace_pow_hilbertSchmidtIntegralCLM hK_meas hK_bd K_Lp hK_ae hT_tr k]
        ring
      have hsub_tr : (u.inv ∘L T).operatorTrace - (S_N ∘L T).operatorTrace =
          (R_N ∘L T).operatorTrace := by
        have heq : (⟨u.inv ∘L T, mem_traceClass_comp_left u.inv T hT_tc⟩ :
            ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge (Lp ℂ 2 μ)
              (Lp ℂ 2 μ)).Carrier) -
            ⟨S_N ∘L T, mem_traceClass_comp_left S_N T hT_tc⟩ = ⟨R_N ∘L T, hRN_mem⟩ := by
          ext v; simp [R_N]
        have htr := congrArg (TauCeti.traceClassTraceCLM ℂ (Lp ℂ 2 μ)) heq
        rw [map_sub] at htr
        simpa only [TauCeti.traceClassTraceCLM_apply] using htr
      rw [hsum_tr, hsub_tr]
      have hle1 := ContinuousLinearMap.norm_operatorTrace_le_nuclearENorm hRN_mem
      have hle2 : (R_N ∘L T).nuclearENorm ≤ ‖R_N‖ₑ * T.nuclearENorm := by
        calc (R_N ∘L T).nuclearENorm
            = (R_N ∘L T ∘L ContinuousLinearMap.id ℂ (Lp ℂ 2 μ)).nuclearENorm := rfl
          _ ≤ ‖R_N‖ₑ * T.nuclearENorm * ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 μ)‖ₑ :=
              ContinuousLinearMap.nuclearENorm_comp_comp_le _ _ _
          _ ≤ ‖R_N‖ₑ * T.nuclearENorm * 1 := by
              gcongr; rw [← ofReal_norm]
              exact (ENNReal.ofReal_le_ofReal ContinuousLinearMap.norm_id_le).trans_eq
                ENNReal.ofReal_one
          _ = ‖R_N‖ₑ * T.nuclearENorm := mul_one _
      have hle3 : (R_N ∘L T).nuclearENorm.toReal ≤ ‖R_N‖ * T.nuclearENorm.toReal := by
        have hfin : (‖R_N‖ₑ * T.nuclearENorm) ≠ ∞ := ENNReal.mul_ne_top eNorm_ne_top hT_tc.ne
        calc (R_N ∘L T).nuclearENorm.toReal
            ≤ (‖R_N‖ₑ * T.nuclearENorm).toReal := ENNReal.toReal_mono hfin hle2
          _ = ‖R_N‖ * T.nuclearENorm.toReal := by rw [ENNReal.toReal_mul, toReal_eNorm]
      exact hle1.trans hle3
    have hhasSum_tr : HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ k * cycleIntegral K μ (k + 1) * w ^ k)
        (u.inv ∘L T).operatorTrace := by
      rw [hasSum_iff_tendsto_nat_of_summable_norm (norm_cycleSeries_summable μ K hM hK_M hBr₀ hw),
        tendsto_iff_norm_sub_tendsto_zero]
      exact hdiff_tend.congr fun N ↦ norm_sub_rev _ _
    exact hhasSum_tr.tsum_eq.symm
  rwa [hu_inv_tr] at hjac

/-- **Fredholm's (1903) determinant kernel series expansion.** For a bounded measurable kernel `K`
on a finite measure space `(X, μ)` representing a trace-class integral operator
`T := hilbertSchmidtIntegralCLM K_Lp` with `T.operatorTrace = ∫ x, K (x, x) ∂μ`,
`(z • T).hilbertFredholmDet = 1 + ∑' n : ℕ, (z ^ (n + 1) / ((n + 1).factorial : ℂ)) *
kernelDetIntegral K μ (n + 1)` for every `z : ℂ`. -/
theorem fredholmDet_hilbertSchmidtIntegralCLM_eq_tsum
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {K : X × X → ℂ} (hK_meas : Measurable K) (hK_bd : ∃ C : ℝ, ∀ p, ‖K p‖ ≤ C)
    (K_Lp : Lp ℂ 2 (μ.prod μ)) (hK_ae : (K_Lp : X × X → ℂ) =ᵐ[μ.prod μ] K)
    (hT_tc : (hilbertSchmidtIntegralCLM K_Lp).nuclearENorm < ∞)
    (hT_tr : (hilbertSchmidtIntegralCLM K_Lp).operatorTrace = ∫ x, K (x, x) ∂μ)
    (z : ℂ) :
    (z • hilbertSchmidtIntegralCLM K_Lp).hilbertFredholmDet =
      1 + ∑' n : ℕ, (z ^ (n + 1) / ((n + 1).factorial : ℂ)) *
        kernelDetIntegral K μ (n + 1) := by
  obtain ⟨C, hC⟩ := hK_bd
  let M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right C 0
  have hK_M : ∀ p, ‖K p‖ ≤ M := fun p ↦ (hC p).trans (le_max_left C 0)
  let T := hilbertSchmidtIntegralCLM K_Lp
  let B : ℝ := M * μ.real Set.univ
  have hB : 0 ≤ B := mul_nonneg hM ENNReal.toReal_nonneg
  let r₀ : ℝ := (B + ‖T‖ + 1)⁻¹
  have hr₀ : 0 < r₀ := inv_pos.2 (by positivity)
  have hBr₀ : B * r₀ < 1 := by
    have hpos : 0 < B + ‖T‖ + 1 := by positivity
    rw [mul_inv_lt_iff₀ hpos]; linarith [norm_nonneg T]
  have hTr₀ : ‖T‖ * r₀ < 1 := by
    have hpos : 0 < B + ‖T‖ + 1 := by positivity
    rw [mul_inv_lt_iff₀ hpos]; linarith
  let a : ℕ → ℂ := fun n ↦ kernelDetIntegral K μ n / (n.factorial : ℂ)
  let F : ℂ → ℂ := fun w ↦ ∑' n : ℕ, a n * w ^ n
  let d : ℂ → ℂ := fun w ↦ (w • T).hilbertFredholmDet
  let g : ℂ → ℂ := fun w ↦ ∑' k : ℕ, (-1 : ℂ) ^ k * cycleIntegral K μ (k + 1) * w ^ k
  let G : ℂ → ℂ := fun w ↦ - ∑' k : ℕ, (-1 : ℂ) ^ k * cycleIntegral K μ (k + 1) *
    (w ^ (k + 1) / ((k + 1 : ℕ) : ℂ))
  have heq_ball : ∀ w ∈ Metric.ball (0 : ℂ) r₀, F w = d w := by
    let H₁ : ℂ → ℂ := fun w ↦ F w * Complex.exp (G w)
    let H₂ : ℂ → ℂ := fun w ↦ d w * Complex.exp (G w)
    have hF_deriv {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) r₀) : HasDerivAt F (g w * F w) w :=
      kernelDetSeries_hasDerivAt μ hK_meas hM hK_M hr₀ hBr₀ hw
    have hd_deriv {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) r₀) : HasDerivAt d (d w * g w) w :=
      fredholmDet_smul_hasDerivAt_cycleSeries hK_meas ⟨C, hC⟩ K_Lp hK_ae hT_tc hT_tr hM hK_M
        hBr₀ hTr₀ hw
    have hG_deriv {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) r₀) : HasDerivAt G (- g w) w :=
      cycleSeries_antideriv_hasDerivAt μ K hM hK_M hr₀ hBr₀ hw
    have hH₁ : ∀ w ∈ Metric.ball (0 : ℂ) r₀, deriv H₁ w = 0 := fun w hw ↦
      ((hF_deriv hw).mul ((hG_deriv hw).cexp)).deriv.trans (by ring)
    have hH₂ : ∀ w ∈ Metric.ball (0 : ℂ) r₀, deriv H₂ w = 0 := fun w hw ↦
      ((hd_deriv hw).mul ((hG_deriv hw).cexp)).deriv.trans (by ring)
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := Metric.mem_ball_self hr₀
    have hF0 : F 0 = 1 := by
      dsimp only [F]
      rw [tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]
      simp [a]
    have hd0 : d 0 = 1 := by simp [d, ContinuousLinearMap.hilbertFredholmDet_zero]
    have hG0 : G 0 = 0 := by simp [G]
    intro w hw
    have h1 : H₁ w = H₁ 0 := Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball 0 r₀).isPreconnected
      (fun u hu ↦
        ((hF_deriv hu).mul ((hG_deriv hu).cexp)).differentiableAt.differentiableWithinAt)
      hH₁ hw h0_mem
    have h2 : H₂ w = H₂ 0 := Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball 0 r₀).isPreconnected
      (fun u hu ↦
        ((hd_deriv hu).mul ((hG_deriv hu).cexp)).differentiableAt.differentiableWithinAt)
      hH₂ hw h0_mem
    have h12 : H₁ w = H₂ w := by rw [h1, h2]; simp [H₁, H₂, hF0, hd0, hG0]
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) h12
  have hF_an : AnalyticOnNhd ℂ F Set.univ := Complex.analyticOnNhd_univ_iff_differentiable.2
    (kernelDetSeries_differentiable μ K hM hK_M)
  have hd_an : AnalyticOnNhd ℂ d Set.univ := Complex.analyticOnNhd_univ_iff_differentiable.2
    (ContinuousLinearMap.differentiable_fredholmDet_smul hT_tc)
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), F w = d w :=
    ((Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr₀) heq_ball).filter_mono
      nhdsWithin_le_nhds).frequently
  have heq_all : d z = F z :=
    (hF_an.eqOn_of_preconnected_of_frequently_eq hd_an isPreconnected_univ (Set.mem_univ 0)
      hfreq (Set.mem_univ z)).symm
  have hF_sum : Summable fun n : ℕ ↦ a n * z ^ n := by
    refine .of_norm ((summable_kernelDetSeries μ K hM hK_M ‖z‖ (norm_nonneg z)).congr fun n ↦ ?_)
    rw [norm_mul, norm_pow]
  change d z = _
  rw [heq_all]
  dsimp only [F]
  rw [hF_sum.tsum_eq_zero_add]
  have ha0 : a 0 * z ^ 0 = 1 := by simp [a]
  rw [ha0]
  refine congrArg (1 + ·) (tsum_congr fun n ↦ ?_)
  dsimp only [a]; ring

/-- **Bornemann (2010) Nyström determinant comparison formula.** For a bounded measurable kernel
`K` on `(X, μ)` representing a trace-class operator `T := hilbertSchmidtIntegralCLM K_Lp` with
`T.operatorTrace = ∫ x, K (x, x) ∂μ`, and any finite quadrature nodes `r : Fin m → X` and weights
`w : Fin m → ℂ`,
`(z • T).hilbertFredholmDet - det(I + z (w_j K(r_i, r_j)))` equals the signed difference of
integrated and quadrature-discretized principal-minor series. -/
theorem fredholmDet_sub_nystromDet_eq_tsum
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {K : X × X → ℂ} (hK_meas : Measurable K) (hK_bd : ∃ C : ℝ, ∀ p, ‖K p‖ ≤ C)
    (K_Lp : Lp ℂ 2 (μ.prod μ)) (hK_ae : (K_Lp : X × X → ℂ) =ᵐ[μ.prod μ] K)
    (hT_tc : (hilbertSchmidtIntegralCLM K_Lp).nuclearENorm < ∞)
    (hT_tr : (hilbertSchmidtIntegralCLM K_Lp).operatorTrace = ∫ x, K (x, x) ∂μ)
    {m : ℕ} (r : Fin m → X) (w : Fin m → ℂ) (z : ℂ) :
    (z • hilbertSchmidtIntegralCLM K_Lp).hilbertFredholmDet -
        (1 + z • Matrix.of fun i j ↦ w j * K (r i, r j)).det =
      ∑' n : ℕ, (z ^ (n + 1) / ((n + 1).factorial : ℂ)) *
        (kernelDetIntegral K μ (n + 1) -
          ∑ f : Fin (n + 1) → Fin m, (∏ a : Fin (n + 1), w (f a)) *
            (Matrix.of fun a b ↦ K (r (f a), r (f b))).det) := by
  rw [fredholmDet_hilbertSchmidtIntegralCLM_eq_tsum hK_meas hK_bd K_Lp hK_ae hT_tc hT_tr z,
    Matrix.det_one_add_smul_mul_col_eq_tsum w (fun i j ↦ K (r i, r j)) z,
    add_sub_add_left_eq_sub]
  obtain ⟨C, hC⟩ := hK_bd
  have hsum1 : Summable fun n : ℕ ↦
      (z ^ (n + 1) / ((n + 1).factorial : ℂ)) * kernelDetIntegral K μ (n + 1) := by
    have hs : Summable fun n : ℕ ↦ (kernelDetIntegral K μ n / (n.factorial : ℂ)) * z ^ n :=
      ((summable_kernelDetSeries μ K (le_max_right C 0)
        (fun p ↦ (hC p).trans (le_max_left C 0)) ‖z‖ (norm_nonneg z)).congr
        fun n ↦ by rw [norm_mul, norm_pow]).of_norm
    exact ((summable_nat_add_iff 1).2 hs).congr fun n ↦ by ring
  have hsum2 : Summable fun n : ℕ ↦ (z ^ (n + 1) / ((n + 1).factorial : ℂ)) *
      ∑ f : Fin (n + 1) → Fin m, (∏ b : Fin (n + 1), w (f b)) *
        (Matrix.of fun a b ↦ K (r (f a), r (f b))).det := by
    refine summable_of_ne_finset_zero (s := Finset.range m) fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    have hzero : ∑ f : Fin (n + 1) → Fin m, (∏ b : Fin (n + 1), w (f b)) *
        (Matrix.of fun a b ↦ K (r (f a), r (f b))).det = 0 := by
      refine Finset.sum_eq_zero fun f _ ↦ ?_
      have hnot : ¬ Injective f := fun hinj ↦ by
        have hle := Fintype.card_le_of_injective f hinj
        simp at hle; omega
      rw [Injective] at hnot; push Not at hnot
      obtain ⟨a, b, hfab, hab⟩ := hnot
      rw [Matrix.det_zero_of_row_eq hab (funext fun c ↦ by simp [hfab]), mul_zero]
    rw [hzero, mul_zero]
  rw [← hsum1.tsum_sub hsum2]
  exact tsum_congr fun n ↦ by rw [← mul_sub]

end FredholmSeries

end MeasureTheory

end
