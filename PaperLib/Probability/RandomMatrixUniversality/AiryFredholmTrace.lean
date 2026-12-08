module

public import PaperLib.Probability.RandomMatrixUniversality.AiryTraceDeriv
public import PaperLib.Probability.RandomMatrixUniversality.EdgeUniversality

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Airy Fredholm Determinants, Spectral Lower Bound, and Log-Determinant Derivatives

This module connects the Airy operator and trace-derivative theory (`AiryTraceDeriv`) to the
GUE and GOE Fredholm determinants defined in `EdgeUniversality`:

1. Translation invariance identifies `airyFredholmTerm k s` and `airyHankelFredholmTerm k s`
   with `fredholmTerm (airyShiftedKernelFun s) k` and `fredholmTerm (airyHankelKernelFun s) k`,
   yielding the exponential trace representations for `airyGUEParamDet lam s` and
   `tracyWidomGOECdf s`.
2. Self-adjointness of `airyHankelOp s` gives `‖B_s ^ n‖ = ‖B_s‖ ^ n` and the spectral trace
   lower bound `airyOpNorm s ^ (m + 1) ≤ kernelTracePow (airyShiftedKernelFun s) m`, hence
   `-Real.log (1 - lam * airyOpNorm s) ≤ -airyGUELogDet lam s`.
3. Term-by-term differentiation yields the exact parameter derivatives and `+∞` limits of
   `airyGUELogDet lam` and `airyGOELogDet`.
-/

public section
noncomputable section

open MeasureTheory Filter Topology Real InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace ProbabilityTheory

open PaperLib.Probability.RandomMatrixUniversality

/-! ### Continuity, decay, and translation identification of Airy Fredholm terms -/

private lemma integral_exp_neg_mul_Ioi_zero {a : ℝ} (ha : 0 < a) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x) = a⁻¹ := by
  have h := integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  rw [h, mul_zero, Real.exp_zero, div_neg, neg_div, neg_neg, one_div]

private lemma integrableOn_exp_neg_mul_Ioi_zero {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ Real.exp (-a * x)) airyPosMeasure :=
  integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0

private lemma measurePreserving_add_right_Ioi (a : ℝ) :
    MeasurePreserving (fun u : ℝ ↦ u + a) airyPosMeasure (volume.restrict (Set.Ioi a)) := by
  have hmp : MeasurePreserving (fun u : ℝ ↦ u + a) (volume : Measure ℝ) volume :=
    measurePreserving_add_right volume a
  have hpre : (fun u : ℝ ↦ u + a) ⁻¹' Set.Ioi a = Set.Ioi (0 : ℝ) := by
    ext u; simp [Set.mem_Ioi]
  have h := hmp.restrict_preimage_emb (MeasurableEquiv.addRight a).measurableEmbedding (Set.Ioi a)
  simpa only [hpre] using h

private lemma integral_Ioi_add_right_eq (f : ℝ → ℝ) (a : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), f (x + a) = ∫ u in Set.Ioi a, f u :=
  (measurePreserving_add_right_Ioi a).integral_comp
    (MeasurableEquiv.addRight a).measurableEmbedding f

private lemma continuous_airyHankelKernelFun (s : ℝ) : Continuous (airyHankelKernelFun s) := by
  have h : airyHankelKernelFun s = fun p : ℝ × ℝ ↦ Real.airyAi (p.1 + p.2 + s) := rfl
  rw [h]
  exact Real.contDiff_airyAi.continuous.comp
    ((continuous_fst.add continuous_snd).add continuous_const)

private lemma continuous_airyShiftedKernelFun (s : ℝ) : Continuous (airyShiftedKernelFun s) := by
  have h : airyShiftedKernelFun s =
      Complex.re ∘ Function.uncurry airyKernel ∘
        fun p : ℝ × ℝ ↦ (((p.1 + s : ℝ) : ℂ), ((p.2 + s : ℝ) : ℂ)) := rfl
  rw [h]
  exact Complex.continuous_re.comp (continuous_uncurry_airyKernel.comp
    ((Complex.continuous_ofReal.comp (continuous_fst.add continuous_const)).prodMk
      (Complex.continuous_ofReal.comp (continuous_snd.add continuous_const))))

private lemma exists_abs_airyHankelKernelFun_le (s : ℝ) :
    ∃ M ≥ 0, ∀ x, 0 ≤ x → ∀ y, 0 ≤ y →
      |airyHankelKernelFun s (x, y)| ≤ M * Real.exp (-1 * (x + y)) := by
  obtain ⟨C, hC, hAi⟩ := exists_abs_real_airyAi_le_exp zero_lt_one
  refine ⟨C * Real.exp (-s), by positivity, fun x _ y _ ↦ ?_⟩
  rw [airyHankelKernelFun_def]
  calc |Real.airyAi (x + y + s)|
      ≤ C * Real.exp (-1 * (x + y + s)) := hAi (x + y + s)
    _ = C * Real.exp (-s) * Real.exp (-1 * (x + y)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma exists_abs_airyShiftedKernelFun_le (s : ℝ) :
    ∃ M ≥ 0, ∀ x, 0 ≤ x → ∀ y, 0 ≤ y →
      |airyShiftedKernelFun s (x, y)| ≤ M * Real.exp (-1 * (x + y)) := by
  obtain ⟨C, hC, hK⟩ := exists_abs_re_airyKernel_le_exp zero_lt_one
  refine ⟨C * Real.exp (-2 * s), by positivity, fun x _ y _ ↦ ?_⟩
  rw [airyShiftedKernelFun_def]
  calc |(airyKernel ((x + s : ℝ) : ℂ) ((y + s : ℝ) : ℂ)).re|
      ≤ C * Real.exp (-1 * ((x + s) + (y + s))) := hK (x + s) (y + s)
    _ = C * Real.exp (-2 * s) * Real.exp (-1 * (x + y)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Translation identification `airyFredholmTerm k s = fredholmTerm (airyShiftedKernelFun s) k`. -/
theorem airyFredholmTerm_eq_fredholmTerm (k : ℕ) (s : ℝ) :
    airyFredholmTerm k s = fredholmTerm (airyShiftedKernelFun s) k := by
  rw [airyFredholmTerm_def, fredholmTerm_def]
  have hpi : (volume : Measure (Fin k → ℝ)).restrict
      (Set.pi Set.univ fun _ : Fin k ↦ Set.Ioi s) =
      Measure.pi fun _ : Fin k ↦ volume.restrict (Set.Ioi s) :=
    Measure.restrict_pi_pi (fun _ : Fin k ↦ (volume : Measure ℝ)) (fun _ : Fin k ↦ Set.Ioi s)
  rw [hpi]
  let e : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ : Fin k ↦ MeasurableEquiv.addRight s
  have hmp : MeasurePreserving e
      (Measure.pi fun _ : Fin k ↦ airyPosMeasure)
      (Measure.pi fun _ : Fin k ↦ volume.restrict (Set.Ioi s)) :=
    measurePreserving_pi _ _ fun _ ↦ measurePreserving_add_right_Ioi s
  have heq := hmp.integral_comp' (g := fun x : Fin k → ℝ ↦
    (Matrix.of fun i j : Fin k ↦ (airyKernel (x i) (x j)).re).det)
  exact heq.symm

/-- Identification `airyHankelFredholmTerm k s = fredholmTerm (airyHankelKernelFun s) k`. -/
theorem airyHankelFredholmTerm_eq_fredholmTerm (k : ℕ) (s : ℝ) :
    airyHankelFredholmTerm k s = fredholmTerm (airyHankelKernelFun s) k := by
  rw [airyHankelFredholmTerm_def, fredholmTerm_def]
  have hpi : (volume : Measure (Fin k → ℝ)).restrict
      (Set.pi Set.univ fun _ : Fin k ↦ Set.Ioi (0 : ℝ)) =
      Measure.pi fun _ : Fin k ↦ airyPosMeasure :=
    Measure.restrict_pi_pi (fun _ : Fin k ↦ (volume : Measure ℝ)) (fun _ : Fin k ↦ Set.Ioi (0 : ℝ))
  rw [hpi]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  apply congrArg Matrix.det
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply, airyHankelKernelFun_def]
  have hcast : ((x i : ℂ) + (x j : ℂ) + (s : ℂ)) = ((x i + x j + s : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, TauCeti.airyAi_ofReal, Complex.ofReal_re]

/-! ### Parameterized GUE determinant and exponential trace representations -/

/-- Parameterized GUE Airy Fredholm determinant
$D_2(\lambda, s) = \sum_{k=0}^\infty \frac{(-\lambda)^k}{k!} d_k(K_s)$. -/
@[expose] def airyGUEParamDet (lam s : ℝ) : ℝ :=
  ∑' k : ℕ, (-lam) ^ k / (k.factorial : ℝ) * airyFredholmTerm k s

/-- Definitional unfolding of `airyGUEParamDet`. -/
theorem airyGUEParamDet_def (lam s : ℝ) :
    airyGUEParamDet lam s = ∑' k : ℕ, (-lam) ^ k / (k.factorial : ℝ) * airyFredholmTerm k s := rfl

/-- At `lam = 1`, `airyGUEParamDet 1 s = tracyWidomGUECdf s`. -/
@[simp]
theorem airyGUEParamDet_one (s : ℝ) : airyGUEParamDet 1 s = tracyWidomGUECdf s := by
  rw [airyGUEParamDet_def, tracyWidomGUECdf_def]

/-- The GUE log-determinant trace series
$L_2(\lambda, s) = -\sum_{m=0}^\infty \frac{\lambda^{m+1}}{m+1} \mathrm{tr}(K_s^{m+1})$. -/
@[expose] def airyGUELogDet (lam s : ℝ) : ℝ :=
  -∑' m : ℕ, lam ^ (m + 1) / ((m + 1 : ℕ) : ℝ) * kernelTracePow (airyShiftedKernelFun s) m

/-- Definitional unfolding of `airyGUELogDet`. -/
theorem airyGUELogDet_def (lam s : ℝ) :
    airyGUELogDet lam s =
      -∑' m : ℕ, lam ^ (m + 1) / ((m + 1 : ℕ) : ℝ) * kernelTracePow (airyShiftedKernelFun s) m :=
  rfl

/-- The GOE log-determinant trace series
$L_1(s) = -\sum_{n=0}^\infty \frac{1}{n+1} \mathrm{tr}(B_s^{n+1})$. -/
@[expose] def airyGOELogDet (s : ℝ) : ℝ :=
  -∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) * kernelTracePow (airyHankelKernelFun s) n

/-- Definitional unfolding of `airyGOELogDet`. -/
theorem airyGOELogDet_def (s : ℝ) :
    airyGOELogDet s =
      -∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) * kernelTracePow (airyHankelKernelFun s) n := rfl

/-- Exponential trace representation of `airyGUEParamDet lam s` whenever
`|lam| * airyOpNorm s < 1`. -/
theorem airyGUEParamDet_eq_exp {lam s : ℝ} (h : |lam| * airyOpNorm s < 1) :
    airyGUEParamDet lam s = Real.exp (airyGUELogDet lam s) := by
  obtain ⟨M, hM, hbound⟩ := exists_abs_airyShiftedKernelFun_le s
  have hnorm : |lam| * ‖hilbertSchmidtIntegralCLM
      ((memLp_airyShiftedKernelFun s).toLp (airyShiftedKernelFun s))‖ < 1 := by
    simpa only [airyOpNorm_def, airyShiftedOp_def, airyShiftedKernelL2_def] using h
  rw [airyGUEParamDet_def, airyGUELogDet_def]
  simp_rw [airyFredholmTerm_eq_fredholmTerm]
  exact fredholmDet_real_eq_exp_neg_tsum_trace (continuous_airyShiftedKernelFun s) hM zero_lt_one
    hbound (fun x y ↦ airyShiftedKernelFun_swap s (y, x)) (memLp_airyShiftedKernelFun s) hnorm

/-- Exponential trace representation of `tracyWidomGOECdf s` for every `s : ℝ`. -/
theorem tracyWidomGOECdf_eq_exp (s : ℝ) :
    tracyWidomGOECdf s = Real.exp (airyGOELogDet s) := by
  obtain ⟨M, hM, hbound⟩ := exists_abs_airyHankelKernelFun_le s
  have hnorm : |(1 : ℝ)| * ‖hilbertSchmidtIntegralCLM
      ((memLp_airyHankelKernelFun s).toLp (airyHankelKernelFun s))‖ < 1 := by
    simpa only [abs_one, one_mul, airyHankelOp_def, airyHankelKernelL2_def] using
      norm_airyHankelOp_lt_one s
  rw [tracyWidomGOECdf_def, airyGOELogDet_def]
  simp_rw [airyHankelFredholmTerm_eq_fredholmTerm]
  have h := fredholmDet_real_eq_exp_neg_tsum_trace (continuous_airyHankelKernelFun s) hM
    zero_lt_one hbound (fun x y ↦ airyHankelKernelFun_swap s (y, x)) (memLp_airyHankelKernelFun s)
    hnorm
  simpa only [one_pow] using h

/-! ### Self-adjoint operator powers and spectral trace lower bound -/

private lemma isSelfAdjoint_pow {T : AirySpace →L[ℝ] AirySpace} (hT : IsSelfAdjoint T) (k : ℕ) :
    IsSelfAdjoint (T ^ k) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff'] at hT ⊢
  induction k with
  | zero =>
    rw [pow_zero]
    exact ContinuousLinearMap.adjoint_id
  | succ k ih =>
    rw [pow_succ]
    change ContinuousLinearMap.adjoint ((T ^ k).comp T) = _
    rw [ContinuousLinearMap.adjoint_comp, ih, hT]
    change T * T ^ k = _
    rw [← pow_succ', pow_succ]

private lemma norm_pow_eq_pow_norm_of_isSelfAdjoint {T : AirySpace →L[ℝ] AirySpace}
    (hT : IsSelfAdjoint T) (n : ℕ) (hn : 1 ≤ n) : ‖T ^ n‖ = ‖T‖ ^ n := by
  have hsq : ∀ A : AirySpace →L[ℝ] AirySpace, IsSelfAdjoint A → ‖A ^ 2‖ = ‖A‖ ^ 2 := by
    intro A hA
    have hA' : ContinuousLinearMap.adjoint A = A := ContinuousLinearMap.isSelfAdjoint_iff'.mp hA
    rw [sq, sq]
    change ‖A.comp A‖ = _
    nth_rw 1 [← hA']
    exact ContinuousLinearMap.norm_adjoint_comp_self A
  have htwo : ∀ k : ℕ, ‖T ^ (2 ^ k)‖ = ‖T‖ ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, pow_mul, hsq (T ^ (2 ^ k)) (isSelfAdjoint_pow hT (2 ^ k)), ih]
  refine le_antisymm (norm_pow_le' T hn) ?_
  by_cases h0 : ‖T‖ = 0
  · rw [h0, zero_pow (by omega)]; exact norm_nonneg _
  · have hpos : 0 < ‖T‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp h0)
    have hlt : n < 2 ^ n := Nat.lt_two_pow_self
    have hsub_pos : 1 ≤ 2 ^ n - n := by omega
    have hsplit : n + (2 ^ n - n) = 2 ^ n := Nat.add_sub_of_le hlt.le
    have hineq : ‖T‖ ^ n * ‖T‖ ^ (2 ^ n - n) ≤ ‖T ^ n‖ * ‖T‖ ^ (2 ^ n - n) := by
      calc ‖T‖ ^ n * ‖T‖ ^ (2 ^ n - n)
          = ‖T‖ ^ (2 ^ n) := by rw [← pow_add, hsplit]
        _ = ‖T ^ (2 ^ n)‖ := (htwo n).symm
        _ = ‖T ^ n * T ^ (2 ^ n - n)‖ := by rw [← pow_add, hsplit]
        _ ≤ ‖T ^ n‖ * ‖T ^ (2 ^ n - n)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖T ^ n‖ * ‖T‖ ^ (2 ^ n - n) :=
            mul_le_mul_of_nonneg_left (norm_pow_le' T hsub_pos) (norm_nonneg _)
    exact le_of_mul_le_mul_right hineq (pow_pos hpos _)

/-- Spectral trace lower bound `airyOpNorm s ^ (m + 1) ≤ kernelTracePow (airyShiftedKernelFun s) m`
for every `s : ℝ` and `m : ℕ`. -/
theorem airyOpNorm_pow_le_kernelTracePow (s : ℝ) (m : ℕ) :
    airyOpNorm s ^ (m + 1) ≤ kernelTracePow (airyShiftedKernelFun s) m := by
  let B : AirySpace →L[ℝ] AirySpace := airyHankelOp s
  obtain ⟨M, hM, hbound⟩ := exists_abs_airyHankelKernelFun_le s
  let bvec : ℝ → AirySpace := fun x ↦
    if hx : 0 ≤ x then
      (memLp_of_abs_le_exp_Ioi
        ((continuous_airyHankelKernelFun s).comp
          (continuous_const.prodMk continuous_id)).aestronglyMeasurable zero_lt_one
        (C := M * Real.exp (-1 * x)) fun u hu ↦ by
          calc |airyHankelKernelFun s (x, u)|
              ≤ M * Real.exp (-1 * (x + u)) := hbound x hx u (Set.mem_Ioi.mp hu).le
            _ = M * Real.exp (-1 * x) * Real.exp (-1 * u) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring).toLp
        (fun u ↦ airyHankelKernelFun s (x, u))
    else 0
  have hbvec : ∀ x, 0 ≤ x → bvec x =ᵐ[airyPosMeasure] fun u ↦ airyHankelKernelFun s (x, u) :=
    fun x hx ↦ by
      simp only [bvec, hx, ↓reduceDIte]
      exact MemLp.coeFn_toLp _
  have hBm_adj : ContinuousLinearMap.adjoint (B ^ m) = B ^ m :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_pow (isSelfAdjoint_airyHankelOp s) m)
  have hnorm_bvec : ∀ x, 0 ≤ x →
      ‖(B ^ m) (bvec x)‖ ^ 2 = iterKernel (airyShiftedKernelFun s) m (x, x) := fun x hx ↦ by
    have hinner : ‖(B ^ m) (bvec x)‖ ^ 2 = ⟪(B ^ (2 * m)) (bvec x), bvec x⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, show 2 * m = m + m by ring, pow_add]
      change _ = ⟪(B ^ m) ((B ^ m) (bvec x)), bvec x⟫_ℝ
      rw [← ContinuousLinearMap.adjoint_inner_right, hBm_adj, real_inner_comm]
    rw [hinner, ← iterKernel_airyHankel_odd s m hx hx]
    exact (iterKernel_succ_eq_inner (fun a b ↦ airyHankelKernelFun_swap s (b, a))
      (memLp_airyHankelKernelFun s) bvec hbvec (2 * m) hx hx).symm
  have hdiag_int : Integrable (fun x : ℝ ↦ iterKernel (airyShiftedKernelFun s) m (x, x))
      airyPosMeasure := by
    obtain ⟨MK, hMK, hKbd⟩ := exists_abs_airyShiftedKernelFun_le s
    obtain ⟨hbd, hcn⟩ :=
      abs_iterKernel_le (continuous_airyShiftedKernelFun s) hMK zero_lt_one hKbd m
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ iterKernel (airyShiftedKernelFun s) m (x, x))
        airyPosMeasure :=
      (hcn.comp (continuousOn_id.prodMk continuousOn_id) fun x hx ↦
        ⟨(Set.mem_Ioi.mp hx).le, (Set.mem_Ioi.mp hx).le⟩).aestronglyMeasurable measurableSet_Ioi
    refine ((integrableOn_exp_neg_mul_Ioi_zero (by norm_num : (0 : ℝ) < 2)).const_mul
      (MK * (MK / (2 * 1)) ^ m)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    rw [Real.norm_eq_abs, show -(2 : ℝ) * x = -1 * (x + x) by ring]
    exact hbd x hx0 x hx0
  have htr_nonneg : 0 ≤ kernelTracePow (airyShiftedKernelFun s) m := by
    rw [kernelTracePow_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [← hnorm_bvec x (Set.mem_Ioi.mp hx).le]
    exact sq_nonneg _
  have hvec_bound : ∀ v : AirySpace,
      ‖(B ^ (m + 1)) v‖ ≤ Real.sqrt (kernelTracePow (airyShiftedKernelFun s) m) * ‖v‖ := by
    intro v
    have hsq_le : ‖(B ^ (m + 1)) v‖ ^ 2 ≤
        kernelTracePow (airyShiftedKernelFun s) m * ‖v‖ ^ 2 := by
      have hint_lhs : Integrable (fun x : ℝ ↦ ((B ^ (m + 1)) v x) ^ 2) airyPosMeasure :=
        ((Lp.memLp ((B ^ (m + 1)) v)).integrable_mul (Lp.memLp ((B ^ (m + 1)) v))).congr
          (.of_forall fun _ ↦ by simp [sq])
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, kernelTracePow_def, ← integral_mul_const]
      have hrewrite : (∫ x in Set.Ioi (0 : ℝ), ⟪(B ^ (m + 1)) v x, (B ^ (m + 1)) v x⟫_ℝ) =
          ∫ x in Set.Ioi (0 : ℝ), ((B ^ (m + 1)) v x) ^ 2 :=
        integral_congr_ae (.of_forall fun _ ↦ by
          dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
      rw [hrewrite]
      refine integral_mono_ae hint_lhs (hdiag_int.mul_const (‖v‖ ^ 2)) ?_
      have hB_ae : ((B ^ (m + 1)) v : AirySpace) =ᵐ[airyPosMeasure]
          fun x ↦ ∫ u in Set.Ioi (0 : ℝ), airyHankelKernelFun s (x, u) * ((B ^ m) v u) := by
        rw [pow_succ']
        change airyHankelOp s ((B ^ m) v) =ᵐ[airyPosMeasure] _
        rw [airyHankelOp_def]
        filter_upwards [coeFn_hilbertSchmidtIntegralCLM (airyHankelKernelL2 s) ((B ^ m) v),
          Measure.ae_ae_of_ae_prod (memLp_airyHankelKernelFun s).coeFn_toLp] with x hx hkx
        rw [hx]
        refine integral_congr_ae ?_
        filter_upwards [hkx] with u hku
        rw [airyHankelKernelL2_def, hku]
      filter_upwards [hB_ae, ae_restrict_mem measurableSet_Ioi] with x hx hxpos
      have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hxpos).le
      have heval : (B ^ (m + 1)) v x = ⟪(B ^ m) (bvec x), v⟫_ℝ := by
        rw [hx, ← ContinuousLinearMap.adjoint_inner_right, hBm_adj, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hbvec x hx0] with u hu
        rw [hu, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [heval, ← hnorm_bvec x hx0]
      calc ⟪(B ^ m) (bvec x), v⟫_ℝ ^ 2
          = |⟪(B ^ m) (bvec x), v⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ (‖(B ^ m) (bvec x)‖ * ‖v‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
        _ = ‖(B ^ m) (bvec x)‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2
    have hrhs_sq : (Real.sqrt (kernelTracePow (airyShiftedKernelFun s) m) * ‖v‖) ^ 2 =
        kernelTracePow (airyShiftedKernelFun s) m * ‖v‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt htr_nonneg]
    rw [← hrhs_sq] at hsq_le
    exact le_of_sq_le_sq hsq_le (by positivity)
  have hop_le : ‖B ^ (m + 1)‖ ≤ Real.sqrt (kernelTracePow (airyShiftedKernelFun s) m) :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) hvec_bound
  calc airyOpNorm s ^ (m + 1)
      = (‖B‖ ^ 2) ^ (m + 1) := by rw [airyOpNorm_def, norm_airyShiftedOp_eq_sq]
    _ = (‖B‖ ^ (m + 1)) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ = ‖B ^ (m + 1)‖ ^ 2 := by
        rw [norm_pow_eq_pow_norm_of_isSelfAdjoint (isSelfAdjoint_airyHankelOp s) (m + 1)
          (Nat.succ_pos m)]
    _ ≤ (Real.sqrt (kernelTracePow (airyShiftedKernelFun s) m)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hop_le 2
    _ = kernelTracePow (airyShiftedKernelFun s) m := Real.sq_sqrt htr_nonneg

private lemma summable_airyGUELogDet_terms {lam s : ℝ} (h : |lam| * airyOpNorm s < 1) :
    Summable fun m : ℕ ↦
      lam ^ (m + 1) / ((m + 1 : ℕ) : ℝ) * kernelTracePow (airyShiftedKernelFun s) m := by
  obtain ⟨MK, hMK, hKbd⟩ := exists_abs_airyShiftedKernelFun_le s
  rw [← summable_nat_add_iff 1]
  have hr : 0 ≤ |lam| * airyOpNorm s := mul_nonneg (abs_nonneg _) (airyOpNorm_pos s).le
  refine ((summable_geometric_of_lt_one hr h).mul_left
    (|lam| ^ 2 * ‖airyShiftedKernelL2 s‖ ^ 2)).of_norm_bounded fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
  have htr := abs_kernelTracePow_succ_le (continuous_airyShiftedKernelFun s) hMK zero_lt_one hKbd
    (fun x y ↦ airyShiftedKernelFun_swap s (y, x)) (memLp_airyShiftedKernelFun s) m
  have hT_eq : ‖hilbertSchmidtIntegralCLM
      ((memLp_airyShiftedKernelFun s).toLp (airyShiftedKernelFun s))‖ = airyOpNorm s := by
    rw [airyOpNorm_def, airyShiftedOp_def, airyShiftedKernelL2_def]
  rw [hT_eq] at htr
  have hdiv : |lam| ^ (m + 1 + 1) / ((m + 1 + 1 : ℕ) : ℝ) ≤ |lam| ^ (m + 2) := by
    refine div_le_self (by positivity) ?_
    exact_mod_cast (by omega : 1 ≤ m + 1 + 1)
  calc |lam| ^ (m + 1 + 1) / ((m + 1 + 1 : ℕ) : ℝ) *
          |kernelTracePow (airyShiftedKernelFun s) (m + 1)|
      ≤ |lam| ^ (m + 2) * (airyOpNorm s ^ m * ‖airyShiftedKernelL2 s‖ ^ 2) :=
        mul_le_mul hdiv htr (abs_nonneg _) (by positivity)
    _ = |lam| ^ 2 * ‖airyShiftedKernelL2 s‖ ^ 2 * (|lam| * airyOpNorm s) ^ m := by
        rw [mul_pow, pow_add]; ring

/-- Log-determinant blowup lower bound: for `0 < lam` and `lam * airyOpNorm s < 1`,
`-Real.log (1 - lam * airyOpNorm s) ≤ -airyGUELogDet lam s`. -/
theorem neg_log_one_sub_le_neg_airyGUELogDet {lam s : ℝ} (hlam : 0 < lam)
    (h : lam * airyOpNorm s < 1) :
    -Real.log (1 - lam * airyOpNorm s) ≤ -airyGUELogDet lam s := by
  have hx_pos : 0 < lam * airyOpNorm s := mul_pos hlam (airyOpNorm_pos s)
  have hx_abs : |lam * airyOpNorm s| < 1 := by rwa [abs_of_pos hx_pos]
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one hx_abs
  have hsum_rhs : Summable fun m : ℕ ↦
      lam ^ (m + 1) / ((m + 1 : ℕ) : ℝ) * kernelTracePow (airyShiftedKernelFun s) m :=
    summable_airyGUELogDet_terms (by rwa [abs_of_pos hlam])
  rw [airyGUELogDet_def, neg_neg, ← hlog.tsum_eq]
  refine hlog.summable.tsum_le_tsum (fun m ↦ ?_) hsum_rhs
  have h1 : (lam * airyOpNorm s) ^ (m + 1) / ((m : ℝ) + 1) =
      lam ^ (m + 1) / ((m + 1 : ℕ) : ℝ) * airyOpNorm s ^ (m + 1) := by
    push_cast; rw [mul_pow, div_mul_eq_mul_div]
  rw [h1]
  exact mul_le_mul_of_nonneg_left (airyOpNorm_pow_le_kernelTracePow s m) (by positivity)

/-! ### Term-by-term log-determinant derivatives and `+∞` limits -/

private lemma norm_airyVec_le_of_le {s₁ s : ℝ} (h : s₁ ≤ s) :
    ‖airyVec s‖ ≤ ‖airyVec s₁‖ := by
  have hnorm_sq : ∀ t : ℝ, ‖airyVec t‖ ^ 2 = ∫ u in Set.Ioi t, Real.airyAi u ^ 2 := fun t ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_Ioi_add_right_eq
      (fun u ↦ Real.airyAi u ^ 2) t]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_airyVec t] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  have hsq : ‖airyVec s‖ ^ 2 ≤ ‖airyVec s₁‖ ^ 2 := by
    rw [hnorm_sq s, hnorm_sq s₁]
    have hint : IntegrableOn (fun u : ℝ ↦ Real.airyAi u ^ 2) (Set.Ioi s₁) volume := by
      have h1 : Integrable (fun x : ℝ ↦ Real.airyAi (x + s₁) ^ 2) airyPosMeasure := by
        obtain ⟨C, hC, hAi⟩ := exists_abs_real_airyAi_le_exp zero_lt_one
        have hcont : Continuous (fun x : ℝ ↦ Real.airyAi (x + s₁) ^ 2) :=
          (Real.contDiff_airyAi.continuous.comp (continuous_id.add continuous_const)).pow 2
        refine ((integrableOn_exp_neg_mul_Ioi_zero (by norm_num : (0 : ℝ) < 2)).const_mul
          (C ^ 2 * Real.exp (-2 * s₁))).mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_pow]
        calc |Real.airyAi (x + s₁)| ^ 2
            ≤ (C * Real.exp (-1 * (x + s₁))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hAi _) 2
          _ = C ^ 2 * Real.exp (-2 * s₁) * Real.exp (-(2 : ℝ) * x) := by
              rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
              congr 2; push_cast; ring
      exact (measurePreserving_add_right_Ioi s₁).integrable_comp_emb
        (MeasurableEquiv.addRight s₁).measurableEmbedding |>.mp h1
    refine setIntegral_mono_set hint (.of_forall fun _ ↦ sq_nonneg _)
      (.of_forall (Set.Ioi_subset_Ioi h))
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Exact parameter derivative of the GUE log-determinant: for `|lam| * airyOpNorm s₀ < 1`,
`d/ds L_2(lam, s) = lam * ⟪a_s, R_{lam, s} a_s⟫`. -/
theorem hasDerivAt_airyGUELogDet {lam s₀ : ℝ} (h : |lam| * airyOpNorm s₀ < 1) :
    HasDerivAt (airyGUELogDet lam)
      (lam * ⟪airyVec s₀, airyResolventOp lam s₀ (airyVec s₀)⟫_ℝ) s₀ := by
  have hcont_r : Continuous fun s : ℝ ↦ |lam| * airyOpNorm s :=
    continuous_const.mul continuous_airyOpNorm
  have hev : ∀ᶠ s in 𝓝 s₀, |lam| * airyOpNorm s < 1 :=
    (hcont_r.tendsto s₀).eventually (gt_mem_nhds h)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let s₁ : ℝ := s₀ - δ / 2
  have hs₁_lt : s₁ < s₀ := by dsimp only [s₁]; linarith
  have hs₁_rad : |lam| * airyOpNorm s₁ < 1 := by
    refine hball ?_
    rw [Real.dist_eq, show s₁ - s₀ = -(δ / 2) by dsimp only [s₁]; ring, abs_neg,
      abs_of_pos (half_pos hδ)]
    linarith
  let r : ℝ := |lam| * airyOpNorm s₁
  have hr0 : 0 ≤ r := mul_nonneg (abs_nonneg _) (airyOpNorm_pos s₁).le
  have hr1 : r < 1 := hs₁_rad
  let u : ℕ → ℝ := fun m ↦ (|lam| * ‖airyVec s₁‖ ^ 2) * r ^ m
  have hu_sum : Summable u := (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hterm_deriv : ∀ m : ℕ, ∀ s ∈ Set.Ioi s₁,
      HasDerivAt (fun t : ℝ ↦
        lam ^ (m + 1) / ((m + 1 : ℕ) : ℝ) * kernelTracePow (airyShiftedKernelFun t) m)
        (-lam ^ (m + 1) * ⟪airyVec s, ((airyShiftedOp s) ^ m) (airyVec s)⟫_ℝ) s := fun m s _ ↦ by
    have hd := (hasDerivAt_kernelTracePow_airyShifted m s).const_mul
      (lam ^ (m + 1) / ((m + 1 : ℕ) : ℝ))
    refine hd.congr_deriv ?_
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp [hm1]
  have hterm_bd : ∀ m : ℕ, ∀ s ∈ Set.Ioi s₁,
      ‖-lam ^ (m + 1) * ⟪airyVec s, ((airyShiftedOp s) ^ m) (airyVec s)⟫_ℝ‖ ≤ u m :=
    fun m s hs ↦ by
      have hs_le : s₁ ≤ s := (Set.mem_Ioi.mp hs).le
      have hnu_le : airyOpNorm s ≤ airyOpNorm s₁ := strictAnti_airyOpNorm.antitone hs_le
      have hvec_le : ‖airyVec s‖ ≤ ‖airyVec s₁‖ := norm_airyVec_le_of_le hs_le
      have hpow_le : ‖(airyShiftedOp s) ^ m‖ ≤ airyOpNorm s ^ m := by
        cases m with
        | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
        | succ k => rw [airyOpNorm_def]; exact norm_pow_le' _ (Nat.succ_pos k)
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_pow]
      calc |lam| ^ (m + 1) * |⟪airyVec s, ((airyShiftedOp s) ^ m) (airyVec s)⟫_ℝ|
          ≤ |lam| ^ (m + 1) * (‖airyVec s‖ * ‖((airyShiftedOp s) ^ m) (airyVec s)‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
        _ ≤ |lam| ^ (m + 1) * (‖airyVec s‖ * (‖(airyShiftedOp s) ^ m‖ * ‖airyVec s‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)) (by positivity)
        _ ≤ |lam| ^ (m + 1) * (‖airyVec s₁‖ * (airyOpNorm s₁ ^ m * ‖airyVec s₁‖)) := by
            have h1 : ‖(airyShiftedOp s) ^ m‖ ≤ airyOpNorm s₁ ^ m :=
              hpow_le.trans (pow_le_pow_left₀ (airyOpNorm_pos s).le hnu_le m)
            have h2 : 0 ≤ airyOpNorm s₁ ^ m := pow_nonneg (airyOpNorm_pos s₁).le m
            gcongr
        _ = u m := by dsimp only [u, r]; rw [pow_succ', mul_pow]; ring
  have hsum_deriv := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioi isPreconnected_Ioi
    hterm_deriv hterm_bd hs₁_lt (summable_airyGUELogDet_terms h) hs₁_lt
  have hneg : HasDerivAt (fun s : ℝ ↦ -(∑' m : ℕ,
      lam ^ (m + 1) / ((m + 1 : ℕ) : ℝ) * kernelTracePow (airyShiftedKernelFun s) m))
      (-(∑' m : ℕ, -lam ^ (m + 1) * ⟪airyVec s₀, ((airyShiftedOp s₀) ^ m) (airyVec s₀)⟫_ℝ)) s₀ :=
    hsum_deriv.neg
  have hfun : (fun s : ℝ ↦ -(∑' m : ℕ,
      lam ^ (m + 1) / ((m + 1 : ℕ) : ℝ) * kernelTracePow (airyShiftedKernelFun s) m)) =
      airyGUELogDet lam := funext fun s ↦ (airyGUELogDet_def lam s).symm
  rw [hfun] at hneg
  refine hneg.congr_deriv ?_
  have hR_sum := summable_airyResolventOp_terms h
  let φ : (AirySpace →L[ℝ] AirySpace) →L[ℝ] ℝ :=
    (innerSL ℝ (airyVec s₀)).comp (ContinuousLinearMap.apply ℝ AirySpace (airyVec s₀))
  have hφ_hasSum := hR_sum.hasSum.map φ φ.continuous
  have hφ_tsum : ∑' m : ℕ, lam ^ m * ⟪airyVec s₀, ((airyShiftedOp s₀) ^ m) (airyVec s₀)⟫_ℝ =
      ⟪airyVec s₀, airyResolventOp lam s₀ (airyVec s₀)⟫_ℝ := by
    rw [airyResolventOp_def]
    change _ = φ (∑' m : ℕ, (lam • airyShiftedOp s₀) ^ m)
    rw [← hφ_hasSum.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    simp only [φ, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, innerSL_apply_apply, smul_pow,
      FunLike.coe_smul, Pi.smul_apply, real_inner_smul_right]
  rw [← hφ_tsum, ← tsum_neg, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [pow_succ']; ring

private lemma summable_airyGOELogDet_terms (s : ℝ) :
    Summable fun n : ℕ ↦
      (1 : ℝ) / ((n + 1 : ℕ) : ℝ) * kernelTracePow (airyHankelKernelFun s) n := by
  obtain ⟨M, hM, hbound⟩ := exists_abs_airyHankelKernelFun_le s
  rw [← summable_nat_add_iff 1]
  have hlt : ‖airyHankelOp s‖ < 1 := norm_airyHankelOp_lt_one s
  refine ((summable_geometric_of_lt_one (norm_nonneg _) hlt).mul_left
    (‖airyHankelKernelL2 s‖ ^ 2)).of_norm_bounded fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_one, abs_of_nonneg (Nat.cast_nonneg _)]
  have htr := abs_kernelTracePow_succ_le (continuous_airyHankelKernelFun s) hM zero_lt_one hbound
    (fun x y ↦ airyHankelKernelFun_swap s (y, x)) (memLp_airyHankelKernelFun s) n
  have hT_eq : ‖hilbertSchmidtIntegralCLM
      ((memLp_airyHankelKernelFun s).toLp (airyHankelKernelFun s))‖ = ‖airyHankelOp s‖ := by
    rw [airyHankelOp_def, airyHankelKernelL2_def]
  rw [hT_eq] at htr
  have hdiv : (1 : ℝ) / ((n + 1 + 1 : ℕ) : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ n + 1 + 1)) (Nat.cast_nonneg _)
  calc (1 : ℝ) / ((n + 1 + 1 : ℕ) : ℝ) * |kernelTracePow (airyHankelKernelFun s) (n + 1)|
      ≤ 1 * (‖airyHankelOp s‖ ^ n * ‖airyHankelKernelL2 s‖ ^ 2) :=
        mul_le_mul hdiv htr (abs_nonneg _) zero_le_one
    _ = ‖airyHankelKernelL2 s‖ ^ 2 * ‖airyHankelOp s‖ ^ n := by ring

/-- Exact parameter derivative of the GOE log-determinant for every `s₀ : ℝ`:
`d/ds L_1(s) = (1/2) * ⟪a_s, R_{1,s} a_s⟫ + (1/2) * (Ai(s) + ⟪b_s, R_{1,s} a_s⟫)`. -/
theorem hasDerivAt_airyGOELogDet (s₀ : ℝ) :
    HasDerivAt airyGOELogDet
      ((1 / 2 : ℝ) * ⟪airyVec s₀, airyResolventOp 1 s₀ (airyVec s₀)⟫_ℝ +
        (1 / 2 : ℝ) * (Real.airyAi s₀ +
          ⟪airyBVec s₀, airyResolventOp 1 s₀ (airyVec s₀)⟫_ℝ)) s₀ := by
  let s₁ : ℝ := s₀ - 1
  have hs₁_lt : s₁ < s₀ := by dsimp only [s₁]; linarith
  let ρ : ℝ := ‖airyHankelOp s₁‖
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hρ1 : ρ < 1 := norm_airyHankelOp_lt_one s₁
  obtain ⟨C, hC, hAi⟩ := exists_abs_real_airyAi_le_exp zero_lt_one
  let u : ℕ → ℝ := fun n ↦
    match n with
    | 0 => (1 / 2 : ℝ) * (C * Real.exp (-s₁))
    | k + 1 => (1 / 2 : ℝ) * ‖airyVec s₁‖ ^ 2 * ρ ^ k
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
  have hterm_deriv : ∀ n : ℕ, ∀ s ∈ Set.Ioi s₁,
      HasDerivAt (fun t : ℝ ↦
        (1 : ℝ) / ((n + 1 : ℕ) : ℝ) * kernelTracePow (airyHankelKernelFun t) n)
        (-(1 / 2 : ℝ) * iterKernel (airyHankelKernelFun s) n (0, 0)) s := fun n s _ ↦ by
    have hd := (hasDerivAt_kernelTracePow_airyHankel n s).const_mul ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))
    refine hd.congr_deriv ?_
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hn1]
  have hterm_bd : ∀ n : ℕ, ∀ s ∈ Set.Ioi s₁,
      ‖-(1 / 2 : ℝ) * iterKernel (airyHankelKernelFun s) n (0, 0)‖ ≤ u n := fun n s hs ↦ by
    have hs_le : s₁ ≤ s := (Set.mem_Ioi.mp hs).le
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    cases n with
    | zero =>
      rw [iterKernel_airyHankel_zero_origin]
      dsimp only [u]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc |Real.airyAi s| ≤ C * Real.exp (-1 * s) := hAi s
        _ ≤ C * Real.exp (-s₁) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC.le
    | succ k =>
      rw [iterKernel_airyHankel_succ_origin]
      dsimp only [u]
      have hB_le : ‖airyHankelOp s‖ ≤ ρ := by
        have hsq : ‖airyHankelOp s‖ ^ 2 ≤ ρ ^ 2 := by
          rw [← norm_airyShiftedOp_eq_sq, ← airyOpNorm_def,
            show ρ ^ 2 = airyOpNorm s₁ by rw [airyOpNorm_def, norm_airyShiftedOp_eq_sq]]
          exact strictAnti_airyOpNorm.antitone hs_le
        exact le_of_sq_le_sq hsq hρ0
      have hvec_le : ‖airyVec s‖ ≤ ‖airyVec s₁‖ := norm_airyVec_le_of_le hs_le
      have hpow_le : ‖(airyHankelOp s) ^ k‖ ≤ ρ ^ k := by
        cases k with
        | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
        | succ j =>
          exact (norm_pow_le' _ (Nat.succ_pos j)).trans
            (pow_le_pow_left₀ (norm_nonneg _) hB_le (j + 1))
      calc (1 / 2 : ℝ) * |⟪airyVec s, ((airyHankelOp s) ^ k) (airyVec s)⟫_ℝ|
          ≤ (1 / 2 : ℝ) * (‖airyVec s‖ * ‖((airyHankelOp s) ^ k) (airyVec s)‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (‖airyVec s‖ * (‖(airyHankelOp s) ^ k‖ * ‖airyVec s‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (‖airyVec s₁‖ * (ρ ^ k * ‖airyVec s₁‖)) := by gcongr
        _ = (1 / 2 : ℝ) * ‖airyVec s₁‖ ^ 2 * ρ ^ k := by ring
  have hsum_deriv := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioi isPreconnected_Ioi
    hterm_deriv hterm_bd hs₁_lt (summable_airyGOELogDet_terms s₀) hs₁_lt
  have hneg : HasDerivAt (fun s : ℝ ↦ -(∑' n : ℕ,
      (1 : ℝ) / ((n + 1 : ℕ) : ℝ) * kernelTracePow (airyHankelKernelFun s) n))
      (-(∑' n : ℕ, -(1 / 2 : ℝ) * iterKernel (airyHankelKernelFun s₀) n (0, 0))) s₀ :=
    hsum_deriv.neg
  have hfun : (fun s : ℝ ↦ -(∑' n : ℕ,
      (1 : ℝ) / ((n + 1 : ℕ) : ℝ) * kernelTracePow (airyHankelKernelFun s) n)) = airyGOELogDet :=
    funext fun s ↦ (airyGOELogDet_def s).symm
  rw [hfun] at hneg
  refine hneg.congr_deriv ?_
  have hrad1 : |(1 : ℝ)| * airyOpNorm s₀ < 1 := by
    rw [abs_one, one_mul]; exact airyOpNorm_lt_one s₀
  have hR_sum := summable_airyResolventOp_terms hrad1
  let φa : (AirySpace →L[ℝ] AirySpace) →L[ℝ] ℝ :=
    (innerSL ℝ (airyVec s₀)).comp (ContinuousLinearMap.apply ℝ AirySpace (airyVec s₀))
  let φb : (AirySpace →L[ℝ] AirySpace) →L[ℝ] ℝ :=
    (innerSL ℝ (airyBVec s₀)).comp (ContinuousLinearMap.apply ℝ AirySpace (airyVec s₀))
  have hsum_a : HasSum (fun m : ℕ ↦ ⟪airyVec s₀, ((airyShiftedOp s₀) ^ m) (airyVec s₀)⟫_ℝ)
      ⟪airyVec s₀, airyResolventOp 1 s₀ (airyVec s₀)⟫_ℝ := by
    simpa only [φa, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, innerSL_apply_apply, one_smul, airyResolventOp_def] using
      hR_sum.hasSum.map φa φa.continuous
  have hsum_b : HasSum (fun m : ℕ ↦ ⟪airyBVec s₀, ((airyShiftedOp s₀) ^ m) (airyVec s₀)⟫_ℝ)
      ⟪airyBVec s₀, airyResolventOp 1 s₀ (airyVec s₀)⟫_ℝ := by
    simpa only [φb, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, innerSL_apply_apply, one_smul, airyResolventOp_def] using
      hR_sum.hasSum.map φb φb.continuous
  have hsum_tail : Summable fun n : ℕ ↦
      (1 / 2 : ℝ) * iterKernel (airyHankelKernelFun s₀) n (0, 0) := by
    refine hu_sum.of_norm_bounded fun n ↦ ?_
    have := hterm_bd n s₀ hs₁_lt
    simpa only [neg_mul, norm_neg] using this
  have hsplit : ∑' k : ℕ, iterKernel (airyHankelKernelFun s₀) (k + 1) (0, 0) =
      ⟪airyVec s₀, airyResolventOp 1 s₀ (airyVec s₀)⟫_ℝ +
        ⟪airyBVec s₀, airyResolventOp 1 s₀ (airyVec s₀)⟫_ℝ := by
    let g : ℕ → ℝ := fun k ↦ iterKernel (airyHankelKernelFun s₀) (k + 1) (0, 0)
    have heven : Summable fun m : ℕ ↦ g (2 * m) := by
      simpa only [g, iterKernel_airyHankel_odd_origin] using hsum_a.summable
    have hodd : Summable fun m : ℕ ↦ g (2 * m + 1) := by
      simpa only [g, iterKernel_airyHankel_even_origin] using hsum_b.summable
    have hsum_eo := tsum_even_add_odd heven hodd
    have h1 : (∑' m : ℕ, g (2 * m)) = ⟪airyVec s₀, airyResolventOp 1 s₀ (airyVec s₀)⟫_ℝ := by
      simpa only [g, iterKernel_airyHankel_odd_origin] using hsum_a.tsum_eq
    have h2 : (∑' m : ℕ, g (2 * m + 1)) = ⟪airyBVec s₀, airyResolventOp 1 s₀ (airyVec s₀)⟫_ℝ := by
      simpa only [g, iterKernel_airyHankel_even_origin] using hsum_b.tsum_eq
    rw [h1, h2] at hsum_eo
    exact hsum_eo.symm
  rw [← tsum_neg]
  have hneg_simp : (∑' n : ℕ, -(-(1 / 2 : ℝ) * iterKernel (airyHankelKernelFun s₀) n (0, 0))) =
      ∑' n : ℕ, (1 / 2 : ℝ) * iterKernel (airyHankelKernelFun s₀) n (0, 0) := by
    refine tsum_congr fun n ↦ by ring
  rw [hneg_simp, hsum_tail.tsum_eq_zero_add, iterKernel_airyHankel_zero_origin, tsum_mul_left,
    hsplit]
  ring

private lemma norm_sq_airyShiftedKernelL2_le :
    ∃ C > 0, ∀ s : ℝ, ‖airyShiftedKernelL2 s‖ ^ 2 ≤ C * Real.exp (-4 * s) := by
  obtain ⟨CK, hCK, hK⟩ := exists_abs_re_airyKernel_le_exp zero_lt_one
  refine ⟨CK ^ 2 / 4, by positivity, fun s ↦ ?_⟩
  have hsq_int : Integrable (fun p : ℝ × ℝ ↦ airyShiftedKernelFun s p ^ 2)
      (airyPosMeasure.prod airyPosMeasure) :=
    ((memLp_airyShiftedKernelFun s).integrable_mul (memLp_airyShiftedKernelFun s)).congr
      (.of_forall fun _ ↦ by simp [sq])
  have hdom : Integrable (fun p : ℝ × ℝ ↦
      (CK ^ 2 * Real.exp (-4 * s)) * (Real.exp (-(2 : ℝ) * p.1) * Real.exp (-(2 : ℝ) * p.2)))
      (airyPosMeasure.prod airyPosMeasure) :=
    ((integrableOn_exp_neg_mul_Ioi_zero (by norm_num : (0 : ℝ) < 2)).mul_prod
      (integrableOn_exp_neg_mul_Ioi_zero (by norm_num : (0 : ℝ) < 2))).const_mul _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, airyShiftedKernelL2_def]
  have hrew : (∫ p, ⟪(memLp_airyShiftedKernelFun s).toLp (airyShiftedKernelFun s) p,
      (memLp_airyShiftedKernelFun s).toLp (airyShiftedKernelFun s) p⟫_ℝ
      ∂(airyPosMeasure.prod airyPosMeasure)) =
      ∫ p, airyShiftedKernelFun s p ^ 2 ∂(airyPosMeasure.prod airyPosMeasure) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_airyShiftedKernelFun s).coeFn_toLp] with p hp
    rw [hp, RCLike.inner_apply, conj_trivial, sq]
  rw [hrew]
  calc ∫ p, airyShiftedKernelFun s p ^ 2 ∂(airyPosMeasure.prod airyPosMeasure)
      ≤ ∫ p, (CK ^ 2 * Real.exp (-4 * s)) *
          (Real.exp (-(2 : ℝ) * p.1) * Real.exp (-(2 : ℝ) * p.2))
          ∂(airyPosMeasure.prod airyPosMeasure) := by
        refine integral_mono_ae hsq_int hdom (.of_forall fun p ↦ ?_)
        dsimp only
        rw [airyShiftedKernelFun_def]
        calc ((airyKernel ((p.1 + s : ℝ) : ℂ) ((p.2 + s : ℝ) : ℂ)).re) ^ 2
            = |(airyKernel ((p.1 + s : ℝ) : ℂ) ((p.2 + s : ℝ) : ℂ)).re| ^ 2 := (sq_abs _).symm
          _ ≤ (CK * Real.exp (-1 * ((p.1 + s) + (p.2 + s)))) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (hK _ _) 2
          _ = (CK ^ 2 * Real.exp (-4 * s)) *
                (Real.exp (-(2 : ℝ) * p.1) * Real.exp (-(2 : ℝ) * p.2)) := by
              rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, ← Real.exp_add]
              congr 2; push_cast; ring
    _ = CK ^ 2 / 4 * Real.exp (-4 * s) := by
        rw [integral_const_mul,
          integral_prod_mul (fun x ↦ Real.exp (-(2 : ℝ) * x)) (fun y ↦ Real.exp (-(2 : ℝ) * y)),
          integral_exp_neg_mul_Ioi_zero (by norm_num : (0 : ℝ) < 2)]
        ring

private lemma norm_sq_airyHankelKernelL2_le :
    ∃ C > 0, ∀ s : ℝ, ‖airyHankelKernelL2 s‖ ^ 2 ≤ C * Real.exp (-2 * s) := by
  obtain ⟨CA, hCA, hAi⟩ := exists_abs_real_airyAi_le_exp zero_lt_one
  refine ⟨CA ^ 2 / 4, by positivity, fun s ↦ ?_⟩
  have hsq_int : Integrable (fun p : ℝ × ℝ ↦ airyHankelKernelFun s p ^ 2)
      (airyPosMeasure.prod airyPosMeasure) :=
    ((memLp_airyHankelKernelFun s).integrable_mul (memLp_airyHankelKernelFun s)).congr
      (.of_forall fun _ ↦ by simp [sq])
  have hdom : Integrable (fun p : ℝ × ℝ ↦
      (CA ^ 2 * Real.exp (-2 * s)) * (Real.exp (-(2 : ℝ) * p.1) * Real.exp (-(2 : ℝ) * p.2)))
      (airyPosMeasure.prod airyPosMeasure) :=
    ((integrableOn_exp_neg_mul_Ioi_zero (by norm_num : (0 : ℝ) < 2)).mul_prod
      (integrableOn_exp_neg_mul_Ioi_zero (by norm_num : (0 : ℝ) < 2))).const_mul _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, airyHankelKernelL2_def]
  have hrew : (∫ p, ⟪(memLp_airyHankelKernelFun s).toLp (airyHankelKernelFun s) p,
      (memLp_airyHankelKernelFun s).toLp (airyHankelKernelFun s) p⟫_ℝ
      ∂(airyPosMeasure.prod airyPosMeasure)) =
      ∫ p, airyHankelKernelFun s p ^ 2 ∂(airyPosMeasure.prod airyPosMeasure) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_airyHankelKernelFun s).coeFn_toLp] with p hp
    rw [hp, RCLike.inner_apply, conj_trivial, sq]
  rw [hrew]
  calc ∫ p, airyHankelKernelFun s p ^ 2 ∂(airyPosMeasure.prod airyPosMeasure)
      ≤ ∫ p, (CA ^ 2 * Real.exp (-2 * s)) *
          (Real.exp (-(2 : ℝ) * p.1) * Real.exp (-(2 : ℝ) * p.2))
          ∂(airyPosMeasure.prod airyPosMeasure) := by
        refine integral_mono_ae hsq_int hdom (.of_forall fun p ↦ ?_)
        dsimp only
        rw [airyHankelKernelFun_def]
        calc (Real.airyAi (p.1 + p.2 + s)) ^ 2
            = |Real.airyAi (p.1 + p.2 + s)| ^ 2 := (sq_abs _).symm
          _ ≤ (CA * Real.exp (-1 * (p.1 + p.2 + s))) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (hAi _) 2
          _ = (CA ^ 2 * Real.exp (-2 * s)) *
                (Real.exp (-(2 : ℝ) * p.1) * Real.exp (-(2 : ℝ) * p.2)) := by
              rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, ← Real.exp_add]
              congr 2; push_cast; ring
    _ = CA ^ 2 / 4 * Real.exp (-2 * s) := by
        rw [integral_const_mul,
          integral_prod_mul (fun x ↦ Real.exp (-(2 : ℝ) * x)) (fun y ↦ Real.exp (-(2 : ℝ) * y)),
          integral_exp_neg_mul_Ioi_zero (by norm_num : (0 : ℝ) < 2)]
        ring

/-- Right-tail limit `airyGUELogDet lam s → 0` as `s → +∞`. -/
theorem tendsto_airyGUELogDet_atTop (lam : ℝ) :
    Tendsto (airyGUELogDet lam) atTop (𝓝 0) := by
  obtain ⟨CK, hCK, hK⟩ := exists_abs_re_airyKernel_le_exp zero_lt_one
  obtain ⟨CL2, hCL2, hL2⟩ := norm_sq_airyShiftedKernelL2_le
  have hsmall : ∀ᶠ s in atTop, |lam| * airyOpNorm s ≤ 1 / 2 := by
    have hlim : Tendsto (fun s : ℝ ↦ |lam| * airyOpNorm s) atTop (𝓝 0) := by
      simpa using tendsto_airyOpNorm_atTop.const_mul |lam|
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with s hs
    exact hs.le
  have hlim_bd : Tendsto (fun s : ℝ ↦
      |lam| * (CK / 2 * Real.exp (-2 * s)) + 2 * |lam| ^ 2 * (CL2 * Real.exp (-4 * s)))
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun s : ℝ ↦ Real.exp (-2 * s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have h4 : Tendsto (fun s : ℝ ↦ Real.exp (-4 * s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    simpa only [mul_zero, add_zero] using ((h2.const_mul (CK / 2)).const_mul |lam|).add
      ((h4.const_mul CL2).const_mul (2 * |lam| ^ 2))
  refine squeeze_zero_norm' ?_ hlim_bd
  filter_upwards [hsmall] with s hs
  have hlt1 : |lam| * airyOpNorm s < 1 := by linarith
  have hsum := summable_airyGUELogDet_terms hlt1
  have htr0 : |kernelTracePow (airyShiftedKernelFun s) 0| ≤ CK / 2 * Real.exp (-2 * s) := by
    rw [kernelTracePow_def, iterKernel_zero]
    have hdom : Integrable (fun x : ℝ ↦ (CK * Real.exp (-2 * s)) * Real.exp (-(2 : ℝ) * x))
        airyPosMeasure :=
      (integrableOn_exp_neg_mul_Ioi_zero (by norm_num : (0 : ℝ) < 2)).const_mul _
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ airyShiftedKernelFun s (x, x)) airyPosMeasure :=
      ((continuous_airyShiftedKernelFun s).comp
        (continuous_id.prodMk continuous_id)).aestronglyMeasurable
    have hint : Integrable (fun x : ℝ ↦ airyShiftedKernelFun s (x, x)) airyPosMeasure := by
      refine hdom.mono' hmeas (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, airyShiftedKernelFun_def]
      calc |(airyKernel ((x + s : ℝ) : ℂ) ((x + s : ℝ) : ℂ)).re|
          ≤ CK * Real.exp (-1 * ((x + s) + (x + s))) := hK _ _
        _ = (CK * Real.exp (-2 * s)) * Real.exp (-(2 : ℝ) * x) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    calc |∫ x in Set.Ioi (0 : ℝ), airyShiftedKernelFun s (x, x)|
        ≤ ∫ x in Set.Ioi (0 : ℝ), |airyShiftedKernelFun s (x, x)| := abs_integral_le_integral_abs
      _ ≤ ∫ x in Set.Ioi (0 : ℝ), (CK * Real.exp (-2 * s)) * Real.exp (-(2 : ℝ) * x) := by
          refine integral_mono_ae hint.abs hdom (.of_forall fun x ↦ ?_)
          dsimp only
          rw [airyShiftedKernelFun_def]
          calc |(airyKernel ((x + s : ℝ) : ℂ) ((x + s : ℝ) : ℂ)).re|
              ≤ CK * Real.exp (-1 * ((x + s) + (x + s))) := hK _ _
            _ = (CK * Real.exp (-2 * s)) * Real.exp (-(2 : ℝ) * x) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ = CK / 2 * Real.exp (-2 * s) := by
          rw [integral_const_mul, integral_exp_neg_mul_Ioi_zero (by norm_num : (0 : ℝ) < 2)]; ring
  obtain ⟨MK, hMK, hKbd⟩ := exists_abs_airyShiftedKernelFun_le s
  rw [airyGUELogDet_def, Real.norm_eq_abs, abs_neg, hsum.tsum_eq_zero_add]
  have htail_sum := (summable_nat_add_iff 1).mpr hsum
  have hgeom : Summable fun m : ℕ ↦ (|lam| ^ 2 * ‖airyShiftedKernelL2 s‖ ^ 2) * (1 / 2 : ℝ) ^ m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc |lam ^ 1 / ((1 : ℕ) : ℝ) * kernelTracePow (airyShiftedKernelFun s) 0 +
          ∑' m : ℕ, lam ^ (m + 1 + 1) / ((m + 1 + 1 : ℕ) : ℝ) *
            kernelTracePow (airyShiftedKernelFun s) (m + 1)|
      ≤ |lam ^ 1 / ((1 : ℕ) : ℝ) * kernelTracePow (airyShiftedKernelFun s) 0| +
          |∑' m : ℕ, lam ^ (m + 1 + 1) / ((m + 1 + 1 : ℕ) : ℝ) *
            kernelTracePow (airyShiftedKernelFun s) (m + 1)| := abs_add_le _ _
    _ ≤ |lam| * (CK / 2 * Real.exp (-2 * s)) +
          ∑' m : ℕ, ‖lam ^ (m + 1 + 1) / ((m + 1 + 1 : ℕ) : ℝ) *
            kernelTracePow (airyShiftedKernelFun s) (m + 1)‖ := by
        refine add_le_add ?_ (norm_tsum_le_tsum_norm htail_sum.norm)
        simp only [pow_one, Nat.cast_one, div_one, abs_mul]
        exact mul_le_mul_of_nonneg_left htr0 (abs_nonneg _)
    _ ≤ |lam| * (CK / 2 * Real.exp (-2 * s)) +
          ∑' m : ℕ, (|lam| ^ 2 * ‖airyShiftedKernelL2 s‖ ^ 2) * (1 / 2 : ℝ) ^ m := by
        refine add_le_add le_rfl (htail_sum.norm.tsum_le_tsum (fun m ↦ ?_) hgeom)
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
        have htr := abs_kernelTracePow_succ_le (continuous_airyShiftedKernelFun s) hMK zero_lt_one
          hKbd (fun x y ↦ airyShiftedKernelFun_swap s (y, x)) (memLp_airyShiftedKernelFun s) m
        have hT_eq : ‖hilbertSchmidtIntegralCLM
            ((memLp_airyShiftedKernelFun s).toLp (airyShiftedKernelFun s))‖ = airyOpNorm s := by
          rw [airyOpNorm_def, airyShiftedOp_def, airyShiftedKernelL2_def]
        rw [hT_eq] at htr
        have hdiv : |lam| ^ (m + 1 + 1) / ((m + 1 + 1 : ℕ) : ℝ) ≤ |lam| ^ (m + 2) :=
          div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ m + 1 + 1))
        calc |lam| ^ (m + 1 + 1) / ((m + 1 + 1 : ℕ) : ℝ) *
                |kernelTracePow (airyShiftedKernelFun s) (m + 1)|
            ≤ |lam| ^ (m + 2) * (airyOpNorm s ^ m * ‖airyShiftedKernelL2 s‖ ^ 2) :=
              mul_le_mul hdiv htr (abs_nonneg _) (by positivity)
          _ = (|lam| ^ 2 * ‖airyShiftedKernelL2 s‖ ^ 2) * (|lam| * airyOpNorm s) ^ m := by
              rw [mul_pow, pow_add]; ring
          _ ≤ (|lam| ^ 2 * ‖airyShiftedKernelL2 s‖ ^ 2) * (1 / 2 : ℝ) ^ m :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (airyOpNorm_pos s).le) hs m)
                (by positivity)
    _ ≤ |lam| * (CK / 2 * Real.exp (-2 * s)) + 2 * |lam| ^ 2 * (CL2 * Real.exp (-4 * s)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        have h1 : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
        rw [h1]
        have h2 : |lam| ^ 2 * ‖airyShiftedKernelL2 s‖ ^ 2 * 2 ≤
            2 * |lam| ^ 2 * (CL2 * Real.exp (-4 * s)) := by
          have := hL2 s
          nlinarith [sq_nonneg |lam|]
        linarith

/-- Right-tail limit `airyGOELogDet s → 0` as `s → +∞`. -/
theorem tendsto_airyGOELogDet_atTop :
    Tendsto airyGOELogDet atTop (𝓝 0) := by
  obtain ⟨CA, hCA, hAi⟩ := exists_abs_real_airyAi_le_exp zero_lt_one
  obtain ⟨CL2, hCL2, hL2⟩ := norm_sq_airyHankelKernelL2_le
  have hsmall : ∀ᶠ s in atTop, ‖airyHankelOp s‖ ≤ 1 / 2 := by
    filter_upwards [tendsto_airyOpNorm_atTop.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with s hs
    have hsq : ‖airyHankelOp s‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← norm_airyShiftedOp_eq_sq, ← airyOpNorm_def]; linarith
    exact le_of_sq_le_sq hsq (by norm_num)
  have hlim_bd : Tendsto (fun s : ℝ ↦
      CA / 2 * Real.exp (-s) + 2 * (CL2 * Real.exp (-2 * s))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ Real.exp (-s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h2 : Tendsto (fun s : ℝ ↦ Real.exp (-2 * s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    simpa using (h1.const_mul (CA / 2)).add ((h2.const_mul CL2).const_mul 2)
  refine squeeze_zero_norm' ?_ hlim_bd
  filter_upwards [hsmall] with s hs
  have hsum := summable_airyGOELogDet_terms s
  have htr0 : |kernelTracePow (airyHankelKernelFun s) 0| ≤ CA / 2 * Real.exp (-s) := by
    rw [kernelTracePow_def, iterKernel_zero]
    have hdom : Integrable (fun x : ℝ ↦ (CA * Real.exp (-s)) * Real.exp (-(2 : ℝ) * x))
        airyPosMeasure :=
      (integrableOn_exp_neg_mul_Ioi_zero (by norm_num : (0 : ℝ) < 2)).const_mul _
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ airyHankelKernelFun s (x, x)) airyPosMeasure :=
      ((continuous_airyHankelKernelFun s).comp
        (continuous_id.prodMk continuous_id)).aestronglyMeasurable
    have hint : Integrable (fun x : ℝ ↦ airyHankelKernelFun s (x, x)) airyPosMeasure := by
      refine hdom.mono' hmeas (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, airyHankelKernelFun_def]
      calc |Real.airyAi (x + x + s)|
          ≤ CA * Real.exp (-1 * (x + x + s)) := hAi _
        _ = (CA * Real.exp (-s)) * Real.exp (-(2 : ℝ) * x) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    calc |∫ x in Set.Ioi (0 : ℝ), airyHankelKernelFun s (x, x)|
        ≤ ∫ x in Set.Ioi (0 : ℝ), |airyHankelKernelFun s (x, x)| := abs_integral_le_integral_abs
      _ ≤ ∫ x in Set.Ioi (0 : ℝ), (CA * Real.exp (-s)) * Real.exp (-(2 : ℝ) * x) := by
          refine integral_mono_ae hint.abs hdom (.of_forall fun x ↦ ?_)
          dsimp only
          rw [airyHankelKernelFun_def]
          calc |Real.airyAi (x + x + s)|
              ≤ CA * Real.exp (-1 * (x + x + s)) := hAi _
            _ = (CA * Real.exp (-s)) * Real.exp (-(2 : ℝ) * x) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ = CA / 2 * Real.exp (-s) := by
          rw [integral_const_mul, integral_exp_neg_mul_Ioi_zero (by norm_num : (0 : ℝ) < 2)]; ring
  obtain ⟨M, hM, hbound⟩ := exists_abs_airyHankelKernelFun_le s
  rw [airyGOELogDet_def, Real.norm_eq_abs, abs_neg, hsum.tsum_eq_zero_add]
  have htail_sum := (summable_nat_add_iff 1).mpr hsum
  have hgeom : Summable fun n : ℕ ↦ ‖airyHankelKernelL2 s‖ ^ 2 * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc |(1 : ℝ) / ((1 : ℕ) : ℝ) * kernelTracePow (airyHankelKernelFun s) 0 +
          ∑' n : ℕ, (1 : ℝ) / ((n + 1 + 1 : ℕ) : ℝ) *
            kernelTracePow (airyHankelKernelFun s) (n + 1)|
      ≤ |(1 : ℝ) / ((1 : ℕ) : ℝ) * kernelTracePow (airyHankelKernelFun s) 0| +
          |∑' n : ℕ, (1 : ℝ) / ((n + 1 + 1 : ℕ) : ℝ) *
            kernelTracePow (airyHankelKernelFun s) (n + 1)| := abs_add_le _ _
    _ ≤ CA / 2 * Real.exp (-s) +
          ∑' n : ℕ, ‖(1 : ℝ) / ((n + 1 + 1 : ℕ) : ℝ) *
            kernelTracePow (airyHankelKernelFun s) (n + 1)‖ := by
        refine add_le_add ?_ (norm_tsum_le_tsum_norm htail_sum.norm)
        simpa only [Nat.cast_one, div_one, one_mul] using htr0
    _ ≤ CA / 2 * Real.exp (-s) + ∑' n : ℕ, ‖airyHankelKernelL2 s‖ ^ 2 * (1 / 2 : ℝ) ^ n := by
        refine add_le_add le_rfl (htail_sum.norm.tsum_le_tsum (fun n ↦ ?_) hgeom)
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_one, abs_of_nonneg (Nat.cast_nonneg _)]
        have htr := abs_kernelTracePow_succ_le (continuous_airyHankelKernelFun s) hM zero_lt_one
          hbound (fun x y ↦ airyHankelKernelFun_swap s (y, x)) (memLp_airyHankelKernelFun s) n
        have hT_eq : ‖hilbertSchmidtIntegralCLM
            ((memLp_airyHankelKernelFun s).toLp (airyHankelKernelFun s))‖ = ‖airyHankelOp s‖ := by
          rw [airyHankelOp_def, airyHankelKernelL2_def]
        rw [hT_eq] at htr
        have hdiv : (1 : ℝ) / ((n + 1 + 1 : ℕ) : ℝ) ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ n + 1 + 1)) (Nat.cast_nonneg _)
        calc (1 : ℝ) / ((n + 1 + 1 : ℕ) : ℝ) * |kernelTracePow (airyHankelKernelFun s) (n + 1)|
            ≤ 1 * (‖airyHankelOp s‖ ^ n * ‖airyHankelKernelL2 s‖ ^ 2) :=
              mul_le_mul hdiv htr (abs_nonneg _) zero_le_one
          _ = ‖airyHankelKernelL2 s‖ ^ 2 * ‖airyHankelOp s‖ ^ n := by ring
          _ ≤ ‖airyHankelKernelL2 s‖ ^ 2 * (1 / 2 : ℝ) ^ n :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs n) (sq_nonneg _)
    _ ≤ CA / 2 * Real.exp (-s) + 2 * (CL2 * Real.exp (-2 * s)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        have h1 : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
        rw [h1]
        linarith [hL2 s]

end ProbabilityTheory
