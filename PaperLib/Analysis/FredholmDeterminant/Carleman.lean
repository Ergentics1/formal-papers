module

public import PaperLib.Analysis.FredholmDeterminant.Perturbation
public import PaperLib.Analysis.OperatorIdeal.QuasiSchatten
public import PaperLib.Analysis.OperatorIdeal.WeakTraceClass

import PaperLib.Analysis.OperatorIdeal.SchattenHolder
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Carleman's Resolvent Inequality, Entirety, and Reciprocal Singular-Value Bounds

This module develops Carleman's determinant–resolvent inequality for trace-class operators on
complex Hilbert spaces, entirety and logarithmic singular-value growth bounds for
$z \mapsto \det(I - z A)$, the reciprocal singular-value counting function
`ContinuousLinearMap.recipSingularCount` with its two-interval integral bound, integer Schatten
power containment in the trace class, and explicit `ℓ²(ℕ, ℂ)` non-vacuity and totalization
witnesses.

## Main declarations

- `ContinuousLinearMap.summable_log_one_add_mul_singularValue`,
  `ContinuousLinearMap.summable_log_one_add_singularValue`,
  `ContinuousLinearMap.tsum_log_one_add_mul_singularValue_le`,
  `ContinuousLinearMap.tsum_log_one_add_singularValue_le_nuclearENorm`: summability and trace-norm
  domination of $\sum_{n=0}^{\infty} \log(1 + r\,a_n(T))$ ($r \ge 0$).
- `ContinuousLinearMap.norm_fredholmDet_le_exp_tsum_log`,
  `ContinuousLinearMap.norm_inv_mul_fredholmDet_le_exp_tsum_log`: Carleman's determinant bound and
  resolvent inequality
  $\|(I + A)^{-1}\|\,|\det(I + A)| \le \exp\bigl(\sum_{n=0}^{\infty} \log(1 + a_n(A))\bigr)$.
- `ContinuousLinearMap.differentiable_fredholmDet_smul`,
  `ContinuousLinearMap.differentiable_fredholmDet_neg_smul`,
  `ContinuousLinearMap.fredholmDet_neg_smul_zero`,
  `ContinuousLinearMap.norm_fredholmDet_smul_le_exp_tsum_log`,
  `ContinuousLinearMap.norm_fredholmDet_neg_smul_le_exp_tsum_log`,
  `ContinuousLinearMap.hasDerivAt_fredholmDet_neg_smul_of_isUnit`: entirety, normalization,
  logarithmic growth estimate, and Jacobi derivative for $z \mapsto \det(I - z A)$.
- `ContinuousLinearMap.recipSingularCount`, `ContinuousLinearMap.recipSingularCount_def`,
  `ContinuousLinearMap.recipSingularCount_of_nonpos`,
  `ContinuousLinearMap.recipSingularCount_of_pos`,
  `ContinuousLinearMap.recipSingularCount_zero`,
  `ContinuousLinearMap.recipSingularCount_eq_zero_of_le_inv_norm`,
  `ContinuousLinearMap.singularValueCount_inv_ne_top_of_tendsto_singularValue`,
  `ContinuousLinearMap.singularValueCount_inv_ne_top_of_isCompactOperator`,
  `ContinuousLinearMap.integrableOn_recipSingularCount_div`,
  `ContinuousLinearMap.integrableOn_recipSingularCount_div_sq`,
  `ContinuousLinearMap.tsum_log_one_add_mul_singularValue_le_integral`,
  `ContinuousLinearMap.norm_fredholmDet_neg_smul_le_exp_integral`: reciprocal singular-value
  counting function, integrability on $(0, r]$ and $(r, \infty)$, and Carleman's counting-function
  integral upper bound.
- `ContinuousLinearMap.pow_memSchatten_div_of_memSchatten`,
  `ContinuousLinearMap.pow_mem_traceClass_of_memSchatten`: Schatten power containment
  $B \in \mathcal{S}_{m+1} \implies B^{m+1} \in \mathcal{S}_1$.
- `ContinuousLinearMap.exists_traceClass_diagonal_carleman_witness`,
  `ContinuousLinearMap.exists_nonTraceClass_schattenTwo_carleman_totalization_witness`:
  infinite-rank `ℓ²(ℕ, ℂ)` non-vacuity and sharpness/totalization witnesses.
-/

public section

open Filter Finset MeasureTheory Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Matrix lp

namespace ContinuousLinearMap

/-! ### Logarithmic singular-value series and trace-norm continuity -/

section LogSeriesNormed

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma log_one_add_le_self {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ x := by
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]

private lemma summable_singularValue_real {T : E →L[𝕜] F} (hT : T.nuclearENorm < ∞) :
    Summable fun n : ℕ ↦ (T.singularValue n : ℝ) :=
  NNReal.summable_coe.2 ((T.nuclearENorm_ne_top_iff_summable).1 hT.ne)

private lemma tsum_singularValue_real_eq (T : E →L[𝕜] F) :
    (∑' n : ℕ, (T.singularValue n : ℝ)) = T.nuclearENorm.toReal := by
  rw [T.nuclearENorm_def, ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.coe_ne_top]; rfl

private lemma norm_le_nuclearENorm_toReal {T : E →L[𝕜] F} (hT : T.nuclearENorm < ∞) :
    ‖T‖ ≤ T.nuclearENorm.toReal := by
  have hle := ENNReal.toReal_mono hT.ne T.enorm_le_nuclearENorm
  rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg T)] at hle

/-- Summability of `Real.log (1 + r * (T.singularValue n : ℝ))` for `0 ≤ r` whenever `T` has
finite nuclear gauge (`T.nuclearENorm < ∞`). -/
theorem summable_log_one_add_mul_singularValue {T : E →L[𝕜] F} (hT : T.nuclearENorm < ∞)
    {r : ℝ} (hr : 0 ≤ r) :
    Summable fun n : ℕ ↦ Real.log (1 + r * (T.singularValue n : ℝ)) :=
  ((summable_singularValue_real hT).mul_left r).of_nonneg_of_le
    (fun n ↦ Real.log_nonneg (by linarith [mul_nonneg hr (T.singularValue n).coe_nonneg]))
    (fun n ↦ log_one_add_le_self (mul_nonneg hr (T.singularValue n).coe_nonneg))

/-- Summability of `Real.log (1 + (T.singularValue n : ℝ))` whenever `T` has finite nuclear gauge
(`T.nuclearENorm < ∞`). -/
theorem summable_log_one_add_singularValue {T : E →L[𝕜] F} (hT : T.nuclearENorm < ∞) :
    Summable fun n : ℕ ↦ Real.log (1 + (T.singularValue n : ℝ)) := by
  simpa only [one_mul] using summable_log_one_add_mul_singularValue hT zero_le_one

/-- Upper bound `∑' n, Real.log (1 + r * aₙ(T)) ≤ r * T.nuclearENorm.toReal` for `0 ≤ r` and
`T.nuclearENorm < ∞`. -/
theorem tsum_log_one_add_mul_singularValue_le {T : E →L[𝕜] F} (hT : T.nuclearENorm < ∞)
    {r : ℝ} (hr : 0 ≤ r) :
    (∑' n : ℕ, Real.log (1 + r * (T.singularValue n : ℝ))) ≤ r * T.nuclearENorm.toReal := by
  calc ∑' n : ℕ, Real.log (1 + r * (T.singularValue n : ℝ))
      ≤ ∑' n : ℕ, r * (T.singularValue n : ℝ) :=
        (summable_log_one_add_mul_singularValue hT hr).tsum_le_tsum
          (fun n ↦ log_one_add_le_self (mul_nonneg hr (T.singularValue n).coe_nonneg))
          ((summable_singularValue_real hT).mul_left r)
    _ = r * T.nuclearENorm.toReal := by rw [tsum_mul_left, tsum_singularValue_real_eq T]

/-- Upper bound `∑' n, Real.log (1 + aₙ(T)) ≤ T.nuclearENorm.toReal` for `T.nuclearENorm < ∞`. -/
theorem tsum_log_one_add_singularValue_le_nuclearENorm {T : E →L[𝕜] F}
    (hT : T.nuclearENorm < ∞) :
    (∑' n : ℕ, Real.log (1 + (T.singularValue n : ℝ))) ≤ T.nuclearENorm.toReal := by
  simpa only [one_mul] using tsum_log_one_add_mul_singularValue_le hT zero_le_one

private lemma tsum_log_tail_le_nuclearENorm_sub {T : E →L[𝕜] F} (hT : T.nuclearENorm < ∞)
    (K : ℕ) :
    (∑' k : ℕ, Real.log (1 + (T.singularValue (k + K) : ℝ))) ≤
      T.nuclearENorm.toReal - ∑ k ∈ Finset.range K, (T.singularValue k : ℝ) := by
  have hT_sv := summable_singularValue_real hT
  have hsplit := hT_sv.sum_add_tsum_nat_add K
  rw [tsum_singularValue_real_eq T] at hsplit
  have hle : (∑' k : ℕ, Real.log (1 + (T.singularValue (k + K) : ℝ))) ≤
      ∑' k : ℕ, (T.singularValue (k + K) : ℝ) :=
    ((summable_log_one_add_singularValue hT).comp_injective (add_left_injective K)).tsum_le_tsum
      (fun k ↦ log_one_add_le_self (T.singularValue (k + K)).coe_nonneg)
      (hT_sv.comp_injective (add_left_injective K))
  linarith

end LogSeriesNormed

section LogSeriesLimit

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

private lemma nuclearENorm_sub_lt_top_hilb {A B : E →L[𝕜] F}
    (hA : A.nuclearENorm < ∞) (hB : B.nuclearENorm < ∞) : (A - B).nuclearENorm < ∞ := by
  rw [sub_eq_add_neg]
  exact (nuclearENorm_add_le A (-B)).trans_lt
    (ENNReal.add_lt_top.2 ⟨hA, by simpa [nuclearENorm_neg] using hB⟩)

private lemma tendsto_nuclearENorm_toReal_of_tendsto {α : Type*} {l : Filter α}
    {A_n : α → E →L[𝕜] F} {A : E →L[𝕜] F} (hA : A.nuclearENorm < ∞)
    (hAn : ∀ᶠ n in l, (A_n n).nuclearENorm < ∞)
    (hlim : Tendsto (fun n ↦ (A_n n - A).nuclearENorm.toReal) l (𝓝 0)) :
    Tendsto (fun n ↦ (A_n n).nuclearENorm.toReal) l (𝓝 A.nuclearENorm.toReal) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hAn, hlim.eventually (gt_mem_nhds hε)] with n hAn_lt hn
  rw [Real.dist_eq, abs_lt]
  have hdiff := nuclearENorm_sub_lt_top_hilb hAn_lt hA
  have hneg : (A - A_n n).nuclearENorm = (A_n n - A).nuclearENorm := by
    rw [← neg_sub, nuclearENorm_neg]
  have hdiff' : (A - A_n n).nuclearENorm ≠ ∞ := by rw [hneg]; exact hdiff.ne
  have h1 : (A_n n).nuclearENorm.toReal ≤
      (A_n n - A).nuclearENorm.toReal + A.nuclearENorm.toReal := by
    rw [← ENNReal.toReal_add hdiff.ne hA.ne]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hdiff.ne, hA.ne⟩) ?_
    simpa [sub_add_cancel] using nuclearENorm_add_le (A_n n - A) A
  have h2 : A.nuclearENorm.toReal ≤
      (A_n n - A).nuclearENorm.toReal + (A_n n).nuclearENorm.toReal := by
    rw [← hneg, ← ENNReal.toReal_add hdiff' hAn_lt.ne]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hdiff', hAn_lt.ne⟩) ?_
    simpa [sub_add_cancel] using nuclearENorm_add_le (A - A_n n) (A_n n)
  constructor <;> linarith

private lemma tendsto_tsum_log_one_add_singularValue_of_tendsto_nuclearENorm
    {α : Type*} {l : Filter α} {A_n : α → E →L[𝕜] F} {A : E →L[𝕜] F}
    (hA : A.nuclearENorm < ∞) (hAn : ∀ᶠ n in l, (A_n n).nuclearENorm < ∞)
    (hlim : Tendsto (fun n ↦ (A_n n - A).nuclearENorm.toReal) l (𝓝 0)) :
    Tendsto (fun n ↦ ∑' k : ℕ, Real.log (1 + ((A_n n).singularValue k : ℝ))) l
      (𝓝 (∑' k : ℕ, Real.log (1 + (A.singularValue k : ℝ)))) := by
  have hn_lim := tendsto_nuclearENorm_toReal_of_tendsto hA hAn hlim
  have hop_lim : Tendsto (fun n ↦ ‖A_n n - A‖) l (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hAn.mono fun n hAn_lt ↦ norm_le_nuclearENorm_toReal (nuclearENorm_sub_lt_top_hilb hAn_lt hA))
      hlim
  have hsv_lim (k : ℕ) :
      Tendsto (fun n ↦ ((A_n n).singularValue k : ℝ)) l (𝓝 (A.singularValue k : ℝ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa [Real.norm_eq_abs] using abs_singularValue_sub_singularValue_le (A_n n) A k)
      hop_lim
  have hlog_lim (k : ℕ) :
      Tendsto (fun n ↦ Real.log (1 + ((A_n n).singularValue k : ℝ))) l
        (𝓝 (Real.log (1 + (A.singularValue k : ℝ)))) :=
    (Real.continuousAt_log (by linarith [(A.singularValue k).coe_nonneg])).tendsto.comp
      (tendsto_const_nhds.add (hsv_lim k))
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨K, hK⟩ : ∃ K : ℕ,
      A.nuclearENorm.toReal - ∑ k ∈ Finset.range K, (A.singularValue k : ℝ) < ε / 4 := by
    have htail := (tendsto_const_nhds (x := A.nuclearENorm.toReal)).sub
      (tsum_singularValue_real_eq A ▸ (summable_singularValue_real hA).tendsto_sum_tsum_nat)
    rw [sub_self] at htail
    exact (htail.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))).exists
  have hhead_log := tendsto_finsetSum (Finset.range K) fun k _ ↦ hlog_lim k
  have hhead_sv := tendsto_finsetSum (Finset.range K) fun k _ ↦ hsv_lim k
  have htail_lt : ∀ᶠ n in l, (A_n n).nuclearENorm.toReal -
      ∑ k ∈ Finset.range K, ((A_n n).singularValue k : ℝ) < ε / 3 :=
    (hn_lim.sub hhead_sv).eventually (gt_mem_nhds (by linarith))
  have hhead_lt : ∀ᶠ n in l, |∑ k ∈ Finset.range K, Real.log (1 + ((A_n n).singularValue k : ℝ)) -
      ∑ k ∈ Finset.range K, Real.log (1 + (A.singularValue k : ℝ))| < ε / 3 :=
    hhead_log.eventually (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [hAn, htail_lt, hhead_lt] with n hAn_lt htail_n hhead_n
  have hA_log_split := (summable_log_one_add_singularValue hA).sum_add_tsum_nat_add K
  have hAn_log_split := (summable_log_one_add_singularValue hAn_lt).sum_add_tsum_nat_add K
  have hA_tail_nn : 0 ≤ ∑' k : ℕ, Real.log (1 + (A.singularValue (k + K) : ℝ)) :=
    tsum_nonneg fun k ↦ Real.log_nonneg (by linarith [(A.singularValue (k + K)).coe_nonneg])
  have hAn_tail_nn : 0 ≤ ∑' k : ℕ, Real.log (1 + ((A_n n).singularValue (k + K) : ℝ)) :=
    tsum_nonneg fun k ↦ Real.log_nonneg (by linarith [((A_n n).singularValue (k + K)).coe_nonneg])
  have hA_tail_le := tsum_log_tail_le_nuclearENorm_sub hA K
  have hAn_tail_le := tsum_log_tail_le_nuclearENorm_sub hAn_lt K
  rw [Real.dist_eq, ← hAn_log_split, ← hA_log_split, abs_lt]
  have hab := abs_lt.1 hhead_n
  constructor <;> linarith

end LogSeriesLimit

/-! ### Carleman's resolvent inequality -/

section CarlemanResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma nuclearENorm_lt_top_of_fd {F : H →L[ℂ] H}
    (hF : FiniteDimensional ℂ (LinearMap.range F.toLinearMap)) : F.nuclearENorm < ∞ := by
  rw [lt_top_iff_ne_top]
  exact F.nuclearENorm_ne_top_of_rank_le (k := Module.finrank ℂ (LinearMap.range F.toLinearMap))
    (by change Module.rank ℂ (LinearMap.range F.toLinearMap) ≤ _; rw [Module.finrank_eq_rank])

private lemma norm_det_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {m : ℕ} (b : OrthonormalBasis (Fin m) ℂ E) (U : E ≃ₗᵢ[ℂ] E) :
    ‖LinearMap.det U.toLinearEquiv.toLinearMap‖ = 1 := by
  let MU := LinearMap.toMatrix b.toBasis b.toBasis U.toLinearEquiv.toLinearMap
  have hMU_unitary : MUᴴ * MU = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm (r : Fin m) : (MUᴴ i r) * (MU r j) = ⟪U (b i), b r⟫_ℂ * ⟪b r, U (b j)⟫_ℂ := by
      rw [Matrix.conjTranspose_apply, Complex.star_def]; dsimp only [MU]
      rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, b.coe_toBasis,
        b.coe_toBasis_repr_apply, b.coe_toBasis_repr_apply,
        b.repr_apply_apply, b.repr_apply_apply, inner_conj_symm]; rfl
    simp_rw [hterm, b.sum_inner_mul_inner (U (b i)) (U (b j)), U.inner_map_map]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; norm_num
    · rw [ite_eq_right hij, b.orthonormal.2 hij]
  have h1 : (MUᴴ * MU).det = 1 := by rw [hMU_unitary, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow] at h1
  have hdet_sq : ‖MU.det‖ ^ 2 = 1 := by
    simpa only [Complex.ofReal_re, Complex.one_re] using congrArg Complex.re h1
  have hnorm1 : ‖MU.det‖ = 1 := by nlinarith [norm_nonneg MU.det, sq_nonneg (‖MU.det‖ - 1)]
  rwa [LinearMap.det_toMatrix] at hnorm1

private lemma svd_normDet_and_coercivity {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] (T : W →L[ℂ] W) :
    ‖LinearMap.det (T : W →ₗ[ℂ] W)‖ = ∏ i : Fin (Module.finrank ℂ W), (T.singularValue i : ℝ) ∧
    (0 < Module.finrank ℂ W →
      ∀ (x : W), (T.singularValue (Module.finrank ℂ W - 1) : ℝ) * ‖x‖ ≤ ‖T x‖) := by
  let m := Module.finrank ℂ W
  let e := stdOrthonormalBasis ℂ W
  obtain ⟨U, V, hT_eq⟩ :=
    LinearMap.exists_linearIsometryEquiv_eq_comp_toLin_diagonal_comp (T : W →ₗ[ℂ] W) e
  let σ : Fin m → ℝ := fun i ↦ (T : W →ₗ[ℂ] W).singularValues i
  let D : W →ₗ[ℂ] W :=
    Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal fun i ↦ (σ i : ℂ))
  have hσ_eq (i : Fin m) : σ i = (T.singularValue i : ℝ) :=
    (T.singularValue_eq_linearMap_singularValues i).symm
  have hσ_nn (i : Fin m) : 0 ≤ σ i := (T.singularValue i).coe_nonneg.trans_eq (hσ_eq i).symm
  have hdet : ‖LinearMap.det (T : W →ₗ[ℂ] W)‖ = ∏ i : Fin m, (T.singularValue i : ℝ) := by
    rw [hT_eq, LinearMap.det_comp, LinearMap.det_comp, norm_mul, norm_mul]
    change ‖LinearMap.det U.toLinearEquiv.toLinearMap‖ *
      (‖LinearMap.det D‖ * ‖LinearMap.det V.toLinearEquiv.toLinearMap‖) = _
    rw [norm_det_linearIsometryEquiv e U, norm_det_linearIsometryEquiv e V, one_mul, mul_one,
      ← LinearMap.det_toMatrix e.toBasis]
    dsimp only [D]
    rw [LinearMap.toMatrix_toLin, Matrix.det_diagonal, norm_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (hσ_nn i), hσ_eq i]
  refine ⟨hdet, fun _ x ↦ ?_⟩
  let z : W := V x
  have hz_norm : ‖z‖ = ‖x‖ := V.norm_map x
  have hT_norm : ‖T x‖ = ‖D z‖ := by
    have happ := congrArg (fun L : W →ₗ[ℂ] W ↦ L x) hT_eq
    change T x = U (D z) at happ
    rw [happ, U.norm_map]
  have hD_inner (i : Fin m) : ⟪e i, D z⟫_ℂ = (σ i : ℂ) * ⟪e i, z⟫_ℂ := by
    have hDz : D z = ∑ j : Fin m, (⟪e j, z⟫_ℂ * (σ j : ℂ)) • e j := by
      conv_lhs => rw [← e.sum_repr' z]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, Matrix.toLin_diagonal_apply_self, smul_smul]
    rw [hDz, inner_sum, Finset.sum_eq_single i]
    · simp [inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 i, mul_comm]
    · intro j _ hji; rw [inner_smul_right, e.orthonormal.2 (Ne.symm hji), mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hsq : ((T.singularValue (m - 1) : ℝ) * ‖x‖) ^ 2 ≤ ‖T x‖ ^ 2 := by
    rw [hT_norm, mul_pow, ← hz_norm, ← e.sum_sq_norm_inner_right (D z),
      ← e.sum_sq_norm_inner_right z, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hD_inner i, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hσ_nn i), mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [hσ_eq i]
    exact pow_le_pow_left₀ (T.singularValue (m - 1)).coe_nonneg
      (T.antitone_singularValue (Nat.le_sub_one_of_lt i.2)) 2
  exact (pow_le_pow_iff_left₀ (mul_nonneg (T.singularValue (m - 1)).coe_nonneg (norm_nonneg x))
    (norm_nonneg (T x)) two_ne_zero).1 hsq

omit [CompleteSpace H] in
private lemma prod_one_add_singularValue_eq_exp_tsum_log {F : H →L[ℂ] H} {W : Submodule ℂ H}
    [FiniteDimensional ℂ W] (hFW : LinearMap.range F.toLinearMap ≤ W) :
    (∏ i : Fin (Module.finrank ℂ W), (1 + (F.singularValue i : ℝ))) =
      Real.exp (∑' n : ℕ, Real.log (1 + (F.singularValue n : ℝ))) := by
  let m := Module.finrank ℂ W
  have hrank : F.rank ≤ m :=
    (Submodule.rank_mono hFW).trans_eq (Module.finrank_eq_rank ℂ W).symm
  have htsum : (∑' n : ℕ, Real.log (1 + (F.singularValue n : ℝ))) =
      ∑ n ∈ Finset.range m, Real.log (1 + (F.singularValue n : ℝ)) := by
    refine tsum_eq_sum fun n hn ↦ ?_
    rw [F.singularValue_eq_zero_of_rank_le (hrank.trans (Nat.cast_le.2 (by simpa using hn)))]
    simp
  rw [htsum, Real.exp_sum, Fin.prod_univ_eq_prod_range (fun n ↦ 1 + (F.singularValue n : ℝ)) m]
  exact Finset.prod_congr rfl fun n _ ↦
    (Real.exp_log (by linarith [(F.singularValue n).coe_nonneg])).symm

omit [CompleteSpace H] in
private lemma singularValue_one_add_comp_le {F : H →L[ℂ] H} {W : Submodule ℂ H}
    [W.HasOrthogonalProjection] (i : ℕ) :
    ((1 + W.orthogonalProjectionOnto ∘L F ∘L W.subtypeL).singularValue i : ℝ) ≤
      1 + (F.singularValue i : ℝ) := by
  have hadd : ((1 + W.orthogonalProjectionOnto ∘L F ∘L W.subtypeL).singularValue (0 + i) : ℝ) ≤
      ((1 : W →L[ℂ] W).singularValue 0 : ℝ) +
        ((W.orthogonalProjectionOnto ∘L F ∘L W.subtypeL).singularValue i : ℝ) := by
    exact_mod_cast (1 : W →L[ℂ] W).singularValue_add_index_le _ 0 i
  rw [zero_add] at hadd
  have h1 : ((1 : W →L[ℂ] W).singularValue 0 : ℝ) ≤ 1 := by
    rw [singularValue_zero, coe_nnNorm]; exact ContinuousLinearMap.norm_id_le
  have hFW : ((W.orthogonalProjectionOnto ∘L F ∘L W.subtypeL).singularValue i : ℝ) ≤
      (F.singularValue i : ℝ) := by
    exact_mod_cast singularValue_orthogonalProjectionOnto_comp_comp_subtypeL_le W W F i
  linarith

private lemma norm_fredholmDet_le_exp_tsum_log_of_fd {F : H →L[ℂ] H}
    (hF : FiniteDimensional ℂ (LinearMap.range F.toLinearMap)) :
    ‖F.hilbertFredholmDet‖ ≤ Real.exp (∑' n : ℕ, Real.log (1 + (F.singularValue n : ℝ))) := by
  let W := LinearMap.range F.toLinearMap
  have : FiniteDimensional ℂ W := hF
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  let FW : W →L[ℂ] W := W.orthogonalProjectionOnto ∘L F ∘L W.subtypeL
  let T : W →L[ℂ] W := 1 + FW
  have hT_eq : (T : W →ₗ[ℂ] W) =
      (1 + F).toLinearMap.restrict (p := W) fun x hx ↦ by simpa using W.add_mem hx ⟨x, rfl⟩ := by
    ext w
    change w.1 + W.starProjection (F w.1) = w.1 + F w.1
    have hFw : F w.1 ∈ W := ⟨w.1, rfl⟩
    rw [Submodule.starProjection_eq_self_iff.2 hFw]
  rw [fredholmDet_eq_det_restrict (le_rfl : LinearMap.range F.toLinearMap ≤ W), ← hT_eq,
    (svd_normDet_and_coercivity T).1, ← prod_one_add_singularValue_eq_exp_tsum_log (W := W) le_rfl]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ (T.singularValue _).coe_nonneg) fun i _ ↦
    singularValue_one_add_comp_le i

/-- **Carleman's determinant growth bound.** For every trace-class operator `A : H →L[ℂ] H`,
`‖A.hilbertFredholmDet‖ ≤ Real.exp (∑' n : ℕ, Real.log (1 + (A.singularValue n : ℝ)))`. -/
theorem norm_fredholmDet_le_exp_tsum_log {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) :
    ‖A.hilbertFredholmDet‖ ≤ Real.exp (∑' n : ℕ, Real.log (1 + (A.singularValue n : ℝ))) := by
  obtain ⟨F, hF_fd, hF_lim⟩ := exists_finiteRank_tendsto_nuclearENorm hA
  have hF_lt (n : ℕ) := nuclearENorm_lt_top_of_fd (hF_fd n)
  exact le_of_tendsto_of_tendsto
    (tendsto_fredholmDet_of_tendsto_nuclearENorm hA (Eventually.of_forall hF_lt) hF_lim).norm
    (Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_tsum_log_one_add_singularValue_of_tendsto_nuclearENorm hA
        (Eventually.of_forall hF_lt) hF_lim))
    (Eventually.of_forall fun n ↦ norm_fredholmDet_le_exp_tsum_log_of_fd (hF_fd n))

private lemma exists_fd_subspace_range_and_adjoint_le {F : H →L[ℂ] H}
    (hF : FiniteDimensional ℂ (LinearMap.range F.toLinearMap)) :
    ∃ (W : Submodule ℂ H), FiniteDimensional ℂ W ∧
      LinearMap.range F.toLinearMap ≤ W ∧
      LinearMap.range (adjoint F).toLinearMap ≤ W := by
  let W₀ := LinearMap.range F.toLinearMap
  have : FiniteDimensional ℂ W₀ := hF
  have : CompleteSpace W₀ := FiniteDimensional.completeSpace ℂ W₀
  let b₀ := stdOrthonormalBasis ℂ W₀
  have hF_eq : F = ∑ i, rankOne ℂ (b₀ i : H) (adjoint F (b₀ i : H)) := by
    ext x
    have hval := congrArg W₀.subtype (b₀.sum_repr ⟨F x, ⟨x, rfl⟩⟩)
    simp only [map_sum, map_smul, Submodule.coe_subtype, b₀.repr_apply_apply,
      Submodule.coe_inner, FunLike.coe_sum, Finset.sum_apply, rankOne_apply] at hval ⊢
    rw [← hval]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [adjoint_inner_left]
  have hadj_eq : adjoint F = ∑ i, rankOne ℂ (adjoint F (b₀ i : H)) (b₀ i : H) := by
    conv_lhs => rw [hF_eq]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ adjoint_rankOne (b₀ i : H) _
  let W : Submodule ℂ H := Submodule.span ℂ
    (Set.range (fun i ↦ (b₀ i : H)) ∪ Set.range (fun i ↦ adjoint F (b₀ i : H)))
  have hW_fd : FiniteDimensional ℂ W :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range _).union (Set.finite_range _))
  refine ⟨W, hW_fd, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩; rw [coe_coe, hF_eq]
    simp only [FunLike.coe_sum, Finset.sum_apply, rankOne_apply]
    exact Submodule.sum_mem W fun i _ ↦
      Submodule.smul_mem W _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
  · rintro _ ⟨x, rfl⟩; rw [coe_coe, hadj_eq]
    simp only [FunLike.coe_sum, Finset.sum_apply, rankOne_apply]
    exact Submodule.sum_mem W fun i _ ↦
      Submodule.smul_mem W _ (Submodule.subset_span (Or.inr ⟨i, rfl⟩))

private lemma norm_inv_mul_fredholmDet_le_exp_tsum_log_of_fd {F : H →L[ℂ] H}
    (hF : FiniteDimensional ℂ (LinearMap.range F.toLinearMap))
    {u : (H →L[ℂ] H)ˣ} (hu : (u : H →L[ℂ] H) = 1 + F) :
    ‖(u.inv : H →L[ℂ] H)‖ * ‖F.hilbertFredholmDet‖ ≤
      Real.exp (∑' n : ℕ, Real.log (1 + (F.singularValue n : ℝ))) := by
  obtain ⟨W, hW_fd, hFW, hadjW⟩ := exists_fd_subspace_range_and_adjoint_le hF
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  have hker_orth : ∀ y ∈ Wᗮ, F y = 0 := fun y hy ↦ by
    rw [← inner_self_eq_zero (𝕜 := ℂ), ← adjoint_inner_left]
    exact (Submodule.mem_orthogonal W y).1 hy _ (hadjW ⟨F y, rfl⟩)
  have hu_inv_orth : ∀ y ∈ Wᗮ, (u.inv : H →L[ℂ] H) y = y := fun y hy ↦ by
    have h1F : (u : H →L[ℂ] H) y = y := by
      rw [hu, add_apply]; change y + F y = y; rw [hker_orth y hy, add_zero]
    calc (u.inv : H →L[ℂ] H) y = (u.inv : H →L[ℂ] H) ((u : H →L[ℂ] H) y) := by rw [h1F]
      _ = y := DFunLike.congr_fun u.inv_val y
  have hu_inv_mem : ∀ w ∈ W, (u.inv : H →L[ℂ] H) w ∈ W := fun w hw ↦ by
    let z := (u.inv : H →L[ℂ] H) w
    let p := W.starProjection z
    let q := z - p
    have hq_orth : q ∈ Wᗮ := W.sub_starProjection_mem_orthogonal z
    have h1Fq : (1 + F) q = q := by
      rw [add_apply]; change q + F q = q; rw [hker_orth q hq_orth, add_zero]
    have hw_eq : w = (1 + F) p + q := by
      calc w = (u : H →L[ℂ] H) z := (DFunLike.congr_fun u.val_inv w).symm
        _ = (1 + F) (p + q) := by rw [hu, show p + q = z by dsimp [q]; abel]
        _ = (1 + F) p + (1 + F) q := map_add (1 + F) p q
        _ = (1 + F) p + q := by rw [h1Fq]
    have hq_mem : q ∈ W := by
      rw [show q = w - (1 + F) p by rw [hw_eq]; abel]
      exact W.sub_mem hw (by simpa using W.add_mem (W.starProjection_apply_mem z) (hFW ⟨p, rfl⟩))
    have hzp : z = p := sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℂ)).1
      ((Submodule.mem_orthogonal W q).1 hq_orth q hq_mem))
    change z ∈ W; rw [hzp]; exact W.starProjection_apply_mem z
  let FW : W →L[ℂ] W := W.orthogonalProjectionOnto ∘L F ∘L W.subtypeL
  let T : W →L[ℂ] W := 1 + FW
  let Tinv : W →L[ℂ] W := W.orthogonalProjectionOnto ∘L u.inv ∘L W.subtypeL
  have hT_apply (w : W) : (T w : H) = (1 + F) w.1 := by
    change w.1 + W.starProjection (F w.1) = w.1 + F w.1
    have hFw : F w.1 ∈ W := hFW ⟨w.1, rfl⟩
    rw [Submodule.starProjection_eq_self_iff.2 hFw]
  have hTinv_apply (w : W) : (Tinv w : H) = (u.inv : H →L[ℂ] H) w.1 :=
    Submodule.starProjection_eq_self_iff.2 (hu_inv_mem w.1 w.2)
  have hTinv_T : Tinv ∘L T = 1 := by
    ext w
    change (Tinv (T w) : H) = w.1
    rw [hTinv_apply, hT_apply, ← hu]
    exact DFunLike.congr_fun u.inv_val w.1
  have hu_inv_norm : ‖(u.inv : H →L[ℂ] H)‖ ≤ max ‖Tinv‖ 1 := by
    have hmax_nn : 0 ≤ max ‖Tinv‖ 1 := le_trans zero_le_one (le_max_right _ _)
    refine opNorm_le_bound _ hmax_nn fun x ↦ ?_
    let p : W := ⟨W.starProjection x, W.starProjection_apply_mem x⟩
    let q : H := x - W.starProjection x
    have hq_orth : q ∈ Wᗮ := W.sub_starProjection_mem_orthogonal x
    have hx_split : x = p.1 + q := by dsimp [p, q]; abel
    have hux : (u.inv : H →L[ℂ] H) x = (Tinv p : H) + q := by
      conv_lhs => rw [hx_split]
      rw [map_add, hTinv_apply, hu_inv_orth q hq_orth]
    have h_orth1 : ⟪(Tinv p : H), q⟫_ℂ = 0 := (Submodule.mem_orthogonal W q).1 hq_orth _ (Tinv p).2
    have h_orth2 : ⟪p.1, q⟫_ℂ = 0 := (Submodule.mem_orthogonal W q).1 hq_orth _ p.2
    have hnorm_x : ‖x‖ ^ 2 = ‖p.1‖ ^ 2 + ‖q‖ ^ 2 := by
      conv_lhs =>
        rw [hx_split, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h_orth2,
          ← sq, ← sq]
    have hsq : ‖(u.inv : H →L[ℂ] H) x‖ ^ 2 ≤ (max ‖Tinv‖ 1 * ‖x‖) ^ 2 := by
      rw [hux, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h_orth1, ← sq, ← sq,
        mul_pow, hnorm_x, mul_add]
      have h1 : ‖(Tinv p : H)‖ ^ 2 ≤ max ‖Tinv‖ 1 ^ 2 * ‖p.1‖ ^ 2 := by
        calc ‖(Tinv p : H)‖ ^ 2 = ‖Tinv p‖ ^ 2 := rfl
          _ ≤ (‖Tinv‖ * ‖p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (Tinv.le_opNorm p) 2
          _ = ‖Tinv‖ ^ 2 * ‖p.1‖ ^ 2 := by rw [mul_pow]; rfl
          _ ≤ max ‖Tinv‖ 1 ^ 2 * ‖p.1‖ ^ 2 := by gcongr; exact le_max_left _ _
      have h2 : ‖q‖ ^ 2 ≤ max ‖Tinv‖ 1 ^ 2 * ‖q‖ ^ 2 := by
        calc ‖q‖ ^ 2 = 1 ^ 2 * ‖q‖ ^ 2 := by ring
          _ ≤ max ‖Tinv‖ 1 ^ 2 * ‖q‖ ^ 2 := by gcongr; exact le_max_right _ _
      linarith [h1, h2]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hmax_nn (norm_nonneg x)) two_ne_zero).1
      hsq
  have hT_det : F.hilbertFredholmDet = LinearMap.det (T : W →ₗ[ℂ] W) := by
    rw [fredholmDet_eq_det_restrict hFW]
    congr 1; exact LinearMap.ext fun w ↦ Subtype.ext (hT_apply w).symm
  let m := Module.finrank ℂ W
  rw [hT_det, (svd_normDet_and_coercivity T).1, ← prod_one_add_singularValue_eq_exp_tsum_log hFW]
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have : Subsingleton W := Module.finrank_zero_iff.mp hm0
    have hmax1 : max ‖Tinv‖ 1 = 1 := by simp [Subsingleton.elim Tinv 0]
    have hprod1 : (∏ i : Fin m, (T.singularValue i : ℝ)) = 1 :=
      Finset.prod_eq_one fun i _ ↦ Fin.elim0 (hm0 ▸ i)
    have hprod2 : (∏ i : Fin m, (1 + (F.singularValue i : ℝ))) = 1 :=
      Finset.prod_eq_one fun i _ ↦ Fin.elim0 (hm0 ▸ i)
    rw [hprod1, hprod2, mul_one]; exact hu_inv_norm.trans_eq hmax1
  · let i_last : Fin m := ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩
    have hcoerc : ∀ x : W, (T.singularValue (m - 1) : ℝ) * ‖x‖ ≤ ‖T x‖ :=
      (svd_normDet_and_coercivity T).2 hm_pos
    have hσ_pos : 0 < (T.singularValue (m - 1) : ℝ) := by
      by_contra hle
      have h0 : (T.singularValue (m - 1) : ℝ) = 0 :=
        le_antisymm (not_lt.1 hle) (T.singularValue (m - 1)).coe_nonneg
      let bW := stdOrthonormalBasis ℂ W
      obtain ⟨U, V, hT_svd⟩ :=
        LinearMap.exists_linearIsometryEquiv_eq_comp_toLin_diagonal_comp (T : W →ₗ[ℂ] W) bW
      let x₀ : W := V.symm (bW i_last)
      have hx₀_norm : ‖x₀‖ = 1 := by rw [V.symm.norm_map, bW.orthonormal.1 i_last]
      have hTx₀ : T x₀ = 0 := by
        have h1 := congrArg (fun L : W →ₗ[ℂ] W ↦ L x₀) hT_svd
        change T x₀ = _ at h1
        have hVx₀ : (V : W →ₗ[ℂ] W) x₀ = bW i_last := V.apply_symm_apply (bW i_last)
        rw [h1, LinearMap.comp_apply, LinearMap.comp_apply, hVx₀,
          Matrix.toLin_diagonal_apply_self]
        have hsv_eq : (T : W →ₗ[ℂ] W).singularValues (i_last : ℕ) = 0 := by
          rw [← T.singularValue_eq_linearMap_singularValues]; exact h0
        simp [i_last, hsv_eq]
      have hx₀_eq0 : x₀ = 0 := by
        calc x₀ = (Tinv ∘L T) x₀ := by rw [hTinv_T]; rfl
          _ = 0 := by rw [comp_apply, hTx₀, map_zero]
      rw [hx₀_eq0, norm_zero] at hx₀_norm; norm_num at hx₀_norm
    have hTinv_le : ‖Tinv‖ ≤ (T.singularValue (m - 1) : ℝ)⁻¹ := by
      refine opNorm_le_bound _ (inv_nonneg.2 hσ_pos.le) fun y ↦ ?_
      have hy : T (Tinv y) = y := Subtype.ext <| by
        rw [hT_apply, hTinv_apply, ← hu]
        exact DFunLike.congr_fun u.val_inv y.1
      have h1 := hcoerc (Tinv y)
      rw [hy] at h1
      rwa [le_inv_mul_iff₀ hσ_pos]
    rcases le_or_gt ‖Tinv‖ 1 with hTinv1 | hTinv1
    · rw [max_eq_right hTinv1] at hu_inv_norm
      calc ‖(u.inv : H →L[ℂ] H)‖ * ∏ i : Fin m, (T.singularValue i : ℝ)
          ≤ 1 * ∏ i : Fin m, (T.singularValue i : ℝ) :=
            mul_le_mul_of_nonneg_right hu_inv_norm
              (Finset.prod_nonneg fun _ _ ↦ (T.singularValue _).coe_nonneg)
        _ = ∏ i : Fin m, (T.singularValue i : ℝ) := one_mul _
        _ ≤ ∏ i : Fin m, (1 + (F.singularValue i : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ (T.singularValue _).coe_nonneg)
              fun i _ ↦ singularValue_one_add_comp_le i
    · rw [max_eq_left hTinv1.le] at hu_inv_norm
      let fT : Fin m → ℝ := fun i ↦ (T.singularValue i : ℝ)
      let fF : Fin m → ℝ := fun i ↦ 1 + (F.singularValue i : ℝ)
      have hprod_split : (∏ i : Fin m, fT i) =
          (∏ i ∈ Finset.univ.erase i_last, fT i) * fT i_last :=
        (Finset.mul_prod_erase Finset.univ fT (Finset.mem_univ i_last)).symm.trans (mul_comm _ _)
      have hprod_bound : (∏ i ∈ Finset.univ.erase i_last, fT i) ≤ ∏ i : Fin m, fF i := by
        calc ∏ i ∈ Finset.univ.erase i_last, fT i
            ≤ ∏ i ∈ Finset.univ.erase i_last, fF i :=
              Finset.prod_le_prod₀ (fun _ _ ↦ (T.singularValue _).coe_nonneg)
                fun i _ ↦ singularValue_one_add_comp_le i
          _ ≤ (∏ i ∈ Finset.univ.erase i_last, fF i) * fF i_last :=
              le_mul_of_one_le_right
                (Finset.prod_nonneg fun i _ ↦
                  add_nonneg zero_le_one (F.singularValue i).coe_nonneg)
                (by dsimp [fF]; linarith [(F.singularValue i_last).coe_nonneg])
          _ = ∏ i : Fin m, fF i := by
              rw [mul_comm]; exact Finset.mul_prod_erase Finset.univ fF (Finset.mem_univ i_last)
      calc ‖(u.inv : H →L[ℂ] H)‖ * ∏ i : Fin m, fT i
          ≤ (T.singularValue (m - 1) : ℝ)⁻¹ * ∏ i : Fin m, fT i :=
            mul_le_mul_of_nonneg_right (hu_inv_norm.trans hTinv_le)
              (Finset.prod_nonneg fun _ _ ↦ (T.singularValue _).coe_nonneg)
        _ = ∏ i ∈ Finset.univ.erase i_last, fT i := by
            rw [hprod_split, mul_comm _ (fT i_last), ← mul_assoc]
            change ((T.singularValue (m - 1) : ℝ)⁻¹ * (T.singularValue (m - 1) : ℝ)) * _ = _
            rw [inv_mul_cancel₀ hσ_pos.ne', one_mul]
        _ ≤ ∏ i : Fin m, fF i := hprod_bound

/-- **Carleman's resolvent inequality.** For every trace-class operator `A : H →L[ℂ] H` and every
unit `u : (H →L[ℂ] H)ˣ` with `(u : H →L[ℂ] H) = 1 + A`,
`‖(u.inv : H →L[ℂ] H)‖ * ‖A.hilbertFredholmDet‖` is bounded by
`Real.exp (∑' n, Real.log (1 + A.singularValue n))`. -/
theorem norm_inv_mul_fredholmDet_le_exp_tsum_log {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞)
    {u : (H →L[ℂ] H)ˣ} (hu : (u : H →L[ℂ] H) = 1 + A) :
    ‖(u.inv : H →L[ℂ] H)‖ * ‖A.hilbertFredholmDet‖ ≤
      Real.exp (∑' n : ℕ, Real.log (1 + (A.singularValue n : ℝ))) := by
  rcases subsingleton_or_nontrivial H with _ | _
  · have hinv0 : (u.inv : H →L[ℂ] H) = 0 := Subsingleton.elim _ _
    rw [hinv0, norm_zero, zero_mul]
    exact (Real.exp_pos _).le
  · obtain ⟨F, hF_fd, hF_lim⟩ := exists_finiteRank_tendsto_nuclearENorm hA
    have hF_lt (n : ℕ) := nuclearENorm_lt_top_of_fd (hF_fd n)
    have hnorm_lim : Tendsto (fun n ↦ ‖(1 + F n) - (u : H →L[ℂ] H)‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hF_lim
      rw [hu, add_sub_add_left_eq_sub]
      exact norm_le_nuclearENorm_toReal (nuclearENorm_sub_lt_top_hilb (hF_lt n) hA)
    have hu_inv_pos : 0 < ‖(u.inv : H →L[ℂ] H)‖ := Units.norm_pos (u⁻¹)
    have hev : ∀ᶠ n in atTop, ‖(1 + F n) - (u : H →L[ℂ] H)‖ < ‖(u.inv : H →L[ℂ] H)‖⁻¹ :=
      hnorm_lim.eventually (gt_mem_nhds (inv_pos.2 hu_inv_pos))
    have hinv_cont : Tendsto (fun n ↦ Ring.inverse (1 + F n)) atTop (𝓝 (u.inv : H →L[ℂ] H)) := by
      have h1F_lim : Tendsto (fun n ↦ 1 + F n) atTop (𝓝 (u : H →L[ℂ] H)) :=
        tendsto_iff_norm_sub_tendsto_zero.2 hnorm_lim
      have hring := (NormedRing.inverse_continuousAt u).tendsto.comp h1F_lim
      rw [Function.comp_def, Ring.inverse_unit] at hring
      exact hring
    have hdet_lim :=
      tendsto_fredholmDet_of_tendsto_nuclearENorm hA (Eventually.of_forall hF_lt) hF_lim
    have hexp_lim : Tendsto
        (fun n ↦ Real.exp (∑' k : ℕ, Real.log (1 + ((F n).singularValue k : ℝ)))) atTop
        (𝓝 (Real.exp (∑' k : ℕ, Real.log (1 + (A.singularValue k : ℝ))))) :=
      Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_tsum_log_one_add_singularValue_of_tendsto_nuclearENorm hA
          (Eventually.of_forall hF_lt) hF_lim)
    refine le_of_tendsto_of_tendsto (hinv_cont.norm.mul hdet_lim.norm) hexp_lim ?_
    filter_upwards [hev] with n hn
    let u_n : (H →L[ℂ] H)ˣ := u.ofNearby (1 + F n) hn
    have hu_n : (u_n : H →L[ℂ] H) = 1 + F n := Units.val_ofNearby u (1 + F n) hn
    have hinv_eq : Ring.inverse (1 + F n) = (u_n.inv : H →L[ℂ] H) := by
      rw [← hu_n, Ring.inverse_unit]; rfl
    rw [hinv_eq]
    exact norm_inv_mul_fredholmDet_le_exp_tsum_log_of_fd (hF_fd n) hu_n

end CarlemanResolvent

/-! ### Entirety and growth bound of `z ↦ ((-z) • A).hilbertFredholmDet` -/

section EntireFredholmDet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma differentiable_fredholmDet_smul_of_fd {F : H →L[ℂ] H}
    (hF : FiniteDimensional ℂ (LinearMap.range F.toLinearMap)) :
    Differentiable ℂ (fun z : ℂ ↦ (z • F).hilbertFredholmDet) := by
  classical
  let W := LinearMap.range F.toLinearMap
  have : FiniteDimensional ℂ W := hF
  let b := Module.finBasis ℂ W
  let T₁ : W →ₗ[ℂ] W := F.toLinearMap.restrict (p := W) fun x _ ↦ ⟨x, rfl⟩
  let M : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ :=
    LinearMap.toMatrix b b T₁
  have heq (z : ℂ) : (z • F).hilbertFredholmDet = ((1 : Matrix _ _ ℂ) + z • M).det := by
    have hzW : LinearMap.range (z • F).toLinearMap ≤ W := by
      rintro _ ⟨x, rfl⟩; exact W.smul_mem z ⟨x, rfl⟩
    have hres : ((1 + z • F).toLinearMap.restrict (p := W) fun x hx ↦ by
        simpa using W.add_mem hx (hzW ⟨x, rfl⟩)) = 1 + z • T₁ := by
      ext ⟨x, hx⟩; rfl
    rw [fredholmDet_eq_det_restrict hzW, hres, ← LinearMap.det_toMatrix b, map_add, map_smul,
      LinearMap.toMatrix_one]
  have hdet (z : ℂ) : ((1 : Matrix _ _ ℂ) + z • M).det =
      ∑ σ : Equiv.Perm (Fin (Module.finrank ℂ W)), (Equiv.Perm.sign σ : ℂ) *
        ∏ i : Fin (Module.finrank ℂ W), ((1 : Matrix _ _ ℂ) (σ i) i + z * M (σ i) i) := by
    rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]; rfl
  rw [funext fun z ↦ (heq z).trans (hdet z)]
  exact Differentiable.fun_sum fun _ _ ↦ Differentiable.const_mul
    (Differentiable.fun_finsetProd fun _ _ ↦
      (differentiable_const _).add (differentiable_id.mul_const _)) _

/-- **Entirety of `z ↦ (z • A).hilbertFredholmDet`.** For every trace-class operator
`A : H →L[ℂ] H`, the function `z ↦ (z • A).hilbertFredholmDet` is entire on `ℂ`. -/
theorem differentiable_fredholmDet_smul {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) :
    Differentiable ℂ (fun z : ℂ ↦ (z • A).hilbertFredholmDet) := by
  rw [← differentiableOn_univ]
  obtain ⟨F, hF_fd, hF_lim⟩ := exists_finiteRank_tendsto_nuclearENorm hA
  have hF_lt (n : ℕ) := nuclearENorm_lt_top_of_fd (hF_fd n)
  have hFn_bdd : ∀ᶠ n in atTop, (F n).nuclearENorm.toReal ≤ A.nuclearENorm.toReal + 1 := by
    filter_upwards [(tendsto_nuclearENorm_toReal_of_tendsto hA (Eventually.of_forall hF_lt)
      hF_lim).eventually (gt_mem_nhds (lt_add_one A.nuclearENorm.toReal))] with n hn
    exact hn.le
  have hloc : TendstoLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ (z • F n).hilbertFredholmDet)
      (fun z : ℂ ↦ (z • A).hilbertFredholmDet) atTop Set.univ := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε z₀ _
    refine ⟨Metric.ball z₀ 1, nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ one_pos), ?_⟩
    let R : ℝ := ‖z₀‖ + 1
    let C : ℝ := R * Real.exp (R * (A.nuclearENorm.toReal + 1) + 1) + 1
    have hC_pos : 0 < C := by positivity
    filter_upwards [hFn_bdd, hF_lim.eventually (gt_mem_nhds (div_pos hε hC_pos))] with n hFn hn z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hz_norm : ‖z‖ ≤ R := by
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ R := by dsimp [R]; linarith
    have hzF : (z • F n).nuclearENorm < ∞ := by
      rw [nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top (hF_lt n)
    have hzA : (z • A).nuclearENorm < ∞ := by
      rw [nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hA
    have hdiff_to :
        (z • A - z • F n).nuclearENorm.toReal = ‖z‖ * (F n - A).nuclearENorm.toReal := by
      rw [← smul_sub, ← neg_sub (F n) A, smul_neg, nuclearENorm_neg, nuclearENorm_smul,
        ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
    have hzFn_to : (z • F n).nuclearENorm.toReal ≤ R * (A.nuclearENorm.toReal + 1) := by
      rw [nuclearENorm_smul, ENNReal.toReal_mul, ← ofReal_norm,
        ENNReal.toReal_ofReal (norm_nonneg _)]
      exact mul_le_mul hz_norm hFn ENNReal.toReal_nonneg (by positivity)
    have hzA_to : (z • A).nuclearENorm.toReal ≤ R * (A.nuclearENorm.toReal + 1) := by
      rw [nuclearENorm_smul, ENNReal.toReal_mul, ← ofReal_norm,
        ENNReal.toReal_ofReal (norm_nonneg _)]
      exact mul_le_mul hz_norm (by linarith) ENNReal.toReal_nonneg (by positivity)
    rw [dist_eq_norm]
    calc ‖(z • A).hilbertFredholmDet - (z • F n).hilbertFredholmDet‖
        ≤ (z • A - z • F n).nuclearENorm.toReal *
            Real.exp (max (z • A).nuclearENorm.toReal (z • F n).nuclearENorm.toReal + 1) :=
          norm_fredholmDet_sub_le hzA hzF
      _ ≤ (R * (F n - A).nuclearENorm.toReal) *
            Real.exp (R * (A.nuclearENorm.toReal + 1) + 1) := by
          rw [hdiff_to]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hz_norm ENNReal.toReal_nonneg)
            (Real.exp_le_exp.2 (by linarith [max_le hzA_to hzFn_to]))
            (Real.exp_nonneg _) (by positivity)
      _ = (F n - A).nuclearENorm.toReal * (R * Real.exp (R * (A.nuclearENorm.toReal + 1) + 1)) := by
          ring
      _ ≤ (F n - A).nuclearENorm.toReal * C :=
          mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) ENNReal.toReal_nonneg
      _ < (ε / C) * C := mul_lt_mul_of_pos_right hn hC_pos
      _ = ε := div_mul_cancel₀ ε hC_pos.ne'
  exact hloc.differentiableOn
    (Eventually.of_forall fun n ↦
      (differentiable_fredholmDet_smul_of_fd (hF_fd n)).differentiableOn)
    isOpen_univ

/-- **Entirety of `z ↦ ((-z) • A).hilbertFredholmDet`.** For every trace-class operator
`A : H →L[ℂ] H`, the function `z ↦ ((-z) • A).hilbertFredholmDet` is entire on `ℂ`. -/
theorem differentiable_fredholmDet_neg_smul {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) :
    Differentiable ℂ (fun z : ℂ ↦ ((-z) • A).hilbertFredholmDet) :=
  (differentiable_fredholmDet_smul hA).comp differentiable_neg

/-- Value of `z ↦ ((-z) • A).hilbertFredholmDet` at `z = 0`. -/
theorem fredholmDet_neg_smul_zero (A : H →L[ℂ] H) : ((-(0 : ℂ)) • A).hilbertFredholmDet = 1 := by
  rw [neg_zero, zero_smul, hilbertFredholmDet_zero]

/-- **Logarithmic singular-value growth bound for `z ↦ (z • A).hilbertFredholmDet`.** For every
trace-class operator `A : H →L[ℂ] H` and `z : ℂ`, `‖(z • A).hilbertFredholmDet‖` is bounded by
`Real.exp (∑' n : ℕ, Real.log (1 + ‖z‖ * (A.singularValue n : ℝ)))`. -/
theorem norm_fredholmDet_smul_le_exp_tsum_log {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞)
    (z : ℂ) :
    ‖(z • A).hilbertFredholmDet‖ ≤
      Real.exp (∑' n : ℕ, Real.log (1 + ‖z‖ * (A.singularValue n : ℝ))) := by
  have hzA : (z • A).nuclearENorm < ∞ := by
    rw [nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hA
  refine (norm_fredholmDet_le_exp_tsum_log hzA).trans_eq ?_
  congr 1; refine tsum_congr fun n ↦ ?_
  rw [singularValue_smul, NNReal.coe_mul, coe_nnNorm]

/-- **Logarithmic singular-value growth bound for `z ↦ ((-z) • A).hilbertFredholmDet`.** For every
trace-class operator `A : H →L[ℂ] H` and `z : ℂ`, `‖((-z) • A).hilbertFredholmDet‖` is bounded by
`Real.exp (∑' n : ℕ, Real.log (1 + ‖z‖ * (A.singularValue n : ℝ)))`. -/
theorem norm_fredholmDet_neg_smul_le_exp_tsum_log {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞)
    (z : ℂ) :
    ‖((-z) • A).hilbertFredholmDet‖ ≤
      Real.exp (∑' n : ℕ, Real.log (1 + ‖z‖ * (A.singularValue n : ℝ))) := by
  simpa only [norm_neg] using norm_fredholmDet_smul_le_exp_tsum_log hA (-z)

/-- **Jacobi derivative for `z ↦ ((-z) • A).hilbertFredholmDet` at invertible points.** If `A` is
trace-class and `u : (H →L[ℂ] H)ˣ` satisfies `↑u = 1 + (-z₀) • A`, then
`z ↦ ((-z) • A).hilbertFredholmDet` has derivative
`-(((-z₀) • A).hilbertFredholmDet * tr(u.inv ∘L A))` at `z₀`. -/
theorem hasDerivAt_fredholmDet_neg_smul_of_isUnit {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞)
    {z₀ : ℂ} {u : (H →L[ℂ] H)ˣ} (hu : (u : H →L[ℂ] H) = 1 + (-z₀) • A) :
    HasDerivAt (fun z : ℂ ↦ ((-z) • A).hilbertFredholmDet)
      (-(((-z₀) • A).hilbertFredholmDet * (u.inv ∘L A).operatorTrace)) z₀ := by
  have hd := hasDerivAt_fredholmDet_of_tendsto_nuclearENorm (A := fun z : ℂ ↦ (-z) • A)
    (A' := -A) (z₀ := z₀)
    (by rw [nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hA)
    (by rwa [nuclearENorm_neg])
    (Eventually.of_forall fun w ↦ by
      rw [nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hA)
    (tendsto_const_nhds.congr' <| eventually_nhdsWithin_iff.2 <| Eventually.of_forall
      fun w hw ↦ by
        have hq : w⁻¹ • ((-(z₀ + w)) • A - (-z₀) • A) - -A = 0 := by
          ext x
          have h1 : (-(z₀ + w)) • A x - (-z₀) • A x = (-w) • A x := by
            rw [← sub_smul]; congr 1; ring
          simp only [sub_apply, smul_apply, neg_apply, zero_apply]
          rw [h1, smul_smul, mul_neg, inv_mul_cancel₀ hw, neg_one_smul, sub_self]
        dsimp only; rw [hq, nuclearENorm_zero, ENNReal.toReal_zero])
    hu
  have htr : (u.inv ∘L (-A)).operatorTrace = -(u.inv ∘L A).operatorTrace := by
    rw [ContinuousLinearMap.comp_neg, operatorTrace_def, operatorTrace_def, ← tsum_neg]
    exact tsum_congr fun i ↦ by simp
  simpa [htr] using hd

end EntireFredholmDet

/-! ### Reciprocal singular-value counting function and integral bound -/

section RecipSingularCountBasic

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The **reciprocal singular-value counting function** of `T : E →L[𝕜] F`, defined by
`T.recipSingularCount t = (T.singularValueCount t⁻¹).toNat` for `0 < t`, and totalized to `0`
for `t ≤ 0`. For compact operators, this counts the indices `n : ℕ` with `t⁻¹ < aₙ(T)`. -/
noncomputable def recipSingularCount (T : E →L[𝕜] F) (t : ℝ) : ℕ :=
  if 0 < t then (T.singularValueCount t⁻¹).toNat else 0

/-- Definitional unfolding of `ContinuousLinearMap.recipSingularCount`. -/
theorem recipSingularCount_def (T : E →L[𝕜] F) (t : ℝ) :
    T.recipSingularCount t = if 0 < t then (T.singularValueCount t⁻¹).toNat else 0 := (rfl)

/-- For `t ≤ 0`, `T.recipSingularCount t` takes the totalized value `0`. -/
@[simp]
theorem recipSingularCount_of_nonpos (T : E →L[𝕜] F) {t : ℝ} (ht : t ≤ 0) :
    T.recipSingularCount t = 0 := by
  rw [recipSingularCount_def, ite_eq_right (not_lt.2 ht)]

/-- Evaluation of `T.recipSingularCount` at positive `t : ℝ`. -/
theorem recipSingularCount_of_pos (T : E →L[𝕜] F) {t : ℝ} (ht : 0 < t) :
    T.recipSingularCount t = (T.singularValueCount t⁻¹).toNat := by
  rw [recipSingularCount_def, ite_eq_left ht]

/-- The reciprocal singular-value counting function of the zero operator vanishes identically. -/
@[simp]
theorem recipSingularCount_zero (t : ℝ) : (0 : E →L[𝕜] F).recipSingularCount t = 0 := by
  by_cases ht : 0 < t
  · rw [recipSingularCount_of_pos _ ht,
      singularValueCount_zero_of_nonneg (inv_nonneg.2 ht.le), ENat.toNat_zero]
  · exact recipSingularCount_of_nonpos _ (not_lt.1 ht)

/-- For `t ≤ ‖T‖⁻¹`, `T.recipSingularCount t = 0` (including when `T = 0`, where `‖T‖⁻¹ = 0`). -/
theorem recipSingularCount_eq_zero_of_le_inv_norm (T : E →L[𝕜] F) {t : ℝ} (ht : t ≤ ‖T‖⁻¹) :
    T.recipSingularCount t = 0 := by
  rcases le_or_gt t 0 with ht0 | ht0
  · exact T.recipSingularCount_of_nonpos ht0
  · have hnorm_pos : 0 < ‖T‖ := by
      by_contra hle
      have h0 : ‖T‖ = 0 := le_antisymm (not_lt.1 hle) (norm_nonneg T)
      rw [h0, inv_zero] at ht; linarith
    have hle : ‖T‖ ≤ t⁻¹ := (le_inv_comm₀ ht0 hnorm_pos).1 ht
    rw [T.recipSingularCount_of_pos ht0, T.singularValueCount_eq_zero_of_norm_le hle,
      ENat.toNat_zero]

/-- Finiteness of `T.singularValueCount t⁻¹` at every `0 < t` when `T.singularValue → 0`. -/
theorem singularValueCount_inv_ne_top_of_tendsto_singularValue {T : E →L[𝕜] F}
    (hT : Tendsto T.singularValue atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    T.singularValueCount t⁻¹ ≠ ⊤ := by
  have hreal : Tendsto (fun n : ℕ ↦ (T.singularValue n : ℝ)) atTop (𝓝 0) :=
    NNReal.tendsto_coe.2 hT
  obtain ⟨k, hk⟩ := (hreal.eventually (gt_mem_nhds (inv_pos.2 ht))).exists
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top k) (T.singularValueCount_le_iff.2 hk.le)

/-- Casting `T.recipSingularCount t` to `ℕ∞` recovers `T.singularValueCount t⁻¹` when
`0 < t` and `T.singularValue → 0`. -/
theorem coe_recipSingularCount_eq_singularValueCount {T : E →L[𝕜] F}
    (hT : Tendsto T.singularValue atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    (T.recipSingularCount t : ℕ∞) = T.singularValueCount t⁻¹ := by
  rw [T.recipSingularCount_of_pos ht]
  exact ENat.natCast_toNat (singularValueCount_inv_ne_top_of_tendsto_singularValue hT ht)

/-- Characterization `k < T.recipSingularCount t ↔ t⁻¹ < (T.singularValue k : ℝ)` for `0 < t`
when `T.singularValue → 0`. -/
theorem lt_recipSingularCount_iff {T : E →L[𝕜] F}
    (hT : Tendsto T.singularValue atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) {k : ℕ} :
    k < T.recipSingularCount t ↔ t⁻¹ < (T.singularValue k : ℝ) := by
  rw [← Nat.cast_lt (α := ℕ∞), coe_recipSingularCount_eq_singularValueCount hT ht,
    lt_singularValueCount_iff]

/-- Characterization `T.recipSingularCount t ≤ k ↔ (T.singularValue k : ℝ) ≤ t⁻¹` for `0 < t`
when `T.singularValue → 0`. -/
theorem recipSingularCount_le_iff {T : E →L[𝕜] F}
    (hT : Tendsto T.singularValue atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) {k : ℕ} :
    T.recipSingularCount t ≤ k ↔ (T.singularValue k : ℝ) ≤ t⁻¹ := by
  rw [← not_lt, lt_recipSingularCount_iff hT ht, not_lt]

/-- Monotonicity of `T.recipSingularCount` on `ℝ` whenever `T.singularValue → 0`. -/
theorem recipSingularCount_mono {T : E →L[𝕜] F}
    (hT : Tendsto T.singularValue atTop (𝓝 0)) : Monotone T.recipSingularCount := by
  intro t₁ t₂ hle
  rcases le_or_gt t₁ 0 with ht₁ | ht₁
  · rw [T.recipSingularCount_of_nonpos ht₁]; exact Nat.zero_le _
  · have ht₂ : 0 < t₂ := ht₁.trans_le hle
    rw [← Nat.cast_le (α := ℕ∞), coe_recipSingularCount_eq_singularValueCount hT ht₁,
      coe_recipSingularCount_eq_singularValueCount hT ht₂]
    exact T.singularValueCount_antitone ((inv_le_inv₀ ht₂ ht₁).2 hle)

end RecipSingularCountBasic

section RecipSingularCountCompact

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- For a compact operator `T : E →L[𝕜] F` into an inner product space, `T.singularValueCount t⁻¹`
is finite at every `0 < t`. -/
theorem singularValueCount_inv_ne_top_of_isCompactOperator {T : E →L[𝕜] F}
    (hT : IsCompactOperator T) {t : ℝ} (ht : 0 < t) :
    T.singularValueCount t⁻¹ ≠ ⊤ :=
  singularValueCount_inv_ne_top_of_tendsto_singularValue hT.tendsto_singularValue ht

/-- For a compact operator `T : E →L[𝕜] F` into an inner product space and `0 < t`,
`(T.recipSingularCount t : ℕ∞) = T.singularValueCount t⁻¹`. -/
theorem coe_recipSingularCount_eq_singularValueCount_of_isCompactOperator {T : E →L[𝕜] F}
    (hT : IsCompactOperator T) {t : ℝ} (ht : 0 < t) :
    (T.recipSingularCount t : ℕ∞) = T.singularValueCount t⁻¹ :=
  coe_recipSingularCount_eq_singularValueCount hT.tendsto_singularValue ht

end RecipSingularCountCompact

section RecipSingularCountIntegral

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma tendsto_singularValue_of_nuclearENorm_lt_top {A : E →L[𝕜] F}
    (hA : A.nuclearENorm < ∞) : Tendsto A.singularValue atTop (𝓝 0) :=
  NNReal.tendsto_atTop_zero_of_summable ((A.nuclearENorm_ne_top_iff_summable).1 hA.ne)

private noncomputable def recipInterval (A : E →L[𝕜] F) (n : ℕ) : Set ℝ :=
  if 0 < (A.singularValue n : ℝ) then Set.Ioi (A.singularValue n : ℝ)⁻¹ else ∅

private lemma measurableSet_recipInterval (A : E →L[𝕜] F) (n : ℕ) :
    MeasurableSet (recipInterval A n) := by
  dsimp only [recipInterval]; split_ifs <;> [exact measurableSet_Ioi; exact MeasurableSet.empty]

private lemma mem_recipInterval_iff {A : E →L[𝕜] F} {n : ℕ} {t : ℝ} (ht : 0 < t) :
    t ∈ recipInterval A n ↔ t⁻¹ < (A.singularValue n : ℝ) := by
  dsimp only [recipInterval]
  split_ifs with hs
  · exact Set.mem_Ioi.trans (inv_lt_comm₀ hs ht)
  · have hs0 : (A.singularValue n : ℝ) = 0 :=
      le_antisymm (not_lt.1 hs) (A.singularValue n).coe_nonneg
    simp [hs0, not_lt.2 (inv_pos.2 ht).le]

private lemma tsum_indicator_recipInterval_eq {A : E →L[𝕜] F} (hA : A.nuclearENorm < ∞)
    {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, (recipInterval A n).indicator (fun _ ↦ (1 : ℝ≥0∞)) t) =
      (A.recipSingularCount t : ℝ≥0∞) := by
  have hnull := tendsto_singularValue_of_nuclearENorm_lt_top hA
  have hterm (n : ℕ) : (recipInterval A n).indicator (fun _ ↦ (1 : ℝ≥0∞)) t =
      if n < A.recipSingularCount t then (1 : ℝ≥0∞) else 0 := by
    by_cases hn : n < A.recipSingularCount t
    · rw [Set.indicator_of_mem ((mem_recipInterval_iff ht).2
        ((lt_recipSingularCount_iff hnull ht).1 hn)), ite_eq_left hn]
    · rw [Set.indicator_of_notMem (fun hmem ↦ hn
        ((lt_recipSingularCount_iff hnull ht).2 ((mem_recipInterval_iff ht).1 hmem))),
        ite_eq_right hn]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range (A.recipSingularCount t)) (fun n hn ↦ by
    have : ¬ n < A.recipSingularCount t := by simpa using hn
    simp [this])]
  simp [Finset.sum_congr rfl fun n hn ↦ ite_eq_left (Finset.mem_range.1 hn)]

private lemma lintegral_Ioc_recipCount_div {A : E →L[𝕜] F} (hA : A.nuclearENorm < ∞)
    {r : ℝ} (hr : 0 < r) :
    (∫⁻ t in Set.Ioc 0 r, ENNReal.ofReal ((A.recipSingularCount t : ℝ) / t)) =
      ∑' n : ℕ, ENNReal.ofReal (if 1 < r * (A.singularValue n : ℝ) then
        Real.log (r * (A.singularValue n : ℝ)) else 0) := by
  have hf_eq : Set.EqOn
      (fun t ↦ ENNReal.ofReal ((A.recipSingularCount t : ℝ) / t))
      (fun t ↦ ∑' n : ℕ, (recipInterval A n).indicator (fun x ↦ ENNReal.ofReal x⁻¹) t)
      (Set.Ioc 0 r) := fun t ht ↦ by
    have hsum : (∑' n : ℕ, (recipInterval A n).indicator (fun x ↦ ENNReal.ofReal x⁻¹) t) =
        (∑' n : ℕ, (recipInterval A n).indicator (fun _ ↦ (1 : ℝ≥0∞)) t) * ENNReal.ofReal t⁻¹ := by
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun n ↦ ?_
      by_cases hmem : t ∈ recipInterval A n <;> simp [hmem]
    dsimp only
    rw [hsum, tsum_indicator_recipInterval_eq hA ht.1, div_eq_mul_inv,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [setLIntegral_congr_fun measurableSet_Ioc hf_eq]
  have htsum := lintegral_tsum (μ := volume.restrict (Set.Ioc 0 r))
    (f := fun n t ↦ (recipInterval A n).indicator (fun x ↦ ENNReal.ofReal x⁻¹) t)
    fun n ↦ ((ENNReal.measurable_ofReal.comp measurable_inv).indicator
      (measurableSet_recipInterval A n)).aemeasurable
  rw [htsum]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_indicator (measurableSet_recipInterval A n),
    Measure.restrict_restrict (measurableSet_recipInterval A n)]
  dsimp only [recipInterval]
  by_cases hs : 0 < (A.singularValue n : ℝ)
  · rw [ite_eq_left hs]
    have hinter : Set.Ioi (A.singularValue n : ℝ)⁻¹ ∩ Set.Ioc 0 r =
        Set.Ioc (A.singularValue n : ℝ)⁻¹ r := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, (inv_pos.2 hs).trans h1, h2⟩⟩
    rw [hinter]
    by_cases hr_mul : 1 < r * (A.singularValue n : ℝ)
    · rw [ite_eq_left hr_mul]
      have ha : (A.singularValue n : ℝ)⁻¹ < r :=
        (inv_lt_iff_one_lt_mul₀ hs).2 (mul_comm r _ ▸ hr_mul)
      have hint_inv : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioc (A.singularValue n : ℝ)⁻¹ r) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).1
          (intervalIntegral.intervalIntegrable_inv (fun x hx ↦ by
            rw [Set.uIcc_of_le ha.le] at hx
            exact ((inv_pos.2 hs).trans_le hx.1).ne') continuousOn_id)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_inv
        (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ inv_nonneg.2
          ((inv_pos.2 hs).trans hx.1).le),
        ← intervalIntegral.integral_of_le ha.le, integral_inv_of_pos (inv_pos.2 hs) hr,
        div_inv_eq_mul]
    · rw [ite_eq_right hr_mul]
      have hle : r ≤ (A.singularValue n : ℝ)⁻¹ := by
        rw [← one_div, le_div_iff₀ hs]; linarith [not_lt.1 hr_mul]
      rw [Set.Ioc_eq_empty (not_lt.2 hle), Measure.restrict_empty, lintegral_zero_measure,
        ENNReal.ofReal_zero]
  · have hs0 : (A.singularValue n : ℝ) = 0 :=
      le_antisymm (not_lt.1 hs) (A.singularValue n).coe_nonneg
    have hnot : ¬ 1 < r * (A.singularValue n : ℝ) := by simp [hs0]
    rw [ite_eq_right hs, ite_eq_right hnot, Set.empty_inter, Measure.restrict_empty,
      lintegral_zero_measure, ENNReal.ofReal_zero]

private lemma lintegral_Ioi_recipCount_div_sq {A : E →L[𝕜] F} (hA : A.nuclearENorm < ∞)
    {r : ℝ} (hr : 0 < r) :
    (∫⁻ t in Set.Ioi r, ENNReal.ofReal ((A.recipSingularCount t : ℝ) / t ^ 2)) =
      ∑' n : ℕ, ENNReal.ofReal (min r⁻¹ (A.singularValue n : ℝ)) := by
  have hf_eq : Set.EqOn
      (fun t ↦ ENNReal.ofReal ((A.recipSingularCount t : ℝ) / t ^ 2))
      (fun t ↦ ∑' n : ℕ, (recipInterval A n).indicator (fun x ↦ ENNReal.ofReal (x ^ 2)⁻¹) t)
      (Set.Ioi r) := fun t ht ↦ by
    have hsum : (∑' n : ℕ, (recipInterval A n).indicator (fun x ↦ ENNReal.ofReal (x ^ 2)⁻¹) t) =
        (∑' n : ℕ, (recipInterval A n).indicator (fun _ ↦ (1 : ℝ≥0∞)) t) *
          ENNReal.ofReal (t ^ 2)⁻¹ := by
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun n ↦ ?_
      by_cases hmem : t ∈ recipInterval A n <;> simp [hmem]
    dsimp only
    rw [hsum, tsum_indicator_recipInterval_eq hA (hr.trans ht), div_eq_mul_inv,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [setLIntegral_congr_fun measurableSet_Ioi hf_eq]
  have htsum := lintegral_tsum (μ := volume.restrict (Set.Ioi r))
    (f := fun n t ↦ (recipInterval A n).indicator (fun x ↦ ENNReal.ofReal (x ^ 2)⁻¹) t)
    fun n ↦ ((ENNReal.measurable_ofReal.comp
      (measurable_id.pow_const 2).inv).indicator (measurableSet_recipInterval A n)).aemeasurable
  rw [htsum]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_indicator (measurableSet_recipInterval A n),
    Measure.restrict_restrict (measurableSet_recipInterval A n)]
  dsimp only [recipInterval]
  by_cases hs : 0 < (A.singularValue n : ℝ)
  · rw [ite_eq_left hs]
    let c := max r (A.singularValue n : ℝ)⁻¹
    have hc_pos : 0 < c := lt_of_lt_of_le hr (le_max_left _ _)
    have hinter : Set.Ioi (A.singularValue n : ℝ)⁻¹ ∩ Set.Ioi r = Set.Ioi c := by
      ext t; simp [c, max_lt_iff, and_comm]
    rw [hinter]
    have heq_rpow : Set.EqOn (fun x : ℝ ↦ (x ^ 2)⁻¹) (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Set.Ioi c) :=
      fun x hx ↦ by
        change (x ^ 2)⁻¹ = x ^ (-(2 : ℝ))
        rw [Real.rpow_neg (hc_pos.trans hx).le, Real.rpow_two]
    have hint_sq : IntegrableOn (fun x : ℝ ↦ (x ^ 2)⁻¹) (Set.Ioi c) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hc_pos).congr_fun
        (fun x hx ↦ (heq_rpow hx).symm) measurableSet_Ioi
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sq
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ inv_nonneg.2 (sq_nonneg x)),
      setIntegral_congr_fun measurableSet_Ioi heq_rpow,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc_pos]
    have hc_val : -c ^ ((-2 : ℝ) + 1) / ((-2 : ℝ) + 1) = c⁻¹ := by
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; ring
    rw [hc_val]; congr 1; dsimp only [c]
    rcases le_total r (A.singularValue n : ℝ)⁻¹ with hle | hle
    · rw [max_eq_right hle, inv_inv, min_eq_right ((le_inv_comm₀ hs hr).2 hle)]
    · rw [max_eq_left hle, min_eq_left ((inv_le_comm₀ hr hs).2 hle)]
  · have hs0 : (A.singularValue n : ℝ) = 0 :=
      le_antisymm (not_lt.1 hs) (A.singularValue n).coe_nonneg
    rw [ite_eq_right hs, hs0, min_eq_right (inv_nonneg.2 hr.le), Set.empty_inter,
      Measure.restrict_empty, lintegral_zero_measure, ENNReal.ofReal_zero]

/-- **Integrability on `(0, r]` of `t ↦ A.recipSingularCount t / t`.** For any operator `A` with
finite nuclear gauge and any `0 < r`, `t ↦ (A.recipSingularCount t : ℝ) / t` is integrable on
`Set.Ioc 0 r`. -/
theorem integrableOn_recipSingularCount_div {A : E →L[𝕜] F} (hA : A.nuclearENorm < ∞)
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ (A.recipSingularCount t : ℝ) / t) (Set.Ioc 0 r) := by
  have hnull := tendsto_singularValue_of_nuclearENorm_lt_top hA
  have hmeas : Measurable (fun t : ℝ ↦ (A.recipSingularCount t : ℝ) / t) :=
    (Nat.mono_cast.comp (recipSingularCount_mono hnull)).measurable.div measurable_id
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ div_nonneg (Nat.cast_nonneg _) ht.1.le),
    lintegral_Ioc_recipCount_div hA hr]
  have hsum_term : Summable fun n : ℕ ↦
      (if 1 < r * (A.singularValue n : ℝ) then Real.log (r * (A.singularValue n : ℝ)) else 0) :=
    ((summable_singularValue_real hA).mul_left r).of_nonneg_of_le
      (fun n ↦ by split_ifs with h <;> [exact Real.log_nonneg h.le; exact le_rfl])
      (fun n ↦ by
        split_ifs with h
        · linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans h)]
        · exact mul_nonneg hr.le (A.singularValue n).coe_nonneg)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by
    split_ifs with h <;> [exact Real.log_nonneg h.le; exact le_rfl]) hsum_term]
  exact ENNReal.ofReal_lt_top

/-- **Integrability on `(r, ∞)` of `t ↦ A.recipSingularCount t / t ^ 2`.** For any operator `A`
with finite nuclear gauge and any `0 < r`, `t ↦ (A.recipSingularCount t : ℝ) / t ^ 2` is
integrable on `Set.Ioi r`. -/
theorem integrableOn_recipSingularCount_div_sq {A : E →L[𝕜] F} (hA : A.nuclearENorm < ∞)
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ (A.recipSingularCount t : ℝ) / t ^ 2) (Set.Ioi r) := by
  have hnull := tendsto_singularValue_of_nuclearENorm_lt_top hA
  have hmeas : Measurable (fun t : ℝ ↦ (A.recipSingularCount t : ℝ) / t ^ 2) :=
    (Nat.mono_cast.comp (recipSingularCount_mono hnull)).measurable.div (measurable_id.pow_const 2)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦
      div_nonneg (Nat.cast_nonneg _) (sq_nonneg t)), lintegral_Ioi_recipCount_div_sq hA hr]
  have hsum_term : Summable fun n : ℕ ↦ min r⁻¹ (A.singularValue n : ℝ) :=
    (summable_singularValue_real hA).of_nonneg_of_le
      (fun n ↦ le_min (inv_nonneg.2 hr.le) (A.singularValue n).coe_nonneg)
      (fun _ ↦ min_le_right _ _)
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ le_min (inv_nonneg.2 hr.le) (A.singularValue n).coe_nonneg) hsum_term]
  exact ENNReal.ofReal_lt_top

/-- **Carleman's counting-function integral bound for logarithmic singular-value sums.** For any
operator `A` with `A.nuclearENorm < ∞` and any `0 < r`, `∑' n, Real.log (1 + r * aₙ(A))` is
bounded by `(∫ t in Set.Ioc 0 r, (A.recipSingularCount t : ℝ) / t) +`
`r * (∫ t in Set.Ioi r, (A.recipSingularCount t : ℝ) / t ^ 2)`. -/
theorem tsum_log_one_add_mul_singularValue_le_integral {A : E →L[𝕜] F}
    (hA : A.nuclearENorm < ∞) {r : ℝ} (hr : 0 < r) :
    (∑' n : ℕ, Real.log (1 + r * (A.singularValue n : ℝ))) ≤
      (∫ t in Set.Ioc 0 r, (A.recipSingularCount t : ℝ) / t) +
        r * (∫ t in Set.Ioi r, (A.recipSingularCount t : ℝ) / t ^ 2) := by
  let f : ℕ → ℝ := fun n ↦
    if 1 < r * (A.singularValue n : ℝ) then Real.log (r * (A.singularValue n : ℝ)) else 0
  let g : ℕ → ℝ := fun n ↦ min r⁻¹ (A.singularValue n : ℝ)
  have hf_nn (n : ℕ) : 0 ≤ f n := by
    dsimp only [f]; split_ifs with h <;> [exact Real.log_nonneg h.le; exact le_rfl]
  have hg_nn (n : ℕ) : 0 ≤ g n := le_min (inv_nonneg.2 hr.le) (A.singularValue n).coe_nonneg
  have hf_sum : Summable f :=
    ((summable_singularValue_real hA).mul_left r).of_nonneg_of_le hf_nn fun n ↦ by
      dsimp only [f]; split_ifs with h
      · linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans h)]
      · exact mul_nonneg hr.le (A.singularValue n).coe_nonneg
  have hg_sum : Summable g :=
    (summable_singularValue_real hA).of_nonneg_of_le hg_nn fun _ ↦ min_le_right _ _
  have hint1_eq : (∫ t in Set.Ioc 0 r, (A.recipSingularCount t : ℝ) / t) = ∑' n : ℕ, f n := by
    have h1 := ofReal_integral_eq_lintegral_ofReal (integrableOn_recipSingularCount_div hA hr)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        div_nonneg (Nat.cast_nonneg _) ht.1.le)
    rw [lintegral_Ioc_recipCount_div hA hr, ← ENNReal.ofReal_tsum_of_nonneg hf_nn hf_sum] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg measurableSet_Ioc fun t ht ↦ div_nonneg (Nat.cast_nonneg _) ht.1.le)
      (tsum_nonneg hf_nn)).1 h1
  have hint2_eq : (∫ t in Set.Ioi r, (A.recipSingularCount t : ℝ) / t ^ 2) = ∑' n : ℕ, g n := by
    have h2 := ofReal_integral_eq_lintegral_ofReal (integrableOn_recipSingularCount_div_sq hA hr)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦
        div_nonneg (Nat.cast_nonneg _) (sq_nonneg t))
    rw [lintegral_Ioi_recipCount_div_sq hA hr, ← ENNReal.ofReal_tsum_of_nonneg hg_nn hg_sum] at h2
    exact (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg measurableSet_Ioi fun t _ ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg t))
      (tsum_nonneg hg_nn)).1 h2
  rw [hint1_eq, hint2_eq, ← tsum_mul_left, ← hf_sum.tsum_add (hg_sum.mul_left r)]
  refine (summable_log_one_add_mul_singularValue hA hr.le).tsum_le_tsum (fun n ↦ ?_)
    (hf_sum.add (hg_sum.mul_left r))
  dsimp only [f, g]
  by_cases hgt : 1 < r * (A.singularValue n : ℝ)
  · rw [ite_eq_left hgt]
    have hr_lt : r⁻¹ < (A.singularValue n : ℝ) :=
      (inv_lt_iff_one_lt_mul₀ hr).2 (mul_comm r _ ▸ hgt)
    rw [min_eq_left hr_lt.le, mul_inv_cancel₀ hr.ne']
    have hx_pos : 0 < r * (A.singularValue n : ℝ) := zero_lt_one.trans hgt
    have hsplit : 1 + r * (A.singularValue n : ℝ) =
        (r * (A.singularValue n : ℝ)) * (1 + (r * (A.singularValue n : ℝ))⁻¹) := by
      rw [mul_add, mul_one, mul_inv_cancel₀ hx_pos.ne', add_comm]
    rw [hsplit, Real.log_mul hx_pos.ne' (by positivity)]
    have hlog_inv : Real.log (1 + (r * (A.singularValue n : ℝ))⁻¹) ≤ 1 :=
      (log_one_add_le_self (by positivity)).trans (inv_le_one_iff₀.2 (Or.inr hgt.le))
    linarith
  · rw [ite_eq_right hgt]
    have hle : (A.singularValue n : ℝ) ≤ r⁻¹ := by
      rw [← one_div, le_div_iff₀ hr]; linarith [not_lt.1 hgt]
    rw [min_eq_right hle, zero_add]
    exact log_one_add_le_self (mul_nonneg hr.le (A.singularValue n).coe_nonneg)

end RecipSingularCountIntegral

section CarlemanIntegralComplex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Carleman's counting-function growth bound for `z ↦ ((-z) • A).hilbertFredholmDet`.** For a
trace-class operator `A : H →L[ℂ] H`, `0 < r`, and `‖z‖ ≤ r`,
`‖((-z) • A).hilbertFredholmDet‖` is bounded by `exp` of the two-interval `recipSingularCount`
integral bound at radius `r`. -/
theorem norm_fredholmDet_neg_smul_le_exp_integral {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞)
    {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : ‖z‖ ≤ r) :
    ‖((-z) • A).hilbertFredholmDet‖ ≤
      Real.exp ((∫ t in Set.Ioc 0 r, (A.recipSingularCount t : ℝ) / t) +
        r * (∫ t in Set.Ioi r, (A.recipSingularCount t : ℝ) / t ^ 2)) := by
  refine (norm_fredholmDet_neg_smul_le_exp_tsum_log hA z).trans (Real.exp_le_exp.2 ?_)
  have hmono :
      (∑' n : ℕ, Real.log (1 + ‖z‖ * (A.singularValue n : ℝ))) ≤
        ∑' n : ℕ, Real.log (1 + r * (A.singularValue n : ℝ)) :=
    (summable_log_one_add_mul_singularValue hA (norm_nonneg z)).tsum_le_tsum
      (fun n ↦ Real.log_le_log
        (by linarith [mul_nonneg (norm_nonneg z) (A.singularValue n).coe_nonneg])
        (by gcongr))
      (summable_log_one_add_mul_singularValue hA hr.le)
  exact hmono.trans (tsum_log_one_add_mul_singularValue_le_integral hA hr)

end CarlemanIntegralComplex

/-! ### Schatten power containment -/

section SchattenPower

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Schatten power scaling.** If `B : H →L[𝕜] H` lies in `MemSchatten p`, `1 ≤ k`, and
`(k : ℝ) ≤ p`, then `B ^ k` lies in `MemSchatten (p / k)`. -/
theorem pow_memSchatten_div_of_memSchatten {B : H →L[𝕜] H} {p : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkp : (k : ℝ) ≤ p) (hB : B.MemSchatten p) :
    (B ^ k).MemSchatten (p / k) := by
  induction k with
  | zero => exact absurd hk (by omega)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simpa using hB
    · have hk_le : (k : ℝ) ≤ p := (Nat.cast_le.2 (Nat.le_succ k)).trans hkp
      have hBk := ih hk_pos hk_le
      have hp1 : 1 ≤ p := (by exact_mod_cast hk_pos : (1 : ℝ) ≤ k).trans hk_le
      have hpk : 1 ≤ p / (k : ℝ) := (one_le_div (by positivity)).2 hk_le
      have hpk1 : 1 ≤ p / ((k + 1 : ℕ) : ℝ) := (one_le_div (by positivity)).2 hkp
      have hinv : 1 / (p / ((k + 1 : ℕ) : ℝ)) = 1 / (p / (k : ℝ)) + 1 / p := by
        have hp_ne : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
        push_cast; field_simp [hp_ne]
      have hcomp := TauCeti.OperatorIdealFamily.comp_mem_finiteSubmodule_schatten hpk hp1 hpk1 hinv
        ((memSchatten_iff_mem_finiteSubmodule_schatten hpk (B ^ k)).1 hBk)
        ((memSchatten_iff_mem_finiteSubmodule_schatten hp1 B).1 hB)
      have hpow : B ^ (k + 1) = (B ^ k) ∘L B := by rw [pow_succ, ContinuousLinearMap.mul_def]
      rw [hpow]
      exact (memSchatten_iff_mem_finiteSubmodule_schatten hpk1 ((B ^ k) ∘L B)).2 hcomp

/-- **Schatten power containment in the trace class.** If `B : H →L[𝕜] H` satisfies
`B.MemSchatten (m + 1 : ℝ)` (`m : ℕ`), then `(B ^ (m + 1)).nuclearENorm < ∞`. -/
theorem pow_mem_traceClass_of_memSchatten {B : H →L[𝕜] H} {m : ℕ}
    (hB : B.MemSchatten (m + 1 : ℝ)) : (B ^ (m + 1)).nuclearENorm < ∞ := by
  have hm_eq : ((m + 1 : ℕ) : ℝ) = (m + 1 : ℝ) := by push_cast; rfl
  have hpow := pow_memSchatten_div_of_memSchatten (k := m + 1) (Nat.succ_pos m) hm_eq.le hB
  rw [hm_eq, div_self (by positivity)] at hpow
  have hsum : Summable (B ^ (m + 1)).singularValue := by
    rw [← NNReal.summable_coe]; simpa only [Real.rpow_one] using hpow.summable
  rw [lt_top_iff_ne_top]
  exact ((B ^ (m + 1)).nuclearENorm_ne_top_iff_summable).2 hsum

end SchattenPower

/-! ### Infinite-dimensional `ℓ²(ℕ, ℂ)` non-vacuity and sharpness witnesses -/

section CarlemanWitnesses

private theorem invSqSucc_antitone : Antitone (fun n : ℕ ↦ (((n : ℝ≥0) + 1) ^ 2)⁻¹) :=
  fun _ _ hij ↦ inv_anti₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add_left (Nat.cast_le.2 hij) 1) 2)

private theorem harmonicSucc_antitone : Antitone (fun n : ℕ ↦ ((n : ℝ≥0) + 1)⁻¹) :=
  fun _ _ hij ↦ inv_anti₀ (by positivity) (add_le_add_left (Nat.cast_le.2 hij) 1)

private theorem infiniteRank_of_diagonal_nonzero (A : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ))
    {c : ℕ → ℂ} (hc : ∀ n, c n ≠ 0)
    (hA : ∀ n, A (lp.single 2 n (1 : ℂ)) = c n • lp.single 2 n (1 : ℂ)) :
    ¬ FiniteDimensional ℂ (LinearMap.range A.toLinearMap) := fun _ ↦ by
  let b : HilbertBasis ℕ ℂ ℓ^2(ℕ, ℂ) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  have hb (n : ℕ) : b n = lp.single 2 n (1 : ℂ) := (b.repr_symm_single n).symm
  have hmem (n : ℕ) : b n ∈ LinearMap.range A.toLinearMap :=
    ⟨(c n)⁻¹ • b n, by
      rw [coe_coe, map_smul, hb, hA, smul_smul, inv_mul_cancel₀ (hc n), one_smul]⟩
  have hli : LinearIndependent ℂ (fun n : ℕ ↦ (⟨b n, hmem n⟩ : LinearMap.range A.toLinearMap)) :=
    LinearIndependent.of_comp (LinearMap.range A.toLinearMap).subtype
      b.orthonormal.linearIndependent
  exact not_finite_iff_infinite.2 inferInstance hli.finite

/-- **Trace-class diagonal witness on `ℓ²(ℕ, ℂ)` verifying Carleman's inequality and integral
bound.** The diagonal operator `A eₙ = (n + 1)⁻² eₙ` has infinite rank, `A.nuclearENorm < ∞`,
`1 + A` invertible, `A.hilbertFredholmDet ≠ 0`, and verifies both Carleman's resolvent inequality
and Carleman's `recipSingularCount` integral bound at every radius `0 < r`. -/
theorem exists_traceClass_diagonal_carleman_witness :
    ∃ (A : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)) (u : (ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ))ˣ),
      (∀ n : ℕ, A (lp.single 2 n (1 : ℂ)) = ((n + 1 : ℂ) ^ 2)⁻¹ • lp.single 2 n (1 : ℂ)) ∧
      (∀ n : ℕ, (A.singularValue n : ℝ) = ((n + 1 : ℝ) ^ 2)⁻¹) ∧
      ¬ FiniteDimensional ℂ (LinearMap.range A.toLinearMap) ∧
      A.nuclearENorm < ∞ ∧
      (u : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)) = 1 + A ∧
      A.hilbertFredholmDet ≠ 0 ∧
      ‖(u.inv : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ))‖ * ‖A.hilbertFredholmDet‖ ≤
        Real.exp (∑' n : ℕ, Real.log (1 + (A.singularValue n : ℝ))) ∧
      (∀ r : ℝ, 0 < r →
        (∑' n : ℕ, Real.log (1 + r * (A.singularValue n : ℝ))) ≤
          (∫ t in Set.Ioc 0 r, (A.recipSingularCount t : ℝ) / t) +
            r * (∫ t in Set.Ioi r, (A.recipSingularCount t : ℝ) / t ^ 2)) := by
  let d := lp.ofAntitone ℂ invSqSucc_antitone
  let A : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := lp.diagonalCLM (p := 2) d
  let b : HilbertBasis ℕ ℂ ℓ^2(ℕ, ℂ) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  have hb (n : ℕ) : b n = lp.single 2 n (1 : ℂ) := (b.repr_symm_single n).symm
  have hd_eq (n : ℕ) : d n = ((n + 1 : ℂ) ^ 2)⁻¹ := by simp [d, lp.ofAntitone_apply]
  have hA_single (n : ℕ) :
      A (lp.single 2 n (1 : ℂ)) = ((n + 1 : ℂ) ^ 2)⁻¹ • lp.single 2 n (1 : ℂ) := by
    dsimp only [A]
    rw [lp.diagonalCLM_single, hd_eq, mul_one, ← lp.single_smul, smul_eq_mul, mul_one]
  have hA_diag (n : ℕ) : A (b n) = ((n + 1 : ℂ) ^ 2)⁻¹ • b n := by rw [hb, hA_single]
  have hsv (n : ℕ) : (A.singularValue n : ℝ) = ((n + 1 : ℝ) ^ 2)⁻¹ := by
    dsimp only [A]
    rw [lp.singularValue_diagonalCLM_ofAntitone invSqSucc_antitone n]
    push_cast; rfl
  have hc_sum : Summable fun n : ℕ ↦ ‖((n + 1 : ℂ) ^ 2)⁻¹‖ := by
    have hs : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ := by simp
    refine ((summable_nat_add_iff 1).2 hs).congr fun n ↦ ?_
    rw [norm_inv, norm_pow, show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl,
      Complex.norm_natCast]
  obtain ⟨hA_tc, _, hA_prod⟩ := fredholmDet_eq_tprod_of_hilbertBasis_diagonal b hc_sum hA_diag
  have hdet_ne : A.hilbertFredholmDet ≠ 0 := by
    rw [hA_prod]
    refine tprod_one_add_ne_zero_of_summable (fun n h0 ↦ ?_) hc_sum
    have hre := congrArg Complex.re h0
    have hpow_re : (((n + 1 : ℂ) ^ 2)⁻¹).re = ((n + 1 : ℝ) ^ 2)⁻¹ := by
      rw [show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.ofReal_re]
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re, hpow_re] at hre
    linarith [inv_pos.2 (sq_pos_of_pos (by positivity : (0 : ℝ) < n + 1))]
  obtain ⟨u, hu⟩ := (isUnit_one_add_iff_fredholmDet_ne_zero hA_tc).2 hdet_ne
  refine ⟨A, u, hA_single, hsv,
    infiniteRank_of_diagonal_nonzero A
      (fun n ↦ by have h : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n; positivity) hA_single,
    hA_tc, hu, hdet_ne, norm_inv_mul_fredholmDet_le_exp_tsum_log hA_tc hu,
    fun r hr ↦ tsum_log_one_add_mul_singularValue_le_integral hA_tc hr⟩

/-- **Non-trace-class totalization and Schatten-2 power witness on `ℓ²(ℕ, ℂ)`.** The harmonic
diagonal operator `D eₙ = (n + 1)⁻¹ eₙ` is not trace-class (`D.nuclearENorm = ∞`), so
`D.hilbertFredholmDet = 0` by totalization and `fun n ↦ Real.log (1 + (D.singularValue n : ℝ))`
fails to be summable even though `1 + D` is invertible; yet `D.MemSchatten (1 + 1 : ℝ)` and hence
`(D ^ 2).nuclearENorm < ∞`. -/
theorem exists_nonTraceClass_schattenTwo_carleman_totalization_witness :
    ∃ (D : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)) (u : (ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ))ˣ),
      (∀ n : ℕ, D (lp.single 2 n (1 : ℂ)) = (n + 1 : ℂ)⁻¹ • lp.single 2 n (1 : ℂ)) ∧
      D.nuclearENorm = ∞ ∧
      D.hilbertFredholmDet = 0 ∧
      ¬ Summable (fun n : ℕ ↦ Real.log (1 + (D.singularValue n : ℝ))) ∧
      (u : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)) = 1 + D ∧
      D.MemSchatten (1 + 1 : ℝ) ∧
      (D ^ 2).nuclearENorm < ∞ := by
  let d := lp.ofAntitone ℂ harmonicSucc_antitone
  let D : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := lp.diagonalCLM (p := 2) d
  have hd_eq (n : ℕ) : d n = (n + 1 : ℂ)⁻¹ := by simp [d, lp.ofAntitone_apply]
  have hD_single (n : ℕ) : D (lp.single 2 n (1 : ℂ)) = (n + 1 : ℂ)⁻¹ • lp.single 2 n (1 : ℂ) := by
    dsimp only [D]
    rw [lp.diagonalCLM_single, hd_eq, mul_one, ← lp.single_smul, smul_eq_mul, mul_one]
  have hsv (n : ℕ) : (D.singularValue n : ℝ) = (n + 1 : ℝ)⁻¹ := by
    dsimp only [D]
    rw [lp.singularValue_diagonalCLM_ofAntitone harmonicSucc_antitone n]
    push_cast; rfl
  have hD_top : D.nuclearENorm = ∞ := by
    by_contra hne
    have hs : Summable fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) :=
      (NNReal.summable_coe.2 ((D.nuclearENorm_ne_top_iff_summable).1 hne)).congr fun n ↦ by
        rw [hsv n, one_div]; push_cast; rfl
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 hs)
  have hnot_log : ¬ Summable fun n : ℕ ↦ Real.log (1 + (D.singularValue n : ℝ)) := by
    intro hsum
    have hdiv : Summable fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) / 2 := by
      refine hsum.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      rw [hsv n]
      have hx_pos : 0 < (n + 1 : ℝ)⁻¹ := by positivity
      have hlog := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + (n + 1 : ℝ)⁻¹)
      have hfrac : (n + 1 : ℝ)⁻¹ / 2 ≤ 1 - (1 + (n + 1 : ℝ)⁻¹)⁻¹ := by
        rw [← one_div (1 + (n + 1 : ℝ)⁻¹), one_sub_div (by positivity), add_sub_cancel_left]
        exact div_le_div_of_nonneg_left hx_pos.le (by positivity)
          (by linarith [inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] :
            1 ≤ (n : ℝ) + 1)])
      exact hfrac.trans hlog
    have hs1 : Summable fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) :=
      (hdiv.mul_left 2).congr fun n ↦ by push_cast; rw [one_div]; ring
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 hs1)
  let e_seq : ℓ^∞(ℕ, ℂ) := ⟨fun n ↦ (1 + (n + 1 : ℂ)⁻¹)⁻¹, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    have hre : (1 : ℝ) ≤ ‖1 + (n + 1 : ℂ)⁻¹‖ := by
      have h1 : 1 + (n + 1 : ℝ)⁻¹ = (1 + (n + 1 : ℂ)⁻¹).re := by
        rw [show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_re]
      calc (1 : ℝ) ≤ 1 + (n + 1 : ℝ)⁻¹ := by linarith [show (0 : ℝ) ≤ (n + 1 : ℝ)⁻¹ by positivity]
        _ = (1 + (n + 1 : ℂ)⁻¹).re := h1
        _ ≤ ‖1 + (n + 1 : ℂ)⁻¹‖ := Complex.re_le_norm _
    simpa [norm_inv] using inv_le_one_of_one_le₀ hre⟩⟩
  let invD : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := lp.diagonalCLM (p := 2) e_seq
  have h1D_eq : 1 + D = lp.diagonalCLM (p := 2) (1 + d) := by
    rw [lp.diagonalCLM_add, lp.diagonalCLM_one]; rfl
  have hne_entry (n : ℕ) : (1 : ℂ) + (n + 1 : ℂ)⁻¹ ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    rw [show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_re,
      Complex.zero_re] at hre
    linarith [show (0 : ℝ) < (n + 1 : ℝ)⁻¹ by positivity]
  have hid_diag : (1 : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)) = lp.diagonalCLM (p := 2) 1 :=
    lp.diagonalCLM_one.symm
  have hmul1 : (1 + D) * invD = 1 := by
    rw [h1D_eq, ContinuousLinearMap.mul_def, ← lp.diagonalCLM_mul, hid_diag]
    congr 1; ext n
    change (1 + d n) * e_seq n = 1
    rw [hd_eq]; exact mul_inv_cancel₀ (hne_entry n)
  have hmul2 : invD * (1 + D) = 1 := by
    rw [h1D_eq, ContinuousLinearMap.mul_def, ← lp.diagonalCLM_mul, hid_diag]
    congr 1; ext n
    change e_seq n * (1 + d n) = 1
    rw [hd_eq]; exact inv_mul_cancel₀ (hne_entry n)
  let u : (ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ))ˣ := ⟨1 + D, invD, hmul1, hmul2⟩
  have hD_s2 : D.MemSchatten (1 + 1 : ℝ) := by
    rw [memSchatten_iff]
    refine ⟨by norm_num, ?_⟩
    have hs : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ := by simp
    refine ((summable_nat_add_iff 1).2 hs).congr fun n ↦ ?_
    rw [hsv n, show (1 + 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, inv_pow]
    push_cast; rfl
  exact ⟨D, u, hD_single, hD_top, fredholmDet_of_nuclearENorm_eq_top hD_top, hnot_log, rfl,
    hD_s2, pow_mem_traceClass_of_memSchatten (m := 1) (by simpa using hD_s2)⟩

end CarlemanWitnesses

end ContinuousLinearMap
