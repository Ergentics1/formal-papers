module

public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Müntz–Szász Completeness Theorem in $L^2([0, 1])$ and $C([0, 1], \mathbb{R})$

This module proves the Gram determinant projection distance formula in inner product spaces, the
closed-form $L^2([0, 1])$ distance of a power function to a finite span of power functions (using
Cauchy's determinant identity from `PaperLib.LinearAlgebra.Determinant.Cauchy`), and the full
Müntz–Szász completeness characterizations in $L^2([0, 1], \mathbb{R})$ and $C([0, 1], \mathbb{R})$.

## Main declarations

* `Submodule.instHasOrthogonalProjectionSpanRange`, `Matrix.re_det_gram_pos_of_linearIndependent`,
  `Matrix.det_gram_pos_of_linearIndependent`, `Matrix.det_gram_snoc`,
  `Matrix.infDist_span_range_eq_norm_sub_starProjection`,
  `Matrix.norm_sub_starProjection_sq_eq_re_det_gram_div`,
  `Matrix.infDist_span_range_sq_eq_re_det_gram_div`,
  `Matrix.infDist_span_range_sq_eq_det_gram_div`: Hilbert-space Gram projection distance formulas.
* `MeasureTheory.unitIntervalMeasure`, `MeasureTheory.memLp_rpow_two_restrict_Icc`,
  `MeasureTheory.muntzPowerLp`, `MeasureTheory.inner_muntzPowerLp`,
  `MeasureTheory.linearIndependent_muntzPowerLp`, `MeasureTheory.infDist_muntzPowerLp_span_range`,
  `MeasureTheory.topologicalClosure_span_muntzPowerLp_eq_top_iff`: $L^2([0, 1])$ power functions,
  exact span distance, and Hilbert-space Müntz–Szász completeness equivalence.
* `ContinuousMap.muntzPower`, `ContinuousMap.topologicalClosure_span_odd_muntzPower`,
  `ContinuousMap.topologicalClosure_span_sq_muntzPower_ne_top`,
  `ContinuousMap.topologicalClosure_span_insert_one_muntzPower_eq_top_iff`,
  `ContinuousMap.topologicalClosure_span_insert_one_muntzPower_eq_top_iff_of_strictMono`,
  `ContinuousMap.eval_zero_eq_zero_of_mem_topologicalClosure_span_muntzPower`,
  `ContinuousMap.one_notMem_topologicalClosure_span_muntzPower`,
  `ContinuousMap.mem_topologicalClosure_span_muntzPower_iff_eval_zero_eq_zero`: uniform
  $C([0, 1], \mathbb{R})$ Müntz–Szász equivalence, hyperplane theorem, and witnesses.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set Topology
open scoped InnerProductSpace ComplexOrder ENNReal
private theorem prod_Ioi_snoc {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin (n + 1) → Fin (n + 1) → M) : (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, f i j) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i.castSucc j.castSucc) *
        ∏ i : Fin n, f i.castSucc (Fin.last n) := by
  have hIoi (i : Fin n) : Finset.Ioi i.castSucc = insert (Fin.last n)
      (Finset.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ (Finset.Ioi i)) := by
    ext k; exact Fin.lastCases (by simp [Fin.castSucc_lt_last])
      (fun k₀ ↦ by simp [(Fin.castSucc_lt_last k₀).ne]) k
  rw [Fin.prod_univ_castSucc, show Finset.Ioi (Fin.last n) = ∅ by ext; simp [Fin.le_last],
    Finset.prod_empty, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hIoi i, Finset.prod_insert (by simp), Finset.prod_map, mul_comm]; rfl

namespace Submodule
/-- Any finite-indexed span in an inner product space is complete, hence admits an orthogonal
projection (`Submodule.starProjection`). -/
instance instHasOrthogonalProjectionSpanRange {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Finite ι] (v : ι → H) :
    (Submodule.span 𝕜 (Set.range v)).HasOrthogonalProjection := by
  have := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
  have := FiniteDimensional.completeSpace 𝕜 (Submodule.span 𝕜 (Set.range v)); infer_instance
end Submodule

namespace Matrix

/-- The Gram matrix of a linearly independent tuple over `RCLike` has positive real determinant. -/
theorem re_det_gram_pos_of_linearIndependent {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {m : ℕ} {v : Fin m → H} (hv : LinearIndependent 𝕜 v) :
    0 < RCLike.re (Matrix.gram 𝕜 v).det := by
  have hpd := Matrix.posDef_gram_of_linearIndependent hv
  rw [hpd.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re]
  exact Finset.prod_pos fun i _ ↦ hpd.eigenvalues_pos i

/-- The Gram matrix of a linearly independent tuple over $\mathbb{R}$ has positive determinant. -/
theorem det_gram_pos_of_linearIndependent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} {v : Fin m → H} (hv : LinearIndependent ℝ v) :
    0 < (Matrix.gram ℝ v).det := (Matrix.posDef_gram_of_linearIndependent hv).det_pos

/-- The metric distance from $w$ to a finite span equals $\lVert w - P_W w\rVert$. -/
theorem infDist_span_range_eq_norm_sub_starProjection {𝕜 H ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Finite ι] (v : ι → H) (w : H) :
    Metric.infDist w (Submodule.span 𝕜 (Set.range v) : Set H) =
      ‖w - ((Submodule.span 𝕜 (Set.range v)).starProjection w : H)‖ := by
  rw [← Submodule.dist_starProjection_eq_infDist, dist_eq_norm]

/-- Multiplicative Gram determinant identity:
$\det G(v_0, \dots, v_{m-1}, w) = \det G(v_0, \dots, v_{m-1}) \cdot \lVert w - P_W w\rVert^2$. -/
theorem det_gram_snoc {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {m : ℕ} (v : Fin m → H) (w : H) :
    (Matrix.gram 𝕜 (Fin.snoc v w)).det = (Matrix.gram 𝕜 v).det *
      ((‖w - ((Submodule.span 𝕜 (Set.range v)).starProjection w : H)‖ ^ 2 : ℝ) : 𝕜) := by
  let W : Submodule 𝕜 H := Submodule.span 𝕜 (Set.range v); let u : H := w - W.starProjection w
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp (W.starProjection_apply_mem w)
  have hw_eq : w = u + ∑ j : Fin m, c j • v j := by simp [u, hc]
  have hu_orth (j : Fin m) : ⟪u, v j⟫_𝕜 = 0 :=
    W.starProjection_inner_eq_zero w (v j) (Submodule.subset_span ⟨j, rfl⟩)
  let x : Fin (m + 1) → H := Fin.snoc v w; let y : Fin (m + 1) → H := Fin.snoc v u
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := Matrix.of fun i j ↦
    if i = j then 1 else if j = Fin.last m then Fin.lastCases 0 (fun k ↦ -c k) i else 0
  have hU_upper : U.IsUpperTriangular := fun i j hij ↦ by
    have hne : i ≠ j := hij.ne'; have hj : j ≠ Fin.last m := (lt_of_lt_of_le hij (Fin.le_last i)).ne
    simp [U, hne, hj]
  have hU_det : U.det = 1 := by rw [Matrix.det_of_isUpperTriangular hU_upper]; simp [U]
  have hmul_vec : ∀ j : Fin (m + 1), ∑ k : Fin (m + 1), U k j • x k = y j := Fin.lastCases
    (by
      rw [Fin.sum_univ_castSucc]
      have hcast (k : Fin m) : U k.castSucc (Fin.last m) = -c k := by
        simp [U, (Fin.castSucc_lt_last k).ne]
      simp only [show U (Fin.last m) (Fin.last m) = 1 by simp [U], hcast, x, y, Fin.snoc_last,
        Fin.snoc_castSucc, neg_smul, Finset.sum_neg_distrib, one_smul, hw_eq]; abel)
    fun j₀ ↦ by
      rw [Finset.sum_eq_single j₀.castSucc]
      · simp [U, x, y]
      · intro k _ hk; simp [U, hk, (Fin.castSucc_lt_last j₀).ne]
      · simp
  have hgram_mul : Uᴴ * Matrix.gram 𝕜 x * U = Matrix.gram 𝕜 y := by
    ext i j; have hdot := Matrix.star_dotProduct_gram_mulVec x (fun k ↦ U k i) (fun k ↦ U k j)
    rw [hmul_vec i, hmul_vec j] at hdot; rw [Matrix.gram_apply, ← hdot]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
      Pi.star_apply, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdet_eq : (Matrix.gram 𝕜 x).det = (Matrix.gram 𝕜 y).det := by
    simpa [Matrix.det_mul, Matrix.det_conjTranspose, hU_det] using congrArg Matrix.det hgram_mul
  change (Matrix.gram 𝕜 x).det = _
  rw [hdet_eq, Matrix.det_succ_row (Matrix.gram 𝕜 y) (Fin.last m),
    Finset.sum_eq_single (Fin.last m)]
  · rw [Fin.succAbove_last, show (Matrix.gram 𝕜 y).submatrix Fin.castSucc Fin.castSucc =
      Matrix.gram 𝕜 v by ext; simp [y], show (-1 : 𝕜) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1
      by rw [← two_mul, pow_mul]; simp, one_mul, Matrix.gram_apply]
    simp only [y, Fin.snoc_last, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow, mul_comm]; rfl
  · intro j _ hj; obtain ⟨j₀, rfl⟩ := Fin.eq_castSucc_of_ne_last hj; simp [y, hu_orth j₀]
  · simp

/-- Gram determinant ratio formula for $\lVert w - P_W w\rVert^2$ over `RCLike`. -/
theorem norm_sub_starProjection_sq_eq_re_det_gram_div {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {m : ℕ} {v : Fin m → H}
    (hv : LinearIndependent 𝕜 v) (w : H) :
    ‖w - ((Submodule.span 𝕜 (Set.range v)).starProjection w : H)‖ ^ 2 =
      RCLike.re (Matrix.gram 𝕜 (Fin.snoc v w)).det / RCLike.re (Matrix.gram 𝕜 v).det := by
  rw [det_gram_snoc, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, mul_zero, sub_zero,
    mul_div_cancel_left₀ _ (re_det_gram_pos_of_linearIndependent hv).ne']

/-- Gram determinant ratio formula for the squared distance to a finite span over `RCLike`. -/
theorem infDist_span_range_sq_eq_re_det_gram_div {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {m : ℕ} {v : Fin m → H}
    (hv : LinearIndependent 𝕜 v) (w : H) :
    Metric.infDist w (Submodule.span 𝕜 (Set.range v) : Set H) ^ 2 =
      RCLike.re (Matrix.gram 𝕜 (Fin.snoc v w)).det / RCLike.re (Matrix.gram 𝕜 v).det := by
  rw [infDist_span_range_eq_norm_sub_starProjection,
    norm_sub_starProjection_sq_eq_re_det_gram_div hv w]

/-- Gram determinant ratio formula for the squared distance to a finite span over $\mathbb{R}$. -/
theorem infDist_span_range_sq_eq_det_gram_div {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} {v : Fin m → H} (hv : LinearIndependent ℝ v) (w : H) :
    Metric.infDist w (Submodule.span ℝ (Set.range v) : Set H) ^ 2 =
      (Matrix.gram ℝ (Fin.snoc v w)).det / (Matrix.gram ℝ v).det :=
  infDist_span_range_sq_eq_re_det_gram_div hv w
end Matrix

namespace MeasureTheory

/-- Lebesgue measure restricted to the unit interval $[0, 1] \subset \mathbb{R}$. -/
noncomputable abbrev unitIntervalMeasure : Measure ℝ := Measure.restrict volume (Set.Icc (0 : ℝ) 1)

/-- Lebesgue measure restricted to $[0, 1]$ is a finite measure. -/
instance instIsFiniteMeasureUnitIntervalMeasure : IsFiniteMeasure unitIntervalMeasure :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩

private theorem norm_le_of_ae_bound_unitIcc {f : Lp ℝ 2 unitIntervalMeasure} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᵐ t ∂unitIntervalMeasure, ‖f t‖ ≤ C) : ‖f‖ ≤ C := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have huniv : measureUnivNNReal unitIntervalMeasure = 1 := by
    ext; simp [measureUnivNNReal, unitIntervalMeasure, Real.volume_Icc]
  simpa [huniv] using Lp.norm_le_of_ae_bound hC hf

/-- For $\alpha > -1 / 2$, the real power function $t \mapsto t^\alpha$ belongs to $L^2([0, 1])$. -/
theorem memLp_rpow_two_restrict_Icc {α : ℝ} (hα : -1 / 2 < α) :
    MemLp (fun t : ℝ ↦ t ^ α) 2 unitIntervalMeasure := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ α) unitIntervalMeasure :=
    (measurable_of_continuousOn_compl_singleton (0 : ℝ) <|
      continuousOn_id.rpow_const fun _ hx ↦ Or.inl hx).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  change IntegrableOn (fun t : ℝ ↦ (t ^ α) ^ 2) (Set.Icc 0 1) volume
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (r := 2 * α) (by linarith))).congr_fun
    (fun t ht ↦ ?_) measurableSet_Ioc
  dsimp only; rw [← Real.rpow_natCast (t ^ α) 2, ← Real.rpow_mul ht.1.le, mul_comm]; norm_num

/-- The power function $p_\alpha(t) = t^\alpha$ in $L^2([0, 1], \mathbb{R})$ for $\alpha > -1/2$. -/
noncomputable def muntzPowerLp (α : ℝ) (hα : -1 / 2 < α) : Lp ℝ 2 unitIntervalMeasure :=
  (memLp_rpow_two_restrict_Icc hα).toLp (fun t : ℝ ↦ t ^ α)

/-- Definitional equation for `MeasureTheory.muntzPowerLp`. -/
theorem muntzPowerLp_def (α : ℝ) (hα : -1 / 2 < α) :
    muntzPowerLp α hα = (memLp_rpow_two_restrict_Icc hα).toLp (fun t : ℝ ↦ t ^ α) := rfl

/-- Almost-everywhere evaluation of `muntzPowerLp α hα` on `[0, 1]` as `t ↦ t ^ α`. -/
theorem coeFn_muntzPowerLp (α : ℝ) (hα : -1 / 2 < α) :
    (muntzPowerLp α hα : ℝ → ℝ) =ᵐ[unitIntervalMeasure] fun t : ℝ ↦ t ^ α :=
  MemLp.coeFn_toLp (memLp_rpow_two_restrict_Icc hα)

/-- The $L^2([0, 1])$ inner product of $p_\alpha$ and $p_\beta$ is $(\alpha + \beta + 1)^{-1}$. -/
@[simp, grind =] theorem inner_muntzPowerLp {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) :
    ⟪muntzPowerLp α hα, muntzPowerLp β hβ⟫_ℝ = 1 / (α + β + 1) := by
  rw [L2.inner_def]
  have hae : (fun t : ℝ ↦ ⟪muntzPowerLp α hα t, muntzPowerLp β hβ t⟫_ℝ) =ᵐ[unitIntervalMeasure]
      fun t : ℝ ↦ t ^ (α + β) := by
    have h0 : ({0} : Set ℝ)ᶜ ∈ ae unitIntervalMeasure := by
      rw [compl_mem_ae_iff, Measure.restrict_apply (measurableSet_singleton 0)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    filter_upwards [coeFn_muntzPowerLp α hα, coeFn_muntzPowerLp β hβ,
      ae_restrict_mem measurableSet_Icc, h0] with t htα htβ ht ht0
    rw [htα, htβ, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      mul_comm, ← Real.rpow_add (lt_of_le_of_ne ht.1 (Ne.symm ht0))]
  rw [integral_congr_ae hae, unitIntervalMeasure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
    Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]

private theorem det_gram_muntzPowerLp {m : ℕ} (lam : Fin m → ℝ) (hlam : ∀ k, -1 / 2 < lam k) :
    (Matrix.gram ℝ (fun k ↦ muntzPowerLp (lam k) (hlam k))).det =
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (lam j - lam i) ^ 2) /
        ∏ i : Fin m, ∏ j : Fin m, (lam i + lam j + 1) := by
  rw [show Matrix.gram ℝ (fun k ↦ muntzPowerLp (lam k) (hlam k)) =
    Matrix.cauchyMatrix lam (fun k ↦ lam k + 1) by
      ext; simp [Matrix.gram_apply, Matrix.cauchyMatrix_apply, one_div, add_assoc],
    Matrix.det_cauchyMatrix (fun i j ↦ by linarith [hlam i, hlam j])]
  congr 1 <;> exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by ring

/-- Any finite tuple of power functions $p_{\lambda_k} \in L^2([0, 1])$ with pairwise distinct
exponents $\lambda_k > -1 / 2$ is linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_muntzPowerLp {m : ℕ} {lam : Fin m → ℝ}
    (hinj : Function.Injective lam) (hlam : ∀ k, -1 / 2 < lam k) :
    LinearIndependent ℝ (fun k ↦ muntzPowerLp (lam k) (hlam k)) := by
  refine Matrix.linearIndependent_of_det_gram_ne_zero ?_; rw [det_gram_muntzPowerLp]
  exact div_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
      pow_ne_zero 2 (sub_ne_zero.mpr (hinj.ne (Finset.mem_Ioi.mp hj).ne')))
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      linarith [hlam i, hlam j])

/-- Exact $L^2([0, 1])$ distance of $p_\mu$ ($\mu > -1 / 2$) to the linear span of
$p_{\lambda_0}, \dots, p_{\lambda_{m-1}}$ with pairwise distinct exponents $\lambda_k > -1 / 2$. -/
theorem infDist_muntzPowerLp_span_range {m : ℕ} {lam : Fin m → ℝ}
    (hinj : Function.Injective lam) (hlam : ∀ k, -1 / 2 < lam k) {μ : ℝ} (hμ : -1 / 2 < μ) :
    Metric.infDist (muntzPowerLp μ hμ)
        (Submodule.span ℝ (Set.range fun k ↦ muntzPowerLp (lam k) (hlam k)) :
          Set (Lp ℝ 2 unitIntervalMeasure)) =
      (1 / Real.sqrt (2 * μ + 1)) * ∏ k : Fin m, |μ - lam k| / (μ + lam k + 1) := by
  let lam' : Fin (m + 1) → ℝ := Fin.snoc lam μ; have hlam' : ∀ k : Fin (m + 1), -1 / 2 < lam' k :=
    Fin.lastCases (by simpa [lam'] using hμ) (fun k ↦ by simpa [lam'] using hlam k)
  have hsnoc : Fin.snoc (fun k ↦ muntzPowerLp (lam k) (hlam k)) (muntzPowerLp μ hμ) =
      fun k ↦ muntzPowerLp (lam' k) (hlam' k) := by
    ext k; exact Fin.lastCases (by simp [lam']) (fun _ ↦ by simp [lam']) k
  have hsq : Metric.infDist (muntzPowerLp μ hμ)
      (Submodule.span ℝ (Set.range fun k ↦ muntzPowerLp (lam k) (hlam k)) :
        Set (Lp ℝ 2 unitIntervalMeasure)) ^ 2 =
      ((1 / Real.sqrt (2 * μ + 1)) * ∏ k : Fin m, |μ - lam k| / (μ + lam k + 1)) ^ 2 := by
    rw [Matrix.infDist_span_range_sq_eq_det_gram_div (linearIndependent_muntzPowerLp hinj hlam),
      hsnoc, det_gram_muntzPowerLp lam' hlam', det_gram_muntzPowerLp lam hlam,
      prod_Ioi_snoc (fun i j ↦ (lam' j - lam' i) ^ 2)]
    have hden_split : (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (lam' i + lam' j + 1)) =
        (∏ i : Fin m, ∏ j : Fin m, (lam i + lam j + 1)) *
          ((2 * μ + 1) * ∏ k : Fin m, (μ + lam k + 1) ^ 2) := by
      rw [Fin.prod_univ_castSucc]
      have hrow (i : Fin m) : (∏ j : Fin (m + 1), (lam' i.castSucc + lam' j + 1)) =
          (∏ j : Fin m, (lam i + lam j + 1)) * (μ + lam i + 1) := by
        rw [Fin.prod_univ_castSucc]; simp [lam', add_comm]
      have hlast : (∏ j : Fin (m + 1), (lam' (Fin.last m) + lam' j + 1)) =
          (∏ j : Fin m, (μ + lam j + 1)) * (2 * μ + 1) := by
        rw [Fin.prod_univ_castSucc]; simp only [lam', Fin.snoc_last, Fin.snoc_castSucc]; ring
      simp_rw [hrow, hlast, Finset.prod_mul_distrib]; rw [Finset.prod_pow]; ring
    have hnum_ne : (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (lam j - lam i) ^ 2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
        pow_ne_zero 2 (sub_ne_zero.mpr (hinj.ne (Finset.mem_Ioi.mp hj).ne'))
    have hden_ne : (∏ i : Fin m, ∏ j : Fin m, (lam i + lam j + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
        linarith [hlam i, hlam j]
    have hμ_ne : 2 * μ + 1 ≠ 0 := by linarith
    have hprod_ne : (∏ k : Fin m, (μ + lam k + 1) ^ 2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero 2 (by linarith [hlam k])
    rw [hden_split, mul_pow, div_pow, one_pow, Real.sq_sqrt (by linarith), ← Finset.prod_pow,
      show (∏ k : Fin m, (|μ - lam k| / (μ + lam k + 1)) ^ 2) =
        (∏ k : Fin m, (μ - lam k) ^ 2) / ∏ k : Fin m, (μ + lam k + 1) ^ 2 by
          rw [← Finset.prod_div_distrib]
          exact Finset.prod_congr rfl fun _ _ ↦ by rw [div_pow, sq_abs]]
    simp only [lam', Fin.snoc_last, Fin.snoc_castSucc]; field_simp
  exact (sq_eq_sq₀ Metric.infDist_nonneg (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun k _ ↦ div_nonneg (abs_nonneg _) (by linarith [hlam k])))).mp hsq

private theorem one_sub_ge_exp_neg_three {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2 / 3) :
    Real.exp (-3 * u) ≤ 1 - u := by
  have h1 : 0 < 1 - u := by linarith
  rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h1]
  have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 3 * u by positivity) 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    at hsum; norm_num [Nat.factorial] at hsum
  refine le_trans ((inv_le_iff_one_le_mul₀ h1).mpr ?_) hsum
  rw [show (1 + 3 * u + (3 * u) ^ 2 / 2 + (3 * u) ^ 3 / 6) * (1 - u) = 1 + u * (2 / 3 +
    3 / 2 * u + 9 / 2 * (2 / 3 - u) * (u ^ 2 + 2 / 3 * u + 4 / 9)) by ring]
  have : 0 ≤ 2 / 3 - u := by linarith
  linarith [mul_nonneg hu0
    (show 0 ≤ 2 / 3 + 3 / 2 * u + 9 / 2 * (2 / 3 - u) * (u ^ 2 + 2 / 3 * u + 4 / 9) by positivity)]

private theorem exists_nat_pos_notMem_range_of_summable_inv {lam : ℕ → ℝ}
    (hsum : Summable (fun k ↦ 1 / lam k)) : ∃ r : ℕ, 1 ≤ r ∧ ∀ k : ℕ, (r : ℝ) ≠ lam k := by
  by_contra! hall; choose idx hidx using fun r : ℕ ↦ hall (r + 1) (Nat.succ_pos r)
  have hinj : Function.Injective idx := fun a b hab ↦ Nat.add_right_cancel <|
    Nat.cast_injective <| (hidx a).trans (congrArg lam hab) |>.trans (hidx b).symm
  have hsub : Summable (fun r : ℕ ↦ 1 / ((r : ℝ) + 1)) := (hsum.comp_injective hinj).congr
    fun r ↦ by simp [Function.comp_apply, ← hidx r]
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa using hsub))

private theorem muntz_factor_eq_one_sub {r lam_k : ℝ} (hgt : r < lam_k) (hden : -1 < r + lam_k) :
    |r - lam_k| / (r + lam_k + 1) = 1 - (2 * r + 1) / (lam_k + r + 1) := by
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hgt)]
  have : r + lam_k + 1 ≠ 0 := by linarith
  have : lam_k + r + 1 ≠ 0 := by linarith
  field_simp; ring

private theorem infDist_muntzPowerLp_pos_of_summable_inv {lam : ℕ → ℝ}
    (hinj : Function.Injective lam) (hlam : ∀ k, -1 / 2 < lam k)
    (hsum : Summable (fun k ↦ 1 / max (lam k) 1))
    {r : ℕ} (hr1 : 1 ≤ r) (hr_ne : ∀ k, (r : ℝ) ≠ lam k) :
    0 < Metric.infDist (muntzPowerLp (r : ℝ) (by linarith [Nat.cast_nonneg (α := ℝ) r]))
        (Submodule.span ℝ (Set.range fun k ↦ muntzPowerLp (lam k) (hlam k)) :
          Set (Lp ℝ 2 unitIntervalMeasure)) := by
  have hr_half : -1 / 2 < (r : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hr_ge_one : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp <|
    hsum.tendsto_atTop_zero.eventually (gt_mem_nhds (show 0 < 1 / (2 * (r : ℝ) + 1) by positivity))
  have hK_lam (k : ℕ) (hk : K ≤ k) : 2 * (r : ℝ) + 1 < lam k := by
    have hlt := (one_div_lt_one_div (lt_max_of_lt_right zero_lt_one) (by positivity)).mp (hK k hk)
    rcases le_total (lam k) 1 with hle | hge
    · rw [max_eq_right hle] at hlt; linarith
    · rwa [max_eq_left hge] at hlt
  have hsum_lam : Summable (fun k ↦ 1 / lam (k + K)) :=
    ((summable_nat_add_iff K).mpr hsum).congr fun k ↦ by
      rw [max_eq_left (by linarith [hK_lam (k + K) (Nat.le_add_left K k)])]
  let f : ℕ → ℝ := fun k ↦ |(r : ℝ) - lam k| / ((r : ℝ) + lam k + 1)
  let c0 : ℝ := ∏ k : Fin K, f k; have hc0_pos : 0 < c0 := Finset.prod_pos fun k _ ↦
    div_pos (abs_pos.mpr (sub_ne_zero.mpr (hr_ne k))) (by linarith [hlam k])
  let δ : ℝ := (1 / Real.sqrt (2 * (r : ℝ) + 1)) *
      (c0 * Real.exp (-3 * (2 * (r : ℝ) + 1) * ∑' k : ℕ, 1 / lam (k + K)))
  have hδ_pos : 0 < δ := mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith)))
    (mul_pos hc0_pos (Real.exp_pos _))
  refine lt_of_lt_of_le hδ_pos ((Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).mpr fun y hy ↦ ?_)
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  let m : ℕ := max K (c.support.sup id + 1)
  refine le_trans ?_ (Metric.infDist_le_dist_of_mem (s := (Submodule.span ℝ
      (Set.range fun k : Fin m ↦ muntzPowerLp (lam k) (hlam k)) :
        Set (Lp ℝ 2 unitIntervalMeasure))) ?_)
  · rw [infDist_muntzPowerLp_span_range (fun i j hij ↦ Fin.ext (hinj hij)) (fun k ↦ hlam k) hr_half]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show K ≤ m from le_max_left _ _)
    rw [Fin.prod_univ_eq_prod_range f m, hd, Finset.prod_range_add, ← Fin.prod_univ_eq_prod_range]
    refine mul_le_mul_of_nonneg_left ?_ hc0_pos.le
    have hsum_le := hsum_lam.sum_le_tsum (Finset.range d) fun k _ ↦
      one_div_nonneg.mpr (by linarith [hK_lam (k + K) (Nat.le_add_left K k)])
    have hexp_le : Real.exp (-3 * (2 * (r : ℝ) + 1) * ∑' k, 1 / lam (k + K)) ≤
        Real.exp (-3 * (2 * (r : ℝ) + 1) * ∑ j ∈ Finset.range d, 1 / lam (j + K)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    refine hexp_le.trans ?_
    rw [Finset.mul_sum, Real.exp_sum, show (∏ j ∈ Finset.range d, f (K + j)) =
      ∏ j ∈ Finset.range d, f (j + K) from Finset.prod_congr rfl fun j _ ↦ by rw [add_comm]]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun j _ ↦ ?_
    have hgt := hK_lam (j + K) (Nat.le_add_left K j)
    have hu_ub : (2 * (r : ℝ) + 1) / (lam (j + K) + (r : ℝ) + 1) ≤
        (2 * (r : ℝ) + 1) * (1 / lam (j + K)) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    rw [show f (j + K) = _ from muntz_factor_eq_one_sub (by linarith) (by linarith)]
    exact (Real.exp_le_exp.mpr (by linarith)).trans <| one_sub_ge_exp_neg_three
      (div_nonneg (by positivity) (by linarith))
      ((div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith))
  · rw [Finsupp.sum]; refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
    have hk_lt : k < m := by have : k ≤ c.support.sup id := Finset.le_sup (f := id) hk; omega
    exact Submodule.subset_span ⟨⟨k, hk_lt⟩, rfl⟩

private theorem tendsto_prod_muntz_factor {lam : ℕ → ℝ} (hpos : ∀ k, 0 < lam k)
    (hdiv : ¬ Summable (fun k ↦ 1 / lam k)) (r : ℕ) :
    Tendsto (fun m : ℕ ↦ ∏ k ∈ Finset.range m, |(r : ℝ) - lam k| / ((r : ℝ) + lam k + 1))
      atTop (𝓝 0) := by
  let f : ℕ → ℝ := fun k ↦ |(r : ℝ) - lam k| / ((r : ℝ) + lam k + 1)
  have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have hf0 (k : ℕ) : 0 ≤ f k := div_nonneg (abs_nonneg _) (by linarith [hpos k])
  have hf1 (k : ℕ) : f k ≤ 1 := by
    rw [div_le_one (by linarith [hpos k]), abs_le]; constructor <;> linarith [hpos k]
  by_cases hinf : ∃ B > (0 : ℝ), {k : ℕ | lam k ≤ B}.Infinite
  · obtain ⟨B, hB_pos, hB_inf⟩ := hinf
    let q : ℝ := 1 - 1 / ((r : ℝ) + B + 1)
    have hq0 : 0 ≤ q := sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
    have hq1 : q < 1 := by dsimp [q]; linarith [show 0 < 1 / ((r : ℝ) + B + 1) by positivity]
    have hf_le_q (k : ℕ) (hkB : lam k ≤ B) : f k ≤ q := by
      have h1mb : 1 - f k =
          ((r : ℝ) + lam k + 1 - |(r : ℝ) - lam k|) / ((r : ℝ) + lam k + 1) := by
        dsimp [f]; have : (r : ℝ) + lam k + 1 ≠ 0 := by linarith [hpos k]
        field_simp
      rw [show q = 1 - 1 / ((r : ℝ) + B + 1) from rfl, le_sub_comm, h1mb,
        div_le_div_iff₀ (by linarith) (by linarith [hpos k])]
      rcases le_or_gt (r : ℝ) (lam k) with hle | hgt
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; nlinarith [hpos k]
      · rw [abs_of_pos (sub_pos.mpr hgt)]; nlinarith [hpos k]
    have hanti : Antitone (fun m : ℕ ↦ ∏ k ∈ Finset.range m, f k) := antitone_nat_of_succ_le fun m ↦
      by rw [Finset.prod_range_succ]
         exact mul_le_of_le_one_right (Finset.prod_nonneg fun k _ ↦ hf0 k) (hf1 m)
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1) ε hε
    let p : ℕ → Prop := fun k ↦ lam k ≤ B; have hp_inf : (Set.ofPred p).Infinite := hB_inf
    let S : Finset ℕ := (Finset.range N).map ⟨Nat.nth p, Nat.nth_injective hp_inf⟩
    have hS_sub : S ⊆ Finset.range (Nat.nth p N) := fun x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_range.mpr ((Nat.nth_lt_nth hp_inf).mpr (Finset.mem_range.mp hj))
    refine ⟨Nat.nth p N, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.prod_nonneg fun k _ ↦ hf0 k)]
    have hprod_S : ∏ k ∈ Finset.range (Nat.nth p N), f k ≤ q ^ N := by
      rw [← Finset.prod_sdiff hS_sub]
      refine (mul_le_of_le_one_left (Finset.prod_nonneg fun k _ ↦ hf0 k)
        (Finset.prod_le_one₀ (fun k _ ↦ hf0 k) fun k _ ↦ hf1 k)).trans ?_
      simpa [S] using Finset.prod_le_prod₀ (s := S) (g := fun _ ↦ q) (fun k _ ↦ hf0 k) fun k hk ↦ by
        rcases Finset.mem_map.mp hk with ⟨j, _, rfl⟩
        exact hf_le_q _ (Nat.nth_mem_of_infinite hp_inf j)
    have hqN := hN N le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hq0 N)] at hqN
    exact ((hanti hm).trans hprod_S).trans_lt hqN
  · push Not at hinf
    have hfin_r : {k : ℕ | lam k ≤ (r : ℝ) + 1}.Finite := hinf ((r : ℝ) + 1) (by positivity)
    let K : ℕ := hfin_r.toFinset.sup id + 1
    have hK_gt (k : ℕ) (hk : K ≤ k) : (r : ℝ) + 1 < lam k := by
      by_contra! hle; have : k ≤ _ := Finset.le_sup (f := id) (hfin_r.mem_toFinset.mpr hle); omega
    have hdiv_shift : ¬ Summable (fun j : ℕ ↦ (2 * (r : ℝ) + 1) / (lam (j + K) + (r : ℝ) + 1)) :=
      fun hsum_u ↦ hdiv <| (summable_nat_add_iff K).mp <|
        Summable.of_nonneg_of_le (fun _ ↦ one_div_nonneg.mpr (hpos _).le) (fun j ↦ by
          have hgt := hK_gt (j + K) (Nat.le_add_left K j)
          have h2r : 0 < 2 * (r : ℝ) + 1 := by positivity
          have hden : 0 < lam (j + K) + (r : ℝ) + 1 := by linarith
          rw [show (3 / (2 * (r : ℝ) + 1)) * ((2 * (r : ℝ) + 1) / (lam (j + K) + (r : ℝ) + 1)) =
            3 / (lam (j + K) + (r : ℝ) + 1) by field_simp, div_le_div_iff₀ (hpos (j + K)) hden]
          linarith) (hsum_u.mul_left (3 / (2 * (r : ℝ) + 1)))
    have htend_exp : Tendsto (fun d : ℕ ↦ Real.exp (-∑ j ∈ Finset.range d,
        (2 * (r : ℝ) + 1) / (lam (j + K) + (r : ℝ) + 1))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp <|
        (not_summable_iff_tendsto_nat_atTop_of_nonneg fun j ↦
          div_nonneg (by positivity) (by linarith [hpos (j + K)])).mp hdiv_shift
    rw [← tendsto_add_atTop_iff_nat K]
    refine squeeze_zero (fun d ↦ Finset.prod_nonneg fun k _ ↦ hf0 k) (fun d ↦ ?_) htend_exp
    rw [add_comm d K, Finset.prod_range_add, ← Finset.sum_neg_distrib, Real.exp_sum,
      show (∏ j ∈ Finset.range d, f (K + j)) = ∏ j ∈ Finset.range d, f (j + K) from
        Finset.prod_congr rfl fun j _ ↦ by rw [add_comm]]
    refine (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ hf0 _)
      (Finset.prod_le_one₀ (fun k _ ↦ hf0 k) fun k _ ↦ hf1 k)).trans
        (Finset.prod_le_prod₀ (fun j _ ↦ hf0 (j + K)) fun j _ ↦ ?_)
    have hgt := hK_gt (j + K) (Nat.le_add_left K j)
    rw [show f (j + K) = _ from muntz_factor_eq_one_sub (by linarith) (by linarith)]
    linarith [Real.add_one_le_exp (-((2 * (r : ℝ) + 1) / (lam (j + K) + (r : ℝ) + 1)))]
end MeasureTheory

namespace ContinuousMap

/-- The continuous real power function $q_\alpha(t) = t^\alpha$ on $[0, 1]$ for $\alpha \ge 0$. -/
noncomputable def muntzPower (α : ℝ) (hα : 0 ≤ α) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ (t : ℝ) ^ α, (Real.continuous_rpow_const hα).comp continuous_subtype_val⟩

/-- Definitional equation for `ContinuousMap.muntzPower`. -/
theorem muntzPower_def (α : ℝ) (hα : 0 ≤ α) : muntzPower α hα =
    ⟨fun t ↦ (t : ℝ) ^ α, (Real.continuous_rpow_const hα).comp continuous_subtype_val⟩ := rfl

@[simp, grind =] theorem muntzPower_apply (α : ℝ) (hα : 0 ≤ α) (t : Set.Icc (0 : ℝ) 1) :
    muntzPower α hα t = (t : ℝ) ^ α := rfl

@[simp, grind =] theorem muntzPower_zero_eq_one : muntzPower 0 le_rfl = 1 := by ext t; simp

private theorem memLp_extend_Icc (h : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    MemLp (fun t : ℝ ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then h ⟨t, ht⟩ else 0) 2
      MeasureTheory.unitIntervalMeasure :=
  MemLp.of_bound ((continuousOn_iff_continuous_domRestrict.mpr <|
    h.continuous.congr fun z ↦ by simp [Set.domRestrict, z.2]).aestronglyMeasurable
      measurableSet_Icc) ‖h‖ (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [ht, ↓reduceDIte]; exact h.norm_coe_le_norm ⟨t, ht⟩)

private noncomputable def extendToLpCLM :
    C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] Lp ℝ 2 MeasureTheory.unitIntervalMeasure :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ (memLp_extend_Icc h).toLp _
      map_add' := fun x y ↦ by
        rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        change (if h : t ∈ Set.Icc (0 : ℝ) 1 then (x + y) ⟨t, h⟩ else 0) = _ + _; simp [ht]
      map_smul' := fun a x ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        change (if h : t ∈ Set.Icc (0 : ℝ) 1 then (a • x) ⟨t, h⟩ else 0) = a • _; simp [ht] }
    1 fun h ↦ by
      rw [one_mul]; refine MeasureTheory.norm_le_of_ae_bound_unitIcc (norm_nonneg h) ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_extend_Icc h),
        ae_restrict_mem measurableSet_Icc] with t h_ae ht
      change ‖((memLp_extend_Icc h).toLp _) t‖ ≤ ‖h‖
      rw [h_ae]; simp only [ht, ↓reduceDIte]; exact h.norm_coe_le_norm ⟨t, ht⟩

private theorem extendToLpCLM_muntzPower (α : ℝ) (hα : 0 ≤ α) :
    extendToLpCLM (muntzPower α hα) = MeasureTheory.muntzPowerLp α (by linarith) := by
  change (memLp_extend_Icc (muntzPower α hα)).toLp _ = _
  rw [MeasureTheory.muntzPowerLp_def]; refine MemLp.toLp_congr _ _ ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; simp [ht]

private theorem topologicalClosure_span_nat_muntzPower :
    (Submodule.span ℝ (Set.range fun r : ℕ ↦
      muntzPower (r : ℝ) (Nat.cast_nonneg r))).topologicalClosure = ⊤ := by
  rw [Submodule.eq_top_iff']; intro f
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]; intro ε hε
  obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap 0 1 f ε hε
  refine ⟨P.toContinuousMapOn (Set.Icc 0 1), ?_, by rwa [dist_comm, dist_eq_norm]⟩
  have hsum : P.toContinuousMapOn (Set.Icc (0 : ℝ) 1) =
      ∑ i ∈ P.support, P.coeff i • muntzPower (i : ℝ) (Nat.cast_nonneg i) := by
    ext t; rw [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply, P.eval_eq_sum,
      Polynomial.sum_def, ContinuousMap.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.rpow_natCast]
  rw [SetLike.mem_coe, hsum]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end ContinuousMap

namespace MeasureTheory
private theorem topologicalClosure_span_nat_muntzPowerLp :
    (Submodule.span ℝ (Set.range fun r : ℕ ↦
      muntzPowerLp (r : ℝ) (by linarith [Nat.cast_nonneg (α := ℝ) r]))).topologicalClosure = ⊤ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : unitIntervalMeasure.WeaklyRegular := Measure.WeaklyRegular.restrict_of_measure_ne_top
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hsub : Set.range (BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℝ) ⊆
      Set.range ContinuousMap.extendToLpCLM := by
    rintro _ ⟨g, rfl⟩
    refine ⟨⟨fun t ↦ g t, g.continuous.comp continuous_subtype_val⟩, ?_⟩
    ext1; filter_upwards [MemLp.coeFn_toLp (ContinuousMap.memLp_extend_Icc _),
      BoundedContinuousFunction.coeFn_toLp 2 unitIntervalMeasure ℝ g,
      ae_restrict_mem measurableSet_Icc] with t h1 h2 ht
    change ((ContinuousMap.memLp_extend_Icc _).toLp _) t = _; rw [h1, h2]; simp [ht]
  have hdense : DenseRange ContinuousMap.extendToLpCLM :=
    (BoundedContinuousFunction.toLp_denseRange ℝ unitIntervalMeasure ℝ (p := 2) (by norm_num)).mono
      hsub
  rw [← top_le_iff,
    ← hdense.topologicalClosure_map_submodule ContinuousMap.topologicalClosure_span_nat_muntzPower]
  refine Submodule.topologicalClosure_mono ?_
  rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
  change ContinuousMap.extendToLpCLM _ ∈ _
  rw [ContinuousMap.extendToLpCLM_muntzPower]; exact Submodule.subset_span ⟨r, rfl⟩

/-- Hilbert-space Müntz–Szász completeness theorem on $[0, 1]$: for any sequence
$(\lambda_k)_{k \in \mathbb{N}}$ of pairwise distinct positive exponents, the linear span of
$\{t^{\lambda_k} : k \in \mathbb{N}\}$ is dense in $L^2([0, 1], \mathbb{R})$ if and only if
$\sum_{k=0}^\infty \lambda_k^{-1} = +\infty$. -/
theorem topologicalClosure_span_muntzPowerLp_eq_top_iff {lam : ℕ → ℝ}
    (hinj : Function.Injective lam) (hpos : ∀ k, 0 < lam k) :
    (Submodule.span ℝ
      (Set.range fun k ↦ muntzPowerLp (lam k) (by linarith [hpos k]))).topologicalClosure = ⊤ ↔
      ¬ Summable (fun k ↦ 1 / lam k) := by
  let W : Submodule ℝ (Lp ℝ 2 unitIntervalMeasure) :=
    Submodule.span ℝ (Set.range fun k ↦ muntzPowerLp (lam k) (by linarith [hpos k]))
  refine ⟨fun htop hsum ↦ ?_, fun hdiv ↦ ?_⟩
  · obtain ⟨r, hr1, hr_ne⟩ := exists_nat_pos_notMem_range_of_summable_inv hsum
    have hdist_pos := infDist_muntzPowerLp_pos_of_summable_inv hinj (fun k ↦ by linarith [hpos k])
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun k ↦ one_div_le_one_div_of_le (hpos k) (le_max_left _ _)) hsum) hr1 hr_ne
    have hmem : muntzPowerLp (r : ℝ) (by linarith [Nat.cast_nonneg (α := ℝ) r]) ∈
        W.topologicalClosure := by rw [htop]; trivial
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe,
      Metric.mem_closure_iff_infDist_zero ⟨0, Submodule.zero_mem W⟩] at hmem
    linarith
  · rw [← top_le_iff, ← topologicalClosure_span_nat_muntzPowerLp]
    refine Submodule.topologicalClosure_minimal _ ?_ W.isClosed_topologicalClosure
    rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
    have hr_half : -1 / 2 < (r : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
    rw [Submodule.topologicalClosure_coe,
      Metric.mem_closure_iff_infDist_zero ⟨0, Submodule.zero_mem W⟩]
    let f : ℕ → ℝ := fun k ↦ |(r : ℝ) - lam k| / ((r : ℝ) + lam k + 1); have hdist_le (m : ℕ) :
        Metric.infDist (muntzPowerLp (r : ℝ) hr_half) (W : Set (Lp ℝ 2 unitIntervalMeasure)) ≤
          (1 / Real.sqrt (2 * (r : ℝ) + 1)) * ∏ k ∈ Finset.range m, f k := by
      have hsub : (Submodule.span ℝ (Set.range fun k : Fin m ↦
          muntzPowerLp (lam k) (by linarith [hpos k])) : Set (Lp ℝ 2 unitIntervalMeasure)) ⊆
            (W : Set (Lp ℝ 2 unitIntervalMeasure)) :=
        Submodule.span_mono (Set.range_subset_iff.mpr fun k ↦ ⟨k, rfl⟩)
      refine (Metric.infDist_le_infDist_of_subset hsub ⟨0, Submodule.zero_mem _⟩).trans_eq ?_
      rw [infDist_muntzPowerLp_span_range (fun i j hij ↦ Fin.ext (hinj hij))
        (fun k ↦ by linarith [hpos k]) hr_half, Fin.prod_univ_eq_prod_range f m]
    have htend := (tendsto_prod_muntz_factor hpos hdiv r).const_mul
      (1 / Real.sqrt (2 * (r : ℝ) + 1))
    rw [mul_zero] at htend
    exact le_antisymm (ge_of_tendsto htend (Filter.Eventually.of_forall hdist_le))
      Metric.infDist_nonneg
end MeasureTheory

namespace ContinuousMap
private theorem mem_topologicalClosure_muntzPower_of_gt_one {lam : ℕ → ℝ}
    (hinj : Function.Injective lam) (hgt : ∀ k, 1 < lam k)
    (hdiv : ¬ Summable (fun k ↦ 1 / lam k)) {n : ℕ} (hn : 1 ≤ n) :
    muntzPower (n : ℝ) (Nat.cast_nonneg n) ∈
      (Submodule.span ℝ
        (Set.range fun k ↦ muntzPower (lam k) (by linarith [hgt k]))).topologicalClosure := by
  let mu : ℕ → ℝ := fun j ↦ lam j - 1; have hmu_pos (j : ℕ) : 0 < mu j := sub_pos.mpr (hgt j)
  have hL2_top := (MeasureTheory.topologicalClosure_span_muntzPowerLp_eq_top_iff
    (fun i j hij ↦ hinj (by dsimp [mu] at hij; linarith)) hmu_pos).mpr fun hsum ↦ hdiv <|
      Summable.of_nonneg_of_le (fun j ↦ one_div_nonneg.mpr (by linarith [hgt j]))
        (fun j ↦ one_div_le_one_div_of_le (hmu_pos j) (by dsimp [mu]; linarith)) hsum
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]; intro ε hε
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let m0 : ℕ := n - 1; have hm0_1 : (m0 : ℝ) + 1 = n := by exact_mod_cast Nat.sub_add_cancel hn
  have hp_mem : MeasureTheory.muntzPowerLp (m0 : ℝ) (by linarith [Nat.cast_nonneg (α := ℝ) m0]) ∈
      (Submodule.span ℝ (Set.range fun j ↦
        MeasureTheory.muntzPowerLp (mu j) (by linarith [hmu_pos j]))).topologicalClosure := by
    rw [hL2_top]; trivial
  obtain ⟨g_lp, hg_span, hg_dist⟩ := (Metric.mem_closure_iff.mp <| by
    rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hp_mem) (ε / n) (div_pos hε hn_pos)
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg_span
  let q_approx : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    c.sum fun j a ↦ ((n : ℝ) * a / lam j) • muntzPower (lam j) (by linarith [hgt j])
  refine ⟨q_approx, ?_, ?_⟩
  · dsimp [q_approx]; rw [Finsupp.sum]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]; intro x
    have h_ind : MemLp ((Set.Icc (0 : ℝ) (x : ℝ)).indicator fun _ ↦ (1 : ℝ)) 2
        MeasureTheory.unitIntervalMeasure :=
      MemLp.of_bound (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable 1 (by
        filter_upwards with t; by_cases ht : t ∈ Set.Icc (0 : ℝ) (x : ℝ) <;> simp [ht])
    let ind_lp := h_ind.toLp ((Set.Icc (0 : ℝ) (x : ℝ)).indicator fun _ ↦ (1 : ℝ))
    have hind_norm : ‖ind_lp‖ ≤ 1 := MeasureTheory.norm_le_of_ae_bound_unitIcc zero_le_one (by
      filter_upwards [MemLp.coeFn_toLp h_ind] with t ht
      rw [ht]; by_cases htx : t ∈ Set.Icc (0 : ℝ) (x : ℝ) <;> simp [htx])
    have hinner (α : ℝ) (hα : 0 ≤ α) :
        ⟪ind_lp, MeasureTheory.muntzPowerLp α (by linarith)⟫_ℝ = (x : ℝ) ^ (α + 1) / (α + 1) := by
      rw [L2.inner_def]
      have hae : (fun t ↦ ⟪ind_lp t, MeasureTheory.muntzPowerLp α (by linarith) t⟫_ℝ) =ᵐ[
          MeasureTheory.unitIntervalMeasure]
            ((Set.Icc (0 : ℝ) (x : ℝ)).indicator fun t ↦ t ^ α) := by
        filter_upwards [MemLp.coeFn_toLp h_ind,
          MeasureTheory.coeFn_muntzPowerLp α (by linarith)] with t ht1 ht2
        rw [ht1, ht2]; by_cases htx : t ∈ Set.Icc (0 : ℝ) (x : ℝ) <;> simp [htx]
      rw [integral_congr_ae hae, MeasureTheory.unitIntervalMeasure,
        integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        Set.inter_eq_self_of_subset_left (Set.Icc_subset_Icc_right x.2.2),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le x.2.1,
        integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
    let diff_lp := MeasureTheory.muntzPowerLp (m0 : ℝ) (by linarith [Nat.cast_nonneg (α := ℝ) m0]) -
      c.sum fun j a ↦ a • MeasureTheory.muntzPowerLp (mu j) (by linarith [hmu_pos j])
    have hval : (muntzPower (n : ℝ) (Nat.cast_nonneg n) - q_approx) x =
        (n : ℝ) * ⟪ind_lp, diff_lp⟫_ℝ := by
      simp only [ContinuousMap.sub_apply, muntzPower_apply, q_approx, diff_lp, inner_sub_right]
      have h1 := hinner (m0 : ℝ) (Nat.cast_nonneg m0); rw [hm0_1] at h1
      have hsum_eval : (c.sum fun j a ↦ ((n : ℝ) * a / lam j) •
          muntzPower (lam j) (by linarith [hgt j])) x =
          (n : ℝ) * ⟪ind_lp, c.sum fun j a ↦
            a • MeasureTheory.muntzPowerLp (mu j) (by linarith [hmu_pos j])⟫_ℝ := by
        rw [Finsupp.sum, Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply, inner_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ContinuousMap.smul_apply, muntzPower_apply, smul_eq_mul, inner_smul_right,
          hinner (mu j) (hmu_pos j).le, show mu j + 1 = lam j from sub_add_cancel _ _]; ring
      rw [hsum_eval, h1, mul_sub]; congr 1; field_simp [hn_pos.ne']
    rw [Real.norm_eq_abs, hval, abs_mul, abs_of_pos hn_pos]
    have hdiff_lt : ‖diff_lp‖ < ε / n := by rwa [← dist_eq_norm]
    have hcs := le_trans (abs_real_inner_le_norm ind_lp diff_lp)
      (mul_le_of_le_one_left (norm_nonneg _) hind_norm)
    exact (mul_le_mul_of_nonneg_left hcs hn_pos.le).trans_lt
      (by simpa [mul_div_cancel₀ _ hn_pos.ne'] using mul_lt_mul_of_pos_left hdiff_lt hn_pos)

private theorem mem_topologicalClosure_muntzPower_of_bounded_below {lam : ℕ → ℝ}
    (hinj : Function.Injective lam) {δ : ℝ} (hδ : 0 < δ) (hlam : ∀ k, δ ≤ lam k)
    (hdiv : ¬ Summable (fun k ↦ 1 / lam k)) {n : ℕ} (hn : 1 ≤ n) :
    muntzPower (n : ℝ) (Nat.cast_nonneg n) ∈
      (Submodule.span ℝ
        (Set.range fun k ↦ muntzPower (lam k) (by linarith [hlam k]))).topologicalClosure := by
  let pB : ℕ → Prop := fun k ↦ lam k ≤ 1; by_cases hB_inf : (Set.ofPred pB).Infinite
  · obtain ⟨M, hM_gt⟩ := exists_nat_gt (1 / δ)
    have hM_real : (0 : ℝ) < M := lt_trans (one_div_pos.mpr hδ) hM_gt
    have hM_pos : 1 ≤ M := by
      by_contra! h0; rw [Nat.lt_one_iff.mp h0] at hM_real; norm_num at hM_real
    have hMδ : 1 < (M : ℝ) * δ := (div_lt_iff₀ hδ).mp hM_gt
    let idx := Nat.nth pB; let lam_tilde : ℕ → ℝ := fun j ↦ (M : ℝ) * lam (idx j)
    have htilde_inj : Function.Injective lam_tilde := fun i j hij ↦
      Nat.nth_injective hB_inf (hinj (mul_left_cancel₀ hM_real.ne' hij))
    have htilde_gt (j : ℕ) : 1 < lam_tilde j := by dsimp [lam_tilde]; nlinarith [hlam (idx j)]
    have htilde_div : ¬ Summable (fun j ↦ 1 / lam_tilde j) := fun hsum ↦ by
      have hconst : ¬ Summable (fun _ : ℕ ↦ (1 : ℝ) / M) :=
        mt Summable.tendsto_atTop_zero (by simp [hM_real.ne'])
      refine hconst (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_) hsum)
      exact one_div_le_one_div_of_le (by linarith [htilde_gt j])
        (by dsimp [lam_tilde]; nlinarith [Nat.nth_mem_of_infinite hB_inf j])
    let φ : C(Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) 1) :=
      ⟨fun t ↦ ⟨(t : ℝ) ^ (1 / (M : ℝ)), Real.rpow_nonneg t.2.1 _,
        Real.rpow_le_one t.2.1 t.2.2 (by positivity)⟩,
        ((Real.continuous_rpow_const (by positivity)).comp continuous_subtype_val).subtype_mk _⟩
    have hcomp_pow (α : ℝ) (hα : 0 ≤ α) :
        compCLM (R := ℝ) ℝ φ (muntzPower ((M : ℝ) * α) (by positivity)) = muntzPower α hα := by
      ext t; change ((t : ℝ) ^ (1 / (M : ℝ))) ^ ((M : ℝ) * α) = (t : ℝ) ^ α
      rw [← Real.rpow_mul t.2.1]; congr 1; field_simp [hM_real.ne']
    have himg := Submodule.topologicalClosure_map (compCLM (R := ℝ) ℝ φ) _
      (Submodule.mem_map_of_mem (mem_topologicalClosure_muntzPower_of_gt_one htilde_inj htilde_gt
        htilde_div (Nat.mul_pos hM_pos hn)))
    have hMn_eq : ((compCLM (R := ℝ) ℝ φ : C(Set.Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] _)
        (muntzPower ((M * n : ℕ) : ℝ) (Nat.cast_nonneg _))) =
          muntzPower (n : ℝ) (Nat.cast_nonneg n) := by
      ext t; change ((t : ℝ) ^ (1 / (M : ℝ))) ^ ((M * n : ℕ) : ℝ) = (t : ℝ) ^ (n : ℝ)
      rw [Nat.cast_mul, ← Real.rpow_mul t.2.1]; congr 1; field_simp [hM_real.ne']
    rw [hMn_eq] at himg; refine Submodule.topologicalClosure_mono ?_ himg
    rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    change compCLM (R := ℝ) ℝ φ (muntzPower ((M : ℝ) * lam (idx j)) _) ∈ _
    rw [hcomp_pow (lam (idx j)) (by linarith [hlam (idx j)])]
    exact Submodule.subset_span ⟨idx j, rfl⟩
  · have hfin : (Set.ofPred pB).Finite := Set.not_infinite.mp hB_inf
    let K : ℕ := hfin.toFinset.sup id + 1
    have hgt_tail (j : ℕ) : 1 < lam (j + K) := by
      by_contra! hle; have : j + K ≤ _ := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hle); omega
    refine Submodule.topologicalClosure_mono ?_
      (mem_topologicalClosure_muntzPower_of_gt_one (fun i j hij ↦ Nat.add_right_cancel (hinj hij))
        hgt_tail (fun hsum ↦ hdiv ((summable_nat_add_iff K).mp hsum)) hn)
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j + K, rfl⟩

private theorem not_topologicalClosure_insert_one_muntzPower_of_summable {lam : ℕ → ℝ}
    (hinj : Function.Injective lam) (hpos : ∀ k, 0 < lam k)
    (hsum : Summable (fun k ↦ 1 / lam k)) :
    (Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
      (Set.range fun k ↦ muntzPower (lam k) (hpos k).le))).topologicalClosure ≠ ⊤ := by
  intro htop; let lam0 : ℕ → ℝ := fun k ↦ match k with | 0 => 0 | k + 1 => lam k
  have hlam0_inj : Function.Injective lam0 := by
    rintro (_ | i) (_ | j) hij; · rfl
    · exfalso; change (0 : ℝ) = lam j at hij; linarith [hpos j]
    · exfalso; change lam i = 0 at hij; linarith [hpos i]
    · exact congrArg Nat.succ (hinj hij)
  have hlam0_half : ∀ k, -1 / 2 < lam0 k := by
    rintro (_ | k); · change -1 / 2 < (0 : ℝ); norm_num
    · change -1 / 2 < lam k; linarith [hpos k]
  have hsum_max : Summable (fun k ↦ 1 / max (lam0 k) 1) := (summable_nat_add_iff 1).mp <|
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ one_div_le_one_div_of_le (hpos k) (le_max_left (lam k) 1)) hsum
  obtain ⟨r, hr1, hr_ne_lam⟩ := MeasureTheory.exists_nat_pos_notMem_range_of_summable_inv hsum
  have hr_ne0 : ∀ k, (r : ℝ) ≠ lam0 k := by
    rintro (_ | k); · change (r : ℝ) ≠ 0; linarith [show (1 : ℝ) ≤ r by exact_mod_cast hr1]
    · exact hr_ne_lam k
  have hdist_pos := MeasureTheory.infDist_muntzPowerLp_pos_of_summable_inv
    hlam0_inj hlam0_half hsum_max hr1 hr_ne0
  have hqr_mem : muntzPower (r : ℝ) (Nat.cast_nonneg r) ∈ (Submodule.span ℝ
      (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
        (Set.range fun k ↦ muntzPower (lam k) (hpos k).le))).topologicalClosure := by
    rw [htop]; trivial
  have hsub : (Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
      (Set.range fun k ↦ muntzPower (lam k) (hpos k).le))).map
        (extendToLpCLM : C(Set.Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] _) ≤
      Submodule.span ℝ (Set.range fun k ↦ MeasureTheory.muntzPowerLp (lam0 k) (hlam0_half k)) := by
    rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨x, hx, rfl⟩
    change extendToLpCLM x ∈ _; rcases Set.mem_insert_iff.mp hx with rfl | ⟨k, rfl⟩
    · rw [← muntzPower_zero_eq_one, extendToLpCLM_muntzPower]; exact Submodule.subset_span ⟨0, rfl⟩
    · rw [extendToLpCLM_muntzPower]; exact Submodule.subset_span ⟨k + 1, rfl⟩
  have hmem_lp := Submodule.topologicalClosure_mono hsub
    (Submodule.topologicalClosure_map extendToLpCLM _ (Submodule.mem_map_of_mem hqr_mem))
  rw [show ((extendToLpCLM : C(Set.Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] _)
      (muntzPower (r : ℝ) (Nat.cast_nonneg r))) =
        MeasureTheory.muntzPowerLp (r : ℝ) (by linarith [Nat.cast_nonneg (α := ℝ) r]) from
      extendToLpCLM_muntzPower (r : ℝ) (Nat.cast_nonneg r),
    ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    Metric.mem_closure_iff_infDist_zero ⟨0, Submodule.zero_mem _⟩] at hmem_lp
  linarith

/-- Uniform Müntz–Szász completeness theorem on $C([0, 1], \mathbb{R})$: for any sequence
$(\lambda_k)_{k \in \mathbb{N}}$ of pairwise distinct exponents bounded away from zero, the linear
span of $\{1\} \cup \{t^{\lambda_k}\}$ is uniformly dense iff $\sum_k \lambda_k^{-1} = +\infty$. -/
theorem topologicalClosure_span_insert_one_muntzPower_eq_top_iff {lam : ℕ → ℝ}
    (hinj : Function.Injective lam) (hbound : ∃ δ > 0, ∀ k, δ ≤ lam k) :
    (Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
      (Set.range fun k ↦ muntzPower (lam k) (by
        obtain ⟨δ, hδ, hk⟩ := hbound; linarith [hk k])))).topologicalClosure = ⊤ ↔
      ¬ Summable (fun k ↦ 1 / lam k) := by
  obtain ⟨δ, hδ, hlam⟩ := hbound; have hpos (k : ℕ) : 0 < lam k := lt_of_lt_of_le hδ (hlam k)
  refine ⟨fun htop hsum ↦ not_topologicalClosure_insert_one_muntzPower_of_summable hinj hpos
    hsum htop, fun hdiv ↦ ?_⟩
  let U := Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
    (Set.range fun k ↦ muntzPower (lam k) (hpos k).le))
  rw [← top_le_iff, ← topologicalClosure_span_nat_muntzPower]
  refine Submodule.topologicalClosure_minimal _ ?_ U.isClosed_topologicalClosure
  rw [Submodule.span_le]; rintro _ ⟨_ | m, rfl⟩
  · simp only [Nat.cast_zero, muntzPower_zero_eq_one]
    exact Submodule.le_topologicalClosure U (Submodule.subset_span (Set.mem_insert _ _))
  · exact Submodule.topologicalClosure_mono (Submodule.span_mono (Set.subset_insert _ _))
      (mem_topologicalClosure_muntzPower_of_bounded_below hinj hδ hlam hdiv (Nat.succ_pos m))

/-- Uniform Müntz–Szász corollary for strictly increasing positive exponent sequences. -/
theorem topologicalClosure_span_insert_one_muntzPower_eq_top_iff_of_strictMono {lam : ℕ → ℝ}
    (hmono : StrictMono lam) (hpos0 : 0 < lam 0) :
    (Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
      (Set.range fun k ↦ muntzPower (lam k)
        (le_trans hpos0.le (hmono.monotone (Nat.zero_le k)))))).topologicalClosure = ⊤ ↔
      ¬ Summable (fun k ↦ 1 / lam k) :=
  topologicalClosure_span_insert_one_muntzPower_eq_top_iff hmono.injective
    ⟨lam 0, hpos0, fun k ↦ hmono.monotone (Nat.zero_le k)⟩

/-- Every function in the closed uniform span of $\{t^{\lambda_k} : k \in \mathbb{N}\}$ with
strictly positive exponents vanishes at $0$. -/
theorem eval_zero_eq_zero_of_mem_topologicalClosure_span_muntzPower {lam : ℕ → ℝ}
    (hpos : ∀ k, 0 < lam k) {f : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hf : f ∈ (Submodule.span ℝ
      (Set.range fun k ↦ muntzPower (lam k) (hpos k).le)).topologicalClosure) :
    f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 := by
  let x0 : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  refine Submodule.topologicalClosure_minimal _
    (t := LinearMap.ker (evalCLM (R := ℝ) x0).toLinearMap) ?_
    (isClosed_eq (evalCLM (R := ℝ) x0).continuous continuous_const) hf
  rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
  change muntzPower (lam k) (hpos k).le x0 = 0; simp [x0, Real.zero_rpow (hpos k).ne']

/-- The constant function $1 \in C([0, 1], \mathbb{R})$ does not belong to the closed uniform span
of $\{t^{\lambda_k} : k \in \mathbb{N}\}$ when all $\lambda_k > 0$. -/
theorem one_notMem_topologicalClosure_span_muntzPower {lam : ℕ → ℝ} (hpos : ∀ k, 0 < lam k) :
    (1 : C(Set.Icc (0 : ℝ) 1, ℝ)) ∉ (Submodule.span ℝ
      (Set.range fun k ↦ muntzPower (lam k) (hpos k).le)).topologicalClosure := fun hmem ↦ by
  have h0 := eval_zero_eq_zero_of_mem_topologicalClosure_span_muntzPower hpos hmem; norm_num at h0

/-- Exact characterization of the closed uniform span without $1$: when $(\lambda_k)$ is pairwise
distinct, bounded away from zero, and $\sum_k \lambda_k^{-1} = +\infty$, the closed uniform span
equals $\{f \in C([0, 1], \mathbb{R}) : f(0) = 0\}$. -/
theorem mem_topologicalClosure_span_muntzPower_iff_eval_zero_eq_zero {lam : ℕ → ℝ}
    (hinj : Function.Injective lam) (hbound : ∃ δ > 0, ∀ k, δ ≤ lam k)
    (hdiv : ¬ Summable (fun k ↦ 1 / lam k)) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    f ∈ (Submodule.span ℝ (Set.range fun k ↦ muntzPower (lam k) (by
        obtain ⟨δ, hδ, hk⟩ := hbound; linarith [hk k]))).topologicalClosure ↔
      f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 := by
  obtain ⟨δ, hδ, hlam⟩ := hbound; have hpos (k : ℕ) : 0 < lam k := lt_of_lt_of_le hδ (hlam k)
  let x0 : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  refine ⟨eval_zero_eq_zero_of_mem_topologicalClosure_span_muntzPower hpos, fun hf0 ↦ ?_⟩
  have htop := (topologicalClosure_span_insert_one_muntzPower_eq_top_iff hinj
    ⟨δ, hδ, hlam⟩).mpr hdiv
  have hf_mem : f ∈ (Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
      (Set.range fun k ↦ muntzPower (lam k) (hpos k).le))).topologicalClosure := by
    rw [htop]; trivial
  let proj0 : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ContinuousLinearMap.id ℝ _ - (evalCLM (R := ℝ) x0).smulRight 1
  have himg := Submodule.topologicalClosure_map proj0 _ (Submodule.mem_map_of_mem hf_mem)
  have hproj_f : (proj0 : C(Set.Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] _) f = f := by
    ext t; change f t - f x0 * 1 = f t; rw [hf0]; ring
  rw [hproj_f] at himg; refine Submodule.topologicalClosure_mono ?_ himg
  rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨x, hx, rfl⟩; change proj0 x ∈ _
  rcases Set.mem_insert_iff.mp hx with rfl | ⟨k, rfl⟩
  · simp [proj0]
  · rw [show proj0 (muntzPower (lam k) (hpos k).le) = muntzPower (lam k) (hpos k).le by
      ext t; simp [proj0, x0, Real.zero_rpow (hpos k).ne']]
    exact Submodule.subset_span ⟨k, rfl⟩

/-- Concrete divergent Müntz–Szász witness: the odd positive integers $\lambda_k = 2k + 1$ span a
dense subspace in both $L^2([0, 1], \mathbb{R})$ and (with $1$ adjoined) $C([0, 1], \mathbb{R})$. -/
theorem topologicalClosure_span_odd_muntzPower :
    (Submodule.span ℝ (Set.range fun k : ℕ ↦ MeasureTheory.muntzPowerLp (2 * (k : ℝ) + 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) k]))).topologicalClosure = ⊤ ∧
    (Submodule.span ℝ (insert 1 (Set.range fun k : ℕ ↦
      muntzPower (2 * (k : ℝ) + 1) (by positivity)))).topologicalClosure = ⊤ := by
  have hmono : StrictMono (fun k : ℕ ↦ (2 * (k : ℝ) + 1)) := fun i j hij ↦ by
    linarith [show (i : ℝ) < j from Nat.cast_lt.mpr hij]
  have hdiv : ¬ Summable (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1)) := fun hsum ↦
    Real.not_summable_one_div_natCast <| (summable_nat_add_iff 1).mp <| by
      simpa using Summable.of_nonneg_of_le (g := fun k : ℕ ↦ 1 / ((k : ℝ) + 1))
        (fun _ ↦ by positivity) (fun k ↦ by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) k]) (hsum.mul_left 2)
  exact ⟨(MeasureTheory.topologicalClosure_span_muntzPowerLp_eq_top_iff
      hmono.injective (fun _ ↦ by positivity)).mpr hdiv,
    (topologicalClosure_span_insert_one_muntzPower_eq_top_iff_of_strictMono hmono (by norm_num)).mpr
      hdiv⟩

/-- Concrete convergent Müntz–Szász witness: the positive squares $\lambda_k = (k + 1)^2$ fail to
span a dense subspace in $L^2([0, 1], \mathbb{R})$ or $C([0, 1], \mathbb{R})$. -/
theorem topologicalClosure_span_sq_muntzPower_ne_top :
    (Submodule.span ℝ (Set.range fun k : ℕ ↦ MeasureTheory.muntzPowerLp (((k : ℝ) + 1) ^ 2)
      (by linarith [sq_nonneg ((k : ℝ) + 1)]))).topologicalClosure ≠ ⊤ ∧
    (Submodule.span ℝ (insert 1 (Set.range fun k : ℕ ↦
      muntzPower (((k : ℝ) + 1) ^ 2) (by positivity)))).topologicalClosure ≠ ⊤ := by
  have hmono : StrictMono (fun k : ℕ ↦ (((k : ℝ) + 1) ^ 2)) := fun i j hij ↦ by
    nlinarith [show 0 < (i : ℝ) + 1 by positivity, show (i : ℝ) < j from Nat.cast_lt.mpr hij]
  have hsum : Summable (fun k : ℕ ↦ 1 / (((k : ℝ) + 1) ^ 2)) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  exact ⟨fun h ↦ ((MeasureTheory.topologicalClosure_span_muntzPowerLp_eq_top_iff
      hmono.injective (fun _ ↦ by positivity)).mp h) hsum,
    fun h ↦ ((topologicalClosure_span_insert_one_muntzPower_eq_top_iff_of_strictMono
      hmono (by norm_num)).mp h) hsum⟩
end ContinuousMap

end
