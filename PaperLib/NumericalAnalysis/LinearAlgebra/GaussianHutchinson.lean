module

public import PaperLib.Analysis.Matrix.MetricEquivalence
public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import PaperLib.Probability.Concentration.HansonWright.Hutchinson
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

import PaperLib.Probability.Concentration.GaussianQuadraticForm
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Symmetric Frobenius and Positive Semidefinite Gaussian Hutchinson Concentration

Sharp sub-gamma and Weierstrass MGF concentration inequalities for Gaussian quadratic forms and
multi-sample Gaussian Hutchinson stochastic trace estimation
(`ProbabilityTheory.hutchinsonSampleEst`) on real symmetric and positive semidefinite matrices:

1. **Frobenius–spectral–trace bridges**: positive semidefinite Frobenius-to-trace inequality
   `‖A‖_F ≤ A.trace` and Kronecker quadratic-form identity
   `‖D₂ * G * W‖_F ^ 2 = ⟪vec(G), ((D₂ᵀ * D₂) ⊗ₖ (W * Wᵀ)) vec(G)⟫` (building on
   `Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self` and `Matrix.l2_opNorm_le_frobenius`).
2. **Symmetric Gaussian Hutchinson concentration**: two-sided sub-gamma MGF bounds from
   `GaussianQuadraticForm` summed across `m` independent standard Gaussian probe vectors yield the
   sharp deviation quantile `2 * ‖A‖_F * √(u / m) + 2 * ‖A‖_2 * (u / m)` with failure probability
   at most `2 * exp (-u)`, together with high-probability Frobenius error bounds.
3. **Positive semidefinite relative-error sample complexity**: `(ε, δ)` relative trace
   approximation for all real positive semidefinite matrices at `m ≥ 20 * log(2 / δ) / ε ^ 2` when
   `0 < ε ≤ 5`, and unconditionally for all `ε > 0` at
   `m ≥ max (20 / ε ^ 2) (8 / ε) * log(2 / δ)`.
4. **Weierstrass MGF and Kronecker Gaussian quadratic-form tails**: trace-only Weierstrass MGF
   concentration `P(⟪x, M x⟫ > 5 s² M.trace) ≤ exp (-s²)` for `s ≥ 1` and Kronecker diagonal
   sub-gamma upper tails used in randomized range finding.

## Main declarations

- `Matrix.PosSemidef.frobenius_norm_le_trace`,
  `Matrix.frobenius_norm_sq_mul_mul_eq_kronecker_quadForm`,
  `Matrix.posSemidef_diagonal_kronecker`.
- `ProbabilityTheory.measureReal_abs_hutchinsonSampleEst_sub_trace_gt_le_gaussian_symm`,
  `ProbabilityTheory.measureReal_abs_hutchinsonSampleEst_sub_trace_ge_le_gaussian_symm`,
  `ProbabilityTheory.measureReal_abs_hutchinsonSampleEst_sub_trace_le_ge_gaussian_symm`,
  `ProbabilityTheory.measureReal_abs_hutchinsonSampleEst_sub_trace_le_ge_gaussian_frobenius`.
- `ProbabilityTheory.measureReal_abs_hutchinsonSampleEst_sub_trace_le_ge_gaussian_posSemidef`,
  `ProbabilityTheory.measureReal_abs_hutchinsonSampleEst_sub_trace_lt_ge_gaussian_posSemidef`
  (plus `0 < ε ≤ 5` specializations `..._of_le_five`).
- `ProbabilityTheory.measureReal_inner_toEuclideanLin_gt_five_sq_mul_trace_stdGaussian_le`,
  `ProbabilityTheory.measureReal_inner_diagonal_kronecker_gt_stdGaussian_le`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Kronecker Matrix NNReal RealInnerProductSpace

namespace Matrix

section FrobeniusSpectralBridge

variable {n : Type*} [Fintype n]

open scoped Matrix.Norms.Frobenius in
/-- For a real positive semidefinite matrix `A`, its Frobenius norm is at most its trace. -/
theorem PosSemidef.frobenius_norm_le_trace {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    ‖A‖ ≤ A.trace := by
  have hsq : ‖A‖ ^ 2 ≤ A.trace ^ 2 := by
    rw [← hA.isHermitian.trace_mul_self_eq_frobenius_norm_sq]
    exact hA.trace_mul_self_le_trace_sq
  exact le_of_sq_le_sq hsq hA.trace_nonneg

end FrobeniusSpectralBridge

end Matrix

namespace ProbabilityTheory

section GaussianHutchinson

variable {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] {P : Measure Ω}

omit [MeasurableSpace Ω] in
private lemma inner_toLp_toEuclideanLin_eq_hutchinsonEst [DecidableEq n] (A : Matrix n n ℝ)
    (v : n → Ω → ℝ) (ω : Ω) :
    ⟪WithLp.toLp 2 (fun i ↦ v i ω), A.toEuclideanLin (WithLp.toLp 2 (fun i ↦ v i ω))⟫ =
      hutchinsonEst A v ω := by
  simp only [hutchinsonEst_def, quadForm_def, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma hasLaw_toLp_of_pi_gaussianReal {Z : n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ Z i ω) (stdGaussian (EuclideanSpace ℝ n)) P := by
  have hpi : HasLaw (fun ω i ↦ Z i ω) (Measure.pi fun _ : n ↦ gaussianReal 0 1) P := by
    refine ⟨AEMeasurable.of_eval fun i ↦ (hZ i).aemeasurable, ?_⟩
    rw [hindep.map_fun_eq_pi_map fun i ↦ (hZ i).aemeasurable]
    congr 1; funext i; exact (hZ i).map_eq
  have htoLp : HasLaw (WithLp.toLp 2 : (n → ℝ) → EuclideanSpace ℝ n)
      (stdGaussian (EuclideanSpace ℝ n)) (Measure.pi fun _ : n ↦ gaussianReal 0 1) :=
    ⟨(WithLp.measurable_toLp 2 (n → ℝ)).aemeasurable, map_pi_eq_stdGaussian⟩
  exact htoLp.comp hpi

private lemma iIndepFun_hutchinson_rows {n' : Type*} [Finite n'] {m : ℕ}
    {X : Fin m → n' → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin m × n' ↦ X p.1 p.2) P)
    (hmeas : ∀ q i, AEMeasurable (X q i) P) :
    iIndepFun (fun q ω i ↦ X q i ω) P := by
  have := Fintype.ofFinite n'
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun q ↦ AEMeasurable.of_eval fun i ↦ hmeas q i)]
  let e : (Fin m × n' → ℝ) ≃ᵐ (Fin m → n' → ℝ) :=
    ⟨Equiv.curry (Fin m) n' ℝ,
      measurable_pi_iff.mpr fun q ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (q, i),
      measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)⟩
  have he_map : (Measure.pi fun q : Fin m ↦ Measure.pi fun i : n' ↦ P.map (X q i)).map e.symm =
      Measure.pi fun p : Fin m × n' ↦ P.map (X p.1 p.2) := by
    have (q : Fin m) (i : n') : IsProbabilityMeasure (P.map (X q i)) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable (hmeas q i) .univ, Set.preimage_univ, measure_univ]⟩
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply e.symm.measurable (.univ_pi hs), show e.symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi fun q : Fin m ↦ Set.univ.pi fun i : n' ↦ s (q, i) by
        ext f; simp [e, Equiv.curry, Set.mem_pi], Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type fun p : Fin m × n' ↦ P.map (X p.1 p.2) (s p)).symm
  rw [show P.map (fun ω q i ↦ X q i ω) =
        (P.map (fun (ω : Ω) (p : Fin m × n') ↦ X p.1 p.2 ω)).map e by
      rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
        (AEMeasurable.of_eval fun p ↦ hmeas p.1 p.2)]; rfl,
    show P.map (fun (ω : Ω) (p : Fin m × n') ↦ X p.1 p.2 ω) =
        Measure.pi fun p ↦ P.map (X p.1 p.2)
      from hindep.map_fun_eq_pi_map fun p ↦ hmeas p.1 p.2, ← he_map,
    Measure.map_map e.measurable e.symm.measurable]
  simp only [MeasurableEquiv.self_comp_symm, Measure.map_id]; congr 1; funext q
  exact ((hindep.precomp (g := fun i ↦ (q, i))
    (fun _ _ h ↦ (Prod.mk.inj h).2)).map_fun_eq_pi_map fun i ↦ hmeas q i).symm

private lemma hasTwoSidedSubGammaMGF_hutchinsonSampleEst_sub_trace_gaussian [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) {m : ℕ} (hm : 0 < m)
    {X : Fin m → n → Ω → ℝ} (hindep : iIndepFun (fun p : Fin m × n ↦ X p.1 p.2) P)
    (hX : ∀ q i, HasLaw (X q i) (gaussianReal 0 1) P) :
    HasTwoSidedSubGammaMGF (fun ω ↦ hutchinsonSampleEst A m X ω - A.trace)
      (2 * Real.toNNReal (A * A).trace / (m : ℝ≥0))
      (2 * (open scoped Matrix.Norms.L2Operator in ‖A‖₊) / (m : ℝ≥0)) P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hHerm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have hsingle (q : Fin m) :
      HasTwoSidedSubGammaMGF (fun ω ↦ hutchinsonEst A (X q) ω - A.trace)
        (2 * Real.toNNReal (A * A).trace)
        (2 * (open scoped Matrix.Norms.L2Operator in ‖A‖₊)) P := by
    have hind_q := hindep.precomp (g := fun i ↦ (q, i)) (fun _ _ h ↦ (Prod.mk.inj h).2)
    have hlaw_q := hasLaw_toLp_of_pi_gaussianReal hind_q (hX q)
    have hsub := hlaw_q.hasTwoSidedSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian hHerm
    exact hsub.congr (.of_forall fun ω ↦ by
      simpa using congrArg (· - A.trace) (inner_toLp_toEuclideanLin_eq_hutchinsonEst A (X q) ω))
  have hind_est : iIndepFun (fun q ω ↦ hutchinsonEst A (X q) ω - A.trace) P := by
    simp_rw [hutchinsonEst_def, quadForm_def]
    exact (iIndepFun_hutchinson_rows hindep fun q i ↦ (hX q i).aemeasurable).comp
      (fun _ x ↦ (∑ i : n, ∑ j : n, A i j * x i * x j) - A.trace) (fun _ ↦ by fun_prop)
  have hscaled := (HasTwoSidedSubGammaMGF.sum_of_iIndepFun hind_est
    (v := fun _ ↦ 2 * Real.toNNReal (A * A).trace)
    (c := fun _ ↦ 2 * (open scoped Matrix.Norms.L2Operator in ‖A‖₊))
    (s := Finset.univ) (fun q _ ↦ hsingle q)).const_mul ((m : ℝ)⁻¹)
  have hmr : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hinv : ‖(m : ℝ)⁻¹‖ = (m : ℝ)⁻¹ :=
    by rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hm))]
  rw [show (fun ω ↦ (m : ℝ)⁻¹ * ∑ q : Fin m, (hutchinsonEst A (X q) ω - A.trace)) =
      fun ω ↦ hutchinsonSampleEst A m X ω - A.trace from
    funext fun ω ↦ (hutchinsonSampleEst_sub_trace A hm X ω).symm] at hscaled
  refine hscaled.mono ?_ ?_
  · change ((‖(m : ℝ)⁻¹‖₊ ^ 2 * ∑ _q : Fin m, (2 * Real.toNNReal (A * A).trace) : ℝ≥0) : ℝ) ≤
      ((2 * Real.toNNReal (A * A).trace / (m : ℝ≥0) : ℝ≥0) : ℝ)
    push_cast; rw [hinv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by field_simp [hmr])
  · change ((‖(m : ℝ)⁻¹‖₊ *
        Finset.univ.sup (fun _ : Fin m ↦
          2 * (open scoped Matrix.Norms.L2Operator in ‖A‖₊)) : ℝ≥0) : ℝ) ≤
      ((2 * (open scoped Matrix.Norms.L2Operator in ‖A‖₊) / (m : ℝ≥0) : ℝ≥0) : ℝ)
    rw [Finset.sup_const ⟨⟨0, hm⟩, Finset.mem_univ _⟩]; push_cast; rw [hinv]
    exact le_of_eq (by field_simp [hmr])

private lemma hutchinson_quantile_eq [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsSymm)
    {m : ℕ} {u : ℝ} :
    √(2 * ((2 * Real.toNNReal (A * A).trace / (m : ℝ≥0) : ℝ≥0) : ℝ) * u) +
        ((2 * (open scoped Matrix.Norms.L2Operator in ‖A‖₊) / (m : ℝ≥0) : ℝ≥0) : ℝ) * u =
      2 * (open scoped Matrix.Norms.Frobenius in ‖A‖) * √(u / m) +
        2 * (open scoped Matrix.Norms.L2Operator in ‖A‖) * (u / m) := by
  have hHerm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  open scoped Matrix.Norms.Frobenius in
  have htr_sq : (A * A).trace = ‖A‖ ^ 2 := hHerm.trace_mul_self_eq_frobenius_norm_sq
  push_cast
  rw [Real.coe_toNNReal _ hHerm.trace_mul_self_nonneg, htr_sq,
    show 2 * (2 * (open scoped Matrix.Norms.Frobenius in ‖A‖) ^ 2 / (m : ℝ)) * u =
      (2 * (open scoped Matrix.Norms.Frobenius in ‖A‖)) ^ 2 * (u / (m : ℝ)) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    show 2 * (open scoped Matrix.Norms.L2Operator in ‖A‖) / (m : ℝ) * u =
      2 * (open scoped Matrix.Norms.L2Operator in ‖A‖) * (u / (m : ℝ)) by ring]

private lemma aemeasurable_hutchinsonSampleEst {A : Matrix n n ℝ} {m : ℕ}
    {X : Fin m → n → Ω → ℝ} (hX : ∀ q i, HasLaw (X q i) (gaussianReal 0 1) P) :
    AEMeasurable (fun ω ↦ hutchinsonSampleEst A m X ω) P := by
  simp_rw [hutchinsonSampleEst_def, hutchinsonEst_def, quadForm_def]
  exact (Finset.aemeasurable_fun_sum Finset.univ fun q _ ↦
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
        ((hX q i).aemeasurable.const_mul (A i j)).mul (hX q j).aemeasurable).const_mul _

/-- **Sharp symmetric Frobenius-and-spectral Gaussian Hutchinson upper-tail bound**:
for any real symmetric matrix `A`, `0 < m` independent standard Gaussian probe vectors, and
`u ≥ 0`, `P(|hutchinsonSampleEst A m X - A.trace| > 2 ‖A‖_F √(u/m) + 2 ‖A‖_2 (u/m)) ≤ 2 exp (-u)`.
-/
theorem measureReal_abs_hutchinsonSampleEst_sub_trace_gt_le_gaussian_symm [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) {m : ℕ} (hm : 0 < m)
    {X : Fin m → n → Ω → ℝ} (hindep : iIndepFun (fun p : Fin m × n ↦ X p.1 p.2) P)
    (hX : ∀ q i, HasLaw (X q i) (gaussianReal 0 1) P) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | 2 * (open scoped Matrix.Norms.Frobenius in ‖A‖) * √(u / m) +
        2 * (open scoped Matrix.Norms.L2Operator in ‖A‖) * (u / m) <
        |hutchinsonSampleEst A m X ω - A.trace|} ≤ 2 * Real.exp (-u) := by
  have hsg := hasTwoSidedSubGammaMGF_hutchinsonSampleEst_sub_trace_gaussian hA hm hindep hX
  simpa only [hutchinson_quantile_eq hA] using hsg.measureReal_abs_gt_quantile_le hu

/-- **Weak-threshold symmetric Gaussian Hutchinson upper-tail bound** (for nonzero symmetric `A`):
for `A.IsSymm`, `A ≠ 0`, `0 < m`, and `u ≥ 0`,
`P(|hutchinsonSampleEst A m X - A.trace| ≥ 2 ‖A‖_F √(u/m) + 2 ‖A‖_2 (u/m)) ≤ 2 exp (-u)`. -/
theorem measureReal_abs_hutchinsonSampleEst_sub_trace_ge_le_gaussian_symm [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (hA0 : A ≠ 0) {m : ℕ} (hm : 0 < m)
    {X : Fin m → n → Ω → ℝ} (hindep : iIndepFun (fun p : Fin m × n ↦ X p.1 p.2) P)
    (hX : ∀ q i, HasLaw (X q i) (gaussianReal 0 1) P) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | 2 * (open scoped Matrix.Norms.Frobenius in ‖A‖) * √(u / m) +
        2 * (open scoped Matrix.Norms.L2Operator in ‖A‖) * (u / m) ≤
        |hutchinsonSampleEst A m X ω - A.trace|} ≤ 2 * Real.exp (-u) := by
  have hHerm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have htr_pos : 0 < (A * A).trace := lt_of_le_of_ne hHerm.trace_mul_self_nonneg
    (Ne.symm (hHerm.trace_mul_self_eq_zero_iff.not.mpr hA0))
  have hv_pos : 0 < 2 * Real.toNNReal (A * A).trace / (m : ℝ≥0) :=
    div_pos (mul_pos zero_lt_two (Real.toNNReal_pos.mpr htr_pos)) (Nat.cast_pos.mpr hm)
  have hsg := hasTwoSidedSubGammaMGF_hutchinsonSampleEst_sub_trace_gaussian hA hm hindep hX
  simpa only [hutchinson_quantile_eq hA] using
    hsg.measureReal_abs_ge_quantile_le (Or.inl hv_pos) hu

/-- **High-probability symmetric Frobenius-and-spectral Gaussian Hutchinson bound**:
for any real symmetric matrix `A` (including `A = 0`), `0 < m`, and `u ≥ 0`,
`1 - 2 exp (-u) ≤ P(|hutchinsonSampleEst A m X - A.trace| ≤ 2 ‖A‖_F √(u/m) + 2 ‖A‖_2 (u/m))`. -/
theorem measureReal_abs_hutchinsonSampleEst_sub_trace_le_ge_gaussian_symm [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) {m : ℕ} (hm : 0 < m)
    {X : Fin m → n → Ω → ℝ} (hindep : iIndepFun (fun p : Fin m × n ↦ X p.1 p.2) P)
    (hX : ∀ q i, HasLaw (X q i) (gaussianReal 0 1) P) {u : ℝ} (hu : 0 ≤ u) :
    1 - 2 * Real.exp (-u) ≤
      P.real {ω | |hutchinsonSampleEst A m X ω - A.trace| ≤
        2 * (open scoped Matrix.Norms.Frobenius in ‖A‖) * √(u / m) +
          2 * (open scoped Matrix.Norms.L2Operator in ‖A‖) * (u / m)} := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set q : ℝ := 2 * (open scoped Matrix.Norms.Frobenius in ‖A‖) * √(u / m) +
    2 * (open scoped Matrix.Norms.L2Operator in ‖A‖) * (u / m)
  have hnull : NullMeasurableSet {ω | q < |hutchinsonSampleEst A m X ω - A.trace|} P :=
    nullMeasurableSet_lt aemeasurable_const
      ((aemeasurable_hutchinsonSampleEst hX).sub_const A.trace).norm
  have hcompl : {ω | |hutchinsonSampleEst A m X ω - A.trace| ≤ q} =
      {ω | q < |hutchinsonSampleEst A m X ω - A.trace|}ᶜ := by
    ext ω; simp [not_lt]
  rw [hcompl, probReal_compl_eq_one_sub₀ hnull]
  linarith [measureReal_abs_hutchinsonSampleEst_sub_trace_gt_le_gaussian_symm hA hm hindep hX hu]

/-- **High-probability symmetric Frobenius Gaussian Hutchinson bound** (for `0 < δ ≤ 1`, `0 < m`):
with probability at least `1 - δ`,
`|hutchinsonSampleEst A m X - A.trace| ≤ (2 √(log(2/δ)/m) + 2 (log(2/δ)/m)) * ‖A‖_F`. -/
theorem measureReal_abs_hutchinsonSampleEst_sub_trace_le_ge_gaussian_frobenius [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) {m : ℕ} (hm : 0 < m)
    {X : Fin m → n → Ω → ℝ} (hindep : iIndepFun (fun p : Fin m × n ↦ X p.1 p.2) P)
    (hX : ∀ q i, HasLaw (X q i) (gaussianReal 0 1) P) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤
      P.real {ω | |hutchinsonSampleEst A m X ω - A.trace| ≤
        (2 * √(Real.log (2 / δ) / m) + 2 * (Real.log (2 / δ) / m)) *
          (open scoped Matrix.Norms.Frobenius in ‖A‖)} := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set u : ℝ := Real.log (2 / δ)
  have hu : 0 ≤ u := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hexp : 2 * Real.exp (-u) = δ := by
    rw [Real.exp_neg, Real.exp_log (div_pos two_pos hδ0), inv_div]; ring
  have hq_le : 2 * (open scoped Matrix.Norms.Frobenius in ‖A‖) * √(u / m) +
      2 * (open scoped Matrix.Norms.L2Operator in ‖A‖) * (u / m) ≤
      (2 * √(u / m) + 2 * (u / m)) * (open scoped Matrix.Norms.Frobenius in ‖A‖) := by
    have hop := Matrix.l2_opNorm_le_frobenius A
    have hmul := mul_le_mul_of_nonneg_right hop
      (mul_nonneg zero_le_two (div_nonneg hu (Nat.cast_nonneg m)))
    linarith
  have hsub : {ω | |hutchinsonSampleEst A m X ω - A.trace| ≤
      2 * (open scoped Matrix.Norms.Frobenius in ‖A‖) * √(u / m) +
        2 * (open scoped Matrix.Norms.L2Operator in ‖A‖) * (u / m)} ⊆
      {ω | |hutchinsonSampleEst A m X ω - A.trace| ≤
        (2 * √(u / m) + 2 * (u / m)) * (open scoped Matrix.Norms.Frobenius in ‖A‖)} :=
    fun _ hω ↦ hω.trans hq_le
  have hge := measureReal_abs_hutchinsonSampleEst_sub_trace_le_ge_gaussian_symm hA hm hindep hX hu
  rw [hexp] at hge
  exact hge.trans (measureReal_mono hsub)

private lemma hutchinson_psd_coeff_lt_of_le_five {ε δ : ℝ} {m : ℕ}
    (hε0 : 0 < ε) (hε5 : ε ≤ 5) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm_ge : 20 * Real.log (2 / δ) / ε ^ 2 ≤ (m : ℝ)) :
    2 * √(Real.log (2 / δ) / m) + 2 * (Real.log (2 / δ) / m) < ε := by
  set u : ℝ := Real.log (2 / δ)
  have hu : 0 < u := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm_ge
  have hum : u / m ≤ ε ^ 2 / 20 := by
    rw [div_le_div_iff₀ hm_pos (by norm_num)]
    have h1 := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hm_ge
    linarith
  have hsqrt_hum : √(u / m) ≤ ε / (2 * √5) := by
    refine (Real.sqrt_le_sqrt hum).trans_eq ?_
    rw [show ε ^ 2 / 20 = (ε / (2 * √5)) ^ 2 by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring,
      Real.sqrt_sq (by positivity)]
  have hsqrt5 : (2 : ℝ) < √5 := by
    rw [← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  calc 2 * √(u / m) + 2 * (u / m)
      ≤ 2 * (ε / (2 * √5)) + 2 * (ε ^ 2 / 20) := by linarith
    _ = ε * (1 / √5 + ε / 10) := by ring
    _ ≤ ε * (1 / √5 + 1 / 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hε0.le
        linarith
    _ < ε * 1 := by
        refine mul_lt_mul_of_pos_left ?_ hε0
        have hinv5 : 1 / √5 < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hsqrt5
        linarith
    _ = ε := mul_one ε

private lemma hutchinson_psd_coeff_lt_uncond {ε δ : ℝ} {m : ℕ}
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm_ge : max (20 / ε ^ 2) (8 / ε) * Real.log (2 / δ) ≤ (m : ℝ)) :
    2 * √(Real.log (2 / δ) / m) + 2 * (Real.log (2 / δ) / m) < ε := by
  set u : ℝ := Real.log (2 / δ)
  have hu : 0 < u := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm_ge
  have hm1 : 20 * u / ε ^ 2 ≤ (m : ℝ) := by
    calc 20 * u / ε ^ 2 = (20 / ε ^ 2) * u := by ring
      _ ≤ max (20 / ε ^ 2) (8 / ε) * u := mul_le_mul_of_nonneg_right (le_max_left _ _) hu.le
      _ ≤ (m : ℝ) := hm_ge
  have hm2 : 8 * u / ε ≤ (m : ℝ) := by
    calc 8 * u / ε = (8 / ε) * u := by ring
      _ ≤ max (20 / ε ^ 2) (8 / ε) * u := mul_le_mul_of_nonneg_right (le_max_right _ _) hu.le
      _ ≤ (m : ℝ) := hm_ge
  have hum1 : u / m ≤ ε ^ 2 / 20 := by
    rw [div_le_div_iff₀ hm_pos (by norm_num)]
    linarith [(div_le_iff₀ (sq_pos_of_pos hε0)).mp hm1]
  have hum2 : u / m ≤ ε / 8 := by
    rw [div_le_div_iff₀ hm_pos (by norm_num)]
    linarith [(div_le_iff₀ hε0).mp hm2]
  have hsqrt5 : (2 : ℝ) < √5 := by
    rw [← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_hum : 2 * √(u / m) ≤ ε / √5 := by
    have h1 : √(u / m) ≤ ε / (2 * √5) := (Real.sqrt_le_sqrt hum1).trans_eq <| by
      rw [show ε ^ 2 / 20 = (ε / (2 * √5)) ^ 2 by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring,
        Real.sqrt_sq (by positivity)]
    exact (mul_le_mul_of_nonneg_left h1 zero_le_two).trans_eq (by ring)
  have h2' : 2 * (u / m) ≤ ε / 4 := by linarith
  have hdiv5 : ε / √5 < ε / 2 := div_lt_div_of_pos_left hε0 (by norm_num) hsqrt5
  linarith

private lemma measureReal_abs_hutchinsonSampleEst_sub_trace_lt_ge_of_coeff
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {m : ℕ}
    {X : Fin m → n → Ω → ℝ} (hindep : iIndepFun (fun p : Fin m × n ↦ X p.1 p.2) P)
    (hX : ∀ q i, HasLaw (X q i) (gaussianReal 0 1) P)
    {ε δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hm : 0 < m)
    (hcoeff : 2 * √(Real.log (2 / δ) / m) + 2 * (Real.log (2 / δ) / m) < ε) :
    (1 - δ ≤ P.real {ω | |hutchinsonSampleEst A m X ω - A.trace| ≤ ε * A.trace}) ∧
      (0 < A.trace →
        1 - δ ≤ P.real {ω | |hutchinsonSampleEst A m X ω - A.trace| < ε * A.trace}) := by
  classical
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hu : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hbase := measureReal_abs_hutchinsonSampleEst_sub_trace_le_ge_gaussian_frobenius
    hA.isHermitian.isSymm hm hindep hX hδ0 hδ1.le
  have htr_le : (2 * √(Real.log (2 / δ) / m) + 2 * (Real.log (2 / δ) / m)) *
      (open scoped Matrix.Norms.Frobenius in ‖A‖) ≤
      (2 * √(Real.log (2 / δ) / m) + 2 * (Real.log (2 / δ) / m)) * A.trace :=
    mul_le_mul_of_nonneg_left hA.frobenius_norm_le_trace (by positivity)
  refine ⟨hbase.trans (measureReal_mono fun _ hω ↦ hω.trans
      (htr_le.trans (mul_le_mul_of_nonneg_right hcoeff.le hA.trace_nonneg))),
    fun hAtr ↦ hbase.trans (measureReal_mono fun _ hω ↦ hω.trans_lt
      (htr_le.trans_lt (mul_lt_mul_of_pos_right hcoeff hAtr)))⟩

/-- **PSD relative-error Gaussian Hutchinson bound (`0 < ε ≤ 5`, `m ≥ 20 log(2/δ) / ε²`)**:
for any positive semidefinite matrix `A` (including `A = 0`), `0 < ε ≤ 5`, `0 < δ < 1`, and
`m ≥ 20 * log (2 / δ) / ε ^ 2`, `|hutchinsonSampleEst A m X - A.trace| ≤ ε * A.trace` holds with
probability at least `1 - δ`. -/
theorem measureReal_abs_hutchinsonSampleEst_sub_trace_le_ge_gaussian_posSemidef_of_le_five
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {m : ℕ}
    {X : Fin m → n → Ω → ℝ} (hindep : iIndepFun (fun p : Fin m × n ↦ X p.1 p.2) P)
    (hX : ∀ q i, HasLaw (X q i) (gaussianReal 0 1) P)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε5 : ε ≤ 5) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm_ge : 20 * Real.log (2 / δ) / ε ^ 2 ≤ (m : ℝ)) :
    1 - δ ≤ P.real {ω | |hutchinsonSampleEst A m X ω - A.trace| ≤ ε * A.trace} := by
  have hu : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  exact (measureReal_abs_hutchinsonSampleEst_sub_trace_lt_ge_of_coeff hA hindep hX hδ0 hδ1
    (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm_ge))
    (hutchinson_psd_coeff_lt_of_le_five hε0 hε5 hδ0 hδ1 hm_ge)).1

/-- **Strict PSD relative-error Gaussian Hutchinson bound (`0 < ε ≤ 5`, `0 < A.trace`)**:
when `0 < A.trace`, `|hutchinsonSampleEst A m X - A.trace| < ε * A.trace` holds with probability
at least `1 - δ`. -/
theorem measureReal_abs_hutchinsonSampleEst_sub_trace_lt_ge_gaussian_posSemidef_of_le_five
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (hAtr : 0 < A.trace) {m : ℕ}
    {X : Fin m → n → Ω → ℝ} (hindep : iIndepFun (fun p : Fin m × n ↦ X p.1 p.2) P)
    (hX : ∀ q i, HasLaw (X q i) (gaussianReal 0 1) P)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε5 : ε ≤ 5) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm_ge : 20 * Real.log (2 / δ) / ε ^ 2 ≤ (m : ℝ)) :
    1 - δ ≤ P.real {ω | |hutchinsonSampleEst A m X ω - A.trace| < ε * A.trace} := by
  have hu : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  exact (measureReal_abs_hutchinsonSampleEst_sub_trace_lt_ge_of_coeff hA hindep hX hδ0 hδ1
    (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm_ge))
    (hutchinson_psd_coeff_lt_of_le_five hε0 hε5 hδ0 hδ1 hm_ge)).2 hAtr

/-- **Unconditional all-`ε` PSD Gaussian Hutchinson relative-error bound**:
for every `ε > 0`, `0 < δ < 1`, any `A.PosSemidef` (including `A = 0`), and
`m ≥ max (20 / ε²) (8 / ε) * log (2 / δ)`,
`|hutchinsonSampleEst A m X - A.trace| ≤ ε * A.trace` holds with probability at least `1 - δ`. -/
theorem measureReal_abs_hutchinsonSampleEst_sub_trace_le_ge_gaussian_posSemidef
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {m : ℕ}
    {X : Fin m → n → Ω → ℝ} (hindep : iIndepFun (fun p : Fin m × n ↦ X p.1 p.2) P)
    (hX : ∀ q i, HasLaw (X q i) (gaussianReal 0 1) P)
    {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm_ge : max (20 / ε ^ 2) (8 / ε) * Real.log (2 / δ) ≤ (m : ℝ)) :
    1 - δ ≤ P.real {ω | |hutchinsonSampleEst A m X ω - A.trace| ≤ ε * A.trace} := by
  have hu : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  exact (measureReal_abs_hutchinsonSampleEst_sub_trace_lt_ge_of_coeff hA hindep hX hδ0 hδ1
    (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm_ge))
    (hutchinson_psd_coeff_lt_uncond hε0 hδ0 hδ1 hm_ge)).1

/-- **Strict unconditional all-`ε` PSD Gaussian Hutchinson relative-error bound** (`0 < A.trace`):
for every `ε > 0`, `0 < δ < 1`, `A.PosSemidef` with `0 < A.trace`, and
`m ≥ max (20 / ε²) (8 / ε) * log (2 / δ)`,
`|hutchinsonSampleEst A m X - A.trace| < ε * A.trace` holds with probability at least `1 - δ`. -/
theorem measureReal_abs_hutchinsonSampleEst_sub_trace_lt_ge_gaussian_posSemidef
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (hAtr : 0 < A.trace) {m : ℕ}
    {X : Fin m → n → Ω → ℝ} (hindep : iIndepFun (fun p : Fin m × n ↦ X p.1 p.2) P)
    (hX : ∀ q i, HasLaw (X q i) (gaussianReal 0 1) P)
    {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm_ge : max (20 / ε ^ 2) (8 / ε) * Real.log (2 / δ) ≤ (m : ℝ)) :
    1 - δ ≤ P.real {ω | |hutchinsonSampleEst A m X ω - A.trace| < ε * A.trace} := by
  have hu : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  exact (measureReal_abs_hutchinsonSampleEst_sub_trace_lt_ge_of_coeff hA hindep hX hδ0 hδ1
    (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm_ge))
    (hutchinson_psd_coeff_lt_uncond hε0 hδ0 hδ1 hm_ge)).2 hAtr

end GaussianHutchinson

end ProbabilityTheory

/-! ### Weierstrass MGF and Kronecker Gaussian Quadratic-Form Concentration -/

namespace Matrix

section KroneckerQuadraticForm

open scoped Matrix.Norms.Frobenius in
/-- For rectangular real matrices `D₂`, `G`, and square `W`, the squared Frobenius norm of
`D₂ * G * W` equals the Euclidean quadratic form of `(D₂ᵀ * D₂) ⊗ₖ (W * Wᵀ)` evaluated on the
row-major vectorization of `G`. -/
theorem frobenius_norm_sq_mul_mul_eq_kronecker_quadForm {s r k : ℕ}
    (D₂ : Matrix (Fin s) (Fin r) ℝ) (W : Matrix (Fin k) (Fin k) ℝ)
    (G : Matrix (Fin r) (Fin k) ℝ) :
    ‖D₂ * G * W‖ ^ 2 =
      ⟪WithLp.toLp 2 (fun p : Fin r × Fin k ↦ G p.1 p.2),
        ((D₂ᵀ * D₂) ⊗ₖ (W * Wᵀ)).toEuclideanLin
          (WithLp.toLp 2 (fun p : Fin r × Fin k ↦ G p.1 p.2))⟫ := by
  have hmul_entry (i : Fin s) (j : Fin k) :
      (D₂ * G * W) i j = ∑ a : Fin r, ∑ c : Fin k, D₂ i a * G a c * W c j := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have h1 : ‖D₂ * G * W‖ ^ 2 =
      ∑ j : Fin k, ∑ i : Fin s, ∑ a : Fin r, ∑ c : Fin k, ∑ b : Fin r, ∑ d : Fin k,
        D₂ i a * D₂ i b * (W c j * W d j) * (G a c * G b d) := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      hmul_entry, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  have h2 : ⟪WithLp.toLp 2 (fun p : Fin r × Fin k ↦ G p.1 p.2),
        ((D₂ᵀ * D₂) ⊗ₖ (W * Wᵀ)).toEuclideanLin
          (WithLp.toLp 2 (fun p : Fin r × Fin k ↦ G p.1 p.2))⟫ =
      ∑ a : Fin r, ∑ c : Fin k, ∑ b : Fin r, ∑ d : Fin k, ∑ j : Fin k, ∑ i : Fin s,
        D₂ i a * D₂ i b * (W c j * W d j) * (G a c * G b d) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin, toLpLin_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hswap : (∑ p : Fin k × Fin s, ∑ q : (Fin r × Fin k) × (Fin r × Fin k),
      D₂ p.2 q.1.1 * D₂ p.2 q.2.1 * (W q.1.2 p.1 * W q.2.2 p.1) *
        (G q.1.1 q.1.2 * G q.2.1 q.2.2)) =
      ∑ q : (Fin r × Fin k) × (Fin r × Fin k), ∑ p : Fin k × Fin s,
        D₂ p.2 q.1.1 * D₂ p.2 q.2.1 * (W q.1.2 p.1 * W q.2.2 p.1) *
          (G q.1.1 q.1.2 * G q.2.1 q.2.2) := Finset.sum_comm
  simp only [Fintype.sum_prod_type] at hswap
  exact h1.trans (hswap.trans h2.symm)

/-- For nonnegative weights `d : Fin r → ℝ` and a positive semidefinite matrix `Z`, the Kronecker
product `diagonal d ⊗ₖ Z` is positive semidefinite. -/
theorem posSemidef_diagonal_kronecker {r k : ℕ} {d : Fin r → ℝ}
    (hd : ∀ a, 0 ≤ d a) {Z : Matrix (Fin k) (Fin k) ℝ} (hZ : Z.PosSemidef) :
    (Matrix.diagonal d ⊗ₖ Z).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [conjTranspose_apply, star_trivial, Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
    by_cases hi : i₁ = i₂
    · subst hi; simp only [↓reduceIte, mul_eq_mul_left_iff]
      have hZ_eq : Z j₂ j₁ = Z j₁ j₂ := by
        simpa [conjTranspose_apply, star_trivial] using congrFun (congrFun hZ.isHermitian.eq j₁) j₂
      exact Or.inl hZ_eq
    · have hi' : i₂ ≠ i₁ := Ne.symm hi
      simp [hi, hi']
  · simp only [star_trivial]
    change 0 ≤ ∑ p : Fin r × Fin k, x p *
      ∑ q : Fin r × Fin k, (Matrix.diagonal d ⊗ₖ Z) p q * x q
    rw [Fintype.sum_prod_type]
    have hrewrite :
        (∑ a : Fin r, ∑ c : Fin k, x (a, c) *
            ∑ q : Fin r × Fin k, (Matrix.diagonal d ⊗ₖ Z) (a, c) q * x q) =
          ∑ a : Fin r, d a * (star fun c ↦ x (a, c)) ⬝ᵥ (Z *ᵥ fun c ↦ x (a, c)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, ↓reduceIte]
        exact Finset.sum_congr rfl fun e _ ↦ by ring
      · intro b _ hba; simp [Matrix.kroneckerMap_apply, hba.symm]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hrewrite]
    exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hd a) (hZ.dotProduct_mulVec_nonneg _)

open scoped Matrix.Norms.L2Operator in
private lemma kronecker_diagonal_trace_and_norms {r k : ℕ} {d : Fin r → ℝ}
    (hd : ∀ a, 0 ≤ d a) {B : ℝ} (hB : 0 ≤ B) (hdB : ∀ a, d a ≤ B)
    {Z : Matrix (Fin k) (Fin k) ℝ} (hZ : Z.PosSemidef) :
    let M := Matrix.diagonal d ⊗ₖ Z
    M.PosSemidef ∧
      M.trace = (∑ a : Fin r, d a) * Z.trace ∧
      (M * M).trace ≤ B * (∑ a : Fin r, d a) * Z.trace ^ 2 ∧
      ‖M‖ ≤ B * Z.trace := by
  intro M
  have hM_psd : M.PosSemidef := posSemidef_diagonal_kronecker hd hZ
  have hM_tr : M.trace = (∑ a : Fin r, d a) * Z.trace := by
    simp only [M, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.diagonal_apply, ↓reduceIte]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
  have hM_sq : (M * M).trace = (∑ a : Fin r, d a ^ 2) * (Z * Z).trace := by
    have hMM : M * M = Matrix.diagonal (fun a ↦ d a ^ 2) ⊗ₖ (Z * Z) := by
      ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
      simp only [M, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.diagonal_apply]
      by_cases ha : a₁ = a₂
      · subst ha; simp only [↓reduceIte, Finset.mul_sum]
        rw [Finset.sum_eq_single a₁]
        · simp only [↓reduceIte, pow_two]; exact Finset.sum_congr rfl fun e _ ↦ by ring
        · intro b _ hba; simp [hba.symm]
        · intro ha'; exact absurd (Finset.mem_univ a₁) ha'
      · simp only [ha, ↓reduceIte, zero_mul]
        refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
        by_cases hb : a₁ = b
        · subst hb; simp [ha]
        · simp [hb]
    rw [hMM]
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.diagonal_apply, ↓reduceIte]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
  have hM_frob : (M * M).trace ≤ B * (∑ a : Fin r, d a) * Z.trace ^ 2 := by
    rw [hM_sq]
    have hd2 : ∑ a : Fin r, d a ^ 2 ≤ B * ∑ a : Fin r, d a := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [pow_two]; exact mul_le_mul_of_nonneg_right (hdB a) (hd a)
    exact mul_le_mul hd2 hZ.trace_mul_self_le_trace_sq
      hZ.isHermitian.trace_mul_self_nonneg
      (mul_nonneg hB (Finset.sum_nonneg fun a _ ↦ hd a))
  have hM_op : ‖M‖ ≤ B * Z.trace := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB hZ.trace_nonneg) fun v ↦ ?_
    let u : Fin r → EuclideanSpace ℝ (Fin k) := fun a ↦ WithLp.toLp 2 fun c ↦ v (a, c)
    have hMv_sq :
        ‖M.toEuclideanLin v‖ ^ 2 = ∑ a : Fin r, d a ^ 2 * ‖Z.toEuclideanLin (u a)‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hcoord : (M.toEuclideanLin v) (a, c) = d a * (Z.toEuclideanLin (u a)) c := by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_prod_type, u, WithLp.ofLp_toLp]
        rw [Finset.sum_eq_single a]
        · simp only [M, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, ↓reduceIte]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ ↦ by ring
        · intro b _ hba; simp [M, Matrix.kroneckerMap_apply, hba.symm]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [hcoord, mul_pow]
    have hZ_op : ‖Z.toEuclideanLin.toContinuousLinearMap‖ ≤ Z.trace := by
      simpa [Matrix.l2_opNorm_def] using hZ.l2_opNorm_le_trace
    have hZ_norm (a : Fin r) : ‖Z.toEuclideanLin (u a)‖ ≤ Z.trace * ‖u a‖ :=
      (Z.toEuclideanLin.toContinuousLinearMap.le_opNorm (u a)).trans
        (mul_le_mul_of_nonneg_right hZ_op (norm_nonneg _))
    have hnorm_sum : ∑ a : Fin r, ‖u a‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [EuclideanSpace.real_norm_sq_eq]
    have hsq : ‖M.toEuclideanLin v‖ ^ 2 ≤ (B * Z.trace * ‖v‖) ^ 2 := by
      calc ‖M.toEuclideanLin v‖ ^ 2
          = ∑ a : Fin r, d a ^ 2 * ‖Z.toEuclideanLin (u a)‖ ^ 2 := hMv_sq
        _ ≤ ∑ a : Fin r, B ^ 2 * (Z.trace * ‖u a‖) ^ 2 :=
            Finset.sum_le_sum fun a _ ↦ mul_le_mul (pow_le_pow_left₀ (hd a) (hdB a) 2)
              (pow_le_pow_left₀ (norm_nonneg _) (hZ_norm a) 2) (sq_nonneg _) (sq_nonneg B)
        _ = (B * Z.trace) ^ 2 * ∑ a : Fin r, ‖u a‖ ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
        _ = (B * Z.trace * ‖v‖) ^ 2 := by rw [hnorm_sum]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hB hZ.trace_nonneg)
      (norm_nonneg v))).mp hsq
  exact ⟨hM_psd, hM_tr, hM_frob, hM_op⟩

end KroneckerQuadraticForm

end Matrix

namespace ProbabilityTheory

section WeierstrassAndKroneckerTails

private lemma weierstrass_one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hx_s : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1 := fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    have hxa := hx a (Finset.mem_insert_self a s)
    have hsum_nn : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi ↦ (hx_s i hi).1
    have h1 := mul_le_mul_of_nonneg_left (ih hx_s) (sub_nonneg.mpr hxa.2)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hmul : 0 ≤ x a * ∑ i ∈ s, x i := mul_nonneg hxa.1 hsum_nn
    linarith

private lemma mgf_inner_toEuclideanLin_stdGaussian_le_one_sub_trace {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθtr : 2 * θ * M.trace < 1) :
    mgf (fun x : EuclideanSpace ℝ ι ↦ ⟪x, M.toEuclideanLin x⟫)
        (stdGaussian (EuclideanSpace ℝ ι)) θ ≤
      (1 - 2 * θ * M.trace) ^ (-1 / 2 : ℝ) := by
  have heig_le (j : ι) : hM.isHermitian.eigenvalues j ≤ M.trace := by
    rw [hM.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.single_le_sum (fun i _ ↦ hM.eigenvalues_nonneg i) (Finset.mem_univ j)
  have ht_eig (j : ι) : 2 * θ * hM.isHermitian.eigenvalues j < 1 :=
    (mul_le_mul_of_nonneg_left (heig_le j) (mul_nonneg zero_le_two hθ)).trans_lt hθtr
  rw [TauCeti.Probability.mgf_inner_toEuclideanLin_stdGaussian hM.isHermitian ht_eig]
  have hprod_pos : ∀ j ∈ (Finset.univ : Finset ι),
      0 ≤ 1 - 2 * θ * hM.isHermitian.eigenvalues j :=
    fun j _ ↦ sub_nonneg.mpr (ht_eig j).le
  have hprod_eq : ∏ j : ι, (1 - 2 * θ * hM.isHermitian.eigenvalues j) ^ (-1 / 2 : ℝ) =
      (∏ j : ι, (1 - 2 * θ * hM.isHermitian.eigenvalues j)) ^ (-1 / 2 : ℝ) :=
    (Real.finsetProd_rpow Finset.univ
      (fun j ↦ 1 - 2 * θ * hM.isHermitian.eigenvalues j) hprod_pos (-1 / 2 : ℝ))
  rw [hprod_eq]
  have hweier := weierstrass_one_sub_sum_le_prod Finset.univ
    (fun j ↦ 2 * θ * hM.isHermitian.eigenvalues j) fun j _ ↦
      ⟨mul_nonneg (mul_nonneg zero_le_two hθ) (hM.eigenvalues_nonneg j), (ht_eig j).le⟩
  have hsum_eq : ∑ i : ι, 2 * θ * hM.isHermitian.eigenvalues i = 2 * θ * M.trace := by
    rw [← Finset.mul_sum]
    simpa using congrArg (2 * θ * ·) hM.isHermitian.trace_eq_sum_eigenvalues.symm
  rw [hsum_eq] at hweier
  have h1_pos : 0 < 1 - 2 * θ * M.trace := sub_pos.mpr hθtr
  have hprod_gt : 0 < ∏ j : ι, (1 - 2 * θ * hM.isHermitian.eigenvalues j) :=
    h1_pos.trans_le hweier
  rw [Real.rpow_def_of_pos hprod_gt, Real.rpow_def_of_pos h1_pos, Real.exp_le_exp]
  have hlog : Real.log (1 - 2 * θ * M.trace) ≤
      Real.log (∏ j : ι, (1 - 2 * θ * hM.isHermitian.eigenvalues j)) :=
    Real.log_le_log h1_pos hweier
  nlinarith

private lemma sqrt_five_mul_exp_neg_five_sq_sub_one_le {s : ℝ} (hs : 1 ≤ s) :
    √5 * s * Real.exp (-(5 * s ^ 2 - 1) / 2) ≤ Real.exp (-s ^ 2) := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hsq : 1 + 3 * (s - 1) ≤ (3 * s ^ 2 - 1) / 2 := by nlinarith
  have hexp1 : (271 / 100 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have hsqrt5 : √5 ≤ (224 / 100 : ℝ) := by
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, by norm_num⟩
  have hlin : √5 * s ≤ (271 / 100 : ℝ) * (1 + 3 * (s - 1)) := by
    have : (224 / 100 : ℝ) * s ≤ (271 / 100 : ℝ) * (3 * s - 2) := by linarith
    nlinarith
  have hexp_ge : √5 * s ≤ Real.exp ((3 * s ^ 2 - 1) / 2) := by
    calc √5 * s ≤ (271 / 100 : ℝ) * (1 + 3 * (s - 1)) := hlin
      _ ≤ Real.exp 1 * (1 + 3 * (s - 1)) :=
          mul_le_mul_of_nonneg_right hexp1 (by linarith)
      _ ≤ Real.exp 1 * Real.exp (3 * (s - 1)) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (3 * (s - 1))])
            (Real.exp_pos 1).le
      _ = Real.exp (1 + 3 * (s - 1)) := (Real.exp_add 1 _).symm
      _ ≤ Real.exp ((3 * s ^ 2 - 1) / 2) := Real.exp_le_exp.mpr hsq
  have hmul := mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos (-(5 * s ^ 2 - 1) / 2)).le
  refine hmul.trans_eq ?_
  rw [← Real.exp_add]; congr 1; ring

/-- **Weierstrass MGF upper-tail bound for positive semidefinite Gaussian quadratic forms**:
for any real positive semidefinite matrix `M : Matrix ι ι ℝ` and `1 ≤ s`,
`P(⟪x, M.toEuclideanLin x⟫ > 5 * s ^ 2 * M.trace) ≤ exp (-s ^ 2)` under `stdGaussian`. -/
theorem measureReal_inner_toEuclideanLin_gt_five_sq_mul_trace_stdGaussian_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {s : ℝ} (hs : 1 ≤ s) :
    (stdGaussian (EuclideanSpace ℝ ι)).real
        {x : EuclideanSpace ℝ ι | 5 * s ^ 2 * M.trace < ⟪x, M.toEuclideanLin x⟫} ≤
      Real.exp (-s ^ 2) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  rcases hM.trace_nonneg.eq_or_lt with htr0 | htr_pos
  · have heig0 (j : ι) : hM.isHermitian.eigenvalues j = 0 := by
      have hsum : ∑ i : ι, hM.isHermitian.eigenvalues i = 0 :=
        hM.isHermitian.trace_eq_sum_eigenvalues.symm.trans htr0.symm
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hM.eigenvalues_nonneg i).mp hsum j
        (Finset.mem_univ j)
    have hM0 : M = 0 := by
      have hspec := hM.isHermitian.spectral_theorem
      have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) =
          (0 : Matrix ι ι ℝ) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [heig0 i]
        · simp [hij]
      rw [hdiag, map_zero] at hspec
      exact hspec
    have hempty : {x : EuclideanSpace ℝ ι | 5 * s ^ 2 * M.trace < ⟪x, M.toEuclideanLin x⟫} = ∅ := by
      ext x; simp [hM0]
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  · set θ : ℝ := (1 - 1 / (5 * s ^ 2)) / (2 * M.trace)
    have h5s : 5 ≤ 5 * s ^ 2 := by nlinarith
    have hθ_pos : 0 < θ := by
      refine div_pos ?_ (by positivity)
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    have h2θtr : 2 * θ * M.trace = 1 - 1 / (5 * s ^ 2) := by
      dsimp [θ]; field_simp [htr_pos.ne']
    have h2θtr_lt : 2 * θ * M.trace < 1 := by
      rw [h2θtr]; linarith [show (0 : ℝ) < 1 / (5 * s ^ 2) by positivity]
    have ht_eig (j : ι) : 2 * θ * hM.isHermitian.eigenvalues j < 1 := by
      have heig_le : hM.isHermitian.eigenvalues j ≤ M.trace := by
        rw [hM.isHermitian.trace_eq_sum_eigenvalues]
        exact Finset.single_le_sum (fun i _ ↦ hM.eigenvalues_nonneg i) (Finset.mem_univ j)
      exact (mul_le_mul_of_nonneg_left heig_le (by positivity)).trans_lt h2θtr_lt
    have hint : Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.exp (θ * ⟪x, M.toEuclideanLin x⟫))
        (stdGaussian (EuclideanSpace ℝ ι)) :=
      (TauCeti.Probability.mem_integrableExpSet_inner_toEuclideanLin_stdGaussian_iff
        hM.isHermitian θ).mpr ht_eig
    have hsub : {x : EuclideanSpace ℝ ι | 5 * s ^ 2 * M.trace < ⟪x, M.toEuclideanLin x⟫} ⊆
        {x : EuclideanSpace ℝ ι | 5 * s ^ 2 * M.trace ≤ ⟪x, M.toEuclideanLin x⟫} :=
      fun _ (hx : 5 * s ^ 2 * M.trace < _) ↦ hx.le
    have hmarkov := (measureReal_mono hsub).trans
      (measure_ge_le_exp_mul_mgf (5 * s ^ 2 * M.trace) hθ_pos.le hint)
    have hmgf := mgf_inner_toEuclideanLin_stdGaussian_le_one_sub_trace hM hθ_pos.le h2θtr_lt
    have hrhs_rpow : (1 - 2 * θ * M.trace) ^ (-1 / 2 : ℝ) = √5 * s := by
      have hsub_eq : 1 - (1 - 1 / (5 * s ^ 2)) = (√5 * s) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, mul_pow, Real.sq_sqrt (by norm_num)]
        field_simp; ring
      rw [h2θtr, hsub_eq, ← Real.rpow_mul (by positivity),
        show (-2 : ℝ) * (-1 / 2) = 1 by norm_num, Real.rpow_one]
    have hexp_eq : Real.exp (-θ * (5 * s ^ 2 * M.trace)) = Real.exp (-(5 * s ^ 2 - 1) / 2) := by
      congr 1; dsimp [θ]; field_simp [htr_pos.ne']
    calc (stdGaussian (EuclideanSpace ℝ ι)).real
          {x : EuclideanSpace ℝ ι | 5 * s ^ 2 * M.trace < ⟪x, M.toEuclideanLin x⟫}
        ≤ Real.exp (-θ * (5 * s ^ 2 * M.trace)) *
            mgf (fun x ↦ ⟪x, M.toEuclideanLin x⟫) (stdGaussian (EuclideanSpace ℝ ι)) θ := hmarkov
      _ ≤ Real.exp (-θ * (5 * s ^ 2 * M.trace)) * (1 - 2 * θ * M.trace) ^ (-1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
      _ = √5 * s * Real.exp (-(5 * s ^ 2 - 1) / 2) := by
          rw [hexp_eq, hrhs_rpow]; ring
      _ ≤ Real.exp (-s ^ 2) := sqrt_five_mul_exp_neg_five_sq_sub_one_le hs

open scoped Matrix.Norms.L2Operator in
/-- **Sub-gamma upper-tail bound for diagonal-Kronecker Gaussian quadratic forms**:
when `d : Fin r' → ℝ` satisfies `0 ≤ d b ≤ (A_tr / k_real) ^ 2` with `∑ b, d b = S_tail ≤
A_tr ^ 2 / k_real`, `Z.PosSemidef` has `Z.trace ≤ 3 * e ^ 2`, `0 < u ≤ k_real`, and
`exp (-u) = δ / 4`, under `stdGaussian` the shifted quadratic form
`S_tail + ⟪x, (diagonal d ⊗ₖ Z) x⟫` exceeds `(11 * A_tr / √k_real) ^ 2` with probability at most
`δ / 4`. -/
theorem measureReal_inner_diagonal_kronecker_gt_stdGaussian_le {r' k : ℕ}
    {d : Fin r' → ℝ} (hd_nn : ∀ b, 0 ≤ d b)
    {S_tail A_tr : ℝ} (hd_sum : ∑ b : Fin r', d b = S_tail)
    {k_real u δ : ℝ} (hk_pos : 0 < k_real) (hu_pos : 0 < u) (huk : u ≤ k_real)
    (hexp_u : Real.exp (-u) = δ / 4)
    (hd_le : ∀ b, d b ≤ (A_tr / k_real) ^ 2)
    (hS_le : S_tail ≤ A_tr ^ 2 / k_real)
    {Z : Matrix (Fin k) (Fin k) ℝ} (hZ_psd : Z.PosSemidef)
    (hZ_tr_le : Z.trace ≤ 3 * Real.exp 1 ^ 2) :
    (stdGaussian (EuclideanSpace ℝ (Fin r' × Fin k))).real
        {x | (11 * A_tr / √k_real) ^ 2 <
          S_tail + ⟪x, (Matrix.diagonal d ⊗ₖ Z).toEuclideanLin x⟫} ≤ δ / 4 := by
  let M : Matrix (Fin r' × Fin k) (Fin r' × Fin k) ℝ := Matrix.diagonal d ⊗ₖ Z
  obtain ⟨hM_psd, hM_tr, hM_frob, hM_op⟩ := Matrix.kronecker_diagonal_trace_and_norms
    hd_nn (sq_nonneg (A_tr / k_real)) hd_le hZ_psd
  change M.PosSemidef at hM_psd
  change M.trace = (∑ b : Fin r', d b) * Z.trace at hM_tr
  change (M * M).trace ≤ (A_tr / k_real) ^ 2 * (∑ b : Fin r', d b) * Z.trace ^ 2 at hM_frob
  change ‖M‖ ≤ (A_tr / k_real) ^ 2 * Z.trace at hM_op
  rw [hd_sum] at hM_tr hM_frob
  have hZ_nn : 0 ≤ Z.trace := hZ_psd.trace_nonneg
  set S_e := Real.exp 1 ^ 2
  have hSe_le : 3 * S_e ≤ (111 / 5 : ℝ) := by
    have he1 : Real.exp 1 ≤ (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have : Real.exp 1 ^ 2 ≤ (272 / 100 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le he1 2
    linarith
  set q_sg : ℝ := √(2 * ((2 * Real.toNNReal (M * M).trace : ℝ≥0) : ℝ) * u) +
    ((2 * ‖M‖₊ : ℝ≥0) : ℝ) * u
  have hquant_le : S_tail + M.trace + q_sg ≤ (11 * A_tr / √k_real) ^ 2 := by
    have hq_eq : q_sg = √(2 * (2 * (M * M).trace) * u) + 2 * ‖M‖ * u := by
      dsimp [q_sg]
      rw [max_eq_left hM_psd.isHermitian.trace_mul_self_nonneg]
    rw [hq_eq]
    have h1 : S_tail + M.trace ≤ (1 + 3 * S_e) * (A_tr ^ 2 / k_real) := by
      rw [hM_tr]
      have htr_prod : S_tail * Z.trace ≤ (A_tr ^ 2 / k_real) * (3 * S_e) :=
        mul_le_mul hS_le hZ_tr_le hZ_nn (div_nonneg (sq_nonneg _) hk_pos.le)
      linarith
    have h2 : √(2 * (2 * (M * M).trace) * u) ≤ 6 * S_e * (A_tr ^ 2 / k_real) := by
      have hMM_u : 4 * (M * M).trace * u ≤ (6 * S_e * (A_tr ^ 2 / k_real)) ^ 2 := by
        have hf1 : (M * M).trace ≤ (A_tr / k_real) ^ 2 * (A_tr ^ 2 / k_real) *
            (3 * S_e) ^ 2 :=
          hM_frob.trans (mul_le_mul
            (mul_le_mul_of_nonneg_left hS_le (sq_nonneg _))
            (pow_le_pow_left₀ hZ_nn hZ_tr_le 2) (sq_nonneg _)
            (mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) hk_pos.le)))
        have hf2 : 4 * (M * M).trace * u ≤
            4 * ((A_tr / k_real) ^ 2 * (A_tr ^ 2 / k_real) * (3 * S_e) ^ 2) * k_real :=
          mul_le_mul (mul_le_mul_of_nonneg_left hf1 (by norm_num)) huk hu_pos.le (by positivity)
        refine hf2.trans_eq ?_
        field_simp [hk_pos.ne']; ring
      exact (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq (by positivity))
    have h3 : 2 * ‖M‖ * u ≤ 6 * S_e * (A_tr ^ 2 / k_real) := by
      have hop1 : ‖M‖ ≤ (A_tr / k_real) ^ 2 * (3 * S_e) :=
        hM_op.trans (mul_le_mul_of_nonneg_left hZ_tr_le (sq_nonneg _))
      have hop2 : 2 * ‖M‖ * u ≤ 2 * ((A_tr / k_real) ^ 2 * (3 * S_e)) * k_real :=
        mul_le_mul (mul_le_mul_of_nonneg_left hop1 zero_le_two) huk hu_pos.le (by positivity)
      refine hop2.trans_eq ?_
      field_simp [hk_pos.ne']; ring
    have hc2 : (11 * A_tr / √k_real) ^ 2 = 121 * (A_tr ^ 2 / k_real) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hk_pos.le]; ring
    have hcoeff : 1 + 15 * S_e ≤ 121 := by linarith
    have htr_nn : 0 ≤ A_tr ^ 2 / k_real := div_nonneg (sq_nonneg _) hk_pos.le
    calc S_tail + M.trace + (√(2 * (2 * (M * M).trace) * u) + 2 * ‖M‖ * u)
        ≤ (1 + 15 * S_e) * (A_tr ^ 2 / k_real) := by linarith
      _ ≤ 121 * (A_tr ^ 2 / k_real) := mul_le_mul_of_nonneg_right hcoeff htr_nn
      _ = (11 * A_tr / √k_real) ^ 2 := hc2.symm
  have hsg := ProbabilityTheory.hasSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian hM_psd
  have htail : (stdGaussian (EuclideanSpace ℝ (Fin r' × Fin k))).real
      {x | q_sg < ⟪x, M.toEuclideanLin x⟫ - M.trace} ≤ δ / 4 := by
    simpa only [q_sg, hexp_u] using hsg.measureReal_gt_quantile_le hu_pos.le
  have hsub : {x : EuclideanSpace ℝ (Fin r' × Fin k) |
      (11 * A_tr / √k_real) ^ 2 < S_tail + ⟪x, M.toEuclideanLin x⟫} ⊆
      {x | q_sg < ⟪x, M.toEuclideanLin x⟫ - M.trace} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    linarith
  exact (measureReal_mono hsub).trans htail

end WeierstrassAndKroneckerTails

end ProbabilityTheory
