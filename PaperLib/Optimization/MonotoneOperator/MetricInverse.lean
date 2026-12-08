module

public import PaperLib.Optimization.MonotoneOperator.Halpern
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# Metric Operator Inverses and Weighted Single-Valued Operators

Lax–Milgram invertibility of symmetric positive-definite metric operators `IsMetricOperator` and
$M$-weighted Lipschitz, monotone, cocoercive, and extended $\theta$-averaged operators on real
inner product and Hilbert spaces:

1. **Lax–Milgram invertibility and inverse spectral bounds**:
   the continuous coercive bilinear form `metricBilin M` induced by `M`, the continuous linear
   equivalence `metricEquiv hM : H ≃L[ℝ] H`, its continuous linear inverse
   `metricInv hM : H →L[ℝ] H`, symmetry, operator-norm bound `‖metricInv hM‖ ≤ lMin⁻¹`,
   norm identity `metricNorm (metricInv hM) x = metricNorm M (metricInv hM x)`, and
   `isMetricOperator_metricInv : IsMetricOperator (metricInv hM) lMax⁻¹ lMin⁻¹`.
2. **$M$-weighted single-valued operator theory**:
   `IsMetricLipschitz`, `IsMetricMonotoneFun`, `IsMetricCocoercive`, `IsMetricAveragedIoc`,
   transfers of Euclidean Lipschitzness, monotonicity, and $\beta$-cocoercivity of `G` to
   `metricInv hM ∘ G` (with exact sharp cocoercivity modulus `β * lMin`), Bauschke–Combettes
   equivalence between `IsMetricAveragedIoc M θ T` and
   `IsMetricCocoercive M (1 / (2 * θ)) (I - T)`, and $M$-firm nonexpansiveness of
   `precondResolvent`.
3. **Sharpness witness**: `exists_anisotropic_metricInv_cocoercive_sharp`.

All declarations are proved under standard Lean axioms.

## Main declarations

Unless prefixed by a root namespace, declarations live in namespace `MonotoneOperator`:

- Metric bilinear form & inverse: `metricBilin`, `metricBilin_def`, `metricBilin_apply`,
  `metricBilin_self`, `IsMetricOperator.metricBilin_eq_inner_right`,
  `IsMetricOperator.metricBilin_symm`, `isCoercive_metricBilin`, `metricEquiv`, `metricEquiv_def`,
  `metricEquiv_apply`, `metricEquiv_toContinuousLinearMap`, `metricEquiv_bijective`,
  `metricEquiv_symm_apply`, `metricInv`, `metricInv_def`, `metricInv_apply_metric`,
  `apply_metricInv`, `inner_metricInv_symm`, `inner_metricInv_comm`, `metricInv_injective`,
  `metricInv_surjective`, `metricInv_bijective`, `metricNorm_metricInv_sq`,
  `metricNorm_metricInv_eq_metricNorm_apply`, `metricNorm_metricInv_sq_eq`,
  `metricNorm_metricInv_apply_metric`, `norm_metricInv_le`, `opNorm_metricInv_le`,
  `isMetricOperator_metricInv`, `isMetricOperator_metricInv_of_nontrivial`, `metricInv_id`.
- Weighted operators: `metricNorm_one_sub_smul_add_smul_sq`, `IsMetricLipschitz`,
  `isMetricLipschitz_def`, `isMetricLipschitz_iff`,
  `isMetricLipschitz_one_iff_isMetricNonexpansive`, `isMetricLipschitz_id_iff`,
  `isMetricLipschitz_id_of_lipschitzWith`, `isMetricLipschitz_fun_id`, `IsMetricLipschitz.mono`,
  `IsMetricLipschitz.comp`, `IsMetricLipschitz.smul`, `IsMetricLipschitz.lipschitzWith`,
  `IsMetricLipschitz.continuous`, `IsMetricMonotoneFun`, `isMetricMonotoneFun_def`,
  `isMetricMonotoneFun_iff`, `isMetricMonotoneFun_id_iff`, `IsMetricMonotoneFun.add`,
  `IsMetricMonotoneFun.smul`, `IsMetricCocoercive`, `isMetricCocoercive_def`,
  `isMetricCocoercive_iff`, `isMetricCocoercive_id_iff`,
  `isMetricCocoercive_one_iff_isMetricFirmlyNonexpansive`, `IsMetricCocoercive.mono`,
  `IsMetricCocoercive.isMetricMonotoneFun`,
  `IsMetricCocoercive.isMetricLipschitz_of_isPositive`,
  `IsMetricCocoercive.isMetricLipschitz`, `IsMetricCocoercive.smul_pos`,
  `isMetricCocoercive_zero_fun`, `IsMetricAveragedIoc`, `isMetricAveragedIoc_def`,
  `isMetricAveragedIoc_iff`, `isMetricAveragedIoc_one_iff`,
  `isMetricAveragedIoc_iff_isMetricCocoercive_id_sub`, `isMetricAveragedIoc_one_half_iff`,
  `IsMetricAveragedIoc.isMetricCocoercive_id_sub`, `IsMetricAveragedIoc.norm_sub_sq_add_div_le`,
  `IsMetricAveragedIoc.isMetricNonexpansive`, `IsMetricAveragedIoc.isMetricLipschitz_one`,
  `IsMetricCocoercive.isMetricNonexpansive_of_id_sub`,
  `IsMetricFirmlyNonexpansive.isMetricCocoercive_one`,
  `isMetricLipschitz_comp_metricInv_of_norm_sub_le`, `isMetricMonotoneFun_comp_metricInv_iff`,
  `isMetricCocoercive_comp_metricInv_of_isCocoercive`,
  `isMetricFirmlyNonexpansive_precondResolvent`.
- Witness: `exists_anisotropic_metricInv_cocoercive_sharp`.
-/

@[expose] public section

open scoped InnerProductSpace NNReal

namespace MonotoneOperator

private lemma metricNorm_le_of_sq_le_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : E →L[ℝ] E} {u v : E}
    (h : metricNorm P u ^ 2 ≤ metricNorm P v ^ 2) : metricNorm P u ≤ metricNorm P v := by
  have habs := sq_le_sq.mp h
  rwa [abs_of_nonneg (metricNorm_nonneg P u), abs_of_nonneg (metricNorm_nonneg P v)] at habs

/-! ### Lax–Milgram Invertibility of `IsMetricOperator` and `M⁻¹` -/

section MetricBilinAndInverse

section InnerSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every metric operator `M` is positive semidefinite (`ContinuousLinearMap.IsPositive`). -/
theorem IsMetricOperator.isPositive {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) : M.IsPositive :=
  (ContinuousLinearMap.isPositive_iff M).mpr
    ⟨hM.isSymmetric, fun x ↦ by rw [real_inner_comm]; exact hM.inner_nonneg x⟩

/-- On any nontrivial real inner product space, the upper bound `lMax` of a metric operator is
strictly positive. -/
theorem IsMetricOperator.pos_upper [Nontrivial H] {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) : 0 < lMax := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hpos : 0 < lMax * ‖v‖ ^ 2 :=
    (mul_pos hM.pos_lower (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le
      ((hM.lower_le v).trans (hM.le_upper v))
  exact pos_of_mul_pos_left hpos (sq_nonneg _)

/-- The continuous bilinear form $(x, y) \mapsto \langle M x, y \rangle$ associated with
`M : H →L[ℝ] H`. -/
noncomputable def metricBilin (M : H →L[ℝ] H) : H →L[ℝ] H →L[ℝ] ℝ := (innerSL ℝ).comp M

/-- Definitional equality for `metricBilin`. -/
theorem metricBilin_def (M : H →L[ℝ] H) : metricBilin M = (innerSL ℝ).comp M := rfl

/-- Pointwise evaluation of `metricBilin M`. -/
@[simp, grind =]
theorem metricBilin_apply (M : H →L[ℝ] H) (x y : H) : metricBilin M x y = ⟪M x, y⟫_ℝ := rfl

/-- Diagonal evaluation `metricBilin M x x = ⟪x, M x⟫_ℝ`. -/
theorem metricBilin_self (M : H →L[ℝ] H) (x : H) : metricBilin M x x = ⟪x, M x⟫_ℝ := by
  rw [metricBilin_apply, real_inner_comm]

/-- Right-hand inner-product evaluation of `metricBilin` for a symmetric metric operator. -/
theorem IsMetricOperator.metricBilin_eq_inner_right {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (x y : H) : metricBilin M x y = ⟪x, M y⟫_ℝ := by
  rw [metricBilin_apply, hM.inner_symm]

/-- Symmetry of `metricBilin M` for a metric operator. -/
theorem IsMetricOperator.metricBilin_symm {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (x y : H) : metricBilin M x y = metricBilin M y x := by
  rw [metricBilin_apply, metricBilin_apply, hM.inner_symm, real_inner_comm]

/-- Coercivity (`IsCoercive`) of `metricBilin M` with constant `lMin > 0`. -/
theorem isCoercive_metricBilin {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) : IsCoercive (metricBilin M) :=
  ⟨lMin, hM.pos_lower, fun u ↦ by rw [metricBilin_self, mul_assoc, ← sq]; exact hM.lower_le u⟩

end InnerSpace

section HilbertSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {M : H →L[ℝ] H} {lMin lMax : ℝ}

/-- The continuous linear automorphism $H \simeq_L H$ induced by a metric operator `M` via the
Lax–Milgram theorem (`IsCoercive.continuousLinearEquivOfBilin`). -/
noncomputable def metricEquiv (hM : IsMetricOperator M lMin lMax) : H ≃L[ℝ] H :=
  (isCoercive_metricBilin hM).continuousLinearEquivOfBilin

/-- Definitional unfolding of `metricEquiv`. -/
theorem metricEquiv_def (hM : IsMetricOperator M lMin lMax) :
    metricEquiv hM = (isCoercive_metricBilin hM).continuousLinearEquivOfBilin := rfl

/-- Forward application of `metricEquiv hM` agrees with `M`. -/
@[simp, grind =]
theorem metricEquiv_apply (hM : IsMetricOperator M lMin lMax) (x : H) :
    metricEquiv hM x = M x := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [metricEquiv_def, IsCoercive.continuousLinearEquivOfBilin_apply, metricBilin_apply]

/-- The underlying continuous linear map of `metricEquiv hM` is `M`. -/
theorem metricEquiv_toContinuousLinearMap (hM : IsMetricOperator M lMin lMax) :
    (metricEquiv hM).toContinuousLinearMap = M := by ext x; exact metricEquiv_apply hM x

/-- Bijectivity of a metric operator `M` on a real Hilbert space. -/
theorem metricEquiv_bijective (hM : IsMetricOperator M lMin lMax) : Function.Bijective M := by
  rw [← metricEquiv_toContinuousLinearMap hM]; exact (metricEquiv hM).bijective

/-- The continuous linear inverse $M^{-1} : H \to_L H$ of a metric operator `M`, constructed via
Lax–Milgram (`(metricEquiv hM).symm.toContinuousLinearMap`). -/
noncomputable def metricInv (hM : IsMetricOperator M lMin lMax) : H →L[ℝ] H :=
  (metricEquiv hM).symm.toContinuousLinearMap

/-- Definitional unfolding of `metricInv`. -/
theorem metricInv_def (hM : IsMetricOperator M lMin lMax) :
    metricInv hM = (metricEquiv hM).symm.toContinuousLinearMap := rfl

/-- Application of `(metricEquiv hM).symm` agrees with `metricInv hM`. -/
theorem metricEquiv_symm_apply (hM : IsMetricOperator M lMin lMax) (x : H) :
    (metricEquiv hM).symm x = metricInv hM x := rfl

/-- Left inverse identity $M^{-1}(M x) = x$. -/
@[simp, grind =]
theorem metricInv_apply_metric (hM : IsMetricOperator M lMin lMax) (x : H) :
    metricInv hM (M x) = x := by
  rw [metricInv_def, ContinuousLinearEquiv.coe_coe, ← metricEquiv_apply hM x,
    (metricEquiv hM).symm_apply_apply]

/-- Right inverse identity $M(M^{-1} x) = x$. -/
@[simp, grind =]
theorem apply_metricInv (hM : IsMetricOperator M lMin lMax) (x : H) :
    M (metricInv hM x) = x := by
  rw [← metricEquiv_apply hM (metricInv hM x), metricInv_def, ContinuousLinearEquiv.coe_coe,
    (metricEquiv hM).apply_symm_apply]

/-- Symmetry of `metricInv hM`: $\langle M^{-1} x, y \rangle = \langle x, M^{-1} y \rangle$. -/
theorem inner_metricInv_symm (hM : IsMetricOperator M lMin lMax) (x y : H) :
    ⟪metricInv hM x, y⟫_ℝ = ⟪x, metricInv hM y⟫_ℝ := by
  conv_lhs => rw [← apply_metricInv hM y]
  rw [← hM.inner_symm, apply_metricInv]

/-- Commutativity of `metricInv hM` in the inner product:
$\langle x, M^{-1} y \rangle = \langle y, M^{-1} x \rangle$. -/
theorem inner_metricInv_comm (hM : IsMetricOperator M lMin lMax) (x y : H) :
    ⟪x, metricInv hM y⟫_ℝ = ⟪y, metricInv hM x⟫_ℝ := by
  rw [real_inner_comm, inner_metricInv_symm]

/-- Injectivity of `metricInv hM`. -/
theorem metricInv_injective (hM : IsMetricOperator M lMin lMax) :
    Function.Injective (metricInv hM) := (metricEquiv hM).symm.injective

/-- Surjectivity of `metricInv hM`. -/
theorem metricInv_surjective (hM : IsMetricOperator M lMin lMax) :
    Function.Surjective (metricInv hM) := (metricEquiv hM).symm.surjective

/-- Bijectivity of `metricInv hM`. -/
theorem metricInv_bijective (hM : IsMetricOperator M lMin lMax) :
    Function.Bijective (metricInv hM) := (metricEquiv hM).symm.bijective

/-- Squared $M$-norm of $M^{-1} x$: $\|M^{-1} x\|_M^2 = \langle x, M^{-1} x \rangle$. -/
theorem metricNorm_metricInv_sq (hM : IsMetricOperator M lMin lMax) (x : H) :
    metricNorm M (metricInv hM x) ^ 2 = ⟪x, metricInv hM x⟫_ℝ := by
  rw [metricNorm_sq hM, apply_metricInv, real_inner_comm]

/-- $M^{-1}$-norm equals $M$-norm of $M^{-1} x$: $\|x\|_{M^{-1}} = \|M^{-1} x\|_M$. -/
theorem metricNorm_metricInv_eq_metricNorm_apply (hM : IsMetricOperator M lMin lMax) (x : H) :
    metricNorm (metricInv hM) x = metricNorm M (metricInv hM x) := by
  rw [metricNorm_def, metricNorm_def, apply_metricInv, real_inner_comm]

/-- Squared $M^{-1}$-norm: $\|x\|_{M^{-1}}^2 = \langle x, M^{-1} x \rangle$. -/
theorem metricNorm_metricInv_sq_eq (hM : IsMetricOperator M lMin lMax) (x : H) :
    metricNorm (metricInv hM) x ^ 2 = ⟪x, metricInv hM x⟫_ℝ := by
  rw [metricNorm_metricInv_eq_metricNorm_apply, metricNorm_metricInv_sq]

/-- $M^{-1}$-norm of $M x$ equals $\|x\|_M$. -/
theorem metricNorm_metricInv_apply_metric (hM : IsMetricOperator M lMin lMax) (x : H) :
    metricNorm (metricInv hM) (M x) = metricNorm M x := by
  rw [metricNorm_def, metricNorm_def, metricInv_apply_metric, real_inner_comm]

/-- Pointwise norm bound $\|M^{-1} x\| \le l_{\min}^{-1} \|x\|$. -/
theorem norm_metricInv_le (hM : IsMetricOperator M lMin lMax) (x : H) :
    ‖metricInv hM x‖ ≤ lMin⁻¹ * ‖x‖ := by
  set y := metricInv hM x
  by_cases hy : y = 0
  · rw [hy, norm_zero]; exact mul_nonneg (inv_nonneg.mpr hM.pos_lower.le) (norm_nonneg _)
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hlow : lMin * ‖y‖ ^ 2 ≤ ‖y‖ * ‖x‖ := by
      have h1 := (hM.lower_le y).trans (real_inner_le_norm y (M y))
      rwa [show M y = x from apply_metricInv hM x] at h1
    exact (le_inv_mul_iff₀ hM.pos_lower).mpr (le_of_mul_le_mul_left (by nlinarith) hy_pos)

/-- Operator-norm bound $\|M^{-1}\| \le l_{\min}^{-1}$. -/
theorem opNorm_metricInv_le (hM : IsMetricOperator M lMin lMax) : ‖metricInv hM‖ ≤ lMin⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hM.pos_lower.le) (norm_metricInv_le hM)

/-- **Inverse metric operator theorem**: when `lMax > 0`, `metricInv hM` is a metric operator
with inverted spectral bounds $(l_{\max}^{-1}, l_{\min}^{-1})$. -/
theorem isMetricOperator_metricInv (hM : IsMetricOperator M lMin lMax) (hlMax : 0 < lMax) :
    IsMetricOperator (metricInv hM) lMax⁻¹ lMin⁻¹ := by
  refine ⟨inner_metricInv_symm hM, inv_pos.mpr hlMax, fun x ↦ ?_, fun x ↦ ?_⟩
  · set y := metricInv hM x
    have hxy : M y = x := apply_metricInv hM x
    have hsq : ‖x‖ ^ 2 ≤ lMax * ⟪x, y⟫_ℝ := by
      have h2 := pow_le_pow_left₀ (norm_nonneg (M y))
        (norm_apply_le_sqrt_upper_mul_metricNorm hM y) 2
      rw [hxy, mul_pow, Real.sq_sqrt hlMax.le, metricNorm_sq hM y, real_inner_comm, hxy] at h2
      exact h2
    exact (inv_mul_le_iff₀ hlMax).mpr hsq
  · set y := metricInv hM x
    have hin : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := by
      rw [real_inner_comm]; exact (real_inner_le_norm y x).trans_eq (mul_comm _ _)
    calc ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := hin
      _ ≤ ‖x‖ * (lMin⁻¹ * ‖x‖) := mul_le_mul_of_nonneg_left (norm_metricInv_le hM x) (norm_nonneg _)
      _ = lMin⁻¹ * ‖x‖ ^ 2 := by ring

/-- On any nontrivial real Hilbert space, `metricInv hM` is a metric operator with bounds
$(l_{\max}^{-1}, l_{\min}^{-1})$. -/
theorem isMetricOperator_metricInv_of_nontrivial [Nontrivial H]
    (hM : IsMetricOperator M lMin lMax) : IsMetricOperator (metricInv hM) lMax⁻¹ lMin⁻¹ :=
  isMetricOperator_metricInv hM hM.pos_upper

/-- Inverse of the identity metric operator is the identity. -/
@[simp]
theorem metricInv_id :
    metricInv (isMetricOperator_id (H := H)) = ContinuousLinearMap.id ℝ H := by
  ext x
  calc metricInv (isMetricOperator_id (H := H)) x
      = ContinuousLinearMap.id ℝ H (metricInv (isMetricOperator_id (H := H)) x) := rfl
    _ = x := apply_metricInv (isMetricOperator_id (H := H)) x

end HilbertSpace

end MetricBilinAndInverse

/-! ### Weighted Lipschitz, Monotone, Cocoercive, and Extended Averaged Operators -/

section WeightedSingleValued

section InnerSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Affine squared-norm identity in the $P$-weighted seminorm for $P \succeq 0$:
$\|(1 - \alpha)u + \alpha v\|_P^2 = (1 - \alpha)\|u\|_P^2 + \alpha\|v\|_P^2
- \alpha(1 - \alpha)\|u - v\|_P^2$. -/
theorem metricNorm_one_sub_smul_add_smul_sq {P : H →L[ℝ] H} (hP : P.IsPositive) (α : ℝ)
    (u v : H) :
    metricNorm P ((1 - α) • u + α • v) ^ 2 =
      (1 - α) * metricNorm P u ^ 2 + α * metricNorm P v ^ 2 -
        α * (1 - α) * metricNorm P (u - v) ^ 2 := by
  have hlin : (1 - α) • u + α • v = u + α • (v - u) := by
    rw [sub_smul, smul_sub, one_smul]; abel
  rw [hlin, metricNorm_add_sq_of_isPositive hP u (α • (v - u)), map_smul, real_inner_smul_right,
    metricNorm_smul, mul_pow, sq_abs]
  have huv : 2 * ⟪u, P (v - u)⟫_ℝ =
      metricNorm P v ^ 2 - metricNorm P u ^ 2 - metricNorm P (u - v) ^ 2 := by
    have h1 := metricNorm_sub_sq_of_isPositive hP u v
    have h2 : ⟪u, P (v - u)⟫_ℝ = ⟪u, P v⟫_ℝ - metricNorm P u ^ 2 := by
      rw [map_sub, inner_sub_right, ← metricNorm_sq_of_isPositive hP u]
    linarith
  have hdiff : metricNorm P (v - u) ^ 2 = metricNorm P (u - v) ^ 2 := by
    rw [← neg_sub u v, metricNorm_neg]
  rw [hdiff]
  calc metricNorm P u ^ 2 + 2 * (α * ⟪u, P (v - u)⟫_ℝ) + α ^ 2 * metricNorm P (u - v) ^ 2
      = metricNorm P u ^ 2 + α * (2 * ⟪u, P (v - u)⟫_ℝ) + α ^ 2 * metricNorm P (u - v) ^ 2 := by
          ring
    _ = (1 - α) * metricNorm P u ^ 2 + α * metricNorm P v ^ 2 -
          α * (1 - α) * metricNorm P (u - v) ^ 2 := by rw [huv]; ring

/-- An operator $f : H \to H$ is *$L$-Lipschitz in the $M$-metric* if
$\|f(x) - f(y)\|_M \le L \|x - y\|_M$ for all $x, y \in H$. -/
def IsMetricLipschitz (M : H →L[ℝ] H) (L : ℝ) (f : H → H) : Prop :=
  ∀ x y : H, metricNorm M (f x - f y) ≤ L * metricNorm M (x - y)

/-- Definitional unfolding of `IsMetricLipschitz`. -/
theorem isMetricLipschitz_def (M : H →L[ℝ] H) (L : ℝ) (f : H → H) :
    IsMetricLipschitz M L f =
      (∀ x y : H, metricNorm M (f x - f y) ≤ L * metricNorm M (x - y)) := rfl

/-- Characterization of `IsMetricLipschitz`. -/
@[simp, grind =]
theorem isMetricLipschitz_iff {M : H →L[ℝ] H} {L : ℝ} {f : H → H} :
    IsMetricLipschitz M L f ↔
      ∀ x y : H, metricNorm M (f x - f y) ≤ L * metricNorm M (x - y) := Iff.rfl

/-- $1$-Lipschitzness in the $M$-metric coincides with `IsMetricNonexpansive`. -/
theorem isMetricLipschitz_one_iff_isMetricNonexpansive {M : H →L[ℝ] H} {f : H → H} :
    IsMetricLipschitz M 1 f ↔ IsMetricNonexpansive M f := by
  simp [isMetricLipschitz_iff, isMetricNonexpansive_iff]

/-- Under `M = id`, `IsMetricLipschitz (id) L f` reduces to `∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖`. -/
theorem isMetricLipschitz_id_iff {L : ℝ} {f : H → H} :
    IsMetricLipschitz (ContinuousLinearMap.id ℝ H) L f ↔
      ∀ x y : H, ‖f x - f y‖ ≤ L * ‖x - y‖ := by simp [isMetricLipschitz_iff]

/-- Every `LipschitzWith K f` map satisfies `IsMetricLipschitz id K f`. -/
theorem isMetricLipschitz_id_of_lipschitzWith {K : ℝ≥0} {f : H → H} (hf : LipschitzWith K f) :
    IsMetricLipschitz (ContinuousLinearMap.id ℝ H) K f :=
  isMetricLipschitz_id_iff.mpr fun x y ↦ by simpa only [dist_eq_norm] using hf.dist_le_mul x y

/-- The identity map is $1$-Lipschitz in any $M$-metric. -/
theorem isMetricLipschitz_fun_id (M : H →L[ℝ] H) : IsMetricLipschitz M 1 id := fun _ _ ↦ by simp

/-- Monotonicity of `IsMetricLipschitz` in the Lipschitz constant. -/
theorem IsMetricLipschitz.mono {M : H →L[ℝ] H} {L₁ L₂ : ℝ} {f : H → H}
    (hf : IsMetricLipschitz M L₁ f) (hL : L₁ ≤ L₂) : IsMetricLipschitz M L₂ f := fun x y ↦
  (hf x y).trans (mul_le_mul_of_nonneg_right hL (metricNorm_nonneg M _))

/-- Composition preserves `IsMetricLipschitz` when the outer constant is nonnegative. -/
theorem IsMetricLipschitz.comp {M : H →L[ℝ] H} {L₁ L₂ : ℝ} {g f : H → H}
    (hg : IsMetricLipschitz M L₁ g) (hf : IsMetricLipschitz M L₂ f) (hL₁ : 0 ≤ L₁) :
    IsMetricLipschitz M (L₁ * L₂) (fun x ↦ g (f x)) := fun x y ↦
  (hg (f x) (f y)).trans
    ((mul_le_mul_of_nonneg_left (hf x y) hL₁).trans_eq (mul_assoc _ _ _).symm)

/-- Nonnegative scaling preserves `IsMetricLipschitz`. -/
theorem IsMetricLipschitz.smul {M : H →L[ℝ] H} {c L : ℝ} {f : H → H}
    (hf : IsMetricLipschitz M L f) (hc : 0 ≤ c) :
    IsMetricLipschitz M (c * L) (fun x ↦ c • f x) := fun x y ↦ by
  rw [← smul_sub, metricNorm_smul, abs_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_left (hf x y) hc).trans_eq (mul_assoc _ _ _).symm

/-- Conversion from `IsMetricLipschitz M L f` to Euclidean `LipschitzWith` under spectral
bounds `(lMin, lMax)`. -/
theorem IsMetricLipschitz.lipschitzWith {M : H →L[ℝ] H} {lMin lMax L : ℝ} {f : H → H}
    (hM : IsMetricOperator M lMin lMax) (hf : IsMetricLipschitz M L f) (hL : 0 ≤ L) :
    LipschitzWith (Real.toNNReal (L * Real.sqrt (lMax / lMin))) f := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hsq_pos : 0 < Real.sqrt lMin := Real.sqrt_pos.mpr hM.pos_lower
  have hsqrt_div : Real.sqrt lMax / Real.sqrt lMin = Real.sqrt (lMax / lMin) := by
    by_cases hl : 0 ≤ lMax
    · exact (Real.sqrt_div hl lMin).symm
    · have hlneg : lMax ≤ 0 := (lt_of_not_ge hl).le
      rw [Real.sqrt_eq_zero_of_nonpos hlneg,
        Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hlneg hM.pos_lower.le),
        zero_div]
  have hnn : 0 ≤ L * Real.sqrt (lMax / lMin) := mul_nonneg hL (Real.sqrt_nonneg _)
  rw [Real.coe_toNNReal _ hnn, dist_eq_norm, dist_eq_norm]
  calc ‖f x - f y‖ ≤ metricNorm M (f x - f y) / Real.sqrt lMin :=
        (le_div_iff₀' hsq_pos).mpr (sqrt_lower_mul_norm_le_metricNorm hM _)
    _ ≤ (L * metricNorm M (x - y)) / Real.sqrt lMin :=
        div_le_div_of_nonneg_right (hf x y) hsq_pos.le
    _ ≤ (L * (Real.sqrt lMax * ‖x - y‖)) / Real.sqrt lMin :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (metricNorm_le_sqrt_upper_mul_norm hM _) hL) hsq_pos.le
    _ = (L * (Real.sqrt lMax / Real.sqrt lMin)) * ‖x - y‖ := by ring
    _ = (L * Real.sqrt (lMax / lMin)) * ‖x - y‖ := by rw [hsqrt_div]

/-- Every $M$-Lipschitz map is norm-continuous when `M` is a metric operator. -/
theorem IsMetricLipschitz.continuous {M : H →L[ℝ] H} {lMin lMax L : ℝ} {f : H → H}
    (hM : IsMetricOperator M lMin lMax) (hf : IsMetricLipschitz M L f) : Continuous f :=
  (hf.mono (le_max_left L 0) |>.lipschitzWith hM (le_max_right L 0)).continuous

/-- A map $f : H \to H$ is *monotone in the $M$-metric* (`IsMetricMonotoneFun M f`) if
$0 \le \langle f(x) - f(y), M(x - y) \rangle$ for all $x, y \in H$. -/
def IsMetricMonotoneFun (M : H →L[ℝ] H) (f : H → H) : Prop :=
  ∀ x y : H, 0 ≤ ⟪f x - f y, M (x - y)⟫_ℝ

/-- Definitional unfolding of `IsMetricMonotoneFun`. -/
theorem isMetricMonotoneFun_def (M : H →L[ℝ] H) (f : H → H) :
    IsMetricMonotoneFun M f = (∀ x y : H, 0 ≤ ⟪f x - f y, M (x - y)⟫_ℝ) := rfl

/-- Characterization of `IsMetricMonotoneFun`. -/
@[simp, grind =]
theorem isMetricMonotoneFun_iff {M : H →L[ℝ] H} {f : H → H} :
    IsMetricMonotoneFun M f ↔ ∀ x y : H, 0 ≤ ⟪f x - f y, M (x - y)⟫_ℝ := Iff.rfl

/-- Under `M = id`, `IsMetricMonotoneFun` coincides with `IsMonotoneOperator`. -/
theorem isMetricMonotoneFun_id_iff {f : H → H} :
    IsMetricMonotoneFun (ContinuousLinearMap.id ℝ H) f ↔ IsMonotoneOperator f := by
  simp [isMetricMonotoneFun_iff, isMonotoneOperator_iff]

/-- Pointwise addition preserves `IsMetricMonotoneFun`. -/
theorem IsMetricMonotoneFun.add {M : H →L[ℝ] H} {f g : H → H}
    (hf : IsMetricMonotoneFun M f) (hg : IsMetricMonotoneFun M g) :
    IsMetricMonotoneFun M (f + g) := fun x y ↦ by
  have hsub : (f + g) x - (f + g) y = (f x - f y) + (g x - g y) := by
    simp only [Pi.add_apply]; abel
  rw [hsub, inner_add_left]; exact add_nonneg (hf x y) (hg x y)

/-- Nonnegative scaling preserves `IsMetricMonotoneFun`. -/
theorem IsMetricMonotoneFun.smul {M : H →L[ℝ] H} {c : ℝ} {f : H → H}
    (hf : IsMetricMonotoneFun M f) (hc : 0 ≤ c) :
    IsMetricMonotoneFun M (c • f) := fun x y ↦ by
  simp only [Pi.smul_apply, ← smul_sub, real_inner_smul_left]; exact mul_nonneg hc (hf x y)

/-- A map $f : H \to H$ is *$\beta$-cocoercive in the $M$-metric* if
$\beta \|f(x) - f(y)\|_M^2 \le \langle f(x) - f(y), M(x - y) \rangle$ for all $x, y \in H$. -/
def IsMetricCocoercive (M : H →L[ℝ] H) (β : ℝ) (f : H → H) : Prop :=
  ∀ x y : H, β * metricNorm M (f x - f y) ^ 2 ≤ ⟪f x - f y, M (x - y)⟫_ℝ

/-- Definitional unfolding of `IsMetricCocoercive`. -/
theorem isMetricCocoercive_def (M : H →L[ℝ] H) (β : ℝ) (f : H → H) :
    IsMetricCocoercive M β f =
      (∀ x y : H, β * metricNorm M (f x - f y) ^ 2 ≤ ⟪f x - f y, M (x - y)⟫_ℝ) := rfl

/-- Characterization of `IsMetricCocoercive`. -/
@[simp, grind =]
theorem isMetricCocoercive_iff {M : H →L[ℝ] H} {β : ℝ} {f : H → H} :
    IsMetricCocoercive M β f ↔
      ∀ x y : H, β * metricNorm M (f x - f y) ^ 2 ≤ ⟪f x - f y, M (x - y)⟫_ℝ := Iff.rfl

/-- Under `M = id`, `IsMetricCocoercive` coincides with `IsCocoercive`. -/
theorem isMetricCocoercive_id_iff {β : ℝ} {f : H → H} :
    IsMetricCocoercive (ContinuousLinearMap.id ℝ H) β f ↔ IsCocoercive β f := by
  simp [isMetricCocoercive_iff, isCocoercive_iff]

/-- $1$-cocoercivity in the $M$-metric coincides with `IsMetricFirmlyNonexpansive` for
$M \succeq 0$. -/
theorem isMetricCocoercive_one_iff_isMetricFirmlyNonexpansive {M : H →L[ℝ] H}
    (hM : M.IsPositive) {f : H → H} :
    IsMetricCocoercive M 1 f ↔ IsMetricFirmlyNonexpansive M f := by
  simp [isMetricCocoercive_iff, isMetricFirmlyNonexpansive_iff, metricNorm_sq_of_isPositive hM]

/-- Monotonicity of `IsMetricCocoercive` in $\beta$: smaller $\beta'$ gives a weaker condition. -/
theorem IsMetricCocoercive.mono {M : H →L[ℝ] H} {β β' : ℝ} {f : H → H}
    (hf : IsMetricCocoercive M β f) (hβ : β' ≤ β) : IsMetricCocoercive M β' f := fun x y ↦
  (mul_le_mul_of_nonneg_right hβ (sq_nonneg _)).trans (hf x y)

/-- Every $\beta$-cocoercive map in the $M$-metric with $\beta \ge 0$ is $M$-monotone. -/
theorem IsMetricCocoercive.isMetricMonotoneFun {M : H →L[ℝ] H} {β : ℝ} {f : H → H}
    (hf : IsMetricCocoercive M β f) (hβ : 0 ≤ β) : IsMetricMonotoneFun M f := fun x y ↦
  (mul_nonneg hβ (sq_nonneg _)).trans (hf x y)

/-- Every $\beta$-cocoercive map ($\beta > 0$) with respect to a positive semidefinite operator $P$
is $\beta^{-1}$-Lipschitz in the $P$-seminorm. -/
theorem IsMetricCocoercive.isMetricLipschitz_of_isPositive {P : H →L[ℝ] H} (hP : P.IsPositive)
    {β : ℝ} {f : H → H} (hf : IsMetricCocoercive P β f) (hβ : 0 < β) :
    IsMetricLipschitz P β⁻¹ f := fun x y ↦ by
  by_cases h0 : metricNorm P (f x - f y) = 0
  · rw [h0]; exact mul_nonneg (inv_nonneg.mpr hβ.le) (metricNorm_nonneg P _)
  · have hpos : 0 < metricNorm P (f x - f y) :=
      lt_of_le_of_ne (metricNorm_nonneg P _) (Ne.symm h0)
    have hcs : β * metricNorm P (f x - f y) ^ 2 ≤
        metricNorm P (f x - f y) * metricNorm P (x - y) :=
      (hf x y).trans ((le_abs_self _).trans (abs_inner_le_metricNorm_of_isPositive hP _ _))
    exact (le_inv_mul_iff₀ hβ).mpr (le_of_mul_le_mul_left (by nlinarith) hpos)

/-- Every $\beta$-cocoercive map ($\beta > 0$) with respect to a metric operator $M$ is
$\beta^{-1}$-Lipschitz in the $M$-metric. -/
theorem IsMetricCocoercive.isMetricLipschitz {M : H →L[ℝ] H} {lMin lMax β : ℝ} {f : H → H}
    (hM : IsMetricOperator M lMin lMax) (hf : IsMetricCocoercive M β f) (hβ : 0 < β) :
    IsMetricLipschitz M β⁻¹ f := hf.isMetricLipschitz_of_isPositive hM.isPositive hβ

/-- Positive scaling of an $M$-cocoercive operator: scaling by $c > 0$ divides the cocoercivity
modulus by $c$. -/
theorem IsMetricCocoercive.smul_pos {M : H →L[ℝ] H} {β c : ℝ} {f : H → H}
    (hf : IsMetricCocoercive M β f) (hc : 0 < c) :
    IsMetricCocoercive M (β / c) (fun x ↦ c • f x) := fun x y ↦ by
  rw [← smul_sub, metricNorm_smul, abs_of_pos hc, mul_pow, real_inner_smul_left]
  calc (β / c) * (c ^ 2 * metricNorm M (f x - f y) ^ 2)
      = c * (β * metricNorm M (f x - f y) ^ 2) := by field_simp [hc.ne']
    _ ≤ c * ⟪f x - f y, M (x - y)⟫_ℝ := mul_le_mul_of_nonneg_left (hf x y) hc.le

/-- The zero map is $\beta$-cocoercive in any $M$-metric for every $\beta$. -/
theorem isMetricCocoercive_zero_fun (M : H →L[ℝ] H) (β : ℝ) :
    IsMetricCocoercive M β (fun _ : H ↦ (0 : H)) := fun _ _ ↦ by simp

/-- Given $\theta \in \mathbb{R}$, a map $T : H \to H$ is *$\theta$-averaged on $(0, 1]$ in the
$P$-metric* if $\theta \in (0, 1]$ and $T(x) = (1 - \theta) x + \theta R(x)$ for some
$P$-nonexpansive map $R$. -/
def IsMetricAveragedIoc (P : H →L[ℝ] H) (θ : ℝ) (T : H → H) : Prop :=
  θ ∈ Set.Ioc 0 1 ∧ ∃ R : H → H, IsMetricNonexpansive P R ∧ ∀ x : H, T x = (1 - θ) • x + θ • R x

/-- Definitional unfolding of `IsMetricAveragedIoc`. -/
theorem isMetricAveragedIoc_def (P : H →L[ℝ] H) (θ : ℝ) (T : H → H) :
    IsMetricAveragedIoc P θ T =
      (θ ∈ Set.Ioc 0 1 ∧
        ∃ R : H → H, IsMetricNonexpansive P R ∧ ∀ x : H, T x = (1 - θ) • x + θ • R x) := rfl

/-- Characterization of `IsMetricAveragedIoc`. -/
@[simp, grind =]
theorem isMetricAveragedIoc_iff {P : H →L[ℝ] H} {θ : ℝ} {T : H → H} :
    IsMetricAveragedIoc P θ T ↔
      θ ∈ Set.Ioc 0 1 ∧
        ∃ R : H → H, IsMetricNonexpansive P R ∧ ∀ x : H, T x = (1 - θ) • x + θ • R x := Iff.rfl

/-- At $\theta = 1$, `IsMetricAveragedIoc P 1 T` coincides with `IsMetricNonexpansive P T`. -/
theorem isMetricAveragedIoc_one_iff {P : H →L[ℝ] H} {T : H → H} :
    IsMetricAveragedIoc P 1 T ↔ IsMetricNonexpansive P T := by
  rw [isMetricAveragedIoc_iff]
  refine ⟨fun ⟨_, R, hR, hTR⟩ x y ↦ ?_, fun hT ↦ ⟨⟨zero_lt_one, le_rfl⟩, T, hT, fun x ↦ by simp⟩⟩
  have h1 : ∀ z : H, T z = R z := fun z ↦ by simpa using hTR z
  simpa only [h1] using hR x y

/-- **Weighted Bauschke–Combettes characterization**: for $P \succeq 0$ and $\theta \in (0, 1]$,
$T$ is $\theta$-averaged on $(0, 1]$ in the $P$-metric iff $\mathrm{Id} - T$ is
$(1 / (2\theta))$-cocoercive in the $P$-metric. -/
theorem isMetricAveragedIoc_iff_isMetricCocoercive_id_sub {P : H →L[ℝ] H} (hP : P.IsPositive)
    {θ : ℝ} {T : H → H} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    IsMetricAveragedIoc P θ T ↔ IsMetricCocoercive P (1 / (2 * θ)) (fun x ↦ x - T x) := by
  let R₀ : H → H := fun x ↦ (1 - θ⁻¹) • x + θ⁻¹ • T x
  have hT_R0 : ∀ x : H, T x = (1 - θ) • x + θ • R₀ x := fun x ↦ by
    dsimp only [R₀]
    rw [smul_add, smul_smul, smul_smul, mul_sub, mul_one, mul_inv_cancel₀ hθ0.ne', ← add_assoc,
      ← add_smul]; norm_num
  have hR0_diff : ∀ x y : H,
      R₀ x - R₀ y = (x - y) - θ⁻¹ • ((x - T x) - (y - T y)) := fun x y ↦ by
    dsimp only [R₀]; simp only [sub_smul, one_smul, smul_sub]; abel
  have hexp : ∀ x y : H,
      metricNorm P (R₀ x - R₀ y) ^ 2 - metricNorm P (x - y) ^ 2 =
        2 * θ⁻¹ * (1 / (2 * θ) * metricNorm P ((x - T x) - (y - T y)) ^ 2 -
          ⟪(x - T x) - (y - T y), P (x - y)⟫_ℝ) := fun x y ↦ by
    rw [hR0_diff x y, metricNorm_sub_sq_of_isPositive hP, map_smul, real_inner_smul_right,
      metricNorm_smul, abs_of_nonneg (inv_nonneg.mpr hθ0.le), mul_pow,
      inner_comm_of_isPositive hP (x - y)]
    field_simp [hθ0.ne']; ring
  rw [isMetricAveragedIoc_iff, isMetricCocoercive_iff]
  constructor
  · rintro ⟨-, R, hR, hTR⟩ x y
    have hRR0 : R = R₀ := funext fun z ↦ by
      have hz : θ⁻¹ • (T z - (1 - θ) • z) = θ⁻¹ • (((1 - θ) • z + θ • R z) - (1 - θ) • z) :=
        congrArg (fun u ↦ θ⁻¹ • (u - (1 - θ) • z)) (hTR z)
      rw [add_sub_cancel_left, inv_smul_smul₀ hθ0.ne'] at hz
      dsimp only [R₀]
      rw [← hz, smul_sub, smul_smul, mul_sub, mul_one, inv_mul_cancel₀ hθ0.ne']
      simp only [sub_smul, one_smul]; abel
    have hR0_sq : metricNorm P (R₀ x - R₀ y) ^ 2 ≤ metricNorm P (x - y) ^ 2 := by
      rw [← hRR0]; exact pow_le_pow_left₀ (metricNorm_nonneg P _) (hR x y) 2
    have hneg : 2 * θ⁻¹ * (1 / (2 * θ) * metricNorm P ((x - T x) - (y - T y)) ^ 2 -
        ⟪(x - T x) - (y - T y), P (x - y)⟫_ℝ) ≤ 0 := by rw [← hexp x y]; linarith
    linarith [nonpos_of_mul_nonpos_right hneg (by positivity : 0 < 2 * θ⁻¹)]
  · intro hcoc
    refine ⟨⟨hθ0, hθ1⟩, R₀, fun x y ↦ ?_, hT_R0⟩
    have hle : 1 / (2 * θ) * metricNorm P ((x - T x) - (y - T y)) ^ 2 -
        ⟪(x - T x) - (y - T y), P (x - y)⟫_ℝ ≤ 0 := sub_nonpos.mpr (hcoc x y)
    have hmul : metricNorm P (R₀ x - R₀ y) ^ 2 - metricNorm P (x - y) ^ 2 ≤ 0 := by
      rw [hexp x y]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    exact metricNorm_le_of_sq_le_sq (sub_nonpos.mp hmul)

/-- At $\theta = 1/2$ and $P \succeq 0$, `IsMetricAveragedIoc P (1/2) T` coincides with
`IsMetricFirmlyNonexpansive P T`. -/
theorem isMetricAveragedIoc_one_half_iff {P : H →L[ℝ] H} (hP : P.IsPositive) {T : H → H} :
    IsMetricAveragedIoc P (1 / 2) T ↔ IsMetricFirmlyNonexpansive P T := by
  rw [isMetricAveragedIoc_iff_isMetricCocoercive_id_sub hP (by norm_num) (by norm_num),
    show (1 : ℝ) / (2 * (1 / 2)) = 1 by norm_num,
    isMetricCocoercive_one_iff_isMetricFirmlyNonexpansive hP,
    isMetricFirmlyNonexpansive_sub_id_iff hP]

/-- If `IsMetricAveragedIoc P θ T` with $P \succeq 0$, then $\mathrm{Id} - T$ is
$(1 / (2\theta))$-cocoercive in the $P$-metric. -/
theorem IsMetricAveragedIoc.isMetricCocoercive_id_sub {P : H →L[ℝ] H} (hP : P.IsPositive)
    {θ : ℝ} {T : H → H} (hT : IsMetricAveragedIoc P θ T) :
    IsMetricCocoercive P (1 / (2 * θ)) (fun x ↦ x - T x) :=
  (isMetricAveragedIoc_iff_isMetricCocoercive_id_sub hP hT.1.1 hT.1.2).mp hT

/-- Quantitative contraction inequality for `IsMetricAveragedIoc P θ T` ($P \succeq 0$):
$\|T(x) - T(y)\|_P^2 + \frac{1 - \theta}{\theta}\|(x - T(x)) - (y - T(y))\|_P^2
\le \|x - y\|_P^2$. -/
theorem IsMetricAveragedIoc.norm_sub_sq_add_div_le {P : H →L[ℝ] H} (hP : P.IsPositive)
    {θ : ℝ} {T : H → H} (hT : IsMetricAveragedIoc P θ T) (x y : H) :
    metricNorm P (T x - T y) ^ 2 +
        ((1 - θ) / θ) * metricNorm P ((x - T x) - (y - T y)) ^ 2 ≤
      metricNorm P (x - y) ^ 2 := by
  have hcoc := hT.isMetricCocoercive_id_sub hP x y
  have hsub : T x - T y = (x - y) - ((x - T x) - (y - T y)) := by abel
  rw [hsub, metricNorm_sub_sq_of_isPositive hP,
    inner_comm_of_isPositive hP ((x - T x) - (y - T y)) (x - y)]
  have hmul : 2 * (1 / (2 * θ) * metricNorm P ((x - T x) - (y - T y)) ^ 2) ≤
      2 * ⟪(x - T x) - (y - T y), P (x - y)⟫_ℝ := mul_le_mul_of_nonneg_left hcoc (by norm_num)
  have hcoef : 1 - 2 * (1 / (2 * θ)) + (1 - θ) / θ = 0 := by field_simp [hT.1.1.ne']; ring
  linarith [show metricNorm P ((x - T x) - (y - T y)) ^ 2 -
      2 * (1 / (2 * θ) * metricNorm P ((x - T x) - (y - T y)) ^ 2) +
      ((1 - θ) / θ) * metricNorm P ((x - T x) - (y - T y)) ^ 2 = 0 by
    calc _ = (1 - 2 * (1 / (2 * θ)) + (1 - θ) / θ) *
            metricNorm P ((x - T x) - (y - T y)) ^ 2 := by ring
      _ = 0 := by rw [hcoef, zero_mul]]

/-- Every `IsMetricAveragedIoc P θ T` ($P \succeq 0$) is $P$-nonexpansive. -/
theorem IsMetricAveragedIoc.isMetricNonexpansive {P : H →L[ℝ] H} (hP : P.IsPositive)
    {θ : ℝ} {T : H → H} (hT : IsMetricAveragedIoc P θ T) : IsMetricNonexpansive P T := fun x y ↦ by
  have hq := hT.norm_sub_sq_add_div_le hP x y
  have hdiv : 0 ≤ (1 - θ) / θ := div_nonneg (sub_nonneg.mpr hT.1.2) hT.1.1.le
  exact metricNorm_le_of_sq_le_sq
    (by nlinarith [mul_nonneg hdiv (sq_nonneg (metricNorm P ((x - T x) - (y - T y))))])

/-- Every `IsMetricAveragedIoc P θ T` ($P \succeq 0$) is $1$-Lipschitz in the $P$-metric. -/
theorem IsMetricAveragedIoc.isMetricLipschitz_one {P : H →L[ℝ] H} (hP : P.IsPositive)
    {θ : ℝ} {T : H → H} (hT : IsMetricAveragedIoc P θ T) : IsMetricLipschitz P 1 T :=
  isMetricLipschitz_one_iff_isMetricNonexpansive.mpr (hT.isMetricNonexpansive hP)

/-- If $\mathrm{Id} - T$ is $c$-cocoercive in the $P$-seminorm with $c \ge 1/2$ and $P \succeq 0$,
then $T$ is $P$-nonexpansive. -/
theorem IsMetricCocoercive.isMetricNonexpansive_of_id_sub {P : H →L[ℝ] H} (hP : P.IsPositive)
    {c : ℝ} {T : H → H} (hT : IsMetricCocoercive P c (fun x ↦ x - T x)) (hc : 1 / 2 ≤ c) :
    IsMetricNonexpansive P T := by
  have havg : IsMetricAveragedIoc P 1 T := by
    rw [isMetricAveragedIoc_iff_isMetricCocoercive_id_sub hP zero_lt_one le_rfl]
    simpa [mul_one] using hT.mono hc
  exact havg.isMetricNonexpansive hP

/-- Every $P$-firmly nonexpansive operator (for $P \succeq 0$) is $1$-cocoercive in the
$P$-metric. -/
theorem IsMetricFirmlyNonexpansive.isMetricCocoercive_one {P : H →L[ℝ] H}
    (hP : P.IsPositive) {T : H → H} (hT : IsMetricFirmlyNonexpansive P T) :
    IsMetricCocoercive P 1 T :=
  (isMetricCocoercive_one_iff_isMetricFirmlyNonexpansive hP).mpr hT

end InnerSpace

section MetricInvTransfer
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {M : H →L[ℝ] H} {lMin lMax : ℝ}

/-- Transfer of Euclidean $L$-Lipschitzness of `G` to $M$-metric $(L / l_{\min})$-Lipschitzness of
$M^{-1} \circ G$. -/
theorem isMetricLipschitz_comp_metricInv_of_norm_sub_le (hM : IsMetricOperator M lMin lMax)
    {L : ℝ} (hL : 0 ≤ L) {G : H → H} (hG : ∀ x y : H, ‖G x - G y‖ ≤ L * ‖x - y‖) :
    IsMetricLipschitz M (L / lMin) (fun x ↦ metricInv hM (G x)) := fun x y ↦ by
  set u := G x - G y
  have hdiff : metricInv hM (G x) - metricInv hM (G y) = metricInv hM u := by rw [← map_sub]
  have hsq : metricNorm M (metricInv hM u) ^ 2 ≤ (L / lMin * metricNorm M (x - y)) ^ 2 := by
    have hin : ⟪u, metricInv hM u⟫_ℝ ≤ lMin⁻¹ * ‖u‖ ^ 2 := by
      have h1 : ⟪u, metricInv hM u⟫_ℝ ≤ ‖u‖ * ‖metricInv hM u‖ := by
        rw [real_inner_comm]; exact (real_inner_le_norm _ _).trans_eq (mul_comm _ _)
      have hnb : ‖u‖ * ‖metricInv hM u‖ ≤ ‖u‖ * (lMin⁻¹ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (norm_metricInv_le hM u) (norm_nonneg _)
      calc ⟪u, metricInv hM u⟫_ℝ ≤ ‖u‖ * ‖metricInv hM u‖ := h1
        _ ≤ ‖u‖ * (lMin⁻¹ * ‖u‖) := hnb
        _ = lMin⁻¹ * ‖u‖ ^ 2 := by ring
    have hu_sq : ‖u‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hG x y) 2
    have hxy_sq : lMin * ‖x - y‖ ^ 2 ≤ metricNorm M (x - y) ^ 2 := by
      rw [metricNorm_sq hM]; exact hM.lower_le (x - y)
    have h1 : lMin⁻¹ * ‖u‖ ^ 2 ≤ lMin⁻¹ * (L * ‖x - y‖) ^ 2 :=
      mul_le_mul_of_nonneg_left hu_sq (inv_nonneg.mpr hM.pos_lower.le)
    have h2 : (L ^ 2 / lMin ^ 2) * (lMin * ‖x - y‖ ^ 2) ≤
        (L ^ 2 / lMin ^ 2) * metricNorm M (x - y) ^ 2 :=
      mul_le_mul_of_nonneg_left hxy_sq (by positivity)
    rw [metricNorm_metricInv_sq hM u]
    calc ⟪u, metricInv hM u⟫_ℝ ≤ lMin⁻¹ * ‖u‖ ^ 2 := hin
      _ ≤ lMin⁻¹ * (L * ‖x - y‖) ^ 2 := h1
      _ = (L ^ 2 / lMin ^ 2) * (lMin * ‖x - y‖ ^ 2) := by field_simp [hM.pos_lower.ne']
      _ ≤ (L ^ 2 / lMin ^ 2) * metricNorm M (x - y) ^ 2 := h2
      _ = (L / lMin * metricNorm M (x - y)) ^ 2 := by ring
  have hnn : 0 ≤ L / lMin * metricNorm M (x - y) :=
    mul_nonneg (div_nonneg hL hM.pos_lower.le) (metricNorm_nonneg M _)
  have habs := sq_le_sq.mp hsq
  rw [hdiff]
  rwa [abs_of_nonneg (metricNorm_nonneg M _), abs_of_nonneg hnn] at habs

/-- Transfer of monotonicity: $M^{-1} \circ G$ is $M$-monotone iff $G$ is monotone in the
Euclidean inner product. -/
theorem isMetricMonotoneFun_comp_metricInv_iff (hM : IsMetricOperator M lMin lMax)
    {G : H → H} :
    IsMetricMonotoneFun M (fun x ↦ metricInv hM (G x)) ↔ IsMonotoneOperator G := by
  simp only [isMetricMonotoneFun_iff, isMonotoneOperator_iff]
  refine forall₂_congr fun x y ↦ ?_
  rw [← map_sub, ← hM.inner_symm, apply_metricInv]

/-- **Cocoercivity transfer under $M^{-1}$**: if $G : H \to H$ is $\beta$-cocoercive ($\beta \ge 0$)
in the Euclidean inner product, then $M^{-1} \circ G$ is $(\beta \cdot l_{\min})$-cocoercive in
the $M$-metric. -/
theorem isMetricCocoercive_comp_metricInv_of_isCocoercive (hM : IsMetricOperator M lMin lMax)
    {β : ℝ} (hβ : 0 ≤ β) {G : H → H} (hG : IsCocoercive β G) :
    IsMetricCocoercive M (β * lMin) (fun x ↦ metricInv hM (G x)) := fun x y ↦ by
  set u := G x - G y
  have hdiff : metricInv hM (G x) - metricInv hM (G y) = metricInv hM u := by rw [← map_sub]
  have hin_rhs : ⟪metricInv hM u, M (x - y)⟫_ℝ = ⟪u, x - y⟫_ℝ := by
    rw [← hM.inner_symm, apply_metricInv]
  have hin_lhs : lMin * metricNorm M (metricInv hM u) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [metricNorm_metricInv_sq hM u]
    have hcs : ⟪u, metricInv hM u⟫_ℝ ≤ ‖u‖ * ‖metricInv hM u‖ := by
      rw [real_inner_comm]; exact (real_inner_le_norm _ _).trans_eq (mul_comm _ _)
    have hmul : lMin * (‖u‖ * ‖metricInv hM u‖) ≤ ‖u‖ ^ 2 := by
      have hnb := mul_le_mul_of_nonneg_left (norm_metricInv_le hM u) (norm_nonneg u)
      calc lMin * (‖u‖ * ‖metricInv hM u‖) ≤ lMin * (‖u‖ * (lMin⁻¹ * ‖u‖)) :=
            mul_le_mul_of_nonneg_left hnb hM.pos_lower.le
        _ = ‖u‖ ^ 2 := by field_simp [hM.pos_lower.ne']
    exact (mul_le_mul_of_nonneg_left hcs hM.pos_lower.le).trans hmul
  rw [hdiff, hin_rhs, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hin_lhs hβ).trans (hG x y)

/-- The preconditioned resolvent $P_{\sigma T}^M$ of a maximally monotone operator $T$
($\sigma > 0$) is $M$-firmly nonexpansive. -/
theorem isMetricFirmlyNonexpansive_precondResolvent (hM : IsMetricOperator M lMin lMax)
    {T : H → Set H} (hT : IsMaximalMonotone T) {σ : ℝ} (hσ : 0 < σ) :
    IsMetricFirmlyNonexpansive M (precondResolvent M T σ) :=
  (isMetricFirmlyNonexpansive_iff_add_sq_le hM.isPositive).mpr
    (hT.precondResolvent_firm_nonexpansive hM hσ)

end MetricInvTransfer

end WeightedSingleValued

/-! ### Sharpness Witness -/

section Witnesses

/-- **Sharpness of $\beta l_{\min}$ in cocoercivity transfer**: on $H = \ell^2(\mathbb{R} \times
\mathbb{R})$ with anisotropic diagonal metric $M = \mathrm{Diag}(2, 1/2)$ ($l_{\min} = 1/2$,
$l_{\max} = 2$), the Euclidean $1$-cocoercive map $G = \mathrm{Id}$ satisfies
`IsMetricCocoercive M (1/2) (metricInv hM ∘ G)`, while `IsMetricCocoercive M β (metricInv hM ∘ G)`
fails for every $\beta > 1/2$. -/
theorem exists_anisotropic_metricInv_cocoercive_sharp :
    ∃ (M : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ))
      (hM : IsMetricOperator M (1 / 2) 2),
      IsMetricOperator (metricInv hM) (1 / 2) 2 ∧
      IsMetricCocoercive M (1 / 2) (fun x ↦ metricInv hM x) ∧
      ∀ β : ℝ, 1 / 2 < β → ¬ IsMetricCocoercive M β (fun x ↦ metricInv hM x) := by
  let M : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) :=
    prodMetricOp ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
  have hM1 : IsMetricOperator ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 2 2 :=
    ⟨fun x y ↦ by simp; ring, by norm_num, fun x ↦ by simp; ring_nf; rfl,
      fun x ↦ by simp; ring_nf; rfl⟩
  have hM2 : IsMetricOperator ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (1 / 2) (1 / 2) :=
    ⟨fun x y ↦ by simp; ring, by norm_num, fun x ↦ by simp; ring_nf; rfl,
      fun x ↦ by simp; ring_nf; rfl⟩
  have hM : IsMetricOperator M (1 / 2) 2 := by
    simpa only [show min (2 : ℝ) (1 / 2) = 1 / 2 by norm_num,
      show max (2 : ℝ) (1 / 2) = 2 by norm_num] using hM1.prod hM2
  have hInv : IsMetricOperator (metricInv hM) (1 / 2) 2 := by
    simpa only [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] using
      isMetricOperator_metricInv hM (by norm_num)
  have hG : IsCocoercive 1 (id : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ)) := fun x y ↦ by simp
  have hcoc : IsMetricCocoercive M (1 / 2) (fun x ↦ metricInv hM x) := by
    simpa only [one_mul, id_eq] using
      isMetricCocoercive_comp_metricInv_of_isCocoercive hM zero_le_one hG
  refine ⟨M, hM, hInv, hcoc, fun β hβ hbad ↦ ?_⟩
  let e₂ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((0 : ℝ), 1)
  have hMe : M (WithLp.toLp 2 ((0 : ℝ), 2)) = e₂ := by
    apply WithLp.ofLp_injective; apply Prod.ext <;> simp [M, e₂]
  have hinv_e : metricInv hM e₂ = WithLp.toLp 2 ((0 : ℝ), 2) := by
    rw [← hMe, metricInv_apply_metric]
  have hineq := hbad e₂ 0
  dsimp only at hineq
  rw [sub_zero, map_zero, sub_zero, hinv_e] at hineq
  have hLHS : metricNorm M (WithLp.toLp 2 ((0 : ℝ), 2)) ^ 2 = 2 := by
    rw [metricNorm_sq hM]; simp [M, WithLp.prod_inner_apply]
  have hRHS : ⟪WithLp.toLp 2 ((0 : ℝ), (2 : ℝ)), M e₂⟫_ℝ = 1 := by
    simp [M, e₂, WithLp.prod_inner_apply]
  rw [hLHS, hRHS] at hineq
  linarith

end Witnesses

end MonotoneOperator
