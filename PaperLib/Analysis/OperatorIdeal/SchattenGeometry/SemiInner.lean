module

public import PaperLib.Analysis.OperatorIdeal.SchattenGeometry.PolarSpectral

/-!
# Schatten Semi-Inner Products, Refined Cauchy--Schwarz Inequalities, and Weak Continuity

This module defines and studies the Giles--Lumer semi-inner product on complex Schatten ideals
`TauCeti.SchattenEnd ℂ H p hp` (`1 ≤ p`, with full semi-inner product geometry for `1 < p`):

1. **Schatten semi-inner product and basic laws:** the canonical form
   `[Y, X]_p = ‖X‖_p^{2-p} tr(|X|^{p-1} X.polarFactor† Y)` (`TauCeti.SchattenEnd.semiInner`),
   polar-factor independence for `1 < p`, norm generation `[X, X]_p = ‖X‖_p^2`, linearity in the
   first argument, conjugate-homogeneity `[Y, c • X]_p = star c * [Y, X]_p` in the second
   argument, and coincidence with `hilbertSchmidtInner` at `p = 2`.
2. **Bottazzi--Conde Hilbert--Schmidt factorization and refined Cauchy--Schwarz inequalities:**
   representation
   `[Y, X]_p = ‖X‖_p^{2-p} ⟨|X|^{(p-1)/2} |Y|^{1/2}, |X|^{(p-1)/2} U† V |Y|^{1/2}⟩_2`,
   the modulus Cauchy--Schwarz inequality `|[Y, X]_p|^2 ≤ [|Y†|, |X†|]_p [|Y|, |X|]_p`,
   Dragomir--Sándor's Hilbert--Schmidt orthogonal refinement, and standard Cauchy--Schwarz
   `|[Y, X]_p| ≤ ‖Y‖_p ‖X‖_p`.
3. **Weak/duality continuity and Giles--Lumer continuity:** convergence
   `tr(|Z i|^{p-1} (Z i).polarFactor† Y) → tr(|X|^{p-1} X.polarFactor† Y)` when `Z i → X` in
   `SchattenEnd ℂ H p hp` and line continuity `t ↦ [Y, X + t • W]_p` at `t = 0`.

## Main declarations

- `TauCeti.SchattenEnd.semiInner`, `TauCeti.SchattenEnd.semiInner_def`,
  `TauCeti.SchattenEnd.semiInner_eq_of_isPartialIsometry`,
  `TauCeti.SchattenEnd.semiInner_zero_left`, `TauCeti.SchattenEnd.semiInner_zero_right`,
  `TauCeti.SchattenEnd.semiInner_self`, `TauCeti.SchattenEnd.semiInner_add_left`,
  `TauCeti.SchattenEnd.semiInner_smul_left`, `TauCeti.SchattenEnd.semiInner_neg_left`,
  `TauCeti.SchattenEnd.semiInner_sub_left`, `TauCeti.SchattenEnd.semiInner_smul_right`,
  `TauCeti.SchattenEnd.semiInner_two_eq_hilbertSchmidtInner`,
  `TauCeti.SchattenEnd.semiInner_nonneg_eq_operatorTrace`
- `TauCeti.SchattenEnd.hilbertSchmidtInner_rpow_modulus_eq`,
  `TauCeti.SchattenEnd.hilbertSchmidtNorm_sq_rpow_modulus_eq`,
  `TauCeti.SchattenEnd.hilbertSchmidtNorm_sq_rpow_modulus_polar_eq`,
  `TauCeti.SchattenEnd.re_semiInner_modulus_nonneg`,
  `TauCeti.SchattenEnd.norm_semiInner_sq_le_modulus`,
  `TauCeti.SchattenEnd.norm_semiInner_sq_add_le_modulus`,
  `TauCeti.SchattenEnd.norm_semiInner_le`
- `TauCeti.SchattenEnd.tendsto_operatorTrace_rpow_modulus_adjoint_comp`,
  `TauCeti.SchattenEnd.tendsto_semiInner_add_smul`,
  `TauCeti.SchattenEnd.tendsto_re_semiInner_add_smul`
-/

@[expose] public section

noncomputable section

open Filter Finset InnerProductSpace Topology
open PaperLib.ContinuousLinearMap (hilbertSchmidtInner
  hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm hilbertSchmidtInner_smul_left
  hilbertSchmidtInner_smul_right)
open scoped BigOperators ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal

namespace TauCeti.SchattenEnd

section SemiInnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Schatten `p`-semi-inner product** (`1 ≤ p`, Bottazzi--Conde Definition 2.1):
`[Y, X]_p = ‖X‖_p^{2-p} tr(|X|^{p-1} X.polarFactor† Y)`, which is linear in the first argument `Y`
and conjugate-homogeneous in the second argument `X` (for `1 < p`). -/
noncomputable def semiInner {p : ℝ} {hp : 1 ≤ p} (Y X : SchattenEnd ℂ H p hp) : ℂ :=
  ((‖X‖ ^ (2 - p) : ℝ) : ℂ) *
    ((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L
      X.toContinuousLinearMap.polarFactor† ∘L Y.toContinuousLinearMap).operatorTrace

theorem semiInner_def {p : ℝ} {hp : 1 ≤ p} (Y X : SchattenEnd ℂ H p hp) :
    semiInner Y X = ((‖X‖ ^ (2 - p) : ℝ) : ℂ) *
      ((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L
        X.toContinuousLinearMap.polarFactor† ∘L Y.toContinuousLinearMap).operatorTrace :=
  rfl

/-- **Polar-factor independence of the Schatten semi-inner product (`1 < p`):** for any bounded
operator `U` with `U ∘L X.modulus = X` (in particular any partial isometry in a polar
decomposition of `X`), `[Y, X]_p = ‖X‖_p^{2-p} tr(|X|^{p-1} U† Y)`. -/
theorem semiInner_eq_of_isPartialIsometry {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (Y X : SchattenEnd ℂ H p hp) {U : H →L[ℂ] H}
    (hXU : U ∘L X.toContinuousLinearMap.modulus = X.toContinuousLinearMap) :
    semiInner Y X = ((‖X‖ ^ (2 - p) : ℝ) : ℂ) *
      ((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L U† ∘L
        Y.toContinuousLinearMap).operatorTrace := by
  rw [semiInner_def, ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.rpow_modulus_comp_adjoint_eq_of_comp hXU (sub_pos.mpr hp1),
    ContinuousLinearMap.comp_assoc]

@[simp]
theorem semiInner_zero_left {p : ℝ} {hp : 1 ≤ p} (X : SchattenEnd ℂ H p hp) :
    semiInner (0 : SchattenEnd ℂ H p hp) X = 0 := by
  simp [semiInner_def]

@[simp]
theorem semiInner_zero_right {p : ℝ} {hp : 1 ≤ p} (Y : SchattenEnd ℂ H p hp) :
    semiInner Y (0 : SchattenEnd ℂ H p hp) = 0 := by
  simp [semiInner_def]

/-- **Norm generation:** `[X, X]_p = ‖X‖_p^2` for every `1 ≤ p` and `X ∈ SchattenEnd ℂ H p hp`. -/
@[simp]
theorem semiInner_self {p : ℝ} {hp : 1 ≤ p} (X : SchattenEnd ℂ H p hp) :
    semiInner X X = ((‖X‖ ^ 2 : ℝ) : ℂ) := by
  rcases eq_or_ne X 0 with rfl | hX
  · simp
  have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX
  obtain ⟨h0, -, -, -, -⟩ := ContinuousLinearMap.polar_decomp_identities
    X.toContinuousLinearMap.isPartialIsometry_polarFactor
    X.toContinuousLinearMap.polarFactor_comp_modulus
  have hprod : (X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L
      X.toContinuousLinearMap.polarFactor† ∘L X.toContinuousLinearMap =
      X.toContinuousLinearMap.modulus ^ p := by
    rw [h0]
    rcases eq_or_lt_of_le hp with rfl | hp1
    · rw [sub_self, CFC.rpow_zero _ X.toContinuousLinearMap.modulus_nonneg,
        CFC.rpow_one _ X.toContinuousLinearMap.modulus_nonneg,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
    · nth_rw 2 [← CFC.rpow_one X.toContinuousLinearMap.modulus
        X.toContinuousLinearMap.modulus_nonneg]
      rw [← ContinuousLinearMap.rpow_add_of_nonneg X.toContinuousLinearMap.modulus_nonneg
        (sub_nonneg.mpr hp) zero_le_one]
      congr 1
      ring
  rw [semiInner_def, hprod, operatorTrace_rpow_modulus_self X, ← Complex.ofReal_mul,
    ← Real.rpow_add hX_pos, show (2 - p) + p = (2 : ℝ) by ring, Real.rpow_two]

private lemma rpow_modulus_comp_adjoint_polarFactor_mem_holder {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X : SchattenEnd ℂ H p hp) :
    IsSchatten (p / (p - 1)) (by rw [le_div_iff₀ (sub_pos.mpr hp1)]; linarith)
      ((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L
        (X.toContinuousLinearMap.polarFactor†)) := by
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hq : 1 ≤ p / (p - 1) := by rw [le_div_iff₀ hp1_pos]; linarith
  exact OperatorIdealFamily.comp_right_mem_finiteSubmodule
    (rpow_modulus_mem_schatten X hp1_pos hq (by field_simp [hp1_pos.ne']))
    (X.toContinuousLinearMap.polarFactor†)

private lemma holder_conjugate_div_sub_one {p : ℝ} (hp1 : 1 < p) :
    1 / p + 1 / (p / (p - 1)) = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  field_simp [hp0.ne', hp1_pos.ne']
  ring

/-- **Additivity in the first argument** (`1 < p`): `[Y₁ + Y₂, X]_p = [Y₁, X]_p + [Y₂, X]_p`. -/
theorem semiInner_add_left {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (Y₁ Y₂ X : SchattenEnd ℂ H p hp) :
    semiInner (Y₁ + Y₂) X = semiInner Y₁ X + semiInner Y₂ X := by
  have htc1 := rpow_modulus_sub_one_comp_mem_traceClass hp1 X Y₁
    (X.toContinuousLinearMap.polarFactor†)
  have htc2 := rpow_modulus_sub_one_comp_mem_traceClass hp1 X Y₂
    (X.toContinuousLinearMap.polarFactor†)
  simp only [semiInner_def, OperatorGauge.Carrier.toContinuousLinearMap_add,
    ContinuousLinearMap.comp_add]
  rw [ContinuousLinearMap.operatorTrace_add_of_mem_traceClass htc1 htc2, mul_add]

/-- **Scalar homogeneity in the first argument:** `[c • Y, X]_p = c * [Y, X]_p`. -/
theorem semiInner_smul_left {p : ℝ} {hp : 1 ≤ p} (c : ℂ) (Y X : SchattenEnd ℂ H p hp) :
    semiInner (c • Y) X = c * semiInner Y X := by
  simp only [semiInner_def, OperatorGauge.Carrier.toContinuousLinearMap_smul,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.operatorTrace_smul]
  ring

/-- **Negation in the first argument:** `[-Y, X]_p = -[Y, X]_p`. -/
theorem semiInner_neg_left {p : ℝ} {hp : 1 ≤ p} (Y X : SchattenEnd ℂ H p hp) :
    semiInner (-Y) X = -semiInner Y X := by
  simpa using semiInner_smul_left (-1 : ℂ) Y X

/-- **Subtraction in the first argument** (`1 < p`): `[Y₁ - Y₂, X]_p = [Y₁, X]_p - [Y₂, X]_p`. -/
theorem semiInner_sub_left {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (Y₁ Y₂ X : SchattenEnd ℂ H p hp) :
    semiInner (Y₁ - Y₂) X = semiInner Y₁ X - semiInner Y₂ X := by
  rw [sub_eq_add_neg, semiInner_add_left hp1, semiInner_neg_left, ← sub_eq_add_neg]

/-- **Conjugate-homogeneity in the second argument** (`1 < p`):
`[Y, c • X]_p = star c * [Y, X]_p`. -/
theorem semiInner_smul_right {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (Y : SchattenEnd ℂ H p hp) (c : ℂ) (X : SchattenEnd ℂ H p hp) :
    semiInner Y (c • X) = star c * semiInner Y X := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hmod_smul : (c • X.toContinuousLinearMap).modulus =
      ‖c‖ • X.toContinuousLinearMap.modulus := by
    refine (ContinuousLinearMap.eq_modulus_iff.2
      ⟨ContinuousLinearMap.nonneg_iff_isPositive.mp
        (smul_nonneg hc_pos.le X.toContinuousLinearMap.modulus_nonneg), ?_⟩).symm
    ext x
    calc (‖c‖ • X.toContinuousLinearMap.modulus)
          ((‖c‖ • X.toContinuousLinearMap.modulus) x)
        = (‖c‖ : ℂ) • ((‖c‖ : ℂ) • (X.toContinuousLinearMap.modulus ∘L
            X.toContinuousLinearMap.modulus) x) := by
            simp only [smul_apply, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.map_smul, ← Complex.coe_smul]
      _ = (‖c‖ : ℂ) • ((‖c‖ : ℂ) • (X.toContinuousLinearMap† ∘L X.toContinuousLinearMap) x) := by
            rw [ContinuousLinearMap.modulus_comp_modulus]
      _ = ((c • X.toContinuousLinearMap)† ∘L (c • X.toContinuousLinearMap)) x := by
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint.map_smulₛₗ,
              ContinuousLinearMap.map_smul, smul_apply, smul_smul, ← Complex.ofReal_mul,
              ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, sq]
  let u : ℂ := c / (‖c‖ : ℂ)
  let U : H →L[ℂ] H := u • X.toContinuousLinearMap.polarFactor
  have hXU : U ∘L (c • X).toContinuousLinearMap.modulus = (c • X).toContinuousLinearMap := by
    ext x
    simp only [OperatorGauge.Carrier.toContinuousLinearMap_smul, ContinuousLinearMap.comp_apply,
      smul_apply, U, hmod_smul]
    rw [← Complex.coe_smul, ContinuousLinearMap.map_smul, smul_smul, mul_comm u (‖c‖ : ℂ),
      mul_div_cancel₀ c (Complex.ofReal_ne_zero.mpr hc_pos.ne'),
      ContinuousLinearMap.polarFactor_modulus_apply]
  rw [semiInner_eq_of_isPartialIsometry hp1 Y (c • X) hXU]
  have hrpow : ((c • X).toContinuousLinearMap.modulus ^ (p - 1)) =
      (‖c‖ ^ (p - 1)) • (X.toContinuousLinearMap.modulus ^ (p - 1)) := by
    rw [OperatorGauge.Carrier.toContinuousLinearMap_smul, hmod_smul]
    exact ContinuousLinearMap.rpow_smul_of_pos X.toContinuousLinearMap.modulus_nonneg
      hc_pos (sub_nonneg.mpr hp)
  have hUadj : U† = (star c / (‖c‖ : ℂ)) • X.toContinuousLinearMap.polarFactor† := by
    dsimp only [U, u]
    rw [ContinuousLinearMap.adjoint.map_smulₛₗ, Complex.star_def, map_div₀,
      Complex.conj_ofReal, ← Complex.star_def]
  have hcomp_eq : ((c • X).toContinuousLinearMap.modulus ^ (p - 1)) ∘L
      U† ∘L Y.toContinuousLinearMap =
      (((‖c‖ ^ (p - 1) : ℝ) : ℂ) * (star c / (‖c‖ : ℂ))) •
        ((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L
          X.toContinuousLinearMap.polarFactor† ∘L Y.toContinuousLinearMap) := by
    rw [hrpow, hUadj]
    ext x
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.map_smul,
      ← Complex.coe_smul, smul_smul]
  rw [hcomp_eq, ContinuousLinearMap.operatorTrace_smul, norm_smul c X,
    Real.mul_rpow (norm_nonneg c) (norm_nonneg X), Complex.ofReal_mul, semiInner_def]
  have hscalar : ((‖c‖ ^ (2 - p) : ℝ) : ℂ) *
      (((‖c‖ ^ (p - 1) : ℝ) : ℂ) * (star c / (‖c‖ : ℂ))) = star c := by
    have h1 : (‖c‖ ^ (2 - p) : ℝ) * (‖c‖ ^ (p - 1) : ℝ) = ‖c‖ := by
      rw [← Real.rpow_add hc_pos, show (2 - p) + (p - 1) = (1 : ℝ) by ring, Real.rpow_one]
    calc ((‖c‖ ^ (2 - p) : ℝ) : ℂ) * (((‖c‖ ^ (p - 1) : ℝ) : ℂ) * (star c / (‖c‖ : ℂ)))
        = (((‖c‖ ^ (2 - p) : ℝ) * (‖c‖ ^ (p - 1) : ℝ) : ℝ) : ℂ) * (star c / (‖c‖ : ℂ)) := by
            push_cast; ring
      _ = (‖c‖ : ℂ) * (star c / (‖c‖ : ℂ)) := by rw [h1]
      _ = star c := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hc_pos.ne')
  calc (((‖c‖ ^ (2 - p) : ℝ) : ℂ) * ((‖X‖ ^ (2 - p) : ℝ) : ℂ)) *
        ((((‖c‖ ^ (p - 1) : ℝ) : ℂ) * (star c / (‖c‖ : ℂ))) *
          ((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L
            X.toContinuousLinearMap.polarFactor† ∘L Y.toContinuousLinearMap).operatorTrace)
      = (((‖c‖ ^ (2 - p) : ℝ) : ℂ) * (((‖c‖ ^ (p - 1) : ℝ) : ℂ) * (star c / (‖c‖ : ℂ)))) *
          (((‖X‖ ^ (2 - p) : ℝ) : ℂ) * ((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L
            X.toContinuousLinearMap.polarFactor† ∘L Y.toContinuousLinearMap).operatorTrace) := by
          ring
    _ = star c * (((‖X‖ ^ (2 - p) : ℝ) : ℂ) * ((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L
          X.toContinuousLinearMap.polarFactor† ∘L Y.toContinuousLinearMap).operatorTrace) := by
          rw [hscalar]

/-- **Coincidence with the Hilbert--Schmidt inner product at `p = 2`:**
`[Y, X]_2 = X.hilbertSchmidtInner Y = tr(X† Y)`. -/
theorem semiInner_two_eq_hilbertSchmidtInner (Y X : SchattenEnd ℂ H 2 one_le_two) :
    semiInner Y X =
      hilbertSchmidtInner X.toContinuousLinearMap Y.toContinuousLinearMap := by
  obtain ⟨-, -, -, h3, -⟩ := ContinuousLinearMap.polar_decomp_identities
    X.toContinuousLinearMap.isPartialIsometry_polarFactor
    X.toContinuousLinearMap.polarFactor_comp_modulus
  rw [semiInner_def, sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul,
    show (2 - 1 : ℝ) = 1 by norm_num,
    CFC.rpow_one _ X.toContinuousLinearMap.modulus_nonneg,
    ← ContinuousLinearMap.comp_assoc, ← h3,
    ContinuousLinearMap.operatorTrace_adjoint_comp]

/-- For a positive operator `X ≥ 0` in `SchattenEnd ℂ H p hp` (`1 < p`),
`[Y, X]_p = ‖X‖_p^{2-p} tr(X^{p-1} Y)`. -/
theorem semiInner_nonneg_eq_operatorTrace {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (Y X : SchattenEnd ℂ H p hp) (hX : 0 ≤ X.toContinuousLinearMap) :
    semiInner Y X = ((‖X‖ ^ (2 - p) : ℝ) : ℂ) *
      ((X.toContinuousLinearMap ^ (p - 1)) ∘L Y.toContinuousLinearMap).operatorTrace := by
  have hmod : X.toContinuousLinearMap.modulus = X.toContinuousLinearMap :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hX).modulus_eq
  obtain ⟨hpf, -⟩ := ContinuousLinearMap.rpow_modulus_comp_adjoint_polarFactor_of_nonneg
    hX (sub_pos.mpr hp1)
  rw [semiInner_def, hmod, ← ContinuousLinearMap.comp_assoc, hpf]

private lemma ofReal_hilbertSchmidtNorm_sq (T : H →L[ℂ] H) :
    ((T.hilbertSchmidtNorm : ℝ) : ℂ) ^ 2 = hilbertSchmidtInner T T :=
  (hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm (𝕜 := ℂ) T).symm

private lemma rpow_modulus_half_comp_self {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X : SchattenEnd ℂ H p hp) :
    (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
      (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) =
      X.toContinuousLinearMap.modulus ^ (p - 1) := by
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  rw [← ContinuousLinearMap.rpow_add_of_nonneg X.toContinuousLinearMap.modulus_nonneg
    (half_pos hp1_pos).le (half_pos hp1_pos).le]
  congr 1; ring

private lemma rpow_modulus_one_half_comp_self {p : ℝ} {hp : 1 ≤ p}
    (Y : SchattenEnd ℂ H p hp) :
    (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)) ∘L
      (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)) =
      Y.toContinuousLinearMap.modulus := by
  rw [← ContinuousLinearMap.rpow_add_of_nonneg Y.toContinuousLinearMap.modulus_nonneg
    (by norm_num) (by norm_num),
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    CFC.rpow_one _ Y.toContinuousLinearMap.modulus_nonneg]

/-- **Bottazzi--Conde Lemma 3.2 (5) — Hilbert--Schmidt representation of `[Y, X]_p`:**
for `1 < p` and polar decompositions `X = U |X|`, `Y = V |Y|`,
`[Y, X]_p = ‖X‖_p^{2-p} ⟨|X|^{(p-1)/2} |Y|^{1/2}, |X|^{(p-1)/2} U† V |Y|^{1/2}⟩_2`. -/
theorem hilbertSchmidtInner_rpow_modulus_eq {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp) {U V : H →L[ℂ] H}
    (hXU : U ∘L X.toContinuousLinearMap.modulus = X.toContinuousLinearMap)
    (hYV : V ∘L Y.toContinuousLinearMap.modulus = Y.toContinuousLinearMap) :
    semiInner Y X = ((‖X‖ ^ (2 - p) : ℝ) : ℂ) *
      hilbertSchmidtInner
        ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
          (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)))
        ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L U† ∘L V ∘L
          (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  set A₁ := (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
    (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))
  set A₂ := (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L U† ∘L V ∘L
    (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))
  have hA₂ : A₂.IsHilbertSchmidt := rpow_modulus_comp_isHilbertSchmidt hp1 X Y (U† ∘L V)
  have hsaX : IsSelfAdjoint (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) :=
    (CFC.rpow_nonneg).isSelfAdjoint
  have hsaY : IsSelfAdjoint (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)) :=
    (CFC.rpow_nonneg).isSelfAdjoint
  have hXadd := rpow_modulus_half_comp_self hp1 X
  have hYadd := rpow_modulus_one_half_comp_self Y
  have hA₁_adj : A₁† = (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)) ∘L
      (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) := by
    simp only [A₁, ContinuousLinearMap.adjoint_comp, hsaX.adjoint_eq, hsaY.adjoint_eq]
  have hprod : A₁† ∘L A₂ = (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)) ∘L
      ((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L U† ∘L V ∘L
        (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))) := by
    rw [hA₁_adj]
    calc (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)) ∘L
          (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
          ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L U† ∘L V ∘L
            (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)))
        = (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)) ∘L
            (((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
              (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2))) ∘L U† ∘L V ∘L
              (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = _ := by rw [hXadd]
  have hS1_mem : IsSchatten (2 * p) (by linarith)
      (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)) :=
    rpow_modulus_mem_schatten Y (by norm_num) (by linarith) (by field_simp [hp0.ne'])
  have hS2_mem : IsSchatten (2 * p / (2 * p - 1))
      (by rw [le_div_iff₀ (by linarith)]; linarith)
      ((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L U† ∘L V ∘L
        (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))) := by
    have hs1' : 1 ≤ 2 * p / (p - 1) := by rw [le_div_iff₀ hp1_pos]; linarith
    have hs2' : 1 ≤ 2 * p / (2 * p - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    have hXm : IsSchatten (2 * p / (p - 1)) hs1'
        (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) :=
      rpow_modulus_mem_schatten X (half_pos hp1_pos) hs1' (by field_simp [hp1_pos.ne'])
    have hcomp1 : IsSchatten (2 * p / (2 * p - 1)) hs2'
        ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L A₂) :=
      OperatorIdealFamily.comp_mem_finiteSubmodule_schatten hs1' one_le_two hs2'
        (by field_simp [hp0.ne', hp1_pos.ne', show 2 * p - 1 ≠ 0 by linarith]; ring)
        hXm ((mem_schatten_two_iff_isHilbertSchmidt A₂).mpr hA₂)
    have hassoc : (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L A₂ =
        (X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L U† ∘L V ∘L
          (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)) := by
      dsimp only [A₂]
      rw [← ContinuousLinearMap.comp_assoc (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)),
        hXadd]
    rwa [← hassoc]
  have hcomm : (A₁† ∘L A₂).operatorTrace =
      ((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L U† ∘L
        Y.toContinuousLinearMap).operatorTrace := by
    rw [hprod, operatorTrace_comp_comm_of_holder (by linarith)
      (by rw [le_div_iff₀ (by linarith)]; linarith)
      (by field_simp [hp0.ne', show 2 * p - 1 ≠ 0 by linarith]; ring) hS1_mem hS2_mem]
    congr 1
    calc (((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L U† ∘L V ∘L
            (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))) ∘L
          (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)))
        = (X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L U† ∘L (V ∘L
            ((Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)) ∘L
              (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)))) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = (X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L U† ∘L
            (V ∘L Y.toContinuousLinearMap.modulus) := by rw [hYadd]
      _ = (X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L U† ∘L Y.toContinuousLinearMap := by
            rw [hYV]
  rw [semiInner_eq_of_isPartialIsometry hp1 Y X hXU,
    ← ContinuousLinearMap.operatorTrace_adjoint_comp, hcomm]

/-- **Bottazzi--Conde Lemma 3.2 (2):**
`‖|X|^{(p-1)/2} |Y|^{1/2}‖_2^2 = tr(|X|^{p-1} |Y|)` and
`‖X‖_p^{2-p} ‖|X|^{(p-1)/2} |Y|^{1/2}‖_2^2 = [|Y|, |X|]_p`. -/
theorem hilbertSchmidtNorm_sq_rpow_modulus_eq {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp) :
    (((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
      (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))).hilbertSchmidtNorm : ℂ) ^ 2 =
      ((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L
        Y.toContinuousLinearMap.modulus).operatorTrace ∧
    ((‖X‖ ^ (2 - p) : ℝ) : ℂ) *
      (((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
        (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))).hilbertSchmidtNorm : ℂ) ^ 2 =
      semiInner Y.modulus X.modulus := by
  have hXmod_nn : 0 ≤ X.modulus.toContinuousLinearMap := by
    rw [SchattenSpace.toContinuousLinearMap_modulus]
    exact X.toContinuousLinearMap.modulus_nonneg
  have h2 := semiInner_nonneg_eq_operatorTrace hp1 Y.modulus X.modulus hXmod_nn
  rw [SchattenSpace.toContinuousLinearMap_modulus, SchattenSpace.toContinuousLinearMap_modulus,
    SchattenSpace.norm_modulus] at h2
  have htr : (((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
      (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))).hilbertSchmidtNorm : ℂ) ^ 2 =
      ((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L
        Y.toContinuousLinearMap.modulus).operatorTrace := by
    rw [ofReal_hilbertSchmidtNorm_sq, ← ContinuousLinearMap.operatorTrace_adjoint_comp]
    have hsaX : IsSelfAdjoint (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) :=
      (CFC.rpow_nonneg).isSelfAdjoint
    have hsaY : IsSelfAdjoint (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)) :=
      (CFC.rpow_nonneg).isSelfAdjoint
    have hp0 : 0 < p := zero_lt_one.trans hp1
    have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
    have hXadd := rpow_modulus_half_comp_self hp1 X
    have hYadd := rpow_modulus_one_half_comp_self Y
    have hadj : (((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
        (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)))† ∘L
        ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
          (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)))) =
        (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)) ∘L
          ((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L
            (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))) := by
      simp only [ContinuousLinearMap.adjoint_comp, hsaX.adjoint_eq, hsaY.adjoint_eq,
        ContinuousLinearMap.comp_assoc]
      rw [← ContinuousLinearMap.comp_assoc (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)),
        hXadd]
    have hS1 : IsSchatten (2 * p) (by linarith) (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)) :=
      rpow_modulus_mem_schatten Y (by norm_num) (by linarith) (by field_simp [hp0.ne'])
    have hS2 : IsSchatten (2 * p / (2 * p - 1))
        ((le_div_iff₀ (by linarith)).mpr (by linarith))
        ((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L
          (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))) :=
      OperatorIdealFamily.comp_mem_finiteSubmodule_schatten
        ((le_div_iff₀ hp1_pos).mpr (by linarith)) (by linarith)
        ((le_div_iff₀ (by linarith)).mpr (by linarith))
        (by field_simp [hp0.ne', hp1_pos.ne', show 2 * p - 1 ≠ 0 by linarith]; ring)
        (rpow_modulus_mem_schatten X hp1_pos ((le_div_iff₀ hp1_pos).mpr (by linarith))
          (mul_div_cancel₀ p hp1_pos.ne'))
        hS1
    rw [hadj, operatorTrace_comp_comm_of_holder (by linarith)
      ((le_div_iff₀ (by linarith)).mpr (by linarith))
      (by field_simp [hp0.ne', show 2 * p - 1 ≠ 0 by linarith]; ring) hS1 hS2,
      ContinuousLinearMap.comp_assoc, hYadd]
  exact ⟨htr, by rw [htr, ← h2]⟩

/-- **Bottazzi--Conde Lemma 3.2 (3):** for `1 < p` and polar decompositions `X = U |X|`,
`Y = V |Y|` with `U, V` partial isometries,
`‖|X|^{(p-1)/2} U† V |Y|^{1/2}‖_2^2 = tr(|X†|^{p-1} |Y†|)` and
`‖X†‖_p^{2-p} ‖|X|^{(p-1)/2} U† V |Y|^{1/2}‖_2^2 = [|Y†|, |X†|]_p`. -/
theorem hilbertSchmidtNorm_sq_rpow_modulus_polar_eq {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp) {U V : H →L[ℂ] H}
    (_hU : U.IsPartialIsometry)
    (hXU : U ∘L X.toContinuousLinearMap.modulus = X.toContinuousLinearMap)
    (hV : V.IsPartialIsometry)
    (hYV : V ∘L Y.toContinuousLinearMap.modulus = Y.toContinuousLinearMap) :
    (((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L U† ∘L V ∘L
      (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))).hilbertSchmidtNorm : ℂ) ^ 2 =
      (((X.toContinuousLinearMap†).modulus ^ (p - 1)) ∘L
        (Y.toContinuousLinearMap†).modulus).operatorTrace ∧
    ((‖X.adjoint‖ ^ (2 - p) : ℝ) : ℂ) *
      (((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L U† ∘L V ∘L
        (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))).hilbertSchmidtNorm : ℂ) ^ 2 =
      semiInner Y.adjoint.modulus X.adjoint.modulus := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hsaX : IsSelfAdjoint (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) :=
    (CFC.rpow_nonneg).isSelfAdjoint
  have hsaY : IsSelfAdjoint (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)) :=
    (CFC.rpow_nonneg).isSelfAdjoint
  have hXadd := rpow_modulus_half_comp_self hp1 X
  have hYadd := rpow_modulus_one_half_comp_self Y
  have hconjX : U ∘L (X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L U† =
      (X.toContinuousLinearMap†).modulus ^ (p - 1) := by
    rw [← ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_rpow_modulus_eq_of_comp hXU hp1_pos,
      ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.rpow_modulus_comp_adjoint_eq_of_comp hXU hp1_pos]
    exact ContinuousLinearMap.polarFactor_comp_rpow_modulus_comp_adjoint_polarFactor_of_pos
      X.toContinuousLinearMap hp1_pos
  obtain ⟨-, -, -, -, hYmod⟩ := ContinuousLinearMap.polar_decomp_identities hV hYV
  have hprod : ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L U† ∘L V ∘L
      (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)))† ∘L
      ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L U† ∘L V ∘L
        (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))) =
      (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)) ∘L
        (V† ∘L ((X.toContinuousLinearMap†).modulus ^ (p - 1)) ∘L V ∘L
          (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))) := by
    simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      hsaX.adjoint_eq, hsaY.adjoint_eq]
    calc (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)) ∘L V† ∘L U ∘L
          (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
          (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L U† ∘L V ∘L
          (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))
        = (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)) ∘L V† ∘L
            (U ∘L ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
              (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2))) ∘L U†) ∘L
            V ∘L (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)) ∘L
            (V† ∘L ((X.toContinuousLinearMap†).modulus ^ (p - 1)) ∘L V ∘L
              (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))) := by
            rw [hXadd, hconjX]
  have hS3 : IsSchatten (p / (p - 1)) ((le_div_iff₀ hp1_pos).mpr (by linarith))
      ((X.toContinuousLinearMap†).modulus ^ (p - 1)) := by
    simpa only [SchattenSpace.toContinuousLinearMap_adjoint] using
      rpow_modulus_mem_schatten X.adjoint hp1_pos ((le_div_iff₀ hp1_pos).mpr (by linarith))
        (mul_div_cancel₀ p hp1_pos.ne')
  have hS1 : IsSchatten (2 * p) (by linarith) (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)) :=
    rpow_modulus_mem_schatten Y (by norm_num) (by linarith) (by field_simp [hp0.ne'])
  have hS2 : IsSchatten (2 * p / (2 * p - 1))
      ((le_div_iff₀ (by linarith)).mpr (by linarith))
      (V† ∘L ((X.toContinuousLinearMap†).modulus ^ (p - 1)) ∘L V ∘L
        (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))) := by
    have hmid : IsSchatten (p / (p - 1)) ((le_div_iff₀ hp1_pos).mpr (by linarith))
        (V† ∘L ((X.toContinuousLinearMap†).modulus ^ (p - 1)) ∘L V) :=
      OperatorIdealFamily.comp_left_mem_finiteSubmodule (V†)
        (OperatorIdealFamily.comp_right_mem_finiteSubmodule hS3 V)
    have hres : IsSchatten (2 * p / (2 * p - 1))
        ((le_div_iff₀ (by linarith)).mpr (by linarith))
        (((V† ∘L ((X.toContinuousLinearMap†).modulus ^ (p - 1)) ∘L V)) ∘L
          (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))) :=
      OperatorIdealFamily.comp_mem_finiteSubmodule_schatten
        ((le_div_iff₀ hp1_pos).mpr (by linarith)) (by linarith)
        ((le_div_iff₀ (by linarith)).mpr (by linarith))
        (by field_simp [hp0.ne', hp1_pos.ne', show 2 * p - 1 ≠ 0 by linarith]; ring)
        hmid hS1
    simpa only [ContinuousLinearMap.comp_assoc] using hres
  have htr : (((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L U† ∘L V ∘L
      (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))).hilbertSchmidtNorm : ℂ) ^ 2 =
      (((X.toContinuousLinearMap†).modulus ^ (p - 1)) ∘L
        (Y.toContinuousLinearMap†).modulus).operatorTrace := by
    rw [ofReal_hilbertSchmidtNorm_sq,
      ← ContinuousLinearMap.operatorTrace_adjoint_comp, hprod,
      operatorTrace_comp_comm_of_holder (by linarith)
        ((le_div_iff₀ (by linarith)).mpr (by linarith))
        (by field_simp [hp0.ne', show 2 * p - 1 ≠ 0 by linarith]; ring) hS1 hS2]
    have hinner_eq : (V† ∘L ((X.toContinuousLinearMap†).modulus ^ (p - 1)) ∘L V ∘L
        (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))) ∘L
        (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)) =
        (V† ∘L ((X.toContinuousLinearMap†).modulus ^ (p - 1)) ∘L V) ∘L
          Y.toContinuousLinearMap.modulus := by
      simp only [ContinuousLinearMap.comp_assoc, hYadd]
    have hY_mem : IsSchatten p hp Y.toContinuousLinearMap.modulus := by
      simpa only [SchattenSpace.toContinuousLinearMap_modulus] using
        Y.modulus.mem_finiteSubmodule
    have hS3' : IsSchatten (p / (p - 1)) ((le_div_iff₀ hp1_pos).mpr (by linarith))
        (V† ∘L ((X.toContinuousLinearMap†).modulus ^ (p - 1)) ∘L V) :=
      OperatorIdealFamily.comp_left_mem_finiteSubmodule (V†)
        (OperatorIdealFamily.comp_right_mem_finiteSubmodule hS3 V)
    have hcomm2 := operatorTrace_comp_comm_of_holder ((le_div_iff₀ hp1_pos).mpr (by linarith)) hp
      ((add_comm _ _).trans (holder_conjugate_div_sub_one hp1)) hS3' hY_mem
    have hS4' : IsSchatten p hp (Y.toContinuousLinearMap.modulus ∘L (V†)) :=
      OperatorIdealFamily.comp_right_mem_finiteSubmodule hY_mem (V†)
    have hS3'' : IsSchatten (p / (p - 1)) ((le_div_iff₀ hp1_pos).mpr (by linarith))
        (((X.toContinuousLinearMap†).modulus ^ (p - 1)) ∘L V) :=
      OperatorIdealFamily.comp_right_mem_finiteSubmodule hS3 V
    have hcomm3 := operatorTrace_comp_comm_of_holder hp ((le_div_iff₀ hp1_pos).mpr (by linarith))
      (holder_conjugate_div_sub_one hp1) hS4' hS3''
    rw [hinner_eq, hcomm2]
    have hreassoc1 : Y.toContinuousLinearMap.modulus ∘L
        (V† ∘L ((X.toContinuousLinearMap†).modulus ^ (p - 1)) ∘L V) =
        (Y.toContinuousLinearMap.modulus ∘L V†) ∘L
          (((X.toContinuousLinearMap†).modulus ^ (p - 1)) ∘L V) := by
      simp only [ContinuousLinearMap.comp_assoc]
    have hreassoc2 : (((X.toContinuousLinearMap†).modulus ^ (p - 1)) ∘L V) ∘L
        (Y.toContinuousLinearMap.modulus ∘L V†) =
        ((X.toContinuousLinearMap†).modulus ^ (p - 1)) ∘L
          (Y.toContinuousLinearMap†).modulus := by
      simp only [hYmod, ContinuousLinearMap.comp_assoc]
    rw [hreassoc1, hcomm3, hreassoc2]
  have hXadj_nn : 0 ≤ X.adjoint.modulus.toContinuousLinearMap := by
    rw [SchattenSpace.toContinuousLinearMap_modulus]
    exact X.adjoint.toContinuousLinearMap.modulus_nonneg
  have h2 := semiInner_nonneg_eq_operatorTrace hp1 Y.adjoint.modulus X.adjoint.modulus hXadj_nn
  rw [SchattenSpace.toContinuousLinearMap_modulus, SchattenSpace.toContinuousLinearMap_modulus,
    SchattenSpace.toContinuousLinearMap_adjoint, SchattenSpace.toContinuousLinearMap_adjoint,
    SchattenSpace.norm_modulus] at h2
  exact ⟨htr, by rw [htr, ← h2]⟩

/-- **Bottazzi--Conde Lemma 3.2 (4):** `[|Y|, |X|]_p` is real and nonnegative for `1 < p`. -/
theorem re_semiInner_modulus_nonneg {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (Y X : SchattenEnd ℂ H p hp) :
    0 ≤ (semiInner Y.modulus X.modulus).re ∧
      semiInner Y.modulus X.modulus = ((semiInner Y.modulus X.modulus).re : ℂ) := by
  obtain ⟨-, h2⟩ := hilbertSchmidtNorm_sq_rpow_modulus_eq hp1 X Y
  rw [← h2]
  set r : ℝ := ‖X‖ ^ (2 - p) *
    ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
      (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))).hilbertSchmidtNorm ^ 2
  have hr : 0 ≤ r := mul_nonneg (Real.rpow_nonneg (norm_nonneg X) _) (sq_nonneg _)
  have hcast : ((‖X‖ ^ (2 - p) : ℝ) : ℂ) *
      (((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
        (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))).hilbertSchmidtNorm : ℂ) ^ 2 = (r : ℂ) := by
    dsimp only [r]; push_cast; ring
  rw [hcast, Complex.ofReal_re]
  exact ⟨hr, rfl⟩

/-- **Bottazzi--Conde Theorem 3.1 (Modulus Cauchy--Schwarz inequality in `B_p(H)`):**
for `1 < p` and `X, Y ∈ SchattenEnd ℂ H p hp`,
`|[Y, X]_p|^2 ≤ [|Y†|, |X†|]_p * [|Y|, |X|]_p`. -/
theorem norm_semiInner_sq_le_modulus {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (Y X : SchattenEnd ℂ H p hp) :
    ‖semiInner Y X‖ ^ 2 ≤
      (semiInner Y.adjoint.modulus X.adjoint.modulus).re *
        (semiInner Y.modulus X.modulus).re := by
  set U := X.toContinuousLinearMap.polarFactor
  set V := Y.toContinuousLinearMap.polarFactor
  have hU := X.toContinuousLinearMap.isPartialIsometry_polarFactor
  have hXU := X.toContinuousLinearMap.polarFactor_comp_modulus
  have hV := Y.toContinuousLinearMap.isPartialIsometry_polarFactor
  have hYV := Y.toContinuousLinearMap.polarFactor_comp_modulus
  set A₁ := (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
    (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))
  set A₂ := (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L U† ∘L V ∘L
    (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))
  have hA₁ : A₁.IsHilbertSchmidt := rpow_modulus_comp_isHilbertSchmidt hp1 X Y 1
  have hA₂ : A₂.IsHilbertSchmidt := rpow_modulus_comp_isHilbertSchmidt hp1 X Y (U† ∘L V)
  have hrep := hilbertSchmidtInner_rpow_modulus_eq hp1 X Y hXU hYV
  obtain ⟨-, hmod1⟩ := hilbertSchmidtNorm_sq_rpow_modulus_eq hp1 X Y
  obtain ⟨-, hmod2⟩ := hilbertSchmidtNorm_sq_rpow_modulus_polar_eq hp1 X Y hU hXU hV hYV
  rw [SchattenSpace.norm_adjoint] at hmod2
  have hcs : ‖hilbertSchmidtInner A₁ A₂‖ ^ 2 ≤
      A₁.hilbertSchmidtNorm ^ 2 * A₂.hilbertSchmidtNorm ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (ContinuousLinearMap.norm_hilbertSchmidtInner_le hA₁ hA₂) 2
  have hr1 : (semiInner Y.modulus X.modulus).re = ‖X‖ ^ (2 - p) * A₁.hilbertSchmidtNorm ^ 2 := by
    have h := congrArg Complex.re hmod1
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at h
    exact h.symm
  have hr2 : (semiInner Y.adjoint.modulus X.adjoint.modulus).re =
      ‖X‖ ^ (2 - p) * A₂.hilbertSchmidtNorm ^ 2 := by
    have h := congrArg Complex.re hmod2
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at h
    exact h.symm
  rw [hrep, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg X) _),
    mul_pow, hr1, hr2]
  calc (‖X‖ ^ (2 - p)) ^ 2 * ‖hilbertSchmidtInner A₁ A₂‖ ^ 2
      ≤ (‖X‖ ^ (2 - p)) ^ 2 * (A₁.hilbertSchmidtNorm ^ 2 * A₂.hilbertSchmidtNorm ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (‖X‖ ^ (2 - p) * A₂.hilbertSchmidtNorm ^ 2) *
          (‖X‖ ^ (2 - p) * A₁.hilbertSchmidtNorm ^ 2) := by ring

/-- **Bottazzi--Conde Theorem 3.2 (Dragomir--Sándor refinement of Cauchy--Schwarz in `B_p(H)`):**
if `1 < p`, `X = U |X|`, `Y = V |Y|` with `U, V` partial isometries, and `Z : H →L[ℂ] H` is
Hilbert--Schmidt with `‖Z‖_2 = 1` and `⟨Z, |X|^{(p-1)/2} |Y|^{1/2}⟩_2 = 0`, then
`|[Y, X]_p|^2 + δ_p(Z) ≤ [|Y†|, |X†|]_p * [|Y|, |X|]_p`. -/
theorem norm_semiInner_sq_add_le_modulus {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (Y X : SchattenEnd ℂ H p hp) {U V : H →L[ℂ] H}
    (hU : U.IsPartialIsometry)
    (hXU : U ∘L X.toContinuousLinearMap.modulus = X.toContinuousLinearMap)
    (hV : V.IsPartialIsometry)
    (hYV : V ∘L Y.toContinuousLinearMap.modulus = Y.toContinuousLinearMap)
    {Z : H →L[ℂ] H} (hZ : Z.IsHilbertSchmidt) (hZ_norm : Z.hilbertSchmidtNorm = 1)
    (hZ_orth : hilbertSchmidtInner Z
      ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
        (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))) = 0) :
    ‖semiInner Y X‖ ^ 2 +
      ‖hilbertSchmidtInner
        ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L U† ∘L V ∘L
          (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))) Z‖ ^ 2 *
      ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
        (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))).hilbertSchmidtNorm ^ 2 *
      ‖X‖ ^ (4 - 2 * p) ≤
      (semiInner Y.adjoint.modulus X.adjoint.modulus).re *
        (semiInner Y.modulus X.modulus).re := by
  set A₁ := (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
    (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))
  set A₂ := (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L U† ∘L V ∘L
    (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))
  have hA₁ : A₁.IsHilbertSchmidt := rpow_modulus_comp_isHilbertSchmidt hp1 X Y 1
  have hA₂ : A₂.IsHilbertSchmidt := rpow_modulus_comp_isHilbertSchmidt hp1 X Y (U† ∘L V)
  set c : ℂ := hilbertSchmidtInner Z A₂
  have hproj_orth : hilbertSchmidtInner (A₂ - c • Z) A₁ = hilbertSchmidtInner A₂ A₁ := by
    rw [ContinuousLinearMap.hilbertSchmidtInner_sub_left hA₂ (hZ.smul c) hA₁,
      hilbertSchmidtInner_smul_left c Z A₁, hZ_orth, mul_zero, sub_zero]
  have hnorm_proj : (A₂ - c • Z).hilbertSchmidtNorm ^ 2 =
      A₂.hilbertSchmidtNorm ^ 2 - ‖hilbertSchmidtInner A₂ Z‖ ^ 2 := by
    rw [← Complex.ofReal_inj]
    simp only [Complex.ofReal_sub, Complex.ofReal_pow,
      ofReal_hilbertSchmidtNorm_sq (A₂ - c • Z),
      ofReal_hilbertSchmidtNorm_sq A₂,
      ContinuousLinearMap.hilbertSchmidtInner_sub_left hA₂ (hZ.smul c) (hA₂.sub (hZ.smul c)),
      ContinuousLinearMap.hilbertSchmidtInner_sub_right hA₂ hA₂ (hZ.smul c),
      ContinuousLinearMap.hilbertSchmidtInner_sub_right (hZ.smul c) hA₂ (hZ.smul c),
      hilbertSchmidtInner_smul_left c Z A₂,
      hilbertSchmidtInner_smul_right c A₂ Z,
      hilbertSchmidtInner_smul_right c (c • Z) Z,
      hilbertSchmidtInner_smul_left c Z Z,
      ← ofReal_hilbertSchmidtNorm_sq Z,
      hZ_norm, Complex.ofReal_one, one_pow, mul_one,
      ← ContinuousLinearMap.hilbertSchmidtInner_conj_symm A₂ Z, Complex.norm_conj]
    dsimp only [c]
    rw [mul_comm ((starRingEnd ℂ) _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
    ring
  have hcs_hs : ‖hilbertSchmidtInner A₁ A₂‖ ^ 2 +
      ‖hilbertSchmidtInner A₂ Z‖ ^ 2 * A₁.hilbertSchmidtNorm ^ 2 ≤
      A₂.hilbertSchmidtNorm ^ 2 * A₁.hilbertSchmidtNorm ^ 2 := by
    have h1 : ‖hilbertSchmidtInner A₁ A₂‖ = ‖hilbertSchmidtInner (A₂ - c • Z) A₁‖ := by
      rw [hproj_orth, ← ContinuousLinearMap.hilbertSchmidtInner_conj_symm A₂ A₁,
        Complex.norm_conj]
    have h1sq : ‖hilbertSchmidtInner A₁ A₂‖ ^ 2 = ‖hilbertSchmidtInner (A₂ - c • Z) A₁‖ ^ 2 := by
      rw [h1]
    have h2 : ‖hilbertSchmidtInner (A₂ - c • Z) A₁‖ ^ 2 ≤
        (A₂ - c • Z).hilbertSchmidtNorm ^ 2 * A₁.hilbertSchmidtNorm ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (ContinuousLinearMap.norm_hilbertSchmidtInner_le (hA₂.sub (hZ.smul c)) hA₁) 2
    have h2' : ‖hilbertSchmidtInner A₁ A₂‖ ^ 2 ≤
        (A₂.hilbertSchmidtNorm ^ 2 - ‖hilbertSchmidtInner A₂ Z‖ ^ 2) *
          A₁.hilbertSchmidtNorm ^ 2 := by
      simpa only [← h1sq, ← hnorm_proj] using h2
    linarith
  have hrep := hilbertSchmidtInner_rpow_modulus_eq hp1 X Y hXU hYV
  obtain ⟨-, hmod1⟩ := hilbertSchmidtNorm_sq_rpow_modulus_eq hp1 X Y
  obtain ⟨-, hmod2⟩ := hilbertSchmidtNorm_sq_rpow_modulus_polar_eq hp1 X Y hU hXU hV hYV
  rw [SchattenSpace.norm_adjoint] at hmod2
  have hr1 : (semiInner Y.modulus X.modulus).re = ‖X‖ ^ (2 - p) * A₁.hilbertSchmidtNorm ^ 2 := by
    have h := congrArg Complex.re hmod1
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at h
    exact h.symm
  have hr2 : (semiInner Y.adjoint.modulus X.adjoint.modulus).re =
      ‖X‖ ^ (2 - p) * A₂.hilbertSchmidtNorm ^ 2 := by
    have h := congrArg Complex.re hmod2
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at h
    exact h.symm
  have hpow4 : (‖X‖ ^ (2 - p)) ^ 2 = ‖X‖ ^ (4 - 2 * p) := by
    rw [← Real.rpow_natCast (‖X‖ ^ (2 - p)) 2, ← Real.rpow_mul (norm_nonneg X)]
    congr 1; ring
  rw [hrep, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg X) _),
    mul_pow, hr1, hr2, ← hpow4]
  have hmul := mul_le_mul_of_nonneg_left hcs_hs (sq_nonneg (‖X‖ ^ (2 - p)))
  linarith

/-- **Standard Cauchy--Schwarz inequality for the Schatten semi-inner product (`1 ≤ p`):**
`|[Y, X]_p| ≤ ‖Y‖_p ‖X‖_p`. -/
theorem norm_semiInner_le {p : ℝ} {hp : 1 ≤ p} (Y X : SchattenEnd ℂ H p hp) :
    ‖semiInner Y X‖ ≤ ‖Y‖ * ‖X‖ := by
  rcases eq_or_ne X 0 with rfl | hX
  · simp
  have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX
  rcases eq_or_lt_of_le hp with rfl | hp1
  · rw [semiInner_def, show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one, sub_self,
      CFC.rpow_zero _ X.toContinuousLinearMap.modulus_nonneg,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hX_pos.le]
    have htr : ‖(X.toContinuousLinearMap.polarFactor† ∘L
        Y.toContinuousLinearMap).operatorTrace‖ ≤ ‖Y‖ := by
      have hle := norm_operatorTrace_adjoint_comp_le_opNorm_mul
        X.toContinuousLinearMap.polarFactor Y.mem_finiteSubmodule
      rw [SchattenSpace.norm_def]
      calc ‖(X.toContinuousLinearMap.polarFactor† ∘L Y.toContinuousLinearMap).operatorTrace‖
          ≤ ‖X.toContinuousLinearMap.polarFactor‖ *
              ((OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge
                Y.toContinuousLinearMap).toReal := hle
        _ ≤ 1 * ((OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge
              Y.toContinuousLinearMap).toReal :=
            mul_le_mul_of_nonneg_right
              (ContinuousLinearMap.norm_polarFactor_le_one X.toContinuousLinearMap)
              ENNReal.toReal_nonneg
        _ = ((OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge Y.toContinuousLinearMap).toReal :=
            one_mul _
    rw [mul_comm ‖Y‖ ‖X‖]
    exact mul_le_mul_of_nonneg_left htr hX_pos.le
  · have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
    set q : ℝ := p / (p - 1)
    have hq : 1 ≤ q := (le_div_iff₀ hp1_pos).mpr (by linarith)
    set A : H →L[ℂ] H :=
      X.toContinuousLinearMap.polarFactor ∘L (X.toContinuousLinearMap.modulus ^ (p - 1))
    have hsa : IsSelfAdjoint (X.toContinuousLinearMap.modulus ^ (p - 1)) :=
      (CFC.rpow_nonneg).isSelfAdjoint
    have hA_adj : A† =
        (X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L X.toContinuousLinearMap.polarFactor† := by
      simp only [A, ContinuousLinearMap.adjoint_comp, hsa.adjoint_eq]
    have hrpow_mem : IsSchatten q hq (X.toContinuousLinearMap.modulus ^ (p - 1)) :=
      rpow_modulus_mem_schatten X hp1_pos hq (mul_div_cancel₀ p hp1_pos.ne')
    have hrpow_lt : (OperatorIdealFamily.schatten ℂ q hq).gauge
        (X.toContinuousLinearMap.modulus ^ (p - 1)) < ∞ := by
      simpa [OperatorIdealFamily.operatorGauge_apply] using
        OperatorGauge.mem_finiteSubmodule.mp hrpow_mem
    have hA_mem : IsSchatten q hq A :=
      OperatorIdealFamily.comp_left_mem_finiteSubmodule
        X.toContinuousLinearMap.polarFactor hrpow_mem
    have hA_gauge : ((OperatorIdealFamily.schatten ℂ q hq).gauge A).toReal ≤ ‖X‖ ^ (p - 1) := by
      rw [← norm_rpow_modulus X hp1_pos hq (mul_div_cancel₀ p hp1_pos.ne')]
      refine ENNReal.toReal_mono hrpow_lt.ne ?_
      calc (OperatorIdealFamily.schatten ℂ q hq).gauge
            (X.toContinuousLinearMap.polarFactor ∘L (X.toContinuousLinearMap.modulus ^ (p - 1)))
          ≤ ‖X.toContinuousLinearMap.polarFactor‖ₑ *
              (OperatorIdealFamily.schatten ℂ q hq).gauge
                (X.toContinuousLinearMap.modulus ^ (p - 1)) :=
            (OperatorIdealFamily.schatten ℂ q hq).gauge_comp_left_le _ _
        _ ≤ 1 * (OperatorIdealFamily.schatten ℂ q hq).gauge
              (X.toContinuousLinearMap.modulus ^ (p - 1)) := by
            refine mul_le_mul_of_nonneg_right ?_ bot_le
            rw [← ofReal_norm, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal
              (ContinuousLinearMap.norm_polarFactor_le_one X.toContinuousLinearMap)
        _ = (OperatorIdealFamily.schatten ℂ q hq).gauge
              (X.toContinuousLinearMap.modulus ^ (p - 1)) :=
            one_mul _
    have htr : ‖((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L
        X.toContinuousLinearMap.polarFactor† ∘L Y.toContinuousLinearMap).operatorTrace‖ ≤
        ‖X‖ ^ (p - 1) * ‖Y‖ := by
      rw [← ContinuousLinearMap.comp_assoc, ← hA_adj]
      have hle := TauCeti.norm_operatorTrace_adjoint_comp_le hp hq
        (holder_conjugate_div_sub_one hp1) hA_mem Y.mem_finiteSubmodule
      rw [← SchattenSpace.norm_def Y] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right hA_gauge (norm_nonneg Y))
    rw [semiInner_def, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hX_pos.le _)]
    calc ‖X‖ ^ (2 - p) * ‖((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L
          X.toContinuousLinearMap.polarFactor† ∘L Y.toContinuousLinearMap).operatorTrace‖
        ≤ ‖X‖ ^ (2 - p) * (‖X‖ ^ (p - 1) * ‖Y‖) :=
          mul_le_mul_of_nonneg_left htr (Real.rpow_nonneg hX_pos.le _)
      _ = (‖X‖ ^ (2 - p) * ‖X‖ ^ (p - 1)) * ‖Y‖ := by ring
      _ = ‖X‖ * ‖Y‖ := by
          rw [← Real.rpow_add hX_pos, show (2 - p) + (p - 1) = (1 : ℝ) by ring, Real.rpow_one]
      _ = ‖Y‖ * ‖X‖ := mul_comm _ _

end SemiInnerProduct

section Continuity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_toContinuousLinearMap_le {p : ℝ} {hp : 1 ≤ p} (X : SchattenEnd ℂ H p hp) :
    ‖X.toContinuousLinearMap‖ ≤ ‖X‖ := by
  have hX_lt : (OperatorIdealFamily.schatten ℂ p hp).gauge X.toContinuousLinearMap < ∞ := by
    simpa [OperatorIdealFamily.operatorGauge_apply] using
      OperatorGauge.mem_finiteSubmodule.mp X.mem_finiteSubmodule
  rw [SchattenSpace.norm_def, ← ENNReal.toReal_ofReal (norm_nonneg X.toContinuousLinearMap),
    ofReal_norm]
  exact ENNReal.toReal_mono hX_lt.ne
    ((OperatorIdealFamily.schatten ℂ p hp).enorm_le_gauge X.toContinuousLinearMap)

private lemma continuous_toContinuousLinearMap {p : ℝ} {hp : 1 ≤ p} :
    Continuous (fun X : SchattenEnd ℂ H p hp ↦ X.toContinuousLinearMap) := by
  rw [Metric.continuous_iff]
  intro X ε hε
  refine ⟨ε, hε, fun Y hYX ↦ ?_⟩
  rw [dist_eq_norm, ← OperatorGauge.Carrier.toContinuousLinearMap_sub]
  exact (norm_toContinuousLinearMap_le (Y - X)).trans_lt (by simpa [dist_eq_norm] using hYX)

/-- **Weak/duality continuity of `Z ↦ |Z|^{p-1} Z.polarFactor†`:** for `1 < p`, if `Z i → X`
in `SchattenEnd ℂ H p hp` along a filter `l`, then for every `Y : SchattenEnd ℂ H p hp`,
`tr(|Z i|^{p-1} (Z i).polarFactor† Y) → tr(|X|^{p-1} X.polarFactor† Y)`. -/
theorem tendsto_operatorTrace_rpow_modulus_adjoint_comp {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    {ι : Type*} {l : Filter ι} {Z : ι → SchattenEnd ℂ H p hp} {X Y : SchattenEnd ℂ H p hp}
    (hZ : Tendsto Z l (𝓝 X)) :
    Tendsto (fun i ↦
      (((Z i).toContinuousLinearMap.modulus ^ (p - 1)) ∘L
        (Z i).toContinuousLinearMap.polarFactor† ∘L Y.toContinuousLinearMap).operatorTrace)
      l (𝓝 (((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L
        X.toContinuousLinearMap.polarFactor† ∘L Y.toContinuousLinearMap).operatorTrace)) := by
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  set q : ℝ := p / (p - 1)
  have hq : 1 ≤ q := (le_div_iff₀ hp1_pos).mpr (by linarith)
  let A : (H →L[ℂ] H) → (H →L[ℂ] H) := fun T ↦ (T.modulus ^ (p - 1)) ∘L T.polarFactor†
  have hrpow_lt : ∀ W : SchattenEnd ℂ H p hp,
      (OperatorIdealFamily.schatten ℂ q hq).gauge
        (W.toContinuousLinearMap.modulus ^ (p - 1)) < ∞ := by
    intro W
    have hm := rpow_modulus_mem_schatten W hp1_pos hq (mul_div_cancel₀ p hp1_pos.ne')
    simpa [OperatorIdealFamily.operatorGauge_apply] using OperatorGauge.mem_finiteSubmodule.mp hm
  have hA_mem : ∀ W : SchattenEnd ℂ H p hp, IsSchatten q hq (A W.toContinuousLinearMap) :=
    fun W ↦ rpow_modulus_comp_adjoint_polarFactor_mem_holder hp1 W
  have hA_lt : ∀ W : SchattenEnd ℂ H p hp,
      (OperatorIdealFamily.schatten ℂ q hq).gauge (A W.toContinuousLinearMap) < ∞ :=
    fun W ↦ by
      simpa [OperatorIdealFamily.operatorGauge_apply] using
        OperatorGauge.mem_finiteSubmodule.mp (hA_mem W)
  have hA_norm : ∀ W : SchattenEnd ℂ H p hp,
      ((OperatorIdealFamily.schatten ℂ q hq).gauge (A W.toContinuousLinearMap)).toReal ≤
        ‖W‖ ^ (p - 1) := by
    intro W
    rw [← norm_rpow_modulus W hp1_pos hq (mul_div_cancel₀ p hp1_pos.ne')]
    refine ENNReal.toReal_mono (hrpow_lt W).ne ?_
    calc (OperatorIdealFamily.schatten ℂ q hq).gauge (A W.toContinuousLinearMap)
        ≤ (OperatorIdealFamily.schatten ℂ q hq).gauge
            (W.toContinuousLinearMap.modulus ^ (p - 1)) *
            ‖W.toContinuousLinearMap.polarFactor†‖ₑ :=
          (OperatorIdealFamily.schatten ℂ q hq).gauge_comp_right_le _ _
      _ ≤ (OperatorIdealFamily.schatten ℂ q hq).gauge
            (W.toContinuousLinearMap.modulus ^ (p - 1)) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ bot_le
          rw [← ofReal_norm, LinearIsometryEquiv.norm_map, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal
            (ContinuousLinearMap.norm_polarFactor_le_one W.toContinuousLinearMap)
      _ = (OperatorIdealFamily.schatten ℂ q hq).gauge
            (W.toContinuousLinearMap.modulus ^ (p - 1)) := mul_one _
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M : ℝ := ‖X‖ + 1
  set C : ℝ := M ^ (p - 1) + ‖X‖ ^ (p - 1) + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨R, hR_fin, hR_lt⟩ :=
    Y.exists_finiteRank_norm_sub_lt (div_pos hε (by positivity : 0 < 2 * C))
  have hR_tc : IsSchatten 1 le_rfl R.toContinuousLinearMap :=
    mem_schatten_of_finiteRank 1 le_rfl hR_fin
  set K : ℝ := ((OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge R.toContinuousLinearMap).toReal + 1
  have hK_pos : 0 < K := by positivity
  have hnorm_ev : ∀ᶠ i in l, ‖Z i‖ ≤ M := by
    have ht : Tendsto (fun i ↦ ‖Z i‖) l (𝓝 ‖X‖) := continuous_norm.tendsto X |>.comp hZ
    exact (Metric.tendsto_nhds.mp ht 1 one_pos).mono fun i hi ↦ by
      rw [Real.dist_eq] at hi
      linarith [le_abs_self (‖Z i‖ - ‖X‖)]
  have hA_cont : Continuous fun W : SchattenEnd ℂ H p hp ↦ A W.toContinuousLinearMap :=
    (ContinuousLinearMap.continuous_rpow_modulus_comp_adjoint_polarFactor hp1_pos).comp
      continuous_toContinuousLinearMap
  have hA_ev : ∀ᶠ i in l,
      ‖A (Z i).toContinuousLinearMap - A X.toContinuousLinearMap‖ < ε / (2 * K) :=
    (Metric.tendsto_nhds.mp (hA_cont.tendsto X |>.comp hZ)
      (ε / (2 * K)) (div_pos hε (by positivity))).mono fun i hi ↦ by
      simpa [dist_eq_norm] using hi
  refine (hnorm_ev.and hA_ev).mono fun i ⟨hi_norm, hi_op⟩ ↦ ?_
  set D : H →L[ℂ] H := A (Z i).toContinuousLinearMap - A X.toContinuousLinearMap
  have hD_mem : IsSchatten q hq D := Submodule.sub_mem _ (hA_mem (Z i)) (hA_mem X)
  have hD_gauge : ((OperatorIdealFamily.schatten ℂ q hq).gauge D).toReal ≤ C := by
    have htri : (OperatorIdealFamily.schatten ℂ q hq).gauge D ≤
        (OperatorIdealFamily.schatten ℂ q hq).gauge (A (Z i).toContinuousLinearMap) +
          (OperatorIdealFamily.schatten ℂ q hq).gauge (A X.toContinuousLinearMap) := by
      calc (OperatorIdealFamily.schatten ℂ q hq).gauge D
          = (OperatorIdealFamily.schatten ℂ q hq).gauge
              (A (Z i).toContinuousLinearMap + (-1 : ℂ) • A X.toContinuousLinearMap) := by
              simp [D, sub_eq_add_neg]
        _ ≤ (OperatorIdealFamily.schatten ℂ q hq).gauge (A (Z i).toContinuousLinearMap) +
              (OperatorIdealFamily.schatten ℂ q hq).gauge ((-1 : ℂ) • A X.toContinuousLinearMap) :=
              (OperatorIdealFamily.schatten ℂ q hq).gauge_add_le _ _
        _ = (OperatorIdealFamily.schatten ℂ q hq).gauge (A (Z i).toContinuousLinearMap) +
              (OperatorIdealFamily.schatten ℂ q hq).gauge (A X.toContinuousLinearMap) := by
              rw [(OperatorIdealFamily.schatten ℂ q hq).gauge_smul]
              simp
    have htoReal :=
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(hA_lt (Z i)).ne, (hA_lt X).ne⟩) htri
    rw [ENNReal.toReal_add (hA_lt (Z i)).ne (hA_lt X).ne] at htoReal
    have hZ_pow : ‖Z i‖ ^ (p - 1) ≤ M ^ (p - 1) :=
      Real.rpow_le_rpow (norm_nonneg _) hi_norm hp1_pos.le
    linarith [hA_norm (Z i), hA_norm X]
  have h1 : (A (Z i).toContinuousLinearMap ∘L Y.toContinuousLinearMap) ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    simpa [A, ContinuousLinearMap.comp_assoc] using
      rpow_modulus_sub_one_comp_mem_traceClass hp1 (Z i) Y
        ((Z i).toContinuousLinearMap.polarFactor†)
  have h2 : (A X.toContinuousLinearMap ∘L Y.toContinuousLinearMap) ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    simpa [A, ContinuousLinearMap.comp_assoc] using
      rpow_modulus_sub_one_comp_mem_traceClass hp1 X Y
        (X.toContinuousLinearMap.polarFactor†)
  have hDY_tc : (D ∘L Y.toContinuousLinearMap) ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    simpa [D, ContinuousLinearMap.sub_comp] using Submodule.sub_mem _ h1 h2
  have hDR_tc : (D ∘L R.toContinuousLinearMap) ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    OperatorIdealFamily.comp_left_mem_finiteSubmodule D
      (by rwa [← OperatorIdealFamily.schatten_one])
  have hD_tail_tc : (D ∘L (Y - R).toContinuousLinearMap) ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    simpa [OperatorGauge.Carrier.toContinuousLinearMap_sub, ContinuousLinearMap.comp_sub] using
      Submodule.sub_mem _ hDY_tc hDR_tc
  have htr_sub : (A (Z i).toContinuousLinearMap ∘L Y.toContinuousLinearMap).operatorTrace -
      (A X.toContinuousLinearMap ∘L Y.toContinuousLinearMap).operatorTrace =
      (D ∘L (Y - R).toContinuousLinearMap).operatorTrace +
        (D ∘L R.toContinuousLinearMap).operatorTrace := by
    have hs1 := ContinuousLinearMap.operatorTrace_add_of_mem_traceClass h2 hDY_tc
    rw [← ContinuousLinearMap.add_comp, show A X.toContinuousLinearMap + D =
      A (Z i).toContinuousLinearMap by dsimp [D]; abel] at hs1
    have hs2 := ContinuousLinearMap.operatorTrace_add_of_mem_traceClass hD_tail_tc hDR_tc
    rw [← ContinuousLinearMap.comp_add, OperatorGauge.Carrier.toContinuousLinearMap_sub,
      sub_add_cancel] at hs2
    rw [hs1, hs2, ← OperatorGauge.Carrier.toContinuousLinearMap_sub, add_comm,
      add_sub_cancel_right]
  have hD_adj_mem : IsSchatten q hq (D†) := by
    refine OperatorGauge.mem_finiteSubmodule.mpr ?_
    rw [OperatorIdealFamily.operatorGauge_apply, gauge_schatten_adjoint]
    simpa only [OperatorIdealFamily.operatorGauge_apply] using
      OperatorGauge.mem_finiteSubmodule.mp hD_mem
  have hbound1 : ‖(D ∘L (Y - R).toContinuousLinearMap).operatorTrace‖ < ε / 2 := by
    have hle := TauCeti.norm_operatorTrace_adjoint_comp_le hp hq
      (holder_conjugate_div_sub_one hp1) hD_adj_mem (Y - R).mem_finiteSubmodule
    rw [ContinuousLinearMap.adjoint_adjoint, gauge_schatten_adjoint,
      ← SchattenSpace.norm_def] at hle
    calc ‖(D ∘L (Y - R).toContinuousLinearMap).operatorTrace‖
        ≤ ((OperatorIdealFamily.schatten ℂ q hq).gauge D).toReal * ‖Y - R‖ := hle
      _ ≤ C * ‖Y - R‖ := mul_le_mul_of_nonneg_right hD_gauge (norm_nonneg _)
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hR_lt hC_pos
      _ = ε / 2 := by field_simp [hC_pos.ne']
  have hbound2 : ‖(D ∘L R.toContinuousLinearMap).operatorTrace‖ < ε / 2 := by
    have hle := norm_operatorTrace_adjoint_comp_le_opNorm_mul (D†) hR_tc
    rw [ContinuousLinearMap.adjoint_adjoint, LinearIsometryEquiv.norm_map] at hle
    calc ‖(D ∘L R.toContinuousLinearMap).operatorTrace‖
        ≤ ‖D‖ * ((OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge R.toContinuousLinearMap).toReal :=
          hle
      _ ≤ ‖D‖ * K := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg D)
      _ < (ε / (2 * K)) * K := mul_lt_mul_of_pos_right hi_op hK_pos
      _ = ε / 2 := by field_simp [hK_pos.ne']
  rw [Complex.dist_eq]
  change ‖(A (Z i).toContinuousLinearMap ∘L Y.toContinuousLinearMap).operatorTrace -
    (A X.toContinuousLinearMap ∘L Y.toContinuousLinearMap).operatorTrace‖ < ε
  rw [htr_sub]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- **Continuity of the Schatten semi-inner product along lines (`t → 0`):** for `1 < p` and
`X, Y, W : SchattenEnd ℂ H p hp`, `Tendsto (fun t : ℝ ↦ semiInner Y (X + (t : ℂ) • W)) (𝓝 0)
(𝓝 (semiInner Y X))`. -/
theorem tendsto_semiInner_add_smul {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (Y X W : SchattenEnd ℂ H p hp) :
    Tendsto (fun t : ℝ ↦ semiInner Y (X + (t : ℂ) • W)) (𝓝 (0 : ℝ)) (𝓝 (semiInner Y X)) := by
  rcases eq_or_ne X 0 with rfl | hX
  · have heq : (fun t : ℝ ↦ semiInner Y (0 + (t : ℂ) • W)) =
        fun t : ℝ ↦ (t : ℂ) * semiInner Y W := by
      ext t
      rw [zero_add, semiInner_smul_right hp1 Y (t : ℂ) W, Complex.star_def, Complex.conj_ofReal]
    rw [heq, semiInner_zero_right]
    simpa using (Complex.continuous_ofReal.tendsto 0).mul tendsto_const_nhds
  · have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX
    have hline : Tendsto (fun t : ℝ ↦ X + (t : ℂ) • W) (𝓝 (0 : ℝ)) (𝓝 X) := by
      have h := (tendsto_const_nhds (x := X)).add
        ((Complex.continuous_ofReal.tendsto 0).smul (tendsto_const_nhds (x := W)))
      simpa using h
    have hnorm_pow : Tendsto (fun t : ℝ ↦ ((‖X + (t : ℂ) • W‖ ^ (2 - p) : ℝ) : ℂ))
        (𝓝 (0 : ℝ)) (𝓝 ((‖X‖ ^ (2 - p) : ℝ) : ℂ)) := by
      refine Complex.continuous_ofReal.tendsto _ |>.comp ?_
      exact (Real.continuousAt_rpow_const ‖X‖ (2 - p) (Or.inl hX_pos.ne')).tendsto.comp
        (continuous_norm.tendsto X |>.comp hline)
    have htr := tendsto_operatorTrace_rpow_modulus_adjoint_comp hp1 (Y := Y) hline
    simpa only [semiInner_def] using hnorm_pow.mul htr

/-- **Giles--Lumer continuity of the Schatten semi-inner product (Eq. 2.6):** for `1 < p` and
`X, W : SchattenEnd ℂ H p hp`,
`Tendsto (fun t : ℝ ↦ (semiInner W (X + (t : ℂ) • W)).re) (𝓝 0) (𝓝 (semiInner W X).re)`. -/
theorem tendsto_re_semiInner_add_smul {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (W X : SchattenEnd ℂ H p hp) :
    Tendsto (fun t : ℝ ↦ (semiInner W (X + (t : ℂ) • W)).re) (𝓝 (0 : ℝ))
      (𝓝 (semiInner W X).re) :=
  Complex.continuous_re.tendsto _ |>.comp (tendsto_semiInner_add_smul hp1 W X W)

end Continuity

end TauCeti.SchattenEnd
