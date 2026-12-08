module

public import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.KolmogorovCalculus
public import PaperLib.Analysis.OperatorIdeal.SchattenGeometry.SemiInner

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Gâteaux Differentiability, Birkhoff--James Orthogonality, and Parallelism in Schatten Ideals

This module establishes the geometric properties of complex Schatten ideals
`TauCeti.SchattenEnd ℂ H p hp` (`1 < p < ∞`):

1. **Birkhoff--James orthogonality and `p`-norm parallelism:** general normed-space definitions
   `NormedSpace.BirkhoffOrthogonal` (`⊥_B`) and `NormedSpace.NormParallel` (`∥_N`), symmetry of
   norm parallelism, and the Abramovich--Aliprantis--Burkinshaw nonnegative rescaling lemma
   (`NormedSpace.normParallel_iff_forall_smul_nonneg`).
2. **Right-hand Gâteaux differentiability of the Schatten `p`-norm:** for `1 < p` and `X ≠ 0`,
   `lim_{t → 0⁺} (‖X + t Y‖_p - ‖X‖_p) / t = Re([Y, X]_p) / ‖X‖_p`
   (`TauCeti.SchattenEnd.tendsto_gateaux_schatten`).
3. **Characterization and positive symmetry of Birkhoff--James `p`-orthogonality:** for `1 < p`,
   `X ⊥_B Y ↔ [Y, X]_p = 0` (`TauCeti.SchattenEnd.birkhoffOrthogonal_iff_semiInner_eq_zero`),
   symmetry `X ⊥_B Y ↔ Y ⊥_B X` for positive `X, Y ≥ 0`
   (`TauCeti.SchattenEnd.birkhoffOrthogonal_comm_of_nonneg`), and Kittaneh's finite-dimensional
   trace-zero characterization `(one H p hp) ⊥_B Y ↔ tr(Y) = 0`
   (`TauCeti.SchattenEnd.one_birkhoffOrthogonal_iff_operatorTrace_eq_zero`).
4. **Characterization of `p`-norm parallelism (`[BCMWZ]` Thm 4.3):** for `1 < p`,
   `X ∥_N Y ↔ ‖[Y, X]_p‖ = ‖Y‖_p ‖X‖_p` (`TauCeti.SchattenEnd.normParallel_iff_norm_semiInner_eq`)
   and the equivalent trace form (`TauCeti.SchattenEnd.normParallel_iff_norm_operatorTrace_eq`).

## Main declarations

- `NormedSpace.BirkhoffOrthogonal`, `NormedSpace.NormParallel`,
  `NormedSpace.normParallel_symm`, `NormedSpace.normParallel_smul_nonneg_of_eq`,
  `NormedSpace.normParallel_iff_forall_smul_nonneg`
- `TauCeti.SchattenEnd.tendsto_gateaux_schatten`,
  `TauCeti.SchattenEnd.birkhoffOrthogonal_iff_semiInner_eq_zero`,
  `TauCeti.SchattenEnd.birkhoffOrthogonal_comm_of_nonneg`,
  `TauCeti.SchattenEnd.one`, `TauCeti.SchattenEnd.one_birkhoffOrthogonal_iff_operatorTrace_eq_zero`,
  `TauCeti.SchattenEnd.normParallel_iff_norm_semiInner_eq`,
  `TauCeti.SchattenEnd.normParallel_iff_norm_operatorTrace_eq`
-/

@[expose] public section

noncomputable section

open Filter Finset InnerProductSpace Topology
open PaperLib.ContinuousLinearMap (hilbertSchmidtInner
  hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm)
open scoped BigOperators ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal

namespace NormedSpace

section BirkhoffAndParallel

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Birkhoff--James orthogonality** in a complex seminormed space: `x ⊥_B y` means
`‖x‖ ≤ ‖x + γ • y‖` for all scalars `γ : ℂ`. -/
def BirkhoffOrthogonal (x y : E) : Prop :=
  ∀ γ : ℂ, ‖x‖ ≤ ‖x + γ • y‖

/-- Scoped infix notation `x ⊥_B y` for `NormedSpace.BirkhoffOrthogonal x y`. -/
scoped infixl:50 " ⊥_B " => NormedSpace.BirkhoffOrthogonal

/-- **Norm parallelism** in a complex seminormed space: `x ∥_N y` means there exists a unimodular
scalar `c : ℂ` (`‖c‖ = 1`) such that `‖x + c • y‖ = ‖x‖ + ‖y‖`. -/
def NormParallel (x y : E) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ ‖x + c • y‖ = ‖x‖ + ‖y‖

/-- Scoped infix notation `x ∥_N y` for `NormedSpace.NormParallel x y`. -/
scoped infixl:50 " ∥_N " => NormedSpace.NormParallel

/-- **Symmetry of norm parallelism:** `x ∥_N y ↔ y ∥_N x`. -/
theorem normParallel_symm {x y : E} : (x ∥_N y) ↔ (y ∥_N x) := by
  suffices h : ∀ u v : E, (u ∥_N v) → (v ∥_N u) from ⟨h x y, h y x⟩
  rintro u v ⟨c, hc, huv⟩
  refine ⟨star c, by simpa using hc, ?_⟩
  have hsc : star c * c = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  have heq : v + star c • u = star c • (u + c • v) := by
    rw [smul_add, smul_smul, hsc, one_smul, add_comm]
  rw [heq, norm_smul, norm_star, hc, one_mul, huv, add_comm]

private lemma normParallel_smul_nonneg_of_le {x y : E} {c : ℂ} (hc : ‖c‖ = 1)
    (hxy : ‖x + c • y‖ = ‖x‖ + ‖y‖) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    ‖(r : ℂ) • x + c • ((s : ℂ) • y)‖ = ‖(r : ℂ) • x‖ + ‖(s : ℂ) • y‖ := by
  have hs : 0 ≤ s := hr.trans hrs
  have hsr : 0 ≤ s - r := sub_nonneg.mpr hrs
  have hupper : ‖(r : ℂ) • x + c • ((s : ℂ) • y)‖ ≤ ‖(r : ℂ) • x‖ + ‖(s : ℂ) • y‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul c ((s : ℂ) • y), hc, one_mul]
  have hdecomp : (s : ℂ) • (x + c • y) =
      ((r : ℂ) • x + c • ((s : ℂ) • y)) + (((s - r : ℝ) : ℂ) • x) := by
    rw [Complex.ofReal_sub, sub_smul, smul_add, smul_smul, mul_comm (s : ℂ) c, ← smul_smul]
    abel
  have hnorm_s : ‖(s : ℂ) • (x + c • y)‖ = s * (‖x‖ + ‖y‖) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs, hxy]
  have hnorm_sr : ‖((s - r : ℝ) : ℂ) • x‖ = (s - r) * ‖x‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hsr]
  have htri : s * (‖x‖ + ‖y‖) ≤ ‖(r : ℂ) • x + c • ((s : ℂ) • y)‖ + (s - r) * ‖x‖ := by
    rw [← hnorm_s, hdecomp, ← hnorm_sr]
    exact norm_add_le _ _
  have hlower : ‖(r : ℂ) • x‖ + ‖(s : ℂ) • y‖ ≤ ‖(r : ℂ) • x + c • ((s : ℂ) • y)‖ := by
    simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr, Real.norm_of_nonneg hs]
    linarith
  exact le_antisymm hupper hlower

/-- **Abramovich--Aliprantis--Burkinshaw nonnegative rescaling (fixed phase):** if `‖c‖ = 1` and
`‖x + c • y‖ = ‖x‖ + ‖y‖`, then `‖(r : ℂ) • x + c • ((s : ℂ) • y)‖ = ‖(r : ℂ) • x‖ + ‖(s : ℂ) • y‖`
for all nonnegative real scalars `r, s ≥ 0` using the same scalar `c`. -/
theorem normParallel_smul_nonneg_of_eq {x y : E} {c : ℂ} (hc : ‖c‖ = 1)
    (hxy : ‖x + c • y‖ = ‖x‖ + ‖y‖) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ‖(r : ℂ) • x + c • ((s : ℂ) • y)‖ = ‖(r : ℂ) • x‖ + ‖(s : ℂ) • y‖ := by
  rcases le_total r s with hrs | hsr
  · exact normParallel_smul_nonneg_of_le hc hxy hr hrs
  · have hsc : star c * c = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
      norm_num
    have hcs : c * star c = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
      norm_num
    have hyx : ‖y + star c • x‖ = ‖y‖ + ‖x‖ := by
      have heq : y + star c • x = star c • (x + c • y) := by
        rw [smul_add, smul_smul, hsc, one_smul, add_comm]
      rw [heq, norm_smul, norm_star, hc, one_mul, hxy, add_comm]
    have h2 := normParallel_smul_nonneg_of_le (by simpa using hc) hyx hs hsr
    have heq2 : (r : ℂ) • x + c • ((s : ℂ) • y) =
        c • ((s : ℂ) • y + star c • ((r : ℂ) • x)) := by
      calc (r : ℂ) • x + c • ((s : ℂ) • y)
          = (c * star c) • ((r : ℂ) • x) + (c * (s : ℂ)) • y := by
            rw [hcs, one_smul, smul_smul]
        _ = c • ((s : ℂ) • y + star c • ((r : ℂ) • x)) := by
            rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, add_comm]
    rw [heq2, norm_smul, hc, one_mul, h2, add_comm]

/-- **Abramovich--Aliprantis--Burkinshaw Lemma 2.1:** `x ∥_N y` if and only if
`((r : ℂ) • x) ∥_N ((s : ℂ) • y)` for all nonnegative real scalars `r, s ≥ 0`. -/
theorem normParallel_iff_forall_smul_nonneg {x y : E} :
    (x ∥_N y) ↔ ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → (((r : ℂ) • x) ∥_N ((s : ℂ) • y)) := by
  refine ⟨fun ⟨c, hc, hxy⟩ r s hr hs ↦
    ⟨c, hc, normParallel_smul_nonneg_of_eq hc hxy hr hs⟩, fun h ↦ ?_⟩
  simpa using h 1 1 zero_le_one zero_le_one

end BirkhoffAndParallel

end NormedSpace

namespace TauCeti.SchattenEnd

open NormedSpace

section IdentityElement

/-- The identity endomorphism on a finite-dimensional complex Hilbert space as an element of
`SchattenEnd ℂ H p hp`. -/
noncomputable def one (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (p : ℝ) (hp : 1 ≤ p) : SchattenEnd ℂ H p hp :=
  ⟨1, mem_schatten_of_finiteRank p hp
    (FiniteDimensional.of_injective (1 : H →L[ℂ] H).range.subtype Subtype.val_injective)⟩

@[simp]
theorem toContinuousLinearMap_one (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (p : ℝ) (hp : 1 ≤ p) :
    (one H p hp).toContinuousLinearMap = 1 :=
  rfl

end IdentityElement

section OrthogonalityAndParallelism

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_sq_add_smul_re_le {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp) (t : ℝ) :
    ‖X‖ ^ 2 + t * (semiInner Y X).re ≤ ‖X + (t : ℂ) • Y‖ * ‖X‖ := by
  have h1 : ‖X‖ ^ 2 + t * (semiInner Y X).re = (semiInner (X + (t : ℂ) • Y) X).re := by
    rw [semiInner_add_left hp1, semiInner_smul_left, semiInner_self, Complex.add_re,
      Complex.ofReal_re, Complex.re_ofReal_mul]
  rw [h1]
  exact (Complex.re_le_norm _).trans (norm_semiInner_le (X + (t : ℂ) • Y) X)

/-- **Right-hand Gâteaux differentiability of the Schatten `p`-norm (`1 < p`):**
for `X ≠ 0` and `Y` in `SchattenEnd ℂ H p hp`,
`lim_{t → 0⁺} (‖X + t Y‖_p - ‖X‖_p) / t = Re([Y, X]_p) / ‖X‖_p`. -/
theorem tendsto_gateaux_schatten {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp) (hX : X ≠ 0) :
    Tendsto (fun t : ℝ ↦ (‖X + (t : ℂ) • Y‖ - ‖X‖) / t) (𝓝[>] (0 : ℝ))
      (𝓝 ((semiInner Y X).re / ‖X‖)) := by
  have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX
  have hline : Tendsto (fun t : ℝ ↦ X + (t : ℂ) • Y) (𝓝 (0 : ℝ)) (𝓝 X) := by
    have h := (tendsto_const_nhds (x := X)).add
      ((Complex.continuous_ofReal.tendsto 0).smul (tendsto_const_nhds (x := Y)))
    simpa using h
  have hlower : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (semiInner Y X).re / ‖X‖ ≤ (‖X + (t : ℂ) • Y‖ - ‖X‖) / t := by
    refine eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_
    have hle := norm_sq_add_smul_re_le hp1 X Y t
    rw [le_div_iff₀ ht, div_mul_eq_mul_div, div_le_iff₀ hX_pos]
    nlinarith
  have hupper : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (‖X + (t : ℂ) • Y‖ - ‖X‖) / t ≤
        (semiInner Y (X + (t : ℂ) • Y)).re / ‖X + (t : ℂ) • Y‖ := by
    rw [eventually_nhdsWithin_iff]
    refine (hline.eventually_ne hX).mono fun t ht_ne (ht : 0 < t) ↦ ?_
    set Z : SchattenEnd ℂ H p hp := X + (t : ℂ) • Y
    have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.mpr ht_ne
    have hZ_add : Z + (t : ℂ) • (-Y) = X := by
      simp [Z, add_assoc]
    have hle := norm_sq_add_smul_re_le hp1 Z (-Y) t
    rw [hZ_add, semiInner_neg_left, Complex.neg_re] at hle
    rw [div_le_div_iff₀ ht hZ_pos]
    nlinarith
  have hlim_upper : Tendsto (fun t : ℝ ↦ (semiInner Y (X + (t : ℂ) • Y)).re / ‖X + (t : ℂ) • Y‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ((semiInner Y X).re / ‖X‖)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact (tendsto_re_semiInner_add_smul hp1 Y X).div
      ((continuous_norm.tendsto X).comp hline) hX_pos.ne'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim_upper hlower hupper

/-- **`[BCMWZ]` Theorem 3.8 — Characterization of Birkhoff--James orthogonality in `B_p(H)`:**
for `1 < p` and `X, Y ∈ SchattenEnd ℂ H p hp`, `X ⊥_B Y ↔ [Y, X]_p = 0`. -/
theorem birkhoffOrthogonal_iff_semiInner_eq_zero {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp) :
    (X ⊥_B Y) ↔ semiInner Y X = 0 := by
  constructor
  · intro h
    rcases eq_or_ne X 0 with rfl | hX
    · exact semiInner_zero_right Y
    have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX
    have hdir : ∀ c : ℂ, 0 ≤ (semiInner (c • Y) X).re := by
      intro c
      have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          0 ≤ (‖X + (t : ℂ) • (c • Y)‖ - ‖X‖) / t :=
        eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦
          div_nonneg (sub_nonneg.mpr (by simpa [smul_smul] using h ((t : ℂ) * c))) ht.le
      have hdiv : 0 ≤ (semiInner (c • Y) X).re / ‖X‖ :=
        ge_of_tendsto (tendsto_gateaux_schatten hp1 X (c • Y) hX) hnonneg
      exact (div_nonneg_iff.mp hdiv).elim (fun ⟨h1, _⟩ ↦ h1)
        (fun ⟨_, h2⟩ ↦ absurd hX_pos (not_lt.mpr h2))
    have hre1 : 0 ≤ (semiInner Y X).re := by simpa using hdir 1
    have hre2 : 0 ≤ -(semiInner Y X).re := by
      have hm1 := hdir (-1)
      rw [semiInner_smul_left] at hm1
      simpa using hm1
    have him1 : 0 ≤ -(semiInner Y X).im := by
      have hI := hdir Complex.I
      rw [semiInner_smul_left] at hI
      simpa using hI
    have him2 : 0 ≤ (semiInner Y X).im := by
      have hnI := hdir (-Complex.I)
      rw [semiInner_smul_left] at hnI
      simpa using hnI
    exact Complex.ext (by simp; linarith) (by simp; linarith)
  · intro h γ
    rcases eq_or_ne X 0 with rfl | hX
    · simp
    have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX
    have hsq : ‖X‖ ^ 2 ≤ ‖X + γ • Y‖ * ‖X‖ := by
      have h1 : ‖X‖ ^ 2 = (semiInner (X + γ • Y) X).re := by
        rw [semiInner_add_left hp1, semiInner_smul_left, h, mul_zero, add_zero, semiInner_self,
          Complex.ofReal_re]
      rw [h1]
      exact (Complex.re_le_norm _).trans (norm_semiInner_le (X + γ • Y) X)
    nlinarith

private lemma rpow_apply_eq_zero_of_apply_eq_zero {A : H →L[ℂ] H} (hA : 0 ≤ A)
    {r : ℝ} (hr : 0 < r) {x : H} (hx : A x = 0) : (A ^ r) x = 0 := by
  have hmod : A.modulus = A := (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).modulus_eq
  rw [← hmod]
  exact (ContinuousLinearMap.rpow_modulus_apply_eq_zero_iff A hr x).mpr hx

private lemma apply_eq_zero_of_rpow_apply_eq_zero {A : H →L[ℂ] H} (hA : 0 ≤ A)
    {r : ℝ} (hr : 0 < r) {x : H} (hx : (A ^ r) x = 0) : A x = 0 := by
  have hmod : A.modulus = A := (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).modulus_eq
  rw [← hmod] at hx
  exact (ContinuousLinearMap.rpow_modulus_apply_eq_zero_iff A hr x).mp hx

private lemma semiInner_eq_zero_symm_of_nonneg {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp)
    (hX : 0 ≤ X.toContinuousLinearMap) (hY : 0 ≤ Y.toContinuousLinearMap)
    (h : semiInner Y X = 0) :
    semiInner X Y = 0 := by
  rcases eq_or_ne X 0 with rfl | hX_ne
  · simp
  rcases eq_or_ne Y 0 with rfl | hY_ne
  · simp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX_ne
  have hX_mod : X.toContinuousLinearMap.modulus = X.toContinuousLinearMap :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hX).modulus_eq
  have hY_mod : Y.toContinuousLinearMap.modulus = Y.toContinuousLinearMap :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hY).modulus_eq
  set W : H →L[ℂ] H :=
    (X.toContinuousLinearMap ^ ((p - 1) / 2)) ∘L (Y.toContinuousLinearMap ^ (1 / 2 : ℝ))
  have hW_hs : W.IsHilbertSchmidt := by
    have h0 := rpow_modulus_comp_isHilbertSchmidt hp1 X Y 1
    rw [hX_mod, hY_mod, ContinuousLinearMap.one_def] at h0
    simpa only [W, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] using h0
  obtain ⟨-, hnorm⟩ := hilbertSchmidtNorm_sq_rpow_modulus_eq hp1 X Y
  have hmod_semi : semiInner Y.modulus X.modulus = 0 := by
    rw [semiInner_nonneg_eq_operatorTrace hp1 Y.modulus X.modulus
        (by
          rw [SchattenSpace.toContinuousLinearMap_modulus]
          exact X.toContinuousLinearMap.modulus_nonneg)]
    rw [semiInner_nonneg_eq_operatorTrace hp1 Y X hX] at h
    simpa only [SchattenSpace.toContinuousLinearMap_modulus, SchattenSpace.norm_modulus,
      hX_mod, hY_mod] using h
  have hW_norm_sq : W.hilbertSchmidtNorm ^ 2 = 0 := by
    have hmul : ((‖X‖ ^ (2 - p) : ℝ) : ℂ) * ((W.hilbertSchmidtNorm : ℝ) : ℂ) ^ 2 = 0 := by
      simpa only [W, hX_mod, hY_mod, hmod_semi] using hnorm
    have hne : ((‖X‖ ^ (2 - p) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hX_pos _).ne'
    have hsq0 : ((W.hilbertSchmidtNorm : ℝ) : ℂ) ^ 2 = 0 := (mul_eq_zero.mp hmul).resolve_left hne
    exact_mod_cast hsq0
  have hW_norm0 : W.hilbertSchmidtNorm = 0 := sq_eq_zero_iff.mp hW_norm_sq
  have hW_tc : W† ∘L W ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    hW_hs.adjoint.comp_mem_traceClass hW_hs
  have hW_tr0 : (W† ∘L W).operatorTrace = 0 := by
    rw [ContinuousLinearMap.operatorTrace_adjoint_comp,
      hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm (𝕜 := ℂ) W, hW_norm0]
    simp
  have hW_gram0 : W† ∘L W = 0 :=
    (ContinuousLinearMap.isPositive_adjoint_comp_self W).eq_zero_of_operatorTrace_eq_zero
      hW_tc hW_tr0
  have hW0 : W = 0 := by
    ext x
    have hsq : ‖W x‖ ^ 2 = 0 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.comp_apply, hW_gram0, zero_apply, inner_zero_right, map_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hXY_half : X.toContinuousLinearMap ∘L (Y.toContinuousLinearMap ^ (1 / 2 : ℝ)) = 0 := by
    ext x
    have hx : (X.toContinuousLinearMap ^ ((p - 1) / 2))
        ((Y.toContinuousLinearMap ^ (1 / 2 : ℝ)) x) = 0 := by
      simpa [W, ContinuousLinearMap.comp_apply] using congrFun (congrArg DFunLike.coe hW0) x
    exact apply_eq_zero_of_rpow_apply_eq_zero hX (half_pos hp1_pos) hx
  have hY_half_X : (Y.toContinuousLinearMap ^ (1 / 2 : ℝ)) ∘L X.toContinuousLinearMap = 0 := by
    have hadj := congrArg ContinuousLinearMap.adjoint hXY_half
    have hsaY : IsSelfAdjoint (Y.toContinuousLinearMap ^ (1 / 2 : ℝ)) :=
      (CFC.rpow_nonneg).isSelfAdjoint
    have hsaX : IsSelfAdjoint X.toContinuousLinearMap :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hX).isSelfAdjoint
    simpa only [ContinuousLinearMap.adjoint_comp, map_zero,
      hsaY.adjoint_eq, hsaX.adjoint_eq] using hadj
  have hYp1_X : (Y.toContinuousLinearMap ^ (p - 1)) ∘L X.toContinuousLinearMap = 0 := by
    ext x
    have hx1 : (Y.toContinuousLinearMap ^ (1 / 2 : ℝ)) (X.toContinuousLinearMap x) = 0 := by
      simpa [ContinuousLinearMap.comp_apply] using
        congrFun (congrArg DFunLike.coe hY_half_X) x
    have hx2 : Y.toContinuousLinearMap (X.toContinuousLinearMap x) = 0 :=
      apply_eq_zero_of_rpow_apply_eq_zero hY (by norm_num) hx1
    exact rpow_apply_eq_zero_of_apply_eq_zero hY hp1_pos hx2
  rw [semiInner_nonneg_eq_operatorTrace hp1 X Y hY, hYp1_X,
    ContinuousLinearMap.operatorTrace_zero, mul_zero]

/-- **`[BCMWZ]` Proposition 3.1 / Theorem 3.2 — Symmetry of Birkhoff--James `p`-orthogonality
on positive operators:** for `1 < p` and positive `X, Y ≥ 0` in `SchattenEnd ℂ H p hp`,
`X ⊥_B Y ↔ Y ⊥_B X`. -/
theorem birkhoffOrthogonal_comm_of_nonneg {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp)
    (hX : 0 ≤ X.toContinuousLinearMap) (hY : 0 ≤ Y.toContinuousLinearMap) :
    (X ⊥_B Y) ↔ (Y ⊥_B X) := by
  rw [birkhoffOrthogonal_iff_semiInner_eq_zero hp1, birkhoffOrthogonal_iff_semiInner_eq_zero hp1]
  exact ⟨semiInner_eq_zero_symm_of_nonneg hp1 X Y hX hY,
    semiInner_eq_zero_symm_of_nonneg hp1 Y X hY hX⟩

/-- Evaluation of `[Y, one H p hp]_p` on a finite-dimensional complex Hilbert space (`1 < p`):
`[Y, I]_p = ‖I‖_p^{2-p} tr(Y)`. -/
theorem semiInner_one_right [FiniteDimensional ℂ H] {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (Y : SchattenEnd ℂ H p hp) :
    semiInner Y (one H p hp) =
      ((‖one H p hp‖ ^ (2 - p) : ℝ) : ℂ) * Y.toContinuousLinearMap.operatorTrace := by
  rw [semiInner_nonneg_eq_operatorTrace hp1 Y (one H p hp) (by simp [zero_le_one]),
    toContinuousLinearMap_one, CFC.one_rpow,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

/-- **Kittaneh's finite-dimensional trace-zero orthogonality:** on a finite-dimensional complex
Hilbert space `H` (`1 < p`), `I ⊥_B Y ↔ tr(Y) = 0`. -/
theorem one_birkhoffOrthogonal_iff_operatorTrace_eq_zero [FiniteDimensional ℂ H]
    {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p) (Y : SchattenEnd ℂ H p hp) :
    ((one H p hp) ⊥_B Y) ↔ Y.toContinuousLinearMap.operatorTrace = 0 := by
  rw [birkhoffOrthogonal_iff_semiInner_eq_zero hp1, semiInner_one_right hp1 Y]
  rcases subsingleton_or_nontrivial H with hsub | hnontriv
  · have hY0 : Y.toContinuousLinearMap = 0 := Subsingleton.elim _ _
    simp [hY0]
  · have hone_ne : (one H p hp) ≠ 0 := by
      intro h0
      have h1 : (1 : H →L[ℂ] H) = 0 := by
        simpa only [toContinuousLinearMap_one, OperatorGauge.Carrier.toContinuousLinearMap_zero]
          using congrArg OperatorGauge.Carrier.toContinuousLinearMap h0
      exact one_ne_zero h1
    have hnorm_pos : 0 < ‖one H p hp‖ := norm_pos_iff.mpr hone_ne
    have hpow_ne : ((‖one H p hp‖ ^ (2 - p) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hnorm_pos _).ne'
    simp [mul_eq_zero, hpow_ne]

/-! ### Characterization of `p`-norm parallelism (`[BCMWZ]` Theorem 4.3) -/

private lemma young_inequality_strict_of_ne {p a b : ℝ} (hp1 : 1 < p)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    a ^ (p - 1) * b < ((p - 1) / p) * a ^ p + (1 / p) * b ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hw1 : 0 < (p - 1) / p := div_pos (sub_pos.mpr hp1) hp0
  have hw2 : 0 < 1 / p := div_pos zero_lt_one hp0
  have hw_sum : (p - 1) / p + 1 / p = 1 := by field_simp [hp0.ne']; ring
  set x : ℝ := p * Real.log a
  set y : ℝ := p * Real.log b
  have hxy : x ≠ y := by
    intro h
    have hlog : Real.log a = Real.log b := mul_left_cancel₀ hp0.ne' h
    exact hab ((Real.log_injOn_pos ha hb) hlog)
  have hexp_x : Real.exp x = a ^ p := by
    rw [Real.rpow_def_of_pos ha, mul_comm (Real.log a) p]
  have hexp_y : Real.exp y = b ^ p := by
    rw [Real.rpow_def_of_pos hb, mul_comm (Real.log b) p]
  have hexp_mid : Real.exp (((p - 1) / p) * x + (1 / p) * y) = a ^ (p - 1) * b := by
    have harg : ((p - 1) / p) * x + (1 / p) * y = (p - 1) * Real.log a + Real.log b := by
      dsimp only [x, y]
      field_simp [hp0.ne']
    rw [harg, Real.exp_add, Real.rpow_def_of_pos ha, Real.exp_log hb, mul_comm (p - 1)]
  have hstrict := strictConvexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y) hxy hw1 hw2 hw_sum
  simp only [smul_eq_mul, hexp_mid, hexp_x, hexp_y] at hstrict
  exact hstrict

private lemma young_inequality_nonneg {p a b : ℝ} (hp1 : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (p - 1) * b ≤ ((p - 1) / p) * a ^ p + (1 / p) * b ^ p := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [Real.zero_rpow (sub_pos.mpr hp1).ne', zero_mul, Real.zero_rpow (zero_lt_one.trans hp1).ne',
      mul_zero, zero_add]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hb p)
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [mul_zero, Real.zero_rpow (zero_lt_one.trans hp1).ne', mul_zero, add_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg ha p)
  rcases eq_or_ne a b with rfl | hab
  · have hp0 : 0 < p := zero_lt_one.trans hp1
    have hpow : a ^ (p - 1) * a = a ^ p := by
      nth_rw 2 [← Real.rpow_one a]
      rw [← Real.rpow_add ha_pos]
      congr 1; ring
    rw [hpow, ← add_mul, show (p - 1) / p + 1 / p = (1 : ℝ) by field_simp [hp0.ne']; ring,
      one_mul]
  · exact (young_inequality_strict_of_ne hp1 ha_pos hb_pos hab).le

end OrthogonalityAndParallelism

section BesselHelpers

private lemma eq_zero_of_summable_of_nonneg_of_tsum_eq_zero {ι : Type*} {f : ι → ℝ}
    (hf : Summable f) (hnn : ∀ i, 0 ≤ f i) (htsum : (∑' i, f i) = 0) (i : ι) :
    f i = 0 :=
  le_antisymm ((hf.le_tsum i fun j _ ↦ hnn j).trans_eq htsum) (hnn i)

private lemma bessel_tsum_norm_sq_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} (v : ι → H)
    (hv : Orthonormal ℂ v) (x : H) :
    Summable (fun j ↦ ‖⟪x, v j⟫_ℂ‖ ^ 2) ∧ (∑' j, ‖⟪x, v j⟫_ℂ‖ ^ 2) ≤ ‖x‖ ^ 2 := by
  classical
  have hv_inj : Function.Injective v := hv.linearIndependent.injective
  have hrange : Orthonormal ℂ ((↑) : Set.range v → H) :=
    ⟨by rintro ⟨_, j, rfl⟩; exact hv.1 j,
     by
       rintro ⟨_, j₁, rfl⟩ ⟨_, j₂, rfl⟩ hne
       exact hv.2 fun h ↦ hne (Subtype.ext (congrArg v h))⟩
  obtain ⟨B, b, hB_sub, hb_coe⟩ := hrange.exists_hilbertBasis_extension
  let emb : ι → B := fun j ↦ ⟨v j, hB_sub ⟨j, rfl⟩⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ hv_inj (congrArg Subtype.val h)
  have hb_emb (j : ι) : b (emb j) = v j := by rw [hb_coe]
  have hparseval : HasSum (fun β : B ↦ ‖⟪x, b β⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
    have h1 := (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM
    have hre : Complex.reCLM ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := by
      rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hre] at h1
    refine h1.congr_fun fun β ↦ ?_
    rw [Complex.reCLM_apply, ← inner_conj_symm (b β) x, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    norm_cast
  have hsum_j : Summable (fun j : ι ↦ ‖⟪x, v j⟫_ℂ‖ ^ 2) := by
    have hcomp := hparseval.summable.comp_injective hemb_inj
    exact hcomp.congr fun j ↦ by simp [hb_emb j]
  have hle : (∑' j : ι, ‖⟪x, v j⟫_ℂ‖ ^ 2) ≤ ‖x‖ ^ 2 := by
    rw [← hparseval.tsum_eq]
    exact Summable.tsum_le_tsum_of_inj emb hemb_inj (fun _ _ ↦ sq_nonneg _)
      (fun j ↦ by simp [hb_emb j]) hsum_j hparseval.summable
  exact ⟨hsum_j, hle⟩

private lemma bessel_tsum_norm_sq_inner_left_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} (u : ι → H)
    (hu : Orthonormal ℂ u) (y : H) :
    Summable (fun i ↦ ‖⟪u i, y⟫_ℂ‖ ^ 2) ∧ (∑' i, ‖⟪u i, y⟫_ℂ‖ ^ 2) ≤ ‖y‖ ^ 2 := by
  have h := bessel_tsum_norm_sq_inner_le u hu y
  simp_rw [norm_inner_symm y] at h
  exact h

end BesselHelpers

section OrthogonalityAndParallelism

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma tsum_rpow_eq_one_of_norm_eq_one {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X : SchattenEnd ℂ H p hp) (hX : ‖X‖ = 1)
    {ι : Type*} (u : ι → H) (hu : Orthonormal ℂ u) (ev : ι → ℝ) (_ : ∀ i, 0 < ev i)
    (hsum : HasSum (fun i ↦ (ev i : ℂ) • rankOne ℂ (u i) (u i)) X.toContinuousLinearMap.modulus)
    (hmod : 0 ≤ X.toContinuousLinearMap) :
    Summable (fun i ↦ ev i ^ p) ∧ (∑' i, ev i ^ p) = 1 := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hX_mod : X.toContinuousLinearMap.modulus = X.toContinuousLinearMap :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hmod).modulus_eq
  have hP_tc : (X.toContinuousLinearMap ^ p) ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    rw [← OperatorIdealFamily.schatten_one, ← hX_mod]
    exact rpow_modulus_mem_schatten X hp0 le_rfl (mul_one p)
  have hu_inj : Function.Injective u := hu.linearIndependent.injective
  have hrange : Orthonormal ℂ ((↑) : Set.range u → H) :=
    ⟨by rintro ⟨_, i, rfl⟩; exact hu.1 i,
     by
       rintro ⟨_, i₁, rfl⟩ ⟨_, i₂, rfl⟩ hne
       exact hu.2 fun h ↦ hne (Subtype.ext (congrArg u h))⟩
  obtain ⟨B, b, hB_sub, hb_coe⟩ := hrange.exists_hilbertBasis_extension
  let emb : ι → B := fun i ↦ ⟨u i, hB_sub ⟨i, rfl⟩⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ hu_inj (congrArg Subtype.val h)
  have hb_emb (i : ι) : b (emb i) = u i := by rw [hb_coe]
  have hP_apply (i : ι) : X.toContinuousLinearMap (u i) = (ev i : ℂ) • u i := by
    have h1 := hsum.mapL (ContinuousLinearMap.apply ℂ H (u i))
    have h2 : HasSum (fun i' ↦ if i' = i then (ev i : ℂ) • u i else (0 : H))
        ((ev i : ℂ) • u i) := by
      simpa [eq_comm] using hasSum_ite_eq i ((ev i : ℂ) • u i)
    have h3 : HasSum (fun i' ↦ if i' = i then (ev i : ℂ) • u i else (0 : H))
        (X.toContinuousLinearMap (u i)) := by
      rw [← hX_mod]
      refine h1.congr_fun fun i' ↦ ?_
      change (if i' = i then (ev i : ℂ) • u i else 0) =
        ((ev i' : ℂ) • rankOne ℂ (u i') (u i')) (u i)
      rw [smul_apply, rankOne_apply]
      by_cases hii' : i' = i
      · subst hii'; simp [hu.1 i']
      · simp [hii', hu.2 hii']
    exact h3.unique h2
  have hP_off (β : B) (hβ : β ∉ Set.range emb) : X.toContinuousLinearMap (b β) = 0 := by
    have h1 := hsum.mapL (ContinuousLinearMap.apply ℂ H (b β))
    have hzero : HasSum (fun _ : ι ↦ (0 : H)) (X.toContinuousLinearMap.modulus (b β)) := by
      refine h1.congr_fun fun i ↦ ?_
      have horth : ⟪u i, b β⟫_ℂ = 0 := by
        rw [← hb_emb i]
        exact b.orthonormal.2 fun h ↦ hβ ⟨i, h⟩
      simp [rankOne_apply, horth]
    rw [hX_mod] at hzero
    exact hzero.unique hasSum_zero
  have hPr_ev (i : ι) : (X.toContinuousLinearMap ^ p) (u i) = ((ev i ^ p : ℝ) : ℂ) • u i := by
    rw [CFC.rpow_eq_cfc_real hmod]
    have hcont : ContinuousOn (fun r : ℝ ↦ r ^ p) (spectrum ℝ X.toContinuousLinearMap) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le
    exact ContinuousLinearMap.cfc_apply_of_eigenvector
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hmod).isSelfAdjoint
      (by intro h0; have h1 := hu.1 i; rw [h0, norm_zero] at h1; exact zero_ne_one h1)
      (hP_apply i) hcont
  have hPr_off (β : B) (hβ : β ∉ Set.range emb) : (X.toContinuousLinearMap ^ p) (b β) = 0 := by
    rw [CFC.rpow_eq_cfc_real hmod]
    have hcont : ContinuousOn (fun r : ℝ ↦ r ^ p) (spectrum ℝ X.toContinuousLinearMap) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le
    have hcfc : cfc (fun r : ℝ ↦ r ^ p) X.toContinuousLinearMap (b β) =
        (((0 : ℝ) ^ p : ℝ) : ℂ) • b β :=
      ContinuousLinearMap.cfc_apply_of_eigenvector
        (ContinuousLinearMap.nonneg_iff_isPositive.mp hmod).isSelfAdjoint
        (by intro h0; have h1 := b.orthonormal.1 β; rw [h0, norm_zero] at h1; exact zero_ne_one h1)
        (by rw [hP_off β hβ, Complex.ofReal_zero, zero_smul]) hcont
    simpa [Real.zero_rpow hp0.ne'] using hcfc
  have heval_emb (i : ι) : RCLike.re ⟪b (emb i), (X.toContinuousLinearMap ^ p) (b (emb i))⟫_ℂ =
      ev i ^ p := by
    rw [hb_emb i, hPr_ev i, inner_smul_right, inner_self_eq_norm_sq_to_K, hu.1 i]
    simp
  have hsum_B : Summable fun β : B ↦ RCLike.re ⟪b β, (X.toContinuousLinearMap ^ p) (b β)⟫_ℂ :=
    ContinuousLinearMap.summable_re_inner_of_mem_traceClass hP_tc b
  have hsum_ev : Summable fun i : ι ↦ ev i ^ p :=
    (hsum_B.comp_injective hemb_inj).congr fun i ↦ heval_emb i
  have hsupp : Function.support
      (fun β : B ↦ RCLike.re ⟪b β, (X.toContinuousLinearMap ^ p) (b β)⟫_ℂ) ⊆ Set.range emb := by
    intro β hβ
    rw [Function.mem_support] at hβ
    by_contra hnot
    rw [hPr_off β hnot, inner_zero_right, map_zero] at hβ
    exact hβ rfl
  let e_range : ι ≃ Set.range emb := Equiv.ofInjective emb hemb_inj
  have htr : (X.toContinuousLinearMap ^ p).operatorTrace = 1 := by
    rw [← hX_mod, operatorTrace_rpow_modulus_self X, hX, Real.one_rpow, Complex.ofReal_one]
  have htsum_eq : (∑' i : ι, ev i ^ p) = 1 := by
    have h1 := ContinuousLinearMap.tsum_re_inner_eq_re_operatorTrace_of_mem_traceClass hP_tc b
    rw [htr, RCLike.one_re, ← tsum_subtype_eq_of_support_subset hsupp,
      ← e_range.tsum_eq (fun γ : Set.range emb ↦
        RCLike.re ⟪b γ.1, (X.toContinuousLinearMap ^ p) (b γ.1)⟫_ℂ)] at h1
    exact (tsum_congr fun i ↦ (heval_emb i).symm).trans h1
  exact ⟨hsum_ev, htsum_eq⟩

private lemma modulus_eq_of_unit_semiInner_eq_one {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp) (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hXY : semiInner Y X = 1) :
    X.toContinuousLinearMap.modulus = Y.toContinuousLinearMap.modulus := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hmod_le : (semiInner Y.modulus X.modulus).re ≤ 1 := by
    calc (semiInner Y.modulus X.modulus).re
        ≤ ‖semiInner Y.modulus X.modulus‖ := Complex.re_le_norm _
      _ ≤ ‖Y.modulus‖ * ‖X.modulus‖ := norm_semiInner_le _ _
      _ = 1 := by rw [SchattenSpace.norm_modulus, SchattenSpace.norm_modulus, hX, hY, mul_one]
  have hadj_mod_le : (semiInner Y.adjoint.modulus X.adjoint.modulus).re ≤ 1 := by
    calc (semiInner Y.adjoint.modulus X.adjoint.modulus).re
        ≤ ‖semiInner Y.adjoint.modulus X.adjoint.modulus‖ := Complex.re_le_norm _
      _ ≤ ‖Y.adjoint.modulus‖ * ‖X.adjoint.modulus‖ := norm_semiInner_le _ _
      _ = 1 := by
          rw [SchattenSpace.norm_modulus, SchattenSpace.norm_modulus,
            SchattenSpace.norm_adjoint, SchattenSpace.norm_adjoint, hX, hY, mul_one]
  have hcs := norm_semiInner_sq_le_modulus hp1 Y X
  rw [hXY, norm_one, one_pow] at hcs
  have hnn1 : 0 ≤ (semiInner Y.modulus X.modulus).re := (re_semiInner_modulus_nonneg hp1 Y X).1
  have hnn2 : 0 ≤ (semiInner Y.adjoint.modulus X.adjoint.modulus).re :=
    (re_semiInner_modulus_nonneg hp1 Y.adjoint X.adjoint).1
  have hmod_re_eq1 : (semiInner Y.modulus X.modulus).re = 1 := by nlinarith
  set P : H →L[ℂ] H := X.toContinuousLinearMap.modulus
  set Q : H →L[ℂ] H := Y.toContinuousLinearMap.modulus
  have hP0 : 0 ≤ P := X.toContinuousLinearMap.modulus_nonneg
  have hQ0 : 0 ≤ Q := Y.toContinuousLinearMap.modulus_nonneg
  have hPc : IsCompactOperator P :=
    isCompactOperator_of_gauge_schatten_lt_top hp
      (by simpa [P] using X.modulus.gauge_lt_top)
  have hQc : IsCompactOperator Q :=
    isCompactOperator_of_gauge_schatten_lt_top hp
      (by simpa [Q] using Y.modulus.gauge_lt_top)
  obtain ⟨ι, u, ev, _, hu, hev, _, hPu, _, hsumP, -, -⟩ :=
    ContinuousLinearMap.exists_countable_orthonormal_hasSum_rankOne_of_isCompact_nonneg hP0 hPc
  obtain ⟨κ, v, fv, _, hv, hfv, _, hQv, _, hsumQ, hquadQ, -⟩ :=
    ContinuousLinearMap.exists_countable_orthonormal_hasSum_rankOne_of_isCompact_nonneg hQ0 hQc
  have hPX_norm : ‖X.modulus‖ = 1 := by simpa using hX
  have hQY_norm : ‖Y.modulus‖ = 1 := by simpa using hY
  have hsumP_mod : HasSum (fun i ↦ (ev i : ℂ) • rankOne ℂ (u i) (u i))
      X.modulus.toContinuousLinearMap.modulus := by
    simpa [P, ContinuousLinearMap.modulus_modulus] using hsumP
  have hsumQ_mod : HasSum (fun j ↦ (fv j : ℂ) • rankOne ℂ (v j) (v j))
      Y.modulus.toContinuousLinearMap.modulus := by
    simpa [Q, ContinuousLinearMap.modulus_modulus] using hsumQ
  obtain ⟨hsum_evp, htsum_evp⟩ := tsum_rpow_eq_one_of_norm_eq_one hp1 X.modulus hPX_norm u hu ev
    hev hsumP_mod (by simpa [P] using hP0)
  obtain ⟨hsum_fvp, htsum_fvp⟩ := tsum_rpow_eq_one_of_norm_eq_one hp1 Y.modulus hQY_norm v hv fv
    hfv hsumQ_mod (by simpa [Q] using hQ0)
  let w : ι → κ → ℝ := fun i j ↦ ‖⟪u i, v j⟫_ℂ‖ ^ 2
  have hw_nn : ∀ i j, 0 ≤ w i j := fun i j ↦ sq_nonneg _
  have hw_row (i : ι) : Summable (w i) ∧ (∑' j, w i j) ≤ 1 := by
    simpa [w, hu.1 i] using bessel_tsum_norm_sq_inner_le v hv (u i)
  have hw_col (j : κ) : Summable (fun i ↦ w i j) ∧ (∑' i, w i j) ≤ 1 := by
    simpa [w, hv.1 j] using bessel_tsum_norm_sq_inner_left_le u hu (v j)
  let a : ι × κ → ℝ := fun x ↦ ev x.1 ^ p * w x.1 x.2
  let b : ι × κ → ℝ := fun x ↦ fv x.2 ^ p * w x.1 x.2
  let c : ι × κ → ℝ := fun x ↦ ev x.1 ^ (p - 1) * fv x.2 * w x.1 x.2
  have ha_nn : ∀ x, 0 ≤ a x := fun ⟨i, j⟩ ↦
    mul_nonneg (Real.rpow_nonneg (hev i).le p) (hw_nn i j)
  have hb_nn : ∀ x, 0 ≤ b x := fun ⟨i, j⟩ ↦
    mul_nonneg (Real.rpow_nonneg (hfv j).le p) (hw_nn i j)
  have hc_nn : ∀ x, 0 ≤ c x := fun ⟨i, j⟩ ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (hev i).le (p - 1)) (hfv j).le) (hw_nn i j)
  have ha_row (i : ι) : Summable (fun j ↦ a (i, j)) :=
    (hw_row i).1.mul_left (ev i ^ p)
  have ha_row_le (i : ι) : (∑' j, a (i, j)) ≤ ev i ^ p := by
    dsimp only [a]
    rw [tsum_mul_left]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (hev i).le p) (hw_row i).2
  have ha_sum_le : Summable a ∧ (∑' x, a x) ≤ 1 := by
    have hrow_sum : Summable fun i ↦ ∑' j, a (i, j) :=
      .of_nonneg_of_le (fun i ↦ tsum_nonneg fun j ↦ ha_nn (i, j)) ha_row_le hsum_evp
    have hprod : Summable a := (summable_prod_of_nonneg ha_nn).2 ⟨ha_row, hrow_sum⟩
    refine ⟨hprod, ?_⟩
    rw [Summable.tsum_prod hprod]
    exact (hrow_sum.tsum_le_tsum ha_row_le hsum_evp).trans_eq htsum_evp
  have hb_col (j : κ) : Summable (fun i ↦ b (i, j)) :=
    (hw_col j).1.mul_left (fv j ^ p)
  have hb_col_le (j : κ) : (∑' i, b (i, j)) ≤ fv j ^ p := by
    dsimp only [b]
    rw [tsum_mul_left]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (hfv j).le p) (hw_col j).2
  have hb_sum_le : Summable b ∧ (∑' x, b x) ≤ 1 := by
    have hcol_sum : Summable fun j ↦ ∑' i, b (i, j) :=
      .of_nonneg_of_le (fun j ↦ tsum_nonneg fun i ↦ hb_nn (i, j)) hb_col_le hsum_fvp
    let b' : κ × ι → ℝ := fun y ↦ b (y.2, y.1)
    have hprod' : Summable b' :=
      (summable_prod_of_nonneg fun y ↦ hb_nn (y.2, y.1)).2 ⟨hb_col, hcol_sum⟩
    have hprod : Summable b := (Equiv.prodComm ι κ).symm.summable_iff.mp hprod'
    refine ⟨hprod, ?_⟩
    calc (∑' x : ι × κ, b x)
        = ∑' y : κ × ι, b' y := ((Equiv.prodComm κ ι).tsum_eq b).symm
      _ = ∑' j : κ, ∑' i : ι, b (i, j) := Summable.tsum_prod hprod'
      _ ≤ ∑' j : κ, fv j ^ p := hcol_sum.tsum_le_tsum hb_col_le hsum_fvp
      _ = 1 := htsum_fvp
  have hc_le : ∀ x : ι × κ, c x ≤ ((p - 1) / p) * a x + (1 / p) * b x := by
    rintro ⟨i, j⟩
    dsimp only [a, b, c]
    have hy := young_inequality_nonneg hp1 (hev i).le (hfv j).le
    calc ev i ^ (p - 1) * fv j * w i j
        ≤ (((p - 1) / p) * ev i ^ p + (1 / p) * fv j ^ p) * w i j :=
          mul_le_mul_of_nonneg_right hy (hw_nn i j)
      _ = ((p - 1) / p) * (ev i ^ p * w i j) + (1 / p) * (fv j ^ p * w i j) := by ring
  have hc_sum : Summable c :=
    .of_nonneg_of_le hc_nn hc_le
      ((ha_sum_le.1.mul_left ((p - 1) / p)).add (hb_sum_le.1.mul_left (1 / p)))
  have hc_tsum_eq1 : (∑' x, c x) = 1 := by
    have hPQ_tc : ((P ^ (p - 1)) ∘L Q) ∈
        ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
      have h0 := rpow_modulus_sub_one_comp_mem_traceClass hp1 X.modulus Y.modulus 1
      simpa only [P, Q, SchattenSpace.toContinuousLinearMap_modulus,
        ContinuousLinearMap.modulus_modulus, ContinuousLinearMap.one_def,
        ContinuousLinearMap.comp_assoc, ContinuousLinearMap.id_comp] using h0
    have hu_inj : Function.Injective u := hu.linearIndependent.injective
    have hrange : Orthonormal ℂ ((↑) : Set.range u → H) :=
      ⟨by rintro ⟨_, i, rfl⟩; exact hu.1 i,
       by
         rintro ⟨_, i₁, rfl⟩ ⟨_, i₂, rfl⟩ hne
         exact hu.2 fun h ↦ hne (Subtype.ext (congrArg u h))⟩
    obtain ⟨B, bB, hB_sub, hbB_coe⟩ := hrange.exists_hilbertBasis_extension
    let emb : ι → B := fun i ↦ ⟨u i, hB_sub ⟨i, rfl⟩⟩
    have hemb_inj : Function.Injective emb := fun _ _ h ↦ hu_inj (congrArg Subtype.val h)
    have hb_emb (i : ι) : bB (emb i) = u i := by rw [hbB_coe]
    have hP_off (β : B) (hβ : β ∉ Set.range emb) : P (bB β) = 0 := by
      have hzero : HasSum (fun _ : ι ↦ (0 : H)) (P (bB β)) := by
        refine (hsumP.mapL (ContinuousLinearMap.apply ℂ H (bB β))).congr_fun fun i ↦ ?_
        have horth : ⟪u i, bB β⟫_ℂ = 0 := by
          rw [← hb_emb i]
          exact bB.orthonormal.2 fun h ↦ hβ ⟨i, h⟩
        simp [rankOne_apply, horth]
      exact hzero.unique hasSum_zero
    have hP_sa : IsSelfAdjoint P := (ContinuousLinearMap.nonneg_iff_isPositive.mp hP0).isSelfAdjoint
    have hPp1_sa : IsSelfAdjoint (P ^ (p - 1)) := (CFC.rpow_nonneg).isSelfAdjoint
    have hcont_p1 : ContinuousOn (fun r : ℝ ↦ r ^ (p - 1)) (spectrum ℝ P) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp1_pos.le
    have hPp1_u (i : ι) : (P ^ (p - 1)) (u i) = ((ev i ^ (p - 1) : ℝ) : ℂ) • u i := by
      rw [CFC.rpow_eq_cfc_real hP0]
      exact ContinuousLinearMap.cfc_apply_of_eigenvector hP_sa
        (by intro h0; have h1 := hu.1 i; rw [h0, norm_zero] at h1; exact zero_ne_one h1)
        (hPu i) hcont_p1
    have hPp1_off (β : B) (hβ : β ∉ Set.range emb) : (P ^ (p - 1)) (bB β) = 0 := by
      rw [CFC.rpow_eq_cfc_real hP0]
      exact rpow_apply_eq_zero_of_apply_eq_zero hP0 hp1_pos (hP_off β hβ) |>
        fun h ↦ by rwa [CFC.rpow_eq_cfc_real hP0] at h
    have hrow_sum_eq (i : ι) :
        (∑' j, c (i, j)) = RCLike.re ⟪bB (emb i), ((P ^ (p - 1)) ∘L Q) (bB (emb i))⟫_ℂ := by
      have hq : HasSum (fun j : κ ↦ fv j * w i j) (RCLike.re ⟪u i, Q (u i)⟫_ℂ) := by
        refine (hquadQ (u i)).congr_fun fun j ↦ ?_
        rw [inner_smul_right, norm_mul, RCLike.norm_ofReal,
          abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hfv j).le]
      have hq_mul : HasSum (fun j : κ ↦ c (i, j))
          (ev i ^ (p - 1) * RCLike.re ⟪u i, Q (u i)⟫_ℂ) := by
        simpa [c, mul_assoc] using hq.mul_left (ev i ^ (p - 1))
      have hdiag_i : RCLike.re ⟪bB (emb i), ((P ^ (p - 1)) ∘L Q) (bB (emb i))⟫_ℂ =
          ev i ^ (p - 1) * RCLike.re ⟪u i, Q (u i)⟫_ℂ := by
        rw [hb_emb i, ContinuousLinearMap.comp_apply,
          ← hPp1_sa.isSymmetric.apply_clm (u i) (Q (u i)), hPp1_u i, inner_smul_left,
          Complex.conj_ofReal]
        change (((ev i ^ (p - 1) : ℝ) : ℂ) * ⟪u i, Q (u i)⟫_ℂ).re =
          ev i ^ (p - 1) * RCLike.re ⟪u i, Q (u i)⟫_ℂ
        rw [Complex.re_ofReal_mul]
        rfl
      exact hq_mul.tsum_eq.trans hdiag_i.symm
    have hsupp : Function.support
        (fun β : B ↦ RCLike.re ⟪bB β, ((P ^ (p - 1)) ∘L Q) (bB β)⟫_ℂ) ⊆ Set.range emb := by
      intro β hβ
      rw [Function.mem_support] at hβ
      by_contra hnot
      have h0 : ⟪bB β, ((P ^ (p - 1)) ∘L Q) (bB β)⟫_ℂ = 0 := by
        rw [ContinuousLinearMap.comp_apply, ← hPp1_sa.isSymmetric.apply_clm (bB β) (Q (bB β)),
          hPp1_off β hnot, inner_zero_left]
      rw [h0, map_zero] at hβ
      exact hβ rfl
    let e_range : ι ≃ Set.range emb := Equiv.ofInjective emb hemb_inj
    have hPQ_re_eq1 : RCLike.re ((P ^ (p - 1)) ∘L Q).operatorTrace = 1 := by
      have hsemi := semiInner_nonneg_eq_operatorTrace hp1 Y.modulus X.modulus
        (by rw [SchattenSpace.toContinuousLinearMap_modulus]; exact hP0)
      rw [SchattenSpace.toContinuousLinearMap_modulus, SchattenSpace.toContinuousLinearMap_modulus,
        hPX_norm, Real.one_rpow, Complex.ofReal_one, one_mul] at hsemi
      have hre := congrArg Complex.re hsemi
      rw [hmod_re_eq1] at hre
      exact hre.symm
    rw [Summable.tsum_prod hc_sum]
    calc ∑' i : ι, ∑' j : κ, c (i, j)
        = ∑' i : ι, RCLike.re ⟪bB (emb i), ((P ^ (p - 1)) ∘L Q) (bB (emb i))⟫_ℂ :=
          tsum_congr hrow_sum_eq
      _ = ∑' β : Set.range emb, RCLike.re ⟪bB β.1, ((P ^ (p - 1)) ∘L Q) (bB β.1)⟫_ℂ :=
          e_range.tsum_eq
            (fun β : Set.range emb ↦ RCLike.re ⟪bB β.1, ((P ^ (p - 1)) ∘L Q) (bB β.1)⟫_ℂ)
      _ = ∑' β : B, RCLike.re ⟪bB β, ((P ^ (p - 1)) ∘L Q) (bB β)⟫_ℂ :=
          tsum_subtype_eq_of_support_subset hsupp
      _ = RCLike.re ((P ^ (p - 1)) ∘L Q).operatorTrace :=
          ContinuousLinearMap.tsum_re_inner_eq_re_operatorTrace_of_mem_traceClass hPQ_tc bB
      _ = 1 := hPQ_re_eq1
  let Δ : ι × κ → ℝ := fun x ↦ ((p - 1) / p) * a x + (1 / p) * b x - c x
  have hΔ_nn : ∀ x, 0 ≤ Δ x := fun x ↦ sub_nonneg.mpr (hc_le x)
  have hΔ_sum : Summable Δ :=
    ((ha_sum_le.1.mul_left ((p - 1) / p)).add (hb_sum_le.1.mul_left (1 / p))).sub hc_sum
  have hΔ_tsum_le : (∑' x, Δ x) ≤ 0 := by
    rw [Summable.tsum_sub ((ha_sum_le.1.mul_left _).add (hb_sum_le.1.mul_left _)) hc_sum,
      Summable.tsum_add (ha_sum_le.1.mul_left _) (hb_sum_le.1.mul_left _),
      tsum_mul_left, tsum_mul_left, hc_tsum_eq1]
    have hw_sum : (p - 1) / p + 1 / p = 1 := by field_simp [hp0.ne']; ring
    nlinarith [ha_sum_le.2, hb_sum_le.2, div_pos hp1_pos hp0, div_pos zero_lt_one hp0]
  have hΔ_tsum_eq0 : (∑' x, Δ x) = 0 :=
    le_antisymm hΔ_tsum_le (tsum_nonneg hΔ_nn)
  have hΔ_eq0 : ∀ x, Δ x = 0 :=
    eq_zero_of_summable_of_nonneg_of_tsum_eq_zero hΔ_sum hΔ_nn hΔ_tsum_eq0
  have ha_eq1 : (∑' x, a x) = 1 := by
    have h1 := Summable.tsum_sub
      ((ha_sum_le.1.mul_left ((p - 1) / p)).add (hb_sum_le.1.mul_left (1 / p))) hc_sum
    rw [hΔ_tsum_eq0, Summable.tsum_add (ha_sum_le.1.mul_left _) (hb_sum_le.1.mul_left _),
      tsum_mul_left, tsum_mul_left, hc_tsum_eq1] at h1
    have hw1 : 0 < (p - 1) / p := div_pos hp1_pos hp0
    have hw2 : 0 < 1 / p := div_pos zero_lt_one hp0
    have hw_sum : (p - 1) / p + 1 / p = 1 := by field_simp [hp0.ne']; ring
    nlinarith [ha_sum_le.2, hb_sum_le.2]
  have hb_eq1 : (∑' x, b x) = 1 := by
    have h1 := Summable.tsum_sub
      ((ha_sum_le.1.mul_left ((p - 1) / p)).add (hb_sum_le.1.mul_left (1 / p))) hc_sum
    rw [hΔ_tsum_eq0, Summable.tsum_add (ha_sum_le.1.mul_left _) (hb_sum_le.1.mul_left _),
      tsum_mul_left, tsum_mul_left, hc_tsum_eq1, ha_eq1] at h1
    have hw2 : 0 < 1 / p := div_pos zero_lt_one hp0
    have hw_sum : (p - 1) / p + 1 / p = 1 := by field_simp [hp0.ne']; ring
    nlinarith
  have hw_row_eq1 : ∀ i : ι, (∑' j, w i j) = 1 := by
    let g_row : ι → ℝ := fun i ↦ ev i ^ p * (1 - ∑' j, w i j)
    have hg_nn : ∀ i, 0 ≤ g_row i := fun i ↦
      mul_nonneg (Real.rpow_nonneg (hev i).le p) (sub_nonneg.mpr (hw_row i).2)
    have hrow_sum : Summable fun i ↦ ∑' j, a (i, j) :=
      .of_nonneg_of_le (fun i ↦ tsum_nonneg fun j ↦ ha_nn (i, j)) ha_row_le hsum_evp
    have hg_eq : g_row = fun i ↦ ev i ^ p - ∑' j, a (i, j) := by
      ext i; dsimp only [g_row, a]; rw [tsum_mul_left]; ring
    have hg_sum : Summable g_row := hg_eq ▸ hsum_evp.sub hrow_sum
    have hg_tsum0 : (∑' i, g_row i) = 0 := by
      rw [hg_eq, Summable.tsum_sub hsum_evp hrow_sum, htsum_evp,
        ← Summable.tsum_prod ha_sum_le.1, ha_eq1, sub_self]
    intro i
    have hi0 := eq_zero_of_summable_of_nonneg_of_tsum_eq_zero hg_sum hg_nn hg_tsum0 i
    dsimp only [g_row] at hi0
    have hevi_ne : ev i ^ p ≠ 0 := (Real.rpow_pos_of_pos (hev i) p).ne'
    linarith [(mul_eq_zero.mp hi0).resolve_left hevi_ne]
  have hw_col_eq1 : ∀ j : κ, (∑' i, w i j) = 1 := by
    let g_col : κ → ℝ := fun j ↦ fv j ^ p * (1 - ∑' i, w i j)
    have hg_nn : ∀ j, 0 ≤ g_col j := fun j ↦
      mul_nonneg (Real.rpow_nonneg (hfv j).le p) (sub_nonneg.mpr (hw_col j).2)
    have hcol_sum : Summable fun j ↦ ∑' i, b (i, j) :=
      .of_nonneg_of_le (fun j ↦ tsum_nonneg fun i ↦ hb_nn (i, j)) hb_col_le hsum_fvp
    have hg_eq : g_col = fun j ↦ fv j ^ p - ∑' i, b (i, j) := by
      ext j; dsimp only [g_col, b]; rw [tsum_mul_left]; ring
    have hg_sum : Summable g_col := hg_eq ▸ hsum_fvp.sub hcol_sum
    let b' : κ × ι → ℝ := fun y ↦ b (y.2, y.1)
    have hprod' : Summable b' := (Equiv.prodComm ι κ).symm.summable_iff.mpr hb_sum_le.1
    have hb_eq1' : (∑' y : κ × ι, b' y) = 1 :=
      ((Equiv.prodComm κ ι).tsum_eq b).trans hb_eq1
    have hg_tsum0 : (∑' j, g_col j) = 0 := by
      rw [hg_eq, Summable.tsum_sub hsum_fvp hcol_sum, htsum_fvp,
        ← Summable.tsum_prod hprod', hb_eq1', sub_self]
    intro j
    have hj0 := eq_zero_of_summable_of_nonneg_of_tsum_eq_zero hg_sum hg_nn hg_tsum0 j
    dsimp only [g_col] at hj0
    have hfvj_ne : fv j ^ p ≠ 0 := (Real.rpow_pos_of_pos (hfv j) p).ne'
    linarith [(mul_eq_zero.mp hj0).resolve_left hfvj_ne]
  have hev_eq_of_inner_ne : ∀ (i : ι) (j : κ), ⟪u i, v j⟫_ℂ ≠ 0 → ev i = fv j := by
    intro i j hij
    have hw_ne : w i j ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hij)
    have h0 := hΔ_eq0 (i, j)
    have hfac : (((p - 1) / p) * ev i ^ p + (1 / p) * fv j ^ p -
        ev i ^ (p - 1) * fv j) * w i j = 0 := by
      dsimp only [Δ, a, b, c] at h0
      linarith
    have hy_eq : ((p - 1) / p) * ev i ^ p + (1 / p) * fv j ^ p = ev i ^ (p - 1) * fv j :=
      sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hw_ne)
    by_contra hne
    exact (young_inequality_strict_of_ne hp1 (hev i) (hfv j) hne).ne hy_eq.symm
  have hQu : ∀ i : ι, Q (u i) = P (u i) := by
    intro i
    have hv_inj : Function.Injective v := hv.linearIndependent.injective
    have hrange : Orthonormal ℂ ((↑) : Set.range v → H) :=
      ⟨by rintro ⟨_, j, rfl⟩; exact hv.1 j,
       by
         rintro ⟨_, j₁, rfl⟩ ⟨_, j₂, rfl⟩ hne
         exact hv.2 fun h ↦ hne (Subtype.ext (congrArg v h))⟩
    obtain ⟨B, bB, hB_sub, hbB_coe⟩ := hrange.exists_hilbertBasis_extension
    let emb : κ → B := fun j ↦ ⟨v j, hB_sub ⟨j, rfl⟩⟩
    have hemb_inj : Function.Injective emb := fun _ _ h ↦ hv_inj (congrArg Subtype.val h)
    have hb_emb (j : κ) : bB (emb j) = v j := by rw [hbB_coe]
    have hparsev : HasSum (fun β : B ↦ ‖⟪bB β, u i⟫_ℂ‖ ^ 2) 1 := by
      have h1 := (bB.hasSum_inner_mul_inner (u i) (u i)).mapL Complex.reCLM
      have hre : Complex.reCLM ⟪u i, u i⟫_ℂ = 1 := by
        rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K, hu.1 i]
        simp
      rw [hre] at h1
      refine h1.congr_fun fun β ↦ ?_
      rw [Complex.reCLM_apply, ← inner_conj_symm (u i) (bB β), mul_comm,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
    have hsupp_rep :
        Function.support (fun β : B ↦ ⟪bB β, u i⟫_ℂ • bB β) ⊆ Set.range emb := by
      intro β hβ
      rw [Function.mem_support] at hβ
      by_contra hnot
      have hsplit := hparsev.summable.tsum_subtype_add_tsum_subtype_compl (Set.range emb)
      let e_range : κ ≃ Set.range emb := Equiv.ofInjective emb hemb_inj
      have hrange_eq1 :
          (∑' γ : Set.range emb, ‖⟪bB γ.1, u i⟫_ℂ‖ ^ 2) = 1 := by
        rw [← e_range.tsum_eq (fun γ : Set.range emb ↦ ‖⟪bB γ.1, u i⟫_ℂ‖ ^ 2)]
        simpa [e_range, hb_emb, w, norm_inner_symm] using hw_row_eq1 i
      rw [hparsev.tsum_eq, hrange_eq1] at hsplit
      have hcompl_eq0 :
          (∑' γ : ↥((Set.range emb)ᶜ), ‖⟪bB γ.1, u i⟫_ℂ‖ ^ 2) = 0 := by linarith
      have hcompl_sum : Summable (fun γ : ↥((Set.range emb)ᶜ) ↦ ‖⟪bB γ.1, u i⟫_ℂ‖ ^ 2) :=
        hparsev.summable.subtype _
      have hβ0 : ‖⟪bB (⟨β, hnot⟩ : ↥((Set.range emb)ᶜ)).1, u i⟫_ℂ‖ ^ 2 = 0 :=
        eq_zero_of_summable_of_nonneg_of_tsum_eq_zero hcompl_sum (fun _ ↦ sq_nonneg _)
          hcompl_eq0 ⟨β, hnot⟩
      have hinner0 : ⟪bB β, u i⟫_ℂ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hβ0)
      exact hβ (by simp [hinner0])
    have hu_sum : HasSum (fun j : κ ↦ ⟪v j, u i⟫_ℂ • v j) (u i) := by
      have hrepr_bB : HasSum (fun β : B ↦ ⟪bB β, u i⟫_ℂ • bB β) (u i) := by
        simpa only [bB.repr_apply_apply] using bB.hasSum_repr (u i)
      have hrep := (hasSum_subtype_iff_of_support_subset hsupp_rep).mpr hrepr_bB
      let e_range : κ ≃ Set.range emb := Equiv.ofInjective emb hemb_inj
      exact (e_range.hasSum_iff.mpr hrep).congr_fun fun j ↦ by
        simp only [Function.comp_apply, e_range, Equiv.ofInjective_apply, hb_emb]
    have hQu_sum : HasSum (fun j : κ ↦ (ev i : ℂ) • (⟪v j, u i⟫_ℂ • v j)) (Q (u i)) := by
      refine (hu_sum.mapL Q).congr_fun fun j ↦ ?_
      rw [map_smul, hQv j]
      by_cases hij : ⟪u i, v j⟫_ℂ = 0
      · have hji : ⟪v j, u i⟫_ℂ = 0 := by rw [← inner_conj_symm, hij, map_zero]
        simp [hji]
      · rw [hev_eq_of_inner_ne i j hij, smul_smul, mul_comm, ← smul_smul]; rfl
    exact hQu_sum.unique (hu_sum.const_smul (ev i : ℂ)) |>.trans (hPu i).symm
  have hPv : ∀ j : κ, P (v j) = Q (v j) := by
    intro j
    have hu_inj : Function.Injective u := hu.linearIndependent.injective
    have hrange : Orthonormal ℂ ((↑) : Set.range u → H) :=
      ⟨by rintro ⟨_, i, rfl⟩; exact hu.1 i,
       by
         rintro ⟨_, i₁, rfl⟩ ⟨_, i₂, rfl⟩ hne
         exact hu.2 fun h ↦ hne (Subtype.ext (congrArg u h))⟩
    obtain ⟨B, bB, hB_sub, hbB_coe⟩ := hrange.exists_hilbertBasis_extension
    let emb : ι → B := fun i ↦ ⟨u i, hB_sub ⟨i, rfl⟩⟩
    have hemb_inj : Function.Injective emb := fun _ _ h ↦ hu_inj (congrArg Subtype.val h)
    have hb_emb (i : ι) : bB (emb i) = u i := by rw [hbB_coe]
    have hparsev : HasSum (fun β : B ↦ ‖⟪bB β, v j⟫_ℂ‖ ^ 2) 1 := by
      have h1 := (bB.hasSum_inner_mul_inner (v j) (v j)).mapL Complex.reCLM
      have hre : Complex.reCLM ⟪v j, v j⟫_ℂ = 1 := by
        rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K, hv.1 j]
        simp
      rw [hre] at h1
      refine h1.congr_fun fun β ↦ ?_
      rw [Complex.reCLM_apply, ← inner_conj_symm (v j) (bB β), mul_comm,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
    have hsupp_rep :
        Function.support (fun β : B ↦ ⟪bB β, v j⟫_ℂ • bB β) ⊆ Set.range emb := by
      intro β hβ
      rw [Function.mem_support] at hβ
      by_contra hnot
      have hsplit := hparsev.summable.tsum_subtype_add_tsum_subtype_compl (Set.range emb)
      let e_range : ι ≃ Set.range emb := Equiv.ofInjective emb hemb_inj
      have hrange_eq1 :
          (∑' γ : Set.range emb, ‖⟪bB γ.1, v j⟫_ℂ‖ ^ 2) = 1 := by
        rw [← e_range.tsum_eq (fun γ : Set.range emb ↦ ‖⟪bB γ.1, v j⟫_ℂ‖ ^ 2)]
        simpa [e_range, hb_emb, w] using hw_col_eq1 j
      rw [hparsev.tsum_eq, hrange_eq1] at hsplit
      have hcompl_eq0 :
          (∑' γ : ↥((Set.range emb)ᶜ), ‖⟪bB γ.1, v j⟫_ℂ‖ ^ 2) = 0 := by linarith
      have hcompl_sum : Summable (fun γ : ↥((Set.range emb)ᶜ) ↦ ‖⟪bB γ.1, v j⟫_ℂ‖ ^ 2) :=
        hparsev.summable.subtype _
      have hβ0 : ‖⟪bB (⟨β, hnot⟩ : ↥((Set.range emb)ᶜ)).1, v j⟫_ℂ‖ ^ 2 = 0 :=
        eq_zero_of_summable_of_nonneg_of_tsum_eq_zero hcompl_sum (fun _ ↦ sq_nonneg _)
          hcompl_eq0 ⟨β, hnot⟩
      have hinner0 : ⟪bB β, v j⟫_ℂ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hβ0)
      exact hβ (by simp [hinner0])
    have hv_sum : HasSum (fun i : ι ↦ ⟪u i, v j⟫_ℂ • u i) (v j) := by
      have hrepr_bB : HasSum (fun β : B ↦ ⟪bB β, v j⟫_ℂ • bB β) (v j) := by
        simpa only [bB.repr_apply_apply] using bB.hasSum_repr (v j)
      have hrep := (hasSum_subtype_iff_of_support_subset hsupp_rep).mpr hrepr_bB
      let e_range : ι ≃ Set.range emb := Equiv.ofInjective emb hemb_inj
      exact (e_range.hasSum_iff.mpr hrep).congr_fun fun i ↦ by
        simp only [Function.comp_apply, e_range, Equiv.ofInjective_apply, hb_emb]
    have hPv_sum : HasSum (fun i : ι ↦ (fv j : ℂ) • (⟪u i, v j⟫_ℂ • u i)) (P (v j)) := by
      refine (hv_sum.mapL P).congr_fun fun i ↦ ?_
      rw [map_smul, hPu i]
      by_cases hij : ⟪u i, v j⟫_ℂ = 0
      · simp [hij]
      · rw [hev_eq_of_inner_ne i j hij, smul_smul, mul_comm, ← smul_smul]; rfl
    exact hPv_sum.unique (hv_sum.const_smul (fv j : ℂ)) |>.trans (hQv j).symm
  have hQP_eq_PP : Q ∘L P = P ∘L P := by
    have h1 := hsumP.mapL (ContinuousLinearMap.compL ℂ H H H Q)
    have h2 := hsumP.mapL (ContinuousLinearMap.compL ℂ H H H P)
    refine h1.unique (h2.congr_fun fun i ↦ ?_)
    ext x
    simp [ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, rankOne_apply, hQu i]
  have hPQ_eq_QQ : P ∘L Q = Q ∘L Q := by
    have h1 := hsumQ.mapL (ContinuousLinearMap.compL ℂ H H H P)
    have h2 := hsumQ.mapL (ContinuousLinearMap.compL ℂ H H H Q)
    refine h1.unique (h2.congr_fun fun j ↦ ?_)
    ext x
    simp [ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, rankOne_apply, hPv j]
  have hP_sa : IsSelfAdjoint P := (ContinuousLinearMap.nonneg_iff_isPositive.mp hP0).isSelfAdjoint
  have hQ_sa : IsSelfAdjoint Q := (ContinuousLinearMap.nonneg_iff_isPositive.mp hQ0).isSelfAdjoint
  have hPP_eq_QQ : P ∘L P = Q ∘L Q := by
    calc P ∘L P = (P ∘L P)† := by rw [ContinuousLinearMap.adjoint_comp, hP_sa.adjoint_eq]
      _ = (Q ∘L P)† := by rw [hQP_eq_PP]
      _ = P ∘L Q := by rw [ContinuousLinearMap.adjoint_comp, hP_sa.adjoint_eq, hQ_sa.adjoint_eq]
      _ = Q ∘L Q := hPQ_eq_QQ
  have hP_mod : P = P.modulus :=
    ContinuousLinearMap.eq_modulus_iff.2 ⟨ContinuousLinearMap.nonneg_iff_isPositive.mp hP0,
      by rw [hP_sa.adjoint_eq]⟩
  have hQ_mod : Q = P.modulus :=
    ContinuousLinearMap.eq_modulus_iff.2 ⟨ContinuousLinearMap.nonneg_iff_isPositive.mp hQ0,
      by rw [← hPP_eq_QQ, hP_sa.adjoint_eq]⟩
  exact hP_mod.trans hQ_mod.symm

private lemma eq_of_unit_semiInner_eq_one {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp) (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hXY : semiInner Y X = 1) :
    X = Y := by
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hmod_eq : X.toContinuousLinearMap.modulus = Y.toContinuousLinearMap.modulus :=
    modulus_eq_of_unit_semiInner_eq_one hp1 X Y hX hY hXY
  have hsub_mod : Y.modulus = X.modulus := by
    apply OperatorGauge.Carrier.ext
    rw [SchattenSpace.toContinuousLinearMap_modulus, SchattenSpace.toContinuousLinearMap_modulus]
    exact hmod_eq.symm
  set P : H →L[ℂ] H := X.toContinuousLinearMap.modulus
  have hP0 : 0 ≤ P := X.toContinuousLinearMap.modulus_nonneg
  have hP_sa : IsSelfAdjoint P := (ContinuousLinearMap.nonneg_iff_isPositive.mp hP0).isSelfAdjoint
  set U : H →L[ℂ] H := X.toContinuousLinearMap.polarFactor
  set V : H →L[ℂ] H := Y.toContinuousLinearMap.polarFactor
  set A₁ : H →L[ℂ] H := (P ^ ((p - 1) / 2)) ∘L (P ^ (1 / 2 : ℝ))
  set A₂ : H →L[ℂ] H := (P ^ ((p - 1) / 2)) ∘L U† ∘L V ∘L (P ^ (1 / 2 : ℝ))
  have hA₁_hs : A₁.IsHilbertSchmidt := by
    have h0 := rpow_modulus_comp_isHilbertSchmidt hp1 X X 1
    rw [ContinuousLinearMap.one_def] at h0
    simpa only [A₁, P, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] using h0
  have hA₂_hs : A₂.IsHilbertSchmidt := by
    have h0 := rpow_modulus_comp_isHilbertSchmidt hp1 X X (U† ∘L V)
    simpa only [A₂, P, ContinuousLinearMap.comp_assoc] using h0
  have hA_inner : hilbertSchmidtInner A₁ A₂ = 1 := by
    have h1 := hilbertSchmidtInner_rpow_modulus_eq hp1 X Y
      X.toContinuousLinearMap.polarFactor_comp_modulus
      Y.toContinuousLinearMap.polarFactor_comp_modulus
    rw [← hmod_eq] at h1
    simpa only [A₁, A₂, P, U, V, hX, Real.one_rpow, Complex.ofReal_one, one_mul, hXY] using
      h1.symm
  have hA₁_norm : (A₁.hilbertSchmidtNorm : ℂ) ^ 2 = 1 := by
    obtain ⟨-, h1⟩ := hilbertSchmidtNorm_sq_rpow_modulus_eq hp1 X Y
    have hsemi : semiInner Y.modulus X.modulus = 1 := by
      rw [hsub_mod, semiInner_self, SchattenSpace.norm_modulus, hX, one_pow, Complex.ofReal_one]
    rw [← hmod_eq, hX, Real.one_rpow, Complex.ofReal_one, one_mul, hsemi] at h1
    exact h1
  have hA₂_norm : (A₂.hilbertSchmidtNorm : ℂ) ^ 2 = 1 := by
    obtain ⟨-, h2⟩ := hilbertSchmidtNorm_sq_rpow_modulus_polar_eq hp1 X Y
      X.toContinuousLinearMap.isPartialIsometry_polarFactor
      X.toContinuousLinearMap.polarFactor_comp_modulus
      Y.toContinuousLinearMap.isPartialIsometry_polarFactor
      Y.toContinuousLinearMap.polarFactor_comp_modulus
    have hadj_mod_le : (semiInner Y.adjoint.modulus X.adjoint.modulus).re ≤ 1 := by
      calc (semiInner Y.adjoint.modulus X.adjoint.modulus).re
          ≤ ‖semiInner Y.adjoint.modulus X.adjoint.modulus‖ := Complex.re_le_norm _
        _ ≤ ‖Y.adjoint.modulus‖ * ‖X.adjoint.modulus‖ := norm_semiInner_le _ _
        _ = 1 := by
            rw [SchattenSpace.norm_modulus, SchattenSpace.norm_modulus,
              SchattenSpace.norm_adjoint, SchattenSpace.norm_adjoint, hX, hY, mul_one]
    have hcs := norm_semiInner_sq_le_modulus hp1 Y X
    have hmod_re1 : (semiInner Y.modulus X.modulus).re = 1 := by
      rw [hsub_mod, semiInner_self, SchattenSpace.norm_modulus, hX, one_pow, Complex.ofReal_one,
        Complex.one_re]
    rw [hXY, norm_one, one_pow, hmod_re1, mul_one] at hcs
    have hadj_eq1 : semiInner Y.adjoint.modulus X.adjoint.modulus = 1 := by
      have hre : (semiInner Y.adjoint.modulus X.adjoint.modulus).re = 1 :=
        le_antisymm hadj_mod_le hcs
      have hreal := (re_semiInner_modulus_nonneg hp1 Y.adjoint X.adjoint).2
      rw [hreal, hre, Complex.ofReal_one]
    rw [← hmod_eq, SchattenSpace.norm_adjoint, hX, Real.one_rpow, Complex.ofReal_one,
      one_mul, hadj_eq1] at h2
    exact h2
  have hdiff_tc : (A₁ - A₂)† ∘L (A₁ - A₂) ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    (hA₁_hs.sub hA₂_hs).adjoint.comp_mem_traceClass (hA₁_hs.sub hA₂_hs)
  have hdiff_tr0 : ((A₁ - A₂)† ∘L (A₁ - A₂)).operatorTrace = 0 := by
    have h1 : hilbertSchmidtInner A₁ A₁ = 1 :=
      (hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm (𝕜 := ℂ) A₁).trans hA₁_norm
    have h2 : hilbertSchmidtInner A₂ A₂ = 1 :=
      (hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm (𝕜 := ℂ) A₂).trans hA₂_norm
    have hA_inner' : hilbertSchmidtInner A₂ A₁ = 1 := by
      calc hilbertSchmidtInner A₂ A₁
          = starRingEnd ℂ (hilbertSchmidtInner A₁ A₂) :=
            (ContinuousLinearMap.hilbertSchmidtInner_conj_symm A₂ A₁).symm
        _ = 1 := by rw [hA_inner, map_one]
    rw [ContinuousLinearMap.operatorTrace_adjoint_comp,
      ContinuousLinearMap.hilbertSchmidtInner_sub_left hA₁_hs hA₂_hs (hA₁_hs.sub hA₂_hs),
      ContinuousLinearMap.hilbertSchmidtInner_sub_right hA₁_hs hA₁_hs hA₂_hs,
      ContinuousLinearMap.hilbertSchmidtInner_sub_right hA₂_hs hA₁_hs hA₂_hs,
      h1, h2, hA_inner, hA_inner']
    norm_num
  have hdiff_gram0 : (A₁ - A₂)† ∘L (A₁ - A₂) = 0 :=
    (ContinuousLinearMap.isPositive_adjoint_comp_self (A₁ - A₂)).eq_zero_of_operatorTrace_eq_zero
      hdiff_tc hdiff_tr0
  have hA_eq : A₁ = A₂ := by
    rw [← sub_eq_zero]
    ext x
    have hsq : ‖(A₁ - A₂) x‖ ^ 2 = 0 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.comp_apply, hdiff_gram0, zero_apply, inner_zero_right, map_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hPc : IsCompactOperator P :=
    isCompactOperator_of_gauge_schatten_lt_top hp
      (by simpa [P] using X.modulus.gauge_lt_top)
  obtain ⟨ι, u, ev, _, hu, hev, _, hPu, _, hsumP, -, -⟩ :=
    ContinuousLinearMap.exists_countable_orthonormal_hasSum_rankOne_of_isCompact_nonneg hP0 hPc
  have hPrpow_u : ∀ (r : ℝ) (hr : 0 < r) (i : ι),
      (P ^ r) (u i) = ((ev i ^ r : ℝ) : ℂ) • u i := by
    intro r hr i
    rw [CFC.rpow_eq_cfc_real hP0]
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ r) (spectrum ℝ P) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr.le
    exact ContinuousLinearMap.cfc_apply_of_eigenvector hP_sa
      (by intro h0; have h1 := hu.1 i; rw [h0, norm_zero] at h1; exact zero_ne_one h1)
      (hPu i) hcont
  have hUu_eq_Vu : ∀ i : ι, U (u i) = V (u i) := by
    intro i
    have hP_half : (P ^ (1 / 2 : ℝ)) (u i) = ((ev i ^ (1 / 2 : ℝ) : ℝ) : ℂ) • u i :=
      hPrpow_u (1 / 2) (by norm_num) i
    have hP_p1 : (P ^ ((p - 1) / 2)) (u i) = ((ev i ^ ((p - 1) / 2) : ℝ) : ℂ) • u i :=
      hPrpow_u ((p - 1) / 2) (half_pos hp1_pos) i
    have hsa_p1 : IsSelfAdjoint (P ^ ((p - 1) / 2)) := (CFC.rpow_nonneg).isSelfAdjoint
    have hpow : ((ev i ^ ((p - 1) / 2) : ℝ) : ℂ) * ((ev i ^ (1 / 2 : ℝ) : ℝ) : ℂ) =
        ((ev i ^ (p / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add (hev i)]
      congr 2; ring
    have h1 : ⟪u i, A₁ (u i)⟫_ℂ = ((ev i ^ (p / 2) : ℝ) : ℂ) := by
      dsimp only [A₁]
      rw [ContinuousLinearMap.comp_apply, hP_half, map_smul, hP_p1, smul_smul,
        inner_smul_right, inner_self_eq_norm_sq_to_K, hu.1 i, RCLike.ofReal_one, one_pow,
        mul_one, mul_comm, hpow]
    have h2 : ⟪u i, A₂ (u i)⟫_ℂ = ((ev i ^ (p / 2) : ℝ) : ℂ) * ⟪U (u i), V (u i)⟫_ℂ := by
      dsimp only [A₂]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ← hsa_p1.isSymmetric.apply_clm (u i) _, hP_p1, hP_half,
        map_smul, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        ContinuousLinearMap.adjoint_inner_right]
      calc ((ev i ^ ((p - 1) / 2) : ℝ) : ℂ) *
              (((ev i ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ⟪U (u i), V (u i)⟫_ℂ)
          = (((ev i ^ ((p - 1) / 2) : ℝ) : ℂ) * ((ev i ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
              ⟪U (u i), V (u i)⟫_ℂ := by ring
        _ = ((ev i ^ (p / 2) : ℝ) : ℂ) * ⟪U (u i), V (u i)⟫_ℂ := by rw [hpow]
    have hev_ne : ((ev i ^ (p / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (hev i) _).ne'
    have hUV_inner : ⟪U (u i), V (u i)⟫_ℂ = 1 := by
      have heq := congrArg (fun x ↦ ⟪u i, x (u i)⟫_ℂ) hA_eq
      rw [h1, h2] at heq
      exact mul_left_cancel₀ hev_ne (by simpa using heq.symm)
    have hnorm_U : ‖U (u i)‖ = 1 := by
      have hu_eq : u i = ((ev i)⁻¹ : ℂ) • P (u i) := by
        calc u i = (1 : ℂ) • u i := (one_smul ℂ (u i)).symm
          _ = (((ev i)⁻¹ * ev i : ℝ) : ℂ) • u i := by
              rw [inv_mul_cancel₀ (hev i).ne', Complex.ofReal_one]
          _ = ((ev i)⁻¹ : ℂ) • (algebraMap ℝ ℂ (ev i) • u i) := by
              rw [Complex.ofReal_mul, Complex.ofReal_inv, smul_smul]; rfl
          _ = ((ev i)⁻¹ : ℂ) • P (u i) := by rw [hPu i]
      have hUX : U (P (u i)) = X.toContinuousLinearMap (u i) := by
        rw [← ContinuousLinearMap.comp_apply,
          X.toContinuousLinearMap.polarFactor_comp_modulus]
      have hXnorm : ‖X.toContinuousLinearMap (u i)‖ = ev i := by
        rw [← X.toContinuousLinearMap.norm_modulus_apply]
        change ‖P (u i)‖ = ev i
        simp [hPu i, norm_smul, (hev i).le, hu.1 i]
      calc ‖U (u i)‖
          = ‖U (((ev i)⁻¹ : ℂ) • P (u i))‖ := by nth_rw 1 [hu_eq]
        _ = ‖((ev i)⁻¹ : ℂ) • X.toContinuousLinearMap (u i)‖ := by rw [map_smul, hUX]
        _ = (ev i)⁻¹ * ev i := by
            rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hev i).le,
              hXnorm]
        _ = 1 := inv_mul_cancel₀ (hev i).ne'
    have hnorm_V : ‖V (u i)‖ = 1 := by
      have hPu_i : P (u i) = algebraMap ℝ ℂ (ev i) • u i := hPu i
      have hu_eq : u i = ((ev i)⁻¹ : ℂ) • P (u i) := by
        calc u i = (1 : ℂ) • u i := (one_smul ℂ (u i)).symm
          _ = (((ev i)⁻¹ * ev i : ℝ) : ℂ) • u i := by
              rw [inv_mul_cancel₀ (hev i).ne', Complex.ofReal_one]
          _ = ((ev i)⁻¹ : ℂ) • (algebraMap ℝ ℂ (ev i) • u i) := by
              rw [Complex.ofReal_mul, Complex.ofReal_inv, smul_smul]; rfl
          _ = ((ev i)⁻¹ : ℂ) • P (u i) := by rw [hPu_i]
      have hVY : V (P (u i)) = Y.toContinuousLinearMap (u i) := by
        rw [← ContinuousLinearMap.comp_apply, hmod_eq,
          Y.toContinuousLinearMap.polarFactor_comp_modulus]
      have hYnorm : ‖Y.toContinuousLinearMap (u i)‖ = ev i := by
        rw [← Y.toContinuousLinearMap.norm_modulus_apply, ← hmod_eq]
        simp [hPu_i, norm_smul, (hev i).le, hu.1 i]
      calc ‖V (u i)‖
          = ‖V (((ev i)⁻¹ : ℂ) • P (u i))‖ := by nth_rw 1 [hu_eq]
        _ = ‖((ev i)⁻¹ : ℂ) • Y.toContinuousLinearMap (u i)‖ := by rw [map_smul, hVY]
        _ = (ev i)⁻¹ * ev i := by
            rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hev i).le,
              hYnorm]
        _ = 1 := inv_mul_cancel₀ (hev i).ne'
    have hdiff_sq : ‖U (u i) - V (u i)‖ ^ 2 = 0 := by
      rw [@norm_sub_sq ℂ H _ _ _ (U (u i)) (V (u i)), hnorm_U, hnorm_V, hUV_inner]
      norm_num
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
  ext1
  have h1 : HasSum (fun i ↦ U ∘L ((ev i : ℂ) • rankOne ℂ (u i) (u i))) (U ∘L P) :=
    hsumP.mapL (ContinuousLinearMap.compL ℂ H H H U)
  have h2 : HasSum (fun i ↦ V ∘L ((ev i : ℂ) • rankOne ℂ (u i) (u i))) (V ∘L P) :=
    hsumP.mapL (ContinuousLinearMap.compL ℂ H H H V)
  have hUP : U ∘L P = X.toContinuousLinearMap :=
    X.toContinuousLinearMap.polarFactor_comp_modulus
  have hVP : V ∘L P = Y.toContinuousLinearMap := by
    rw [hmod_eq]
    exact Y.toContinuousLinearMap.polarFactor_comp_modulus
  rw [hUP] at h1
  rw [hVP] at h2
  exact h1.unique (h2.congr_fun fun i ↦ by
    ext x
    simp [ContinuousLinearMap.comp_apply, rankOne_apply, hUu_eq_Vu i])

/-- **`[BCMWZ]` Theorem 4.3 — Characterization of `p`-norm parallelism in `B_p(H)`:**
for `1 < p` and `X, Y ∈ SchattenEnd ℂ H p hp`, `X ∥_N Y ↔ ‖[Y, X]_p‖ = ‖Y‖_p ‖X‖_p`. -/
theorem normParallel_iff_norm_semiInner_eq {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp) :
    (X ∥_N Y) ↔ ‖semiInner Y X‖ = ‖Y‖ * ‖X‖ := by
  constructor
  · rintro ⟨c, hc, hxy⟩
    rcases eq_or_ne X 0 with rfl | hX
    · simp
    have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX
    have hgateaux := tendsto_gateaux_schatten hp1 X (c • Y) hX
    have hconst : Tendsto (fun t : ℝ ↦ (‖X + (t : ℂ) • (c • Y)‖ - ‖X‖) / t) (𝓝[>] (0 : ℝ))
        (𝓝 ‖Y‖) := by
      refine tendsto_nhds_of_eventually_eq (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
      have hsc := normParallel_smul_nonneg_of_eq hc hxy zero_le_one ht.le
      rw [Complex.ofReal_one, one_smul] at hsc
      rw [smul_smul, mul_comm c (t : ℂ), ← smul_smul] at hsc
      simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le] at hsc
      rw [hsc, add_sub_cancel_left, mul_div_cancel_left₀ _ ht.ne']
    have hlim : (semiInner (c • Y) X).re / ‖X‖ = ‖Y‖ :=
      tendsto_nhds_unique hgateaux hconst
    have hre_eq : (c * semiInner Y X).re = ‖Y‖ * ‖X‖ := by
      rw [← semiInner_smul_left, ← hlim, div_mul_cancel₀ _ hX_pos.ne']
    have hle1 : ‖Y‖ * ‖X‖ ≤ ‖semiInner Y X‖ := by
      calc ‖Y‖ * ‖X‖
          = (c * semiInner Y X).re := hre_eq.symm
        _ ≤ ‖c * semiInner Y X‖ := Complex.re_le_norm _
        _ = ‖semiInner Y X‖ := by rw [norm_mul, hc, one_mul]
    exact le_antisymm (norm_semiInner_le Y X) hle1
  · intro h
    rcases eq_or_ne X 0 with rfl | hX
    · exact ⟨1, norm_one, by simp⟩
    rcases eq_or_ne Y 0 with rfl | hY
    · exact ⟨1, norm_one, by simp⟩
    have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX
    have hY_pos : 0 < ‖Y‖ := norm_pos_iff.mpr hY
    have hsemi_pos : 0 < ‖semiInner Y X‖ := by rw [h]; exact mul_pos hY_pos hX_pos
    let u : ℂ := star (semiInner Y X) / (‖semiInner Y X‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hsemi_pos.le,
        div_self hsemi_pos.ne']
    let X₁ : SchattenEnd ℂ H p hp := ((‖X‖⁻¹ : ℝ) : ℂ) • X
    let Y₁ : SchattenEnd ℂ H p hp := ((‖Y‖⁻¹ : ℝ) : ℂ) • (u • Y)
    have hX₁_norm : ‖X₁‖ = 1 := by
      simp [X₁, norm_smul, inv_mul_cancel₀ hX_pos.ne']
    have hY₁_norm : ‖Y₁‖ = 1 := by
      simp [Y₁, norm_smul, hu_norm, inv_mul_cancel₀ hY_pos.ne']
    have hsemi_one : semiInner Y₁ X₁ = 1 := by
      rw [semiInner_smul_left, semiInner_smul_left, semiInner_smul_right hp1, Complex.star_def,
        Complex.conj_ofReal]
      have hu_mul : u * semiInner Y X = (‖semiInner Y X‖ : ℂ) := by
        dsimp only [u]
        rw [div_mul_eq_mul_div, Complex.star_def, mul_comm, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hsemi_pos.ne')]
      have hX_neC : (‖X‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
      have hY_neC : (‖Y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY_pos.ne'
      calc ((‖Y‖⁻¹ : ℝ) : ℂ) * (u * (((‖X‖⁻¹ : ℝ) : ℂ) * semiInner Y X))
          = ((‖Y‖⁻¹ : ℝ) : ℂ) * (((‖X‖⁻¹ : ℝ) : ℂ) * (u * semiInner Y X)) := by ring
        _ = ((‖Y‖⁻¹ : ℝ) : ℂ) * (((‖X‖⁻¹ : ℝ) : ℂ) * ((‖Y‖ * ‖X‖ : ℝ) : ℂ)) := by
            rw [hu_mul, h]
        _ = 1 := by
            rw [Complex.ofReal_inv, Complex.ofReal_inv, Complex.ofReal_mul]
            field_simp [hX_neC, hY_neC]
    have hXY₁ : X₁ = Y₁ := eq_of_unit_semiInner_eq_one hp1 X₁ Y₁ hX₁_norm hY₁_norm hsemi_one
    have huY_eq : u • Y = ((‖Y‖ * ‖X‖⁻¹ : ℝ) : ℂ) • X := by
      have h1 := congrArg (((‖Y‖ : ℝ) : ℂ) • ·) hXY₁.symm
      dsimp only [Y₁, X₁] at h1
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hY_pos.ne', Complex.ofReal_one,
        one_smul, smul_smul, ← Complex.ofReal_mul] at h1
      exact h1
    refine ⟨u, hu_norm, ?_⟩
    have hsum_eq : X + u • Y = ((1 + ‖Y‖ * ‖X‖⁻¹ : ℝ) : ℂ) • X := by
      rw [huY_eq, Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
    have hpos_coeff : 0 ≤ 1 + ‖Y‖ * ‖X‖⁻¹ := by positivity
    simp only [hsum_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos_coeff]
    field_simp [hX_pos.ne']

/-- **Bottazzi--Conde Eq. (2.4) (`[BCMWZ]` Theorem 4.3, trace form):** for `1 < p` and
`X, Y ∈ SchattenEnd ℂ H p hp` with polar decomposition `U ∘L |X| = X`,
`X ∥_N Y ↔ ‖X‖_p * ‖tr(|X|^{p-1} U† Y)‖ = ‖Y‖_p * tr(|X|^p)`. -/
theorem normParallel_iff_norm_operatorTrace_eq {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp) {U : H →L[ℂ] H}
    (hXU : U ∘L X.toContinuousLinearMap.modulus = X.toContinuousLinearMap) :
    (X ∥_N Y) ↔
      ‖X‖ * ‖((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L
        U† ∘L Y.toContinuousLinearMap).operatorTrace‖ =
      ‖Y‖ * ((X.toContinuousLinearMap.modulus ^ p).operatorTrace).re := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  rcases eq_or_ne X 0 with rfl | hX
  · rw [normParallel_iff_norm_semiInner_eq hp1]
    have hrpow0 : ((0 : H →L[ℂ] H) ^ p) = 0 := CFC.zero_rpow hp0.ne'
    simp [hrpow0]
  have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX
  rw [normParallel_iff_norm_semiInner_eq hp1, semiInner_eq_of_isPartialIsometry hp1 Y X hXU,
    operatorTrace_rpow_modulus_self X, Complex.ofReal_re, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hX_pos.le _)]
  set T : ℝ := ‖((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L
    U† ∘L Y.toContinuousLinearMap).operatorTrace‖
  constructor
  · intro h
    calc ‖X‖ * T
        = ‖X‖ ^ (p - 1) * (‖X‖ ^ (2 - p) * T) := by
          rw [← mul_assoc, ← Real.rpow_add hX_pos,
            show (p - 1) + (2 - p) = (1 : ℝ) by ring, Real.rpow_one]
      _ = ‖X‖ ^ (p - 1) * (‖Y‖ * ‖X‖) := by rw [h]
      _ = ‖Y‖ * (‖X‖ ^ (p - 1) * ‖X‖ ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = ‖Y‖ * ‖X‖ ^ p := by
          rw [← Real.rpow_add hX_pos, show (p - 1) + 1 = p by ring]
  · intro h
    have hpow : ‖X‖ ^ (2 - p) * T = ‖X‖ ^ (1 - p) * (‖X‖ * T) := by
      calc ‖X‖ ^ (2 - p) * T
          = (‖X‖ ^ (1 - p) * ‖X‖ ^ (1 : ℝ)) * T := by
              rw [← Real.rpow_add hX_pos, show (1 - p) + 1 = 2 - p by ring]
        _ = ‖X‖ ^ (1 - p) * (‖X‖ * T) := by rw [Real.rpow_one, mul_assoc]
    rw [hpow, h]
    calc ‖X‖ ^ (1 - p) * (‖Y‖ * ‖X‖ ^ p)
        = ‖Y‖ * (‖X‖ ^ (1 - p) * ‖X‖ ^ p) := by ring
      _ = ‖Y‖ * ‖X‖ := by
          rw [← Real.rpow_add hX_pos, show (1 - p) + p = (1 : ℝ) by ring, Real.rpow_one]

end OrthogonalityAndParallelism

end TauCeti.SchattenEnd
