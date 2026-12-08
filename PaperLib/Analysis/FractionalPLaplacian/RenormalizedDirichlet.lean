module

public import PaperLib.Analysis.FractionalPLaplacian.SmoothDensity
public import PaperLib.Analysis.FractionalPLaplacian.WeakDirichlet
public import PaperLib.Analysis.FractionalPLaplacian.WeakOperator

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Renormalized Dirichlet Solutions for the Fractional `p`-Laplacian with `L¹` Data

Renormalized Dirichlet solutions for `(-Δ)_p^s u = f` in `Ω` (`1 < p < ∞`, `0 < s < 1`, `f ∈ L¹(Ω)`)
on finite-dimensional real inner product spaces `E` equipped with Lebesgue `volume`, proved under
standard Lean axioms. This module introduces the renormalized solution predicate, establishes basic
measurability and exterior-vanishing properties, and proves the bounded `W_0^{s,p}(Ω)` test-function
extension.

## Main declarations

* `MeasureTheory.IsRenormalizedFracPLaplaceSol` (`_def`, `_iff`, `.memWspZero_symmTrunc`,
  `.integrableOn_levelJumpRegion`, `.tendsto_levelJumpRegion`,
  `.tendsto_gagliardoSeminorm_symmTrunc_diff`, `.aemeasurable`, `.ae_eq_zero_compl`):
  renormalized solution predicate and basic properties.
* `MeasureTheory.memWspZero_comp_symmTrunc`: `W_0^{s,p}(Ω)` closure under Lipschitz compositions
  factoring through symmetric truncations.
* `MeasureTheory.abs_fracPLaplaceIntegrand_le_of_abs_le`,
  `MeasureTheory.aestronglyMeasurable_fracPLaplaceIntegrand`,
  `MeasureTheory.measurableSet_levelJumpRegion`: measurability and bounded-test-function kernel
  bounds used across renormalized theory.
* `MeasureTheory.IsRenormalizedFracPLaplaceSol.integral_eq_mul_of_memWspZero`: test-function
  extension to bounded `S(u) φ ∈ W_0^{s,p}(Ω)` on bounded smooth domains.
-/

public section

noncomputable section

namespace MeasureTheory

open Bornology Filter Function Metric Module PaperLib Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Renormalized Solutions and Basic Properties -/

section RenormalizedDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Renormalized solution predicate for `(-Δ)_p^s u = f` in `Ω` with homogeneous exterior data
`u = 0` on `Ωᶜ`: all symmetric truncations `T_k(u)` (`k > 0`) belong to `W_0^{s,p}(Ω)`, the
`(p - 1)`-power level-jump tail and unit-height truncation-shell Gagliardo seminorm vanish as
`h → ∞`, and testing against `S(u) φ` holds for all `φ ∈ C_c^∞(Ω)` and compactly supported
Lipschitz `S : ℝ → ℝ`. -/
def IsRenormalizedFracPLaplaceSol (p s : ℝ) (Ω : Set E) (f u : E → ℝ) : Prop :=
  (∀ k : ℝ, 0 < k → MemWspZero p s Ω (fun x ↦ PDE.symmTrunc k (u x))) ∧
    (∀ h : ℝ, 0 ≤ h → IntegrableOn (fun z : E × E ↦ |u z.1 - u z.2| ^ (p - 1) /
        ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + p * s))
      {z ∈ nonlocalComplement Ω | (u z.1, u z.2) ∈ levelJumpRegion h} (volume.prod volume)) ∧
    Tendsto (fun h : ℝ ↦ ∫ z in {z ∈ nonlocalComplement Ω |
        (u z.1, u z.2) ∈ levelJumpRegion h}, |u z.1 - u z.2| ^ (p - 1) /
          ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂(volume.prod volume))
      atTop (𝓝 0) ∧
    Tendsto (fun h : ℝ ↦ gagliardoSeminorm p s Set.univ
      (fun x ↦ PDE.symmTrunc (h + 1) (u x) - PDE.symmTrunc h (u x))) atTop (𝓝 0) ∧
    (∀ (φ : E → ℝ) (S : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      HasCompactSupport S → (∃ L : ℝ≥0, LipschitzWith L S) →
      IntegrableOn (fracPLaplaceIntegrand p s u (fun x ↦ S (u x) * φ x))
        (nonlocalComplement Ω) (volume.prod volume) ∧
      IntegrableOn (fun x ↦ f x * (S (u x) * φ x)) Ω volume ∧
      ∫ z in nonlocalComplement Ω,
          fracPLaplaceIntegrand p s u (fun x ↦ S (u x) * φ x) z ∂(volume.prod volume) =
        ∫ x in Ω, f x * (S (u x) * φ x) ∂volume)

/-- Definitional unfolding of `MeasureTheory.IsRenormalizedFracPLaplaceSol`. -/
theorem isRenormalizedFracPLaplaceSol_def (p s : ℝ) (Ω : Set E) (f u : E → ℝ) :
    IsRenormalizedFracPLaplaceSol p s Ω f u ↔
      (∀ k : ℝ, 0 < k → MemWspZero p s Ω (fun x ↦ PDE.symmTrunc k (u x))) ∧
        (∀ h : ℝ, 0 ≤ h → IntegrableOn (fun z : E × E ↦ |u z.1 - u z.2| ^ (p - 1) /
            ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + p * s))
          {z ∈ nonlocalComplement Ω | (u z.1, u z.2) ∈ levelJumpRegion h}
          (volume.prod volume)) ∧
        Tendsto (fun h : ℝ ↦ ∫ z in {z ∈ nonlocalComplement Ω |
            (u z.1, u z.2) ∈ levelJumpRegion h}, |u z.1 - u z.2| ^ (p - 1) /
              ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂(volume.prod volume))
          atTop (𝓝 0) ∧
        Tendsto (fun h : ℝ ↦ gagliardoSeminorm p s Set.univ
          (fun x ↦ PDE.symmTrunc (h + 1) (u x) - PDE.symmTrunc h (u x))) atTop (𝓝 0) ∧
        (∀ (φ : E → ℝ) (S : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ω → HasCompactSupport S → (∃ L : ℝ≥0, LipschitzWith L S) →
          IntegrableOn (fracPLaplaceIntegrand p s u (fun x ↦ S (u x) * φ x))
            (nonlocalComplement Ω) (volume.prod volume) ∧
          IntegrableOn (fun x ↦ f x * (S (u x) * φ x)) Ω volume ∧
          ∫ z in nonlocalComplement Ω,
              fracPLaplaceIntegrand p s u (fun x ↦ S (u x) * φ x) z ∂(volume.prod volume) =
            ∫ x in Ω, f x * (S (u x) * φ x) ∂volume) := Iff.rfl

/-- Simp/grind characterization of `MeasureTheory.IsRenormalizedFracPLaplaceSol`. -/
@[simp, grind =]
theorem isRenormalizedFracPLaplaceSol_iff {p s : ℝ} {Ω : Set E} {f u : E → ℝ} :
    IsRenormalizedFracPLaplaceSol p s Ω f u ↔
      (∀ k : ℝ, 0 < k → MemWspZero p s Ω (fun x ↦ PDE.symmTrunc k (u x))) ∧
        (∀ h : ℝ, 0 ≤ h → IntegrableOn (fun z : E × E ↦ |u z.1 - u z.2| ^ (p - 1) /
            ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + p * s))
          {z ∈ nonlocalComplement Ω | (u z.1, u z.2) ∈ levelJumpRegion h}
          (volume.prod volume)) ∧
        Tendsto (fun h : ℝ ↦ ∫ z in {z ∈ nonlocalComplement Ω |
            (u z.1, u z.2) ∈ levelJumpRegion h}, |u z.1 - u z.2| ^ (p - 1) /
              ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂(volume.prod volume))
          atTop (𝓝 0) ∧
        Tendsto (fun h : ℝ ↦ gagliardoSeminorm p s Set.univ
          (fun x ↦ PDE.symmTrunc (h + 1) (u x) - PDE.symmTrunc h (u x))) atTop (𝓝 0) ∧
        (∀ (φ : E → ℝ) (S : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ω → HasCompactSupport S → (∃ L : ℝ≥0, LipschitzWith L S) →
          IntegrableOn (fracPLaplaceIntegrand p s u (fun x ↦ S (u x) * φ x))
            (nonlocalComplement Ω) (volume.prod volume) ∧
          IntegrableOn (fun x ↦ f x * (S (u x) * φ x)) Ω volume ∧
          ∫ z in nonlocalComplement Ω,
              fracPLaplaceIntegrand p s u (fun x ↦ S (u x) * φ x) z ∂(volume.prod volume) =
            ∫ x in Ω, f x * (S (u x) * φ x) ∂volume) := Iff.rfl

/-- Extraction of `MemWspZero p s Ω (fun x ↦ PDE.symmTrunc k (u x))` for `k > 0`. -/
theorem IsRenormalizedFracPLaplaceSol.memWspZero_symmTrunc {p s : ℝ} {Ω : Set E} {f u : E → ℝ}
    (hu : IsRenormalizedFracPLaplaceSol p s Ω f u) {k : ℝ} (hk : 0 < k) :
    MemWspZero p s Ω (fun x ↦ PDE.symmTrunc k (u x)) := hu.1 k hk

/-- Extraction of level-jump tail integrability from `IsRenormalizedFracPLaplaceSol` (`0 ≤ h`). -/
theorem IsRenormalizedFracPLaplaceSol.integrableOn_levelJumpRegion {p s : ℝ} {Ω : Set E}
    {f u : E → ℝ} (hu : IsRenormalizedFracPLaplaceSol p s Ω f u) {h : ℝ} (hh : 0 ≤ h) :
    IntegrableOn (fun z : E × E ↦ |u z.1 - u z.2| ^ (p - 1) /
        ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + p * s))
      {z ∈ nonlocalComplement Ω | (u z.1, u z.2) ∈ levelJumpRegion h} (volume.prod volume) :=
  hu.2.1 h hh

/-- Extraction of the level-jump tail limit as `h → ∞` from `IsRenormalizedFracPLaplaceSol`. -/
theorem IsRenormalizedFracPLaplaceSol.tendsto_levelJumpRegion {p s : ℝ} {Ω : Set E} {f u : E → ℝ}
    (hu : IsRenormalizedFracPLaplaceSol p s Ω f u) :
    Tendsto (fun h : ℝ ↦ ∫ z in {z ∈ nonlocalComplement Ω | (u z.1, u z.2) ∈ levelJumpRegion h},
      |u z.1 - u z.2| ^ (p - 1) / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + p * s)
      ∂(volume.prod volume)) atTop (𝓝 0) := hu.2.2.1

/-- Extraction of the unit-height truncation-shell seminorm decay as `h → ∞`. -/
theorem IsRenormalizedFracPLaplaceSol.tendsto_gagliardoSeminorm_symmTrunc_diff {p s : ℝ}
    {Ω : Set E} {f u : E → ℝ} (hu : IsRenormalizedFracPLaplaceSol p s Ω f u) :
    Tendsto (fun h : ℝ ↦ gagliardoSeminorm p s Set.univ
      (fun x ↦ PDE.symmTrunc (h + 1) (u x) - PDE.symmTrunc h (u x))) atTop (𝓝 0) :=
  hu.2.2.2.1

/-- Every renormalized solution `u : E → ℝ` is `volume`-a.e. measurable. -/
theorem IsRenormalizedFracPLaplaceSol.aemeasurable {p s : ℝ} {Ω : Set E} {f u : E → ℝ}
    (hu : IsRenormalizedFracPLaplaceSol p s Ω f u) : AEMeasurable u volume := by
  refine aemeasurable_of_tendsto_metrizable_ae (atTop : Filter ℕ)
    (fun n : ℕ ↦ memWspZero_aemeasurable (hu.memWspZero_symmTrunc (k := (n : ℝ) + 1)
      (by positivity))) (Filter.Eventually.of_forall fun x ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_ge |u x|
  exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ PDE.symmTrunc_eq_self
    (hN.trans (by exact_mod_cast Nat.le_trans hn (Nat.le_succ n)))

/-- Every renormalized solution `u : E → ℝ` vanishes `volume.restrict Ωᶜ`-almost everywhere. -/
theorem IsRenormalizedFracPLaplaceSol.ae_eq_zero_compl {p s : ℝ} {Ω : Set E} {f u : E → ℝ}
    (hu : IsRenormalizedFracPLaplaceSol p s Ω f u) : ∀ᵐ x ∂volume.restrict Ωᶜ, u x = 0 := by
  have hall := ae_all_iff.mpr fun n : ℕ ↦
    (hu.memWspZero_symmTrunc (k := (n : ℝ) + 1) (by positivity)).ae_eq_zero_compl
  filter_upwards [hall] with x hx
  obtain ⟨N, hN⟩ := exists_nat_ge |u x|
  have htr := PDE.symmTrunc_eq_self (k := (N : ℝ) + 1)
    (hN.trans (le_add_of_nonneg_right zero_le_one))
  rw [← htr]
  exact hx N

end RenormalizedDef

/-! ### 2. Test-Function Extension for Renormalized Solutions -/

section TestExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma min_eq_neg_max_neg (k x : ℝ) : min k x = -max (-x) (-k) := by
  rcases le_total k x with h | h <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, neg_le_neg, h, neg_neg]

private def cutoffHat (M t : ℝ) : ℝ := max 0 (min 1 (M + 1 - |t|))

private lemma cutoffHat_nonneg (M t : ℝ) : 0 ≤ cutoffHat M t := le_max_left _ _

private lemma cutoffHat_le_one (M t : ℝ) : cutoffHat M t ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma abs_cutoffHat_le_one (M t : ℝ) : |cutoffHat M t| ≤ 1 :=
  abs_le.mpr ⟨by linarith [cutoffHat_nonneg M t], cutoffHat_le_one M t⟩

private lemma cutoffHat_eq_one_of_abs_le {M t : ℝ} (ht : |t| ≤ M) : cutoffHat M t = 1 := by
  dsimp only [cutoffHat]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma cutoffHat_eq_zero_of_le_abs {M t : ℝ} (ht : M + 1 ≤ |t|) : cutoffHat M t = 0 := by
  dsimp only [cutoffHat]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma abs_symmTrunc_eq_of_le_abs {k t : ℝ} (hk : 0 ≤ k) (ht : k ≤ |t|) :
    |PDE.symmTrunc k t| = k := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h] at ht; rw [PDE.symmTrunc_of_le hk ht, abs_of_nonneg hk]
  · rw [abs_of_neg h] at ht
    rw [PDE.symmTrunc_of_le_neg hk (by linarith), abs_of_nonpos (neg_nonpos.mpr hk), neg_neg]

private lemma hasCompactSupport_cutoffHat {M : ℝ} : HasCompactSupport (cutoffHat M) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(M + 1)) (b := M + 1))
    fun x ht ↦ by_contra fun hn ↦ ht <| cutoffHat_eq_zero_of_le_abs <| by
      rw [mem_Icc, not_and_or, not_le, not_le] at hn
      rcases hn with h | h <;> linarith [neg_le_abs x, le_abs_self x]

private lemma lipschitzWith_cutoffHat (M : ℝ) : LipschitzWith 1 (cutoffHat M) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, cutoffHat]
    rw [max_comm 0, max_comm 0 (min 1 _)]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [min_eq_neg_max_neg, min_eq_neg_max_neg, neg_sub_neg, abs_sub_comm]
    exact (abs_max_sub_max_le_abs _ _ _).trans ((show |-(M + 1 - |a|) - -(M + 1 - |b|)| =
      |(|a| - |b|)| by ring_nf).le.trans (abs_abs_sub_abs_le a b))

private lemma cutoffHat_comp_symmTrunc {M : ℝ} (hM : 0 ≤ M) (t : ℝ) :
    cutoffHat M (PDE.symmTrunc (M + 2) t) = cutoffHat M t := by
  by_cases ht : |t| ≤ M + 2
  · rw [PDE.symmTrunc_eq_self ht]
  · rw [cutoffHat_eq_zero_of_le_abs (by
        rw [abs_symmTrunc_eq_of_le_abs (by linarith) (not_le.mp ht).le]; linarith),
      cutoffHat_eq_zero_of_le_abs (by linarith [not_le.mp ht])]

private lemma gagliardoSeminorm_le_wspNorm_univ {p s : ℝ} (hp : 0 < p) {u : E → ℝ}
    (hu : MemWsp p s Set.univ u) : gagliardoSeminorm p s Set.univ u ≤ wspNorm p s Set.univ u := by
  have hlp := hu.memLp; rw [Measure.restrict_univ] at hlp
  refine gagliardoSeminorm_le_wspNorm hp s Set.univ (fun ht ↦ ?_) hu.gagliardoEnergy_ne_top
  have hv := hlp.eLpNorm_lt_top; rw [Measure.restrict_univ] at ht
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hlp.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, ht,
    ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at hv
  exact lt_irrefl ⊤ hv

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma abs_fracPDiffQuot_comp_le_symmTrunc {p s k : ℝ} {L : ℝ≥0} {S : ℝ → ℝ}
    (hS_lip : LipschitzWith L S) (hS_trunc : ∀ t, S t = S (PDE.symmTrunc k t))
    (u : E → ℝ) (z : E × E) :
    |fracPDiffQuot p s (fun x ↦ S (u x)) z| ≤
      (L : ℝ) * |fracPDiffQuot p s (fun x ↦ PDE.symmTrunc k (u x)) z| := by
  simp only [fracPDiffQuot_def, abs_div]; rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _); rw [hS_trunc (u z.1), hS_trunc (u z.2)]
  simpa [Real.dist_eq] using hS_lip.dist_le_mul (PDE.symmTrunc k (u z.1)) (PDE.symmTrunc k (u z.2))

private lemma memWspZero_comp_mul_of_symmTrunc {p s k B_S B_v : ℝ} {L : ℝ≥0} (hp : 1 ≤ p)
    (hBS : 0 ≤ B_S) (hBv : 0 ≤ B_v) {Ω : Set E} {u v : E → ℝ} (hu_m : AEMeasurable u volume)
    (huT : MemWspZero p s Ω (fun x ↦ PDE.symmTrunc k (u x))) {S : ℝ → ℝ}
    (hS_lip : LipschitzWith L S) (hS_bd : ∀ t, |S t| ≤ B_S)
    (hS_trunc : ∀ t, S t = S (PDE.symmTrunc k t)) (hv : MemWspZero p s Ω v)
    (hvB : ∀ᵐ x ∂volume, |v x| ≤ B_v) :
    MemWspZero p s Ω (fun x ↦ S (u x) * v x) ∧
      Integrable (fun z : E × E ↦ |fracPDiffQuot p s (fun x ↦ S (u x)) z * v z.2| ^ p)
        (volume.prod volume) ∧
      gagliardoSeminorm p s Set.univ (fun x ↦ S (u x) * v x) ≤
        B_S * gagliardoSeminorm p s Set.univ v +
          (∫ z : E × E, |fracPDiffQuot p s (fun x ↦ S (u x)) z * v z.2| ^ p
            ∂(volume.prod volume)) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set q := ENNReal.ofReal p; set μ₂ : Measure (E × E) := volume.prod volume
  let χ : E → ℝ := fun x ↦ S (u x); let uT : E → ℝ := fun x ↦ PDE.symmTrunc k (u x)
  have hχ_m : AEMeasurable χ volume := hS_lip.continuous.measurable.comp_aemeasurable hu_m
  have hv_m := memWspZero_aemeasurable hv; have huT_m := memWspZero_aemeasurable huT
  have hDuT := (memLp_fracPDiffQuot_iff hp0 s huT_m).mpr huT.memWsp_univ.gagliardoEnergy_ne_top
  have hDv := (memLp_fracPDiffQuot_iff hp0 s hv_m).mpr hv.memWsp_univ.gagliardoEnergy_ne_top
  let T₁ : E × E → ℝ := fun z ↦ χ z.1 * fracPDiffQuot p s v z
  let T₂ : E × E → ℝ := fun z ↦ fracPDiffQuot p s χ z * v z.2
  have hT₁_bd : ∀ z, ‖T₁ z‖ ≤ ‖(B_S • fracPDiffQuot p s v) z‖ := fun z ↦ by
    simp only [T₁, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hBS]
    exact mul_le_mul_of_nonneg_right (hS_bd _) (abs_nonneg _)
  have hT₁_lp : MemLp T₁ q μ₂ := (hDv.const_smul B_S).mono ((hχ_m.comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_fst).aestronglyMeasurable.mul hDv.aestronglyMeasurable)
    (Filter.Eventually.of_forall hT₁_bd)
  have hT₂_lp : MemLp T₂ q μ₂ := (hDuT.const_smul ((L : ℝ) * B_v)).mono
    ((aemeasurable_fracPDiffQuot p s hχ_m).aestronglyMeasurable.mul
      (hv_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).aestronglyMeasurable)
    ((Measure.quasiMeasurePreserving_snd.ae hvB).mono fun z hz ↦ by
      simp only [T₂, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg L.coe_nonneg hBv)]
      exact (mul_le_mul (abs_fracPDiffQuot_comp_le_symmTrunc hS_lip hS_trunc u z) hz
        (abs_nonneg _) (by positivity)).trans_eq (by ring))
  have hsplit : fracPDiffQuot p s (fun x ↦ χ x * v x) = T₁ + T₂ :=
    funext fun z ↦ by simp only [fracPDiffQuot_def, Pi.add_apply, T₁, T₂]; ring
  have hw_m : AEMeasurable (fun x ↦ χ x * v x) volume := hχ_m.mul hv_m
  have hq_real : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  refine ⟨(memWspZero_iff p s Ω _).mpr ⟨(memWsp_iff p s Set.univ _).mpr ⟨by
      have hvlp := hv.memWsp_univ.memLp; rw [Measure.restrict_univ] at hvlp ⊢
      exact (hvlp.const_smul B_S).mono hw_m.aestronglyMeasurable (Filter.Eventually.of_forall
        fun x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hBS]
          exact mul_le_mul_of_nonneg_right (hS_bd _) (abs_nonneg _)),
    (memLp_fracPDiffQuot_iff hp0 s hw_m).mp (by rw [hsplit]; exact hT₁_lp.add hT₂_lp)⟩,
    hv.ae_eq_zero_compl.mono fun _ hx ↦ by simp [hx]⟩, by
    simpa only [Real.norm_eq_abs, hq_real] using
      hT₂_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top, ?_⟩
  rw [← eLpNorm_fracPDiffQuot_toReal hp0 s hw_m, hsplit]
  have htri := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hT₁_lp.eLpNorm_lt_top.ne,
    hT₂_lp.eLpNorm_lt_top.ne⟩) (eLpNorm_add_le (p := q) (f := T₁) (g := T₂) (μ := μ₂)
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp))
  rw [ENNReal.toReal_add hT₁_lp.eLpNorm_lt_top.ne hT₂_lp.eLpNorm_lt_top.ne] at htri
  refine htri.trans (add_le_add ?_ ?_)
  · have h1 := ENNReal.toReal_mono (hDv.const_smul B_S).eLpNorm_lt_top.ne
      (eLpNorm_mono_ae hT₁_lp.aestronglyMeasurable (Filter.Eventually.of_forall hT₁_bd))
    rwa [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hBS, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hBS, eLpNorm_fracPDiffQuot_toReal hp0 s hv_m] at h1
  · have hint := Lp.integral_norm_rpow_eq_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top (hT₂_lp.toLp T₂)
    rw [hq_real, integral_congr_ae (show (fun z ↦ ‖(hT₂_lp.toLp T₂) z‖ ^ p) =ᵐ[μ₂]
        fun z ↦ |fracPDiffQuot p s (fun x ↦ S (u x)) z * v z.2| ^ p from
      hT₂_lp.coeFn_toLp.mono fun z hz ↦ by dsimp only [T₂, χ] at hz ⊢; rw [hz]; rfl),
      Lp.norm_toLp] at hint
    rw [hint, ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one]

private lemma memWspZero_cutoffHat_mul_sub_and_tendsto {p s M B : ℝ} (hp : 1 ≤ p)
    (hM : 0 ≤ M) (hB : 0 ≤ B) {Ω : Set E} {u v : E → ℝ} (hu_m : AEMeasurable u volume)
    (hu_T : MemWspZero p s Ω (fun x ↦ PDE.symmTrunc (M + 2) (u x))) (hv : MemWspZero p s Ω v)
    (hvB : ∀ᵐ x ∂volume, |v x| ≤ B) {ψSeq : ℕ → E → ℝ}
    (hψ_wsp : ∀ j, MemWspZero p s Ω (ψSeq j)) (hψB : ∀ j x, |ψSeq j x| ≤ B)
    (hψ_tend : Tendsto (fun j ↦ wspNorm p s Set.univ (fun x ↦ ψSeq j x - v x)) atTop (𝓝 0))
    (hψ_ae : ∀ᵐ x ∂volume, Tendsto (fun j ↦ ψSeq j x) atTop (𝓝 (v x))) :
    (∀ j, MemWspZero p s Ω (fun x ↦ cutoffHat M (u x) * (ψSeq j x - v x))) ∧
      Tendsto (fun j ↦ gagliardoSeminorm p s Set.univ
        (fun x ↦ cutoffHat M (u x) * (ψSeq j x - v x))) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp; set μ₂ : Measure (E × E) := volume.prod volume
  let χ : E → ℝ := fun x ↦ cutoffHat M (u x); let g : ℕ → E → ℝ := fun j x ↦ ψSeq j x - v x
  have hg_bd : ∀ j, ∀ᵐ x ∂volume, |g j x| ≤ 2 * B :=
    fun j ↦ hvB.mono fun x hx ↦ (abs_sub _ _).trans (by linarith [hψB j x])
  have hcm := fun j ↦ memWspZero_comp_mul_of_symmTrunc hp zero_le_one (by positivity : 0 ≤ 2 * B)
    hu_m hu_T (lipschitzWith_cutoffHat M) (abs_cutoffHat_le_one M)
    (fun t ↦ (cutoffHat_comp_symmTrunc hM t).symm) ((hψ_wsp j).sub hp hv) (hg_bd j)
  have hDuT := (memLp_fracPDiffQuot_iff hp0 s (memWspZero_aemeasurable hu_T)).mpr
    hu_T.memWsp_univ.gagliardoEnergy_ne_top
  have hdom := (hDuT.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top).const_mul ((2 * B) ^ p)
  have hT₂_pow : Tendsto (fun j ↦ ∫ z, |fracPDiffQuot p s χ z * g j z.2| ^ p ∂μ₂) atTop (𝓝 0) := by
    rw [← integral_zero (G := ℝ) (μ := μ₂)]
    refine tendsto_integral_of_dominated_convergence _ (fun j ↦ (hcm j).2.1.aestronglyMeasurable)
      hdom (fun j ↦ (Measure.quasiMeasurePreserving_snd.ae (hg_bd j)).mono fun z hz ↦ by
        rw [Real.norm_of_nonneg (by positivity), abs_mul, Real.mul_rpow (abs_nonneg _)
          (abs_nonneg _), mul_comm (|fracPDiffQuot p s χ z| ^ p), ENNReal.toReal_ofReal hp0.le,
          Real.norm_eq_abs]
        refine mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) hz hp0.le) (Real.rpow_le_rpow
          (abs_nonneg _) ((abs_fracPDiffQuot_comp_le_symmTrunc (lipschitzWith_cutoffHat M)
            (fun t ↦ (cutoffHat_comp_symmTrunc hM t).symm) u z).trans_eq (by simp)) hp0.le)
          (by positivity) (by positivity))
      ((Measure.quasiMeasurePreserving_snd.ae hψ_ae).mono fun z hz ↦ by
        simpa [g, Real.zero_rpow hp0.ne'] using ((tendsto_const_nhds.mul
          (hz.sub tendsto_const_nhds)).abs.rpow_const (Or.inr hp0.le) : Tendsto (fun j ↦
          |fracPDiffQuot p s χ z * (ψSeq j z.2 - v z.2)| ^ p) atTop
            (𝓝 (|fracPDiffQuot p s χ z * (v z.2 - v z.2)| ^ p))))
  have hc0 := (Real.continuous_rpow_const (one_div_pos.mpr hp0).le).tendsto 0
  rw [Real.zero_rpow (one_div_pos.mpr hp0).ne'] at hc0
  refine ⟨fun j ↦ (hcm j).1, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [one_div, add_zero] using hψ_tend.add (hc0.comp hT₂_pow))
    (fun _ ↦ gagliardoSeminorm_nonneg _ _ _ _) fun j ↦ (hcm j).2.2.trans ?_⟩
  rw [one_mul, one_div]
  exact add_le_add (gagliardoSeminorm_le_wspNorm_univ hp0 ((hψ_wsp j).sub hp hv).memWsp_univ)
    le_rfl

/-- Closure of `W_0^{s,p}(Ω)` under compositions `x ↦ g (u x)` with Lipschitz `g : ℝ → ℝ`
satisfying `g 0 = 0` and `g t = g (T_k t)` whenever `T_k u ∈ W_0^{s,p}(Ω)`. -/
theorem memWspZero_comp_symmTrunc {p : ℝ} (hp : 0 ≤ p) {s k : ℝ} {Ω : Set E} {u : E → ℝ}
    (huT : MemWspZero p s Ω (fun x ↦ PDE.symmTrunc k (u x))) {g : ℝ → ℝ} (hg0 : g 0 = 0)
    {L : ℝ≥0} (hg_lip : LipschitzWith L g) (hg_trunc : ∀ t : ℝ, g t = g (PDE.symmTrunc k t)) :
    MemWspZero p s Ω (fun x ↦ g (u x)) := by
  let uT : E → ℝ := fun x ↦ PDE.symmTrunc k (u x); have huT_lp := huT.memWsp_univ.memLp
  refine (memWspZero_iff p s Ω _).mpr ⟨(memWsp_iff p s Set.univ _).mpr ⟨huT_lp.norm.const_smul
      (L : ℝ) |>.mono' (by simpa only [← hg_trunc] using
        hg_lip.continuous.comp_aestronglyMeasurable huT_lp.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [hg_trunc (u x), Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
        simpa [Real.dist_eq, hg0] using hg_lip.dist_le_mul (uT x) 0),
      ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp
        ENNReal.ofReal_ne_top) huT.memWsp_univ.gagliardoEnergy_ne_top) (by
        rw [show (fun x ↦ g (u x)) = fun x ↦ g (uT x) from funext fun x ↦ hg_trunc (u x)]
        exact gagliardoEnergy_comp_le_of_lipschitz hp s Set.univ L.coe_nonneg (fun a b ↦ by
          simpa [Real.dist_eq] using hg_lip.dist_le_mul a b) uT)⟩,
    huT.ae_eq_zero_compl.mono fun x hx ↦ by rw [hg_trunc (u x)]; simp [hx, hg0]⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise bound on `|fracPLaplaceIntegrand p s u w z|` when `|w| ≤ B` at both endpoints. -/
theorem abs_fracPLaplaceIntegrand_le_of_abs_le {p s B : ℝ} (hp : 1 < p) {u w : E → ℝ}
    {z : E × E} (h1 : |w z.1| ≤ B) (h2 : |w z.2| ≤ B) :
    |fracPLaplaceIntegrand p s u w z| ≤
      (2 * B) * (|u z.1 - u z.2| ^ (p - 1) / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + p * s)) := by
  rw [fracPLaplaceIntegrand_eq_porosityPhi, abs_div, abs_mul, PDE.abs_porosityPhi (sub_pos.mpr hp),
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← mul_div_assoc, mul_comm (2 * B)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith))
    (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Product-measure strong measurability of `fracPLaplaceIntegrand p s u w` for a.e.-measurable
functions `u` and `w` (`1 < p`). -/
theorem aestronglyMeasurable_fracPLaplaceIntegrand {p : ℝ} (hp : 1 < p) (s : ℝ)
    {u w : E → ℝ} (hu : AEMeasurable u volume) (hw : AEMeasurable w volume) :
    AEStronglyMeasurable (fracPLaplaceIntegrand p s u w) (volume.prod volume) :=
  (((((PDE.continuous_porosityPhi (sub_pos.mpr hp)).measurable.comp_aemeasurable
    ((hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      (hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))).mul
    ((hw.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      (hw.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))).div
    ((measurable_fst.sub measurable_snd).norm.pow_const _).aemeasurable).congr
    (Filter.Eventually.of_forall fun z ↦
      (fracPLaplaceIntegrand_eq_porosityPhi p s u w z).symm)).aestronglyMeasurable

omit [FiniteDimensional ℝ E] in
/-- Measurability of the two-point level-jump region `levelJumpRegion t ⊆ ℝ × ℝ`. -/
theorem measurableSet_levelJumpRegion (t : ℝ) : MeasurableSet (levelJumpRegion t) := by
  rw [levelJumpRegion_def]
  exact ((isClosed_le continuous_const ((continuous_abs.comp continuous_fst).max
    (continuous_abs.comp continuous_snd))).inter (isClosed_le ((continuous_abs.comp
    continuous_fst).min (continuous_abs.comp continuous_snd)) continuous_const)).measurableSet

/-- **Test-Function Extension (Remark 2.2).** On a bounded smooth domain `Ω ⊆ E` (`[Nontrivial E]`,
`1 < p`, `0 < s < 1`) with `f ∈ L¹(Ω)`, the renormalized formulation of `(-Δ)_p^s u = f` extends
from `S(u) φ` (`φ ∈ C_c^∞(Ω)`) to any `φ : E → ℝ` and compactly supported `S : ℝ → ℝ` such that
`S(u) φ ∈ W_0^{s,p}(Ω) ∩ L^∞(E)`. -/
theorem IsRenormalizedFracPLaplaceSol.integral_eq_mul_of_memWspZero [Nontrivial E]
    {p s : ℝ} (hp : 1 < p) (hs0 : 0 < s) (hs1 : s < 1) {Ω : Set E}
    (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω) {f u : E → ℝ}
    (hf : IntegrableOn f Ω volume) (hu : IsRenormalizedFracPLaplaceSol p s Ω f u)
    (φ : E → ℝ) (S : ℝ → ℝ) (hS_cpt : HasCompactSupport S)
    (hv : MemWspZero p s Ω (fun x ↦ S (u x) * φ x))
    (hvB : ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ x ∂volume, |S (u x) * φ x| ≤ B) :
    IntegrableOn (fracPLaplaceIntegrand p s u (fun x ↦ S (u x) * φ x))
        (nonlocalComplement Ω) (volume.prod volume) ∧
      IntegrableOn (fun x ↦ f x * (S (u x) * φ x)) Ω volume ∧
      ∫ z in nonlocalComplement Ω,
          fracPLaplaceIntegrand p s u (fun x ↦ S (u x) * φ x) z ∂(volume.prod volume) =
        ∫ x in Ω, f x * (S (u x) * φ x) ∂volume := by
  obtain ⟨B, hB, hvB'⟩ := hvB; obtain ⟨M₀, hM₀⟩ := hS_cpt.isCompact.isBounded.subset_closedBall 0
  set M : ℝ := max M₀ 0; have hM : 0 ≤ M := le_max_right M₀ 0
  have hS_zero : ∀ t : ℝ, M < |t| → S t = 0 := fun t ht ↦ image_eq_zero_of_notMem_tsupport fun hm ↦
    by linarith [show |t| ≤ M₀ by simpa [Real.norm_eq_abs] using hM₀ hm, le_max_left M₀ 0]
  let S' : ℝ → ℝ := cutoffHat M; let v : E → ℝ := fun x ↦ S (u x) * φ x
  have hS'_v : ∀ x : E, S' (u x) * v x = v x := fun x ↦ by
    rcases le_or_gt |u x| M with hx | hx
    · dsimp only [S']; rw [cutoffHat_eq_one_of_abs_le hx, one_mul]
    · simp only [v, hS_zero (u x) hx, zero_mul, mul_zero]
  obtain ⟨ψSeq, hψ, hψB, hψ_tend, hψ_ae⟩ :=
    exists_contDiff_tsupport_subset_tendsto_wspNorm_of_ae_abs_le hΩ hb hp.le hs0 hs1 hv hB hvB'
  have hψ_wsp0 : ∀ j, MemWspZero p s Ω (ψSeq j) := fun j ↦ (memWspZero_iff p s Ω _).mpr
    ⟨memWsp_univ_of_contDiff_hasCompactSupport hp.le hs0 hs1 (hψ j).1 (hψ j).2.1,
      (ae_restrict_mem hΩ.measurableSet.compl).mono fun _ hx ↦
        image_eq_zero_of_notMem_tsupport fun hxt ↦ hx ((hψ j).2.2 hxt)⟩
  have hc : ∀ j, _ := fun j ↦ hu.2.2.2.2 (ψSeq j) S' (hψ j).1 (hψ j).2.1 (hψ j).2.2
    hasCompactSupport_cutoffHat ⟨1, lipschitzWith_cutoffHat M⟩
  have hv_m := memWspZero_aemeasurable hv
  have hS'ψ_bd : ∀ j x, |S' (u x) * ψSeq j x| ≤ B := fun j x ↦ (abs_mul _ _).trans_le
    ((mul_le_mul (abs_cutoffHat_le_one M (u x)) (hψB j x) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul B))
  have hRHS_int : IntegrableOn (fun x ↦ f x * v x) Ω volume := (hf.abs.const_mul B).mono'
    (hf.aestronglyMeasurable.mul hv_m.restrict.aestronglyMeasurable)
    ((ae_restrict_of_ae hvB').mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul, mul_comm B]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  have hRHS_tend : Tendsto (fun j ↦ ∫ x in Ω, f x * (S' (u x) * ψSeq j x) ∂volume)
      atTop (𝓝 (∫ x in Ω, f x * v x ∂volume)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ B * |f x|)
      (fun j ↦ (hc j).2.1.aestronglyMeasurable) (hf.abs.const_mul B)
      (fun j ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hS'ψ_bd j x) (abs_nonneg _))
      ((ae_restrict_of_ae hψ_ae).mono fun x hx ↦ by
        rw [← hS'_v x]; exact tendsto_const_nhds.mul (tendsto_const_nhds.mul hx))
  set μ₂ : Measure (E × E) := volume.prod volume; set C : Set (E × E) := nonlocalComplement Ω
  have hC_meas := measurableSet_nonlocalComplement hΩ.measurableSet; have hu_m := hu.aemeasurable
  have hu1_m : AEMeasurable (fun z : E × E ↦ u z.1) μ₂ :=
    hu_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hu2_m : AEMeasurable (fun z : E × E ↦ u z.2) μ₂ :=
    hu_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  let R₂ : Set (E × E) := {z ∈ C | (u z.1, u z.2) ∈ levelJumpRegion (M + 1)}
  let R₁ : Set (E × E) := {z ∈ C | max |u z.1| |u z.2| < M + 2} \ R₂
  have hR₂_null : NullMeasurableSet R₂ μ₂ := hC_meas.nullMeasurableSet.inter
    ((hu1_m.prodMk hu2_m).nullMeasurableSet_preimage (measurableSet_levelJumpRegion _))
  have hR₁_null : NullMeasurableSet R₁ μ₂ := (hC_meas.nullMeasurableSet.inter
    ((hu1_m.norm.max hu2_m.norm).nullMeasurableSet_preimage isOpen_Iio.measurableSet)).diff hR₂_null
  let F : ℕ → E × E → ℝ := fun j z ↦ fracPLaplaceIntegrand p s u (fun x ↦ S' (u x) * ψSeq j x) z
  let F₀ : E × E → ℝ := fracPLaplaceIntegrand p s u v
  have hzero_out : ∀ z ∈ C, z ∉ R₁ ∪ R₂ → (∀ j, F j z = 0) ∧ F₀ z = 0 := fun z hzC hz12 ↦ by
    rw [mem_union, not_or] at hz12
    have hmin : M + 1 < min |u z.1| |u z.2| := by_contra fun hle ↦
      hz12.2 ⟨hzC, mem_levelJumpRegion.mpr ⟨by
        have : M + 2 ≤ max |u z.1| |u z.2| := by_contra fun h ↦ hz12.1 ⟨⟨hzC, not_le.mp h⟩, hz12.2⟩
        linarith, not_lt.mp hle⟩⟩
    exact ⟨fun j ↦ by simp [F, S', fracPLaplaceIntegrand_def,
        cutoffHat_eq_zero_of_le_abs (hmin.trans_le (min_le_left _ _)).le,
        cutoffHat_eq_zero_of_le_abs (hmin.trans_le (min_le_right _ _)).le],
      by simp [F₀, fracPLaplaceIntegrand_def, v, hS_zero _ (lt_trans (by linarith)
        (hmin.trans_le (min_le_left _ _))), hS_zero _ (lt_trans (by linarith)
        (hmin.trans_le (min_le_right _ _)))]⟩
  have hK_int := hu.integrableOn_levelJumpRegion (by linarith : 0 ≤ M + 1)
  have hR₂_int : IntegrableOn F₀ R₂ μ₂ := (hK_int.const_mul (2 * B)).mono'
    (aestronglyMeasurable_fracPLaplaceIntegrand hp s hu_m hv_m).restrict (ae_restrict_of_ae
      ((Measure.quasiMeasurePreserving_fst.ae hvB').mp ((Measure.quasiMeasurePreserving_snd.ae
        hvB').mono fun _ h2 h1 ↦ abs_fracPLaplaceIntegrand_le_of_abs_le hp h1 h2)))
  have hR₂_tend : Tendsto (fun j ↦ ∫ z in R₂, F j z ∂μ₂) atTop (𝓝 (∫ z in R₂, F₀ z ∂μ₂)) :=
    tendsto_integral_of_dominated_convergence (fun z ↦ (2 * B) * (|u z.1 - u z.2| ^ (p - 1) /
        ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + p * s)))
      (fun j ↦ ((hc j).1.mono_set fun z (hz : z ∈ R₂) ↦ hz.1).aestronglyMeasurable)
      (hK_int.const_mul (2 * B)) (fun j ↦ Filter.Eventually.of_forall fun z ↦
        abs_fracPLaplaceIntegrand_le_of_abs_le hp (hS'ψ_bd j z.1) (hS'ψ_bd j z.2))
      (ae_restrict_of_ae ((Measure.quasiMeasurePreserving_fst.ae hψ_ae).mp
        ((Measure.quasiMeasurePreserving_snd.ae hψ_ae).mono fun z hz2 hz1 ↦ by
          simp only [F, F₀, fracPLaplaceIntegrand_eq_porosityPhi]
          exact (tendsto_const_nhds.mul (((hS'_v z.1 ▸ tendsto_const_nhds.mul hz1)).sub
            (hS'_v z.2 ▸ tendsto_const_nhds.mul hz2))).div_const _)))
  let uT : E → ℝ := fun x ↦ PDE.symmTrunc (M + 2) (u x)
  have huT_wsp := hu.memWspZero_symmTrunc (k := M + 2) (by linarith)
  have huT_m := memWspZero_aemeasurable huT_wsp
  obtain ⟨hw_mem, hw_tend⟩ := memWspZero_cutoffHat_mul_sub_and_tendsto hp.le hM hB hu_m huT_wsp
    hv hvB' hψ_wsp0 hψB hψ_tend hψ_ae
  have hF_eq_uT : ∀ w : E → ℝ, ∀ z ∈ R₁,
      fracPLaplaceIntegrand p s u w z = fracPLaplaceIntegrand p s uT w z := fun w z hz ↦ by
    simp [fracPLaplaceIntegrand_def, uT, PDE.symmTrunc_eq_self ((le_max_left _ _).trans_lt
      hz.1.2).le, PDE.symmTrunc_eq_self ((le_max_right _ _).trans_lt hz.1.2).le]
  have hint_uTv := integrable_fracPLaplaceIntegrand hp huT_m hv_m
    huT_wsp.memWsp_univ.gagliardoEnergy_ne_top hv.memWsp_univ.gagliardoEnergy_ne_top
  have hR₁_int : IntegrableOn F₀ R₁ μ₂ := (hint_uTv.integrableOn (s := R₁)).congr
    ((ae_restrict_mem₀ hR₁_null).mono fun z hz ↦ (hF_eq_uT v z hz).symm)
  have hR₁_tend : Tendsto (fun j ↦ ∫ z in R₁, F j z ∂μ₂) atTop (𝓝 (∫ z in R₁, F₀ z ∂μ₂)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (show Tendsto (fun j ↦ (gagliardoSeminorm p s Set.univ uT) ^ (p - 1) *
        gagliardoSeminorm p s Set.univ (fun x ↦ cutoffHat M (u x) * (ψSeq j x - v x)))
        atTop (𝓝 0) by simpa using tendsto_const_nhds.mul hw_tend)
      (fun _ ↦ norm_nonneg _) fun j ↦ ?_)
    let wj : E → ℝ := fun x ↦ S' (u x) * (ψSeq j x - v x)
    have hvj_eq : (fun x ↦ S' (u x) * ψSeq j x) = wj + v := by
      ext x; simp only [wj, Pi.add_apply]; linarith [hS'_v x]
    have hvj_wsp : MemWspZero p s Ω (fun x ↦ S' (u x) * ψSeq j x) := by
      rw [hvj_eq]; exact (hw_mem j).add hp.le hv
    have hint_uTvj := integrable_fracPLaplaceIntegrand hp huT_m (memWspZero_aemeasurable hvj_wsp)
      huT_wsp.memWsp_univ.gagliardoEnergy_ne_top hvj_wsp.memWsp_univ.gagliardoEnergy_ne_top
    rw [integral_congr_ae ((ae_restrict_mem₀ hR₁_null).mono (hF_eq_uT _)),
      integral_congr_ae ((ae_restrict_mem₀ hR₁_null).mono (hF_eq_uT v)),
      ← integral_sub hint_uTvj.integrableOn hint_uTv.integrableOn, show (fun z ↦
        fracPLaplaceIntegrand p s uT (fun x ↦ S' (u x) * ψSeq j x) z -
        fracPLaplaceIntegrand p s uT v z) = fracPLaplaceIntegrand p s uT wj from funext fun z ↦ by
        simp only [fracPLaplaceIntegrand_def, hvj_eq, Pi.add_apply]; ring, Real.norm_eq_abs]
    exact abs_setIntegral_fracPLaplaceIntegrand_le hp R₁ huT_m (memWspZero_aemeasurable (hw_mem j))
      huT_wsp.memWsp_univ.gagliardoEnergy_ne_top (hw_mem j).memWsp_univ.gagliardoEnergy_ne_top
  have h12_sub : R₁ ∪ R₂ ⊆ C := union_subset (Set.sdiff_subset.trans fun _ h ↦ h.1) fun _ h ↦ h.1
  have hind_eq : ∀ G : E × E → ℝ, (∀ z ∈ C, z ∉ R₁ ∪ R₂ → G z = 0) →
      (R₁ ∪ R₂).indicator G = C.indicator G := fun G hG ↦ funext fun z ↦ by
    by_cases hzC : z ∈ C <;> by_cases hz12 : z ∈ R₁ ∪ R₂
    · rw [indicator_of_mem hz12, indicator_of_mem hzC]
    · rw [indicator_of_notMem hz12, indicator_of_mem hzC]; exact (hG z hzC hz12).symm
    · exact absurd (h12_sub hz12) hzC
    · rw [indicator_of_notMem hz12, indicator_of_notMem hzC]
  have hF₀_int : IntegrableOn F₀ C μ₂ := (integrable_indicator_iff hC_meas).mp
    (hind_eq F₀ (fun z hzC hz12 ↦ (hzero_out z hzC hz12).2) ▸
      ((hR₁_int.union hR₂_int).integrable_indicator₀ (hR₁_null.union hR₂_null)))
  have hsplit : ∀ G : E × E → ℝ, (∀ z ∈ C, z ∉ R₁ ∪ R₂ → G z = 0) →
      IntegrableOn G R₁ μ₂ → IntegrableOn G R₂ μ₂ →
      ∫ z in C, G z ∂μ₂ = ∫ z in R₁, G z ∂μ₂ + ∫ z in R₂, G z ∂μ₂ := fun G hG g1 g2 ↦ by
    rw [← integral_indicator₀ hC_meas.nullMeasurableSet, ← hind_eq G hG,
      integral_indicator₀ (hR₁_null.union hR₂_null),
      setIntegral_union₀ disjoint_sdiff_self_left.aedisjoint hR₂_null g1 g2]
  have hLHS_tend : Tendsto (fun j ↦ ∫ z in C, F j z ∂μ₂) atTop (𝓝 (∫ z in C, F₀ z ∂μ₂)) := by
    simp_rw [fun j ↦ hsplit (F j) (fun z hzC hz12 ↦ (hzero_out z hzC hz12).1 j)
        ((hc j).1.mono_set fun _ hz ↦ hz.1.1) ((hc j).1.mono_set fun _ hz ↦ hz.1),
      hsplit F₀ (fun z hzC hz12 ↦ (hzero_out z hzC hz12).2) hR₁_int hR₂_int]
    exact hR₁_tend.add hR₂_tend
  exact ⟨hF₀_int, hRHS_int, tendsto_nhds_unique hLHS_tend
    (hRHS_tend.congr fun j ↦ ((hc j).2.2).symm)⟩

end TestExtension

end MeasureTheory
