module

public import PaperLib.Algebra.ContinuedFractions.Cylinders
public import PaperLib.Algebra.GeneralisedGaussKuzmin.Ergodicity
public import PaperLib.Dynamics.Ergodic.ErgodicBasin
public import Mathlib.Dynamics.BirkhoffSum.Average

import PaperLib.Algebra.ContinuedFractions.BorelBernstein
import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Exponential $\psi$-Mixing, Tail-$\sigma$-Algebra Equidistribution, and `gaussMap^[2]` Ergodicity

This module establishes exponential $\psi$-mixing, tail-$\sigma$-algebra total-variation
convergence, `gaussMap^[2]` ergodicity, and single-digit tail bounds for the classical Gauss
continued-fraction system `(ℝ, gaussMeasure, gaussMap)`:

1. **Absolute continuity equivalence**: `μ ≪ gaussMeasure ↔ μ ≪ volume.restrict (Icc 0 1)` for
   Borel measures `μ` on `ℝ`, nullity of `ℚ` under `gaussMeasure`, and small-set vanishing under
   `μ ≪ ν`.
2. **Exponential $\psi$-mixing of cylinders and $\mathcal{F}_0^n$ events**: using
   `abs_setIntegral_preimage_iterate_genGaussMap_measure_sub_le` and a uniform Lipschitz bound
   (`K = 6`) on the normalized cylinder Jacobian `cylinderJacobian a n`, we prove
   `|gaussMeasure.real (I ∩ gaussMap^[n + k] ⁻¹' B) - gaussMeasure.real I * gaussMeasure.real B|
   ≤ 12 * (23 / 24) ^ k * gaussMeasure.real I * gaussMeasure.real B` for every cylinder
   `I = cylinder a n` and Borel set `B`, and extend to all events in `digitSigmaAlgebra n`.
3. **Tail-$\sigma$-algebra total-variation convergence (`[IK, p. 166]`)**: for any Borel
   probability measure `μ` with `μ ≪ gaussMeasure` (equivalently `μ ≪ volume.restrict (Icc 0 1)`),
   `⨆ A : {A // MeasurableSet[tailSigmaAlgebra n] A}, |μ.real A.1 - gaussMeasure.real A.1| → 0`.
4. **Ergodicity of `gaussMap^[2]` and Birkhoff averages**: `IsStronglyMixing (gaussMap^[2])
   gaussMeasure`, `Ergodic (gaussMap^[2]) gaussMeasure`, and `μ`-a.e. Birkhoff convergence for any
   `μ ≪ gaussMeasure`.
5. **Single-digit tail bound**: `gaussMeasure.real {x ∈ Ico 0 1 | t ≤ (cfDigit x j : ℝ)} ≤
   (2 / Real.log 2) / t` for `1 ≤ j` and `0 < t`.

## Main declarations

- `GenContFract.volume_restrict_Icc_absolutelyContinuous_gaussMeasure`,
  `GenContFract.gaussMeasure_absolutelyContinuous_volume_restrict_Icc`,
  `GenContFract.absolutelyContinuous_gaussMeasure_iff_volume_restrict_Icc`,
  `GenContFract.tendsto_measureReal_of_absolutelyContinuous`.
- `GenContFract.digitSigmaAlgebra`, `GenContFract.digitAtom`,
  `GenContFract.abs_gaussMeasure_real_cylinder_inter_preimage_sub_le`,
  `GenContFract.abs_gaussMeasure_real_digitSigmaAlgebra_inter_preimage_sub_le`.
- `GenContFract.tailSigmaAlgebra`,
  `GenContFract.tendsto_iSup_abs_measureReal_sub_tailSigmaAlgebra`,
  `GenContFract.tendsto_iSup_abs_measureReal_sub_tailSigmaAlgebra_of_ac_volume`,
  `GenContFract.forall_abs_measureReal_sub_lt_of_tailSigmaAlgebra`.
- `GenContFract.isStronglyMixing_iterate_two_gaussMap`,
  `GenContFract.ergodic_iterate_two_gaussMap`,
  `GenContFract.ae_tendsto_birkhoffAverage_iterate_two_gaussMap_of_ac`.
- `GenContFract.gaussMeasure_real_cfDigit_ge_le`,
  `GenContFract.gaussMeasure_real_cfDigit_ge_le_four`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace GenContFract

/-! ### 1. Absolute Continuity Equivalence and Nullity Helpers -/

section AbsoluteContinuity

/-- Restricted Lebesgue measure on `[0, 1]` is absolutely continuous with respect to
`gaussMeasure`, because `gaussDensity` is strictly positive on `[0, 1]`. -/
theorem volume_restrict_Icc_absolutelyContinuous_gaussMeasure :
    volume.restrict (Icc (0 : ℝ) 1) ≪ gaussMeasure := by
  rw [gaussMeasure_def, genGaussMeasure_def]
  refine withDensity_absolutelyContinuous'
    ((measurable_genGaussDensity 1).ennreal_ofReal.aemeasurable) ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Eventually.of_forall fun x hx ↦ ?_
  exact ENNReal.ofReal_ne_zero_iff.mpr (genGaussDensity_pos zero_lt_one hx.1)

/-- `gaussMeasure` is absolutely continuous with respect to restricted Lebesgue measure on
`[0, 1]`. -/
theorem gaussMeasure_absolutelyContinuous_volume_restrict_Icc :
    gaussMeasure ≪ volume.restrict (Icc (0 : ℝ) 1) := by
  rw [gaussMeasure_def, genGaussMeasure_def]
  exact withDensity_absolutelyContinuous _ _

/-- For any Borel measure `μ` on `ℝ`, `μ ≪ gaussMeasure` holds if and only if
`μ ≪ volume.restrict (Icc 0 1)`. -/
theorem absolutelyContinuous_gaussMeasure_iff_volume_restrict_Icc (μ : Measure ℝ) :
    μ ≪ gaussMeasure ↔ μ ≪ volume.restrict (Icc (0 : ℝ) 1) :=
  ⟨fun h ↦ h.trans gaussMeasure_absolutelyContinuous_volume_restrict_Icc,
   fun h ↦ h.trans volume_restrict_Icc_absolutelyContinuous_gaussMeasure⟩

private lemma gaussMeasure_ratCast_eq_zero :
    gaussMeasure (Set.range (Rat.cast : ℚ → ℝ)) = 0 := by
  apply gaussMeasure_absolutelyContinuous_volume_restrict_Icc
  rw [Measure.restrict_apply' measurableSet_Icc]
  exact measure_mono_null inter_subset_left ((countable_range _).measure_zero volume)

private lemma hasSum_measureReal_iUnion {ι : Type*} [Countable ι] {μ : Measure ℝ}
    [IsFiniteMeasure μ] {s : ι → Set ℝ} (hdisj : Pairwise (Disjoint on s))
    (hmeas : ∀ i, MeasurableSet (s i)) :
    HasSum (fun i ↦ μ.real (s i)) (μ.real (⋃ i, s i)) := by
  have hU : μ (⋃ i, s i) = ∑' i, μ (s i) := measure_iUnion hdisj hmeas
  have hfin : (∑' i, μ (s i)) ≠ ⊤ := hU ▸ measure_ne_top μ _
  have hsum : Summable (fun i ↦ (μ (s i)).toNNReal) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp <| by
      simpa only [ENNReal.coe_toNNReal (measure_ne_top μ (s _))] using hfin
  have hreal_sum : Summable (fun i ↦ μ.real (s i)) := by
    simpa only [measureReal_def, ENNReal.toReal] using NNReal.summable_coe.mpr hsum
  rw [measureReal_def, hU, ENNReal.tsum_toReal_eq fun i ↦ measure_ne_top μ (s i)]
  exact hreal_sum.hasSum

/-- If `μ ≪ ν` for finite Borel measures on `ℝ` and `ν.real (E k) → 0`, then `μ.real (E k) → 0`. -/
theorem tendsto_measureReal_of_absolutelyContinuous {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) {E : ℕ → Set ℝ}
    (hE_meas : ∀ k, MeasurableSet (E k))
    (hE_tendsto : Tendsto (fun k ↦ ν.real (E k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ μ.real (E k)) atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun x ↦ (μ.rnDeriv ν x).toReal
  have hg_int : Integrable g ν :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top μ univ))
  have hg_nn : ∀ x, 0 ≤ g x := fun _ ↦ ENNReal.toReal_nonneg
  have h_trunc : Tendsto (fun M : ℕ ↦ ∫ x, (g x - min (g x) (M : ℝ)) ∂ν) atTop (𝓝 0) := by
    have h_lim : ∀ x, Tendsto (fun M : ℕ ↦ g x - min (g x) (M : ℝ)) atTop (𝓝 0) := by
      intro x
      obtain ⟨M₀, hM₀⟩ := exists_nat_ge (g x)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop M₀] with M hM
      rw [min_eq_left (hM₀.trans (Nat.cast_le.mpr hM)), sub_self]
    simpa only [integral_zero] using MeasureTheory.tendsto_integral_of_dominated_convergence
      (F := fun M x ↦ g x - min (g x) (M : ℝ)) (bound := g)
      (fun M ↦ hg_int.1.sub (hg_int.1.inf aestronglyMeasurable_const)) hg_int
      (fun M ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
        exact sub_le_self _ (le_min (hg_nn x) (Nat.cast_nonneg M)))
      (Eventually.of_forall h_lim)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp h_trunc (ε / 2) (half_pos hε)
  have hM_bound : ∫ x, (g x - min (g x) (M : ℝ)) ∂ν < ε / 2 := by
    have hnn : 0 ≤ ∫ x, (g x - min (g x) (M : ℝ)) ∂ν :=
      integral_nonneg fun x ↦ sub_nonneg.mpr (min_le_left _ _)
    have hd := hM M le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
  let C : ℝ := (M : ℝ) + 1
  have hC : 0 < C := by positivity
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
    (by simpa only [mul_zero] using hE_tendsto.const_mul C) (ε / 2) (half_pos hε)
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hk_bound : C * ν.real (E k) < ε / 2 := by
    have hd := hK k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC.le measureReal_nonneg)] at hd
  have hmin_int : Integrable (fun x ↦ min (g x) (M : ℝ)) ν :=
    hg_int.mono (hg_int.1.inf aestronglyMeasurable_const) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (le_min (hg_nn x) (Nat.cast_nonneg M)),
        Real.norm_of_nonneg (hg_nn x)]
      exact min_le_left _ _)
  have hsub_int : Integrable (fun x ↦ g x - min (g x) (M : ℝ)) ν := hg_int.sub hmin_int
  have h_le : μ.real (E k) ≤ C * ν.real (E k) + ∫ x, (g x - min (g x) (M : ℝ)) ∂ν := by
    rw [← Measure.setIntegral_toReal_rnDeriv hμν (E k)]
    calc ∫ x in E k, g x ∂ν
        = ∫ x in E k, (min (g x) (M : ℝ) + (g x - min (g x) (M : ℝ))) ∂ν :=
          setIntegral_congr_fun (hE_meas k) fun x _ ↦ by ring
      _ = (∫ x in E k, min (g x) (M : ℝ) ∂ν) +
            (∫ x in E k, (g x - min (g x) (M : ℝ)) ∂ν) :=
          integral_add hmin_int.integrableOn hsub_int.integrableOn
      _ ≤ (∫ _ in E k, C ∂ν) + ∫ x, (g x - min (g x) (M : ℝ)) ∂ν := by
          refine add_le_add ?_ (setIntegral_le_integral hsub_int
            (ae_of_all _ fun x ↦ sub_nonneg.mpr (min_le_left _ _)))
          refine setIntegral_mono_on hmin_int.integrableOn
            (integrableOn_const (measure_ne_top ν _)) (hE_meas k) fun x _ ↦
            (min_le_right _ _).trans (by linarith)
      _ = C * ν.real (E k) + ∫ x, (g x - min (g x) (M : ℝ)) ∂ν := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  linarith

end AbsoluteContinuity

/-! ### 2. Exponential $\psi$-Mixing of Continued-Fraction Cylinders and $\mathcal{F}_0^n$ Events -/

section CylinderPsiMixing

/-- The finite-horizon partial-quotient $\sigma$-algebra $\mathcal{F}_0^n$ generated by the first
`n` continued-fraction digits `cfDigit · 1, …, cfDigit · n`. -/
@[instance_reducible]
noncomputable def digitSigmaAlgebra (n : ℕ) : MeasurableSpace ℝ :=
  ⨆ i : Fin n, MeasurableSpace.comap (fun x : ℝ ↦ cfDigit x (i.1 + 1)) inferInstance

/-- Definitional unfolding of `GenContFract.digitSigmaAlgebra`. -/
theorem digitSigmaAlgebra_def (n : ℕ) :
    digitSigmaAlgebra n =
      ⨆ i : Fin n, MeasurableSpace.comap (fun x : ℝ ↦ cfDigit x (i.1 + 1)) inferInstance := rfl

/-- At horizon `0`, `digitSigmaAlgebra 0` is the trivial $\sigma$-algebra `⊥`. -/
@[simp, grind =]
theorem digitSigmaAlgebra_zero : digitSigmaAlgebra 0 = ⊥ := by
  simp [digitSigmaAlgebra]

/-- Monotonicity of `digitSigmaAlgebra` in the horizon `n`. -/
theorem digitSigmaAlgebra_mono : Monotone digitSigmaAlgebra := by
  intro m n hmn
  rw [digitSigmaAlgebra_def, digitSigmaAlgebra_def, iSup_le_iff]
  intro i
  exact le_iSup_of_le ⟨i.1, i.2.trans_le hmn⟩ le_rfl

/-- Every `digitSigmaAlgebra n` is a sub-$\sigma$-algebra of the Borel $\sigma$-algebra on `ℝ`. -/
theorem digitSigmaAlgebra_le (n : ℕ) :
    digitSigmaAlgebra n ≤ (inferInstance : MeasurableSpace ℝ) := by
  rw [digitSigmaAlgebra_def, iSup_le_iff]
  intro i
  exact (measurable_cfDigit (i.1 + 1)).comap_le (m₁ := (inferInstance : MeasurableSpace ℝ))

/-- For `1 ≤ j ≤ n`, `x ↦ cfDigit x j` is measurable with respect to `digitSigmaAlgebra n`. -/
theorem measurable_cfDigit_digitSigmaAlgebra {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    Measurable[digitSigmaAlgebra n] (fun x : ℝ ↦ cfDigit x j) := by
  have hj_eq : j = (⟨j - 1, by omega⟩ : Fin n).1 + 1 := by simp; omega
  rw [hj_eq]
  exact Measurable.mono (measurable_iff_comap_le.mpr (le_iSup (fun i : Fin n ↦
    MeasurableSpace.comap (fun x : ℝ ↦ cfDigit x (i.1 + 1)) inferInstance)
    ⟨j - 1, by omega⟩)) le_rfl le_rfl

/-- Atomic word event `{x : ℝ | ∀ i : Fin n, cfDigit x (i.1 + 1) = w i}` of length `n`. -/
noncomputable def digitAtom (n : ℕ) (w : Fin n → ℕ) : Set ℝ :=
  {x : ℝ | ∀ i : Fin n, cfDigit x (i.1 + 1) = w i}

/-- Definitional unfolding of `GenContFract.digitAtom`. -/
theorem digitAtom_def (n : ℕ) (w : Fin n → ℕ) :
    digitAtom n w = {x : ℝ | ∀ i : Fin n, cfDigit x (i.1 + 1) = w i} := rfl

@[simp, grind =]
theorem mem_digitAtom_iff {n : ℕ} {w : Fin n → ℕ} {x : ℝ} :
    x ∈ digitAtom n w ↔ ∀ i : Fin n, cfDigit x (i.1 + 1) = w i := Iff.rfl

/-- Every `digitAtom n w` is Borel measurable. -/
theorem measurableSet_digitAtom (n : ℕ) (w : Fin n → ℕ) : MeasurableSet (digitAtom n w) := by
  have heq : digitAtom n w = ⋂ i : Fin n, (fun x : ℝ ↦ cfDigit x (i.1 + 1)) ⁻¹' {w i} := by
    ext x; simp [digitAtom]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ (measurableSet_singleton _).preimage
    (measurable_cfDigit (i.1 + 1))

/-- Distinct words `w₁ ≠ w₂` produce disjoint atoms `digitAtom n w₁` and `digitAtom n w₂`. -/
theorem pairwise_disjoint_digitAtom (n : ℕ) :
    Pairwise (Disjoint on digitAtom n) := by
  intro w₁ w₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne; ext i; exact (hx₁ i).symm.trans (hx₂ i)

private lemma digitSigmaAlgebra_eq_comap (n : ℕ) :
    digitSigmaAlgebra n =
      MeasurableSpace.comap (fun x (i : Fin n) ↦ cfDigit x (i.1 + 1)) ⊤ := by
  have hpi : (⊤ : MeasurableSpace (Fin n → ℕ)) =
      ⨆ i : Fin n, MeasurableSpace.comap (Function.eval i) inferInstance := by
    refine le_antisymm ?_ le_top
    intro s _
    change MeasurableSet[MeasurableSpace.pi] s
    exact MeasurableSet.of_discrete
  rw [hpi, MeasurableSpace.comap_iSup, digitSigmaAlgebra_def]
  congr 1; ext i
  rw [MeasurableSpace.comap_comp]

private lemma measurableSet_digitSigmaAlgebra_iff (n : ℕ) (A : Set ℝ) :
    MeasurableSet[digitSigmaAlgebra n] A ↔
      ∃ T : Set (Fin n → ℕ), A = ⋃ w ∈ T, digitAtom n w := by
  rw [digitSigmaAlgebra_eq_comap, MeasurableSpace.measurableSet_comap]
  constructor
  · rintro ⟨T, _, rfl⟩
    refine ⟨T, ?_⟩
    ext x
    simp only [mem_preimage, mem_iUnion, mem_digitAtom_iff, exists_prop]
    exact ⟨fun hx ↦ ⟨_, hx, fun _ ↦ rfl⟩, fun ⟨w, hwT, hw⟩ ↦ (funext hw) ▸ hwT⟩
  · rintro ⟨T, rfl⟩
    refine ⟨T, trivial, ?_⟩
    ext x
    simp only [mem_preimage, mem_iUnion, mem_digitAtom_iff, exists_prop]
    exact ⟨fun hx ↦ ⟨_, hx, fun _ ↦ rfl⟩, fun ⟨w, hwT, hw⟩ ↦ (funext hw) ▸ hwT⟩

private lemma gaussMeasure_digitAtom_eq_zero_of_exists_zero {n : ℕ} {w : Fin n → ℕ}
    (h0 : ∃ i : Fin n, w i = 0) :
    gaussMeasure (digitAtom n w) = 0 := by
  obtain ⟨i, hi⟩ := h0
  have hsub : digitAtom n w ⊆ (Icc (0 : ℝ) 1)ᶜ ∪ {1} ∪ Set.range (Rat.cast : ℚ → ℝ) := by
    intro x hx
    by_cases hx01 : x ∈ Ico (0 : ℝ) 1
    · right
      have hnot : ¬ Irrational x := by
        intro hirr
        have h1 := (irrational_iff_forall_one_le_cfDigit hx01).mp hirr (i.1 + 1) (by omega)
        rw [hx i, hi] at h1; omega
      obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hnot
      exact ⟨q, hq.symm⟩
    · left
      by_cases hx1 : x = 1
      · exact Or.inr hx1
      · left; intro hIcc; exact hx01 ⟨hIcc.1, lt_of_le_of_ne hIcc.2 hx1⟩
  exact measure_mono_null hsub <|
    measure_union_null (measure_union_null gaussMeasure_compl_Icc (gaussMeasure_singleton 1))
      gaussMeasure_ratCast_eq_zero

private noncomputable def wordToSeq {n : ℕ} (w : Fin n → ℕ) (j : ℕ) : ℕ :=
  if h : 1 ≤ j ∧ j ≤ n then w ⟨j - 1, by omega⟩ else 1

private lemma wordToSeq_pos {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i : Fin n, 1 ≤ w i) (j : ℕ) :
    1 ≤ wordToSeq w j := by
  dsimp only [wordToSeq]; split_ifs with h <;> [exact hw ⟨j - 1, by omega⟩; exact le_rfl]

private lemma gaussMeasure_digitAtom_eq_cylinder {n : ℕ} {w : Fin n → ℕ}
    (hw : ∀ i : Fin n, 1 ≤ w i) (E : Set ℝ) :
    gaussMeasure (digitAtom n w ∩ E) = gaussMeasure (cylinder (wordToSeq w) n ∩ E) := by
  have ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ wordToSeq w j := fun j _ _ ↦ wordToSeq_pos hw j
  have hdiff : symmDiff (digitAtom n w) (cylinder (wordToSeq w) n) ⊆
      (Icc (0 : ℝ) 1)ᶜ ∪ {1} ∪ Set.range (Rat.cast : ℚ → ℝ) := by
    intro x hx
    by_cases hx01 : x ∈ Ico (0 : ℝ) 1
    · by_cases hirr : Irrational x
      · exfalso
        have heq : x ∈ digitAtom n w ↔ x ∈ cylinder (wordToSeq w) n := by
          rw [mem_cylinder_iff_of_irrational hx01 hirr ha, mem_digitAtom_iff]
          constructor
          · intro hd k hk1 hkn
            simp only [wordToSeq, hk1, hkn, and_self, ↓reduceDIte]
            have hk_eq : k = (⟨k - 1, by omega⟩ : Fin n).1 + 1 := by simp; omega
            calc cfDigit x k = cfDigit x ((⟨k - 1, by omega⟩ : Fin n).1 + 1) := by rw [← hk_eq]
              _ = w ⟨k - 1, by omega⟩ := hd ⟨k - 1, by omega⟩
          · intro hc i
            have hc' := hc (i.1 + 1) (by omega) i.2
            dsimp only [wordToSeq] at hc'
            split_ifs at hc' with hif
            · simpa using hc'
            · exact absurd ⟨by omega, i.2⟩ hif
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact h2 (heq.mp h1); exact h2 (heq.mpr h1)]
      · right; obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hirr; exact ⟨q, hq.symm⟩
    · left
      by_cases hx1 : x = 1
      · exact Or.inr hx1
      · left; intro hIcc; exact hx01 ⟨hIcc.1, lt_of_le_of_ne hIcc.2 hx1⟩
  have hnull : gaussMeasure (symmDiff (digitAtom n w) (cylinder (wordToSeq w) n)) = 0 :=
    measure_mono_null hdiff <|
      measure_union_null (measure_union_null gaussMeasure_compl_Icc (gaussMeasure_singleton 1))
        gaussMeasure_ratCast_eq_zero
  have hae : (digitAtom n w : Set ℝ) =ᵐ[gaussMeasure] cylinder (wordToSeq w) n := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null (fun _ hx ↦ Or.inl hx) hnull,
      measure_mono_null (fun _ hx ↦ Or.inr hx) hnull⟩
  exact measure_congr (hae.inter EventuallyEqSet.rfl)

private lemma cfNumSeqInt_zero_le_cfDenSeq {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    cfNumSeqInt 0 a n ≤ (cfDenSeq a n : ℤ) := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp only [cfNumSeqInt_one, zero_mul, zero_add, cfDenSeq_one]
      exact_mod_cast ha 1 le_rfl le_rfl
    · have hk1 := ih (k + 1) (by omega) fun j h1 h2 ↦ ha j h1 (by omega)
      have hk := ih k (by omega) fun j h1 h2 ↦ ha j h1 (by omega)
      rw [cfNumSeqInt_add_two, cfDenSeq_add_two]
      push_cast; nlinarith [ha (k + 2) (by omega) le_rfl]

private lemma cfDenPrev_add_cfNumZeroPrev_le {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    (cfDenPrev a n : ℤ) + cfNumZeroPrev a n ≤ (cfDenSeq a n : ℤ) + cfNumSeqInt 0 a n := by
  rcases n with _ | _ | k
  · simp
  · simp only [cfDenPrev_one, cfNumZeroPrev_one, add_zero, cfDenSeq_one, cfNumSeqInt_one,
      zero_mul, zero_add]
    have ha1 : 1 ≤ a 1 := ha 1 le_rfl le_rfl
    omega
  · rw [cfDenPrev_succ, cfNumZeroPrev_succ, cfDenSeq_add_two, cfNumSeqInt_add_two]
    push_cast
    have hq_nn : (0 : ℤ) ≤ cfDenSeq a k := Int.natCast_nonneg _
    have hp_nn : (0 : ℤ) ≤ cfNumSeqInt 0 a k := cfNumSeqInt_zero_nonneg a k
    have ha2 : (1 : ℤ) ≤ a (k + 2) := by exact_mod_cast ha (k + 2) (by omega) le_rfl
    have hq1_nn : (0 : ℤ) ≤ cfDenSeq a (k + 1) := Int.natCast_nonneg _
    have hp1_nn : (0 : ℤ) ≤ cfNumSeqInt 0 a (k + 1) := cfNumSeqInt_zero_nonneg a (k + 1)
    nlinarith

/-- Normalized cylinder Jacobian
`((1 + x) / (1 + cylinderParamEval a n x)) * (q_n * (q_n + q_{n-1}) / (q_n + x * q_{n-1})^2)`
on `[0, 1]`. -/
noncomputable def cylinderJacobian (a : ℕ → ℕ) (n : ℕ) (x : ℝ) : ℝ :=
  ((1 + x) / (1 + cylinderParamEval a n x)) *
    (((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) /
      ((cfDenSeq a n : ℝ) + x * (cfDenPrev a n : ℝ)) ^ 2)

/-- Definitional unfolding of `GenContFract.cylinderJacobian`. -/
theorem cylinderJacobian_def (a : ℕ → ℕ) (n : ℕ) (x : ℝ) :
    cylinderJacobian a n x =
      ((1 + x) / (1 + cylinderParamEval a n x)) *
        (((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) /
          ((cfDenSeq a n : ℝ) + x * (cfDenPrev a n : ℝ)) ^ 2) := rfl

private lemma cylinderJacobian_eq_mul {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) {x : ℝ} (hx : 0 ≤ x) :
    cylinderJacobian a n x =
      ((cfDenSeq a n : ℝ) / ((cfDenSeq a n : ℝ) + x * (cfDenPrev a n : ℝ))) *
        (((1 + x) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) /
          (((cfDenSeq a n : ℝ) + (cfNumSeqInt 0 a n : ℝ)) +
            x * ((cfDenPrev a n : ℝ) + (cfNumZeroPrev a n : ℝ)))) := by
  have hq : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hq' : (0 : ℝ) ≤ cfDenPrev a n := Nat.cast_nonneg _
  have hp : (0 : ℝ) ≤ cfNumSeqInt 0 a n := Int.cast_nonneg (cfNumSeqInt_zero_nonneg a n)
  have hp' : (0 : ℝ) ≤ cfNumZeroPrev a n := Int.cast_nonneg (cfNumZeroPrev_nonneg a n)
  have hd1 : (cfDenSeq a n : ℝ) + x * cfDenPrev a n ≠ 0 :=
    (add_pos_of_pos_of_nonneg hq (mul_nonneg hx hq')).ne'
  have hnum : ((cfDenSeq a n : ℝ) + cfNumSeqInt 0 a n) +
      x * (cfDenPrev a n + cfNumZeroPrev a n) ≠ 0 :=
    (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hq hp)
      (mul_nonneg hx (add_nonneg hq' hp'))).ne'
  have h1p : 1 + cylinderParamEval a n x =
      (((cfDenSeq a n : ℝ) + cfNumSeqInt 0 a n) + x * (cfDenPrev a n + cfNumZeroPrev a n)) /
        (cfDenSeq a n + x * cfDenPrev a n) := by
    rw [cylinderParamEval_def, one_add_div hd1]
    congr 1; ring
  rw [cylinderJacobian_def, h1p]
  field_simp [hd1, hnum]

private lemma lipschitzOnWith_cylinderJacobian {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    LipschitzOnWith 6 (cylinderJacobian a n) (Icc 0 1) := by
  let p : ℝ := cfNumSeqInt 0 a n
  let p' : ℝ := cfNumZeroPrev a n
  let q : ℝ := cfDenSeq a n
  let q' : ℝ := cfDenPrev a n
  have hq : 0 < q := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hq' : 0 ≤ q' := Nat.cast_nonneg _
  have hq_le : q' ≤ q := Nat.cast_le.mpr (cfDenPrev_le_cfDenSeq ha)
  have hp : 0 ≤ p := Int.cast_nonneg (cfNumSeqInt_zero_nonneg a n)
  have hp' : 0 ≤ p' := Int.cast_nonneg (cfNumZeroPrev_nonneg a n)
  have hpq : p ≤ q := by
    change ((cfNumSeqInt 0 a n : ℤ) : ℝ) ≤ ((cfDenSeq a n : ℕ) : ℝ)
    exact_mod_cast cfNumSeqInt_zero_le_cfDenSeq ha
  have hQ_le : q' + p' ≤ q + p := by
    change ((cfDenPrev a n : ℕ) : ℝ) + ((cfNumZeroPrev a n : ℤ) : ℝ) ≤
      ((cfDenSeq a n : ℕ) : ℝ) + ((cfNumSeqInt 0 a n : ℤ) : ℝ)
    exact_mod_cast cfDenPrev_add_cfNumZeroPrev_le ha
  have hQ_pos : 0 < q + p := add_pos_of_pos_of_nonneg hq hp
  have hQp_nn : 0 ≤ q' + p' := add_nonneg hq' hp'
  let f₁ : ℝ → ℝ := fun x ↦ q / (q + x * q')
  let f₂ : ℝ → ℝ := fun x ↦ ((1 + x) * (q + q')) / ((q + p) + x * (q' + p'))
  have hf₁_lip : LipschitzOnWith 1 f₁ (Icc 0 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hdx : 0 < q + x * q' := add_pos_of_pos_of_nonneg hq (mul_nonneg hx.1 hq')
    have hdy : 0 < q + y * q' := add_pos_of_pos_of_nonneg hq (mul_nonneg hy.1 hq')
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    have hsub : f₁ x - f₁ y = (q * q' * (y - x)) / ((q + x * q') * (q + y * q')) := by
      dsimp only [f₁]
      rw [div_sub_div _ _ hdx.ne' hdy.ne']
      congr 1; ring
    rw [hsub, abs_div, abs_mul, abs_mul, abs_of_pos hq, abs_of_nonneg hq',
      abs_of_pos (mul_pos hdx hdy), abs_sub_comm]
    have hden_ge : q * q ≤ (q + x * q') * (q + y * q') := by
      nlinarith [mul_nonneg hx.1 hq', mul_nonneg hy.1 hq']
    calc (q * q' * |x - y|) / ((q + x * q') * (q + y * q'))
        ≤ (q * q' * |x - y|) / (q * q) :=
          div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hq.le hq') (abs_nonneg _))
            (mul_pos hq hq) hden_ge
      _ = (q' / q) * |x - y| := by field_simp [hq.ne']
      _ ≤ 1 * |x - y| := mul_le_mul_of_nonneg_right ((div_le_one hq).mpr hq_le) (abs_nonneg _)
      _ = |x - y| := one_mul _
  have hf₁_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |f₁ x| ≤ 1 := fun x hx ↦ by
    have hdx : 0 < q + x * q' := add_pos_of_pos_of_nonneg hq (mul_nonneg hx.1 hq')
    rw [abs_of_pos (div_pos hq hdx), div_le_one hdx]
    linarith [mul_nonneg hx.1 hq']
  have hf₂_lip : LipschitzOnWith 2 f₂ (Icc 0 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hdx : 0 < (q + p) + x * (q' + p') :=
      add_pos_of_pos_of_nonneg hQ_pos (mul_nonneg hx.1 hQp_nn)
    have hdy : 0 < (q + p) + y * (q' + p') :=
      add_pos_of_pos_of_nonneg hQ_pos (mul_nonneg hy.1 hQp_nn)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
    have hsub : f₂ x - f₂ y =
        ((q + q') * ((q + p) - (q' + p')) * (x - y)) /
          (((q + p) + x * (q' + p')) * ((q + p) + y * (q' + p'))) := by
      dsimp only [f₂]
      rw [div_sub_div _ _ hdx.ne' hdy.ne']
      congr 1; ring
    have hqq'_nn : 0 ≤ q + q' := add_nonneg hq.le hq'
    rw [hsub, abs_div, abs_mul, abs_mul, abs_of_nonneg hqq'_nn,
      abs_of_nonneg (sub_nonneg.mpr hQ_le), abs_of_pos (mul_pos hdx hdy)]
    have hden_ge : (q + p) * (q + p) ≤ ((q + p) + x * (q' + p')) * ((q + p) + y * (q' + p')) := by
      nlinarith [mul_nonneg hx.1 hQp_nn, mul_nonneg hy.1 hQp_nn]
    have hnum_le : (q + q') * ((q + p) - (q' + p')) ≤ 2 * (q + p) * (q + p) := by
      have h1 : q + q' ≤ 2 * (q + p) := by linarith
      have h2 : (q + p) - (q' + p') ≤ q + p := by linarith
      nlinarith
    calc ((q + q') * ((q + p) - (q' + p')) * |x - y|) /
            (((q + p) + x * (q' + p')) * ((q + p) + y * (q' + p')))
        ≤ ((q + q') * ((q + p) - (q' + p')) * |x - y|) / ((q + p) * (q + p)) :=
          div_le_div_of_nonneg_left
            (mul_nonneg (mul_nonneg hqq'_nn (sub_nonneg.mpr hQ_le)) (abs_nonneg _))
            (mul_pos hQ_pos hQ_pos) hden_ge
      _ ≤ (2 * (q + p) * (q + p) * |x - y|) / ((q + p) * (q + p)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum_le (abs_nonneg _))
            (mul_pos hQ_pos hQ_pos).le
      _ = 2 * |x - y| := by field_simp [hQ_pos.ne']
  have hf₂_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |f₂ x| ≤ 4 := fun x hx ↦ by
    have hdx : 0 < (q + p) + x * (q' + p') :=
      add_pos_of_pos_of_nonneg hQ_pos (mul_nonneg hx.1 hQp_nn)
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (by linarith [hx.1]) (add_nonneg hq.le hq'))
      hdx.le), div_le_iff₀ hdx]
    have h1x : 1 + x ≤ 2 := by linarith [hx.2]
    have hqq' : q + q' ≤ 2 * q := by linarith
    have hnum : (1 + x) * (q + q') ≤ 4 * q := by nlinarith
    have hden : q ≤ (q + p) + x * (q' + p') := by nlinarith [mul_nonneg hx.1 hQp_nn]
    linarith
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [cylinderJacobian_eq_mul ha hx.1, cylinderJacobian_eq_mul ha hy.1,
    Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
  have hf₁_d := hf₁_lip.dist_le_mul x hx y hy
  have hf₂_d := hf₂_lip.dist_le_mul x hx y hy
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hf₁_d
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat] at hf₂_d
  have hsplit : f₁ x * f₂ x - f₁ y * f₂ y = f₁ x * (f₂ x - f₂ y) + (f₁ x - f₁ y) * f₂ y := by ring
  calc |f₁ x * f₂ x - f₁ y * f₂ y|
      ≤ |f₁ x * (f₂ x - f₂ y)| + |(f₁ x - f₁ y) * f₂ y| := by rw [hsplit]; exact abs_add_le _ _
    _ = |f₁ x| * |f₂ x - f₂ y| + |f₁ x - f₁ y| * |f₂ y| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * (2 * |x - y|) + |x - y| * 4 :=
        add_le_add (mul_le_mul (hf₁_bdd x hx) hf₂_d (abs_nonneg _) zero_le_one)
          (mul_le_mul hf₁_d (hf₂_bdd y hy) (abs_nonneg _) (abs_nonneg _))
    _ = 6 * |x - y| := by ring

private lemma hasDerivWithinAt_cylinderParamEval_Ioo {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (cylinderParamEval a n)
      ((-1 : ℝ) ^ n / ((cfDenSeq a n : ℝ) + x * (cfDenPrev a n : ℝ)) ^ 2) (Ioo 0 1) x := by
  have hq : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hq' : (0 : ℝ) ≤ cfDenPrev a n := Nat.cast_nonneg _
  have hden : (cfDenSeq a n : ℝ) + x * cfDenPrev a n ≠ 0 :=
    (add_pos_of_pos_of_nonneg hq (mul_nonneg hx.1.le hq')).ne'
  have hnum_d : HasDerivAt (fun t : ℝ ↦ (cfNumSeqInt 0 a n : ℝ) + t * cfNumZeroPrev a n)
      (cfNumZeroPrev a n : ℝ) x := by
    simpa only [one_mul] using
      ((hasDerivAt_id' x).mul_const (cfNumZeroPrev a n : ℝ)).const_add (cfNumSeqInt 0 a n : ℝ)
  have hden_d : HasDerivAt (fun t : ℝ ↦ (cfDenSeq a n : ℝ) + t * cfDenPrev a n)
      (cfDenPrev a n : ℝ) x := by
    simpa only [one_mul] using
      ((hasDerivAt_id' x).mul_const (cfDenPrev a n : ℝ)).const_add (cfDenSeq a n : ℝ)
  have hdiv := hnum_d.div hden_d hden
  have hcas : (cfNumZeroPrev a n : ℝ) * ((cfDenSeq a n : ℝ) + x * cfDenPrev a n) -
      ((cfNumSeqInt 0 a n : ℝ) + x * cfNumZeroPrev a n) * cfDenPrev a n = (-1 : ℝ) ^ n := by
    have hc : (cfNumZeroPrev a n : ℝ) * cfDenSeq a n -
        (cfNumSeqInt 0 a n : ℝ) * cfDenPrev a n = (-1 : ℝ) ^ n := by
      exact_mod_cast cfNumZeroPrev_mul_cfDenSeq_sub a n
    linear_combination hc
  have hfun : cylinderParamEval a n = fun t : ℝ ↦
      ((cfNumSeqInt 0 a n : ℝ) + t * cfNumZeroPrev a n) /
        ((cfDenSeq a n : ℝ) + t * cfDenPrev a n) :=
    funext (cylinderParamEval_def a n)
  rw [hfun]
  convert hdiv.hasDerivWithinAt using 1
  rw [hcas]

private lemma gaussMeasure_real_cylinder_inter_preimage_eq {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (k : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    gaussMeasure.real (cylinder a n ∩ gaussMap^[n + k] ⁻¹' B) =
      volume.real (cylinder a n) *
        ∫ x in gaussMap^[k] ⁻¹' B, cylinderJacobian a n x ∂gaussMeasure := by
  have hmeas_cyl : MeasurableSet (cylinder a n) := measurableSet_cylinder a n
  have hmeas_pre : MeasurableSet (gaussMap^[n + k] ⁻¹' B) :=
    hB.preimage (measurable_gaussMap.iterate (n + k))
  have hmeas_k : MeasurableSet (gaussMap^[k] ⁻¹' B) :=
    hB.preimage (measurable_gaussMap.iterate k)
  have hsub_Icc : cylinder a n ∩ gaussMap^[n + k] ⁻¹' B ⊆ Icc (0 : ℝ) 1 :=
    inter_subset_left.trans (cylinder_subset_Icc_zero_one ha)
  have hae_cyl : (cylinder a n : Set ℝ) =ᵐ[volume] openCylinder a n := by
    rw [cylinder_def, openCylinder_def]
    split_ifs <;> [exact Ioo_ae_eq_Ico.symm; exact Ioo_ae_eq_Ioc.symm]
  have hae_inter : (cylinder a n ∩ gaussMap^[n + k] ⁻¹' B : Set ℝ) =ᵐ[volume]
      openCylinder a n ∩ gaussMap^[n + k] ⁻¹' B :=
    hae_cyl.inter EventuallyEqSet.rfl
  let F : ℝ → ℝ := fun y ↦ (gaussMap^[n + k] ⁻¹' B).indicator (genGaussDensity 1) y
  have hvol_eq : volume.real (cylinder a n) =
      1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) := by
    rw [measureReal_def, volume_cylinder ha, ENNReal.toReal_ofReal (by positivity)]
  have hvol_pos : 0 < volume.real (cylinder a n) := by
    rw [hvol_eq]
    have hq : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
    have hqp : (0 : ℝ) ≤ cfDenPrev a n := Nat.cast_nonneg _
    positivity
  have hL : gaussMeasure.real (cylinder a n ∩ gaussMap^[n + k] ⁻¹' B) =
      ∫ y in openCylinder a n, F y := by
    rw [gaussMeasure_def, genGaussMeasure_real_apply zero_lt_one (hmeas_cyl.inter hmeas_pre),
      inter_eq_left.mpr hsub_Icc, setIntegral_congr_set hae_inter,
      ← setIntegral_indicator hmeas_pre]
  have himg : openCylinder a n = cylinderParamEval a n '' Ioo 0 1 := openCylinder_eq_image ha
  have hinj : InjOn (cylinderParamEval a n) (Ioo (0 : ℝ) 1) :=
    (injOn_cylinderParamEval ha).mono fun _ hx ↦ hx.1.le
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (cylinderParamEval a n)
      ((-1 : ℝ) ^ n / ((cfDenSeq a n : ℝ) + x * (cfDenPrev a n : ℝ)) ^ 2) (Ioo 0 1) x :=
    fun _ hx ↦ hasDerivWithinAt_cylinderParamEval_Ioo ha hx
  have hR_int :
      (∫ x in gaussMap^[k] ⁻¹' B, cylinderJacobian a n x ∂gaussMeasure) =
        (volume.real (cylinder a n))⁻¹ *
          ∫ x in Ioo (0 : ℝ) 1,
            |(-1 : ℝ) ^ n / ((cfDenSeq a n : ℝ) + x * (cfDenPrev a n : ℝ)) ^ 2| •
              F (cylinderParamEval a n x) := by
    rw [gaussMeasure_def, setIntegral_genGaussMeasure_real zero_lt_one hmeas_k,
      inter_comm (gaussMap^[k] ⁻¹' B) (Icc 0 1), ← setIntegral_indicator hmeas_k,
      ← setIntegral_congr_set Ioo_ae_eq_Icc, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hmap : gaussMap^[n + k] (cylinderParamEval a n x) = gaussMap^[k] x := by
      rw [Nat.add_comm n k, Function.iterate_add_apply,
        (cfDigit_eq_of_cylinderParamEval ha hx.1.le hx.2 (Or.inr (Or.inl hx.1))).1]
    have hq : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
    have hqp : (0 : ℝ) ≤ cfDenPrev a n := Nat.cast_nonneg _
    have hden_pos : 0 < (cfDenSeq a n : ℝ) + x * (cfDenPrev a n : ℝ) :=
      add_pos_of_pos_of_nonneg hq (mul_nonneg hx.1.le hqp)
    have habs : |(-1 : ℝ) ^ n / ((cfDenSeq a n : ℝ) + x * (cfDenPrev a n : ℝ)) ^ 2| =
        1 / ((cfDenSeq a n : ℝ) + x * (cfDenPrev a n : ℝ)) ^ 2 := by
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (sq_pos_of_pos hden_pos)]
    have hmem : cylinderParamEval a n x ∈ Icc (0 : ℝ) 1 :=
      closedCylinder_subset_Icc_zero_one ha
        (openCylinder_subset_closedCylinder a n (himg ▸ mem_image_of_mem _ hx))
    have h1p : 0 < 1 + cylinderParamEval a n x := by linarith [hmem.1]
    have h1x : 0 < 1 + x := by linarith [hx.1]
    by_cases hkx : gaussMap^[k] x ∈ B
    · have hkx1 : x ∈ gaussMap^[k] ⁻¹' B := hkx
      have hkx2 : cylinderParamEval a n x ∈ gaussMap^[n + k] ⁻¹' B := by
        rw [mem_preimage, hmap]; exact hkx
      simp only [F, Set.indicator, hkx1, hkx2, ↓reduceIte, smul_eq_mul, habs]
      rw [genGaussDensity_def, genGaussDensity_def, cylinderJacobian_def, hvol_eq]
      have hqqp : (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ) ≠ 0 :=
        (add_pos_of_pos_of_nonneg hq hqp).ne'
      field_simp [hden_pos.ne', h1p.ne', h1x.ne', hq.ne', hqqp]
    · have hkx1 : x ∉ gaussMap^[k] ⁻¹' B := hkx
      have hkx2 : cylinderParamEval a n x ∉ gaussMap^[n + k] ⁻¹' B := by
        rw [mem_preimage, hmap]; exact hkx
      simp only [F, Set.indicator, hkx1, hkx2, ↓reduceIte, smul_eq_mul, mul_zero]
  rw [hL, himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj, hR_int,
    ← mul_assoc, mul_inv_cancel₀ hvol_pos.ne', one_mul]

/-- **Exponential $\psi$-mixing of continued-fraction cylinders**: for every cylinder
`cylinder a n` (`1 ≤ a j` for `1 ≤ j ≤ n`), every `k : ℕ`, and every Borel set `B`,
`|gaussMeasure.real (cylinder a n ∩ gaussMap^[n + k] ⁻¹' B) -
  gaussMeasure.real (cylinder a n) * gaussMeasure.real B| ≤
  12 * (23 / 24) ^ k * gaussMeasure.real (cylinder a n) * gaussMeasure.real B`. -/
theorem abs_gaussMeasure_real_cylinder_inter_preimage_sub_le {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (k : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    |gaussMeasure.real (cylinder a n ∩ gaussMap^[n + k] ⁻¹' B) -
        gaussMeasure.real (cylinder a n) * gaussMeasure.real B| ≤
      12 * (23 / 24 : ℝ) ^ k * gaussMeasure.real (cylinder a n) * gaussMeasure.real B := by
  have h_inter := gaussMeasure_real_cylinder_inter_preimage_eq ha k hB
  have h_cyl : gaussMeasure.real (cylinder a n) =
      volume.real (cylinder a n) * ∫ x, cylinderJacobian a n x ∂gaussMeasure := by
    have h0 := gaussMeasure_real_cylinder_inter_preimage_eq ha 0 MeasurableSet.univ
    simpa only [preimage_univ, inter_univ, setIntegral_univ] using h0
  have hcor := abs_setIntegral_preimage_iterate_genGaussMap_measure_sub_le (N := 1) le_rfl k hB
    (lipschitzOnWith_cylinderJacobian ha)
  have hm : (genGaussMap (1 : ℕ) : ℝ → ℝ) = gaussMap := by
    ext x; rw [Nat.cast_one, gaussMap_def]
  have hμ : genGaussMeasure (1 : ℕ) = gaussMeasure := by
    rw [Nat.cast_one, gaussMeasure_def]
  rw [hm, hμ, genKuzminRate_one] at hcor
  have hvol_le : volume.real (cylinder a n) ≤ 2 * gaussMeasure.real (cylinder a n) := by
    rw [gaussMeasure_def, genGaussMeasure_real_apply zero_lt_one (measurableSet_cylinder a n),
      inter_eq_left.mpr (cylinder_subset_Icc_zero_one ha)]
    have hdens_ge : ∀ y ∈ Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ genGaussDensity 1 y := fun y hy ↦ by
      rw [genGaussDensity_def, genGaussNormConst_one]
      have hlog_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have h1y : (1 + y) ≤ 2 := by linarith [hy.2]
      have h1y_pos : 0 < 1 + y := by linarith [hy.1]
      rw [le_div_iff₀ h1y_pos]
      calc (1 / 2 : ℝ) * (1 + y) ≤ (1 / 2 : ℝ) * 2 := by linarith
        _ = 1 := by norm_num
        _ ≤ (Real.log 2)⁻¹ := (one_le_inv₀ hlog_pos).mpr hlog_lt.le
    have hmono : ∫ _ in cylinder a n, (1 / 2 : ℝ) ≤ ∫ y in cylinder a n, genGaussDensity 1 y :=
      setIntegral_mono_on
        (integrableOn_const (measure_mono (cylinder_subset_Icc_zero_one ha) |>.trans_lt
          measure_Icc_lt_top).ne)
        ((integrableOn_genGaussDensity_unit zero_lt_one).mono_set (cylinder_subset_Icc_zero_one ha))
        (measurableSet_cylinder a n) fun y hy ↦ hdens_ge y (cylinder_subset_Icc_zero_one ha hy)
    rw [setIntegral_const, smul_eq_mul, mul_one_div] at hmono
    linarith
  calc |gaussMeasure.real (cylinder a n ∩ gaussMap^[n + k] ⁻¹' B) -
          gaussMeasure.real (cylinder a n) * gaussMeasure.real B|
      = volume.real (cylinder a n) *
          |(∫ x in gaussMap^[k] ⁻¹' B, cylinderJacobian a n x ∂gaussMeasure) -
            gaussMeasure.real B * ∫ x, cylinderJacobian a n x ∂gaussMeasure| := by
        rw [h_inter, h_cyl,
          show volume.real (cylinder a n) *
              (∫ x in gaussMap^[k] ⁻¹' B, cylinderJacobian a n x ∂gaussMeasure) -
              (volume.real (cylinder a n) * ∫ x, cylinderJacobian a n x ∂gaussMeasure) *
                gaussMeasure.real B =
            volume.real (cylinder a n) *
              ((∫ x in gaussMap^[k] ⁻¹' B, cylinderJacobian a n x ∂gaussMeasure) -
                gaussMeasure.real B * ∫ x, cylinderJacobian a n x ∂gaussMeasure) by ring,
          abs_mul, abs_of_nonneg measureReal_nonneg]
    _ ≤ volume.real (cylinder a n) * ((23 / 24 : ℝ) ^ k * (6 : ℝ) * gaussMeasure.real B) :=
        mul_le_mul_of_nonneg_left (by simpa using hcor) measureReal_nonneg
    _ ≤ (2 * gaussMeasure.real (cylinder a n)) *
          ((23 / 24 : ℝ) ^ k * 6 * gaussMeasure.real B) :=
        mul_le_mul_of_nonneg_right hvol_le (by positivity)
    _ = 12 * (23 / 24 : ℝ) ^ k * gaussMeasure.real (cylinder a n) * gaussMeasure.real B := by ring

/-- **Exponential $\psi$-mixing on the finite-horizon $\sigma$-algebra $\mathcal{F}_0^n$**: for
every `n k : ℕ`, every event `A` measurable with respect to `digitSigmaAlgebra n`, and every
Borel set `B`,
`|gaussMeasure.real (A ∩ gaussMap^[n + k] ⁻¹' B) - gaussMeasure.real A * gaussMeasure.real B| ≤
  12 * (23 / 24) ^ k * gaussMeasure.real A * gaussMeasure.real B`. -/
theorem abs_gaussMeasure_real_digitSigmaAlgebra_inter_preimage_sub_le (n k : ℕ) {A B : Set ℝ}
    (hA : MeasurableSet[digitSigmaAlgebra n] A) (hB : MeasurableSet B) :
    |gaussMeasure.real (A ∩ gaussMap^[n + k] ⁻¹' B) -
        gaussMeasure.real A * gaussMeasure.real B| ≤
      12 * (23 / 24 : ℝ) ^ k * gaussMeasure.real A * gaussMeasure.real B := by
  obtain ⟨T, rfl⟩ := (measurableSet_digitSigmaAlgebra_iff n A).mp hA
  let E : Set ℝ := gaussMap^[n + k] ⁻¹' B
  have hE : MeasurableSet E := hB.preimage (measurable_gaussMap.iterate (n + k))
  let term : T → ℝ := fun w ↦
    gaussMeasure.real (digitAtom n w.1 ∩ E) -
      gaussMeasure.real (digitAtom n w.1) * gaussMeasure.real B
  have h_union_eq : (⋃ w ∈ T, digitAtom n w) = ⋃ w : T, digitAtom n w.1 := by
    ext x; simp
  have h_inter_eq : (⋃ w ∈ T, digitAtom n w) ∩ E = ⋃ w : T, (digitAtom n w.1 ∩ E) := by
    ext x; simp [and_comm]
  have hsum_A : HasSum (fun w : T ↦ gaussMeasure.real (digitAtom n w.1))
      (gaussMeasure.real (⋃ w ∈ T, digitAtom n w)) := by
    rw [h_union_eq]
    exact hasSum_measureReal_iUnion
      (fun _ _ hne ↦ pairwise_disjoint_digitAtom n (Subtype.coe_ne_coe.mpr hne))
      (fun w ↦ measurableSet_digitAtom n w.1)
  have hsum_AE : HasSum (fun w : T ↦ gaussMeasure.real (digitAtom n w.1 ∩ E))
      (gaussMeasure.real ((⋃ w ∈ T, digitAtom n w) ∩ E)) := by
    rw [h_inter_eq]
    exact hasSum_measureReal_iUnion
      (fun _ _ hne ↦ (pairwise_disjoint_digitAtom n (Subtype.coe_ne_coe.mpr hne)).mono
        inter_subset_left inter_subset_left)
      (fun w ↦ (measurableSet_digitAtom n w.1).inter hE)
  have hsum_diff : HasSum term
      (gaussMeasure.real ((⋃ w ∈ T, digitAtom n w) ∩ E) -
        gaussMeasure.real (⋃ w ∈ T, digitAtom n w) * gaussMeasure.real B) :=
    hsum_AE.sub (hsum_A.mul_right (gaussMeasure.real B))
  have hterm_le : ∀ w : T, |term w| ≤
      (12 * (23 / 24 : ℝ) ^ k * gaussMeasure.real B) * gaussMeasure.real (digitAtom n w.1) := by
    intro w
    by_cases hw : ∀ i : Fin n, 1 ≤ w.1 i
    · have h1 : gaussMeasure.real (digitAtom n w.1 ∩ E) =
          gaussMeasure.real (cylinder (wordToSeq w.1) n ∩ E) := by
        simp only [measureReal_def, gaussMeasure_digitAtom_eq_cylinder hw E]
      have h2 : gaussMeasure.real (digitAtom n w.1) =
          gaussMeasure.real (cylinder (wordToSeq w.1) n) := by
        have h := gaussMeasure_digitAtom_eq_cylinder hw univ
        simpa only [inter_univ, measureReal_def] using congrArg ENNReal.toReal h
      rw [show term w = gaussMeasure.real (cylinder (wordToSeq w.1) n ∩ E) -
          gaussMeasure.real (cylinder (wordToSeq w.1) n) * gaussMeasure.real B by
        dsimp only [term]; rw [h1, h2]]
      rw [h2]
      calc |gaussMeasure.real (cylinder (wordToSeq w.1) n ∩ E) -
              gaussMeasure.real (cylinder (wordToSeq w.1) n) * gaussMeasure.real B|
          ≤ 12 * (23 / 24 : ℝ) ^ k * gaussMeasure.real (cylinder (wordToSeq w.1) n) *
              gaussMeasure.real B :=
            abs_gaussMeasure_real_cylinder_inter_preimage_sub_le
              (fun j _ _ ↦ wordToSeq_pos hw j) k hB
        _ = (12 * (23 / 24 : ℝ) ^ k * gaussMeasure.real B) *
              gaussMeasure.real (cylinder (wordToSeq w.1) n) := by ring
    · push Not at hw
      have hw0 : ∃ i : Fin n, w.1 i = 0 := let ⟨i, hi⟩ := hw; ⟨i, by omega⟩
      have hzero : gaussMeasure (digitAtom n w.1) = 0 :=
        gaussMeasure_digitAtom_eq_zero_of_exists_zero hw0
      have hzero_inter : gaussMeasure (digitAtom n w.1 ∩ E) = 0 :=
        measure_mono_null inter_subset_left hzero
      simp [term, measureReal_def, hzero, hzero_inter]
  have hsum_maj : HasSum
      (fun w : T ↦ (12 * (23 / 24 : ℝ) ^ k * gaussMeasure.real B) *
        gaussMeasure.real (digitAtom n w.1))
      ((12 * (23 / 24 : ℝ) ^ k * gaussMeasure.real B) *
        gaussMeasure.real (⋃ w ∈ T, digitAtom n w)) :=
    hsum_A.mul_left _
  have hsum_abs : Summable (fun w : T ↦ |term w|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le hsum_maj.summable
  calc |gaussMeasure.real ((⋃ w ∈ T, digitAtom n w) ∩ E) -
          gaussMeasure.real (⋃ w ∈ T, digitAtom n w) * gaussMeasure.real B|
      = ‖∑' w : T, term w‖ := by rw [hsum_diff.tsum_eq, Real.norm_eq_abs]
    _ ≤ ∑' w : T, ‖term w‖ :=
        norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hsum_abs)
    _ ≤ ∑' w : T, (12 * (23 / 24 : ℝ) ^ k * gaussMeasure.real B) *
          gaussMeasure.real (digitAtom n w.1) := by
        simpa only [Real.norm_eq_abs] using hsum_abs.tsum_le_tsum hterm_le hsum_maj.summable
    _ = 12 * (23 / 24 : ℝ) ^ k * gaussMeasure.real (⋃ w ∈ T, digitAtom n w) *
          gaussMeasure.real B := by rw [hsum_maj.tsum_eq]; ring

end CylinderPsiMixing

/-! ### 3. Tail-$\sigma$-Algebra Total-Variation Convergence (`[IK, p. 166]`) -/

section TailSigmaAlgebraTV

/-- The tail partial-quotient $\sigma$-algebra $\mathcal{F}_n^\infty$ generated by the digits
`cfDigit · m` for all `m ≥ n`. -/
@[instance_reducible]
noncomputable def tailSigmaAlgebra (n : ℕ) : MeasurableSpace ℝ :=
  ⨆ m : ℕ, MeasurableSpace.comap (fun x : ℝ ↦ cfDigit x (n + m)) inferInstance

/-- Definitional unfolding of `GenContFract.tailSigmaAlgebra`. -/
theorem tailSigmaAlgebra_def (n : ℕ) :
    tailSigmaAlgebra n =
      ⨆ m : ℕ, MeasurableSpace.comap (fun x : ℝ ↦ cfDigit x (n + m)) inferInstance := rfl

/-- Antitonicity of `tailSigmaAlgebra`: larger indices `n` yield smaller tail $\sigma$-algebras. -/
theorem tailSigmaAlgebra_antitone : Antitone tailSigmaAlgebra := by
  intro m n hmn
  rw [tailSigmaAlgebra_def, tailSigmaAlgebra_def, iSup_le_iff]
  intro k
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.add_assoc]
  exact le_iSup
    (fun j ↦ MeasurableSpace.comap (fun x : ℝ ↦ cfDigit x (m + j)) inferInstance) (d + k)

/-- Every `tailSigmaAlgebra n` is a sub-$\sigma$-algebra of the Borel $\sigma$-algebra on `ℝ`. -/
theorem tailSigmaAlgebra_le (n : ℕ) :
    tailSigmaAlgebra n ≤ (inferInstance : MeasurableSpace ℝ) := by
  rw [tailSigmaAlgebra_def, iSup_le_iff]
  intro m
  exact (measurable_cfDigit (n + m)).comap_le (m₁ := (inferInstance : MeasurableSpace ℝ))

/-- Every tail event in `tailSigmaAlgebra n` pulls back from a Borel set along
`gaussMap^[n - 1]`. -/
theorem tailSigmaAlgebra_le_comap_iterate_gaussMap (n : ℕ) :
    tailSigmaAlgebra n ≤ MeasurableSpace.comap (gaussMap^[n - 1]) inferInstance := by
  rw [tailSigmaAlgebra_def, iSup_le_iff]
  intro m
  rcases n with _ | k
  · simp only [zero_tsub, Function.iterate_zero, MeasurableSpace.comap_id, zero_add]
    exact (measurable_cfDigit m).comap_le (m₁ := inferInstance)
  · have h_comp : (fun x : ℝ ↦ cfDigit x (k + 1 + m)) =
        (fun y : ℝ ↦ cfDigit y (m + 1)) ∘ (gaussMap^[k]) := by
      ext x
      simp only [Function.comp_def, cfDigit_succ]
      rw [show k + 1 + m = (k + m) + 1 by omega, cfDigit_succ,
        ← Function.iterate_add_apply gaussMap m k, Nat.add_comm m k]
    rw [Nat.add_sub_cancel, h_comp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_cfDigit (m + 1)).comap_le

private lemma bernstein_real_lipschitzOnWith (m k : ℕ) :
    ∃ L : ℝ≥0, LipschitzOnWith L
      (fun x : ℝ ↦ (m.choose k : ℝ) * x ^ k * (1 - x) ^ (m - k)) (Icc 0 1) := by
  have hpow_lip : ∀ d : ℕ, LipschitzOnWith (d : ℝ≥0) (fun x : ℝ ↦ x ^ d) (Icc 0 1) := by
    intro d
    induction d with
    | zero =>
      rw [lipschitzOnWith_iff_dist_le_mul]
      simp
    | succ d ih =>
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro x hx y hy
      have hsplit : x ^ (d + 1) - y ^ (d + 1) = x * (x ^ d - y ^ d) + (x - y) * y ^ d := by ring
      have ih_d := ih.dist_le_mul x hx y hy
      rw [Real.dist_eq, Real.dist_eq] at ih_d ⊢
      have h1 : |x| ≤ 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
      have h2 : |y ^ d| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg hy.1 d)]
        exact pow_le_one₀ hy.1 hy.2
      calc |x ^ (d + 1) - y ^ (d + 1)|
          ≤ |x * (x ^ d - y ^ d)| + |(x - y) * y ^ d| := by rw [hsplit]; exact abs_add_le _ _
        _ = |x| * |x ^ d - y ^ d| + |x - y| * |y ^ d| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * ((d : ℝ) * |x - y|) + |x - y| * 1 :=
            add_le_add (mul_le_mul h1 ih_d (abs_nonneg _) zero_le_one)
              (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
        _ = (((d + 1 : ℕ) : ℝ≥0) : ℝ) * |x - y| := by push_cast; ring
  have hcomp_lip :
      LipschitzOnWith ((m - k : ℕ) : ℝ≥0) (fun x : ℝ ↦ (1 - x) ^ (m - k)) (Icc 0 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hx' : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hy' : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hd := (hpow_lip (m - k)).dist_le_mul (1 - x) hx' (1 - y) hy'
    rw [Real.dist_eq, Real.dist_eq] at hd ⊢
    rwa [show 1 - x - (1 - y) = -(x - y) by ring, abs_neg] at hd
  let f₁ : ℝ → ℝ := fun x ↦ x ^ k
  let f₂ : ℝ → ℝ := fun x ↦ (1 - x) ^ (m - k)
  have hf_mul :
      LipschitzOnWith ((k : ℝ≥0) + ((m - k : ℕ) : ℝ≥0)) (fun x : ℝ ↦ f₁ x * f₂ x) (Icc 0 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have h1 : |f₁ x| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hx.1 k)]; exact pow_le_one₀ hx.1 hx.2
    have h2 : |f₂ y| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg (by linarith [hy.2]) (m - k))]
      exact pow_le_one₀ (by linarith [hy.2]) (by linarith [hy.1])
    have hd1 := (hpow_lip k).dist_le_mul x hx y hy
    have hd2 := hcomp_lip.dist_le_mul x hx y hy
    rw [Real.dist_eq, Real.dist_eq] at hd1 hd2 ⊢
    have hsplit : f₁ x * f₂ x - f₁ y * f₂ y = f₁ x * (f₂ x - f₂ y) + (f₁ x - f₁ y) * f₂ y := by ring
    calc |f₁ x * f₂ x - f₁ y * f₂ y|
        ≤ |f₁ x| * |f₂ x - f₂ y| + |f₁ x - f₁ y| * |f₂ y| := by
          rw [hsplit, ← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 * (((m - k : ℕ) : ℝ) * |x - y|) + ((k : ℝ) * |x - y|) * 1 :=
          add_le_add (mul_le_mul h1 hd2 (abs_nonneg _) zero_le_one)
            (mul_le_mul hd1 h2 (abs_nonneg _) (by positivity))
      _ = (((k : ℝ≥0) + ((m - k : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) * |x - y| := by
          simp only [NNReal.coe_add, NNReal.coe_natCast]; ring
  refine ⟨(m.choose k : ℝ≥0) * ((k : ℝ≥0) + ((m - k : ℕ) : ℝ≥0)), ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hd := hf_mul.dist_le_mul x hx y hy
  rw [Real.dist_eq, Real.dist_eq] at hd ⊢
  have heq : (m.choose k : ℝ) * x ^ k * (1 - x) ^ (m - k) -
      (m.choose k : ℝ) * y ^ k * (1 - y) ^ (m - k) =
      (m.choose k : ℝ) * (f₁ x * f₂ x - f₁ y * f₂ y) := by dsimp only [f₁, f₂]; ring
  rw [heq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  calc (m.choose k : ℝ) * |f₁ x * f₂ x - f₁ y * f₂ y|
      ≤ (m.choose k : ℝ) * ((((k : ℝ≥0) + ((m - k : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) * |x - y|) :=
        mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
    _ = (((m.choose k : ℝ≥0) * ((k : ℝ≥0) + ((m - k : ℕ) : ℝ≥0)) : ℝ≥0) : ℝ) *
          |x - y| := by
        simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast]; ring

private lemma exists_lipschitzOnWith_integral_abs_sub_lt {g : ℝ → ℝ}
    (hg : Integrable g gaussMeasure) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℝ≥0) (u : ℝ → ℝ), LipschitzOnWith K u (Icc 0 1) ∧
      (∫ x, |g x - u x| ∂gaussMeasure) < ε := by
  obtain ⟨v, hv_int, hv_mem⟩ :=
    hg.exists_boundedContinuous_integral_sub_le (by positivity : 0 < ε / 2)
  let vI : C(I, ℝ) := v.toContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hbern := (ContinuousMap.tendsto_iff_tendstoUniformly.mp
    (bernsteinApproximation_uniform vI))
  rw [Metric.tendstoUniformly_iff] at hbern
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hbern (ε / 4) (by positivity))
  have hm' := hm m le_rfl
  let coeff : Fin (m + 1) → ℝ := fun k ↦ vI (bernstein.z k)
  let u : ℝ → ℝ := fun x ↦
    ∑ k : Fin (m + 1), coeff k * ((m.choose k.1 : ℝ) * x ^ k.1 * (1 - x) ^ (m - k.1))
  have hu_eq : ∀ x ∈ Icc (0 : ℝ) 1, |u x - v x| < ε / 4 := fun x hx ↦ by
    let xI : I := ⟨x, hx⟩
    have h1 : u x = bernsteinApproximation m vI xI := by
      rw [bernsteinApproximation.apply]
      dsimp only [u]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_eq_mul, bernstein_apply, mul_comm (coeff k)]
    have h2 : vI xI = v x := rfl
    rw [h1, ← h2, ← Real.dist_eq, dist_comm]
    exact hm' xI
  have hu_lip : ∃ K : ℝ≥0, LipschitzOnWith K u (Icc 0 1) := by
    choose L hL using fun k : Fin (m + 1) ↦ bernstein_real_lipschitzOnWith m k.1
    refine ⟨∑ k : Fin (m + 1), Real.toNNReal |coeff k| * L k, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq]
    dsimp only [u]
    rw [← Finset.sum_sub_distrib]
    calc |∑ k : Fin (m + 1), (coeff k * ((m.choose k.1 : ℝ) * x ^ k.1 * (1 - x) ^ (m - k.1)) -
            coeff k * ((m.choose k.1 : ℝ) * y ^ k.1 * (1 - y) ^ (m - k.1)))|
        ≤ ∑ k : Fin (m + 1), |coeff k * ((m.choose k.1 : ℝ) * x ^ k.1 * (1 - x) ^ (m - k.1)) -
            coeff k * ((m.choose k.1 : ℝ) * y ^ k.1 * (1 - y) ^ (m - k.1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (m + 1), (|coeff k| * (L k : ℝ)) * |x - y| := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hk_d : |(m.choose k.1 : ℝ) * x ^ k.1 * (1 - x) ^ (m - k.1) -
              (m.choose k.1 : ℝ) * y ^ k.1 * (1 - y) ^ (m - k.1)| ≤ (L k : ℝ) * |x - y| := by
            simpa only [Real.dist_eq] using (hL k).dist_le_mul x hx y hy
          rw [← mul_sub, abs_mul]
          calc |coeff k| * |(m.choose k.1 : ℝ) * x ^ k.1 * (1 - x) ^ (m - k.1) -
                  (m.choose k.1 : ℝ) * y ^ k.1 * (1 - y) ^ (m - k.1)|
              ≤ |coeff k| * ((L k : ℝ) * |x - y|) :=
                mul_le_mul_of_nonneg_left hk_d (abs_nonneg _)
            _ = (|coeff k| * (L k : ℝ)) * |x - y| := by ring
      _ = ((∑ k : Fin (m + 1), Real.toNNReal |coeff k| * L k : ℝ≥0) : ℝ) * |x - y| := by
          rw [← Finset.sum_mul]
          push_cast
          simp_rw [Real.coe_toNNReal _ (abs_nonneg _)]
  obtain ⟨K, hK⟩ := hu_lip
  refine ⟨K, u, hK, ?_⟩
  have hu_cont : Continuous u := by unfold u; fun_prop
  have hu_int : Integrable u gaussMeasure := by
    rw [gaussMeasure_def]
    exact integrable_genGaussMeasure_of_continuousOn zero_lt_one hu_cont.continuousOn
  have hvu_int : Integrable (fun x ↦ |v x - u x|) gaussMeasure := (hv_mem.sub hu_int).abs
  have hgv_int : Integrable (fun x ↦ |g x - v x|) gaussMeasure := (hg.sub hv_mem).abs
  have hvu_le : ∫ x, |v x - u x| ∂gaussMeasure ≤ ε / 4 := by
    have hae : ∀ᵐ x ∂gaussMeasure, |v x - u x| ≤ ε / 4 := by
      have hae01 : ∀ᵐ x ∂gaussMeasure, x ∈ Icc (0 : ℝ) 1 := by
        rw [ae_iff]; exact gaussMeasure_compl_Icc
      filter_upwards [hae01] with x hx
      rw [abs_sub_comm]; exact (hu_eq x hx).le
    calc ∫ x, |v x - u x| ∂gaussMeasure
        ≤ ∫ _ : ℝ, (ε / 4 : ℝ) ∂gaussMeasure :=
          integral_mono_ae hvu_int (integrable_const _) hae
      _ = ε / 4 := by simp
  calc ∫ x, |g x - u x| ∂gaussMeasure
      ≤ ∫ x, (|g x - v x| + |v x - u x|) ∂gaussMeasure := by
        refine integral_mono (hg.sub hu_int).abs (hgv_int.add hvu_int) fun x ↦ ?_
        have h : g x - u x = (g x - v x) + (v x - u x) := by ring
        rw [h]; exact abs_add_le _ _
    _ = (∫ x, |g x - v x| ∂gaussMeasure) + ∫ x, |v x - u x| ∂gaussMeasure :=
        integral_add hgv_int hvu_int
    _ ≤ ε / 2 + ε / 4 := add_le_add (by simpa only [Real.norm_eq_abs] using hv_int) hvu_le
    _ < ε := by linarith

private lemma tendsto_measureReal_preimage_iterate_gaussMap_uniform {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ ≪ gaussMeasure) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ ⦃B : Set ℝ⦄, MeasurableSet B →
      |μ.real (gaussMap^[n] ⁻¹' B) - gaussMeasure.real B| < ε := by
  let g : ℝ → ℝ := fun x ↦ (μ.rnDeriv gaussMeasure x).toReal
  have hg_int : Integrable g gaussMeasure :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top μ univ))
  have hg_sum : ∫ x, g x ∂gaussMeasure = 1 := by
    rw [Measure.integral_toReal_rnDeriv hμ, probReal_univ]
  intro ε hε
  obtain ⟨K, u, hu_lip, hu_approx⟩ :=
    exists_lipschitzOnWith_integral_abs_sub_lt hg_int (by positivity : 0 < ε / 4)
  have hu_int : Integrable u gaussMeasure := by
    rw [gaussMeasure_def]
    exact integrable_genGaussMeasure_of_continuousOn zero_lt_one hu_lip.continuousOn
  have hpow : Tendsto (fun n : ℕ ↦ (23 / 24 : ℝ) ^ n * (K : ℝ)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const (K : ℝ)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow (ε / 4) (by positivity)
  refine ⟨N, fun n hn B hB ↦ ?_⟩
  have hpre : MeasurableSet (gaussMap^[n] ⁻¹' B) := hB.preimage (measurable_gaussMap.iterate n)
  have hμ_pre : μ.real (gaussMap^[n] ⁻¹' B) =
      ∫ x in gaussMap^[n] ⁻¹' B, g x ∂gaussMeasure :=
    (Measure.setIntegral_toReal_rnDeriv hμ (gaussMap^[n] ⁻¹' B)).symm
  have hνB_le : gaussMeasure.real B ≤ 1 :=
    (measureReal_mono (subset_univ B)).trans_eq probReal_univ
  have hcor :
      |(∫ y in gaussMap^[n] ⁻¹' B, u y ∂gaussMeasure) -
          gaussMeasure.real B * ∫ y, u y ∂gaussMeasure| ≤
        (23 / 24 : ℝ) ^ n * (K : ℝ) := by
    have h0 :=
      abs_setIntegral_preimage_iterate_genGaussMap_measure_sub_le (N := 1) le_rfl n hB hu_lip
    have hm : (genGaussMap (1 : ℕ) : ℝ → ℝ) = gaussMap := by
      ext x; rw [Nat.cast_one, gaussMap_def]
    have hμ1 : genGaussMeasure (1 : ℕ) = gaussMeasure := by
      rw [Nat.cast_one, gaussMeasure_def]
    rw [hm, hμ1, genKuzminRate_one] at h0
    refine h0.trans ?_
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hνB_le (mul_nonneg (pow_nonneg (by norm_num) n) K.coe_nonneg)
  have hpow_lt : (23 / 24 : ℝ) ^ n * (K : ℝ) < ε / 4 := by
    have hd := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
  have herr1 :
      |(∫ y in gaussMap^[n] ⁻¹' B, g y ∂gaussMeasure) -
          ∫ y in gaussMap^[n] ⁻¹' B, u y ∂gaussMeasure| ≤
        ∫ y, |g y - u y| ∂gaussMeasure := by
    rw [← integral_sub hg_int.integrableOn hu_int.integrableOn]
    exact abs_integral_le_integral_abs.trans
      (setIntegral_le_integral (hg_int.sub hu_int).abs (ae_of_all _ fun _ ↦ abs_nonneg _))
  have herr2 :
      |gaussMeasure.real B * (∫ y, u y ∂gaussMeasure) -
          gaussMeasure.real B * (∫ y, g y ∂gaussMeasure)| ≤
        ∫ y, |g y - u y| ∂gaussMeasure := by
    rw [← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg, abs_sub_comm]
    calc gaussMeasure.real B * |∫ y, g y ∂gaussMeasure - ∫ y, u y ∂gaussMeasure|
        ≤ 1 * |∫ y, (g y - u y) ∂gaussMeasure| := by
          rw [integral_sub hg_int hu_int]
          exact mul_le_mul_of_nonneg_right hνB_le (abs_nonneg _)
      _ ≤ ∫ y, |g y - u y| ∂gaussMeasure := by
          rw [one_mul]; exact abs_integral_le_integral_abs
  have hsplit :
      μ.real (gaussMap^[n] ⁻¹' B) - gaussMeasure.real B =
        ((∫ y in gaussMap^[n] ⁻¹' B, g y ∂gaussMeasure) -
          ∫ y in gaussMap^[n] ⁻¹' B, u y ∂gaussMeasure) +
          ((∫ y in gaussMap^[n] ⁻¹' B, u y ∂gaussMeasure) -
            gaussMeasure.real B * ∫ y, u y ∂gaussMeasure) +
          (gaussMeasure.real B * (∫ y, u y ∂gaussMeasure) -
            gaussMeasure.real B * (∫ y, g y ∂gaussMeasure)) := by
    rw [hμ_pre, hg_sum, mul_one]; ring
  calc |μ.real (gaussMap^[n] ⁻¹' B) - gaussMeasure.real B|
      ≤ |(∫ y in gaussMap^[n] ⁻¹' B, g y ∂gaussMeasure) -
            ∫ y in gaussMap^[n] ⁻¹' B, u y ∂gaussMeasure| +
          |(∫ y in gaussMap^[n] ⁻¹' B, u y ∂gaussMeasure) -
            gaussMeasure.real B * ∫ y, u y ∂gaussMeasure| +
          |gaussMeasure.real B * (∫ y, u y ∂gaussMeasure) -
            gaussMeasure.real B * (∫ y, g y ∂gaussMeasure)| := by
        rw [hsplit]
        linarith [abs_add_le
          ((∫ y in gaussMap^[n] ⁻¹' B, g y ∂gaussMeasure) -
            ∫ y in gaussMap^[n] ⁻¹' B, u y ∂gaussMeasure)
          ((∫ y in gaussMap^[n] ⁻¹' B, u y ∂gaussMeasure) -
            gaussMeasure.real B * ∫ y, u y ∂gaussMeasure),
          abs_add_le
            (((∫ y in gaussMap^[n] ⁻¹' B, g y ∂gaussMeasure) -
              ∫ y in gaussMap^[n] ⁻¹' B, u y ∂gaussMeasure) +
            ((∫ y in gaussMap^[n] ⁻¹' B, u y ∂gaussMeasure) -
              gaussMeasure.real B * ∫ y, u y ∂gaussMeasure))
            (gaussMeasure.real B * (∫ y, u y ∂gaussMeasure) -
              gaussMeasure.real B * (∫ y, g y ∂gaussMeasure))]
    _ ≤ (∫ y, |g y - u y| ∂gaussMeasure) + (23 / 24 : ℝ) ^ n * (K : ℝ) +
          (∫ y, |g y - u y| ∂gaussMeasure) := by linarith
    _ < ε / 4 + ε / 4 + ε / 4 := by linarith
    _ < ε := by linarith

/-- **Tail-$\sigma$-algebra uniform total-variation convergence (`[IK, p. 166]`)**: for any Borel
probability measure `μ` on `ℝ` with `μ ≪ gaussMeasure`,
`sup_{A ∈ tailSigmaAlgebra n} |μ.real A - gaussMeasure.real A| → 0` as `n → ∞`. -/
theorem tendsto_iSup_abs_measureReal_sub_tailSigmaAlgebra {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ ≪ gaussMeasure) :
    Tendsto
      (fun n : ℕ ↦ ⨆ A : {A : Set ℝ // MeasurableSet[tailSigmaAlgebra n] A},
        |μ.real A.1 - gaussMeasure.real A.1|)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := tendsto_measureReal_preimage_iterate_gaussMap_uniform hμ (ε / 2) (half_pos hε)
  refine ⟨N₀ + 1, fun n hn ↦ ?_⟩
  have hnonneg : 0 ≤ ⨆ A : {A : Set ℝ // MeasurableSet[tailSigmaAlgebra n] A},
      |μ.real A.1 - gaussMeasure.real A.1| := Real.iSup_nonneg fun _ ↦ abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hle : (⨆ A : {A : Set ℝ // MeasurableSet[tailSigmaAlgebra n] A},
      |μ.real A.1 - gaussMeasure.real A.1|) ≤ ε / 2 := by
    refine ciSup_le fun ⟨A, hA⟩ ↦ ?_
    have hA_comap : MeasurableSet[MeasurableSpace.comap (gaussMap^[n - 1]) inferInstance] A :=
      (tailSigmaAlgebra_le_comap_iterate_gaussMap n) _ hA
    obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA_comap
    have hinv : gaussMeasure.real (gaussMap^[n - 1] ⁻¹' B) = gaussMeasure.real B := by
      rw [measureReal_def, measureReal_def,
        (measurePreserving_gaussMap.iterate (n - 1)).measure_preimage hB.nullMeasurableSet]
    rw [hinv]
    exact (hN₀ (n - 1) (by omega) hB).le
  exact hle.trans_lt (half_lt_self hε)

/-- **Tail-$\sigma$-algebra uniform total-variation convergence under Lebesgue absolute
continuity**: for any Borel probability measure `μ` on `ℝ` with `μ ≪ volume.restrict (Icc 0 1)`,
`sup_{A ∈ tailSigmaAlgebra n} |μ.real A - gaussMeasure.real A| → 0` as `n → ∞`. -/
theorem tendsto_iSup_abs_measureReal_sub_tailSigmaAlgebra_of_ac_volume {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ ≪ volume.restrict (Icc (0 : ℝ) 1)) :
    Tendsto
      (fun n : ℕ ↦ ⨆ A : {A : Set ℝ // MeasurableSet[tailSigmaAlgebra n] A},
        |μ.real A.1 - gaussMeasure.real A.1|)
      atTop (𝓝 0) :=
  tendsto_iSup_abs_measureReal_sub_tailSigmaAlgebra
    ((absolutelyContinuous_gaussMeasure_iff_volume_restrict_Icc μ).mpr hμ)

/-- Uniform pointwise version of `tendsto_iSup_abs_measureReal_sub_tailSigmaAlgebra`: for any
`ε > 0`, there exists `N` such that `|μ.real A - gaussMeasure.real A| < ε` for all `n ≥ N` and all
`A` measurable in `tailSigmaAlgebra n`. -/
theorem forall_abs_measureReal_sub_lt_of_tailSigmaAlgebra {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume.restrict (Icc (0 : ℝ) 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ ⦃A : Set ℝ⦄, MeasurableSet[tailSigmaAlgebra n] A →
      |μ.real A - gaussMeasure.real A| < ε := by
  have hlim := tendsto_iSup_abs_measureReal_sub_tailSigmaAlgebra_of_ac_volume hμ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨N, fun n hn A hA ↦ ?_⟩
  have hbdd : BddAbove (Set.range fun S : {S : Set ℝ // MeasurableSet[tailSigmaAlgebra n] S} ↦
      |μ.real S.1 - gaussMeasure.real S.1|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨S, rfl⟩
    have h1 : μ.real S.1 ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have h2 : gaussMeasure.real S.1 ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have hnn1 : 0 ≤ μ.real S.1 := measureReal_nonneg
    have hnn2 : 0 ≤ gaussMeasure.real S.1 := measureReal_nonneg
    rw [abs_le]; constructor <;> linarith
  have hle : |μ.real A - gaussMeasure.real A| ≤
      ⨆ S : {S : Set ℝ // MeasurableSet[tailSigmaAlgebra n] S},
        |μ.real S.1 - gaussMeasure.real S.1| :=
    le_ciSup hbdd ⟨A, hA⟩
  have hnonneg : 0 ≤ ⨆ S : {S : Set ℝ // MeasurableSet[tailSigmaAlgebra n] S},
      |μ.real S.1 - gaussMeasure.real S.1| := Real.iSup_nonneg fun _ ↦ abs_nonneg _
  have hd := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hd
  exact hle.trans_lt hd

end TailSigmaAlgebraTV

/-! ### 4. Ergodicity of `gaussMap^[2]` and Birkhoff Average Convergence -/

section IterateTwoErgodicity

/-- The squared Gauss map `gaussMap^[2]` is strongly mixing with respect to `gaussMeasure`. -/
theorem isStronglyMixing_iterate_two_gaussMap :
    IsStronglyMixing (gaussMap^[2]) gaussMeasure :=
  isStronglyMixing_gaussMap.iterate (by omega)

/-- The squared Gauss map `gaussMap^[2]` is weakly mixing with respect to `gaussMeasure`. -/
theorem isWeaklyMixing_iterate_two_gaussMap :
    IsWeaklyMixing (gaussMap^[2]) gaussMeasure :=
  isStronglyMixing_iterate_two_gaussMap.isWeaklyMixing

/-- **Ergodicity of `gaussMap^[2]`**: the two-step classical Gauss map `gaussMap^[2]` is ergodic
with respect to `gaussMeasure`. -/
theorem ergodic_iterate_two_gaussMap :
    Ergodic (gaussMap^[2]) gaussMeasure :=
  isStronglyMixing_iterate_two_gaussMap.ergodic

/-- Birkhoff pointwise ergodic theorem for `gaussMap^[2]` on `(ℝ, gaussMeasure)`: for every
`gaussMeasure`-integrable observable `f : ℝ → ℝ`, the Birkhoff time averages along `gaussMap^[2]`
converge `gaussMeasure`-almost everywhere to `∫ y, f y ∂gaussMeasure`. -/
theorem ae_tendsto_birkhoffAverage_iterate_two_gaussMap {f : ℝ → ℝ}
    (hf : Integrable f gaussMeasure) :
    ∀ᵐ x ∂gaussMeasure,
      Tendsto (fun n ↦ birkhoffAverage ℝ (gaussMap^[2]) f n x) atTop
        (𝓝 (∫ y, f y ∂gaussMeasure)) :=
  ergodic_iterate_two_gaussMap.ae_tendsto_birkhoffAverage_integral hf

/-- Birkhoff pointwise ergodic convergence for `gaussMap^[2]` under any measure
`μ ≪ gaussMeasure`. -/
theorem ae_tendsto_birkhoffAverage_iterate_two_gaussMap_of_ac {μ : Measure ℝ}
    (hμ : μ ≪ gaussMeasure) {f : ℝ → ℝ} (hf : Integrable f gaussMeasure) :
    ∀ᵐ x ∂μ,
      Tendsto (fun n ↦ birkhoffAverage ℝ (gaussMap^[2]) f n x) atTop
        (𝓝 (∫ y, f y ∂gaussMeasure)) :=
  hμ.ae_le (ae_tendsto_birkhoffAverage_iterate_two_gaussMap hf)

/-- Birkhoff pointwise ergodic convergence for `gaussMap^[2]` under any measure
`μ ≪ volume.restrict (Icc 0 1)`. -/
theorem ae_tendsto_birkhoffAverage_iterate_two_gaussMap_of_ac_volume {μ : Measure ℝ}
    (hμ : μ ≪ volume.restrict (Icc (0 : ℝ) 1)) {f : ℝ → ℝ} (hf : Integrable f gaussMeasure) :
    ∀ᵐ x ∂μ,
      Tendsto (fun n ↦ birkhoffAverage ℝ (gaussMap^[2]) f n x) atTop
        (𝓝 (∫ y, f y ∂gaussMeasure)) :=
  ae_tendsto_birkhoffAverage_iterate_two_gaussMap_of_ac
    ((absolutelyContinuous_gaussMeasure_iff_volume_restrict_Icc μ).mpr hμ) hf

end IterateTwoErgodicity

/-! ### 5. Single-Digit Tail Bound -/

section DigitTailBound

/-- **Single-digit tail bound under `gaussMeasure`**: for every `j ≥ 1` and every `t > 0`,
`gaussMeasure.real {x ∈ [0, 1) | t ≤ cfDigit x j} ≤ (2 / Real.log 2) / t`. -/
theorem gaussMeasure_real_cfDigit_ge_le {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : 0 < t) :
    gaussMeasure.real {x ∈ Ico (0 : ℝ) 1 | t ≤ (cfDigit x j : ℝ)} ≤
      (2 / Real.log 2) / t := by
  let S : Set ℝ := {x ∈ Ico (0 : ℝ) 1 | t ≤ (cfDigit x j : ℝ)}
  have hS_meas : MeasurableSet S :=
    measurableSet_Ico.inter (measurableSet_Ici.preimage
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_cfDigit j)))
  have hS_sub : S ⊆ Icc (0 : ℝ) 1 := fun _ hx ↦ Ico_subset_Icc_self hx.1
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdens_le : ∀ x ∈ Icc (0 : ℝ) 1, gaussDensity x ≤ (Real.log 2)⁻¹ := fun x hx ↦ by
    rw [gaussDensity_eq, inv_le_inv₀ (mul_pos hlog_pos (by linarith [hx.1])) hlog_pos]
    nlinarith [hx.1]
  have hvol_le : volume S ≤ ENNReal.ofReal (2 / t) := volume_real_le_cfDigit_le_two_div hj ht
  have hvol_real_le : volume.real S ≤ 2 / t := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 / t)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
  calc gaussMeasure.real S
      = ∫ x in S, genGaussDensity 1 x := by
        rw [gaussMeasure_def, genGaussMeasure_real_apply zero_lt_one hS_meas,
          inter_eq_left.mpr hS_sub]
    _ ≤ ∫ _ in S, (Real.log 2)⁻¹ := by
        refine setIntegral_mono_on
          ((integrableOn_genGaussDensity_unit zero_lt_one).mono_set hS_sub)
          (integrableOn_const (measure_mono hS_sub |>.trans_lt measure_Icc_lt_top).ne)
          hS_meas fun x hx ↦ by
            simpa only [gaussDensity_def] using hdens_le x (hS_sub hx)
    _ = (Real.log 2)⁻¹ * volume.real S := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ (Real.log 2)⁻¹ * (2 / t) :=
        mul_le_mul_of_nonneg_left hvol_real_le (inv_nonneg.mpr hlog_pos.le)
    _ = (2 / Real.log 2) / t := by ring

/-- Explicit rational-constant form of `gaussMeasure_real_cfDigit_ge_le` (`C = 4`). -/
theorem gaussMeasure_real_cfDigit_ge_le_four {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : 0 < t) :
    gaussMeasure.real {x ∈ Ico (0 : ℝ) 1 | t ≤ (cfDigit x j : ℝ)} ≤ 4 / t := by
  have h := gaussMeasure_real_cfDigit_ge_le hj ht
  have hlog_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h4 : (2 / Real.log 2) ≤ 4 := by
    rw [div_le_iff₀ (Real.log_pos one_lt_two)]
    linarith
  exact h.trans (div_le_div_of_nonneg_right h4 ht.le)

end DigitTailBound

end GenContFract
