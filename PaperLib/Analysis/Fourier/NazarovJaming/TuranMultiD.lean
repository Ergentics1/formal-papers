module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import PaperLib.Analysis.Fourier.NazarovJaming.Turan1D

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multidimensional Torus Turán L² Lemma and Parseval Identity on the Unit Cube

This module proves multidimensional periodic harmonic-analysis results on the unit cube
`[0, 1)^d ⊆ Fin d → ℝ` under standard Lean axioms:

1. **Multidimensional torus Turán `L²` lemma** (`PaperLib.turan_l2_multi_dim`): for any finite set
   of integer frequencies `S : Finset (Fin d → ℤ)`, coefficients `c : (Fin d → ℤ) → ℂ`, and
   measurable subset `E ⊆ [0, 1)^d` of positive Lebesgue measure `0 < volume E`,
   `∫ x in [0, 1)^d, ‖P x‖ ^ 2 ≤ (128 / (volume E).toReal) ^ (2 * S.card) * ∫ x in E, ‖P x‖ ^ 2`,
   where `P x = ∑ k ∈ S, c k * exp (2πi ⟨k, x⟩)`.
   The proof approximates `1_E` in `L²(𝕋^d)` by a finite trigonometric polynomial via
   `UnitAddTorus.span_mFourierLp_closure_eq_top`, picks a Kronecker direction
   `v = (1, Q, …, Q^(d-1))` annihilating all nonzero frequencies of the approximant, bounds the
   bad slice set `{x | (volume E).toReal / 2 ≤ ρ x}ᶜ` via Chebyshev, and averages the
   one-dimensional Turán `L²` lemma (`PaperLib.turan_l2_one_dim`) along the `v`-flow.
   The half-measure corollary `PaperLib.turan_l2_multi_dim_of_half_le` specializes the bound to
   `(2 : ℝ) ^ (16 * S.card)` when `(1 / 2 : ℝ≥0∞) ≤ volume E`.
2. **Multidimensional Parseval identity on `[0, 1)^d`**
   (`PaperLib.hasSum_sq_fourierCoeff_unitCube` and `PaperLib.integral_unitCube_trigPoly_sq`):
   transferred from `UnitAddTorus.hasSum_sq_mFourierCoeff` on `UnitAddTorus (Fin d)`.
3. **Unit cube and `ℤ^d`-periodization** (`PaperLib.NazarovJaming.unitCube`,
   `PaperLib.measurableSet_unitCube`, `PaperLib.NazarovJaming.volume_unitCube`,
   `PaperLib.NazarovJaming.mem_unitCube`, `PaperLib.iUnion_translate_unitCube`,
   `PaperLib.pairwise_disjoint_translate_unitCube`, `PaperLib.lintegral_unitCube_tsum_translate`,
   `PaperLib.integral_eq_unitCube_sum`).

## Main declarations

* `PaperLib.NazarovJaming.unitCube`: the half-open unit cube
  `Set.pi Set.univ (fun _ : Fin d ↦ Set.Ico 0 1)`.
* `PaperLib.measurableSet_unitCube`: measurability of `unitCube d`.
* `PaperLib.NazarovJaming.volume_unitCube`: `volume (unitCube d) = 1`.
* `PaperLib.NazarovJaming.mem_unitCube`: coordinatewise membership equivalence for `unitCube d`.
* `PaperLib.iUnion_translate_unitCube`: `ℤ^d`-translates of `unitCube d` cover `Fin d → ℝ`.
* `PaperLib.pairwise_disjoint_translate_unitCube`: distinct `ℤ^d`-translates are disjoint.
* `PaperLib.lintegral_unitCube_tsum_translate`: Tonelli `ℤ^d`-periodization on `unitCube d`.
* `PaperLib.integral_eq_unitCube_sum`: Bochner `ℤ^d`-periodization for finitely supported sums.
* `PaperLib.turan_l2_multi_dim`: `d`-dimensional torus Turán `L²` lemma for `0 < volume E`.
* `PaperLib.turan_l2_multi_dim_of_half_le`: half-measure corollary with constant
  `2 ^ (16 * S.card)`.
* `PaperLib.hasSum_sq_fourierCoeff_unitCube`: Parseval identity for `L²([0, 1)^d; ℂ)`.
* `PaperLib.integral_unitCube_trigPoly_sq`: exact `L²` norm formula for finite multivariate
  trigonometric polynomials on `[0, 1)^d`.

* `\label{def:fourier-nazarov-jaming-unit-cube}`: `PaperLib.NazarovJaming.unitCube`,
  `PaperLib.measurableSet_unitCube`, `PaperLib.NazarovJaming.volume_unitCube`,
  `PaperLib.NazarovJaming.mem_unitCube`, `PaperLib.iUnion_translate_unitCube`,
  `PaperLib.pairwise_disjoint_translate_unitCube`, `PaperLib.lintegral_unitCube_tsum_translate`,
  `PaperLib.integral_eq_unitCube_sum`.
* `\label{thm:fourier-nazarov-jaming-turan-multid}`: `PaperLib.turan_l2_multi_dim`.
* `\label{cor:fourier-nazarov-jaming-turan-multid-half}`: `PaperLib.turan_l2_multi_dim_of_half_le`.
* `\label{lem:fourier-nazarov-jaming-parseval-unit-cube}`:
  `PaperLib.hasSum_sq_fourierCoeff_unitCube`, `PaperLib.integral_unitCube_trigPoly_sq`.
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped ENNReal InnerProductSpace

namespace PaperLib

namespace NazarovJaming

/-- The half-open unit cube `[0, 1)^d` in `Fin d → ℝ`. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1

lemma volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  simp [unitCube, MeasureTheory.volume_pi, Measure.pi_pi]

end NazarovJaming

open NazarovJaming

lemma measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

section UnitAddTorusInternal

/-- Haar measure space structure on `UnitAddCircle` used internally for `L²` Fourier series. -/
local instance instUnitAddCircleMeasureSpace : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

/-- Additive Haar measure property for `AddCircle.haarAddCircle` on `UnitAddCircle`. -/
local instance instUnitAddCircleIsAddHaarMeasure :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

/-- Probability measure property for `AddCircle.haarAddCircle` on `UnitAddCircle`. -/
local instance instUnitAddCircleIsProbabilityMeasure :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private lemma coeFn_finset_sum_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → Lp ℂ 2 μ) :
    (⇑(∑ i ∈ s, f i) : α → ℂ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    simpa using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

private lemma unitCube_ae_eq_Ioc (d : ℕ) :
    unitCube d =ᵐ[volume] {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Set.Ioc (0 : ℝ) 1} := by
  set U : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1
  set V : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Set.Ioc (0 : ℝ) 1}
  have hU_meas : MeasurableSet U := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hV_eq : V = Set.pi Set.univ fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1 := by
    ext x; simp [V]
  have hU_vol : volume U = 1 := by simp [U, MeasureTheory.volume_pi, Measure.pi_pi]
  have hV_vol : volume V = 1 := by rw [hV_eq]; simp [MeasureTheory.volume_pi, Measure.pi_pi]
  have hU_sub_C : U ⊆ unitCube d := fun x hx i hi ↦ Set.Ioo_subset_Ico_self (hx i hi)
  have hU_sub_V : U ⊆ V := fun x hx i ↦ Set.Ioo_subset_Ioc_self (hx i trivial)
  have hCU : (unitCube d : Set (Fin d → ℝ)) =ᵐ[volume] U := by
    rw [ae_eq_set]
    refine ⟨?_, by simp [Set.sdiff_eq_empty.mpr hU_sub_C]⟩
    rw [measure_sdiff hU_sub_C hU_meas.nullMeasurableSet (by rw [hU_vol]; simp),
      volume_unitCube, hU_vol, tsub_self]
  have hVU : V =ᵐ[volume] U := by
    rw [ae_eq_set]
    refine ⟨?_, by simp [Set.sdiff_eq_empty.mpr hU_sub_V]⟩
    rw [measure_sdiff hU_sub_V hU_meas.nullMeasurableSet (by rw [hU_vol]; simp),
      hV_vol, hU_vol, tsub_self]
  exact hCU.trans hVU.symm

private lemma mFourier_eq_exp_sum {d : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) :
    UnitAddTorus.mFourier k (fun i ↦ (x i : UnitAddCircle)) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (x i : ℂ)) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
  rw [Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 1
  push_cast
  ring

private lemma baseQ_dot_ne_zero {d : ℕ} {R : ℕ} (hR : 1 ≤ R) (k : Fin d → ℤ)
    (hk_ne : k ≠ 0) (hk_bound : ∀ i : Fin d, (k i).natAbs ≤ R) :
    ∑ i : Fin d, k i * ((2 * R + 1 : ℕ) : ℤ) ^ (i : ℕ) ≠ 0 := by
  set Q : ℤ := ((2 * R + 1 : ℕ) : ℤ)
  have hQ_ge : 3 ≤ Q := by omega
  have hnonempty : (Finset.univ.filter fun i : Fin d ↦ k i ≠ 0).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hk_ne
    ext i
    simp only [Pi.zero_apply]
    by_contra hi
    have : i ∈ Finset.univ.filter fun j : Fin d ↦ k j ≠ 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hne] at this
    exact Finset.notMem_empty i this
  set j : Fin d := (Finset.univ.filter fun i : Fin d ↦ k i ≠ 0).max' hnonempty
  have hj_mem : j ∈ Finset.univ.filter fun i : Fin d ↦ k i ≠ 0 := Finset.max'_mem _ hnonempty
  have hj_ne : k j ≠ 0 := (Finset.mem_filter.mp hj_mem).2
  have hgt_zero : ∀ i : Fin d, j < i → k i = 0 := by
    intro i hi
    by_contra hki
    have hmem : i ∈ Finset.univ.filter fun l : Fin d ↦ k l ≠ 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki⟩
    have hle : i ≤ j := Finset.le_max' _ i hmem
    exact not_lt_of_ge hle hi
  have hsplit :
      ∑ i : Fin d, k i * Q ^ (i : ℕ) =
        k j * Q ^ (j : ℕ) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i < j), k i * Q ^ (i : ℕ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ i < j)]
    rw [add_comm]
    congr 1
    rw [Finset.sum_eq_single j]
    · intro i hi hne
      have hnotlt : ¬ i < j := (Finset.mem_filter.mp hi).2
      have hgt : j < i := lt_of_le_of_ne (not_lt.mp hnotlt) hne.symm
      simp [hgt_zero i hgt]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_irrefl j⟩)
  have htail_abs :
      |∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i < j), k i * Q ^ (i : ℕ)| < Q ^ (j : ℕ) := by
    have h1 :
        |∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i < j), k i * Q ^ (i : ℕ)| ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i < j), |k i * Q ^ (i : ℕ)| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 :
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i < j), |k i * Q ^ (i : ℕ)| ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i < j), (R : ℤ) * Q ^ (i : ℕ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (pow_nonneg (by omega : (0 : ℤ) ≤ Q) _)]
      have hab : |k i| ≤ (R : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hk_bound i
      exact mul_le_mul_of_nonneg_right hab (pow_nonneg (by omega : (0 : ℤ) ≤ Q) _)
    have h3 :
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i < j), (R : ℤ) * Q ^ (i : ℕ) =
          (R : ℤ) * ∑ m ∈ Finset.range (j : ℕ), Q ^ m := by
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_bij (fun i _ ↦ (i : ℕ)) ?_ ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro m hm
        have hm_lt : m < j := Finset.mem_range.mp hm
        refine ⟨⟨m, lt_trans hm_lt j.isLt⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_lt⟩
      · intro _ _; rfl
    have hgeom : (Q - 1) * ∑ m ∈ Finset.range (j : ℕ), Q ^ m = Q ^ (j : ℕ) - 1 := by
      have h := mul_geom_sum Q (j : ℕ)
      linarith
    have hQ1 : Q - 1 = 2 * (R : ℤ) := by omega
    have hstrict : (R : ℤ) * ∑ m ∈ Finset.range (j : ℕ), Q ^ m < Q ^ (j : ℕ) := by
      have h2eq : 2 * ((R : ℤ) * ∑ m ∈ Finset.range (j : ℕ), Q ^ m) = Q ^ (j : ℕ) - 1 := by
        rw [← mul_assoc, ← hQ1, hgeom]
      have hsum_nn : 0 ≤ (R : ℤ) * ∑ m ∈ Finset.range (j : ℕ), Q ^ m :=
        mul_nonneg (by omega) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by omega) _)
      omega
    linarith
  have hmain_ge : Q ^ (j : ℕ) ≤ |k j * Q ^ (j : ℕ)| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (by omega : (0 : ℤ) ≤ Q) _)]
    have h1 : (1 : ℤ) ≤ |k j| := by
      rw [← Int.natCast_natAbs]
      have hpos : 0 < (k j).natAbs := Int.natAbs_pos.mpr hj_ne
      exact_mod_cast hpos
    nlinarith [pow_nonneg (by omega : (0 : ℤ) ≤ Q) (j : ℕ)]
  intro hzero
  rw [hsplit] at hzero
  have heq : k j * Q ^ (j : ℕ) =
      -(∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i < j), k i * Q ^ (i : ℕ)) := by
    linarith
  have habs_eq : |k j * Q ^ (j : ℕ)| =
      |∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i < j), k i * Q ^ (i : ℕ)| := by
    rw [heq, abs_neg]
  linarith

private lemma mFourier_add_flow {d : ℕ} (k v : Fin d → ℤ) (x : UnitAddTorus (Fin d))
    (t : UnitAddCircle) :
    UnitAddTorus.mFourier k (x + fun i ↦ v i • t) =
      UnitAddTorus.mFourier k x * fourier (∑ i : Fin d, k i * v i) t := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply]
  have hterm : ∀ i : Fin d,
      fourier (k i) (x i + v i • t) = fourier (k i) (x i) * fourier (k i * v i) t := by
    intro i
    simp only [fourier_apply, smul_add, AddCircle.toCircle_add, mul_smul]
    rfl
  simp_rw [hterm, Finset.prod_mul_distrib]
  congr 1
  have hprod : ∀ (s : Finset (Fin d)),
      ∏ i ∈ s, fourier (k i * v i) t = fourier (∑ i ∈ s, k i * v i) t := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, fourier_add]
  exact hprod Finset.univ

private lemma integral_fourier_ne_zero (m : ℤ) (hm : m ≠ 0) :
    ∫ t : UnitAddCircle, fourier m t = 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_fourier (T := (1 : ℝ)))) 0 m
  simp only [ContinuousMap.inner_toLp, fourier_zero, map_one, mul_one,
    eq_false_intro hm.symm, ite_false] at h
  exact h

private lemma fourier_coe_eq_exp (m : ℤ) (t : ℝ) :
    fourier (T := (1 : ℝ)) m (t : UnitAddCircle) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

private lemma turan_l2_slice {d : ℕ} {S : Finset (Fin d → ℤ)} (c : (Fin d → ℤ) → ℂ)
    {E : Set (UnitAddTorus (Fin d))} (hE_meas : MeasurableSet E)
    (v : Fin d → ℤ) (x : UnitAddTorus (Fin d))
    (hρ : 0 <
      ∫ t : UnitAddCircle, E.indicator (fun _ ↦ (1 : ℝ)) (x + fun i ↦ v i • t)) :
    ∫ t : UnitAddCircle,
        ‖∑ k ∈ S, c k * UnitAddTorus.mFourier k (x + fun i ↦ v i • t)‖ ^ 2 ≤
      (64 / ∫ t : UnitAddCircle, E.indicator (fun _ ↦ (1 : ℝ)) (x + fun i ↦ v i • t)) ^
          (2 * S.card) *
        ∫ t : UnitAddCircle,
          E.indicator (fun y ↦ ‖∑ k ∈ S, c k * UnitAddTorus.mFourier k y‖ ^ 2)
            (x + fun i ↦ v i • t) := by
  classical
  set P : UnitAddTorus (Fin d) → ℂ := fun y ↦ ∑ k ∈ S, c k * UnitAddTorus.mFourier k y
  set Ex : Set ℝ :=
    Set.Ico (0 : ℝ) 1 ∩ (fun t : ℝ ↦ x + fun i ↦ v i • (t : UnitAddCircle)) ⁻¹' E
  have hEx_meas : MeasurableSet Ex := by
    refine measurableSet_Ico.inter ?_
    have hc : Continuous (fun t : ℝ ↦ x + fun i ↦ v i • (t : UnitAddCircle)) := by fun_prop
    exact hE_meas.preimage hc.measurable
  have hEx_sub : Ex ⊆ Set.Ico (0 : ℝ) 1 := Set.inter_subset_left
  have hEx_fin : volume Ex ≠ ⊤ := ne_top_of_le_ne_top (by simp) (measure_mono hEx_sub)
  have hEx_vol_eq :
      (volume Ex).toReal =
        ∫ t : UnitAddCircle, E.indicator (fun _ ↦ (1 : ℝ)) (x + fun i ↦ v i • t) := by
    have hρ_eq :
        (∫ t : UnitAddCircle, E.indicator (fun _ ↦ (1 : ℝ)) (x + fun i ↦ v i • t)) =
          ∫ t in Set.Ico (0 : ℝ) 1,
            E.indicator (fun _ ↦ (1 : ℝ)) (x + fun i ↦ v i • (t : UnitAddCircle)) := by
      have hpre := AddCircle.integral_preimage (T := (1 : ℝ)) (0 : ℝ)
        (fun t : UnitAddCircle ↦ E.indicator (fun _ ↦ (1 : ℝ)) (x + fun i ↦ v i • t))
      simp only [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul,
        zero_add] at hpre
      change ∫ t : AddCircle (1 : ℝ),
          E.indicator (fun _ ↦ (1 : ℝ)) (x + fun i ↦ v i • t) ∂AddCircle.haarAddCircle = _
      rw [← hpre]
      exact setIntegral_congr_set Ico_ae_eq_Ioc.symm
    have hEx_ind :
        (∫ t in Set.Ico (0 : ℝ) 1,
          E.indicator (fun _ ↦ (1 : ℝ)) (x + fun i ↦ v i • (t : UnitAddCircle))) =
          (volume Ex).toReal := by
      have hind :
          (fun t : ℝ ↦ (Set.Ico (0 : ℝ) 1).indicator
            (fun s ↦ E.indicator (fun _ ↦ (1 : ℝ))
              (x + fun i ↦ v i • (s : UnitAddCircle))) t) =
            Ex.indicator (fun _ ↦ (1 : ℝ)) := by
        funext t
        by_cases h1 : t ∈ Set.Ico (0 : ℝ) 1
        · by_cases h2 : (x + fun i ↦ v i • (t : UnitAddCircle)) ∈ E
          · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
              Set.indicator_of_mem (Set.mem_inter h1 h2)]
          · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
              Set.indicator_of_notMem (fun h : t ∈ Ex ↦ h2 h.2)]
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun h : t ∈ Ex ↦ h1 h.1)]
      rw [← integral_indicator measurableSet_Ico, hind, integral_indicator hEx_meas,
        setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    exact hEx_ind.symm.trans hρ_eq.symm
  have hEx_pos_r : 0 < (volume Ex).toReal := hEx_vol_eq ▸ hρ
  have hEx_vol : 0 < volume Ex := by
    rw [← ENNReal.ofReal_toReal hEx_fin]
    exact ENNReal.ofReal_pos.mpr hEx_pos_r
  let φ : (Fin d → ℤ) → ℤ := fun k ↦ ∑ i : Fin d, k i * v i
  let S' : Finset ℤ := S.image φ
  let c' : ℤ → ℂ := fun m ↦
    ∑ k ∈ S with φ k = m, c k * UnitAddTorus.mFourier k x
  have hP_1d : ∀ t : ℝ,
      P (x + fun i ↦ v i • (t : UnitAddCircle)) =
        ∑ m ∈ S', c' m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) := by
    intro t
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := S') (g := φ)
      (f := fun k ↦ c k * UnitAddTorus.mFourier k (x + fun i ↦ v i • (t : UnitAddCircle)))
      (fun k hk ↦ Finset.mem_image_of_mem φ hk)
    rw [show P (x + fun i ↦ v i • (t : UnitAddCircle)) =
        ∑ k ∈ S, c k * UnitAddTorus.mFourier k (x + fun i ↦ v i • (t : UnitAddCircle)) from rfl,
      ← hfib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [c']
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hm_eq : φ k = m := (Finset.mem_filter.mp hk).2
    rw [mFourier_add_flow, show ∑ i : Fin d, k i * v i = m from hm_eq,
      ← mul_assoc, fourier_coe_eq_exp]
  have hlhs_eq :
      ∫ t : UnitAddCircle, ‖P (x + fun i ↦ v i • t)‖ ^ 2 =
        ∫ t in Set.Ico (0 : ℝ) 1,
          ‖∑ m ∈ S', c' m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))‖ ^ 2 := by
    have hpre := AddCircle.integral_preimage (T := (1 : ℝ)) (0 : ℝ)
      (fun t : UnitAddCircle ↦ ‖P (x + fun i ↦ v i • t)‖ ^ 2)
    simp only [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul,
      zero_add] at hpre
    change ∫ t : AddCircle (1 : ℝ), ‖P (x + fun i ↦ v i • t)‖ ^ 2 ∂AddCircle.haarAddCircle = _
    rw [← hpre, setIntegral_congr_set Ico_ae_eq_Ioc.symm]
    refine setIntegral_congr_fun measurableSet_Ico fun t _ ↦ by rw [hP_1d t]
  have hrhs_eq :
      ∫ t : UnitAddCircle, E.indicator (fun y ↦ ‖P y‖ ^ 2) (x + fun i ↦ v i • t) =
        ∫ t in Ex,
          ‖∑ m ∈ S', c' m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))‖ ^ 2 := by
    have hpre := AddCircle.integral_preimage (T := (1 : ℝ)) (0 : ℝ)
      (fun t : UnitAddCircle ↦ E.indicator (fun y ↦ ‖P y‖ ^ 2) (x + fun i ↦ v i • t))
    simp only [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul,
      zero_add] at hpre
    change ∫ t : AddCircle (1 : ℝ),
        E.indicator (fun y ↦ ‖P y‖ ^ 2) (x + fun i ↦ v i • t) ∂AddCircle.haarAddCircle = _
    rw [← hpre, setIntegral_congr_set Ico_ae_eq_Ioc.symm, ← integral_indicator measurableSet_Ico,
      ← integral_indicator hEx_meas]
    congr 1; funext t
    by_cases h1 : t ∈ Set.Ico (0 : ℝ) 1
    · by_cases h2 : (x + fun i ↦ v i • (t : UnitAddCircle)) ∈ E
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
          Set.indicator_of_mem (Set.mem_inter h1 h2), hP_1d t]
      · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_notMem (fun h : t ∈ Ex ↦ h2 h.2)]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun h : t ∈ Ex ↦ h1 h.1)]
  change ∫ t : UnitAddCircle, ‖P (x + fun i ↦ v i • t)‖ ^ 2 ≤
    (64 / ∫ t : UnitAddCircle, E.indicator (fun _ ↦ (1 : ℝ)) (x + fun i ↦ v i • t)) ^
        (2 * S.card) *
      ∫ t : UnitAddCircle, E.indicator (fun y ↦ ‖P y‖ ^ 2) (x + fun i ↦ v i • t)
  rw [hlhs_eq, hrhs_eq]
  calc
    ∫ t in Set.Ico (0 : ℝ) 1,
        ‖∑ m ∈ S', c' m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))‖ ^ 2
      ≤ (64 / (volume Ex).toReal) ^ (2 * S'.card) *
          ∫ t in Ex,
            ‖∑ m ∈ S', c' m *
              Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))‖ ^ 2 :=
        turan_l2_one_dim c' hEx_meas hEx_sub hEx_vol
    _ ≤ (64 / (volume Ex).toReal) ^ (2 * S.card) *
          ∫ t in Ex,
            ‖∑ m ∈ S', c' m *
              Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))‖ ^ 2 := by
        have hEx_le_one : (volume Ex).toReal ≤ 1 := by
          have hvol_le : volume Ex ≤ 1 := by
            calc
              volume Ex ≤ volume (Set.Ico (0 : ℝ) 1) := measure_mono hEx_sub
              _ = 1 := by simp [Real.volume_Ico]
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top hvol_le
        have hbase_ge_one : 1 ≤ 64 / (volume Ex).toReal := by
          rw [le_div_iff₀ hEx_pos_r]
          linarith
        have hcard : S'.card ≤ S.card := Finset.card_image_le
        have hpow : (64 / (volume Ex).toReal) ^ (2 * S'.card) ≤
            (64 / (volume Ex).toReal) ^ (2 * S.card) :=
          pow_le_pow_right₀ hbase_ge_one (by omega)
        exact mul_le_mul_of_nonneg_right hpow (setIntegral_nonneg hEx_meas fun _ _ ↦ sq_nonneg _)
    _ = (64 / ∫ t : UnitAddCircle, E.indicator (fun _ ↦ (1 : ℝ)) (x + fun i ↦ v i • t)) ^
          (2 * S.card) *
          ∫ t in Ex,
            ‖∑ m ∈ S', c' m *
              Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))‖ ^ 2 := by
        rw [hEx_vol_eq]

private lemma turan_l2_unitAddTorus {d : ℕ} {S : Finset (Fin d → ℤ)} (c : (Fin d → ℤ) → ℂ)
    {E : Set (UnitAddTorus (Fin d))} (hE_meas : MeasurableSet E)
    (hE_vol : 0 < volume E) :
    ∫ x : UnitAddTorus (Fin d), ‖∑ k ∈ S, c k * UnitAddTorus.mFourier k x‖ ^ 2 ≤
      (128 / (volume E).toReal) ^ (2 * S.card) *
        ∫ x in E, ‖∑ k ∈ S, c k * UnitAddTorus.mFourier k x‖ ^ 2 := by
  classical
  set P : UnitAddTorus (Fin d) → ℂ := fun x ↦ ∑ k ∈ S, c k * UnitAddTorus.mFourier k x
  have hP_cont : Continuous P := by
    unfold P
    fun_prop
  set M_P : ℝ := ∑ k ∈ S, ‖c k‖
  have hP_bound : ∀ x : UnitAddTorus (Fin d), ‖P x‖ ≤ M_P := by
    intro x
    calc
      ‖P x‖ ≤ ∑ k ∈ S, ‖c k * UnitAddTorus.mFourier k x‖ := norm_sum_le _ _
      _ = ∑ k ∈ S, ‖c k‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h1 : ‖UnitAddTorus.mFourier k x‖ = 1 := by
          simp [UnitAddTorus.mFourier, fourier_apply]
        rw [norm_mul, h1, mul_one]
  set μE : ℝ := (volume E).toReal
  have hμE_pos : 0 < μE := ENNReal.toReal_pos hE_vol.ne' (measure_ne_top volume E)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := Real.sqrt (ε * μE ^ 2 / (16 * (M_P ^ 2 + 1)))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  -- Approximate 1_E in L²(𝕋^d) by a finite trigonometric polynomial g
  let fE : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    indicatorConstLp 2 hE_meas (measure_ne_top volume E) (1 : ℂ)
  have hdense :
      (Submodule.span ℂ (Set.range (UnitAddTorus.mFourierLp (d := Fin d) 2))).topologicalClosure =
        ⊤ := UnitAddTorus.span_mFourierLp_closure_eq_top (by simp)
  have hmem_clos : fE ∈ closure (Submodule.span ℂ
      (Set.range (UnitAddTorus.mFourierLp (d := Fin d) 2)) : Set _) := by
    have : fE ∈ (⊤ : Submodule ℂ (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))) := trivial
    rwa [← hdense] at this
  rw [Metric.mem_closure_iff] at hmem_clos
  obtain ⟨g_lp, hg_mem, hg_dist⟩ := hmem_clos δ hδ_pos
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hg_mem
  obtain ⟨a, ha_eq⟩ := hg_mem
  set F : Finset (Fin d → ℤ) := a.support
  set g : UnitAddTorus (Fin d) → ℂ := fun x ↦ ∑ k ∈ F, a k * UnitAddTorus.mFourier k x
  have hg_cont : Continuous g := by
    unfold g; fun_prop
  have hg_ae : (g_lp : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] g := by
    rw [← ha_eq]
    have hsum_ae :
        (⇑(∑ k ∈ F, a k • UnitAddTorus.mFourierLp (d := Fin d) 2 k) :
            UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
          fun x ↦ ∑ k ∈ F, a k * UnitAddTorus.mFourier k x := by
      have h1 := coeFn_finset_sum_Lp F
        (fun k ↦ a k • UnitAddTorus.mFourierLp (d := Fin d) 2 k)
      have h2 : ∀ k ∈ F,
          (⇑(a k • UnitAddTorus.mFourierLp (d := Fin d) 2 k) : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
            fun x ↦ a k * UnitAddTorus.mFourier k x := by
        intro k _
        filter_upwards [Lp.coeFn_smul (a k) (UnitAddTorus.mFourierLp (d := Fin d) 2 k),
          UnitAddTorus.coeFn_mFourierLp (d := Fin d) 2 k] with x hx1 hx2
        rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
      filter_upwards [h1, (Filter.eventually_all_finset F).mpr h2] with x hx1 hx2
      rw [hx1]
      exact Finset.sum_congr rfl fun k hk ↦ hx2 k hk
    simpa [Finsupp.sum, F] using hsum_ae
  have hfE_ae : (fE : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] E.indicator (fun _ ↦ (1 : ℂ)) :=
    indicatorConstLp_coeFn
  have hL2_err :
      ∫ x : UnitAddTorus (Fin d), ‖E.indicator (fun _ ↦ (1 : ℂ)) x - g x‖ ^ 2 < δ ^ 2 := by
    have hnorm_sq : ‖fE - g_lp‖ ^ 2 =
        ∫ x : UnitAddTorus (Fin d), ‖E.indicator (fun _ ↦ (1 : ℂ)) x - g x‖ ^ 2 := by
      have hre : ‖fE - g_lp‖ ^ 2 = RCLike.re ⟪fE - g_lp, fE - g_lp⟫_ℂ :=
        (inner_self_eq_norm_sq (𝕜 := ℂ) (fE - g_lp)).symm
      rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub fE g_lp, hfE_ae, hg_ae] with x hx1 hx2 hx3
      rw [inner_self_eq_norm_sq (𝕜 := ℂ), hx1, Pi.sub_apply, hx2, hx3]
    rw [← hnorm_sq]
    rw [dist_eq_norm] at hg_dist
    nlinarith [norm_nonneg (fE - g_lp)]
  -- Choose Kronecker direction v = (1, Q, ..., Q^(d-1))
  set R : ℕ := (F.sup fun k ↦ Finset.univ.sup fun i : Fin d ↦ (k i).natAbs) + 1
  have hR_pos : 1 ≤ R := Nat.le_add_left 1 _
  set Q : ℕ := 2 * R + 1
  set v : Fin d → ℤ := fun i ↦ (Q : ℤ) ^ (i : ℕ)
  -- For every x, the flow average of g equals the global integral of g
  have hg_flow_avg : ∀ x : UnitAddTorus (Fin d),
      (∫ t : UnitAddCircle, g (x + fun i ↦ v i • t)) = ∫ y : UnitAddTorus (Fin d), g y := by
    intro x
    have hint_g : ∀ k ∈ F,
        Integrable (fun t : UnitAddCircle ↦ a k * UnitAddTorus.mFourier k (x + fun i ↦ v i • t))
          volume := fun k _ ↦ (Continuous.integrable_of_hasCompactSupport (by fun_prop)
            (HasCompactSupport.of_compactSpace _))
    have hint_gy : ∀ k ∈ F,
        Integrable (fun y : UnitAddTorus (Fin d) ↦ a k * UnitAddTorus.mFourier k y) volume :=
      fun k _ ↦ (Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _))
    simp only [g]
    rw [integral_finsetSum F hint_g, integral_finsetSum F hint_gy]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_const_mul, integral_const_mul]
    congr 1
    by_cases hk0 : k = 0
    · subst hk0
      simp [UnitAddTorus.mFourier_zero]
    · have hk_bound : ∀ i : Fin d, (k i).natAbs ≤ R := by
        intro i
        have h1 : (k i).natAbs ≤ Finset.univ.sup (fun j : Fin d ↦ (k j).natAbs) :=
          Finset.le_sup (f := fun j : Fin d ↦ (k j).natAbs) (Finset.mem_univ i)
        have h2 : Finset.univ.sup (fun j : Fin d ↦ (k j).natAbs) ≤
            F.sup (fun l ↦ Finset.univ.sup fun j : Fin d ↦ (l j).natAbs) :=
          Finset.le_sup (f := fun l ↦ Finset.univ.sup fun j : Fin d ↦ (l j).natAbs) hk
        omega
      have hdot_ne : ∑ i : Fin d, k i * v i ≠ 0 := baseQ_dot_ne_zero hR_pos k hk0 hk_bound
      have hlhs : ∫ t : UnitAddCircle, UnitAddTorus.mFourier k (x + fun i ↦ v i • t) = 0 := by
        simp_rw [mFourier_add_flow, integral_const_mul,
          integral_fourier_ne_zero _ hdot_ne, mul_zero]
      have hrhs : ∫ y : UnitAddTorus (Fin d), UnitAddTorus.mFourier k y = 0 := by
        have h := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d))) 0 k
        simp only [ContinuousMap.inner_toLp, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply,
          map_one, mul_one, eq_false_intro (Ne.symm hk0), ite_false] at h
        exact h
      rw [hlhs, hrhs]
  -- Define slice density ρ(x) and good set G = {x | μE / 2 ≤ ρ(x)}
  set ρ : UnitAddTorus (Fin d) → ℝ :=
    fun x ↦ ∫ t : UnitAddCircle, E.indicator (fun _ ↦ (1 : ℝ)) (x + fun i ↦ v i • t)
  have hμE_eq : μE = ∫ y : UnitAddTorus (Fin d), E.indicator (fun _ ↦ (1 : ℝ)) y := by
    rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  have hflow_meas : Measurable (fun p : UnitAddTorus (Fin d) × UnitAddCircle ↦
      p.1 + fun i ↦ v i • p.2) := by
    apply Continuous.measurable
    fun_prop
  have hρ_meas : Measurable ρ := by
    have hsm : StronglyMeasurable (fun p : UnitAddTorus (Fin d) × UnitAddCircle ↦
        E.indicator (fun _ ↦ (1 : ℝ)) (p.1 + fun i ↦ v i • p.2)) :=
      ((measurable_const.indicator hE_meas).comp hflow_meas).stronglyMeasurable
    exact hsm.integral_prod_right'.measurable
  set G : Set (UnitAddTorus (Fin d)) := {x | μE / 2 ≤ ρ x}
  have hG_meas : MeasurableSet G := measurableSet_le measurable_const hρ_meas
  have hG_inv : ∀ (x : UnitAddTorus (Fin d)) (s : UnitAddCircle),
      (x + fun i ↦ v i • s) ∈ G ↔ x ∈ G := by
    intro x s
    simp only [G, Set.mem_ofPred_eq]
    have hρ_eq : ρ (x + fun i ↦ v i • s) = ρ x := by
      simp only [ρ]
      have hadd : ∀ t : UnitAddCircle,
          (x + fun i ↦ v i • s) + (fun i ↦ v i • t) = x + fun i ↦ v i • (s + t) := by
        intro t; ext i; simp [add_assoc, smul_add]
      simp_rw [hadd]
      exact integral_add_left_eq_self
        (fun t : UnitAddCircle ↦ E.indicator (fun _ ↦ (1 : ℝ)) (x + fun i ↦ v i • t)) s
    rw [hρ_eq]
  -- L² bound on ρ(x) - μE
  set h_err : UnitAddTorus (Fin d) → ℂ := fun y ↦ E.indicator (fun _ ↦ (1 : ℂ)) y - g y
  have hh_meas : AEStronglyMeasurable h_err volume :=
    ((measurable_const.indicator hE_meas).aestronglyMeasurable).sub hg_cont.aestronglyMeasurable
  have hh_bdd : ∃ C : ℝ, ∀ y, ‖h_err y‖ ≤ C := by
    obtain ⟨Cg, hCg⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hg_cont.continuousOn
    refine ⟨1 + Cg, fun y ↦ ?_⟩
    calc
      ‖h_err y‖ ≤ ‖E.indicator (fun _ ↦ (1 : ℂ)) y‖ + ‖g y‖ := norm_sub_le _ _
      _ ≤ 1 + Cg := by
        gcongr
        · by_cases hy : y ∈ E <;> simp [hy]
        · exact hCg y trivial
  have hρ_sub_bound : ∀ x : UnitAddTorus (Fin d),
      (ρ x - μE) ^ 2 ≤
        2 * (∫ t : UnitAddCircle, ‖h_err (x + fun i ↦ v i • t)‖ ^ 2) +
        2 * (∫ y : UnitAddTorus (Fin d), ‖h_err y‖ ^ 2) := by
    intro x
    have h1 : ((ρ x - μE : ℝ) : ℂ) =
        (∫ t : UnitAddCircle, h_err (x + fun i ↦ v i • t)) -
        (∫ y : UnitAddTorus (Fin d), h_err y) := by
      have hint_e1 : Integrable (fun t : UnitAddCircle ↦
          E.indicator (fun _ ↦ (1 : ℂ)) (x + fun i ↦ v i • t)) volume := by
        refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun t ↦ ?_)
        · exact ((measurable_const.indicator hE_meas).comp
            (by fun_prop : Continuous fun t : UnitAddCircle ↦ x + fun i ↦ v i • t).measurable
            ).aestronglyMeasurable
        · by_cases ht : (x + fun i ↦ v i • t) ∈ E <;> simp [ht]
      have hint_g1 : Integrable (fun t : UnitAddCircle ↦ g (x + fun i ↦ v i • t)) volume :=
        (hg_cont.comp (by fun_prop)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_e2 : Integrable (E.indicator (fun _ ↦ (1 : ℂ))) volume :=
        (integrableOn_const (measure_ne_top volume E)).integrable_indicator hE_meas
      have hint_g2 : Integrable g volume :=
        hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_sub hint_e1 hint_g1, integral_sub hint_e2 hint_g2, hg_flow_avg x]
      have hcast1 : (ρ x : ℂ) = ∫ t : UnitAddCircle,
          E.indicator (fun _ ↦ (1 : ℂ)) (x + fun i ↦ v i • t) := by
        simp only [ρ]
        change Complex.ofRealCLM _ = _
        rw [← Complex.ofRealCLM.integral_comp_comm]
        · congr 1; ext t; by_cases ht : (x + fun i ↦ v i • t) ∈ E <;> simp [ht]
        · refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun t ↦ ?_)
          · exact ((measurable_const.indicator hE_meas).comp
              (by fun_prop : Continuous fun t : UnitAddCircle ↦ x + fun i ↦ v i • t).measurable
              ).aestronglyMeasurable
          · by_cases ht : (x + fun i ↦ v i • t) ∈ E <;> simp [ht]
      have hcast2 : (μE : ℂ) = ∫ y : UnitAddTorus (Fin d), E.indicator (fun _ ↦ (1 : ℂ)) y := by
        rw [hμE_eq]
        change Complex.ofRealCLM _ = _
        rw [← Complex.ofRealCLM.integral_comp_comm]
        · congr 1; ext y; by_cases hy : y ∈ E <;> simp [hy]
        · exact (integrableOn_const (measure_ne_top volume E)).integrable_indicator hE_meas
      rw [Complex.ofReal_sub, hcast1, hcast2]
      ring
    have hnorm_eq : |ρ x - μE| = ‖((ρ x - μE : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
    have hsq_eq : (ρ x - μE) ^ 2 = ‖((ρ x - μE : ℝ) : ℂ)‖ ^ 2 := by
      rw [← hnorm_eq, sq_abs]
    rw [hsq_eq, h1]
    have htri : ‖(∫ t : UnitAddCircle, h_err (x + fun i ↦ v i • t)) -
        (∫ y : UnitAddTorus (Fin d), h_err y)‖ ^ 2 ≤
        2 * ‖∫ t : UnitAddCircle, h_err (x + fun i ↦ v i • t)‖ ^ 2 +
        2 * ‖∫ y : UnitAddTorus (Fin d), h_err y‖ ^ 2 := by
      have hle := norm_sub_le (∫ t : UnitAddCircle, h_err (x + fun i ↦ v i • t))
        (∫ y : UnitAddTorus (Fin d), h_err y)
      nlinarith [sq_nonneg (‖∫ t : UnitAddCircle, h_err (x + fun i ↦ v i • t)‖ -
        ‖∫ y : UnitAddTorus (Fin d), h_err y‖),
        norm_nonneg ((∫ t : UnitAddCircle, h_err (x + fun i ↦ v i • t)) -
          ∫ y : UnitAddTorus (Fin d), h_err y)]
    have hjensen : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
        (φ : α → ℂ), AEStronglyMeasurable φ μ → (∃ C, ∀ z, ‖φ z‖ ≤ C) →
        ‖∫ z, φ z ∂μ‖ ^ 2 ≤ ∫ z, ‖φ z‖ ^ 2 ∂μ := by
      intro α _ μ _ φ hφm ⟨C, hC⟩
      have hφ_int : Integrable (fun z ↦ ‖φ z‖) μ :=
        Integrable.of_bound hφm.norm C (Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hC z)
      have hφ2_int : Integrable (fun z ↦ ‖φ z‖ ^ 2) μ :=
        Integrable.of_bound (hφm.norm.pow 2) (C ^ 2) (Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hC z) 2)
      have h1_le : ‖∫ z, φ z ∂μ‖ ≤ ∫ z, ‖φ z‖ ∂μ := norm_integral_le_integral_norm φ
      have hcs : (∫ z, ‖φ z‖ ∂μ) ^ 2 ≤ ∫ z, ‖φ z‖ ^ 2 ∂μ := by
        set m := ∫ z, ‖φ z‖ ∂μ
        have h0 : 0 ≤ ∫ z, (‖φ z‖ - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
        have hexp : (fun z ↦ (‖φ z‖ - m) ^ 2) =
            fun z ↦ (‖φ z‖ ^ 2 - (2 * m) * ‖φ z‖) + m ^ 2 := by
          ext z; ring
        have hmul_int : Integrable (fun z ↦ (2 * m) * ‖φ z‖) μ := hφ_int.const_mul (2 * m)
        have hsub_int : Integrable (fun z ↦ ‖φ z‖ ^ 2 - (2 * m) * ‖φ z‖) μ :=
          hφ2_int.sub hmul_int
        rw [hexp, integral_add hsub_int (integrable_const (m ^ 2)),
          integral_sub hφ2_int hmul_int, integral_const_mul,
          integral_const, probReal_univ, one_smul] at h0
        linarith
      exact (pow_le_pow_left₀ (norm_nonneg _) h1_le 2).trans hcs
    obtain ⟨Ch, hCh⟩ := hh_bdd
    have hj1 : ‖∫ t : UnitAddCircle, h_err (x + fun i ↦ v i • t)‖ ^ 2 ≤
        ∫ t : UnitAddCircle, ‖h_err (x + fun i ↦ v i • t)‖ ^ 2 :=
      hjensen volume (fun t ↦ h_err (x + fun i ↦ v i • t)) (by
        have h1m : Measurable (fun t : UnitAddCircle ↦
            E.indicator (fun _ ↦ (1 : ℂ)) (x + fun i ↦ v i • t)) :=
          (measurable_const.indicator hE_meas).comp
            (by fun_prop : Continuous fun t : UnitAddCircle ↦ x + fun i ↦ v i • t).measurable
        have h2m : Measurable (fun t : UnitAddCircle ↦ g (x + fun i ↦ v i • t)) :=
          (hg_cont.comp (by fun_prop)).measurable
        exact (h1m.sub h2m).aestronglyMeasurable)
        ⟨Ch, fun t ↦ hCh _⟩
    have hj2 : ‖∫ y : UnitAddTorus (Fin d), h_err y‖ ^ 2 ≤
        ∫ y : UnitAddTorus (Fin d), ‖h_err y‖ ^ 2 :=
      hjensen volume h_err hh_meas ⟨Ch, hCh⟩
    linarith
  -- Chebyshev bound on volume Gᶜ
  have hGc_vol : (volume Gᶜ).toReal ≤ 16 * δ ^ 2 / μE ^ 2 := by
    obtain ⟨Ch, hCh⟩ := hh_bdd
    have hprod_int : Integrable (fun p : UnitAddTorus (Fin d) × UnitAddCircle ↦
        ‖h_err (p.1 + fun i ↦ v i • p.2)‖ ^ 2) (volume.prod volume) := by
      refine Integrable.of_bound ?_ (Ch ^ 2) (Filter.Eventually.of_forall fun p ↦ ?_)
      · have hsm : Measurable (fun p : UnitAddTorus (Fin d) × UnitAddCircle ↦
            ‖h_err (p.1 + fun i ↦ v i • p.2)‖ ^ 2) :=
          (((measurable_const.indicator hE_meas).sub hg_cont.measurable).comp
            hflow_meas).norm.pow_const 2
        exact hsm.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hCh _) 2
    have hswap :
        ∫ x : UnitAddTorus (Fin d), ∫ t : UnitAddCircle, ‖h_err (x + fun i ↦ v i • t)‖ ^ 2 =
          ∫ y : UnitAddTorus (Fin d), ‖h_err y‖ ^ 2 := by
      rw [integral_integral_swap hprod_int]
      have hinv : ∀ t : UnitAddCircle,
          ∫ x : UnitAddTorus (Fin d), ‖h_err (x + fun i ↦ v i • t)‖ ^ 2 =
            ∫ y : UnitAddTorus (Fin d), ‖h_err y‖ ^ 2 := fun t ↦
        integral_add_right_eq_self (fun y ↦ ‖h_err y‖ ^ 2) (fun i ↦ v i • t)
      simp_rw [hinv]
      simp
    have hρ_int : Integrable (fun x : UnitAddTorus (Fin d) ↦ (ρ x - μE) ^ 2) volume := by
      refine Integrable.of_bound ((hρ_meas.sub measurable_const).pow_const 2).aestronglyMeasurable
        ((1 + μE) ^ 2) (Filter.Eventually.of_forall fun x ↦ ?_)
      have hρ_nn : 0 ≤ ρ x := integral_nonneg fun t ↦ by
        by_cases ht : (x + fun i ↦ v i • t) ∈ E <;> simp [ht]
      have hρ_le1 : ρ x ≤ 1 := by
        calc
          ρ x ≤ ∫ _ : UnitAddCircle, (1 : ℝ) := by
            refine integral_mono ?_ (integrable_const 1) fun t ↦ ?_
            · refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun t ↦ ?_)
              · exact ((measurable_const.indicator hE_meas).comp
                  (by fun_prop : Continuous fun t : UnitAddCircle ↦
                    x + fun i ↦ v i • t).measurable).aestronglyMeasurable
              · by_cases ht : (x + fun i ↦ v i • t) ∈ E <;> simp [ht]
            · by_cases ht : (x + fun i ↦ v i • t) ∈ E <;> simp [ht]
          _ = 1 := by simp
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hab : |ρ x - μE| ≤ 1 + μE := by
        rw [abs_le]; constructor <;> linarith
      nlinarith [sq_abs (ρ x - μE), abs_nonneg (ρ x - μE)]
    have hrhs_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
        2 * (∫ t : UnitAddCircle, ‖h_err (x + fun i ↦ v i • t)‖ ^ 2) +
        2 * (∫ y : UnitAddTorus (Fin d), ‖h_err y‖ ^ 2)) volume :=
      (hprod_int.integral_prod_left.const_mul 2).add (integrable_const _)
    have hL2_ρ : ∫ x : UnitAddTorus (Fin d), (ρ x - μE) ^ 2 ≤ 4 * δ ^ 2 := by
      calc
        ∫ x : UnitAddTorus (Fin d), (ρ x - μE) ^ 2
          ≤ ∫ x : UnitAddTorus (Fin d),
              (2 * (∫ t : UnitAddCircle, ‖h_err (x + fun i ↦ v i • t)‖ ^ 2) +
                2 * (∫ y : UnitAddTorus (Fin d), ‖h_err y‖ ^ 2)) :=
            integral_mono hρ_int hrhs_int hρ_sub_bound
        _ = 2 * (∫ x : UnitAddTorus (Fin d), ∫ t : UnitAddCircle,
              ‖h_err (x + fun i ↦ v i • t)‖ ^ 2) +
            2 * (∫ y : UnitAddTorus (Fin d), ‖h_err y‖ ^ 2) := by
            rw [integral_add (hprod_int.integral_prod_left.const_mul 2) (integrable_const _),
              integral_const_mul, integral_const, probReal_univ, one_smul]
        _ = 4 * (∫ y : UnitAddTorus (Fin d), ‖h_err y‖ ^ 2) := by rw [hswap]; ring
        _ ≤ 4 * δ ^ 2 := by linarith [hL2_err]
    have hcheb :
        (μE ^ 2 / 4) * (volume Gᶜ).toReal ≤ ∫ x : UnitAddTorus (Fin d), (ρ x - μE) ^ 2 := by
      calc
        (μE ^ 2 / 4) * (volume Gᶜ).toReal
          = ∫ _ in Gᶜ, (μE ^ 2 / 4) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
        _ ≤ ∫ x in Gᶜ, (ρ x - μE) ^ 2 := by
              refine setIntegral_mono_on (integrableOn_const (measure_ne_top volume Gᶜ))
                hρ_int.integrableOn hG_meas.compl fun x hx ↦ ?_
              have hlt : ρ x < μE / 2 := not_le.mp hx
              nlinarith
        _ ≤ ∫ x : UnitAddTorus (Fin d), (ρ x - μE) ^ 2 :=
              setIntegral_le_integral hρ_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    rw [le_div_iff₀ (sq_pos_of_pos hμE_pos)]
    linarith
  -- Pointwise 1D Turán L² along the v-flow for every x ∈ G
  have hslice_turan : ∀ x ∈ G,
      ∫ t : UnitAddCircle, ‖P (x + fun i ↦ v i • t)‖ ^ 2 ≤
        (128 / μE) ^ (2 * S.card) *
          ∫ t : UnitAddCircle, E.indicator (fun y ↦ ‖P y‖ ^ 2) (x + fun i ↦ v i • t) := by
    intro x hx
    have hρ_ge : μE / 2 ≤ ρ x := hx
    have hρ_pos : 0 < ρ x := by linarith
    have hslice := turan_l2_slice (S := S) c hE_meas v x hρ_pos
    have hratio : 64 / ρ x ≤ 128 / μE := by
      have h1 : 64 / ρ x ≤ 64 / (μE / 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) hρ_ge
      linarith [show 64 / (μE / 2) = 128 / μE by ring]
    have hpow : (64 / ρ x) ^ (2 * S.card) ≤ (128 / μE) ^ (2 * S.card) :=
      pow_le_pow_left₀ (div_nonneg (by norm_num) hρ_pos.le) hratio _
    have hint_nn : 0 ≤
        ∫ t : UnitAddCircle, E.indicator (fun y ↦ ‖P y‖ ^ 2) (x + fun i ↦ v i • t) :=
      integral_nonneg fun t ↦ by by_cases ht : (x + fun i ↦ v i • t) ∈ E <;> simp [ht]
    exact hslice.trans (mul_le_mul_of_nonneg_right hpow hint_nn)
  -- Integrate hslice_turan over x ∈ G and apply Fubini + translation invariance
  have hP2_prod_int : Integrable (fun p : UnitAddTorus (Fin d) × UnitAddCircle ↦
      G.indicator (fun y ↦ ‖P y‖ ^ 2) (p.1 + fun i ↦ v i • p.2)) (volume.prod volume) := by
    refine Integrable.of_bound ?_ (M_P ^ 2) (Filter.Eventually.of_forall fun p ↦ ?_)
    · have hm : Measurable (fun p : UnitAddTorus (Fin d) × UnitAddCircle ↦
          G.indicator (fun y ↦ ‖P y‖ ^ 2) (p.1 + fun i ↦ v i • p.2)) :=
        ((hP_cont.measurable.norm.pow_const 2).indicator hG_meas).comp hflow_meas
      exact hm.aestronglyMeasurable
    · by_cases hp : (p.1 + fun i ↦ v i • p.2) ∈ G
      · simp only [Set.indicator_of_mem hp, Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hP_bound _) 2
      · simp only [Set.indicator_of_notMem hp, norm_zero]
        exact sq_nonneg M_P
  have hPE_prod_int : Integrable (fun p : UnitAddTorus (Fin d) × UnitAddCircle ↦
      E.indicator (fun y ↦ ‖P y‖ ^ 2) (p.1 + fun i ↦ v i • p.2)) (volume.prod volume) := by
    refine Integrable.of_bound ?_ (M_P ^ 2) (Filter.Eventually.of_forall fun p ↦ ?_)
    · have hm : Measurable (fun p : UnitAddTorus (Fin d) × UnitAddCircle ↦
          E.indicator (fun y ↦ ‖P y‖ ^ 2) (p.1 + fun i ↦ v i • p.2)) :=
        ((hP_cont.measurable.norm.pow_const 2).indicator hE_meas).comp hflow_meas
      exact hm.aestronglyMeasurable
    · by_cases hp : (p.1 + fun i ↦ v i • p.2) ∈ E
      · simp only [Set.indicator_of_mem hp, Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hP_bound _) 2
      · simp only [Set.indicator_of_notMem hp, norm_zero]
        exact sq_nonneg M_P
  have hlhs_fubini :
      ∫ x : UnitAddTorus (Fin d),
          ∫ t : UnitAddCircle, G.indicator (fun y ↦ ‖P y‖ ^ 2) (x + fun i ↦ v i • t) =
        ∫ x in G, ‖P x‖ ^ 2 := by
    rw [integral_integral_swap hP2_prod_int]
    have hinv : ∀ t : UnitAddCircle,
        ∫ x : UnitAddTorus (Fin d), G.indicator (fun y ↦ ‖P y‖ ^ 2) (x + fun i ↦ v i • t) =
          ∫ y : UnitAddTorus (Fin d), G.indicator (fun y ↦ ‖P y‖ ^ 2) y := fun t ↦
      integral_add_right_eq_self (G.indicator fun y ↦ ‖P y‖ ^ 2) (fun i ↦ v i • t)
    simp_rw [hinv]
    simp [integral_indicator hG_meas]
  have hrhs_fubini :
      ∫ x : UnitAddTorus (Fin d),
          ∫ t : UnitAddCircle, E.indicator (fun y ↦ ‖P y‖ ^ 2) (x + fun i ↦ v i • t) =
        ∫ x in E, ‖P x‖ ^ 2 := by
    rw [integral_integral_swap hPE_prod_int]
    have hinv : ∀ t : UnitAddCircle,
        ∫ x : UnitAddTorus (Fin d), E.indicator (fun y ↦ ‖P y‖ ^ 2) (x + fun i ↦ v i • t) =
          ∫ y : UnitAddTorus (Fin d), E.indicator (fun y ↦ ‖P y‖ ^ 2) y := fun t ↦
      integral_add_right_eq_self (E.indicator fun y ↦ ‖P y‖ ^ 2) (fun i ↦ v i • t)
    simp_rw [hinv]
    simp [integral_indicator hE_meas]
  have hG_bound : ∫ x in G, ‖P x‖ ^ 2 ≤ (128 / μE) ^ (2 * S.card) * ∫ x in E, ‖P x‖ ^ 2 := by
    rw [← hlhs_fubini, ← hrhs_fubini, ← integral_const_mul]
    refine integral_mono hP2_prod_int.integral_prod_left
      (hPE_prod_int.integral_prod_left.const_mul _) fun x ↦ ?_
    by_cases hxG : x ∈ G
    · have heq : ∀ t : UnitAddCircle,
          G.indicator (fun y ↦ ‖P y‖ ^ 2) (x + fun i ↦ v i • t) = ‖P (x + fun i ↦ v i • t)‖ ^ 2 :=
        fun t ↦ Set.indicator_of_mem ((hG_inv x t).mpr hxG) _
      simp_rw [heq]
      exact hslice_turan x hxG
    · have heq : ∀ t : UnitAddCircle,
          G.indicator (fun y ↦ ‖P y‖ ^ 2) (x + fun i ↦ v i • t) = 0 :=
        fun t ↦ Set.indicator_of_notMem (fun h ↦ hxG ((hG_inv x t).mp h)) _
      simp_rw [heq, integral_zero]
      exact mul_nonneg (pow_nonneg (div_nonneg (by norm_num) hμE_pos.le) _)
        (integral_nonneg fun t ↦ by by_cases ht : (x + fun i ↦ v i • t) ∈ E <;> simp [ht])
  have hP2_int : Integrable (fun x : UnitAddTorus (Fin d) ↦ ‖P x‖ ^ 2) volume :=
    (hP_cont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsplit : (∫ x : UnitAddTorus (Fin d), ‖P x‖ ^ 2) =
      (∫ x in G, ‖P x‖ ^ 2) + ∫ x in Gᶜ, ‖P x‖ ^ 2 :=
    (integral_add_compl hG_meas hP2_int).symm
  have hGc_int : ∫ x in Gᶜ, ‖P x‖ ^ 2 ≤ ε := by
    calc
      ∫ x in Gᶜ, ‖P x‖ ^ 2
        ≤ ∫ _ in Gᶜ, M_P ^ 2 :=
          setIntegral_mono_on hP2_int.integrableOn (integrableOn_const (measure_ne_top volume Gᶜ))
            hG_meas.compl fun x _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hP_bound x) 2
      _ = (volume Gᶜ).toReal * M_P ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      _ ≤ (16 * δ ^ 2 / μE ^ 2) * M_P ^ 2 := mul_le_mul_of_nonneg_right hGc_vol (sq_nonneg _)
      _ = (16 * (ε * μE ^ 2 / (16 * (M_P ^ 2 + 1))) / μE ^ 2) * M_P ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
      _ ≤ ε := by
          have hden : 0 < M_P ^ 2 + 1 := by positivity
          have hμ_ne : μE ≠ 0 := hμE_pos.ne'
          have h1 : (16 * (ε * μE ^ 2 / (16 * (M_P ^ 2 + 1))) / μE ^ 2) * M_P ^ 2 =
              ε * (M_P ^ 2 / (M_P ^ 2 + 1)) := by field_simp
          rw [h1]
          have hfrac : M_P ^ 2 / (M_P ^ 2 + 1) ≤ 1 := by
            rw [div_le_one hden]; linarith
          nlinarith
  linarith

/-- **Multidimensional torus Turán `L²` lemma**: for any finite set of integer frequencies
`S : Finset (Fin d → ℤ)`, coefficients `c : (Fin d → ℤ) → ℂ`, and measurable subset
`E ⊆ [0, 1)^d` with `0 < volume E`,
`∫ x in unitCube d, ‖P x‖ ^ 2 ≤ (128 / (volume E).toReal) ^ (2 * S.card) * ∫ x in E, ‖P x‖ ^ 2`
where `P x = ∑ k ∈ S, c k * exp (2πi ⟨k, x⟩)`. -/
theorem turan_l2_multi_dim {d : ℕ} {S : Finset (Fin d → ℤ)} (c : (Fin d → ℤ) → ℂ)
    {E : Set (Fin d → ℝ)} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ unitCube d)
    (hE_vol : 0 < volume E) :
    ∫ x in unitCube d,
        ‖∑ k ∈ S, c k * Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (k i : ℂ) * (x i : ℂ))‖ ^ 2 ≤
      (128 / (volume E).toReal) ^ (2 * S.card) *
        ∫ x in E,
          ‖∑ k ∈ S, c k * Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (k i : ℂ) * (x i : ℂ))‖ ^ 2 := by
  set IocCube : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Set.Ioc (0 : ℝ) 1}
  have hIoc_meas : MeasurableSet IocCube := by
    have hEq : IocCube = Set.pi Set.univ fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1 := by
      ext y; simp [IocCube]
    rw [hEq]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  set eqv := UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ)
  set E' : Set (UnitAddTorus (Fin d)) := eqv ⁻¹' {y | y.1 ∈ E}
  have hE'_meas : MeasurableSet E' :=
    (hE_meas.preimage measurable_subtype_coe).preimage eqv.measurable
  have hIoc_eq : ∀ x : Fin d → ℝ, x ∈ IocCube →
      ((fun i ↦ (x i : UnitAddCircle)) ∈ E' ↔ x ∈ E) := by
    intro x hx
    have hx' : ∀ i : Fin d, x i ∈ Set.Ioc ((0 : Fin d → ℝ) i) ((0 : Fin d → ℝ) i + 1) := by
      simpa [IocCube] using hx
    change (eqv (eqv.symm ⟨x, hx'⟩)).1 ∈ E ↔ x ∈ E
    simp
  have hE'_vol : volume E' = volume E := by
    have h1 := UnitAddTorus.lintegral_preimage (d := Fin d)
      (E'.indicator (fun _ ↦ (1 : ℝ≥0∞))) 0
    rw [lintegral_indicator hE'_meas, setLIntegral_const, one_mul] at h1
    simp only [Pi.zero_apply, zero_add] at h1
    rw [h1]
    have h2 :
        ∫⁻ x in IocCube, E'.indicator (fun _ ↦ (1 : ℝ≥0∞)) (fun i ↦ (x i : UnitAddCircle)) =
        ∫⁻ x in IocCube, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
      refine setLIntegral_congr_fun hIoc_meas fun x hx ↦ ?_
      by_cases hxE : x ∈ E
      · rw [Set.indicator_of_mem ((hIoc_eq x hx).mpr hxE), Set.indicator_of_mem hxE]
      · rw [Set.indicator_of_notMem (fun h ↦ hxE ((hIoc_eq x hx).mp h)),
          Set.indicator_of_notMem hxE]
    change ∫⁻ x in IocCube, E'.indicator (fun _ ↦ (1 : ℝ≥0∞)) (fun i ↦ (x i : UnitAddCircle)) =
      volume E
    rw [h2, setLIntegral_congr (unitCube_ae_eq_Ioc d).symm,
      ← lintegral_indicator (measurableSet_unitCube d)]
    have hind : (unitCube d).indicator (E.indicator (fun _ ↦ (1 : ℝ≥0∞))) =
        E.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x
      by_cases hxE : x ∈ E
      · simp [hxE, hE_sub hxE]
      · simp [hxE]
    rw [hind, lintegral_indicator hE_meas, setLIntegral_const, one_mul]
  have hturan := turan_l2_unitAddTorus (S := S) c hE'_meas (hE'_vol ▸ hE_vol)
  rw [hE'_vol] at hturan
  have hlhs :
      ∫ x : UnitAddTorus (Fin d), ‖∑ k ∈ S, c k * UnitAddTorus.mFourier k x‖ ^ 2 =
        ∫ x in unitCube d,
          ‖∑ k ∈ S, c k * Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (k i : ℂ) * (x i : ℂ))‖ ^ 2 := by
    rw [UnitAddTorus.integral_preimage _ 0]
    simp only [Pi.zero_apply, zero_add, mFourier_eq_exp_sum]
    exact setIntegral_congr_set (unitCube_ae_eq_Ioc d).symm
  have hrhs :
      ∫ x in E', ‖∑ k ∈ S, c k * UnitAddTorus.mFourier k x‖ ^ 2 =
        ∫ x in E,
          ‖∑ k ∈ S, c k * Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (k i : ℂ) * (x i : ℂ))‖ ^ 2 := by
    rw [← integral_indicator hE'_meas, UnitAddTorus.integral_preimage _ 0]
    simp only [Pi.zero_apply, zero_add]
    have hcongr :
        ∫ x in IocCube,
          E'.indicator (fun y ↦ ‖∑ k ∈ S, c k * UnitAddTorus.mFourier k y‖ ^ 2)
            (fun i ↦ (x i : UnitAddCircle)) =
        ∫ x in IocCube,
          E.indicator (fun x ↦ ‖∑ k ∈ S, c k * Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (k i : ℂ) * (x i : ℂ))‖ ^ 2) x := by
      refine setIntegral_congr_fun hIoc_meas fun x hx ↦ ?_
      by_cases hxE : x ∈ E
      · rw [Set.indicator_of_mem ((hIoc_eq x hx).mpr hxE), Set.indicator_of_mem hxE]
        simp only [mFourier_eq_exp_sum]
      · rw [Set.indicator_of_notMem (fun h ↦ hxE ((hIoc_eq x hx).mp h)),
          Set.indicator_of_notMem hxE]
    change ∫ x in IocCube,
        E'.indicator (fun y ↦ ‖∑ k ∈ S, c k * UnitAddTorus.mFourier k y‖ ^ 2)
          (fun i ↦ (x i : UnitAddCircle)) = _
    rw [hcongr, setIntegral_congr_set (unitCube_ae_eq_Ioc d).symm,
      ← integral_indicator (measurableSet_unitCube d)]
    have hind :
        (unitCube d).indicator (E.indicator (fun x ↦
          ‖∑ k ∈ S, c k * Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (k i : ℂ) * (x i : ℂ))‖ ^ 2)) =
        E.indicator (fun x ↦
          ‖∑ k ∈ S, c k * Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (k i : ℂ) * (x i : ℂ))‖ ^ 2) := by
      ext x
      by_cases hxE : x ∈ E
      · simp [hxE, hE_sub hxE]
      · simp [hxE]
    rw [hind, integral_indicator hE_meas]
  rwa [hlhs, hrhs] at hturan

/-- **Half-measure multidimensional torus Turán `L²` corollary**: when `(1 / 2 : ℝ≥0∞) ≤ volume E`,
`PaperLib.turan_l2_multi_dim` simplifies to the constant `2 ^ (16 * S.card)`. -/
theorem turan_l2_multi_dim_of_half_le {d : ℕ} {S : Finset (Fin d → ℤ)} (c : (Fin d → ℤ) → ℂ)
    {E : Set (Fin d → ℝ)} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ unitCube d)
    (hE_vol : (1 / 2 : ℝ≥0∞) ≤ volume E) :
    ∫ x in unitCube d,
        ‖∑ k ∈ S, c k * Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (k i : ℂ) * (x i : ℂ))‖ ^ 2 ≤
      (2 : ℝ) ^ (16 * S.card) *
        ∫ x in E,
          ‖∑ k ∈ S, c k * Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (k i : ℂ) * (x i : ℂ))‖ ^ 2 := by
  have hE_pos : 0 < volume E := lt_of_lt_of_le (by norm_num) hE_vol
  have hE_fin : volume E ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_unitCube]; exact ENNReal.one_ne_top) (measure_mono hE_sub)
  have hE_half : (1 / 2 : ℝ) ≤ (volume E).toReal := by
    have := ENNReal.toReal_mono hE_fin hE_vol
    simpa [ENNReal.toReal_div] using this
  have hE_pos_r : 0 < (volume E).toReal := by linarith
  have hdiv : 128 / (volume E).toReal ≤ (2 : ℝ) ^ 8 := by
    have h1 : 128 / (volume E).toReal ≤ 128 / (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hE_half
    linarith [show (128 : ℝ) / (1 / 2 : ℝ) = (2 : ℝ) ^ 8 by norm_num]
  have hpow : (128 / (volume E).toReal) ^ (2 * S.card) ≤ (2 : ℝ) ^ (16 * S.card) := by
    calc
      (128 / (volume E).toReal) ^ (2 * S.card)
        ≤ ((2 : ℝ) ^ 8) ^ (2 * S.card) :=
          pow_le_pow_left₀ (div_nonneg (by norm_num) hE_pos_r.le) hdiv _
      _ = (2 : ℝ) ^ (16 * S.card) := by
          rw [← pow_mul]
          congr 1
          ring
  have hturan := turan_l2_multi_dim (S := S) c hE_meas hE_sub hE_pos
  have hint_nn : 0 ≤ ∫ x in E,
      ‖∑ k ∈ S, c k * Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, (k i : ℂ) * (x i : ℂ))‖ ^ 2 :=
    setIntegral_nonneg hE_meas fun _ _ ↦ sq_nonneg _
  exact hturan.trans (mul_le_mul_of_nonneg_right hpow hint_nn)

private example :
    let E : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ico (0 : ℝ) (1 / 2)
    let S : Finset (Fin 1 → ℤ) := {0, fun _ ↦ 1}
    ∫ x in unitCube 1,
        ‖∑ k ∈ S, (1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin 1, (k i : ℂ) * (x i : ℂ))‖ ^ 2 ≤
      (128 / (volume E).toReal) ^ (2 * S.card) *
        ∫ x in E,
          ‖∑ k ∈ S, (1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin 1, (k i : ℂ) * (x i : ℂ))‖ ^ 2 := by
  intro E S
  have hE_meas : MeasurableSet E := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hE_sub : E ⊆ unitCube 1 := fun x hx i hi ↦
    Set.Ico_subset_Ico_right (by norm_num) (hx i hi)
  have hE_vol : 0 < volume E := by
    have hvol : volume E = 1 / 2 := by
      simp [E, MeasureTheory.volume_pi, Measure.pi_pi, Real.volume_Ico]
    rw [hvol]
    norm_num
  exact turan_l2_multi_dim (d := 1) (S := S) (fun _ ↦ 1) hE_meas hE_sub hE_vol

/-- **Multidimensional Parseval identity on `[0, 1)^d`**: for any `f ∈ L²([0, 1)^d; ℂ)`,
the sum of squared norms of its `ℤ^d`-indexed Fourier coefficients equals `∫_{[0, 1)^d} ‖f‖ ^ 2`. -/
theorem hasSum_sq_fourierCoeff_unitCube {d : ℕ} {f : (Fin d → ℝ) → ℂ}
    (hf : MemLp f 2 (volume.restrict (unitCube d))) :
    HasSum (fun k : Fin d → ℤ ↦
        ‖∫ x in unitCube d,
          f x * Complex.exp (-2 * Real.pi * Complex.I *
            ∑ i : Fin d, (k i : ℂ) * (x i : ℂ))‖ ^ 2)
      (∫ x in unitCube d, ‖f x‖ ^ 2) := by
  set IocCube : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Set.Ioc (0 : ℝ) 1}
  set eqv := UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ)
  set F : UnitAddTorus (Fin d) → ℂ := fun t ↦ f (eqv t).1
  have hIoc_meas : MeasurableSet IocCube := by
    have hEq : IocCube = Set.pi Set.univ fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1 := by
      ext y; simp [IocCube]
    rw [hEq]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hf_Ioc : MemLp f 2 (volume.restrict IocCube) := by
    rwa [Measure.restrict_congr_set (unitCube_ae_eq_Ioc d)] at hf
  have hF_memLp : MemLp F 2 (volume : Measure (UnitAddTorus (Fin d))) := by
    have hmp := UnitAddTorus.measurePreserving_equivPiIoc (0 : Fin d → ℝ)
    let S_set : Set (Fin d → ℝ) :=
      {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin d → ℝ) i) ((0 : Fin d → ℝ) i + 1)}
    have hIoc_eq : S_set = IocCube := by
      simp [S_set, IocCube]
    have hsub : MemLp (fun y : S_set ↦ f y.1) 2
        (Measure.comap (Subtype.val : S_set → Fin d → ℝ) volume) := by
      have hmap : Measure.map (Subtype.val : S_set → Fin d → ℝ)
            (Measure.comap (Subtype.val : S_set → Fin d → ℝ) (volume : Measure (Fin d → ℝ))) =
          volume.restrict IocCube := by
        rw [map_comap_subtype_coe (hIoc_eq ▸ hIoc_meas) volume, hIoc_eq]
      exact (memLp_map_measure_iff
        (μ := Measure.comap (Subtype.val : S_set → Fin d → ℝ) volume)
        (f := (Subtype.val : S_set → Fin d → ℝ)) (g := f)
        (hmap ▸ hf_Ioc.aestronglyMeasurable)
        measurable_subtype_coe.aemeasurable).mp (hmap ▸ hf_Ioc)
    exact hsub.comp_measurePreserving hmp
  set Flp : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := hF_memLp.toLp F
  have hpars := UnitAddTorus.hasSum_sq_mFourierCoeff Flp
  have hF_eq : ∀ x : Fin d → ℝ, x ∈ IocCube → F (fun i ↦ (x i : UnitAddCircle)) = f x := by
    intro x hx
    have hx' : ∀ i : Fin d, x i ∈ Set.Ioc ((0 : Fin d → ℝ) i) ((0 : Fin d → ℝ) i + 1) := by
      simpa [IocCube] using hx
    change f (eqv (eqv.symm ⟨x, hx'⟩)).1 = f x
    simp
  have hcoeff : ∀ k : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff Flp k =
        ∫ x in unitCube d,
          f x * Complex.exp (-2 * Real.pi * Complex.I *
            ∑ i : Fin d, (k i : ℂ) * (x i : ℂ)) := by
    intro k
    have h1 : UnitAddTorus.mFourierCoeff Flp k = UnitAddTorus.mFourierCoeff F k := by
      simp only [UnitAddTorus.mFourierCoeff]
      refine integral_congr_ae ?_
      filter_upwards [hF_memLp.coeFn_toLp] with t ht
      rw [ht]
    rw [h1, UnitAddTorus.mFourierCoeff_eq_integral F k 0]
    simp only [Pi.zero_apply, zero_add, smul_eq_mul]
    change ∫ x in IocCube,
        (UnitAddTorus.mFourier (-k)) (fun i ↦ (x i : UnitAddCircle)) *
          F (fun i ↦ (x i : UnitAddCircle)) = _
    rw [setIntegral_congr_fun hIoc_meas fun x hx ↦ ?_]
    · exact setIntegral_congr_set (unitCube_ae_eq_Ioc d).symm
    · rw [hF_eq x hx, mFourier_eq_exp_sum (-k) x, mul_comm]
      congr 2
      simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
      ring
  have hnorm :
      ∫ t : UnitAddTorus (Fin d), ‖Flp t‖ ^ 2 = ∫ x in unitCube d, ‖f x‖ ^ 2 := by
    have h1 : ∫ t : UnitAddTorus (Fin d), ‖Flp t‖ ^ 2 = ∫ t : UnitAddTorus (Fin d), ‖F t‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hF_memLp.coeFn_toLp] with t ht
      rw [ht]
    rw [h1, UnitAddTorus.integral_preimage _ 0]
    simp only [Pi.zero_apply, zero_add]
    change ∫ x in IocCube, ‖F (fun i ↦ (x i : UnitAddCircle))‖ ^ 2 = _
    rw [setIntegral_congr_fun hIoc_meas fun x hx ↦ by rw [hF_eq x hx]]
    exact setIntegral_congr_set (unitCube_ae_eq_Ioc d).symm
  simp_rw [hcoeff, hnorm] at hpars
  exact hpars

/-- Exact `L²` norm formula for a finite multivariate trigonometric polynomial on `[0, 1)^d`. -/
theorem integral_unitCube_trigPoly_sq {d : ℕ} (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    ∫ x in unitCube d,
        ‖∑ k ∈ S, c k * Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (k i : ℂ) * (x i : ℂ))‖ ^ 2 =
      ∑ k ∈ S, ‖c k‖ ^ 2 := by
  classical
  have hpre :
      ∫ x in unitCube d,
          ‖∑ k ∈ S, c k * Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (k i : ℂ) * (x i : ℂ))‖ ^ 2 =
        ∫ t : UnitAddTorus (Fin d), ‖∑ k ∈ S, c k * UnitAddTorus.mFourier k t‖ ^ 2 := by
    rw [UnitAddTorus.integral_preimage _ 0]
    simp only [Pi.zero_apply, zero_add, mFourier_eq_exp_sum]
    exact setIntegral_congr_set (unitCube_ae_eq_Ioc d)
  rw [hpre]
  set v : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    ∑ k ∈ S, c k • UnitAddTorus.mFourierLp (d := Fin d) 2 k
  have hv_ae : (v : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
      fun t ↦ ∑ k ∈ S, c k * UnitAddTorus.mFourier k t := by
    have h1 := coeFn_finset_sum_Lp S (fun k ↦ c k • UnitAddTorus.mFourierLp (d := Fin d) 2 k)
    have h2 : ∀ k ∈ S,
        (⇑(c k • UnitAddTorus.mFourierLp (d := Fin d) 2 k) : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
          fun t ↦ c k * UnitAddTorus.mFourier k t := by
      intro k _
      filter_upwards [Lp.coeFn_smul (c k) (UnitAddTorus.mFourierLp (d := Fin d) 2 k),
        UnitAddTorus.coeFn_mFourierLp (d := Fin d) 2 k] with t ht1 ht2
      rw [ht1, Pi.smul_apply, smul_eq_mul, ht2]
    filter_upwards [h1, (Filter.eventually_all_finset S).mpr h2] with t ht1 ht2
    rw [ht1]
    exact Finset.sum_congr rfl fun k hk ↦ ht2 k hk
  have hint_eq : ∫ t : UnitAddTorus (Fin d), ‖∑ k ∈ S, c k * UnitAddTorus.mFourier k t‖ ^ 2 =
      ‖v‖ ^ 2 := by
    have hre : ‖v‖ ^ 2 = RCLike.re ⟪v, v⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) v).symm
    rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner v v)]
    refine integral_congr_ae ?_
    filter_upwards [hv_ae] with t ht
    rw [inner_self_eq_norm_sq (𝕜 := ℂ), ht]
  rw [hint_eq]
  have horth := orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d))
  have hinner : ⟪v, v⟫_ℂ = ∑ k ∈ S, ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
    simp only [v, sum_inner, inner_sum, inner_smul_left, inner_smul_right, horth]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp only [ite_true, mul_one]
      rw [Complex.mul_conj', Complex.ofReal_pow]
    · intro l _ hlk
      simp [hlk]
    · intro hnot; exact (hnot hk).elim
  have hre_v : ‖v‖ ^ 2 = RCLike.re ⟪v, v⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) v).symm
  rw [hre_v, hinner, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Complex.ofReal_re (‖c k‖ ^ 2)

end UnitAddTorusInternal

section UnitCubeTiling

/-- Membership characterization of the half-open unit cube `unitCube d = [0, 1)^d`. -/
lemma NazarovJaming.mem_unitCube {d : ℕ} {x : Fin d → ℝ} :
    x ∈ unitCube d ↔ ∀ i : Fin d, x i ∈ Set.Ico (0 : ℝ) 1 := by
  simp [unitCube]

/-- The `ℤ^d`-translates of `unitCube d` cover `Fin d → ℝ`. -/
lemma iUnion_translate_unitCube (d : ℕ) :
    (⋃ k : Fin d → ℤ, (fun η : Fin d → ℝ ↦ η + fun i ↦ (k i : ℝ)) '' unitCube d) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
  refine ⟨fun i ↦ ⌊x i⌋, fun i ↦ x i - (⌊x i⌋ : ℝ), mem_unitCube.mpr fun i ↦ ?_, by ext i; simp⟩
  exact ⟨sub_nonneg.mpr (Int.floor_le (x i)), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (x i))⟩

/-- Distinct `ℤ^d`-translates of `unitCube d` are pairwise disjoint. -/
lemma pairwise_disjoint_translate_unitCube (d : ℕ) :
    Pairwise fun k₁ k₂ : Fin d → ℤ ↦
      Disjoint ((fun η : Fin d → ℝ ↦ η + fun i ↦ (k₁ i : ℝ)) '' unitCube d)
        ((fun η : Fin d → ℝ ↦ η + fun i ↦ (k₂ i : ℝ)) '' unitCube d) := by
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  rintro x ⟨η₁, hη₁, rfl⟩ ⟨η₂, hη₂, hEq⟩
  apply hne
  ext i
  have hi : η₂ i + (k₂ i : ℝ) = η₁ i + (k₁ i : ℝ) := congrFun hEq i
  have h1 := mem_unitCube.mp hη₁ i
  have h2 := mem_unitCube.mp hη₂ i
  have hlt1 : (k₁ i : ℝ) < (k₂ i : ℝ) + 1 := by linarith [h1.1, h2.2]
  have hlt2 : (k₂ i : ℝ) < (k₁ i : ℝ) + 1 := by linarith [h2.1, h1.2]
  have hle1 : k₁ i ≤ k₂ i := Int.lt_add_one_iff.mp (by exact_mod_cast hlt1)
  have hle2 : k₂ i ≤ k₁ i := Int.lt_add_one_iff.mp (by exact_mod_cast hlt2)
  exact le_antisymm hle1 hle2

/-- Lebesgue integral over `Fin d → ℝ` equals the `unitCube d` integral of its
`ℤ^d`-periodization. -/
lemma lintegral_unitCube_tsum_translate {d : ℕ} {f : (Fin d → ℝ) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x : Fin d → ℝ, f x =
      ∫⁻ η in unitCube d, ∑' k : Fin d → ℤ, f (η + fun i ↦ (k i : ℝ)) := by
  have hmeas_tile : ∀ k : Fin d → ℤ,
      MeasurableSet ((fun η : Fin d → ℝ ↦ η + fun i ↦ (k i : ℝ)) '' unitCube d) := by
    intro k
    have heq : (fun η : Fin d → ℝ ↦ η + fun i ↦ (k i : ℝ)) '' unitCube d =
        (fun x : Fin d → ℝ ↦ x - fun i ↦ (k i : ℝ)) ⁻¹' unitCube d := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨η, hη, rfl⟩; simpa using hη
      · intro hx; exact ⟨x - fun i ↦ (k i : ℝ), hx, by abel⟩
    rw [heq]
    exact (measurableSet_unitCube d).preimage (measurable_id.sub measurable_const)
  calc
    ∫⁻ x : Fin d → ℝ, f x
      = ∫⁻ x in (⋃ k : Fin d → ℤ,
          (fun η : Fin d → ℝ ↦ η + fun i ↦ (k i : ℝ)) '' unitCube d), f x := by
        rw [iUnion_translate_unitCube d, Measure.restrict_univ]
    _ = ∑' k : Fin d → ℤ,
          ∫⁻ x in ((fun η : Fin d → ℝ ↦ η + fun i ↦ (k i : ℝ)) '' unitCube d), f x :=
        lintegral_iUnion hmeas_tile (pairwise_disjoint_translate_unitCube d) f
    _ = ∑' k : Fin d → ℤ, ∫⁻ η in unitCube d, f (η + fun i ↦ (k i : ℝ)) := by
        refine tsum_congr fun k ↦ ?_
        let Tk : Set (Fin d → ℝ) := (fun η : Fin d → ℝ ↦ η + fun i ↦ (k i : ℝ)) '' unitCube d
        have h1 : ∫⁻ x in Tk, f x = ∫⁻ x, Tk.indicator f x :=
          (lintegral_indicator (hmeas_tile k) f).symm
        rw [h1, ← lintegral_add_right_eq_self _ (fun i ↦ (k i : ℝ)),
          ← lintegral_indicator (measurableSet_unitCube d)]
        refine lintegral_congr fun η ↦ ?_
        by_cases hη : η ∈ unitCube d
        · rw [Set.indicator_of_mem hη, Set.indicator_of_mem (Set.mem_image_of_mem _ hη)]
        · rw [Set.indicator_of_notMem hη, Set.indicator_of_notMem]
          rintro ⟨η', hη', hEq⟩
          exact hη ((add_right_cancel hEq) ▸ hη')
    _ = ∫⁻ η in unitCube d, ∑' k : Fin d → ℤ, f (η + fun i ↦ (k i : ℝ)) := by
        symm
        exact lintegral_tsum fun k ↦ (hf.comp (measurable_id.add measurable_const)).aemeasurable

/-- Bochner integral over `Fin d → ℝ` of an integrable function supported in finitely many
`ℤ^d`-translates of `unitCube d`. -/
lemma integral_eq_unitCube_sum {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {K₀ : Finset (Fin d → ℤ)} {f : (Fin d → ℝ) → F}
    (hf : Integrable f)
    (hsupp : ∀ x : Fin d → ℝ, (∀ k ∈ K₀, (x - fun i ↦ (k i : ℝ)) ∉ unitCube d) → f x = 0) :
    ∫ x : Fin d → ℝ, f x = ∫ η in unitCube d, ∑ k ∈ K₀, f (η + fun i ↦ (k i : ℝ)) := by
  let T : (Fin d → ℤ) → Set (Fin d → ℝ) := fun k ↦
    (fun η : Fin d → ℝ ↦ η + fun i ↦ (k i : ℝ)) '' unitCube d
  have hT_meas : ∀ k, MeasurableSet (T k) := by
    intro k
    have heq : T k = (fun x : Fin d → ℝ ↦ x - fun i ↦ (k i : ℝ)) ⁻¹' unitCube d := by
      ext x
      simp only [T, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨η, hη, rfl⟩; simpa using hη
      · intro hx; exact ⟨x - fun i ↦ (k i : ℝ), hx, by abel⟩
    rw [heq]
    exact (measurableSet_unitCube d).preimage (measurable_id.sub measurable_const)
  have hU_meas : MeasurableSet (⋃ k ∈ K₀, T k) :=
    Finset.measurableSet_biUnion K₀ fun k _ ↦ hT_meas k
  have hzero : ∫ x : Fin d → ℝ, f x = ∫ x in (⋃ k ∈ K₀, T k), f x := by
    rw [← integral_indicator hU_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ ⋃ k ∈ K₀, T k
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      refine hsupp x fun k hk hmem ↦ hx ?_
      exact Set.mem_biUnion hk ⟨x - fun i ↦ (k i : ℝ), hmem, by abel_nf⟩
  rw [hzero, integral_biUnion_finset K₀ (fun k _ ↦ hT_meas k)
    (fun k₁ _ k₂ _ hne ↦ pairwise_disjoint_translate_unitCube d hne)
    (fun k _ ↦ hf.integrableOn)]
  have hterm : ∀ k ∈ K₀, ∫ x in T k, f x = ∫ η in unitCube d, f (η + fun i ↦ (k i : ℝ)) := by
    intro k _
    rw [← integral_indicator (hT_meas k), ← integral_add_right_eq_self _ (fun i ↦ (k i : ℝ)),
      ← integral_indicator (measurableSet_unitCube d)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only
    by_cases hη : η ∈ unitCube d
    · rw [Set.indicator_of_mem hη, Set.indicator_of_mem (Set.mem_image_of_mem _ hη)]
    · rw [Set.indicator_of_notMem hη, Set.indicator_of_notMem]
      rintro ⟨η', hη', hEq⟩
      exact hη ((add_right_cancel hEq) ▸ hη')
  rw [Finset.sum_congr rfl hterm]
  have hsum : ∀ s : Finset (Fin d → ℤ),
      Integrable (fun η : Fin d → ℝ ↦ ∑ k ∈ s, f (η + fun i ↦ (k i : ℝ)))
          (volume.restrict (unitCube d)) ∧
      ∑ k ∈ s, ∫ η in unitCube d, f (η + fun i ↦ (k i : ℝ)) =
        ∫ η in unitCube d, ∑ k ∈ s, f (η + fun i ↦ (k i : ℝ)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      exact ⟨by simp, by simp⟩
    | cons a s ha ih =>
      have ha_int : Integrable (fun η : Fin d → ℝ ↦ f (η + fun i ↦ (a i : ℝ)))
          (volume.restrict (unitCube d)) := (hf.comp_add_right (fun i ↦ (a i : ℝ))).integrableOn
      refine ⟨?_, ?_⟩
      · refine (ha_int.add ih.1).congr (Filter.Eventually.of_forall fun _ ↦ ?_)
        simp only [Pi.add_apply, Finset.sum_cons]
      · rw [Finset.sum_cons, ih.2, ← integral_add ha_int ih.1]
        simp_rw [Finset.sum_cons]
  exact (hsum K₀).2

end UnitCubeTiling

end PaperLib
