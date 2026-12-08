/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionalSpaces.MixedBesov.Sobolev
public import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

import PaperLib.Analysis.FunctionSpace.MixedBesov.BandpassProjection
import PaperLib.Analysis.FunctionSpace.MixedBesov.HyperbolicCross
import PaperLib.Analysis.FunctionSpace.MixedBesov.LittlewoodPaley
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Gelfand Numbers of Periodic Mixed Sobolev Spaces

This module defines the complex periodic mixed Sobolev norm `UnitAddTorus.mixedSobolevComplexENorm`
and normed space `UnitAddTorus.MixedSobolevSpace d s` on `UnitAddTorus (Fin d)` equipped with
canonical continuous embeddings `MixedSobolevSpace.toContCLM` into `C(UnitAddTorus (Fin d), ℂ)` and
`MixedSobolevSpace.toLpCLM` into `Lp ℂ q volume` for `s > 1 / 2`, proves Van Kien Nguyen's
(2017, Theorems 2.2 & 2.8) Gelfand-number asymptotics for $H^s_{\mathrm{mix}}(\mathbb{T}^d)$ in
$L_q(\mathbb{T}^d)$ ($2 \le q \le \infty$) unconditionally under standard Lean axioms, derives
real-valued corollaries, and proves base-case and sharpness theorems.

## Main declarations

* `UnitAddTorus.mixedSobolevComplexENorm`, `UnitAddTorus.MixedSobolevSpace`: complex
  periodic mixed Sobolev norm and normed space carrier.
* `UnitAddTorus.MixedSobolevSpace.toContCLM`, `UnitAddTorus.MixedSobolevSpace.toLpCLM`:
  canonical continuous linear embeddings for `1 / 2 < s`.
* `UnitAddTorus.nguyen_gelfandNumber_mixedSobolev`: Nguyen (2017, Thms. 2.2 & 2.8) Gelfand-number
  asymptotics for `MixedSobolevSpace d s` into `Lp ℂ (ENNReal.ofReal q) volume` (`2 ≤ q < ∞`) and
  `C(UnitAddTorus (Fin d), ℂ)` (`q = ∞`), proved under standard Lean axioms.
* `UnitAddTorus.mixedSobolev_gelfandNumber_lp_real`,
  `UnitAddTorus.mixedSobolev_gelfandNumber_continuous_real`: real-valued Gelfand-number corollaries.
* `UnitAddTorus.mixedSobolev_gelfandNumber_dimZero`,
  `UnitAddTorus.not_nguyen_lowerBound_at_dimZero`, `UnitAddTorus.mixedSobolevSpace_norm_const`:
  base cases and sharpness witness under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ComplexConjugate

namespace UnitAddTorus

open PaperLib.UnitAddTorus

/-! ### 1. Complex Periodic Mixed Sobolev Spaces and Canonical Embeddings -/

/-- Extended-valued complex periodic mixed Sobolev norm
`‖f‖_{H^s_mix(𝕋^d)} = (∑' k, w_s(k) * ‖f̂(k)‖²) ^ (1 / 2) ∈ [0, ∞]`. -/
def mixedSobolevComplexENorm {d : ℕ} (s : ℝ) (f : UnitAddTorus (Fin d) → ℂ) : ℝ≥0∞ :=
  (∑' k : Fin d → ℤ, ENNReal.ofReal (mixedSobolevWeight s k * ‖mFourierCoeff f k‖ ^ 2)) ^
    (1 / 2 : ℝ)

/-- Definitional unfolding of `UnitAddTorus.mixedSobolevComplexENorm`. -/
theorem mixedSobolevComplexENorm_def {d : ℕ} (s : ℝ) (f : UnitAddTorus (Fin d) → ℂ) :
    mixedSobolevComplexENorm s f =
      (∑' k : Fin d → ℤ, ENNReal.ofReal (mixedSobolevWeight s k * ‖mFourierCoeff f k‖ ^ 2)) ^
        (1 / 2 : ℝ) := (rfl)

/-- On real-valued functions coerced to `ℂ`, `mixedSobolevComplexENorm` agrees with
`mixedSobolevENorm`. -/
theorem mixedSobolevComplexENorm_ofReal {d : ℕ} (s : ℝ) (f : UnitAddTorus (Fin d) → ℝ) :
    mixedSobolevComplexENorm s (fun x ↦ (f x : ℂ)) = mixedSobolevENorm s f := by
  rw [mixedSobolevComplexENorm_def, mixedSobolevENorm_def]

/-- Squared complex periodic mixed Sobolev norm as an `ℝ≥0∞` Fourier series. -/
theorem mixedSobolevComplexENorm_sq {d : ℕ} (s : ℝ) (f : UnitAddTorus (Fin d) → ℂ) :
    (mixedSobolevComplexENorm s f) ^ (2 : ℝ) =
      ∑' k : Fin d → ℤ, ENNReal.ofReal (mixedSobolevWeight s k * ‖mFourierCoeff f k‖ ^ 2) := by
  rw [mixedSobolevComplexENorm_def, ← ENNReal.rpow_mul,
    one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]

@[simp] theorem mixedSobolevComplexENorm_zero {d : ℕ} (s : ℝ) :
    mixedSobolevComplexENorm s (0 : UnitAddTorus (Fin d) → ℂ) = 0 := by
  rw [mixedSobolevComplexENorm_def]
  have hterm (k : Fin d → ℤ) :
      ENNReal.ofReal (mixedSobolevWeight s k *
        ‖mFourierCoeff (0 : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2) = 0 := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]; simp
  simp_rw [hterm, tsum_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

theorem mixedSobolevComplexENorm_smul {d : ℕ} (s : ℝ) (c : ℂ) (f : UnitAddTorus (Fin d) → ℂ) :
    mixedSobolevComplexENorm s (c • f) = ENNReal.ofReal ‖c‖ * mixedSobolevComplexENorm s f := by
  rw [mixedSobolevComplexENorm_def, mixedSobolevComplexENorm_def]
  have hterm (k : Fin d → ℤ) :
      ENNReal.ofReal (mixedSobolevWeight s k * ‖mFourierCoeff (c • f) k‖ ^ 2) =
        ENNReal.ofReal (‖c‖ ^ 2) *
          ENNReal.ofReal (mixedSobolevWeight s k * ‖mFourierCoeff f k‖ ^ 2) := by
    rw [mFourierCoeff_smul, smul_eq_mul, norm_mul, mul_pow, ← mul_assoc,
      mul_comm (mixedSobolevWeight s k), mul_assoc, ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [hterm, ENNReal.tsum_mul_left,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.ofReal_pow (norm_nonneg c), ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
    mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]

theorem mixedSobolevComplexENorm_add_le {d : ℕ} (s : ℝ) {f g : UnitAddTorus (Fin d) → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    mixedSobolevComplexENorm s (f + g) ≤
      mixedSobolevComplexENorm s f + mixedSobolevComplexENorm s g := by
  have hnorm_eq (h : UnitAddTorus (Fin d) → ℂ) :
      mixedSobolevComplexENorm s h = eLpNorm (fun k : Fin d → ℤ ↦
        Real.sqrt (mixedSobolevWeight s k) * ‖mFourierCoeff h k‖) 2 Measure.count := by
    rw [mixedSobolevComplexENorm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (measurable_of_countable _).aestronglyMeasurable,
      ENNReal.toReal_ofNat, lintegral_count]
    congr 1; refine tsum_congr fun k ↦ ?_
    have hnn : 0 ≤ Real.sqrt (mixedSobolevWeight s k) * ‖mFourierCoeff h k‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num), Real.rpow_two,
      mul_pow, Real.sq_sqrt (mixedSobolevWeight_nonneg s k)]
  rw [hnorm_eq (f + g), hnorm_eq f, hnorm_eq g]
  refine (eLpNorm_mono (measurable_of_countable _).aestronglyMeasurable fun k ↦ ?_).trans
    (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have htri : ‖mFourierCoeff (f + g) k‖ ≤ ‖mFourierCoeff f k‖ + ‖mFourierCoeff g k‖ := by
    rw [mFourierCoeff_add hf hg]; exact norm_add_le _ _
  rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    Pi.add_apply, Real.norm_of_nonneg (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))]
  exact (mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)).trans_eq (mul_add _ _ _)

private theorem tsum_cauchy_schwarz_complex {α : Type*} [Countable α]
    {u v : α → ℝ} (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : ∑' a, ENNReal.ofReal (u a ^ 2) ≤ ENNReal.ofReal A)
    (h2 : ∑' a, ENNReal.ofReal (v a ^ 2) ≤ ENNReal.ofReal B) :
    Summable (fun a ↦ u a * v a) ∧ (∑' a, u a * v a) ^ 2 ≤ A * B := by
  classical
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq Measure.count
    (by constructor <;> norm_num : (2 : ℝ).HolderConjugate 2)
    (measurable_of_countable fun a ↦ ENNReal.ofReal (u a)).aemeasurable
    (measurable_of_countable fun a ↦ ENNReal.ofReal (v a)).aemeasurable
  simp_rw [lintegral_count] at hhold
  have hsq : (∑' a, ENNReal.ofReal (u a * v a)) ^ (2 : ℝ) ≤ ENNReal.ofReal (A * B) := by
    have hmul : ∀ a, ENNReal.ofReal (u a * v a) = ENNReal.ofReal (u a) * ENNReal.ofReal (v a) :=
      fun a ↦ ENNReal.ofReal_mul (hu a)
    have h1' : ∑' a, ENNReal.ofReal (u a) ^ (2 : ℝ) ≤ ENNReal.ofReal A :=
      (le_of_eq (tsum_congr fun a ↦ by
        rw [ENNReal.ofReal_rpow_of_nonneg (hu a) (by norm_num), Real.rpow_two])).trans h1
    have h2' : ∑' a, ENNReal.ofReal (v a) ^ (2 : ℝ) ≤ ENNReal.ofReal B :=
      (le_of_eq (tsum_congr fun a ↦ by
        rw [ENNReal.ofReal_rpow_of_nonneg (hv a) (by norm_num), Real.rpow_two])).trans h2
    calc (∑' a, ENNReal.ofReal (u a * v a)) ^ (2 : ℝ)
        = (∑' a, ENNReal.ofReal (u a) * ENNReal.ofReal (v a)) ^ (2 : ℝ) := by simp_rw [hmul]
      _ ≤ ((∑' a, ENNReal.ofReal (u a) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
            (∑' a, ENNReal.ofReal (v a) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow hhold (by norm_num)
      _ = (∑' a, ENNReal.ofReal (u a) ^ (2 : ℝ)) * (∑' a, ENNReal.ofReal (v a) ^ (2 : ℝ)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one, ENNReal.rpow_one]
      _ ≤ ENNReal.ofReal A * ENNReal.ofReal B := mul_le_mul' h1' h2'
      _ = ENNReal.ofReal (A * B) := (ENNReal.ofReal_mul hA).symm
  have hfin : ∑' a, ENNReal.ofReal (u a * v a) ≠ ⊤ := fun htop ↦ by
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hsq
    exact ENNReal.ofReal_lt_top.not_ge hsq
  have hsum : Summable (fun a ↦ u a * v a) :=
    ENNReal.summable_toReal hfin |>.congr fun a ↦ ENNReal.toReal_ofReal (mul_nonneg (hu a) (hv a))
  refine ⟨hsum, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA hB),
    ENNReal.ofReal_pow (tsum_nonneg fun a ↦ mul_nonneg (hu a) (hv a)), ← ENNReal.rpow_two,
    ENNReal.ofReal_tsum_of_nonneg (fun a ↦ mul_nonneg (hu a) (hv a)) hsum]
  exact hsq

/-- Continuous complex-valued functions on `UnitAddTorus (Fin d)` with finite periodic mixed
Sobolev norm `‖f‖_{H^s_mix} < ∞`. -/
@[ext]
structure MixedSobolevSpace (d : ℕ) (s : ℝ) where
  /-- Underlying continuous function on `UnitAddTorus (Fin d)`. -/
  toFun : C(UnitAddTorus (Fin d), ℂ)
  /-- Finiteness of the `H^s_mix` extended norm. -/
  finite : mixedSobolevComplexENorm s toFun ≠ ⊤

namespace MixedSobolevSpace

variable {d : ℕ} {s : ℝ}

instance : Zero (MixedSobolevSpace d s) :=
  ⟨⟨0, by simp [mixedSobolevComplexENorm_zero]⟩⟩

instance : Add (MixedSobolevSpace d s) :=
  ⟨fun f g ↦ ⟨f.toFun + g.toFun, ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨f.finite, g.finite⟩)
    (mixedSobolevComplexENorm_add_le s
      (f.toFun.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (g.toFun.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)))⟩⟩

instance : Neg (MixedSobolevSpace d s) :=
  ⟨fun f ↦ ⟨-f.toFun, by
    have hneg : (-f.toFun : UnitAddTorus (Fin d) → ℂ) = (-1 : ℂ) • (f.toFun : _ → ℂ) := by
      ext x; simp
    change mixedSobolevComplexENorm s (fun x ↦ (-f.toFun) x) ≠ ⊤
    rw [show (fun x ↦ (-f.toFun) x) = (-1 : ℂ) • (f.toFun : _ → ℂ) from hneg,
      mixedSobolevComplexENorm_smul, norm_neg, norm_one, ENNReal.ofReal_one, one_mul]
    exact f.finite⟩⟩

instance : Sub (MixedSobolevSpace d s) :=
  ⟨fun f g ↦ ⟨f.toFun - g.toFun, by
    have hsub : (f.toFun - g.toFun : C(UnitAddTorus (Fin d), ℂ)) = f.toFun + (-g.toFun) :=
      sub_eq_add_neg _ _
    have hne : mixedSobolevComplexENorm s (-g.toFun : C(UnitAddTorus (Fin d), ℂ)) ≠ ⊤ :=
      (-g).finite
    have hadd := mixedSobolevComplexENorm_add_le s
      (f.toFun.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((-g.toFun).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨f.finite, hne⟩)
      (by simpa [hsub] using hadd)⟩⟩

instance : SMul ℂ (MixedSobolevSpace d s) :=
  ⟨fun c f ↦ ⟨c • f.toFun, by
    have hsm : (c • f.toFun : UnitAddTorus (Fin d) → ℂ) = c • (f.toFun : _ → ℂ) := rfl
    change mixedSobolevComplexENorm s (fun x ↦ (c • f.toFun) x) ≠ ⊤
    rw [show (fun x ↦ (c • f.toFun) x) = c • (f.toFun : _ → ℂ) from hsm,
      mixedSobolevComplexENorm_smul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top f.finite⟩⟩

@[simp] theorem coe_zero : ((0 : MixedSobolevSpace d s).toFun : _ → ℂ) = 0 := rfl

@[simp] theorem coe_add (f g : MixedSobolevSpace d s) :
    ((f + g).toFun : _ → ℂ) = f.toFun + g.toFun := rfl

@[simp] theorem coe_neg (f : MixedSobolevSpace d s) :
    ((-f).toFun : _ → ℂ) = -f.toFun := rfl

@[simp] theorem coe_sub (f g : MixedSobolevSpace d s) :
    ((f - g).toFun : _ → ℂ) = f.toFun - g.toFun := rfl

@[simp] theorem coe_smul (c : ℂ) (f : MixedSobolevSpace d s) :
    ((c • f).toFun : _ → ℂ) = c • f.toFun := rfl

private theorem eq_zero_of_mixedSobolevComplexENorm_eq_zero {f : C(UnitAddTorus (Fin d), ℂ)}
    (hf : mixedSobolevComplexENorm s f = 0) : f = 0 := by
  have hsq : (mixedSobolevComplexENorm s f) ^ (2 : ℝ) = 0 := by
    rw [hf, ENNReal.zero_rpow_of_pos (by norm_num)]
  rw [mixedSobolevComplexENorm_sq, tsum_eq_zero_iff] at hsq
  have hcoeff : mFourierCoeff f = 0 := by
    ext k
    have hk := hsq k
    rw [ENNReal.ofReal_eq_zero] at hk
    have hpos : 0 < mixedSobolevWeight s k := mixedSobolevWeight_pos s k
    have hsq0 : ‖mFourierCoeff f k‖ ^ 2 ≤ 0 := by nlinarith
    have hn0 : ‖mFourierCoeff f k‖ = 0 := by nlinarith [sq_nonneg ‖mFourierCoeff f k‖]
    exact norm_eq_zero.mp hn0
  have hsum : Summable (mFourierCoeff f) := by
    rw [hcoeff]; exact summable_zero
  have hs := hasSum_mFourier_series_of_summable hsum
  have hs0 : HasSum (fun i ↦ mFourierCoeff f i • mFourier i) (0 : C(UnitAddTorus (Fin d), ℂ)) := by
    simp [hcoeff]
  exact hs.unique hs0

instance : Norm (MixedSobolevSpace d s) where
  norm f := (mixedSobolevComplexENorm s f.toFun).toReal

theorem norm_def (f : MixedSobolevSpace d s) :
    ‖f‖ = (mixedSobolevComplexENorm s f.toFun).toReal := rfl

theorem ofReal_norm_eq (f : MixedSobolevSpace d s) :
    ENNReal.ofReal ‖f‖ = mixedSobolevComplexENorm s f.toFun :=
  ENNReal.ofReal_toReal f.finite

instance instNormedAddCommGroup : NormedAddCommGroup (MixedSobolevSpace d s) :=
  let instAdd : AddCommGroup (MixedSobolevSpace d s) :=
    { nsmul := nsmulRec
      zsmul := zsmulRec
      add_assoc := fun a b c ↦ MixedSobolevSpace.ext (add_assoc a.toFun b.toFun c.toFun)
      zero_add := fun a ↦ MixedSobolevSpace.ext (zero_add a.toFun)
      add_zero := fun a ↦ MixedSobolevSpace.ext (add_zero a.toFun)
      add_comm := fun a b ↦ MixedSobolevSpace.ext (add_comm a.toFun b.toFun)
      neg_add_cancel := fun a ↦ MixedSobolevSpace.ext (neg_add_cancel a.toFun)
      sub_eq_add_neg := fun a b ↦ MixedSobolevSpace.ext (sub_eq_add_neg a.toFun b.toFun) }
  let instMod : Module ℂ (MixedSobolevSpace d s) :=
    { one_smul := fun a ↦ MixedSobolevSpace.ext (one_smul ℂ a.toFun)
      mul_smul := fun r t a ↦ MixedSobolevSpace.ext (mul_smul r t a.toFun)
      smul_zero := fun r ↦ MixedSobolevSpace.ext (smul_zero r)
      smul_add := fun r a b ↦ MixedSobolevSpace.ext (smul_add r a.toFun b.toFun)
      add_smul := fun r t a ↦ MixedSobolevSpace.ext (add_smul r t a.toFun)
      zero_smul := fun a ↦ MixedSobolevSpace.ext (zero_smul ℂ a.toFun) }
  @NormedAddCommGroup.ofCore ℂ (MixedSobolevSpace d s) _ instAdd instMod _
    { norm_nonneg := fun f ↦ by rw [norm_def]; exact ENNReal.toReal_nonneg
      norm_eq_zero_iff := fun f ↦ by
        rw [norm_def, ENNReal.toReal_eq_zero_iff, or_iff_left f.finite]
        refine ⟨fun h ↦ MixedSobolevSpace.ext (eq_zero_of_mixedSobolevComplexENorm_eq_zero h),
          fun h ↦ by subst h; simp [mixedSobolevComplexENorm_zero]⟩
      norm_smul := fun c f ↦ by
        rw [norm_def, norm_def, coe_smul, mixedSobolevComplexENorm_smul,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg c)]
      norm_triangle := fun f g ↦ by
        rw [norm_def, norm_def, norm_def, ← ENNReal.toReal_add f.finite g.finite]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨f.finite, g.finite⟩)
          (mixedSobolevComplexENorm_add_le s
            (f.toFun.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
            (g.toFun.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))) }

instance instNormedSpace : NormedSpace ℂ (MixedSobolevSpace d s) where
  one_smul a := MixedSobolevSpace.ext (one_smul ℂ a.toFun)
  mul_smul r t a := MixedSobolevSpace.ext (mul_smul r t a.toFun)
  smul_zero r := MixedSobolevSpace.ext (smul_zero r)
  smul_add r a b := MixedSobolevSpace.ext (smul_add r a.toFun b.toFun)
  add_smul r t a := MixedSobolevSpace.ext (add_smul r t a.toFun)
  zero_smul a := MixedSobolevSpace.ext (zero_smul ℂ a.toFun)
  norm_smul_le c f := by
    rw [norm_def, norm_def, coe_smul, mixedSobolevComplexENorm_smul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg c)]

/-- Continuous embedding `MixedSobolevSpace d s →L[ℂ] C(UnitAddTorus (Fin d), ℂ)` for
`1 / 2 < s`. -/
def toContCLM (hs : 1 / 2 < s) : MixedSobolevSpace d s →L[ℂ] C(UnitAddTorus (Fin d), ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun (f : MixedSobolevSpace d s) ↦ f.toFun
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (Real.sqrt (∑' k : Fin d → ℤ, (mixedSobolevWeight s k)⁻¹))
    (fun (f : MixedSobolevSpace d s) ↦ by
      set W : ℝ := ∑' k : Fin d → ℤ, (mixedSobolevWeight s k)⁻¹
      have hWsum := summable_inv_mixedSobolevWeight (d := d) hs
      have hWnn : 0 ≤ W := tsum_nonneg fun k ↦ inv_nonneg.2 (mixedSobolevWeight_nonneg s k)
      have hcs := tsum_cauchy_schwarz_complex
        (u := fun k : Fin d → ℤ ↦ Real.sqrt (mixedSobolevWeight s k)⁻¹)
        (v := fun k : Fin d → ℤ ↦ Real.sqrt (mixedSobolevWeight s k) * ‖mFourierCoeff f.toFun k‖)
        (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        hWnn (sq_nonneg ‖f‖)
        (le_of_eq <| by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ inv_nonneg.2 (mixedSobolevWeight_nonneg s k))
            hWsum]
          exact tsum_congr fun k ↦ by
            rw [Real.sq_sqrt (inv_nonneg.2 (mixedSobolevWeight_nonneg s k))])
        (le_of_eq <| by
          rw [ENNReal.ofReal_pow (norm_nonneg f), ofReal_norm_eq, ← ENNReal.rpow_two,
            mixedSobolevComplexENorm_sq]
          exact tsum_congr fun k ↦ by rw [mul_pow, Real.sq_sqrt (mixedSobolevWeight_nonneg s k)])
      have hprod_eq (k : Fin d → ℤ) :
          Real.sqrt (mixedSobolevWeight s k)⁻¹ *
              (Real.sqrt (mixedSobolevWeight s k) * ‖mFourierCoeff f.toFun k‖) =
            ‖mFourierCoeff f.toFun k‖ := by
        rw [← mul_assoc, ← Real.sqrt_mul (inv_nonneg.2 (mixedSobolevWeight_nonneg s k)),
          inv_mul_cancel₀ (mixedSobolevWeight_pos s k).ne', Real.sqrt_one, one_mul]
      have hsum_norm : Summable (fun k : Fin d → ℤ ↦ ‖mFourierCoeff f.toFun k‖) :=
        hcs.1.congr hprod_eq
      have htsum_le : ∑' k : Fin d → ℤ, ‖mFourierCoeff f.toFun k‖ ≤ Real.sqrt W * ‖f‖ := by
        have hsq : (∑' k : Fin d → ℤ, ‖mFourierCoeff f.toFun k‖) ^ 2 ≤ (Real.sqrt W * ‖f‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hWnn, ← tsum_congr hprod_eq]; exact hcs.2
        exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      refine (ContinuousMap.norm_le _
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2 fun x ↦ ?_
      change ‖f.toFun x‖ ≤ Real.sqrt W * ‖f‖
      have hs_pt := hasSum_mFourier_series_apply_of_summable hsum_norm.of_norm x
      rw [← hs_pt.tsum_eq]
      have hbound_k (k : Fin d → ℤ) :
          ‖mFourierCoeff f.toFun k • mFourier k x‖ ≤ ‖mFourierCoeff f.toFun k‖ := by
        rw [smul_eq_mul, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _)
          ((mFourier k).norm_coe_le_norm x |>.trans_eq mFourier_norm)
      refine (norm_tsum_le_tsum_norm (hsum_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        hbound_k)).trans ?_
      exact ((hsum_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound_k).tsum_le_tsum hbound_k
        hsum_norm).trans htsum_le)

@[simp] theorem toContCLM_apply (hs : 1 / 2 < s) (f : MixedSobolevSpace d s) :
    toContCLM hs f = f.toFun := by
  rw [toContCLM]; rfl

/-- Continuous embedding `MixedSobolevSpace d s →L[ℂ] Lp ℂ q volume` for `1 / 2 < s` and
`1 ≤ q ≤ ∞`. -/
def toLpCLM {q : ℝ≥0∞} [Fact (1 ≤ q)] (hs : 1 / 2 < s) :
    MixedSobolevSpace d s →L[ℂ] Lp ℂ q (volume : Measure (UnitAddTorus (Fin d))) :=
  (ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ).comp (toContCLM hs)

@[simp] theorem toLpCLM_apply {q : ℝ≥0∞} [Fact (1 ≤ q)] (hs : 1 / 2 < s)
    (f : MixedSobolevSpace d s) :
    toLpCLM (q := q) hs f = ContinuousMap.toLp q volume ℂ f.toFun := by
  rw [toLpCLM, ContinuousLinearMap.comp_apply, toContCLM_apply]

end MixedSobolevSpace

/-! ### 2. Base Cases and Sharpness Witnesses -/

/-- **Unmarked base case (`d = 0`, `m ≥ 1`)**: in dimension zero, the Sobolev embedding has rank at
most `1`, so its `m`-th Gelfand number vanishes for all `m ≥ 1`. -/
theorem mixedSobolev_gelfandNumber_dimZero {s : ℝ} (hs : 1 / 2 < s) {m : ℕ} (hm : 1 ≤ m) :
    (MixedSobolevSpace.toContCLM (d := 0) hs).gelfandNumber m = 0 := by
  let T := MixedSobolevSpace.toContCLM (d := 0) hs
  let φ : MixedSobolevSpace 0 s →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ f.toFun 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let K := LinearMap.ker (T : MixedSobolevSpace 0 s →ₗ[ℂ] C(UnitAddTorus (Fin 0), ℂ))
  have hker : K = LinearMap.ker φ := by
    ext f
    simp only [K, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, T,
      MixedSobolevSpace.toContCLM_apply]
    constructor
    · intro hf
      exact congrArg (fun g : C(UnitAddTorus (Fin 0), ℂ) ↦ g 0) hf
    · intro hf
      ext x
      rw [Subsingleton.elim x 0]
      exact hf
  have hrank_phi : Module.rank ℂ (MixedSobolevSpace 0 s ⧸ K) ≤ m := by
    rw [hker, φ.quotKerEquivRange.rank_eq]
    exact ((Submodule.rank_le _).trans_eq (CommSemiring.rank_self ℂ)).trans (by exact_mod_cast hm)
  have hzero : T ∘L K.subtypeL = 0 := by
    ext f x
    exact congrArg (fun g : C(UnitAddTorus (Fin 0), ℂ) ↦ g x) f.2
  refine le_antisymm ?_ bot_le
  simpa [hzero] using T.gelfandNumber_le hrank_phi

/-- **Unmarked sharpness witness (`1 ≤ d` necessity)**: at `d = 0` and `m = 2`, the Gelfand number
of `MixedSobolevSpace 0 2` vanishes whereas the Nguyen rate is strictly positive, proving `1 ≤ d`
cannot be dropped. -/
theorem not_nguyen_lowerBound_at_dimZero (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ¬ c₁ * ((2 : ℝ) ^ (-((2 : ℝ) - 1 / 2)) * (Real.log 2) ^ (((0 - 1 : ℕ) : ℝ) * 2)) ≤
        ((MixedSobolevSpace.toContCLM (d := 0) (s := 2) (by norm_num)).gelfandNumber 2 : ℝ) := by
  rw [mixedSobolev_gelfandNumber_dimZero (by norm_num) (by norm_num : 1 ≤ 2)]
  simp only [NNReal.coe_zero, Nat.zero_sub, Nat.cast_zero, zero_mul, Real.rpow_zero, mul_one,
    not_le]
  positivity

/-- **Unmarked norm witness**: a constant function `c : ℂ` on `UnitAddTorus (Fin d)` lies in
`MixedSobolevSpace d s` with exact norm `‖c‖` for every `d` and `s`. -/
theorem mixedSobolevSpace_norm_const (d : ℕ) (s : ℝ) (c : ℂ) :
    ∃ f : MixedSobolevSpace d s, (f.toFun : UnitAddTorus (Fin d) → ℂ) = (fun _ ↦ c) ∧
      ‖f‖ = ‖c‖ := by
  have hfc (k : Fin d → ℤ) : mFourierCoeff (fun _ : UnitAddTorus (Fin d) ↦ c) k =
      if k = 0 then c else 0 := by
    have hfun : (fun _ : UnitAddTorus (Fin d) ↦ c) = c • ⇑(mFourier (0 : Fin d → ℤ)) := by
      ext x; simp [mFourier_zero]
    rw [hfun, mFourierCoeff_smul, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]
  have henorm : mixedSobolevComplexENorm s (fun _ : UnitAddTorus (Fin d) ↦ c) =
      ENNReal.ofReal ‖c‖ := by
    rw [mixedSobolevComplexENorm_def, tsum_eq_single (0 : Fin d → ℤ)]
    · simp only [hfc, ite_true, mixedSobolevWeight_zero_freq, one_mul,
        ENNReal.ofReal_pow (norm_nonneg c)]
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul,
        mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    · intro k hk; simp [hfc, hk]
  refine ⟨⟨ContinuousMap.const _ c, by
    change mixedSobolevComplexENorm s (fun _ : UnitAddTorus (Fin d) ↦ c) ≠ ⊤
    rw [henorm]; exact ENNReal.ofReal_ne_top⟩, rfl, ?_⟩
  rw [MixedSobolevSpace.norm_def]
  change (mixedSobolevComplexENorm s (fun _ : UnitAddTorus (Fin d) ↦ c)).toReal = ‖c‖
  rw [henorm, ENNReal.toReal_ofReal (norm_nonneg c)]

/-! ### 4. Gelfand-Number Bounds via Hyperbolic Crosses and Octadic Shells -/

private theorem mixedSobolevSpace_summable_and_tsum_le_of_vanish {d : ℕ} {s : ℝ}
    (hs : 1 / 2 < s) (S : Finset (Fin d → ℤ)) (f : MixedSobolevSpace d s)
    (hvan : ∀ k ∈ S, mFourierCoeff f.toFun k = 0) :
    Summable (fun k : Fin d → ℤ ↦ ‖mFourierCoeff f.toFun k‖) ∧
      ∑' k : Fin d → ℤ, ‖mFourierCoeff f.toFun k‖ ≤
        Real.sqrt (∑' k : Fin d → ℤ, if k ∈ S then (0 : ℝ) else (mixedSobolevWeight s k)⁻¹) *
          ‖f‖ := by
  classical
  set wS : (Fin d → ℤ) → ℝ := fun k ↦ if k ∈ S then 0 else (mixedSobolevWeight s k)⁻¹
  have hwS_nonneg : ∀ k, 0 ≤ wS k := fun k ↦ by
    dsimp only [wS]
    split_ifs
    · exact le_rfl
    · exact inv_nonneg.2 (mixedSobolevWeight_nonneg s k)
  have hwS_sum : Summable wS :=
    (summable_inv_mixedSobolevWeight (d := d) hs).of_nonneg_of_le hwS_nonneg fun k ↦ by
      dsimp only [wS]
      split_ifs
      · exact inv_nonneg.2 (mixedSobolevWeight_nonneg s k)
      · exact le_rfl
  set W : ℝ := ∑' k : Fin d → ℤ, wS k
  have hWnn : 0 ≤ W := tsum_nonneg hwS_nonneg
  have hcs := tsum_cauchy_schwarz_complex
    (u := fun k : Fin d → ℤ ↦ if k ∈ S then 0 else Real.sqrt (mixedSobolevWeight s k)⁻¹)
    (v := fun k : Fin d → ℤ ↦ Real.sqrt (mixedSobolevWeight s k) * ‖mFourierCoeff f.toFun k‖)
    (fun k ↦ by split_ifs <;> positivity)
    (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    hWnn (sq_nonneg ‖f‖)
    (le_of_eq <| by
      rw [ENNReal.ofReal_tsum_of_nonneg hwS_nonneg hwS_sum]
      refine tsum_congr fun k ↦ ?_
      dsimp only [wS]
      by_cases hk : k ∈ S
      · simp [hk]
      · simp only [hk, ↓reduceIte, Real.sq_sqrt (inv_nonneg.2 (mixedSobolevWeight_nonneg s k))])
    (le_of_eq <| by
      rw [ENNReal.ofReal_pow (norm_nonneg f), MixedSobolevSpace.ofReal_norm_eq, ← ENNReal.rpow_two,
        mixedSobolevComplexENorm_sq]
      exact tsum_congr fun k ↦ by rw [mul_pow, Real.sq_sqrt (mixedSobolevWeight_nonneg s k)])
  have hprod_eq (k : Fin d → ℤ) :
      (if k ∈ S then (0 : ℝ) else Real.sqrt (mixedSobolevWeight s k)⁻¹) *
          (Real.sqrt (mixedSobolevWeight s k) * ‖mFourierCoeff f.toFun k‖) =
        ‖mFourierCoeff f.toFun k‖ := by
    by_cases hk : k ∈ S
    · simp [hk, hvan k hk]
    · simp only [hk, ↓reduceIte]
      rw [← mul_assoc, ← Real.sqrt_mul (inv_nonneg.2 (mixedSobolevWeight_nonneg s k)),
        inv_mul_cancel₀ (mixedSobolevWeight_pos s k).ne', Real.sqrt_one, one_mul]
  refine ⟨hcs.1.congr hprod_eq, ?_⟩
  have hsq : (∑' k : Fin d → ℤ, ‖mFourierCoeff f.toFun k‖) ^ 2 ≤ (Real.sqrt W * ‖f‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hWnn, ← tsum_congr hprod_eq]
    exact hcs.2
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

private theorem mixedSobolevSpace_summable_norm_mFourierCoeff {d : ℕ} {s : ℝ}
    (hs : 1 / 2 < s) (f : MixedSobolevSpace d s) :
    Summable (fun k : Fin d → ℤ ↦ ‖mFourierCoeff f.toFun k‖) :=
  (mixedSobolevSpace_summable_and_tsum_le_of_vanish hs ∅ f (by simp)).1

private theorem mixedSobolevSpace_norm_toFun_le_of_vanish {d : ℕ} {s : ℝ}
    (hs : 1 / 2 < s) (S : Finset (Fin d → ℤ)) (f : MixedSobolevSpace d s)
    (hvan : ∀ k ∈ S, mFourierCoeff f.toFun k = 0) :
    ‖f.toFun‖ ≤
      Real.sqrt (∑' k : Fin d → ℤ, if k ∈ S then (0 : ℝ) else (mixedSobolevWeight s k)⁻¹) *
        ‖f‖ := by
  obtain ⟨hsum_norm, htsum_le⟩ :=
    mixedSobolevSpace_summable_and_tsum_le_of_vanish hs S f hvan
  refine (ContinuousMap.norm_le _
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2 fun x ↦ ?_
  have hs_pt := hasSum_mFourier_series_apply_of_summable hsum_norm.of_norm x
  rw [← hs_pt.tsum_eq]
  have hbound_k (k : Fin d → ℤ) :
      ‖mFourierCoeff f.toFun k • mFourier k x‖ ≤ ‖mFourierCoeff f.toFun k‖ := by
    rw [smul_eq_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      ((mFourier k).norm_coe_le_norm x |>.trans_eq mFourier_norm)
  have hsum_term : Summable fun k : Fin d → ℤ ↦ ‖mFourierCoeff f.toFun k • mFourier k x‖ :=
    hsum_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound_k
  exact (norm_tsum_le_tsum_norm hsum_term).trans
    ((hsum_term.tsum_le_tsum hbound_k hsum_norm).trans htsum_le)

private def trigPolyCont {d : ℕ} (S : Finset (Fin d → ℤ)) (a : EuclideanSpace ℂ S) :
    C(UnitAddTorus (Fin d), ℂ) :=
  ∑ k : S, a k • mFourier k.1

private theorem trigPolyCont_apply {d : ℕ} (S : Finset (Fin d → ℤ))
    (a : EuclideanSpace ℂ S) (x : UnitAddTorus (Fin d)) :
    trigPolyCont S a x = ∑ k : S, a k * mFourier k.1 x := by
  simp [trigPolyCont, ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul]

private theorem mFourierCoeff_trigPolyCont {d : ℕ} (S : Finset (Fin d → ℤ))
    (a : EuclideanSpace ℂ S) (j : Fin d → ℤ) :
    mFourierCoeff (trigPolyCont S a : UnitAddTorus (Fin d) → ℂ) j =
      if hj : j ∈ S then a ⟨j, hj⟩ else 0 := by
  classical
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hrew :
      (fun z : UnitAddTorus (Fin d) ↦ mFourier (-j) z • trigPolyCont S a z) =
        fun z ↦ ∑ k : S, a k * (mFourier (-j) z • mFourier k.1 z) := by
    ext z
    rw [trigPolyCont_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [smul_eq_mul]; ring
  rw [hrew, MeasureTheory.integral_finsetSum _ fun k _ ↦ by
    have hcont : Continuous fun z : UnitAddTorus (Fin d) ↦
        a k * (mFourier (-j) z • mFourier k.1 z) := by fun_prop
    exact hcont.integrable_of_hasCompactSupport (.of_compactSpace _)]
  have hterm (k : S) :
      (∫ z : UnitAddTorus (Fin d), a k * (mFourier (-j) z • mFourier k.1 z)) =
        a k * (Pi.single k.1 (1 : ℂ) : (Fin d → ℤ) → ℂ) j := by
    rw [MeasureTheory.integral_const_mul, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
  simp_rw [hterm]
  by_cases hj : j ∈ S
  · simp only [hj, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro k _ hkne
      have hne : j ≠ k.1 := fun h ↦ hkne (Subtype.ext h.symm)
      simp [Pi.single_eq_of_ne hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hj, ↓reduceDIte]
    rw [Finset.sum_eq_zero]
    intro k _
    have hne : j ≠ k.1 := fun h ↦ hj (h ▸ k.2)
    simp [Pi.single_eq_of_ne hne]

private theorem mixedSobolevComplexENorm_trigPolyCont_sq {d : ℕ} (s : ℝ)
    (S : Finset (Fin d → ℤ)) (a : EuclideanSpace ℂ S) :
    (mixedSobolevComplexENorm s (trigPolyCont S a : UnitAddTorus (Fin d) → ℂ)) ^ (2 : ℝ) =
      ENNReal.ofReal (∑ k : S, mixedSobolevWeight s k.1 * ‖a k‖ ^ 2) := by
  classical
  rw [mixedSobolevComplexENorm_sq, tsum_eq_sum (s := S) fun j hj ↦ by
    simp [mFourierCoeff_trigPolyCont, hj]]
  rw [← Finset.sum_attach S,
    ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (mixedSobolevWeight_nonneg s k.1)
      (sq_nonneg _)]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mFourierCoeff_trigPolyCont, k.2]

private def trigPolyMap (d : ℕ) (s : ℝ) (S : Finset (Fin d → ℤ)) :
    EuclideanSpace ℂ S →ₗ[ℂ] MixedSobolevSpace d s where
  toFun a := ⟨trigPolyCont S a, fun htop ↦ by
    have hsq := mixedSobolevComplexENorm_trigPolyCont_sq s S a
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hsq
    exact ENNReal.ofReal_ne_top hsq.symm⟩
  map_add' a b := by
    ext x
    simp only [MixedSobolevSpace.coe_add, Pi.add_apply, trigPolyCont_apply, PiLp.add_apply,
      add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    ext x
    simp only [RingHom.id_apply, MixedSobolevSpace.coe_smul, Pi.smul_apply, smul_eq_mul,
      trigPolyCont_apply, PiLp.smul_apply, mul_assoc, Finset.mul_sum]

private theorem trigPolyMap_toFun_apply {d : ℕ} {s : ℝ} (S : Finset (Fin d → ℤ))
    (a : EuclideanSpace ℂ S) (x : UnitAddTorus (Fin d)) :
    (trigPolyMap d s S a).toFun x = ∑ k : S, a k * mFourier k.1 x :=
  trigPolyCont_apply S a x

private theorem norm_trigPolyMap_le {d : ℕ} {s : ℝ} {S : Finset (Fin d → ℤ)} {B : ℝ}
    (hB : 0 ≤ B) (hw : ∀ k ∈ S, mixedSobolevWeight s k ≤ B) (a : EuclideanSpace ℂ S) :
    ‖trigPolyMap d s S a‖ ≤ Real.sqrt B * ‖a‖ := by
  have hsum_nn : 0 ≤ ∑ k : S, mixedSobolevWeight s k.1 * ‖a k‖ ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (mixedSobolevWeight_nonneg s k.1) (sq_nonneg _)
  have hnorm_sq : ‖trigPolyMap d s S a‖ ^ 2 = ∑ k : S, mixedSobolevWeight s k.1 * ‖a k‖ ^ 2 := by
    have hof :
        ENNReal.ofReal (‖trigPolyMap d s S a‖ ^ 2) =
          ENNReal.ofReal (∑ k : S, mixedSobolevWeight s k.1 * ‖a k‖ ^ 2) := by
      rw [ENNReal.ofReal_pow (norm_nonneg _), MixedSobolevSpace.ofReal_norm_eq, ← ENNReal.rpow_two]
      exact mixedSobolevComplexENorm_trigPolyCont_sq s S a
    exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) hsum_nn).1 hof
  have hsq : ‖trigPolyMap d s S a‖ ^ 2 ≤ (Real.sqrt B * ‖a‖) ^ 2 := by
    calc ‖trigPolyMap d s S a‖ ^ 2
        = ∑ k : S, mixedSobolevWeight s k.1 * ‖a k‖ ^ 2 := hnorm_sq
      _ ≤ ∑ k : S, B * ‖a k‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hw k.1 k.2) (sq_nonneg _)
      _ = B * ∑ k : S, ‖a k‖ ^ 2 := (Finset.mul_sum ..).symm
      _ = B * ‖a‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
      _ = (Real.sqrt B * ‖a‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hB]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

private theorem norm_trigPolyMap_octadicShell_le {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (R : ℕ)
    {S : Finset (Fin d → ℤ)} (hS : S ⊆ octadicShell d R) (a : EuclideanSpace ℂ S) :
    ‖trigPolyMap d s S a‖ ≤ ((128 : ℝ) ^ d) ^ (s / 2) * ((8 : ℝ) ^ R) ^ s * ‖a‖ := by
  let B : ℝ := ((128 : ℝ) ^ d * (8 : ℝ) ^ (2 * R)) ^ s
  have hB : 0 ≤ B := by positivity
  have hle := norm_trigPolyMap_le hB
    (fun k hk ↦ mixedSobolevWeight_le_on_octadicShell hs R (hS hk)) a
  have hsqrt : Real.sqrt B = ((128 : ℝ) ^ d) ^ (s / 2) * ((8 : ℝ) ^ R) ^ s := by
    rw [Real.sqrt_eq_rpow]
    dsimp only [B]
    rw [← Real.rpow_mul (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    · congr 1; ring
    · rw [show (8 : ℝ) ^ (2 * R) = ((8 : ℝ) ^ R) ^ (2 : ℕ) by rw [← pow_mul, mul_comm],
        ← Real.rpow_natCast ((8 : ℝ) ^ R) 2, ← Real.rpow_mul (by positivity)]
      congr 1; norm_num; ring
  rwa [hsqrt] at hle

private theorem finrank_comap_ge_of_rank_quotient_le {d : ℕ} {s : ℝ}
    (S : Finset (Fin d → ℤ)) (M : Submodule ℂ (MixedSobolevSpace d s)) {m : ℕ}
    (hM : Module.rank ℂ (MixedSobolevSpace d s ⧸ M) ≤ m) :
    S.card ≤ m + Module.finrank ℂ (M.comap (trigPolyMap d s S)) := by
  let Φ := trigPolyMap d s S
  let W : Submodule ℂ (EuclideanSpace ℂ S) := M.comap Φ
  let ψ : EuclideanSpace ℂ S →ₗ[ℂ] (MixedSobolevSpace d s ⧸ M) := M.mkQ.comp Φ
  have hker : LinearMap.ker ψ = W := by
    ext a
    simp [ψ, W, Submodule.Quotient.mk_eq_zero]
  have hrank_q : Module.rank ℂ (EuclideanSpace ℂ S ⧸ W) ≤ (m : Cardinal) := by
    rw [← hker, ψ.quotKerEquivRange.rank_eq]
    exact (Submodule.rank_le _).trans hM
  have hfin_q : Module.finrank ℂ (EuclideanSpace ℂ S ⧸ W) ≤ m := by
    have hcast : (Module.finrank ℂ (EuclideanSpace ℂ S ⧸ W) : Cardinal) ≤ (m : Cardinal) := by
      rw [Module.finrank_eq_rank]
      exact hrank_q
    exact_mod_cast hcast
  have hadd := Submodule.finrank_quotient_add_finrank W
  have hdom : Module.finrank ℂ (EuclideanSpace ℂ S) = S.card := by
    rw [finrank_euclideanSpace, Fintype.card_coe]
  change S.card ≤ m + Module.finrank ℂ W
  omega

private theorem gelfandNumber_le_of_eventually_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (T : E →L[ℂ] F)
    {rhs : ℕ → ℝ} (hrhs : ∀ m, 2 ≤ m → 0 < rhs m) {m₀ : ℕ} {C : ℝ} (hC : 0 < C)
    (hge : ∀ m, 2 ≤ m → m₀ ≤ m → (T.gelfandNumber m : ℝ) ≤ C * rhs m) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ m, 2 ≤ m → (T.gelfandNumber m : ℝ) ≤ c₂ * rhs m := by
  let C_fin : ℝ := ∑ k ∈ Finset.Ico 2 m₀, (‖T‖ + 1) / rhs k
  let c₂ : ℝ := max C (C_fin + 1)
  refine ⟨c₂, lt_of_lt_of_le hC (le_max_left _ _), fun m hm ↦ ?_⟩
  by_cases hmlt : m < m₀
  · have hterm_le : (‖T‖ + 1) / rhs m ≤ C_fin :=
      Finset.single_le_sum (fun k hk ↦
        div_nonneg (by positivity) (hrhs k (Finset.mem_Ico.1 hk).1).le)
        (Finset.mem_Ico.2 ⟨hm, hmlt⟩)
    have hT_le : (T.gelfandNumber m : ℝ) ≤ ‖T‖ := by exact_mod_cast T.gelfandNumber_le_nnnorm m
    have hmul : ‖T‖ + 1 ≤ c₂ * rhs m :=
      (div_le_iff₀ (hrhs m hm)).1 (hterm_le.trans (by linarith [le_max_right C (C_fin + 1)]))
    linarith
  · exact (hge m hm (Nat.le_of_not_lt hmlt)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hrhs m hm).le)

private def fourierRestrictLM (d : ℕ) (s : ℝ) (S : Finset (Fin d → ℤ)) :
    MixedSobolevSpace d s →ₗ[ℂ] (S → ℂ) where
  toFun f k := mFourierCoeff f.toFun k.1
  map_add' f g := by
    ext k
    exact mFourierCoeff_add
      (f.toFun.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (g.toFun.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) k.1
  map_smul' c f := by
    ext k
    exact mFourierCoeff_smul c (f.toFun : UnitAddTorus (Fin d) → ℂ) k.1

private theorem rank_quotient_ker_fourierRestrictLM_le {d m : ℕ} {s : ℝ}
    {S : Finset (Fin d → ℤ)} (hcard : S.card ≤ m) :
    Module.rank ℂ (MixedSobolevSpace d s ⧸ LinearMap.ker (fourierRestrictLM d s S)) ≤
      (m : Cardinal) := by
  rw [(fourierRestrictLM d s S).quotKerEquivRange.rank_eq]
  refine (Submodule.rank_le _).trans ?_
  rw [rank_fun', Fintype.card_coe]
  exact_mod_cast hcard

private theorem rpow_two_neg_le_of_div_log {d m n : ℕ} {a₁ γ : ℝ} (hm : 2 ≤ m)
    (ha₁ : 0 < a₁) (hγ : 0 < γ)
    (h2n : a₁ * (m : ℝ) / (Real.log (m : ℝ)) ^ (d - 1) ≤ (2 : ℝ) ^ n) :
    (2 : ℝ) ^ (-(γ * (n : ℝ))) ≤
      a₁ ^ (-γ) * (m : ℝ) ^ (-γ) * (Real.log (m : ℝ)) ^ (((d - 1 : ℕ) : ℝ) * γ) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hstep1 : (2 : ℝ) ^ (-(γ * (n : ℝ))) = ((2 : ℝ) ^ n) ^ (-γ) := by
    rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [hstep1]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) h2n (by linarith)).trans_eq ?_
  rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow ha₁.le hm_pos.le,
    ← Real.rpow_natCast (Real.log (m : ℝ)) (d - 1), ← Real.rpow_mul hlogm_pos.le,
    div_eq_mul_inv, ← Real.rpow_neg hlogm_pos.le]
  congr 2; ring

private theorem gelfandNumber_toContCLM_bounds {d : ℕ} {s : ℝ} (hd : 1 ≤ d) (hs : 1 / 2 < s) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ m : ℕ, 2 ≤ m →
        let T := MixedSobolevSpace.toContCLM (d := d) (s := s) hs
        let c := (T.gelfandNumber m : ℝ)
        let rhs := (m : ℝ) ^ (-(s - 1 / 2)) * (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * s)
        c₁ * rhs ≤ c ∧ c ≤ c₂ * rhs := by
  classical
  let T := MixedSobolevSpace.toContCLM (d := d) (s := s) hs
  let rhs : ℕ → ℝ := fun m ↦
    (m : ℝ) ^ (-(s - 1 / 2)) * (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * s)
  have hrhs_pos : ∀ m : ℕ, 2 ≤ m → 0 < rhs m := fun m hm ↦ by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    dsimp only [rhs]; positivity
  -- Upper bound via hyperbolic cross frequency truncation
  obtain ⟨m₀, _, a₁, a₂, ha₁, ha₂, hparam_hi⟩ := exists_hyperbolicCrossBox_param hd
  obtain ⟨Ctail, hCtail, htail⟩ := tsum_inv_mixedSobolevWeight_compl_hyperbolicCrossBox_le hd hs
  let C_hi : ℝ := Real.sqrt (Ctail * a₁ ^ (-(2 * s - 1)) * a₂ ^ (d - 1))
  have hC_hi_pos : 0 < C_hi := by positivity
  obtain ⟨c₂, hc₂_pos, hupper⟩ :=
    gelfandNumber_le_of_eventually_le T hrhs_pos hC_hi_pos fun m hm hm_ge ↦ by
      obtain ⟨n, hcard_le, h2n_ge, hn1_le⟩ := hparam_hi m hm_ge
      let S := hyperbolicCrossBox d n
      let M := LinearMap.ker (fourierRestrictLM d s S)
      have hrank := rank_quotient_ker_fourierRestrictLM_le (s := s) hcard_le
      set W : ℝ := ∑' k : Fin d → ℤ, if k ∈ S then (0 : ℝ) else (mixedSobolevWeight s k)⁻¹
      have hop : ‖T ∘L M.subtypeL‖ ≤ Real.sqrt W :=
        ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦
          mixedSobolevSpace_norm_toFun_le_of_vanish hs S f.1 fun k hk ↦ congrFun f.2 ⟨k, hk⟩
      have hgf_le : (T.gelfandNumber m : ℝ) ≤ Real.sqrt W :=
        (show (T.gelfandNumber m : ℝ) ≤ ‖T ∘L M.subtypeL‖ by
          exact_mod_cast T.gelfandNumber_le hrank).trans hop
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
      have hpow_neg := rpow_two_neg_le_of_div_log hm ha₁ (by linarith : 0 < 2 * s - 1) h2n_ge
      have hpow_log : ((n : ℝ) + 1) ^ (d - 1) ≤ a₂ ^ (d - 1) * (Real.log (m : ℝ)) ^ (d - 1) :=
        (pow_le_pow_left₀ (by positivity) hn1_le (d - 1)).trans_eq (mul_pow _ _ _)
      have hW_bound : W ≤ (C_hi * rhs m) ^ 2 := by
        calc W
            ≤ Ctail * (2 : ℝ) ^ (-((2 * s - 1) * (n : ℝ))) * ((n : ℝ) + 1) ^ (d - 1) := htail n
          _ ≤ Ctail * (a₁ ^ (-(2 * s - 1)) * (m : ℝ) ^ (-(2 * s - 1)) *
                (Real.log (m : ℝ)) ^ (((d - 1 : ℕ) : ℝ) * (2 * s - 1))) *
                (a₂ ^ (d - 1) * (Real.log (m : ℝ)) ^ (d - 1)) := by gcongr
          _ = (Ctail * a₁ ^ (-(2 * s - 1)) * a₂ ^ (d - 1)) *
                ((m : ℝ) ^ (-(2 * s - 1)) *
                  ((Real.log (m : ℝ)) ^ (((d - 1 : ℕ) : ℝ) * (2 * s - 1)) *
                    (Real.log (m : ℝ)) ^ (((d - 1 : ℕ) : ℝ)))) := by
              rw [Real.rpow_natCast]; ring
          _ = (Ctail * a₁ ^ (-(2 * s - 1)) * a₂ ^ (d - 1)) *
                (((m : ℝ) ^ (-(s - 1 / 2))) ^ 2 *
                  ((Real.log (m : ℝ)) ^ (((d - 1 : ℕ) : ℝ) * s)) ^ 2) := by
              rw [← Real.rpow_add hlogm_pos, ← Real.rpow_natCast ((m : ℝ) ^ _) 2,
                ← Real.rpow_mul hm_pos.le, ← Real.rpow_natCast ((Real.log (m : ℝ)) ^ _) 2,
                ← Real.rpow_mul hlogm_pos.le]
              congr 2
              · congr 1; norm_num; ring
              · congr 1; norm_num; ring
          _ = (C_hi * rhs m) ^ 2 := by
              dsimp only [C_hi, rhs]
              rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      exact hgf_le.trans ((Real.sqrt_le_sqrt hW_bound).trans_eq
        (Real.sqrt_sq (mul_nonneg hC_hi_pos.le (hrhs_pos m hm).le)))
  -- Lower bound via octadic shells and L² trace lemma
  obtain ⟨c₀, hc₀_pos, hparam_lo⟩ := exists_octadicShell_param hd
  let C_w : ℝ := ((128 : ℝ) ^ d) ^ (s / 2)
  have hCw_pos : 0 < C_w := by positivity
  let c₁ : ℝ := (C_w * c₀ ^ s)⁻¹
  have hc₁_pos : 0 < c₁ := by positivity
  refine ⟨c₁, c₂, hc₁_pos, hc₂_pos, fun m hm ↦ ⟨?_, hupper m hm⟩⟩
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨R, hcard_ge, h8R_le⟩ := hparam_lo m hm
  let c_nn : ℝ≥0 := ⟨c₁ * rhs m, mul_nonneg hc₁_pos.le (hrhs_pos m hm).le⟩
  change (c_nn : ℝ) ≤ (T.gelfandNumber m : ℝ)
  rw [NNReal.coe_le_coe, ContinuousLinearMap.le_gelfandNumber_iff]
  intro M _ hM
  rw [← NNReal.coe_le_coe]
  change c₁ * rhs m ≤ ‖T ∘L M.subtypeL‖
  let S := octadicShell d R
  let Φ := trigPolyMap d s S
  let W : Submodule ℂ (EuclideanSpace ℂ S) := M.comap Φ
  have hfin_ge : S.card ≤ m + Module.finrank ℂ W :=
    finrank_comap_ge_of_rank_quotient_le S M hM
  have hcard_S : 2 * m ≤ S.card := hcard_ge
  have hm_le_W : m ≤ Module.finrank ℂ W := by omega
  have hW_pos : 1 ≤ Module.finrank ℂ W := by omega
  obtain ⟨a, haW, hanorm, x₀, hx₀⟩ := exists_subspace_eval_ge_sqrt_finrank S W hW_pos
  have haM : Φ a ∈ M := haW
  have heval_le : ‖∑ k : S, a k * mFourier k.1 x₀‖ ≤ ‖T ∘L M.subtypeL‖ * ‖Φ a‖ := by
    rw [← trigPolyMap_toFun_apply S a x₀]
    calc ‖(Φ a).toFun x₀‖
        ≤ ‖(Φ a).toFun‖ := (Φ a).toFun.norm_coe_le_norm x₀
      _ = ‖(T ∘L M.subtypeL) ⟨Φ a, haM⟩‖ := rfl
      _ ≤ ‖T ∘L M.subtypeL‖ * ‖(⟨Φ a, haM⟩ : M)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖T ∘L M.subtypeL‖ * ‖Φ a‖ := rfl
  have hPhi_le : ‖Φ a‖ ≤ C_w * ((8 : ℝ) ^ R) ^ s := by
    simpa [C_w, hanorm,
      mul_one] using norm_trigPolyMap_octadicShell_le hs0 R (Finset.Subset.refl _) a
  have h8Rs_le :
      ((8 : ℝ) ^ R) ^ s ≤
        c₀ ^ s * (m : ℝ) ^ s / (Real.log (m : ℝ)) ^ (((d - 1 : ℕ) : ℝ) * s) := by
    calc ((8 : ℝ) ^ R) ^ s
        ≤ (c₀ * (m : ℝ) / (Real.log (m : ℝ)) ^ (d - 1)) ^ s :=
          Real.rpow_le_rpow (by positivity) h8R_le hs0
      _ = c₀ ^ s * (m : ℝ) ^ s / (Real.log (m : ℝ)) ^ (((d - 1 : ℕ) : ℝ) * s) := by
          rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hc₀_pos.le hm_pos.le,
            ← Real.rpow_natCast (Real.log (m : ℝ)) (d - 1), ← Real.rpow_mul hlogm_pos.le]
  have hsqrtm_le :
      Real.sqrt (m : ℝ) ≤
        ‖T ∘L M.subtypeL‖ *
          (C_w * (c₀ ^ s * (m : ℝ) ^ s / (Real.log (m : ℝ)) ^ (((d - 1 : ℕ) : ℝ) * s))) := by
    calc Real.sqrt (m : ℝ)
        ≤ Real.sqrt (Module.finrank ℂ W : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hm_le_W)
      _ ≤ ‖∑ k : S, a k * mFourier k.1 x₀‖ := hx₀
      _ ≤ ‖T ∘L M.subtypeL‖ * ‖Φ a‖ := heval_le
      _ ≤ ‖T ∘L M.subtypeL‖ * (C_w * ((8 : ℝ) ^ R) ^ s) :=
          mul_le_mul_of_nonneg_left hPhi_le (norm_nonneg _)
      _ ≤ ‖T ∘L M.subtypeL‖ *
            (C_w * (c₀ ^ s * (m : ℝ) ^ s / (Real.log (m : ℝ)) ^ (((d - 1 : ℕ) : ℝ) * s))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8Rs_le hCw_pos.le) (norm_nonneg _)
  have hfactor_pos :
      0 < C_w * (c₀ ^ s * (m : ℝ) ^ s / (Real.log (m : ℝ)) ^ (((d - 1 : ℕ) : ℝ) * s)) := by
    positivity
  have hdiv :
      Real.sqrt (m : ℝ) /
          (C_w * (c₀ ^ s * (m : ℝ) ^ s / (Real.log (m : ℝ)) ^ (((d - 1 : ℕ) : ℝ) * s))) ≤
        ‖T ∘L M.subtypeL‖ := (div_le_iff₀ hfactor_pos).2 hsqrtm_le
  refine le_trans (le_of_eq ?_) hdiv
  dsimp only [c₁, rhs]
  rw [Real.sqrt_eq_rpow]
  have hm_rpow : (m : ℝ) ^ (-(s - 1 / 2)) = (m : ℝ) ^ (1 / 2 : ℝ) / (m : ℝ) ^ s := by
    rw [← Real.rpow_sub hm_pos]; congr 1; ring
  rw [hm_rpow]
  field_simp [hCw_pos.ne', (Real.rpow_pos_of_pos hc₀_pos s).ne',
    (Real.rpow_pos_of_pos hm_pos s).ne', (Real.rpow_pos_of_pos hlogm_pos _).ne']

private theorem gelfandNumber_toLpCLM_lower_bound {d : ℕ} {q s : ℝ} (hd : 1 ≤ d)
    (hq2 : 2 ≤ q) (hs : 1 / 2 < s) [Fact (1 ≤ ENNReal.ofReal q)] :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ m : ℕ, 2 ≤ m →
        c₁ * ((m : ℝ) ^ (-(s - (1 / 2 - 1 / q))) *
          (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * (s - (1 / 2 - 1 / q)))) ≤
          ((MixedSobolevSpace.toLpCLM (d := d) (q :=
            ENNReal.ofReal q) hs).gelfandNumber m : ℝ) := by
  classical
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hs0 : 0 ≤ s := by linarith
  let α : ℝ := s - (1 / 2 - 1 / q)
  have hα_pos : 0 < α := by
    dsimp only [α]
    have hinv : 0 < 1 / q := div_pos one_pos hq0
    linarith
  obtain ⟨c₀, hc₀_pos, hparam_lo⟩ := exists_octadicShell_param hd
  let K_num : ℝ := Real.sqrt ((4 : ℝ) ^ d / 2)
  let C_w : ℝ := ((128 : ℝ) ^ d) ^ (s / 2)
  let K_den : ℝ := (270 : ℝ) ^ d * (4 : ℝ) ^ ((d : ℝ) / q) * C_w
  let c₁ : ℝ := K_num / (K_den * c₀ ^ α)
  have hKnum_pos : 0 < K_num := by positivity
  have hCw_pos : 0 < C_w := by positivity
  have hKden_pos : 0 < K_den := by positivity
  have hc₁_pos : 0 < c₁ := by positivity
  refine ⟨c₁, hc₁_pos, fun m hm ↦ ?_⟩
  let T := MixedSobolevSpace.toLpCLM (d := d) (q := ENNReal.ofReal q) hs
  let rhs : ℝ := (m : ℝ) ^ (-α) * (Real.log (m : ℝ)) ^ (((d - 1 : ℕ) : ℝ) * α)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hrhs_pos : 0 < rhs := by positivity
  obtain ⟨R, hcard_ge, h8R_le⟩ := hparam_lo m hm
  let c_nn : ℝ≥0 := ⟨c₁ * rhs, mul_nonneg hc₁_pos.le hrhs_pos.le⟩
  change (c_nn : ℝ) ≤ (T.gelfandNumber m : ℝ)
  rw [NNReal.coe_le_coe, ContinuousLinearMap.le_gelfandNumber_iff]
  intro M _ hM
  rw [← NNReal.coe_le_coe]
  change c₁ * rhs ≤ ‖T ∘L M.subtypeL‖
  let ι := {r : Fin d → ℕ // r ∈ octadicShellIndices d R}
  have hι_nonempty : Nonempty ι := by
    let r₀ : Fin d → ℕ := fun i ↦ if i = ⟨0, hd⟩ then R else 0
    refine ⟨⟨r₀, mem_octadicShellIndices.2 ?_⟩⟩
    simp [r₀]
  let B : ι → Finset (Fin d → ℤ) := fun r ↦ octadicBox r.1
  have hdisj : Pairwise fun r₁ r₂ : ι ↦ Disjoint (B r₁) (B r₂) :=
    fun r₁ r₂ hne ↦ pairwiseDisjoint_octadicBox (fun h ↦ hne (Subtype.ext h))
  let S' : Finset (Fin d → ℤ) := Finset.univ.biUnion B
  have hS'_eq : S' = octadicShell d R := by
    ext k
    simp only [S', B, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_octadicShell]
    exact ⟨fun ⟨⟨r, hr⟩, hk⟩ ↦ ⟨r, mem_octadicShellIndices.1 hr, hk⟩,
      fun ⟨r, hr, hk⟩ ↦ ⟨⟨r, mem_octadicShellIndices.2 hr⟩, hk⟩⟩
  let Φ := trigPolyMap d s S'
  let W : Submodule ℂ (EuclideanSpace ℂ S') := M.comap Φ
  have hfin_ge : S'.card ≤ m + Module.finrank ℂ W :=
    finrank_comap_ge_of_rank_quotient_le S' M hM
  have hcard_S' : 2 * m ≤ S'.card := by rw [hS'_eq]; exact hcard_ge
  have hW_pos : 1 ≤ Module.finrank ℂ W := by omega
  have hW_half : S'.card ≤ 2 * Module.finrank ℂ W := by omega
  obtain ⟨i₀, a, haW, hanorm, x₀, hx₀⟩ :=
    exists_block_subspace_eval_ge_sqrt B hdisj W hW_pos
  have haM : Φ a ∈ M := haW
  have hcard_ι_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ι)
  have hratio_ge :
      (4 : ℝ) ^ d * (8 : ℝ) ^ R / 2 ≤ (Module.finrank ℂ W : ℝ) / (Fintype.card ι : ℝ) := by
    have hcard_ι : Fintype.card ι = Nat.choose (R + d - 1) (d - 1) := by
      rw [Fintype.card_coe, card_octadicShellIndices hd R]
    have hcard_S'_eq : S'.card = Nat.choose (R + d - 1) (d - 1) * 4 ^ d * 8 ^ R := by
      rw [hS'_eq, card_octadicShell hd R]
    have h1 : (S'.card : ℝ) ≤ 2 * (Module.finrank ℂ W : ℝ) := by exact_mod_cast hW_half
    have h2 : (S'.card : ℝ) = (Fintype.card ι : ℝ) * ((4 : ℝ) ^ d * (8 : ℝ) ^ R) := by
      rw [hcard_S'_eq, hcard_ι]; push_cast; ring
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hcard_ι_pos]
    nlinarith
  have hlhs_ge :
      K_num * ((8 : ℝ) ^ R) ^ (1 / 2 : ℝ) ≤
        Real.sqrt ((Module.finrank ℂ W : ℝ) / (Fintype.card ι : ℝ)) := by
    have heq : K_num * ((8 : ℝ) ^ R) ^ (1 / 2 : ℝ) = Real.sqrt ((4 : ℝ) ^ d * (8 : ℝ) ^ R / 2) := by
      dsimp only [K_num]
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
      congr 1; ring
    rw [heq]
    exact Real.sqrt_le_sqrt hratio_ge
  let coeff : (Fin d → ℤ) → ℂ := fun k ↦ if hk : k ∈ S' then a ⟨k, hk⟩ else 0
  have hblock_eq :
      (∑ k ∈ (B i₀).attach,
        a ⟨k.1, Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, k.2⟩⟩ * mFourier k.1 x₀) =
        ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Ico ((4 : ℤ) * 8 ^ (i₀.1 i)) (8 ^ (i₀.1 i + 1))),
          coeff k * mFourier k x₀ := by
    have hBi₀ : B i₀ =
        Fintype.piFinset (fun i ↦ Finset.Ico ((4 : ℤ) * 8 ^ (i₀.1 i)) (8 ^ (i₀.1 i + 1))) := by
      dsimp only [B]
      rw [octadicBox_def]
      congr 1; funext i; exact octadicInterval_def (i₀.1 i)
    rw [← hBi₀, ← Finset.sum_attach (B i₀) (fun k ↦ coeff k * mFourier k x₀)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkS' : k.1 ∈ S' := Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, k.2⟩
    simp only [coeff, hkS', ↓reduceDIte]
  have hshell_eq :
      (fun x : UnitAddTorus (Fin d) ↦
        ∑ k ∈ ((Fintype.piFinset fun _ : Fin d ↦ Finset.range (R + 1)).filter
          fun r ↦ ∑ i, r i = R).biUnion
          (fun r ↦ Fintype.piFinset fun i ↦
            Finset.Ico ((4 : ℤ) * 8 ^ (r i)) (8 ^ (r i + 1))),
          coeff k * mFourier k x) =
        fun x ↦ (Φ a).toFun x := by
    have hset :
        ((Fintype.piFinset fun _ : Fin d ↦ Finset.range (R + 1)).filter
          fun r ↦ ∑ i, r i = R).biUnion
          (fun r ↦ Fintype.piFinset fun i ↦
            Finset.Ico ((4 : ℤ) * 8 ^ (r i)) (8 ^ (r i + 1))) = S' := by
      rw [hS'_eq, octadicShell_def, octadicShellIndices_def]
      refine Finset.biUnion_congr rfl fun r _ ↦ ?_
      rw [octadicBox_def]
      congr 1; funext i; exact (octadicInterval_def (r i)).symm
    funext x
    rw [hset, trigPolyMap_toFun_apply, ← Finset.sum_attach S' (fun k ↦ coeff k * mFourier k x)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [coeff, k.2, ↓reduceDIte, Subtype.coe_eta]
  have hnik := norm_octadicBlock_eval_le_eLpNorm hq1 R i₀.1
    (mem_octadicShellIndices.1 i₀.2) coeff x₀
  rw [← hblock_eq, hshell_eq] at hnik
  have heLp_eq :
      (eLpNorm (fun x ↦ (Φ a).toFun x) (ENNReal.ofReal q) volume).toReal = ‖T (Φ a)‖ := by
    have hLp : T (Φ a) = ContinuousMap.toLp (ENNReal.ofReal q) volume ℂ (Φ a).toFun :=
      MixedSobolevSpace.toLpCLM_apply hs (Φ a)
    rw [hLp, Lp.norm_def]
    congr 1
    exact (eLpNorm_congr_ae
      (ContinuousMap.coeFn_toLp (p := ENNReal.ofReal q) (μ := volume) (𝕜 := ℂ) (Φ a).toFun)).symm
  rw [heLp_eq] at hnik
  have hT_le : ‖T (Φ a)‖ ≤ ‖T ∘L M.subtypeL‖ * (C_w * ((8 : ℝ) ^ R) ^ s) := by
    have h1 : ‖T (Φ a)‖ ≤ ‖T ∘L M.subtypeL‖ * ‖Φ a‖ :=
      ContinuousLinearMap.le_opNorm (T ∘L M.subtypeL) ⟨Φ a, haM⟩
    have h2 : ‖Φ a‖ ≤ C_w * ((8 : ℝ) ^ R) ^ s := by
      simpa [C_w, hanorm, mul_one] using norm_trigPolyMap_octadicShell_le hs0 R hS'_eq.subset a
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  have hchain :
      K_num * ((8 : ℝ) ^ R) ^ (1 / 2 : ℝ) ≤
        K_den * ((8 : ℝ) ^ R) ^ (1 / q + s) * ‖T ∘L M.subtypeL‖ := by
    calc K_num * ((8 : ℝ) ^ R) ^ (1 / 2 : ℝ)
        ≤ Real.sqrt ((Module.finrank ℂ W : ℝ) / (Fintype.card ι : ℝ)) := hlhs_ge
      _ ≤ ‖∑ k ∈ (B i₀).attach,
            a ⟨k.1, Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, k.2⟩⟩ * mFourier k.1 x₀‖ := hx₀
      _ ≤ (270 : ℝ) ^ d * (4 : ℝ) ^ ((d : ℝ) / q) * ((8 : ℝ) ^ R) ^ (1 / q) * ‖T (Φ a)‖ := hnik
      _ ≤ (270 : ℝ) ^ d * (4 : ℝ) ^ ((d : ℝ) / q) * ((8 : ℝ) ^ R) ^ (1 / q) *
            (‖T ∘L M.subtypeL‖ * (C_w * ((8 : ℝ) ^ R) ^ s)) :=
          mul_le_mul_of_nonneg_left hT_le (by positivity)
      _ = K_den * (((8 : ℝ) ^ R) ^ (1 / q) * ((8 : ℝ) ^ R) ^ s) * ‖T ∘L M.subtypeL‖ := by
          dsimp only [K_den]; ring
      _ = K_den * ((8 : ℝ) ^ R) ^ (1 / q + s) * ‖T ∘L M.subtypeL‖ := by
          rw [← Real.rpow_add (by positivity)]
  have hKnum_le : K_num ≤ K_den * ((8 : ℝ) ^ R) ^ α * ‖T ∘L M.subtypeL‖ := by
    have h8_half_pos : (0 : ℝ) < ((8 : ℝ) ^ R) ^ (1 / 2 : ℝ) := by positivity
    have hsplit : ((8 : ℝ) ^ R) ^ (1 / q + s) =
        ((8 : ℝ) ^ R) ^ α * ((8 : ℝ) ^ R) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1; dsimp only [α]; ring
    rw [hsplit] at hchain
    have hmul_le :
        K_num * ((8 : ℝ) ^ R) ^ (1 / 2 : ℝ) ≤
          (K_den * ((8 : ℝ) ^ R) ^ α * ‖T ∘L M.subtypeL‖) * ((8 : ℝ) ^ R) ^ (1 / 2 : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right hmul_le h8_half_pos
  have h8Rα_le :
      ((8 : ℝ) ^ R) ^ α ≤
        c₀ ^ α * (m : ℝ) ^ α / (Real.log (m : ℝ)) ^ (((d - 1 : ℕ) : ℝ) * α) := by
    calc ((8 : ℝ) ^ R) ^ α
        ≤ (c₀ * (m : ℝ) / (Real.log (m : ℝ)) ^ (d - 1)) ^ α :=
          Real.rpow_le_rpow (by positivity) h8R_le hα_pos.le
      _ = c₀ ^ α * (m : ℝ) ^ α / (Real.log (m : ℝ)) ^ (((d - 1 : ℕ) : ℝ) * α) := by
          rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hc₀_pos.le hm_pos.le,
            ← Real.rpow_natCast (Real.log (m : ℝ)) (d - 1), ← Real.rpow_mul hlogm_pos.le]
  have hKnum_le2 :
      K_num ≤
        (K_den * (c₀ ^ α * (m : ℝ) ^ α / (Real.log (m : ℝ)) ^ (((d - 1 : ℕ) : ℝ) * α))) *
          ‖T ∘L M.subtypeL‖ :=
    hKnum_le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h8Rα_le hKden_pos.le) (norm_nonneg _))
  have hfac_pos :
      0 < K_den * (c₀ ^ α * (m : ℝ) ^ α / (Real.log (m : ℝ)) ^ (((d - 1 : ℕ) : ℝ) * α)) := by
    positivity
  have hdiv :
      K_num /
          (K_den * (c₀ ^ α * (m : ℝ) ^ α / (Real.log (m : ℝ)) ^ (((d - 1 : ℕ) : ℝ) * α))) ≤
        ‖T ∘L M.subtypeL‖ := (div_le_iff₀ hfac_pos).2 (by linarith)
  refine le_trans (le_of_eq ?_) hdiv
  dsimp only [c₁, rhs]
  rw [Real.rpow_neg hm_pos.le]
  field_simp [hKden_pos.ne', (Real.rpow_pos_of_pos hc₀_pos α).ne',
    (Real.rpow_pos_of_pos hm_pos α).ne', (Real.rpow_pos_of_pos hlogm_pos _).ne']

private theorem eLpNorm_mixedDyadicBlock_sq_le {d : ℕ} {q : ℝ} (hq2 : 2 ≤ q)
    (j : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    (eLpNorm (mixedDyadicBlock canonicalDyadicUnityDecomp j f) (ENNReal.ofReal q) volume) ^
        (2 : ℝ) ≤
      ENNReal.ofReal (((45 : ℝ) ^ d) ^ (2 * (q - 2) / q) *
        (2 : ℝ) ^ (2 * (1 / 2 - 1 / q) * ∑ i : Fin d, (j i : ℝ))) *
        (eLpNorm (mixedDyadicBlock canonicalDyadicUnityDecomp j f) 2 volume) ^ (2 : ℝ) := by
  let g := mixedDyadicBlock canonicalDyadicUnityDecomp j f
  let q_e : ℝ≥0∞ := ENNReal.ofReal q
  have hq0 : 0 < q := by linarith
  have hq_ne0 : q_e ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have hq_toReal : q_e.toReal = q := ENNReal.toReal_ofReal hq0.le
  have hg_cont : Continuous g := continuous_mixedDyadicBlock _ j f
  have hg2_ne_top : eLpNorm g 2 volume ≠ ⊤ := (memLp_mixedDyadicBlock _ j f 2).eLpNorm_lt_top.ne
  let B : ℝ := (45 : ℝ) ^ d * (2 : ℝ) ^ ((∑ i : Fin d, (j i : ℝ)) * (1 / 2 : ℝ))
  have hB_pos : 0 < B := by positivity
  have hpt : ∀ x, ‖g x‖ₑ ≤ ENNReal.ofReal B * eLpNorm g 2 volume := fun x ↦ by
    have h1 := norm_mixedDyadicBlock_le_eLpNorm (p := 2) (by norm_num)
      canonicalDyadicUnityDecomp j f x
    have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    simp only [h2top, ↓reduceIte, ENNReal.toReal_ofNat] at h1
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal hg2_ne_top, ← ENNReal.ofReal_mul hB_pos.le]
    exact ENNReal.ofReal_le_ofReal h1
  have hlint2 : ∫⁻ x : UnitAddTorus (Fin d), ‖g x‖ₑ ^ (2 : ℝ) = (eLpNorm g 2 volume) ^ (2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hg_cont.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
      one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  have hpowq :
      (eLpNorm g q_e volume) ^ q ≤ (ENNReal.ofReal B) ^ (q - 2) * (eLpNorm g 2 volume) ^ q := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 ENNReal.ofReal_ne_top
      hg_cont.aestronglyMeasurable, hq_toReal, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    calc ∫⁻ x : UnitAddTorus (Fin d), ‖g x‖ₑ ^ q
        = ∫⁻ x : UnitAddTorus (Fin d), ‖g x‖ₑ ^ (q - 2) * ‖g x‖ₑ ^ (2 : ℝ) :=
          lintegral_congr fun x ↦ by
            rw [← ENNReal.rpow_add_of_nonneg (q - 2) 2 (by linarith) (by norm_num),
              show q - 2 + 2 = q by ring]
      _ ≤ ∫⁻ x : UnitAddTorus (Fin d),
            (ENNReal.ofReal B * eLpNorm g 2 volume) ^ (q - 2) * ‖g x‖ₑ ^ (2 : ℝ) :=
          lintegral_mono fun x ↦ mul_le_mul_left (ENNReal.rpow_le_rpow (hpt x) (by linarith)) _
      _ = (ENNReal.ofReal B * eLpNorm g 2 volume) ^ (q - 2) *
            ∫⁻ x : UnitAddTorus (Fin d), ‖g x‖ₑ ^ (2 : ℝ) :=
          lintegral_const_mul _ (hg_cont.measurable.eNorm.pow_const _)
      _ = (ENNReal.ofReal B) ^ (q - 2) *
            ((eLpNorm g 2 volume) ^ (q - 2) * (eLpNorm g 2 volume) ^ (2 : ℝ)) := by
          rw [hlint2, ENNReal.mul_rpow_of_nonneg _ _ (by linarith), mul_assoc]
      _ = (ENNReal.ofReal B) ^ (q - 2) * (eLpNorm g 2 volume) ^ q := by
          rw [← ENNReal.rpow_add_of_nonneg (q - 2) 2 (by linarith) (by norm_num),
            show q - 2 + 2 = q by ring]
  have hsq := ENNReal.rpow_le_rpow hpowq (show (0 : ℝ) ≤ 2 / q by positivity)
  rw [← ENNReal.rpow_mul, mul_div_cancel₀ 2 hq0.ne',
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_div_cancel₀ 2 hq0.ne',
    ENNReal.ofReal_rpow_of_pos hB_pos] at hsq
  refine hsq.trans_eq ?_
  congr 2
  rw [show (q - 2) * (2 / q) = 2 * (q - 2) / q by ring]
  dsimp only [B]
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
  congr 2; field_simp [hq0.ne']

private theorem tsum_indicator_prod_canonicalDyadic_ne_zero_le {d : ℕ}
    (k : Fin d → ℤ) (a : ℝ≥0∞) :
    (∑' j : Fin d → ℕ,
      if (∏ i : Fin d, canonicalDyadicUnityDecomp (j i) (k i : ℝ)) ≠ 0 then a else 0) ≤
      ENNReal.ofReal ((3 : ℝ) ^ d) * a := by
  classical
  let F : Fin d → Finset ℕ := fun i ↦
    (Finset.range (Int.natAbs (k i) + 2)).filter fun m ↦ canonicalDyadicUnityDecomp m (k i : ℝ) ≠ 0
  let box : Finset (Fin d → ℕ) := Fintype.piFinset F
  have hmem : ∀ j : Fin d → ℕ,
      (∏ i : Fin d, canonicalDyadicUnityDecomp (j i) (k i : ℝ)) ≠ 0 → j ∈ box := by
    intro j hj
    rw [Fintype.mem_piFinset]
    intro i
    have hne : canonicalDyadicUnityDecomp (j i) (k i : ℝ) ≠ 0 :=
      (Finset.prod_ne_zero_iff.1 hj) i (Finset.mem_univ i)
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hne⟩
    by_contra hge
    push Not at hge
    have hlt : |(k i : ℝ)| < (2 : ℝ) ^ ((j i : ℤ) - 1) := by
      have habs : |(k i : ℝ)| = ((Int.natAbs (k i) : ℕ) : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [habs, show ((j i : ℤ) - 1) = ((j i - 1 : ℕ) : ℤ) by omega, zpow_natCast]
      have hnat : Int.natAbs (k i) < 2 ^ (j i - 1) :=
        lt_of_lt_of_le (by omega : Int.natAbs (k i) < j i - 1) Nat.lt_two_pow_self.le
      exact_mod_cast hnat
    exact hne (isDyadicUnityDecomp_canonical.eq_zero_of_abs_lt (by omega) hlt)
  have hle_box :
      (∑' j : Fin d → ℕ,
        if (∏ i : Fin d, canonicalDyadicUnityDecomp (j i) (k i : ℝ)) ≠ 0 then a else 0) ≤
        ∑ _ ∈ box, a := by
    have htsum_box : (∑' j : Fin d → ℕ, if j ∈ box then a else 0) = ∑ _ ∈ box, a := by
      rw [tsum_eq_sum (s := box) fun j hj ↦ by simp [hj]]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
    rw [← htsum_box]
    refine tsum_le_tsum fun j ↦ ?_
    split_ifs with hj hbox
    · exact le_rfl
    · exact absurd (hmem j hj) hbox
    · exact bot_le
    · exact le_rfl
  have hcard : box.card ≤ 3 ^ d := by
    rw [Fintype.card_piFinset]
    exact (Finset.prod_le_prod fun i _ ↦
      isDyadicUnityDecomp_canonical.card_nonzero_le_three _ _).trans_eq (by simp)
  refine hle_box.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_left ?_ a
  rw [show ((3 : ℝ) ^ d) = ((3 ^ d : ℕ) : ℝ) by norm_cast, ENNReal.ofReal_natCast]
  exact_mod_cast hcard

private theorem gelfandNumber_toLpCLM_upper_bound {d : ℕ} {q s : ℝ} (hd : 1 ≤ d)
    (hq2 : 2 ≤ q) (hs : 1 / 2 < s) [Fact (1 ≤ ENNReal.ofReal q)] :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ m : ℕ, 2 ≤ m →
        ((MixedSobolevSpace.toLpCLM (d := d) (q := ENNReal.ofReal q) hs).gelfandNumber m : ℝ) ≤
          c₂ * ((m : ℝ) ^ (-(s - (1 / 2 - 1 / q))) *
            (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * (s - (1 / 2 - 1 / q)))) := by
  classical
  have hq0 : 0 < q := by linarith
  have hs0 : 0 ≤ s := by linarith
  let α : ℝ := s - (1 / 2 - 1 / q)
  have hα_pos : 0 < α := by
    have hinv : 0 < 1 / q := div_pos one_pos hq0
    dsimp only [α]; linarith
  let T := MixedSobolevSpace.toLpCLM (d := d) (q := ENNReal.ofReal q) hs
  let rhs : ℕ → ℝ := fun m ↦
    (m : ℝ) ^ (-α) * (Real.log (m : ℝ)) ^ (((d - 1 : ℕ) : ℝ) * α)
  have hrhs_pos : ∀ m : ℕ, 2 ≤ m → 0 < rhs m := fun m hm ↦ by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    dsimp only [rhs]; positivity
  obtain ⟨m₀, _, a₁, _, ha₁, _, hparam_hi⟩ := exists_hyperbolicCrossBox_param hd
  obtain ⟨C_LP, hCLP_pos, hLP⟩ := exists_eLpNorm_le_mixedDyadic_l2 (d := d) hd hq2
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := isDyadicUnityDecomp_canonical.exists_abs_le
  let C_B : ℝ := ((45 : ℝ) ^ d) ^ (2 * (q - 2) / q)
  let K_base : ℝ := C_B * (4 : ℝ) ^ ((d : ℝ) * s) * (C₀ ^ 2) ^ d * (3 : ℝ) ^ d
  have hKbase_pos : 0 < K_base := by positivity
  let C_hi : ℝ := C_LP * Real.sqrt K_base * a₁ ^ (-α)
  exact gelfandNumber_le_of_eventually_le T hrhs_pos (by positivity : 0 < C_hi) fun m hm hm_ge ↦ by
    obtain ⟨n, hcard_le, h2n_ge, _⟩ := hparam_hi m hm_ge
    let S := hyperbolicCrossBox d n
    let M := LinearMap.ker (fourierRestrictLM d s S)
    have hrank := rank_quotient_ker_fourierRestrictLM_le (s := s) hcard_le
    let C_n : ℝ := C_LP * Real.sqrt K_base * (2 : ℝ) ^ (-(α * (n : ℝ)))
    have hCn_pos : 0 < C_n := by positivity
    have hop : ‖T ∘L M.subtypeL‖ ≤ C_n := by
      refine ContinuousLinearMap.opNorm_le_bound _ hCn_pos.le fun f ↦ ?_
      have hvan : ∀ k ∈ S, mFourierCoeff f.1.toFun k = 0 := fun k hk ↦ congrFun f.2 ⟨k, hk⟩
      have hnorm_eq :
          ‖(T ∘L M.subtypeL) f‖ = (eLpNorm f.1.toFun (ENNReal.ofReal q) volume).toReal := by
        change ‖T f.1‖ = _
        rw [MixedSobolevSpace.toLpCLM_apply hs f.1, Lp.norm_def]
        congr 1
        exact eLpNorm_congr_ae
          (ContinuousMap.coeFn_toLp (p := ENNReal.ofReal q) (μ := volume) (𝕜 := ℂ) f.1.toFun)
      rw [hnorm_eq]
      let K_step : ℝ :=
        C_B * (4 : ℝ) ^ ((d : ℝ) * s) * (C₀ ^ 2) ^ d * (2 : ℝ) ^ (-(2 * α * (n : ℝ)))
      have hKstep_pos : 0 < K_step := by positivity
      have hblock_le : ∀ j : Fin d → ℕ,
          (eLpNorm (mixedDyadicBlock canonicalDyadicUnityDecomp j f.1.toFun)
              (ENNReal.ofReal q) volume) ^ (2 : ℝ) ≤
            ENNReal.ofReal K_step *
              ∑' k : Fin d → ℤ,
                if (∏ i : Fin d, canonicalDyadicUnityDecomp (j i) (k i : ℝ)) ≠ 0 then
                  ENNReal.ofReal (mixedSobolevWeight s k * ‖mFourierCoeff f.1.toFun k‖ ^ 2)
                else 0 := by
        intro j
        by_cases hjn : ∑ i : Fin d, j i ≤ n
        · have hzero : mixedDyadicBlock canonicalDyadicUnityDecomp j f.1.toFun = 0 := by
            funext x
            rw [mixedDyadicBlock_apply, Pi.zero_apply]
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            rw [hvan k (mixedFreqBox_subset_hyperbolicCrossBox hjn hk), zero_mul, zero_mul]
          rw [hzero, eLpNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
          exact bot_le
        · have hnj : (n : ℝ) ≤ ∑ i : Fin d, (j i : ℝ) := by
            have hnat : n ≤ ∑ i : Fin d, j i := by omega
            exact_mod_cast hnat
          refine (eLpNorm_mixedDyadicBlock_sq_le hq2 j f.1.toFun).trans ?_
          rw [eLpNorm_two_mixedDyadicBlock_sq isDyadicUnityDecomp_canonical j f.1.toFun,
            ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          refine tsum_le_tsum fun k ↦ ?_
          split_ifs with hP
          · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hKstep_pos.le]
            refine ENNReal.ofReal_le_ofReal ?_
            have hw := mixedSobolevWeight_ge_of_prod_canonicalDyadic_ne_zero hs0 hP
            have hprod_le :
                (∏ i : Fin d, (canonicalDyadicUnityDecomp (j i) (k i : ℝ)) ^ 2) ≤ (C₀ ^ 2) ^ d :=
              (Finset.prod_le_prod₀ (g := fun _ : Fin d ↦ C₀ ^ 2) (fun _ _ ↦ sq_nonneg _)
                fun i _ ↦ by
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hC₀ (j i) (k i : ℝ)) 2).trans_eq (by simp)
            have h2exp :
                (2 : ℝ) ^ (2 * (1 / 2 - 1 / q) * ∑ i : Fin d, (j i : ℝ)) ≤
                  (2 : ℝ) ^ (-(2 * α * (n : ℝ))) * (4 : ℝ) ^ ((d : ℝ) * s) *
                    mixedSobolevWeight s k := by
              have hdec :
                  (2 : ℝ) ^ (2 * (1 / 2 - 1 / q) * ∑ i : Fin d, (j i : ℝ)) =
                    (2 : ℝ) ^ (-(2 * α * ∑ i : Fin d, (j i : ℝ))) *
                      (2 : ℝ) ^ (2 * s * ∑ i : Fin d, (j i : ℝ)) := by
                rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp only [α]; ring
              have hmono :
                  (2 : ℝ) ^ (-(2 * α * ∑ i : Fin d, (j i : ℝ))) ≤
                    (2 : ℝ) ^ (-(2 * α * (n : ℝ))) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
              have hw' :
                  (2 : ℝ) ^ (2 * s * ∑ i : Fin d, (j i : ℝ)) ≤
                    (4 : ℝ) ^ ((d : ℝ) * s) * mixedSobolevWeight s k := by
                have hmul := mul_le_mul_of_nonneg_left hw
                  (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ ((d : ℝ) * s))
                rwa [← mul_assoc, ← Real.rpow_add (by norm_num),
                  show (d : ℝ) * s + -(d : ℝ) * s = 0 by ring, Real.rpow_zero, one_mul] at hmul
              rw [hdec]
              exact (mul_le_mul hmono hw' (by positivity) (by positivity)).trans_eq (by ring)
            have hw_nn : 0 ≤ mixedSobolevWeight s k := mixedSobolevWeight_nonneg s k
            exact (show C_B * (2 : ℝ) ^ (2 * (1 / 2 - 1 / q) * ∑ i : Fin d, (j i : ℝ)) *
                (‖mFourierCoeff f.1.toFun k‖ ^ 2 *
                  ∏ i : Fin d, (canonicalDyadicUnityDecomp (j i) (k i : ℝ)) ^ 2) ≤
                C_B * ((2 : ℝ) ^ (-(2 * α * (n : ℝ))) * (4 : ℝ) ^ ((d : ℝ) * s) *
                  mixedSobolevWeight s k) *
                (‖mFourierCoeff f.1.toFun k‖ ^ 2 * (C₀ ^ 2) ^ d) by gcongr).trans_eq
              (by dsimp only [K_step]; ring)
          · push Not at hP
            have hsq0 : (∏ i : Fin d, (canonicalDyadicUnityDecomp (j i) (k i : ℝ)) ^ 2) = 0 := by
              rw [Finset.prod_pow, hP, zero_pow (by norm_num)]
            simp [hsq0]
      have htsum_le :
          (∑' j : Fin d → ℕ,
            (eLpNorm (mixedDyadicBlock canonicalDyadicUnityDecomp j f.1.toFun)
              (ENNReal.ofReal q) volume) ^ (2 : ℝ)) ≤
            ENNReal.ofReal (K_base * (2 : ℝ) ^ (-(2 * α * (n : ℝ)))) *
              (ENNReal.ofReal ‖f.1‖) ^ (2 : ℝ) := by
        calc ∑' j : Fin d → ℕ,
              (eLpNorm (mixedDyadicBlock canonicalDyadicUnityDecomp j f.1.toFun)
                (ENNReal.ofReal q) volume) ^ (2 : ℝ)
            ≤ ∑' j : Fin d → ℕ, ENNReal.ofReal K_step *
                ∑' k : Fin d → ℤ,
                  if (∏ i : Fin d, canonicalDyadicUnityDecomp (j i) (k i : ℝ)) ≠ 0 then
                    ENNReal.ofReal (mixedSobolevWeight s k * ‖mFourierCoeff f.1.toFun k‖ ^ 2)
                  else 0 := tsum_le_tsum hblock_le
          _ = ENNReal.ofReal K_step *
                ∑' k : Fin d → ℤ, ∑' j : Fin d → ℕ,
                  if (∏ i : Fin d, canonicalDyadicUnityDecomp (j i) (k i : ℝ)) ≠ 0 then
                    ENNReal.ofReal (mixedSobolevWeight s k * ‖mFourierCoeff f.1.toFun k‖ ^ 2)
                  else 0 := by rw [ENNReal.tsum_mul_left, tsum_comm]
          _ ≤ ENNReal.ofReal K_step *
                ∑' k : Fin d → ℤ, ENNReal.ofReal ((3 : ℝ) ^ d) *
                  ENNReal.ofReal (mixedSobolevWeight s k * ‖mFourierCoeff f.1.toFun k‖ ^ 2) :=
              mul_le_mul_right (tsum_le_tsum fun k ↦
                tsum_indicator_prod_canonicalDyadic_ne_zero_le k _) _
          _ = ENNReal.ofReal (K_base * (2 : ℝ) ^ (-(2 * α * (n : ℝ)))) *
                (ENNReal.ofReal ‖f.1‖) ^ (2 : ℝ) := by
              rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul hKstep_pos.le,
                ← mixedSobolevComplexENorm_sq, ← MixedSobolevSpace.ofReal_norm_eq]
              congr 2; dsimp only [K_step, K_base]; ring
      have heLp_le :
          eLpNorm f.1.toFun (ENNReal.ofReal q) volume ≤ ENNReal.ofReal (C_n * ‖f.1‖) := by
        refine (hLP f.1.toFun.continuous
          (mixedSobolevSpace_summable_norm_mFourierCoeff hs f.1)).trans ?_
        calc ENNReal.ofReal C_LP *
              (∑' j : Fin d → ℕ,
                (eLpNorm (mixedDyadicBlock canonicalDyadicUnityDecomp j f.1.toFun)
                  (ENNReal.ofReal q) volume) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
            ≤ ENNReal.ofReal C_LP *
                (ENNReal.ofReal (K_base * (2 : ℝ) ^ (-(2 * α * (n : ℝ)))) *
                  (ENNReal.ofReal ‖f.1‖) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
              mul_le_mul_right (ENNReal.rpow_le_rpow htsum_le (by norm_num)) _
          _ = ENNReal.ofReal (C_n * ‖f.1‖) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
                mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
                ENNReal.ofReal_rpow_of_pos (by positivity), ← mul_assoc,
                ← ENNReal.ofReal_mul hCLP_pos.le, ← ENNReal.ofReal_mul (by positivity)]
              congr 2; dsimp only [C_n]
              rw [Real.mul_rpow hKbase_pos.le (by positivity), ← Real.sqrt_eq_rpow,
                ← Real.rpow_mul (by norm_num),
                show -(2 * α * (n : ℝ)) * (1 / 2) = -(α * (n : ℝ)) by ring, ← mul_assoc]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_le).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hCn_pos.le (norm_nonneg f.1)))
    have hgf_le : (T.gelfandNumber m : ℝ) ≤ C_n :=
      (show (T.gelfandNumber m : ℝ) ≤ ‖T ∘L M.subtypeL‖ by
        exact_mod_cast T.gelfandNumber_le hrank).trans hop
    have h2n_pow := rpow_two_neg_le_of_div_log hm ha₁ hα_pos h2n_ge
    refine hgf_le.trans ?_
    dsimp only [C_n, C_hi, rhs]
    exact (mul_le_mul_of_nonneg_left h2n_pow (by positivity)).trans_eq (by ring)

/-! ### 4. Nguyen (2017) Hyperbolic Gelfand-Number Asymptotics and Corollaries -/

/-- **Nguyen Gelfand-number asymptotics for periodic mixed Sobolev spaces** (Van Kien Nguyen,
*J. Complexity* **41** (2017), 35–57, Theorems 2.2 & 2.8), proved under standard Lean axioms:
for `d ≥ 1`,
1. For `2 ≤ q < ∞` and `s > 1 / 2`,
   `c_m(H^s_mix(𝕋^d) → L_q(𝕋^d)) ≍ m^(-(s - 1/2 + 1/q)) * (log m)^((d - 1) * (s - 1/2 + 1/q))`
   for all `m ≥ 2`.
2. For `q = ∞` and `s > 1`,
   `c_m(H^s_mix(𝕋^d) → C(𝕋^d)) ≍ m^(-(s - 1/2)) * (log m)^((d - 1) * s)` for all `m ≥ 2`. -/
theorem nguyen_gelfandNumber_mixedSobolev :
    (∀ {d : ℕ} {q s : ℝ}, 1 ≤ d → ∀ (hq2 : 2 ≤ q) (hs : 1 / 2 < s),
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ m : ℕ, 2 ≤ m →
          let _ : Fact (1 ≤ ENNReal.ofReal q) :=
            ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
          let T := MixedSobolevSpace.toLpCLM (d := d) (q := ENNReal.ofReal q) hs
          let c := (T.gelfandNumber m : ℝ)
          let rhs := (m : ℝ) ^ (-(s - (1 / 2 - 1 / q))) *
            (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * (s - (1 / 2 - 1 / q)))
          c₁ * rhs ≤ c ∧ c ≤ c₂ * rhs) ∧
    (∀ {d : ℕ} {s : ℝ}, 1 ≤ d → ∀ (hs : 1 < s),
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ m : ℕ, 2 ≤ m →
          let T := MixedSobolevSpace.toContCLM (d := d) (s := s) (by linarith)
          let c := (T.gelfandNumber m : ℝ)
          let rhs := (m : ℝ) ^ (-(s - 1 / 2)) * (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * s)
          c₁ * rhs ≤ c ∧ c ≤ c₂ * rhs) :=
  ⟨fun {d q s} hd hq2 hs ↦ by
    let _ : Fact (1 ≤ ENNReal.ofReal q) :=
      ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
    obtain ⟨c₁, hc₁, hlo⟩ := gelfandNumber_toLpCLM_lower_bound (d := d) (q := q) (s := s) hd hq2 hs
    obtain ⟨c₂, hc₂, hhi⟩ := gelfandNumber_toLpCLM_upper_bound (d := d) (q := q) (s := s) hd hq2 hs
    exact ⟨c₁, c₂, hc₁, hc₂, fun m hm ↦ ⟨hlo m hm, hhi m hm⟩⟩,
  fun hd hs ↦ gelfandNumber_toContCLM_bounds hd (by linarith)⟩

/-- Real-valued `L_q` (`2 ≤ q < ∞`) Gelfand-number asymptotics for `MixedSobolevSpace d s`. -/
theorem mixedSobolev_gelfandNumber_lp_real {d : ℕ} {q s : ℝ} (hd : 1 ≤ d) (hq2 : 2 ≤ q)
    (hs : 1 / 2 < s) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ m : ℕ, 2 ≤ m →
        let _ : Fact (1 ≤ ENNReal.ofReal q) :=
          ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
        let T := MixedSobolevSpace.toLpCLM (d := d) (q := ENNReal.ofReal q) hs
        let c := (T.gelfandNumber m : ℝ)
        let rhs := (m : ℝ) ^ (-(s - (1 / 2 - 1 / q))) *
          (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * (s - (1 / 2 - 1 / q)))
        c₁ * rhs ≤ c ∧ c ≤ c₂ * rhs :=
  nguyen_gelfandNumber_mixedSobolev.1 hd hq2 hs

/-- Real-valued `C(𝕋^d)` (`L_∞`) Gelfand-number asymptotics for `MixedSobolevSpace d s`. -/
theorem mixedSobolev_gelfandNumber_continuous_real {d : ℕ} {s : ℝ} (hd : 1 ≤ d) (hs : 1 < s) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ m : ℕ, 2 ≤ m →
        let T := MixedSobolevSpace.toContCLM (d := d) (by linarith : 1 / 2 < s)
        let c := (T.gelfandNumber m : ℝ)
        let rhs := (m : ℝ) ^ (-(s - 1 / 2)) * (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * s)
        c₁ * rhs ≤ c ∧ c ≤ c₂ * rhs :=
  nguyen_gelfandNumber_mixedSobolev.2 hd hs

end UnitAddTorus
