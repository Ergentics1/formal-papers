module

public import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.ParabolicBarrier
public import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.ParabolicCovering
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Euclidean

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Parabolic Krylov–Safonov Weak Harnack Inequality

This module combines the unit-ball parabolic basic measure estimate
(`TauCeti.PDE.parabolic_unit_measure_estimate`) with the parabolic ink-spots covering lemma
(`TauCeti.PDE.parabolic_ink_spots_covering`) to prove the parabolic Krylov–Safonov weak Harnack
inequality (`TauCeti.PDE.parabolic_weak_harnack`) for classical `C²` nonnegative supersolutions
of linear non-divergence parabolic equations with uniformly parabolic coefficients and bounded
drift.

## Main declarations

* `PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.parabolicCylinder`,
  `TauCeti.PDE.parabolicBottomCylinder`, `TauCeti.PDE.parabolicTopCylinder`,
  `TauCeti.PDE.parabolicShrinkFactor`: backward parabolic cylinders suited to interior regularity
  up to the top time slice `t = t_c`.
* `TauCeti.PDE.parabolic_weak_harnack`: scaled and centered parabolic Krylov–Safonov weak Harnack
  inequality at a small exponent `p₀ ∈ (0, 1 / 2]`.
-/

public section
noncomputable section

namespace PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

open Metric Set TauCeti.PDE

/-- The full backward parabolic cylinder `B̄(x_c, 10 √n r) × [t_c - 8 h₀ r², t_c]`. -/
def parabolicCylinder (n : ℕ) (Lam₀ : ℝ) (x_c : EuclideanSpace ℝ (Fin n)) (t_c r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  closedBall x_c (10 * √(n : ℝ) * r) ×ˢ Icc (t_c - 8 * parabolicTimeScale n Lam₀ * r ^ 2) t_c

end PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

namespace TauCeti.PDE

open Filter Function MeasureTheory Metric Set Topology
open PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ}

/-! ### Backward parabolic cylinders and measure-preserving coordinate maps -/

/-- The center `(1 / 2, ..., 1 / 2)` of the unit dyadic cube `[0, 1)^n` in `EuclideanSpace`. -/
def parabolicUnitCenter (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (2⁻¹ : ℝ))

/-- Defining equation for `parabolicUnitCenter`. -/
theorem parabolicUnitCenter_eq (n : ℕ) :
    parabolicUnitCenter n = WithLp.toLp 2 (fun _ : Fin n ↦ (2⁻¹ : ℝ)) := by rfl

/-- Defining equation for `parabolicCylinder`. -/
theorem parabolicCylinder_eq (n : ℕ) (Lam₀ : ℝ) (x_c : EuclideanSpace ℝ (Fin n)) (t_c r : ℝ) :
    parabolicCylinder n Lam₀ x_c t_c r =
      closedBall x_c (10 * √(n : ℝ) * r) ×ˢ
        Icc (t_c - 8 * parabolicTimeScale n Lam₀ * r ^ 2) t_c := by rfl

/-- Membership criterion for `parabolicCylinder`. -/
@[simp] theorem mem_parabolicCylinder {Lam₀ : ℝ} {x_c : EuclideanSpace ℝ (Fin n)} {t_c r : ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} :
    z ∈ parabolicCylinder n Lam₀ x_c t_c r ↔
      z.1 ∈ closedBall x_c (10 * √(n : ℝ) * r) ∧
        z.2 ∈ Icc (t_c - 8 * parabolicTimeScale n Lam₀ * r ^ 2) t_c := by rfl

/-- The lower averaging cylinder `Φ_{x_c, t_c, r}(([0, 1)^n) × [0, h₀))` inside
`parabolicCylinder`. -/
def parabolicBottomCylinder (n : ℕ) (Lam₀ : ℝ) (x_c : EuclideanSpace ℝ (Fin n)) (t_c r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  parabolicRescale (x_c - r • parabolicUnitCenter n)
    (t_c - 8 * parabolicTimeScale n Lam₀ * r ^ 2) r ''
      ((WithLp.ofLp ⁻¹' dyadicCube (0 : ℤ) (0 : Fin n → ℤ)) ×ˢ
        Ico 0 (parabolicTimeScale n Lam₀))

/-- Defining equation for `parabolicBottomCylinder`. -/
theorem parabolicBottomCylinder_eq (n : ℕ) (Lam₀ : ℝ) (x_c : EuclideanSpace ℝ (Fin n))
    (t_c r : ℝ) :
    parabolicBottomCylinder n Lam₀ x_c t_c r =
      parabolicRescale (x_c - r • parabolicUnitCenter n)
        (t_c - 8 * parabolicTimeScale n Lam₀ * r ^ 2) r ''
          ((WithLp.ofLp ⁻¹' dyadicCube (0 : ℤ) (0 : Fin n → ℤ)) ×ˢ
            Ico 0 (parabolicTimeScale n Lam₀)) := by rfl

/-- The upper target cylinder `B̄(x_c, r / 4) × [t_c - 4 h₀ r², t_c]` inside
`parabolicCylinder`. -/
def parabolicTopCylinder (n : ℕ) (Lam₀ : ℝ) (x_c : EuclideanSpace ℝ (Fin n)) (t_c r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  closedBall x_c (r / 4) ×ˢ Icc (t_c - 4 * parabolicTimeScale n Lam₀ * r ^ 2) t_c

/-- Defining equation for `parabolicTopCylinder`. -/
theorem parabolicTopCylinder_eq (n : ℕ) (Lam₀ : ℝ) (x_c : EuclideanSpace ℝ (Fin n)) (t_c r : ℝ) :
    parabolicTopCylinder n Lam₀ x_c t_c r =
      closedBall x_c (r / 4) ×ˢ Icc (t_c - 4 * parabolicTimeScale n Lam₀ * r ^ 2) t_c := by rfl

/-- Membership criterion for `parabolicTopCylinder`. -/
@[simp] theorem mem_parabolicTopCylinder {Lam₀ : ℝ} {x_c : EuclideanSpace ℝ (Fin n)} {t_c r : ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} :
    z ∈ parabolicTopCylinder n Lam₀ x_c t_c r ↔
      z.1 ∈ closedBall x_c (r / 4) ∧
        z.2 ∈ Icc (t_c - 4 * parabolicTimeScale n Lam₀ * r ^ 2) t_c := by rfl

/-- Universal shrinkage ratio `θ_s = 1 / (40 √n)` such that
`parabolicCylinder (θ_s * r) ⊆ parabolicTopCylinder r`. -/
def parabolicShrinkFactor (n : ℕ) : ℝ :=
  1 / (40 * √(n : ℝ))

/-- Defining equation for `parabolicShrinkFactor`. -/
theorem parabolicShrinkFactor_eq (n : ℕ) :
    parabolicShrinkFactor n = 1 / (40 * √(n : ℝ)) := by rfl

/-- `parabolicShrinkFactor n` is positive whenever `0 < n`. -/
theorem parabolicShrinkFactor_pos (hn : 0 < n) : 0 < parabolicShrinkFactor n := by
  rw [parabolicShrinkFactor_eq]
  have : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn); positivity

/-- `parabolicShrinkFactor n` is strictly less than `1` whenever `0 < n`. -/
theorem parabolicShrinkFactor_lt_one (hn : 0 < n) : parabolicShrinkFactor n < 1 := by
  rw [parabolicShrinkFactor_eq]
  have h1 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hn)
  rw [div_lt_one (by linarith)]; linarith

private lemma norm_parabolicUnitCenter_le (hn : 0 < n) :
    ‖parabolicUnitCenter n‖ ≤ √(n : ℝ) := by
  have h0 : (0 : Fin n → ℝ) ∈ dyadicCube (0 : ℤ) (0 : Fin n → ℤ) := by
    rw [dyadicCube_eq_pi]; intro i _; simp
  have hc : (fun _ : Fin n ↦ (2⁻¹ : ℝ)) ∈ dyadicCube (0 : ℤ) (0 : Fin n → ℤ) := by
    simpa using centre_mem_dyadicCube (ι := Fin n) (0 : ℤ) (0 : Fin n → ℤ)
  have hdist := @dist_toLp_lt_of_mem_dyadicCube (Fin n) _ ⟨⟨0, hn⟩⟩ _ _ _ _ hc h0
  rw [zpow_zero, one_mul, Fintype.card_fin,
    show (WithLp.toLp 2 (0 : Fin n → ℝ) : EuclideanSpace ℝ (Fin n)) = 0 from rfl,
    dist_zero_right] at hdist
  exact hdist.le

private lemma parabolicRescale_unit_subset_cylinder (hn : 0 < n) (Lam₀ : ℝ)
    (x_c : EuclideanSpace ℝ (Fin n)) {t_c r : ℝ} (hr : 0 < r) :
    parabolicRescale (x_c - r • parabolicUnitCenter n)
      (t_c - 8 * parabolicTimeScale n Lam₀ * r ^ 2) r ''
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) (9 * √(n : ℝ)) ×ˢ
          Icc 0 (8 * parabolicTimeScale n Lam₀)) ⊆
      parabolicCylinder n Lam₀ x_c t_c r := by
  rintro _ ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
  rw [parabolicCylinder_eq, parabolicRescale_eq]
  refine ⟨?_, ⟨by nlinarith [hs.1, sq_nonneg r], by nlinarith [hs.2, sq_nonneg r]⟩⟩
  rw [mem_closedBall, dist_eq_norm]
  have hrew : (x_c - r • parabolicUnitCenter n + r • y) - x_c =
      r • (y - parabolicUnitCenter n) := by rw [smul_sub]; abel
  rw [hrew, norm_smul, Real.norm_of_nonneg hr.le]
  have hy' : ‖y‖ ≤ 9 * √(n : ℝ) := by simpa [mem_closedBall, dist_zero_right] using hy
  have hc' : ‖parabolicUnitCenter n‖ ≤ √(n : ℝ) := norm_parabolicUnitCenter_le hn
  nlinarith [norm_sub_le y (parabolicUnitCenter n)]

private lemma unit_cube_subset_closedBall (hn : 0 < n) :
    (WithLp.ofLp ⁻¹' dyadicCube (0 : ℤ) (0 : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n))) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin n)) (9 * √(n : ℝ)) := by
  intro y hy
  have h0 : (0 : Fin n → ℝ) ∈ dyadicCube (0 : ℤ) (0 : Fin n → ℤ) := by
    rw [dyadicCube_eq_pi]; intro i _; simp
  have hdist := @dist_toLp_lt_of_mem_dyadicCube (Fin n) _ ⟨⟨0, hn⟩⟩ _ _ _ _ hy h0
  rw [zpow_zero, one_mul, Fintype.card_fin,
    show (WithLp.toLp 2 (WithLp.ofLp y) : EuclideanSpace ℝ (Fin n)) = y from rfl,
    show (WithLp.toLp 2 (0 : Fin n → ℝ) : EuclideanSpace ℝ (Fin n)) = 0 from rfl,
    dist_zero_right] at hdist
  rw [mem_closedBall, dist_zero_right]; nlinarith [Real.sqrt_nonneg (n : ℝ)]

/-- `parabolicBottomCylinder` is contained in `parabolicCylinder` for `0 < n, Lam₀, r`. -/
theorem parabolicBottomCylinder_subset (hn : 0 < n) {Lam₀ : ℝ} (hLam : 0 < Lam₀)
    (x_c : EuclideanSpace ℝ (Fin n)) {t_c r : ℝ} (hr : 0 < r) :
    parabolicBottomCylinder n Lam₀ x_c t_c r ⊆ parabolicCylinder n Lam₀ x_c t_c r := by
  rw [parabolicBottomCylinder_eq]
  refine (image_mono ?_).trans (parabolicRescale_unit_subset_cylinder hn Lam₀ x_c hr)
  refine prod_mono (unit_cube_subset_closedBall hn) fun s hs ↦
    ⟨hs.1, by linarith [hs.2, parabolicTimeScale_pos hn hLam]⟩

/-- `parabolicTopCylinder` is contained in `parabolicCylinder` for `0 < n, Lam₀, r`. -/
theorem parabolicTopCylinder_subset (hn : 0 < n) {Lam₀ : ℝ} (hLam : 0 < Lam₀)
    (x_c : EuclideanSpace ℝ (Fin n)) {t_c r : ℝ} (hr : 0 < r) :
    parabolicTopCylinder n Lam₀ x_c t_c r ⊆ parabolicCylinder n Lam₀ x_c t_c r := by
  rw [parabolicTopCylinder_eq, parabolicCylinder_eq]
  have hsq : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hn)
  have hh := parabolicTimeScale_pos hn hLam
  exact prod_mono (closedBall_subset_closedBall (by nlinarith))
    fun t ht ↦ ⟨by nlinarith [ht.1, sq_nonneg r], ht.2⟩

/-- Shrinking `parabolicCylinder` by `parabolicShrinkFactor n` lands in `parabolicTopCylinder`. -/
theorem parabolicCylinder_shrink_subset_top (hn : 0 < n) {Lam₀ : ℝ} (hLam : 0 < Lam₀)
    (x_c : EuclideanSpace ℝ (Fin n)) {t_c r : ℝ} (hr : 0 < r) :
    parabolicCylinder n Lam₀ x_c t_c (parabolicShrinkFactor n * r) ⊆
      parabolicTopCylinder n Lam₀ x_c t_c r := by
  rw [parabolicCylinder_eq, parabolicTopCylinder_eq, parabolicShrinkFactor_eq]
  have hsn : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have h1 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hn)
  have hh := parabolicTimeScale_pos hn hLam
  have hrad : 10 * √(n : ℝ) * (1 / (40 * √(n : ℝ)) * r) = r / 4 := by
    field_simp [hsn.ne']; ring
  have htime : 8 * parabolicTimeScale n Lam₀ * (1 / (40 * √(n : ℝ)) * r) ^ 2 ≤
      4 * parabolicTimeScale n Lam₀ * r ^ 2 := by
    have hθ : 1 / (40 * √(n : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hθsq : (1 / (40 * √(n : ℝ))) ^ 2 ≤ 1 / 2 := by
      nlinarith [show (0 : ℝ) ≤ 1 / (40 * √(n : ℝ)) by positivity]
    have hrew : 8 * parabolicTimeScale n Lam₀ * (1 / (40 * √(n : ℝ)) * r) ^ 2 =
        (8 * parabolicTimeScale n Lam₀ * r ^ 2) * (1 / (40 * √(n : ℝ))) ^ 2 := by ring
    rw [hrew]; nlinarith [show 0 ≤ 8 * parabolicTimeScale n Lam₀ * r ^ 2 by positivity]
  exact prod_mono (closedBall_subset_closedBall (by rw [hrad]))
    fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩

private lemma measurePreserving_prod_toLp :
    MeasurePreserving (Prod.map (WithLp.toLp 2) id :
      (Fin n → ℝ) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ) volume volume := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  exact (PiLp.volume_preserving_toLp (Fin n)).prod (MeasurePreserving.id volume)

private def parabolicRescaleHomeomorph {x₀ : EuclideanSpace ℝ (Fin n)} {a r : ℝ} (hr : 0 < r) :
    (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₜ (EuclideanSpace ℝ (Fin n) × ℝ) where
  toFun := parabolicRescale x₀ a r
  invFun := fun z ↦ (r⁻¹ • (z.1 - x₀), (z.2 - a) / r ^ 2)
  left_inv := fun z ↦ by
    simp only [parabolicRescale_eq, add_sub_cancel_left]; ext
    · simp [inv_smul_smul₀ hr.ne']
    · field_simp [hr.ne']
  right_inv := fun z ↦ by
    simp only [parabolicRescale_eq]; ext
    · simp [smul_inv_smul₀ hr.ne']
    · field_simp [hr.ne']; ring
  continuous_toFun := by
    have heq : parabolicRescale x₀ a r = fun z ↦ (x₀ + r • z.1, a + r ^ 2 * z.2) := by
      ext z <;> simp [parabolicRescale_eq]
    rw [heq]; fun_prop
  continuous_invFun := by fun_prop

/-- `parabolicBottomCylinder` is measurable whenever `0 < r`. -/
theorem measurableSet_parabolicBottomCylinder (n : ℕ) (Lam₀ : ℝ)
    (x_c : EuclideanSpace ℝ (Fin n)) {t_c r : ℝ} (hr : 0 < r) :
    MeasurableSet (parabolicBottomCylinder n Lam₀ x_c t_c r) := by
  rw [parabolicBottomCylinder_eq]
  exact (parabolicRescaleHomeomorph hr).measurableEmbedding.measurableSet_image.2
    (((measurableSet_dyadicCube 0 0).preimage (PiLp.continuous_ofLp 2 _).measurable).prod
      measurableSet_Ico)

/-- The Lebesgue volume of `parabolicBottomCylinder` equals `r ^ (n + 2) * h₀`. -/
theorem volume_parabolicBottomCylinder (n : ℕ) (Lam₀ : ℝ)
    (x_c : EuclideanSpace ℝ (Fin n)) {t_c r : ℝ} (hr : 0 < r) :
    volume (parabolicBottomCylinder n Lam₀ x_c t_c r) =
      ENNReal.ofReal (r ^ (n + 2) * parabolicTimeScale n Lam₀) := by
  rw [parabolicBottomCylinder_eq]
  set s : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    (WithLp.ofLp ⁻¹' dyadicCube (0 : ℤ) (0 : Fin n → ℤ)) ×ˢ Ico 0 (parabolicTimeScale n Lam₀)
  have hs : MeasurableSet s :=
    ((measurableSet_dyadicCube 0 0).preimage (PiLp.continuous_ofLp 2 _).measurable).prod
      measurableSet_Ico
  have h1 := lintegral_image_parabolicRescale (x₀ := x_c - r • parabolicUnitCenter n)
    (a := t_c - 8 * parabolicTimeScale n Lam₀ * r ^ 2) hr hs (fun _ ↦ 1)
  simp only [setLIntegral_one] at h1
  have hvol_s : volume s = ENNReal.ofReal (parabolicTimeScale n Lam₀) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod,
      (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
        (measurableSet_dyadicCube 0 0).nullMeasurableSet,
      volume_dyadicCube, zpow_zero, one_pow, ENNReal.ofReal_one, one_mul,
      Real.volume_Ico, sub_zero]
  rw [h1, hvol_s, ← ENNReal.ofReal_mul (pow_nonneg hr.le (n + 2))]

/-- For `0 < p₀` and `C²` `u`, `u ^ p₀` is integrable on `parabolicBottomCylinder`. -/
theorem integrableOn_rpow_parabolicBottomCylinder (hn : 0 < n) {Lam₀ : ℝ} (hLam : 0 < Lam₀)
    {x_c : EuclideanSpace ℝ (Fin n)} {t_c r p₀ : ℝ} (hr : 0 < r) (hp₀ : 0 < p₀)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_c2 : ∀ z ∈ parabolicCylinder n Lam₀ x_c t_c r, ContDiffAt ℝ 2 (uncurry u) z) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ (u z.1 z.2) ^ p₀)
      (parabolicBottomCylinder n Lam₀ x_c t_c r) := by
  have hcont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ (u z.1 z.2) ^ p₀)
      (parabolicCylinder n Lam₀ x_c t_c r) :=
    (Real.continuous_rpow_const hp₀.le).comp_continuousOn
      fun z hz ↦ (hu_c2 z hz).continuousAt.continuousWithinAt
  have hcomp : IsCompact (parabolicCylinder n Lam₀ x_c t_c r) := by
    rw [parabolicCylinder_eq]; exact (isCompact_closedBall _ _).prod isCompact_Icc
  exact (hcont.integrableOn_compact hcomp).mono_set (parabolicBottomCylinder_subset hn hLam x_c hr)

/-! ### Private bundle for unit-scale parabolic supersolutions -/

private structure UnitParabolicSupersol (n : ℕ) (lam₀ Lam₀ F₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) : Prop where
  F₀_nn : 0 ≤ F₀
  c2 : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (9 * √(n : ℝ)) ×ˢ
    Icc 0 (8 * parabolicTimeScale n Lam₀), ContDiffAt ℝ 2 (uncurry u) z
  nn : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (9 * √(n : ℝ)) ×ˢ
    Icc 0 (8 * parabolicTimeScale n Lam₀), 0 ≤ u z.1 z.2
  symm : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (9 * √(n : ℝ)) ×ˢ
    Icc 0 (8 * parabolicTimeScale n Lam₀), (a z.1 z.2).IsSymm
  low : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (9 * √(n : ℝ)) ×ˢ
    Icc 0 (8 * parabolicTimeScale n Lam₀), ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam₀ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a z.1 z.2 i j * ξ i * ξ j
  hi : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (9 * √(n : ℝ)) ×ˢ
    Icc 0 (8 * parabolicTimeScale n Lam₀), ∀ ξ : EuclideanSpace ℝ (Fin n),
      ∑ i, ∑ j, a z.1 z.2 i j * ξ i * ξ j ≤ Lam₀ * ‖ξ‖ ^ 2
  drift : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (9 * √(n : ℝ)) ×ˢ
    Icc 0 (8 * parabolicTimeScale n Lam₀),
    ‖b z.1 z.2‖ ≤ parabolicMaxDrift lam₀ / (8 * √(n : ℝ))
  pde : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (9 * √(n : ℝ)) ×ˢ
    Icc 0 (8 * parabolicTimeScale n Lam₀),
    -F₀ ≤ deriv (u z.1) z.2 -
      (∑ i, ∑ j, a z.1 z.2 i j * hessianMatrix (fun y ↦ u y z.2) z.1 i j) -
      ⟪b z.1 z.2, gradient (fun y ↦ u y z.2) z.1⟫

private lemma measurableSet_superlevel_inter {lam₀ Lam₀ F₀ c : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : UnitParabolicSupersol n lam₀ Lam₀ F₀ u a b) {Q : Set ((Fin n → ℝ) × ℝ)}
    (hQ_meas : MeasurableSet Q)
    (hQ_sub : ∀ z ∈ Q, (WithLp.toLp 2 z.1, z.2) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin n)) (9 * √(n : ℝ)) ×ˢ
        Icc 0 (8 * parabolicTimeScale n Lam₀)) :
    MeasurableSet ({z : (Fin n → ℝ) × ℝ | c ≤ u (WithLp.toLp 2 z.1) z.2} ∩ Q) := by
  set S_dom : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    closedBall (0 : EuclideanSpace ℝ (Fin n)) (9 * √(n : ℝ)) ×ˢ
      Icc 0 (8 * parabolicTimeScale n Lam₀)
  have hcont : ContinuousOn (uncurry u) S_dom :=
    fun z hz ↦ (hu.c2 z hz).continuousAt.continuousWithinAt
  have hf_cont : Continuous (Prod.map (WithLp.toLp 2) id :
      (Fin n → ℝ) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ) :=
    (PiLp.continuous_toLp 2 _).prodMap continuous_id
  have hcl : IsClosed ((Prod.map (WithLp.toLp 2) id ⁻¹' S_dom) ∩
      ((uncurry u) ∘ Prod.map (WithLp.toLp 2) id) ⁻¹' Ici c) :=
    ContinuousOn.preimage_isClosed_of_isClosed
      (hcont.comp hf_cont.continuousOn (mapsTo_preimage _ _))
      ((isClosed_closedBall.prod isClosed_Icc).preimage hf_cont) isClosed_Ici
  have heq : {z : (Fin n → ℝ) × ℝ | c ≤ u (WithLp.toLp 2 z.1) z.2} ∩ Q =
      ((Prod.map (WithLp.toLp 2) id ⁻¹' S_dom) ∩
        ((uncurry u) ∘ Prod.map (WithLp.toLp 2) id) ⁻¹' Ici c) ∩ Q := by
    ext z; exact ⟨fun h ↦ ⟨⟨hQ_sub z h.2, h.1⟩, h.2⟩, fun h ↦ ⟨h.1.2, h.2⟩⟩
  rw [heq]; exact hcl.measurableSet.inter hQ_meas

private lemma unitSupersol_const_mul {lam₀ Lam₀ F₀ c : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : UnitParabolicSupersol n lam₀ Lam₀ F₀ u a b) (hc : 0 ≤ c) :
    UnitParabolicSupersol n lam₀ Lam₀ (c * F₀) (fun x t ↦ c * u x t) a b := by
  refine ⟨mul_nonneg hc hu.F₀_nn, fun z hz ↦ contDiffAt_const.mul (hu.c2 z hz),
    fun z hz ↦ mul_nonneg hc (hu.nn z hz), hu.symm, hu.low, hu.hi, hu.drift, fun z hz ↦ ?_⟩
  have huc := hu.c2 z hz
  have hd_t : DifferentiableAt ℝ (u z.1) z.2 := by
    have h := (huc.differentiableAt (by decide)).comp z.2
      ((differentiableAt_const (𝕜 := ℝ) z.1).prodMk (differentiableAt_id (𝕜 := ℝ)))
    exact h
  have hd_x : DifferentiableAt ℝ (fun y ↦ u y z.2) z.1 := by
    have h := (huc.differentiableAt (by decide)).comp z.1
      ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const (𝕜 := ℝ) z.2))
    exact h
  have hdt : deriv (fun τ ↦ c * u z.1 τ) z.2 = c * deriv (u z.1) z.2 := deriv_const_mul c hd_t
  have hgr : gradient (fun y ↦ c * u y z.2) z.1 = c • gradient (fun y ↦ u y z.2) z.1 := by
    rw [gradient, gradient, show (fun y ↦ c * u y z.2) = c • (fun y ↦ u y z.2) from rfl,
      fderiv_const_smul hd_x, map_smul]
  have hhe : ∀ i j, hessianMatrix (fun y ↦ c * u y z.2) z.1 i j =
      c * hessianMatrix (fun y ↦ u y z.2) z.1 i j := fun i j ↦ by
    rw [show (fun y ↦ c * u y z.2) = c • (fun y ↦ u y z.2) from rfl, hessianMatrix_smul]; rfl
  rw [hdt, hgr, inner_smul_right]; simp_rw [hhe]
  have hsum : ∑ i, ∑ j, a z.1 z.2 i j * (c * hessianMatrix (fun y ↦ u y z.2) z.1 i j) =
      c * ∑ i, ∑ j, a z.1 z.2 i j * hessianMatrix (fun y ↦ u y z.2) z.1 i j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]; linarith [mul_le_mul_of_nonneg_left (hu.pde z hz) hc]

private lemma parabolicRescale_pde_step {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {a : Matrix (Fin n) (Fin n) ℝ} {b x₀ y : EuclideanSpace ℝ (Fin n)} {a₀ r s F₀ : ℝ}
    (hu : ContDiffAt ℝ 2 (uncurry u) (x₀ + r • y, a₀ + r ^ 2 * s))
    (hpde : -F₀ ≤ deriv (u (x₀ + r • y)) (a₀ + r ^ 2 * s) -
      (∑ i, ∑ j, a i j * hessianMatrix (fun x ↦ u x (a₀ + r ^ 2 * s)) (x₀ + r • y) i j) -
      ⟪b, gradient (fun x ↦ u x (a₀ + r ^ 2 * s)) (x₀ + r • y)⟫) :
    -(r ^ 2 * F₀) ≤ deriv (fun τ ↦ u (x₀ + r • y) (a₀ + r ^ 2 * τ)) s -
      (∑ i, ∑ j, a i j * hessianMatrix (fun w ↦ u (x₀ + r • w) (a₀ + r ^ 2 * s)) y i j) -
      ⟪r • b, gradient (fun w ↦ u (x₀ + r • w) (a₀ + r ^ 2 * s)) y⟫ := by
  rw [deriv_comp_parabolicRescale hu, gradient_comp_parabolicRescale hu]
  simp_rw [hessianMatrix_comp_parabolicRescale hu]
  have hsum : ∑ i, ∑ j, a i j *
      (r ^ 2 * hessianMatrix (fun x ↦ u x (a₀ + r ^ 2 * s)) (x₀ + r • y) i j) =
      r ^ 2 * ∑ i, ∑ j, a i j *
        hessianMatrix (fun x ↦ u x (a₀ + r ^ 2 * s)) (x₀ + r • y) i j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hinner : ⟪r • b, r • gradient (fun x ↦ u x (a₀ + r ^ 2 * s)) (x₀ + r • y)⟫ =
      r ^ 2 * ⟪b, gradient (fun x ↦ u x (a₀ + r ^ 2 * s)) (x₀ + r • y)⟫ := by
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  rw [hsum, hinner]; linarith [mul_le_mul_of_nonneg_left hpde (sq_nonneg r)]

/-! ### Box-level parabolic measure estimate -/

private lemma parabolic_box_pushforward_contra {lam₀ Lam₀ M c_vol s₀ R_k a_k t_star t_star' : ℝ}
    {k j : ℤ} {m : Fin n → ℤ} {c_Q : EuclideanSpace ℝ (Fin n)}
    {u u_t : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hn : 0 < n) (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hc_vol : 0 < c_vol) (hs₀_pos : 0 < s₀)
    (hj_nn : 0 ≤ j) (ht_le_top : t_star ≤ 8 * parabolicTimeScale n Lam₀)
    (hcQ : c_Q = WithLp.toLp 2 (fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k))
    (hRk : R_k = 8 * (2 : ℝ) ^ k * √(n : ℝ))
    (ha_k : a_k = (j : ℝ) * parabolicStep (parabolicTimeScale n Lam₀) k)
    (hu_t : ∀ y s, u_t y s = s₀⁻¹ * u (c_Q + R_k • y) (a_k + R_k ^ 2 * s))
    (hdom_sp : closedBall c_Q R_k ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) (9 * √(n : ℝ)))
    (hu_c2 : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (9 * √(n : ℝ)) ×ˢ
      Icc 0 (8 * parabolicTimeScale n Lam₀), ContDiffAt ℝ 2 (uncurry u) z)
    (ht_lo : ((j : ℝ) + 1) * parabolicStep (parabolicTimeScale n Lam₀) k ≤ t_star)
    (ht_star' : parabolicBarrierHeight n Lam₀ / 8 ≤ t_star')
    (hut_c2 : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc 0 t_star',
      ContDiffAt ℝ 2 (uncurry u_t) z)
    (hmeas_unit : ENNReal.ofReal c_vol ≤
      volume ((ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (16 * √(n : ℝ))) ×ˢ
        Ioo 0 (parabolicBarrierHeight n Lam₀ / 8)) ∩ {z | u_t z.1 z.2 < M}))
    (hdense :
      let μ := min (((8 * √(n : ℝ)) ^ (n + 2) * c_vol / parabolicTimeScale n Lam₀) / 2) (1 / 2)
      ENNReal.ofReal (1 - μ) * volume (parabolicBox (parabolicTimeScale n Lam₀) (k, m, j)) <
        volume ({z : (Fin n → ℝ) × ℝ | M * s₀ ≤ u (WithLp.toLp 2 z.1) z.2} ∩
          parabolicBox (parabolicTimeScale n Lam₀) (k, m, j))) :
    False := by
  have hLam_pos : 0 < Lam₀ := hlam.trans_le hLam
  set h₀ := parabolicTimeScale n Lam₀; set T_bar := parabolicBarrierHeight n Lam₀
  have hh₀_pos : 0 < h₀ := parabolicTimeScale_pos hn hLam_pos
  have hsn_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  set μ₀ := (8 * √(n : ℝ)) ^ (n + 2) * c_vol / h₀; have hμ₀_pos : 0 < μ₀ := by positivity
  set μ := min (μ₀ / 2) (1 / 2)
  have hμ_pos : 0 < μ := lt_min (by positivity) (by norm_num)
  have hμ_le_half : μ ≤ 1 / 2 := min_le_right _ _
  have hμ_le_μ₀ : μ ≤ μ₀ := (min_le_left _ _).trans (by linarith)
  set h_k : ℝ := parabolicStep h₀ k
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hRk_pos : 0 < R_k := by rw [hRk]; positivity
  have hhk_pos : 0 < h_k := parabolicStep_pos hh₀_pos k
  have hRk_sq_T8 : R_k ^ 2 * (T_bar / 8) = h_k := by
    rw [hRk]; simp only [h_k, parabolicStep_eq, h₀, parabolicTimeScale_eq]
    have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    calc (8 * (2 : ℝ) ^ k * √(n : ℝ)) ^ 2 * (T_bar / 8)
        = 8 * ((2 : ℝ) ^ k) ^ 2 * √(n : ℝ) ^ 2 * T_bar := by ring
      _ = 8 * (n : ℝ) * T_bar * ((2 : ℝ) ^ k) ^ 2 := by rw [hsq]; ring
  set E_u : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (16 * √(n : ℝ))) ×ˢ Ioo 0 (T_bar / 8)) ∩
      {z | u_t z.1 z.2 < M}
  have hEu_open : IsOpen E_u := by
    have hEq : E_u = (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (16 * √(n : ℝ))) ×ˢ
        Ioo 0 (T_bar / 8)) ∩ (uncurry u_t) ⁻¹' Iio M := rfl
    rw [hEq]
    refine ContinuousOn.isOpen_inter_preimage (fun z hz ↦ ?_) (isOpen_ball.prod isOpen_Ioo)
      isOpen_Iio
    have hsub : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc 0 t_star' := by
      refine ⟨?_, hz.2.1.le, hz.2.2.le.trans ht_star'⟩
      rw [mem_closedBall, dist_zero_right]
      have h1 : ‖z.1‖ < 1 / (16 * √(n : ℝ)) := by simpa [mem_ball, dist_zero_right] using hz.1
      have hsn1 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hn)
      have hlt : 1 / (16 * √(n : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    exact (hut_c2 z hsub).continuousAt.continuousWithinAt
  have himg_vol : ENNReal.ofReal (R_k ^ (n + 2) * c_vol) ≤
      volume (parabolicRescale c_Q a_k R_k '' E_u) := by
    have hlin := lintegral_image_parabolicRescale (x₀ := c_Q) (a := a_k) hRk_pos
      hEu_open.measurableSet (fun _ ↦ 1)
    simp only [setLIntegral_one] at hlin
    rw [hlin, ENNReal.ofReal_mul (pow_nonneg hRk_pos.le (n + 2))]
    exact mul_le_mul_right hmeas_unit _
  set Y_euc : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    (ball c_Q ((2 : ℝ) ^ k / 2) ×ˢ Ioo a_k (((j : ℝ) + 1) * h_k)) ∩ {z | u z.1 z.2 < M * s₀}
  have hY_open : IsOpen Y_euc := by
    have hEq : Y_euc = (ball c_Q ((2 : ℝ) ^ k / 2) ×ˢ Ioo a_k (((j : ℝ) + 1) * h_k)) ∩
        (uncurry u) ⁻¹' Iio (M * s₀) := rfl
    rw [hEq]
    refine ContinuousOn.isOpen_inter_preimage (fun z hz ↦ ?_) (isOpen_ball.prod isOpen_Ioo)
      isOpen_Iio
    have hsub : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (9 * √(n : ℝ)) ×ˢ Icc 0 (8 * h₀) :=
      ⟨hdom_sp (by
          have h1 := Metric.mem_ball.1 hz.1
          have hsn1 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hn)
          rw [mem_closedBall, hRk]; nlinarith),
        by have ha_nn : 0 ≤ a_k := by rw [ha_k]; exact mul_nonneg (Int.cast_nonneg hj_nn) hhk_pos.le
           linarith [hz.2.1],
        hz.2.2.le.trans (ht_lo.trans ht_le_top)⟩
    exact (hu_c2 z hsub).continuousAt.continuousWithinAt
  have himg_sub : parabolicRescale c_Q a_k R_k '' E_u ⊆ Y_euc := by
    rintro _ ⟨⟨y, s⟩, ⟨⟨hy, hs⟩, hlt⟩, rfl⟩
    rw [parabolicRescale_eq]
    refine ⟨⟨?_, by nlinarith [hs.1, pow_pos hRk_pos 2], ?_⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hRk_pos.le]
      have hy' : ‖y‖ < 1 / (16 * √(n : ℝ)) := by simpa [mem_ball, dist_zero_right] using hy
      have hprod : R_k * (1 / (16 * √(n : ℝ))) = (2 : ℝ) ^ k / 2 := by
        rw [hRk]; field_simp [hsn_pos.ne']; ring
      nlinarith
    · have hlt2 := mul_lt_mul_of_pos_left hs.2 (pow_pos hRk_pos 2)
      rw [hRk_sq_T8] at hlt2; rw [ha_k]; linarith
    · change u (c_Q + R_k • y) (a_k + R_k ^ 2 * s) < M * s₀
      have hlt' : s₀⁻¹ * u (c_Q + R_k • y) (a_k + R_k ^ 2 * s) < M := by
        rw [← hu_t y s]; exact hlt
      rw [inv_mul_lt_iff₀ hs₀_pos] at hlt'; linarith
  set Y_box : Set ((Fin n → ℝ) × ℝ) := (Prod.map (WithLp.toLp 2) id) ⁻¹' Y_euc
  have hY_box_meas : MeasurableSet Y_box :=
    hY_open.measurableSet.preimage ((PiLp.continuous_toLp 2 _).measurable.prodMap measurable_id)
  have hY_box_vol : ENNReal.ofReal μ * volume (parabolicBox h₀ (k, m, j)) ≤ volume Y_box := by
    rw [measurePreserving_prod_toLp.measure_preimage hY_open.measurableSet.nullMeasurableSet]
    have hcoeff : ENNReal.ofReal μ * volume (parabolicBox h₀ (k, m, j)) ≤
        ENNReal.ofReal (R_k ^ (n + 2) * c_vol) := by
      rw [volume_parabolicBox, ← ENNReal.ofReal_mul hμ_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hRk_pow : R_k ^ (n + 2) * c_vol = μ₀ * (h₀ * ((2 : ℝ) ^ k) ^ (n + 2)) := by
        rw [hRk]; simp only [μ₀]
        have hrew : (8 * (2 : ℝ) ^ k * √(n : ℝ)) ^ (n + 2) =
            (8 * √(n : ℝ)) ^ (n + 2) * ((2 : ℝ) ^ k) ^ (n + 2) := by
          rw [← mul_pow]; congr 1; ring
        rw [hrew]; field_simp [hh₀_pos.ne']
      rw [hRk_pow]; exact mul_le_mul_of_nonneg_right hμ_le_μ₀ (by positivity)
    exact hcoeff.trans (himg_vol.trans (measure_mono himg_sub))
  have hY_box_sub : Y_box ⊆ parabolicBox h₀ (k, m, j) := by
    rintro ⟨x, t⟩ ⟨⟨hx, ht⟩, _⟩
    rw [mem_parabolicBox, mem_parabolicTimeInterval]
    have hx' : x ∈ WithLp.toLp 2 ⁻¹'
        ball (WithLp.toLp 2 (fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k)) ((2 : ℝ) ^ k / 2) := by
      rwa [← hcQ]
    exact ⟨toLp_preimage_ball_subset_dyadicCube k m hx', by rw [← ha_k]; exact ht.1.le, ht.2⟩
  set X_box : Set ((Fin n → ℝ) × ℝ) :=
    {z : (Fin n → ℝ) × ℝ | M * s₀ ≤ u (WithLp.toLp 2 z.1) z.2} ∩ parabolicBox h₀ (k, m, j)
  have hdisj : Disjoint X_box Y_box := disjoint_left.2 fun z hzX hzY ↦ by
    have h1 : M * s₀ ≤ u (WithLp.toLp 2 z.1) z.2 := hzX.1
    have h2 : u (WithLp.toLp 2 z.1) z.2 < M * s₀ := hzY.2; linarith
  have hsum : volume X_box + ENNReal.ofReal μ * volume (parabolicBox h₀ (k, m, j)) ≤
      volume (parabolicBox h₀ (k, m, j)) := calc
    volume X_box + ENNReal.ofReal μ * volume (parabolicBox h₀ (k, m, j))
      ≤ volume X_box + volume Y_box := by gcongr
    _ = volume (X_box ∪ Y_box) := (measure_union hdisj hY_box_meas).symm
    _ ≤ volume (parabolicBox h₀ (k, m, j)) :=
        measure_mono (union_subset inter_subset_right hY_box_sub)
  have hsplit : ENNReal.ofReal (1 - μ) * volume (parabolicBox h₀ (k, m, j)) +
      ENNReal.ofReal μ * volume (parabolicBox h₀ (k, m, j)) =
      volume (parabolicBox h₀ (k, m, j)) := by
    rw [← add_mul, ← ENNReal.ofReal_add (by linarith) hμ_pos.le, sub_add_cancel,
      ENNReal.ofReal_one, one_mul]
  have hsum' : volume X_box + ENNReal.ofReal μ * volume (parabolicBox h₀ (k, m, j)) ≤
      ENNReal.ofReal (1 - μ) * volume (parabolicBox h₀ (k, m, j)) +
        ENNReal.ofReal μ * volume (parabolicBox h₀ (k, m, j)) :=
    hsum.trans_eq hsplit.symm
  have hfin : ENNReal.ofReal μ * volume (parabolicBox h₀ (k, m, j)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_parabolicBox_ne_top h₀ (k, m, j))
  exact (hdense.trans_le ((ENNReal.add_le_add_iff_right hfin).1 hsum')).false

/-- Contrapositive box-level measure estimate: if a parabolic dyadic box `q = (k, m, j)` with
`k ≤ 0` has `{u ≥ M * s₀}` covering more than a `1 - μ` fraction of its volume, then `u > s₀`
everywhere in the forward target zone `dist x c_Q < 2 · 2^k √n`, `(j + 1) h_k ≤ t ≤ (j + 8) h_k`. -/
private lemma parabolic_box_measure_lower {lam₀ Lam₀ M c_vol ε_F : ℝ}
    (hn : 0 < n) (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hc_vol : 0 < c_vol)
    (hunit : ∀ ⦃u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ⦄
      ⦃a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ⦄
      ⦃b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)⦄
      ⦃F₀ : ℝ⦄ ⦃y_star : EuclideanSpace ℝ (Fin n)⦄ ⦃t_star : ℝ⦄,
      0 ≤ F₀ → F₀ ≤ ε_F →
      (∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc 0 t_star,
        ContDiffAt ℝ 2 (uncurry u) z) →
      (∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc 0 t_star, 0 ≤ u z.1 z.2) →
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Ioc 0 t_star, (a z.1 z.2).IsSymm) →
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Ioc 0 t_star,
        ∀ ξ : EuclideanSpace ℝ (Fin n),
          lam₀ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a z.1 z.2 i j * ξ i * ξ j) →
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Ioc 0 t_star,
        ∀ ξ : EuclideanSpace ℝ (Fin n),
          ∑ i, ∑ j, a z.1 z.2 i j * ξ i * ξ j ≤ Lam₀ * ‖ξ‖ ^ 2) →
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Ioc 0 t_star,
        ‖b z.1 z.2‖ ≤ parabolicMaxDrift lam₀) →
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Ioc 0 t_star,
        -F₀ ≤ deriv (u z.1) z.2 -
          (∑ i, ∑ j, a z.1 z.2 i j * hessianMatrix (fun y ↦ u y z.2) z.1 i j) -
          ⟪b z.1 z.2, gradient (fun y ↦ u y z.2) z.1⟫) →
      y_star ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) →
      t_star ∈ Icc (parabolicBarrierHeight n Lam₀ / 8) (parabolicBarrierHeight n Lam₀) →
      u y_star t_star ≤ 1 →
      ENNReal.ofReal c_vol ≤
        volume ((ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (16 * √(n : ℝ))) ×ˢ
          Ioo 0 (parabolicBarrierHeight n Lam₀ / 8)) ∩ {z | u z.1 z.2 < M}))
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {F₀ s₀ : ℝ} {q : ℤ × (Fin n → ℤ) × ℤ}
    {x_star : EuclideanSpace ℝ (Fin n)} {t_star : ℝ}
    (hu : UnitParabolicSupersol n lam₀ Lam₀ F₀ u a b)
    (hs₀ : 1 ≤ s₀) (hF₀_le : 64 * (n : ℝ) * F₀ ≤ ε_F) (hk_le : q.1 ≤ 0)
    (hdom_sp : closedBall (WithLp.toLp 2 (fun i ↦ ((q.2.1 i : ℝ) + 2⁻¹) * 2 ^ q.1) :
      EuclideanSpace ℝ (Fin n)) (8 * (2 : ℝ) ^ q.1 * √(n : ℝ)) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin n)) (9 * √(n : ℝ)))
    (hj_nn : 0 ≤ q.2.2) (ht_le_top : t_star ≤ 8 * parabolicTimeScale n Lam₀)
    (hx_star : dist x_star (WithLp.toLp 2 (fun i ↦ ((q.2.1 i : ℝ) + 2⁻¹) * 2 ^ q.1) :
      EuclideanSpace ℝ (Fin n)) < 2 * (2 : ℝ) ^ q.1 * √(n : ℝ))
    (ht_lo : ((q.2.2 : ℝ) + 1) * parabolicStep (parabolicTimeScale n Lam₀) q.1 ≤ t_star)
    (ht_hi : t_star ≤ ((q.2.2 : ℝ) + 8) * parabolicStep (parabolicTimeScale n Lam₀) q.1)
    (hdense :
      let μ := min (((8 * √(n : ℝ)) ^ (n + 2) * c_vol / parabolicTimeScale n Lam₀) / 2) (1 / 2)
      ENNReal.ofReal (1 - μ) * volume (parabolicBox (parabolicTimeScale n Lam₀) q) <
        volume ({z : (Fin n → ℝ) × ℝ | M * s₀ ≤ u (WithLp.toLp 2 z.1) z.2} ∩
          parabolicBox (parabolicTimeScale n Lam₀) q)) :
    s₀ < u x_star t_star := by
  have hLam_pos : 0 < Lam₀ := hlam.trans_le hLam
  set h₀ := parabolicTimeScale n Lam₀; set T_bar := parabolicBarrierHeight n Lam₀
  have hh₀_pos : 0 < h₀ := parabolicTimeScale_pos hn hLam_pos
  have hsn_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  by_contra hle; push Not at hle
  rcases q with ⟨k, m, j⟩
  dsimp only at hk_le hdom_sp hj_nn hx_star ht_lo ht_hi hdense
  set c_Q : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k)
  set R_k : ℝ := 8 * (2 : ℝ) ^ k * √(n : ℝ); set h_k : ℝ := parabolicStep h₀ k
  set a_k : ℝ := (j : ℝ) * h_k
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have h2k_le1 : (2 : ℝ) ^ k ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two hk_le
  have hRk_pos : 0 < R_k := by positivity
  have hhk_pos : 0 < h_k := parabolicStep_pos hh₀_pos k
  have hs₀_pos : 0 < s₀ := one_pos.trans_le hs₀
  have hRk_sq_T : R_k ^ 2 * T_bar = 8 * h_k := by
    simp only [R_k, h_k, parabolicStep_eq, h₀, parabolicTimeScale_eq]
    have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    calc (8 * (2 : ℝ) ^ k * √(n : ℝ)) ^ 2 * T_bar
        = 64 * ((2 : ℝ) ^ k) ^ 2 * √(n : ℝ) ^ 2 * T_bar := by ring
      _ = 8 * (8 * (n : ℝ) * T_bar * ((2 : ℝ) ^ k) ^ 2) := by rw [hsq]; ring
  have hRk_sq_T8 : R_k ^ 2 * (T_bar / 8) = h_k := by linarith
  set y_star : EuclideanSpace ℝ (Fin n) := R_k⁻¹ • (x_star - c_Q)
  set t_star' : ℝ := (t_star - a_k) / R_k ^ 2
  have hy_star : y_star ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) := by
    rw [mem_ball, dist_zero_right]
    simp only [y_star, norm_smul, Real.norm_of_nonneg (inv_pos.2 hRk_pos).le]
    rw [inv_mul_lt_iff₀ hRk_pos, ← dist_eq_norm]
    have hrew : R_k * (1 / 4) = 2 * (2 : ℝ) ^ k * √(n : ℝ) := by simp only [R_k]; ring
    rwa [hrew]
  have ht_star' : t_star' ∈ Icc (T_bar / 8) T_bar := by
    constructor
    · dsimp only [t_star']
      rw [le_div_iff₀ (pow_pos hRk_pos 2), mul_comm, hRk_sq_T8]; simp only [a_k]; linarith
    · dsimp only [t_star']
      rw [div_le_iff₀ (pow_pos hRk_pos 2), mul_comm, hRk_sq_T]; simp only [a_k]; linarith
  have hΨ_maps : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc 0 t_star',
      (c_Q + R_k • z.1, a_k + R_k ^ 2 * z.2) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin n)) (9 * √(n : ℝ)) ×ˢ Icc 0 (8 * h₀) := by
    rintro ⟨y, s⟩ ⟨hy, hs⟩
    refine ⟨hdom_sp ?_, ?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hRk_pos.le]
      have hy1 : ‖y‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hy
      exact mul_le_of_le_one_right hRk_pos.le hy1
    · exact add_nonneg (mul_nonneg (Int.cast_nonneg hj_nn) hhk_pos.le)
        (mul_nonneg (sq_nonneg R_k) hs.1)
    · have ht_eq : a_k + R_k ^ 2 * t_star' = t_star := by
        simp only [t_star']; field_simp [hRk_pos.ne']; ring
      linarith [mul_le_mul_of_nonneg_left hs.2 (sq_nonneg R_k)]
  have hus := unitSupersol_const_mul hu (inv_pos.2 hs₀_pos).le
  have hFt_nn : 0 ≤ R_k ^ 2 * (s₀⁻¹ * F₀) := mul_nonneg (sq_nonneg R_k) hus.F₀_nn
  have hFt_le : R_k ^ 2 * (s₀⁻¹ * F₀) ≤ ε_F := by
    have hRk_sq_le : R_k ^ 2 ≤ 64 * (n : ℝ) := by
      have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have h2sq : ((2 : ℝ) ^ k) ^ 2 ≤ 1 := by
        rw [sq]; exact (mul_le_mul_of_nonneg_left h2k_le1 h2k_pos.le).trans (by linarith)
      calc R_k ^ 2 = 64 * ((2 : ℝ) ^ k) ^ 2 * √(n : ℝ) ^ 2 := by simp only [R_k]; ring
        _ = 64 * ((2 : ℝ) ^ k) ^ 2 * (n : ℝ) := by rw [hsq]
        _ ≤ 64 * 1 * (n : ℝ) := by gcongr
        _ = 64 * (n : ℝ) := by ring
    have h1 : R_k ^ 2 * (s₀⁻¹ * F₀) ≤ (64 * (n : ℝ)) * (1 * F₀) :=
      mul_le_mul hRk_sq_le (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hs₀) hu.F₀_nn)
        hus.F₀_nn (by positivity)
    linarith
  have hball_sub : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Ioc 0 t_star',
      (c_Q + R_k • z.1, a_k + R_k ^ 2 * z.2) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin n)) (9 * √(n : ℝ)) ×ˢ Icc 0 (8 * h₀) :=
    fun z hz ↦ hΨ_maps z ⟨ball_subset_closedBall hz.1, Ioc_subset_Icc_self hz.2⟩
  let u_t : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun y s ↦ s₀⁻¹ * u (c_Q + R_k • y) (a_k + R_k ^ 2 * s)
  have hut_c2 : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc 0 t_star',
      ContDiffAt ℝ 2 (uncurry u_t) z := fun z hz ↦ by
    dsimp only [u_t]
    exact contDiffAt_comp_parabolicRescale (u := fun x t ↦ s₀⁻¹ * u x t) (x₀ := c_Q) (a := a_k)
      (r := R_k) (z := z) (by
        simpa only [parabolicRescale_eq] using
          hus.c2 (c_Q + R_k • z.1, a_k + R_k ^ 2 * z.2) (hΨ_maps z hz))
  have hut_nn : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc 0 t_star',
      0 ≤ u_t z.1 z.2 := fun z hz ↦ hus.nn (c_Q + R_k • z.1, a_k + R_k ^ 2 * z.2) (hΨ_maps z hz)
  have hbt_bd : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Ioc 0 t_star',
      ‖R_k • b (c_Q + R_k • z.1) (a_k + R_k ^ 2 * z.2)‖ ≤ parabolicMaxDrift lam₀ := fun z hz ↦ by
    rw [norm_smul, Real.norm_of_nonneg hRk_pos.le]
    have hRk_le : R_k ≤ 8 * √(n : ℝ) := by
      have h1 : 8 * (2 : ℝ) ^ k ≤ 8 * 1 := by linarith
      simpa only [R_k, mul_one] using mul_le_mul_of_nonneg_right h1 hsn_pos.le
    have hbd := hu.drift (c_Q + R_k • z.1, a_k + R_k ^ 2 * z.2) (hball_sub z hz)
    exact (mul_le_mul hRk_le hbd (norm_nonneg _) (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have hut_pde : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Ioc 0 t_star',
      -(R_k ^ 2 * (s₀⁻¹ * F₀)) ≤ deriv (u_t z.1) z.2 -
        (∑ i, ∑ j, a (c_Q + R_k • z.1) (a_k + R_k ^ 2 * z.2) i j *
          hessianMatrix (fun y ↦ u_t y z.2) z.1 i j) -
        ⟪R_k • b (c_Q + R_k • z.1) (a_k + R_k ^ 2 * z.2),
          gradient (fun y ↦ u_t y z.2) z.1⟫ := fun z hz ↦ by
    dsimp only [u_t]
    exact parabolicRescale_pde_step (u := fun x t ↦ s₀⁻¹ * u x t)
      (a := a (c_Q + R_k • z.1) (a_k + R_k ^ 2 * z.2))
      (b := b (c_Q + R_k • z.1) (a_k + R_k ^ 2 * z.2)) (x₀ := c_Q) (y := z.1) (a₀ := a_k)
      (r := R_k) (s := z.2) (F₀ := s₀⁻¹ * F₀)
      (hus.c2 (c_Q + R_k • z.1, a_k + R_k ^ 2 * z.2) (hball_sub z hz))
      (hus.pde (c_Q + R_k • z.1, a_k + R_k ^ 2 * z.2) (hball_sub z hz))
  have hut_star : u_t y_star t_star' ≤ 1 := by
    have h1 : c_Q + R_k • y_star = x_star := by
      simp only [y_star, smul_inv_smul₀ hRk_pos.ne', add_sub_cancel]
    have h2 : a_k + R_k ^ 2 * t_star' = t_star := by
      simp only [t_star']; field_simp [hRk_pos.ne']; ring
    change s₀⁻¹ * u (c_Q + R_k • y_star) (a_k + R_k ^ 2 * t_star') ≤ 1
    rw [h1, h2, inv_mul_le_iff₀ hs₀_pos, mul_one]; exact hle
  have hmeas_unit := hunit (u := u_t) (a := fun y s ↦ a (c_Q + R_k • y) (a_k + R_k ^ 2 * s))
    (b := fun y s ↦ R_k • b (c_Q + R_k • y) (a_k + R_k ^ 2 * s)) (F₀ := R_k ^ 2 * (s₀⁻¹ * F₀))
    (y_star := y_star) (t_star := t_star') hFt_nn hFt_le hut_c2 hut_nn
    (fun z hz ↦ hu.symm (c_Q + R_k • z.1, a_k + R_k ^ 2 * z.2) (hball_sub z hz))
    (fun z hz ξ ↦ hu.low (c_Q + R_k • z.1, a_k + R_k ^ 2 * z.2) (hball_sub z hz) ξ)
    (fun z hz ξ ↦ hu.hi (c_Q + R_k • z.1, a_k + R_k ^ 2 * z.2) (hball_sub z hz) ξ)
    hbt_bd hut_pde hy_star ht_star' hut_star
  exact parabolic_box_pushforward_contra hn hlam hLam hc_vol hs₀_pos hj_nn ht_le_top rfl rfl rfl
    (fun _ _ ↦ rfl) hdom_sp hu.c2 ht_lo ht_star'.1 hut_c2 hmeas_unit hdense

/-! ### Level-climbing and unit-scale geometric decay -/

private lemma parabolicShiftParent_iter_props {h₀ : ℝ} (hh₀ : 0 < h₀)
    (q : ℤ × (Fin n → ℤ) × ℤ) (hq_sub : dyadicCube q.1 q.2.1 ⊆ dyadicCube (0 : ℤ) 0)
    (hj_nn : 0 ≤ q.2.2) (s : ℕ) (hs : q.1 + (s : ℤ) ≤ 0) :
    let qs := parabolicShiftParent^[s] q
    qs.1 = q.1 + (s : ℤ) ∧
      dyadicCube qs.1 qs.2.1 ⊆ dyadicCube (0 : ℤ) 0 ∧
      0 ≤ qs.2.2 ∧
      (qs.2.2 : ℝ) * parabolicStep h₀ qs.1 - (4 / 3 : ℝ) * parabolicStep h₀ qs.1 ≤
        (q.2.2 : ℝ) * parabolicStep h₀ q.1 - (4 / 3 : ℝ) * parabolicStep h₀ q.1 := by
  induction s with
  | zero => simp [hq_sub, hj_nn]
  | succ s ih =>
    obtain ⟨hlev, hcube, hnn, hphi⟩ := ih (by omega)
    set qs := parabolicShiftParent^[s] q
    rw [Function.iterate_succ_apply' parabolicShiftParent s q]
    have hlev' : (parabolicShiftParent qs).1 = q.1 + ((s + 1 : ℕ) : ℤ) := by
      rw [parabolicShiftParent_eq]; omega
    have hcube' : dyadicCube (parabolicShiftParent qs).1 (parabolicShiftParent qs).2.1 ⊆
        dyadicCube (0 : ℤ) 0 := by
      have hqs_in_parent : dyadicCube qs.1 qs.2.1 ⊆
          dyadicCube (qs.1 + 1) (fun i ↦ qs.2.1 i / 2) := by
        intro x hx
        rw [mem_dyadicCube, dyadicIndex_add_one, mem_dyadicCube.1 hx]
      have hne : (dyadicCube (qs.1 + 1) (fun i ↦ qs.2.1 i / 2) ∩ dyadicCube (0 : ℤ) 0).Nonempty :=
        (dyadicCube_nonempty qs.1 qs.2.1).mono (subset_inter hqs_in_parent hcube)
      rw [parabolicShiftParent_eq]
      exact (dyadicCube_subset_or_disjoint (by omega : qs.1 + 1 ≤ 0) _ _).resolve_right
        (not_disjoint_iff_nonempty_inter.2 hne)
    have hnn' : 0 ≤ (parabolicShiftParent qs).2.2 := by
      rw [parabolicShiftParent_eq]; dsimp only; omega
    have hphi' : ((parabolicShiftParent qs).2.2 : ℝ) *
        parabolicStep h₀ (parabolicShiftParent qs).1 -
        (4 / 3 : ℝ) * parabolicStep h₀ (parabolicShiftParent qs).1 ≤
        (qs.2.2 : ℝ) * parabolicStep h₀ qs.1 - (4 / 3 : ℝ) * parabolicStep h₀ qs.1 := by
      rw [parabolicShiftParent_eq]; dsimp only
      rw [parabolicStep_add_one]
      have hdiv : (4 : ℝ) * ((qs.2.2 / 4 : ℤ) : ℝ) ≤ (qs.2.2 : ℝ) := by
        have h1 : 4 * (qs.2.2 / 4) ≤ qs.2.2 := by omega
        exact_mod_cast h1
      have hhk : 0 < parabolicStep h₀ qs.1 := parabolicStep_pos hh₀ qs.1
      push_cast; nlinarith
    exact ⟨hlev', hcube', hnn', hphi'.trans hphi⟩

private lemma parabolicBox_shiftParent_geo (hn : 0 < n) {h₀ : ℝ} (hh₀ : 0 < h₀)
    {q : ℤ × (Fin n → ℤ) × ℤ} {z : (Fin n → ℝ) × ℝ}
    (hz : z ∈ parabolicBox h₀ (parabolicShiftParent q)) :
    dist (WithLp.toLp 2 z.1 : EuclideanSpace ℝ (Fin n))
      (WithLp.toLp 2 (fun i ↦ ((q.2.1 i : ℝ) + 2⁻¹) * 2 ^ q.1)) <
        2 * (2 : ℝ) ^ q.1 * √(n : ℝ) ∧
    ((q.2.2 : ℝ) + 1) * parabolicStep h₀ q.1 ≤ z.2 ∧
    z.2 < ((q.2.2 : ℝ) + 8) * parabolicStep h₀ q.1 := by
  rw [mem_parabolicBox, parabolicShiftParent_eq] at hz
  dsimp only at hz
  have hc_in_p : (fun i ↦ ((q.2.1 i : ℝ) + 2⁻¹) * 2 ^ q.1) ∈
      dyadicCube (q.1 + 1) (fun i ↦ q.2.1 i / 2) := by
    have hc := centre_mem_dyadicCube q.1 q.2.1
    rw [mem_dyadicCube, dyadicIndex_add_one, mem_dyadicCube.1 hc]
  have hdist := @dist_toLp_lt_of_mem_dyadicCube (Fin n) _ ⟨⟨0, hn⟩⟩ _ _ _ _ hz.1 hc_in_p
  rw [Fintype.card_fin, zpow_add_one₀ two_ne_zero] at hdist
  have hdist' : dist (WithLp.toLp 2 z.1 : EuclideanSpace ℝ (Fin n))
      (WithLp.toLp 2 (fun i ↦ ((q.2.1 i : ℝ) + 2⁻¹) * 2 ^ q.1)) <
        2 * (2 : ℝ) ^ q.1 * √(n : ℝ) := by
    simpa [mul_comm, mul_assoc, mul_left_comm] using hdist
  have ht := hz.2
  rw [mem_parabolicTimeInterval, parabolicStep_add_one] at ht
  have hdiv_le : (4 : ℝ) * ((q.2.2 / 4 : ℤ) : ℝ) ≤ (q.2.2 : ℝ) := by
    have h1 : 4 * (q.2.2 / 4) ≤ q.2.2 := by omega
    exact_mod_cast h1
  have hle_div : (q.2.2 : ℝ) ≤ (4 : ℝ) * ((q.2.2 / 4 : ℤ) : ℝ) + 3 := by
    have h1 : q.2.2 ≤ 4 * (q.2.2 / 4) + 3 := by omega
    exact_mod_cast h1
  have hhk : 0 < parabolicStep h₀ q.1 := parabolicStep_pos hh₀ q.1
  push_cast at ht
  exact ⟨hdist', by nlinarith, by nlinarith⟩

private lemma closedBall_center_subset_nine (hn : 0 < n) {k : ℤ} {m : Fin n → ℤ}
    (hk : k ≤ 0) (hm : dyadicCube k m ⊆ dyadicCube (0 : ℤ) 0) :
    closedBall (WithLp.toLp 2 (fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k) : EuclideanSpace ℝ (Fin n))
      (8 * (2 : ℝ) ^ k * √(n : ℝ)) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin n)) (9 * √(n : ℝ)) := by
  have h0 : (0 : Fin n → ℝ) ∈ dyadicCube (0 : ℤ) (0 : Fin n → ℤ) := by
    rw [dyadicCube_eq_pi]; intro i _; simp
  have hc0 : (fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k) ∈ dyadicCube (0 : ℤ) 0 :=
    hm (centre_mem_dyadicCube k m)
  have hcdist := @dist_toLp_lt_of_mem_dyadicCube (Fin n) _ ⟨⟨0, hn⟩⟩ _ _ _ _ hc0 h0
  rw [zpow_zero, one_mul, Fintype.card_fin] at hcdist
  have hzero : (WithLp.toLp 2 (0 : Fin n → ℝ) : EuclideanSpace ℝ (Fin n)) = 0 := rfl
  rw [hzero] at hcdist
  have h2k : (2 : ℝ) ^ k ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two hk
  intro y hy
  rw [mem_closedBall] at hy ⊢
  calc dist y 0 ≤ dist y (WithLp.toLp 2 (fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k)) +
        dist (WithLp.toLp 2 (fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k)) 0 := dist_triangle _ _ _
    _ ≤ 8 * (2 : ℝ) ^ k * √(n : ℝ) + √(n : ℝ) := by linarith
    _ ≤ 9 * √(n : ℝ) := by nlinarith [Real.sqrt_nonneg (n : ℝ)]

/-- Unit-scale geometric decay of superlevel sets on `Q_bot = [0, 1)^n × [0, h₀)`. -/
private lemma parabolic_unit_geometric_decay {lam₀ Lam₀ : ℝ}
    (hn : 0 < n) (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) :
    ∃ M θ ε_F : ℝ, 1 < M ∧ 0 < θ ∧ θ < 1 ∧ 0 < ε_F ∧
      ∀ ⦃u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ⦄
        ⦃a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ⦄
        ⦃b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)⦄
        ⦃F₀ : ℝ⦄ ⦃x_top : Fin n → ℝ⦄ ⦃t_top : ℝ⦄,
        UnitParabolicSupersol n lam₀ Lam₀ F₀ u a b →
        64 * (n : ℝ) * F₀ ≤ ε_F →
        x_top ∈ dyadicCube (0 : ℤ) (0 : Fin n → ℤ) →
        t_top ∈ Icc (4 * parabolicTimeScale n Lam₀) (8 * parabolicTimeScale n Lam₀) →
        u (WithLp.toLp 2 x_top) t_top ≤ 1 →
        ∀ r : ℕ, volume ({z : (Fin n → ℝ) × ℝ |
            M ^ (r + 1) ≤ u (WithLp.toLp 2 z.1) z.2} ∩
          (dyadicCube (0 : ℤ) (0 : Fin n → ℤ) ×ˢ Ico 0 (parabolicTimeScale n Lam₀))) ≤
          ENNReal.ofReal (2 * parabolicTimeScale n Lam₀ * θ ^ r) := by
  have hLam_pos : 0 < Lam₀ := hlam.trans_le hLam
  set h₀ := parabolicTimeScale n Lam₀
  have hh₀_pos : 0 < h₀ := parabolicTimeScale_pos hn hLam_pos
  have hsn_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  obtain ⟨M, c_vol, ε_F, hM, hc_vol, hε_F, hunit⟩ :=
    parabolic_unit_measure_estimate (n := n) hn hlam hLam
  set μ := min (((8 * √(n : ℝ)) ^ (n + 2) * c_vol / h₀) / 2) (1 / 2)
  have hμ0 : 0 < μ := lt_min (by positivity) (by norm_num)
  have hμ_half : μ ≤ 1 / 2 := min_le_right _ _
  have hμ1 : μ < 1 := lt_of_le_of_lt hμ_half (by norm_num)
  set θ := 7 / (7 + 3 * μ)
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by rw [div_lt_one (by linarith)]; linarith
  refine ⟨M, θ, ε_F, hM, hθ0, hθ1, hε_F, ?_⟩
  intro u a b F₀ x_top t_top hu hF₀_le hx_top ht_top hu_top
  let tseq : ℕ → ℝ := fun r ↦ h₀ * (1 + (2 : ℝ)⁻¹ ^ r)
  let D : ℕ → Set ((Fin n → ℝ) × ℝ) := fun r ↦ dyadicCube (0 : ℤ) 0 ×ˢ Ico 0 (tseq r)
  let E : ℕ → Set ((Fin n → ℝ) × ℝ) := fun r ↦
    {z : (Fin n → ℝ) × ℝ | M ^ (r + 1) ≤ u (WithLp.toLp 2 z.1) z.2} ∩ D r
  have htseq_le : ∀ r : ℕ, tseq r ≤ 2 * h₀ := fun r ↦ by
    have h1 : (2 : ℝ)⁻¹ ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simp only [tseq]; nlinarith
  have htseq_succ_le : ∀ r : ℕ, tseq (r + 1) ≤ (3 / 2 : ℝ) * h₀ := fun r ↦ by
    have h1 : (2 : ℝ)⁻¹ ^ (r + 1) ≤ 1 / 2 := by
      rw [pow_succ']
      linarith [pow_le_one₀ (a := (2 : ℝ)⁻¹) (n := r) (by norm_num) (by norm_num)]
    simp only [tseq]; nlinarith
  have htseq_ge : ∀ r : ℕ, h₀ ≤ tseq r := fun r ↦ by
    simp only [tseq]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) r]
  have hD_vol : ∀ r : ℕ, volume (D r) = ENNReal.ofReal (tseq r) := fun r ↦ by
    simp only [D]
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_dyadicCube, zpow_zero, one_pow,
      ENNReal.ofReal_one, one_mul, Real.volume_Ico, sub_zero]
  have hE_meas : ∀ r : ℕ, MeasurableSet (E r) := fun r ↦
    measurableSet_superlevel_inter hu ((measurableSet_dyadicCube 0 0).prod measurableSet_Ico)
      fun ⟨x, t⟩ ⟨hx, ht⟩ ↦
        ⟨unit_cube_subset_closedBall hn hx, ht.1, by linarith [ht.2, htseq_le r, hh₀_pos]⟩
  -- Inductive geometric bound `volume (E r) ≤ 2 * h₀ * θ ^ r`.
  have hdecay : ∀ r : ℕ, volume (E r) ≤ ENNReal.ofReal (2 * h₀ * θ ^ r) := by
    intro r
    induction r with
    | zero =>
      calc volume (E 0) ≤ volume (D 0) := measure_mono inter_subset_right
        _ = ENNReal.ofReal (tseq 0) := hD_vol 0
        _ = ENNReal.ofReal (2 * h₀ * θ ^ 0) := by
            congr 1; simp only [tseq, pow_zero]; ring
    | succ r ih =>
      have hEF : E (r + 1) ⊆ E r := by
        intro z ⟨hu_ge, hx, ht⟩
        refine ⟨(pow_le_pow_right₀ hM.le (by omega)).trans hu_ge, hx, ht.1, ht.2.trans_le ?_⟩
        simp only [tseq, pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) r]
      have hE_fin : volume (E (r + 1)) ≠ ∞ :=
        ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := tseq (r + 1)))
          ((measure_mono inter_subset_right).trans_eq (hD_vol (r + 1)))
      have hspot : ∀ q : ℤ × (Fin n → ℤ) × ℤ,
          ENNReal.ofReal (1 - μ) * volume (parabolicBox h₀ q) <
            volume (E (r + 1) ∩ parabolicBox h₀ q) →
          parabolicBox h₀ (parabolicShiftParent q) ⊆ E r := by
        intro q hq
        have hne : (E (r + 1) ∩ parabolicBox h₀ q).Nonempty := by
          by_contra hempty
          rw [not_nonempty_iff_eq_empty.1 hempty, measure_empty] at hq; exact not_lt_zero hq
        obtain ⟨z₀, ⟨_, hz₀D⟩, hz₀Q⟩ := hne
        rw [mem_parabolicBox, mem_parabolicTimeInterval] at hz₀Q
        -- Step A: `q.1 ≤ 0`.
        have hk_le : q.1 ≤ 0 := by
          by_contra hgt; push Not at hgt
          have h1 : (1 : ℤ) ≤ q.1 := by omega
          have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ q.1 := by
            simpa using zpow_le_zpow_right₀ (a := (2 : ℝ)) one_le_two h1
          have hpow : (8 : ℝ) ≤ ((2 : ℝ) ^ q.1) ^ (n + 2) := by
            calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
              _ ≤ (2 : ℝ) ^ (n + 2) := pow_le_pow_right₀ one_le_two (by omega)
              _ ≤ ((2 : ℝ) ^ q.1) ^ (n + 2) := pow_le_pow_left₀ (by norm_num) h2k (n + 2)
          have hbig : ENNReal.ofReal (4 * h₀) ≤
              ENNReal.ofReal (1 - μ) * volume (parabolicBox h₀ q) := by
            rw [volume_parabolicBox, ← ENNReal.ofReal_mul (by linarith)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hmul : (1 / 2 : ℝ) * (8 * h₀) ≤ (1 - μ) * (h₀ * ((2 : ℝ) ^ q.1) ^ (n + 2)) :=
              mul_le_mul (by linarith) (by nlinarith) (by positivity) (by linarith)
            linarith
          have hsmall : volume (E (r + 1) ∩ parabolicBox h₀ q) ≤ ENNReal.ofReal (2 * h₀) := by
            calc volume (E (r + 1) ∩ parabolicBox h₀ q)
                ≤ volume (D (r + 1)) := measure_mono (inter_subset_left.trans inter_subset_right)
              _ = ENNReal.ofReal (tseq (r + 1)) := hD_vol (r + 1)
              _ ≤ ENNReal.ofReal (2 * h₀) := ENNReal.ofReal_le_ofReal (htseq_le (r + 1))
          have hlt := (hbig.trans_lt hq).trans_le hsmall
          rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hlt; linarith
        have hcube_sub : dyadicCube q.1 q.2.1 ⊆ dyadicCube (0 : ℤ) 0 :=
          (dyadicCube_subset_or_disjoint hk_le q.2.1 0).resolve_right
            (not_disjoint_iff_nonempty_inter.2 ⟨z₀.1, hz₀Q.1, hz₀D.1⟩)
        have hj_nn : 0 ≤ q.2.2 := by
          have hlt0 : (0 : ℝ) < ((q.2.2 : ℝ) + 1) * parabolicStep h₀ q.1 :=
            lt_of_le_of_lt hz₀D.2.1 hz₀Q.2.2
          have h1 : (0 : ℝ) < (q.2.2 : ℝ) + 1 :=
            pos_of_mul_pos_left hlt0 (parabolicStep_pos hh₀_pos q.1).le
          have h2 : (-1 : ℤ) < q.2.2 := by exact_mod_cast (by linarith : (-1 : ℝ) < (q.2.2 : ℝ))
          omega
        have hj_lt : (q.2.2 : ℝ) * parabolicStep h₀ q.1 < tseq (r + 1) :=
          lt_of_le_of_lt hz₀Q.2.1 hz₀D.2.2
        have hdense_q : ENNReal.ofReal (1 - μ) * volume (parabolicBox h₀ q) <
            volume ({z : (Fin n → ℝ) × ℝ | M * M ^ (r + 1) ≤ u (WithLp.toLp 2 z.1) z.2} ∩
              parabolicBox h₀ q) :=
          hq.trans_le (measure_mono fun z hz ↦ ⟨by rw [← pow_succ']; exact hz.1.1, hz.2⟩)
        -- Step B: Split on coarse (`-(r + 2) < q.1`) vs fine (`q.1 ≤ -(r + 2)`).
        by_cases hfine : q.1 ≤ -((r + 2 : ℕ) : ℤ)
        · -- Fine box: shifted parent lands inside `E r`.
          intro z hz
          obtain ⟨hdist, ht_lo, ht_hi⟩ := parabolicBox_shiftParent_geo hn hh₀_pos hz
          have h8_le : 8 * parabolicStep h₀ q.1 ≤ tseq r - tseq (r + 1) := by
            have hdiff : tseq r - tseq (r + 1) = h₀ * (2 : ℝ)⁻¹ ^ (r + 1) := by
              simp only [tseq, pow_succ]; ring
            rw [hdiff, parabolicStep_eq]
            have hsq_eq : ((2 : ℝ) ^ q.1) ^ 2 = (2 : ℝ) ^ (2 * q.1) := by
              rw [sq, ← zpow_add₀ two_ne_zero, two_mul]
            have hpow_eq : (8 : ℝ) * (((2 : ℝ) ^ q.1) ^ 2) = (2 : ℝ) ^ (2 * q.1 + 3) := by
              rw [hsq_eq, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
              congr 1; omega
            have hinv_eq : (2 : ℝ)⁻¹ ^ (r + 1) = (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) := by
              rw [zpow_neg, zpow_natCast, inv_pow]
            have h2le : (2 : ℝ) ^ (2 * q.1 + 3) ≤ (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) :=
              zpow_le_zpow_right₀ one_le_two (by omega)
            calc 8 * (h₀ * ((2 : ℝ) ^ q.1) ^ 2)
                = h₀ * (8 * ((2 : ℝ) ^ q.1) ^ 2) := by ring
              _ = h₀ * (2 : ℝ) ^ (2 * q.1 + 3) := by rw [hpow_eq]
              _ ≤ h₀ * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) := mul_le_mul_of_nonneg_left h2le hh₀_pos.le
              _ = h₀ * (2 : ℝ)⁻¹ ^ (r + 1) := by rw [hinv_eq]
          have hz_t_lt : z.2 < tseq r := by linarith
          have hz_t_nn : 0 ≤ z.2 := by
            have hj_r : (0 : ℝ) ≤ (q.2.2 : ℝ) := Int.cast_nonneg hj_nn
            have : (0 : ℝ) ≤ ((q.2.2 : ℝ) + 1) * parabolicStep h₀ q.1 :=
              mul_nonneg (by linarith) (parabolicStep_pos hh₀_pos q.1).le
            linarith
          have hz_cube : z.1 ∈ dyadicCube (0 : ℤ) 0 := by
            have hsp := (parabolicShiftParent_iter_props hh₀_pos q hcube_sub hj_nn 1
              (by omega)).2.1
            rw [mem_parabolicBox] at hz
            simpa only [Function.iterate_one] using hsp hz.1
          have hu_gt := parabolic_box_measure_lower hn hlam hLam hc_vol hunit hu
            (one_le_pow₀ hM.le) hF₀_le hk_le
            (closedBall_center_subset_nine hn hk_le hcube_sub) hj_nn
            (hz_t_lt.le.trans ((htseq_le r).trans (by linarith)))
            hdist ht_lo ht_hi.le hdense_q
          exact ⟨hu_gt.le, hz_cube, hz_t_nn, hz_t_lt⟩
        · -- Coarse box: climb `-q.1 ≤ r + 1` steps to level `0`, contradicting `u x_top t_top ≤ 1`.
          exfalso; push Not at hfine
          set d : ℕ := (-q.1).toNat
          have hd_eq : q.1 = -(d : ℤ) := by omega
          have hd_le : d ≤ r + 1 := by omega
          have hclimb : ∀ s : ℕ, s ≤ d →
              ENNReal.ofReal (1 - μ) * volume (parabolicBox h₀ (parabolicShiftParent^[s] q)) <
                volume ({z : (Fin n → ℝ) × ℝ |
                    M ^ (r + 2 - s) ≤ u (WithLp.toLp 2 z.1) z.2} ∩
                  parabolicBox h₀ (parabolicShiftParent^[s] q)) := by
            intro s; induction s with
            | zero => intro _; simpa [pow_succ'] using hdense_q
            | succ s ih =>
              intro hs_le
              have hprev := ih (Nat.le_of_succ_le hs_le)
              set qs := parabolicShiftParent^[s] q
              have hq1_s : q.1 + (s : ℤ) ≤ 0 := by rw [hd_eq]; omega
              obtain ⟨hqs_lev, hqs_cube, hqs_nn, hqs_phi⟩ :=
                parabolicShiftParent_iter_props hh₀_pos q hcube_sub hj_nn s hq1_s
              have hqs_le0 : qs.1 ≤ 0 := by rw [hqs_lev, hd_eq]; omega
              have hqs_step_le : parabolicStep h₀ qs.1 ≤ h₀ := by
                have h := parabolicStep_mono hh₀_pos hqs_le0
                simpa [parabolicStep_eq] using h
              have hqs_a_lt : (qs.2.2 : ℝ) * parabolicStep h₀ qs.1 < (17 / 6 : ℝ) * h₀ := by
                have hpos := parabolicStep_pos hh₀_pos q.1
                linarith [htseq_succ_le r]
              rw [Function.iterate_succ_apply' parabolicShiftParent s q]
              have hsub_all : parabolicBox h₀ (parabolicShiftParent qs) ⊆
                  {z : (Fin n → ℝ) × ℝ | M ^ (r + 2 - (s + 1)) ≤ u (WithLp.toLp 2 z.1) z.2} := by
                intro z hz
                obtain ⟨hdist, ht_lo, ht_hi⟩ := parabolicBox_shiftParent_geo hn hh₀_pos hz
                have hqs_le_neg1 : qs.1 ≤ -1 := by rw [hqs_lev, hd_eq]; omega
                have hhk_le_quarter : parabolicStep h₀ qs.1 ≤ h₀ / 4 := by
                  have h := parabolicStep_mono hh₀_pos hqs_le_neg1
                  rw [parabolicStep_eq h₀ (-1), show ((2 : ℝ) ^ (-1 : ℤ)) ^ 2 = 1 / 4 by norm_num]
                    at h
                  linarith
                have ht_le_top : z.2 ≤ 8 * h₀ := by linarith
                have hexp_eq : M * M ^ (r + 2 - (s + 1)) = M ^ (r + 2 - s) := by
                  rw [← pow_succ']; congr 1; omega
                have hprev' : ENNReal.ofReal (1 - μ) * volume (parabolicBox h₀ qs) <
                    volume ({z : (Fin n → ℝ) × ℝ |
                        M * M ^ (r + 2 - (s + 1)) ≤ u (WithLp.toLp 2 z.1) z.2} ∩
                      parabolicBox h₀ qs) := by
                  simpa only [hexp_eq] using hprev
                exact (parabolic_box_measure_lower hn hlam hLam hc_vol hunit hu
                  (one_le_pow₀ hM.le) hF₀_le hqs_le0
                  (closedBall_center_subset_nine hn hqs_le0 hqs_cube) hqs_nn ht_le_top
                  hdist ht_lo ht_hi.le hprev').le
              rw [inter_eq_right.2 hsub_all]
              have h1m : ENNReal.ofReal (1 - μ) < 1 := by
                rw [← ENNReal.ofReal_one]
                exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by linarith)
              have hmul_lt := ENNReal.mul_lt_mul_right
                (volume_parabolicBox_pos hh₀_pos (parabolicShiftParent qs)).ne'
                (volume_parabolicBox_ne_top h₀ (parabolicShiftParent qs)) h1m
              simpa only [mul_comm, one_mul] using hmul_lt
          -- At level `0`, step once more to `(x_top, t_top)` to get `1 < u x_top t_top`.
          set qd := parabolicShiftParent^[d] q
          have hq1_d : q.1 + (d : ℤ) ≤ 0 := by rw [hd_eq]; omega
          obtain ⟨hqd_lev, hqd_cube, hqd_nn, hqd_phi⟩ :=
            parabolicShiftParent_iter_props hh₀_pos q hcube_sub hj_nn d hq1_d
          have hqd_lev0 : qd.1 = 0 := by rw [hqd_lev, hd_eq]; omega
          have hqd_m0 : qd.2.1 = 0 := by
            by_contra hne
            have hdisj := disjoint_dyadicCube (k := (0 : ℤ)) |>.2 hne
            rw [hqd_lev0] at hqd_cube
            exact (dyadicCube_nonempty 0 qd.2.1).ne_empty (hdisj.eq_bot_of_le hqd_cube)
          have hqd_j_le2 : qd.2.2 ≤ 2 := by
            have hstep0 : parabolicStep h₀ qd.1 = h₀ := by simp [hqd_lev0, parabolicStep_eq]
            rw [hstep0] at hqd_phi
            have hpos := parabolicStep_pos hh₀_pos q.1
            have h2 : (qd.2.2 : ℝ) * h₀ < 3 * h₀ := by linarith [htseq_succ_le r]
            have h4 : qd.2.2 < 3 := by exact_mod_cast lt_of_mul_lt_mul_right h2 hh₀_pos.le
            omega
          have hdist_top : dist (WithLp.toLp 2 x_top : EuclideanSpace ℝ (Fin n))
              (WithLp.toLp 2 (fun i ↦ ((qd.2.1 i : ℝ) + 2⁻¹) * 2 ^ qd.1)) <
                2 * (2 : ℝ) ^ qd.1 * √(n : ℝ) := by
            rw [hqd_lev0, hqd_m0]
            have hc0 := centre_mem_dyadicCube (ι := Fin n) (0 : ℤ) (0 : Fin n → ℤ)
            have hd := @dist_toLp_lt_of_mem_dyadicCube (Fin n) _ ⟨⟨0, hn⟩⟩ _ _ _ _ hx_top hc0
            rw [Fintype.card_fin, zpow_zero, one_mul] at hd; rw [zpow_zero, mul_one]
            have heq_c : (WithLp.toLp 2 (fun i : Fin n ↦ (((0 : Fin n → ℤ) i : ℝ) + 2⁻¹) *
                (2 : ℝ) ^ (0 : ℤ)) : EuclideanSpace ℝ (Fin n)) =
                WithLp.toLp 2 (fun i : Fin n ↦ (((0 : Fin n → ℤ) i : ℝ) + 2⁻¹) * 1) := by simp
            rw [heq_c]; linarith [hsn_pos]
          have hstep0 : parabolicStep h₀ qd.1 = h₀ := by simp [hqd_lev0, parabolicStep_eq]
          have ht_lo_top : ((qd.2.2 : ℝ) + 1) * parabolicStep h₀ qd.1 ≤ t_top := by
            rw [hstep0]; have hle : (qd.2.2 : ℝ) ≤ 2 := by exact_mod_cast hqd_j_le2
            nlinarith [ht_top.1]
          have ht_hi_top : t_top ≤ ((qd.2.2 : ℝ) + 8) * parabolicStep h₀ qd.1 := by
            rw [hstep0]; have hnn : (0 : ℝ) ≤ (qd.2.2 : ℝ) := Int.cast_nonneg hqd_nn
            nlinarith [ht_top.2]
          have hd_dense := hclimb d le_rfl
          have hexp_d : M * M ^ (r + 1 - d) = M ^ (r + 2 - d) := by
            rw [← pow_succ']; congr 1; omega
          have hd_dense' : ENNReal.ofReal (1 - μ) * volume (parabolicBox h₀ qd) <
              volume ({z : (Fin n → ℝ) × ℝ |
                  M * M ^ (r + 1 - d) ≤ u (WithLp.toLp 2 z.1) z.2} ∩
                parabolicBox h₀ qd) := by
            simpa only [hexp_d] using hd_dense
          have hgt := parabolic_box_measure_lower hn hlam hLam hc_vol hunit hu
            (one_le_pow₀ hM.le) hF₀_le (by omega : qd.1 ≤ 0)
            (closedBall_center_subset_nine hn (by omega) hqd_cube) hqd_nn ht_top.2
            hdist_top ht_lo_top ht_hi_top hd_dense'
          have h1_le : (1 : ℝ) ≤ M ^ (r + 1 - d) := one_le_pow₀ hM.le
          linarith
      have hcov := parabolic_ink_spots_covering hh₀_pos (hE_meas (r + 1)) hEF hE_fin hμ0 hμ1 hspot
      calc volume (E (r + 1))
          ≤ ENNReal.ofReal θ * volume (E r) := hcov
        _ ≤ ENNReal.ofReal θ * ENNReal.ofReal (2 * h₀ * θ ^ r) := by gcongr
        _ = ENNReal.ofReal (2 * h₀ * θ ^ (r + 1)) := by
            rw [← ENNReal.ofReal_mul hθ0.le]
            congr 1; rw [pow_succ]; ring
  intro r
  have hsub : {z : (Fin n → ℝ) × ℝ | M ^ (r + 1) ≤ u (WithLp.toLp 2 z.1) z.2} ∩
      (dyadicCube (0 : ℤ) (0 : Fin n → ℤ) ×ˢ Ico 0 h₀) ⊆ E r :=
    inter_subset_inter_right _ (prod_mono subset_rfl (Ico_subset_Ico_right (htseq_ge r)))
  exact (measure_mono hsub).trans (hdecay r)

/-! ### Dyadic-shell `L^{p₀}` integration and unit-scale weak Harnack -/

private lemma lintegral_rpow_le_of_geometric_decay {M θ h₀ p₀ : ℝ}
    (hM : 1 < M) (hθ0 : 0 < θ) (hh₀ : 0 < h₀)
    (hp₀ : 0 < p₀) (hρ : M ^ p₀ * θ < 1)
    {Q : Set ((Fin n → ℝ) × ℝ)} (hQ_meas : MeasurableSet Q) (hQ_vol : volume Q = ENNReal.ofReal h₀)
    {f : (Fin n → ℝ) × ℝ → ℝ} (hf_nn : ∀ z ∈ Q, 0 ≤ f z)
    (hf_meas : ∀ c : ℝ, MeasurableSet ({z | c ≤ f z} ∩ Q))
    (hdec : ∀ r : ℕ, volume ({z | M ^ (r + 1) ≤ f z} ∩ Q) ≤
      ENNReal.ofReal (2 * h₀ * θ ^ r)) :
    ∫⁻ z in Q, ENNReal.ofReal ((f z) ^ p₀) ≤
      ENNReal.ofReal (h₀ * (M ^ p₀ + 2 * M ^ (2 * p₀) / (1 - M ^ p₀ * θ))) := by
  set S₀ : Set ((Fin n → ℝ) × ℝ) := {z | f z < M} ∩ Q
  let S : ℕ → Set ((Fin n → ℝ) × ℝ) := fun r ↦
    {z | M ^ (r + 1) ≤ f z ∧ f z < M ^ (r + 2)} ∩ Q
  have hS₀_meas : MeasurableSet S₀ := by
    have heq : S₀ = Q \ ({z | M ≤ f z} ∩ Q) := by
      ext z
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, fun ⟨h3, _⟩ ↦
          not_le_of_gt (show f z < M from h1) (show M ≤ f z from h3)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨show f z < M from lt_of_not_ge fun h3 ↦ h2 ⟨h3, h1⟩, h1⟩⟩
    rw [heq]; exact hQ_meas.diff (hf_meas M)
  have hS_meas : ∀ r : ℕ, MeasurableSet (S r) := fun r ↦ by
    have heq : S r = ({z | M ^ (r + 1) ≤ f z} ∩ Q) \ ({z | M ^ (r + 2) ≤ f z} ∩ Q) := by
      ext z
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h3⟩, fun ⟨h4, _⟩ ↦
          not_le_of_gt (show f z < M ^ (r + 2) from h2) (show M ^ (r + 2) ≤ f z from h4)⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, lt_of_not_ge fun h4 ↦ h3 ⟨h4, h2⟩⟩, h2⟩⟩
    rw [heq]; exact (hf_meas (M ^ (r + 1))).diff (hf_meas (M ^ (r + 2)))
  have hcov : Q ⊆ S₀ ∪ ⋃ r : ℕ, S r := by
    intro z hz
    by_cases hlt : f z < M
    · exact Or.inl ⟨hlt, hz⟩
    · push Not at hlt
      have hf_pos : 0 < f z := lt_of_lt_of_le (zero_lt_one.trans hM) hlt
      set k := ⌊Real.logb M (f z)⌋₊
      have hlog_ge1 : 1 ≤ Real.logb M (f z) := by
        rw [Real.le_logb_iff_rpow_le hM hf_pos, Real.rpow_one]; exact hlt
      have hk_pos : 1 ≤ k := Nat.le_floor (by exact_mod_cast hlog_ge1)
      have hk_le : M ^ k ≤ f z := by
        exact_mod_cast (Real.le_logb_iff_rpow_le hM hf_pos).1 (Nat.floor_le (by linarith))
      have hk_gt : f z < M ^ (k + 1) := by
        exact_mod_cast (Real.logb_lt_iff_lt_rpow hM hf_pos).1 (Nat.lt_floor_add_one _)
      refine Or.inr (mem_iUnion.2 ⟨k - 1, ⟨?_, ?_⟩, hz⟩)
      · rwa [Nat.sub_add_cancel hk_pos]
      · rwa [show k - 1 + 2 = k + 1 by omega]
  have h0 : ∫⁻ z in S₀, ENNReal.ofReal ((f z) ^ p₀) ≤ ENNReal.ofReal (h₀ * M ^ p₀) := by
    calc ∫⁻ z in S₀, ENNReal.ofReal ((f z) ^ p₀)
        ≤ ∫⁻ _ in S₀, ENNReal.ofReal (M ^ p₀) :=
          setLIntegral_mono' hS₀_meas fun z hz ↦
            ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hf_nn z hz.2) hz.1.le hp₀.le)
      _ = ENNReal.ofReal (M ^ p₀) * volume S₀ := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (M ^ p₀) * volume Q := by gcongr; exact inter_subset_right
      _ = ENNReal.ofReal (h₀ * M ^ p₀) := by
          rw [hQ_vol, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (zero_lt_one.trans hM) p₀).le,
            mul_comm]
  have hS : ∀ r : ℕ, ∫⁻ z in S r, ENNReal.ofReal ((f z) ^ p₀) ≤
      ENNReal.ofReal (2 * h₀ * M ^ (2 * p₀) * (M ^ p₀ * θ) ^ r) := by
    intro r
    have hpow_eq : (M ^ (r + 2)) ^ p₀ = M ^ (2 * p₀) * (M ^ p₀) ^ r := by
      rw [← Real.rpow_natCast M (r + 2), ← Real.rpow_mul (zero_lt_one.trans hM).le,
        ← Real.rpow_natCast (M ^ p₀) r, ← Real.rpow_mul (zero_lt_one.trans hM).le,
        ← Real.rpow_add (zero_lt_one.trans hM)]
      congr 1; push_cast; ring
    calc ∫⁻ z in S r, ENNReal.ofReal ((f z) ^ p₀)
        ≤ ∫⁻ _ in S r, ENNReal.ofReal ((M ^ (r + 2)) ^ p₀) :=
          setLIntegral_mono' (hS_meas r) fun z hz ↦
            ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hf_nn z hz.2) hz.1.2.le hp₀.le)
      _ = ENNReal.ofReal ((M ^ (r + 2)) ^ p₀) * volume (S r) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ((M ^ (r + 2)) ^ p₀) * volume ({z | M ^ (r + 1) ≤ f z} ∩ Q) := by
          gcongr; exact inter_subset_inter_left _ fun _ h ↦ h.1
      _ ≤ ENNReal.ofReal ((M ^ (r + 2)) ^ p₀) * ENNReal.ofReal (2 * h₀ * θ ^ r) := by
          gcongr; exact hdec r
      _ = ENNReal.ofReal (2 * h₀ * M ^ (2 * p₀) * (M ^ p₀ * θ) ^ r) := by
          rw [← ENNReal.ofReal_mul (by positivity), hpow_eq, mul_pow]
          congr 1; ring
  have hsum_geom : ∑' r : ℕ, ENNReal.ofReal (2 * h₀ * M ^ (2 * p₀) * (M ^ p₀ * θ) ^ r) =
      ENNReal.ofReal (h₀ * (2 * M ^ (2 * p₀) / (1 - M ^ p₀ * θ))) := by
    set ρ := M ^ p₀ * θ
    have hρ_nn : 0 ≤ ρ := mul_nonneg (Real.rpow_pos_of_pos (zero_lt_one.trans hM) p₀).le hθ0.le
    have htsum_real : HasSum (fun r : ℕ ↦ 2 * h₀ * M ^ (2 * p₀) * ρ ^ r)
        (2 * h₀ * M ^ (2 * p₀) * (1 - ρ)⁻¹) :=
      (hasSum_geometric_of_lt_one hρ_nn hρ).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun r ↦ by positivity) htsum_real.summable,
      htsum_real.tsum_eq]
    congr 1; ring
  calc ∫⁻ z in Q, ENNReal.ofReal ((f z) ^ p₀)
      ≤ ∫⁻ z in S₀ ∪ ⋃ r : ℕ, S r, ENNReal.ofReal ((f z) ^ p₀) := lintegral_mono_set hcov
    _ ≤ (∫⁻ z in S₀, ENNReal.ofReal ((f z) ^ p₀)) +
          ∫⁻ z in ⋃ r : ℕ, S r, ENNReal.ofReal ((f z) ^ p₀) := lintegral_union_le _ _ _
    _ ≤ (∫⁻ z in S₀, ENNReal.ofReal ((f z) ^ p₀)) +
          ∑' r : ℕ, ∫⁻ z in S r, ENNReal.ofReal ((f z) ^ p₀) := by
        gcongr; exact lintegral_iUnion_le _ _
    _ ≤ ENNReal.ofReal (h₀ * M ^ p₀) +
          ∑' r : ℕ, ENNReal.ofReal (2 * h₀ * M ^ (2 * p₀) * (M ^ p₀ * θ) ^ r) := by
        gcongr; exact hS _
    _ = ENNReal.ofReal (h₀ * M ^ p₀) +
          ENNReal.ofReal (h₀ * (2 * M ^ (2 * p₀) / (1 - M ^ p₀ * θ))) := by rw [hsum_geom]
    _ = ENNReal.ofReal (h₀ * (M ^ p₀ + 2 * M ^ (2 * p₀) / (1 - M ^ p₀ * θ))) := by
        rw [← ENNReal.ofReal_add (by positivity)
          (mul_nonneg hh₀.le (div_nonneg (by positivity) (by linarith)))]
        congr 1; ring

/-- Unit-scale parabolic weak Harnack inequality in `lintegral` form (homogeneous in `(u, F₀)`). -/
private lemma parabolic_unit_weak_harnack_lintegral {lam₀ Lam₀ : ℝ}
    (hn : 0 < n) (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) :
    ∃ p₀ C_wh : ℝ, 0 < p₀ ∧ p₀ ≤ 1 / 2 ∧ 0 < C_wh ∧
      ∀ ⦃u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ⦄
        ⦃a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ⦄
        ⦃b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)⦄
        ⦃F₀ : ℝ⦄ ⦃x_top : Fin n → ℝ⦄ ⦃t_top : ℝ⦄,
        UnitParabolicSupersol n lam₀ Lam₀ F₀ u a b →
        x_top ∈ dyadicCube (0 : ℤ) (0 : Fin n → ℤ) →
        t_top ∈ Icc (4 * parabolicTimeScale n Lam₀) (8 * parabolicTimeScale n Lam₀) →
        ((∫⁻ z in dyadicCube (0 : ℤ) (0 : Fin n → ℤ) ×ˢ Ico 0 (parabolicTimeScale n Lam₀),
            ENNReal.ofReal ((u (WithLp.toLp 2 z.1) z.2) ^ p₀)).toReal /
          parabolicTimeScale n Lam₀) ^ p₀⁻¹ ≤
          C_wh * (u (WithLp.toLp 2 x_top) t_top + F₀) := by
  have hLam_pos : 0 < Lam₀ := hlam.trans_le hLam
  set h₀ := parabolicTimeScale n Lam₀
  have hh₀_pos : 0 < h₀ := parabolicTimeScale_pos hn hLam_pos
  obtain ⟨M, θ, ε_F, hM, hθ0, hθ1, hε_F, hdec⟩ :=
    parabolic_unit_geometric_decay (n := n) hn hlam hLam
  have hlogM : 0 < Real.log M := Real.log_pos hM
  have hlogθ : Real.log θ < 0 := Real.log_neg hθ0 hθ1
  set p₀ : ℝ := min (1 / 2) (-Real.log θ / (2 * Real.log M))
  have hp₀_pos : 0 < p₀ := lt_min (by norm_num) (div_pos (neg_pos.2 hlogθ) (by positivity))
  have hp₀_half : p₀ ≤ 1 / 2 := min_le_left _ _
  have hρ_lt : M ^ p₀ * θ < 1 := by
    have hp_le : p₀ * Real.log M ≤ -Real.log θ / 2 := by
      have h := min_le_right (1 / 2) (-Real.log θ / (2 * Real.log M))
      have h1 : p₀ * (2 * Real.log M) ≤ -Real.log θ := (le_div_iff₀ (by positivity)).1 h
      linarith
    have hMp : M ^ p₀ ≤ Real.exp (-Real.log θ / 2) := by
      rw [Real.rpow_def_of_pos (zero_lt_one.trans hM), mul_comm (Real.log M)]
      exact Real.exp_le_exp.2 hp_le
    have hθ_eq : θ = Real.exp (Real.log θ) := (Real.exp_log hθ0).symm
    calc M ^ p₀ * θ ≤ Real.exp (-Real.log θ / 2) * Real.exp (Real.log θ) := by
          rw [← hθ_eq]; exact mul_le_mul_of_nonneg_right hMp hθ0.le
      _ = Real.exp (Real.log θ / 2) := by rw [← Real.exp_add]; congr 1; ring
      _ < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
      _ = 1 := Real.exp_zero
  set K_int : ℝ := M ^ p₀ + 2 * M ^ (2 * p₀) / (1 - M ^ p₀ * θ)
  have hK_pos : 0 < K_int := by
    have h1 : 0 < M ^ p₀ := Real.rpow_pos_of_pos (zero_lt_one.trans hM) p₀
    have h2 : 0 < 2 * M ^ (2 * p₀) / (1 - M ^ p₀ * θ) :=
      div_pos (mul_pos two_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hM) (2 * p₀))) (by linarith)
    linarith
  set C₁ : ℝ := K_int ^ p₀⁻¹
  have hC₁_pos : 0 < C₁ := Real.rpow_pos_of_pos hK_pos _
  set α_F : ℝ := max 1 (64 * (n : ℝ) / ε_F)
  have hα_pos : 0 < α_F := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set C_wh : ℝ := C₁ * α_F
  refine ⟨p₀, C_wh, hp₀_pos, hp₀_half, mul_pos hC₁_pos hα_pos, ?_⟩
  intro u a b F₀ x_top t_top hu hx_top ht_top
  set Q_bot : Set ((Fin n → ℝ) × ℝ) := dyadicCube (0 : ℤ) (0 : Fin n → ℤ) ×ˢ Ico 0 h₀
  have hQ_meas : MeasurableSet Q_bot := (measurableSet_dyadicCube 0 0).prod measurableSet_Ico
  have hQ_vol : volume Q_bot = ENNReal.ofReal h₀ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_dyadicCube, zpow_zero, one_pow,
      ENNReal.ofReal_one, one_mul, Real.volume_Ico, sub_zero]
  have hQ_sub : ∀ z ∈ Q_bot,
      (WithLp.toLp 2 z.1, z.2) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin n)) (9 * √(n : ℝ)) ×ˢ Icc 0 (8 * h₀) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩; exact ⟨unit_cube_subset_closedBall hn hx, ht.1, by linarith [ht.2]⟩
  have htop_dom : (WithLp.toLp 2 x_top, t_top) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin n)) (9 * √(n : ℝ)) ×ˢ Icc 0 (8 * h₀) :=
    ⟨unit_cube_subset_closedBall hn hx_top, by linarith [ht_top.1], ht_top.2⟩
  have hstep : ∀ δ : ℝ, 0 < δ →
      ((∫⁻ z in Q_bot, ENNReal.ofReal ((u (WithLp.toLp 2 z.1) z.2) ^ p₀)).toReal / h₀) ^ p₀⁻¹ ≤
        C_wh * (u (WithLp.toLp 2 x_top) t_top + F₀) + C₁ * δ := by
    intro δ hδ
    set s : ℝ := u (WithLp.toLp 2 x_top) t_top + (64 * (n : ℝ) / ε_F) * F₀ + δ
    have hs_pos : 0 < s := by
      have hu0 : 0 ≤ u (WithLp.toLp 2 x_top) t_top := hu.nn _ htop_dom
      have hf0 : 0 ≤ (64 * (n : ℝ) / ε_F) * F₀ := mul_nonneg (by positivity) hu.F₀_nn
      linarith
    have hus := unitSupersol_const_mul hu (inv_pos.2 hs_pos).le
    let u_s : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦ s⁻¹ * u x t
    have hFs_le : 64 * (n : ℝ) * (s⁻¹ * F₀) ≤ ε_F := by
      have h1 : 64 * (n : ℝ) * F₀ ≤ ε_F * s := by
        have hrew : ε_F * ((64 * (n : ℝ) / ε_F) * F₀) = 64 * (n : ℝ) * F₀ := by
          field_simp [hε_F.ne']
        have hu0 : 0 ≤ u (WithLp.toLp 2 x_top) t_top := hu.nn _ htop_dom
        have h2 : (64 * (n : ℝ) / ε_F) * F₀ ≤ s := by simp only [s]; linarith
        calc 64 * (n : ℝ) * F₀ = ε_F * ((64 * (n : ℝ) / ε_F) * F₀) := hrew.symm
          _ ≤ ε_F * s := mul_le_mul_of_nonneg_left h2 hε_F.le
      rw [show 64 * (n : ℝ) * (s⁻¹ * F₀) = (64 * (n : ℝ) * F₀) / s by ring, div_le_iff₀ hs_pos]
      linarith
    have hus_top : u_s (WithLp.toLp 2 x_top) t_top ≤ 1 := by
      simp only [u_s]; rw [inv_mul_le_iff₀ hs_pos, mul_one]
      have hf0 : 0 ≤ (64 * (n : ℝ) / ε_F) * F₀ := mul_nonneg (by positivity) hu.F₀_nn
      simp only [s]; linarith
    have hus_meas : ∀ c : ℝ,
        MeasurableSet ({z : (Fin n → ℝ) × ℝ | c ≤ u_s (WithLp.toLp 2 z.1) z.2} ∩ Q_bot) :=
      fun _ ↦ measurableSet_superlevel_inter hus hQ_meas hQ_sub
    have hint_s := lintegral_rpow_le_of_geometric_decay hM hθ0 hh₀_pos hp₀_pos hρ_lt hQ_meas hQ_vol
      (fun z hz ↦ hus.nn _ (hQ_sub z hz)) hus_meas (hdec hus hFs_le hx_top ht_top hus_top)
    have hpull : ∫⁻ z in Q_bot, ENNReal.ofReal ((u_s (WithLp.toLp 2 z.1) z.2) ^ p₀) =
        ENNReal.ofReal (s⁻¹ ^ p₀) *
          ∫⁻ z in Q_bot, ENNReal.ofReal ((u (WithLp.toLp 2 z.1) z.2) ^ p₀) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun hQ_meas (fun z hz ↦ ?_)
      simp only [u_s]
      rw [Real.mul_rpow (inv_pos.2 hs_pos).le (hu.nn _ (hQ_sub z hz)),
        ENNReal.ofReal_mul (Real.rpow_pos_of_pos (inv_pos.2 hs_pos) p₀).le]
    rw [hpull] at hint_s
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hint_s
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_pos_of_pos (inv_pos.2 hs_pos) p₀).le,
      ENNReal.toReal_ofReal (by positivity)] at htoReal
    have hdiv : (∫⁻ z in Q_bot, ENNReal.ofReal ((u (WithLp.toLp 2 z.1) z.2) ^ p₀)).toReal / h₀ ≤
        s ^ p₀ * K_int := by
      rw [div_le_iff₀ hh₀_pos]
      have h1 := mul_le_mul_of_nonneg_left htoReal (Real.rpow_pos_of_pos hs_pos p₀).le
      have hcancel : s ^ p₀ * s⁻¹ ^ p₀ = 1 := by
        rw [← Real.mul_rpow hs_pos.le (inv_pos.2 hs_pos).le, mul_inv_cancel₀ hs_pos.ne',
          Real.one_rpow]
      rw [← mul_assoc, hcancel, one_mul] at h1; linarith
    have hrpow := Real.rpow_le_rpow (div_nonneg ENNReal.toReal_nonneg hh₀_pos.le) hdiv
      (inv_nonneg.2 hp₀_pos.le)
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hs_pos p₀).le hK_pos.le,
      ← Real.rpow_mul hs_pos.le, mul_inv_cancel₀ hp₀_pos.ne', Real.rpow_one] at hrpow
    have hs_le : s ≤ α_F * (u (WithLp.toLp 2 x_top) t_top + F₀) + δ := by
      have h1 : 1 ≤ α_F := le_max_left _ _
      have h2 : 64 * (n : ℝ) / ε_F ≤ α_F := le_max_right _ _
      have hu0 : 0 ≤ u (WithLp.toLp 2 x_top) t_top := hu.nn _ htop_dom
      have hf0 : 0 ≤ F₀ := hu.F₀_nn
      simp only [s]; nlinarith
    calc ((∫⁻ z in Q_bot, ENNReal.ofReal ((u (WithLp.toLp 2 z.1) z.2) ^ p₀)).toReal / h₀) ^ p₀⁻¹
        ≤ s * C₁ := hrpow
      _ ≤ (α_F * (u (WithLp.toLp 2 x_top) t_top + F₀) + δ) * C₁ :=
          mul_le_mul_of_nonneg_right hs_le hC₁_pos.le
      _ = C_wh * (u (WithLp.toLp 2 x_top) t_top + F₀) + C₁ * δ := by simp only [C_wh]; ring
  exact le_of_forall_pos_le_add fun ε hε ↦ by
    have h := hstep (ε / C₁) (div_pos hε hC₁_pos)
    rwa [mul_div_cancel₀ _ hC₁_pos.ne'] at h

/-! ### Scaled and centered parabolic Krylov–Safonov weak Harnack inequality -/

private lemma setAverage_parabolicBottomCylinder_eq {Lam₀ t_c r p₀ : ℝ}
    {x_c : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hn : 0 < n) (hLam_pos : 0 < Lam₀) (hr : 0 < r) (hp₀_pos : 0 < p₀)
    (hu_c2 : ∀ z ∈ parabolicCylinder n Lam₀ x_c t_c r, ContDiffAt ℝ 2 (uncurry u) z)
    (hu_nn : ∀ z ∈ parabolicCylinder n Lam₀ x_c t_c r, 0 ≤ u z.1 z.2) :
    ⨍ z in parabolicBottomCylinder n Lam₀ x_c t_c r, (u z.1 z.2) ^ p₀ =
      (∫⁻ z in dyadicCube (0 : ℤ) (0 : Fin n → ℤ) ×ˢ Ico 0 (parabolicTimeScale n Lam₀),
        ENNReal.ofReal ((u ((x_c - r • parabolicUnitCenter n) + r • WithLp.toLp 2 z.1)
          ((t_c - 8 * parabolicTimeScale n Lam₀ * r ^ 2) + r ^ 2 * z.2)) ^ p₀)).toReal /
        parabolicTimeScale n Lam₀ := by
  set h₀ := parabolicTimeScale n Lam₀; have hh₀_pos : 0 < h₀ := parabolicTimeScale_pos hn hLam_pos
  set x₀ : EuclideanSpace ℝ (Fin n) := x_c - r • parabolicUnitCenter n
  set a₀ : ℝ := t_c - 8 * h₀ * r ^ 2
  set Q_euc : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    (WithLp.ofLp ⁻¹' dyadicCube (0 : ℤ) (0 : Fin n → ℤ)) ×ˢ Ico 0 h₀
  have hQeuc_meas : MeasurableSet Q_euc :=
    ((measurableSet_dyadicCube 0 0).preimage (PiLp.continuous_ofLp 2 _).measurable).prod
      measurableSet_Ico
  have hint_on := integrableOn_rpow_parabolicBottomCylinder hn hLam_pos hr hp₀_pos hu_c2
  rw [setAverage_eq, smul_eq_mul]
  have hvol_real : (volume.real (parabolicBottomCylinder n Lam₀ x_c t_c r)) = r ^ (n + 2) * h₀ := by
    rw [Measure.real, volume_parabolicBottomCylinder n Lam₀ x_c hr,
      ENNReal.toReal_ofReal (by positivity)]
  have hnn_ae : ∀ᵐ z ∂(volume.restrict (parabolicBottomCylinder n Lam₀ x_c t_c r)),
      0 ≤ (u z.1 z.2) ^ p₀ :=
    (ae_restrict_mem (measurableSet_parabolicBottomCylinder n Lam₀ x_c hr)).mono fun z hz ↦
      Real.rpow_nonneg (hu_nn z (parabolicBottomCylinder_subset hn hLam_pos x_c hr hz)) p₀
  rw [integral_eq_lintegral_of_nonneg_ae hnn_ae hint_on.aestronglyMeasurable, hvol_real]
  have hlin1 : ∫⁻ z in parabolicBottomCylinder n Lam₀ x_c t_c r, ENNReal.ofReal ((u z.1 z.2) ^ p₀) =
      ENNReal.ofReal (r ^ (n + 2)) *
        ∫⁻ w in Q_euc, ENNReal.ofReal ((u (x₀ + r • w.1) (a₀ + r ^ 2 * w.2)) ^ p₀) := by
    rw [parabolicBottomCylinder_eq]
    have h := lintegral_image_parabolicRescale (x₀ := x₀) (a := a₀) hr hQeuc_meas
      (fun z ↦ ENNReal.ofReal ((u z.1 z.2) ^ p₀))
    simpa only [parabolicRescale_eq] using h
  have hlin2 : ∫⁻ w in Q_euc, ENNReal.ofReal ((u (x₀ + r • w.1) (a₀ + r ^ 2 * w.2)) ^ p₀) =
      ∫⁻ z in dyadicCube (0 : ℤ) (0 : Fin n → ℤ) ×ˢ Ico 0 h₀,
        ENNReal.ofReal ((u (x₀ + r • WithLp.toLp 2 z.1) (a₀ + r ^ 2 * z.2)) ^ p₀) := by
    let e : ((Fin n → ℝ) × ℝ) ≃ₜ (EuclideanSpace ℝ (Fin n) × ℝ) :=
      { toFun := Prod.map (WithLp.toLp 2) id, invFun := Prod.map WithLp.ofLp id
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl
        continuous_toFun := (PiLp.continuous_toLp 2 _).prodMap continuous_id
        continuous_invFun := (PiLp.continuous_ofLp 2 _).prodMap continuous_id }
    have hpre : e ⁻¹' Q_euc = dyadicCube (0 : ℤ) (0 : Fin n → ℤ) ×ˢ Ico 0 h₀ := by
      ext ⟨_, _⟩; rfl
    have hmp : MeasurePreserving e volume volume := measurePreserving_prod_toLp
    rw [← hpre, ← hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding]; rfl
  rw [hlin1, hlin2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le (n + 2))]
  field_simp [hh₀_pos.ne', hr.ne']

/-- **Parabolic Krylov–Safonov weak Harnack inequality.**
Given `n ≥ 1` and `0 < lam₀ ≤ Lam₀`, there exist an exponent `p₀ ∈ (0, 1 / 2]` and a constant
`C_wh > 0` (depending only on `n, lam₀, Lam₀`) such that for every `r > 0`, every `C²` nonnegative
supersolution `u` of `∂_t u - tr(a D² u) - ⟪b, ∇ u⟫ ≥ -F₀` on `parabolicCylinder n Lam₀ x_c t_c r`
with symmetric `lam₀ I ≤ a ≤ Lam₀ I` and `r ‖b‖ ≤ parabolicMaxDrift lam₀ / (8 √n)`, the `L^{p₀}`
average over `parabolicBottomCylinder` is controlled by every point value on
`parabolicTopCylinder`:
`(⨍_{Q_bot} u^{p₀})^{1 / p₀} ≤ C_wh * (u x t + r² * F₀)`. -/
theorem parabolic_weak_harnack {lam₀ Lam₀ : ℝ}
    (hn : 0 < n) (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) :
    ∃ p₀ C_wh : ℝ, 0 < p₀ ∧ p₀ ≤ 1 / 2 ∧ 0 < C_wh ∧
      ∀ ⦃u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ⦄
        ⦃a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ⦄
        ⦃b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)⦄
        ⦃x_c : EuclideanSpace ℝ (Fin n)⦄ ⦃t_c r F₀ : ℝ⦄,
        0 < r → 0 ≤ F₀ →
        (∀ z ∈ parabolicCylinder n Lam₀ x_c t_c r, ContDiffAt ℝ 2 (uncurry u) z) →
        (∀ z ∈ parabolicCylinder n Lam₀ x_c t_c r, 0 ≤ u z.1 z.2) →
        (∀ z ∈ parabolicCylinder n Lam₀ x_c t_c r, (a z.1 z.2).IsSymm) →
        (∀ z ∈ parabolicCylinder n Lam₀ x_c t_c r, ∀ ξ : EuclideanSpace ℝ (Fin n),
          lam₀ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a z.1 z.2 i j * ξ i * ξ j) →
        (∀ z ∈ parabolicCylinder n Lam₀ x_c t_c r, ∀ ξ : EuclideanSpace ℝ (Fin n),
          ∑ i, ∑ j, a z.1 z.2 i j * ξ i * ξ j ≤ Lam₀ * ‖ξ‖ ^ 2) →
        (∀ z ∈ parabolicCylinder n Lam₀ x_c t_c r,
          r * ‖b z.1 z.2‖ ≤ parabolicMaxDrift lam₀ / (8 * √(n : ℝ))) →
        (∀ z ∈ parabolicCylinder n Lam₀ x_c t_c r,
          -F₀ ≤ deriv (u z.1) z.2 -
            (∑ i, ∑ j, a z.1 z.2 i j * hessianMatrix (fun y ↦ u y z.2) z.1 i j) -
            ⟪b z.1 z.2, gradient (fun y ↦ u y z.2) z.1⟫) →
        ∀ ⦃x : EuclideanSpace ℝ (Fin n)⦄ ⦃t : ℝ⦄,
          (x, t) ∈ parabolicTopCylinder n Lam₀ x_c t_c r →
          (⨍ z in parabolicBottomCylinder n Lam₀ x_c t_c r, (u z.1 z.2) ^ p₀) ^ p₀⁻¹ ≤
            C_wh * (u x t + r ^ 2 * F₀) := by
  have hLam_pos : 0 < Lam₀ := hlam.trans_le hLam
  set h₀ := parabolicTimeScale n Lam₀
  obtain ⟨p₀, C_wh, hp₀_pos, hp₀_half, hC_wh, hunit⟩ :=
    parabolic_unit_weak_harnack_lintegral (n := n) hn hlam hLam
  refine ⟨p₀, C_wh, hp₀_pos, hp₀_half, hC_wh, ?_⟩
  intro u a b x_c t_c r F₀ hr hF₀_nn hu_c2 hu_nn ha_symm ha_low ha_hi hb_bd hpde x t hxt
  set x₀ : EuclideanSpace ℝ (Fin n) := x_c - r • parabolicUnitCenter n
  set a₀ : ℝ := t_c - 8 * h₀ * r ^ 2
  have hmaps : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (9 * √(n : ℝ)) ×ˢ Icc 0 (8 * h₀),
      (x₀ + r • z.1, a₀ + r ^ 2 * z.2) ∈ parabolicCylinder n Lam₀ x_c t_c r := fun z hz ↦ by
    have h := parabolicRescale_unit_subset_cylinder hn Lam₀ x_c (t_c := t_c) hr
      (mem_image_of_mem (parabolicRescale x₀ a₀ r) hz)
    rwa [parabolicRescale_eq] at h
  let u_r : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ u (x₀ + r • y) (a₀ + r ^ 2 * s)
  have hus : UnitParabolicSupersol n lam₀ Lam₀ (r ^ 2 * F₀) u_r
      (fun y s ↦ a (x₀ + r • y) (a₀ + r ^ 2 * s)) (fun y s ↦ r • b (x₀ + r • y) (a₀ + r ^ 2 * s)) :=
    ⟨mul_nonneg (sq_nonneg r) hF₀_nn, fun z hz ↦ by
        dsimp only [u_r]
        exact contDiffAt_comp_parabolicRescale (u := u) (x₀ := x₀) (a := a₀) (r := r) (z := z)
          (by simpa only [parabolicRescale_eq] using
            hu_c2 (x₀ + r • z.1, a₀ + r ^ 2 * z.2) (hmaps z hz)),
      fun z hz ↦ hu_nn (x₀ + r • z.1, a₀ + r ^ 2 * z.2) (hmaps z hz),
      fun z hz ↦ ha_symm (x₀ + r • z.1, a₀ + r ^ 2 * z.2) (hmaps z hz),
      fun z hz ξ ↦ ha_low (x₀ + r • z.1, a₀ + r ^ 2 * z.2) (hmaps z hz) ξ,
      fun z hz ξ ↦ ha_hi (x₀ + r • z.1, a₀ + r ^ 2 * z.2) (hmaps z hz) ξ,
      fun z hz ↦ by
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        exact hb_bd (x₀ + r • z.1, a₀ + r ^ 2 * z.2) (hmaps z hz),
      fun z hz ↦ by
        dsimp only [u_r]
        exact parabolicRescale_pde_step (u := u) (a := a (x₀ + r • z.1) (a₀ + r ^ 2 * z.2))
          (b := b (x₀ + r • z.1) (a₀ + r ^ 2 * z.2)) (x₀ := x₀) (y := z.1) (a₀ := a₀) (r := r)
          (s := z.2) (F₀ := F₀) (hu_c2 (x₀ + r • z.1, a₀ + r ^ 2 * z.2) (hmaps z hz))
          (hpde (x₀ + r • z.1, a₀ + r ^ 2 * z.2) (hmaps z hz))⟩
  set y_top : EuclideanSpace ℝ (Fin n) := r⁻¹ • (x - x₀); set t_top : ℝ := (t - a₀) / r ^ 2
  have hx_top : WithLp.ofLp y_top ∈ dyadicCube (0 : ℤ) (0 : Fin n → ℤ) := by
    have hball : y_top ∈ ball (parabolicUnitCenter n) ((2 : ℝ) ^ (0 : ℤ) / 2) := by
      rw [mem_ball, dist_eq_norm, zpow_zero]
      have hrew : y_top - parabolicUnitCenter n = r⁻¹ • (x - x_c) := by
        simp only [y_top, x₀, sub_sub_eq_add_sub, smul_sub, inv_smul_smul₀ hr.ne']; abel
      rw [hrew, norm_smul, Real.norm_of_nonneg (inv_pos.2 hr).le, ← dist_eq_norm,
        inv_mul_lt_iff₀ hr]
      rw [parabolicTopCylinder_eq] at hxt; have hx' := mem_closedBall.1 hxt.1; linarith
    exact toLp_preimage_ball_subset_dyadicCube (ι := Fin n) (0 : ℤ) (0 : Fin n → ℤ) (by
      simpa [parabolicUnitCenter_eq] using hball)
  have ht_top : t_top ∈ Icc (4 * h₀) (8 * h₀) := by
    rw [parabolicTopCylinder_eq] at hxt
    exact ⟨by dsimp only [t_top]; rw [le_div_iff₀ (pow_pos hr 2)]; simp only [a₀]
              linarith [hxt.2.1],
      by dsimp only [t_top]; rw [div_le_iff₀ (pow_pos hr 2)]; simp only [a₀]; linarith [hxt.2.2]⟩
  have hunit_res := hunit hus hx_top ht_top
  have hur_top_eq : u_r (WithLp.toLp 2 (WithLp.ofLp y_top)) t_top = u x t := by
    have h1 : x₀ + r • y_top = x := by simp only [y_top, smul_inv_smul₀ hr.ne', add_sub_cancel]
    have h2 : a₀ + r ^ 2 * t_top = t := by simp only [t_top]; field_simp [hr.ne']; ring
    change u (x₀ + r • y_top) (a₀ + r ^ 2 * t_top) = u x t; rw [h1, h2]
  rw [hur_top_eq] at hunit_res
  rw [setAverage_parabolicBottomCylinder_eq hn hLam_pos hr hp₀_pos hu_c2 hu_nn]; exact hunit_res
end TauCeti.PDE
