module

public import PaperLib.NumberTheory.GeometryOfNumbers.LLLReduction
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PaperLib.Analysis.Matrix.LinearPerturbation
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

/-!
# Euclidean Minkowski's First Theorem, Matrix Lattices, and Bordered-Diagonal Gram Determinants

Euclidean-space specializations of Minkowski's first theorem via `TauCeti`'s successive minima and
Minkowski's second theorem, bridging column-generated real matrix lattices (`Matrix.colLattice`) to
full `ℤ`-lattices in `EuclideanSpace ℝ (Fin d)` and establishing Sylvester's rank-one determinant
formula for bordered-diagonal Gram matrices.

## Main declarations

- **Euclidean unit ball and volume bounds**: `ConvexBody.euclideanUnitBall`,
  `ConvexBody.euclideanUnitBall_def`, `ConvexBody.coe_euclideanUnitBall`,
  `ConvexBody.mem_euclideanUnitBall`, `ConvexBody.neg_mem_euclideanUnitBall`,
  `ConvexBody.zero_mem_interior_euclideanUnitBall`, `ConvexBody.gauge_euclideanUnitBall`,
  `ConvexBody.volume_real_euclideanUnitBall`, `ConvexBody.volume_real_euclideanUnitBall_pos`,
  `ConvexBody.two_div_sqrt_pow_le_volume_real_euclideanUnitBall`.
- **Unconditional Euclidean Minkowski's first theorem**:
  `ZLattice.exists_norm_eq_successiveMin_zero_euclideanUnitBall`,
  `ZLattice.successiveMin_zero_euclideanUnitBall_le_norm`,
  `ZLattice.successiveMin_zero_euclideanUnitBall_le_two_mul_gh`,
  `ZLattice.exists_nonzero_mem_norm_le_two_mul_gh`,
  `ZLattice.successiveMin_zero_euclideanUnitBall_le_sqrt_mul_covolume`,
  `ZLattice.exists_nonzero_mem_norm_le_sqrt_mul_covolume`.
- **Matrix column lattices and rectangular Minkowski bounds**: `Matrix.euclideanColLattice`,
  `Matrix.euclideanColLattice_def`, `Matrix.mem_euclideanColLattice_iff`,
  `Matrix.mem_euclideanColLattice_iff_ofLp_mem_colLattice`,
  `Matrix.discreteTopology_euclideanColLattice`, `Matrix.isZLattice_euclideanColLattice`,
  `Matrix.covolume_euclideanColLattice`,
  `Matrix.exists_nonzero_mem_euclideanColLattice_norm_le_two_mul_gh`,
  `Matrix.exists_nonzero_mem_euclideanColLattice_norm_le_sqrt_mul_abs_det`,
  `Matrix.euclideanColIso`, `Matrix.euclideanColIsoLattice`,
  `Matrix.instDiscreteTopologyEuclideanColIsoLattice`,
  `Matrix.instIsZLatticeEuclideanColIsoLattice`,
  `Matrix.mem_euclideanColLattice_iff_exists_euclideanColIso`,
  `Matrix.covolume_euclideanColIsoLattice`, `Matrix.det_transpose_mul_self_pos`,
  `Matrix.exists_nonzero_int_norm_mulVec_le_two_mul_gh`,
  `Matrix.exists_nonzero_int_norm_mulVec_le_sqrt_mul_sqrt_det`.
- **Sylvester determinant and bordered-diagonal Gram matrices**:
  `Matrix.det_diagonal_add_vecMulVec`, `Matrix.det_diagonal_sq_add_vecMulVec`,
  `Matrix.borderedDiagonal`, `Matrix.borderedDiagonal_def`, `Matrix.borderedDiagonal_zero`,
  `Matrix.borderedDiagonal_succ`, `Matrix.borderedDiagonal_mulVec_zero`,
  `Matrix.borderedDiagonal_mulVec_succ`, `Matrix.norm_sq_toLp_borderedDiagonal_mulVec`,
  `Matrix.transpose_mul_borderedDiagonal`, `Matrix.linearIndependent_col_borderedDiagonal`,
  `Matrix.det_transpose_mul_borderedDiagonal`, `Matrix.det_transpose_mul_borderedDiagonal_pos`,
  `Matrix.sqrt_det_transpose_mul_borderedDiagonal`.
- **Standard integer lattice sharpness witness**: `Matrix.covolume_euclideanColLattice_one`,
  `Matrix.successiveMin_zero_euclideanColLattice_one`.
-/

public section

open MeasureTheory Module Set Submodule
open scoped Matrix Pointwise RealInnerProductSpace Topology

/-! ## Euclidean Unit Ball Convex Body and Volume Bounds -/

namespace ConvexBody

/-- The closed Euclidean unit ball $\overline{B}(0, 1) \subseteq \mathbb{R}^d$, bundled as a
convex body in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def euclideanUnitBall (d : ℕ) : ConvexBody (EuclideanSpace ℝ (Fin d)) where
  carrier := Metric.closedBall 0 1
  convex' := convex_closedBall 0 1
  isCompact' := isCompact_closedBall 0 1
  nonempty' := Metric.nonempty_closedBall.mpr zero_le_one

/-- Definitional unfolding of `ConvexBody.euclideanUnitBall`. -/
theorem euclideanUnitBall_def (d : ℕ) :
    euclideanUnitBall d = ⟨Metric.closedBall 0 1, convex_closedBall 0 1,
      isCompact_closedBall 0 1, Metric.nonempty_closedBall.mpr zero_le_one⟩ := (rfl)

/-- The underlying set of `ConvexBody.euclideanUnitBall d` is `Metric.closedBall 0 1`. -/
@[simp, grind =]
theorem coe_euclideanUnitBall (d : ℕ) :
    (euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) = Metric.closedBall 0 1 := (rfl)

/-- Membership in `ConvexBody.euclideanUnitBall d` is equivalent to `‖x‖ ≤ 1`. -/
@[simp, grind =]
theorem mem_euclideanUnitBall {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclideanUnitBall d ↔ ‖x‖ ≤ 1 := by
  change x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ↔ ‖x‖ ≤ 1
  rw [Metric.mem_closedBall, dist_zero_right]

/-- The Euclidean unit ball is symmetric about the origin. -/
theorem neg_mem_euclideanUnitBall {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ euclideanUnitBall d) : -x ∈ euclideanUnitBall d := by
  rw [mem_euclideanUnitBall, norm_neg]
  exact mem_euclideanUnitBall.mp hx

/-- The origin lies in the interior of the Euclidean unit ball. -/
theorem zero_mem_interior_euclideanUnitBall (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [coe_euclideanUnitBall]
  exact mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall,
    Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩

/-- The Minkowski gauge of the Euclidean unit ball is the Euclidean norm. -/
theorem gauge_euclideanUnitBall {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    gauge (euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) x = ‖x‖ := by
  rw [coe_euclideanUnitBall, gauge_closedBall zero_le_one, div_one]

/-- Exact Lebesgue volume of the closed Euclidean unit ball in `EuclideanSpace ℝ (Fin d)`:
$\mathrm{vol}(\overline{B}_d(0, 1)) = \pi^{d/2} / \Gamma(d/2 + 1)$. -/
theorem volume_real_euclideanUnitBall (d : ℕ) :
    volume.real (euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) =
      Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by
  rw [coe_euclideanUnitBall, measureReal_def]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ by
        rw [Metric.mem_closedBall, Subsingleton.elim x 0, dist_self]
        exact zero_le_one
    have hvol : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
      have hpre := (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
        (s := (Set.univ : Set (EuclideanSpace ℝ (Fin 0)))) MeasurableSet.univ.nullMeasurableSet
      rw [Set.preimage_univ] at hpre
      rw [← hpre, show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ ↦ Set.univ) by simp,
        MeasureTheory.volume_pi, Measure.pi_pi]
      simp
    simp [hball, hvol]
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    rw [EuclideanSpace.volume_closedBall]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    have hpow : √Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg,
        one_div_mul_eq_div]
    rw [hpow, ENNReal.toReal_ofReal]
    exact div_nonneg (Real.rpow_nonneg Real.pi_nonneg _)
      (Real.Gamma_pos_of_pos (by positivity)).le

/-- The Euclidean unit ball has strictly positive Lebesgue volume in every dimension. -/
theorem volume_real_euclideanUnitBall_pos (d : ℕ) :
    0 < volume.real (euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [volume_real_euclideanUnitBall]
  exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))

/-- Inscribed-cube volume lower bound for the Euclidean unit ball:
$(2 / \sqrt{d})^d \le \mathrm{vol}(\overline{B}_d(0, 1))$. -/
theorem two_div_sqrt_pow_le_volume_real_euclideanUnitBall (d : ℕ) :
    (2 / Real.sqrt d) ^ d ≤
      volume.real (euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [volume_real_euclideanUnitBall]
    simp
  · set r : ℝ := 1 / Real.sqrt d
    have hr : 0 < r := by positivity
    set box : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Icc (-r) r
    set Q : Set (EuclideanSpace ℝ (Fin d)) := WithLp.ofLp ⁻¹' box
    have hsub : Q ⊆ (euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) := by
      intro x hx
      rw [coe_euclideanUnitBall, Metric.mem_closedBall, dist_zero_right]
      have hcoord : ∀ i : Fin d, ‖x i‖ ^ 2 ≤ (d : ℝ)⁻¹ := by
        intro i
        have hi : x i ∈ Set.Icc (-r) r := hx i (Set.mem_univ i)
        have habs : |x i| ≤ r := abs_le.mpr hi
        calc ‖x i‖ ^ 2 = |x i| ^ 2 := by rw [Real.norm_eq_abs]
          _ ≤ r ^ 2 := by nlinarith [abs_nonneg (x i), hr]
          _ = (d : ℝ)⁻¹ := by
            rw [show r = (Real.sqrt d)⁻¹ by simp [r], inv_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      have hsum : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ 1 := by
        calc ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ∑ _ : Fin d, (d : ℝ)⁻¹ :=
              Finset.sum_le_sum fun i _ ↦ hcoord i
          _ = (d : ℝ) * (d : ℝ)⁻¹ := by simp
          _ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd.ne')
      rw [EuclideanSpace.norm_eq]
      exact (Real.sqrt_le_sqrt hsum).trans_eq Real.sqrt_one
    have hQvol : volume Q = ENNReal.ofReal ((2 / Real.sqrt d) ^ d) := by
      have hbox_meas : MeasurableSet box :=
        MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
      have hQ_meas : MeasurableSet Q :=
        hbox_meas.preimage (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable
      have hpre := (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
        (s := Q) hQ_meas.nullMeasurableSet
      have hpre_eq : WithLp.toLp 2 ⁻¹' Q = box := rfl
      rw [hpre_eq] at hpre
      rw [← hpre, MeasureTheory.volume_pi, Measure.pi_pi]
      simp only [Real.volume_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by positivity)]
      congr 2
      simp only [r]
      ring
    have hle : volume Q ≤ volume (euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) :=
      measure_mono hsub
    have htop : volume (euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ :=
      (euclideanUnitBall d).isCompact.measure_lt_top.ne
    have hreal := ENNReal.toReal_mono htop hle
    rw [hQvol, ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at hreal
    exact hreal

end ConvexBody

/-! ## Unconditional Minkowski's First Theorem in Euclidean Space -/

namespace ZLattice

section EuclideanMinkowski

variable {d : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
  [DiscreteTopology L] [IsZLattice ℝ L]

/-- Attainment of the first Euclidean successive minimum: a full discrete lattice in
`EuclideanSpace ℝ (Fin d)` (`0 < d`) contains a nonzero vector of norm equal to
`ZLattice.successiveMin L (ConvexBody.euclideanUnitBall d) 0`. -/
theorem exists_norm_eq_successiveMin_zero_euclideanUnitBall (hd : 0 < d) :
    ∃ v ∈ L, v ≠ 0 ∧
      ‖v‖ = successiveMin L (ConvexBody.euclideanUnitBall d) ⟨0, by simpa using hd⟩ := by
  obtain ⟨a, ha, haL⟩ := exists_linearIndependent_gauge_eq_successiveMin L
    (ConvexBody.zero_mem_interior_euclideanUnitBall d)
  refine ⟨a ⟨0, by simpa using hd⟩, (haL _).1, ha.ne_zero _, ?_⟩
  rw [← ConvexBody.gauge_euclideanUnitBall, (haL _).2]

/-- Every nonzero vector in a full discrete lattice in `EuclideanSpace ℝ (Fin d)` has Euclidean
norm at least the first successive minimum. -/
theorem successiveMin_zero_euclideanUnitBall_le_norm (hd : 0 < d)
    {v : EuclideanSpace ℝ (Fin d)} (hvL : v ∈ L) (hv0 : v ≠ 0) :
    successiveMin L (ConvexBody.euclideanUnitBall d) ⟨0, by simpa using hd⟩ ≤ ‖v‖ := by
  have hmem : v ∈ ‖v‖ • (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [← ConvexBody.gauge_le_iff_mem_smul (ConvexBody.zero_mem_interior_euclideanUnitBall d)
      (norm_pos_iff.mpr hv0), ConvexBody.gauge_euclideanUnitBall]
  exact (successiveMin_zero_le_iff L (ConvexBody.zero_mem_interior_euclideanUnitBall d)
    (by simpa using hd) (norm_nonneg v)).mpr ⟨v, hvL, hv0, hmem⟩

/-- **Sharp ball-volume Minkowski's first theorem**: for any full discrete lattice `L` in
`EuclideanSpace ℝ (Fin d)` (`0 < d`), the first Euclidean successive minimum satisfies
$\lambda_1(L) \le 2 \cdot \mathrm{vol}(B_d)^{-1/d} \cdot \mathrm{covol}(L)^{1/d}$. -/
theorem successiveMin_zero_euclideanUnitBall_le_two_mul_gh (hd : 0 < d) :
    successiveMin L (ConvexBody.euclideanUnitBall d) ⟨0, by simpa using hd⟩ ≤
      2 * (volume.real (ConvexBody.euclideanUnitBall d :
          Set (EuclideanSpace ℝ (Fin d)))) ^ (-(1 : ℝ) / d) *
        (covolume L volume) ^ ((1 : ℝ) / d) := by
  set B := ConvexBody.euclideanUnitBall d
  set lam := successiveMin L B ⟨0, by simpa using hd⟩
  set V := volume.real (B : Set (EuclideanSpace ℝ (Fin d)))
  set C := covolume L volume
  have hV : 0 < V := ConvexBody.volume_real_euclideanUnitBall_pos d
  have hC : 0 < C := covolume_pos L volume
  have hlam : 0 ≤ lam := successiveMin_nonneg L B _
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hmink := successiveMin_pow_mul_measureReal_le_two_pow_mul_covolume L volume
    (K := B) (fun _ hx ↦ ConvexBody.neg_mem_euclideanUnitBall hx) (by simpa using hd)
  simp only [finrank_euclideanSpace_fin] at hmink
  have hpow : lam ^ d ≤ 2 ^ d * (V⁻¹ * C) := by
    rw [mul_comm V⁻¹ C, ← div_eq_mul_inv, mul_div_assoc', le_div_iff₀ hV]
    exact hmink
  have hrpow := Real.rpow_le_rpow (pow_nonneg hlam d) hpow (by positivity : (0 : ℝ) ≤ (1 : ℝ) / d)
  rw [← Real.rpow_natCast lam d, ← Real.rpow_mul hlam, mul_one_div_cancel hdR, Real.rpow_one]
    at hrpow
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (inv_nonneg.mpr hV.le) hC.le,
    ← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_one_div_cancel hdR, Real.rpow_one,
    Real.inv_rpow hV.le, ← Real.rpow_neg hV.le, ← neg_div, ← mul_assoc] at hrpow
  exact hrpow

/-- Existential ball-volume form of Minkowski's first theorem in `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_nonzero_mem_norm_le_two_mul_gh (hd : 0 < d) :
    ∃ v ∈ L, v ≠ 0 ∧
      ‖v‖ ≤ 2 * (volume.real (ConvexBody.euclideanUnitBall d :
          Set (EuclideanSpace ℝ (Fin d)))) ^ (-(1 : ℝ) / d) *
        (covolume L volume) ^ ((1 : ℝ) / d) := by
  obtain ⟨v, hvL, hv0, hnorm⟩ := exists_norm_eq_successiveMin_zero_euclideanUnitBall L hd
  exact ⟨v, hvL, hv0, hnorm.le.trans (successiveMin_zero_euclideanUnitBall_le_two_mul_gh L hd)⟩

/-- **Classical $\sqrt{d}$ Minkowski's first theorem**: for any full discrete lattice `L` in
`EuclideanSpace ℝ (Fin d)` (`0 < d`), the first Euclidean successive minimum satisfies
$\lambda_1(L) \le \sqrt{d} \cdot \mathrm{covol}(L)^{1/d}$. -/
theorem successiveMin_zero_euclideanUnitBall_le_sqrt_mul_covolume (hd : 0 < d) :
    successiveMin L (ConvexBody.euclideanUnitBall d) ⟨0, by simpa using hd⟩ ≤
      Real.sqrt d * (covolume L volume) ^ ((1 : ℝ) / d) := by
  set V := volume.real (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d)))
  have hC : 0 ≤ (covolume L volume) ^ ((1 : ℝ) / d) :=
    Real.rpow_nonneg (covolume_pos L volume).le _
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hcube : (2 / Real.sqrt d) ^ d ≤ V :=
    ConvexBody.two_div_sqrt_pow_le_volume_real_euclideanUnitBall d
  have hpos : 0 < (2 / Real.sqrt d) ^ d := by positivity
  have hvol_le : V ^ (-(1 : ℝ) / d) ≤ Real.sqrt d / 2 := by
    have h1 := Real.rpow_le_rpow_of_nonpos (z := -(1 : ℝ) / d) hpos hcube
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg d))
    have h2 : ((2 / Real.sqrt d) ^ d) ^ (-(1 : ℝ) / d) = Real.sqrt d / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt d)]
      have hexp : (d : ℝ) * (-(1 : ℝ) / d) = -1 := by field_simp [hdR]
      rw [hexp, Real.rpow_neg_one, inv_div]
    exact h1.trans_eq h2
  calc successiveMin L (ConvexBody.euclideanUnitBall d) ⟨0, by simpa using hd⟩
      ≤ 2 * V ^ (-(1 : ℝ) / d) * (covolume L volume) ^ ((1 : ℝ) / d) :=
        successiveMin_zero_euclideanUnitBall_le_two_mul_gh L hd
    _ ≤ 2 * (Real.sqrt d / 2) * (covolume L volume) ^ ((1 : ℝ) / d) := by gcongr
    _ = Real.sqrt d * (covolume L volume) ^ ((1 : ℝ) / d) := by ring

/-- Existential $\sqrt{d}$ form of Minkowski's first theorem in `EuclideanSpace ℝ (Fin d)`:
every full discrete lattice `L` in $\mathbb{R}^d$ (`0 < d`) contains a nonzero vector `v` with
$\|v\| \le \sqrt{d} \cdot \mathrm{covol}(L)^{1/d}$. -/
theorem exists_nonzero_mem_norm_le_sqrt_mul_covolume (hd : 0 < d) :
    ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ ≤ Real.sqrt d * (covolume L volume) ^ ((1 : ℝ) / d) := by
  obtain ⟨v, hvL, hv0, hnorm⟩ := exists_norm_eq_successiveMin_zero_euclideanUnitBall L hd
  exact ⟨v, hvL, hv0,
    hnorm.le.trans (successiveMin_zero_euclideanUnitBall_le_sqrt_mul_covolume L hd)⟩

end EuclideanMinkowski

end ZLattice

/-! ## Euclidean Column Lattices and Full-Column-Rank Matrix Minkowski Bounds -/

namespace Matrix

/-- The `ℤ`-submodule of `EuclideanSpace ℝ (Fin m)` generated by the columns of a real matrix
`B : Matrix (Fin m) (Fin n) ℝ`. -/
def euclideanColLattice {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin m)) :=
  Submodule.span ℤ (Set.range fun j : Fin n ↦ WithLp.toLp 2 (B.col j))

/-- Definitional unfolding of `Matrix.euclideanColLattice`. -/
theorem euclideanColLattice_def {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    B.euclideanColLattice =
      Submodule.span ℤ (Set.range fun j : Fin n ↦ WithLp.toLp 2 (B.col j)) := (rfl)

/-- Membership in `B.euclideanColLattice` as an integer matrix-vector product. -/
@[simp, grind =]
theorem mem_euclideanColLattice_iff {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    x ∈ B.euclideanColLattice ↔ ∃ z : Fin n → ℤ, WithLp.toLp 2 (B *ᵥ fun j ↦ (z j : ℝ)) = x := by
  rw [euclideanColLattice_def, Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun z ↦ ?_
  have hsum : ∑ j : Fin n, z j • WithLp.toLp 2 (B.col j) =
      WithLp.toLp 2 (B *ᵥ fun j ↦ (z j : ℝ)) := by
    ext i
    simp [mulVec, dotProduct, mul_comm]
  rw [hsum]

/-- Bridge between `Matrix.euclideanColLattice` in `EuclideanSpace ℝ (Fin m)` and
`Matrix.colLattice` in `Fin m → ℝ`. -/
theorem mem_euclideanColLattice_iff_ofLp_mem_colLattice {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    x ∈ B.euclideanColLattice ↔ WithLp.ofLp x ∈ B.colLattice := by
  rw [mem_euclideanColLattice_iff, mem_colLattice_iff]
  exact exists_congr fun z ↦ ⟨fun h ↦ by rw [← h], fun h ↦ by ext i; exact congrFun h i⟩

/-- Auxiliary helper: the Gram matrix of `fun j ↦ WithLp.toLp 2 (B.col j)` equals `Bᵀ * B`. -/
private lemma gram_toLp_col_eq_transpose_mul {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.gram ℝ (fun j : Fin n ↦ WithLp.toLp 2 (B.col j)) = Bᵀ * B := by
  ext i j
  rw [Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
  simp [dotProduct, mul_comm]

/-- Auxiliary helper: `WithLp.toLp 2 ∘ B.col` is `ℝ`-linearly independent whenever `B.col` is. -/
private lemma linearIndependent_toLp_col {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : LinearIndependent ℝ B.col) :
    LinearIndependent ℝ (fun j : Fin n ↦ WithLp.toLp 2 (B.col j)) :=
  hB.map' (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap (LinearEquiv.ker _)

/-- Auxiliary basis of `EuclideanSpace ℝ (Fin d)` formed by the columns of an invertible square
matrix `B`. -/
private noncomputable def euclideanColBasis {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  basisOfLinearIndependentOfCardEqFinrank' (fun j ↦ WithLp.toLp 2 (B.col j))
    (linearIndependent_toLp_col (linearIndependent_cols_of_det_ne_zero hB))
    (by simp)

private lemma euclideanColBasis_apply {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (j : Fin d) : euclideanColBasis hB j = WithLp.toLp 2 (B.col j) := by
  simp [euclideanColBasis]

private lemma euclideanColLattice_eq_span_basis {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) :
    B.euclideanColLattice = Submodule.span ℤ (Set.range (euclideanColBasis hB)) := by
  rw [euclideanColLattice_def]
  congr 1
  ext x
  simp [euclideanColBasis_apply]

/-- The Euclidean column lattice of an invertible square real matrix is discrete. -/
theorem discreteTopology_euclideanColLattice {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) : DiscreteTopology B.euclideanColLattice := by
  rw [euclideanColLattice_eq_span_basis hB]
  infer_instance

/-- The Euclidean column lattice of an invertible square real matrix is a full `ℤ`-lattice in
`EuclideanSpace ℝ (Fin d)`. -/
theorem isZLattice_euclideanColLattice {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) [DiscreteTopology B.euclideanColLattice] :
    IsZLattice ℝ B.euclideanColLattice := by
  refine ⟨?_⟩
  rw [euclideanColLattice_eq_span_basis hB]
  exact ZSpan.span_top (euclideanColBasis hB)

/-- The covolume of the Euclidean column lattice of an invertible square real matrix `B` equals
`|B.det|`. -/
theorem covolume_euclideanColLattice {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) : ZLattice.covolume B.euclideanColLattice volume = |B.det| := by
  have : DiscreteTopology B.euclideanColLattice := discreteTopology_euclideanColLattice hB
  have : IsZLattice ℝ B.euclideanColLattice := isZLattice_euclideanColLattice hB
  have hsq : ZLattice.covolume B.euclideanColLattice volume ^ 2 = |B.det| ^ 2 := by
    rw [euclideanColLattice_eq_span_basis hB, ZLattice.covolume_span_sq_eq_det_gram]
    have hfn : (⇑(euclideanColBasis hB)) = fun j : Fin d ↦ WithLp.toLp 2 (B.col j) :=
      funext (euclideanColBasis_apply hB)
    rw [hfn, gram_toLp_col_eq_transpose_mul, det_mul, det_transpose, ← sq, sq_abs]
  exact (pow_left_inj₀ (ZLattice.covolume_pos B.euclideanColLattice volume).le (abs_nonneg _)
    two_ne_zero).mp hsq

/-- Sharp ball-volume Minkowski's first theorem for the Euclidean column lattice of an invertible
square real matrix `B`. -/
theorem exists_nonzero_mem_euclideanColLattice_norm_le_two_mul_gh {d : ℕ} (hd : 0 < d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    ∃ v ∈ B.euclideanColLattice, v ≠ 0 ∧
      ‖v‖ ≤ 2 * (volume.real (ConvexBody.euclideanUnitBall d :
          Set (EuclideanSpace ℝ (Fin d)))) ^ (-(1 : ℝ) / d) * |B.det| ^ ((1 : ℝ) / d) := by
  have : DiscreteTopology B.euclideanColLattice := discreteTopology_euclideanColLattice hB
  have : IsZLattice ℝ B.euclideanColLattice := isZLattice_euclideanColLattice hB
  simpa only [covolume_euclideanColLattice hB] using
    ZLattice.exists_nonzero_mem_norm_le_two_mul_gh B.euclideanColLattice hd

/-- Classical $\sqrt{d}$ Minkowski's first theorem for the Euclidean column lattice of an
invertible square real matrix `B`. -/
theorem exists_nonzero_mem_euclideanColLattice_norm_le_sqrt_mul_abs_det {d : ℕ} (hd : 0 < d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    ∃ v ∈ B.euclideanColLattice, v ≠ 0 ∧ ‖v‖ ≤ Real.sqrt d * |B.det| ^ ((1 : ℝ) / d) := by
  have : DiscreteTopology B.euclideanColLattice := discreteTopology_euclideanColLattice hB
  have : IsZLattice ℝ B.euclideanColLattice := isZLattice_euclideanColLattice hB
  simpa only [covolume_euclideanColLattice hB] using
    ZLattice.exists_nonzero_mem_norm_le_sqrt_mul_covolume B.euclideanColLattice hd

/-! ### Isometric Embedding of Full-Column-Rank Rectangular Matrix Lattices -/

section RectangularLattice

private noncomputable def colSpanOrthonormalEquiv {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : LinearIndependent ℝ B.col) :
    Submodule.span ℝ (Set.range fun j : Fin n ↦ WithLp.toLp 2 (B.col j)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n) :=
  let bW := Basis.span (linearIndependent_toLp_col hB)
  have hfin : finrank ℝ (Submodule.span ℝ (Set.range fun j : Fin n ↦ WithLp.toLp 2 (B.col j))) =
      n := by
    rw [finrank_eq_card_basis bW, Fintype.card_fin]
  ((stdOrthonormalBasis ℝ _).reindex (finCongr hfin)).repr

private noncomputable def colIsoBasis {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : LinearIndependent ℝ B.col) : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (Basis.span (linearIndependent_toLp_col hB)).map (colSpanOrthonormalEquiv hB).toLinearEquiv

/-- Isometric linear embedding of `EuclideanSpace ℝ (Fin n)` onto the real column space of a
full-column-rank matrix `B : Matrix (Fin m) (Fin n) ℝ`. -/
noncomputable def euclideanColIso {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : LinearIndependent ℝ B.col) :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  (Submodule.span ℝ (Set.range fun j : Fin n ↦ WithLp.toLp 2 (B.col j))).subtypeₗᵢ.comp
    (colSpanOrthonormalEquiv hB).symm.toLinearIsometry

/-- The full-rank lattice in `EuclideanSpace ℝ (Fin n)` isometric via `Matrix.euclideanColIso` to
`B.euclideanColLattice` for a full-column-rank matrix `B : Matrix (Fin m) (Fin n) ℝ`. -/
noncomputable def euclideanColIsoLattice {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : LinearIndependent ℝ B.col) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (colIsoBasis hB))

/-- `Matrix.euclideanColIsoLattice` is discrete. -/
instance instDiscreteTopologyEuclideanColIsoLattice {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : LinearIndependent ℝ B.col) : DiscreteTopology (euclideanColIsoLattice hB) := by
  unfold euclideanColIsoLattice
  infer_instance

/-- `Matrix.euclideanColIsoLattice` is a full `ℤ`-lattice in `EuclideanSpace ℝ (Fin n)`. -/
instance instIsZLatticeEuclideanColIsoLattice {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : LinearIndependent ℝ B.col) : IsZLattice ℝ (euclideanColIsoLattice hB) :=
  ⟨ZSpan.span_top (colIsoBasis hB)⟩

private lemma euclideanColIso_colIsoBasis {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : LinearIndependent ℝ B.col) (j : Fin n) :
    euclideanColIso hB (colIsoBasis hB j) = WithLp.toLp 2 (B.col j) := by
  change (((colSpanOrthonormalEquiv hB).symm
      ((colSpanOrthonormalEquiv hB) (Basis.span (linearIndependent_toLp_col hB) j)) :
      Submodule.span ℝ (Set.range fun j : Fin n ↦ WithLp.toLp 2 (B.col j))) :
      EuclideanSpace ℝ (Fin m)) = WithLp.toLp 2 (B.col j)
  rw [(colSpanOrthonormalEquiv hB).symm_apply_apply]
  exact congrArg Subtype.val (Basis.span_apply (linearIndependent_toLp_col hB) j)

private lemma euclideanColIso_sum_colIsoBasis {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : LinearIndependent ℝ B.col) (z : Fin n → ℤ) :
    euclideanColIso hB (∑ j : Fin n, z j • colIsoBasis hB j) =
      WithLp.toLp 2 (B *ᵥ fun j ↦ (z j : ℝ)) := by
  rw [map_sum]
  simp only [map_zsmul, euclideanColIso_colIsoBasis]
  ext i
  simp [mulVec, dotProduct, mul_comm]

/-- `Matrix.euclideanColIso hB` maps `Matrix.euclideanColIsoLattice hB` bijectively onto
`B.euclideanColLattice`. -/
theorem mem_euclideanColLattice_iff_exists_euclideanColIso {m n : ℕ}
    {B : Matrix (Fin m) (Fin n) ℝ} (hB : LinearIndependent ℝ B.col)
    (x : EuclideanSpace ℝ (Fin m)) :
    x ∈ B.euclideanColLattice ↔
      ∃ w ∈ euclideanColIsoLattice hB, euclideanColIso hB w = x := by
  rw [mem_euclideanColLattice_iff]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨∑ j : Fin n, z j • colIsoBasis hB j, ?_, euclideanColIso_sum_colIsoBasis hB z⟩
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hw
    exact ⟨z, by rw [← hz, euclideanColIso_sum_colIsoBasis hB z]⟩

/-- The covolume of `Matrix.euclideanColIsoLattice hB` equals $\sqrt{\det(B^\top B)}$. -/
theorem covolume_euclideanColIsoLattice {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : LinearIndependent ℝ B.col) :
    ZLattice.covolume (euclideanColIsoLattice hB) volume = Real.sqrt (Bᵀ * B).det := by
  have hgram : Matrix.gram ℝ (colIsoBasis hB) = Bᵀ * B := by
    ext i j
    have hi : ((Basis.span (linearIndependent_toLp_col hB) i :
        Submodule.span ℝ (Set.range fun k : Fin n ↦ WithLp.toLp 2 (B.col k))) :
        EuclideanSpace ℝ (Fin m)) = WithLp.toLp 2 (B.col i) :=
      congrArg Subtype.val (Basis.span_apply (linearIndependent_toLp_col hB) i)
    have hj : ((Basis.span (linearIndependent_toLp_col hB) j :
        Submodule.span ℝ (Set.range fun k : Fin n ↦ WithLp.toLp 2 (B.col k))) :
        EuclideanSpace ℝ (Fin m)) = WithLp.toLp 2 (B.col j) :=
      congrArg Subtype.val (Basis.span_apply (linearIndependent_toLp_col hB) j)
    have hinner : inner ℝ (colIsoBasis hB i) (colIsoBasis hB j) =
        inner ℝ (WithLp.toLp 2 (B.col i)) (WithLp.toLp 2 (B.col j)) := by
      change inner ℝ ((colSpanOrthonormalEquiv hB) (Basis.span (linearIndependent_toLp_col hB) i))
          ((colSpanOrthonormalEquiv hB) (Basis.span (linearIndependent_toLp_col hB) j)) = _
      rw [(colSpanOrthonormalEquiv hB).inner_map_map]
      exact congrArg₂ (inner ℝ) hi hj
    rw [Matrix.gram_apply, hinner]
    simpa [Matrix.gram_apply] using congrFun (congrFun (gram_toLp_col_eq_transpose_mul B) i) j
  have hsq : ZLattice.covolume (euclideanColIsoLattice hB) volume ^ 2 = (Bᵀ * B).det := by
    unfold euclideanColIsoLattice
    rw [ZLattice.covolume_span_sq_eq_det_gram (colIsoBasis hB), hgram]
  rw [← hsq, Real.sqrt_sq (ZLattice.covolume_pos (euclideanColIsoLattice hB) volume).le]

/-- The Gram matrix `Bᵀ * B` of a real matrix `B` with linearly independent columns has strictly
positive determinant. -/
theorem det_transpose_mul_self_pos {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : LinearIndependent ℝ B.col) : 0 < (Bᵀ * B).det := by
  have hpos : 0 < ZLattice.covolume (euclideanColIsoLattice hB) volume :=
    ZLattice.covolume_pos (euclideanColIsoLattice hB) volume
  rw [covolume_euclideanColIsoLattice hB] at hpos
  exact Real.sqrt_pos.mp hpos

private lemma exists_nonzero_int_norm_mulVec_le_of_iso {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : LinearIndependent ℝ B.col) {r : ℝ}
    (h : ∃ w ∈ euclideanColIsoLattice hB, w ≠ 0 ∧ ‖w‖ ≤ r) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ ‖WithLp.toLp 2 (B *ᵥ fun j ↦ (z j : ℝ))‖ ≤ r := by
  obtain ⟨w, hwL, hw0, hnorm⟩ := h
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hwL
  have hfw : euclideanColIso hB w = WithLp.toLp 2 (B *ᵥ fun j ↦ (z j : ℝ)) := by
    rw [← hz, euclideanColIso_sum_colIsoBasis hB z]
  have hz0 : z ≠ 0 := fun h0 ↦ hw0 (by rw [← hz, h0]; simp)
  exact ⟨z, hz0, by rw [← hfw, (euclideanColIso hB).norm_map]; exact hnorm⟩

/-- Sharp ball-volume Minkowski's first theorem for any full-column-rank rectangular real matrix
`B : Matrix (Fin m) (Fin n) ℝ` (`0 < n`): there exists a nonzero integer vector `z : Fin n → ℤ`
with $\|B z\|_2 \le 2 \cdot \mathrm{vol}(B_n)^{-1/n} \cdot (\sqrt{\det(B^\top B)})^{1/n}$. -/
theorem exists_nonzero_int_norm_mulVec_le_two_mul_gh {m n : ℕ} (hn : 0 < n)
    {B : Matrix (Fin m) (Fin n) ℝ} (hB : LinearIndependent ℝ B.col) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧
      ‖WithLp.toLp 2 (B *ᵥ fun j ↦ (z j : ℝ))‖ ≤
        2 * (volume.real (ConvexBody.euclideanUnitBall n :
            Set (EuclideanSpace ℝ (Fin n)))) ^ (-(1 : ℝ) / n) *
          (Real.sqrt (Bᵀ * B).det) ^ ((1 : ℝ) / n) :=
  exists_nonzero_int_norm_mulVec_le_of_iso hB <| by
    simpa only [covolume_euclideanColIsoLattice hB] using
      ZLattice.exists_nonzero_mem_norm_le_two_mul_gh (euclideanColIsoLattice hB) hn

/-- Classical $\sqrt{n}$ Minkowski's first theorem for any full-column-rank rectangular real matrix
`B : Matrix (Fin m) (Fin n) ℝ` (`0 < n`): there exists a nonzero integer vector `z : Fin n → ℤ`
with $\|B z\|_2 \le \sqrt{n} \cdot (\sqrt{\det(B^\top B)})^{1/n}$. -/
theorem exists_nonzero_int_norm_mulVec_le_sqrt_mul_sqrt_det {m n : ℕ} (hn : 0 < n)
    {B : Matrix (Fin m) (Fin n) ℝ} (hB : LinearIndependent ℝ B.col) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧
      ‖WithLp.toLp 2 (B *ᵥ fun j ↦ (z j : ℝ))‖ ≤
        Real.sqrt n * (Real.sqrt (Bᵀ * B).det) ^ ((1 : ℝ) / n) :=
  exists_nonzero_int_norm_mulVec_le_of_iso hB <| by
    simpa only [covolume_euclideanColIsoLattice hB] using
      ZLattice.exists_nonzero_mem_norm_le_sqrt_mul_covolume (euclideanColIsoLattice hB) hn

end RectangularLattice

/-! ## Sylvester Determinant Identity and Bordered-Diagonal Gram Matrices -/

section SylvesterDeterminant

/-- Determinant of a nonsingular diagonal matrix plus a rank-one perturbation:
$\det(\mathrm{diag}(d) + u v^\top) = (\prod_i d_i) (1 + \sum_i v_i u_i / d_i)$. -/
theorem det_diagonal_add_vecMulVec {R α : Type*} [Field R] [Fintype α] [DecidableEq α]
    (d u v : α → R) (hd : ∀ i, d i ≠ 0) :
    (diagonal d + vecMulVec u v).det = (∏ i, d i) * (1 + ∑ i, v i * u i / d i) := by
  have hfac : diagonal d + vecMulVec u v =
      diagonal d * (1 + vecMulVec (fun i ↦ u i / d i) v) := by
    ext i j
    rw [Matrix.add_apply, diagonal_mul, Matrix.add_apply, Matrix.one_apply, vecMulVec_apply,
      vecMulVec_apply, mul_add, ← mul_assoc, mul_div_cancel₀ _ (hd i)]
    by_cases hij : i = j <;> simp [hij]
  rw [hfac, det_mul, det_diagonal, det_one_add_vecMulVec, dotProduct_comm]
  congr 2
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_div_assoc]

/-- Symmetric squared-diagonal specialization of `Matrix.det_diagonal_add_vecMulVec`:
$\det(\mathrm{diag}(w_i^2) + u u^\top) = (\prod_i w_i^2) (1 + \sum_i (u_i / w_i)^2)$. -/
theorem det_diagonal_sq_add_vecMulVec {R α : Type*} [Field R] [Fintype α] [DecidableEq α]
    (w u : α → R) (hw : ∀ i, w i ≠ 0) :
    (diagonal (fun i ↦ w i ^ 2) + vecMulVec u u).det =
      (∏ i, w i ^ 2) * (1 + ∑ i, (u i / w i) ^ 2) := by
  rw [det_diagonal_add_vecMulVec _ _ _ (fun i ↦ pow_ne_zero 2 (hw i))]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_pow, sq, sq]

/-- The $(n + 1) \times n$ bordered-diagonal matrix whose top row is `a` and whose lower
$n \times n$ block is `Matrix.diagonal w`. -/
def borderedDiagonal {n : ℕ} {R : Type*} [Zero R] (a w : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin n) R :=
  Matrix.of fun i j ↦ Fin.cases (a j) (fun k ↦ if k = j then w j else 0) i

/-- Definitional unfolding of `Matrix.borderedDiagonal`. -/
theorem borderedDiagonal_def {n : ℕ} {R : Type*} [Zero R] (a w : Fin n → R) :
    borderedDiagonal a w =
      Matrix.of fun i j ↦ Fin.cases (a j) (fun k ↦ if k = j then w j else 0) i := (rfl)

/-- The top row of `Matrix.borderedDiagonal a w` is `a`. -/
@[simp, grind =]
theorem borderedDiagonal_zero {n : ℕ} {R : Type*} [Zero R] (a w : Fin n → R) (j : Fin n) :
    borderedDiagonal a w 0 j = a j := (rfl)

/-- The lower $n \times n$ block of `Matrix.borderedDiagonal a w` is `Matrix.diagonal w`. -/
@[simp, grind =]
theorem borderedDiagonal_succ {n : ℕ} {R : Type*} [Zero R] (a w : Fin n → R) (i j : Fin n) :
    borderedDiagonal a w i.succ j = if i = j then w j else 0 := (rfl)

/-- The top coordinate of `borderedDiagonal a w *ᵥ x` is the dot product `a ⬝ᵥ x`. -/
@[simp, grind =]
theorem borderedDiagonal_mulVec_zero {n : ℕ} {R : Type*} [Semiring R] (a w x : Fin n → R) :
    (borderedDiagonal a w *ᵥ x) 0 = a ⬝ᵥ x := by
  simp [mulVec, dotProduct]

/-- The `(i + 1)`-th coordinate of `borderedDiagonal a w *ᵥ x` is `w i * x i`. -/
@[simp, grind =]
theorem borderedDiagonal_mulVec_succ {n : ℕ} {R : Type*} [Semiring R] (a w x : Fin n → R)
    (i : Fin n) : (borderedDiagonal a w *ᵥ x) i.succ = w i * x i := by
  simp [mulVec, dotProduct]

/-- Squared Euclidean norm of a vector in the column space of `borderedDiagonal a w`:
$\|B x\|_2^2 = (a \cdot x)^2 + \sum_i (w_i x_i)^2$. -/
theorem norm_sq_toLp_borderedDiagonal_mulVec {n : ℕ} (a w x : Fin n → ℝ) :
    ‖WithLp.toLp 2 (borderedDiagonal a w *ᵥ x)‖ ^ 2 =
      (a ⬝ᵥ x) ^ 2 + ∑ i : Fin n, (w i * x i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_succ]
  simp only [borderedDiagonal_mulVec_zero, borderedDiagonal_mulVec_succ, Real.norm_eq_abs, sq_abs]

/-- The Gram matrix of `borderedDiagonal a w` is the rank-one perturbation
`Matrix.diagonal (fun i ↦ w i ^ 2) + Matrix.vecMulVec a a`. -/
theorem transpose_mul_borderedDiagonal {n : ℕ} {R : Type*} [CommSemiring R] (a w : Fin n → R) :
    (borderedDiagonal a w)ᵀ * borderedDiagonal a w =
      diagonal (fun i ↦ w i ^ 2) + vecMulVec a a := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, diagonal_apply, vecMulVec_apply]
  simp only [transpose_apply, borderedDiagonal_zero, borderedDiagonal_succ]
  by_cases hij : i = j
  · subst hij
    simp [sq, add_comm]
  · have hsum : ∑ k : Fin n, (if k = i then w i else 0) * (if k = j then w j else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki
        simp [hij]
      · simp [hki]
    rw [hsum, ite_eq_right hij, add_zero, zero_add]

/-- The columns of `borderedDiagonal a w` are linearly independent whenever all diagonal weights
`w i` are nonzero. -/
theorem linearIndependent_col_borderedDiagonal {n : ℕ} {R : Type*} [Field R] (a w : Fin n → R)
    (hw : ∀ i, w i ≠ 0) : LinearIndependent R (borderedDiagonal a w).col := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hi := congrFun hc i.succ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, col_apply,
    borderedDiagonal_succ] at hi
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
  exact (mul_eq_zero.mp hi).resolve_right (hw i)

/-- Exact Gram determinant of `borderedDiagonal a w`:
$\det(B^\top B) = (\prod_i w_i^2) (1 + \sum_i (a_i / w_i)^2)$. -/
theorem det_transpose_mul_borderedDiagonal {n : ℕ} {R : Type*} [Field R] (a w : Fin n → R)
    (hw : ∀ i, w i ≠ 0) :
    ((borderedDiagonal a w)ᵀ * borderedDiagonal a w).det =
      (∏ i, w i ^ 2) * (1 + ∑ i, (a i / w i) ^ 2) := by
  rw [transpose_mul_borderedDiagonal, det_diagonal_sq_add_vecMulVec w a hw]

/-- Strict positivity of the Gram determinant of `borderedDiagonal a w` over `ℝ` when every
weight `w i` is nonzero. -/
theorem det_transpose_mul_borderedDiagonal_pos {n : ℕ} (a w : Fin n → ℝ) (hw : ∀ i, w i ≠ 0) :
    0 < ((borderedDiagonal a w)ᵀ * borderedDiagonal a w).det := by
  rw [det_transpose_mul_borderedDiagonal a w hw]
  exact mul_pos (Finset.prod_pos fun i _ ↦ sq_pos_of_ne_zero (hw i))
    (by linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (a i / w i)])

/-- Exact lattice covolume formula for `borderedDiagonal a w`:
$\sqrt{\det(B^\top B)} = (\prod_i |w_i|) \sqrt{1 + \sum_i (a_i / w_i)^2}$. -/
theorem sqrt_det_transpose_mul_borderedDiagonal {n : ℕ} (a w : Fin n → ℝ) (hw : ∀ i, w i ≠ 0) :
    Real.sqrt ((borderedDiagonal a w)ᵀ * borderedDiagonal a w).det =
      (∏ i, |w i|) * Real.sqrt (1 + ∑ i, (a i / w i) ^ 2) := by
  rw [det_transpose_mul_borderedDiagonal a w hw,
    Real.sqrt_mul (Finset.prod_nonneg fun i _ ↦ sq_nonneg (w i))]
  congr 1
  have hprod : ∏ i : Fin n, w i ^ 2 = (∏ i : Fin n, |w i|) ^ 2 := by
    calc ∏ i : Fin n, w i ^ 2 = ∏ i : Fin n, |w i| ^ 2 :=
          Finset.prod_congr rfl fun i _ ↦ (sq_abs (w i)).symm
      _ = (∏ i : Fin n, |w i|) ^ 2 := Finset.prod_pow _ _ _
  rw [hprod, Real.sqrt_sq (Finset.prod_nonneg fun i _ ↦ abs_nonneg (w i))]

end SylvesterDeterminant

/-! ## Standard Integer Lattice Sharpness Witness -/

section StandardLatticeWitness

/-- The standard integer lattice `ℤ^d` realized as the Euclidean column lattice of the identity
matrix has covolume `1`. -/
theorem covolume_euclideanColLattice_one (d : ℕ) :
    ZLattice.covolume (1 : Matrix (Fin d) (Fin d) ℝ).euclideanColLattice volume = 1 := by
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).det ≠ 0 := by simp
  simpa using covolume_euclideanColLattice h1

/-- The first Euclidean successive minimum of the standard integer lattice `ℤ^d` (`0 < d`) is `1`,
showing sharpness of Minkowski's first theorem in dimension `1`. -/
theorem successiveMin_zero_euclideanColLattice_one {d : ℕ} (hd : 0 < d) :
    ZLattice.successiveMin (1 : Matrix (Fin d) (Fin d) ℝ).euclideanColLattice
      (ConvexBody.euclideanUnitBall d) ⟨0, by simpa using hd⟩ = 1 := by
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).det ≠ 0 := by simp
  have : DiscreteTopology (1 : Matrix (Fin d) (Fin d) ℝ).euclideanColLattice :=
    discreteTopology_euclideanColLattice h1
  have : IsZLattice ℝ (1 : Matrix (Fin d) (Fin d) ℝ).euclideanColLattice :=
    isZLattice_euclideanColLattice h1
  refine le_antisymm ?_ ?_
  · let z₀ : Fin d → ℤ := fun j ↦ if j = ⟨0, hd⟩ then 1 else 0
    let v₀ : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ fun j ↦ (z₀ j : ℝ))
    have hv₀_mem : v₀ ∈ (1 : Matrix (Fin d) (Fin d) ℝ).euclideanColLattice :=
      (mem_euclideanColLattice_iff _ _).mpr ⟨z₀, rfl⟩
    have hv₀_norm : ‖v₀‖ = 1 := by
      have hsq : ‖v₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simp [v₀, z₀, Real.norm_eq_abs]
      nlinarith [norm_nonneg v₀]
    have hv₀_ne : v₀ ≠ 0 := by
      intro h
      rw [h, norm_zero] at hv₀_norm
      norm_num at hv₀_norm
    exact (ZLattice.successiveMin_zero_euclideanUnitBall_le_norm _ hd hv₀_mem hv₀_ne).trans_eq
      hv₀_norm
  · obtain ⟨v, hvL, hv0, hnorm⟩ :=
      ZLattice.exists_norm_eq_successiveMin_zero_euclideanUnitBall
        (1 : Matrix (Fin d) (Fin d) ℝ).euclideanColLattice hd
    obtain ⟨z, rfl⟩ := (mem_euclideanColLattice_iff _ _).mp hvL
    have hz0 : ∃ j : Fin d, z j ≠ 0 := by
      by_contra! hall
      apply hv0
      ext i
      simp [hall]
    obtain ⟨j₀, hj₀⟩ := hz0
    have hj_sq : (1 : ℝ) ≤ (z j₀ : ℝ) ^ 2 := by
      exact_mod_cast (by nlinarith [Int.one_le_abs hj₀, sq_abs (z j₀)] : (1 : ℤ) ≤ z j₀ ^ 2)
    have hnorm_sq :
        1 ≤ ‖WithLp.toLp 2 ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ fun j ↦ (z j : ℝ))‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine hj_sq.trans ?_
      have hterm : (z j₀ : ℝ) ^ 2 =
          ‖((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ fun j ↦ (z j : ℝ)) j₀‖ ^ 2 := by
        simp [Real.norm_eq_abs, sq_abs]
      rw [hterm]
      exact Finset.single_le_sum (f := fun i : Fin d ↦
        ‖((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ fun j ↦ (z j : ℝ)) i‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
    rw [← hnorm]
    nlinarith [norm_nonneg (WithLp.toLp 2 ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ fun j ↦ (z j : ℝ)))]

end StandardLatticeWitness

end Matrix
