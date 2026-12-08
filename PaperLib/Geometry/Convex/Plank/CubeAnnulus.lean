module

public import PaperLib.Geometry.Convex.Plank.Basic
public import PaperLib.MeasureTheory.Integral.PeriodicCube
public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Cube Annuli, $\ell_1$-Norm Diagonal Rigidity, Slab-Cell Obstruction, and Bezdek's Conjecture

Reusable geometry and plank-covering infrastructure for $d$-dimensional cube annuli
$Q \setminus (\delta_p Q)^\circ \subset \mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), where
$Q = [0, 1]^d$ is `MeasureTheory.unitCubeIcc d` and $\delta_p Q$ is the homothetic image of $Q$
about
$p$ with scaling factor $\delta$: $\ell_1$/$\ell_2$ diagonal rigidity (using
`EuclideanSpace.l1Norm`), homothetic and centered cube-annulus geometry/volumes with monotone
containment and hole-overlap bounds, natural coverings (A)/(B) and sharpness above
$\delta = 1 - 1/d$, the slab-cell Bang obstruction, the Bezdek–Smurov–Bogataya–Bogatyi theorem
($\delta \le 1 - 1/\sqrt{d}$), and Bezdek's cube annulus conjecture
(`Convex.BezdekCubeAnnulusConjecture`).

## Main declarations

- `Convex.IsDiagonalVec`, `Convex.l1Norm_le_sqrt_mul_norm`,
  `Convex.l1Norm_eq_sqrt_mul_norm_iff`, `Convex.isDiagonalVec_ones`,
  `Convex.not_isDiagonalVec_single_zero`.
- `Convex.interior_unitCube`, `Convex.homotheticCube`, `Convex.mem_homotheticCube_iff`,
  `Convex.interior_homotheticCube`, `Convex.homotheticCube_subset_unitCube_iff`,
  `Convex.volume_homotheticCube`, `Convex.cubeAnnulus`, `Convex.cubeAnnulus_anti_homothetic`,
  `Convex.exists_homotheticCube_subset_of_le`, `Convex.exists_cubeAnnulus_subset_of_le`,
  `Convex.openCenteredInnerCube`, `Convex.centeredCubeAnnulus`,
  `Convex.volume_centeredCubeAnnulus`, `Convex.volume_real_centeredCubeAnnulus`,
  `Convex.volume_real_centeredCubeAnnulus_inter_homotheticCube_le`.
- `Convex.exists_closedCovers_unitCube_totalWidth_one`,
  `Convex.exists_closedCovers_cubeAnnulus_totalWidth_le`,
  `Convex.exists_closedCovers_cubeAnnulus_totalWidth_lt`,
  `Convex.exists_closedCovers_cubeAnnulus_totalWidth_lt_one_of_gt`,
  `Convex.exists_openCovers_cubeAnnulus_totalWidth_lt_one_of_gt`.
- `Convex.slabCell`, `Convex.not_exists_vadd_bangSet_subset_slabCell`,
  `Convex.diam_coord_image_bangSet`, `Convex.one_sub_lt_sum_abs_coord_of_openCovers_cubeAnnulus`,
  `Convex.mul_one_sub_lt_sum_l1Norm_of_openCovers_cubeAnnulus`,
  `Convex.one_le_totalWidth_of_openCovers_cubeAnnulus_of_le_one_sub_inv_sqrt`,
  `Convex.one_le_totalWidth_of_closedCovers_cubeAnnulus_of_le_one_sub_inv_sqrt`,
  `Convex.totalWidth_nonDiag_le_inv`.
- `Convex.BezdekCubeAnnulusConjectureAt`, `Convex.BezdekCubeAnnulusConjecture`,
  `Convex.bezdekCubeAnnulusConjectureAt_iff_openCovers`, `Convex.bezdekCubeAnnulusConjectureAt_one`,
  `Convex.not_forall_le_totalWidth_of_gt_one_sub_inv`.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace

namespace Convex

/-! ### 1. $\ell_1$-norm and diagonal vectors on `EuclideanSpace ℝ (Fin d)` -/

section L1Diagonal

@[simp] lemma l1Norm_eq_zero_iff {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} :
    EuclideanSpace.l1Norm v = 0 ↔ v = 0 :=
  EuclideanSpace.l1Norm_eq_zero_iff v

lemma abs_apply_le_l1Norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |v i| ≤ EuclideanSpace.l1Norm v := by
  rw [EuclideanSpace.l1Norm_def]
  exact Finset.single_le_sum (f := fun j : Fin d ↦ |v j|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ i)

/-- The Euclidean norm of a vector is bounded above by its $\ell_1$-norm. -/
theorem norm_le_l1Norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ EuclideanSpace.l1Norm v :=
  EuclideanSpace.norm_le_l1Norm v

/-- A vector $v \in \mathbb{R}^d$ is diagonal if all of its coordinates have the same absolute
value. -/
def IsDiagonalVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i j : Fin d, |v i| = |v j|

lemma isDiagonalVec_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    IsDiagonalVec v = (∀ i j : Fin d, |v i| = |v j|) := rfl

@[simp, grind =] lemma isDiagonalVec_iff {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    IsDiagonalVec v ↔ ∀ i j : Fin d, |v i| = |v j| := Iff.rfl

/-- Positive witness: the all-ones vector in `EuclideanSpace ℝ (Fin 2)` is diagonal. -/
theorem isDiagonalVec_ones :
    IsDiagonalVec (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))) := fun _ _ ↦ rfl

/-- Negative witness: the first standard basis vector in `EuclideanSpace ℝ (Fin 2)` is not
diagonal. -/
theorem not_isDiagonalVec_single_zero :
    ¬ IsDiagonalVec (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := fun h ↦ by
  have h01 := h 0 1; simp [EuclideanSpace.single] at h01

private lemma lagrange_l1Norm_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (d : ℝ) * ‖v‖ ^ 2 - EuclideanSpace.l1Norm v ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, (|v i| - |v j|) ^ 2 := by
  have hnorm : ‖v‖ ^ 2 = ∑ i : Fin d, |v i| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs]
  rw [show ∑ i : Fin d, ∑ j : Fin d, (|v i| - |v j|) ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, (|v i| ^ 2 - 2 * (|v i| * |v j|) + |v j| ^ 2) from
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hnorm, EuclideanSpace.l1Norm_def, sq]; ring

/-- Cauchy–Schwarz bound relating the $\ell_1$-norm and Euclidean norm on
`EuclideanSpace ℝ (Fin d)`: $\|v\|_1 \le \sqrt{d} \|v\|$. -/
theorem l1Norm_le_sqrt_mul_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace.l1Norm v ≤ Real.sqrt d * ‖v‖ := by
  have hdiff : 0 ≤ (d : ℝ) * ‖v‖ ^ 2 - EuclideanSpace.l1Norm v ^ 2 := by
    rw [lagrange_l1Norm_sq]; exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsq : EuclideanSpace.l1Norm v ^ 2 ≤ (Real.sqrt d * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; linarith
  nlinarith [EuclideanSpace.l1Norm_nonneg v, mul_nonneg (Real.sqrt_nonneg d) (norm_nonneg v)]

/-- Equality $\|v\|_1 = \sqrt{d}\|v\|$ holds if and only if $v$ is a diagonal vector. -/
theorem l1Norm_eq_sqrt_mul_norm_iff {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace.l1Norm v = Real.sqrt d * ‖v‖ ↔ IsDiagonalVec v := by
  have hnonneg : 0 ≤ Real.sqrt d * ‖v‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  rw [show EuclideanSpace.l1Norm v = Real.sqrt d * ‖v‖ ↔
        (d : ℝ) * ‖v‖ ^ 2 - EuclideanSpace.l1Norm v ^ 2 = 0 from
    ⟨fun h ↦ by rw [h, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), sub_self], fun h ↦ by
      have h' : EuclideanSpace.l1Norm v ^ 2 = (Real.sqrt d * ‖v‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; linarith
      nlinarith [EuclideanSpace.l1Norm_nonneg v, hnonneg]⟩, lagrange_l1Norm_sq,
    show ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, (|v i| - |v j|) ^ 2 = 0 ↔
      ∑ i : Fin d, ∑ j : Fin d, (|v i| - |v j|) ^ 2 = 0) from
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), sq_eq_zero_iff, sub_eq_zero,
    isDiagonalVec_iff]

end L1Diagonal

/-! ### 2. Homothetic cubes, cube annuli, and centered cube collars -/

section CubeAnnulus

private lemma euclideanBox_pi_eq_preimage {d : ℕ} (S : Fin d → Set ℝ) :
    {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ S i} =
      (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹' (Set.univ.pi S) := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]; rfl

private lemma volume_euclideanBox_pi {d : ℕ} {S : Fin d → Set ℝ}
    (hS : ∀ i, MeasurableSet (S i)) :
    volume ({x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ S i}) =
      ∏ i : Fin d, volume (S i) := by
  have hpre : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ S i} =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' (Set.univ.pi S) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]; rfl
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi hS).nullMeasurableSet, volume_pi_pi]

private lemma interior_euclideanBox_pi {d : ℕ} (S : Fin d → Set ℝ) :
    interior ({x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ S i}) =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ interior (S i)} := by
  rw [euclideanBox_pi_eq_preimage,
    ← (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.preimage_interior,
    interior_pi_set Set.finite_univ, ← euclideanBox_pi_eq_preimage]

/-- The interior of the unit cube $[0, 1]^d$ is the open cube $(0, 1)^d$. -/
theorem interior_unitCube (d : ℕ) :
    interior (unitCubeIcc d) = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} := by
  rw [unitCubeIcc_def, interior_euclideanBox_pi]; simp only [interior_Icc]

/-- The homothetic image $\delta_p Q$ of the unit cube $Q = [0, 1]^d$ about center `p` with
scaling factor `δ`. -/
noncomputable def homotheticCube (d : ℕ) (p : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) := AffineMap.homothety p δ '' unitCubeIcc d

lemma homotheticCube_def (d : ℕ) (p : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    homotheticCube d p δ = AffineMap.homothety p δ '' unitCubeIcc d := rfl

private lemma homotheticCube_eq_box_of_nonneg {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    homotheticCube d p δ =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc ((1 - δ) * p i) ((1 - δ) * p i + δ)} := by
  ext x
  simp only [homotheticCube_def, Set.mem_image, mem_unitCubeIcc_iff, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    have hcoord : (AffineMap.homothety p δ y) i = (1 - δ) * p i + δ * y i := by
      simp [AffineMap.homothety_apply]; ring
    rw [hcoord]; rcases hy i with ⟨hy0, hy1⟩; exact ⟨by nlinarith, by nlinarith⟩
  · intro hx; rcases hδ.eq_or_lt with rfl | hδ_pos
    · refine ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩
      ext i; rcases hx i with ⟨h1, h2⟩
      simp only [AffineMap.homothety_apply, zero_smul, zero_vadd]; linarith
    · refine ⟨WithLp.toLp 2 (fun i ↦ (x i - (1 - δ) * p i) / δ), fun i ↦ ?_, ?_⟩
      · rcases hx i with ⟨h1, h2⟩
        exact ⟨div_nonneg (by linarith) hδ_pos.le, (div_le_one hδ_pos).mpr (by linarith)⟩
      · ext i
        simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        have hne : δ ≠ 0 := hδ_pos.ne'; field_simp [hne]; ring

/-- Coordinate characterization of `homotheticCube d p δ` for positive scaling factors `δ > 0`. -/
lemma mem_homotheticCube_iff {d : ℕ} {p x : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hδ : 0 < δ) :
    x ∈ homotheticCube d p δ ↔ ∀ i, x i ∈ Set.Icc ((1 - δ) * p i) ((1 - δ) * p i + δ) := by
  rw [homotheticCube_eq_box_of_nonneg p hδ.le]; rfl

/-- The topological interior of `homotheticCube d p δ` for `δ > 0` is the open coordinate box
$\prod_i ((1 - \delta) p_i, (1 - \delta) p_i + \delta)$. -/
theorem interior_homotheticCube {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    interior (homotheticCube d p δ) =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioo ((1 - δ) * p i) ((1 - δ) * p i + δ)} := by
  rw [homotheticCube_eq_box_of_nonneg p hδ.le, interior_euclideanBox_pi]; simp only [interior_Icc]

/-- For `0 < δ < 1`, the homothetic cube `homotheticCube d p δ` is contained in the unit cube if
and only if its homothetic center `p` lies in the unit cube. -/
theorem homotheticCube_subset_unitCube_iff {d : ℕ} {p : EuclideanSpace ℝ (Fin d)} {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    homotheticCube d p δ ⊆ unitCubeIcc d ↔ p ∈ unitCubeIcc d := by
  constructor
  · intro hsub; rw [mem_unitCubeIcc_iff]; intro i
    let ones : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    have h0 : AffineMap.homothety p δ (0 : EuclideanSpace ℝ (Fin d)) ∈ unitCubeIcc d :=
      hsub ⟨0, zero_mem_unitCubeIcc d, rfl⟩
    have h1 : AffineMap.homothety p δ ones ∈ unitCubeIcc d :=
      hsub ⟨ones, mem_unitCubeIcc_iff.mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩, rfl⟩
    have h0i := (mem_unitCubeIcc_iff.mp h0 i).1; have h1i := (mem_unitCubeIcc_iff.mp h1 i).2
    simp only [ones, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul] at h0i h1i
    exact ⟨by nlinarith, by nlinarith⟩
  · intro hp x hx; rw [mem_unitCubeIcc_iff] at hp ⊢; rw [mem_homotheticCube_iff hδ₀] at hx
    intro i; rcases hp i with ⟨hp0, hp1⟩; rcases hx i with ⟨hx0, hx1⟩
    exact ⟨by nlinarith, by nlinarith⟩

/-- Every homothetic image of the unit cube is compact. -/
theorem isCompact_homotheticCube (d : ℕ) (p : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    IsCompact (homotheticCube d p δ) := by
  have hcont : Continuous (AffineMap.homothety p δ :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
    have heq :
        (AffineMap.homothety p δ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
          fun x ↦ δ • (x - p) + p := by ext x i; simp [AffineMap.homothety_apply]
    rw [heq]; exact ((continuous_id.sub continuous_const).const_smul δ).add continuous_const
  exact (isCompact_unitCubeIcc d).image hcont

/-- Every homothetic image of the unit cube is closed. -/
theorem isClosed_homotheticCube (d : ℕ) (p : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    IsClosed (homotheticCube d p δ) := (isCompact_homotheticCube d p δ).isClosed

/-- Every homothetic image of the unit cube is measurable. -/
theorem measurableSet_homotheticCube (d : ℕ) (p : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    MeasurableSet (homotheticCube d p δ) := (isClosed_homotheticCube d p δ).measurableSet

/-- The Lebesgue measure of `homotheticCube d p δ` is $\delta^d$ for every $\delta \ge 0$. -/
theorem volume_homotheticCube {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume (homotheticCube d p δ) = ENNReal.ofReal (δ ^ d) := by
  rw [homotheticCube_eq_box_of_nonneg p hδ, volume_euclideanBox_pi (fun _ ↦ measurableSet_Icc)]
  simp only [Real.volume_Icc, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.ofReal_pow hδ]

/-- The cube annulus $Q \setminus (\delta_p Q)^\circ$ obtained by removing the open homothetic cube
`interior (homotheticCube d p δ)` from the unit cube `unitCubeIcc d`. -/
noncomputable def cubeAnnulus (d : ℕ) (p : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) := unitCubeIcc d \ interior (homotheticCube d p δ)

lemma cubeAnnulus_def (d : ℕ) (p : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    cubeAnnulus d p δ = unitCubeIcc d \ interior (homotheticCube d p δ) := rfl

@[simp, grind =] lemma mem_cubeAnnulus_iff {d : ℕ} {p x : EuclideanSpace ℝ (Fin d)} {δ : ℝ} :
    x ∈ cubeAnnulus d p δ ↔ x ∈ unitCubeIcc d ∧ x ∉ interior (homotheticCube d p δ) := Iff.rfl

lemma cubeAnnulus_subset_unitCube (d : ℕ) (p : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    cubeAnnulus d p δ ⊆ unitCubeIcc d := Set.sdiff_subset

/-- Every cube annulus is closed. -/
theorem isClosed_cubeAnnulus (d : ℕ) (p : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    IsClosed (cubeAnnulus d p δ) := (isClosed_unitCubeIcc d).sdiff isOpen_interior

/-- Every cube annulus is measurable. -/
theorem measurableSet_cubeAnnulus (d : ℕ) (p : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    MeasurableSet (cubeAnnulus d p δ) := (isClosed_cubeAnnulus d p δ).measurableSet

/-- Larger homothetic holes produce smaller cube annuli. -/
lemma cubeAnnulus_anti_homothetic {d : ℕ} {p₁ p₂ : EuclideanSpace ℝ (Fin d)} {δ₁ δ₂ : ℝ}
    (h : homotheticCube d p₁ δ₁ ⊆ homotheticCube d p₂ δ₂) :
    cubeAnnulus d p₂ δ₂ ⊆ cubeAnnulus d p₁ δ₁ := Set.sdiff_subset_sdiff_right (interior_mono h)

/-- Any homothetic cube of side length `δ₁` inside the unit cube is contained in a homothetic
cube of any larger side length `δ₂ < 1` still inside the unit cube. -/
theorem exists_homotheticCube_subset_of_le {d : ℕ} {p : EuclideanSpace ℝ (Fin d)} {δ₁ δ₂ : ℝ}
    (hp : p ∈ unitCubeIcc d) (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) (hδ₂ : δ₂ < 1) :
    ∃ p' ∈ unitCubeIcc d, homotheticCube d p δ₁ ⊆ homotheticCube d p' δ₂ := by
  have h1m2 : 0 < 1 - δ₂ := sub_pos.mpr hδ₂
  let p' : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i ↦ min ((1 - δ₁) * p i) (1 - δ₂) / (1 - δ₂))
  have hp' : p' ∈ unitCubeIcc d := mem_unitCubeIcc_iff.mpr fun i ↦ by
    rcases (mem_unitCubeIcc_iff.mp hp) i with ⟨hp0, _⟩
    exact ⟨div_nonneg (le_min (mul_nonneg (by linarith) hp0) h1m2.le) h1m2.le,
      (div_le_one h1m2).mpr (min_le_right _ _)⟩
  refine ⟨p', hp', fun x hx ↦ (mem_homotheticCube_iff (hδ₁.trans_le hle)).mpr fun i ↦ ?_⟩
  have hbi : (1 - δ₂) * p' i = min ((1 - δ₁) * p i) (1 - δ₂) := by
    simp only [p']; exact mul_div_cancel₀ _ h1m2.ne'
  rw [hbi]; rcases (mem_homotheticCube_iff hδ₁).mp hx i with ⟨hx0, hx1⟩
  rcases (mem_unitCubeIcc_iff.mp hp) i with ⟨_, hp1⟩
  refine ⟨le_trans (min_le_left _ _) hx0, ?_⟩
  by_cases hcmp : (1 - δ₁) * p i ≤ 1 - δ₂
  · rw [min_eq_left hcmp]; linarith
  · push Not at hcmp; rw [min_eq_right hcmp.le]; nlinarith

/-- Monotone containment reduction: for `0 < δ₁ ≤ δ₂ < 1`, every cube annulus with hole size
`δ₁` contains some cube annulus with hole size `δ₂`. -/
theorem exists_cubeAnnulus_subset_of_le {d : ℕ} {p : EuclideanSpace ℝ (Fin d)} {δ₁ δ₂ : ℝ}
    (hp : p ∈ unitCubeIcc d) (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) (hδ₂ : δ₂ < 1) :
    ∃ p' ∈ unitCubeIcc d, cubeAnnulus d p' δ₂ ⊆ cubeAnnulus d p δ₁ := by
  rcases exists_homotheticCube_subset_of_le hp hδ₁ hle hδ₂ with ⟨p', hp', hsub⟩
  exact ⟨p', hp', cubeAnnulus_anti_homothetic hsub⟩

/-- The open centered inner cube $Q_a = (a, 1 - a)^d$ of margin thickness `a`. -/
def openCenteredInnerCube (d : ℕ) (a : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Ioo a (1 - a)}

lemma openCenteredInnerCube_def (d : ℕ) (a : ℝ) :
    openCenteredInnerCube d a = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioo a (1 - a)} :=
  rfl

@[simp, grind =] lemma mem_openCenteredInnerCube_iff {d : ℕ} {a : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openCenteredInnerCube d a ↔ ∀ i, x i ∈ Set.Ioo a (1 - a) := Iff.rfl

/-- The open centered inner cube $Q_a$ is open. -/
theorem isOpen_openCenteredInnerCube (d : ℕ) (a : ℝ) : IsOpen (openCenteredInnerCube d a) := by
  rw [openCenteredInnerCube_def, euclideanBox_pi_eq_preimage]
  exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.continuous

/-- The open centered inner cube $Q_a$ is measurable. -/
theorem measurableSet_openCenteredInnerCube (d : ℕ) (a : ℝ) :
    MeasurableSet (openCenteredInnerCube d a) := (isOpen_openCenteredInnerCube d a).measurableSet

lemma openCenteredInnerCube_subset_unitCube {d : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    openCenteredInnerCube d a ⊆ unitCubeIcc d := fun _ hx ↦ mem_unitCubeIcc_iff.mpr fun i ↦ by
  rcases (mem_openCenteredInnerCube_iff.mp hx) i with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- The Lebesgue measure of $Q_a = (a, 1 - a)^d$ is $(1 - 2a)^d$ for $a \le 1/2$. -/
theorem volume_openCenteredInnerCube {d : ℕ} {a : ℝ} (ha : a ≤ 1 / 2) :
    volume (openCenteredInnerCube d a) = ENNReal.ofReal ((1 - 2 * a) ^ d) := by
  rw [openCenteredInnerCube_def, volume_euclideanBox_pi (fun _ ↦ measurableSet_Ioo)]
  have hlen : 1 - a - a = 1 - 2 * a := by ring
  simp only [Real.volume_Ioo, hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (by linarith : 0 ≤ 1 - 2 * a)]

/-- The closed centered cube collar $A_a = Q \setminus (a, 1 - a)^d$ of thickness `a`. -/
def centeredCubeAnnulus (d : ℕ) (a : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  unitCubeIcc d \ openCenteredInnerCube d a

lemma centeredCubeAnnulus_def (d : ℕ) (a : ℝ) :
    centeredCubeAnnulus d a = unitCubeIcc d \ openCenteredInnerCube d a := rfl

@[simp, grind =] lemma mem_centeredCubeAnnulus_iff {d : ℕ} {a : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ centeredCubeAnnulus d a ↔ x ∈ unitCubeIcc d ∧ x ∉ openCenteredInnerCube d a := Iff.rfl

lemma centeredCubeAnnulus_subset_unitCube (d : ℕ) (a : ℝ) :
    centeredCubeAnnulus d a ⊆ unitCubeIcc d := Set.sdiff_subset

/-- The centered cube collar $A_a$ is closed. -/
theorem isClosed_centeredCubeAnnulus (d : ℕ) (a : ℝ) : IsClosed (centeredCubeAnnulus d a) :=
  (isClosed_unitCubeIcc d).sdiff (isOpen_openCenteredInnerCube d a)

/-- The centered cube collar $A_a$ is measurable. -/
theorem measurableSet_centeredCubeAnnulus (d : ℕ) (a : ℝ) :
    MeasurableSet (centeredCubeAnnulus d a) := (isClosed_centeredCubeAnnulus d a).measurableSet

/-- The Lebesgue measure of the centered cube collar $A_a$ is $1 - (1 - 2a)^d$ for
$0 \le a \le 1/2$. -/
theorem volume_centeredCubeAnnulus {d : ℕ} {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) :
    volume (centeredCubeAnnulus d a) = ENNReal.ofReal (1 - (1 - 2 * a) ^ d) := by
  rw [centeredCubeAnnulus_def,
    measure_sdiff (openCenteredInnerCube_subset_unitCube ha₀)
      (measurableSet_openCenteredInnerCube d a).nullMeasurableSet
      (by rw [volume_openCenteredInnerCube ha₁]; exact ENNReal.ofReal_ne_top),
    volume_unitCubeIcc, volume_openCenteredInnerCube ha₁, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (pow_nonneg (by linarith) d)]

/-- The real-valued volume of the centered cube collar $A_a$ is $1 - (1 - 2a)^d$ for
$0 \le a \le 1/2$. -/
theorem volume_real_centeredCubeAnnulus {d : ℕ} {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) :
    volume.real (centeredCubeAnnulus d a) = 1 - (1 - 2 * a) ^ d := by
  rw [Measure.real_def, volume_centeredCubeAnnulus ha₀ ha₁, ENNReal.toReal_ofReal]
  have hle : (1 - 2 * a) ^ d ≤ 1 := pow_le_one₀ (by linarith) (by linarith); linarith

/-- Hole-overlap volume bound: the intersection of the centered collar $A_a$ with any homothetic
cube $\delta_p Q \subseteq Q$ has volume at most $\delta^d - (\delta - a)^d$ whenever
$0 \le a \le \min(\delta, 1 - \delta)$. -/
theorem volume_real_centeredCubeAnnulus_inter_homotheticCube_le {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d)} {δ a : ℝ} (hp : p ∈ unitCubeIcc d)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (ha₀ : 0 ≤ a) (haδ : a ≤ δ) (ha1δ : a ≤ 1 - δ) :
    volume.real (centeredCubeAnnulus d a ∩ homotheticCube d p δ) ≤ δ ^ d - (δ - a) ^ d := by
  let b : Fin d → ℝ := fun i ↦ (1 - δ) * p i
  let B : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ i, x i ∈ Set.Ioo (max a (b i)) (min (1 - a) (b i + δ))}
  have hB_meas : MeasurableSet B := by
    dsimp only [B]; rw [euclideanBox_pi_eq_preimage]
    exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).preimage
      (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.continuous.measurable
  have hB_sub_H : B ⊆ homotheticCube d p δ := fun x hx ↦
    (mem_homotheticCube_iff hδ₀).mpr fun i ↦
      ⟨le_trans (le_max_right _ _) (hx i).1.le, le_trans (hx i).2.le (min_le_right _ _)⟩
  have hsub : centeredCubeAnnulus d a ∩ homotheticCube d p δ ⊆ homotheticCube d p δ \ B := by
    rintro x ⟨hxA, hxH⟩
    refine ⟨hxH, fun hxB ↦ (mem_centeredCubeAnnulus_iff.mp hxA).2 (fun i ↦ ?_)⟩
    exact ⟨lt_of_le_of_lt (le_max_left _ _) (hxB i).1,
      lt_of_lt_of_le (hxB i).2 (min_le_left _ _)⟩
  have hvolB : ENNReal.ofReal ((δ - a) ^ d) ≤ volume B := by
    dsimp only [B]; rw [volume_euclideanBox_pi (fun _ ↦ measurableSet_Ioo)]
    calc ENNReal.ofReal ((δ - a) ^ d)
        = ENNReal.ofReal (δ - a) ^ d := ENNReal.ofReal_pow (sub_nonneg.mpr haδ) d
      _ = ∏ _ : Fin d, ENNReal.ofReal (δ - a) := by simp
      _ ≤ ∏ i : Fin d, volume (Set.Ioo (max a (b i)) (min (1 - a) (b i + δ))) := by
          refine Finset.prod_le_prod fun i _ ↦ ?_
          rw [Real.volume_Ioo]; refine ENNReal.ofReal_le_ofReal ?_
          rcases (mem_unitCubeIcc_iff.mp hp) i with ⟨hp0, hp1⟩
          have hb0 : 0 ≤ b i := mul_nonneg (by linarith) hp0
          have hb1 : b i ≤ 1 - δ := by dsimp only [b]; nlinarith
          have hmin_ge : max a (b i) + (δ - a) ≤ min (1 - a) (b i + δ) := by
            rw [le_min_iff]
            rcases max_choice a (b i) with h | h <;> rw [h] <;> exact ⟨by linarith, by linarith⟩
          linarith
  have hB_ne_top : volume B ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_homotheticCube p hδ₀.le]; exact ENNReal.ofReal_ne_top)
      (measure_mono hB_sub_H)
  have hmeas_le : volume (centeredCubeAnnulus d a ∩ homotheticCube d p δ) ≤
      ENNReal.ofReal (δ ^ d - (δ - a) ^ d) := by
    calc volume (centeredCubeAnnulus d a ∩ homotheticCube d p δ)
        ≤ volume (homotheticCube d p δ \ B) := measure_mono hsub
      _ = volume (homotheticCube d p δ) - volume B :=
          measure_sdiff hB_sub_H hB_meas.nullMeasurableSet hB_ne_top
      _ ≤ ENNReal.ofReal (δ ^ d) - ENNReal.ofReal ((δ - a) ^ d) := by
          rw [volume_homotheticCube p hδ₀.le]; exact tsub_le_tsub_left hvolB _
      _ = ENNReal.ofReal (δ ^ d - (δ - a) ^ d) :=
          (ENNReal.ofReal_sub _ (pow_nonneg (sub_nonneg.mpr haδ) d)).symm
  have hpow_le : (δ - a) ^ d ≤ δ ^ d := pow_le_pow_left₀ (sub_nonneg.mpr haδ) (by linarith) d
  rw [Measure.real_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
    (ENNReal.toReal_ofReal (sub_nonneg.mpr hpow_le))

end CubeAnnulus

/-! ### 3. Natural coverings (A) and (B) and sharpness -/

section NaturalCoverings

private lemma inner_single_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ⟪x, EuclideanSpace.single i (1 : ℝ)⟫ = x i := by simp [EuclideanSpace.inner_single_right]

private lemma norm_single_one {d : ℕ} (i : Fin d) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by rw [PiLp.norm_single]; norm_num

/-- Natural covering (A): for every `d ≥ 1`, the closed unit cube $[0, 1]^d$ is covered by a
single closed plank of width `1`. -/
theorem exists_closedCovers_unitCube_totalWidth_one {d : ℕ} (hd : 1 ≤ d) :
    ∃ P : Plank (EuclideanSpace ℝ (Fin d)),
      P.width = 1 ∧ Plank.ClosedCovers {P} (unitCubeIcc d) := by
  let j₀ : Fin d := ⟨0, hd⟩
  let P : Plank (EuclideanSpace ℝ (Fin d)) :=
    Plank.ofUnitNormal (EuclideanSpace.single j₀ (1 : ℝ)) (norm_single_one j₀)
      1 one_pos (1 / 2)
  refine ⟨P, Plank.width_ofUnitNormal _ _ _ _ _, (Plank.closedCovers_iff _ _).mpr fun x hx ↦
    ⟨P, Finset.mem_singleton_self P, (Plank.mem_closedSet_iff _ _).mpr ?_⟩⟩
  simp only [P, Plank.unitNormal_ofUnitNormal, Plank.shift_ofUnitNormal, Plank.width_ofUnitNormal,
    inner_single_one, abs_le]
  rcases (mem_unitCubeIcc_iff.mp hx) j₀ with ⟨h0, h1⟩; exact ⟨by linarith, by linarith⟩

private lemma totalWidth_union_le {E : Type*} [NormedAddCommGroup E] [DecidableEq (Plank E)]
    (C₁ C₂ : Finset (Plank E)) :
    Plank.totalWidth (C₁ ∪ C₂) ≤ Plank.totalWidth C₁ + Plank.totalWidth C₂ := by
  rw [Plank.totalWidth_def, Plank.totalWidth_def, Plank.totalWidth_def]
  have hunion := Finset.sum_union_inter (s₁ := C₁) (s₂ := C₂) (f := Plank.width)
  have hinter : 0 ≤ ∑ P ∈ C₁ ∩ C₂, P.width :=
    Finset.sum_nonneg fun P _ ↦ P.width_nonneg
  linarith

private lemma totalWidth_image_le {E : Type*} [NormedAddCommGroup E] [DecidableEq (Plank E)]
    {ι : Type*} (s : Finset ι) (f : ι → Plank E) :
    Plank.totalWidth (s.image f) ≤ ∑ i ∈ s, (f i).width := by
  rw [Plank.totalWidth_def]; exact Finset.sum_image_le_of_nonneg fun P _ ↦ P.width_nonneg

private lemma exists_closedCovers_coordFlanks {d : ℕ} {p : EuclideanSpace ℝ (Fin d)} {δ : ℝ}
    (hδ₀ : 0 < δ) {wL wR : Fin d → ℝ} (hwL_pos : ∀ i, 0 < wL i)
    (hwR_pos : ∀ i, 0 < wR i) (hwL_ge : ∀ i, (1 - δ) * p i ≤ wL i)
    (hwR_ge : ∀ i, (1 - δ) * (1 - p i) ≤ wR i) :
    ∃ C : Finset (Plank (EuclideanSpace ℝ (Fin d))),
      Plank.ClosedCovers C (cubeAnnulus d p δ) ∧ C.card ≤ 2 * d ∧
        (∀ P ∈ C, ∃ i : Fin d, P.unitNormal = EuclideanSpace.single i (1 : ℝ)) ∧
        Plank.totalWidth C ≤ ∑ i : Fin d, (wL i + wR i) := by
  classical
  let pL : Fin d → Plank (EuclideanSpace ℝ (Fin d)) := fun i ↦
    Plank.ofUnitNormal (EuclideanSpace.single i (1 : ℝ)) (norm_single_one i)
      (wL i) (hwL_pos i) ((1 - δ) * p i - wL i / 2)
  let pR : Fin d → Plank (EuclideanSpace ℝ (Fin d)) := fun i ↦
    Plank.ofUnitNormal (EuclideanSpace.single i (1 : ℝ)) (norm_single_one i)
      (wR i) (hwR_pos i) ((1 - δ) * p i + δ + wR i / 2)
  let C := Finset.univ.image pL ∪ Finset.univ.image pR
  refine ⟨C, (Plank.closedCovers_iff _ _).mpr fun x hx ↦ ?_, ?_, ?_, ?_⟩
  · rcases mem_cubeAnnulus_iff.mp hx with ⟨hxQ, hxH⟩
    rw [interior_homotheticCube p hδ₀] at hxH
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, not_forall, not_and_or, not_lt] at hxH
    rcases hxH with ⟨i, hleft | hright⟩
    · refine ⟨pL i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        (Plank.mem_closedSet_iff _ _).mpr ?_⟩
      simp only [pL, Plank.unitNormal_ofUnitNormal, Plank.shift_ofUnitNormal,
        Plank.width_ofUnitNormal, inner_single_one, abs_le]
      have hx0 := (mem_unitCubeIcc_iff.mp hxQ i).1; exact ⟨by linarith [hwL_ge i], by linarith⟩
    · refine ⟨pR i, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        (Plank.mem_closedSet_iff _ _).mpr ?_⟩
      simp only [pR, Plank.unitNormal_ofUnitNormal, Plank.shift_ofUnitNormal,
        Plank.width_ofUnitNormal, inner_single_one, abs_le]
      have hx1 := (mem_unitCubeIcc_iff.mp hxQ i).2; exact ⟨by linarith, by linarith [hwR_ge i]⟩
  · calc C.card ≤ (Finset.univ.image pL).card + (Finset.univ.image pR).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin d)).card + (Finset.univ : Finset (Fin d)).card :=
          add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * d := by simp [two_mul]
  · intro P hP
    rcases Finset.mem_union.mp hP with hPL | hPR
    · rcases Finset.mem_image.mp hPL with ⟨i, _, rfl⟩
      exact ⟨i, Plank.unitNormal_ofUnitNormal _ _ _ _ _⟩
    · rcases Finset.mem_image.mp hPR with ⟨i, _, rfl⟩
      exact ⟨i, Plank.unitNormal_ofUnitNormal _ _ _ _ _⟩
  · calc Plank.totalWidth C
        ≤ Plank.totalWidth (Finset.univ.image pL) + Plank.totalWidth (Finset.univ.image pR) :=
          totalWidth_union_le _ _
      _ ≤ ∑ i : Fin d, (pL i).width + ∑ i : Fin d, (pR i).width :=
          add_le_add (totalWidth_image_le Finset.univ pL) (totalWidth_image_le Finset.univ pR)
      _ = ∑ i : Fin d, (wL i + wR i) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by simp only [pL, pR, Plank.width_ofUnitNormal]

/-- Natural covering (B) for interior hole centers: if $p \in (0, 1)^d$ and $0 < \delta < 1$, at
most $2d$ coordinate-parallel planks flanking $(\delta_p Q)^\circ$ form a closed covering of
$Q \setminus (\delta_p Q)^\circ$ of total width at most $d(1 - \delta)$. -/
theorem exists_closedCovers_cubeAnnulus_totalWidth_le {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d)} {δ : ℝ}
    (hp : p ∈ interior (unitCubeIcc d)) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ C : Finset (Plank (EuclideanSpace ℝ (Fin d))),
      Plank.ClosedCovers C (cubeAnnulus d p δ) ∧ C.card ≤ 2 * d ∧
        (∀ P ∈ C, ∃ i : Fin d, P.unitNormal = EuclideanSpace.single i (1 : ℝ)) ∧
        Plank.totalWidth C ≤ d * (1 - δ) := by
  rw [interior_unitCube] at hp
  rcases exists_closedCovers_coordFlanks hδ₀
      (fun i ↦ mul_pos (sub_pos.mpr hδ₁) (hp i).1)
      (fun i ↦ mul_pos (sub_pos.mpr hδ₁) (sub_pos.mpr (hp i).2))
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) with ⟨C, hC, hcard, hcoord, hW⟩
  refine ⟨C, hC, hcard, hcoord, hW.trans_eq ?_⟩
  have hsimp : ∀ i : Fin d, (1 - δ) * p i + (1 - δ) * (1 - p i) = 1 - δ := fun _ ↦ by ring
  simp only [hsimp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Natural covering (B) for arbitrary hole centers $p \in [0, 1]^d$: for every $\varepsilon > 0$,
$Q \setminus (\delta_p Q)^\circ$ admits a finite closed-plank covering of total width strictly less
than $d(1 - \delta) + \varepsilon$. -/
theorem exists_closedCovers_cubeAnnulus_totalWidth_lt {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d)} {δ ε : ℝ}
    (hp : p ∈ unitCubeIcc d) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hε : 0 < ε) :
    ∃ C : Finset (Plank (EuclideanSpace ℝ (Fin d))),
      Plank.ClosedCovers C (cubeAnnulus d p δ) ∧ Plank.totalWidth C < d * (1 - δ) + ε := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨∅, (Plank.closedCovers_iff _ _).mpr fun x hx ↦ ?_, by simpa using hε⟩
    exfalso; rcases mem_cubeAnnulus_iff.mp hx with ⟨_, hxH⟩
    rw [interior_homotheticCube p hδ₀] at hxH; exact hxH fun i ↦ Fin.elim0 i
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    let η : ℝ := ε / (4 * (d : ℝ))
    have hη : 0 < η := div_pos hε (by positivity)
    rcases exists_closedCovers_coordFlanks hδ₀
        (wL := fun i ↦ max ((1 - δ) * p i) η) (wR := fun i ↦ max ((1 - δ) * (1 - p i)) η)
        (fun _ ↦ lt_of_lt_of_le hη (le_max_right _ _))
        (fun _ ↦ lt_of_lt_of_le hη (le_max_right _ _))
        (fun _ ↦ le_max_left _ _) (fun _ ↦ le_max_left _ _) with ⟨C, hC, _, _, hW⟩
    have hsum_le : ∑ i : Fin d, (max ((1 - δ) * p i) η + max ((1 - δ) * (1 - p i)) η) ≤
        (d : ℝ) * (1 - δ) + 2 * (d : ℝ) * η := by
      calc _ ≤ ∑ _ : Fin d, ((1 - δ) + 2 * η) := Finset.sum_le_sum fun i _ ↦ by
            rcases (mem_unitCubeIcc_iff.mp hp) i with ⟨hp0, hp1⟩
            have h1 : max ((1 - δ) * p i) η ≤ (1 - δ) * p i + η :=
              max_le (by linarith) (by nlinarith)
            have h2 : max ((1 - δ) * (1 - p i)) η ≤ (1 - δ) * (1 - p i) + η :=
              max_le (by linarith) (by nlinarith)
            linarith
        _ = (d : ℝ) * (1 - δ) + 2 * (d : ℝ) * η := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h2dη : 2 * (d : ℝ) * η = ε / 2 := by dsimp only [η]; field_simp [hd_pos.ne']; ring
    exact ⟨C, hC, by linarith⟩

/-- Sharpness above the Bezdek threshold (closed planks): whenever `1 ≤ d` and
`1 - 1 / d < δ < 1`, every cube annulus `cubeAnnulus d p δ` with `p ∈ [0, 1]^d` admits a closed
plank covering of total width strictly less than `1`. -/
theorem exists_closedCovers_cubeAnnulus_totalWidth_lt_one_of_gt {d : ℕ} (hd : 1 ≤ d)
    {p : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hp : p ∈ unitCubeIcc d)
    (hδ₀ : 1 - 1 / (d : ℝ) < δ) (hδ₁ : δ < 1) :
    ∃ C : Finset (Plank (EuclideanSpace ℝ (Fin d))),
      Plank.ClosedCovers C (cubeAnnulus d p δ) ∧ Plank.totalWidth C < 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1d : (1 : ℝ) / d ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hd) hd_pos.le
  have hprod : (d : ℝ) * (1 - δ) < 1 := by
    have hmul := mul_lt_mul_of_pos_left hδ₀ hd_pos
    have hcancel : (d : ℝ) * (1 - 1 / (d : ℝ)) = (d : ℝ) - 1 := by field_simp [hd_pos.ne']
    linarith
  rcases exists_closedCovers_cubeAnnulus_totalWidth_lt hp (by linarith) hδ₁
      (sub_pos.mpr hprod) with ⟨C, hC, hW⟩
  exact ⟨C, hC, by linarith⟩

/-- Sharpness above the Bezdek threshold (open planks): whenever `1 ≤ d` and `1 - 1 / d < δ < 1`,
every cube annulus `cubeAnnulus d p δ` with `p ∈ [0, 1]^d` admits an open plank covering of total
width strictly less than `1`. -/
theorem exists_openCovers_cubeAnnulus_totalWidth_lt_one_of_gt {d : ℕ} (hd : 1 ≤ d)
    {p : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hp : p ∈ unitCubeIcc d)
    (hδ₀ : 1 - 1 / (d : ℝ) < δ) (hδ₁ : δ < 1) :
    ∃ C : Finset (Plank (EuclideanSpace ℝ (Fin d))),
      Plank.OpenCovers C (cubeAnnulus d p δ) ∧ Plank.totalWidth C < 1 := by
  rcases exists_closedCovers_cubeAnnulus_totalWidth_lt_one_of_gt hd hp hδ₀ hδ₁ with
    ⟨C, hC, hW⟩
  exact Plank.exists_openCovers_of_closedCovers_totalWidth_lt hC hW

end NaturalCoverings

/-! ### 4. Slab-cell obstruction and the Bezdek–Smurov–Bogataya–Bogatyi theorem -/

section SlabCellAndBezdekSmurov

private lemma sum_apply_euclidean {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∑ x ∈ s, f x) j = ∑ x ∈ s, f x j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

private lemma bangPoint_coord_sub {d : ℕ} {ι : Type*} [Fintype ι]
    (P : ι → Plank (EuclideanSpace ℝ (Fin d))) (ε₁ ε₂ : ι → Bool) (j : Fin d) :
    (Plank.bangPoint P ε₁) j - (Plank.bangPoint P ε₂) j =
      ∑ i : ι, ((if ε₁ i then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) -
        (if ε₂ i then (1 / 2 : ℝ) else -(1 / 2 : ℝ))) * (P i).crossNormal j := by
  rw [Plank.bangPoint_def, Plank.bangPoint_def, sum_apply_euclidean, sum_apply_euclidean]
  simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib, ← sub_mul]

/-- The $d$-cell $R_j(\delta) = \{x \in [0, 1]^d : x_j \le 1 - \delta\}$ of width $1 - \delta$ in
coordinate direction $e_j$ and width $1$ in all other coordinate directions. -/
def slabCell (d : ℕ) (j : Fin d) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ x j ≤ 1 - δ}

lemma slabCell_def (d : ℕ) (j : Fin d) (δ : ℝ) :
    slabCell d j δ = {x : EuclideanSpace ℝ (Fin d) |
      (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ x j ≤ 1 - δ} := rfl

@[simp, grind =] lemma mem_slabCell_iff {d : ℕ} {j : Fin d} {δ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ slabCell d j δ ↔ (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ x j ≤ 1 - δ := Iff.rfl

lemma slabCell_subset_unitCube (d : ℕ) (j : Fin d) (δ : ℝ) :
    slabCell d j δ ⊆ unitCubeIcc d :=
  fun _ hx ↦ mem_unitCubeIcc_iff.mpr (mem_slabCell_iff.mp hx).1

/-- Slab-cell obstruction: if a finite collection `C` of open planks covers `cubeAnnulus d p δ`
with `δ > 0`, then no translate of Bang's set `Plank.bangSet C` fits inside `slabCell d j δ` for
any coordinate `j : Fin d`. -/
theorem not_exists_vadd_bangSet_subset_slabCell {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hδ₀ : 0 < δ)
    {C : Finset (Plank (EuclideanSpace ℝ (Fin d)))}
    (hC : Plank.OpenCovers C (cubeAnnulus d p δ)) (j : Fin d) :
    ¬ ∃ c : EuclideanSpace ℝ (Fin d), c +ᵥ Plank.bangSet C ⊆ slabCell d j δ := by
  rintro ⟨c, hc⟩
  let P₀ : Plank (EuclideanSpace ℝ (Fin d)) :=
    Plank.ofUnitNormal (EuclideanSpace.single j (1 : ℝ)) (norm_single_one j)
      δ hδ₀ ((1 - δ) * p j + δ / 2)
  have hP₀_cov : interior (homotheticCube d p δ) ⊆ P₀.openSet := fun x hx ↦ by
    rw [interior_homotheticCube p hδ₀] at hx; rcases hx j with ⟨hx1, hx2⟩
    rw [Plank.mem_openSet_iff]
    simp only [P₀, Plank.unitNormal_ofUnitNormal, Plank.shift_ofUnitNormal,
      Plank.width_ofUnitNormal, inner_single_one, abs_lt]
    exact ⟨by linarith, by linarith⟩
  let Q : Option C → Plank (EuclideanSpace ℝ (Fin d)) := fun o ↦
    match o with | none => P₀ | some P => P.1
  let c' : EuclideanSpace ℝ (Fin d) := c + (δ / 2) • EuclideanSpace.single j (1 : ℝ)
  have hsub : c' +ᵥ Plank.bangSetFamily Q ⊆ unitCubeIcc d := by
    rintro y ⟨z, hz, rfl⟩
    rcases (Plank.mem_bangSetFamily_iff Q z).mp hz with ⟨ε, rfl⟩
    let εC : C → Bool := fun P ↦ ε (some P)
    let x : EuclideanSpace ℝ (Fin d) := c + Plank.bangPoint (fun P : C ↦ P.1) εC
    have hx_slab : x ∈ slabCell d j δ :=
      hc ⟨Plank.bangPoint (fun P : C ↦ P.1) εC,
        (Plank.mem_bangSet_iff C _).mpr ⟨εC, rfl⟩, rfl⟩
    rcases mem_slabCell_iff.mp hx_slab with ⟨hx01, hxj⟩
    have hy_eq : c' +ᵥ Plank.bangPoint Q ε =
        x + ((δ / 2) + (if ε none then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) * δ) •
          EuclideanSpace.single j (1 : ℝ) := by
      have hsplit : Plank.bangPoint Q ε =
          (if ε none then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • P₀.crossNormal +
            Plank.bangPoint (fun P : C ↦ P.1) εC := by
        rw [Plank.bangPoint_def, Plank.bangPoint_def, Fintype.sum_option]
      rw [vadd_eq_add, hsplit, Plank.crossNormal_ofUnitNormal, smul_smul]
      dsimp only [c', x]; rw [add_smul]; abel
    dsimp only; rw [hy_eq, mem_unitCubeIcc_iff]
    intro i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [EuclideanSpace.single, PiLp.single_apply, ite_true, mul_one]
      rcases hx01 i with ⟨hxi0, hxi1⟩
      cases ε none <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨by linarith, by linarith⟩
    · simp only [EuclideanSpace.single, PiLp.single_apply, hij, ite_false, mul_zero, add_zero]
      exact hx01 i
  rcases Plank.exists_mem_vadd_bangSetFamily_notMem_openSet Q c' with ⟨y, hy, hnot⟩
  have hyA : y ∈ cubeAnnulus d p δ :=
    mem_cubeAnnulus_iff.mpr ⟨hsub hy, fun hyH ↦ hnot none (hP₀_cov hyH)⟩
  rcases (Plank.openCovers_iff C _).mp hC y hyA with ⟨P, hP, hyP⟩
  exact hnot (some ⟨P, hP⟩) hyP

/-- Exact diameter of the `j`-th coordinate projection of Bang's set `Plank.bangSet C`. -/
theorem diam_coord_image_bangSet {d : ℕ}
    (C : Finset (Plank (EuclideanSpace ℝ (Fin d)))) (j : Fin d) :
    Metric.diam ((fun x : EuclideanSpace ℝ (Fin d) ↦ x j) '' Plank.bangSet C) =
      ∑ P ∈ C, |P.crossNormal j| := by
  classical
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ?_
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    rcases (Plank.mem_bangSet_iff C x₁).mp hx₁ with ⟨ε₁, rfl⟩
    rcases (Plank.mem_bangSet_iff C x₂).mp hx₂ with ⟨ε₂, rfl⟩
    dsimp only; rw [Real.dist_eq, bangPoint_coord_sub]
    calc |∑ P : C, ((if ε₁ P then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) -
              (if ε₂ P then (1 / 2 : ℝ) else -(1 / 2 : ℝ))) * P.1.crossNormal j|
        ≤ ∑ P : C, |((if ε₁ P then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) -
              (if ε₂ P then (1 / 2 : ℝ) else -(1 / 2 : ℝ))) * P.1.crossNormal j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ P : C, |P.1.crossNormal j| := Finset.sum_le_sum fun P _ ↦ by
          rw [abs_mul]
          have hc : |(if ε₁ P then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) -
              (if ε₂ P then (1 / 2 : ℝ) else -(1 / 2 : ℝ))| ≤ 1 := by
            cases ε₁ P <;> cases ε₂ P <;> norm_num
          nlinarith [abs_nonneg (P.1.crossNormal j)]
      _ = ∑ P ∈ C, |P.crossNormal j| := Finset.sum_coe_sort C (fun P ↦ |P.crossNormal j|)
  · let εPos : C → Bool := fun P ↦ decide (0 ≤ P.1.crossNormal j)
    let εNeg : C → Bool := fun P ↦ !εPos P
    have hdiff :
        (Plank.bangPoint (fun P : C ↦ P.1) εPos) j -
          (Plank.bangPoint (fun P : C ↦ P.1) εNeg) j = ∑ P ∈ C, |P.crossNormal j| := by
      rw [bangPoint_coord_sub]
      have hterm : ∀ P : C,
          ((if εPos P then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) -
            (if εNeg P then (1 / 2 : ℝ) else -(1 / 2 : ℝ))) * P.1.crossNormal j =
            |P.1.crossNormal j| := fun P ↦ by
        by_cases h0 : 0 ≤ P.1.crossNormal j
        · simp [εPos, εNeg, h0, abs_of_nonneg h0]; ring
        · simp [εPos, εNeg, h0, abs_of_neg (lt_of_not_ge h0)]; ring
      simp only [hterm]; exact Finset.sum_coe_sort C (fun P ↦ |P.crossNormal j|)
    rw [show ∑ P ∈ C, |P.crossNormal j| =
        dist ((Plank.bangPoint (fun P : C ↦ P.1) εPos) j)
          ((Plank.bangPoint (fun P : C ↦ P.1) εNeg) j) from by
      rw [Real.dist_eq, hdiff, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]]
    exact Metric.dist_le_diam_of_mem ((Plank.finite_bangSet C).image _).isBounded
      ⟨_, (Plank.mem_bangSet_iff C _).mpr ⟨εPos, rfl⟩, rfl⟩
      ⟨_, (Plank.mem_bangSet_iff C _).mpr ⟨εNeg, rfl⟩, rfl⟩

/-- Coordinate width lower bound: if a finite collection `C` of open planks covers
`cubeAnnulus d p δ` (`δ > 0`) with `Plank.totalWidth C < 1`, then the sum of `j`-th cross-normal
magnitudes strictly exceeds `1 - δ` for every coordinate `j : Fin d`. -/
theorem one_sub_lt_sum_abs_coord_of_openCovers_cubeAnnulus {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hδ₀ : 0 < δ)
    {C : Finset (Plank (EuclideanSpace ℝ (Fin d)))}
    (hC : Plank.OpenCovers C (cubeAnnulus d p δ)) (hW : Plank.totalWidth C < 1) (j : Fin d) :
    1 - δ < ∑ P ∈ C, |P.crossNormal j| := by
  by_contra hle; push Not at hle
  let c : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i ↦ (1 / 2 : ℝ) * ∑ P ∈ C, |P.crossNormal i|)
  refine not_exists_vadd_bangSet_subset_slabCell hδ₀ hC j ⟨c, fun y hy ↦ ?_⟩
  rcases hy with ⟨x, hx, rfl⟩
  rcases (Plank.mem_bangSet_iff C x).mp hx with ⟨ε, rfl⟩
  have hcoord : ∀ i : Fin d, 0 ≤ (c +ᵥ Plank.bangPoint (fun P : C ↦ P.1) ε) i ∧
      (c +ᵥ Plank.bangPoint (fun P : C ↦ P.1) ε) i ≤ ∑ P ∈ C, |P.crossNormal i| := by
    intro i
    rw [vadd_eq_add, PiLp.add_apply, Plank.bangPoint_def, sum_apply_euclidean]
    simp only [c, PiLp.smul_apply, smul_eq_mul]
    rw [← Finset.sum_coe_sort C (fun P ↦ |P.crossNormal i|), Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine ⟨Finset.sum_nonneg fun P _ ↦ ?_, Finset.sum_le_sum fun P _ ↦ ?_⟩
    · cases ε P <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · linarith [le_abs_self (P.1.crossNormal i)]
      · linarith [neg_le_abs (P.1.crossNormal i)]
    · cases ε P <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · linarith [neg_le_abs (P.1.crossNormal i)]
      · linarith [le_abs_self (P.1.crossNormal i)]
  have hsum_le_one : ∀ i : Fin d, ∑ P ∈ C, |P.crossNormal i| ≤ 1 := fun i ↦ by
    have hle_w : ∑ P ∈ C, |P.crossNormal i| ≤ Plank.totalWidth C := by
      rw [Plank.totalWidth_def]
      exact Finset.sum_le_sum fun P _ ↦ by
        rw [Plank.width_def, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le P.crossNormal i
    linarith
  exact mem_slabCell_iff.mpr
    ⟨fun i ↦ ⟨(hcoord i).1, (hcoord i).2.trans (hsum_le_one i)⟩, (hcoord j).2.trans hle⟩

/-- $\ell_1$-sum lower bound: if `1 ≤ d`, `0 < δ`, and a finite collection `C` of open planks
covers `cubeAnnulus d p δ` with `Plank.totalWidth C < 1`, then
$d(1 - \delta) < \sum_{P \in C} \|v(P)\|_1$. -/
theorem mul_one_sub_lt_sum_l1Norm_of_openCovers_cubeAnnulus {d : ℕ} (hd : 1 ≤ d)
    {p : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hδ₀ : 0 < δ)
    {C : Finset (Plank (EuclideanSpace ℝ (Fin d)))}
    (hC : Plank.OpenCovers C (cubeAnnulus d p δ)) (hW : Plank.totalWidth C < 1) :
    (d : ℝ) * (1 - δ) < ∑ P ∈ C, EuclideanSpace.l1Norm P.crossNormal := by
  have hlt : ∑ _ : Fin d, (1 - δ) < ∑ j : Fin d, ∑ P ∈ C, |P.crossNormal j| :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun j _ ↦
      one_sub_lt_sum_abs_coord_of_openCovers_cubeAnnulus hδ₀ hC hW j
  have hconst : ∑ _ : Fin d, (1 - δ) = (d : ℝ) * (1 - δ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hswap :
      ∑ j : Fin d, ∑ P ∈ C, |P.crossNormal j| = ∑ P ∈ C, EuclideanSpace.l1Norm P.crossNormal := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun P _ ↦ (EuclideanSpace.l1Norm_def _).symm
  linarith

/-- Bezdek–Smurov–Bogataya–Bogatyi theorem (open planks): for `1 ≤ d` and `0 < δ ≤ 1 - 1/√d`,
every finite open-plank covering of `cubeAnnulus d p δ` has total width at least `1`. -/
theorem one_le_totalWidth_of_openCovers_cubeAnnulus_of_le_one_sub_inv_sqrt {d : ℕ} (hd : 1 ≤ d)
    {p : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hδ₀ : 0 < δ) (hδ : δ ≤ 1 - 1 / Real.sqrt d)
    {C : Finset (Plank (EuclideanSpace ℝ (Fin d)))}
    (hC : Plank.OpenCovers C (cubeAnnulus d p δ)) :
    1 ≤ Plank.totalWidth C := by
  by_contra hW; push Not at hW
  have hlt := mul_one_sub_lt_sum_l1Norm_of_openCovers_cubeAnnulus hd hδ₀ hC hW
  have hcs : ∑ P ∈ C, EuclideanSpace.l1Norm P.crossNormal ≤ Real.sqrt d * Plank.totalWidth C := by
    rw [Plank.totalWidth_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun P _ ↦ by
      rw [Plank.width_def]; exact l1Norm_le_sqrt_mul_norm P.crossNormal
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hupper : Real.sqrt d * Plank.totalWidth C < Real.sqrt d := by nlinarith
  have hlower : Real.sqrt d ≤ (d : ℝ) * (1 - δ) := by
    have hmul := mul_le_mul_of_nonneg_left (show 1 / Real.sqrt d ≤ 1 - δ by linarith)
      (Nat.cast_nonneg d)
    have hcancel : (d : ℝ) * (1 / Real.sqrt d) = Real.sqrt d := by
      have hsq : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
      field_simp [hsqrt_pos.ne']; linarith
    linarith
  linarith

/-- Bezdek–Smurov–Bogataya–Bogatyi theorem (closed planks): for `1 ≤ d` and `0 < δ ≤ 1 - 1/√d`,
every finite closed-plank covering of `cubeAnnulus d p δ` has total width at least `1`. -/
theorem one_le_totalWidth_of_closedCovers_cubeAnnulus_of_le_one_sub_inv_sqrt {d : ℕ}
    (hd : 1 ≤ d) {p : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ : δ ≤ 1 - 1 / Real.sqrt d) {C : Finset (Plank (EuclideanSpace ℝ (Fin d)))}
    (hC : Plank.ClosedCovers C (cubeAnnulus d p δ)) :
    1 ≤ Plank.totalWidth C :=
  Plank.le_totalWidth_of_closedCovers_of_forall_openCovers
    (fun _ hC' ↦
      one_le_totalWidth_of_openCovers_cubeAnnulus_of_le_one_sub_inv_sqrt hd hδ₀ hδ hC') hC

/-- Quantitative non-diagonal total width bound: for any dimension `d ≥ 1`, if `totalWidth C ≤ 1`,
`ε > 0`, `α > 0`, and `√d - d * ε ≤ ∑ P ∈ C, EuclideanSpace.l1Norm P.crossNormal`, then the
subfamily of planks with `EuclideanSpace.l1Norm P.unitNormal < √d - d * α * ε` has total width at
most `1 / α`. -/
theorem totalWidth_nonDiag_le_inv {d : ℕ} (hd : 1 ≤ d)
    {C : Finset (Plank (EuclideanSpace ℝ (Fin d)))} {ε α : ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hW : Plank.totalWidth C ≤ 1)
    (hl1 : Real.sqrt d - (d : ℝ) * ε ≤ ∑ P ∈ C, EuclideanSpace.l1Norm P.crossNormal) :
    Plank.totalWidth
        (C.filter (fun P ↦ EuclideanSpace.l1Norm P.unitNormal < Real.sqrt d - (d : ℝ) * α * ε)) ≤
      1 / α := by
  classical
  let pred : Plank (EuclideanSpace ℝ (Fin d)) → Prop :=
    fun P ↦ EuclideanSpace.l1Norm P.unitNormal < Real.sqrt d - (d : ℝ) * α * ε
  let N := C.filter pred; let D := C.filter (fun P ↦ ¬ pred P)
  have hpart_w : Plank.totalWidth D + Plank.totalWidth N = Plank.totalWidth C := by
    rw [Plank.totalWidth_def, Plank.totalWidth_def, Plank.totalWidth_def, add_comm]
    exact Finset.sum_filter_add_sum_filter_not C pred Plank.width
  have hpart_l1 :
      (∑ P ∈ D, EuclideanSpace.l1Norm P.crossNormal) +
          (∑ P ∈ N, EuclideanSpace.l1Norm P.crossNormal) =
        ∑ P ∈ C, EuclideanSpace.l1Norm P.crossNormal := by
    rw [add_comm]
    exact Finset.sum_filter_add_sum_filter_not C pred (fun P ↦ EuclideanSpace.l1Norm P.crossNormal)
  have hD_le :
      ∑ P ∈ D, EuclideanSpace.l1Norm P.crossNormal ≤ Real.sqrt d * Plank.totalWidth D := by
    rw [Plank.totalWidth_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun P _ ↦ Plank.width_def P ▸ l1Norm_le_sqrt_mul_norm P.crossNormal
  have hN_le : ∑ P ∈ N, EuclideanSpace.l1Norm P.crossNormal ≤
      (Real.sqrt d - (d : ℝ) * α * ε) * Plank.totalWidth N := by
    rw [Plank.totalWidth_def, Finset.mul_sum]; refine Finset.sum_le_sum fun P hPN ↦ ?_
    have hlt := (Finset.mem_filter.mp hPN).2
    have hcross :
        EuclideanSpace.l1Norm P.crossNormal = P.width * EuclideanSpace.l1Norm P.unitNormal := by
      conv_lhs => rw [← P.width_smul_unitNormal]
      rw [EuclideanSpace.l1Norm_smul, abs_of_nonneg P.width_nonneg]
    rw [hcross]; nlinarith [P.width_pos]
  have hWC_le : Real.sqrt d * (Plank.totalWidth D + Plank.totalWidth N) ≤ Real.sqrt d := by
    rw [hpart_w]; nlinarith [Real.sqrt_nonneg d]
  have hupper : ∑ P ∈ C, EuclideanSpace.l1Norm P.crossNormal ≤
      Real.sqrt d - (d : ℝ) * α * ε * Plank.totalWidth N := by
    rw [← hpart_l1]; exact (add_le_add hD_le hN_le).trans (by linarith)
  rw [le_div_iff₀ hα]
  exact le_of_mul_le_mul_left (by linarith : (d : ℝ) * ε * (Plank.totalWidth N * α) ≤
    (d : ℝ) * ε * 1) (mul_pos (Nat.cast_pos.mpr hd) hε)

end SlabCellAndBezdekSmurov

/-! ### 5. Bezdek's cube annulus conjecture -/

section BezdekConjecture

/-- Dimension-$d$ instance of Bezdek's cube annulus conjecture: for every $p \in [0, 1]^d$ and
$0 < \delta \le 1 - 1/d$, every finite closed-plank covering of $Q \setminus (\delta_p Q)^\circ$
has total width at least $1$. -/
def BezdekCubeAnnulusConjectureAt (d : ℕ) : Prop :=
  ∀ (p : EuclideanSpace ℝ (Fin d)) (δ : ℝ),
    p ∈ unitCubeIcc d → 0 < δ → δ ≤ 1 - 1 / (d : ℝ) →
    ∀ C : Finset (Plank (EuclideanSpace ℝ (Fin d))),
      Plank.ClosedCovers C (cubeAnnulus d p δ) → 1 ≤ Plank.totalWidth C

lemma bezdekCubeAnnulusConjectureAt_def (d : ℕ) :
    BezdekCubeAnnulusConjectureAt d =
      (∀ (p : EuclideanSpace ℝ (Fin d)) (δ : ℝ),
        p ∈ unitCubeIcc d → 0 < δ → δ ≤ 1 - 1 / (d : ℝ) →
        ∀ C : Finset (Plank (EuclideanSpace ℝ (Fin d))),
          Plank.ClosedCovers C (cubeAnnulus d p δ) → 1 ≤ Plank.totalWidth C) := rfl

lemma bezdekCubeAnnulusConjectureAt_iff (d : ℕ) :
    BezdekCubeAnnulusConjectureAt d ↔
      ∀ (p : EuclideanSpace ℝ (Fin d)) (δ : ℝ),
        p ∈ unitCubeIcc d → 0 < δ → δ ≤ 1 - 1 / (d : ℝ) →
        ∀ C : Finset (Plank (EuclideanSpace ℝ (Fin d))),
          Plank.ClosedCovers C (cubeAnnulus d p δ) → 1 ≤ Plank.totalWidth C := Iff.rfl

/-- Bezdek's cube annulus conjecture (Bezdek 2003; Smurov–Bogataya–Bogatyi 2010): for every
dimension $d \ge 2$, every cube annulus $Q \setminus (\delta_p Q)^\circ$ with
$0 < \delta \le 1 - 1/d$ requires total plank width at least $1$. -/
def BezdekCubeAnnulusConjecture : Prop := ∀ d : ℕ, 2 ≤ d → BezdekCubeAnnulusConjectureAt d

lemma bezdekCubeAnnulusConjecture_def :
    BezdekCubeAnnulusConjecture = (∀ d : ℕ, 2 ≤ d → BezdekCubeAnnulusConjectureAt d) := rfl

lemma bezdekCubeAnnulusConjecture_iff :
    BezdekCubeAnnulusConjecture ↔
      ∀ d : ℕ, 2 ≤ d → BezdekCubeAnnulusConjectureAt d := Iff.rfl

/-- Dimension-$d$ Bezdek's cube annulus conjecture is equivalent to its open-plank formulation. -/
theorem bezdekCubeAnnulusConjectureAt_iff_openCovers (d : ℕ) :
    BezdekCubeAnnulusConjectureAt d ↔
      ∀ (p : EuclideanSpace ℝ (Fin d)) (δ : ℝ),
        p ∈ unitCubeIcc d → 0 < δ → δ ≤ 1 - 1 / (d : ℝ) →
        ∀ C : Finset (Plank (EuclideanSpace ℝ (Fin d))),
          Plank.OpenCovers C (cubeAnnulus d p δ) → 1 ≤ Plank.totalWidth C :=
  ⟨fun h p δ hp hδ₀ hδ₁ C hC ↦ h p δ hp hδ₀ hδ₁ C hC.closedCovers,
   fun h p δ hp hδ₀ hδ₁ _ hC ↦
     Plank.le_totalWidth_of_closedCovers_of_forall_openCovers (h p δ hp hδ₀ hδ₁) hC⟩

/-- Unconditional $d = 1$ base case of Bezdek's cube annulus conjecture (the range
$0 < \delta \le 1 - 1/1 = 0$ is empty). -/
theorem bezdekCubeAnnulusConjectureAt_one : BezdekCubeAnnulusConjectureAt 1 := by
  intro _ δ _ hδ₀ hδ₁; norm_num at hδ₁; linarith

/-- Threshold sharpness for Bezdek's conjecture: for every $d \ge 1$ (in particular every $d \ge 2$)
and every $\delta \in (1 - 1/d, 1)$, the lower bound $1 \le \mathrm{totalWidth}(C)$ fails for
closed-plank coverings of $Q \setminus (\delta_p Q)^\circ$. -/
theorem not_forall_le_totalWidth_of_gt_one_sub_inv {d : ℕ} (hd : 1 ≤ d) {δ : ℝ}
    (hδ₀ : 1 - 1 / (d : ℝ) < δ) (hδ₁ : δ < 1) :
    ¬ ∀ (p : EuclideanSpace ℝ (Fin d)),
        p ∈ unitCubeIcc d →
        ∀ C : Finset (Plank (EuclideanSpace ℝ (Fin d))),
          Plank.ClosedCovers C (cubeAnnulus d p δ) → 1 ≤ Plank.totalWidth C := by
  intro hall
  rcases exists_closedCovers_cubeAnnulus_totalWidth_lt_one_of_gt hd
      (zero_mem_unitCubeIcc d) hδ₀ hδ₁ with ⟨C, hC, hW⟩
  exact not_lt_of_ge (hall 0 (zero_mem_unitCubeIcc d) C hC) hW

end BezdekConjecture

end Convex
