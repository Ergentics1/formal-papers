module

public import PaperLib.Geometry.Convex.HomotheticCovering.ChordDistance
public import PaperLib.Geometry.Convex.Plank.CubeAnnulus
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# The Unit Crosspolytope: Coordinate Norms, Chord Distance, Vertices, and Octant Simplices

Boolean coordinate signs, $\ell_1$-norm triangle and octant bounds, coordinate $\ell_s$-norms, the
$d$-dimensional unit crosspolytope $K^d = \{x \in \mathbb{R}^d : \|x\|_1 \le 1\}$ and its
homothetic copies, exact parallel-chord length and Minkowski $K^d$-distance
$d_{K^d}(p, q) = \|p - q\|_1$, signed standard basis vertices and extreme points of $K^d$, and
octant $(d - 1)$-simplex facets $F_\sigma$ with their vertices and extreme points.

## Main declarations

- **Signs & coordinate norms**: `Convex.signVal`, `Convex.abs_eq_signVal_mul_of_nonneg`,
  `Convex.abs_eq_abs_signVal_mul`, `Convex.abs_sub_mul_signVal_decide`, `Convex.l1Norm_subadd`,
  `Convex.l1Norm_sub_comm`, `Convex.l1Norm_triangle`, `Convex.continuous_l1Norm`,
  `Convex.sum_signVal_mul_le_l1Norm`, `Convex.lpCoordNorm`, `Convex.lpCoordNorm_one_eq_l1Norm`,
  `Convex.lpCoordNorm_two_eq_norm`, `Convex.lpCoordNorm_sub_two_eq_dist`.
- **Unit crosspolytope & chord distance**: `Convex.unitCrossPolytope`,
  `Convex.homotheticCrossPolytope`, `Convex.interior_unitCrossPolytope_eq`,
  `Convex.frontier_unitCrossPolytope_eq`, `Convex.isConvexBody_unitCrossPolytope`,
  `Convex.diam_unitCrossPolytope`, `Convex.homotheticTranslate_unitCrossPolytope_eq`,
  `Convex.isHomotheticCover_unitCrossPolytope_iff`,
  `Convex.maxParallelChordLength_unitCrossPolytope`,
  `Convex.minkowskiChordDist_unitCrossPolytope_eq_l1Norm`.
- **Vertices & octant simplex facets**: `Convex.crossVertex`,
  `Convex.l1Norm_crossVertex_sub_eq_two`, `Convex.one_le_of_two_crossVertices_mem`,
  `Convex.unitCrossPolytope_eq_convexHull_crossVertices`,
  `Convex.extremePoints_unitCrossPolytope_eq`, `Convex.crossFacet`,
  `Convex.mem_crossFacet_of_mem_unitCrossPolytope`, `Convex.affineIndependent_crossFacet_vertices`,
  `Convex.crossFacet_eq_convexHull_vertices`, `Convex.extremePoints_crossFacet_eq`,
  `Convex.frontier_unitCrossPolytope_eq_iUnion_crossFacet`.
-/

@[expose] public section

open Metric Set
open EuclideanSpace (l1Norm l1Norm_def l1Norm_zero l1Norm_neg l1Norm_smul l1Norm_nonneg)
open scoped Affine Pointwise Topology

namespace Convex

/-! ### 1. Boolean signs, $\ell_1$-norm triangle helpers, and coordinate $\ell_s$-norms -/

section SignAndNorms
/-- Real sign `+1` or `-1` associated with `b : Bool` (`true ↦ 1`, `false ↦ -1`). -/
def signVal (b : Bool) : ℝ := if b then 1 else -1

theorem signVal_def (b : Bool) : signVal b = if b then 1 else -1 := rfl

@[simp, grind =] theorem signVal_true : signVal true = 1 := rfl

@[simp, grind =] theorem signVal_false : signVal false = -1 := rfl

@[simp] theorem signVal_not (b : Bool) : signVal (!b) = -signVal b := by cases b <;> norm_num

@[simp] theorem abs_signVal (b : Bool) : |signVal b| = 1 := by cases b <;> norm_num

@[simp] theorem signVal_mul_signVal_self (b : Bool) (x : ℝ) :
    signVal b * (signVal b * x) = x := by cases b <;> simp

@[simp] theorem signVal_mul_self (b : Bool) : signVal b * signVal b = 1 := by cases b <;> norm_num

/-- `Convex.signVal` is never zero. -/
theorem signVal_ne_zero (b : Bool) : signVal b ≠ 0 := by cases b <;> norm_num

/-- `Convex.signVal` is injective on `Bool`. -/
theorem signVal_injective : Function.Injective signVal := by
  rintro (_ | _) (_ | _) h <;> norm_num at h <;> rfl

/-- For any `b : Bool` and `x : ℝ`, `signVal b * x ≤ |x|`. -/
theorem signVal_mul_le_abs (b : Bool) (x : ℝ) : signVal b * x ≤ |x| := by
  cases b <;> simp [le_abs_self, neg_le_abs]

/-- If `0 ≤ signVal b * x`, then `|x| = signVal b * x`. -/
theorem abs_eq_signVal_mul_of_nonneg {b : Bool} {x : ℝ} (h : 0 ≤ signVal b * x) :
    |x| = signVal b * x := by rw [← one_mul |x|, ← abs_signVal b, ← abs_mul, abs_of_nonneg h]

/-- Multiplying `x : ℝ` by `signVal b` preserves absolute value. -/
theorem abs_eq_abs_signVal_mul (b : Bool) (x : ℝ) : |x| = |signVal b * x| := by
  rw [abs_mul, abs_signVal, one_mul]

private lemma signVal_decide_nonneg_mul (x : ℝ) : signVal (decide (0 ≤ x)) * x = |x| := by
  by_cases hx : 0 ≤ x
  · simp [hx, abs_of_nonneg hx]
  · simp [hx, abs_of_neg (not_le.mp hx)]

/-- Shifting `x` by `c * signVal (decide (0 ≤ x))` yields `| |x| - c |`. -/
theorem abs_sub_mul_signVal_decide (x c : ℝ) :
    |x - c * signVal (decide (0 ≤ x))| = |(|x| - c)| := by
  by_cases hx : 0 ≤ x
  · simp [hx, abs_of_nonneg hx]
  · rw [decide_eq_false hx, signVal_false, abs_of_neg (not_le.mp hx), ← abs_neg]; congr 1; ring

/-- Subadditivity of `EuclideanSpace.l1Norm` on `EuclideanSpace ℝ (Fin d)`. -/
theorem l1Norm_subadd {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    l1Norm (x + y) ≤ l1Norm x + l1Norm y :=
  EuclideanSpace.l1Norm_add_le x y

/-- Symmetry of `EuclideanSpace.l1Norm` on differences. -/
theorem l1Norm_sub_comm {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    l1Norm (x - y) = l1Norm (y - x) := by rw [← neg_sub, l1Norm_neg]

/-- Triangle inequality for `EuclideanSpace.l1Norm` on differences. -/
theorem l1Norm_triangle {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    l1Norm (x - z) ≤ l1Norm (x - y) + l1Norm (y - z) := by
  simpa only [sub_add_sub_cancel] using l1Norm_subadd (x - y) (y - z)

/-- Continuity of `EuclideanSpace.l1Norm` on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_l1Norm {d : ℕ} : Continuous (l1Norm (ι := Fin d)) :=
  EuclideanSpace.continuous_l1Norm

/-- Every signed coordinate sum `∑ i, signVal (σ i) * x i` is bounded above by `l1Norm x`. -/
theorem sum_signVal_mul_le_l1Norm {d : ℕ} (σ : Fin d → Bool) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, signVal (σ i) * x i ≤ l1Norm x := by
  rw [l1Norm_def]; exact Finset.sum_le_sum fun i _ ↦ signVal_mul_le_abs (σ i) (x i)

/-- Coordinate $\ell_s$-norm `(∑ i, |p i| ^ s) ^ (1 / s)` (`1 ≤ s`). -/
noncomputable def lpCoordNorm {d : ℕ} (s : ℝ) (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin d, |p i| ^ s) ^ (1 / s)

theorem lpCoordNorm_def {d : ℕ} (s : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    lpCoordNorm s p = (∑ i : Fin d, |p i| ^ s) ^ (1 / s) := rfl

/-- At exponent `s = 1`, `Convex.lpCoordNorm` coincides with `EuclideanSpace.l1Norm`. -/
theorem lpCoordNorm_one_eq_l1Norm {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    lpCoordNorm 1 p = l1Norm p := by simp [lpCoordNorm_def, l1Norm_def]

/-- At exponent `s = 2`, `Convex.lpCoordNorm` coincides with the Euclidean norm `‖p‖`. -/
theorem lpCoordNorm_two_eq_norm {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    lpCoordNorm 2 p = ‖p‖ := by
  rw [lpCoordNorm_def, ← Real.sqrt_eq_rpow]
  have hsum : ∑ i : Fin d, |p i| ^ (2 : ℝ) = ‖p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.rpow_two, Real.norm_eq_abs]
  rw [hsum, Real.sqrt_sq (norm_nonneg p)]

/-- At exponent `s = 2`, `lpCoordNorm 2 (p - q)` coincides with Euclidean distance `dist p q`. -/
theorem lpCoordNorm_sub_two_eq_dist {d : ℕ} (p q : EuclideanSpace ℝ (Fin d)) :
    lpCoordNorm 2 (p - q) = dist p q := by rw [lpCoordNorm_two_eq_norm, dist_eq_norm]
end SignAndNorms

/-! ### 2. The $d$-dimensional unit crosspolytope $K^d$ and its chord distance -/

section UnitCrossPolytope
/-- The $d$-dimensional **unit crosspolytope** $K^d = \{x \in \mathbb{R}^d : \|x\|_1 \le 1\}$. -/
def unitCrossPolytope (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | l1Norm x ≤ 1}

theorem unitCrossPolytope_def (d : ℕ) : unitCrossPolytope d = {x | l1Norm x ≤ 1} := rfl

@[simp, grind =] theorem mem_unitCrossPolytope_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCrossPolytope d ↔ l1Norm x ≤ 1 := Iff.rfl

/-- Closed $\ell_1$-ball $\{x : \|x - u\|_1 \le \lambda\}$ of radius `lam` centred at `u`. -/
def homotheticCrossPolytope {d : ℕ} (lam : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) := {x | l1Norm (x - u) ≤ lam}

theorem homotheticCrossPolytope_def {d : ℕ} (lam : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    homotheticCrossPolytope lam u = {x | l1Norm (x - u) ≤ lam} := rfl

@[simp, grind =] theorem mem_homotheticCrossPolytope_iff {d : ℕ} {lam : ℝ}
    {u x : EuclideanSpace ℝ (Fin d)} :
    x ∈ homotheticCrossPolytope lam u ↔ l1Norm (x - u) ≤ lam := Iff.rfl

/-- The origin belongs to `unitCrossPolytope d` in every dimension `d`. -/
theorem zero_mem_unitCrossPolytope (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ unitCrossPolytope d := by simp

/-- `unitCrossPolytope d` is symmetric under negation. -/
theorem neg_mem_unitCrossPolytope_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    -x ∈ unitCrossPolytope d ↔ x ∈ unitCrossPolytope d := by simp

/-- `unitCrossPolytope d` is convex. -/
theorem convex_unitCrossPolytope (d : ℕ) : Convex ℝ (unitCrossPolytope d) := by
  intro x hx y hy a b ha hb hab; rw [mem_unitCrossPolytope_iff] at hx hy ⊢
  calc l1Norm (a • x + b • y) ≤ l1Norm (a • x) + l1Norm (b • y) := l1Norm_subadd _ _
    _ = a * l1Norm x + b * l1Norm y := by
        rw [l1Norm_smul, l1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by linarith

/-- Every `homotheticCrossPolytope lam u` is convex. -/
theorem convex_homotheticCrossPolytope {d : ℕ} (lam : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (homotheticCrossPolytope lam u) := by
  intro x hx y hy a b ha hb hab; rw [mem_homotheticCrossPolytope_iff] at hx hy ⊢
  rw [show a • x + b • y - u = a • (x - u) + b • (y - u) by
    calc a • x + b • y - u = a • x + b • y - (a + b) • u := by rw [hab, one_smul]
      _ = a • (x - u) + b • (y - u) := by module]
  calc l1Norm (a • (x - u) + b • (y - u))
      ≤ l1Norm (a • (x - u)) + l1Norm (b • (y - u)) := l1Norm_subadd _ _
    _ = a * l1Norm (x - u) + b * l1Norm (y - u) := by
        rw [l1Norm_smul, l1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * lam + b * lam :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = lam := by rw [← add_mul, hab, one_mul]

/-- `unitCrossPolytope d` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_unitCrossPolytope (d : ℕ) : IsClosed (unitCrossPolytope d) :=
  isClosed_le continuous_l1Norm continuous_const

/-- `unitCrossPolytope d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_unitCrossPolytope (d : ℕ) : IsCompact (unitCrossPolytope d) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).of_isClosed_subset
    (isClosed_unitCrossPolytope d) fun x hx ↦ by
      rw [mem_closedBall_zero_iff]; exact (norm_le_l1Norm x).trans hx

/-- For `1 ≤ d`, `interior (unitCrossPolytope d) = {x | l1Norm x < 1}`. -/
theorem interior_unitCrossPolytope_eq {d : ℕ} (hd : 1 ≤ d) :
    interior (unitCrossPolytope d) = {x | l1Norm x < 1} := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (interior_maximal (fun _ hx ↦ mem_unitCrossPolytope_iff.mpr (le_of_lt hx))
      (isOpen_lt continuous_l1Norm continuous_const))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  let i₀ : Fin d := ⟨0, hd⟩; let b : Bool := decide (0 ≤ x i₀)
  let y := x - (-(r / 2)) • EuclideanSpace.single i₀ (signVal b)
  have hy_dist : dist y x < r := by
    rw [dist_eq_norm, show y - x = -((-(r / 2)) • EuclideanSpace.single i₀ (signVal b)) from
      sub_sub_cancel_left _ _, norm_neg, norm_smul, PiLp.norm_single, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_signVal, mul_one, abs_of_neg (by linarith)]; linarith
  have hy_mem : l1Norm y ≤ 1 := mem_unitCrossPolytope_iff.mp (interior_subset (hball hy_dist))
  have hy_i0 : |y i₀| = |x i₀| + r / 2 := by
    rw [show y i₀ = x i₀ - (-(r / 2)) * signVal b by simp [y, PiLp.smul_apply],
      abs_sub_mul_signVal_decide, sub_neg_eq_add, abs_of_pos (by positivity)]
  have hy_sum : l1Norm y = l1Norm x + r / 2 := by
    rw [l1Norm_def y, l1Norm_def x, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hy_i0]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, |y i| = ∑ i ∈ Finset.univ.erase i₀, |x i| :=
      Finset.sum_congr rfl fun i hi ↦ by simp [y, PiLp.smul_apply, (Finset.mem_erase.mp hi).1]
    linarith
  rw [mem_ofPred_eq]; linarith

/-- For `1 ≤ d`, `frontier (unitCrossPolytope d) = {x | l1Norm x = 1}`. -/
theorem frontier_unitCrossPolytope_eq {d : ℕ} (hd : 1 ≤ d) :
    frontier (unitCrossPolytope d) = {x | l1Norm x = 1} := by
  rw [(isClosed_unitCrossPolytope d).frontier_eq, interior_unitCrossPolytope_eq hd]
  ext x; simp only [mem_sdiff, mem_unitCrossPolytope_iff, mem_ofPred_eq, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- `unitCrossPolytope d` is a full-dimensional convex body for every `d : ℕ`. -/
theorem isConvexBody_unitCrossPolytope (d : ℕ) : IsConvexBody (unitCrossPolytope d) := by
  rw [isConvexBody_iff]
  refine ⟨convex_unitCrossPolytope d, isCompact_unitCrossPolytope d, ⟨0, ?_⟩⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have huniv : unitCrossPolytope 0 = univ := eq_univ_of_forall fun x ↦ by
      rw [mem_unitCrossPolytope_iff, Subsingleton.elim x 0, l1Norm_zero]; norm_num
    simp [huniv]
  · rw [interior_unitCrossPolytope_eq hd]; simp

/-- For `1 ≤ d`, the Euclidean diameter of `unitCrossPolytope d` is `2`. -/
theorem diam_unitCrossPolytope {d : ℕ} (hd : 1 ≤ d) :
    Metric.diam (unitCrossPolytope d) = 2 := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_) ?_
  · calc dist x y = ‖x - y‖ := dist_eq_norm x y
      _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ l1Norm x + l1Norm y := add_le_add (norm_le_l1Norm x) (norm_le_l1Norm y)
      _ ≤ 1 + 1 := add_le_add hx hy
      _ = 2 := by norm_num
  · let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have he₀ : e₀ ∈ unitCrossPolytope d := by
      rw [mem_unitCrossPolytope_iff, l1Norm_def,
        Finset.sum_eq_single ⟨0, hd⟩ (fun j _ hj ↦ by simp [e₀, hj]) (by simp)]; simp [e₀]
    have hdist : dist e₀ (-e₀) = 2 := by
      rw [dist_eq_norm, show e₀ - -e₀ = (2 : ℝ) • e₀ by module, norm_smul, PiLp.norm_single]
      norm_num
    exact hdist ▸ Metric.dist_le_diam_of_mem (isCompact_unitCrossPolytope d).isBounded he₀
      (neg_mem_unitCrossPolytope_iff.mpr he₀)

/-- Positive-ratio `homotheticTranslate` of `unitCrossPolytope d` equals
`homotheticCrossPolytope lam u`. -/
theorem homotheticTranslate_unitCrossPolytope_eq {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (u : EuclideanSpace ℝ (Fin d)) :
    homotheticTranslate (unitCrossPolytope d) lam u = homotheticCrossPolytope lam u := by
  ext x; rw [mem_homotheticTranslate_iff, mem_homotheticCrossPolytope_iff]
  refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rw [← hxy, add_sub_cancel_left, l1Norm_smul, abs_of_pos hlam]
    exact mul_le_of_le_one_right hlam.le hy
  · refine ⟨lam⁻¹ • (x - u), ?_, by rw [smul_inv_smul₀ hlam.ne', add_sub_cancel]⟩
    rw [mem_unitCrossPolytope_iff, l1Norm_smul, abs_of_pos (inv_pos.mpr hlam)]
    exact (inv_mul_le_iff₀ hlam).mpr (by linarith)

/-- Characterization of `IsHomotheticCover (unitCrossPolytope d) m lam X` for `0 < lam`. -/
theorem isHomotheticCover_unitCrossPolytope_iff {d m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {X : Finset (EuclideanSpace ℝ (Fin d))} :
    IsHomotheticCover (unitCrossPolytope d) m lam X ↔
      X.card ≤ m ∧ unitCrossPolytope d ⊆ ⋃ u ∈ X, homotheticCrossPolytope lam u := by
  rw [isHomotheticCover_iff]; simp_rw [homotheticTranslate_unitCrossPolytope_eq hlam]
  exact ⟨fun ⟨_, hcard, hcov⟩ ↦ ⟨hcard, hcov⟩, fun ⟨hcard, hcov⟩ ↦ ⟨hlam, hcard, hcov⟩⟩

/-- Exact maximal parallel-chord length of `unitCrossPolytope d` for `p ≠ q`. -/
theorem maxParallelChordLength_unitCrossPolytope {d : ℕ} {p q : EuclideanSpace ℝ (Fin d)}
    (hpq : p ≠ q) :
    maxParallelChordLength (unitCrossPolytope d) p q = 2 * dist p q / l1Norm (p - q) := by
  have hl1_pos : 0 < l1Norm (p - q) :=
    lt_of_le_of_ne (l1Norm_nonneg _) (Ne.symm (l1Norm_eq_zero_iff.not.mpr (sub_ne_zero.mpr hpq)))
  let s₀ := (l1Norm (p - q))⁻¹ • (q - p)
  have hs₀_mem : s₀ ∈ unitCrossPolytope d := by
    rw [mem_unitCrossPolytope_iff, l1Norm_smul, abs_of_pos (inv_pos.mpr hl1_pos),
      l1Norm_sub_comm q p, inv_mul_cancel₀ hl1_pos.ne']
  have hpar : s₀ - -s₀ = (2 * (l1Norm (p - q))⁻¹) • (q - p) := by simp only [s₀]; module
  have hdist₀ : dist (-s₀) s₀ = 2 * dist p q / l1Norm (p - q) := by
    rw [dist_eq_norm, show -s₀ - s₀ = (-2 * (l1Norm (p - q))⁻¹) • (q - p) by
      simp only [s₀]; module, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inv_pos.mpr hl1_pos), show |(-2 : ℝ)| = 2 by norm_num, ← dist_eq_norm,
      dist_comm q p]; ring
  rw [maxParallelChordLength_def]
  refine IsGreatest.csSup_eq ⟨⟨-s₀, neg_mem_unitCrossPolytope_iff.mpr hs₀_mem, s₀, hs₀_mem,
    ⟨2 * (l1Norm (p - q))⁻¹, hpar⟩, hdist₀.symm⟩, fun _ ⟨r, hr, s, hs, ⟨t, hts⟩, hEq⟩ ↦ ?_⟩
  subst hEq
  have ht_le : |t| ≤ 2 / l1Norm (p - q) := (le_div_iff₀ hl1_pos).mpr <| calc
    |t| * l1Norm (p - q) = l1Norm (t • (q - p)) := by rw [l1Norm_smul, l1Norm_sub_comm]
    _ = l1Norm (s - r) := by rw [← hts]
    _ ≤ l1Norm s + l1Norm (-r) := by simpa only [sub_eq_add_neg] using l1Norm_subadd s (-r)
    _ ≤ 1 + 1 := add_le_add hs (by simpa using hr)
    _ = 2 := by norm_num
  calc dist r s = ‖s - r‖ := by rw [dist_comm, dist_eq_norm]
    _ = |t| * dist p q := by rw [hts, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm]
    _ ≤ (2 / l1Norm (p - q)) * dist p q := mul_le_mul_of_nonneg_right ht_le dist_nonneg
    _ = 2 * dist p q / l1Norm (p - q) := by ring

/-- Exact Minkowski chord distance of `unitCrossPolytope d` equals `l1Norm (p - q)`. -/
theorem minkowskiChordDist_unitCrossPolytope_eq_l1Norm (d : ℕ)
    (p q : EuclideanSpace ℝ (Fin d)) :
    minkowskiChordDist (unitCrossPolytope d) p q = l1Norm (p - q) := by
  by_cases hpq : p = q
  · subst hpq; simp
  · have hdist : dist p q ≠ 0 := dist_ne_zero.mpr hpq
    have hl1 : l1Norm (p - q) ≠ 0 := l1Norm_eq_zero_iff.not.mpr (sub_ne_zero.mpr hpq)
    rw [minkowskiChordDist_eq_of_ne hpq, maxParallelChordLength_unitCrossPolytope hpq]
    field_simp [hdist, hl1]
end UnitCrossPolytope

/-! ### 3. Vertices and octant $(d - 1)$-simplex facets -/

section VerticesAndOctantFacets
/-- Signed standard basis vertex $\pm e_i$ of `unitCrossPolytope d` (`i : Fin d`, `b : Bool`). -/
noncomputable def crossVertex {d : ℕ} (i : Fin d) (b : Bool) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single i (signVal b)

theorem crossVertex_def {d : ℕ} (i : Fin d) (b : Bool) :
    crossVertex i b = EuclideanSpace.single i (signVal b) := rfl

@[simp, grind =] theorem crossVertex_apply {d : ℕ} (i : Fin d) (b : Bool) (j : Fin d) :
    crossVertex i b j = if j = i then signVal b else 0 := by
  simp [crossVertex_def, PiLp.single_apply]

@[simp] theorem l1Norm_crossVertex {d : ℕ} (i : Fin d) (b : Bool) :
    l1Norm (crossVertex i b) = 1 := by
  rw [l1Norm_def, Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji]) (by simp)]; simp

/-- Every `Convex.crossVertex` belongs to `unitCrossPolytope d`. -/
theorem crossVertex_mem_unitCrossPolytope {d : ℕ} (i : Fin d) (b : Bool) :
    crossVertex i b ∈ unitCrossPolytope d := by simp

/-- Negative witness: `2 • crossVertex i b` lies outside `unitCrossPolytope d`. -/
theorem two_smul_crossVertex_not_mem_unitCrossPolytope {d : ℕ} (i : Fin d) (b : Bool) :
    (2 : ℝ) • crossVertex i b ∉ unitCrossPolytope d := by
  rw [mem_unitCrossPolytope_iff, l1Norm_smul, l1Norm_crossVertex]; norm_num

/-- Injectivity of the vertex indexing `(i, b) ↦ crossVertex i b`. -/
theorem crossVertex_injective {d : ℕ} :
    Function.Injective (fun p : Fin d × Bool ↦ crossVertex p.1 p.2) := by
  rintro ⟨i, b⟩ ⟨j, b'⟩ h
  have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h
  simp only [crossVertex_apply, ↓reduceIte] at hi
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte] at hi; exact Prod.ext rfl (signVal_injective hi)
  · simp only [hij, ↓reduceIte] at hi; exact absurd hi (signVal_ne_zero b)

/-- Any two distinct vertices of `unitCrossPolytope d` are at $\ell_1$-distance `2`. -/
theorem l1Norm_crossVertex_sub_eq_two {d : ℕ} {i j : Fin d} {b b' : Bool}
    (hne : (i, b) ≠ (j, b')) : l1Norm (crossVertex i b - crossVertex j b') = 2 := by
  by_cases hij : i = j
  · subst hij; have hbb : b ≠ b' := fun h ↦ hne (congr_arg _ h)
    rw [l1Norm_def, Finset.sum_eq_single i (fun k _ hki ↦ by simp [PiLp.sub_apply, hki]) (by simp)]
    cases b <;> cases b' <;> simp at hbb ⊢ <;> norm_num
  · rw [l1Norm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, |(crossVertex i b - crossVertex j b') k| =
        0 := Finset.sum_eq_zero fun k hk ↦ by
      obtain ⟨hkj, hki⟩ := Finset.mem_erase.mp hk
      simp [PiLp.sub_apply, hkj, (Finset.mem_erase.mp hki).1]
    rw [hrest]; simp [PiLp.sub_apply, hij, Ne.symm hij]; norm_num

/-- Two distinct vertices in `homotheticCrossPolytope lam u` force `1 ≤ lam`. -/
theorem one_le_of_two_crossVertices_mem {d : ℕ} {i j : Fin d} {b b' : Bool} {lam : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} (hne : (i, b) ≠ (j, b'))
    (hi : crossVertex i b ∈ homotheticCrossPolytope lam u)
    (hj : crossVertex j b' ∈ homotheticCrossPolytope lam u) : 1 ≤ lam := by
  rw [mem_homotheticCrossPolytope_iff] at hi hj
  have h2 : (2 : ℝ) ≤ 2 * lam := calc
    (2 : ℝ) = l1Norm (crossVertex i b - crossVertex j b') :=
      (l1Norm_crossVertex_sub_eq_two hne).symm
    _ ≤ l1Norm (crossVertex i b - u) + l1Norm (u - crossVertex j b') := l1Norm_triangle _ _ _
    _ = l1Norm (crossVertex i b - u) + l1Norm (crossVertex j b' - u) := by rw [l1Norm_sub_comm u]
    _ ≤ lam + lam := add_le_add hi hj
    _ = 2 * lam := by ring
  linarith

/-- Signed coordinate expansion of any vector `v` in the vertices `crossVertex k (σ k)`. -/
theorem sum_signVal_mul_smul_crossVertex {d : ℕ} (σ : Fin d → Bool)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin d, (signVal (σ k) * v k) • crossVertex k (σ k) = v := by
  ext i; simp [Finset.sum_apply, crossVertex_apply, mul_ite, mul_zero,
    mul_comm (signVal (σ i) * v i) (signVal (σ i)), ← mul_assoc]

/-- Octant $(d - 1)$-simplex facet $F_\sigma$ of `unitCrossPolytope d`. -/
def crossFacet {d : ℕ} (σ : Fin d → Bool) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (∀ i : Fin d, 0 ≤ signVal (σ i) * x i) ∧ ∑ i : Fin d, signVal (σ i) * x i = 1}

theorem crossFacet_def {d : ℕ} (σ : Fin d → Bool) :
    crossFacet σ =
      {x | (∀ i : Fin d, 0 ≤ signVal (σ i) * x i) ∧ ∑ i : Fin d, signVal (σ i) * x i = 1} := rfl

@[simp, grind =] theorem mem_crossFacet_iff {d : ℕ} {σ : Fin d → Bool}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ crossFacet σ ↔
      (∀ i : Fin d, 0 ≤ signVal (σ i) * x i) ∧ ∑ i : Fin d, signVal (σ i) * x i = 1 := Iff.rfl

/-- Every point of `crossFacet σ` has $\ell_1$-norm `1`. -/
theorem l1Norm_eq_one_of_mem_crossFacet {d : ℕ} {σ : Fin d → Bool} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ crossFacet σ) : l1Norm x = 1 := by
  rw [mem_crossFacet_iff] at hx; rw [l1Norm_def, ← hx.2]
  exact Finset.sum_congr rfl fun i _ ↦ abs_eq_signVal_mul_of_nonneg (hx.1 i)

/-- Every `crossFacet σ` is contained in `unitCrossPolytope d`. -/
theorem crossFacet_subset_unitCrossPolytope {d : ℕ} (σ : Fin d → Bool) :
    crossFacet σ ⊆ unitCrossPolytope d :=
  fun _ hx ↦ mem_unitCrossPolytope_iff.mpr (l1Norm_eq_one_of_mem_crossFacet hx).le

/-- Any point of `unitCrossPolytope d` with signed coordinate sum `1` lies in `crossFacet σ`. -/
theorem mem_crossFacet_of_mem_unitCrossPolytope {d : ℕ} {σ : Fin d → Bool}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitCrossPolytope d)
    (hsum : ∑ i : Fin d, signVal (σ i) * x i = 1) : x ∈ crossFacet σ := by
  rw [mem_unitCrossPolytope_iff, l1Norm_def] at hx
  have heq := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    sub_nonneg.mpr (signVal_mul_le_abs (σ i) (x i))).mp <|
      le_antisymm (by rw [Finset.sum_sub_distrib, hsum]; linarith)
        (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (signVal_mul_le_abs (σ i) (x i)))
  refine mem_crossFacet_iff.mpr ⟨fun i ↦ ?_, hsum⟩
  rw [← sub_eq_zero.mp (heq i (Finset.mem_univ i))]; exact abs_nonneg _

/-- Every `crossFacet σ` is convex. -/
theorem convex_crossFacet {d : ℕ} (σ : Fin d → Bool) : Convex ℝ (crossFacet σ) := by
  intro x hx y hy a b ha hb hab; rw [mem_crossFacet_iff] at hx hy ⊢
  have hlin : ∀ i : Fin d, signVal (σ i) * (a • x + b • y) i =
      a * (signVal (σ i) * x i) + b * (signVal (σ i) * y i) := fun i ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  exact ⟨fun i ↦ by rw [hlin i]; exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),
    by simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2]; linarith⟩

/-- For each coordinate `k : Fin d`, `crossVertex k (σ k)` belongs to `crossFacet σ`. -/
theorem crossVertex_mem_crossFacet {d : ℕ} (σ : Fin d → Bool) (k : Fin d) :
    crossVertex k (σ k) ∈ crossFacet σ := by
  rw [mem_crossFacet_iff]; refine ⟨fun i ↦ by by_cases hik : i = k <;> simp [hik], ?_⟩
  rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik]) (by simp)]; simp

/-- The assignment `σ ↦ crossFacet σ` on `Fin d → Bool` is injective. -/
theorem crossFacet_injective {d : ℕ} : Function.Injective (crossFacet (d := d)) := by
  intro σ₁ σ₂ h; funext k
  have hk := (mem_crossFacet_iff.mp (h ▸ crossVertex_mem_crossFacet σ₁ k)).1 k
  simp only [crossVertex_apply, ↓reduceIte] at hk
  cases h1 : σ₁ k <;> cases h2 : σ₂ k <;> simp [h1, h2] at hk ⊢ <;> norm_num at hk

/-- The `d` vertices `k ↦ crossVertex k (σ k)` of `crossFacet σ` are affinely independent. -/
theorem affineIndependent_crossFacet_vertices {d : ℕ} (σ : Fin d → Bool) :
    AffineIndependent ℝ (fun k : Fin d ↦ crossVertex k (σ k)) := by
  refine (Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_).affineIndependent
  have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hg
  simp [Finset.sum_apply, crossVertex_apply] at hi; exact hi.resolve_right (signVal_ne_zero (σ i))

/-- Every `crossFacet σ` is the convex hull of its `d` vertices `crossVertex k (σ k)`. -/
theorem crossFacet_eq_convexHull_vertices {d : ℕ} (σ : Fin d → Bool) :
    crossFacet σ = convexHull ℝ (Set.range fun k : Fin d ↦ crossVertex k (σ k)) :=
  Subset.antisymm (fun x hx ↦ mem_convexHull_of_exists_fintype (fun k ↦ signVal (σ k) * x k)
      (fun k ↦ crossVertex k (σ k)) (mem_crossFacet_iff.mp hx).1 (mem_crossFacet_iff.mp hx).2
      mem_range_self (sum_signVal_mul_smul_crossVertex σ x))
    (convexHull_min (by rintro _ ⟨k, rfl⟩; exact crossVertex_mem_crossFacet σ k)
      (convex_crossFacet σ))

/-- For `1 ≤ d`, `frontier (unitCrossPolytope d) = ⋃ σ, crossFacet σ`. -/
theorem frontier_unitCrossPolytope_eq_iUnion_crossFacet {d : ℕ} (hd : 1 ≤ d) :
    frontier (unitCrossPolytope d) = ⋃ σ : Fin d → Bool, crossFacet σ := by
  rw [frontier_unitCrossPolytope_eq hd]; ext x; simp only [mem_ofPred_eq, mem_iUnion]
  refine ⟨fun hx ↦ ⟨fun i ↦ decide (0 ≤ x i), mem_crossFacet_iff.mpr ⟨fun i ↦ ?_, ?_⟩⟩,
    fun ⟨_, hx⟩ ↦ l1Norm_eq_one_of_mem_crossFacet hx⟩
  · rw [signVal_decide_nonneg_mul]; exact abs_nonneg _
  · simp_rw [signVal_decide_nonneg_mul]; rwa [← l1Norm_def]

/-- For `1 ≤ d`, `unitCrossPolytope d` is the convex hull of its `2d` signed basis vertices. -/
theorem unitCrossPolytope_eq_convexHull_crossVertices {d : ℕ} (hd : 1 ≤ d) :
    unitCrossPolytope d =
      convexHull ℝ (Set.range fun p : Fin d × Bool ↦ crossVertex p.1 p.2) := by
  let V := Set.range fun p : Fin d × Bool ↦ crossVertex p.1 p.2
  refine Subset.antisymm (fun x hx ↦ ?_)
    (convexHull_min (by rintro _ ⟨p, rfl⟩; exact crossVertex_mem_unitCrossPolytope p.1 p.2)
      (convex_unitCrossPolytope d))
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ V := by
    rw [show (0 : EuclideanSpace ℝ (Fin d)) =
      (1 / 2 : ℝ) • crossVertex ⟨0, hd⟩ true + (1 / 2 : ℝ) • crossVertex ⟨0, hd⟩ false by
        ext j; by_cases hj : j = ⟨0, hd⟩ <;> simp [hj]]
    exact (convex_convexHull ℝ V) (subset_convexHull ℝ V ⟨(⟨0, hd⟩, true), rfl⟩)
      (subset_convexHull ℝ V ⟨(⟨0, hd⟩, false), rfl⟩) (by norm_num) (by norm_num) (by norm_num)
  by_cases hx0 : x = 0; · exact hx0 ▸ h0
  have hl1 : 0 < l1Norm x :=
    lt_of_le_of_ne (l1Norm_nonneg x) (Ne.symm (l1Norm_eq_zero_iff.not.mpr hx0))
  have hy_fr : (l1Norm x)⁻¹ • x ∈ frontier (unitCrossPolytope d) := by
    rw [frontier_unitCrossPolytope_eq hd, mem_ofPred_eq, l1Norm_smul,
      abs_of_pos (inv_pos.mpr hl1), inv_mul_cancel₀ hl1.ne']
  rw [frontier_unitCrossPolytope_eq_iUnion_crossFacet hd] at hy_fr
  obtain ⟨σ, hyσ⟩ := mem_iUnion.mp hy_fr
  have hyV : (l1Norm x)⁻¹ • x ∈ convexHull ℝ V :=
    convexHull_mono (by rintro _ ⟨k, rfl⟩; exact ⟨(k, σ k), rfl⟩)
      (crossFacet_eq_convexHull_vertices σ ▸ hyσ)
  rw [← show (1 - l1Norm x) • (0 : EuclideanSpace ℝ (Fin d)) + l1Norm x • ((l1Norm x)⁻¹ • x) = x by
    simp [smul_inv_smul₀ hl1.ne']]
  exact (convex_convexHull ℝ V) h0 hyV (sub_nonneg.mpr (mem_unitCrossPolytope_iff.mp hx)) hl1.le
    (sub_add_cancel 1 (l1Norm x))

/-- For `1 ≤ d`, the extreme points of `unitCrossPolytope d` are its `2d` signed basis vertices. -/
theorem extremePoints_unitCrossPolytope_eq {d : ℕ} (hd : 1 ≤ d) :
    (unitCrossPolytope d).extremePoints ℝ =
      Set.range fun p : Fin d × Bool ↦ crossVertex p.1 p.2 := by
  refine Subset.antisymm (unitCrossPolytope_eq_convexHull_crossVertices hd ▸
    extremePoints_convexHull_subset) ?_
  rintro _ ⟨⟨i, b⟩, rfl⟩; rw [mem_extremePoints_iff_left]
  refine ⟨crossVertex_mem_unitCrossPolytope i b,
    fun y hy z hz ⟨c₁, c₂, hc₁, hc₂, hcsum, hcomb⟩ ↦ ?_⟩
  rw [mem_unitCrossPolytope_iff] at hy hz
  have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ signVal b * v i) hcomb
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, crossVertex_apply, ↓reduceIte,
    signVal_mul_self] at hcoord
  have hyi_le := (signVal_mul_le_abs b (y i)).trans (abs_apply_le_l1Norm y i)
  have hzi_le := (signVal_mul_le_abs b (z i)).trans (abs_apply_le_l1Norm z i)
  have hyi_eq : signVal b * y i = 1 := by nlinarith [abs_apply_le_l1Norm y i]
  have hy_l1 : l1Norm y = 1 := by nlinarith [signVal_mul_le_abs b (y i), abs_apply_le_l1Norm y i]
  have hyi_abs_eq : |y i| = 1 := le_antisymm ((abs_apply_le_l1Norm y i).trans_eq hy_l1)
    (hyi_eq ▸ signVal_mul_le_abs b (y i))
  have hyi_val : y i = signVal b := by simpa using congr_arg (signVal b * ·) hyi_eq
  have hrest : ∑ j ∈ Finset.univ.erase i, |y j| = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ |y j|) (Finset.mem_univ i)
    rw [← l1Norm_def, hy_l1, hyi_abs_eq] at hsplit; linarith
  have hrest_zero := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hrest
  ext j; by_cases hji : j = i
  · subst hji; simp [hyi_val]
  · simp [hji, abs_eq_zero.mp (hrest_zero j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))]

/-- The extreme points of `crossFacet σ` are precisely its `d` vertices `crossVertex k (σ k)`. -/
theorem extremePoints_crossFacet_eq {d : ℕ} (σ : Fin d → Bool) :
    (crossFacet σ).extremePoints ℝ = Set.range fun k : Fin d ↦ crossVertex k (σ k) := by
  refine Subset.antisymm (crossFacet_eq_convexHull_vertices σ ▸ extremePoints_convexHull_subset) ?_
  rintro _ ⟨k, rfl⟩
  refine inter_extremePoints_subset_extremePoints_of_subset
    (crossFacet_subset_unitCrossPolytope σ) ⟨crossVertex_mem_crossFacet σ k, ?_⟩
  rw [extremePoints_unitCrossPolytope_eq (Nat.one_le_of_lt k.2)]; exact ⟨(k, σ k), rfl⟩
end VerticesAndOctantFacets

end Convex
