/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Topology.PL.Interval
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import TauCeti.Geometry.Convex.Cone.FiniteDuality
import TauCeti.Geometry.Convex.Cone.Relations

/-!
# Polyhedral Normal Cones, Hoffman's Error Bound, and Projected-Gradient Error Bounds

Polyhedral error-bound theory in finite-dimensional real inner product spaces: inner-product
presentations of `TauCeti.IsConvexPolyhedron`, Farkas active-cone normal-cone characterization and
Carathéodory conic reduction, **Hoffman's error bound** (for half-space systems and affine slices),
the **Wang–Lin projected-gradient global linear error bound** and normal-cone affine regularity for
convex quadratic least squares on convex polyhedra, and concrete non-vacuity and non-polyhedral
unit-disk sharpness witnesses.

## Main declarations

* `TauCeti.isConvexPolyhedron_halfspaceInter`, `TauCeti.isConvexPolyhedron_iff_exists_inner_le`,
  `TauCeti.isConvexPolyhedron_box`, `TauCeti.isConvexPolyhedron_inter_affine`: inner-product
  characterizations and closure properties of convex polyhedra.
* `TauCeti.mem_active_cone_of_forall_inner_le_zero`,
  `TauCeti.exists_linearIndependent_nonneg_sum_eq`, `TauCeti.exists_hoffman_bound`,
  `TauCeti.exists_hoffman_bound_inter_affine`: polyhedral normal cone, Carathéodory support
  reduction, and Hoffman's global linear inequality error bounds.
* `TauCeti.polyhedralLeastSquaresOptSet`, `TauCeti.leastSquaresGrad`,
  `TauCeti.exists_polyhedral_projected_grad_residual_bound`,
  `TauCeti.exists_polyhedral_projected_grad_error_bound`,
  `TauCeti.norm_sub_proj_le_norm_add_of_normalCone`, `TauCeti.exists_polyhedral_affine_regularity`,
  `TauCeti.exists_polyhedral_affine_regularity_infDist`: Wang–Lin global linear projected-gradient
  error bounds and normal-cone affine regularity.
* `TauCeti.exists_projected_grad_error_bound_Icc_witness`,
  `TauCeti.exists_affine_regularity_unitBox_finTwo_witness`,
  `TauCeti.not_exists_affine_regularity_closedBall_finTwo`,
  `TauCeti.not_isConvexPolyhedron_closedBall_finTwo`,
  `TauCeti.not_exists_projected_grad_residual_bound_closedBall_finTwo`: non-vacuity and sharpness
  witnesses.
-/

@[expose] public section

noncomputable section

open Metric Set
open scoped RealInnerProductSpace

namespace TauCeti

private theorem hilbertProjection_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K₁ K₂ : Set E} (h : K₁ = K₂) (hne₁ : K₁.Nonempty) (hcomp₁ : IsComplete K₁)
    (hconv₁ : Convex ℝ K₁) (hne₂ : K₂.Nonempty) (hcomp₂ : IsComplete K₂)
    (hconv₂ : Convex ℝ K₂) (z : E) :
    GameTheory.hilbertProjection K₁ hne₁ hcomp₁ hconv₁ z =
      GameTheory.hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z := by
  subst h; rfl

/-! ### Inner-product presentations of convex polyhedra -/

section PolyhedronPresentation

/-- The empty set is a convex polyhedron in any real topological vector space. -/
theorem isConvexPolyhedron_empty {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] : IsConvexPolyhedron (∅ : Set E) :=
  isConvexPolyhedron_iff.mpr ⟨1, fun _ ↦ ContinuousAffineMap.const ℝ E 1, by ext x; simp⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A finite intersection of closed half-spaces `{x | ∀ i, ⟪a i, x⟫ ≤ b i}` is a convex
polyhedron. -/
theorem isConvexPolyhedron_halfspaceInter {ι : Type*} [Finite ι] (a : ι → E) (b : ι → ℝ) :
    IsConvexPolyhedron {x : E | ∀ i, ⟪a i, x⟫ ≤ b i} := by
  let g : ι → (E →ᴬ[ℝ] ℝ) := fun i ↦
    (innerSL ℝ (a i)).toContinuousAffineMap - ContinuousAffineMap.const ℝ E (b i)
  convert isConvexPolyhedron_setOf_forall g using 1
  ext x
  simp [g]

/-- In a finite-dimensional real inner product space, a subset is a convex polyhedron if and only
if it is cut out by finitely many inner-product inequalities `⟪a i, x⟫ ≤ b i`. -/
theorem isConvexPolyhedron_iff_exists_inner_le [FiniteDimensional ℝ E] {P : Set E} :
    IsConvexPolyhedron P ↔
      ∃ (m : ℕ) (a : Fin m → E) (b : Fin m → ℝ), P = {x : E | ∀ i, ⟪a i, x⟫ ≤ b i} := by
  constructor
  · intro hP
    obtain ⟨m, g, rfl⟩ := isConvexPolyhedron_iff.mp hP
    let a : Fin m → E := fun i ↦ (InnerProductSpace.toDual ℝ E).symm (g i).contLinear
    let b : Fin m → ℝ := fun i ↦ -g i 0
    refine ⟨m, a, b, ?_⟩
    ext x
    refine forall_congr' fun i ↦ ?_
    have hlin : ⟪a i, x⟫ = (g i).contLinear x := by simp [a]
    have hval : ⟪a i, x⟫ = g i x - g i 0 := by simpa [hlin] using (g i).contLinear_apply_vsub x 0
    simp only [hval, b]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rintro ⟨m, a, b, rfl⟩
    exact isConvexPolyhedron_halfspaceInter a b

/-- Every coordinate box `{x | ∀ i, l i ≤ x i ∧ x i ≤ u i}` in `EuclideanSpace ℝ (Fin n)` is a
convex polyhedron. -/
theorem isConvexPolyhedron_box {n : ℕ} (l u : Fin n → ℝ) :
    IsConvexPolyhedron {x : EuclideanSpace ℝ (Fin n) | ∀ i, l i ≤ x i ∧ x i ≤ u i} := by
  let coord : Fin n → (EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ) := fun i ↦
    (EuclideanSpace.proj i).toContinuousAffineMap
  let g : Fin n ⊕ Fin n → (EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ) :=
    Sum.elim (fun i ↦ ContinuousAffineMap.const ℝ _ (l i) - coord i)
      (fun i ↦ coord i - ContinuousAffineMap.const ℝ _ (u i))
  convert isConvexPolyhedron_setOf_forall g using 1
  ext x
  simp [g, coord, Sum.forall, forall_and]

/-- Intersecting a convex polyhedron with an affine fiber `{x | A x = y}` under a continuous
linear map into a finite-dimensional real inner product space yields a convex polyhedron. -/
theorem isConvexPolyhedron_inter_affine {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {P : Set E} (hP : IsConvexPolyhedron P)
    (A : E →L[ℝ] F) (y : F) :
    IsConvexPolyhedron {x ∈ P | A x = y} := by
  let e := stdOrthonormalBasis ℝ F
  let g : Fin (Module.finrank ℝ F) ⊕ Fin (Module.finrank ℝ F) → (E →ᴬ[ℝ] ℝ) :=
    Sum.elim
      (fun k ↦ ((innerSL ℝ (e k)).comp A).toContinuousAffineMap -
        ContinuousAffineMap.const ℝ E ⟪e k, y⟫)
      (fun k ↦ ContinuousAffineMap.const ℝ E ⟪e k, y⟫ -
        ((innerSL ℝ (e k)).comp A).toContinuousAffineMap)
  have haff : IsConvexPolyhedron {x : E | A x = y} := by
    convert isConvexPolyhedron_setOf_forall g using 1
    ext x
    simp only [Set.mem_ofPred_eq, Sum.forall, g, Sum.elim_inl, Sum.elim_inr]
    change A x = y ↔ (∀ k, ⟪e k, A x⟫ - ⟪e k, y⟫ ≤ 0) ∧ (∀ k, ⟪e k, y⟫ - ⟪e k, A x⟫ ≤ 0)
    refine ⟨fun h ↦ ⟨fun k ↦ by simp [h], fun k ↦ by simp [h]⟩, fun ⟨h₁, h₂⟩ ↦ e.repr.injective (by
      ext k; simp only [OrthonormalBasis.repr_apply_apply]; linarith [h₁ k, h₂ k])⟩
  simpa [Set.inter_def] using hP.inter haff

end PolyhedronPresentation

/-! ### Polyhedral normal cone and Hoffman's error bound -/

section HoffmanErrorBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem sum_dite_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (a : ι → E) (g : S → ℝ) :
    ∑ i : ι, (if hi : i ∈ S then g ⟨i, hi⟩ else 0) • a i = ∑ j : S, g j • a j.1 := by
  rw [show ∑ i : ι, (if hi : i ∈ S then g ⟨i, hi⟩ else 0) • a i =
      ∑ i ∈ S, (if hi : i ∈ S then g ⟨i, hi⟩ else 0) • a i from
      (Finset.sum_subset (Finset.subset_univ S) fun _ _ hi ↦ by simp [hi]).symm,
    ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]

/-- **Polyhedral normal-cone characterization (Farkas active-cone lemma).** At any point `p` of a
half-space polyhedron `{x | ∀ i, ⟪a i, x⟫ ≤ b i}` in a finite-dimensional real inner product space,
every normal vector `v` satisfying `⟪v, y - p⟫ ≤ 0` for all `y` in the polyhedron lies in the
conical hull of the active constraint normals `{a i | ⟪a i, p⟫ = b i}`. -/
theorem mem_active_cone_of_forall_inner_le_zero [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (a : ι → E) (b : ι → ℝ) {p v : E} (hp : ∀ i, ⟪a i, p⟫ ≤ b i)
    (hv : ∀ y : E, (∀ i, ⟪a i, y⟫ ≤ b i) → ⟪v, y - p⟫ ≤ 0) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, ⟪a i, p⟫ < b i → c i = 0) ∧ v = ∑ i, c i • a i := by
  classical
  let I : Finset ι := Finset.univ.filter fun i ↦ ⟪a i, p⟫ = b i
  let C : PointedCone ℝ E := PointedCone.hull ℝ (a '' (I : Set ι))
  have hvC : v ∈ C := by
    by_contra hvnot
    have hCfg : C.FG := Submodule.fg_span (I.finite_toSet.image a)
    obtain ⟨f, hfC, hfv⟩ := hCfg.exists_cone_dual_nonneg_and_lt_zero hvnot
    let d : E := (InnerProductSpace.toDual ℝ E).symm f.toContinuousLinearMap
    have hd (y : E) : ⟪d, y⟫ = f y := by simp [d]
    have hd_active : ∀ i ∈ I, ⟪a i, -d⟫ ≤ 0 := fun i hi ↦ by
      have h0 : 0 ≤ f (a i) := hfC (a i) (PointedCone.subset_hull ⟨i, hi, rfl⟩)
      rw [← hd (a i), real_inner_comm] at h0
      simpa [inner_neg_right] using neg_nonpos.mpr h0
    have hdv_pos : 0 < ⟪v, -d⟫ := by
      rw [inner_neg_right, real_inner_comm, hd v]; exact neg_pos.mpr hfv
    let M : ℝ := 1 + ∑ i : ι, ‖a i‖ * ‖d‖
    have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hM_bound (i : ι) : ⟪a i, -d⟫ ≤ M := by
      have h1 : ⟪a i, -d⟫ ≤ ‖a i‖ * ‖d‖ := by simpa [norm_neg] using real_inner_le_norm (a i) (-d)
      have h2 := Finset.single_le_sum (fun j _ ↦ mul_nonneg (norm_nonneg (a j)) (norm_nonneg d))
        (Finset.mem_univ i)
      linarith
    let J : Finset ι := Finset.univ.filter fun i ↦ ⟪a i, p⟫ < b i
    have ht_exists : ∃ t : ℝ, 0 < t ∧ ∀ i ∈ J, t * M ≤ b i - ⟪a i, p⟫ := by
      by_cases hJ : J.Nonempty
      · have hδ : 0 < J.inf' hJ fun i ↦ b i - ⟪a i, p⟫ :=
          (Finset.lt_inf'_iff hJ).mpr fun _ hi ↦ sub_pos.mpr (Finset.mem_filter.mp hi).2
        refine ⟨(J.inf' hJ fun i ↦ b i - ⟪a i, p⟫) / M, div_pos hδ hM_pos, fun i hi ↦ ?_⟩
        rw [div_mul_cancel₀ _ hM_pos.ne']
        exact Finset.inf'_le (fun j ↦ b j - ⟪a j, p⟫) hi
      · rw [Finset.not_nonempty_iff_eq_empty] at hJ
        exact ⟨1, zero_lt_one, fun i hi ↦ by simp [hJ] at hi⟩
    obtain ⟨t, ht_pos, htJ⟩ := ht_exists
    have hfeas : ∀ i, ⟪a i, p + t • (-d)⟫ ≤ b i := fun i ↦ by
      rw [inner_add_right, inner_smul_right]
      by_cases hi : ⟪a i, p⟫ = b i
      · linarith [mul_nonpos_of_nonneg_of_nonpos ht_pos.le
          (hd_active i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))]
      · have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_le_of_ne (hp i) hi⟩
        linarith [mul_le_mul_of_nonneg_left (hM_bound i) ht_pos.le, htJ i hiJ]
    have hcontra := hv (p + t • (-d)) hfeas
    rw [show p + t • (-d) - p = t • (-d) by abel, inner_smul_right] at hcontra
    linarith [mul_pos ht_pos hdv_pos]
  rw [show C = PointedCone.hull ℝ (Set.range fun j : I ↦ a j.1) by
    simp [C, show a '' (I : Set ι) = Set.range (fun j : I ↦ a j.1) by ext x; simp]] at hvC
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mp hvC
  refine ⟨fun i ↦ if hi : i ∈ I then (w ⟨i, hi⟩ : ℝ) else 0, fun i ↦ ?_,
    fun i hlt ↦ by simp [I, hlt.ne], ?_⟩
  · dsimp only
    split_ifs with hi
    · exact (w ⟨i, hi⟩).2
    · exact le_rfl
  · rw [sum_dite_smul I a (fun j ↦ (w j : ℝ))]
    simpa [Nonneg.coe_smul] using hw.symm

/-- **Carathéodory conic support reduction.** Every nonnegative linear combination of a finite
family of vectors can be rewritten as a nonnegative linear combination of a linearly independent
subfamily, without enlarging the support of the coefficient vector. -/
theorem exists_linearIndependent_nonneg_sum_eq {ι : Type*} [Fintype ι] {a : ι → E} {v : E}
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (hv : v = ∑ i, c i • a i) :
    ∃ (J : Finset ι) (μ : ι → ℝ),
      LinearIndependent ℝ (fun j : J ↦ a j.1) ∧ (∀ i, 0 ≤ μ i) ∧
      (∀ i, i ∉ J → μ i = 0) ∧ (∀ i, c i = 0 → μ i = 0) ∧ v = ∑ j ∈ J, μ j • a j := by
  classical
  generalize hn : (Finset.univ.filter fun i ↦ c i ≠ 0).card = n
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    let S : Finset ι := Finset.univ.filter fun i ↦ c i ≠ 0
    by_cases hli : LinearIndependent ℝ (fun j : S ↦ a j.1)
    · refine ⟨S, c, hli, hc, fun i hi ↦ by_contra fun h ↦ hi (Finset.mem_filter.mpr ⟨by simp, h⟩),
        fun _ h ↦ h, hv.trans (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_).symm⟩
      simp [show c i = 0 from by_contra fun h ↦ hi (Finset.mem_filter.mpr ⟨by simp, h⟩)]
    · rw [Fintype.not_linearIndependent_iff] at hli
      obtain ⟨g, hgsum, j₀, hj₀⟩ := hli
      have hg_pos : ∃ g' : S → ℝ, ∑ j : S, g' j • a j.1 = 0 ∧ ∃ j : S, 0 < g' j := by
        rcases lt_or_gt_of_ne hj₀ with hlt | hgt
        · exact ⟨-g, by simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hgsum, neg_zero],
            j₀, neg_pos.mpr hlt⟩
        · exact ⟨g, hgsum, j₀, hgt⟩
      obtain ⟨g', hg'sum, j₁, hj₁⟩ := hg_pos
      let k : ι → ℝ := fun i ↦ if hi : i ∈ S then g' ⟨i, hi⟩ else 0
      have hk_supp : ∀ i, c i = 0 → k i = 0 := fun i hci ↦ by simp [k, S, hci]
      have hk_sum : ∑ i, k i • a i = 0 := (sum_dite_smul S a g').trans hg'sum
      obtain ⟨s, _hs, hc', hss⟩ := exists_pos_sub_smul_nonneg_support_ssubset (c := c) (k := k)
        hc (Set.toFinite _) hk_supp ⟨j₁.1, by simpa [k, j₁.2] using hj₁⟩
      let c' : ι → ℝ := c - s • k
      have hc'_sum : v = ∑ i, c' i • a i := by
        rw [hv, show ∑ i, c' i • a i = (∑ i, c i • a i) - s • ∑ i, k i • a i by
          simp only [c', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul,
            Finset.sum_sub_distrib, mul_smul, Finset.smul_sum], hk_sum, smul_zero, sub_zero]
      have hS'_ssub : (Finset.univ.filter fun i ↦ c' i ≠ 0) ⊂ S := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun i hi ↦ Finset.mem_filter.mpr ⟨by simp, hss.1 (Finset.mem_filter.mp hi).2⟩,
          fun heq ↦ hss.2 fun i hi ↦ ?_⟩
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨by simp, hi⟩
        rw [← heq] at hiS; exact (Finset.mem_filter.mp hiS).2
      obtain ⟨J, μ, hJli, hμ0, hμJ, hμc', hvμ⟩ :=
        ih _ (hn ▸ Finset.card_lt_card hS'_ssub) hc' hc'_sum rfl
      exact ⟨J, μ, hJli, hμ0, hμJ, fun i hci ↦ hμc' i (by simp [hci, hk_supp i hci]), hvμ⟩

/-- Lower norm bound on a linearly independent finite family of vectors in a finite-dimensional
real inner product space, obtained by compactness of the unit sphere. -/
private theorem exists_norm_sum_smul_ge_of_linearIndependent
    {ι : Type*} (J : Finset ι) (a : ι → E) (hJ : LinearIndependent ℝ (fun j : J ↦ a j.1)) :
    ∃ c > 0, ∀ μ : ι → ℝ, Real.sqrt (∑ j ∈ J, (μ j) ^ 2) ≤ c * ‖∑ j ∈ J, μ j • a j‖ := by
  classical
  by_cases hne : J.Nonempty
  · have : Nonempty J := hne.to_subtype
    let T : EuclideanSpace ℝ J →L[ℝ] E := LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ ∑ j : J, w j • a j.1
        map_add' := fun _ _ ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
    have hT_inj : ∀ w : EuclideanSpace ℝ J, T w = 0 → w = 0 := fun w hw ↦ by
      ext j
      exact (Fintype.linearIndependent_iff.mp hJ) (fun j ↦ w j)
        (by simpa [T, Fintype.linearCombination_apply] using hw) j
    obtain ⟨j₀, hj₀⟩ := hne
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ J) 1).exists_isMinOn
      ⟨EuclideanSpace.single ⟨j₀, hj₀⟩ (1 : ℝ), by simp [PiLp.norm_single]⟩
      (continuous_norm.comp T.continuous).continuousOn
    have hδ_pos : 0 < ‖T w₀‖ := norm_pos_iff.mpr fun h0 ↦ by
      have hw0 : w₀ = 0 := hT_inj w₀ h0
      rw [Metric.mem_sphere, hw0, dist_zero_right, norm_zero] at hw₀_mem
      norm_num at hw₀_mem
    refine ⟨‖T w₀‖⁻¹, inv_pos.mpr hδ_pos, fun μ ↦ ?_⟩
    let w : EuclideanSpace ℝ J := (WithLp.equiv 2 (J → ℝ)).symm fun j : J ↦ μ j.1
    have hw_norm : ‖w‖ = Real.sqrt (∑ j ∈ J, (μ j) ^ 2) := by
      rw [EuclideanSpace.norm_eq, ← Finset.sum_coe_sort J fun j ↦ (μ j) ^ 2]
      exact congrArg Real.sqrt <|
        Finset.sum_congr rfl fun _ _ ↦ by simp [w, Real.norm_eq_abs, sq_abs]
    have hTw : T w = ∑ j ∈ J, μ j • a j := Finset.sum_coe_sort J fun j ↦ μ j • a j
    rw [← hw_norm, ← hTw]
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hunit : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : EuclideanSpace ℝ J) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hwn_pos.ne']
      have hle : ‖T w₀‖ ≤ ‖w‖⁻¹ * ‖T w‖ := by
        simpa [map_smul, norm_smul, norm_inv, norm_norm] using hw₀_min hunit
      have hmul : ‖T w₀‖ * ‖w‖ ≤ ‖T w‖ := by
        have h := mul_le_mul_of_nonneg_right hle hwn_pos.le
        rwa [mul_comm (‖w‖⁻¹), mul_assoc, inv_mul_cancel₀ hwn_pos.ne', mul_one] at h
      calc ‖w‖ = ‖T w₀‖⁻¹ * (‖T w₀‖ * ‖w‖) := (inv_mul_cancel_left₀ hδ_pos.ne' _).symm
        _ ≤ ‖T w₀‖⁻¹ * ‖T w‖ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hδ_pos.le)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, fun _ ↦ by simp [hne]⟩

/-- **Hoffman's linear inequality error bound.** For any nonempty half-space polyhedron
`P = {x | ∀ i, ⟪a i, x⟫ ≤ b i}` in a finite-dimensional real inner product space, the Euclidean
distance from any point `x` to `P` is bounded by a global constant multiple of the `ℓ²` constraint
violation `√(∑ i, (max 0 (⟪a i, x⟫ - b i)) ^ 2)`. -/
theorem exists_hoffman_bound [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (a : ι → E) (b : ι → ℝ) (hne : ({x : E | ∀ i, ⟪a i, x⟫ ≤ b i}).Nonempty) :
    ∃ c > 0, ∀ x : E,
      ‖x - GameTheory.hilbertProjection {x : E | ∀ i, ⟪a i, x⟫ ≤ b i} hne
        (isConvexPolyhedron_halfspaceInter a b).isClosed.isComplete
        (isConvexPolyhedron_halfspaceInter a b).convex x‖ ≤
        c * Real.sqrt (∑ i : ι, (max 0 (⟪a i, x⟫ - b i)) ^ 2) := by
  classical
  have hbound : ∀ J : Finset ι, ∃ cJ > 0,
      LinearIndependent ℝ (fun j : J ↦ a j.1) →
        ∀ μ : ι → ℝ, Real.sqrt (∑ j ∈ J, (μ j) ^ 2) ≤ cJ * ‖∑ j ∈ J, μ j • a j‖ := fun J ↦ by
    by_cases hJ : LinearIndependent ℝ (fun j : J ↦ a j.1)
    · obtain ⟨cJ, hcJ_pos, hcJ⟩ := exists_norm_sum_smul_ge_of_linearIndependent J a hJ
      exact ⟨cJ, hcJ_pos, fun _ ↦ hcJ⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hJ⟩
  choose cJ hcJ_pos hcJ using hbound
  let C : ℝ := 1 + ∑ J : Finset ι, cJ J
  have hC_pos : 0 < C :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun J _ ↦ (hcJ_pos J).le)
  have hcJ_le (J : Finset ι) : cJ J ≤ C := by
    have := Finset.single_le_sum (fun K _ ↦ (hcJ_pos K).le) (Finset.mem_univ J)
    linarith
  let P : Set E := {x : E | ∀ i, ⟪a i, x⟫ ≤ b i}
  have hP : IsConvexPolyhedron P := isConvexPolyhedron_halfspaceInter a b
  refine ⟨C, hC_pos, fun x ↦ ?_⟩
  let p := GameTheory.hilbertProjection P hne hP.isClosed.isComplete hP.convex x
  have hp : p ∈ P := GameTheory.hilbertProjection_mem P hne hP.isClosed.isComplete hP.convex x
  obtain ⟨c₀, hc₀_nonneg, hc₀_inact, hv_sum⟩ := mem_active_cone_of_forall_inner_le_zero a b hp
    fun y hy ↦ GameTheory.inner_hilbertProjection_le_zero hne hP.isClosed.isComplete hP.convex x hy
  obtain ⟨J, μ, hJli, hμ_nonneg, _hμJ, hμ_supp, hvμ⟩ :=
    exists_linearIndependent_nonneg_sum_eq hc₀_nonneg hv_sum
  have hμ_active (j : ι) : μ j * (⟪a j, p⟫ - b j) = 0 := by
    rcases (hp j).eq_or_lt with heq | hlt
    · simp [heq]
    · simp [hμ_supp j (hc₀_inact j hlt)]
  have hsq : ‖x - p‖ ^ 2 ≤
      C * ‖x - p‖ * Real.sqrt (∑ i : ι, (max 0 (⟪a i, x⟫ - b i)) ^ 2) := by
    have hinner : ‖x - p‖ ^ 2 = ∑ j ∈ J, μ j * (⟪a j, x⟫ - b j) := by
      rw [← real_inner_self_eq_norm_sq,
        show ⟪x - p, x - p⟫ = ⟪∑ j ∈ J, μ j • a j, x - p⟫ by rw [hvμ], sum_inner]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [real_inner_smul_left, inner_sub_right]; linarith [hμ_active j]
    have hmu_bound : Real.sqrt (∑ j ∈ J, (μ j) ^ 2) ≤ C * ‖x - p‖ :=
      (hcJ J hJli μ).trans <| by
        rw [← hvμ]; exact mul_le_mul_of_nonneg_right (hcJ_le J) (norm_nonneg _)
    calc ‖x - p‖ ^ 2 = ∑ j ∈ J, μ j * (⟪a j, x⟫ - b j) := hinner
      _ ≤ ∑ j ∈ J, μ j * max 0 (⟪a j, x⟫ - b j) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (le_max_right 0 _) (hμ_nonneg j)
      _ ≤ Real.sqrt (∑ j ∈ J, (μ j) ^ 2) *
            Real.sqrt (∑ j ∈ J, (max 0 (⟪a j, x⟫ - b j)) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt J μ (fun j ↦ max 0 (⟪a j, x⟫ - b j))
      _ ≤ (C * ‖x - p‖) * Real.sqrt (∑ i : ι, (max 0 (⟪a i, x⟫ - b i)) ^ 2) :=
          mul_le_mul hmu_bound (Real.sqrt_le_sqrt (Finset.sum_le_univ_sum_of_nonneg fun _ ↦
            sq_nonneg _)) (Real.sqrt_nonneg _) (mul_nonneg hC_pos.le (norm_nonneg _))
  by_cases h0 : ‖x - p‖ = 0
  · rw [h0]; exact mul_nonneg hC_pos.le (Real.sqrt_nonneg _)
  · exact le_of_mul_le_mul_left (by nlinarith) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

/-- **Hoffman's error bound for polyhedral affine slices.** For a convex polyhedron `P`, a
continuous linear map `A : E →L[ℝ] F` between finite-dimensional real inner product spaces, and
`yStar : F` such that `S = {x ∈ P | A x = yStar}` is nonempty, there is a constant `c > 0` such
that `‖x - proj_S x‖ ≤ c * ‖A x - yStar‖` for all `x ∈ P`. -/
theorem exists_hoffman_bound_inter_affine [FiniteDimensional ℝ E] {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {P : Set E} (hP : IsConvexPolyhedron P) (A : E →L[ℝ] F) (yStar : F)
    (hne : ({x ∈ P | A x = yStar}).Nonempty) :
    ∃ c > 0, ∀ x ∈ P,
      ‖x - GameTheory.hilbertProjection {x ∈ P | A x = yStar} hne
        (isConvexPolyhedron_inter_affine hP A yStar).isClosed.isComplete
        (isConvexPolyhedron_inter_affine hP A yStar).convex x‖ ≤
        c * ‖A x - yStar‖ := by
  obtain ⟨m, a, b, rfl⟩ := isConvexPolyhedron_iff_exists_inner_le.mp hP
  let e := stdOrthonormalBasis ℝ F
  let d := Module.finrank ℝ F
  let a' : Fin m ⊕ Fin d ⊕ Fin d → E :=
    Sum.elim a (Sum.elim (fun k ↦ A.adjoint (e k)) (fun k ↦ -A.adjoint (e k)))
  let b' : Fin m ⊕ Fin d ⊕ Fin d → ℝ :=
    Sum.elim b (Sum.elim (fun k ↦ ⟪e k, yStar⟫) (fun k ↦ -⟪e k, yStar⟫))
  have hS_eq : {x : E | ∀ idx, ⟪a' idx, x⟫ ≤ b' idx} =
      {x ∈ {x : E | ∀ i, ⟪a i, x⟫ ≤ b i} | A x = yStar} := by
    ext x
    simp only [Set.mem_ofPred_eq, Sum.forall, a', b', Sum.elim_inl, Sum.elim_inr,
      ContinuousLinearMap.adjoint_inner_left, inner_neg_left, neg_le_neg_iff]
    refine ⟨fun ⟨hxP, h₁, h₂⟩ ↦ ⟨hxP, e.repr.injective (by
      ext k; simp only [OrthonormalBasis.repr_apply_apply]; exact le_antisymm (h₁ k) (h₂ k))⟩,
      fun ⟨hxP, hAx⟩ ↦ ⟨hxP, fun k ↦ by rw [hAx], fun k ↦ by rw [hAx]⟩⟩
  have hne' : ({x : E | ∀ idx, ⟪a' idx, x⟫ ≤ b' idx}).Nonempty := by rwa [hS_eq]
  obtain ⟨c, hc_pos, hc⟩ := exists_hoffman_bound a' b' hne'
  refine ⟨c, hc_pos, fun x hxP ↦ ?_⟩
  rw [hilbertProjection_congr hS_eq.symm _ _ _ hne'
    (isConvexPolyhedron_halfspaceInter a' b').isClosed.isComplete
    (isConvexPolyhedron_halfspaceInter a' b').convex x]
  have hsum_eq : ∑ idx : Fin m ⊕ Fin d ⊕ Fin d, (max 0 (⟪a' idx, x⟫ - b' idx)) ^ 2 =
      ‖A x - yStar‖ ^ 2 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hzero : ∑ i : Fin m, (max 0 (⟪a i, x⟫ - b i)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [max_eq_left (sub_nonpos.mpr (hxP i))]
    have hpair (k : Fin d) :
        (max 0 (⟪e k, A x⟫ - ⟪e k, yStar⟫)) ^ 2 +
          (max 0 (-⟪e k, A x⟫ - -⟪e k, yStar⟫)) ^ 2 = ⟪e k, A x - yStar⟫ ^ 2 := by
      rw [inner_sub_right, show -⟪e k, A x⟫ - -⟪e k, yStar⟫ = -(⟪e k, A x⟫ - ⟪e k, yStar⟫) by ring]
      rcases le_total 0 (⟪e k, A x⟫ - ⟪e k, yStar⟫) with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]; ring
      · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h)]; ring
    simp only [a', b', Sum.elim_inl, Sum.elim_inr, hzero, zero_add,
      ContinuousLinearMap.adjoint_inner_left, inner_neg_left, ← Finset.sum_add_distrib]
    calc ∑ k : Fin d, ((max 0 (⟪e k, A x⟫ - ⟪e k, yStar⟫)) ^ 2 +
            (max 0 (-⟪e k, A x⟫ - -⟪e k, yStar⟫)) ^ 2)
        = ∑ k : Fin d, ⟪e k, A x - yStar⟫ ^ 2 := Finset.sum_congr rfl fun k _ ↦ hpair k
      _ = ‖A x - yStar‖ ^ 2 := by
          simpa [Real.norm_eq_abs, sq_abs] using e.sum_sq_norm_inner_right (A x - yStar)
  calc ‖x - GameTheory.hilbertProjection _ hne'
          (isConvexPolyhedron_halfspaceInter a' b').isClosed.isComplete
          (isConvexPolyhedron_halfspaceInter a' b').convex x‖
      ≤ c * Real.sqrt (∑ idx, (max 0 (⟪a' idx, x⟫ - b' idx)) ^ 2) := hc x
    _ = c * ‖A x - yStar‖ := by rw [hsum_eq, Real.sqrt_sq (norm_nonneg _)]

end HoffmanErrorBound

/-! ### Polyhedral least squares and Wang–Lin global linear error bound -/

section PolyhedralLeastSquares

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The set of minimizers of the convex quadratic least-squares objective `x ↦ ‖A x - b‖ ^ 2`
over a constraint set `P`. -/
def polyhedralLeastSquaresOptSet (A : E →L[ℝ] F) (b : F) (P : Set E) : Set E :=
  {x ∈ P | ∀ y ∈ P, ‖A x - b‖ ^ 2 ≤ ‖A y - b‖ ^ 2}

/-- Definitional unfolding of `TauCeti.polyhedralLeastSquaresOptSet`. -/
theorem polyhedralLeastSquaresOptSet_def (A : E →L[ℝ] F) (b : F) (P : Set E) :
    polyhedralLeastSquaresOptSet A b P =
      {x ∈ P | ∀ y ∈ P, ‖A x - b‖ ^ 2 ≤ ‖A y - b‖ ^ 2} :=
  rfl

/-- Membership characterization for `TauCeti.polyhedralLeastSquaresOptSet`. -/
@[simp, grind =]
theorem mem_polyhedralLeastSquaresOptSet_iff {A : E →L[ℝ] F} {b : F} {P : Set E} {x : E} :
    x ∈ polyhedralLeastSquaresOptSet A b P ↔ x ∈ P ∧ ∀ y ∈ P, ‖A x - b‖ ^ 2 ≤ ‖A y - b‖ ^ 2 :=
  Iff.rfl

/-- Every minimizer in `polyhedralLeastSquaresOptSet A b P` lies in `P`. -/
theorem polyhedralLeastSquaresOptSet_subset (A : E →L[ℝ] F) (b : F) (P : Set E) :
    polyhedralLeastSquaresOptSet A b P ⊆ P :=
  fun _ hx ↦ hx.1

/-- If `P` is closed, then `polyhedralLeastSquaresOptSet A b P` is closed. -/
theorem isClosed_polyhedralLeastSquaresOptSet {A : E →L[ℝ] F} {b : F} {P : Set E}
    (hP : IsClosed P) : IsClosed (polyhedralLeastSquaresOptSet A b P) := by
  have heq : polyhedralLeastSquaresOptSet A b P =
      P ∩ ⋂ y ∈ P, {x : E | ‖A x - b‖ ^ 2 ≤ ‖A y - b‖ ^ 2} := by
    ext x; simp [polyhedralLeastSquaresOptSet_def]
  rw [heq]
  exact hP.inter (isClosed_biInter fun _ _ ↦
    isClosed_le (((A.continuous.sub continuous_const).norm).pow 2) continuous_const)

/-- If `P` is convex, then `A` is constant on `polyhedralLeastSquaresOptSet A b P`. -/
theorem map_eq_of_mem_polyhedralLeastSquaresOptSet {A : E →L[ℝ] F} {b : F} {P : Set E}
    (hP : Convex ℝ P) {x y : E}
    (hx : x ∈ polyhedralLeastSquaresOptSet A b P)
    (hy : y ∈ polyhedralLeastSquaresOptSet A b P) :
    A x = A y := by
  have hmid : (2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • y ∈ P :=
    hP hx.1 hy.1 (by norm_num) (by norm_num) (by norm_num)
  let u := A x - b
  let v := A y - b
  have hnorm_eq : ‖u‖ ^ 2 = ‖v‖ ^ 2 := le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  have hmid_val : A ((2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • y) - b = (2 : ℝ)⁻¹ • (u + v) := by
    simp only [map_add, map_smul, u, v, smul_add]; module
  have hmin : ‖u‖ ^ 2 ≤ ‖(2 : ℝ)⁻¹ • (u + v)‖ ^ 2 := by
    rw [← hmid_val]; exact hx.2 _ hmid
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹), mul_pow] at hmin
  have hpara : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real u v, norm_sub_sq_real u v]; ring
  have hsub0 : ‖u - v‖ ^ 2 ≤ 0 := by linarith
  exact sub_left_inj.mp (sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm hsub0 (sq_nonneg _)))))

/-- On a convex set `P`, once any optimal point `xStar` exists, the optimal set equals the affine
slice `{x ∈ P | A x = A xStar}`. -/
theorem polyhedralLeastSquaresOptSet_eq_inter_affine {A : E →L[ℝ] F} {b : F} {P : Set E}
    (hP : Convex ℝ P) {xStar : E} (hxStar : xStar ∈ polyhedralLeastSquaresOptSet A b P) :
    polyhedralLeastSquaresOptSet A b P = {x ∈ P | A x = A xStar} := by
  ext x
  exact ⟨fun hx ↦ ⟨hx.1, map_eq_of_mem_polyhedralLeastSquaresOptSet hP hx hxStar⟩,
    fun ⟨hxP, hAx⟩ ↦ ⟨hxP, fun y hy ↦ by rw [hAx]; exact hxStar.2 y hy⟩⟩

/-- If `P` is convex, then `polyhedralLeastSquaresOptSet A b P` is convex. -/
theorem convex_polyhedralLeastSquaresOptSet {A : E →L[ℝ] F} {b : F} {P : Set E}
    (hP : Convex ℝ P) : Convex ℝ (polyhedralLeastSquaresOptSet A b P) := by
  by_cases hne : (polyhedralLeastSquaresOptSet A b P).Nonempty
  · obtain ⟨xStar, hxStar⟩ := hne
    rw [polyhedralLeastSquaresOptSet_eq_inter_affine hP hxStar]
    intro x hx y hy a b₀ ha hb hab
    exact ⟨hP hx.1 hy.1 ha hb hab, by
      rw [map_add, map_smul, map_smul, hx.2, hy.2, ← add_smul, hab, one_smul]⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact convex_empty

/-- If `P` is a convex polyhedron and `F` is finite-dimensional, then
`polyhedralLeastSquaresOptSet A b P` is a convex polyhedron. -/
theorem isConvexPolyhedron_polyhedralLeastSquaresOptSet [FiniteDimensional ℝ F]
    {A : E →L[ℝ] F} {b : F} {P : Set E} (hP : IsConvexPolyhedron P) :
    IsConvexPolyhedron (polyhedralLeastSquaresOptSet A b P) := by
  by_cases hne : (polyhedralLeastSquaresOptSet A b P).Nonempty
  · obtain ⟨xStar, hxStar⟩ := hne
    rw [polyhedralLeastSquaresOptSet_eq_inter_affine hP.convex hxStar]
    exact isConvexPolyhedron_inter_affine hP A (A xStar)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isConvexPolyhedron_empty

/-- Every nonempty compact constraint set admits a least-squares minimizer. -/
theorem nonempty_polyhedralLeastSquaresOptSet_of_isCompact (A : E →L[ℝ] F) (b : F) {P : Set E}
    (hne : P.Nonempty) (hcomp : IsCompact P) :
    (polyhedralLeastSquaresOptSet A b P).Nonempty := by
  obtain ⟨x, hxP, hmin⟩ := hcomp.exists_isMinOn hne
    (((A.continuous.sub continuous_const).norm).pow 2).continuousOn
  exact ⟨x, hxP, fun y hy ↦ hmin hy⟩

/-- The gradient `A.adjoint (A x - b)` of the half-squared least-squares objective
`x ↦ (1 / 2) * ‖A x - b‖ ^ 2`. -/
def leastSquaresGrad [CompleteSpace E] [CompleteSpace F] (A : E →L[ℝ] F) (b : F) (x : E) : E :=
  A.adjoint (A x - b)

/-- Definitional unfolding of `TauCeti.leastSquaresGrad`. -/
theorem leastSquaresGrad_def [CompleteSpace E] [CompleteSpace F] (A : E →L[ℝ] F) (b : F) :
    leastSquaresGrad A b = fun x ↦ A.adjoint (A x - b) :=
  rfl

/-- Evaluation formula for `TauCeti.leastSquaresGrad`. -/
@[simp, grind =]
theorem leastSquaresGrad_apply [CompleteSpace E] [CompleteSpace F] (A : E →L[ℝ] F) (b : F)
    (x : E) : leastSquaresGrad A b x = A.adjoint (A x - b) :=
  rfl

/-- Inner-product identity `⟪leastSquaresGrad A b x, d⟫ = ⟪A x - b, A d⟫`. -/
theorem inner_leastSquaresGrad [CompleteSpace E] [CompleteSpace F] (A : E →L[ℝ] F) (b : F)
    (x d : E) : ⟪leastSquaresGrad A b x, d⟫ = ⟪A x - b, A d⟫ :=
  ContinuousLinearMap.adjoint_inner_left A d (A x - b)

/-- First-order variational optimality inequality for a minimizer of the least-squares objective
over a convex set `P`: `0 ≤ ⟪leastSquaresGrad A b xStar, y - xStar⟫` for all `y ∈ P`. -/
theorem inner_leastSquaresGrad_nonneg_of_mem_optSet [CompleteSpace E] [CompleteSpace F]
    {A : E →L[ℝ] F} {b : F} {P : Set E} (hP : Convex ℝ P) {xStar : E}
    (hxStar : xStar ∈ polyhedralLeastSquaresOptSet A b P) {y : E} (hy : y ∈ P) :
    0 ≤ ⟪leastSquaresGrad A b xStar, y - xStar⟫ := by
  rw [inner_leastSquaresGrad]
  by_contra hlt
  push Not at hlt
  let u := A xStar - b
  let d := A (y - xStar)
  have hdenom : 0 < 1 + ‖d‖ ^ 2 := by positivity
  let t : ℝ := min 1 (-⟪u, d⟫ / (1 + ‖d‖ ^ 2))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) hdenom)
  have hzP : (1 - t) • xStar + t • y ∈ P :=
    hP hxStar.1 hy (by linarith [min_le_left (1 : ℝ) (-⟪u, d⟫ / (1 + ‖d‖ ^ 2))]) ht_pos.le (by ring)
  have hAz : A ((1 - t) • xStar + t • y) - b = u + t • d := by
    simp only [map_add, map_smul, map_sub, u, d, sub_smul, one_smul, smul_sub]; abel
  have hmin : ‖u‖ ^ 2 ≤ ‖u + t • d‖ ^ 2 := by rw [← hAz]; exact hxStar.2 _ hzP
  rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le] at hmin
  have h1 : 0 ≤ 2 * ⟪u, d⟫ + t * ‖d‖ ^ 2 := nonneg_of_mul_nonneg_right (by nlinarith) ht_pos
  have h2 : t * (1 + ‖d‖ ^ 2) ≤ -⟪u, d⟫ := (le_div_iff₀ hdenom).mp (min_le_right _ _)
  nlinarith

/-- **Wang–Lin projected-gradient global linear residual bound.** For convex quadratic least squares
over a convex polyhedron `P` with nonempty optimal set, the residual distance `‖A x - A xStar‖` is
globally bounded by a constant multiple of the projected-gradient step norm
`‖x - proj_P (x - leastSquaresGrad A b x)‖`. -/
theorem exists_polyhedral_projected_grad_residual_bound [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] {A : E →L[ℝ] F} {b : F} {P : Set E} (hP : IsConvexPolyhedron P)
    {xStar : E} (hxStar : xStar ∈ polyhedralLeastSquaresOptSet A b P) :
    ∃ τ > 0, ∀ x ∈ P,
      ‖A x - A xStar‖ ≤
        τ * ‖x - GameTheory.hilbertProjection P ⟨xStar, hxStar.1⟩ hP.isClosed.isComplete hP.convex
          (x - leastSquaresGrad A b x)‖ := by
  have hSne : ({x ∈ P | A x = A xStar}).Nonempty := ⟨xStar, hxStar.1, rfl⟩
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_hoffman_bound_inter_affine hP A (A xStar) hSne
  have hS_poly := isConvexPolyhedron_inter_affine hP A (A xStar)
  refine ⟨c₁ + ‖A‖, by linarith [norm_nonneg A], fun x hxP ↦ ?_⟩
  let S : Set E := {z ∈ P | A z = A xStar}
  let xOpt := GameTheory.hilbertProjection S hSne hS_poly.isClosed.isComplete hS_poly.convex x
  have hxOpt_S : xOpt ∈ S :=
    GameTheory.hilbertProjection_mem S hSne hS_poly.isClosed.isComplete hS_poly.convex x
  have hxOpt_opt : xOpt ∈ polyhedralLeastSquaresOptSet A b P := by
    rw [polyhedralLeastSquaresOptSet_eq_inter_affine hP.convex hxStar]; exact hxOpt_S
  have hxOpt_dist : ‖x - xOpt‖ ≤ c₁ * ‖A x - A xStar‖ := hc₁ x hxP
  let g := leastSquaresGrad A b x
  let p := GameTheory.hilbertProjection P ⟨xStar, hxStar.1⟩ hP.isClosed.isComplete hP.convex (x - g)
  have hproj_vi : ⟪(x - g) - p, xOpt - p⟫ ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero ⟨xStar, hxStar.1⟩ hP.isClosed.isComplete hP.convex
      (x - g) hxOpt_S.1
  have h1 : ⟪g, p - xOpt⟫ ≤ ⟪x - p, p - xOpt⟫ := by
    rw [show (x - g) - p = (x - p) - g by abel, show xOpt - p = -(p - xOpt) by abel,
      inner_neg_right, inner_sub_left] at hproj_vi
    linarith
  have h2 : ⟪x - p, p - xOpt⟫ ≤ ‖x - p‖ * ‖x - xOpt‖ := by
    rw [show p - xOpt = (x - xOpt) - (x - p) by abel, inner_sub_right, real_inner_self_eq_norm_sq]
    linarith [real_inner_le_norm (x - p) (x - xOpt), sq_nonneg ‖x - p‖]
  have hopt_vi : 0 ≤ ⟪leastSquaresGrad A b xOpt, p - xOpt⟫ :=
    inner_leastSquaresGrad_nonneg_of_mem_optSet hP.convex hxOpt_opt
      (GameTheory.hilbertProjection_mem _ _ _ _ _)
  have hres_inner : ⟪A x - A xOpt, A (p - xOpt)⟫ ≤ ‖x - p‖ * ‖x - xOpt‖ := by
    have hsub : ⟪A x - A xOpt, A (p - xOpt)⟫ =
        ⟪A x - b, A (p - xOpt)⟫ - ⟪A xOpt - b, A (p - xOpt)⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    rw [hsub, ← inner_leastSquaresGrad A b x, ← inner_leastSquaresGrad A b xOpt]
    linarith
  have hsq : ‖A x - A xStar‖ ^ 2 ≤ (c₁ + ‖A‖) * ‖A x - A xStar‖ * ‖x - p‖ := by
    rw [show A (p - xOpt) = (A x - A xOpt) - A (x - p) by simp only [map_sub]; abel,
      inner_sub_right, real_inner_self_eq_norm_sq] at hres_inner
    have hcs : ⟪A x - A xOpt, A (x - p)⟫ ≤ ‖A x - A xOpt‖ * (‖A‖ * ‖x - p‖) :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (A.le_opNorm (x - p)) (norm_nonneg _))
    rw [hxOpt_S.2] at hres_inner hcs
    nlinarith [norm_nonneg (x - p)]
  by_cases h0 : ‖A x - A xStar‖ = 0
  · rw [h0]; exact mul_nonneg (by linarith [norm_nonneg A]) (norm_nonneg _)
  · exact le_of_mul_le_mul_left (by nlinarith) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

/-- **Wang–Lin projected-gradient global linear error bound.** For convex quadratic least squares
over a convex polyhedron `P` with nonempty optimal set `X^* = polyhedralLeastSquaresOptSet A b P`,
the distance from any `x ∈ P` to `X^*` is globally bounded by a constant multiple of the
projected-gradient step norm `‖x - proj_P (x - leastSquaresGrad A b x)‖`. -/
theorem exists_polyhedral_projected_grad_error_bound [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] {A : E →L[ℝ] F} {b : F} {P : Set E} (hP : IsConvexPolyhedron P)
    (hne : (polyhedralLeastSquaresOptSet A b P).Nonempty) :
    ∃ κ > 0, ∀ x ∈ P,
      ‖x - GameTheory.hilbertProjection (polyhedralLeastSquaresOptSet A b P) hne
        (isClosed_polyhedralLeastSquaresOptSet hP.isClosed).isComplete
        (convex_polyhedralLeastSquaresOptSet hP.convex) x‖ ≤
        κ * ‖x - GameTheory.hilbertProjection P
          (Set.Nonempty.mono (polyhedralLeastSquaresOptSet_subset A b P) hne)
          hP.isClosed.isComplete hP.convex (x - leastSquaresGrad A b x)‖ := by
  let xStar := hne.choose
  have hxStar : xStar ∈ polyhedralLeastSquaresOptSet A b P := hne.choose_spec
  have hSne : ({x ∈ P | A x = A xStar}).Nonempty := ⟨xStar, hxStar.1, rfl⟩
  have hS_eq := polyhedralLeastSquaresOptSet_eq_inter_affine hP.convex hxStar
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_hoffman_bound_inter_affine hP A (A xStar) hSne
  obtain ⟨τ, hτ_pos, hτ⟩ := exists_polyhedral_projected_grad_residual_bound hP hxStar
  refine ⟨c₁ * τ, mul_pos hc₁_pos hτ_pos, fun x hxP ↦ ?_⟩
  rw [hilbertProjection_congr hS_eq hne _ _ hSne
    (isConvexPolyhedron_inter_affine hP A (A xStar)).isClosed.isComplete
    (isConvexPolyhedron_inter_affine hP A (A xStar)).convex x,
    hilbertProjection_congr rfl (Set.Nonempty.mono (polyhedralLeastSquaresOptSet_subset A b P) hne)
      _ _ ⟨xStar, hxStar.1⟩ hP.isClosed.isComplete hP.convex _]
  calc _ ≤ c₁ * ‖A x - A xStar‖ := hc₁ x hxP
    _ ≤ c₁ * (τ * _) := mul_le_mul_of_nonneg_left (hτ x hxP) hc₁_pos.le
    _ = (c₁ * τ) * _ := by ring

/-- **Normal-cone distance bridge.** For any nonempty complete convex set `P`, any `x ∈ P`, any
vector `g`, and any normal vector `v` to `P` at `x`, the projected step norm
`‖x - proj_P (x - g)‖` is bounded above by `‖g + v‖`. -/
theorem norm_sub_proj_le_norm_add_of_normalCone {P : Set E} (hne : P.Nonempty)
    (hcomp : IsComplete P) (hconv : Convex ℝ P) {x : E} (hx : x ∈ P) (g v : E)
    (hv : ∀ y ∈ P, ⟪v, y - x⟫ ≤ 0) :
    ‖x - GameTheory.hilbertProjection P hne hcomp hconv (x - g)‖ ≤ ‖g + v‖ := by
  have hx_eq : x = GameTheory.hilbertProjection P hne hcomp hconv (x + v) :=
    (GameTheory.eq_hilbertProjection_iff hne hcomp hconv).mpr
      ⟨hx, fun y hy ↦ by simpa [add_sub_cancel_left] using hv y hy⟩
  have hlip := (lipschitzWith_iff_dist_le_mul.mp
    (GameTheory.lipschitzWith_one_hilbertProjection P hne hcomp hconv)) (x + v) (x - g)
  rw [← hx_eq, dist_eq_norm, dist_eq_norm, show (x + v) - (x - g) = g + v by abel] at hlip
  simpa using hlip

/-- **Polyhedral affine regularity (pointwise normal-cone form).** If `P` is a convex polyhedron
and `{x ∈ P | A x = b}` is nonempty, then there is a global constant `ν > 0` such that
`ν * ‖A x - b‖ ≤ ‖leastSquaresGrad A b x + v‖` for every `x ∈ P` and every normal vector `v` to
`P` at `x`. -/
theorem exists_polyhedral_affine_regularity [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {A : E →L[ℝ] F} {b : F} {P : Set E} (hP : IsConvexPolyhedron P)
    (hfeas : ({x ∈ P | A x = b}).Nonempty) :
    ∃ ν > 0, ∀ x ∈ P, ∀ v : E, (∀ y ∈ P, ⟪v, y - x⟫ ≤ 0) →
      ν * ‖A x - b‖ ≤ ‖leastSquaresGrad A b x + v‖ := by
  obtain ⟨xStar, hxStarP, hAxStar⟩ := hfeas
  have hxStar_opt : xStar ∈ polyhedralLeastSquaresOptSet A b P :=
    ⟨hxStarP, fun _ _ ↦ by simp [hAxStar]⟩
  obtain ⟨τ, hτ_pos, hτ⟩ := exists_polyhedral_projected_grad_residual_bound hP hxStar_opt
  refine ⟨τ⁻¹, inv_pos.mpr hτ_pos, fun x hxP v hv ↦ ?_⟩
  have h1 : ‖A x - b‖ ≤ τ * ‖x - GameTheory.hilbertProjection P ⟨xStar, hxStarP⟩
      hP.isClosed.isComplete hP.convex (x - leastSquaresGrad A b x)‖ := by
    simpa [hAxStar] using hτ x hxP
  have h3 : ‖A x - b‖ ≤ τ * ‖leastSquaresGrad A b x + v‖ :=
    h1.trans <| mul_le_mul_of_nonneg_left (norm_sub_proj_le_norm_add_of_normalCone ⟨xStar, hxStarP⟩
      hP.isClosed.isComplete hP.convex hxP (leastSquaresGrad A b x) v hv) hτ_pos.le
  calc τ⁻¹ * ‖A x - b‖ ≤ τ⁻¹ * (τ * ‖leastSquaresGrad A b x + v‖) :=
        mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hτ_pos.le)
    _ = ‖leastSquaresGrad A b x + v‖ := inv_mul_cancel_left₀ hτ_pos.ne' _

/-- **Polyhedral affine regularity (`Metric.infDist` form).** If `P` is a convex polyhedron and
`{x ∈ P | A x = b}` is nonempty, then `ν * ‖A x - b‖` bounds the distance from `0` to the
translated normal cone `leastSquaresGrad A b x + N_P(x)` uniformly over `x ∈ P`. -/
theorem exists_polyhedral_affine_regularity_infDist [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] {A : E →L[ℝ] F} {b : F} {P : Set E} (hP : IsConvexPolyhedron P)
    (hfeas : ({x ∈ P | A x = b}).Nonempty) :
    ∃ ν > 0, ∀ x ∈ P,
      ν * ‖A x - b‖ ≤
        Metric.infDist (0 : E)
          ((fun v ↦ leastSquaresGrad A b x + v) '' {v : E | ∀ y ∈ P, ⟪v, y - x⟫ ≤ 0}) := by
  obtain ⟨ν, hν_pos, hν⟩ := exists_polyhedral_affine_regularity hP hfeas
  refine ⟨ν, hν_pos, fun x hxP ↦ ?_⟩
  have hne : ((fun v ↦ leastSquaresGrad A b x + v) ''
      {v : E | ∀ y ∈ P, ⟪v, y - x⟫ ≤ 0}).Nonempty :=
    ⟨leastSquaresGrad A b x + 0, 0, fun _ _ ↦ by simp, rfl⟩
  rw [Metric.le_infDist hne]
  rintro _ ⟨v, hv, rfl⟩
  simpa [dist_zero_left] using hν x hxP v hv

end PolyhedralLeastSquares

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- On `Set.Icc (0 : ℝ) 1` with `A = id` and `b = 0`, the unique least-squares minimizer is `0`. -/
theorem polyhedralLeastSquaresOptSet_id_zero_Icc :
    polyhedralLeastSquaresOptSet (ContinuousLinearMap.id ℝ ℝ) 0 (Set.Icc (0 : ℝ) 1) = {0} := by
  ext x
  simp only [mem_polyhedralLeastSquaresOptSet_iff, Set.mem_Icc, ContinuousLinearMap.id_apply,
    sub_zero, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hmin⟩ ↦ ?_, fun h ↦ by
    subst h
    exact ⟨⟨le_rfl, zero_le_one⟩, fun _ _ ↦ by simp [sq_nonneg]⟩⟩
  have hsq0 : x ^ 2 ≤ 0 := by simpa [Real.norm_eq_abs, sq_abs] using hmin 0 ⟨le_rfl, zero_le_one⟩
  exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg x))

/-- Positive non-vacuity witness on `ℝ`: on `P = Set.Icc (0 : ℝ) 1` with `A = id` and `b = 0`,
the Wang–Lin projected-gradient error bound holds. -/
theorem exists_projected_grad_error_bound_Icc_witness :
    let P : Set ℝ := Set.Icc (0 : ℝ) 1
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    have hP : IsConvexPolyhedron P := isConvexPolyhedron_Icc 0 1
    have hne : (polyhedralLeastSquaresOptSet A 0 P).Nonempty := by
      rw [polyhedralLeastSquaresOptSet_id_zero_Icc]; exact ⟨0, rfl⟩
    ∃ κ > 0, ∀ x ∈ P,
      ‖x - GameTheory.hilbertProjection (polyhedralLeastSquaresOptSet A 0 P) hne
        (isClosed_polyhedralLeastSquaresOptSet hP.isClosed).isComplete
        (convex_polyhedralLeastSquaresOptSet hP.convex) x‖ ≤
        κ * ‖x - GameTheory.hilbertProjection P
          (Set.Nonempty.mono (polyhedralLeastSquaresOptSet_subset A 0 P) hne)
          hP.isClosed.isComplete hP.convex (x - leastSquaresGrad A 0 x)‖ :=
  exists_polyhedral_projected_grad_error_bound (isConvexPolyhedron_Icc 0 1) <| by
    rw [polyhedralLeastSquaresOptSet_id_zero_Icc]; exact ⟨0, rfl⟩

/-- Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: on the unit box
`{x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}` with first-coordinate projection `A = EuclideanSpace.proj 0` and
`b = 0`, polyhedral affine regularity holds. -/
theorem exists_affine_regularity_unitBox_finTwo_witness :
    let B : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, (0 : ℝ) ≤ x i ∧ x i ≤ 1}
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    ∃ ν > 0, ∀ x ∈ B, ∀ v : EuclideanSpace ℝ (Fin 2), (∀ y ∈ B, ⟪v, y - x⟫ ≤ 0) →
      ν * ‖A x - 0‖ ≤ ‖leastSquaresGrad A 0 x + v‖ :=
  exists_polyhedral_affine_regularity (isConvexPolyhedron_box (fun _ ↦ 0) (fun _ ↦ 1))
    ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, rfl⟩

private lemma adjoint_proj_zero_finTwo (r : ℝ) :
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).adjoint r =
      r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left,
    EuclideanSpace.inner_single_left]
  simp [EuclideanSpace.proj, mul_comm]

/-- **Sharpness counterexample (non-polyhedral unit disk).** On the closed unit disk
`B = Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)` with `A = EuclideanSpace.proj 0` and
`b = 1` (tangent feasible point `(1, 0)`), no global affine regularity constant `ν > 0` exists. -/
theorem not_exists_affine_regularity_closedBall_finTwo :
    ¬ ∃ ν > 0, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ v : EuclideanSpace ℝ (Fin 2),
        (∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ⟪v, y - x⟫ ≤ 0) →
        ν * ‖EuclideanSpace.proj (0 : Fin 2) x - 1‖ ≤
          ‖leastSquaresGrad (EuclideanSpace.proj (0 : Fin 2)) 1 x + v‖ := by
  rintro ⟨ν, hν_pos, hν⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let ε : ℝ := min (1 / 2) (ν ^ 2 / 16)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_nu : ε ≤ ν ^ 2 / 16 := min_le_right _ _
  have h1mε_pos : 0 < 1 - ε := by linarith
  have hrad_nonneg : 0 ≤ 2 * ε - ε ^ 2 := by nlinarith
  let s : ℝ := Real.sqrt (2 * ε - ε ^ 2)
  let x : EuclideanSpace ℝ (Fin 2) := (1 - ε) • e₀ + s • e₁
  have hx0 : x 0 = 1 - ε := by simp [x, e₀, e₁]
  have hx1 : x 1 = s := by simp [x, e₀, e₁]
  have hx_norm_sq : ‖x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hx0, hx1]
    simp only [Real.norm_eq_abs, sq_abs, s, Real.sq_sqrt hrad_nonneg]; ring
  have hx_norm : ‖x‖ = 1 := by
    simpa [Real.sqrt_sq (norm_nonneg x)] using congrArg Real.sqrt hx_norm_sq
  let t : ℝ := ε / (1 - ε)
  have ht_pos : 0 < t := div_pos hε_pos h1mε_pos
  have hv_normal : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ⟪t • x, y - x⟫ ≤ 0 := fun y hy ↦ by
    have hy_norm : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hy
    rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, hx_norm_sq]
    have hcs : ⟪x, y⟫ ≤ 1 :=
      (real_inner_le_norm x y).trans (by rw [hx_norm, one_mul]; exact hy_norm)
    exact mul_nonpos_of_nonneg_of_nonpos ht_pos.le (by linarith)
  have hgrad_add :
      leastSquaresGrad (EuclideanSpace.proj (0 : Fin 2)) 1 x + t • x = (t * s) • e₁ := by
    rw [leastSquaresGrad_apply, show EuclideanSpace.proj (0 : Fin 2) x = x 0 from rfl, hx0,
      show (1 - ε) - 1 = -ε by ring, adjoint_proj_zero_finTwo]
    have hte : -ε + t * (1 - ε) = 0 := by simp [t, div_mul_cancel₀ ε h1mε_pos.ne']
    simp only [x, smul_add, smul_smul]
    rw [← add_assoc, ← add_smul, hte, zero_smul, zero_add]
  have hbound := hν x (by simp [Metric.mem_closedBall, hx_norm]) (t • x) hv_normal
  rw [show EuclideanSpace.proj (0 : Fin 2) x = x 0 from rfl, hx0, show (1 - ε) - 1 = -ε by ring,
    norm_neg, Real.norm_of_nonneg hε_pos.le, hgrad_add, norm_smul,
    Real.norm_of_nonneg (mul_nonneg ht_pos.le (Real.sqrt_nonneg _)),
    show ‖e₁‖ = 1 by simp [e₁, PiLp.norm_single], mul_one] at hbound
  have hmul : ν * (1 - ε) ≤ s := by
    have h1 : ε * ν ≤ ε * (s / (1 - ε)) := by
      rw [mul_comm ε ν]; simpa [t, div_mul_eq_mul_div, mul_div_assoc] using hbound
    exact (le_div_iff₀ h1mε_pos).mp (le_of_mul_le_mul_left h1 hε_pos)
  have hsq : (ν * (1 - ε)) ^ 2 ≤ 2 * ε - ε ^ 2 :=
    (sq_le_sq' (by nlinarith [Real.sqrt_nonneg (2 * ε - ε ^ 2)]) hmul).trans
      (Real.sq_sqrt hrad_nonneg).le
  nlinarith

/-- The closed unit disk in `EuclideanSpace ℝ (Fin 2)` is not a convex polyhedron. -/
theorem not_isConvexPolyhedron_closedBall_finTwo :
    ¬ IsConvexPolyhedron (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := fun hpoly ↦
  not_exists_affine_regularity_closedBall_finTwo <|
    exists_polyhedral_affine_regularity hpoly
      ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
        by simp [Metric.mem_closedBall, PiLp.norm_single], by simp [EuclideanSpace.proj]⟩

/-- **Sharpness counterexample for the Wang–Lin projected-gradient bound.** On the closed unit
disk `B = Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)` with `A = EuclideanSpace.proj 0`
and `b = 1`, no global linear projected-gradient residual error bound holds. -/
theorem not_exists_projected_grad_residual_bound_closedBall_finTwo :
    let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    have hne : B.Nonempty := ⟨0, by simp [B]⟩
    have hcomp : IsComplete B :=
      (isClosed_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (ε := 1)).isComplete
    have hconv : Convex ℝ B := convex_closedBall 0 1
    ¬ ∃ τ > 0, ∀ x ∈ B,
      ‖A x - 1‖ ≤ τ * ‖x - GameTheory.hilbertProjection B hne hcomp hconv
        (x - leastSquaresGrad A 1 x)‖ := by
  intro B A hne hcomp hconv ⟨τ, hτ_pos, hτ⟩
  refine not_exists_affine_regularity_closedBall_finTwo
    ⟨τ⁻¹, inv_pos.mpr hτ_pos, fun x hxB v hv ↦ ?_⟩
  have h3 : ‖A x - 1‖ ≤ τ * ‖leastSquaresGrad A 1 x + v‖ := (hτ x hxB).trans <|
    mul_le_mul_of_nonneg_left
      (norm_sub_proj_le_norm_add_of_normalCone hne hcomp hconv hxB (leastSquaresGrad A 1 x) v hv)
      hτ_pos.le
  calc τ⁻¹ * ‖A x - 1‖ ≤ τ⁻¹ * (τ * ‖leastSquaresGrad A 1 x + v‖) :=
        mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hτ_pos.le)
    _ = ‖leastSquaresGrad A 1 x + v‖ := inv_mul_cancel_left₀ hτ_pos.ne' _

end Witnesses

end TauCeti
