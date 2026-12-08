module

public import PaperLib.NumericalAnalysis.FiniteElement.EnhancedVelocity.Spaces

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Discrete Inverse Inequality, Exterior Orthogonality, and Discrete Gauss–Green Identity

This module establishes the discrete inverse inequality, exterior divergence orthogonality, and
global discrete Gauss–Green identity for the enhanced velocity mixed finite element method on
non-matching hyperrectangular meshes in `EuclideanSpace ℝ (Fin (n + 1))`.

## Main declarations

* `PaperLib.FiniteElement.affine_intervalIntegral_deriv_sq_le`: sharp 1D affine inverse estimate
  $\int_a^b \varphi'(t)^2\,dt \le \frac{12}{(b - a)^2} \int_a^b \varphi(t)^2\,dt$.
* `PaperLib.FiniteElement.norm_enhancedDiv_le`: global discrete inverse inequality
  $\|\nabla \cdot \mathbf{u}_h\|_{L^2(\Omega)} \le \sqrt{12(n + 1)}\,\sigma\gamma\,h^{-1}
  \|\mathbf{u}_h\|_{L^2(\Omega)}$ on $(\gamma, \sigma)$-quasi-uniform meshes.
* `PaperLib.FiniteElement.inner_pressure_sub_proj_enhancedDiv_exterior_eq_zero`: exterior
  divergence orthogonality $(p - \Pi_h p, \nabla \cdot \mathbf{u}_h)_{\Omega \setminus \Omega^*}
  = 0$.
* `PaperLib.FiniteElement.discrete_gauss_green`: global discrete Gauss–Green identity
  $(\nabla p, \mathbf{u}_h)_\Omega + (p, \nabla \cdot \mathbf{u}_h)_\Omega =
  \langle \mathbf{u}_h \cdot \nu, p \rangle_{\partial\Omega}$.
* `PaperLib.FiniteElement.twoBlockUnitFlux`, `PaperLib.FiniteElement.twoBlockUnitFlux_conforming`,
  `PaperLib.FiniteElement.discrete_gauss_green_twoBlockUnitFlux`: concrete 2D non-matching witness.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal BigOperators InnerProductSpace

namespace PaperLib.FiniteElement

open _root_.FiniteElement

private abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-! ### 1. Local Measure and Functional Helpers -/

section Helpers

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

private lemma finiteMeasure_cell (T : RectCell n) :
    IsFiniteMeasure (volume.restrict (T.openSet : Set (Vec n))) :=
  ⟨by simpa using T.volume_openSet_ne_top.lt_top⟩

private lemma finiteMeasure_face (T : RectCell n) (i : Fin (n + 1)) :
    IsFiniteMeasure (volume.restrict (T.faceSet i)) :=
  ⟨by simpa using (T.volume_faceSet_ne_top i).lt_top⟩

private lemma measurableSet_faceSet (T : RectCell n) (i : Fin (n + 1)) :
    MeasurableSet (T.faceSet i) := by
  rw [RectCell.faceSet_def]; exact (openBox _ _).isOpen.measurableSet

private lemma measurable_coord_euclid {m : ℕ} (i : Fin m) :
    Measurable fun x : EuclideanSpace ℝ (Fin m) ↦ x i :=
  ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ))).measurable

private lemma nonempty_of_measure_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : 0 < μ s) : s.Nonempty := by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; simp [h] at hs

private lemma memLp_of_continuousOn_cell (T : RectCell n) {E : Type*} [NormedAddCommGroup E]
    {f : Vec n → E} (hf : ContinuousOn f T.closedSet) :
    MemLp f 2 (volume.restrict (T.openSet : Set (Vec n))) := by
  have := finiteMeasure_cell T
  obtain ⟨C, hC⟩ := T.isCompact_closedSet.exists_bound_of_continuousOn hf
  exact MemLp.of_bound
    ((hf.mono T.openSet_subset_closedSet).aestronglyMeasurable T.openSet.isOpen.measurableSet) C
    ((ae_restrict_mem T.openSet.isOpen.measurableSet).mono fun x hx ↦
      hC x (T.openSet_subset_closedSet hx))

private lemma memLp_restrict_cell {E : Type*} [NormedAddCommGroup E] {mesh : EnhancedMesh n Ω}
    (T : mesh.Elem) {f : Vec n → E} (hf : MemLp f 2 (volume.restrict (Ω : Set (Vec n)))) :
    MemLp f 2 (volume.restrict ((mesh.cell T).openSet : Set (Vec n))) :=
  hf.mono_measure (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (mesh.cell_subset T)) le_rfl)

private lemma memLp_of_measurable_bound_cell (T : RectCell n) {f : Vec n → ℝ} (hf : Measurable f)
    (C : ℝ) (hC : ∀ x, |f x| ≤ C) : MemLp f 2 (volume.restrict (T.openSet : Set (Vec n))) := by
  have := finiteMeasure_cell T
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

private lemma faceFluxAt_eq_of_mem (mesh : EnhancedMesh n Ω) (α : FluxDof mesh) (T : mesh.Elem)
    (i : Fin (n + 1)) (s : Bool) (k : mesh.FaceIdx T i s) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ ((mesh.facePart T i s).sub k).set) : faceFluxAt mesh α T i s y = α T i s k := by
  classical simp only [faceFluxAt_def]; rw [Finset.sum_eq_single k]
  · simp only [hy, ↓reduceIte]
  · intro m _ hne
    simp only [Set.disjoint_left.mp ((mesh.facePart T i s).pairwise_disjoint hne.symm) hy,
      ↓reduceIte]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma abs_faceFluxAt_le (mesh : EnhancedMesh n Ω) (α : FluxDof mesh) (T : mesh.Elem)
    (i : Fin (n + 1)) (s : Bool) (y : EuclideanSpace ℝ (Fin n)) :
    |faceFluxAt mesh α T i s y| ≤ ∑ k : mesh.FaceIdx T i s, |α T i s k| := by
  classical simp only [faceFluxAt_def]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by split_ifs <;> simp)

private lemma measurable_faceFluxAt_dropCoord (mesh : EnhancedMesh n Ω) (α : FluxDof mesh)
    (T : mesh.Elem) (i : Fin (n + 1)) (s : Bool) :
    Measurable fun x : Vec n ↦ faceFluxAt mesh α T i s (dropCoord i x) := by
  classical simp only [faceFluxAt_def]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    Measurable.ite ((((mesh.facePart T i s).sub k).isOpen_set.preimage
      (continuous_dropCoord i)).measurableSet) measurable_const measurable_const

private lemma onCell_of_mem {mesh : EnhancedMesh n Ω} {T : mesh.Elem} {x : Vec n}
    (hx : x ∈ (mesh.cell T).openSet) (v : ℝ) : onCell mesh T x v = v := by
  classical simp only [onCell_def, hx, ↓reduceIte]

private lemma onCell_of_notMem {mesh : EnhancedMesh n Ω} {T : mesh.Elem} {x : Vec n}
    (hx : x ∉ (mesh.cell T).openSet) (v : ℝ) : onCell mesh T x v = 0 := by
  classical simp only [onCell_def, hx, ↓reduceIte]

private lemma measurable_onCell (mesh : EnhancedMesh n Ω) (T : mesh.Elem) {f : Vec n → ℝ}
    (hf : Measurable f) : Measurable fun x ↦ onCell mesh T x (f x) := by
  classical
  simp only [onCell_def]
  exact Measurable.ite (mesh.cell T).openSet.isOpen.measurableSet hf measurable_const

private def coordSplit {m : ℕ} (i : Fin (m + 1)) : ℝ × EuclideanSpace ℝ (Fin m) ≃ᵐ Vec m :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm).trans <|
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm).trans <|
      MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)

private lemma coordSplit_apply {m : ℕ} (i : Fin (m + 1)) (p : ℝ × EuclideanSpace ℝ (Fin m)) :
    coordSplit i p = insertCoord i p.1 p.2 := by
  ext j; refine Fin.succAboveCases i ?_ (fun r ↦ ?_) j
  · exact (Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i p.1 p.2.ofLp).trans
      (insertCoord_apply_self i p.1 p.2).symm
  · exact (Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) i p.1 p.2.ofLp r).trans
      (insertCoord_apply_succAbove i p.1 p.2 r).symm

private lemma measurePreserving_coordSplit {m : ℕ} (i : Fin (m + 1)) :
    MeasurePreserving (coordSplit i) (volume.prod volume) volume :=
  ((PiLp.volume_preserving_toLp (Fin (m + 1))).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm).comp
    ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin m)))

private lemma measurable_reconstructVelocityFun (mesh : EnhancedMesh n Ω) (α : FluxDof mesh) :
    Measurable (reconstructVelocityFun mesh α) := by
  conv => arg 1; ext x; rw [reconstructVelocityFun_def]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun i ↦ Finset.measurable_sum Finset.univ fun T _ ↦ measurable_onCell mesh T
      ((((measurable_const.sub (measurable_coord_euclid i)).div_const _).mul
        (measurable_faceFluxAt_dropCoord mesh α T i false)).add
        ((((measurable_coord_euclid i).sub measurable_const).div_const _).mul
          (measurable_faceFluxAt_dropCoord mesh α T i true))))

private lemma abs_reconstructVelocityFun_coord_le (mesh : EnhancedMesh n Ω) (α : FluxDof mesh)
    (x : Vec n) (i : Fin (n + 1)) :
    |reconstructVelocityFun mesh α x i| ≤
      2 * ∑ T : mesh.Elem, ∑ j : Fin (n + 1), ∑ s : Bool, ∑ k : mesh.FaceIdx T j s,
        |α T j s k| := by
  let A := ∑ T : mesh.Elem, ∑ j : Fin (n + 1), ∑ s : Bool, ∑ k : mesh.FaceIdx T j s, |α T j s k|
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  by_cases hex : ∃ T : mesh.Elem, x ∈ (mesh.cell T).openSet
  · rcases hex with ⟨T, hxT⟩; rw [reconstructVelocityFun_apply_of_mem_cell mesh α T i hxT]
    have hh := (mesh.cell T).side_pos i
    have hw1 : |((mesh.cell T).hi i - x i) / (mesh.cell T).side i| ≤ 1 := by
      rw [abs_of_pos (div_pos (sub_pos.mpr ((mesh.cell T).mem_openSet_iff.mp hxT i).2) hh),
        div_le_one hh, RectCell.side_def]; linarith [((mesh.cell T).mem_openSet_iff.mp hxT i).1]
    have hw2 : |(x i - (mesh.cell T).lo i) / (mesh.cell T).side i| ≤ 1 := by
      rw [abs_of_pos (div_pos (sub_pos.mpr ((mesh.cell T).mem_openSet_iff.mp hxT i).1) hh),
        div_le_one hh, RectCell.side_def]; linarith [((mesh.cell T).mem_openSet_iff.mp hxT i).2]
    have hfl : ∀ s : Bool, |faceFluxAt mesh α T i s (dropCoord i x)| ≤ A := fun s ↦
      (abs_faceFluxAt_le mesh α T i s _).trans <|
        (Finset.single_le_sum (f := fun s' : Bool ↦ ∑ k : mesh.FaceIdx T i s', |α T i s' k|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)).trans <|
        (Finset.single_le_sum
          (f := fun j : Fin (n + 1) ↦ ∑ s' : Bool, ∑ k : mesh.FaceIdx T j s', |α T j s' k|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ i)).trans <|
        Finset.single_le_sum (f := fun K : mesh.Elem ↦
            ∑ j : Fin (n + 1), ∑ s' : Bool, ∑ k : mesh.FaceIdx K j s', |α K j s' k|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ T)
    exact ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul])).trans
      ((add_le_add (mul_le_mul hw1 (hfl false) (abs_nonneg _) zero_le_one)
        (mul_le_mul hw2 (hfl true) (abs_nonneg _) zero_le_one)).trans_eq (by ring))
  · push Not at hex; rw [reconstructVelocityFun_def]; change |∑ T : mesh.Elem, _| ≤ 2 * A
    rw [Finset.sum_eq_zero fun T _ ↦ onCell_of_notMem (hex T) _, abs_zero]; linarith

private lemma norm_reconstructVelocityFun_le (mesh : EnhancedMesh n Ω) (α : FluxDof mesh)
    (x : Vec n) :
    ‖reconstructVelocityFun mesh α x‖ ≤ Real.sqrt (n + 1 : ℝ) *
      (2 * ∑ T : mesh.Elem, ∑ j : Fin (n + 1), ∑ s : Bool, ∑ k : mesh.FaceIdx T j s,
        |α T j s k|) := by
  let A : ℝ := ∑ T : mesh.Elem, ∑ j : Fin (n + 1), ∑ s : Bool, ∑ k : mesh.FaceIdx T j s,
    |α T j s k|
  have _hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin (n + 1), ‖reconstructVelocityFun mesh α x i‖ ^ 2 ≤
      (n + 1 : ℝ) * (2 * A) ^ 2 := by
    have hterm : ∀ i : Fin (n + 1), ‖reconstructVelocityFun mesh α x i‖ ^ 2 ≤ (2 * A) ^ 2 :=
      fun i ↦ by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_reconstructVelocityFun_coord_le mesh α x i) 2
    exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one])
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    ((Real.sqrt_mul (by positivity) _).trans
      (congrArg _ (Real.sqrt_sq (by positivity))))

private lemma abs_cell_div_coord_le (mesh : EnhancedMesh n Ω) (α : FluxDof mesh)
    (T : mesh.Elem) (i : Fin (n + 1)) (x : Vec n) :
    |(faceFluxAt mesh α T i true (dropCoord i x) -
        faceFluxAt mesh α T i false (dropCoord i x)) / (mesh.cell T).side i| ≤
      ((∑ kPlus : mesh.FaceIdx T i true, |α T i true kPlus|) +
        (∑ kMinus : mesh.FaceIdx T i false, |α T i false kMinus|)) / (mesh.cell T).side i := by
  rw [abs_div, abs_of_pos ((mesh.cell T).side_pos i)]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add
    (abs_faceFluxAt_le mesh α T i true _) (abs_faceFluxAt_le mesh α T i false _)))
    ((mesh.cell T).side_pos i).le

private lemma pressureProjVal_coeFn_ae_on_cell (mesh : EnhancedMesh n Ω)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set (Vec n)))) (T : mesh.Elem) :
    ∀ᵐ x ∂volume.restrict ((mesh.cell T).openSet : Set (Vec n)),
      (pressureProjVal mesh p : Vec n → ℝ) x = (mesh.cell T).measure⁻¹ *
        ∫ y in ((mesh.cell T).openSet : Set (Vec n)), (p : Vec n → ℝ) y := by
  classical
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (SetLike.coe_subset_coe.mpr (mesh.cell_subset T)) (pressureProjVal_coeFn_ae mesh p),
    ae_restrict_mem (mesh.cell T).openSet.isOpen.measurableSet] with x hx hxT
  rw [hx, Finset.sum_eq_single T]
  · exact ite_eq_left hxT
  · intro K _ hne
    exact ite_eq_right (Set.disjoint_left.mp (mesh.pairwise_disjoint hne.symm) hxT)
  · intro hT; exact absurd (Finset.mem_univ T) hT

end Helpers

/-! ### 2. Discrete Inverse Inequality and Exterior Divergence Orthogonality -/

section InverseAndExterior

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- Sharp 1D affine inverse estimate on `[a, b]` (`a < b`):
for `φ(t) = ((b - t) / (b - a)) * c₀ + ((t - a) / (b - a)) * c₁`,
`∫_a^b φ'(t)^2 dt ≤ (12 / (b - a)^2) ∫_a^b φ(t)^2 dt`. -/
theorem affine_intervalIntegral_deriv_sq_le {a b : ℝ} (hab : a < b) (c₀ c₁ : ℝ) :
    ∫ _ in a..b, ((c₁ - c₀) / (b - a)) ^ 2 ≤
      (12 / (b - a) ^ 2) *
        ∫ t in a..b, (((b - t) / (b - a)) * c₀ + ((t - a) / (b - a)) * c₁) ^ 2 := by
  have hh : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hlhs : ∫ _ in a..b, ((c₁ - c₀) / (b - a)) ^ 2 = (c₁ - c₀) ^ 2 / (b - a) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp [hh]
  let A : ℝ := ((c₁ - c₀) / (b - a)) ^ 2
  let B : ℝ := 2 * ((b * c₀ - a * c₁) / (b - a)) * ((c₁ - c₀) / (b - a))
  let C : ℝ := ((b * c₀ - a * c₁) / (b - a)) ^ 2
  have hquad : ∀ t : ℝ,
      (((b - t) / (b - a)) * c₀ + ((t - a) / (b - a)) * c₁) ^ 2 = A * t ^ 2 + B * t + C :=
    fun t ↦ by dsimp only [A, B, C]; field_simp [hh]; ring
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ B * t) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ A * t ^ 2) volume a b :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable a b
  have hrhs_eval : ∫ t in a..b, (((b - t) / (b - a)) * c₀ + ((t - a) / (b - a)) * c₁) ^ 2 =
      ((b - a) / 3) * (c₀ ^ 2 + c₀ * c₁ + c₁ ^ 2) := by
    simp_rw [hquad]
    rw [intervalIntegral.integral_add (hint2.add hint1) intervalIntegrable_const,
      intervalIntegral.integral_add hint2 hint1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      integral_id, integral_pow]
    norm_num; dsimp only [A, B, C]; field_simp [hh]; ring
  rw [hlhs, hrhs_eval]
  have hdiff : (12 / (b - a) ^ 2) * (((b - a) / 3) * (c₀ ^ 2 + c₀ * c₁ + c₁ ^ 2)) -
      (c₁ - c₀) ^ 2 / (b - a) = 3 * (c₀ + c₁) ^ 2 / (b - a) := by field_simp [hh]; ring
  have _hpos : 0 < b - a := sub_pos.mpr hab
  linarith [show 0 ≤ 3 * (c₀ + c₁) ^ 2 / (b - a) by positivity]

private lemma integrableOn_face_intervalIntegral (T : RectCell n) (i : Fin (n + 1)) {f : Vec n → ℝ}
    (hf : Measurable f) (C : ℝ) (hC : ∀ x ∈ (T.openSet : Set (Vec n)), |f x| ≤ C) :
    IntegrableOn (fun y ↦ ∫ t in (T.lo i)..(T.hi i), f (insertCoord i t y))
      (T.faceSet i) volume := by
  have := finiteMeasure_cell T
  have hf_int : IntegrableOn f (T.openSet : Set (Vec n)) volume :=
    Integrable.of_bound hf.aestronglyMeasurable (max C 0)
      ((ae_restrict_mem T.openSet.isOpen.measurableSet).mono fun x hx ↦
        (hC x hx).trans (le_max_left _ _))
  have hpre : (coordSplit i) ⁻¹' (T.openSet : Set (Vec n)) =
      Ioo (T.lo i) (T.hi i) ×ˢ T.faceSet i := by
    ext ⟨t, y⟩; simp [coordSplit_apply, T.insertCoord_mem_openSet_iff, mem_Ioo]
  have hprod : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ f (insertCoord i p.1 p.2))
      ((volume.restrict (Ioo (T.lo i) (T.hi i))).prod (volume.restrict (T.faceSet i))) := by
    have h1 : Integrable (fun p ↦ f (coordSplit i p))
        ((volume.restrict (Ioo (T.lo i) (T.hi i))).prod (volume.restrict (T.faceSet i))) := by
      rw [Measure.prod_restrict, ← hpre]
      exact ((measurePreserving_coordSplit i).integrableOn_comp_preimage
        (coordSplit i).measurableEmbedding).mpr hf_int
    exact h1.congr (ae_of_all _ fun p ↦ by simp [coordSplit_apply])
  have hprod_right : Integrable
      (fun y ↦ ∫ t in Ioo (T.lo i) (T.hi i), f (insertCoord i t y))
      (volume.restrict (T.faceSet i)) := hprod.integral_prod_right
  exact hprod_right.congr (ae_of_all _ fun y ↦ by
    dsimp only; rw [intervalIntegral.integral_of_le (T.lt i).le, integral_Ioc_eq_integral_Ioo])

private lemma memLp_reconstructVelocityFun_coord (mesh : EnhancedMesh n Ω) (α : FluxDof mesh)
    (T : mesh.Elem) (i : Fin (n + 1)) :
    MemLp (fun x ↦ reconstructVelocityFun mesh α x i) 2
      (volume.restrict ((mesh.cell T).openSet : Set (Vec n))) :=
  memLp_of_measurable_bound_cell (mesh.cell T)
    ((measurable_coord_euclid i).comp (measurable_reconstructVelocityFun mesh α)) _
    fun x ↦ abs_reconstructVelocityFun_coord_le mesh α x i

private lemma cell_div_norm_sq_le (mesh : EnhancedMesh n Ω) {γ σ : ℝ}
    (hq : mesh.IsQuasiUniform γ σ) (α : FluxDof mesh) (T : mesh.Elem) :
    ∫ x in ((mesh.cell T).openSet : Set (Vec n)), (enhancedDivFun mesh α x) ^ 2 ≤
      12 * (n + 1 : ℝ) * σ ^ 2 * γ ^ 2 * mesh.meshSize⁻¹ ^ 2 *
        ∫ x in ((mesh.cell T).openSet : Set (Vec n)), ‖reconstructVelocityFun mesh α x‖ ^ 2 := by
  let d : Fin (n + 1) → Vec n → ℝ := fun i x ↦
    (faceFluxAt mesh α T i true (dropCoord i x) -
      faceFluxAt mesh α T i false (dropCoord i x)) / (mesh.cell T).side i
  have hmeas_d : ∀ i, Measurable (d i) := fun i ↦
    ((measurable_faceFluxAt_dropCoord mesh α T i true).sub
      (measurable_faceFluxAt_dropCoord mesh α T i false)).div_const _
  have hint_di : ∀ i : Fin (n + 1),
      IntegrableOn (fun x ↦ (d i x) ^ 2) ((mesh.cell T).openSet : Set (Vec n)) volume := fun i ↦ by
    simpa [IntegrableOn, Real.norm_eq_abs, sq_abs] using
      (memLp_of_measurable_bound_cell (mesh.cell T) (hmeas_d i) _
        (abs_cell_div_coord_le mesh α T i)).norm.integrable_sq
  have hint_ui : ∀ i : Fin (n + 1), IntegrableOn (fun x ↦ (reconstructVelocityFun mesh α x i) ^ 2)
      ((mesh.cell T).openSet : Set (Vec n)) volume := fun i ↦ by
    simpa [IntegrableOn, Real.norm_eq_abs, sq_abs] using
      (memLp_reconstructVelocityFun_coord mesh α T i).norm.integrable_sq
  have h1d_i : ∀ i : Fin (n + 1), ∫ x in ((mesh.cell T).openSet : Set _), (d i x) ^ 2 ≤
      (12 / ((mesh.cell T).side i) ^ 2) *
        ∫ x in ((mesh.cell T).openSet : Set _), (reconstructVelocityFun mesh α x i) ^ 2 :=
    fun i ↦ by
    rw [setIntegral_rectCell_eq_iterated (mesh.cell T) i (hint_di i),
      setIntegral_rectCell_eq_iterated (mesh.cell T) i (hint_ui i), ← integral_const_mul]
    have houter1 := integrableOn_face_intervalIntegral (mesh.cell T) i
      ((hmeas_d i).pow_const 2) _ fun x _ ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_cell_div_coord_le mesh α T i x) 2
    have houter2 := (integrableOn_face_intervalIntegral (mesh.cell T) i
      (((measurable_coord_euclid i).comp (measurable_reconstructVelocityFun mesh α)).pow_const 2)
      _ fun x _ ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_reconstructVelocityFun_coord_le mesh α x i) 2).const_mul
      (12 / ((mesh.cell T).side i) ^ 2)
    refine setIntegral_mono_on houter1 houter2 (measurableSet_faceSet (mesh.cell T) i) fun y hy ↦ ?_
    let c₀ := faceFluxAt mesh α T i false y; let c₁ := faceFluxAt mesh α T i true y
    have h1d := affine_intervalIntegral_deriv_sq_le ((mesh.cell T).lt i) c₀ c₁
    rw [← RectCell.side_def] at h1d
    have hlhs_eq :
        ∫ t in ((mesh.cell T).lo i)..((mesh.cell T).hi i), (d i (insertCoord i t y)) ^ 2 =
        ∫ _ in ((mesh.cell T).lo i)..((mesh.cell T).hi i),
          ((c₁ - c₀) / (mesh.cell T).side i) ^ 2 :=
      intervalIntegral.integral_congr fun t _ ↦ by simp [d, c₀, c₁]
    have hrhs_eq : ∫ t in ((mesh.cell T).lo i)..((mesh.cell T).hi i),
          (reconstructVelocityFun mesh α (insertCoord i t y) i) ^ 2 =
        ∫ t in ((mesh.cell T).lo i)..((mesh.cell T).hi i),
          ((((mesh.cell T).hi i - t) / (mesh.cell T).side i) * c₀ +
            ((t - (mesh.cell T).lo i) / (mesh.cell T).side i) * c₁) ^ 2 := by
      rw [intervalIntegral.integral_of_le ((mesh.cell T).lt i).le,
        intervalIntegral.integral_of_le ((mesh.cell T).lt i).le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hxT := ((mesh.cell T).insertCoord_mem_openSet_iff i t y).mpr ⟨ht, hy⟩
      rw [reconstructVelocityFun_apply_of_mem_cell mesh α T i hxT,
        insertCoord_apply_self, dropCoord_insertCoord]
    rw [hlhs_eq, hrhs_eq]; exact h1d
  obtain ⟨_, hσ1, haspect, hquasi⟩ := mesh.isQuasiUniform_iff.mp hq
  have haspectT := (hasBoundedAspectRatio_iff.mp (mesh.hasBoundedAspectRatio_iff.mp haspect T)).2.2
  have hσ_pos : 0 < σ := by linarith
  have hcoeff_i : ∀ i : Fin (n + 1),
      12 / ((mesh.cell T).side i) ^ 2 ≤ 12 * σ ^ 2 * γ ^ 2 * mesh.meshSize⁻¹ ^ 2 := fun i ↦ by
    have hsi := (mesh.cell T).side_pos i; have hasp_i := haspectT i
    rw [← RectCell.meshSize_def, ← RectCell.side_def] at hasp_i
    have hmesh_le : mesh.meshSize ≤ σ * γ * (mesh.cell T).side i :=
      (hquasi T).trans
        ((mul_le_mul_of_nonneg_left hasp_i hσ_pos.le).trans_eq (mul_assoc _ _ _).symm)
    have hinv_le : ((mesh.cell T).side i)⁻¹ ≤ σ * γ * mesh.meshSize⁻¹ := by
      rw [inv_le_iff_one_le_mul₀' hsi, ← mul_inv_cancel₀ mesh.meshSize_pos.ne']
      exact (mul_le_mul_of_nonneg_right hmesh_le
        (inv_nonneg.mpr mesh.meshSize_pos.le)).trans_eq (by ring)
    have hsq : ((mesh.cell T).side i)⁻¹ ^ 2 ≤ (σ * γ * mesh.meshSize⁻¹) ^ 2 := by
      rw [sq, sq]; exact mul_self_le_mul_self (inv_nonneg.mpr hsi.le) hinv_le
    rw [inv_pow] at hsq
    rw [div_eq_mul_inv]
    calc 12 * ((mesh.cell T).side i ^ 2)⁻¹
        ≤ 12 * (σ * γ * mesh.meshSize⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 12)
      _ = 12 * σ ^ 2 * γ ^ 2 * (mesh.meshSize ^ 2)⁻¹ := by
          rw [mul_pow, mul_pow, inv_pow]; ring
      _ ≤ 12 * σ ^ 2 * γ ^ 2 * mesh.meshSize⁻¹ ^ 2 := by
          rw [← inv_pow]
  have hint_div : IntegrableOn (fun x ↦ (enhancedDivFun mesh α x) ^ 2)
      ((mesh.cell T).openSet : Set (Vec n)) volume := by
    simpa [IntegrableOn, Real.norm_eq_abs, sq_abs] using
      (memLp_restrict_cell T (memLp_enhancedDivFun mesh α)).norm.integrable_sq
  have hstep1 : ∫ x in ((mesh.cell T).openSet : Set _), (enhancedDivFun mesh α x) ^ 2 ≤
      (n + 1 : ℝ) * ∑ i : Fin (n + 1), ∫ x in ((mesh.cell T).openSet : Set _), (d i x) ^ 2 := by
    rw [← integral_finsetSum _ fun i _ ↦ hint_di i, ← integral_const_mul]
    refine setIntegral_mono_on hint_div ((integrable_finsetSum _ fun i _ ↦ hint_di i).const_mul _)
      (mesh.cell T).openSet.isOpen.measurableSet fun x hxT ↦ ?_
    rw [enhancedDivFun_apply_of_mem_cell mesh α T hxT]
    simpa [Nat.cast_add, Nat.cast_one] using sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset (Fin (n + 1)))) (f := fun i ↦ d i x)
  refine hstep1.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
    (h1d_i i).trans (mul_le_mul_of_nonneg_right (hcoeff_i i) (integral_nonneg fun _ ↦ sq_nonneg _)))
    (by positivity)).trans_eq ?_)
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ ↦ hint_ui i]
  have hnorm_eq : ∀ x : Vec n, ∑ i : Fin (n + 1), (reconstructVelocityFun mesh α x i) ^ 2 =
      ‖reconstructVelocityFun mesh α x‖ ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm_eq]; ring

/-- Global discrete inverse inequality on a `(γ, σ)`-quasi-uniform mesh:
`‖∇ · u_h‖_{L^2(Ω)} ≤ √(12 (n + 1)) σ γ h⁻¹ ‖u_h‖_{L^2(Ω)}`. -/
theorem norm_enhancedDiv_le (mesh : EnhancedMesh n Ω) {γ σ : ℝ}
    (hq : mesh.IsQuasiUniform γ σ) (α : FluxDof mesh) :
    ‖enhancedDiv mesh α‖ ≤
      Real.sqrt (12 * (n + 1 : ℝ)) * σ * γ * mesh.meshSize⁻¹ *
        ‖reconstructVelocity mesh α‖ := by
  obtain ⟨hγ1, hσ1, _, _⟩ := mesh.isQuasiUniform_iff.mp hq
  let C : ℝ := Real.sqrt (12 * (n + 1 : ℝ)) * σ * γ * mesh.meshSize⁻¹
  have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
    (by linarith)) (inv_nonneg.mpr mesh.meshSize_pos.le)
  have hdiv_norm :
      ‖enhancedDiv mesh α‖ ^ 2 = ∫ x in (Ω : Set (Vec n)), (enhancedDivFun mesh α x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_; filter_upwards [enhancedDiv_coeFn_ae mesh α] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hvel_norm : ‖reconstructVelocity mesh α‖ ^ 2 =
      ∫ x in (Ω : Set (Vec n)), ‖reconstructVelocityFun mesh α x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_; filter_upwards [reconstructVelocity_coeFn_ae mesh α] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  have hint_div :
      IntegrableOn (fun x ↦ (enhancedDivFun mesh α x) ^ 2) (Ω : Set (Vec n)) volume := by
    simpa [IntegrableOn, Real.norm_eq_abs, sq_abs] using
      (memLp_enhancedDivFun mesh α).norm.integrable_sq
  have hsq : ‖enhancedDiv mesh α‖ ^ 2 ≤ (C * ‖reconstructVelocity mesh α‖) ^ 2 := by
    have hC_sq : C ^ 2 = 12 * (n + 1 : ℝ) * σ ^ 2 * γ ^ 2 * mesh.meshSize⁻¹ ^ 2 := by
      dsimp only [C]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    rw [mul_pow, hC_sq, hdiv_norm, hvel_norm, mesh.setIntegral_eq_sum_cells hint_div,
      mesh.setIntegral_eq_sum_cells (memLp_reconstructVelocityFun mesh α).norm.integrable_sq,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun T _ ↦ cell_div_norm_sq_le mesh hq α T
  calc ‖enhancedDiv mesh α‖
      = Real.sqrt (‖enhancedDiv mesh α‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((C * ‖reconstructVelocity mesh α‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = C * ‖reconstructVelocity mesh α‖ := Real.sqrt_sq (mul_nonneg hC_nn (norm_nonneg _))

private lemma exterior_ae_eq_iUnion_nonInterface (mesh : EnhancedMesh n Ω) :
    ((Ω : Set (Vec n)) \ mesh.interfaceStrip) =ᵐ[volume]
      ⋃ (T : mesh.Elem) (_ : ¬ mesh.isInterfaceCell T),
        ((mesh.cell T).openSet : Set (Vec n)) := by
  rw [ae_eq_set]
  refine ⟨measure_mono_null (fun x hx ↦ ?_) mesh.cover_ae, ?_⟩
  · refine ⟨hx.1.1, ?_⟩; rw [Set.mem_iUnion]; rintro ⟨T, hxT⟩
    by_cases hif : mesh.isInterfaceCell T
    · apply hx.1.2; rw [EnhancedMesh.interfaceStrip_def]
      exact Set.mem_iUnion.mpr ⟨T, Set.mem_iUnion.mpr ⟨hif, hxT⟩⟩
    · apply hx.2; rw [Set.mem_iUnion]; exact ⟨T, Set.mem_iUnion.mpr ⟨hif, hxT⟩⟩
  · rw [sdiff_eq_empty.mpr (fun x hx ↦ ?_), measure_empty]
    rcases Set.mem_iUnion₂.mp hx with ⟨T, hT, hxT⟩
    refine ⟨SetLike.coe_subset_coe.mpr (mesh.cell_subset T) hxT, ?_⟩
    rw [EnhancedMesh.interfaceStrip_def, Set.mem_iUnion]; rintro ⟨K, hK⟩
    rw [Set.mem_iUnion] at hK; rcases hK with ⟨hifK, hxK⟩
    exact Set.disjoint_left.mp (mesh.pairwise_disjoint fun hEq ↦ hT (by rwa [hEq])) hxT hxK

private lemma enhancedDivFun_ae_const_on_nonInterface_cell (mesh : EnhancedMesh n Ω)
    (α : FluxDof mesh) {T : mesh.Elem} (hnot : ¬ mesh.isInterfaceCell T) :
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict ((mesh.cell T).openSet : Set (Vec n)),
      enhancedDivFun mesh α x = c := by
  classical
  have hcard : ∀ (i : Fin (n + 1)) (s : Bool), Fintype.card (mesh.FaceIdx T i s) ≤ 1 := fun i s ↦ by
    by_contra hgt; push Not at hgt; exact hnot ((mesh.isInterfaceCell_iff T).mpr ⟨i, s, hgt⟩)
  have hne : ∀ (i : Fin (n + 1)) (s : Bool), Nonempty (mesh.FaceIdx T i s) := fun i s ↦ by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have hsum := (mesh.facePart T i s).sum_measure
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    have hpos := (mesh.cell T).faceMeasure_pos i
    rw [RectCell.faceMeasure_def] at hpos
    simp_rw [RectCell.side_def, RectCell.faceLo_apply, RectCell.faceHi_apply] at hpos hsum
    linarith
  let k₀ : (i : Fin (n + 1)) → (s : Bool) → mesh.FaceIdx T i s :=
    fun i s ↦ Classical.choice (hne i s)
  refine ⟨∑ i : Fin (n + 1),
    (α T i true (k₀ i true) - α T i false (k₀ i false)) / (mesh.cell T).side i, ?_⟩
  have hae_is : ∀ (i : Fin (n + 1)) (s : Bool),
      ∀ᵐ x ∂volume.restrict ((mesh.cell T).openSet : Set (Vec n)),
        dropCoord i x ∈ ((mesh.facePart T i s).sub (k₀ i s)).set := by
    intro i s
    have hsub1 : Subsingleton (mesh.FaceIdx T i s) :=
      Fintype.card_le_one_iff_subsingleton.mp (hcard i s)
    have huniv_eq : (Finset.univ : Finset (mesh.FaceIdx T i s)) = {k₀ i s} := by
      ext m; simp [Subsingleton.elim m (k₀ i s)]
    have hmeas_eq : ((mesh.facePart T i s).sub (k₀ i s)).measure = (mesh.cell T).faceMeasure i := by
      have hsum := (mesh.facePart T i s).sum_measure; rw [huniv_eq, Finset.sum_singleton] at hsum
      rw [hsum, RectCell.faceMeasure_def]
      simp_rw [RectCell.side_def, RectCell.faceLo_apply, RectCell.faceHi_apply]
    have hsub_face : ((mesh.facePart T i s).sub (k₀ i s)).set ⊆ (mesh.cell T).faceSet i := by
      rw [RectCell.faceSet_def]; exact (mesh.facePart T i s).sub_subset (k₀ i s)
    have hnull_face :
        volume ((mesh.cell T).faceSet i \ ((mesh.facePart T i s).sub (k₀ i s)).set) = 0 := by
      rw [measure_sdiff hsub_face
        ((mesh.facePart T i s).sub (k₀ i s)).isOpen_set.measurableSet.nullMeasurableSet
        ((mesh.facePart T i s).sub (k₀ i s)).volume_set_ne_top, (mesh.cell T).volume_faceSet i,
        ((mesh.facePart T i s).sub (k₀ i s)).volume_set, hmeas_eq, tsub_self]
    let bad : Set (Vec n) := {x ∈ ((mesh.cell T).openSet : Set _) |
      dropCoord i x ∉ ((mesh.facePart T i s).sub (k₀ i s)).set}
    have hbad_meas : MeasurableSet bad := (mesh.cell T).openSet.isOpen.measurableSet.inter
      ((((mesh.facePart T i s).sub (k₀ i s)).isOpen_set.preimage
        (continuous_dropCoord i)).measurableSet.compl)
    have hbad_zero :
        ∫ x in ((mesh.cell T).openSet : Set _), bad.indicator (fun _ ↦ (1 : ℝ)) x = 0 := by
      rw [setIntegral_rectCell_eq_iterated (mesh.cell T) i
        ((integrableOn_const (mesh.cell T).volume_openSet_ne_top).indicator hbad_meas)]
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [compl_mem_ae_iff.mpr hnull_face] with y hy hyF
      have hyS : y ∈ ((mesh.facePart T i s).sub (k₀ i s)).set := by
        by_contra h; exact hy ⟨hyF, h⟩
      have hzero_t : ∀ t : ℝ, bad.indicator (fun _ ↦ (1 : ℝ)) (insertCoord i t y) = 0 := fun t ↦ by
        simp [show insertCoord i t y ∉ bad from fun hmem ↦ by
          have hd := hmem.2; rw [dropCoord_insertCoord] at hd; exact hd hyS]
      simp [hzero_t]
    have hbad_vol : volume bad = 0 := by
      have hsub_bad : bad ⊆ ((mesh.cell T).openSet : Set _) := fun _ h ↦ h.1
      rw [setIntegral_indicator hbad_meas, inter_eq_self_of_subset_right hsub_bad,
        setIntegral_const, smul_eq_mul, mul_one, measureReal_eq_zero_iff
          (ne_top_of_le_ne_top (mesh.cell T).volume_openSet_ne_top
            (measure_mono hsub_bad))] at hbad_zero
      exact hbad_zero
    rw [ae_restrict_iff' (mesh.cell T).openSet.isOpen.measurableSet]
    filter_upwards [compl_mem_ae_iff.mpr hbad_vol] with x hx hxT; by_contra h; exact hx ⟨hxT, h⟩
  have hall_i : ∀ᵐ x ∂volume.restrict ((mesh.cell T).openSet : Set (Vec n)),
      ∀ (i : Fin (n + 1)) (s : Bool), dropCoord i x ∈ ((mesh.facePart T i s).sub (k₀ i s)).set := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact hae_is i
  filter_upwards [hall_i, ae_restrict_mem (mesh.cell T).openSet.isOpen.measurableSet] with x hx hxT
  rw [enhancedDivFun_apply_of_mem_cell mesh α T hxT]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [faceFluxAt_eq_of_mem mesh α T i true (k₀ i true) (hx i true),
      faceFluxAt_eq_of_mem mesh α T i false (k₀ i false) (hx i false)]

/-- Exterior divergence orthogonality `(p - Π_h p, ∇ · u_h)_{Ω \ Ω^*} = 0` on the non-interface
subdomain `Ω \ Ω^*`. -/
theorem inner_pressure_sub_proj_enhancedDiv_exterior_eq_zero (mesh : EnhancedMesh n Ω)
    {p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hp : IsPiecewiseC1OnMesh mesh p)
    (α : FluxDof mesh) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) \ mesh.interfaceStrip,
      (p x - (pressureProjVal mesh (hp.memLp.toLp p)) x) * (enhancedDiv mesh α) x = 0 := by
  classical
  let pLp := hp.memLp.toLp p
  have hint_Ω : IntegrableOn
      (fun x ↦ (p x - (pressureProjVal mesh pLp) x) * (enhancedDiv mesh α) x)
      (Ω : Set (Vec n)) volume :=
    (hp.memLp.sub (Lp.memLp (pressureProjVal mesh pLp))).integrable_mul
      (Lp.memLp (enhancedDiv mesh α))
  have hExt : ((Ω : Set (Vec n)) \ mesh.interfaceStrip) =ᵐ[volume]
      ⋃ T ∈ Finset.univ.filter (fun T ↦ ¬ mesh.isInterfaceCell T),
        ((mesh.cell T).openSet : Set (Vec n)) := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      exterior_ae_eq_iUnion_nonInterface mesh
  rw [setIntegral_congr_set hExt,
    integral_biUnion_finset _ (fun T _ ↦ (mesh.cell T).openSet.isOpen.measurableSet)
      (fun T₁ _ T₂ _ hne ↦ mesh.pairwise_disjoint hne)
      (fun T _ ↦ hint_Ω.mono_set (SetLike.coe_subset_coe.mpr (mesh.cell_subset T)))]
  refine Finset.sum_eq_zero fun T hT ↦ ?_
  have := finiteMeasure_cell (mesh.cell T)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
  obtain ⟨c, hc_ae⟩ := enhancedDivFun_ae_const_on_nonInterface_cell mesh α hT
  have hsub : ((mesh.cell T).openSet : Set (Vec n)) ⊆ Ω :=
    SetLike.coe_subset_coe.mpr (mesh.cell_subset T)
  have hcell_int : ∫ y in ((mesh.cell T).openSet : Set (Vec n)), (pLp : Vec n → ℝ) y =
      ∫ y in ((mesh.cell T).openSet : Set (Vec n)), p y :=
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hp.memLp.coeFn_toLp)
  let avg : ℝ := (mesh.cell T).measure⁻¹ * ∫ y in ((mesh.cell T).openSet : Set (Vec n)), p y
  have hae_prod : ∀ᵐ x ∂volume.restrict ((mesh.cell T).openSet : Set (Vec n)),
      (p x - (pressureProjVal mesh pLp) x) * (enhancedDiv mesh α) x = (p x - avg) * c := by
    filter_upwards [pressureProjVal_coeFn_ae_on_cell mesh pLp T,
      ae_restrict_of_ae_restrict_of_subset hsub (enhancedDiv_coeFn_ae mesh α),
      hc_ae] with x h1 h2 h3
    rw [h1, hcell_int, h2, h3]
  rw [integral_congr_ae hae_prod, integral_mul_const,
    integral_sub ((memLp_restrict_cell T hp.memLp).integrable one_le_two)
      (integrableOn_const (mesh.cell T).volume_openSet_ne_top),
    setIntegral_const, smul_eq_mul, (mesh.cell T).measureReal_openSet, ← mul_assoc,
    mul_inv_cancel₀ (mesh.cell T).measure_pos.ne', one_mul, sub_self, zero_mul]

end InverseAndExterior

/-! ### 3. Global Discrete Gauss–Green Identity -/

section GaussGreen

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

private lemma integrableOn_grad_inner_cell (mesh : EnhancedMesh n Ω) {p : Vec n → ℝ}
    (hp : IsPiecewiseC1OnMesh mesh p) (α : FluxDof mesh) (T : mesh.Elem) :
    IntegrableOn (fun x ↦ ⟪gradient p x, reconstructVelocityFun mesh α x⟫_ℝ)
      ((mesh.cell T).openSet : Set (Vec n)) volume := by
  have := finiteMeasure_cell (mesh.cell T)
  have hdf_cont := hp.continuousOn_fderivWithin_cell T
  have hgw_cont : ContinuousOn (fun x ↦ (InnerProductSpace.toDual ℝ (Vec n)).symm
      (fderivWithin ℝ p (mesh.cell T).closedSet x)) (mesh.cell T).closedSet :=
    (InnerProductSpace.toDual ℝ (Vec n)).symm.continuous.comp_continuousOn hdf_cont
  obtain ⟨Cg, hCg⟩ := (mesh.cell T).isCompact_closedSet.exists_bound_of_continuousOn hgw_cont
  have hgrad_eq : ∀ x ∈ ((mesh.cell T).openSet : Set (Vec n)),
      gradient p x = (InnerProductSpace.toDual ℝ (Vec n)).symm
        (fderivWithin ℝ p (mesh.cell T).closedSet x) := fun x hxT ↦ by
    change (InnerProductSpace.toDual ℝ (Vec n)).symm (fderiv ℝ p x) = _
    rw [hp.fderivWithin_eq_fderiv_openCell T hxT]
  have haesm_g : AEStronglyMeasurable (gradient p)
      (volume.restrict ((mesh.cell T).openSet : Set (Vec n))) :=
    ((hgw_cont.mono (mesh.cell T).openSet_subset_closedSet).aestronglyMeasurable
      (mesh.cell T).openSet.isOpen.measurableSet).congr
      ((ae_restrict_mem (mesh.cell T).openSet.isOpen.measurableSet).mono
        fun x hxT ↦ (hgrad_eq x hxT).symm)
  let A : ℝ := ∑ K : mesh.Elem, ∑ j : Fin (n + 1), ∑ s : Bool, ∑ k : mesh.FaceIdx K j s,
    |α K j s k|
  refine Integrable.of_bound
    (haesm_g.inner (measurable_reconstructVelocityFun mesh α).aestronglyMeasurable)
    (max Cg 0 * (Real.sqrt (n + 1 : ℝ) * (2 * A))) ?_
  filter_upwards [ae_restrict_mem (mesh.cell T).openSet.isOpen.measurableSet] with x hxT
  rw [hgrad_eq x hxT]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul
    ((hCg x ((mesh.cell T).openSet_subset_closedSet hxT)).trans (le_max_left _ _))
    (norm_reconstructVelocityFun_le mesh α x) (norm_nonneg _) (le_max_right _ _))

private lemma cell_gauss_green (mesh : EnhancedMesh n Ω) {p : Vec n → ℝ}
    (hp : IsPiecewiseC1OnMesh mesh p) (α : FluxDof mesh) (T : mesh.Elem) :
    (∫ x in ((mesh.cell T).openSet : Set (Vec n)),
        ⟪gradient p x, reconstructVelocityFun mesh α x⟫_ℝ) +
      (∫ x in ((mesh.cell T).openSet : Set (Vec n)), p x * enhancedDivFun mesh α x) =
      ∑ i : Fin (n + 1), ∑ s : Bool, ∑ k : mesh.FaceIdx T i s,
        (if s then (1 : ℝ) else -1) * α T i s k *
          ∫ y in ((mesh.facePart T i s).sub k).set,
            p (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y) := by
  have := finiteMeasure_cell (mesh.cell T)
  have hp_cont := hp.continuousOn_cell T
  have hdf_cont := hp.continuousOn_fderivWithin_cell T
  have hint_grad := integrableOn_grad_inner_cell mesh hp α T
  have hint_pdiv : IntegrableOn (fun x ↦ p x * enhancedDivFun mesh α x)
      ((mesh.cell T).openSet : Set (Vec n)) volume :=
    (memLp_restrict_cell T hp.memLp).integrable_mul
      (memLp_restrict_cell T (memLp_enhancedDivFun mesh α))
  have hint_term : ∀ i : Fin (n + 1), IntegrableOn (fun x ↦
      fderiv ℝ p x (EuclideanSpace.single i 1) * reconstructVelocityFun mesh α x i +
        p x * ((faceFluxAt mesh α T i true (dropCoord i x) -
          faceFluxAt mesh α T i false (dropCoord i x)) / (mesh.cell T).side i))
      ((mesh.cell T).openSet : Set (Vec n)) volume := fun i ↦ by
    have h1w := memLp_of_continuousOn_cell (mesh.cell T)
      ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i 1)).continuous.comp_continuousOn hdf_cont)
    have h1 : MemLp (fun x ↦ fderiv ℝ p x (EuclideanSpace.single i 1)) 2
        (volume.restrict ((mesh.cell T).openSet : Set (Vec n))) :=
      h1w.ae_eq ((ae_restrict_mem (mesh.cell T).openSet.isOpen.measurableSet).mono fun x hx ↦ by
        dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
        rw [hp.fderivWithin_eq_fderiv_openCell T hx])
    have h3 := memLp_of_measurable_bound_cell (mesh.cell T)
      (((measurable_faceFluxAt_dropCoord mesh α T i true).sub
        (measurable_faceFluxAt_dropCoord mesh α T i false)).div_const _) _
      (abs_cell_div_coord_le mesh α T i)
    exact (h1.integrable_mul (memLp_reconstructVelocityFun_coord mesh α T i)).add
      ((memLp_restrict_cell T hp.memLp).integrable_mul h3)
  have hpt_sum : ∀ x ∈ ((mesh.cell T).openSet : Set (Vec n)),
      ⟪gradient p x, reconstructVelocityFun mesh α x⟫_ℝ + p x * enhancedDivFun mesh α x =
      ∑ i : Fin (n + 1),
        (fderiv ℝ p x (EuclideanSpace.single i 1) * reconstructVelocityFun mesh α x i +
          p x * ((faceFluxAt mesh α T i true (dropCoord i x) -
            faceFluxAt mesh α T i false (dropCoord i x)) / (mesh.cell T).side i)) := by
    intro x hxT
    have hgrad_inner : ⟪gradient p x, reconstructVelocityFun mesh α x⟫_ℝ =
        ∑ i : Fin (n + 1),
          fderiv ℝ p x (EuclideanSpace.single i 1) * reconstructVelocityFun mesh α x i := by
      rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]
      have hv : reconstructVelocityFun mesh α x =
          ∑ i : Fin (n + 1), (reconstructVelocityFun mesh α x i) • EuclideanSpace.single i 1 := by
        simpa [EuclideanSpace.basisFun_apply] using
          ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr
            (reconstructVelocityFun mesh α x)).symm
      conv_lhs => rw [hv, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    rw [hgrad_inner, enhancedDivFun_apply_of_mem_cell mesh α T hxT, Finset.mul_sum,
      ← Finset.sum_add_distrib]
  rw [← integral_add hint_grad hint_pdiv,
    setIntegral_congr_fun (mesh.cell T).openSet.isOpen.measurableSet hpt_sum,
    integral_finsetSum _ fun i _ ↦ hint_term i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [setIntegral_rectCell_eq_iterated (mesh.cell T) i (hint_term i)]
  have hface_meas := measurableSet_faceSet (mesh.cell T) i
  have hinner_eval : ∀ y ∈ (mesh.cell T).faceSet i,
      (∫ t in ((mesh.cell T).lo i)..((mesh.cell T).hi i),
        (fderiv ℝ p (insertCoord i t y) (EuclideanSpace.single i 1) *
            reconstructVelocityFun mesh α (insertCoord i t y) i +
          p (insertCoord i t y) * ((faceFluxAt mesh α T i true (dropCoord i (insertCoord i t y)) -
              faceFluxAt mesh α T i false (dropCoord i (insertCoord i t y))) /
              (mesh.cell T).side i))) =
      p (insertCoord i ((mesh.cell T).hi i) y) * faceFluxAt mesh α T i true y -
        p (insertCoord i ((mesh.cell T).lo i) y) * faceFluxAt mesh α T i false y := by
    intro y hy
    let c₀ := faceFluxAt mesh α T i false y; let c₁ := faceFluxAt mesh α T i true y
    let φ : ℝ → ℝ := fun t ↦ (((mesh.cell T).hi i - t) / (mesh.cell T).side i) * c₀ +
      ((t - (mesh.cell T).lo i) / (mesh.cell T).side i) * c₁
    have hmaps : MapsTo (fun t ↦ insertCoord i t y)
        (Icc ((mesh.cell T).lo i) ((mesh.cell T).hi i)) (mesh.cell T).closedSet := fun t ht ↦
      ((mesh.cell T).insertCoord_mem_closedSet_iff i t y).mpr
        ⟨ht, openBox_subset_closedBox _ _ (RectCell.faceSet_def (mesh.cell T) i ▸ hy)⟩
    have hderiv_φ : ∀ t : ℝ, HasDerivAt φ ((c₁ - c₀) / (mesh.cell T).side i) t := fun t ↦ by
      have hh : (mesh.cell T).side i ≠ 0 := ((mesh.cell T).side_pos i).ne'
      have hlin : φ = fun s ↦ ((c₁ - c₀) / (mesh.cell T).side i) * s +
          (((mesh.cell T).hi i * c₀ - (mesh.cell T).lo i * c₁) / (mesh.cell T).side i) := by
        ext s; dsimp only [φ]; rw [RectCell.side_def]; field_simp [hh]; ring
      rw [hlin]
      simpa [mul_comm] using
        ((hasDerivAt_id t).const_mul ((c₁ - c₀) / (mesh.cell T).side i)).add_const
          (((mesh.cell T).hi i * c₀ - (mesh.cell T).lo i * c₁) / (mesh.cell T).side i)
    have hins : ContinuousOn (fun t ↦ insertCoord i t y)
        (Icc ((mesh.cell T).lo i) ((mesh.cell T).hi i)) :=
      ((continuous_insertCoord i).comp (continuous_id.prodMk continuous_const)).continuousOn
    have hc2 : Continuous φ :=
      (((continuous_const.sub continuous_id).div_const _).mul continuous_const).add
        (((continuous_id.sub continuous_const).div_const _).mul continuous_const)
    have hcont_prod : ContinuousOn
        (fun t ↦ fderivWithin ℝ p (mesh.cell T).closedSet
            (insertCoord i t y) (EuclideanSpace.single i 1) * φ t +
          p (insertCoord i t y) * ((c₁ - c₀) / (mesh.cell T).side i))
        (Icc ((mesh.cell T).lo i) ((mesh.cell T).hi i)) := by
      have hc1 := ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i 1)).continuous.comp_continuousOn hdf_cont).comp hins hmaps
      exact (hc1.mul hc2.continuousOn).add ((hp_cont.comp hins hmaps).mul continuousOn_const)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      ((mesh.cell T).lt i).le
      ((hp_cont.comp hins hmaps).mul hc2.continuousOn)
      (fun t ht ↦ by
        have hxT := ((mesh.cell T).insertCoord_mem_openSet_iff i t y).mpr ⟨ht, hy⟩
        have hfd : HasFDerivAt p (fderivWithin ℝ p (mesh.cell T).closedSet (insertCoord i t y))
            (insertCoord i t y) := by
          rw [hp.fderivWithin_eq_fderiv_openCell T hxT]; exact hp.hasFDerivAt_openCell T hxT
        exact (hfd.comp_hasDerivAt t (hasDerivAt_insertCoord i y t)).mul (hderiv_φ t))
      (hcont_prod.intervalIntegrable_of_Icc ((mesh.cell T).lt i).le)
    have hφ_hi : φ ((mesh.cell T).hi i) = c₁ := by
      dsimp only [φ]; rw [sub_self, zero_div, zero_mul, zero_add, ← RectCell.side_def,
        div_self ((mesh.cell T).side_pos i).ne', one_mul]
    have hφ_lo : φ ((mesh.cell T).lo i) = c₀ := by
      dsimp only [φ]; rw [sub_self, zero_div, zero_mul, add_zero, ← RectCell.side_def,
        div_self ((mesh.cell T).side_pos i).ne', one_mul]
    have hcongr_oo : (∫ t in ((mesh.cell T).lo i)..((mesh.cell T).hi i),
          (fderiv ℝ p (insertCoord i t y) (EuclideanSpace.single i 1) *
              reconstructVelocityFun mesh α (insertCoord i t y) i +
            p (insertCoord i t y) * ((faceFluxAt mesh α T i true (dropCoord i (insertCoord i t y)) -
                faceFluxAt mesh α T i false (dropCoord i (insertCoord i t y))) /
                (mesh.cell T).side i))) =
        ∫ t in ((mesh.cell T).lo i)..((mesh.cell T).hi i),
          (fderivWithin ℝ p (mesh.cell T).closedSet
              (insertCoord i t y) (EuclideanSpace.single i 1) * φ t +
            p (insertCoord i t y) * ((c₁ - c₀) / (mesh.cell T).side i)) := by
      rw [intervalIntegral.integral_of_le ((mesh.cell T).lt i).le,
        intervalIntegral.integral_of_le ((mesh.cell T).lt i).le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hxT := ((mesh.cell T).insertCoord_mem_openSet_iff i t y).mpr ⟨ht, hy⟩
      rw [hp.fderivWithin_eq_fderiv_openCell T hxT,
        reconstructVelocityFun_apply_of_mem_cell mesh α T i hxT,
        insertCoord_apply_self, dropCoord_insertCoord]
    rw [hcongr_oo, hftc, Pi.mul_apply, Pi.mul_apply, Function.comp_apply, Function.comp_apply,
      hφ_hi, hφ_lo]
  rw [setIntegral_congr_fun hface_meas hinner_eval]
  have hint_face : ∀ s : Bool, IntegrableOn
      (fun y ↦ p (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y))
      ((mesh.cell T).faceSet i) volume := fun s ↦ by
    have hc : ContinuousOn
        (fun y ↦ p (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y))
        (closedBox ((mesh.cell T).faceLo i) ((mesh.cell T).faceHi i)) :=
      hp_cont.comp ((continuous_insertCoord i).comp
        (continuous_const.prodMk continuous_id)).continuousOn fun y hy ↦
        ((mesh.cell T).insertCoord_mem_closedSet_iff i _ y).mpr
          ⟨by cases s <;> simp [((mesh.cell T).lt i).le], hy⟩
    have := finiteMeasure_face (mesh.cell T) i
    obtain ⟨C, hC⟩ := (isCompact_closedBox _ _).exists_bound_of_continuousOn hc
    have haesm : AEStronglyMeasurable
        (fun y ↦ p (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y))
        (volume.restrict ((mesh.cell T).faceSet i)) := by
      rw [RectCell.faceSet_def] at hface_meas ⊢
      exact (hc.mono (openBox_subset_closedBox _ _)).aestronglyMeasurable hface_meas
    refine Integrable.of_bound haesm C ?_
    filter_upwards [ae_restrict_mem hface_meas] with y hy
    rw [RectCell.faceSet_def] at hy; exact hC y (openBox_subset_closedBox _ _ hy)
  have hprod_expand : ∀ (s : Bool) (y : EuclideanSpace ℝ (Fin n)),
      p (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y) *
        faceFluxAt mesh α T i s y =
      ∑ k : mesh.FaceIdx T i s, ((mesh.facePart T i s).sub k).set.indicator (fun z ↦ α T i s k *
        p (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) z)) y :=
    fun s y ↦ by
    classical simp only [faceFluxAt_def, Finset.mul_sum, Set.indicator_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  have hint_prod : ∀ s : Bool, IntegrableOn
      (fun y ↦ p (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y) *
        faceFluxAt mesh α T i s y) ((mesh.cell T).faceSet i) volume := fun s ↦ by
    simp_rw [hprod_expand s]
    exact integrable_finsetSum _ fun k _ ↦
      ((hint_face s).const_mul _).indicator ((mesh.facePart T i s).sub k).isOpen_set.measurableSet
  have hsplit_s : ∀ s : Bool, (∫ y in (mesh.cell T).faceSet i,
        p (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y) *
          faceFluxAt mesh α T i s y) =
      ∑ k : mesh.FaceIdx T i s, α T i s k * ∫ y in ((mesh.facePart T i s).sub k).set,
        p (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y) := fun s ↦ by
    simp_rw [hprod_expand s]
    rw [integral_finsetSum _ fun k _ ↦
      ((hint_face s).const_mul _).indicator ((mesh.facePart T i s).sub k).isOpen_set.measurableSet]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub_k : ((mesh.facePart T i s).sub k).set ⊆ (mesh.cell T).faceSet i := by
      rw [RectCell.faceSet_def]; exact (mesh.facePart T i s).sub_subset k
    rw [setIntegral_indicator ((mesh.facePart T i s).sub k).isOpen_set.measurableSet,
      inter_eq_self_of_subset_right hsub_k, integral_const_mul]
  have hint_hi := hint_prod true; have hint_lo := hint_prod false
  have hsp_hi := hsplit_s true; have hsp_lo := hsplit_s false
  simp only [↓reduceIte, Bool.false_eq_true] at hint_hi hint_lo hsp_hi hsp_lo
  rw [integral_sub hint_hi hint_lo, hsp_hi, hsp_lo, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul, sub_eq_add_neg]
  congr 1; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma interior_partner_unique_pos (mesh : EnhancedMesh n Ω) (i : Fin (n + 1))
    {T₁ T₂ T₂' : mesh.Elem} {k₁ : mesh.FaceIdx T₁ i true}
    {k₂ : mesh.FaceIdx T₂ i false} {k₂' : mesh.FaceIdx T₂' i false}
    (hhi : (mesh.cell T₁).hi i = (mesh.cell T₂).lo i)
    (hsub : (mesh.facePart T₁ i true).sub k₁ = (mesh.facePart T₂ i false).sub k₂)
    (hhi' : (mesh.cell T₁).hi i = (mesh.cell T₂').lo i)
    (hsub' : (mesh.facePart T₁ i true).sub k₁ = (mesh.facePart T₂' i false).sub k₂') :
    (⟨T₂, k₂⟩ : Σ T : mesh.Elem, mesh.FaceIdx T i false) = ⟨T₂', k₂'⟩ := by
  let S := (mesh.facePart T₁ i true).sub k₁
  obtain ⟨y, hy⟩ := nonempty_of_measure_pos
    (by rw [S.volume_set, ENNReal.ofReal_pos]; exact S.measure_pos)
  let δ := min ((mesh.cell T₂).side i) ((mesh.cell T₂').side i) / 2
  have hδ_pos : 0 < δ := half_pos (lt_min ((mesh.cell T₂).side_pos i) ((mesh.cell T₂').side_pos i))
  have hx_mem : ∀ (K : mesh.Elem) (k : mesh.FaceIdx K i false),
      (mesh.cell T₁).hi i = (mesh.cell K).lo i → S.set = ((mesh.facePart K i false).sub k).set →
      δ ≤ (mesh.cell K).side i / 2 →
      insertCoord i ((mesh.cell T₁).hi i + δ) y ∈ (mesh.cell K).openSet := fun K k hK hSK hδK ↦ by
    refine ((mesh.cell K).insertCoord_mem_openSet_iff i _ y).mpr ⟨⟨by linarith, ?_⟩, ?_⟩
    · rw [RectCell.side_def] at hδK; linarith [(mesh.cell K).side_pos i]
    · rw [RectCell.faceSet_def]; exact (mesh.facePart K i false).sub_subset k (hSK ▸ hy)
  have hx2 := hx_mem T₂ k₂ hhi (congrArg OpenSubBox.set hsub)
    (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hx2' := hx_mem T₂' k₂' hhi' (congrArg OpenSubBox.set hsub')
    (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hTeq : T₂ = T₂' :=
    by_contra fun hne ↦ Set.disjoint_left.mp (mesh.pairwise_disjoint hne) hx2 hx2'
  subst hTeq
  have hkeq : k₂ = k₂' := by_contra fun hne ↦
    Set.disjoint_left.mp ((mesh.facePart T₂ i false).pairwise_disjoint hne)
      ((congrArg OpenSubBox.set hsub) ▸ hy) ((congrArg OpenSubBox.set hsub') ▸ hy)
  subst hkeq; rfl

private lemma interior_partner_unique_neg (mesh : EnhancedMesh n Ω) (i : Fin (n + 1))
    {T₂ T₁ T₁' : mesh.Elem} {k₂ : mesh.FaceIdx T₂ i false}
    {k₁ : mesh.FaceIdx T₁ i true} {k₁' : mesh.FaceIdx T₁' i true}
    (hhi : (mesh.cell T₁).hi i = (mesh.cell T₂).lo i)
    (hsub : (mesh.facePart T₁ i true).sub k₁ = (mesh.facePart T₂ i false).sub k₂)
    (hhi' : (mesh.cell T₁').hi i = (mesh.cell T₂).lo i)
    (hsub' : (mesh.facePart T₁' i true).sub k₁' = (mesh.facePart T₂ i false).sub k₂) :
    (⟨T₁, k₁⟩ : Σ T : mesh.Elem, mesh.FaceIdx T i true) = ⟨T₁', k₁'⟩ := by
  let S := (mesh.facePart T₂ i false).sub k₂
  obtain ⟨y, hy⟩ := nonempty_of_measure_pos
    (by rw [S.volume_set, ENNReal.ofReal_pos]; exact S.measure_pos)
  let δ := min ((mesh.cell T₁).side i) ((mesh.cell T₁').side i) / 2
  have hδ_pos : 0 < δ := half_pos (lt_min ((mesh.cell T₁).side_pos i) ((mesh.cell T₁').side_pos i))
  have hx_mem : ∀ (K : mesh.Elem) (k : mesh.FaceIdx K i true),
      (mesh.cell K).hi i = (mesh.cell T₂).lo i → ((mesh.facePart K i true).sub k).set = S.set →
      δ ≤ (mesh.cell K).side i / 2 →
      insertCoord i ((mesh.cell T₂).lo i - δ) y ∈ (mesh.cell K).openSet := fun K k hK hSK hδK ↦ by
    refine ((mesh.cell K).insertCoord_mem_openSet_iff i _ y).mpr ⟨⟨?_, by linarith⟩, ?_⟩
    · rw [RectCell.side_def] at hδK; linarith [(mesh.cell K).side_pos i]
    · rw [RectCell.faceSet_def]; exact (mesh.facePart K i true).sub_subset k (hSK.symm ▸ hy)
  have hx1 := hx_mem T₁ k₁ hhi (congrArg OpenSubBox.set hsub)
    (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hx1' := hx_mem T₁' k₁' hhi' (congrArg OpenSubBox.set hsub')
    (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hTeq : T₁ = T₁' :=
    by_contra fun hne ↦ Set.disjoint_left.mp (mesh.pairwise_disjoint hne) hx1 hx1'
  subst hTeq
  have hkeq : k₁ = k₁' := by_contra fun hne ↦
    Set.disjoint_left.mp ((mesh.facePart T₁ i true).pairwise_disjoint hne)
      ((congrArg OpenSubBox.set hsub).symm ▸ hy) ((congrArg OpenSubBox.set hsub').symm ▸ hy)
  subst hkeq; rfl

private lemma sum_all_subfaces_eq_boundaryNormalFlux (mesh : EnhancedMesh n Ω) (g : Vec n → ℝ)
    {α : FluxDof mesh} (hα : IsNormalFluxConforming mesh α) :
    ∑ T : mesh.Elem, ∑ i : Fin (n + 1), ∑ s : Bool, ∑ k : mesh.FaceIdx T i s,
      (if s then (1 : ℝ) else -1) * α T i s k * ∫ y in ((mesh.facePart T i s).sub k).set,
        g (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y) =
      boundaryNormalFlux mesh g α := by
  classical
  rw [boundaryNormalFlux_def, Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsplit : ∀ (T : mesh.Elem) (s : Bool),
      (∑ k : mesh.FaceIdx T i s, (if s then (1 : ℝ) else -1) * α T i s k *
        ∫ y in ((mesh.facePart T i s).sub k).set,
          g (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y)) =
      (∑ k ∈ Finset.univ.filter (isBoundarySubface mesh T i s),
        (if s then (1 : ℝ) else -1) * α T i s k * ∫ y in ((mesh.facePart T i s).sub k).set,
          g (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y)) +
      (∑ k ∈ Finset.univ.filter (isInteriorSubface mesh T i s),
        (if s then (1 : ℝ) else -1) * α T i s k * ∫ y in ((mesh.facePart T i s).sub k).set,
          g (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y)) :=
    fun T s ↦ by
    simpa [isBoundarySubface_iff] using
      (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (mesh.FaceIdx T i s))
        (isBoundarySubface mesh T i s) fun k ↦ (if s then (1 : ℝ) else -1) * α T i s k *
          ∫ y in ((mesh.facePart T i s).sub k).set,
            g (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y)).symm
  simp_rw [hsplit, Finset.sum_add_distrib]
  suffices hint_zero :
      (∑ T : mesh.Elem, ∑ s : Bool, ∑ k ∈ Finset.univ.filter (isInteriorSubface mesh T i s),
        (if s then (1 : ℝ) else -1) * α T i s k * ∫ y in ((mesh.facePart T i s).sub k).set,
          g (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y)) = 0 by
    rw [hint_zero, add_zero]
  simp_rw [Fintype.sum_bool, Finset.sum_add_distrib]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
  let Spos :=
    Finset.univ.sigma fun T : mesh.Elem ↦ Finset.univ.filter (isInteriorSubface mesh T i true)
  let Sneg :=
    Finset.univ.sigma fun T : mesh.Elem ↦ Finset.univ.filter (isInteriorSubface mesh T i false)
  let fpos : (Σ T : mesh.Elem, mesh.FaceIdx T i true) → ℝ := fun p ↦ α p.1 i true p.2 *
    ∫ y in ((mesh.facePart p.1 i true).sub p.2).set, g (insertCoord i ((mesh.cell p.1).hi i) y)
  let fneg : (Σ T : mesh.Elem, mesh.FaceIdx T i false) → ℝ := fun q ↦ α q.1 i false q.2 *
    ∫ y in ((mesh.facePart q.1 i false).sub q.2).set, g (insertCoord i ((mesh.cell q.1).lo i) y)
  rw [isNormalFluxConforming_iff] at hα
  let PartnerPos (T : mesh.Elem) (k : mesh.FaceIdx T i true) : Prop :=
    ∃ T' : mesh.Elem, (mesh.cell T).hi i = (mesh.cell T').lo i ∧
      ∃ k' : mesh.FaceIdx T' i false,
        (mesh.facePart T i true).sub k = (mesh.facePart T' i false).sub k'
  let PartnerNeg (T : mesh.Elem) (k : mesh.FaceIdx T i false) : Prop :=
    ∃ T' : mesh.Elem, (mesh.cell T').hi i = (mesh.cell T).lo i ∧
      ∃ k' : mesh.FaceIdx T' i true,
        (mesh.facePart T' i true).sub k' = (mesh.facePart T i false).sub k
  have hbij : ∑ p ∈ Spos, fpos p = ∑ q ∈ Sneg, fneg q := by
    refine Finset.sum_bij (fun p (hp : p ∈ Spos) ↦
        have h : PartnerPos p.1 p.2 := by simpa [Spos, isInteriorSubface_true_iff] using hp
        (⟨Classical.choose h, Classical.choose (Classical.choose_spec h).2⟩ :
          Σ T : mesh.Elem, mesh.FaceIdx T i false)) ?_ ?_ ?_ ?_
    · intro p hp
      have h : PartnerPos p.1 p.2 := by
        simpa [Spos, isInteriorSubface_true_iff] using hp
      have hhi := (Classical.choose_spec h).1
      have hsub := Classical.choose_spec (Classical.choose_spec h).2
      simp only [Sneg, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and,
        isInteriorSubface_false_iff]
      exact ⟨p.1, p.2, hhi, hsub⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : PartnerPos p₁.1 p₁.2 := by simpa [Spos, isInteriorSubface_true_iff] using hp₁
      have h2 : PartnerPos p₂.1 p₂.2 := by simpa [Spos, isInteriorSubface_true_iff] using hp₂
      have hhi1 := (Classical.choose_spec h1).1
      have hsub1 := Classical.choose_spec (Classical.choose_spec h1).2
      have hhi2 := (Classical.choose_spec h2).1
      have hsub2 := Classical.choose_spec (Classical.choose_spec h2).2
      let q := (⟨Classical.choose h1, Classical.choose (Classical.choose_spec h1).2⟩ :
        Σ T : mesh.Elem, mesh.FaceIdx T i false)
      have hq2 : (⟨Classical.choose h2, Classical.choose (Classical.choose_spec h2).2⟩ :
          Σ T : mesh.Elem, mesh.FaceIdx T i false) = q := heq.symm
      exact interior_partner_unique_neg mesh i hhi1 hsub1
        (hhi2.trans (congrArg (fun r : Σ T : mesh.Elem, mesh.FaceIdx T i false ↦
          (mesh.cell r.1).lo i) hq2))
        (hsub2.trans (congrArg (fun r : Σ T : mesh.Elem, mesh.FaceIdx T i false ↦
          (mesh.facePart r.1 i false).sub r.2) hq2))
    · intro q hq
      have h : PartnerNeg q.1 q.2 := by
        simpa [Sneg, isInteriorSubface_false_iff] using hq
      let p : Σ T : mesh.Elem, mesh.FaceIdx T i true :=
        ⟨Classical.choose h, Classical.choose (Classical.choose_spec h).2⟩
      have hhi := (Classical.choose_spec h).1
      have hsub := Classical.choose_spec (Classical.choose_spec h).2
      have hp : p ∈ Spos := by
        simp only [Spos, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and,
          isInteriorSubface_true_iff]
        exact ⟨q.1, q.2, hhi, hsub⟩
      refine ⟨p, hp, ?_⟩
      have hp' : PartnerPos p.1 p.2 := by simpa [Spos, isInteriorSubface_true_iff] using hp
      have hhi' := (Classical.choose_spec hp').1
      have hsub' := Classical.choose_spec (Classical.choose_spec hp').2
      exact interior_partner_unique_pos mesh i hhi' hsub' hhi hsub
    · intro p hp
      have h : PartnerPos p.1 p.2 := by
        simpa [Spos, isInteriorSubface_true_iff] using hp
      have hhi := (Classical.choose_spec h).1
      have hsub := Classical.choose_spec (Classical.choose_spec h).2
      dsimp only [fpos, fneg]; rw [hα p.1 _ i hhi p.2 _ hsub]; congr 1
      have hset : ((mesh.facePart p.1 i true).sub p.2).set =
          ((mesh.facePart (Classical.choose h) i false).sub
            (Classical.choose (Classical.choose_spec h).2)).set := congrArg OpenSubBox.set hsub
      rw [hset]
      exact integral_congr_ae (ae_of_all _ fun y ↦ congrArg (fun c ↦ g (insertCoord i c y)) hhi)
  have hsum_pos : (∑ T : mesh.Elem, ∑ k ∈ Finset.univ.filter (isInteriorSubface mesh T i true),
        α T i true k * ∫ y in ((mesh.facePart T i true).sub k).set,
          g (insertCoord i ((mesh.cell T).hi i) y)) = ∑ p ∈ Spos, fpos p := by
    rw [Finset.sum_sigma]
  have hsum_neg : (∑ T : mesh.Elem, ∑ k ∈ Finset.univ.filter (isInteriorSubface mesh T i false),
        -α T i false k * ∫ y in ((mesh.facePart T i false).sub k).set,
          g (insertCoord i ((mesh.cell T).lo i) y)) = -(∑ q ∈ Sneg, fneg q) := by
    rw [Finset.sum_sigma]; simp_rw [neg_mul, Finset.sum_neg_distrib]; rfl
  rw [hsum_pos, hsum_neg, hbij]
  exact add_neg_cancel _

/-- Global discrete Gauss–Green identity on `Ω` for any piecewise-`C^1` scalar function `p` and
normal-flux-conforming degrees of freedom `α`:
`(∇ p, u_h)_Ω + (p, ∇ · u_h)_Ω = ⟨u_h · ν, p⟩_{∂Ω}`. -/
theorem discrete_gauss_green (mesh : EnhancedMesh n Ω)
    {p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hp : IsPiecewiseC1OnMesh mesh p)
    {α : FluxDof mesh} (hα : IsNormalFluxConforming mesh α) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ⟪gradient p x, (reconstructVelocity mesh α) x⟫_ℝ) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        p x * (enhancedDiv mesh α) x) =
      boundaryNormalFlux mesh p α := by
  have h1 : (∫ x in (Ω : Set (Vec n)), ⟪gradient p x, (reconstructVelocity mesh α) x⟫_ℝ) =
      ∫ x in (Ω : Set (Vec n)), ⟪gradient p x, reconstructVelocityFun mesh α x⟫_ℝ :=
    integral_congr_ae (by filter_upwards [reconstructVelocity_coeFn_ae mesh α] with x hx; rw [hx])
  have h2 : (∫ x in (Ω : Set (Vec n)), p x * (enhancedDiv mesh α) x) =
      ∫ x in (Ω : Set (Vec n)), p x * enhancedDivFun mesh α x :=
    integral_congr_ae (by filter_upwards [enhancedDiv_coeFn_ae mesh α] with x hx; rw [hx])
  have hint1 : IntegrableOn (fun x ↦ ⟪gradient p x, reconstructVelocityFun mesh α x⟫_ℝ)
      (Ω : Set (Vec n)) volume := by
    have haeΩ : (Ω : Set (Vec n)) =ᵐ[volume]
        ⋃ T ∈ (Finset.univ : Finset mesh.Elem), ((mesh.cell T).openSet : Set (Vec n)) := by
      simpa only [Finset.mem_univ, iUnion_true] using ae_eq_set.mpr ⟨mesh.cover_ae, by
        rw [sdiff_eq_empty.mpr (Set.iUnion_subset fun T ↦
          SetLike.coe_subset_coe.mpr (mesh.cell_subset T)), measure_empty]⟩
    rw [IntegrableOn, Measure.restrict_congr_set haeΩ]
    exact integrableOn_finset_iUnion.mpr fun T _ ↦ integrableOn_grad_inner_cell mesh hp α T
  have hint2 : IntegrableOn (fun x ↦ p x * enhancedDivFun mesh α x) (Ω : Set (Vec n)) volume :=
    hp.memLp.integrable_mul (memLp_enhancedDivFun mesh α)
  rw [h1, h2, mesh.setIntegral_eq_sum_cells hint1, mesh.setIntegral_eq_sum_cells hint2,
    ← Finset.sum_add_distrib]
  simp_rw [cell_gauss_green mesh hp α]
  exact sum_all_subfaces_eq_boundaryNormalFlux mesh p hα

end GaussGreen

/-! ### 4. Concrete Non-Matching 2D Witness Verification -/

section Witness

/-- Unit horizontal normal-flux degrees of freedom `(1, 0)^T` on `twoBlockNonMatchingMesh`. -/
def twoBlockUnitFlux : FluxDof twoBlockNonMatchingMesh :=
  fun _ i _ _ ↦ if i = 0 then 1 else 0

/-- `twoBlockUnitFlux` is normal-flux-conforming across the non-matching interface `x₀ = 1/2`. -/
theorem twoBlockUnitFlux_conforming :
    IsNormalFluxConforming twoBlockNonMatchingMesh twoBlockUnitFlux := by
  rw [isNormalFluxConforming_iff]
  intro T₁ T₂ i _ k₁ k₂ _; simp [twoBlockUnitFlux]

/-- Concrete instantiation of the discrete Gauss–Green identity on `twoBlockNonMatchingMesh`
for `p(x₀, x₁) = x₀` and `twoBlockUnitFlux`. -/
theorem discrete_gauss_green_twoBlockUnitFlux :
    (∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) x,
          (reconstructVelocity twoBlockNonMatchingMesh twoBlockUnitFlux) x⟫_ℝ) +
      (∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set (EuclideanSpace ℝ (Fin 2))),
        x 0 * (enhancedDiv twoBlockNonMatchingMesh twoBlockUnitFlux) x) =
      boundaryNormalFlux twoBlockNonMatchingMesh
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) twoBlockUnitFlux := by
  have hp : IsPiecewiseC1OnMesh twoBlockNonMatchingMesh
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
    isPiecewiseC1OnMesh_of_contDiff (n := 1) twoBlockNonMatchingMesh
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  exact discrete_gauss_green (n := 1) twoBlockNonMatchingMesh hp twoBlockUnitFlux_conforming

/-- Concrete instantiation of the discrete Gauss–Green identity on `twoBlockNonMatchingMesh`
for the non-`C^1` function `p(x₀, x₁) = |x₀ - 1/2|` with a gradient kink along `x₀ = 1/2`. -/
theorem discrete_gauss_green_abs_interface_twoBlock :
    (∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z 0 - 1 / 2|) x,
          (reconstructVelocity twoBlockNonMatchingMesh twoBlockUnitFlux) x⟫_ℝ) +
      (∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set (EuclideanSpace ℝ (Fin 2))),
        |x 0 - 1 / 2| * (enhancedDiv twoBlockNonMatchingMesh twoBlockUnitFlux) x) =
      boundaryNormalFlux twoBlockNonMatchingMesh
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z 0 - 1 / 2|) twoBlockUnitFlux :=
  discrete_gauss_green (n := 1) twoBlockNonMatchingMesh
    isPiecewiseC1OnMesh_abs_interface_twoBlock twoBlockUnitFlux_conforming

end Witness

end PaperLib.FiniteElement
