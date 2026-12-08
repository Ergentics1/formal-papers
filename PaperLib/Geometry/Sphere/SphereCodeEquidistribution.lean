/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# One-vs-Rest Spherical Codes and Asymptotic Equidistribution

One-vs-rest convex-hull separation margins for finite spherical configurations on the unit sphere
`Metric.sphere (0 : E) 1` of a real inner product space `E`, optimality of max-margin one-vs-rest
spherical codes, orthogonal invariance, two-point benchmark evaluations, and the asymptotic
equidistribution conjecture as the number of points `K → ∞` in dimension `dim E ≥ 2`. All proved
results in this module hold unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `InnerProductGeometry.oneVsRestSphereMargin`: global one-vs-rest convex-hull separation margin
  `inf_k dist(w_k, conv {w_j | j ≠ k})` for `w : ι → Metric.sphere (0 : E) 1`.
* `InnerProductGeometry.IsMaxOneVsRestSphereCode`: optimality predicate asserting that `w`
  maximizes `oneVsRestSphereMargin` among all `ι`-indexed configurations on the unit sphere.
* `InnerProductGeometry.OneVsRestSphereCodeEquidistributionConjecture`: open asymptotic weak-star
  equidistribution conjecture for sequences of maximum-margin one-vs-rest spherical codes in
  dimension `dim E ≥ 2`.

## Main results

* `InnerProductGeometry.oneVsRestSphereMargin_eq_inf'`: finite minimum expression for
  `oneVsRestSphereMargin w` when `Nonempty ι`.
* `InnerProductGeometry.oneVsRestSphereMargin_nonneg`: nonnegativity of `oneVsRestSphereMargin w`.
* `InnerProductGeometry.oneVsRestSphereMargin_map_linearIsometryEquiv`,
  `InnerProductGeometry.isMaxOneVsRestSphereCode_map_linearIsometryEquiv`: invariance of the
  one-vs-rest margin and max-margin optimality under linear isometry equivalences `E ≃ₗᵢ[ℝ] F`.
* `InnerProductGeometry.oneVsRestSphereMargin_antipodal_and_repeated_fin2`:
  two-point benchmark in `EuclideanSpace ℝ (Fin 2)` showing that an antipodal pair attains the
  optimal margin `2` while a repeated pair has margin `0` and is not optimal.

## References

* S. V. Borodachov, D. P. Hardin, and E. B. Saff, *Discrete Energy on Rectifiable Sets*,
  Springer Monographs in Mathematics, Springer, 2019, Chapter 13,
  doi:10.1007/978-0-387-84808-2.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*,
  Grundlehren der mathematischen Wissenschaften, Springer, 1999,
  doi:10.1007/978-1-4757-6568-7.
* T. Ericson and V. Zinoviev, *Codes on Euclidean Spheres*, North-Holland Mathematical Library,
  Elsevier, 2001, doi:10.1016/s0924-6509(01)x8044-6.
* E. B. Saff and A. B. J. Kuijlaars, *Distributing many points on a sphere*,
  Math. Intelligencer **19** (1997), 5–11, doi:10.1007/bf03024331.
* D. P. Hardin and E. B. Saff, *Minimal Riesz energy point configurations for rectifiable
  $d$-dimensional manifolds*, Adv. Math. **193** (2005), 174–204,
  doi:10.1016/j.aim.2004.05.006.
* H. Cohn and A. Kumar, *Universally optimal distribution of points on spheres*,
  J. Amer. Math. Soc. **20** (2007), 99–148, doi:10.1090/s0894-0347-06-00546-7.

## Tags

spherical code, one-vs-rest margin, convex hull, equidistribution, unit sphere
-/

public section

open Filter Finset MeasureTheory Metric Set Topology

namespace InnerProductGeometry

section Margin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Global one-vs-rest convex-hull separation margin
`min_{k} dist(w_k, conv {w_j | j ≠ k})` of a finite spherical configuration
`w : ι → Metric.sphere (0 : E) 1`. -/
@[expose]
noncomputable def oneVsRestSphereMargin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → sphere (0 : E) 1) : ℝ :=
  sInf (Set.range fun k : ι ↦
    Metric.infDist (w k : E)
      (convexHull ℝ ((fun j : ι ↦ (w j : E)) '' ↑(Finset.univ.erase k))))

/-- Definitional unfolding of `oneVsRestSphereMargin`. -/
theorem oneVsRestSphereMargin_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → sphere (0 : E) 1) :
    oneVsRestSphereMargin w =
      sInf (Set.range fun k : ι ↦
        Metric.infDist (w k : E)
          (convexHull ℝ ((fun j : ι ↦ (w j : E)) '' ↑(Finset.univ.erase k)))) :=
  rfl

/-- Finite minimum expression for `oneVsRestSphereMargin w` when `Nonempty ι`. -/
theorem oneVsRestSphereMargin_eq_inf' {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (w : ι → sphere (0 : E) 1) :
    oneVsRestSphereMargin w =
      (Finset.univ : Finset ι).inf' Finset.univ_nonempty fun k : ι ↦
        Metric.infDist (w k : E)
          (convexHull ℝ ((fun j : ι ↦ (w j : E)) '' ↑(Finset.univ.erase k))) := by
  simpa only [oneVsRestSphereMargin_def, Set.image_univ, Finset.coe_univ, Finset.coe_image] using
    ((Finset.univ : Finset ι).inf'_eq_csInf_image Finset.univ_nonempty fun k : ι ↦
      Metric.infDist (w k : E)
        (convexHull ℝ ((fun j : ι ↦ (w j : E)) '' ↑(Finset.univ.erase k)))).symm

/-- Nonnegativity of `oneVsRestSphereMargin w` for any `w : ι → sphere (0 : E) 1`. -/
theorem oneVsRestSphereMargin_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → sphere (0 : E) 1) :
    0 ≤ oneVsRestSphereMargin w := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · rw [oneVsRestSphereMargin_def, Set.range_eq_empty, Real.sInf_empty]
  · rw [oneVsRestSphereMargin_eq_inf']
    exact Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ Metric.infDist_nonneg

private lemma isometry_infDist_image {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {f : α → β} (hf : Isometry f) (x : α) (s : Set α) :
    Metric.infDist (f x) (f '' s) = Metric.infDist x s := by
  simp only [Metric.infDist, Metric.infEDist, iInf_image, hf.edist_eq]

/-- Linear isometries preserve `oneVsRestSphereMargin`. -/
theorem oneVsRestSphereMargin_map_linearIsometryEquiv
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : E ≃ₗᵢ[ℝ] F) (w : ι → sphere (0 : E) 1) :
    oneVsRestSphereMargin (fun k ↦ (⟨f (w k : E), by simp⟩ : sphere (0 : F) 1)) =
      oneVsRestSphereMargin w := by
  have hterm (k : ι) :
      Metric.infDist (f (w k : E))
          (convexHull ℝ ((fun j : ι ↦ f (w j : E)) '' ↑(Finset.univ.erase k))) =
        Metric.infDist (w k : E)
          (convexHull ℝ ((fun j : ι ↦ (w j : E)) '' ↑(Finset.univ.erase k))) := by
    have himg :
        (fun j : ι ↦ f (w j : E)) '' ↑(Finset.univ.erase k) =
          f.toLinearMap '' ((fun j : ι ↦ (w j : E)) '' ↑(Finset.univ.erase k)) := by
      ext y
      simp
    rw [himg, ← LinearMap.image_convexHull]
    exact isometry_infDist_image f.isometry _ _
  simp only [oneVsRestSphereMargin_def, hterm]

/-- Predicate asserting that `w : ι → Metric.sphere (0 : E) 1` maximizes
`oneVsRestSphereMargin` among all `ι`-indexed configurations on `Metric.sphere (0 : E) 1`. -/
@[expose]
def IsMaxOneVsRestSphereCode {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → sphere (0 : E) 1) : Prop :=
  ∀ w' : ι → sphere (0 : E) 1, oneVsRestSphereMargin w' ≤ oneVsRestSphereMargin w

/-- Definitional unfolding of `IsMaxOneVsRestSphereCode`. -/
theorem isMaxOneVsRestSphereCode_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → sphere (0 : E) 1) :
    IsMaxOneVsRestSphereCode w =
      ∀ w' : ι → sphere (0 : E) 1, oneVsRestSphereMargin w' ≤ oneVsRestSphereMargin w :=
  rfl

/-- Characterization of `IsMaxOneVsRestSphereCode`. -/
theorem isMaxOneVsRestSphereCode_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → sphere (0 : E) 1} :
    IsMaxOneVsRestSphereCode w ↔
      ∀ w' : ι → sphere (0 : E) 1, oneVsRestSphereMargin w' ≤ oneVsRestSphereMargin w :=
  Iff.rfl

/-- Linear isometries preserve `IsMaxOneVsRestSphereCode`. -/
theorem isMaxOneVsRestSphereCode_map_linearIsometryEquiv
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : E ≃ₗᵢ[ℝ] F) {w : ι → sphere (0 : E) 1} (hw : IsMaxOneVsRestSphereCode w) :
    IsMaxOneVsRestSphereCode
      (fun k ↦ (⟨f (w k : E), by simp⟩ : sphere (0 : F) 1)) := by
  intro w'
  let u : ι → sphere (0 : E) 1 := fun k ↦ ⟨f.symm (w' k : F), by simp⟩
  have hw' :
      (fun k ↦ (⟨f (u k : E), by simp⟩ : sphere (0 : F) 1)) = w' := by
    ext k
    simp [u]
  calc
    oneVsRestSphereMargin w'
        = oneVsRestSphereMargin
            (fun k ↦ (⟨f (u k : E), by simp⟩ : sphere (0 : F) 1)) := by
          rw [hw']
    _ = oneVsRestSphereMargin u := oneVsRestSphereMargin_map_linearIsometryEquiv f u
    _ ≤ oneVsRestSphereMargin w := hw u
    _ = oneVsRestSphereMargin
          (fun k ↦ (⟨f (w k : E), by simp⟩ : sphere (0 : F) 1)) :=
        (oneVsRestSphereMargin_map_linearIsometryEquiv f w).symm

end Margin

private lemma oneVsRestSphereMargin_fin2
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : Fin 2 → sphere (0 : E) 1) :
    oneVsRestSphereMargin w = dist (w 0 : E) (w 1 : E) := by
  have h0 :
      Metric.infDist (w 0 : E)
        (convexHull ℝ ((fun j : Fin 2 ↦ (w j : E)) '' ↑(Finset.univ.erase (0 : Fin 2)))) =
        dist (w 0 : E) (w 1 : E) := by
    have herase : (Finset.univ.erase (0 : Fin 2)) = ({1} : Finset (Fin 2)) := by decide
    rw [herase, Finset.coe_singleton, Set.image_singleton, convexHull_singleton,
      Metric.infDist_singleton]
  have h1 :
      Metric.infDist (w 1 : E)
        (convexHull ℝ ((fun j : Fin 2 ↦ (w j : E)) '' ↑(Finset.univ.erase (1 : Fin 2)))) =
        dist (w 0 : E) (w 1 : E) := by
    have herase : (Finset.univ.erase (1 : Fin 2)) = ({0} : Finset (Fin 2)) := by decide
    rw [herase, Finset.coe_singleton, Set.image_singleton, convexHull_singleton,
      Metric.infDist_singleton, dist_comm]
  rw [oneVsRestSphereMargin_eq_inf']
  refine le_antisymm ?_ ?_
  · calc
      ((Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty fun k : Fin 2 ↦
          Metric.infDist (w k : E)
            (convexHull ℝ ((fun j : Fin 2 ↦ (w j : E)) '' ↑(Finset.univ.erase k))))
        ≤ Metric.infDist (w 0 : E)
            (convexHull ℝ ((fun j : Fin 2 ↦ (w j : E)) '' ↑(Finset.univ.erase (0 : Fin 2)))) :=
          Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))
      _ = dist (w 0 : E) (w 1 : E) := h0
  · refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
    fin_cases k
    · exact h0.ge
    · exact h1.ge

/-- Non-degenerate two-point benchmark in `EuclideanSpace ℝ (Fin 2)`: an antipodal pair
`w_ant = (e₀, -e₀)` achieves `oneVsRestSphereMargin w_ant = 2` and `IsMaxOneVsRestSphereCode w_ant`,
whereas a repeated pair `w_rep = (e₀, e₀)` has `oneVsRestSphereMargin w_rep = 0` and
`¬ IsMaxOneVsRestSphereCode w_rep`. -/
theorem oneVsRestSphereMargin_antipodal_and_repeated_fin2 :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    let neg_e₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨-EuclideanSpace.single 0 1, by simp⟩
    let w_ant : Fin 2 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      fun k ↦ if k = 0 then e₀ else neg_e₀
    let w_rep : Fin 2 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      fun _ ↦ e₀
    oneVsRestSphereMargin w_ant = 2 ∧
      IsMaxOneVsRestSphereCode w_ant ∧
      oneVsRestSphereMargin w_rep = 0 ∧
      ¬ IsMaxOneVsRestSphereCode w_rep := by
  intro e₀ neg_e₀ w_ant w_rep
  have hant_val : oneVsRestSphereMargin w_ant = 2 := by
    rw [oneVsRestSphereMargin_fin2]
    have hdiff : (w_ant 0 : EuclideanSpace ℝ (Fin 2)) - (w_ant 1 : EuclideanSpace ℝ (Fin 2)) =
        (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      simp only [w_ant, e₀, neg_e₀, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_succ_ne_one]
      module
    rw [dist_eq_norm, hdiff, norm_smul]
    simp
  have hant_max : IsMaxOneVsRestSphereCode w_ant := by
    intro w'
    rw [hant_val, oneVsRestSphereMargin_fin2]
    calc
      dist (w' 0 : EuclideanSpace ℝ (Fin 2)) (w' 1 : EuclideanSpace ℝ (Fin 2))
          ≤ ‖(w' 0 : EuclideanSpace ℝ (Fin 2))‖ + ‖(w' 1 : EuclideanSpace ℝ (Fin 2))‖ :=
            dist_le_norm_add_norm _ _
      _ = 2 := by
            rw [mem_sphere_zero_iff_norm.1 (w' 0).2, mem_sphere_zero_iff_norm.1 (w' 1).2]
            norm_num
  have hrep_val : oneVsRestSphereMargin w_rep = 0 := by
    rw [oneVsRestSphereMargin_fin2]
    simp [w_rep]
  have hrep_not_max : ¬ IsMaxOneVsRestSphereCode w_rep := by
    intro hmax
    have hle := hmax w_ant
    linarith
  exact ⟨hant_val, hant_max, hrep_val, hrep_not_max⟩

/-- Asymptotic weak-star equidistribution conjecture for maximum-margin one-vs-rest spherical
codes: in every finite-dimensional real inner product space `E` of dimension at least `2`, any
sequence `w_K : Fin K → S(E)` of max-margin one-vs-rest spherical codes (`K ≥ 2`) converges
weak-star as `K → ∞` to the normalized uniform surface measure on `S(E)` (analogous to Tammes
best-packing equidistribution; see S. V. Borodachov, D. P. Hardin, and E. B. Saff,
*Discrete Energy on Rectifiable Sets*, Springer, 2019, Chapter 13). -/
@[expose]
def OneVsRestSphereCodeEquidistributionConjecture.{u} : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E],
    2 ≤ Module.finrank ℝ E →
      ∀ (w : ∀ K : ℕ, Fin K → sphere (0 : E) 1),
        (∀ K : ℕ, 2 ≤ K → IsMaxOneVsRestSphereCode (w K)) →
        ∀ (f : C(sphere (0 : E) 1, ℝ)),
          Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f (w K k)) atTop
            (𝓝 (∫ x : sphere (0 : E) 1, f x ∂TauCeti.Probability.uniformSphereMeasure E))

/-- Definitional unfolding of `OneVsRestSphereCodeEquidistributionConjecture`. -/
theorem oneVsRestSphereCodeEquidistributionConjecture_def.{u} :
    OneVsRestSphereCodeEquidistributionConjecture.{u} =
      (∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E],
        2 ≤ Module.finrank ℝ E →
          ∀ (w : ∀ K : ℕ, Fin K → sphere (0 : E) 1),
            (∀ K : ℕ, 2 ≤ K → IsMaxOneVsRestSphereCode (w K)) →
            ∀ (f : C(sphere (0 : E) 1, ℝ)),
              Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f (w K k)) atTop
                (𝓝 (∫ x : sphere (0 : E) 1, f x ∂TauCeti.Probability.uniformSphereMeasure E))) :=
  rfl

/-- Characterization of `OneVsRestSphereCodeEquidistributionConjecture`. -/
@[simp, grind =]
theorem oneVsRestSphereCodeEquidistributionConjecture_iff.{u} :
    OneVsRestSphereCodeEquidistributionConjecture.{u} ↔
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E],
        2 ≤ Module.finrank ℝ E →
          ∀ (w : ∀ K : ℕ, Fin K → sphere (0 : E) 1),
            (∀ K : ℕ, 2 ≤ K → IsMaxOneVsRestSphereCode (w K)) →
            ∀ (f : C(sphere (0 : E) 1, ℝ)),
              Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f (w K k)) atTop
                (𝓝 (∫ x : sphere (0 : E) 1, f x ∂TauCeti.Probability.uniformSphereMeasure E)) :=
  Iff.rfl

end InnerProductGeometry
