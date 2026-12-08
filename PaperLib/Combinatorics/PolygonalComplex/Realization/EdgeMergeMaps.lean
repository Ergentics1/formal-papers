module

public import PaperLib.Combinatorics.PolygonalComplex.Realization.FaceMerge

/-!
# Boundary Reparametrizations and Quotient Maps for Edge Merging

This module constructs the boundary circle reparametrizations and continuous quotient realization
maps used to prove topological invariance under merging two faces across a strictly interior edge.

## Main declarations

- `TauCeti.PolygonalComplex.mergeArc₁`, `TauCeti.PolygonalComplex.mergeArc₂`: boundary circle
  reparametrizations for the two merged polygons.
- `TauCeti.PolygonalComplex.mergeFacesSplitC`: piecewise-linear circle break for the merged cell.
- `TauCeti.PolygonalComplex.mergeFacesFwd`: forward map
  `(C.mergeFacePair h).Realization → C.Realization`.
- `TauCeti.PolygonalComplex.mergeFacesBwdSkel`, `TauCeti.PolygonalComplex.mergeFacesBwdFace`:
  `1`-skeleton and `2`-cell lifts for the inverse realization map.
-/

public section

noncomputable section

open CategoryTheory Metric Set Topology unitInterval
open scoped ContinuousMap Real

namespace TauCeti.PolygonalComplex

/-! ### 1. Boundary Parameter Maps and `mergeFaces_realizationHomeomorph` -/

section MergeFaces

/-- Boundary circle reparametrization aligning `f₁`'s non-deleted arc with the upper semicircle. -/
def mergeArc₁ (n₁ : ℕ) (hn₁ : 2 ≤ n₁) : Circle ≃ₜ Circle :=
  let rot : Circle ≃ₜ Circle :=
    { toFun z := Circle.exp (2 * Real.pi * (1 / (n₁ : ℝ))) * z
      invFun z := Circle.exp (-(2 * Real.pi * (1 / (n₁ : ℝ)))) * z
      left_inv z := by
        dsimp only
        rw [← mul_assoc, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, one_mul]
      right_inv z := by
        dsimp only
        rw [← mul_assoc, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, one_mul]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have h1 : (0 : ℝ) < 1 - 1 / (n₁ : ℝ) := by
    have : (1 : ℝ) < (n₁ : ℝ) := by exact_mod_cast (by omega : 1 < n₁)
    rw [sub_pos, div_lt_one (by positivity)]; exact this
  have h2 : 1 - 1 / (n₁ : ℝ) < 1 := by
    have : (0 : ℝ) < 1 / (n₁ : ℝ) := by positivity
    linarith
  (circleBreakEquiv (1 / 2) (1 - 1 / (n₁ : ℝ)) (by norm_num) (by norm_num) h1 h2).trans rot

/-- Boundary circle reparametrization aligning `f₂`'s non-deleted arc with the lower semicircle. -/
def mergeArc₂ (n₂ : ℕ) (hn₂ : 2 ≤ n₂) : Circle ≃ₜ Circle :=
  have h1 : (0 : ℝ) < 1 / (n₂ : ℝ) := by positivity
  have h2 : 1 / (n₂ : ℝ) < 1 := by
    have : (1 : ℝ) < (n₂ : ℝ) := by exact_mod_cast (by omega : 1 < n₂)
    rw [div_lt_one (by positivity)]; exact this
  circleBreakEquiv (1 / 2) (1 / (n₂ : ℝ)) (by norm_num) (by norm_num) h1 h2

/-- Value of `mergeArc₁` on the lower half `[0, 1/2]` of the circle parameter. -/
lemma mergeArc₁_apply_le (n₁ : ℕ) (hn₁ : 2 ≤ n₁) (t : I) (ht : t.1 ≤ 1 / 2) :
    mergeArc₁ n₁ hn₁ (TauCeti.unitToCircle t) =
      TauCeti.unitToCircle ⟨(1 + 2 * ((n₁ : ℝ) - 1) * t.1) / (n₁ : ℝ), by
        have hn : (2 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn₁
        exact div_nonneg (by nlinarith [t.2.1]) (by linarith),
        (div_le_one (by positivity)).mpr (by
          have hn : (2 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn₁
          nlinarith [t.2.2])⟩ := by
  have hn_pos : (0 : ℝ) < (n₁ : ℝ) := by positivity
  have h1 : (0 : ℝ) < 1 - 1 / (n₁ : ℝ) := by
    have : (1 : ℝ) < (n₁ : ℝ) := by exact_mod_cast (by omega : 1 < n₁)
    rw [sub_pos, div_lt_one hn_pos]; exact this
  have h2 : 1 - 1 / (n₁ : ℝ) < 1 := by
    have : (0 : ℝ) < 1 / (n₁ : ℝ) := by positivity
    linarith
  dsimp only [mergeArc₁, Homeomorph.trans_apply]
  rw [circleBreakEquiv_unitToCircle, TauCeti.unitToCircle_apply, TauCeti.unitToCircle_apply]
  change Circle.exp (2 * Real.pi * (1 / (n₁ : ℝ))) * _ = _
  rw [← Circle.exp_add]
  congr 1
  rw [plIntervalFun_le (by norm_num) h1.le h2.le ht]
  field_simp [hn_pos.ne']

/-- Value of `mergeArc₁` on the upper half `[1/2, 1]` of the circle parameter. -/
lemma mergeArc₁_apply_ge (n₁ : ℕ) (hn₁ : 2 ≤ n₁) (t : I) (ht : 1 / 2 ≤ t.1) :
    mergeArc₁ n₁ hn₁ (TauCeti.unitToCircle t) =
      TauCeti.unitToCircle ⟨(2 * t.1 - 1) / (n₁ : ℝ), by
        have hn : (2 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn₁
        exact div_nonneg (by linarith) (by linarith),
        (div_le_one (by positivity)).mpr (by
          have hn : (2 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn₁
          nlinarith [t.2.2])⟩ := by
  have hn_pos : (0 : ℝ) < (n₁ : ℝ) := by positivity
  have h1 : (0 : ℝ) < 1 - 1 / (n₁ : ℝ) := by
    have : (1 : ℝ) < (n₁ : ℝ) := by exact_mod_cast (by omega : 1 < n₁)
    rw [sub_pos, div_lt_one hn_pos]; exact this
  have h2 : 1 - 1 / (n₁ : ℝ) < 1 := by
    have : (0 : ℝ) < 1 / (n₁ : ℝ) := by positivity
    linarith
  dsimp only [mergeArc₁, Homeomorph.trans_apply]
  rw [circleBreakEquiv_unitToCircle, TauCeti.unitToCircle_apply, TauCeti.unitToCircle_apply]
  change Circle.exp (2 * Real.pi * (1 / (n₁ : ℝ))) * _ = _
  rw [← Circle.exp_add]
  have hper := Circle.exp_two_pi_mul_int (1 : ℤ)
  conv_rhs => rw [← one_mul (Circle.exp _), ← hper, ← Circle.exp_add]
  congr 1
  rw [plIntervalFun_ge (by norm_num) (by norm_num) h1.le h2.le ht]
  field_simp [hn_pos.ne']
  ring

/-- Value of `mergeArc₂` on the lower half `[0, 1/2]` of the circle parameter. -/
lemma mergeArc₂_apply_le (n₂ : ℕ) (hn₂ : 2 ≤ n₂) (t : I) (ht : t.1 ≤ 1 / 2) :
    mergeArc₂ n₂ hn₂ (TauCeti.unitToCircle t) =
      TauCeti.unitToCircle ⟨2 * t.1 / (n₂ : ℝ),
        div_nonneg (mul_nonneg (by norm_num) t.2.1) (Nat.cast_nonneg _),
        (div_le_one (by positivity)).mpr (by
          have : (2 : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hn₂
          nlinarith [t.2.1])⟩ := by
  have hn_pos : (0 : ℝ) < (n₂ : ℝ) := by positivity
  have h1 : (0 : ℝ) < 1 / (n₂ : ℝ) := by positivity
  have h2 : 1 / (n₂ : ℝ) < 1 := by
    have : (1 : ℝ) < (n₂ : ℝ) := by exact_mod_cast (by omega : 1 < n₂)
    rw [div_lt_one hn_pos]; exact this
  dsimp only [mergeArc₂]
  rw [circleBreakEquiv_unitToCircle]
  congr 1; apply Subtype.ext
  rw [plIntervalFun_le (by norm_num) h1.le h2.le ht]
  field_simp [hn_pos.ne']

/-- Value of `mergeArc₂` on the upper half `[1/2, 1]` of the circle parameter. -/
lemma mergeArc₂_apply_ge (n₂ : ℕ) (hn₂ : 2 ≤ n₂) (t : I) (ht : 1 / 2 ≤ t.1) :
    mergeArc₂ n₂ hn₂ (TauCeti.unitToCircle t) =
      TauCeti.unitToCircle ⟨(1 + ((n₂ : ℝ) - 1) * (2 * t.1 - 1)) / (n₂ : ℝ), by
        have hn : (2 : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hn₂
        exact div_nonneg (by nlinarith [t.2.1]) (by linarith),
        (div_le_one (by positivity)).mpr (by
          have hn : (2 : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hn₂
          nlinarith [t.2.2])⟩ := by
  have hn_pos : (0 : ℝ) < (n₂ : ℝ) := by positivity
  have h1 : (0 : ℝ) < 1 / (n₂ : ℝ) := by positivity
  have h2 : 1 / (n₂ : ℝ) < 1 := by
    have : (1 : ℝ) < (n₂ : ℝ) := by exact_mod_cast (by omega : 1 < n₂)
    rw [div_lt_one hn_pos]; exact this
  dsimp only [mergeArc₂]
  rw [circleBreakEquiv_unitToCircle]
  congr 1; apply Subtype.ext
  rw [plIntervalFun_ge (by norm_num) (by norm_num) h1.le h2.le ht]
  field_simp [hn_pos.ne']; ring

private lemma merge_faceBoundary_match_upper (C : PolygonalComplex.{0, 0, 0})
    {f₁ f₂ : C.Face} (h : IsMergeableFacePair C f₁ f₂)
    (incl : C((C.mergeFacePair h).OneSkeleton, C.OneSkeleton))
    (hincl : ∀ (d : (C.mergeFacePair h).graph.E) (t : I),
      incl ((C.mergeFacePair h).dartPathTop d t) = C.dartPathTop d.1 t)
    (t : I) (ht : t.1 ≤ (C.sides f₁ - 1 : ℕ) / (((C.sides f₁ - 1) + (C.sides f₂ - 1) : ℕ) : ℝ)) :
    incl ((C.mergeFacePair h).faceBoundaryPath none t) =
      C.faceBoundaryPath f₁
        ⟨(1 + ((C.sides f₁ - 1 + (C.sides f₂ - 1) : ℕ) : ℝ) * t.1) / (C.sides f₁ : ℝ),
          div_nonneg (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) t.2.1))
            (Nat.cast_nonneg _),
          (div_le_one (by have := h.two_le_sides₁; positivity)).mpr (by
            have hN : (0 : ℝ) < ((C.sides f₁ - 1 + (C.sides f₂ - 1) : ℕ) : ℝ) :=
              Nat.cast_pos.mpr (by have := h.two_le_sides₁; have := h.two_le_sides₂; omega)
            have ht' := (le_div_iff₀ hN).mp (by simpa [mul_comm] using ht)
            have hm : ((C.sides f₁ - 1 : ℕ) : ℝ) + 1 = (C.sides f₁ : ℝ) := by
              exact_mod_cast (by have := h.two_le_sides₁; omega : C.sides f₁ - 1 + 1 = C.sides f₁)
            linarith)⟩ := by
  let m := C.sides f₁ - 1
  let k := C.sides f₂ - 1
  let N := m + k
  have hm_pos : 0 < m := by have := h.two_le_sides₁; omega
  have hk_pos : 0 < k := by have := h.two_le_sides₂; omega
  have hN_pos : 0 < N := by omega
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have ht_mul : t.1 * (N : ℝ) ≤ (m : ℝ) := by
    have := (le_div_iff₀ hN_real).mp ht; linarith
  let j : ℕ := min (Nat.floor (t.1 * (N : ℝ))) (m - 1)
  have hj_lt : j < m := by omega
  have hlo : j = 0 ∨ (j : ℝ) ≤ t.1 * (N : ℝ) := by
    by_cases hj0 : j = 0
    · exact Or.inl hj0
    · right; exact le_trans (Nat.cast_le.mpr (min_le_left _ _))
        (Nat.floor_le (mul_nonneg t.2.1 hN_real.le))
  have hhi : t.1 * (N : ℝ) ≤ (j : ℝ) + 1 := by
    by_cases hmin : Nat.floor (t.1 * (N : ℝ)) ≤ m - 1
    · rw [show j = Nat.floor (t.1 * (N : ℝ)) from min_eq_left hmin]
      exact (Nat.lt_floor_add_one _).le
    · rw [show j = m - 1 from min_eq_right (le_of_not_ge hmin),
        show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by exact_mod_cast (by omega : m - 1 + 1 = m)]
      exact ht_mul
  have hL := (C.mergeFacePair h).faceBoundaryPath_subinterval_eq none j
    (by rw [mergeFaces_sides_none]; omega) t hlo hhi
  let t₁ : I := ⟨(1 + (N : ℝ) * t.1) / (C.sides f₁ : ℝ),
    div_nonneg (add_nonneg zero_le_one (mul_nonneg hN_real.le t.2.1))
      (Nat.cast_nonneg _), by
    rw [div_le_one (by have := h.two_le_sides₁; positivity)]
    have hm1 : (m : ℝ) + 1 = (C.sides f₁ : ℝ) := by
      exact_mod_cast (by have := h.two_le_sides₁; omega : m + 1 = C.sides f₁)
    linarith⟩
  have ht₁_mul : t₁.1 * (C.sides f₁ : ℝ) = 1 + (N : ℝ) * t.1 := by
    dsimp only [t₁]; exact div_mul_cancel₀ _ (by have := h.two_le_sides₁; positivity)
  have hlo₁ : j + 1 = 0 ∨ ((j + 1 : ℕ) : ℝ) ≤ t₁.1 * (C.sides f₁ : ℝ) := by
    right; rw [ht₁_mul]; push_cast
    rcases hlo with hj0 | hle
    · rw [hj0]; simp only [CharP.cast_eq_zero, zero_add, le_add_iff_nonneg_right]
      exact mul_nonneg hN_real.le t.2.1
    · linarith
  have hhi₁ : t₁.1 * (C.sides f₁ : ℝ) ≤ ((j + 1 : ℕ) : ℝ) + 1 := by
    rw [ht₁_mul]; push_cast; linarith
  have hR := C.faceBoundaryPath_subinterval_eq f₁ (j + 1)
    (by have := h.two_le_sides₁; omega) t₁ hlo₁ hhi₁
  rw [hL, hincl, hR]
  have hside : ((C.mergeFacePair h).side none ⟨j, by rw [mergeFaces_sides_none]; omega⟩).1 =
      C.side f₁ ⟨j + 1, by have := h.two_le_sides₁; omega⟩ := by
    rw [show (C.mergeFacePair h).side none ⟨j, by rw [mergeFaces_sides_none]; omega⟩ =
      ⟨C.side f₁ ⟨j + 1, by have := h.two_le_sides₁; omega⟩,
        merge_side_ne₁ h (j + 1) (by omega) (by have := h.two_le_sides₁; omega)⟩ from
      dite_eq_left hj_lt]
  have hparam : (t : ℝ) * ((C.mergeFacePair h).sides none : ℝ) - (j : ℝ) =
      (t₁ : ℝ) * (C.sides f₁ : ℝ) - ((j + 1 : ℕ) : ℝ) := by
    change t.1 * (N : ℝ) - (j : ℝ) = t₁.1 * (C.sides f₁ : ℝ) - ((j + 1 : ℕ) : ℝ)
    rw [ht₁_mul]; push_cast; ring
  rw [hside, hparam]

private lemma merge_faceBoundary_match_lower (C : PolygonalComplex.{0, 0, 0})
    {f₁ f₂ : C.Face} (h : IsMergeableFacePair C f₁ f₂)
    (incl : C((C.mergeFacePair h).OneSkeleton, C.OneSkeleton))
    (hincl : ∀ (d : (C.mergeFacePair h).graph.E) (t : I),
      incl ((C.mergeFacePair h).dartPathTop d t) = C.dartPathTop d.1 t)
    (t : I) (ht : (C.sides f₁ - 1 : ℕ) / (((C.sides f₁ - 1) + (C.sides f₂ - 1) : ℕ) : ℝ) ≤ t.1) :
    incl ((C.mergeFacePair h).faceBoundaryPath none t) =
      C.faceBoundaryPath f₂
        ⟨(1 + ((C.sides f₁ - 1 + (C.sides f₂ - 1) : ℕ) : ℝ) * t.1 -
            ((C.sides f₁ - 1 : ℕ) : ℝ)) / (C.sides f₂ : ℝ), by
          have := h.two_le_sides₂
          have hN : (0 : ℝ) < ((C.sides f₁ - 1 + (C.sides f₂ - 1) : ℕ) : ℝ) :=
            Nat.cast_pos.mpr (by have := h.two_le_sides₁; have := h.two_le_sides₂; omega)
          have ht' := (div_le_iff₀ hN).mp ht
          exact div_nonneg (by linarith) (by positivity),
          (div_le_one (by have := h.two_le_sides₂; positivity)).mpr (by
            have hm_add_k : ((C.sides f₁ - 1 : ℕ) : ℝ) + ((C.sides f₂ - 1 : ℕ) : ℝ) =
                ((C.sides f₁ - 1 + (C.sides f₂ - 1) : ℕ) : ℝ) := by push_cast; rfl
            have hk : ((C.sides f₂ - 1 : ℕ) : ℝ) + 1 = (C.sides f₂ : ℝ) := by
              exact_mod_cast (by have := h.two_le_sides₂; omega : C.sides f₂ - 1 + 1 = C.sides f₂)
            nlinarith [t.2.2])⟩ := by
  let m := C.sides f₁ - 1
  let k := C.sides f₂ - 1
  let N := m + k
  have hm_pos : 0 < m := by have := h.two_le_sides₁; omega
  have hk_pos : 0 < k := by have := h.two_le_sides₂; omega
  have hN_pos : 0 < N := by omega
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have ht_mul : (m : ℝ) ≤ t.1 * (N : ℝ) := by
    have := (div_le_iff₀ hN_real).mp ht; linarith
  have ht_mul_le : t.1 * (N : ℝ) ≤ (m : ℝ) + (k : ℝ) := by
    have hmk : (m : ℝ) + (k : ℝ) = (N : ℝ) := by exact_mod_cast rfl
    nlinarith [t.2.2]
  let r : ℕ := min (Nat.floor (t.1 * (N : ℝ) - (m : ℝ))) (k - 1)
  have hr_lt : r < k := by omega
  let j : ℕ := m + r
  have hj_lt : j < N := by omega
  have hlo_r : (r : ℝ) ≤ t.1 * (N : ℝ) - (m : ℝ) :=
    le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le (sub_nonneg.mpr ht_mul))
  have hhi_r : t.1 * (N : ℝ) - (m : ℝ) ≤ (r : ℝ) + 1 := by
    by_cases hmin : Nat.floor (t.1 * (N : ℝ) - (m : ℝ)) ≤ k - 1
    · rw [show r = Nat.floor (t.1 * (N : ℝ) - (m : ℝ)) from min_eq_left hmin]
      exact (Nat.lt_floor_add_one _).le
    · rw [show r = k - 1 from min_eq_right (le_of_not_ge hmin),
        show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) by exact_mod_cast (by omega : k - 1 + 1 = k)]
      linarith
  have hlo : j = 0 ∨ (j : ℝ) ≤ t.1 * (N : ℝ) := by
    right; rw [show (j : ℝ) = (m : ℝ) + (r : ℝ) by exact_mod_cast rfl]; linarith
  have hhi : t.1 * (N : ℝ) ≤ (j : ℝ) + 1 := by
    rw [show (j : ℝ) = (m : ℝ) + (r : ℝ) by exact_mod_cast rfl]; linarith
  have hL := (C.mergeFacePair h).faceBoundaryPath_subinterval_eq none j
    (by rw [mergeFaces_sides_none]; omega) t hlo hhi
  let t₂ : I := ⟨(1 + (N : ℝ) * t.1 - (m : ℝ)) / (C.sides f₂ : ℝ),
    div_nonneg (by linarith) (by have := h.two_le_sides₂; positivity),
    (div_le_one (by have := h.two_le_sides₂; positivity)).mpr (by
      have hk1 : (k : ℝ) + 1 = (C.sides f₂ : ℝ) := by
        exact_mod_cast (by have := h.two_le_sides₂; omega : k + 1 = C.sides f₂)
      linarith)⟩
  have ht₂_mul : t₂.1 * (C.sides f₂ : ℝ) = 1 + (N : ℝ) * t.1 - (m : ℝ) := by
    dsimp only [t₂]; exact div_mul_cancel₀ _ (by have := h.two_le_sides₂; positivity)
  have hlo₂ : r + 1 = 0 ∨ ((r + 1 : ℕ) : ℝ) ≤ t₂.1 * (C.sides f₂ : ℝ) := by
    right; rw [ht₂_mul]; push_cast; linarith
  have hhi₂ : t₂.1 * (C.sides f₂ : ℝ) ≤ ((r + 1 : ℕ) : ℝ) + 1 := by
    rw [ht₂_mul]; push_cast; linarith
  have hR := C.faceBoundaryPath_subinterval_eq f₂ (r + 1)
    (by have := h.two_le_sides₂; omega) t₂ hlo₂ hhi₂
  rw [hL, hincl, hR]
  have hside : ((C.mergeFacePair h).side none ⟨j, by rw [mergeFaces_sides_none]; omega⟩).1 =
      C.side f₂ ⟨r + 1, by have := h.two_le_sides₂; omega⟩ := by
    have hj_lt_f₂ : j - m + 1 < C.sides f₂ := by
      have := h.two_le_sides₂; dsimp only [j, r, k] at *; omega
    rw [show (C.mergeFacePair h).side none ⟨j, by rw [mergeFaces_sides_none]; omega⟩ =
      ⟨C.side f₂ ⟨j - m + 1, hj_lt_f₂⟩,
        merge_side_ne₂ h (j - m + 1) (by omega) hj_lt_f₂⟩ from
      dite_eq_right (by dsimp only [j]; omega)]
    exact congrArg (C.side f₂) (Fin.ext (by dsimp only [j]; omega))
  have hparam : (t : ℝ) * ((C.mergeFacePair h).sides none : ℝ) - (j : ℝ) =
      (t₂ : ℝ) * (C.sides f₂ : ℝ) - ((r + 1 : ℕ) : ℝ) := by
    change t.1 * (N : ℝ) - (j : ℝ) = t₂.1 * (C.sides f₂ : ℝ) - ((r + 1 : ℕ) : ℝ)
    rw [ht₂_mul, show (j : ℝ) = (m : ℝ) + (r : ℝ) by exact_mod_cast rfl]
    push_cast; ring
  rw [hside, hparam]

private lemma merge_fold_diameter_left (C : PolygonalComplex.{0, 0, 0})
    {f₁ f₂ : C.Face} (h : IsMergeableFacePair C f₁ f₂)
    (s : I) (w0 : Metric.closedBall (0 : ℂ) 1)
    (hup : upperUnfold w0 =
      ⟨(TauCeti.unitToCircle ⟨(1 + s.1) / 2, by linarith [s.2.1], by linarith [s.2.2]⟩ : ℂ),
        mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩) :
    C.realizationFace f₁ (radialHomeomorph (mergeArc₁ (C.sides f₁) h.two_le_sides₁)
      (diskTwoHomeomorphComplexClosedBall.symm (upperUnfold w0))) =
      C.realizationIncl (C.dartPathTop (C.side f₁ ⟨0, C.sides_pos f₁⟩) s) := by
  have hsymm_up : diskTwoHomeomorphComplexClosedBall.symm (upperUnfold w0) =
      TopCat.diskBoundaryInclusion.{0} 2 (diskBoundaryTwoHomeomorphCircle.symm
        (TauCeti.unitToCircle ⟨(1 + s.1) / 2, by linarith [s.2.1], by linarith [s.2.2]⟩)) := by
    apply diskTwoHomeomorphComplexClosedBall.injective; apply Subtype.ext
    rw [Homeomorph.apply_symm_apply, hup, diskTwoHomeomorphComplexClosedBall_boundary,
      Homeomorph.apply_symm_apply]
  let p₁ : I := ⟨s.1 / (C.sides f₁ : ℝ),
    div_nonneg s.2.1 (Nat.cast_nonneg _),
    (div_le_one (by have := h.two_le_sides₁; positivity)).mpr (by
      have : (2 : ℝ) ≤ (C.sides f₁ : ℝ) := by exact_mod_cast h.two_le_sides₁
      linarith [s.2.2])⟩
  have harc : mergeArc₁ (C.sides f₁) h.two_le_sides₁
      (TauCeti.unitToCircle ⟨(1 + s.1) / 2, by linarith [s.2.1], by linarith [s.2.2]⟩) =
      TauCeti.unitToCircle p₁ :=
    (mergeArc₁_apply_ge (C.sides f₁) h.two_le_sides₁ _ (by linarith [s.2.1])).trans
      (congrArg TauCeti.unitToCircle (Subtype.ext (by dsimp only [p₁]; ring)))
  rw [hsymm_up, radialHomeomorph_boundary, Homeomorph.apply_symm_apply,
    C.realizationFace_boundary, Homeomorph.apply_symm_apply, harc, Path.toCircle_unitToCircle]
  have h1 := C.faceBoundaryPath_subinterval_eq f₁ 0 (C.sides_pos f₁) p₁ (Or.inl rfl) (by
    dsimp only [p₁]
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (C.sides_pos f₁).ne')]; linarith [s.2.2])
  rw [h1]
  have hproj1 : Set.projIcc 0 1 zero_le_one (p₁.1 * (C.sides f₁ : ℝ) - (0 : ℕ)) = s := by
    apply Subtype.ext
    dsimp only [p₁]
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (C.sides_pos f₁).ne'), Nat.cast_zero, sub_zero]
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one s.2)
  rw [hproj1]

private lemma merge_fold_diameter_right (C : PolygonalComplex.{0, 0, 0})
    {f₁ f₂ : C.Face} (h : IsMergeableFacePair C f₁ f₂)
    (s : I) (w0 : Metric.closedBall (0 : ℂ) 1)
    (hlo : lowerUnfold w0 =
      ⟨(TauCeti.unitToCircle ⟨(1 - s.1) / 2, by linarith [s.2.2], by linarith [s.2.1]⟩ : ℂ),
        mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩) :
    C.realizationFace f₂ (radialHomeomorph (mergeArc₂ (C.sides f₂) h.two_le_sides₂)
      (diskTwoHomeomorphComplexClosedBall.symm (lowerUnfold w0))) =
      C.realizationIncl (C.dartPathTop (C.side f₂ ⟨0, C.sides_pos f₂⟩) (unitInterval.symm s)) := by
  have hsymm_lo : diskTwoHomeomorphComplexClosedBall.symm (lowerUnfold w0) =
      TopCat.diskBoundaryInclusion.{0} 2 (diskBoundaryTwoHomeomorphCircle.symm
        (TauCeti.unitToCircle ⟨(1 - s.1) / 2, by linarith [s.2.2], by linarith [s.2.1]⟩)) := by
    apply diskTwoHomeomorphComplexClosedBall.injective; apply Subtype.ext
    rw [Homeomorph.apply_symm_apply, hlo, diskTwoHomeomorphComplexClosedBall_boundary,
      Homeomorph.apply_symm_apply]
  let p₂ : I := ⟨(1 - s.1) / (C.sides f₂ : ℝ),
    div_nonneg (by linarith [s.2.2]) (Nat.cast_nonneg _),
    (div_le_one (by have := h.two_le_sides₂; positivity)).mpr (by
      have : (2 : ℝ) ≤ (C.sides f₂ : ℝ) := by exact_mod_cast h.two_le_sides₂
      linarith [s.2.1])⟩
  have harc : mergeArc₂ (C.sides f₂) h.two_le_sides₂
      (TauCeti.unitToCircle ⟨(1 - s.1) / 2, by linarith [s.2.2], by linarith [s.2.1]⟩) =
      TauCeti.unitToCircle p₂ :=
    (mergeArc₂_apply_le (C.sides f₂) h.two_le_sides₂ _ (by linarith [s.2.1])).trans
      (congrArg TauCeti.unitToCircle (Subtype.ext (by dsimp only [p₂]; ring)))
  rw [hsymm_lo, radialHomeomorph_boundary, Homeomorph.apply_symm_apply,
    C.realizationFace_boundary, Homeomorph.apply_symm_apply, harc, Path.toCircle_unitToCircle]
  have h2 := C.faceBoundaryPath_subinterval_eq f₂ 0 (C.sides_pos f₂) p₂ (Or.inl rfl) (by
    dsimp only [p₂]
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (C.sides_pos f₂).ne')]; linarith [s.2.1])
  rw [h2]
  have hproj2 : Set.projIcc 0 1 zero_le_one (p₂.1 * (C.sides f₂ : ℝ) - (0 : ℕ)) =
      unitInterval.symm s := by
    apply Subtype.ext
    dsimp only [p₂]
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (C.sides_pos f₂).ne'), Nat.cast_zero, sub_zero]
    exact congrArg Subtype.val
      (Set.projIcc_of_mem zero_le_one ⟨by linarith [s.2.2], by linarith [s.2.1]⟩)
  rw [hproj2]

private lemma merge_fold_diameter_glue (C : PolygonalComplex.{0, 0, 0})
    {f₁ f₂ : C.Face} (h : IsMergeableFacePair C f₁ f₂)
    (w : Metric.closedBall (0 : ℂ) 1) (him0 : (w : ℂ).im = 0) :
    C.realizationFace f₁ (radialHomeomorph (mergeArc₁ (C.sides f₁) h.two_le_sides₁)
      (diskTwoHomeomorphComplexClosedBall.symm (upperUnfold w))) =
      C.realizationFace f₂ (radialHomeomorph (mergeArc₂ (C.sides f₂) h.two_le_sides₂)
        (diskTwoHomeomorphComplexClosedBall.symm (lowerUnfold w))) := by
  let e₀ : C.graph.E := C.side f₁ ⟨0, C.sides_pos f₁⟩
  have hx_mem : -1 ≤ (w : ℂ).re ∧ (w : ℂ).re ≤ 1 := by
    have hsq := normSq_le_one_of_mem_closedBall w.2
    rw [him0] at hsq
    exact ⟨by nlinarith, by nlinarith⟩
  have hneg : -1 ≤ -(w : ℂ).re ∧ -(w : ℂ).re ≤ 1 :=
    ⟨by linarith [hx_mem.2], by linarith [hx_mem.1]⟩
  let s : I := ⟨Real.arccos (-(w : ℂ).re) / Real.pi,
    div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)⟩
  have hs : (w : ℂ).re = -Real.cos (Real.pi * s.1) := by
    dsimp only [s]
    rw [mul_div_cancel₀ _ Real.pi_pos.ne', Real.cos_arccos hneg.1 hneg.2, neg_neg]
  let w0 : Metric.closedBall (0 : ℂ) 1 := ⟨((w : ℂ).re : ℂ),
    mem_closedBall_zero_iff.mpr (by simpa [Complex.norm_real] using abs_le.mpr hx_mem)⟩
  have hw_eq : w = w0 := Subtype.ext (Complex.ext rfl him0)
  rw [hw_eq, merge_fold_diameter_left C h s w0 (Subtype.ext (upperUnfold_on_diameter hx_mem s hs)),
    merge_fold_diameter_right C h s w0 (Subtype.ext (lowerUnfold_on_diameter hx_mem s hs)),
    show C.side f₁ ⟨0, C.sides_pos f₁⟩ = e₀ from rfl, h.side_zero_rev]
  have hrev_s := congrFun (congrArg DFunLike.coe (C.dartPathTop_rev e₀)) (unitInterval.symm s)
  simp only [Path.cast_coe, Path.symm_apply, Function.comp_apply,
    unitInterval.symm_symm] at hrev_s
  rw [hrev_s]

/-- Piecewise-linear circle break splitting the merged face boundary into upper and lower arcs. -/
def mergeFacesSplitC (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) : Circle ≃ₜ Circle :=
  let m : ℕ := C.sides f₁ - 1
  let k : ℕ := C.sides f₂ - 1
  let N : ℕ := m + k
  have hm_pos : 0 < m := by have := h.two_le_sides₁; omega
  have hk_pos : 0 < k := by have := h.two_le_sides₂; omega
  have hN_pos : 0 < N := by omega
  let u : ℝ := (m : ℝ) / (N : ℝ)
  have hu0 : 0 < u := div_pos (Nat.cast_pos.mpr hm_pos) (Nat.cast_pos.mpr hN_pos)
  have hu1 : u < 1 :=
    (div_lt_one (Nat.cast_pos.mpr hN_pos)).mpr (by exact_mod_cast (by omega : m < N))
  circleBreakEquiv u (1 / 2) hu0 hu1 (by norm_num) (by norm_num)

/-- Canonical inclusion of the `1`-skeleton of `C.mergeFacePair h` into `C.OneSkeleton`. -/
def mergeFacesInclSkel (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) : C((C.mergeFacePair h).OneSkeleton, C.OneSkeleton) :=
  (C.mergeFacePair h).oneSkeletonLift
    (fun v ↦ C.oneSkeletonVert v)
    (fun d ↦ C.dartPathTop d.1)
    (fun d t ↦ congrFun (congrArg DFunLike.coe (C.dartPathTop_rev d.1)) t)

/-- Folding map sending the upper and lower half-disks of the merged cell onto `f₁` and `f₂`. -/
def mergeFacesFoldMap (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) : C(Metric.closedBall (0 : ℂ) 1, C.Realization) :=
  let disk₁ : TopCat.disk.{0} 2 ≃ₜ TopCat.disk.{0} 2 :=
    radialHomeomorph (mergeArc₁ (C.sides f₁) h.two_le_sides₁)
  let disk₂ : TopCat.disk.{0} 2 ≃ₜ TopCat.disk.{0} 2 :=
    radialHomeomorph (mergeArc₂ (C.sides f₂) h.two_le_sides₂)
  ⟨fun w ↦ if 0 ≤ (w : ℂ).im then
      C.realizationFace f₁ (disk₁ (diskTwoHomeomorphComplexClosedBall.symm (upperUnfold w)))
    else
      C.realizationFace f₂ (disk₂ (diskTwoHomeomorphComplexClosedBall.symm (lowerUnfold w))),
    continuous_if_le continuous_const (Complex.continuous_im.comp continuous_subtype_val)
      ((C.realizationFace f₁).continuous.comp (disk₁.continuous.comp
        (diskTwoHomeomorphComplexClosedBall.symm.continuous.comp
          continuous_upperUnfold))).continuousOn
      ((C.realizationFace f₂).continuous.comp (disk₂.continuous.comp
        (diskTwoHomeomorphComplexClosedBall.symm.continuous.comp
          continuous_lowerUnfold))).continuousOn
      fun w hw ↦ merge_fold_diameter_glue C h w hw.symm⟩

/-- Evaluation of `mergeFacesFoldMap` on the upper half-disk `0 ≤ Im w`. -/
lemma mergeFacesFoldMap_im_ge (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) (w : Metric.closedBall (0 : ℂ) 1) (hw : 0 ≤ (w : ℂ).im) :
    mergeFacesFoldMap C h w = C.realizationFace f₁
      (radialHomeomorph (mergeArc₁ (C.sides f₁) h.two_le_sides₁)
        (diskTwoHomeomorphComplexClosedBall.symm (upperUnfold w))) := by
  change (if 0 ≤ (w : ℂ).im then _ else _) = _; rw [ite_eq_left hw]

/-- Evaluation of `mergeFacesFoldMap` on the lower half-disk `Im w ≤ 0`. -/
lemma mergeFacesFoldMap_im_le (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) (w : Metric.closedBall (0 : ℂ) 1) (hw : (w : ℂ).im ≤ 0) :
    mergeFacesFoldMap C h w = C.realizationFace f₂
      (radialHomeomorph (mergeArc₂ (C.sides f₂) h.two_le_sides₂)
        (diskTwoHomeomorphComplexClosedBall.symm (lowerUnfold w))) := by
  rcases eq_or_lt_of_le hw with h0 | hlt
  · change (if 0 ≤ (w : ℂ).im then _ else _) = _
    rw [ite_eq_left h0.symm.le]
    exact merge_fold_diameter_glue C h w h0
  · change (if 0 ≤ (w : ℂ).im then _ else _) = _; rw [ite_eq_right (not_le.mpr hlt)]

/-- Face-level attaching maps for `(C.mergeFacePair h).Realization → C.Realization`. -/
def mergeFacesFwdFace (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) (f : (C.mergeFacePair h).Face) :
    TopCat.disk.{0} 2 ⟶ TopCat.of C.Realization :=
  match f with
  | none => TopCat.ofHom ((mergeFacesFoldMap C h).comp
      ⟨fun z ↦ diskTwoHomeomorphComplexClosedBall (radialHomeomorph (mergeFacesSplitC C h) z),
        diskTwoHomeomorphComplexClosedBall.continuous.comp
          (radialHomeomorph (mergeFacesSplitC C h)).continuous⟩)
  | some g => TopCat.ofHom (C.realizationFace g.1)

/-- Forward continuous quotient map `(C.mergeFacePair h).Realization → C.Realization`. -/
def mergeFacesFwd (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) : C((C.mergeFacePair h).Realization, C.Realization) := by
  let m : ℕ := C.sides f₁ - 1
  let k : ℕ := C.sides f₂ - 1
  let N : ℕ := m + k
  have hm_pos : 0 < m := by have := h.two_le_sides₁; omega
  have hk_pos : 0 < k := by have := h.two_le_sides₂; omega
  have hN_pos : 0 < N := by omega
  let u : ℝ := (m : ℝ) / (N : ℝ)
  have hu0 : 0 < u := div_pos (Nat.cast_pos.mpr hm_pos) (Nat.cast_pos.mpr hN_pos)
  have hu1 : u < 1 :=
    (div_lt_one (Nat.cast_pos.mpr hN_pos)).mpr (by exact_mod_cast (by omega : m < N))
  let splitC : Circle ≃ₜ Circle := mergeFacesSplitC C h
  let splitD : TopCat.disk.{0} 2 ≃ₜ TopCat.disk.{0} 2 := radialHomeomorph splitC
  let arc₁ : Circle ≃ₜ Circle := mergeArc₁ (C.sides f₁) h.two_le_sides₁
  let arc₂ : Circle ≃ₜ Circle := mergeArc₂ (C.sides f₂) h.two_le_sides₂
  let disk₁ : TopCat.disk.{0} 2 ≃ₜ TopCat.disk.{0} 2 := radialHomeomorph arc₁
  let disk₂ : TopCat.disk.{0} 2 ≃ₜ TopCat.disk.{0} 2 := radialHomeomorph arc₂
  let inclSkel := mergeFacesInclSkel C h
  have hincl_dart : ∀ (d : (C.mergeFacePair h).graph.E) (t : I),
      inclSkel ((C.mergeFacePair h).dartPathTop d t) = C.dartPathTop d.1 t := fun d t ↦
    (C.mergeFacePair h).oneSkeletonLift_dartPathTop _ _ _ d t
  let noneFace : (C.mergeFacePair h).Face := none
  let mergedFace (g : {f : C.Face // f ≠ f₁ ∧ f ≠ f₂}) : (C.mergeFacePair h).Face := some g
  refine (C.mergeFacePair h).realizationLift (C.realizationIncl.comp inclSkel)
    (mergeFacesFwdFace C h) fun f ↦ ?_
  ext s
  cases f with
  | some g =>
    have hfa : (C.mergeFacePair h).faceAttachingMap (mergedFace g) s =
        ((C.mergeFacePair h).faceBoundaryPath (mergedFace g)).toCircle
          (diskBoundaryTwoHomeomorphCircle s) :=
      (C.mergeFacePair h).faceAttachingMap_apply (mergedFace g) s
    change C.realizationFace g.1 (TopCat.diskBoundaryInclusion.{0} 2 s) =
      C.realizationIncl (inclSkel ((C.mergeFacePair h).faceAttachingMap (mergedFace g) s))
    rw [C.realizationFace_boundary g.1 s, hfa]
    obtain ⟨t, ht⟩ := TauCeti.unitToCircle_surjective (diskBoundaryTwoHomeomorphCircle s)
    rw [← ht, Path.toCircle_unitToCircle, Path.toCircle_unitToCircle]
    congr 1
    exact (map_faceBoundaryPath_eq inclSkel (mergedFace g) g.1 rfl
      (fun k r ↦ by rw [hincl_dart]; rfl) t).symm
  | none =>
    obtain ⟨t, ht⟩ := TauCeti.unitToCircle_surjective (diskBoundaryTwoHomeomorphCircle s)
    have hfa : (C.mergeFacePair h).faceAttachingMap noneFace s =
        ((C.mergeFacePair h).faceBoundaryPath noneFace).toCircle
          (diskBoundaryTwoHomeomorphCircle s) :=
      (C.mergeFacePair h).faceAttachingMap_apply noneFace s
    change mergeFacesFoldMap C h (diskTwoHomeomorphComplexClosedBall
        (splitD (TopCat.diskBoundaryInclusion.{0} 2 s))) =
      C.realizationIncl (inclSkel ((C.mergeFacePair h).faceAttachingMap noneFace s))
    rw [hfa, ← ht, Path.toCircle_unitToCircle]
    dsimp only [splitD]
    rw [radialHomeomorph_boundary, ← ht]
    dsimp only [splitC, mergeFacesSplitC]
    rw [circleBreakEquiv_unitToCircle]
    set t' := plIntervalFun u (1 / 2) t
    have hbd : diskTwoHomeomorphComplexClosedBall (TopCat.diskBoundaryInclusion.{0} 2
        (diskBoundaryTwoHomeomorphCircle.symm (TauCeti.unitToCircle t'))) =
        ⟨(TauCeti.unitToCircle t' : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩ := by
      apply Subtype.ext
      rw [diskTwoHomeomorphComplexClosedBall_boundary, Homeomorph.apply_symm_apply]
    rw [hbd]
    by_cases htu : t.1 ≤ u
    · have ht'le : t'.1 ≤ 1 / 2 := by
        rw [plIntervalFun_le hu0 (by norm_num) (by norm_num) htu]
        rw [div_le_iff₀ hu0]; nlinarith
      have him : 0 ≤ (TauCeti.unitToCircle t' : ℂ).im := by
        rw [TauCeti.unitToCircle_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
        exact Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg (by positivity) t'.2.1) (by nlinarith [Real.pi_pos])
      rw [mergeFacesFoldMap_im_ge C h _ him]
      have huf : upperFold ⟨(TauCeti.unitToCircle t' : ℂ), _⟩ =
          ⟨(TauCeti.unitToCircle t' : ℂ), _⟩ := upperFold_mem_sphere_of_im_nonneg t' ht'le
      have huu : upperUnfold
          ⟨(TauCeti.unitToCircle t' : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩ =
          ⟨(TauCeti.unitToCircle t' : ℂ),
            mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩ := by
        conv_lhs => rw [← huf]
        exact upperUnfold_upperFold _
      rw [huu]
      have hsymm : diskTwoHomeomorphComplexClosedBall.symm
          ⟨(TauCeti.unitToCircle t' : ℂ),
            mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩ =
          TopCat.diskBoundaryInclusion.{0} 2 (diskBoundaryTwoHomeomorphCircle.symm
            (TauCeti.unitToCircle t')) := by
        apply diskTwoHomeomorphComplexClosedBall.injective; apply Subtype.ext
        rw [Homeomorph.apply_symm_apply, diskTwoHomeomorphComplexClosedBall_boundary,
          Homeomorph.apply_symm_apply]
      rw [hsymm]
      rw [radialHomeomorph_boundary, Homeomorph.apply_symm_apply,
        C.realizationFace_boundary, Homeomorph.apply_symm_apply,
        mergeArc₁_apply_le (C.sides f₁) h.two_le_sides₁ t' ht'le,
        Path.toCircle_unitToCircle]
      have ht'_eq : t'.1 = t.1 * (1 / 2) / u :=
        plIntervalFun_le hu0 (by norm_num) (by norm_num) htu
      have hparam : (1 + 2 * ((C.sides f₁ : ℝ) - 1) * t'.1) / (C.sides f₁ : ℝ) =
          (1 + (N : ℝ) * t.1) / (C.sides f₁ : ℝ) := by
        rw [ht'_eq]
        dsimp only [u]
        have hm_cast : (C.sides f₁ : ℝ) - 1 = (m : ℝ) := by
          rw [← Nat.cast_one, ← Nat.cast_sub (by have := h.two_le_sides₁; omega)]
        rw [hm_cast]
        field_simp [Nat.cast_ne_zero.mpr hm_pos.ne', Nat.cast_ne_zero.mpr hN_pos.ne']
      congr 1
      dsimp only [noneFace]
      calc
        (C.faceBoundaryPath f₁)
            ⟨(1 + 2 * ((C.sides f₁ : ℝ) - 1) * t'.1) / (C.sides f₁ : ℝ), _⟩
          = (C.faceBoundaryPath f₁)
              ⟨(1 + ((C.sides f₁ - 1 + (C.sides f₂ - 1) : ℕ) : ℝ) * t.1) /
                (C.sides f₁ : ℝ), _⟩ := by
              congr 2
        _ = inclSkel (((C.mergeFacePair h).faceBoundaryPath none) t) :=
              (merge_faceBoundary_match_upper C h inclSkel hincl_dart t htu).symm
    · have htu' : u ≤ t.1 := (not_le.mp htu).le
      have ht'ge : 1 / 2 ≤ t'.1 := by
        rw [plIntervalFun_ge hu0 hu1 (by norm_num) (by norm_num) htu']
        have h1u : 0 < 1 - u := sub_pos.mpr hu1
        have : 0 ≤ (t.1 - u) * (1 - 1 / 2) / (1 - u) :=
          div_nonneg (mul_nonneg (sub_nonneg.mpr htu') (by norm_num)) h1u.le
        linarith
      have him : (TauCeti.unitToCircle t' : ℂ).im ≤ 0 := by
        rw [TauCeti.unitToCircle_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
        have harg : 2 * Real.pi * t'.1 - Real.pi ∈ Set.Icc 0 Real.pi := by
          constructor <;> nlinarith [Real.pi_pos, t'.2.2]
        have hsin : Real.sin (2 * Real.pi * t'.1) = -Real.sin (2 * Real.pi * t'.1 - Real.pi) := by
          have h1 := Real.sin_add (2 * Real.pi * t'.1 - Real.pi) Real.pi
          rw [sub_add_cancel, Real.sin_pi, Real.cos_pi] at h1
          linarith
        rw [hsin]; linarith [Real.sin_nonneg_of_nonneg_of_le_pi harg.1 harg.2]
      rw [mergeFacesFoldMap_im_le C h _ him]
      have hlf : lowerFold ⟨(TauCeti.unitToCircle t' : ℂ), _⟩ =
          ⟨(TauCeti.unitToCircle t' : ℂ), _⟩ := lowerFold_mem_sphere_of_im_nonpos t' ht'ge
      have hlu : lowerUnfold
          ⟨(TauCeti.unitToCircle t' : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩ =
          ⟨(TauCeti.unitToCircle t' : ℂ),
            mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩ := by
        conv_lhs => rw [← hlf]
        exact lowerUnfold_lowerFold _
      rw [hlu]
      have hsymm : diskTwoHomeomorphComplexClosedBall.symm
          ⟨(TauCeti.unitToCircle t' : ℂ),
            mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩ =
          TopCat.diskBoundaryInclusion.{0} 2 (diskBoundaryTwoHomeomorphCircle.symm
            (TauCeti.unitToCircle t')) := by
        apply diskTwoHomeomorphComplexClosedBall.injective; apply Subtype.ext
        rw [Homeomorph.apply_symm_apply, diskTwoHomeomorphComplexClosedBall_boundary,
          Homeomorph.apply_symm_apply]
      rw [hsymm]
      rw [radialHomeomorph_boundary, Homeomorph.apply_symm_apply,
        C.realizationFace_boundary, Homeomorph.apply_symm_apply,
        mergeArc₂_apply_ge (C.sides f₂) h.two_le_sides₂ t' ht'ge,
        Path.toCircle_unitToCircle]
      have ht'_eq : t'.1 = 1 / 2 + (t.1 - u) * (1 - 1 / 2) / (1 - u) :=
        plIntervalFun_ge hu0 hu1 (by norm_num) (by norm_num) htu'
      have hparam : (1 + ((C.sides f₂ : ℝ) - 1) * (2 * t'.1 - 1)) / (C.sides f₂ : ℝ) =
          (1 + (N : ℝ) * t.1 - (m : ℝ)) / (C.sides f₂ : ℝ) := by
        rw [ht'_eq]; dsimp only [u]
        have hk_cast : (C.sides f₂ : ℝ) - 1 = (k : ℝ) := by
          rw [← Nat.cast_one, ← Nat.cast_sub (by have := h.two_le_sides₂; omega)]
        have hN_cast : (N : ℝ) = (m : ℝ) + (k : ℝ) := by exact_mod_cast rfl
        rw [hk_cast, hN_cast]
        field_simp [Nat.cast_ne_zero.mpr hk_pos.ne', Nat.cast_ne_zero.mpr hN_pos.ne']
        ring
      congr 1
      dsimp only [noneFace]
      calc
        (C.faceBoundaryPath f₂)
            ⟨(1 + ((C.sides f₂ : ℝ) - 1) * (2 * t'.1 - 1)) / (C.sides f₂ : ℝ), _⟩
          = (C.faceBoundaryPath f₂)
              ⟨(1 + ((C.sides f₁ - 1 + (C.sides f₂ - 1) : ℕ) : ℝ) * t.1 -
                ((C.sides f₁ - 1 : ℕ) : ℝ)) / (C.sides f₂ : ℝ), _⟩ := by
              congr 2
        _ = inclSkel (((C.mergeFacePair h).faceBoundaryPath none) t) :=
              (merge_faceBoundary_match_lower C h inclSkel hincl_dart t htu').symm

/-- Horizontal diameter path inside the merged `2`-cell onto which the deleted edge maps. -/
def mergeFacesChordPath (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) :
    Path ((C.mergeFacePair h).realizationVert
      (C.graph.src (C.side f₁ ⟨0, lt_of_lt_of_le (by decide) h.two_le_sides₁⟩)))
      ((C.mergeFacePair h).realizationVert
        (C.graph.tgt (C.side f₁ ⟨0, lt_of_lt_of_le (by decide) h.two_le_sides₁⟩))) := by
  let m : ℕ := C.sides f₁ - 1
  let k : ℕ := C.sides f₂ - 1
  let N : ℕ := m + k
  let e₀ : C.graph.E := C.side f₁ ⟨0, lt_of_lt_of_le (by decide) h.two_le_sides₁⟩
  have hm_pos : 0 < m := by have := h.two_le_sides₁; omega
  have hk_pos : 0 < k := by have := h.two_le_sides₂; omega
  have hN_pos : 0 < N := by omega
  let u : ℝ := (m : ℝ) / (N : ℝ)
  have hu0 : 0 < u := div_pos (Nat.cast_pos.mpr hm_pos) (Nat.cast_pos.mpr hN_pos)
  have hu1 : u < 1 :=
    (div_lt_one (Nat.cast_pos.mpr hN_pos)).mpr (by exact_mod_cast (by omega : m < N))
  let splitC : Circle ≃ₜ Circle := mergeFacesSplitC C h
  let splitD : TopCat.disk.{0} 2 ≃ₜ TopCat.disk.{0} 2 := radialHomeomorph splitC
  let noneFace : (C.mergeFacePair h).Face := none
  refine
    { toFun := fun t ↦ (C.mergeFacePair h).realizationFace noneFace
        (splitD.symm (diskTwoHomeomorphComplexClosedBall.symm
          ⟨((-Real.cos (Real.pi * t.1) : ℝ) : ℂ), mem_closedBall_zero_iff.mpr (by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]
            exact Real.abs_cos_le_one (Real.pi * t.1))⟩))
      continuous_toFun := ((C.mergeFacePair h).realizationFace noneFace).continuous.comp
        (splitD.symm.continuous.comp (diskTwoHomeomorphComplexClosedBall.symm.continuous.comp
          (Continuous.subtype_mk (Complex.continuous_ofReal.comp
            (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)).neg) _)))
      source' := by
        have h0 : ((-Real.cos (Real.pi * (0 : I).1) : ℝ) : ℂ) =
            (TauCeti.unitToCircle ⟨1 / 2, by norm_num, by norm_num⟩ : ℂ) := by
          rw [TauCeti.unitToCircle_apply, Circle.coe_exp]
          have hexp : (2 * Real.pi * ((1 / 2 : ℝ)) : ℝ) = Real.pi := by ring
          rw [hexp, Complex.exp_pi_mul_I]
          simp
        rw [show diskTwoHomeomorphComplexClosedBall.symm
            ⟨((-Real.cos (Real.pi * (0 : I).1) : ℝ) : ℂ), _⟩ =
            TopCat.diskBoundaryInclusion.{0} 2 (diskBoundaryTwoHomeomorphCircle.symm
              (TauCeti.unitToCircle ⟨1 / 2, by norm_num, by norm_num⟩)) from by
          apply diskTwoHomeomorphComplexClosedBall.injective; apply Subtype.ext
          rw [Homeomorph.apply_symm_apply, diskTwoHomeomorphComplexClosedBall_boundary,
            Homeomorph.apply_symm_apply]
          exact h0]
        dsimp only [splitD]
        rw [radialHomeomorph_symm_boundary, Homeomorph.apply_symm_apply]
        dsimp only [splitC, mergeFacesSplitC]
        rw [circleBreakEquiv_symm_unitToCircle]
        have hpl : plIntervalFun (1 / 2) u ⟨1 / 2, by norm_num, by norm_num⟩ =
            ⟨u, hu0.le, hu1.le⟩ := by
          apply Subtype.ext
          rw [plIntervalFun_le (by norm_num) hu0.le hu1.le (le_rfl : (1 / 2 : ℝ) ≤ 1 / 2)]
          dsimp only; ring
        have hrf := (C.mergeFacePair h).realizationFace_boundary noneFace
          (diskBoundaryTwoHomeomorphCircle.symm (TauCeti.unitToCircle ⟨u, hu0.le, hu1.le⟩))
        rw [hpl, hrf, Homeomorph.apply_symm_apply, Path.toCircle_unitToCircle]
        have hfb := (C.mergeFacePair h).faceBoundaryPath_subinterval_eq noneFace (m - 1)
          (by change m - 1 < m + k; omega) ⟨u, hu0.le, hu1.le⟩
          (by by_cases hm1 : m - 1 = 0
              · exact Or.inl hm1
              · right
                change ((m - 1 : ℕ) : ℝ) ≤ u * ((m + k : ℕ) : ℝ)
                dsimp only [u]; rw [div_mul_cancel₀ _ (by positivity)]
                exact_mod_cast (by omega : m - 1 ≤ m))
          (by change u * ((m + k : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) + 1
              dsimp only [u]; rw [div_mul_cancel₀ _ (by positivity)]
              exact_mod_cast (by omega : m ≤ m - 1 + 1))
        rw [hfb]
        have hproj1 : Set.projIcc 0 1 zero_le_one
            ((⟨u, hu0.le, hu1.le⟩ : I).1 * ((C.mergeFacePair h).sides noneFace : ℝ) -
              ((m - 1 : ℕ) : ℝ)) = 1 := Subtype.ext <| by
          have hsides : ((C.mergeFacePair h).sides noneFace : ℝ) = (m : ℝ) + (k : ℝ) := by
            change ((m + k : ℕ) : ℝ) = (m : ℝ) + (k : ℝ); push_cast; rfl
          have hu_val : (⟨u, hu0.le, hu1.le⟩ : I).1 = (m : ℝ) / ((m : ℝ) + (k : ℝ)) := by
            change u = (m : ℝ) / ((m : ℝ) + (k : ℝ)); dsimp only [u, N]; push_cast; rfl
          rw [hsides, hu_val, div_mul_cancel₀ _ (by positivity)]
          rw [show (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 by
            rw [← Nat.cast_sub (by have := hm_pos; omega),
              show m - (m - 1) = 1 by have := hm_pos; omega, Nat.cast_one],
            Set.projIcc_right]; rfl
        rw [hproj1, Path.target]
        congr 2
        have hside_m :
            ((C.mergeFacePair h).side noneFace ⟨m - 1, by change m - 1 < m + k; omega⟩).1 =
            C.side f₁ ⟨m, by have := h.two_le_sides₁; omega⟩ := by
          rw [show (C.mergeFacePair h).side noneFace ⟨m - 1, by change m - 1 < m + k; omega⟩ =
            ⟨C.side f₁ ⟨m - 1 + 1, by have := h.two_le_sides₁; omega⟩,
              merge_side_ne₁ h (m - 1 + 1) (by have := hm_pos; omega)
                (by have := h.two_le_sides₁; omega)⟩ from
            dite_eq_left (by dsimp only [m]; have := hm_pos; omega)]
          exact congrArg (C.side f₁) (Fin.ext (by dsimp only [m]; have := hm_pos; omega))
        change C.graph.tgt ((C.mergeFacePair h).side noneFace ⟨m - 1, _⟩).1 = C.graph.src e₀
        rw [hside_m]
        have hadj := C.tgt_side f₁ ⟨m, by have := h.two_le_sides₁; omega⟩
        have hfin : finRotate (C.sides f₁) ⟨m, by have := h.two_le_sides₁; omega⟩ =
            ⟨0, by have := h.two_le_sides₁; omega⟩ := by
          have finRotate_last (n : ℕ) (hn : 2 ≤ n) :
              finRotate n ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := by
            rcases n with _ | _ | n
            · omega
            · omega
            · exact Fin.ext (by simp [Fin.val_add, Nat.mod_self])
          exact finRotate_last (C.sides f₁) h.two_le_sides₁
        rwa [hfin] at hadj
      target' := by
        have h1 : ((-Real.cos (Real.pi * (1 : I).1) : ℝ) : ℂ) = (TauCeti.unitToCircle 0 : ℂ) := by
          apply Complex.ext <;> simp [TauCeti.unitToCircle_apply]
        rw [show diskTwoHomeomorphComplexClosedBall.symm
            ⟨((-Real.cos (Real.pi * (1 : I).1) : ℝ) : ℂ), _⟩ =
            TopCat.diskBoundaryInclusion.{0} 2 (diskBoundaryTwoHomeomorphCircle.symm
              (TauCeti.unitToCircle 0)) from by
          apply diskTwoHomeomorphComplexClosedBall.injective; apply Subtype.ext
          rw [Homeomorph.apply_symm_apply, diskTwoHomeomorphComplexClosedBall_boundary,
            Homeomorph.apply_symm_apply]
          exact h1]
        dsimp only [splitD]
        rw [radialHomeomorph_symm_boundary, Homeomorph.apply_symm_apply]
        dsimp only [splitC, mergeFacesSplitC]
        have hrf := (C.mergeFacePair h).realizationFace_boundary noneFace
          (diskBoundaryTwoHomeomorphCircle.symm (TauCeti.unitToCircle 0))
        rw [circleBreakEquiv_symm_unitToCircle,
          plIntervalFun_zero (by norm_num) hu0.le hu1.le,
          hrf, Homeomorph.apply_symm_apply,
          Path.toCircle_unitToCircle]
        have hfb := (C.mergeFacePair h).faceBoundaryPath_subinterval_eq noneFace 0
          ((C.mergeFacePair h).sides_pos noneFace) 0 (Or.inl rfl) (by simp)
        rw [hfb]
        have hproj0 : Set.projIcc 0 1 zero_le_one
            ((0 : I).1 * ((C.mergeFacePair h).sides noneFace : ℝ) - (0 : ℕ)) = 0 :=
          Subtype.ext <| by simp
        rw [hproj0, Path.source]
        congr 2
        have hside_0 :
            ((C.mergeFacePair h).side noneFace ⟨0, (C.mergeFacePair h).sides_pos noneFace⟩).1 =
            C.side f₁ ⟨1, by have := h.two_le_sides₁; omega⟩ := by
          rw [show (C.mergeFacePair h).side noneFace ⟨0, (C.mergeFacePair h).sides_pos noneFace⟩ =
            ⟨C.side f₁ ⟨0 + 1, by have := h.two_le_sides₁; omega⟩,
              merge_side_ne₁ h (0 + 1) (by omega) (by have := h.two_le_sides₁; omega)⟩ from
            dite_eq_left hm_pos]
        change C.graph.src ((C.mergeFacePair h).side noneFace ⟨0, _⟩).1 = C.graph.tgt e₀
        rw [hside_0]
        have hadj := C.tgt_side f₁ ⟨0, by have := h.two_le_sides₁; omega⟩
        have hfin : finRotate (C.sides f₁) ⟨0, by have := h.two_le_sides₁; omega⟩ =
            ⟨1, by have := h.two_le_sides₁; omega⟩ := by
          have finRotate_zero (n : ℕ) (hn : 2 ≤ n) :
              finRotate n ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
            rcases n with _ | _ | n
            · omega
            · omega
            · simp
          exact finRotate_zero (C.sides f₁) h.two_le_sides₁
        rw [hfin] at hadj; exact hadj.symm }

/-- Map on `C.OneSkeleton` sending the deleted edge to the chord. -/
def mergeFacesBwdSkel (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) : C(C.OneSkeleton, (C.mergeFacePair h).Realization) :=
  let e₀ : C.graph.E := C.side f₁ ⟨0, lt_of_lt_of_le (by decide) h.two_le_sides₁⟩
  let e₀Geom : C.graph.GeomEdge := C.graph.toGeomEdge e₀
  let chordPath := mergeFacesChordPath C h
  C.oneSkeletonLift
    (fun v ↦ (C.mergeFacePair h).realizationVert v)
    (fun d ↦
      @dite _ (C.graph.toGeomEdge d = e₀Geom) (Classical.propDecidable _)
        (fun hd ↦ @dite _ (d = e₀) (Classical.propDecidable _)
          (fun hde ↦ chordPath.cast
            (congrArg (C.mergeFacePair h).realizationVert (congrArg C.graph.src hde))
            (congrArg (C.mergeFacePair h).realizationVert (congrArg C.graph.tgt hde)))
          (fun hde ↦ chordPath.symm.cast
            (congrArg (C.mergeFacePair h).realizationVert
              ((C.graph.tgt_rev d).symm.trans
                (congrArg C.graph.tgt
                  ((C.graph.toGeomEdge_eq_toGeomEdge_iff.mp hd).resolve_left (Ne.symm hde)).symm)))
            (congrArg (C.mergeFacePair h).realizationVert
              ((C.graph.src_rev d).symm.trans
                (congrArg C.graph.src
                  ((C.graph.toGeomEdge_eq_toGeomEdge_iff.mp hd).resolve_left
                    (Ne.symm hde)).symm)))))
        (fun hd ↦
          ((C.mergeFacePair h).dartPathTop ⟨d, hd⟩).map
            (C.mergeFacePair h).realizationIncl.continuous))
    (fun d t ↦ by
      by_cases hd : C.graph.toGeomEdge d = e₀Geom
      · have hd_rev : C.graph.toGeomEdge (C.graph.rev d) = e₀Geom := by
          rwa [C.graph.toGeomEdge_rev]
        simp only [hd_rev, hd, ↓reduceDIte]
        rcases (C.graph.toGeomEdge_eq_toGeomEdge_iff.mp hd) with rfl | hrev
        · simp only [C.graph.rev_ne e₀, ↓reduceDIte, Path.cast_coe, Path.symm_apply]; rfl
        · have hdne : d ≠ e₀ := fun heq ↦ C.graph.rev_ne d (hrev.symm.trans heq.symm)
          simp only [hrev.symm, hdne, ↓reduceDIte, Path.cast_coe, Path.symm_apply,
            Function.comp_apply, unitInterval.symm_symm]
      · have hd_rev : C.graph.toGeomEdge (C.graph.rev d) ≠ e₀Geom := by
          rwa [C.graph.toGeomEdge_rev]
        simp only [hd_rev, hd, ↓reduceDIte]
        have hrev := congrFun (congrArg DFunLike.coe
          ((C.mergeFacePair h).dartPathTop_rev ⟨d, hd⟩)) t
        simp only [Path.cast_coe, Path.symm_apply, Function.comp_apply] at hrev ⊢
        exact congrArg (C.mergeFacePair h).realizationIncl hrev)

/-- Face-level attaching maps for `C.Realization → (C.mergeFacePair h).Realization`. -/
def mergeFacesBwdFace (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) (f : C.Face) :
    TopCat.disk.{0} 2 ⟶ TopCat.of (C.mergeFacePair h).Realization :=
  let splitD : TopCat.disk.{0} 2 ≃ₜ TopCat.disk.{0} 2 := radialHomeomorph (mergeFacesSplitC C h)
  let disk₁ : TopCat.disk.{0} 2 ≃ₜ TopCat.disk.{0} 2 :=
    radialHomeomorph (mergeArc₁ (C.sides f₁) h.two_le_sides₁)
  let disk₂ : TopCat.disk.{0} 2 ≃ₜ TopCat.disk.{0} 2 :=
    radialHomeomorph (mergeArc₂ (C.sides f₂) h.two_le_sides₂)
  let noneFace : (C.mergeFacePair h).Face := none
  let mergedFace (g : {f : C.Face // f ≠ f₁ ∧ f ≠ f₂}) : (C.mergeFacePair h).Face := some g
  @dite _ (f = f₁) (Classical.propDecidable _)
    (fun _ ↦ TopCat.ofHom (((C.mergeFacePair h).realizationFace noneFace).comp
      ⟨fun z ↦ splitD.symm (diskTwoHomeomorphComplexClosedBall.symm
        (upperFold (diskTwoHomeomorphComplexClosedBall (disk₁.symm z)))),
        splitD.symm.continuous.comp (diskTwoHomeomorphComplexClosedBall.symm.continuous.comp
          (continuous_upperFold.comp
            (diskTwoHomeomorphComplexClosedBall.continuous.comp disk₁.symm.continuous)))⟩))
    (fun hf₁ ↦ @dite _ (f = f₂) (Classical.propDecidable _)
      (fun _ ↦ TopCat.ofHom (((C.mergeFacePair h).realizationFace noneFace).comp
        ⟨fun z ↦ splitD.symm (diskTwoHomeomorphComplexClosedBall.symm
          (lowerFold (diskTwoHomeomorphComplexClosedBall (disk₂.symm z)))),
          splitD.symm.continuous.comp (diskTwoHomeomorphComplexClosedBall.symm.continuous.comp
            (continuous_lowerFold.comp
              (diskTwoHomeomorphComplexClosedBall.continuous.comp disk₂.symm.continuous)))⟩))
      (fun hf₂ ↦ TopCat.ofHom ((C.mergeFacePair h).realizationFace (mergedFace ⟨f, hf₁, hf₂⟩))))

/-- Evaluation of `mergeFacesInclSkel` on a dart path of `C.mergeFacePair h`. -/
lemma mergeFacesInclSkel_dartPathTop (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) (d : (C.mergeFacePair h).graph.E) (t : I) :
    mergeFacesInclSkel C h ((C.mergeFacePair h).dartPathTop d t) = C.dartPathTop d.1 t :=
  (C.mergeFacePair h).oneSkeletonLift_dartPathTop _ _ _ d t

/-- Evaluation of `mergeFacesFwd` on the `1`-skeleton of `C.mergeFacePair h`. -/
lemma mergeFacesFwd_realizationIncl (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) (x : (C.mergeFacePair h).OneSkeleton) :
    mergeFacesFwd C h ((C.mergeFacePair h).realizationIncl x) =
      C.realizationIncl (mergeFacesInclSkel C h x) :=
  congrFun (congrArg DFunLike.coe
    ((C.mergeFacePair h).realizationLift_comp_incl
      (C.realizationIncl.comp (mergeFacesInclSkel C h)) (mergeFacesFwdFace C h) _)) x

/-- Evaluation of `mergeFacesFwd` on a `2`-cell of `C.mergeFacePair h`. -/
lemma mergeFacesFwd_realizationFace (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) (f : (C.mergeFacePair h).Face) (z : TopCat.disk.{0} 2) :
    mergeFacesFwd C h ((C.mergeFacePair h).realizationFace f z) = (mergeFacesFwdFace C h f) z :=
  ((C.mergeFacePair h).realizationLift_face
    (C.realizationIncl.comp (mergeFacesInclSkel C h)) (mergeFacesFwdFace C h) _ f) z

/-- Evaluation of `mergeFacesFwdFace` on an unmerged face `some g`. -/
lemma mergeFacesFwdFace_some (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) (g : {f : C.Face // f ≠ f₁ ∧ f ≠ f₂})
    (z : TopCat.disk.{0} 2) :
    (mergeFacesFwdFace C h (some g)) z = C.realizationFace g.1 z := by rfl

/-- Evaluation of `mergeFacesFwdFace` on the merged face `none`. -/
lemma mergeFacesFwdFace_none (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) (z : TopCat.disk.{0} 2) :
    (mergeFacesFwdFace C h none) z =
      mergeFacesFoldMap C h
        (diskTwoHomeomorphComplexClosedBall (radialHomeomorph (mergeFacesSplitC C h) z)) := by rfl

/-- Pointwise formula for `mergeFacesChordPath`. -/
lemma mergeFacesChordPath_apply (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) (t : I) :
    ((C.mergeFacePair h).realizationFace none)
      ((radialHomeomorph (mergeFacesSplitC C h)).symm
        (diskTwoHomeomorphComplexClosedBall.symm
          ⟨((-Real.cos (Real.pi * t.1) : ℝ) : ℂ), mem_closedBall_zero_iff.mpr (by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]
            exact Real.abs_cos_le_one (Real.pi * t.1))⟩)) =
      mergeFacesChordPath C h t := by rfl

/-- Value of `mergeFacesBwdFace` on the first merged face `f₁`. -/
lemma mergeFacesBwdFace_f₁ (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) (z : TopCat.disk.{0} 2) :
    (mergeFacesBwdFace C h f₁) z =
      ((C.mergeFacePair h).realizationFace none)
        ((radialHomeomorph (mergeFacesSplitC C h)).symm
          (diskTwoHomeomorphComplexClosedBall.symm
            (upperFold (diskTwoHomeomorphComplexClosedBall
              ((radialHomeomorph (mergeArc₁ (C.sides f₁) h.two_le_sides₁)).symm z))))) := by
  simp only [mergeFacesBwdFace, ↓reduceDIte]; rfl

/-- Value of `mergeFacesBwdFace` on the second merged face `f₂`. -/
lemma mergeFacesBwdFace_f₂ (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) (z : TopCat.disk.{0} 2) :
    (mergeFacesBwdFace C h f₂) z =
      ((C.mergeFacePair h).realizationFace none)
        ((radialHomeomorph (mergeFacesSplitC C h)).symm
          (diskTwoHomeomorphComplexClosedBall.symm
            (lowerFold (diskTwoHomeomorphComplexClosedBall
              ((radialHomeomorph (mergeArc₂ (C.sides f₂) h.two_le_sides₂)).symm z))))) := by
  simp only [mergeFacesBwdFace, h.ne.symm, ↓reduceDIte]; rfl

/-- Value of `mergeFacesBwdFace` on any unmerged face `f`. -/
lemma mergeFacesBwdFace_other (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) (f : C.Face) (hf₁ : f ≠ f₁) (hf₂ : f ≠ f₂)
    (z : TopCat.disk.{0} 2) :
    (mergeFacesBwdFace C h f) z =
      (C.mergeFacePair h).realizationFace (some ⟨f, hf₁, hf₂⟩) z := by
  simp only [mergeFacesBwdFace, hf₁, hf₂, ↓reduceDIte]; rfl

/-- Evaluation of `mergeFacesInclSkel` on a vertex of `C.mergeFacePair h`. -/
lemma mergeFacesInclSkel_oneSkeletonVert (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) (v : (C.mergeFacePair h).graph.V) :
    mergeFacesInclSkel C h ((C.mergeFacePair h).oneSkeletonVert v) = C.oneSkeletonVert v :=
  (C.mergeFacePair h).oneSkeletonLift_vert _ _ _ v

/-- Evaluation of `mergeFacesBwdSkel` on a vertex of `C.OneSkeleton`. -/
lemma mergeFacesBwdSkel_oneSkeletonVert (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) (v : C.graph.V) :
    mergeFacesBwdSkel C h (C.oneSkeletonVert v) = (C.mergeFacePair h).realizationVert v :=
  C.oneSkeletonLift_vert _ _ _ v

/-- Evaluation of `mergeFacesBwdSkel` on the deleted edge `side f₁ 0`. -/
lemma mergeFacesBwdSkel_dartPathTop_eq (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) (t : I) :
    mergeFacesBwdSkel C h
      (C.dartPathTop (C.side f₁ ⟨0, lt_of_lt_of_le (by decide) h.two_le_sides₁⟩) t) =
      mergeFacesChordPath C h t := by
  dsimp only [mergeFacesBwdSkel]
  simp only [C.oneSkeletonLift_dartPathTop, ↓reduceDIte, Path.cast_coe]

/-- Evaluation of `mergeFacesBwdSkel` on the reverse of the deleted edge. -/
lemma mergeFacesBwdSkel_dartPathTop_rev (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) (d : C.graph.E)
    (hd : C.graph.toGeomEdge d =
      C.graph.toGeomEdge (C.side f₁ ⟨0, lt_of_lt_of_le (by decide) h.two_le_sides₁⟩))
    (hdne : d ≠ C.side f₁ ⟨0, lt_of_lt_of_le (by decide) h.two_le_sides₁⟩) (t : I) :
    mergeFacesBwdSkel C h (C.dartPathTop d t) =
      mergeFacesChordPath C h (unitInterval.symm t) := by
  dsimp only [mergeFacesBwdSkel]
  simp only [C.oneSkeletonLift_dartPathTop, hd, hdne, ↓reduceDIte, Path.cast_coe]; rfl

/-- Evaluation of `mergeFacesBwdSkel` on any non-deleted edge. -/
lemma mergeFacesBwdSkel_dartPathTop_ne (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) (d : C.graph.E)
    (hd : C.graph.toGeomEdge d ≠
      C.graph.toGeomEdge (C.side f₁ ⟨0, lt_of_lt_of_le (by decide) h.two_le_sides₁⟩)) (t : I) :
    mergeFacesBwdSkel C h (C.dartPathTop d t) =
      (C.mergeFacePair h).realizationIncl ((C.mergeFacePair h).dartPathTop ⟨d, hd⟩ t) := by
  dsimp only [mergeFacesBwdSkel]
  simp only [C.oneSkeletonLift_dartPathTop, hd, ↓reduceDIte]; rfl

/-- Evaluation of `(mergeFacesSplitC C h).symm` on `unitToCircle t`. -/
lemma mergeFacesSplitC_symm_unitToCircle (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) (t : I) :
    (mergeFacesSplitC C h).symm (TauCeti.unitToCircle t) =
      TauCeti.unitToCircle
        (plIntervalFun (1 / 2)
          ((C.sides f₁ - 1 : ℕ) / (((C.sides f₁ - 1) + (C.sides f₂ - 1) : ℕ) : ℝ)) t) := by
  dsimp only [mergeFacesSplitC]
  exact circleBreakEquiv_symm_unitToCircle _ _ _ _ _ _ t

/-- Evaluation of `(mergeFacesSplitC C h).symm` at `1`. -/
@[simp] lemma mergeFacesSplitC_symm_one (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) :
    (mergeFacesSplitC C h).symm 1 = 1 := by
  have ha : (0 : ℝ) < (C.sides f₁ - 1 : ℕ) / (((C.sides f₁ - 1) + (C.sides f₂ - 1) : ℕ) : ℝ) := by
    have h₁ : 1 ≤ C.sides f₁ - 1 := Nat.le_sub_of_add_le h.two_le_sides₁
    have h₂ : 1 ≤ C.sides f₂ - 1 := Nat.le_sub_of_add_le h.two_le_sides₂
    positivity
  have hb : ((C.sides f₁ - 1 : ℕ) / (((C.sides f₁ - 1) + (C.sides f₂ - 1) : ℕ) : ℝ)) < 1 := by
    have h₁ : 1 ≤ C.sides f₁ - 1 := Nat.le_sub_of_add_le h.two_le_sides₁
    have h₂ : 1 ≤ C.sides f₂ - 1 := Nat.le_sub_of_add_le h.two_le_sides₂
    rw [div_lt_one (by positivity)]
    exact_mod_cast (by omega : C.sides f₁ - 1 < (C.sides f₁ - 1) + (C.sides f₂ - 1))
  rw [← TauCeti.unitToCircle_zero, mergeFacesSplitC_symm_unitToCircle]
  congr 1; ext
  rw [plIntervalFun_le (by norm_num) ha.le hb.le (by norm_num)]
  norm_num

end MergeFaces

end TauCeti.PolygonalComplex
