module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Chebyshev

/-!
# Projective Welch Coherence Bounds and Relative Orthogonal Projection Bounds

In a finite-dimensional real inner product space `E` of dimension `d = Module.finrank ℝ E`, any
finite family `u : ι → E` of unit vectors satisfies the coordinate-free Gram trace–Frobenius
inequality
`(|ι| : ℝ) ^ 2 ≤ d * ∑ i, ∑ j, ⟪u i, u j⟫_ℝ ^ 2`.
When off-diagonal inner products satisfy `|⟪u i, u j⟫_ℝ| ≤ c` with `0 ≤ c` and `d * c ^ 2 < 1`,
this yields the projective Welch (or Rankin coherence) cardinality bound
`(|ι| : ℝ) ≤ d * (1 - c ^ 2) / (1 - d * c ^ 2)`.

Given a unit anchor vector `u : E`, normalizing the orthogonal projection onto the hyperplane
`(ℝ ∙ u)ᗮ` (`orthUnitProjVec`, `orthUnitProj`) maps unit vectors `v` with `|⟪v, u⟫_ℝ| ≤ c₀ < 1`
to unit vectors in `(ℝ ∙ u)ᗮ` whose pairwise inner products are bounded in absolute value by
`c' = (c + c₀ ^ 2) / (1 - c₀ ^ 2)`. Applying the Welch bound inside `(ℝ ∙ u)ᗮ` yields the relative
coherence bound on spherical caps / bands around `u`.

We conclude with sharpness and threshold witnesses: equality at `c = 0` on
`stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))`, equality at `c = 1 / 2` in `ℝ²` via the
`3`-vector equilateral frame `planarEquilateralFrame`, exact Gram equality at the Welch threshold
`d * c ^ 2 = 1` (`c = 1 / √2` in `ℝ²`) via the `4`-vector mutually unbiased frame
`planarThresholdFrame` alongside unboundedness of the Welch fraction as `d * c ^ 2 ↗ 1` and of
unit-vector family cardinalities at `c = 1`, and equality in the relative coherence bound in `ℝ³`
at `c = c₀ = 1 / 3` via the regular-tetrahedron cap configuration `tetrahedralCapFrame`.

## Main declarations

* `InnerProductGeometry.card_sq_le_finrank_mul_sum_inner_sq`,
  `InnerProductGeometry.card_mul_one_sub_finrank_mul_sq_le`,
  `InnerProductGeometry.card_le_of_abs_inner_le`,
  `InnerProductGeometry.card_le_floor_of_abs_inner_le`: Gram fourth-moment / Frobenius lower bound
  and division-free, real, and integer-floor projective Welch bounds.
* `InnerProductGeometry.orthUnitProjVec`, `InnerProductGeometry.orthUnitProj`,
  `InnerProductGeometry.inner_orthUnitProjVec_anchor`,
  `InnerProductGeometry.orthUnitProjVec_mem_orthogonal`,
  `InnerProductGeometry.norm_orthUnitProj`, `InnerProductGeometry.inner_orthUnitProj`,
  `InnerProductGeometry.abs_inner_orthUnitProj_le`: normalized projection onto `(ℝ ∙ u)ᗮ` and exact
  norm, inner-product, and coherence-transfer formulas.
* `InnerProductGeometry.card_le_of_abs_inner_le_of_unit_anchor`,
  `InnerProductGeometry.card_le_floor_of_abs_inner_le_of_unit_anchor`: relative Welch coherence
  bounds relative to a unit anchor vector.
* `InnerProductGeometry.welchBound_eq_stdOrthonormalBasis`,
  `InnerProductGeometry.planarEquilateralFrame`,
  `InnerProductGeometry.welchBound_eq_planarEquilateralFrame`,
  `InnerProductGeometry.planarThresholdFrame`,
  `InnerProductGeometry.gramBound_eq_planarThresholdFrame`,
  `InnerProductGeometry.exists_welchBound_gt`,
  `InnerProductGeometry.not_exists_card_bound_at_coherence_one`,
  `InnerProductGeometry.tetrahedralAnchor`, `InnerProductGeometry.tetrahedralCapFrame`,
  `InnerProductGeometry.relativeWelchBound_eq_tetrahedralCapFrame`: sharpness and threshold
  benchmark witnesses.
-/

@[expose] public section

open scoped InnerProductSpace

namespace InnerProductGeometry

/-! ### 1. Projective Welch and Rankin Coherence Bounds -/

section WelchBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι]

/-- **First-order projective Welch / Gram trace–Frobenius inequality**: for any finite family
`u : ι → E` of unit vectors in a finite-dimensional real inner product space `E`,
`(|ι| : ℝ) ^ 2 ≤ Module.finrank ℝ E * ∑ i, ∑ j, ⟪u i, u j⟫_ℝ ^ 2`. -/
theorem card_sq_le_finrank_mul_sum_inner_sq (u : ι → E) (hu : ∀ i, ‖u i‖ = 1) :
    (Fintype.card ι : ℝ) ^ 2 ≤
      (Module.finrank ℝ E : ℝ) * ∑ i : ι, ∑ j : ι, ⟪u i, u j⟫_ℝ ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  let S : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun α β ↦ ∑ i : ι, ⟪u i, b α⟫_ℝ * ⟪u i, b β⟫_ℝ
  have htrace : ∑ α : Fin (Module.finrank ℝ E), S α α = (Fintype.card ι : ℝ) := by
    dsimp only [S]
    rw [Finset.sum_comm]
    have hunit : ∀ i : ι, ∑ α : Fin (Module.finrank ℝ E), ⟪u i, b α⟫_ℝ * ⟪u i, b α⟫_ℝ = 1 := by
      intro i
      have hcomm : ∑ α : Fin (Module.finrank ℝ E), ⟪u i, b α⟫_ℝ * ⟪u i, b α⟫_ℝ =
          ∑ α : Fin (Module.finrank ℝ E), ⟪u i, b α⟫_ℝ * ⟪b α, u i⟫_ℝ :=
        Finset.sum_congr rfl fun α _ ↦ by rw [real_inner_comm (b α) (u i)]
      rw [hcomm, b.sum_inner_mul_inner, real_inner_self_eq_norm_sq, hu i, one_pow]
    simp [hunit]
  have hfrob : ∑ α : Fin (Module.finrank ℝ E), ∑ β : Fin (Module.finrank ℝ E), S α β ^ 2 =
      ∑ i : ι, ∑ j : ι, ⟪u i, u j⟫_ℝ ^ 2 := by
    have hij : ∀ i j : ι, ⟪u i, u j⟫_ℝ ^ 2 =
        ∑ α : Fin (Module.finrank ℝ E), ∑ β : Fin (Module.finrank ℝ E),
          (⟪u i, b α⟫_ℝ * ⟪u i, b β⟫_ℝ) * (⟪u j, b α⟫_ℝ * ⟪u j, b β⟫_ℝ) := by
      intro i j
      rw [← b.sum_inner_mul_inner (u i) (u j), sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      rw [real_inner_comm (b α) (u j), real_inner_comm (b β) (u j)]
      ring
    calc
      ∑ α, ∑ β, S α β ^ 2
        = ∑ α, ∑ β, ∑ i, ∑ j,
            (⟪u i, b α⟫_ℝ * ⟪u i, b β⟫_ℝ) * (⟪u j, b α⟫_ℝ * ⟪u j, b β⟫_ℝ) := by
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
          dsimp only [S]
          rw [sq, Finset.sum_mul_sum]
      _ = ∑ α, ∑ i, ∑ β, ∑ j,
            (⟪u i, b α⟫_ℝ * ⟪u i, b β⟫_ℝ) * (⟪u j, b α⟫_ℝ * ⟪u j, b β⟫_ℝ) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ α, ∑ j, ∑ β,
            (⟪u i, b α⟫_ℝ * ⟪u i, b β⟫_ℝ) * (⟪u j, b α⟫_ℝ * ⟪u j, b β⟫_ℝ) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ α, ∑ β,
            (⟪u i, b α⟫_ℝ * ⟪u i, b β⟫_ℝ) * (⟪u j, b α⟫_ℝ * ⟪u j, b β⟫_ℝ) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : ι, ∑ j : ι, ⟪u i, u j⟫_ℝ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (hij i j).symm
  have hdiag : ∑ α : Fin (Module.finrank ℝ E), S α α ^ 2 ≤
      ∑ α : Fin (Module.finrank ℝ E), ∑ β : Fin (Module.finrank ℝ E), S α β ^ 2 := by
    refine Finset.sum_le_sum fun α _ ↦ ?_
    exact Finset.single_le_sum (fun β _ ↦ sq_nonneg (S α β)) (Finset.mem_univ α)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun _ ↦ (1 : ℝ)) (fun α ↦ S α α)
  calc
    (Fintype.card ι : ℝ) ^ 2 = (∑ α : Fin (Module.finrank ℝ E), 1 * S α α) ^ 2 := by
      simp [htrace]
    _ ≤ (∑ _ : Fin (Module.finrank ℝ E), (1 : ℝ) ^ 2) *
          ∑ α : Fin (Module.finrank ℝ E), S α α ^ 2 := hcs
    _ = (Module.finrank ℝ E : ℝ) * ∑ α : Fin (Module.finrank ℝ E), S α α ^ 2 := by simp
    _ ≤ (Module.finrank ℝ E : ℝ) *
          ∑ α : Fin (Module.finrank ℝ E), ∑ β : Fin (Module.finrank ℝ E), S α β ^ 2 :=
      mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg _)
    _ = (Module.finrank ℝ E : ℝ) * ∑ i : ι, ∑ j : ι, ⟪u i, u j⟫_ℝ ^ 2 := by rw [hfrob]

/-- **Division-free projective Welch / Rankin coherence bound**: for a nonempty finite family
`u : ι → E` of unit vectors whose off-diagonal inner products satisfy `|⟪u i, u j⟫_ℝ| ≤ c` with
`0 ≤ c`, one has `(|ι| : ℝ) * (1 - finrank * c ^ 2) ≤ finrank * (1 - c ^ 2)`. -/
theorem card_mul_one_sub_finrank_mul_sq_le [Nonempty ι] (u : ι → E) (hu : ∀ i, ‖u i‖ = 1)
    {c : ℝ} (hc : 0 ≤ c) (hpair : ∀ i j, i ≠ j → |⟪u i, u j⟫_ℝ| ≤ c) :
    (Fintype.card ι : ℝ) * (1 - (Module.finrank ℝ E : ℝ) * c ^ 2) ≤
      (Module.finrank ℝ E : ℝ) * (1 - c ^ 2) := by
  classical
  have hpos_nat : 0 < Fintype.card ι := Fintype.card_pos
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hpos_nat
  have hrow : ∀ i : ι, ∑ j : ι, ⟪u i, u j⟫_ℝ ^ 2 ≤
      1 + ((Fintype.card ι : ℝ) - 1) * c ^ 2 := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : ⟪u i, u i⟫_ℝ ^ 2 = 1 := by
      rw [real_inner_self_eq_norm_sq, hu i, one_pow, one_pow]
    have hoff : ∑ j ∈ Finset.univ.erase i, ⟪u i, u j⟫_ℝ ^ 2 ≤
        ((Fintype.card ι : ℝ) - 1) * c ^ 2 := by
      calc
        ∑ j ∈ Finset.univ.erase i, ⟪u i, u j⟫_ℝ ^ 2
          ≤ ∑ _ ∈ Finset.univ.erase i, c ^ 2 := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
            exact sq_le_sq.mpr (by rw [abs_of_nonneg hc]; exact hpair i j hne)
        _ = ((Finset.univ.erase i).card : ℝ) * c ^ 2 := by simp
        _ = ((Fintype.card ι : ℝ) - 1) * c ^ 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
              Nat.cast_sub hpos_nat, Nat.cast_one]
    linarith
  have hsum : ∑ i : ι, ∑ j : ι, ⟪u i, u j⟫_ℝ ^ 2 ≤
      (Fintype.card ι : ℝ) * (1 + ((Fintype.card ι : ℝ) - 1) * c ^ 2) := by
    calc
      ∑ i : ι, ∑ j : ι, ⟪u i, u j⟫_ℝ ^ 2
        ≤ ∑ _ : ι, (1 + ((Fintype.card ι : ℝ) - 1) * c ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (Fintype.card ι : ℝ) * (1 + ((Fintype.card ι : ℝ) - 1) * c ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hgram := card_sq_le_finrank_mul_sum_inner_sq u hu
  have hmul : (Fintype.card ι : ℝ) ^ 2 ≤
      (Module.finrank ℝ E : ℝ) *
        ((Fintype.card ι : ℝ) * (1 + ((Fintype.card ι : ℝ) - 1) * c ^ 2)) :=
    hgram.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  have hcancel : (Fintype.card ι : ℝ) ≤
      (Module.finrank ℝ E : ℝ) * (1 + ((Fintype.card ι : ℝ) - 1) * c ^ 2) := by
    nlinarith
  linarith

/-- **Projective Welch / Rankin coherence bound**: if `u : ι → E` is a finite family of unit
vectors with pairwise off-diagonal inner products bounded in absolute value by `c ≥ 0` and
`Module.finrank ℝ E * c ^ 2 < 1`, then
`(|ι| : ℝ) ≤ finrank * (1 - c ^ 2) / (1 - finrank * c ^ 2)`. -/
theorem card_le_of_abs_inner_le (u : ι → E) (hu : ∀ i, ‖u i‖ = 1) {c : ℝ} (hc : 0 ≤ c)
    (hpair : ∀ i j, i ≠ j → |⟪u i, u j⟫_ℝ| ≤ c)
    (hdc : (Module.finrank ℝ E : ℝ) * c ^ 2 < 1) :
    (Fintype.card ι : ℝ) ≤
      (Module.finrank ℝ E : ℝ) * (1 - c ^ 2) / (1 - (Module.finrank ℝ E : ℝ) * c ^ 2) := by
  have hden : 0 < 1 - (Module.finrank ℝ E : ℝ) * c ^ 2 := sub_pos.mpr hdc
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · rw [Fintype.card_eq_zero, Nat.cast_zero]
    rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hd0 | hdpos
    · simp [hd0]
    · have hd1 : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdpos
      have hc1 : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hc1)) hden.le
  · rw [le_div_iff₀ hden]
    exact card_mul_one_sub_finrank_mul_sq_le u hu hc hpair

/-- Integer-floor form of the projective Welch / Rankin coherence bound `card_le_of_abs_inner_le`.
-/
theorem card_le_floor_of_abs_inner_le (u : ι → E) (hu : ∀ i, ‖u i‖ = 1) {c : ℝ} (hc : 0 ≤ c)
    (hpair : ∀ i j, i ≠ j → |⟪u i, u j⟫_ℝ| ≤ c)
    (hdc : (Module.finrank ℝ E : ℝ) * c ^ 2 < 1) :
    (Fintype.card ι : ℤ) ≤
      ⌊(Module.finrank ℝ E : ℝ) * (1 - c ^ 2) / (1 - (Module.finrank ℝ E : ℝ) * c ^ 2)⌋ :=
  Int.le_floor.mpr (by exact_mod_cast card_le_of_abs_inner_le u hu hc hpair hdc)

end WelchBound

/-! ### 2. Normalized Orthogonal Projection and Relative Coherence Bounds -/

section OrthUnitProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Ambient vector `(Real.sqrt (1 - ⟪v, u⟫_ℝ ^ 2))⁻¹ • (v - ⟪v, u⟫_ℝ • u)` representing the
normalized orthogonal projection of `v` onto `(ℝ ∙ u)ᗮ` (yielding a unit vector when `‖u‖ = 1`,
`‖v‖ = 1`, and `|⟪v, u⟫_ℝ| < 1`). -/
noncomputable def orthUnitProjVec (u v : E) : E :=
  (Real.sqrt (1 - ⟪v, u⟫_ℝ ^ 2))⁻¹ • (v - ⟪v, u⟫_ℝ • u)

/-- Definitional formula for `InnerProductGeometry.orthUnitProjVec`. -/
theorem orthUnitProjVec_def (u v : E) :
    orthUnitProjVec u v = (Real.sqrt (1 - ⟪v, u⟫_ℝ ^ 2))⁻¹ • (v - ⟪v, u⟫_ℝ • u) := rfl

@[simp, grind =]
theorem orthUnitProjVec_zero_right (u : E) : orthUnitProjVec u 0 = 0 := by
  simp [orthUnitProjVec_def]

/-- For a unit anchor `u`, `orthUnitProjVec u v` is orthogonal to `u`. -/
theorem inner_orthUnitProjVec_anchor {u : E} (hu : ‖u‖ = 1) (v : E) :
    ⟪orthUnitProjVec u v, u⟫_ℝ = 0 := by
  rw [orthUnitProjVec_def, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_self, mul_zero]

/-- For a unit anchor `u`, `orthUnitProjVec u v` lies in the orthogonal hyperplane `(ℝ ∙ u)ᗮ`. -/
theorem orthUnitProjVec_mem_orthogonal {u : E} (hu : ‖u‖ = 1) (v : E) :
    orthUnitProjVec u v ∈ (ℝ ∙ u)ᗮ :=
  Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (inner_orthUnitProjVec_anchor hu v)

/-- Normalized orthogonal projection of `v : E` into the orthogonal complement `(ℝ ∙ u)ᗮ` of a
unit vector `u`. -/
noncomputable def orthUnitProj {u : E} (hu : ‖u‖ = 1) (v : E) : (ℝ ∙ u)ᗮ :=
  ⟨orthUnitProjVec u v, orthUnitProjVec_mem_orthogonal hu v⟩

/-- Definitional subtype formula for `InnerProductGeometry.orthUnitProj`. -/
theorem orthUnitProj_def {u : E} (hu : ‖u‖ = 1) (v : E) :
    orthUnitProj hu v = ⟨orthUnitProjVec u v, orthUnitProjVec_mem_orthogonal hu v⟩ := rfl

@[simp, grind =]
theorem coe_orthUnitProj {u : E} (hu : ‖u‖ = 1) (v : E) :
    (orthUnitProj hu v : E) = orthUnitProjVec u v := rfl

@[simp, grind =]
theorem orthUnitProj_zero {u : E} (hu : ‖u‖ = 1) : orthUnitProj hu 0 = 0 := by
  ext
  simp

/-- When `u` and `v` are unit vectors with `|⟪v, u⟫_ℝ| < 1`, `orthUnitProj hu v` has unit norm in
`(ℝ ∙ u)ᗮ`. -/
theorem norm_orthUnitProj {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hvu : |⟪v, u⟫_ℝ| < 1) :
    ‖orthUnitProj hu v‖ = 1 := by
  rw [← Submodule.norm_coe, coe_orthUnitProj, orthUnitProjVec_def, norm_smul, Real.norm_eq_abs]
  have hsq_lt : ⟪v, u⟫_ℝ ^ 2 < 1 := by
    have habs := sq_abs ⟪v, u⟫_ℝ
    nlinarith [abs_nonneg ⟪v, u⟫_ℝ]
  have hpos : 0 < 1 - ⟪v, u⟫_ℝ ^ 2 := sub_pos.mpr hsq_lt
  have hsqrt_pos : 0 < Real.sqrt (1 - ⟪v, u⟫_ℝ ^ 2) := Real.sqrt_pos.mpr hpos
  have hsub_sq : ‖v - ⟪v, u⟫_ℝ • u‖ ^ 2 = 1 - ⟪v, u⟫_ℝ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      hv, hu]
    ring
  have hsub_norm : ‖v - ⟪v, u⟫_ℝ • u‖ = Real.sqrt (1 - ⟪v, u⟫_ℝ ^ 2) := by
    rw [← hsub_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [hsub_norm, abs_of_pos (inv_pos.mpr hsqrt_pos), inv_mul_cancel₀ hsqrt_pos.ne']

/-- Exact inner-product formula for two normalized orthogonal projections onto `(ℝ ∙ u)ᗮ`. -/
theorem inner_orthUnitProj {u : E} (hu : ‖u‖ = 1) (v₁ v₂ : E) :
    ⟪orthUnitProj hu v₁, orthUnitProj hu v₂⟫_ℝ =
      (⟪v₁, v₂⟫_ℝ - ⟪v₁, u⟫_ℝ * ⟪v₂, u⟫_ℝ) /
        (Real.sqrt (1 - ⟪v₁, u⟫_ℝ ^ 2) * Real.sqrt (1 - ⟪v₂, u⟫_ℝ ^ 2)) := by
  rw [Submodule.coe_inner, coe_orthUnitProj, coe_orthUnitProj, orthUnitProjVec_def,
    orthUnitProjVec_def, real_inner_smul_left, real_inner_smul_right]
  have hsub : ⟪v₁ - ⟪v₁, u⟫_ℝ • u, v₂ - ⟪v₂, u⟫_ℝ • u⟫_ℝ =
      ⟪v₁, v₂⟫_ℝ - ⟪v₁, u⟫_ℝ * ⟪v₂, u⟫_ℝ := by
    have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, huu,
      real_inner_comm u v₂]
    ring
  rw [hsub, div_eq_mul_inv, mul_inv]
  ring

/-- Coherence transfer under `orthUnitProj`: if `|⟪v₁, v₂⟫_ℝ| ≤ c` with `0 ≤ c` and
`|⟪v₁, u⟫_ℝ| ≤ c₀`, `|⟪v₂, u⟫_ℝ| ≤ c₀` with `0 ≤ c₀ < 1`, then
`|⟪orthUnitProj hu v₁, orthUnitProj hu v₂⟫_ℝ| ≤ (c + c₀ ^ 2) / (1 - c₀ ^ 2)`. -/
theorem abs_inner_orthUnitProj_le {u v₁ v₂ : E} {c c₀ : ℝ} (hu : ‖u‖ = 1)
    (hc : 0 ≤ c) (hc₀ : 0 ≤ c₀) (hc₀1 : c₀ < 1)
    (h12 : |⟪v₁, v₂⟫_ℝ| ≤ c) (h1u : |⟪v₁, u⟫_ℝ| ≤ c₀) (h2u : |⟪v₂, u⟫_ℝ| ≤ c₀) :
    |⟪orthUnitProj hu v₁, orthUnitProj hu v₂⟫_ℝ| ≤ (c + c₀ ^ 2) / (1 - c₀ ^ 2) := by
  rw [inner_orthUnitProj hu v₁ v₂, abs_div]
  have hnum : |⟪v₁, v₂⟫_ℝ - ⟪v₁, u⟫_ℝ * ⟪v₂, u⟫_ℝ| ≤ c + c₀ ^ 2 := by
    calc
      |⟪v₁, v₂⟫_ℝ - ⟪v₁, u⟫_ℝ * ⟪v₂, u⟫_ℝ|
        ≤ |⟪v₁, v₂⟫_ℝ| + |⟪v₁, u⟫_ℝ * ⟪v₂, u⟫_ℝ| := abs_sub _ _
      _ = |⟪v₁, v₂⟫_ℝ| + |⟪v₁, u⟫_ℝ| * |⟪v₂, u⟫_ℝ| := by rw [abs_mul]
      _ ≤ c + c₀ * c₀ := add_le_add h12 (mul_le_mul h1u h2u (abs_nonneg _) hc₀)
      _ = c + c₀ ^ 2 := by ring
  have hc₀_sq_lt : c₀ ^ 2 < 1 := by nlinarith
  have hden_pos : 0 < 1 - c₀ ^ 2 := sub_pos.mpr hc₀_sq_lt
  have h1_le : 1 - c₀ ^ 2 ≤ 1 - ⟪v₁, u⟫_ℝ ^ 2 :=
    sub_le_sub_left (sq_le_sq.mpr (by rwa [abs_of_nonneg hc₀])) 1
  have h2_le : 1 - c₀ ^ 2 ≤ 1 - ⟪v₂, u⟫_ℝ ^ 2 :=
    sub_le_sub_left (sq_le_sq.mpr (by rwa [abs_of_nonneg hc₀])) 1
  have hprod_nonneg :
      0 ≤ Real.sqrt (1 - ⟪v₁, u⟫_ℝ ^ 2) * Real.sqrt (1 - ⟪v₂, u⟫_ℝ ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hden_le : 1 - c₀ ^ 2 ≤
      |Real.sqrt (1 - ⟪v₁, u⟫_ℝ ^ 2) * Real.sqrt (1 - ⟪v₂, u⟫_ℝ ^ 2)| := by
    rw [abs_of_nonneg hprod_nonneg, ← Real.mul_self_sqrt hden_pos.le]
    exact mul_le_mul (Real.sqrt_le_sqrt h1_le) (Real.sqrt_le_sqrt h2_le)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact div_le_div₀ (add_nonneg hc (sq_nonneg c₀)) hnum hden_pos hden_le

end OrthUnitProj

section RelativeCoherence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι]

/-- **Relative projective Welch coherence bound**: in a finite-dimensional real inner product space
`E` with `2 ≤ Module.finrank ℝ E` and unit anchor `u : E`, any finite family `v : ι → E` of unit
vectors satisfying `|⟪v i, v j⟫_ℝ| ≤ c` (`i ≠ j`) and `|⟪v i, u⟫_ℝ| ≤ c₀ < 1` obeys the `(d - 1)`
hyperplane Welch bound with transferred coherence `c' = (c + c₀ ^ 2) / (1 - c₀ ^ 2)` whenever
`(d - 1) * c' ^ 2 < 1`. -/
theorem card_le_of_abs_inner_le_of_unit_anchor (hd : 2 ≤ Module.finrank ℝ E)
    {u : E} (hu : ‖u‖ = 1) (v : ι → E) (hv : ∀ i, ‖v i‖ = 1)
    {c c₀ : ℝ} (hc : 0 ≤ c) (hc₀ : 0 ≤ c₀) (hc₀1 : c₀ < 1)
    (hpair : ∀ i j, i ≠ j → |⟪v i, v j⟫_ℝ| ≤ c)
    (hanchor : ∀ i, |⟪v i, u⟫_ℝ| ≤ c₀)
    (hdc' : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * ((c + c₀ ^ 2) / (1 - c₀ ^ 2)) ^ 2 < 1) :
    (Fintype.card ι : ℝ) ≤
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (1 - ((c + c₀ ^ 2) / (1 - c₀ ^ 2)) ^ 2) /
        (1 - ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * ((c + c₀ ^ 2) / (1 - c₀ ^ 2)) ^ 2) := by
  set c' : ℝ := (c + c₀ ^ 2) / (1 - c₀ ^ 2)
  have hden : 0 < 1 - ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * c' ^ 2 := sub_pos.mpr hdc'
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · rw [Fintype.card_eq_zero, Nat.cast_zero]
    have hd1 : (1 : ℝ) ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_sub_one_of_lt hd
    have hc'1 : c' ^ 2 ≤ 1 := by nlinarith [sq_nonneg c']
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hc'1)) hden.le
  · have hdim : Module.finrank ℝ (ℝ ∙ u)ᗮ = Module.finrank ℝ E - 1 := by
      have hadd := (ℝ ∙ u).finrank_add_finrank_orthogonal
      have hspan : Module.finrank ℝ (ℝ ∙ u) = 1 :=
        finrank_span_singleton (by intro h0; simp [h0] at hu)
      omega
    have hc'_nonneg : 0 ≤ c' :=
      div_nonneg (add_nonneg hc (sq_nonneg c₀)) (sub_nonneg.mpr (by nlinarith))
    let w : ι → (ℝ ∙ u)ᗮ := fun i ↦ orthUnitProj hu (v i)
    have hw_norm : ∀ i, ‖w i‖ = 1 := fun i ↦
      norm_orthUnitProj hu (hv i) ((hanchor i).trans_lt hc₀1)
    have hw_pair : ∀ i j, i ≠ j → |⟪w i, w j⟫_ℝ| ≤ c' := fun i j hij ↦
      abs_inner_orthUnitProj_le hu hc hc₀ hc₀1 (hpair i j hij) (hanchor i) (hanchor j)
    have hwelch := card_mul_one_sub_finrank_mul_sq_le w hw_norm hc'_nonneg hw_pair
    rw [hdim] at hwelch
    exact (le_div_iff₀ hden).mpr hwelch

/-- Integer-floor form of the relative projective Welch coherence bound
`card_le_of_abs_inner_le_of_unit_anchor`. -/
theorem card_le_floor_of_abs_inner_le_of_unit_anchor (hd : 2 ≤ Module.finrank ℝ E)
    {u : E} (hu : ‖u‖ = 1) (v : ι → E) (hv : ∀ i, ‖v i‖ = 1)
    {c c₀ : ℝ} (hc : 0 ≤ c) (hc₀ : 0 ≤ c₀) (hc₀1 : c₀ < 1)
    (hpair : ∀ i j, i ≠ j → |⟪v i, v j⟫_ℝ| ≤ c)
    (hanchor : ∀ i, |⟪v i, u⟫_ℝ| ≤ c₀)
    (hdc' : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * ((c + c₀ ^ 2) / (1 - c₀ ^ 2)) ^ 2 < 1) :
    (Fintype.card ι : ℤ) ≤
      ⌊((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (1 - ((c + c₀ ^ 2) / (1 - c₀ ^ 2)) ^ 2) /
        (1 - ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * ((c + c₀ ^ 2) / (1 - c₀ ^ 2)) ^ 2)⌋ :=
  Int.le_floor.mpr (by
    exact_mod_cast
      card_le_of_abs_inner_le_of_unit_anchor hd hu v hv hc hc₀ hc₀1 hpair hanchor hdc')

end RelativeCoherence

/-! ### 3. Sharpness and Threshold Benchmark Witnesses -/

section SharpnessWitnesses

private lemma inner_toLp_fin2 (a₀ a₁ b₀ b₁ : ℝ) :
    ⟪(WithLp.toLp 2 ![a₀, a₁] : EuclideanSpace ℝ (Fin 2)), WithLp.toLp 2 ![b₀, b₁]⟫_ℝ =
      a₀ * b₀ + a₁ * b₁ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_toLp_fin2_eq_one {a₀ a₁ : ℝ} (h : a₀ ^ 2 + a₁ ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![a₀, a₁] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![a₀, a₁] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_fin2]
    linarith [sq a₀, sq a₁]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a₀, a₁] : EuclideanSpace ℝ (Fin 2))]

private lemma inner_toLp_fin3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(WithLp.toLp 2 ![a₀, a₁, a₂] : EuclideanSpace ℝ (Fin 3)),
      WithLp.toLp 2 ![b₀, b₁, b₂]⟫_ℝ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm, add_assoc]

private lemma norm_toLp_fin3_eq_one {a₀ a₁ a₂ : ℝ} (h : a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![a₀, a₁, a₂] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![a₀, a₁, a₂] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_fin3]
    linarith [sq a₀, sq a₁, sq a₂]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a₀, a₁, a₂] : EuclideanSpace ℝ (Fin 3))]

/-- **Sharpness at `c = 0`**: the standard orthonormal basis on `EuclideanSpace ℝ (Fin d)` consists
of `d` unit vectors with pairwise off-diagonal inner products bounded by `0` and attains exact
equality `d = d * (1 - 0 ^ 2) / (1 - d * 0 ^ 2)` in `card_le_of_abs_inner_le`. -/
theorem welchBound_eq_stdOrthonormalBasis (d : ℕ) :
    let E := EuclideanSpace ℝ (Fin d)
    let b := stdOrthonormalBasis ℝ E
    (∀ i, ‖b i‖ = 1) ∧
      (∀ i j, i ≠ j → |⟪b i, b j⟫_ℝ| ≤ 0) ∧
      (Module.finrank ℝ E : ℝ) * (0 : ℝ) ^ 2 < 1 ∧
      (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) = (d : ℝ) ∧
      (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) =
        (Module.finrank ℝ E : ℝ) * (1 - (0 : ℝ) ^ 2) /
          (1 - (Module.finrank ℝ E : ℝ) * (0 : ℝ) ^ 2) := by
  intro E b
  refine ⟨fun i ↦ b.orthonormal.1 i, ?_, by norm_num, by simp [E], by simp [E]⟩
  intro i j hij
  rw [b.orthonormal.2 hij, abs_zero]

/-- Planar equilateral (`120°` / Mercedes–Benz) frame of `3` unit vectors `(1, 0)`,
`(-1/2, √3/2)`, `(-1/2, -√3/2)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarEquilateralFrame : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2],
    WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 2]]

/-- Definitional formula for `InnerProductGeometry.planarEquilateralFrame`. -/
theorem planarEquilateralFrame_def :
    planarEquilateralFrame =
      ![WithLp.toLp 2 ![1, 0],
        WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2],
        WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 2]] := rfl

@[simp, grind =]
theorem planarEquilateralFrame_zero :
    planarEquilateralFrame 0 = WithLp.toLp 2 ![1, 0] := rfl

@[simp, grind =]
theorem planarEquilateralFrame_one :
    planarEquilateralFrame 1 = WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2] := rfl

@[simp, grind =]
theorem planarEquilateralFrame_two :
    planarEquilateralFrame 2 = WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 2] := rfl

/-- Each vector of `planarEquilateralFrame` has unit Euclidean norm. -/
theorem norm_planarEquilateralFrame (i : Fin 3) : ‖planarEquilateralFrame i‖ = 1 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i
  · exact norm_toLp_fin2_eq_one (by norm_num)
  · exact norm_toLp_fin2_eq_one (by linear_combination (1 / 4 : ℝ) * hsq3)
  · exact norm_toLp_fin2_eq_one (by linear_combination (1 / 4 : ℝ) * hsq3)

/-- Distinct vectors of `planarEquilateralFrame` have inner product `-1 / 2`. -/
theorem inner_planarEquilateralFrame_of_ne {i j : Fin 3} (hij : i ≠ j) :
    ⟪planarEquilateralFrame i, planarEquilateralFrame j⟫_ℝ = -1 / 2 := by
  have hmul3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, planarEquilateralFrame_zero,
      planarEquilateralFrame_one, planarEquilateralFrame_two, inner_toLp_fin2]
  · exact False.elim (hij rfl)
  · ring
  · ring
  · ring
  · exact False.elim (hij rfl)
  · linear_combination -(1 / 4 : ℝ) * hmul3
  · ring
  · linear_combination -(1 / 4 : ℝ) * hmul3
  · exact False.elim (hij rfl)

/-- Distinct vectors of `planarEquilateralFrame` satisfy `|⟪u i, u j⟫_ℝ| ≤ 1 / 2`. -/
theorem abs_inner_planarEquilateralFrame_le {i j : Fin 3} (hij : i ≠ j) :
    |⟪planarEquilateralFrame i, planarEquilateralFrame j⟫_ℝ| ≤ 1 / 2 := by
  rw [inner_planarEquilateralFrame_of_ne hij]
  norm_num

/-- **Sharpness at `c = 1 / 2` in `ℝ²`**: `planarEquilateralFrame` consists of `3` unit vectors in
`EuclideanSpace ℝ (Fin 2)` with off-diagonal coherence `1 / 2` attaining exact equality
`3 = 2 * (1 - (1 / 2) ^ 2) / (1 - 2 * (1 / 2) ^ 2)` in `card_le_of_abs_inner_le`. -/
theorem welchBound_eq_planarEquilateralFrame :
    (∀ i : Fin 3, ‖planarEquilateralFrame i‖ = 1) ∧
      (∀ i j : Fin 3, i ≠ j → |⟪planarEquilateralFrame i, planarEquilateralFrame j⟫_ℝ| ≤ 1 / 2) ∧
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) * (1 / 2 : ℝ) ^ 2 < 1 ∧
      (Fintype.card (Fin 3) : ℝ) =
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) * (1 - (1 / 2 : ℝ) ^ 2) /
          (1 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) * (1 / 2 : ℝ) ^ 2) := by
  refine ⟨norm_planarEquilateralFrame, fun _ _ hij ↦ abs_inner_planarEquilateralFrame_le hij,
    by simp only [finrank_euclideanSpace_fin]; norm_num,
    by simp only [finrank_euclideanSpace_fin, Fintype.card_fin]; norm_num⟩

/-- Planar `4`-vector mutually unbiased frame `(1, 0), (0, 1), (1/√2, 1/√2), (1/√2, -1/√2)` in
`EuclideanSpace ℝ (Fin 2)` at the Welch threshold `d * c ^ 2 = 1` (`c = 1 / √2`). -/
noncomputable def planarThresholdFrame : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![0, 1],
    WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2],
    WithLp.toLp 2 ![1 / Real.sqrt 2, -1 / Real.sqrt 2]]

/-- Definitional formula for `InnerProductGeometry.planarThresholdFrame`. -/
theorem planarThresholdFrame_def :
    planarThresholdFrame =
      ![WithLp.toLp 2 ![1, 0],
        WithLp.toLp 2 ![0, 1],
        WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2],
        WithLp.toLp 2 ![1 / Real.sqrt 2, -1 / Real.sqrt 2]] := rfl

@[simp, grind =]
theorem planarThresholdFrame_zero :
    planarThresholdFrame 0 = WithLp.toLp 2 ![1, 0] := rfl

@[simp, grind =]
theorem planarThresholdFrame_one :
    planarThresholdFrame 1 = WithLp.toLp 2 ![0, 1] := rfl

@[simp, grind =]
theorem planarThresholdFrame_two :
    planarThresholdFrame 2 = WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2] := rfl

@[simp, grind =]
theorem planarThresholdFrame_three :
    planarThresholdFrame 3 = WithLp.toLp 2 ![1 / Real.sqrt 2, -1 / Real.sqrt 2] := rfl

/-- Each vector of `planarThresholdFrame` has unit Euclidean norm. -/
theorem norm_planarThresholdFrame (i : Fin 4) : ‖planarThresholdFrame i‖ = 1 := by
  have hsq2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  fin_cases i
  · exact norm_toLp_fin2_eq_one (by norm_num)
  · exact norm_toLp_fin2_eq_one (by norm_num)
  · exact norm_toLp_fin2_eq_one (by rw [hsq2]; norm_num)
  · exact norm_toLp_fin2_eq_one (by rw [neg_div, neg_sq, hsq2]; norm_num)

private lemma abs_le_of_eq_or_neg_or_zero {x c : ℝ} (hc : 0 ≤ c) (h : x = c ∨ x = -c ∨ x = 0) :
    |x| ≤ c := by
  rcases h with rfl | rfl | rfl
  · exact (abs_of_nonneg hc).le
  · rw [abs_neg, abs_of_nonneg hc]
  · simpa using hc

/-- Distinct vectors of `planarThresholdFrame` satisfy `|⟪u i, u j⟫_ℝ| ≤ 1 / Real.sqrt 2`. -/
theorem abs_inner_planarThresholdFrame_le {i j : Fin 4} (hij : i ≠ j) :
    |⟪planarThresholdFrame i, planarThresholdFrame j⟫_ℝ| ≤ 1 / Real.sqrt 2 := by
  have hc : 0 ≤ 1 / Real.sqrt 2 := by positivity
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, planarThresholdFrame_zero,
      planarThresholdFrame_one, planarThresholdFrame_two, planarThresholdFrame_three,
      inner_toLp_fin2]
  · exact False.elim (hij rfl)
  · exact abs_le_of_eq_or_neg_or_zero hc (Or.inr (Or.inr (by ring)))
  · exact abs_le_of_eq_or_neg_or_zero hc (Or.inl (by ring))
  · exact abs_le_of_eq_or_neg_or_zero hc (Or.inl (by ring))
  · exact abs_le_of_eq_or_neg_or_zero hc (Or.inr (Or.inr (by ring)))
  · exact False.elim (hij rfl)
  · exact abs_le_of_eq_or_neg_or_zero hc (Or.inl (by ring))
  · exact abs_le_of_eq_or_neg_or_zero hc (Or.inr (Or.inl (by ring)))
  · exact abs_le_of_eq_or_neg_or_zero hc (Or.inl (by ring))
  · exact abs_le_of_eq_or_neg_or_zero hc (Or.inl (by ring))
  · exact False.elim (hij rfl)
  · exact abs_le_of_eq_or_neg_or_zero hc (Or.inr (Or.inr (by ring)))
  · exact abs_le_of_eq_or_neg_or_zero hc (Or.inl (by ring))
  · exact abs_le_of_eq_or_neg_or_zero hc (Or.inr (Or.inl (by ring)))
  · exact abs_le_of_eq_or_neg_or_zero hc (Or.inr (Or.inr (by ring)))
  · exact False.elim (hij rfl)

/-- The `4` unit vectors of `planarThresholdFrame` are pairwise distinct. -/
theorem planarThresholdFrame_injective : Function.Injective planarThresholdFrame := by
  intro i j hij_eq
  by_contra hij
  have habs := abs_inner_planarThresholdFrame_le hij
  rw [hij_eq, real_inner_self_eq_norm_sq, norm_planarThresholdFrame j, one_pow, abs_one] at habs
  have hgt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt : 1 / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).mpr hgt
  linarith

/-- Distinct vectors of `planarThresholdFrame` are not antipodal (hence pairwise non-collinear). -/
theorem planarThresholdFrame_ne_neg {i j : Fin 4} (hij : i ≠ j) :
    planarThresholdFrame i ≠ -planarThresholdFrame j := by
  intro hneg
  have habs := abs_inner_planarThresholdFrame_le hij
  rw [hneg, inner_neg_left, real_inner_self_eq_norm_sq, norm_planarThresholdFrame j, one_pow,
    abs_neg, abs_one] at habs
  have hgt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt : 1 / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).mpr hgt
  linarith

/-- The Gram fourth-moment sum of `planarThresholdFrame` equals `8 = 4 ^ 2 / 2`. -/
theorem sum_inner_sq_planarThresholdFrame :
    ∑ i : Fin 4, ∑ j : Fin 4, ⟪planarThresholdFrame i, planarThresholdFrame j⟫_ℝ ^ 2 = 8 := by
  have hinv2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hinv4 : (Real.sqrt 2)⁻¹ ^ 4 = 1 / 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hinv2]
    norm_num
  simp only [Fin.sum_univ_four, planarThresholdFrame_zero, planarThresholdFrame_one,
    planarThresholdFrame_two, planarThresholdFrame_three, inner_toLp_fin2]
  ring_nf
  rw [hinv2, hinv4]
  norm_num

/-- **Threshold tight-frame witness at `d * c ^ 2 = 1`**: in `EuclideanSpace ℝ (Fin 2)` at
`c = 1 / Real.sqrt 2`, `planarThresholdFrame` gives `4` pairwise non-collinear unit vectors with
off-diagonal coherence `|⟪u i, u j⟫_ℝ| ≤ c` at the Welch singularity `finrank * c ^ 2 = 1`
(where `1 - finrank * c ^ 2 = 0` so `card_mul_one_sub_finrank_mul_sq_le` degenerates to `0 ≤ 1`),
while attaining exact equality `4 ^ 2 = 2 * 8` in `card_sq_le_finrank_mul_sum_inner_sq`. -/
theorem gramBound_eq_planarThresholdFrame :
    let E := EuclideanSpace ℝ (Fin 2)
    let c := 1 / Real.sqrt 2
    Function.Injective planarThresholdFrame ∧
      (∀ i j : Fin 4, i ≠ j → planarThresholdFrame i ≠ -planarThresholdFrame j) ∧
      (∀ i : Fin 4, ‖planarThresholdFrame i‖ = 1) ∧
      (∀ i j : Fin 4, i ≠ j → |⟪planarThresholdFrame i, planarThresholdFrame j⟫_ℝ| ≤ c) ∧
      (Module.finrank ℝ E : ℝ) * c ^ 2 = 1 ∧
      (Fintype.card (Fin 4) : ℝ) ^ 2 =
        (Module.finrank ℝ E : ℝ) *
          ∑ i : Fin 4, ∑ j : Fin 4, ⟪planarThresholdFrame i, planarThresholdFrame j⟫_ℝ ^ 2 := by
  intro E c
  have hdc : (Module.finrank ℝ E : ℝ) * c ^ 2 = 1 := by
    simp only [E, finrank_euclideanSpace_fin, Nat.cast_ofNat, c]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨planarThresholdFrame_injective, fun _ _ hij ↦ planarThresholdFrame_ne_neg hij,
    norm_planarThresholdFrame, fun _ _ hij ↦ abs_inner_planarThresholdFrame_le hij, hdc, ?_⟩
  rw [sum_inner_sq_planarThresholdFrame]
  simp only [E, finrank_euclideanSpace_fin, Fintype.card_fin]
  norm_num

/-- **Divergence of the Welch bound at the threshold `d * c ^ 2 = 1`**: for every dimension
`d ≥ 2`, the Welch fraction `d * (1 - c ^ 2) / (1 - d * c ^ 2)` is unbounded above on its valid
domain `0 ≤ c`, `d * c ^ 2 < 1`. -/
theorem exists_welchBound_gt {d : ℕ} (hd : 2 ≤ d) (B : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ (d : ℝ) * c ^ 2 < 1 ∧
      B < (d : ℝ) * (1 - c ^ 2) / (1 - (d : ℝ) * c ^ 2) := by
  set ε : ℝ := min (1 / 2) (1 / (max B 0 + 1))
  have hε_pos : 0 < ε := by positivity
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_inv : ε ≤ 1 / (max B 0 + 1) := min_le_right _ _
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hnonneg : 0 ≤ (1 - ε) / (d : ℝ) := div_nonneg (by linarith) hd_pos.le
  refine ⟨Real.sqrt ((1 - ε) / (d : ℝ)), Real.sqrt_nonneg _, ?_, ?_⟩
  · rw [Real.sq_sqrt hnonneg, mul_div_cancel₀ _ hd_pos.ne']
    linarith
  · rw [Real.sq_sqrt hnonneg, mul_div_cancel₀ _ hd_pos.ne']
    have hnum : (d : ℝ) * (1 - (1 - ε) / (d : ℝ)) = (d : ℝ) - 1 + ε := by
      field_simp [hd_pos.ne']
      ring
    rw [hnum, show 1 - (1 - ε) = ε by ring, lt_div_iff₀ hε_pos]
    have hBε : B * ε ≤ 1 := by
      calc
        B * ε ≤ max B 0 * ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hε_pos.le
        _ ≤ max B 0 * (1 / (max B 0 + 1)) :=
          mul_le_mul_of_nonneg_left hε_le_inv (le_max_right _ _)
        _ ≤ (max B 0 + 1) * (1 / (max B 0 + 1)) := by
          gcongr
          linarith
        _ = 1 := mul_one_div_cancel (by positivity)
    linarith

/-- **No uniform cardinality bound without `d * c ^ 2 < 1`**: in any positive-dimensional space
`EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) at `c = 1` (where `d * c ^ 2 ≥ 1`, and `d * c ^ 2 = 1` when
`d = 1`), repeating a single unit vector yields arbitrarily large families with pairwise coherence
`≤ 1`, showing `hdc : finrank * c ^ 2 < 1` in `card_le_of_abs_inner_le` cannot be relaxed to `≤ 1`
even for an arbitrary finite upper bound. -/
theorem not_exists_card_bound_at_coherence_one {d : ℕ} (hd : 1 ≤ d) :
    ¬ ∃ B : ℝ, ∀ (N : ℕ) (u : Fin N → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖u i‖ = 1) → (∀ i j, i ≠ j → |⟪u i, u j⟫_ℝ| ≤ (1 : ℝ)) → (N : ℝ) ≤ B := by
  rintro ⟨B, hB⟩
  let e : EuclideanSpace ℝ (Fin d) :=
    EuclideanSpace.single ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨N, hN⟩ := exists_nat_gt B
  have hle := hB N (fun _ ↦ e) (fun _ ↦ he) (fun _ _ _ ↦ by
    rw [real_inner_self_eq_norm_sq, he, one_pow, abs_one])
  linarith

/-- North-pole unit anchor `(0, 0, 1)` in `EuclideanSpace ℝ (Fin 3)` for the tetrahedral relative
coherence sharpness witness. -/
noncomputable def tetrahedralAnchor : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, 1]

/-- Definitional formula for `InnerProductGeometry.tetrahedralAnchor`. -/
theorem tetrahedralAnchor_def : tetrahedralAnchor = WithLp.toLp 2 ![0, 0, 1] := rfl

/-- Three unit vectors `(2√2/3, 0, -1/3)`, `(-√2/3, √6/3, -1/3)`, `(-√2/3, -√6/3, -1/3)` in
`EuclideanSpace ℝ (Fin 3)` forming the southern latitude ring of a regular tetrahedron around
`tetrahedralAnchor`. -/
noncomputable def tetrahedralCapFrame : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![2 * Real.sqrt 2 / 3, 0, -1 / 3],
    WithLp.toLp 2 ![-Real.sqrt 2 / 3, Real.sqrt 6 / 3, -1 / 3],
    WithLp.toLp 2 ![-Real.sqrt 2 / 3, -Real.sqrt 6 / 3, -1 / 3]]

/-- Definitional formula for `InnerProductGeometry.tetrahedralCapFrame`. -/
theorem tetrahedralCapFrame_def :
    tetrahedralCapFrame =
      ![WithLp.toLp 2 ![2 * Real.sqrt 2 / 3, 0, -1 / 3],
        WithLp.toLp 2 ![-Real.sqrt 2 / 3, Real.sqrt 6 / 3, -1 / 3],
        WithLp.toLp 2 ![-Real.sqrt 2 / 3, -Real.sqrt 6 / 3, -1 / 3]] := rfl

@[simp, grind =]
theorem tetrahedralCapFrame_zero :
    tetrahedralCapFrame 0 = WithLp.toLp 2 ![2 * Real.sqrt 2 / 3, 0, -1 / 3] := rfl

@[simp, grind =]
theorem tetrahedralCapFrame_one :
    tetrahedralCapFrame 1 =
      WithLp.toLp 2 ![-Real.sqrt 2 / 3, Real.sqrt 6 / 3, -1 / 3] := rfl

@[simp, grind =]
theorem tetrahedralCapFrame_two :
    tetrahedralCapFrame 2 =
      WithLp.toLp 2 ![-Real.sqrt 2 / 3, -Real.sqrt 6 / 3, -1 / 3] := rfl

/-- **Sharpness and non-vacuity of the relative coherence bound in `ℝ³`**: at `c = 1 / 3` and
`c₀ = 1 / 3` around `tetrahedralAnchor`, `tetrahedralCapFrame` satisfies every hypothesis of
`card_le_of_abs_inner_le_of_unit_anchor` and attains exact equality `3 = 3`. -/
theorem relativeWelchBound_eq_tetrahedralCapFrame :
    let E := EuclideanSpace ℝ (Fin 3)
    let c : ℝ := 1 / 3
    let c₀ : ℝ := 1 / 3
    2 ≤ Module.finrank ℝ E ∧
      ‖tetrahedralAnchor‖ = 1 ∧
      (∀ i : Fin 3, ‖tetrahedralCapFrame i‖ = 1) ∧
      (∀ i j : Fin 3, i ≠ j → |⟪tetrahedralCapFrame i, tetrahedralCapFrame j⟫_ℝ| ≤ c) ∧
      (∀ i : Fin 3, |⟪tetrahedralCapFrame i, tetrahedralAnchor⟫_ℝ| ≤ c₀) ∧
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * ((c + c₀ ^ 2) / (1 - c₀ ^ 2)) ^ 2 < 1 ∧
      (Fintype.card (Fin 3) : ℝ) =
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (1 - ((c + c₀ ^ 2) / (1 - c₀ ^ 2)) ^ 2) /
          (1 - ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * ((c + c₀ ^ 2) / (1 - c₀ ^ 2)) ^ 2) := by
  intro E c c₀
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hmul2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hmul6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  refine ⟨by simp [E], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tetrahedralAnchor_def]
    exact norm_toLp_fin3_eq_one (by norm_num)
  · intro i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, tetrahedralCapFrame_zero,
        tetrahedralCapFrame_one, tetrahedralCapFrame_two]
    · exact norm_toLp_fin3_eq_one (by linear_combination (4 / 9 : ℝ) * hsq2)
    · exact norm_toLp_fin3_eq_one
        (by linear_combination (1 / 9 : ℝ) * hsq2 + (1 / 9 : ℝ) * hsq6)
    · exact norm_toLp_fin3_eq_one
        (by linear_combination (1 / 9 : ℝ) * hsq2 + (1 / 9 : ℝ) * hsq6)
  · intro i j hij
    have hij_val : ⟪tetrahedralCapFrame i, tetrahedralCapFrame j⟫_ℝ = -1 / 3 := by
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, tetrahedralCapFrame_zero,
          tetrahedralCapFrame_one, tetrahedralCapFrame_two, inner_toLp_fin3]
      · exact False.elim (hij rfl)
      · linear_combination -(2 / 9 : ℝ) * hmul2
      · linear_combination -(2 / 9 : ℝ) * hmul2
      · linear_combination -(2 / 9 : ℝ) * hmul2
      · exact False.elim (hij rfl)
      · linear_combination (1 / 9 : ℝ) * hmul2 - (1 / 9 : ℝ) * hmul6
      · linear_combination -(2 / 9 : ℝ) * hmul2
      · linear_combination (1 / 9 : ℝ) * hmul2 - (1 / 9 : ℝ) * hmul6
      · exact False.elim (hij rfl)
    rw [hij_val]
    norm_num [c]
  · intro i
    have hi_val : ⟪tetrahedralCapFrame i, tetrahedralAnchor⟫_ℝ = -1 / 3 := by
      fin_cases i <;>
        simp [tetrahedralAnchor_def, inner_toLp_fin3]
    rw [hi_val]
    norm_num [c₀]
  · simp only [E, c, c₀, finrank_euclideanSpace_fin]
    norm_num
  · simp only [E, c, c₀, finrank_euclideanSpace_fin, Fintype.card_fin]
    norm_num

end SharpnessWitnesses

end InnerProductGeometry
