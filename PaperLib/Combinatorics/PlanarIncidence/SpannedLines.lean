module

public import PaperLib.Combinatorics.BlockDesign.AffineLines
public import PaperLib.Combinatorics.PlanarIncidence.SzemerediTrotter
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Spanned Lines, Incident-Line Numbers, and Ordinary Points in Affine Spaces

This module develops the affine-geometric and combinatorial theory of lines spanned by a finite
point set $\mathcal{X}$ in an affine space $E$ modeled on a left vector space $V$ over a division
ring $K$. Building on affine lines (`AffineSubspace.IsAffineLine`), it defines spanned lines
(`AffineSubspace.spannedLines`), point-incident spanned lines and their multiplicities
(`AffineSubspace.incidentSpannedLines`, `AffineSubspace.incidentLineCount`), the maximum
incident-line number (`AffineSubspace.maxIncidentLines`), ordinary lines
(`AffineSubspace.IsOrdinaryLine`), and Motzkin's ordinary points (`AffineSubspace.IsOrdinaryPoint`),
proving dimension characterizations, external-point fan bounds, affine equivalence invariance,
non-collinear bounds, ordered-pair decomposition, collinear collapse, and planar benchmarks.

## Main declarations

- **Affine lines**: two-point-span, dimension, collinearity, and uniqueness API for
  `AffineSubspace.IsAffineLine` (`AffineSubspace.isAffineLine_iff_exists_affineSpan_pair`,
  `AffineSubspace.isAffineLine_iff_finrank_direction_eq_one`,
  `AffineSubspace.IsAffineLine.eq_of_mem`, `AffineSubspace.isAffineLine_innerEqLine`).
- **Spanned lines**: `AffineSubspace.spannedLines` and its membership and cardinality
  characterizations (`AffineSubspace.mem_spannedLines_iff`,
  `AffineSubspace.mem_spannedLines_iff_ncard`, `AffineSubspace.mem_spannedLines_iff_card_filter`).
- **Incident spanned lines, degrees, and maximum incident-line number**:
  `AffineSubspace.incidentSpannedLines`, `AffineSubspace.incidentLineCount`,
  `AffineSubspace.maxIncidentLines`, double-counting identities with
  `AffineSubspace.pointLineIncidences`, and external-point fan bounds
  (`AffineSubspace.injOn_affineSpan_pair_of_notMem_of_collinear`,
  `AffineSubspace.IsAffineLine.ncard_inter_le_incidentLineCount`).
- **Ordinary lines and ordinary points**: `AffineSubspace.IsOrdinaryLine`,
  `AffineSubspace.isOrdinaryLine_affineSpan_pair_iff`, `AffineSubspace.IsOrdinaryPoint`,
  `AffineSubspace.isOrdinaryPoint_iff_div`, `AffineSubspace.isOrdinaryPoint_iff_le_two_mul`,
  `AffineSubspace.exists_isOrdinaryPoint_iff_le_maxIncidentLines`.
- **Affine equivalence invariance**: `AffineSubspace.isAffineLine_map_affineEquiv_iff`,
  `AffineSubspace.collinear_image_affineEquiv_iff`, `AffineSubspace.spannedLines_map_affineEquiv`,
  `AffineSubspace.incidentLineCount_map_affineEquiv`,
  `AffineSubspace.maxIncidentLines_map_affineEquiv`,
  `AffineSubspace.isOrdinaryLine_map_affineEquiv_iff`,
  `AffineSubspace.isOrdinaryPoint_map_affineEquiv_iff`.
- **Non-collinear bounds, ordered-pair decomposition, collinear collapse, and planar witnesses**:
  `AffineSubspace.three_le_card_of_not_collinear`, `AffineSubspace.nonempty_of_not_collinear`,
  `AffineSubspace.two_le_incidentLineCount_of_not_collinear`,
  `AffineSubspace.card_mul_card_sub_one_eq_sum_spannedLines`,
  `AffineSubspace.spannedLines_eq_singleton_of_subset_isAffineLine`,
  `AffineSubspace.maxIncidentLines_eq_one_of_subset_isAffineLine`,
  `AffineSubspace.exists_planar_triangle_ordinary_witness`,
  `AffineSubspace.exists_planar_collinear_triple_not_ordinaryPoint`.
-/

@[expose] public section

namespace AffineSubspace

/-! ### 1. Affine Lines -/

section AffineLines

variable {K V E : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V E]

/-- Every affine line has one-dimensional direction over `K`. -/
theorem IsAffineLine.finrank_direction_eq_one {ℓ : AffineSubspace K E} (hℓ : ℓ.IsAffineLine) :
    Module.finrank K ℓ.direction = 1 :=
  hℓ.finrank_direction

/-- The affine span `line[K, x, y]` of two distinct points `x ≠ y` is an affine line. -/
theorem isAffineLine_affineSpan_pair {x y : E} (hxy : x ≠ y) : (line[K, x, y]).IsAffineLine :=
  ⟨⟨x, left_mem_affineSpan_pair K x y⟩, by
    rw [direction_affineSpan, vectorSpan_pair_rev,
      finrank_span_singleton (vsub_ne_zero.mpr hxy.symm)]⟩

/-- An affine subspace `ℓ` is an affine line if and only if `Module.finrank K ℓ.direction = 1`
(since `Module.finrank K ⊥ = 0` automatically excludes `⊥` and ensures finite-dimensionality of
`ℓ.direction`). -/
theorem isAffineLine_iff_finrank_direction_eq_one {ℓ : AffineSubspace K E} :
    ℓ.IsAffineLine ↔ Module.finrank K ℓ.direction = 1 := by
  refine ⟨IsAffineLine.finrank_direction_eq_one, fun hfin ↦ ?_⟩
  have hne_bot : ℓ ≠ ⊥ := by rintro rfl; rw [direction_bot, finrank_bot] at hfin; omega
  exact ⟨(nonempty_iff_ne_bot ℓ).mpr hne_bot, hfin⟩

/-- An affine subspace `ℓ` is an affine line if and only if it is the affine span
`line[K, x, y]` of two distinct points `x ≠ y` in `E`. -/
theorem isAffineLine_iff_exists_affineSpan_pair {ℓ : AffineSubspace K E} :
    ℓ.IsAffineLine ↔ ∃ x y : E, x ≠ y ∧ ℓ = line[K, x, y] := by
  refine ⟨fun hℓ ↦ ?_, fun ⟨x, y, hxy, h⟩ ↦ h ▸ isAffineLine_affineSpan_pair hxy⟩
  obtain ⟨x, hx⟩ := hℓ.nonempty
  obtain ⟨v, hv0, -⟩ := (finrank_eq_one_iff' (K := K) (V := ℓ.direction)).mp hℓ.finrank_direction
  have hv_ne : (v : V) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  let y : E := (v : V) +ᵥ x
  have hxy : x ≠ y := fun h ↦ hv_ne (by simpa [y] using vsub_eq_zero_iff_eq.mpr h.symm)
  have hy : y ∈ ℓ := vadd_mem_of_mem_direction v.2 hx
  have hline : (line[K, x, y]).IsAffineLine := isAffineLine_affineSpan_pair hxy
  exact ⟨x, y, hxy, eq_of_mem_of_finrank_direction_eq_one hℓ.finrank_direction
    hline.finrank_direction hxy hx hy (left_mem_affineSpan_pair K x y)
    (right_mem_affineSpan_pair K x y)⟩

/-- An affine subspace `ℓ` is an affine line if and only if `ℓ` is nonempty and
`Module.finrank K ℓ.direction = 1`. -/
theorem isAffineLine_iff_nonempty_and_finrank_direction_eq_one {ℓ : AffineSubspace K E} :
    ℓ.IsAffineLine ↔ (ℓ : Set E).Nonempty ∧ Module.finrank K ℓ.direction = 1 :=
  isAffineLine_iff

/-- Every affine line is a collinear set of points over `K`. -/
theorem IsAffineLine.collinear {ℓ : AffineSubspace K E} (hℓ : ℓ.IsAffineLine) :
    Collinear K (ℓ : Set E) := by
  obtain ⟨x, y, _, rfl⟩ := isAffineLine_iff_exists_affineSpan_pair.mp hℓ
  rw [collinear_iff_rank_le_one, ← direction_eq_vectorSpan, direction_affineSpan]
  exact collinear_pair K x y

/-- Two affine lines sharing two distinct points coincide. -/
theorem IsAffineLine.eq_of_mem {ℓ₁ ℓ₂ : AffineSubspace K E}
    (h₁ : ℓ₁.IsAffineLine) (h₂ : ℓ₂.IsAffineLine) {x y : E} (hxy : x ≠ y)
    (hx₁ : x ∈ ℓ₁) (hy₁ : y ∈ ℓ₁) (hx₂ : x ∈ ℓ₂) (hy₂ : y ∈ ℓ₂) : ℓ₁ = ℓ₂ :=
  eq_of_mem_of_finrank_direction_eq_one h₁.finrank_direction_eq_one
    h₂.finrank_direction_eq_one hxy hx₁ hy₁ hx₂ hy₂

/-- An affine line containing two distinct points `x ≠ y` equals `line[K, x, y]`. -/
theorem IsAffineLine.eq_affineSpan_pair {ℓ : AffineSubspace K E} (hℓ : ℓ.IsAffineLine)
    {x y : E} (hxy : x ≠ y) (hx : x ∈ ℓ) (hy : y ∈ ℓ) : ℓ = line[K, x, y] :=
  hℓ.eq_of_mem (isAffineLine_affineSpan_pair hxy) hxy hx hy
    (left_mem_affineSpan_pair K x y) (right_mem_affineSpan_pair K x y)

end AffineLines

section InnerEqLine

/-- For any nonzero normal `a ≠ 0` in `EuclideanSpace ℝ (Fin 2)` and level `c : ℝ`, the hyperplane
`innerEqLine a c` is an affine line. -/
theorem isAffineLine_innerEqLine {a : EuclideanSpace ℝ (Fin 2)} (ha : a ≠ 0) (c : ℝ) :
    (innerEqLine a c).IsAffineLine :=
  isAffineLine_iff_finrank_direction_eq_one.mpr (finrank_direction_innerEqLine ha c)

end InnerEqLine

/-! ### 2. Spanned Lines of a Finite Point Set -/

section SpannedLines

variable {K V E : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V E]

private lemma ncard_coe_inter_eq_card_filter (𝒳 : Finset E) (ℓ : AffineSubspace K E)
    [DecidablePred (· ∈ ℓ)] : Set.ncard ((𝒳 : Set E) ∩ ℓ) = (𝒳.filter (· ∈ ℓ)).card := by
  have hcoe : ((𝒳.filter (· ∈ ℓ) : Finset E) : Set E) = (𝒳 : Set E) ∩ ℓ := by ext p; simp
  rw [← hcoe, Set.ncard_coe_finset]

variable (K) in
/-- The finite set $\mathcal{L}_K(\mathcal{X})$ of affine lines spanned by pairs of distinct points
in a finite set `𝒳 : Finset E`. -/
noncomputable def spannedLines (𝒳 : Finset E) : Finset (AffineSubspace K E) := by
  classical exact 𝒳.offDiag.image fun xy ↦ line[K, xy.1, xy.2]

variable (K) in
theorem spannedLines_def [DecidableEq (AffineSubspace K E)] (𝒳 : Finset E) :
    spannedLines K 𝒳 = 𝒳.offDiag.image fun xy ↦ line[K, xy.1, xy.2] := by
  unfold spannedLines; ext ℓ; simp

@[simp, grind =]
theorem mem_spannedLines_iff {ℓ : AffineSubspace K E} {𝒳 : Finset E} :
    ℓ ∈ spannedLines K 𝒳 ↔ ∃ x ∈ 𝒳, ∃ y ∈ 𝒳, x ≠ y ∧ ℓ = line[K, x, y] := by
  classical
  rw [spannedLines_def]; simp only [Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  exact ⟨fun ⟨x, y, ⟨hx, hy, hxy⟩, h⟩ ↦ ⟨x, hx, y, hy, hxy, h.symm⟩,
    fun ⟨x, hx, y, hy, hxy, h⟩ ↦ ⟨x, y, ⟨hx, hy, hxy⟩, h.symm⟩⟩

/-- Every element of `spannedLines K 𝒳` is an affine line. -/
theorem isAffineLine_of_mem_spannedLines {ℓ : AffineSubspace K E} {𝒳 : Finset E}
    (h : ℓ ∈ spannedLines K 𝒳) : ℓ.IsAffineLine := by
  obtain ⟨x, _, y, _, hxy, rfl⟩ := mem_spannedLines_iff.mp h
  exact isAffineLine_affineSpan_pair hxy

/-- For any two distinct points `x, y ∈ 𝒳`, `line[K, x, y]` belongs to `spannedLines K 𝒳`. -/
theorem affineSpan_pair_mem_spannedLines {𝒳 : Finset E} {x y : E}
    (hx : x ∈ 𝒳) (hy : y ∈ 𝒳) (hxy : x ≠ y) : line[K, x, y] ∈ spannedLines K 𝒳 :=
  mem_spannedLines_iff.mpr ⟨x, hx, y, hy, hxy, rfl⟩

/-- Filter-cardinality characterization of `spannedLines K 𝒳`: `ℓ ∈ spannedLines K 𝒳` if and only
if `ℓ` is an affine line containing at least `2` points of `𝒳`. -/
theorem mem_spannedLines_iff_card_filter {ℓ : AffineSubspace K E} {𝒳 : Finset E}
    [DecidablePred (· ∈ ℓ)] :
    ℓ ∈ spannedLines K 𝒳 ↔ ℓ.IsAffineLine ∧ 2 ≤ (𝒳.filter (· ∈ ℓ)).card := by
  constructor
  · intro h
    obtain ⟨x, hx, y, hy, hxy, rfl⟩ := mem_spannedLines_iff.mp h
    refine ⟨isAffineLine_affineSpan_pair hxy, ?_⟩
    classical
    have hsub : ({x, y} : Finset E) ⊆ 𝒳.filter (· ∈ line[K, x, y]) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hzx | hzy
      · subst z; exact Finset.mem_filter.mpr ⟨hx, left_mem_affineSpan_pair K x y⟩
      · subst z; exact Finset.mem_filter.mpr ⟨hy, right_mem_affineSpan_pair K x y⟩
    exact (Finset.card_pair hxy).symm.le.trans (Finset.card_le_card hsub)
  · rintro ⟨hℓ, hcard⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (𝒳.filter (· ∈ ℓ)).card)
    rw [Finset.mem_filter] at hx hy; rw [hℓ.eq_affineSpan_pair hxy hx.2 hy.2]
    exact affineSpan_pair_mem_spannedLines hx.1 hy.1 hxy

/-- Set-cardinality characterization of `spannedLines K 𝒳`. -/
theorem mem_spannedLines_iff_ncard {ℓ : AffineSubspace K E} {𝒳 : Finset E} :
    ℓ ∈ spannedLines K 𝒳 ↔ ℓ.IsAffineLine ∧ 2 ≤ Set.ncard ((𝒳 : Set E) ∩ ℓ) := by
  classical rw [ncard_coe_inter_eq_card_filter, mem_spannedLines_iff_card_filter]

variable (K) in
@[simp, grind =]
theorem spannedLines_empty : spannedLines K (∅ : Finset E) = ∅ := by ext ℓ; simp

variable (K) in
@[simp, grind =]
theorem spannedLines_singleton (x : E) : spannedLines K ({x} : Finset E) = ∅ := by ext ℓ; simp

/-- The spanned lines of `{x, y}` (`x ≠ y`) consist solely of `line[K, x, y]`. -/
theorem spannedLines_pair [DecidableEq E] {x y : E} (hxy : x ≠ y) :
    spannedLines K ({x, y} : Finset E) = {line[K, x, y]} := by
  ext ℓ; simp only [mem_spannedLines_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, fun h ↦ h ▸ ⟨x, Or.inl rfl, y, Or.inr rfl, hxy, rfl⟩⟩
  rintro ⟨a, rfl | rfl, b, rfl | rfl, hab, rfl⟩
  · exact (hab rfl).elim
  · rfl
  · exact affineSpan_pair_comm
  · exact (hab rfl).elim

/-- Monotonicity of `spannedLines` under finite point-set inclusion. -/
theorem spannedLines_mono {𝒳₁ 𝒳₂ : Finset E} (h : 𝒳₁ ⊆ 𝒳₂) :
    spannedLines K 𝒳₁ ⊆ spannedLines K 𝒳₂ := fun _ hℓ ↦ by
  obtain ⟨x, hx, y, hy, hxy, rfl⟩ := mem_spannedLines_iff.mp hℓ
  exact affineSpan_pair_mem_spannedLines (h hx) (h hy) hxy

end SpannedLines

/-! ### 3. Incident Spanned Lines, Degrees, and Maximum Incident-Line Number -/

section IncidentSpannedLines

variable {K V E : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V E]

variable (K) in
/-- The finite set $\mathcal{L}_K(\mathcal{X}; p)$ of spanned lines of `𝒳` passing through `p`. -/
noncomputable def incidentSpannedLines (𝒳 : Finset E) (p : E) : Finset (AffineSubspace K E) := by
  classical exact (spannedLines K 𝒳).filter fun ℓ ↦ p ∈ ℓ

variable (K) in
theorem incidentSpannedLines_def (𝒳 : Finset E) (p : E)
    [DecidablePred fun ℓ : AffineSubspace K E ↦ p ∈ ℓ] :
    incidentSpannedLines K 𝒳 p = (spannedLines K 𝒳).filter fun ℓ ↦ p ∈ ℓ := by
  unfold incidentSpannedLines; ext ℓ; simp

@[simp, grind =]
theorem mem_incidentSpannedLines_iff {ℓ : AffineSubspace K E} {𝒳 : Finset E} {p : E} :
    ℓ ∈ incidentSpannedLines K 𝒳 p ↔ ℓ ∈ spannedLines K 𝒳 ∧ p ∈ ℓ := by
  classical rw [incidentSpannedLines_def, Finset.mem_filter]

variable (K) in
@[simp, grind =]
theorem incidentSpannedLines_empty (p : E) :
    incidentSpannedLines K (∅ : Finset E) p = ∅ := by ext ℓ; simp

variable (K) in
@[simp, grind =]
theorem incidentSpannedLines_singleton (x p : E) :
    incidentSpannedLines K ({x} : Finset E) p = ∅ := by ext ℓ; simp

/-- Monotonicity of `incidentSpannedLines` in the finite point set `𝒳`. -/
theorem incidentSpannedLines_mono {𝒳₁ 𝒳₂ : Finset E} {p : E} (h : 𝒳₁ ⊆ 𝒳₂) :
    incidentSpannedLines K 𝒳₁ p ⊆ incidentSpannedLines K 𝒳₂ p := fun _ hℓ ↦
  mem_incidentSpannedLines_iff.mpr
    ⟨spannedLines_mono h (mem_incidentSpannedLines_iff.mp hℓ).1,
      (mem_incidentSpannedLines_iff.mp hℓ).2⟩

/-- For `x ∈ 𝒳`, the spanned lines of `𝒳` through `x` are the joining lines `line[K, x, y]` for
`y ∈ 𝒳.erase x`. -/
theorem incidentSpannedLines_eq_image_erase [DecidableEq E] [DecidableEq (AffineSubspace K E)]
    {𝒳 : Finset E} {x : E} (hx : x ∈ 𝒳) :
    incidentSpannedLines K 𝒳 x = (𝒳.erase x).image (fun y ↦ line[K, x, y]) := by
  ext ℓ; simp only [mem_incidentSpannedLines_iff, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨hℓ, hxℓ⟩
    have hline := isAffineLine_of_mem_spannedLines hℓ
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_spannedLines_iff.mp hℓ
    by_cases hax : a = x
    · subst a; exact ⟨b, ⟨hab.symm, hb⟩, rfl⟩
    · exact ⟨a, ⟨hax, ha⟩,
        (hline.eq_affineSpan_pair (Ne.symm hax) hxℓ (left_mem_affineSpan_pair K a b)).symm⟩
  · rintro ⟨y, ⟨hyx, hy⟩, rfl⟩
    exact ⟨affineSpan_pair_mem_spannedLines hx hy hyx.symm, left_mem_affineSpan_pair K x y⟩

variable (K) in
/-- The incident-line multiplicity $t_K(\mathcal{X}, p) = |\mathcal{L}_K(\mathcal{X}; p)|$ of `p`
with respect to `spannedLines K 𝒳`. -/
noncomputable def incidentLineCount (𝒳 : Finset E) (p : E) : ℕ :=
  (incidentSpannedLines K 𝒳 p).card

variable (K) in
theorem incidentLineCount_def (𝒳 : Finset E) (p : E) :
    incidentLineCount K 𝒳 p = (incidentSpannedLines K 𝒳 p).card := rfl

variable (K) in
@[simp, grind =]
theorem incidentLineCount_empty (p : E) : incidentLineCount K (∅ : Finset E) p = 0 := by
  simp [incidentLineCount_def]

variable (K) in
@[simp, grind =]
theorem incidentLineCount_singleton (x p : E) : incidentLineCount K ({x} : Finset E) p = 0 := by
  simp [incidentLineCount_def]

/-- Monotonicity of `incidentLineCount` with respect to point-set inclusion. -/
theorem incidentLineCount_mono {𝒳₁ 𝒳₂ : Finset E} {p : E} (h : 𝒳₁ ⊆ 𝒳₂) :
    incidentLineCount K 𝒳₁ p ≤ incidentLineCount K 𝒳₂ p :=
  Finset.card_le_card (incidentSpannedLines_mono h)

/-- Every point `x ∈ 𝒳` lies on at most `𝒳.card - 1` spanned lines of `𝒳`. -/
theorem incidentLineCount_le_card_sub_one {𝒳 : Finset E} {x : E} (hx : x ∈ 𝒳) :
    incidentLineCount K 𝒳 x ≤ 𝒳.card - 1 := by
  classical
  rw [incidentLineCount_def, incidentSpannedLines_eq_image_erase hx]
  exact Finset.card_image_le.trans (Finset.card_erase_of_mem hx).le

variable (K) in
/-- `incidentLineCount K 𝒳 p` equals `pointLineIncidences {p} (spannedLines K 𝒳)`. -/
theorem incidentLineCount_eq_pointLineIncidences_singleton (𝒳 : Finset E) (p : E) :
    incidentLineCount K 𝒳 p = pointLineIncidences {p} (spannedLines K 𝒳) := by
  classical rw [incidentLineCount_def, incidentSpannedLines_def, pointLineIncidences_singleton_left]

variable (K) in
/-- Summing `incidentLineCount K 𝒳 x` over `x ∈ 𝒳` equals
`pointLineIncidences 𝒳 (spannedLines K 𝒳)`. -/
theorem sum_incidentLineCount_eq_pointLineIncidences (𝒳 : Finset E) :
    ∑ x ∈ 𝒳, incidentLineCount K 𝒳 x = pointLineIncidences 𝒳 (spannedLines K 𝒳) := by
  classical
  rw [pointLineIncidences_eq_sum_points]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [incidentLineCount_def, incidentSpannedLines_def]

variable (K) in
/-- Double-counting lower bound `2 * (spannedLines K 𝒳).card ≤ ∑ x ∈ 𝒳, incidentLineCount K 𝒳 x`. -/
theorem two_mul_card_spannedLines_le_sum_incidentLineCount (𝒳 : Finset E) :
    2 * (spannedLines K 𝒳).card ≤ ∑ x ∈ 𝒳, incidentLineCount K 𝒳 x := by
  classical
  rw [sum_incidentLineCount_eq_pointLineIncidences, pointLineIncidences_eq_sum_lines]
  calc 2 * (spannedLines K 𝒳).card = ∑ _ ∈ spannedLines K 𝒳, 2 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ ℓ ∈ spannedLines K 𝒳, (𝒳.filter (· ∈ ℓ)).card :=
        Finset.sum_le_sum fun ℓ hℓ ↦ (mem_spannedLines_iff_card_filter.mp hℓ).2

/-- Fan injectivity: for any collinear affine subspace `ℓ` and external point `q ∉ ℓ`, the joining
map `y ↦ line[K, q, y]` is injective on `ℓ`. -/
theorem injOn_affineSpan_pair_of_notMem_of_collinear {ℓ : AffineSubspace K E} {q : E}
    (hqℓ : q ∉ ℓ) (hcol : Collinear K (ℓ : Set E)) :
    Set.InjOn (fun y ↦ line[K, q, y]) (ℓ : Set E) := by
  intro y₁ hy₁ y₂ hy₂ hEq; dsimp only at hEq; by_contra hy
  have hℓ_eq : line[K, y₁, y₂] = ℓ :=
    (hcol.affineSpan_eq_of_ne hy₁ hy₂ hy).trans (affineSpan_coe ℓ)
  have hy₂_mem : y₂ ∈ line[K, q, y₁] := by rw [hEq]; exact right_mem_affineSpan_pair K q y₂
  have hqy_eq : line[K, y₁, y₂] = line[K, q, y₁] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair K q y₁) hy₂_mem hy
  exact hqℓ (hℓ_eq ▸ hqy_eq.symm ▸ left_mem_affineSpan_pair K q y₁)

/-- Fan injectivity specialized to an affine line `ℓ` and an external point `q ∉ ℓ`. -/
theorem IsAffineLine.injOn_affineSpan_pair_of_notMem {ℓ : AffineSubspace K E}
    (hℓ : ℓ.IsAffineLine) {q : E} (hqℓ : q ∉ ℓ) :
    Set.InjOn (fun y ↦ line[K, q, y]) (ℓ : Set E) :=
  injOn_affineSpan_pair_of_notMem_of_collinear hqℓ hℓ.collinear

/-- Filter-cardinality fan lower bound for a collinear subspace `ℓ` and `q ∈ 𝒳`, `q ∉ ℓ`. -/
theorem card_filter_le_incidentLineCount_of_collinear {ℓ : AffineSubspace K E} {𝒳 : Finset E}
    {q : E} [DecidablePred (· ∈ ℓ)] (hq𝒳 : q ∈ 𝒳) (hqℓ : q ∉ ℓ)
    (hcol : Collinear K (ℓ : Set E)) :
    (𝒳.filter (· ∈ ℓ)).card ≤ incidentLineCount K 𝒳 q := by
  classical
  let S : Finset E := 𝒳.filter (· ∈ ℓ)
  have hinj : Set.InjOn (fun y ↦ line[K, q, y]) (S : Set E) :=
    (injOn_affineSpan_pair_of_notMem_of_collinear hqℓ hcol).mono
      (fun y hy ↦ (Finset.mem_filter.mp hy).2)
  have hsub : S.image (fun y ↦ line[K, q, y]) ⊆ incidentSpannedLines K 𝒳 q := by
    intro ℓ' hℓ'; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hℓ'
    obtain ⟨hy𝒳, hyℓ⟩ := Finset.mem_filter.mp hy
    exact mem_incidentSpannedLines_iff.mpr
      ⟨affineSpan_pair_mem_spannedLines hq𝒳 hy𝒳 (fun h ↦ hqℓ (h ▸ hyℓ)),
        left_mem_affineSpan_pair K q y⟩
  exact (Finset.card_image_of_injOn hinj).symm.le.trans (Finset.card_le_card hsub)

/-- Set-cardinality fan lower bound for a collinear subspace `ℓ` and `q ∈ 𝒳`, `q ∉ ℓ`. -/
theorem ncard_inter_le_incidentLineCount_of_collinear {ℓ : AffineSubspace K E} {𝒳 : Finset E}
    {q : E} (hq𝒳 : q ∈ 𝒳) (hqℓ : q ∉ ℓ) (hcol : Collinear K (ℓ : Set E)) :
    Set.ncard ((𝒳 : Set E) ∩ ℓ) ≤ incidentLineCount K 𝒳 q := by
  classical
  rw [ncard_coe_inter_eq_card_filter]
  exact card_filter_le_incidentLineCount_of_collinear hq𝒳 hqℓ hcol

/-- Set-cardinality fan lower bound for an affine line `ℓ` and external point `q ∈ 𝒳`, `q ∉ ℓ`. -/
theorem IsAffineLine.ncard_inter_le_incidentLineCount {ℓ : AffineSubspace K E}
    (hℓ : ℓ.IsAffineLine) {𝒳 : Finset E} {q : E} (hq𝒳 : q ∈ 𝒳) (hqℓ : q ∉ ℓ) :
    Set.ncard ((𝒳 : Set E) ∩ ℓ) ≤ incidentLineCount K 𝒳 q :=
  ncard_inter_le_incidentLineCount_of_collinear hq𝒳 hqℓ hℓ.collinear

/-- Filter-cardinality fan lower bound for an affine line `ℓ` and `q ∈ 𝒳`, `q ∉ ℓ`. -/
theorem IsAffineLine.card_filter_le_incidentLineCount {ℓ : AffineSubspace K E}
    (hℓ : ℓ.IsAffineLine) {𝒳 : Finset E} {q : E} [DecidablePred (· ∈ ℓ)]
    (hq𝒳 : q ∈ 𝒳) (hqℓ : q ∉ ℓ) :
    (𝒳.filter (· ∈ ℓ)).card ≤ incidentLineCount K 𝒳 q :=
  card_filter_le_incidentLineCount_of_collinear hq𝒳 hqℓ hℓ.collinear

variable (K) in
/-- The maximum incident-line number
$t_K(\mathcal{X}) = \sup_{x \in \mathcal{X}} t_K(\mathcal{X}, x)$ of `𝒳 : Finset E`. -/
noncomputable def maxIncidentLines (𝒳 : Finset E) : ℕ := 𝒳.sup (incidentLineCount K 𝒳)

variable (K) in
theorem maxIncidentLines_def (𝒳 : Finset E) :
    maxIncidentLines K 𝒳 = 𝒳.sup (incidentLineCount K 𝒳) := rfl

variable (K) in
@[simp, grind =]
theorem maxIncidentLines_empty : maxIncidentLines K (∅ : Finset E) = 0 := by
  simp [maxIncidentLines_def]

variable (K) in
@[simp, grind =]
theorem maxIncidentLines_singleton (x : E) : maxIncidentLines K ({x} : Finset E) = 0 := by
  simp [maxIncidentLines_def]

/-- Every point `x ∈ 𝒳` has incident-line count at most `maxIncidentLines K 𝒳`. -/
theorem incidentLineCount_le_maxIncidentLines {𝒳 : Finset E} {x : E} (hx : x ∈ 𝒳) :
    incidentLineCount K 𝒳 x ≤ maxIncidentLines K 𝒳 := Finset.le_sup hx

theorem maxIncidentLines_le_iff {𝒳 : Finset E} {m : ℕ} :
    maxIncidentLines K 𝒳 ≤ m ↔ ∀ x ∈ 𝒳, incidentLineCount K 𝒳 x ≤ m := Finset.sup_le_iff

variable (K) in
/-- For any nonempty `𝒳`, `maxIncidentLines K 𝒳` is attained at some `x ∈ 𝒳`. -/
theorem exists_mem_incidentLineCount_eq_maxIncidentLines {𝒳 : Finset E} (h𝒳 : 𝒳.Nonempty) :
    ∃ x ∈ 𝒳, incidentLineCount K 𝒳 x = maxIncidentLines K 𝒳 := by
  obtain ⟨x, hx, hsup⟩ := Finset.exists_mem_eq_sup 𝒳 h𝒳 (incidentLineCount K 𝒳)
  exact ⟨x, hx, hsup.symm⟩

/-- Lower-bound characterization of `maxIncidentLines K 𝒳` for a nonempty finite set `𝒳`. -/
theorem le_maxIncidentLines_iff {𝒳 : Finset E} {m : ℕ} (h𝒳 : 𝒳.Nonempty) :
    m ≤ maxIncidentLines K 𝒳 ↔ ∃ x ∈ 𝒳, m ≤ incidentLineCount K 𝒳 x := by
  refine ⟨fun hm ↦ ?_, fun ⟨x, hx, hmx⟩ ↦ hmx.trans (incidentLineCount_le_maxIncidentLines hx)⟩
  obtain ⟨x, hx, heq⟩ := exists_mem_incidentLineCount_eq_maxIncidentLines K h𝒳
  exact ⟨x, hx, heq.symm ▸ hm⟩

end IncidentSpannedLines

/-! ### 4. Ordinary Lines and Ordinary Points -/

section Ordinary

variable {K V E : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V E]

/-- An affine subspace `ℓ` is an *ordinary line* of `𝒳` if `ℓ` is an affine line containing
exactly two points of `𝒳`. -/
def IsOrdinaryLine (ℓ : AffineSubspace K E) (𝒳 : Finset E) : Prop :=
  ℓ.IsAffineLine ∧ Set.ncard ((𝒳 : Set E) ∩ ℓ) = 2

theorem isOrdinaryLine_def (ℓ : AffineSubspace K E) (𝒳 : Finset E) :
    ℓ.IsOrdinaryLine 𝒳 = (ℓ.IsAffineLine ∧ Set.ncard ((𝒳 : Set E) ∩ ℓ) = 2) := rfl

@[simp, grind =]
theorem isOrdinaryLine_iff {ℓ : AffineSubspace K E} {𝒳 : Finset E} :
    ℓ.IsOrdinaryLine 𝒳 ↔ ℓ.IsAffineLine ∧ Set.ncard ((𝒳 : Set E) ∩ ℓ) = 2 := Iff.rfl

theorem isOrdinaryLine_iff_card_filter {ℓ : AffineSubspace K E} {𝒳 : Finset E}
    [DecidablePred (· ∈ ℓ)] :
    ℓ.IsOrdinaryLine 𝒳 ↔ ℓ.IsAffineLine ∧ (𝒳.filter (· ∈ ℓ)).card = 2 := by
  rw [isOrdinaryLine_iff, ncard_coe_inter_eq_card_filter]

/-- Every ordinary line of `𝒳` is an affine line. -/
theorem IsOrdinaryLine.isAffineLine {ℓ : AffineSubspace K E} {𝒳 : Finset E}
    (h : ℓ.IsOrdinaryLine 𝒳) : ℓ.IsAffineLine := h.1

/-- Every ordinary line of `𝒳` belongs to `spannedLines K 𝒳`. -/
theorem IsOrdinaryLine.mem_spannedLines {ℓ : AffineSubspace K E} {𝒳 : Finset E}
    (h : ℓ.IsOrdinaryLine 𝒳) : ℓ ∈ spannedLines K 𝒳 :=
  mem_spannedLines_iff_ncard.mpr ⟨h.1, h.2.ge⟩

/-- For distinct `x, y ∈ 𝒳`, `line[K, x, y]` is ordinary if and only if no third point of `𝒳`
lies on `line[K, x, y]`. -/
theorem isOrdinaryLine_affineSpan_pair_iff {𝒳 : Finset E} {x y : E}
    (hx : x ∈ 𝒳) (hy : y ∈ 𝒳) (hxy : x ≠ y) :
    (line[K, x, y]).IsOrdinaryLine 𝒳 ↔ ∀ z ∈ 𝒳, z ∈ line[K, x, y] → z = x ∨ z = y := by
  classical
  rw [isOrdinaryLine_iff_card_filter]
  have hsub : ({x, y} : Finset E) ⊆ 𝒳.filter (· ∈ line[K, x, y]) := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hzx | hzy
    · subst z; exact Finset.mem_filter.mpr ⟨hx, left_mem_affineSpan_pair K x y⟩
    · subst z; exact Finset.mem_filter.mpr ⟨hy, right_mem_affineSpan_pair K x y⟩
  constructor
  · rintro ⟨-, hcard⟩ z hz𝒳 hzℓ
    have heq : ({x, y} : Finset E) = 𝒳.filter (· ∈ line[K, x, y]) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hxy])
    have hz_mem : z ∈ ({x, y} : Finset E) := heq ▸ Finset.mem_filter.mpr ⟨hz𝒳, hzℓ⟩
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hz_mem
  · intro honly
    refine ⟨isAffineLine_affineSpan_pair hxy, ?_⟩
    have heq : 𝒳.filter (· ∈ line[K, x, y]) = {x, y} :=
      Finset.Subset.antisymm (fun z hz ↦ by
        obtain ⟨hz𝒳, hzℓ⟩ := Finset.mem_filter.mp hz
        simpa only [Finset.mem_insert, Finset.mem_singleton] using honly z hz𝒳 hzℓ) hsub
    rw [heq, Finset.card_pair hxy]

/-- Any point `z ∈ 𝒳` on an ordinary line `ℓ` through distinct `x, y ∈ 𝒳 ∩ ℓ` equals `x` or `y`. -/
theorem IsOrdinaryLine.eq_or_eq_of_mem {ℓ : AffineSubspace K E} {𝒳 : Finset E}
    (hord : ℓ.IsOrdinaryLine 𝒳) {x y z : E} (hx : x ∈ 𝒳) (hy : y ∈ 𝒳) (hxy : x ≠ y)
    (hxℓ : x ∈ ℓ) (hyℓ : y ∈ ℓ) (hz : z ∈ 𝒳) (hzℓ : z ∈ ℓ) : z = x ∨ z = y := by
  have hEq : ℓ = line[K, x, y] := hord.1.eq_affineSpan_pair hxy hxℓ hyℓ
  rw [hEq] at hord hzℓ
  exact (isOrdinaryLine_affineSpan_pair_iff hx hy hxy).mp hord z hz hzℓ

private lemma nat_ceil_div_two (n : ℕ) : ⌈(n : ℝ) / 2⌉₊ = (n + 1) / 2 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hdiv : ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
    rw [hdiv, Nat.ceil_natCast]; omega
  · have hceil : ⌈((2 * k + 1 : ℕ) : ℝ) / 2⌉₊ = k + 1 := by
      rw [Nat.ceil_eq_iff (by omega)]; push_cast; constructor <;> linarith
    rw [hceil]; omega

variable (K) in
/-- Motzkin's *ordinary point* predicate: `x ∈ 𝒳` and
`⌈(𝒳.card : ℝ) / 2⌉₊ ≤ incidentLineCount K 𝒳 x`. -/
def IsOrdinaryPoint (𝒳 : Finset E) (x : E) : Prop :=
  x ∈ 𝒳 ∧ ⌈(𝒳.card : ℝ) / 2⌉₊ ≤ incidentLineCount K 𝒳 x

variable (K) in
theorem isOrdinaryPoint_def (𝒳 : Finset E) (x : E) :
    IsOrdinaryPoint K 𝒳 x = (x ∈ 𝒳 ∧ ⌈(𝒳.card : ℝ) / 2⌉₊ ≤ incidentLineCount K 𝒳 x) := rfl

@[simp, grind =]
theorem isOrdinaryPoint_iff {𝒳 : Finset E} {x : E} :
    IsOrdinaryPoint K 𝒳 x ↔ x ∈ 𝒳 ∧ ⌈(𝒳.card : ℝ) / 2⌉₊ ≤ incidentLineCount K 𝒳 x := Iff.rfl

theorem isOrdinaryPoint_iff_div {𝒳 : Finset E} {x : E} :
    IsOrdinaryPoint K 𝒳 x ↔ x ∈ 𝒳 ∧ (𝒳.card + 1) / 2 ≤ incidentLineCount K 𝒳 x := by
  rw [isOrdinaryPoint_iff, nat_ceil_div_two]

theorem isOrdinaryPoint_iff_le_two_mul {𝒳 : Finset E} {x : E} :
    IsOrdinaryPoint K 𝒳 x ↔ x ∈ 𝒳 ∧ 𝒳.card ≤ 2 * incidentLineCount K 𝒳 x := by
  rw [isOrdinaryPoint_iff_div]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- Every ordinary point of `𝒳` belongs to `𝒳`. -/
theorem IsOrdinaryPoint.mem {𝒳 : Finset E} {x : E} (h : IsOrdinaryPoint K 𝒳 x) : x ∈ 𝒳 := h.1

/-- An ordinary point `x` of `𝒳` satisfies `⌈(𝒳.card : ℝ) / 2⌉₊ ≤ incidentLineCount K 𝒳 x`. -/
theorem IsOrdinaryPoint.ceil_le_incidentLineCount {𝒳 : Finset E} {x : E}
    (h : IsOrdinaryPoint K 𝒳 x) : ⌈(𝒳.card : ℝ) / 2⌉₊ ≤ incidentLineCount K 𝒳 x := h.2

/-- Existence of an ordinary point implies `⌈(𝒳.card : ℝ) / 2⌉₊ ≤ maxIncidentLines K 𝒳`. -/
theorem IsOrdinaryPoint.ceil_le_maxIncidentLines {𝒳 : Finset E} {x : E}
    (h : IsOrdinaryPoint K 𝒳 x) : ⌈(𝒳.card : ℝ) / 2⌉₊ ≤ maxIncidentLines K 𝒳 :=
  h.2.trans (incidentLineCount_le_maxIncidentLines h.1)

/-- A nonempty finite point set `𝒳` contains an ordinary point if and only if
`⌈(𝒳.card : ℝ) / 2⌉₊ ≤ maxIncidentLines K 𝒳`. -/
theorem exists_isOrdinaryPoint_iff_le_maxIncidentLines {𝒳 : Finset E} (h𝒳 : 𝒳.Nonempty) :
    (∃ x, IsOrdinaryPoint K 𝒳 x) ↔ ⌈(𝒳.card : ℝ) / 2⌉₊ ≤ maxIncidentLines K 𝒳 := by
  rw [le_maxIncidentLines_iff h𝒳]; simp only [isOrdinaryPoint_iff]

end Ordinary

/-! ### 5. Affine Equivalence Invariance -/

section AffineEquivInvariance

variable {K V E V' E' : Type*} [DivisionRing K]
  [AddCommGroup V] [Module K V] [AddTorsor V E]
  [AddCommGroup V'] [Module K V'] [AddTorsor V' E']

private lemma map_symm_map_affineEquiv (f : E ≃ᵃ[K] E') (ℓ : AffineSubspace K E) :
    (ℓ.map f.toAffineMap).map f.symm.toAffineMap = ℓ := by
  rw [AffineSubspace.map_map, ← AffineEquiv.coe_trans_to_affineMap, f.self_trans_symm,
    AffineEquiv.coe_refl_to_affineMap, AffineSubspace.map_id]

private lemma map_map_symm_affineEquiv (f : E ≃ᵃ[K] E') (ℓ' : AffineSubspace K E') :
    (ℓ'.map f.symm.toAffineMap).map f.toAffineMap = ℓ' := by
  rw [AffineSubspace.map_map, ← AffineEquiv.coe_trans_to_affineMap, f.symm_trans_self,
    AffineEquiv.coe_refl_to_affineMap, AffineSubspace.map_id]

private lemma map_affineEquiv_injective (f : E ≃ᵃ[K] E') :
    Function.Injective (AffineSubspace.map f.toAffineMap) :=
  Function.LeftInverse.injective (map_symm_map_affineEquiv f)

private lemma map_affineSpan_pair_affineEquiv (f : E ≃ᵃ[K] E') (x y : E) :
    (line[K, x, y]).map f.toAffineMap = line[K, f x, f y] := by
  rw [AffineSubspace.map_span, AffineEquiv.coe_toAffineMap, Set.image_insert_eq,
    Set.image_singleton]

private lemma isAffineLine_map_affineEquiv {ℓ : AffineSubspace K E} (f : E ≃ᵃ[K] E')
    (hℓ : ℓ.IsAffineLine) : (ℓ.map f.toAffineMap).IsAffineLine := by
  obtain ⟨x, y, hxy, rfl⟩ := isAffineLine_iff_exists_affineSpan_pair.mp hℓ
  rw [map_affineSpan_pair_affineEquiv]
  exact isAffineLine_affineSpan_pair (f.injective.ne hxy)

/-- Affine equivalences preserve affine lines. -/
@[simp high]
theorem isAffineLine_map_affineEquiv_iff (f : E ≃ᵃ[K] E') (ℓ : AffineSubspace K E) :
    (ℓ.map f.toAffineMap).IsAffineLine ↔ ℓ.IsAffineLine :=
  ⟨fun h ↦ map_symm_map_affineEquiv f ℓ ▸ isAffineLine_map_affineEquiv f.symm h,
    isAffineLine_map_affineEquiv f⟩

private lemma collinear_image_affineEquiv {S : Set E} (f : E ≃ᵃ[K] E') (hS : Collinear K S) :
    Collinear K (f '' S) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hS ⊢
  obtain ⟨p₀, v, hv⟩ := hS
  refine ⟨f p₀, f.linear v, fun _ ⟨p, hp, hfp⟩ ↦ ?_⟩
  obtain ⟨r, rfl⟩ := hv p hp
  exact ⟨r, by rw [← hfp, f.map_vadd, LinearEquiv.map_smul]⟩

/-- Affine equivalences preserve collinearity of point sets. -/
@[simp]
theorem collinear_image_affineEquiv_iff (f : E ≃ᵃ[K] E') (S : Set E) :
    Collinear K (f '' S) ↔ Collinear K S := by
  refine ⟨fun h ↦ ?_, collinear_image_affineEquiv f⟩
  have himg : f.symm '' (f '' S) = S := by rw [Set.image_image]; simp
  exact himg ▸ collinear_image_affineEquiv f.symm h

private lemma coe_map_affineEquiv_finset (f : E ≃ᵃ[K] E') (𝒳 : Finset E) :
    ((𝒳.map f.toEquiv.toEmbedding : Finset E') : Set E') = f '' (𝒳 : Set E) := by simp

/-- Membership in `spannedLines` commutes with mapping along an affine equivalence. -/
@[simp high]
theorem mem_spannedLines_map_affineEquiv_iff (f : E ≃ᵃ[K] E') (ℓ : AffineSubspace K E)
    (𝒳 : Finset E) :
    ℓ.map f.toAffineMap ∈ spannedLines K (𝒳.map f.toEquiv.toEmbedding) ↔
      ℓ ∈ spannedLines K 𝒳 := by
  simp only [mem_spannedLines_iff, Finset.mem_map_equiv]
  constructor
  · rintro ⟨x', hx', y', hy', hx'y', hEq⟩
    refine ⟨f.symm x', hx', f.symm y', hy', f.symm.injective.ne hx'y', ?_⟩
    apply map_affineEquiv_injective f
    rw [hEq, map_affineSpan_pair_affineEquiv, f.apply_symm_apply, f.apply_symm_apply]
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨f x, by simpa using hx, f y, by simpa using hy,
      f.injective.ne hxy, map_affineSpan_pair_affineEquiv f x y⟩

/-- Mapping `𝒳` by an affine equivalence `f` maps `spannedLines K 𝒳` by
`AffineSubspace.map f.toAffineMap`. -/
theorem spannedLines_map_affineEquiv (f : E ≃ᵃ[K] E') (𝒳 : Finset E)
    [DecidableEq (AffineSubspace K E')] :
    spannedLines K (𝒳.map f.toEquiv.toEmbedding) =
      (spannedLines K 𝒳).image (AffineSubspace.map f.toAffineMap) := by
  ext ℓ'; simp only [Finset.mem_image]
  refine ⟨fun hℓ' ↦ ⟨ℓ'.map f.symm.toAffineMap, ?_, map_map_symm_affineEquiv f ℓ'⟩,
    fun ⟨ℓ, hℓ, hEq⟩ ↦ hEq ▸ (mem_spannedLines_map_affineEquiv_iff f ℓ 𝒳).mpr hℓ⟩
  rw [← mem_spannedLines_map_affineEquiv_iff f, map_map_symm_affineEquiv f ℓ']
  exact hℓ'

/-- Affine equivalences preserve the number of spanned lines. -/
@[simp]
theorem card_spannedLines_map_affineEquiv (f : E ≃ᵃ[K] E') (𝒳 : Finset E) :
    (spannedLines K (𝒳.map f.toEquiv.toEmbedding)).card = (spannedLines K 𝒳).card := by
  classical
  rw [spannedLines_map_affineEquiv,
    Finset.card_image_of_injective _ (map_affineEquiv_injective f)]

/-- Affine equivalences preserve point incident-line multiplicities. -/
@[simp]
theorem incidentLineCount_map_affineEquiv (f : E ≃ᵃ[K] E') (𝒳 : Finset E) (p : E) :
    incidentLineCount K (𝒳.map f.toEquiv.toEmbedding) (f p) = incidentLineCount K 𝒳 p := by
  symm; rw [incidentLineCount_def, incidentLineCount_def]
  refine Finset.card_bij (fun ℓ _ ↦ ℓ.map f.toAffineMap) ?_ ?_ ?_
  · intro ℓ hℓ; rw [mem_incidentSpannedLines_iff] at hℓ ⊢
    exact ⟨(mem_spannedLines_map_affineEquiv_iff f ℓ 𝒳).mpr hℓ.1,
      AffineSubspace.mem_map_of_mem f.toAffineMap hℓ.2⟩
  · intro ℓ₁ _ ℓ₂ _ hEq; exact map_affineEquiv_injective f hEq
  · intro ℓ' hℓ'; rw [mem_incidentSpannedLines_iff] at hℓ'
    refine ⟨ℓ'.map f.symm.toAffineMap, ?_, map_map_symm_affineEquiv f ℓ'⟩
    rw [mem_incidentSpannedLines_iff]
    refine ⟨?_, by simpa using AffineSubspace.mem_map_of_mem f.symm.toAffineMap hℓ'.2⟩
    rw [← mem_spannedLines_map_affineEquiv_iff f, map_map_symm_affineEquiv f ℓ']
    exact hℓ'.1

/-- Affine equivalences preserve the maximum incident-line number. -/
@[simp]
theorem maxIncidentLines_map_affineEquiv (f : E ≃ᵃ[K] E') (𝒳 : Finset E) :
    maxIncidentLines K (𝒳.map f.toEquiv.toEmbedding) = maxIncidentLines K 𝒳 := by
  rw [maxIncidentLines_def, maxIncidentLines_def, Finset.sup_map]
  exact Finset.sup_congr rfl fun x _ ↦ incidentLineCount_map_affineEquiv f 𝒳 x

/-- Affine equivalences preserve ordinary lines. -/
@[simp high]
theorem isOrdinaryLine_map_affineEquiv_iff (f : E ≃ᵃ[K] E') (ℓ : AffineSubspace K E)
    (𝒳 : Finset E) :
    (ℓ.map f.toAffineMap).IsOrdinaryLine (𝒳.map f.toEquiv.toEmbedding) ↔
      ℓ.IsOrdinaryLine 𝒳 := by
  rw [isOrdinaryLine_iff, isOrdinaryLine_iff, isAffineLine_map_affineEquiv_iff,
    coe_map_affineEquiv_finset, AffineSubspace.coe_map, AffineEquiv.coe_toAffineMap,
    ← Set.image_inter f.injective, Set.ncard_image_of_injective _ f.injective]

/-- Affine equivalences preserve ordinary points. -/
@[simp high]
theorem isOrdinaryPoint_map_affineEquiv_iff (f : E ≃ᵃ[K] E') (𝒳 : Finset E) (p : E) :
    IsOrdinaryPoint K (𝒳.map f.toEquiv.toEmbedding) (f p) ↔ IsOrdinaryPoint K 𝒳 p := by
  simp [isOrdinaryPoint_iff]

end AffineEquivInvariance

/-! ### 6. Non-Collinear Properties, Ordered-Pair Decomposition, and Collinear Collapse -/

section NonCollinearAndPairs

variable {K V E : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V E]

/-- Every finite non-collinear point set has at least `3` points. -/
theorem three_le_card_of_not_collinear {𝒳 : Finset E} (hnc : ¬ Collinear K (𝒳 : Set E)) :
    3 ≤ 𝒳.card := by
  classical
  by_contra hlt; have hle : 𝒳.card ≤ 2 := by omega
  interval_cases hcard : 𝒳.card
  · rw [Finset.card_eq_zero.mp hcard, Finset.coe_empty] at hnc; exact hnc (collinear_empty K E)
  · obtain ⟨a, h𝒳⟩ := Finset.card_eq_one.mp hcard
    rw [h𝒳, Finset.coe_singleton] at hnc; exact hnc (collinear_singleton K a)
  · obtain ⟨a, b, _, h𝒳⟩ := Finset.card_eq_two.mp hcard
    rw [h𝒳, Finset.coe_pair] at hnc; exact hnc (collinear_pair K a b)

/-- Every finite non-collinear point set is nonempty. -/
theorem nonempty_of_not_collinear {𝒳 : Finset E} (hnc : ¬ Collinear K (𝒳 : Set E)) :
    𝒳.Nonempty := Finset.card_pos.mp (by have := three_le_card_of_not_collinear hnc; omega)

/-- In a finite non-collinear point set `𝒳`, every point `x ∈ 𝒳` lies on at least `2` spanned
lines of `𝒳`. -/
theorem two_le_incidentLineCount_of_not_collinear {𝒳 : Finset E}
    (hnc : ¬ Collinear K (𝒳 : Set E)) {x : E} (hx : x ∈ 𝒳) :
    2 ≤ incidentLineCount K 𝒳 x := by
  classical
  have hcard : 1 < 𝒳.card := by have := three_le_card_of_not_collinear hnc; omega
  obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne hcard x
  have hxy : x ≠ y := hyx.symm
  have hnot_sub : ¬ ((𝒳 : Set E) ⊆ (line[K, x, y] : Set E)) := fun hsub ↦
    hnc ((isAffineLine_affineSpan_pair hxy).collinear.subset hsub)
  obtain ⟨z, hz𝒳, hz_not⟩ := Set.not_subset.mp hnot_sub
  have hxz : x ≠ z := fun h ↦ hz_not (h ▸ left_mem_affineSpan_pair K x y)
  have h₁ : line[K, x, y] ∈ incidentSpannedLines K 𝒳 x :=
    mem_incidentSpannedLines_iff.mpr
      ⟨affineSpan_pair_mem_spannedLines hx hy hxy, left_mem_affineSpan_pair K x y⟩
  have h₂ : line[K, x, z] ∈ incidentSpannedLines K 𝒳 x :=
    mem_incidentSpannedLines_iff.mpr
      ⟨affineSpan_pair_mem_spannedLines hx hz𝒳 hxz, left_mem_affineSpan_pair K x z⟩
  have hne : line[K, x, y] ≠ line[K, x, z] := fun hEq ↦
    hz_not (hEq ▸ right_mem_affineSpan_pair K x z)
  have hpair_sub : ({line[K, x, y], line[K, x, z]} : Finset (AffineSubspace K E)) ⊆
      incidentSpannedLines K 𝒳 x := by
    intro ℓ hℓ; simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
    rcases hℓ with rfl | rfl <;> assumption
  exact (Finset.card_pair hne).symm.le.trans (Finset.card_le_card hpair_sub)

/-- Every finite non-collinear point set `𝒳` satisfies `2 ≤ maxIncidentLines K 𝒳`. -/
theorem two_le_maxIncidentLines_of_not_collinear {𝒳 : Finset E}
    (hnc : ¬ Collinear K (𝒳 : Set E)) : 2 ≤ maxIncidentLines K 𝒳 := by
  obtain ⟨x, hx⟩ := nonempty_of_not_collinear hnc
  exact (two_le_incidentLineCount_of_not_collinear hnc hx).trans
    (incidentLineCount_le_maxIncidentLines hx)

/-- A finite non-collinear point set `𝒳` contains an ordinary point if and only if
`⌈(𝒳.card : ℝ) / 2⌉₊ ≤ maxIncidentLines K 𝒳`. -/
theorem exists_isOrdinaryPoint_iff_of_not_collinear {𝒳 : Finset E}
    (hnc : ¬ Collinear K (𝒳 : Set E)) :
    (∃ x, IsOrdinaryPoint K 𝒳 x) ↔ ⌈(𝒳.card : ℝ) / 2⌉₊ ≤ maxIncidentLines K 𝒳 :=
  exists_isOrdinaryPoint_iff_le_maxIncidentLines (nonempty_of_not_collinear hnc)

private lemma card_offDiag_eq_mul_sub_one {α : Type*} (S : Finset α) :
    S.offDiag.card = S.card * (S.card - 1) := by rw [Finset.offDiag_card, mul_tsub, mul_one]

variable (K) in
/-- Ordered-pair decomposition across spanned lines (filter-cardinality form):
$|\mathcal{X}|(|\mathcal{X}| - 1) = \sum_{\ell \in \mathcal{L}_K(\mathcal{X})}
|\mathcal{X} \cap \ell|(|\mathcal{X} \cap \ell| - 1)$. -/
theorem card_mul_card_sub_one_eq_sum_spannedLines_filter (𝒳 : Finset E)
    [∀ ℓ : AffineSubspace K E, DecidablePred (· ∈ ℓ)] :
    𝒳.card * (𝒳.card - 1) =
      ∑ ℓ ∈ spannedLines K 𝒳, (𝒳.filter (· ∈ ℓ)).card * ((𝒳.filter (· ∈ ℓ)).card - 1) := by
  classical
  have hpart : 𝒳.offDiag =
      (spannedLines K 𝒳).biUnion (fun ℓ ↦ (𝒳.filter (· ∈ ℓ)).offDiag) := by
    ext ⟨x, y⟩; simp only [Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨hx, hy, hxy⟩ ↦ ⟨line[K, x, y], affineSpan_pair_mem_spannedLines hx hy hxy,
      ⟨hx, left_mem_affineSpan_pair K x y⟩, ⟨hy, right_mem_affineSpan_pair K x y⟩, hxy⟩,
      fun ⟨_, _, ⟨hx, _⟩, ⟨hy, _⟩, hxy⟩ ↦ ⟨hx, hy, hxy⟩⟩
  have hdisj : (spannedLines K 𝒳 : Set (AffineSubspace K E)).PairwiseDisjoint
      (fun ℓ ↦ (𝒳.filter (· ∈ ℓ)).offDiag) := by
    intro ℓ₁ h₁ ℓ₂ h₂ hne; rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨x, y⟩ hxy₁ hxy₂; simp only [Finset.mem_offDiag, Finset.mem_filter] at hxy₁ hxy₂
    exact hne ((isAffineLine_of_mem_spannedLines h₁).eq_of_mem
      (isAffineLine_of_mem_spannedLines h₂) hxy₁.2.2 hxy₁.1.2 hxy₁.2.1.2 hxy₂.1.2 hxy₂.2.1.2)
  rw [← card_offDiag_eq_mul_sub_one 𝒳, hpart, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun ℓ _ ↦ card_offDiag_eq_mul_sub_one _

variable (K) in
/-- Ordered-pair decomposition across spanned lines (`Set.ncard` form):
$|\mathcal{X}|(|\mathcal{X}| - 1) = \sum_{\ell \in \mathcal{L}_K(\mathcal{X})}
|\mathcal{X} \cap \ell|(|\mathcal{X} \cap \ell| - 1)$. -/
theorem card_mul_card_sub_one_eq_sum_spannedLines (𝒳 : Finset E) :
    𝒳.card * (𝒳.card - 1) =
      ∑ ℓ ∈ spannedLines K 𝒳,
        Set.ncard ((𝒳 : Set E) ∩ ℓ) * (Set.ncard ((𝒳 : Set E) ∩ ℓ) - 1) := by
  classical
  rw [card_mul_card_sub_one_eq_sum_spannedLines_filter K 𝒳]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [ncard_coe_inter_eq_card_filter]

/-- Collinear collapse: if `𝒳` has at least `2` points and lies inside an affine line `ℓ`, then
`spannedLines K 𝒳 = {ℓ}`. -/
theorem spannedLines_eq_singleton_of_subset_isAffineLine {ℓ : AffineSubspace K E} {𝒳 : Finset E}
    (hsub : (𝒳 : Set E) ⊆ ℓ) (hℓ : ℓ.IsAffineLine) (hcard : 2 ≤ 𝒳.card) :
    spannedLines K 𝒳 = {ℓ} := by
  obtain ⟨x₀, hx₀, y₀, hy₀, hx₀y₀⟩ := Finset.one_lt_card.mp (by omega : 1 < 𝒳.card)
  ext ℓ'; simp only [mem_spannedLines_iff, Finset.mem_singleton]
  exact ⟨fun ⟨x, hx, y, hy, hxy, hEq⟩ ↦
    hEq.trans (hℓ.eq_affineSpan_pair hxy (hsub hx) (hsub hy)).symm,
    fun hEq ↦ ⟨x₀, hx₀, y₀, hy₀, hx₀y₀,
      hEq.trans (hℓ.eq_affineSpan_pair hx₀y₀ (hsub hx₀) (hsub hy₀))⟩⟩

/-- If `𝒳` has at least `2` points and lies inside an affine line `ℓ`, then every `x ∈ 𝒳` has
`incidentLineCount K 𝒳 x = 1`. -/
theorem incidentLineCount_eq_one_of_subset_isAffineLine {ℓ : AffineSubspace K E} {𝒳 : Finset E}
    (hsub : (𝒳 : Set E) ⊆ ℓ) (hℓ : ℓ.IsAffineLine) (hcard : 2 ≤ 𝒳.card)
    {x : E} (hx : x ∈ 𝒳) : incidentLineCount K 𝒳 x = 1 := by
  classical
  have hxℓ : x ∈ ℓ := hsub hx
  have hinc : incidentSpannedLines K 𝒳 x = {ℓ} := by
    rw [incidentSpannedLines_def, spannedLines_eq_singleton_of_subset_isAffineLine hsub hℓ hcard,
      Finset.filter_singleton]; simp [hxℓ]
  rw [incidentLineCount_def, hinc, Finset.card_singleton]

/-- Collinear collapse for `maxIncidentLines`: if `𝒳` has at least `2` points and lies inside an
affine line `ℓ`, then `maxIncidentLines K 𝒳 = 1`. -/
theorem maxIncidentLines_eq_one_of_subset_isAffineLine {ℓ : AffineSubspace K E} {𝒳 : Finset E}
    (hsub : (𝒳 : Set E) ⊆ ℓ) (hℓ : ℓ.IsAffineLine) (hcard : 2 ≤ 𝒳.card) :
    maxIncidentLines K 𝒳 = 1 := by
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < 𝒳.card)
  refine le_antisymm (maxIncidentLines_le_iff.mpr fun x hx ↦
    (incidentLineCount_eq_one_of_subset_isAffineLine hsub hℓ hcard hx).le) ?_
  rw [← incidentLineCount_eq_one_of_subset_isAffineLine hsub hℓ hcard hx₀]
  exact incidentLineCount_le_maxIncidentLines hx₀

end NonCollinearAndPairs

/-! ### 7. Concrete Planar Benchmark Witnesses -/

section PlanarWitnesses

/-- Non-collinear planar benchmark on `EuclideanSpace ℝ (Fin 2)`: the affine triangle
`{0, e₀, e₁}` has `3` points, is non-collinear over `ℝ`, spans `3` ordinary lines, and has
`incidentLineCount = 2 = maxIncidentLines` at every vertex, making all three vertices ordinary
points. -/
theorem exists_planar_triangle_ordinary_witness :
    ∃ 𝒳 : Finset (EuclideanSpace ℝ (Fin 2)),
      𝒳.card = 3 ∧ ¬ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ∧
        (spannedLines ℝ 𝒳).card = 3 ∧
        (∀ ℓ ∈ spannedLines ℝ 𝒳, ℓ.IsOrdinaryLine 𝒳) ∧
        (∀ x ∈ 𝒳, IsOrdinaryPoint ℝ 𝒳 x) ∧
        maxIncidentLines ℝ 𝒳 = 2 := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have h0e₀ : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e₀ := fun h ↦ by
    simpa [e₀] using congrFun (congrArg WithLp.ofLp h) 0
  have h0e₁ : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e₁ := fun h ↦ by
    simpa [e₁] using congrFun (congrArg WithLp.ofLp h) 1
  have he₀e₁ : e₀ ≠ e₁ := fun h ↦ by
    simpa [e₀, e₁] using congrFun (congrArg WithLp.ofLp h) 0
  let 𝒳 : Finset (EuclideanSpace ℝ (Fin 2)) := {0, e₀, e₁}
  have hcard : 𝒳.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair he₀e₁]; simp [h0e₀, h0e₁]
  have hnc : ¬ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hcol
    have hmem : e₁ ∈ line[ℝ, (0 : EuclideanSpace ℝ (Fin 2)), e₀] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp [𝒳]) (by simp [𝒳]) (by simp [𝒳]) h0e₀
    have hvadd : (e₁ -ᵥ (0 : EuclideanSpace ℝ (Fin 2))) +ᵥ (0 : EuclideanSpace ℝ (Fin 2)) ∈
        line[ℝ, (0 : EuclideanSpace ℝ (Fin 2)), e₀] := by simpa using hmem
    obtain ⟨r, hr⟩ := vadd_left_mem_affineSpan_pair.mp hvadd
    have hr1 := congrFun (congrArg WithLp.ofLp hr) 1; simp [e₀, e₁] at hr1
  have hdeg : ∀ x ∈ 𝒳, incidentLineCount ℝ 𝒳 x = 2 := fun x hx ↦
    le_antisymm (by have := incidentLineCount_le_card_sub_one (K := ℝ) hx; omega)
      (two_le_incidentLineCount_of_not_collinear hnc hx)
  have hord_lines : ∀ ℓ ∈ spannedLines ℝ 𝒳, ℓ.IsOrdinaryLine 𝒳 := by
    intro ℓ hℓ; obtain ⟨hline, h2⟩ := mem_spannedLines_iff_card_filter.mp hℓ
    rw [isOrdinaryLine_iff_card_filter]; refine ⟨hline, le_antisymm ?_ h2⟩
    by_contra hgt
    have heq : 𝒳.filter (· ∈ ℓ) = 𝒳 :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hsub : (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ℓ := fun p hp ↦
      (Finset.mem_filter.mp (heq.symm ▸ hp)).2
    exact hnc (hline.collinear.subset hsub)
  have hcard_lines : (spannedLines ℝ 𝒳).card = 3 := by
    have hsum := card_mul_card_sub_one_eq_sum_spannedLines_filter ℝ 𝒳
    have hrhs : ∑ ℓ ∈ spannedLines ℝ 𝒳,
        (𝒳.filter (· ∈ ℓ)).card * ((𝒳.filter (· ∈ ℓ)).card - 1) =
        2 * (spannedLines ℝ 𝒳).card := by
      calc ∑ ℓ ∈ spannedLines ℝ 𝒳, (𝒳.filter (· ∈ ℓ)).card * ((𝒳.filter (· ∈ ℓ)).card - 1)
            = ∑ _ ∈ spannedLines ℝ 𝒳, 2 := Finset.sum_congr rfl fun ℓ hℓ ↦ by
              rw [(isOrdinaryLine_iff_card_filter.mp (hord_lines ℓ hℓ)).2]
        _ = 2 * (spannedLines ℝ 𝒳).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hcard, hrhs] at hsum; omega
  have hord_pts : ∀ x ∈ 𝒳, IsOrdinaryPoint ℝ 𝒳 x := fun x hx ↦ by
    rw [isOrdinaryPoint_iff_le_two_mul, hcard, hdeg x hx]; exact ⟨hx, by omega⟩
  have hmax : maxIncidentLines ℝ 𝒳 = 2 :=
    le_antisymm (maxIncidentLines_le_iff.mpr fun x hx ↦ (hdeg x hx).le)
      (two_le_maxIncidentLines_of_not_collinear hnc)
  exact ⟨𝒳, hcard, hnc, hcard_lines, hord_lines, hord_pts, hmax⟩

/-- Collinear planar benchmark on `EuclideanSpace ℝ (Fin 2)`: the collinear triple
`{0, e₀, 2 • e₀}` has `3` points, spans only `1` line, has `maxIncidentLines = 1`, and contains
zero ordinary points (confirming that non-collinearity cannot be omitted). -/
theorem exists_planar_collinear_triple_not_ordinaryPoint :
    ∃ 𝒳 : Finset (EuclideanSpace ℝ (Fin 2)),
      𝒳.card = 3 ∧ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ∧
        (spannedLines ℝ 𝒳).card = 1 ∧
        maxIncidentLines ℝ 𝒳 = 1 ∧
        ¬ ∃ x, IsOrdinaryPoint ℝ 𝒳 x := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have h0e₀ : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e₀ := fun h ↦ by
    simpa [e₀] using congrFun (congrArg WithLp.ofLp h) 0
  have h02 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ (2 : ℝ) • e₀ := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [e₀] at h0
  have h12 : e₀ ≠ (2 : ℝ) • e₀ := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [e₀] at h0
  let 𝒳 : Finset (EuclideanSpace ℝ (Fin 2)) := {0, e₀, (2 : ℝ) • e₀}
  have hcard : 𝒳.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h12]; simp [h0e₀, h02]
  let ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := line[ℝ, 0, e₀]
  have hℓ : ℓ.IsAffineLine := isAffineLine_affineSpan_pair h0e₀
  have hsub : (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ℓ := by
    intro p hp
    simp only [𝒳, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact left_mem_affineSpan_pair ℝ 0 e₀
    · exact right_mem_affineSpan_pair ℝ 0 e₀
    · simp [ℓ]
  have hcol : Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) := hℓ.collinear.subset hsub
  have hspan : spannedLines ℝ 𝒳 = {ℓ} :=
    spannedLines_eq_singleton_of_subset_isAffineLine hsub hℓ (by omega)
  have hmax : maxIncidentLines ℝ 𝒳 = 1 :=
    maxIncidentLines_eq_one_of_subset_isAffineLine hsub hℓ (by omega)
  have hno_ord : ¬ ∃ x, IsOrdinaryPoint ℝ 𝒳 x := by
    rintro ⟨x, hx⟩; have hle := hx.ceil_le_maxIncidentLines
    rw [hcard, hmax, nat_ceil_div_two] at hle; omega
  exact ⟨𝒳, hcard, hcol, by rw [hspan, Finset.card_singleton], hmax, hno_ord⟩

end PlanarWitnesses

end AffineSubspace
