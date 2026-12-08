module

public import PaperLib.Analysis.Fourier.SpectralMeasure.Lattice
public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.UniformlyDiscrete
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Uniform Density and Translational Tilings

Uniform asymptotic density for point sets in $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) and
$\mathbb{R}$, positive and negative witnesses, functional translational tilings at level $w$, and
the Kolountzakis–Lagarias density theorem relating tiling level to uniform density and $L^1$ norm.

## Main declarations

- `PaperLib.Analysis.TranslationalTiling.closedCube`, `MeasureTheory.HasUniformDensity`,
  `MeasureTheory.IsUniformlyDistributed`, `MeasureTheory.uniformDensity`: closed cubes $[0, r]^d$
  and uniform density in $\mathbb{R}^d$.
- `MeasureTheory.HasUniformDensityReal`, `MeasureTheory.IsUniformlyDistributedReal`,
  `MeasureTheory.uniformDensityReal`, `MeasureTheory.hasUniformDensity_image_finOne_iff`,
  `MeasureTheory.HasUniformDensityReal.exists_nonempty_Icc`: 1D uniform density and bounded gaps.
- `MeasureTheory.hasUniformDensity_range_zLatticeVec`,
  `MeasureTheory.hasUniformDensityReal_mul_int`,
  `MeasureTheory.not_isUniformlyDistributed_inv_natSucc_single`,
  `MeasureTheory.isUniformlyDiscrete_halfLattice`,
  `MeasureTheory.not_isUniformlyDistributed_halfLattice`: positive and negative witnesses.
- `MeasureTheory.TilesAtLevel`, `MeasureTheory.TilesAtLevelAE`, `MeasureTheory.TilesAtLevelReal`,
  `MeasureTheory.TilesAtLevelAEReal`, `MeasureTheory.hasUniformDensity_of_tilesAtLevelAE`,
  `MeasureTheory.integrable_of_tilesAtLevelAE_of_hasUniformDensity`: translational tiling and
  Kolountzakis–Lagarias theorem.
-/

@[expose] public section
noncomputable section

open Filter Metric Set
open scoped ENNReal Pointwise Topology

/-! ### 1. Closed Cubes and Uniform Density -/

namespace PaperLib.Analysis.TranslationalTiling

open MeasureTheory

/-- The closed axis-aligned cube $[0, r]^d \subset \mathbb{R}^d$. -/
def closedCube (d : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i : Fin d, y i ∈ Set.Icc 0 r}

lemma closedCube_def (d : ℕ) (r : ℝ) :
    closedCube d r = {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, y i ∈ Set.Icc 0 r} := rfl

@[simp, grind =] lemma mem_closedCube_iff {d : ℕ} {r : ℝ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ closedCube d r ↔ ∀ i : Fin d, y i ∈ Set.Icc 0 r := Iff.rfl

/-- `closedCube d r` is Borel measurable. -/
theorem measurableSet_closedCube (d : ℕ) (r : ℝ) : MeasurableSet (closedCube d r) := by
  have hpre : closedCube d r =
      (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Icc 0 r) := by
    ext x; simp only [mem_closedCube_iff, Set.mem_preimage, Set.mem_univ_pi]; rfl
  rw [hpre]; exact ((EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)).isClosed.measurableSet

/-- For $0 \le r$, the Lebesgue measure of $[0, r]^d$ is $r^d$. -/
theorem volume_closedCube {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    volume (closedCube d r) = ENNReal.ofReal (r ^ d) := by
  have hpre : closedCube d r = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Set.Icc 0 r) := by
    ext x; simp only [mem_closedCube_iff, Set.mem_preimage, Set.mem_univ_pi]; rfl
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Icc, ← ENNReal.ofReal_pow hr d]

end PaperLib.Analysis.TranslationalTiling

namespace MeasureTheory

open PaperLib.Analysis.TranslationalTiling

private abbrev finOne (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

private lemma finOne_ext {x y : EuclideanSpace ℝ (Fin 1)} (h : x 0 = y 0) : x = y := by
  ext i; fin_cases i; exact h

private lemma closedCube_mono {d : ℕ} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    closedCube d r₁ ⊆ closedCube d r₂ := fun _ hy i ↦ Set.Icc_subset_Icc_right hr (hy i)

/-- $\Lambda \subseteq \mathbb{R}^d$ has **uniform density** $D$ if every cube $x + [0, r]^d$ meets
$\Lambda$ finitely and $\#(\Lambda \cap (x + [0, r]^d))/r^d \to D$ uniformly in $x$. -/
def HasUniformDensity {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) (D : ℝ) : Prop :=
  ∀ ε > 0, ∃ R > 0, ∀ r ≥ R, ∀ x : EuclideanSpace ℝ (Fin d),
    (Λ ∩ (x +ᵥ closedCube d r)).Finite ∧ |((Λ ∩ (x +ᵥ closedCube d r)).ncard : ℝ) / r ^ d - D| < ε

lemma hasUniformDensity_def {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) (D : ℝ) :
    HasUniformDensity Λ D = (∀ ε > 0, ∃ R > 0, ∀ r ≥ R, ∀ x : EuclideanSpace ℝ (Fin d),
      (Λ ∩ (x +ᵥ closedCube d r)).Finite ∧
        |((Λ ∩ (x +ᵥ closedCube d r)).ncard : ℝ) / r ^ d - D| < ε) := rfl

@[grind =] lemma hasUniformDensity_iff {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ} :
    HasUniformDensity Λ D ↔ ∀ ε > 0, ∃ R > 0, ∀ r ≥ R, ∀ x : EuclideanSpace ℝ (Fin d),
      (Λ ∩ (x +ᵥ closedCube d r)).Finite ∧
        |((Λ ∩ (x +ᵥ closedCube d r)).ncard : ℝ) / r ^ d - D| < ε := Iff.rfl

/-- Uniqueness of uniform density. -/
theorem HasUniformDensity.unique {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))} {D₁ D₂ : ℝ}
    (h₁ : HasUniformDensity Λ D₁) (h₂ : HasUniformDensity Λ D₂) : D₁ = D₂ := by
  refine eq_of_abs_sub_lt_all fun ε hε ↦ ?_
  obtain ⟨R₁, _, h₁'⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨R₂, _, h₂'⟩ := h₂ (ε / 2) (half_pos hε)
  let q := ((Λ ∩ ((0 : EuclideanSpace ℝ (Fin d)) +ᵥ closedCube d (max R₁ R₂))).ncard : ℝ) /
    (max R₁ R₂) ^ d
  have htri : |D₁ - D₂| ≤ |q - D₁| + |q - D₂| := by rw [abs_sub_comm q D₁]; exact abs_sub_le _ _ _
  linarith [(h₁' (max R₁ R₂) (le_max_left R₁ R₂) 0).2, (h₂' (max R₁ R₂) (le_max_right R₁ R₂) 0).2]

/-- Any uniform density is nonnegative. -/
theorem HasUniformDensity.nonneg {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (h : HasUniformDensity Λ D) : 0 ≤ D := by
  by_contra hlt; push Not at hlt
  obtain ⟨R, _, hR'⟩ := h (-D) (neg_pos.mpr hlt)
  have h2 := (hR' R le_rfl 0).2
  have hq : 0 ≤ ((Λ ∩ ((0 : EuclideanSpace ℝ (Fin d)) +ᵥ closedCube d R)).ncard : ℝ) / R ^ d := by
    positivity
  rw [abs_of_nonneg (by linarith)] at h2; linarith

/-- Translation invariance of `HasUniformDensity`. -/
theorem HasUniformDensity.vadd {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (h : HasUniformDensity Λ D) (a : EuclideanSpace ℝ (Fin d)) : HasUniformDensity (a +ᵥ Λ) D :=
  fun ε hε ↦ by
    obtain ⟨R, hR, hR'⟩ := h ε hε; refine ⟨R, hR, fun r hr x ↦ ?_⟩
    have himg : (a +ᵥ Λ) ∩ (x +ᵥ closedCube d r) =
        (fun y ↦ a + y) '' (Λ ∩ ((-a + x) +ᵥ closedCube d r)) := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
        Set.mem_image]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨-a + y, ⟨h1, by convert h2 using 1; abel⟩, add_neg_cancel_left a y⟩,
        fun ⟨z, ⟨h1, h2⟩, hy⟩ ↦ hy ▸ ⟨by simpa using h1, by convert h2 using 1; abel⟩⟩
    rw [himg]; obtain ⟨hfin, hb⟩ := hR' r hr (-a + x)
    exact ⟨hfin.image _, by rw [Set.ncard_image_of_injective _ (add_right_injective a)]; exact hb⟩

@[simp] theorem HasUniformDensity.vadd_iff {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (D : ℝ) :
    HasUniformDensity (a +ᵥ Λ) D ↔ HasUniformDensity Λ D :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd (-a), fun h ↦ h.vadd a⟩

/-- Reflection invariance of `HasUniformDensity`. -/
theorem HasUniformDensity.neg {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (h : HasUniformDensity Λ D) : HasUniformDensity (-Λ) D := fun ε hε ↦ by
  obtain ⟨R, hR, hR'⟩ := h ε hε; refine ⟨R, hR, fun r hr x ↦ ?_⟩
  have himg : (-Λ) ∩ (x +ᵥ closedCube d r) =
      Neg.neg '' (Λ ∩ ((-x - WithLp.toLp 2 (fun _ : Fin d ↦ r)) +ᵥ closedCube d r)) := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_neg, Set.mem_vadd_set_iff_neg_vadd_mem,
      vadd_eq_add, mem_closedCube_iff, PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply,
      Set.mem_image, Set.mem_Icc]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨-y, ⟨h1, fun i ↦ ?_⟩, neg_neg y⟩,
      fun ⟨z, ⟨h1, h2⟩, hy⟩ ↦ hy ▸ ⟨by simpa using h1, fun i ↦ ?_⟩⟩ <;>
    · have hi := h2 i; simp only [PiLp.neg_apply] at hi ⊢; exact ⟨by linarith, by linarith⟩
  rw [himg]; obtain ⟨hfin, hb⟩ := hR' r hr (-x - WithLp.toLp 2 (fun _ : Fin d ↦ r))
  exact ⟨hfin.image _, by rw [Set.ncard_image_of_injective _ neg_injective]; exact hb⟩

@[simp] theorem HasUniformDensity.neg_iff {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) (D : ℝ) :
    HasUniformDensity (-Λ) D ↔ HasUniformDensity Λ D :=
  ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

/-- The empty set has uniform density $0$ in every dimension. -/
@[simp] theorem hasUniformDensity_empty (d : ℕ) :
    HasUniformDensity (∅ : Set (EuclideanSpace ℝ (Fin d))) 0 :=
  fun _ hε ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ ⟨by simp, by simpa using hε⟩⟩

/-- In positive dimension $d \ge 1$, every finite set has uniform density $0$. -/
theorem HasUniformDensity.of_finite {d : ℕ} [NeZero d] {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : Λ.Finite) : HasUniformDensity Λ 0 := fun ε hε ↦ by
  refine ⟨max 1 ((Λ.ncard + 1 : ℝ) / ε), by positivity, fun r hr x ↦ ?_⟩
  have h1r : 1 ≤ r := (le_max_left _ _).trans hr
  have hr_pos : 0 < r := zero_lt_one.trans_le h1r
  have hr_pow : r ≤ r ^ d := by
    simpa using pow_le_pow_right₀ h1r (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  have hlt : (Λ.ncard : ℝ) / r ^ d < ε := by
    rw [div_lt_iff₀ (pow_pos hr_pos d)]
    nlinarith [(div_le_iff₀ hε).mp ((le_max_right _ _).trans hr)]
  refine ⟨hΛ.subset Set.inter_subset_left, ?_⟩; rw [sub_zero, abs_of_nonneg (by positivity)]
  exact (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Set.ncard_le_ncard Set.inter_subset_left hΛ)) (by positivity)).trans_lt hlt

/-- Every set with a uniform density has uniformly bounded point counts in closed unit cubes. -/
theorem HasUniformDensity.exists_ncard_unitCube_le {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    {D : ℝ} (h : HasUniformDensity Λ D) : ∃ K : ℕ, ∀ x : EuclideanSpace ℝ (Fin d),
      (Λ ∩ (x +ᵥ closedCube d 1)).Finite ∧ (Λ ∩ (x +ᵥ closedCube d 1)).ncard ≤ K := by
  obtain ⟨R, _, hR⟩ := h 1 zero_lt_one
  let r₀ : ℝ := max R 1
  have h1_le : 1 ≤ r₀ := le_max_right R 1
  have hsub : ∀ x : EuclideanSpace ℝ (Fin d),
      Λ ∩ (x +ᵥ closedCube d 1) ⊆ Λ ∩ (x +ᵥ closedCube d r₀) := fun _ ↦
    Set.inter_subset_inter_right Λ (Set.vadd_set_mono (closedCube_mono h1_le))
  refine ⟨⌈(D + 1) * r₀ ^ d⌉₊, fun x ↦ ?_⟩
  obtain ⟨hfin, hbound⟩ := hR r₀ (le_max_left R 1) x
  refine ⟨hfin.subset (hsub x), (Nat.cast_le (α := ℝ)).mp ?_⟩
  have hlt : ((Λ ∩ (x +ᵥ closedCube d r₀)).ncard : ℝ) / r₀ ^ d - D < 1 := (abs_lt.mp hbound).2
  rw [sub_lt_iff_lt_add, div_lt_iff₀ (pow_pos (zero_lt_one.trans_le h1_le) d)] at hlt
  exact ((Nat.cast_le.mpr (Set.ncard_le_ncard (hsub x) hfin)).trans (by linarith)).trans
    (Nat.le_ceil _)

/-- Every set admitting a uniform density is countable. -/
theorem HasUniformDensity.countable {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (h : HasUniformDensity Λ D) : Λ.Countable := by
  obtain ⟨_, hK⟩ := h.exists_ncard_unitCube_le
  have huniv : Λ = ⋃ k : Fin d → ℤ, Λ ∩ (zLatticeVec k +ᵥ closedCube d 1) := by
    ext y; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem,
      vadd_eq_add, mem_closedCube_iff, PiLp.add_apply, PiLp.neg_apply, zLatticeVec_apply,
      Set.mem_Icc]
    exact ⟨fun hy ↦ ⟨fun i ↦ ⌊y i⌋, hy, fun i ↦ ⟨by linarith [Int.floor_le (y i)],
      by linarith [Int.lt_floor_add_one (y i)]⟩⟩, fun ⟨_, hy, _⟩ ↦ hy⟩
  rw [huniv]; exact Set.countable_iUnion fun k ↦ (hK (zLatticeVec k)).1.countable

/-- $\Lambda \subseteq \mathbb{R}^d$ is **uniformly distributed** if it has a uniform density. -/
def IsUniformlyDistributed {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ D : ℝ, HasUniformDensity Λ D

lemma isUniformlyDistributed_def {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsUniformlyDistributed Λ = ∃ D : ℝ, HasUniformDensity Λ D := rfl

@[grind =] lemma isUniformlyDistributed_iff {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsUniformlyDistributed Λ ↔ ∃ D : ℝ, HasUniformDensity Λ D := Iff.rfl

/-- The uniform density of $\Lambda \subseteq \mathbb{R}^d$, defaulting to $0$. -/
noncomputable def uniformDensity {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) : ℝ := by
  classical exact if h : IsUniformlyDistributed Λ then h.choose else 0

lemma uniformDensity_def {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) : uniformDensity Λ = by
    classical exact if h : IsUniformlyDistributed Λ then h.choose else 0 := rfl

private lemma uniformDensity_eq_zero_of_not {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : ¬ IsUniformlyDistributed Λ) : uniformDensity Λ = 0 := by
  rw [uniformDensity_def]; split_ifs; rfl

/-- If `HasUniformDensity Λ D`, then `uniformDensity Λ = D`. -/
theorem HasUniformDensity.uniformDensity_eq {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (h : HasUniformDensity Λ D) : uniformDensity Λ = D := by
  rw [uniformDensity_def]; split_ifs with hud
  · exact hud.choose_spec.unique h
  · exact (hud ⟨D, h⟩).elim

/-- If `IsUniformlyDistributed Λ`, then `HasUniformDensity Λ (uniformDensity Λ)`. -/
theorem IsUniformlyDistributed.hasUniformDensity_uniformDensity {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (h : IsUniformlyDistributed Λ) :
    HasUniformDensity Λ (uniformDensity Λ) := h.choose_spec.uniformDensity_eq ▸ h.choose_spec

/-- `uniformDensity Λ` is always nonnegative. -/
theorem uniformDensity_nonneg {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ uniformDensity Λ := by
  by_cases h : IsUniformlyDistributed Λ
  · exact h.hasUniformDensity_uniformDensity.nonneg
  · rw [uniformDensity_eq_zero_of_not h]

@[simp] theorem isUniformlyDistributed_vadd_iff {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsUniformlyDistributed (a +ᵥ Λ) ↔ IsUniformlyDistributed Λ :=
  exists_congr fun D ↦ HasUniformDensity.vadd_iff a Λ D

@[simp] theorem uniformDensity_vadd {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) : uniformDensity (a +ᵥ Λ) = uniformDensity Λ := by
  by_cases h : IsUniformlyDistributed Λ
  · exact (h.hasUniformDensity_uniformDensity.vadd a).uniformDensity_eq
  · rw [uniformDensity_eq_zero_of_not h,
      uniformDensity_eq_zero_of_not (by rwa [isUniformlyDistributed_vadd_iff])]

@[simp] theorem isUniformlyDistributed_neg_iff {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsUniformlyDistributed (-Λ) ↔ IsUniformlyDistributed Λ :=
  exists_congr fun D ↦ HasUniformDensity.neg_iff Λ D

@[simp] theorem uniformDensity_neg {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    uniformDensity (-Λ) = uniformDensity Λ := by
  by_cases h : IsUniformlyDistributed Λ
  · exact h.hasUniformDensity_uniformDensity.neg.uniformDensity_eq
  · rw [uniformDensity_eq_zero_of_not h,
      uniformDensity_eq_zero_of_not (by rwa [isUniformlyDistributed_neg_iff])]

@[simp] theorem uniformDensity_empty (d : ℕ) :
    uniformDensity (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
  (hasUniformDensity_empty d).uniformDensity_eq

/-- $\Lambda \subseteq \mathbb{R}$ has **uniform density** $D$ if every $[x, x + r]$ meets $\Lambda$
finitely and $\#(\Lambda \cap [x, x + r])/r \to D$ uniformly in $x \in \mathbb{R}$. -/
def HasUniformDensityReal (Λ : Set ℝ) (D : ℝ) : Prop :=
  ∀ ε > 0, ∃ R > 0, ∀ r ≥ R, ∀ x : ℝ,
    (Λ ∩ Set.Icc x (x + r)).Finite ∧ |((Λ ∩ Set.Icc x (x + r)).ncard : ℝ) / r - D| < ε

lemma hasUniformDensityReal_def (Λ : Set ℝ) (D : ℝ) :
    HasUniformDensityReal Λ D = (∀ ε > 0, ∃ R > 0, ∀ r ≥ R, ∀ x : ℝ,
      (Λ ∩ Set.Icc x (x + r)).Finite ∧ |((Λ ∩ Set.Icc x (x + r)).ncard : ℝ) / r - D| < ε) := rfl

@[grind =] lemma hasUniformDensityReal_iff {Λ : Set ℝ} {D : ℝ} :
    HasUniformDensityReal Λ D ↔ ∀ ε > 0, ∃ R > 0, ∀ r ≥ R, ∀ x : ℝ,
      (Λ ∩ Set.Icc x (x + r)).Finite ∧ |((Λ ∩ Set.Icc x (x + r)).ncard : ℝ) / r - D| < ε := Iff.rfl

/-- $\Lambda \subseteq \mathbb{R}$ is **uniformly distributed** if it has a uniform density. -/
def IsUniformlyDistributedReal (Λ : Set ℝ) : Prop := ∃ D : ℝ, HasUniformDensityReal Λ D

lemma isUniformlyDistributedReal_def (Λ : Set ℝ) :
    IsUniformlyDistributedReal Λ = ∃ D : ℝ, HasUniformDensityReal Λ D := rfl

@[simp, grind =] lemma isUniformlyDistributedReal_iff {Λ : Set ℝ} :
    IsUniformlyDistributedReal Λ ↔ ∃ D : ℝ, HasUniformDensityReal Λ D := Iff.rfl

/-- The uniform density of $\Lambda \subseteq \mathbb{R}$, defaulting to $0$. -/
noncomputable def uniformDensityReal (Λ : Set ℝ) : ℝ := by
  classical exact if h : IsUniformlyDistributedReal Λ then h.choose else 0

lemma uniformDensityReal_def (Λ : Set ℝ) : uniformDensityReal Λ = by
    classical exact if h : IsUniformlyDistributedReal Λ then h.choose else 0 := rfl

private lemma uniformDensityReal_eq_zero_of_not {Λ : Set ℝ} (h : ¬ IsUniformlyDistributedReal Λ) :
    uniformDensityReal Λ = 0 := by rw [uniformDensityReal_def]; split_ifs; rfl

private lemma finOne_injective : Function.Injective finOne :=
  fun _ _ h ↦ congrArg (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) h

private lemma image_finOne_inter_Icc (Λ : Set ℝ) (x r : ℝ) :
    finOne '' (Λ ∩ Set.Icc x (x + r)) = (finOne '' Λ) ∩ (finOne x +ᵥ closedCube 1 r) := by
  ext y; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_Icc,
    Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_closedCube_iff, PiLp.add_apply,
    PiLp.neg_apply, Fin.forall_fin_one]
  refine ⟨fun ⟨t, ⟨h1, h2, h3⟩, hy⟩ ↦ ?_, fun ⟨⟨t, h1, hy⟩, h2, h3⟩ ↦ ?_⟩ <;> subst hy
  · exact ⟨⟨t, h1, rfl⟩, by linarith, by linarith⟩
  · exact ⟨t, ⟨h1, by linarith, by linarith⟩, rfl⟩

/-- Equivalence between `HasUniformDensity` in dimension $1$ and `HasUniformDensityReal`. -/
theorem hasUniformDensity_image_finOne_iff (Λ : Set ℝ) (D : ℝ) :
    HasUniformDensity ((fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) '' Λ) D ↔
      HasUniformDensityReal Λ D := by
  simp only [hasUniformDensity_iff, hasUniformDensityReal_iff, pow_one]
  refine forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun r _ ↦ ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx := h (finOne x); rw [← image_finOne_inter_Icc] at hx
    exact ⟨hx.1.of_finite_image finOne_injective.injOn, by
      simpa [Set.ncard_image_of_injective _ finOne_injective] using hx.2⟩
  · rw [finOne_ext (x := x) (y := finOne (x 0)) rfl, ← image_finOne_inter_Icc]
    obtain ⟨hfin, hb⟩ := h (x 0)
    exact ⟨hfin.image _, by simpa [Set.ncard_image_of_injective _ finOne_injective] using hb⟩

/-- Equivalence between $d = 1$ `IsUniformlyDistributed` and `IsUniformlyDistributedReal`. -/
theorem isUniformlyDistributed_image_finOne_iff (Λ : Set ℝ) :
    IsUniformlyDistributed ((fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) '' Λ) ↔
      IsUniformlyDistributedReal Λ := exists_congr fun D ↦ hasUniformDensity_image_finOne_iff Λ D

/-- Equivalence between `HasUniformDensity` on $\mathbb{R}^1$ and `HasUniformDensityReal`. -/
theorem hasUniformDensity_finOne_iff (Λ : Set (EuclideanSpace ℝ (Fin 1))) (D : ℝ) :
    HasUniformDensity Λ D ↔
      HasUniformDensityReal ((fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) '' Λ) D := by
  have himg : finOne '' ((fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) '' Λ) = Λ := by
    ext y; simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ by convert hx using 1; rw [← hy]; exact finOne_ext rfl,
      fun hy ↦ ⟨y 0, ⟨y, hy, rfl⟩, finOne_ext rfl⟩⟩
  rw [← hasUniformDensity_image_finOne_iff, himg]

/-- Uniqueness of uniform density on $\mathbb{R}$. -/
theorem HasUniformDensityReal.unique {Λ : Set ℝ} {D₁ D₂ : ℝ}
    (h₁ : HasUniformDensityReal Λ D₁) (h₂ : HasUniformDensityReal Λ D₂) : D₁ = D₂ :=
  ((hasUniformDensity_image_finOne_iff Λ D₁).mpr h₁).unique
    ((hasUniformDensity_image_finOne_iff Λ D₂).mpr h₂)

/-- Any uniform density on $\mathbb{R}$ is nonnegative. -/
theorem HasUniformDensityReal.nonneg {Λ : Set ℝ} {D : ℝ} (h : HasUniformDensityReal Λ D) :
    0 ≤ D := ((hasUniformDensity_image_finOne_iff Λ D).mpr h).nonneg

/-- Every set admitting a uniform density on $\mathbb{R}$ is countable. -/
theorem HasUniformDensityReal.countable {Λ : Set ℝ} {D : ℝ} (h : HasUniformDensityReal Λ D) :
    Λ.Countable := by
  have : Countable ↥(finOne '' Λ) :=
    ((hasUniformDensity_image_finOne_iff Λ D).mpr h).countable.to_subtype
  exact Set.countable_coe_iff.mp (Function.Injective.countable (α := Λ) (β := ↥(finOne '' Λ))
    (f := fun x ↦ ⟨_, x.1, x.2, rfl⟩) fun _ _ hxy ↦
      Subtype.ext (finOne_injective (congrArg Subtype.val hxy)))

/-- If `HasUniformDensityReal Λ D`, then `uniformDensityReal Λ = D`. -/
theorem HasUniformDensityReal.uniformDensityReal_eq {Λ : Set ℝ} {D : ℝ}
    (h : HasUniformDensityReal Λ D) : uniformDensityReal Λ = D := by
  rw [uniformDensityReal_def]; split_ifs with hud
  · exact hud.choose_spec.unique h
  · exact (hud ⟨D, h⟩).elim

/-- If `IsUniformlyDistributedReal Λ`, then `HasUniformDensityReal Λ (uniformDensityReal Λ)`. -/
theorem IsUniformlyDistributedReal.hasUniformDensityReal_uniformDensityReal {Λ : Set ℝ}
    (h : IsUniformlyDistributedReal Λ) : HasUniformDensityReal Λ (uniformDensityReal Λ) :=
  h.choose_spec.uniformDensityReal_eq ▸ h.choose_spec

/-- `uniformDensityReal Λ` is always nonnegative. -/
theorem uniformDensityReal_nonneg (Λ : Set ℝ) : 0 ≤ uniformDensityReal Λ := by
  by_cases h : IsUniformlyDistributedReal Λ
  · exact h.hasUniformDensityReal_uniformDensityReal.nonneg
  · rw [uniformDensityReal_eq_zero_of_not h]

/-- Compatibility of `uniformDensity` in dimension $1$ with `uniformDensityReal`. -/
theorem uniformDensity_image_finOne (Λ : Set ℝ) :
    uniformDensity ((fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) '' Λ) =
      uniformDensityReal Λ := by
  by_cases h : IsUniformlyDistributedReal Λ
  · exact ((hasUniformDensity_image_finOne_iff Λ (uniformDensityReal Λ)).mpr
      h.hasUniformDensityReal_uniformDensityReal).uniformDensity_eq
  · rw [uniformDensity_eq_zero_of_not (by rwa [isUniformlyDistributed_image_finOne_iff]),
      uniformDensityReal_eq_zero_of_not h]

@[simp] theorem hasUniformDensityReal_empty : HasUniformDensityReal (∅ : Set ℝ) 0 :=
  (hasUniformDensity_image_finOne_iff ∅ 0).mp (by simp)

@[simp] theorem uniformDensityReal_empty : uniformDensityReal (∅ : Set ℝ) = 0 :=
  hasUniformDensityReal_empty.uniformDensityReal_eq

/-- Every finite subset of $\mathbb{R}$ has uniform density $0$. -/
theorem HasUniformDensityReal.of_finite {Λ : Set ℝ} (hΛ : Λ.Finite) : HasUniformDensityReal Λ 0 :=
  (hasUniformDensity_image_finOne_iff Λ 0).mp (HasUniformDensity.of_finite (hΛ.image _))

/-- If $\Lambda \subseteq \mathbb{R}$ has uniform density $D > 0$, then every $[x, x + L]$ meets
$\Lambda$ for a uniform $L > 0$. -/
theorem HasUniformDensityReal.exists_nonempty_Icc {Λ : Set ℝ} {D : ℝ}
    (h : HasUniformDensityReal Λ D) (hD : 0 < D) :
    ∃ L > 0, ∀ x : ℝ, (Λ ∩ Set.Icc x (x + L)).Nonempty := by
  obtain ⟨L, hL, hL'⟩ := h (D / 2) (half_pos hD)
  refine ⟨L, hL, fun x ↦ Set.nonempty_of_ncard_ne_zero fun h0 ↦ ?_⟩
  have hlt := (abs_lt.mp (hL' L le_rfl x).2).1; rw [h0, Nat.cast_zero, zero_div] at hlt; linarith

/-- Bounded gaps for uniformly distributed subsets of $\mathbb{R}$ with positive density. -/
theorem IsUniformlyDistributedReal.exists_nonempty_Icc {Λ : Set ℝ}
    (h : IsUniformlyDistributedReal Λ) (hD : 0 < uniformDensityReal Λ) :
    ∃ L > 0, ∀ x : ℝ, (Λ ∩ Set.Icc x (x + L)).Nonempty :=
  h.hasUniformDensityReal_uniformDensityReal.exists_nonempty_Icc hD

/-! ### 2. Positive and Negative Witnesses -/

private lemma tendsto_one_add_div_pow (c : ℝ) (d : ℕ) :
    Tendsto (fun r : ℝ ↦ (1 + c / r) ^ d) atTop (𝓝 1) := by
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_const_nhds.div_atTop tendsto_id)).pow d

private lemma add_pow_eq_mul_one_add_div_pow {r : ℝ} (hr : r ≠ 0) (c : ℝ) (d : ℕ) :
    (r + c) ^ d = r ^ d * (1 + c / r) ^ d := by
  rw [show r + c = r * (1 + c / r) by field_simp [hr], mul_pow]

/-- Positive witness: $\mathbb{Z}^d \subset \mathbb{R}^d$ has uniform density $1$. -/
theorem hasUniformDensity_range_zLatticeVec (d : ℕ) :
    HasUniformDensity (Set.range (zLatticeVec (d := d))) 1 := fun ε hε ↦ by
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
    ((tendsto_one_add_div_pow (-1) d).eventually (Ioi_mem_nhds (by linarith : 1 - ε < 1)))
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp
    ((tendsto_one_add_div_pow 1 d).eventually (Iio_mem_nhds (by linarith : 1 < 1 + ε)))
  refine ⟨max 1 (max R₁ R₂), by positivity, fun r hr x ↦ ?_⟩
  have h1r : 1 ≤ r := (le_max_left _ _).trans hr
  have hr_pos : 0 < r := zero_lt_one.trans_le h1r
  let B : Finset (Fin d → ℤ) := Fintype.piFinset fun i : Fin d ↦ Finset.Icc ⌈x i⌉ ⌊x i + r⌋
  have himg : Set.range (zLatticeVec (d := d)) ∩ (x +ᵥ closedCube d r) =
      zLatticeVec '' (B : Set (Fin d → ℤ)) := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_vadd_set_iff_neg_vadd_mem,
      vadd_eq_add, mem_closedCube_iff, PiLp.add_apply, PiLp.neg_apply, Set.mem_Icc, Set.mem_image,
      Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc, B]
    refine ⟨fun ⟨⟨k, hy⟩, hk⟩ ↦ ?_, fun ⟨k, hk, hy⟩ ↦ ?_⟩ <;> subst hy
    · refine ⟨k, fun i ↦ ?_, rfl⟩; have hi := hk i; rw [zLatticeVec_apply] at hi
      exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
    · refine ⟨⟨k, rfl⟩, fun i ↦ ?_⟩; have hi := hk i; rw [zLatticeVec_apply]
      exact ⟨by linarith [Int.le_ceil (x i), (Int.cast_le (R := ℝ)).mpr hi.1],
        by linarith [Int.floor_le (x i + r), (Int.cast_le (R := ℝ)).mpr hi.2]⟩
  rw [himg]; refine ⟨B.finite_toSet.image _, ?_⟩
  rw [Set.ncard_image_of_injective _ (zLatticeVec_injective d), Set.ncard_coe_finset,
    Fintype.card_piFinset, Nat.cast_prod]
  have hcoord : ∀ i : Fin d, r - 1 ≤ (((Finset.Icc ⌈x i⌉ ⌊x i + r⌋).card : ℕ) : ℝ) ∧
      (((Finset.Icc ⌈x i⌉ ⌊x i + r⌋).card : ℕ) : ℝ) ≤ r + 1 := fun i ↦ by
    have hle : ⌈x i⌉ ≤ ⌊x i + r⌋ + 1 := by
      rw [← Int.cast_le (R := ℝ)]; push_cast
      linarith [Int.ceil_lt_add_one (x i), Int.sub_one_lt_floor (x i + r)]
    have hc : (((Finset.Icc ⌈x i⌉ ⌊x i + r⌋).card : ℕ) : ℝ) = (⌊x i + r⌋ : ℝ) + 1 - (⌈x i⌉ : ℝ) :=
      by exact_mod_cast Int.card_Icc_of_le ⌈x i⌉ ⌊x i + r⌋ hle
    rw [hc]; exact ⟨by linarith [Int.ceil_lt_add_one (x i), Int.sub_one_lt_floor (x i + r)],
      by linarith [Int.le_ceil (x i), Int.floor_le (x i + r)]⟩
  have hnn_r1 : 0 ≤ r - 1 := sub_nonneg.mpr h1r
  have hr_pow : 0 < r ^ d := pow_pos hr_pos d
  have hdiv_low : (1 + (-1 : ℝ) / r) ^ d ≤
      (∏ i : Fin d, (((Finset.Icc ⌈x i⌉ ⌊x i + r⌋).card : ℕ) : ℝ)) / r ^ d := by
    rw [le_div_iff₀ hr_pow, mul_comm, ← add_pow_eq_mul_one_add_div_pow hr_pos.ne']
    have hp : (∏ _ : Fin d, (r - 1)) ≤
        ∏ i : Fin d, (((Finset.Icc ⌈x i⌉ ⌊x i + r⌋).card : ℕ) : ℝ) := by
      gcongr with i; exact (hcoord i).1
    simpa [sub_eq_add_neg] using hp
  have hdiv_upp : (∏ i : Fin d, (((Finset.Icc ⌈x i⌉ ⌊x i + r⌋).card : ℕ) : ℝ)) / r ^ d ≤
      (1 + (1 : ℝ) / r) ^ d := by
    rw [div_le_iff₀ hr_pow, mul_comm, ← add_pow_eq_mul_one_add_div_pow hr_pos.ne']
    have hp : (∏ i : Fin d, (((Finset.Icc ⌈x i⌉ ⌊x i + r⌋).card : ℕ) : ℝ)) ≤
        ∏ _ : Fin d, (r + 1) := by gcongr with i; exact (hcoord i).2
    simpa using hp
  exact abs_lt.mpr ⟨by linarith [hR₁ r ((le_max_left R₁ R₂).trans ((le_max_right _ _).trans hr))],
    by linarith [hR₂ r ((le_max_right R₁ R₂).trans ((le_max_right _ _).trans hr))]⟩

/-- The integer lattice $\mathbb{Z}^d \subset \mathbb{R}^d$ is uniformly distributed. -/
theorem isUniformlyDistributed_range_zLatticeVec (d : ℕ) :
    IsUniformlyDistributed (Set.range (zLatticeVec (d := d))) :=
  ⟨1, hasUniformDensity_range_zLatticeVec d⟩

@[simp] theorem uniformDensity_range_zLatticeVec (d : ℕ) :
    uniformDensity (Set.range (zLatticeVec (d := d))) = 1 :=
  (hasUniformDensity_range_zLatticeVec d).uniformDensity_eq

/-- Positive witness on $\mathbb{R}$: for $a > 0$, $a \mathbb{Z}$ has uniform density $a^{-1}$. -/
theorem hasUniformDensityReal_mul_int {a : ℝ} (ha : 0 < a) :
    HasUniformDensityReal {x : ℝ | ∃ k : ℤ, x = a * k} a⁻¹ := fun ε hε ↦ by
  refine ⟨max a (2 / ε), by positivity, fun r hr x ↦ ?_⟩
  have har : a ≤ r := (le_max_left _ _).trans hr
  have hr_pos : 0 < r := ha.trans_le har
  let B : Finset ℤ := Finset.Icc ⌈x / a⌉ ⌊(x + r) / a⌋
  have himg : {y : ℝ | ∃ k : ℤ, y = a * k} ∩ Set.Icc x (x + r) =
      (fun k : ℤ ↦ a * k) '' (B : Set ℤ) := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_image,
      Finset.mem_coe, Finset.mem_Icc, B]
    refine ⟨fun ⟨⟨k, hy⟩, hxk, hxr⟩ ↦ ?_, fun ⟨k, hk, hy⟩ ↦ ?_⟩ <;> subst hy
    · exact ⟨k, ⟨Int.ceil_le.mpr ((div_le_iff₀' ha).mpr hxk),
        Int.le_floor.mpr ((le_div_iff₀' ha).mpr hxr)⟩, rfl⟩
    · exact ⟨⟨k, rfl⟩, (div_le_iff₀' ha).mp (Int.ceil_le.mp hk.1),
        (le_div_iff₀' ha).mp (Int.le_floor.mp hk.2)⟩
  rw [himg]; refine ⟨B.finite_toSet.image _, ?_⟩
  rw [Set.ncard_image_of_injective _ (fun _ _ h ↦ Int.cast_injective (mul_left_cancel₀ ha.ne' h)),
    Set.ncard_coe_finset]
  have hxr : (x + r) / a = x / a + r / a := by ring
  have hle : ⌈x / a⌉ ≤ ⌊(x + r) / a⌋ + 1 := by
    rw [← Int.cast_le (R := ℝ)]; push_cast
    linarith [Int.ceil_lt_add_one (x / a), Int.sub_one_lt_floor ((x + r) / a),
      (one_le_div ha).mpr har]
  have hc : ((B.card : ℕ) : ℝ) = (⌊(x + r) / a⌋ : ℝ) + 1 - (⌈x / a⌉ : ℝ) := by
    exact_mod_cast Int.card_Icc_of_le ⌈x / a⌉ ⌊(x + r) / a⌋ hle
  rw [hc]
  have hdiv_low : a⁻¹ - 1 / r ≤ ((⌊(x + r) / a⌋ : ℝ) + 1 - (⌈x / a⌉ : ℝ)) / r := by
    rw [show a⁻¹ - 1 / r = (r / a - 1) / r by field_simp [ha.ne', hr_pos.ne']]
    exact div_le_div_of_nonneg_right
      (by linarith [Int.ceil_lt_add_one (x / a), Int.sub_one_lt_floor ((x + r) / a)]) hr_pos.le
  have hdiv_upp : ((⌊(x + r) / a⌋ : ℝ) + 1 - (⌈x / a⌉ : ℝ)) / r ≤ a⁻¹ + 1 / r := by
    rw [show a⁻¹ + 1 / r = (r / a + 1) / r by field_simp [ha.ne', hr_pos.ne']]
    exact div_le_div_of_nonneg_right
      (by linarith [Int.le_ceil (x / a), Int.floor_le ((x + r) / a)]) hr_pos.le
  have h1r : 1 / r < ε := by
    rw [div_lt_iff₀ hr_pos]; nlinarith [(div_le_iff₀ hε).mp ((le_max_right _ _).trans hr)]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- For $a > 0$, $a \mathbb{Z} \subset \mathbb{R}$ is uniformly distributed. -/
theorem isUniformlyDistributedReal_mul_int {a : ℝ} (ha : 0 < a) :
    IsUniformlyDistributedReal {x : ℝ | ∃ k : ℤ, x = a * k} :=
  ⟨a⁻¹, hasUniformDensityReal_mul_int ha⟩

@[simp] theorem uniformDensityReal_mul_int {a : ℝ} (ha : 0 < a) :
    uniformDensityReal {x : ℝ | ∃ k : ℤ, x = a * k} = a⁻¹ :=
  (hasUniformDensityReal_mul_int ha).uniformDensityReal_eq

private lemma not_isUniformlyDistributed_of_infinite_inter_closedCube {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hinf : (Λ ∩ (x +ᵥ closedCube d r)).Infinite) : ¬ IsUniformlyDistributed Λ := fun ⟨_, hD⟩ ↦ by
  obtain ⟨R, _, hR⟩ := hD 1 zero_lt_one
  exact hinf ((hR (max R r) (le_max_left R r) x).1.subset
    (Set.inter_subset_inter_right Λ (Set.vadd_set_mono (closedCube_mono (le_max_right R r)))))

/-- Negative witness in $d \ge 1$: $\{(n + 1)^{-1} e_0\}$ is not uniformly distributed. -/
theorem not_isUniformlyDistributed_inv_natSucc_single (d : ℕ) [NeZero d] :
    ¬ IsUniformlyDistributed
      {x : EuclideanSpace ℝ (Fin d) | ∃ n : ℕ, x = EuclideanSpace.single 0 ((n + 1 : ℝ)⁻¹)} := by
  refine not_isUniformlyDistributed_of_infinite_inter_closedCube (x := 0) (r := 1)
    (Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ (EuclideanSpace.single (0 : Fin d) ((n + 1 : ℝ)⁻¹))) (fun m n hmn ↦ ?_)
      fun n ↦ ⟨⟨n, rfl⟩, ?_⟩)
  · have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin d) ↦ y 0) hmn
    simp only [EuclideanSpace.single, PiLp.single_apply] at h0
    exact_mod_cast add_right_cancel (inv_injective h0)
  · simp only [zero_vadd, mem_closedCube_iff, Set.mem_Icc]; intro i; by_cases hi : i = 0
    · subst hi; simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte]
      exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    · simp [EuclideanSpace.single, hi]

/-- Negative witness on $\mathbb{R}$: $\{(n + 1)^{-1}\}$ is not uniformly distributed. -/
theorem not_isUniformlyDistributedReal_inv_natSucc :
    ¬ IsUniformlyDistributedReal {x : ℝ | ∃ n : ℕ, x = (n + 1 : ℝ)⁻¹} := by
  rw [← isUniformlyDistributed_image_finOne_iff]
  have himg : finOne '' {x : ℝ | ∃ n : ℕ, x = (n + 1 : ℝ)⁻¹} =
      {x : EuclideanSpace ℝ (Fin 1) | ∃ n : ℕ, x = EuclideanSpace.single 0 ((n + 1 : ℝ)⁻¹)} := by
    ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨t, ⟨n, ht⟩, hy⟩ ↦ ?_, fun ⟨n, hy⟩ ↦ ?_⟩
    · subst hy ht; exact ⟨n, finOne_ext (by simp [EuclideanSpace.single])⟩
    · subst hy; exact ⟨(n + 1 : ℝ)⁻¹, ⟨n, rfl⟩, finOne_ext (by simp [EuclideanSpace.single])⟩
  rw [himg]; exact not_isUniformlyDistributed_inv_natSucc_single 1

/-- Negative witness in $d \ge 1$: the half-lattice $\{x \in \mathbb{Z}^d : x_0 \ge 0\}$ is
uniformly discrete. -/
theorem isUniformlyDiscrete_halfLattice (d : ℕ) [NeZero d] :
    Metric.IsUniformlyDiscrete
      ({x : EuclideanSpace ℝ (Fin d) | 0 ≤ x 0} ∩ Set.range (zLatticeVec (d := d))) := by
  have hz : Metric.IsUniformlyDiscrete (Set.range (zLatticeVec (d := d))) := by
    refine ⟨1, zero_lt_one, fun _ ⟨k₁, hk₁⟩ _ ⟨k₂, hk₂⟩ hne ↦ ?_⟩; subst hk₁ hk₂
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h ↦ hne (congrArg zLatticeVec h))
    have h1 : (1 : ℝ) ≤ |(k₁ i : ℝ) - (k₂ i : ℝ)| := by
      rw [← Int.cast_sub, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
    exact h1.trans (by rw [dist_eq_norm, ← Real.norm_eq_abs]; simpa [PiLp.sub_apply,
      zLatticeVec_apply] using PiLp.norm_apply_le (zLatticeVec k₁ - zLatticeVec k₂) i)
  exact hz.subset Set.inter_subset_right

/-- The half-lattice $\{x \in \mathbb{Z}^d : x_0 \ge 0\}$ is not uniformly distributed. -/
theorem not_isUniformlyDistributed_halfLattice (d : ℕ) [NeZero d] :
    ¬ IsUniformlyDistributed
      ({x : EuclideanSpace ℝ (Fin d) | 0 ≤ x 0} ∩ Set.range (zLatticeVec (d := d))) := by
  rintro ⟨D, hD⟩
  obtain ⟨R₁, _, hR₁⟩ := hD (1 / 3) (by norm_num)
  obtain ⟨R₂, _, hR₂⟩ := hasUniformDensity_range_zLatticeVec d (1 / 3) (by norm_num)
  let r : ℝ := max 1 (max R₁ R₂)
  have hrR₁ : R₁ ≤ r := (le_max_left R₁ R₂).trans (le_max_right _ _)
  have hrR₂ : R₂ ≤ r := (le_max_right R₁ R₂).trans (le_max_right _ _)
  let Λ := {x : EuclideanSpace ℝ (Fin d) | 0 ≤ x 0} ∩ Set.range (zLatticeVec (d := d))
  have hempty : Λ ∩ ((EuclideanSpace.single (0 : Fin d) (-(r + 1))) +ᵥ closedCube d r) = ∅ := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_vadd_set_iff_neg_vadd_mem,
      vadd_eq_add, mem_closedCube_iff, PiLp.add_apply, PiLp.neg_apply, Set.mem_Icc,
      Set.mem_empty_iff_false, iff_false, not_and, Λ]
    rintro ⟨hy0, _⟩ hc; have hc0 := hc 0
    simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte] at hc0; linarith
  have hD0 : |D| < 1 / 3 := by
    have hneg := (hR₁ r hrR₁ (EuclideanSpace.single (0 : Fin d) (-(r + 1)))).2
    rw [hempty] at hneg; simpa using hneg
  have hpos_eq : Λ ∩ ((0 : EuclideanSpace ℝ (Fin d)) +ᵥ closedCube d r) =
      Set.range (zLatticeVec (d := d)) ∩ ((0 : EuclideanSpace ℝ (Fin d)) +ᵥ closedCube d r) := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, zero_vadd, mem_closedCube_iff,
      Set.mem_Icc, Λ]
    exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨(h2 0).1, h1⟩, h2⟩⟩
  let q := ((Set.range (zLatticeVec (d := d)) ∩
      ((0 : EuclideanSpace ℝ (Fin d)) +ᵥ closedCube d r)).ncard : ℝ) / r ^ d
  have hD1 : |q - D| < 1 / 3 := by have hp := (hR₁ r hrR₁ 0).2; rwa [hpos_eq] at hp
  have hZ1 : |q - 1| < 1 / 3 := (hR₂ r hrR₂ 0).2
  have htri1 : |1 - D| ≤ |q - 1| + |q - D| := by rw [abs_sub_comm q 1]; exact abs_sub_le _ _ _
  have htri2 : |(1 : ℝ) - 0| ≤ |1 - D| + |D - 0| := abs_sub_le 1 D 0
  rw [sub_zero] at htri2; norm_num at htri2; linarith

/-! ### 3. Functional Translational Tiling and Kolountzakis–Lagarias Theorem -/

/-- $H : \mathbb{R}^d \to \mathbb{R}$ **tiles $\mathbb{R}^d$ at level $w$** along $S$. -/
def TilesAtLevel {d : ℕ} (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) (w : ℝ) : Prop :=
  ∀ ξ : EuclideanSpace ℝ (Fin d), Summable (fun s : S ↦ H (ξ - s.1)) ∧ (∑' s : S, H (ξ - s.1)) = w

lemma tilesAtLevel_def {d : ℕ} (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) (w : ℝ) : TilesAtLevel H S w =
      ∀ ξ : EuclideanSpace ℝ (Fin d),
        Summable (fun s : S ↦ H (ξ - s.1)) ∧ (∑' s : S, H (ξ - s.1)) = w := rfl

@[simp, grind =] lemma tilesAtLevel_iff {d : ℕ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {w : ℝ} : TilesAtLevel H S w ↔
      ∀ ξ : EuclideanSpace ℝ (Fin d),
        Summable (fun s : S ↦ H (ξ - s.1)) ∧ (∑' s : S, H (ξ - s.1)) = w := Iff.rfl

/-- $H : \mathbb{R}^d \to \mathbb{R}$ **tiles $\mathbb{R}^d$ a.e. at level $w$** along $S$. -/
def TilesAtLevelAE {d : ℕ} (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) (w : ℝ) : Prop :=
  ∀ᵐ ξ ∂volume, Summable (fun s : S ↦ H (ξ - s.1)) ∧ (∑' s : S, H (ξ - s.1)) = w

lemma tilesAtLevelAE_def {d : ℕ} (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) (w : ℝ) : TilesAtLevelAE H S w =
      ∀ᵐ ξ ∂volume, Summable (fun s : S ↦ H (ξ - s.1)) ∧ (∑' s : S, H (ξ - s.1)) = w := rfl

@[simp, grind =] lemma tilesAtLevelAE_iff {d : ℕ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {w : ℝ} : TilesAtLevelAE H S w ↔
      ∀ᵐ ξ ∂volume, Summable (fun s : S ↦ H (ξ - s.1)) ∧ (∑' s : S, H (ξ - s.1)) = w := Iff.rfl

/-- Pointwise tiling at level $w$ implies almost-everywhere tiling at level $w$. -/
theorem TilesAtLevel.tilesAtLevelAE {d : ℕ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {w : ℝ} (h : TilesAtLevel H S w) :
    TilesAtLevelAE H S w := ae_of_all volume h

/-- One-dimensional functional tiling at level $w$ on $\mathbb{R}$. -/
def TilesAtLevelReal (H : ℝ → ℝ) (S : Set ℝ) (w : ℝ) : Prop :=
  ∀ ξ : ℝ, Summable (fun s : S ↦ H (ξ - s.1)) ∧ (∑' s : S, H (ξ - s.1)) = w

lemma tilesAtLevelReal_def (H : ℝ → ℝ) (S : Set ℝ) (w : ℝ) : TilesAtLevelReal H S w =
    ∀ ξ : ℝ, Summable (fun s : S ↦ H (ξ - s.1)) ∧ (∑' s : S, H (ξ - s.1)) = w := rfl

@[simp, grind =] lemma tilesAtLevelReal_iff {H : ℝ → ℝ} {S : Set ℝ} {w : ℝ} :
    TilesAtLevelReal H S w ↔
      ∀ ξ : ℝ, Summable (fun s : S ↦ H (ξ - s.1)) ∧ (∑' s : S, H (ξ - s.1)) = w := Iff.rfl

/-- One-dimensional almost-everywhere functional tiling at level $w$ on $\mathbb{R}$. -/
def TilesAtLevelAEReal (H : ℝ → ℝ) (S : Set ℝ) (w : ℝ) : Prop :=
  ∀ᵐ ξ ∂volume, Summable (fun s : S ↦ H (ξ - s.1)) ∧ (∑' s : S, H (ξ - s.1)) = w

lemma tilesAtLevelAEReal_def (H : ℝ → ℝ) (S : Set ℝ) (w : ℝ) : TilesAtLevelAEReal H S w =
    ∀ᵐ ξ ∂volume, Summable (fun s : S ↦ H (ξ - s.1)) ∧ (∑' s : S, H (ξ - s.1)) = w := rfl

@[simp, grind =] lemma tilesAtLevelAEReal_iff {H : ℝ → ℝ} {S : Set ℝ} {w : ℝ} :
    TilesAtLevelAEReal H S w ↔
      ∀ᵐ ξ ∂volume, Summable (fun s : S ↦ H (ξ - s.1)) ∧ (∑' s : S, H (ξ - s.1)) = w := Iff.rfl

/-- Pointwise 1D tiling at level $w$ implies almost-everywhere 1D tiling at level $w$. -/
theorem TilesAtLevelReal.tilesAtLevelAEReal {H : ℝ → ℝ} {S : Set ℝ} {w : ℝ}
    (h : TilesAtLevelReal H S w) : TilesAtLevelAEReal H S w := ae_of_all volume h

private noncomputable def finOneSetEquiv (S : Set ℝ) : S ≃ (finOne '' S) where
  toFun s := ⟨finOne s.1, ⟨s.1, s.2, rfl⟩⟩
  invFun s := ⟨s.1 0, by obtain ⟨t, ht, hteq⟩ := s.2; exact (congrArg (fun y ↦ y 0) hteq) ▸ ht⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (finOne_ext rfl)

private lemma tilesAtLevel_pointwise_finOne_iff (H : ℝ → ℝ) (S : Set ℝ) (w : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 1)) :
    (Summable (fun s : finOne '' S ↦ H ((ξ - s.1) 0)) ∧
      (∑' s : finOne '' S, H ((ξ - s.1) 0)) = w) ↔
    (Summable (fun s : S ↦ H (ξ 0 - s.1)) ∧ (∑' s : S, H (ξ 0 - s.1)) = w) := by
  rw [← (finOneSetEquiv S).summable_iff, ← (finOneSetEquiv S).tsum_eq]
  simp only [Function.comp_def, finOneSetEquiv, Equiv.coe_fn_mk, PiLp.sub_apply]

/-- Compatibility between 1D `TilesAtLevelReal` and dimension-$1$ `TilesAtLevel`. -/
theorem tilesAtLevel_finOne_iff (H : ℝ → ℝ) (S : Set ℝ) (w : ℝ) :
    TilesAtLevel (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ H (ξ 0))
      ((fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) '' S) w ↔ TilesAtLevelReal H S w := by
  simp only [tilesAtLevel_iff, tilesAtLevelReal_iff, tilesAtLevel_pointwise_finOne_iff]
  exact ⟨fun h t ↦ by simpa using h (finOne t), fun h ξ ↦ h (ξ 0)⟩

private def finOneMeasEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma finOneMeasEquiv_apply (ξ : EuclideanSpace ℝ (Fin 1)) : finOneMeasEquiv ξ = ξ 0 := by
  simp [finOneMeasEquiv]

private lemma volume_preserving_finOneMeasEquiv :
    MeasurePreserving finOneMeasEquiv volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

/-- Compatibility between 1D `TilesAtLevelAEReal` and dimension-$1$ `TilesAtLevelAE`. -/
theorem tilesAtLevelAE_finOne_iff (H : ℝ → ℝ) (S : Set ℝ) (w : ℝ) :
    TilesAtLevelAE (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ H (ξ 0))
      ((fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) '' S) w ↔ TilesAtLevelAEReal H S w := by
  simp only [tilesAtLevelAE_iff, tilesAtLevelAEReal_iff, tilesAtLevel_pointwise_finOne_iff]
  have hmp := volume_preserving_finOneMeasEquiv
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [hmp.symm.quasiMeasurePreserving.ae h] with t ht
    simpa [finOneMeasEquiv] using ht
  · filter_upwards [hmp.quasiMeasurePreserving.ae h] with ξ hξ
    simpa [finOneMeasEquiv_apply] using hξ

private def symBox (d : ℕ) (M : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i : Fin d, y i ∈ Set.Icc (-M) M}

private lemma symBox_eq_vadd (d : ℕ) (M : ℝ) :
    symBox d M = (WithLp.toLp 2 (fun _ : Fin d ↦ -M)) +ᵥ closedCube d (2 * M) := by
  ext y; simp only [symBox, Set.mem_ofPred_eq, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    mem_closedCube_iff, PiLp.add_apply, PiLp.neg_apply, Set.mem_Icc]
  exact forall_congr' fun _ ↦
    ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma measurableSet_symBox (d : ℕ) (M : ℝ) : MeasurableSet (symBox d M) := by
  rw [symBox_eq_vadd]; exact (measurableSet_closedCube d (2 * M)).const_vadd _

private lemma volume_symBox {d : ℕ} {M : ℝ} (hM : 0 ≤ M) :
    volume (symBox d M) = ENNReal.ofReal ((2 * M) ^ d) := by
  rw [symBox_eq_vadd, measure_vadd, volume_closedCube (by linarith)]

private lemma symBox_mono {d : ℕ} {M₁ M₂ : ℝ} (h : M₁ ≤ M₂) : symBox d M₁ ⊆ symBox d M₂ :=
  fun _ hy i ↦ Set.Icc_subset_Icc (neg_le_neg h) h (hy i)

private lemma iUnion_symBox_nat (d : ℕ) : (⋃ n : ℕ, symBox d n) = Set.univ :=
  Set.eq_univ_of_forall fun y ↦ Set.mem_iUnion.mpr ⟨⌈‖y‖⌉₊, fun i ↦
    abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y i).trans (Nat.le_ceil _))⟩

private lemma symBox_subset_neg_vadd_outerCube (d : ℕ) (x s : EuclideanSpace ℝ (Fin d)) (r M : ℝ)
    (hs : s ∈ x +ᵥ closedCube d r) :
    symBox d M ⊆ (-s) +ᵥ ((x - WithLp.toLp 2 (fun _ : Fin d ↦ M)) +ᵥ closedCube d (r + 2 * M)) := by
  simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_closedCube_iff,
    PiLp.add_apply, PiLp.neg_apply, Set.mem_Icc] at hs
  intro η hη
  simp only [symBox, Set.mem_ofPred_eq, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    mem_closedCube_iff, PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply, neg_neg,
    Set.mem_Icc] at hη ⊢
  exact fun i ↦ ⟨by linarith [(hs i).1, (hη i).1], by linarith [(hs i).2, (hη i).2]⟩

private lemma neg_vadd_innerCube_subset_compl_symBox (d : ℕ) (x s : EuclideanSpace ℝ (Fin d))
    (r M : ℝ) (hs : s ∉ x +ᵥ closedCube d r) :
    (-s) +ᵥ ((x + WithLp.toLp 2 (fun _ : Fin d ↦ M)) +ᵥ closedCube d (r - 2 * M)) ⊆
      (symBox d M)ᶜ := fun η hη hbox ↦ hs <| by
  simp only [symBox, Set.mem_ofPred_eq, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    mem_closedCube_iff, PiLp.add_apply, PiLp.neg_apply, neg_neg, Set.mem_Icc] at hη hbox ⊢
  exact fun i ↦ ⟨by linarith [(hη i).1, (hbox i).2], by linarith [(hη i).2, (hbox i).1]⟩

private noncomputable def tilingMeasure {d : ℕ} (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (hH_meas : AEStronglyMeasurable H volume) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity ((ENNReal.continuous_ofReal.measurable.comp_aemeasurable
    hH_meas.aemeasurable).mk fun x ↦ ENNReal.ofReal (H x))

private lemma tilingMeasure_apply {d : ℕ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_meas : AEStronglyMeasurable H volume) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) :
    tilingMeasure H hH_meas A = ∫⁻ x in A, ENNReal.ofReal (H x) ∂volume := by
  have hF := ENNReal.continuous_ofReal.measurable.comp_aemeasurable hH_meas.aemeasurable
  rw [tilingMeasure, withDensity_apply _ hA]
  exact lintegral_congr_ae (ae_restrict_of_ae hF.ae_eq_mk.symm)

private lemma volume_eq_tsum_tilingMeasure {d : ℕ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hH_meas : AEStronglyMeasurable H volume)
    (hH_nonneg : 0 ≤ᵐ[volume] H) (hS : S.Countable) (htile : TilesAtLevelAE H S 1)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    volume A = ∑' s : S, tilingMeasure H hH_meas ((-s.1) +ᵥ A) := by
  have : Countable S := hS.to_subtype
  have hF : AEMeasurable (fun x ↦ ENNReal.ofReal (H x)) volume :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable hH_meas.aemeasurable
  have hnn : ∀ᵐ ξ ∂volume, ∀ s : S, 0 ≤ H (ξ - s.1) := ae_all_iff.mpr fun s ↦
    (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
      s.1).quasiMeasurePreserving.ae hH_nonneg
  have htsum_ae : ∀ᵐ ξ ∂volume, (∑' s : S, ENNReal.ofReal (H (ξ - s.1))) = 1 :=
    (htile.and hnn).mono fun ξ ⟨⟨hsumm, hsum⟩, hpos⟩ ↦ by
      rw [← ENNReal.ofReal_tsum_of_nonneg hpos hsumm, hsum, ENNReal.ofReal_one]
  rw [← setLIntegral_one A,
    lintegral_congr_ae (ae_restrict_of_ae (htsum_ae.mono fun _ h ↦ h.symm)),
    lintegral_tsum fun s : S ↦ (show AEMeasurable (fun ξ ↦ ENNReal.ofReal (H (ξ - s.1))) volume from
      hF.comp_quasiMeasurePreserving (measurePreserving_sub_right
        (volume : Measure (EuclideanSpace ℝ (Fin d))) s.1).quasiMeasurePreserving).restrict]
  refine tsum_congr fun s ↦ ?_
  rw [← lintegral_indicator hA, ← lintegral_add_left_eq_self
    (fun ξ ↦ A.indicator (fun ξ ↦ ENNReal.ofReal (H (ξ - s.1))) ξ) s.1]
  have hind : (fun η ↦ A.indicator (fun ξ ↦ ENNReal.ofReal (H (ξ - s.1))) (s.1 + η)) =
      ((-s.1) +ᵥ A).indicator (fun η ↦ ENNReal.ofReal (H η)) := by
    ext η; by_cases h : s.1 + η ∈ A <;> simp [h, show (η ∈ (-s.1) +ᵥ A) ↔ s.1 + η ∈ A by
      simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]]
  rw [hind, lintegral_indicator (hA.const_vadd (-s.1)),
    tilingMeasure_apply hH_meas (hA.const_vadd (-s.1))]

private lemma tilingMeasure_le_volume {d : ℕ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hH_meas : AEStronglyMeasurable H volume)
    (hH_nonneg : 0 ≤ᵐ[volume] H) (hS : S.Countable) (htile : TilesAtLevelAE H S 1)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    tilingMeasure H hH_meas B ≤ volume B := by
  obtain ⟨s₀, hs₀⟩ : S.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hv := volume_eq_tsum_tilingMeasure hH_meas hH_nonneg hS htile
      (measurableSet_closedCube d 1)
    subst hempty; simp [volume_closedCube zero_le_one] at hv
  calc tilingMeasure H hH_meas B = tilingMeasure H hH_meas ((-s₀) +ᵥ (s₀ +ᵥ B)) := by
        rw [neg_vadd_vadd]
    _ ≤ ∑' s : S, tilingMeasure H hH_meas ((-s.1) +ᵥ (s₀ +ᵥ B)) :=
        le_tsum (fun s : S ↦ tilingMeasure H hH_meas ((-s.1) +ᵥ (s₀ +ᵥ B))) ⟨s₀, hs₀⟩
    _ = volume (s₀ +ᵥ B) :=
        (volume_eq_tsum_tilingMeasure hH_meas hH_nonneg hS htile (hB.const_vadd s₀)).symm
    _ = volume B := measure_vadd (volume : Measure (EuclideanSpace ℝ (Fin d))) s₀ B

/-- Under the $L^1_{\mathrm{loc}}$ tiling hypothesis $\sum_{s \in S} H(\xi - s) = 1$ a.e. with
$H \ge 0$ a.e., the Lebesgue integral $\int_{\mathbb{R}^d} H$ is strictly positive. -/
theorem lintegral_ofReal_pos_of_tilesAtLevelAE {d : ℕ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hH_meas : AEStronglyMeasurable H volume)
    (hH_nonneg : 0 ≤ᵐ[volume] H) (hS : S.Countable) (htile : TilesAtLevelAE H S 1) :
    0 < ∫⁻ x, ENNReal.ofReal (H x) ∂volume := by
  by_contra hle
  have hzero : ∫⁻ x, ENNReal.ofReal (H x) ∂volume = 0 := le_zero_iff.mp (not_lt.mp hle)
  have hvol := volume_eq_tsum_tilingMeasure hH_meas hH_nonneg hS htile
    (measurableSet_closedCube d 1)
  have hterm : ∀ s : S, tilingMeasure H hH_meas ((-s.1) +ᵥ closedCube d 1) = 0 := fun s ↦ by
    rw [tilingMeasure_apply hH_meas ((measurableSet_closedCube d 1).const_vadd _),
      ← nonpos_iff_eq_zero]
    exact (setLIntegral_le_lintegral ((-s.1) +ᵥ closedCube d 1) _).trans hzero.le
  rw [volume_closedCube zero_le_one] at hvol; simp [hterm] at hvol

private lemma finset_card_mul_tilingMeasure_symBox_le {d : ℕ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hH_meas : AEStronglyMeasurable H volume)
    (hH_nonneg : 0 ≤ᵐ[volume] H) (hS : S.Countable) (htile : TilesAtLevelAE H S 1)
    {M r : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin d))
    (F : Finset (EuclideanSpace ℝ (Fin d)))
    (hF : (F : Set (EuclideanSpace ℝ (Fin d))) ⊆ S ∩ (x +ᵥ closedCube d r)) :
    (F.card : ℝ≥0∞) * tilingMeasure H hH_meas (symBox d M) ≤ ENNReal.ofReal ((r + 2 * M) ^ d) := by
  classical
  let A := (x - WithLp.toLp 2 (fun _ : Fin d ↦ M)) +ᵥ closedCube d (r + 2 * M)
  let F' : Finset S := F.preimage Subtype.val (fun _ _ _ _ h ↦ Subtype.ext h)
  have hcard : F.card = F'.card := Finset.card_bij (fun y hy ↦ (⟨y, (hF hy).1⟩ : S))
    (fun _ hy ↦ Finset.mem_preimage.mpr hy) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    fun s hs ↦ ⟨s.1, Finset.mem_preimage.mp hs, Subtype.ext rfl⟩
  calc (F.card : ℝ≥0∞) * tilingMeasure H hH_meas (symBox d M)
      = ∑ _ ∈ F', tilingMeasure H hH_meas (symBox d M) := by simp [hcard]
    _ ≤ ∑ s ∈ F', tilingMeasure H hH_meas ((-s.1) +ᵥ A) := Finset.sum_le_sum fun s hs ↦
        measure_mono
          (symBox_subset_neg_vadd_outerCube d x s.1 r M (hF (Finset.mem_preimage.mp hs)).2)
    _ ≤ ∑' s : S, tilingMeasure H hH_meas ((-s.1) +ᵥ A) := sum_le_tsum F'
    _ = volume A := (volume_eq_tsum_tilingMeasure hH_meas hH_nonneg hS htile
        ((measurableSet_closedCube d _).const_vadd _)).symm
    _ = ENNReal.ofReal ((r + 2 * M) ^ d) := by rw [measure_vadd, volume_closedCube (by positivity)]

private lemma ncard_inter_vadd_closedCube_mul_le {d : ℕ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hH_meas : AEStronglyMeasurable H volume)
    (hH_nonneg : 0 ≤ᵐ[volume] H) (hS : S.Countable) (htile : TilesAtLevelAE H S 1)
    {M : ℝ} (hM : 0 ≤ M) {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin d)) :
    (S ∩ (x +ᵥ closedCube d r)).Finite ∧
      ((S ∩ (x +ᵥ closedCube d r)).ncard : ℝ) * (tilingMeasure H hH_meas (symBox d M)).toReal ≤
        (r + 2 * M) ^ d := by
  let μ := tilingMeasure H hH_meas
  have hμ_pos : 0 < μ Set.univ := by
    rw [tilingMeasure_apply hH_meas MeasurableSet.univ, setLIntegral_univ]
    exact lintegral_ofReal_pos_of_tilesAtLevelAE hH_meas hH_nonneg hS htile
  have htend : Tendsto (fun n : ℕ ↦ μ (symBox d n)) atTop (𝓝 (μ Set.univ)) := by
    rw [← iUnion_symBox_nat]
    exact tendsto_measure_iUnion_atTop fun _ _ hmn ↦ symBox_mono (Nat.cast_le.mpr hmn)
  obtain ⟨M₀, hM₀_pos⟩ := eventually_atTop.mp (htend.eventually (Ioi_mem_nhds hμ_pos))
  have hM₀_pos' := hM₀_pos M₀ le_rfl
  have hM₀_lt : μ (symBox d M₀) < ⊤ :=
    (tilingMeasure_le_volume hH_meas hH_nonneg hS htile (measurableSet_symBox d M₀)).trans_lt
      (by rw [volume_symBox (Nat.cast_nonneg M₀)]; exact ENNReal.ofReal_lt_top)
  have hfin : (S ∩ (x +ᵥ closedCube d r)).Finite := by
    by_contra hinf
    obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top ENNReal.ofReal_ne_top hM₀_pos'.ne')
    obtain ⟨F, hFS, hFcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq (K + 1)
    have hsum := finset_card_mul_tilingMeasure_symBox_le hH_meas hH_nonneg hS htile
      (Nat.cast_nonneg M₀) hr x F hFS
    rw [hFcard] at hsum
    exact ((ENNReal.div_lt_iff (Or.inl hM₀_pos'.ne') (Or.inl hM₀_lt.ne)).mp
      (hK.trans (by exact_mod_cast Nat.lt_succ_self K))).not_ge hsum
  refine ⟨hfin, ?_⟩
  have hmul_enn := finset_card_mul_tilingMeasure_symBox_le hH_meas hH_nonneg hS htile hM hr x
    hfin.toFinset (fun _ hy ↦ hfin.mem_toFinset.mp hy)
  have hμM_lt : μ (symBox d M) < ⊤ :=
    (tilingMeasure_le_volume hH_meas hH_nonneg hS htile (measurableSet_symBox d M)).trans_lt
      (by rw [volume_symBox hM]; exact ENNReal.ofReal_lt_top)
  rw [← Set.ncard_eq_toFinset_card _ hfin, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_toReal hμM_lt.ne, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hmul_enn
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmul_enn

private lemma hasUniformDensity_of_tilesAtLevelAE_top {d : ℕ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hH_meas : AEStronglyMeasurable H volume)
    (hH_nonneg : 0 ≤ᵐ[volume] H) (hS : S.Countable) (htile : TilesAtLevelAE H S 1)
    (htop : tilingMeasure H hH_meas Set.univ = ⊤) : HasUniformDensity S 0 := by
  let μ := tilingMeasure H hH_meas
  have htend_box : Tendsto (fun n : ℕ ↦ μ (symBox d n)) atTop (𝓝 ⊤) := by
    rw [← htop, ← iUnion_symBox_nat]
    exact tendsto_measure_iUnion_atTop fun _ _ hmn ↦ symBox_mono (Nat.cast_le.mpr hmn)
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htend_box.eventually
    (Ioi_mem_nhds (ENNReal.ofReal_lt_top (r := 2 ^ (d + 1) / ε))))
  have hM' := hM M le_rfl
  have hM_lt : μ (symBox d M) < ⊤ :=
    (tilingMeasure_le_volume hH_meas hH_nonneg hS htile (measurableSet_symBox d M)).trans_lt
      (by rw [volume_symBox (Nat.cast_nonneg M)]; exact ENNReal.ofReal_lt_top)
  have hM_real : 2 ^ (d + 1) / ε < (μ (symBox d M)).toReal := by
    rw [← ENNReal.ofReal_toReal hM_lt.ne,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)] at hM'; exact hM'
  have hM_pos : 0 < (μ (symBox d M)).toReal := lt_trans (by positivity) hM_real
  refine ⟨max 1 (2 * (M : ℝ)), by positivity, fun r hr x ↦ ?_⟩
  have h1r : 1 ≤ r := (le_max_left _ _).trans hr
  have h2Mr : 2 * (M : ℝ) ≤ r := (le_max_right _ _).trans hr
  have hr_pos : 0 < r := zero_lt_one.trans_le h1r
  obtain ⟨hfin, hmul⟩ := ncard_inter_vadd_closedCube_mul_le hH_meas hH_nonneg hS htile
    (Nat.cast_nonneg M) hr_pos.le x
  refine ⟨hfin, ?_⟩; rw [sub_zero, abs_of_nonneg (by positivity)]
  have h12 : (1 + 2 * (M : ℝ) / r) ^ d ≤ 2 ^ d :=
    pow_le_pow_left₀ (by positivity) (by linarith [(div_le_one hr_pos).mpr h2Mr]) d
  have hdiv_r : ((S ∩ (x +ᵥ closedCube d r)).ncard : ℝ) / r ^ d ≤
      2 ^ d / (μ (symBox d M)).toReal := by
    rw [div_le_div_iff₀ (pow_pos hr_pos d) hM_pos, mul_comm (2 ^ d)]
    exact hmul.trans ((add_pow_eq_mul_one_add_div_pow hr_pos.ne' (2 * (M : ℝ)) d).trans_le
      (mul_le_mul_of_nonneg_left h12 (by positivity)))
  refine hdiv_r.trans_lt ((div_lt_iff₀ hM_pos).mpr ?_)
  have hpow2 : (2 : ℝ) ^ d < 2 ^ (d + 1) := by
    rw [pow_succ]; linarith [pow_pos (two_pos : (0 : ℝ) < 2) d]
  linarith [(div_lt_iff₀ hε).mp hM_real]

private lemma hasUniformDensity_of_tilesAtLevelAE_compl_sum_le
    {d : ℕ} {H : EuclideanSpace ℝ (Fin d) → ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hH_meas : AEStronglyMeasurable H volume) (hH_nonneg : 0 ≤ᵐ[volume] H)
    (hS : S.Countable) (htile : TilesAtLevelAE H S 1)
    {M M₀ : ℕ} (hM₀_pos : 0 < (tilingMeasure H hH_meas (symBox d M₀)).toReal)
    {r : ℝ} (hr_pos : 0 < r) (x : EuclideanSpace ℝ (Fin d))
    (hfin : (S ∩ (x +ᵥ closedCube d r)).Finite) (F_in : Finset S)
    (hF_in : ∀ s ∈ hfin.toFinset.preimage Subtype.val (fun _ _ _ _ h ↦ Subtype.ext h), s ∈ F_in)
    (hμ_compl : tilingMeasure H hH_meas (symBox d M)ᶜ ≠ ⊤) :
    (∑' s : ↥(F_in : Set S)ᶜ,
      tilingMeasure H hH_meas
        ((-s.1.1) +ᵥ ((x + WithLp.toLp 2 (fun _ : Fin d ↦ (M : ℝ))) +ᵥ closedCube d (r - 2 * M)))) ≤
      ENNReal.ofReal ((tilingMeasure H hH_meas (symBox d M₀)).toReal⁻¹ * (r + 2 * M₀) ^ d *
        (tilingMeasure H hH_meas (symBox d M)ᶜ).toReal) := by
  classical
  have : Countable S := hS.to_subtype
  let μ := tilingMeasure H hH_meas
  let K₀ : ℝ := (μ (symBox d M₀)).toReal⁻¹
  let A_in := (x + WithLp.toLp 2 (fun _ : Fin d ↦ (M : ℝ))) +ᵥ closedCube d (r - 2 * M)
  have hA_in : MeasurableSet A_in := (measurableSet_closedCube d _).const_vadd _
  let ind (s : ↥(F_in : Set S)ᶜ) : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    ((-s.1.1) +ᵥ A_in).indicator fun _ ↦ 1
  have hsub_compl : ∀ s : ↥(F_in : Set S)ᶜ,
      μ ((-s.1.1) +ᵥ A_in) = ∫⁻ η in (symBox d M)ᶜ, ind s η ∂μ := fun s ↦ by
    have hnm : s.1.1 ∉ x +ᵥ closedCube d r := fun hsx ↦
      s.2 (Finset.mem_coe.mpr (hF_in s.1 (Finset.mem_preimage.mpr (hfin.mem_toFinset.mpr
        ⟨s.1.2, hsx⟩))))
    rw [lintegral_indicator (hA_in.const_vadd _), Measure.restrict_restrict
      (hA_in.const_vadd _), Set.inter_eq_self_of_subset_left
        (neg_vadd_innerCube_subset_compl_symBox d x s.1.1 r M hnm),
      lintegral_one, Measure.restrict_apply_univ]
  have hpt : ∀ η : EuclideanSpace ℝ (Fin d),
      (∑' s : ↥(F_in : Set S)ᶜ, ind s η) ≤ ENNReal.ofReal (K₀ * (r + 2 * M₀) ^ d) := fun η ↦ by
    let z : EuclideanSpace ℝ (Fin d) := -η + x + WithLp.toLp 2 (fun _ : Fin d ↦ (M : ℝ))
    obtain ⟨hfin_z, hmul_z⟩ := ncard_inter_vadd_closedCube_mul_le hH_meas hH_nonneg hS htile
      (Nat.cast_nonneg M₀) hr_pos.le z
    let g : ↥(F_in : Set S)ᶜ → EuclideanSpace ℝ (Fin d) := fun s ↦ s.1.1
    have hg : Function.Injective g := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
    let Fz : Finset ↥(F_in : Set S)ᶜ := hfin_z.toFinset.preimage g (fun _ _ _ _ h ↦ hg h)
    have hzero : ∀ s ∉ Fz, ind s η = 0 := fun s hs ↦ by
      by_contra hne
      have hmem : η ∈ (-s.1.1) +ᵥ A_in := by
        by_contra hn; simp [ind, Set.indicator_of_notMem hn] at hne
      refine hs (Finset.mem_preimage.mpr (hfin_z.mem_toFinset.mpr ⟨s.1.2,
        Set.vadd_set_mono (closedCube_mono (by linarith : r - 2 * (M : ℝ) ≤ r)) ?_⟩))
      simp only [A_in, z, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg] at hmem ⊢
      convert hmem using 1; abel
    have hle_card : (∑' s : ↥(F_in : Set S)ᶜ, ind s η) ≤
        ((S ∩ (z +ᵥ closedCube d r)).ncard : ℝ≥0∞) := by
      rw [tsum_eq_sum hzero]
      refine (Finset.sum_le_sum fun s _ ↦ Set.indicator_le_self _ _ η).trans ?_
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
      rw [Set.ncard_eq_toFinset_card _ hfin_z]
      exact Finset.card_le_card_of_injOn g (fun _ hs ↦ Finset.mem_preimage.mp hs)
        fun _ _ _ _ h ↦ hg h
    refine hle_card.trans ?_
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)]
    simpa [K₀, div_eq_mul_inv, mul_comm] using (le_div_iff₀ hM₀_pos).mpr hmul_z
  rw [tsum_congr hsub_compl, (lintegral_tsum fun s ↦
    AEMeasurable.indicator aemeasurable_const (hA_in.const_vadd _)).symm]
  refine (setLIntegral_mono' (measurableSet_symBox d M).compl fun η _ ↦ hpt η).trans_eq ?_
  rw [setLIntegral_const, ENNReal.ofReal_mul (p := K₀ * (r + 2 * M₀) ^ d) (by positivity),
    ENNReal.ofReal_toReal hμ_compl]

/-- **Kolountzakis–Lagarias Density Theorem**: if $H : \mathbb{R}^d \to \mathbb{R}$ is measurable,
nonnegative a.e., and tiles $\mathbb{R}^d$ a.e. at level $1$ along a countable set $S$, then $S$ has
uniform density $\bigl(\int_{\mathbb{R}^d} H\bigr)^{-1}$
($0$ when $\int_{\mathbb{R}^d} H = \infty$). -/
theorem hasUniformDensity_of_tilesAtLevelAE {d : ℕ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hH_meas : AEStronglyMeasurable H volume)
    (hH_nonneg : 0 ≤ᵐ[volume] H) (hS : S.Countable) (htile : TilesAtLevelAE H S 1) :
    HasUniformDensity S (∫⁻ x, ENNReal.ofReal (H x) ∂volume)⁻¹.toReal := by
  classical
  have : Countable S := hS.to_subtype
  let μ := tilingMeasure H hH_meas
  have hμ_univ : μ Set.univ = ∫⁻ x, ENNReal.ofReal (H x) ∂volume := by
    rw [tilingMeasure_apply hH_meas MeasurableSet.univ, setLIntegral_univ]
  by_cases htop : μ Set.univ = ⊤
  · rw [← hμ_univ, htop, ENNReal.inv_top, ENNReal.toReal_zero]
    exact hasUniformDensity_of_tilesAtLevelAE_top hH_meas hH_nonneg hS htile htop
  · have hfin_meas : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr htop⟩
    have hμ_pos : 0 < μ Set.univ :=
      hμ_univ ▸ lintegral_ofReal_pos_of_tilesAtLevelAE hH_meas hH_nonneg hS htile
    let I : ℝ := (μ Set.univ).toReal
    have hI_pos : 0 < I := ENNReal.toReal_pos hμ_pos.ne' htop
    rw [show (∫⁻ x, ENNReal.ofReal (H x) ∂volume)⁻¹.toReal = I⁻¹ by
      rw [← hμ_univ, ENNReal.toReal_inv]]
    have htend_box : Tendsto (fun n : ℕ ↦ μ (symBox d n)) atTop (𝓝 (μ Set.univ)) := by
      rw [← iUnion_symBox_nat]
      exact tendsto_measure_iUnion_atTop fun _ _ hmn ↦ symBox_mono (Nat.cast_le.mpr hmn)
    have htend_real : Tendsto (fun n : ℕ ↦ (μ (symBox d n)).toReal) atTop (𝓝 I) :=
      (ENNReal.tendsto_toReal htop).comp htend_box
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      (htend_real.eventually (Ioi_mem_nhds (half_lt_self hI_pos)))
    have hM₀_pos : 0 < (μ (symBox d M₀)).toReal := lt_trans (half_pos hI_pos) (hM₀ M₀ le_rfl)
    let K₀ : ℝ := (μ (symBox d M₀)).toReal⁻¹
    have htend_compl : Tendsto (fun n : ℕ ↦ (μ (symBox d n)ᶜ).toReal) atTop (𝓝 0) := by
      have hmeas_compl : Tendsto (fun n : ℕ ↦ μ (symBox d n)ᶜ) atTop (𝓝 0) := by
        rw [← measure_empty (μ := μ), ← (by rw [← Set.compl_iUnion, iUnion_symBox_nat,
          Set.compl_univ] : (⋂ n : ℕ, (symBox d n)ᶜ) = ∅)]
        exact tendsto_measure_iInter_atTop
          (fun n ↦ (measurableSet_symBox d n).compl.nullMeasurableSet)
          (fun _ _ hmn ↦ Set.compl_subset_compl.mpr (symBox_mono (Nat.cast_le.mpr hmn)))
          ⟨0, measure_ne_top μ _⟩
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmeas_compl
    intro ε hε
    have hEv3 : ∀ᶠ n : ℕ in atTop, I⁻¹ * K₀ * 2 ^ d * (μ (symBox d n)ᶜ).toReal < ε / 2 := by
      have ht := (tendsto_const_nhds (x := I⁻¹ * K₀ * 2 ^ d)).mul htend_compl
      rw [mul_zero] at ht; exact ht.eventually (Iio_mem_nhds (half_pos hε))
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((htend_real.eventually (Ioi_mem_nhds hI_pos)).and
      (((htend_real.inv₀ hI_pos.ne').eventually
        (Iio_mem_nhds (by linarith : I⁻¹ < I⁻¹ + ε / 2))).and hEv3))
    obtain ⟨hM_pos, hM_inv, hM_tail⟩ := hM M le_rfl
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
      ((show Tendsto (fun r : ℝ ↦ (1 + 2 * (M : ℝ) / r) ^ d * (μ (symBox d M)).toReal⁻¹) atTop
          (𝓝 (μ (symBox d M)).toReal⁻¹) by
            simpa using (tendsto_one_add_div_pow (2 * (M : ℝ)) d).mul tendsto_const_nhds).eventually
        (Iio_mem_nhds (by linarith : (μ (symBox d M)).toReal⁻¹ < I⁻¹ + ε)))
    obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp
      ((show Tendsto (fun r : ℝ ↦ I⁻¹ * (1 + (-2 * (M : ℝ)) / r) ^ d) atTop (𝓝 I⁻¹) by
          simpa using tendsto_const_nhds.mul (tendsto_one_add_div_pow (-2 * (M : ℝ)) d)).eventually
        (Ioi_mem_nhds (by linarith : I⁻¹ - ε / 2 < I⁻¹)))
    refine ⟨max (max 1 (max (2 * (M : ℝ)) (2 * (M₀ : ℝ)))) (max R₁ R₂), by positivity,
      fun r hr x ↦ ?_⟩
    have hr_left := (le_max_left _ _).trans hr; have hr_right := (le_max_right _ _).trans hr
    have h1r : 1 ≤ r := (le_max_left _ _).trans hr_left
    have h2Mr : 2 * (M : ℝ) ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr_left)
    have h2M₀r : 2 * (M₀ : ℝ) ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr_left)
    have hr_pos : 0 < r := zero_lt_one.trans_le h1r
    have hr_pow : 0 < r ^ d := pow_pos hr_pos d
    obtain ⟨hfin, hmul_upp⟩ := ncard_inter_vadd_closedCube_mul_le hH_meas hH_nonneg hS htile
      (Nat.cast_nonneg M) hr_pos.le x
    refine ⟨hfin, ?_⟩
    let N : ℕ := (S ∩ (x +ᵥ closedCube d r)).ncard
    have hupp_r : (N : ℝ) / r ^ d < I⁻¹ + ε := by
      have hdiv_m : (N : ℝ) / r ^ d ≤ (1 + 2 * (M : ℝ) / r) ^ d * (μ (symBox d M)).toReal⁻¹ := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ hr_pow hM_pos]
        rw [add_pow_eq_mul_one_add_div_pow hr_pos.ne' (2 * (M : ℝ)) d] at hmul_upp; linarith
      exact hdiv_m.trans_lt (hR₁ r ((le_max_left R₁ R₂).trans hr_right))
    let A_in := (x + WithLp.toLp 2 (fun _ : Fin d ↦ (M : ℝ))) +ᵥ closedCube d (r - 2 * M)
    have hA_in : MeasurableSet A_in := (measurableSet_closedCube d _).const_vadd _
    let F_in : Finset S := hfin.toFinset.preimage Subtype.val (fun _ _ _ _ h ↦ Subtype.ext h)
    have hF_in_card : F_in.card = N :=
      (Finset.card_bij (fun s _ ↦ s.1) (fun _ hs ↦ Finset.mem_preimage.mp hs)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun y hy ↦
          ⟨⟨y, (hfin.mem_toFinset.mp hy).1⟩, Finset.mem_preimage.mpr hy, rfl⟩).trans
        (Set.ncard_eq_toFinset_card _ hfin).symm
    have hsum1 : (∑ s ∈ F_in, μ ((-s.1) +ᵥ A_in)) ≤ ENNReal.ofReal ((N : ℝ) * I) := by
      refine (Finset.sum_le_sum fun _ _ ↦ measure_mono (Set.subset_univ _)).trans ?_
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [hF_in_card, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_toReal htop,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hsum2 : (∑' s : ↥(F_in : Set S)ᶜ, μ ((-s.1.1) +ᵥ A_in)) ≤
        ENNReal.ofReal (K₀ * (r + 2 * M₀) ^ d * (μ (symBox d M)ᶜ).toReal) :=
      hasUniformDensity_of_tilesAtLevelAE_compl_sum_le hH_meas hH_nonneg hS htile hM₀_pos hr_pos x
        hfin F_in (fun _ hs ↦ hs) (measure_ne_top μ _)
    have hineq_real : (r - 2 * M) ^ d ≤
        (N : ℝ) * I + K₀ * (r + 2 * M₀) ^ d * (μ (symBox d M)ᶜ).toReal := by
      refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ← volume_closedCube (d := d) (by linarith : 0 ≤ r - 2 * M),
        ← measure_vadd (volume : Measure (EuclideanSpace ℝ (Fin d)))
          (x + WithLp.toLp 2 (fun _ : Fin d ↦ (M : ℝ))),
        volume_eq_tsum_tilingMeasure hH_meas hH_nonneg hS htile hA_in,
        (sum_add_tsum_compl F_in fun s : S ↦ μ ((-s.1) +ᵥ A_in)).symm]
      exact add_le_add hsum1 hsum2
    have hlow_r : I⁻¹ - ε < (N : ℝ) / r ^ d := by
      have h12₀ : (1 + 2 * (M₀ : ℝ) / r) ^ d ≤ 2 ^ d :=
        pow_le_pow_left₀ (by positivity) (by linarith [(div_le_one hr_pos).mpr h2M₀r]) d
      have htail_r : I⁻¹ * K₀ * (1 + 2 * (M₀ : ℝ) / r) ^ d * (μ (symBox d M)ᶜ).toReal < ε / 2 :=
        (by gcongr : I⁻¹ * K₀ * (1 + 2 * (M₀ : ℝ) / r) ^ d * (μ (symBox d M)ᶜ).toReal ≤
          I⁻¹ * K₀ * 2 ^ d * (μ (symBox d M)ᶜ).toReal).trans_lt hM_tail
      have hdiv' := div_le_div_of_nonneg_right hineq_real (mul_pos hI_pos hr_pow).le
      have hlhs : (r - 2 * (M : ℝ)) ^ d / (I * r ^ d) = I⁻¹ * (1 + (-2 * (M : ℝ)) / r) ^ d := by
        rw [show r - 2 * (M : ℝ) = r + (-2 * (M : ℝ)) by ring,
          add_pow_eq_mul_one_add_div_pow hr_pos.ne' (-2 * (M : ℝ)) d]
        field_simp [hI_pos.ne', hr_pow.ne']
      have hrhs : ((N : ℝ) * I + K₀ * (r + 2 * (M₀ : ℝ)) ^ d * (μ (symBox d M)ᶜ).toReal) /
          (I * r ^ d) = (N : ℝ) / r ^ d +
          I⁻¹ * K₀ * (1 + 2 * (M₀ : ℝ) / r) ^ d * (μ (symBox d M)ᶜ).toReal := by
        rw [add_pow_eq_mul_one_add_div_pow hr_pos.ne' (2 * (M₀ : ℝ)) d]
        field_simp [hI_pos.ne', hr_pow.ne']
      linarith [hR₂ r ((le_max_right R₁ R₂).trans hr_right)]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Under the Kolountzakis–Lagarias hypotheses, $S$ is uniformly distributed. -/
theorem isUniformlyDistributed_of_tilesAtLevelAE {d : ℕ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hH_meas : AEStronglyMeasurable H volume)
    (hH_nonneg : 0 ≤ᵐ[volume] H) (hS : S.Countable) (htile : TilesAtLevelAE H S 1) :
    IsUniformlyDistributed S := ⟨_, hasUniformDensity_of_tilesAtLevelAE hH_meas hH_nonneg hS htile⟩

/-- Under the Kolountzakis–Lagarias hypotheses, `uniformDensity S` equals $(\int⁻ H)^{-1}$. -/
theorem uniformDensity_eq_inv_lintegral_of_tilesAtLevelAE {d : ℕ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hH_meas : AEStronglyMeasurable H volume)
    (hH_nonneg : 0 ≤ᵐ[volume] H) (hS : S.Countable) (htile : TilesAtLevelAE H S 1) :
    uniformDensity S = (∫⁻ x, ENNReal.ofReal (H x) ∂volume)⁻¹.toReal :=
  (hasUniformDensity_of_tilesAtLevelAE hH_meas hH_nonneg hS htile).uniformDensity_eq

/-- Under the Kolountzakis–Lagarias hypotheses, if $S$ has uniform density $D > 0$, then $H$ is
Lebesgue integrable on $\mathbb{R}^d$. -/
theorem integrable_of_tilesAtLevelAE_of_hasUniformDensity {d : ℕ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ} (hH_meas : AEStronglyMeasurable H volume)
    (hH_nonneg : 0 ≤ᵐ[volume] H) (hS : S.Countable) (htile : TilesAtLevelAE H S 1)
    (hD : HasUniformDensity S D) (hD_pos : 0 < D) : Integrable H volume := by
  have hD_eq := hD.unique (hasUniformDensity_of_tilesAtLevelAE hH_meas hH_nonneg hS htile)
  refine (lintegral_ofReal_ne_top_iff_integrable hH_meas hH_nonneg).mp fun htop ↦ ?_
  rw [htop, ENNReal.inv_top, ENNReal.toReal_zero] at hD_eq; linarith

/-- Under the Kolountzakis–Lagarias hypotheses, `HasUniformDensity S D` gives $\int H = D^{-1}$. -/
theorem integral_eq_inv_of_tilesAtLevelAE_of_hasUniformDensity {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → ℝ} {S : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hH_meas : AEStronglyMeasurable H volume) (hH_nonneg : 0 ≤ᵐ[volume] H) (hS : S.Countable)
    (htile : TilesAtLevelAE H S 1) (hD : HasUniformDensity S D) : ∫ x, H x ∂volume = D⁻¹ := by
  rw [integral_eq_lintegral_of_nonneg_ae hH_nonneg hH_meas,
    hD.unique (hasUniformDensity_of_tilesAtLevelAE hH_meas hH_nonneg hS htile),
    ENNReal.toReal_inv, inv_inv]

/-- Under the Kolountzakis–Lagarias hypotheses, `HasUniformDensity S D` gives
$D = (\int H)^{-1}$. -/
theorem eq_inv_integral_of_tilesAtLevelAE_of_hasUniformDensity {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → ℝ} {S : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hH_meas : AEStronglyMeasurable H volume) (hH_nonneg : 0 ≤ᵐ[volume] H) (hS : S.Countable)
    (htile : TilesAtLevelAE H S 1) (hD : HasUniformDensity S D) : D = (∫ x, H x ∂volume)⁻¹ := by
  rw [integral_eq_inv_of_tilesAtLevelAE_of_hasUniformDensity hH_meas hH_nonneg hS htile hD, inv_inv]

/-- Under the Kolountzakis–Lagarias hypotheses, if `0 < uniformDensity S`, then `Integrable H`. -/
theorem integrable_of_tilesAtLevelAE_of_uniformDensity_pos {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hH_meas : AEStronglyMeasurable H volume) (hH_nonneg : 0 ≤ᵐ[volume] H) (hS : S.Countable)
    (htile : TilesAtLevelAE H S 1) (hD_pos : 0 < uniformDensity S) : Integrable H volume :=
  integrable_of_tilesAtLevelAE_of_hasUniformDensity hH_meas hH_nonneg hS htile
    (isUniformlyDistributed_of_tilesAtLevelAE hH_meas hH_nonneg hS
      htile).hasUniformDensity_uniformDensity hD_pos

/-- Under the Kolountzakis–Lagarias hypotheses, $\int H = (\mathrm{uniformDensity}\,S)^{-1}$. -/
theorem integral_eq_inv_uniformDensity_of_tilesAtLevelAE {d : ℕ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hH_meas : AEStronglyMeasurable H volume)
    (hH_nonneg : 0 ≤ᵐ[volume] H) (hS : S.Countable) (htile : TilesAtLevelAE H S 1) :
    ∫ x, H x ∂volume = (uniformDensity S)⁻¹ :=
  integral_eq_inv_of_tilesAtLevelAE_of_hasUniformDensity hH_meas hH_nonneg hS htile
    (isUniformlyDistributed_of_tilesAtLevelAE hH_meas hH_nonneg hS
      htile).hasUniformDensity_uniformDensity

/-- Under the Kolountzakis–Lagarias hypotheses, $\mathrm{uniformDensity}\,S = (\int H)^{-1}$. -/
theorem uniformDensity_eq_inv_integral_of_tilesAtLevelAE {d : ℕ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hH_meas : AEStronglyMeasurable H volume)
    (hH_nonneg : 0 ≤ᵐ[volume] H) (hS : S.Countable) (htile : TilesAtLevelAE H S 1) :
    uniformDensity S = (∫ x, H x ∂volume)⁻¹ := by
  rw [integral_eq_inv_uniformDensity_of_tilesAtLevelAE hH_meas hH_nonneg hS htile, inv_inv]

/-- One-dimensional Kolountzakis–Lagarias density theorem on $\mathbb{R}$. -/
theorem hasUniformDensityReal_of_tilesAtLevelAEReal {H : ℝ → ℝ} {S : Set ℝ}
    (hH_meas : AEStronglyMeasurable H volume) (hH_nonneg : 0 ≤ᵐ[volume] H)
    (hS : S.Countable) (htile : TilesAtLevelAEReal H S 1) :
    HasUniformDensityReal S (∫⁻ x, ENNReal.ofReal (H x) ∂volume)⁻¹.toReal := by
  have hmp := volume_preserving_finOneMeasEquiv
  have heq : (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ H (ξ 0)) = H ∘ finOneMeasEquiv :=
    funext fun ξ ↦ by simp [finOneMeasEquiv_apply]
  have hdens := hasUniformDensity_of_tilesAtLevelAE
    (heq ▸ hH_meas.comp_measurePreserving hmp) (heq ▸ hmp.quasiMeasurePreserving.ae hH_nonneg)
    (hS.image _) ((tilesAtLevelAE_finOne_iff H S 1).mpr htile)
  have hlint : ∫⁻ ξ : EuclideanSpace ℝ (Fin 1), ENNReal.ofReal (H (ξ 0)) ∂volume =
      ∫⁻ x : ℝ, ENNReal.ofReal (H x) ∂volume := by
    simpa [finOneMeasEquiv_apply] using
      hmp.lintegral_comp_emb finOneMeasEquiv.measurableEmbedding fun x ↦ ENNReal.ofReal (H x)
  rw [hlint] at hdens; exact (hasUniformDensity_image_finOne_iff S _).mp hdens

/-- One-dimensional Kolountzakis–Lagarias $L^1$ integrability corollary on $\mathbb{R}$. -/
theorem integrable_of_tilesAtLevelAEReal_of_hasUniformDensityReal {H : ℝ → ℝ} {S : Set ℝ} {D : ℝ}
    (hH_meas : AEStronglyMeasurable H volume) (hH_nonneg : 0 ≤ᵐ[volume] H)
    (hS : S.Countable) (htile : TilesAtLevelAEReal H S 1)
    (hD : HasUniformDensityReal S D) (hD_pos : 0 < D) : Integrable H volume := by
  have hmp := volume_preserving_finOneMeasEquiv
  have heq : (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ H (ξ 0)) = H ∘ finOneMeasEquiv :=
    funext fun ξ ↦ by simp [finOneMeasEquiv_apply]
  exact (hmp.integrable_comp_emb finOneMeasEquiv.measurableEmbedding).mp <| heq ▸
    integrable_of_tilesAtLevelAE_of_hasUniformDensity
      (heq ▸ hH_meas.comp_measurePreserving hmp) (heq ▸ hmp.quasiMeasurePreserving.ae hH_nonneg)
      (hS.image _) ((tilesAtLevelAE_finOne_iff H S 1).mpr htile)
      ((hasUniformDensity_image_finOne_iff S D).mpr hD) hD_pos

/-- One-dimensional Kolountzakis–Lagarias integral formula on $\mathbb{R}$. -/
theorem integral_eq_inv_of_tilesAtLevelAEReal_of_hasUniformDensityReal {H : ℝ → ℝ} {S : Set ℝ}
    {D : ℝ} (hH_meas : AEStronglyMeasurable H volume) (hH_nonneg : 0 ≤ᵐ[volume] H)
    (hS : S.Countable) (htile : TilesAtLevelAEReal H S 1) (hD : HasUniformDensityReal S D) :
    ∫ x, H x ∂volume = D⁻¹ := by
  have hmp := volume_preserving_finOneMeasEquiv
  have heq : (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ H (ξ 0)) = H ∘ finOneMeasEquiv :=
    funext fun ξ ↦ by simp [finOneMeasEquiv_apply]
  have hint := integral_eq_inv_of_tilesAtLevelAE_of_hasUniformDensity
    (heq ▸ hH_meas.comp_measurePreserving hmp) (heq ▸ hmp.quasiMeasurePreserving.ae hH_nonneg)
    (hS.image _) ((tilesAtLevelAE_finOne_iff H S 1).mpr htile)
    ((hasUniformDensity_image_finOne_iff S D).mpr hD)
  have hcomp : ∫ ξ : EuclideanSpace ℝ (Fin 1), H (ξ 0) ∂volume = ∫ x : ℝ, H x ∂volume := by
    simpa [finOneMeasEquiv_apply] using hmp.integral_comp' (g := H)
  rwa [hcomp] at hint

/-- One-dimensional Kolountzakis–Lagarias density-as-inverse-integral formula on $\mathbb{R}$. -/
theorem eq_inv_integral_of_tilesAtLevelAEReal_of_hasUniformDensityReal {H : ℝ → ℝ} {S : Set ℝ}
    {D : ℝ} (hH_meas : AEStronglyMeasurable H volume) (hH_nonneg : 0 ≤ᵐ[volume] H)
    (hS : S.Countable) (htile : TilesAtLevelAEReal H S 1) (hD : HasUniformDensityReal S D) :
    D = (∫ x, H x ∂volume)⁻¹ := by
  rw [integral_eq_inv_of_tilesAtLevelAEReal_of_hasUniformDensityReal
    hH_meas hH_nonneg hS htile hD, inv_inv]

end MeasureTheory
