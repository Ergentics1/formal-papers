module

public import PaperLib.Geometry.Metric.Busemann
public import PaperLib.Geometry.Metric.BusemannSpace
public import PaperLib.Geometry.Metric.CATZeroPacking.Basic
public import PaperLib.Geometry.Metric.GromovHausdorff.Correspondence
public import PaperLib.GroupTheory.ArithmeticLattice.Cocompact
public import PaperLib.Topology.MetricSpace.BoundedLipschitz
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Topology.MetricSpace.Isometry.Group

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.EMetricSpace.Ascoli

/-!
# CAT(0) Isometries, Euclidean Splitting Rank, Proper Isometry Groups, and Packing

Reusable Layer 3 infrastructure for geodesic completeness, $\ell^2$-product $\mathrm{CAT}(0)$ and
proper spaces, isometry classification and free systoles, Euclidean splitting rank and its upper
semicontinuity under pointed Gromov–Hausdorff limits, local/$\sigma$-compactness of proper
isometry groups, cocompact and bounded-codiameter actions, and $(P_0, r_0)$-packing bounds.

## Main declarations
- `TauCeti.IsGeodesicallyComplete`, `TauCeti.instIsCATZeroSpaceWithLpTwo`,
  `IsometryEquiv.properSpace`, `WithLp.instProperSpaceProdTwo`.
- `IsometryEquiv.translationLength`, `IsometryEquiv.IsElliptic`, `IsometryEquiv.IsHyperbolic`,
  `IsometryEquiv.isElliptic_iff_isBounded_orbit`, `Metric.freeSystoleAt`, `Metric.freeSystoleSpace`.
- `Metric.SplitsEuclideanFactor`, `Metric.HasBoundedEuclideanRank`, `Metric.euclideanRank`,
  `Metric.euclideanRank_euclideanSpace`, `GromovHausdorff.TendstoPointedGH.splitsEuclideanFactor`,
  `GromovHausdorff.TendstoPointedGH.le_euclideanRank`.
- `IsometryEquiv.conjMulEquiv`, `IsometryEquiv.closedBallStab`,
  `IsometryEquiv.isCompact_closedBallStab`, `IsometryEquiv.instLocallyCompactSpace`,
  `IsometryEquiv.instSigmaCompactSpace`, `Metric.IsCocompactAction`,
  `Metric.IsBoundedCodiameterAction`.
- `Metric.exists_isPacked_of_isBoundedCodiameterAction`,
  `Metric.IsPacked.hasBoundedEuclideanRank`, `Metric.IsPacked.two_mul_euclideanRank_le`.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal Pointwise

universe u v

private lemma withLp_dist_two_sq {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (u v : WithLp 2 (X × Y)) : dist u v ^ 2 = dist u.fst v.fst ^ 2 + dist u.snd v.snd ^ 2 := by
  rw [WithLp.prod_dist_two_eq_sqrt, Real.sq_sqrt (by positivity)]

private lemma sqrt_add_sq_le_add (a b c : ℝ) (hc : 0 ≤ c) :
    Real.sqrt (a ^ 2 + (b + c) ^ 2) ≤ Real.sqrt (a ^ 2 + b ^ 2) + c := by
  have h1 : b ≤ Real.sqrt (a ^ 2 + b ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg a])
  have h2 : (Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩

/-! ### 1. Geodesic Completeness and $\ell^2$-Product Proper / $\mathrm{CAT}(0)$ Spaces -/

section GeodesicCompletenessAndProducts

/-- Properness transfers along an isometric equivalence `e : X ≃ᵢ Y`. -/
protected theorem IsometryEquiv.properSpace {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [ProperSpace X] (e : X ≃ᵢ Y) : ProperSpace Y where
  isCompact_closedBall y r := by
    rw [← e.apply_symm_apply y, ← e.image_closedBall]
    exact (isCompact_closedBall (e.symm y) r).image e.continuous

/-- The $\ell^2$ product `WithLp 2 (X × Y)` of two proper pseudometric spaces is proper. -/
instance WithLp.instProperSpaceProdTwo {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [ProperSpace X] [ProperSpace Y] : ProperSpace (WithLp 2 (X × Y)) where
  isCompact_closedBall x r :=
    (((isCompact_closedBall x.fst r).prod (isCompact_closedBall x.snd r)).image
      (WithLp.prod_continuous_toLp 2 X Y)).of_isClosed_subset isClosed_closedBall fun y hy ↦
      ⟨(y.fst, y.snd), ⟨(WithLp.dist_fst_le y x).trans (mem_closedBall.1 hy),
        (WithLp.dist_snd_le y x).trans (mem_closedBall.1 hy)⟩,
        (WithLp.equiv 2 (X × Y)).injective rfl⟩

namespace TauCeti

/-- The $\ell^2$ product `WithLp 2 (X × Y)` of two $\mathrm{CAT}(0)$ metric spaces is
$\mathrm{CAT}(0)$. -/
instance instIsCATZeroSpaceWithLpTwo {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [IsCATZeroSpace X] [IsCATZeroSpace Y] : IsCATZeroSpace (WithLp 2 (X × Y)) where
  toIsGeodesicSpace := inferInstance
  dist_sq_le_of_dist_eq_half {x y m} hx hy z := by
    obtain ⟨hm₁, hm₂⟩ := WithLp.isMetricMidpoint_two_iff.1 (isMetricMidpoint_iff.2 ⟨hx, hy⟩)
    obtain ⟨hx₁, hy₁⟩ := isMetricMidpoint_iff.1 hm₁; obtain ⟨hx₂, hy₂⟩ := isMetricMidpoint_iff.1 hm₂
    linarith [IsCATZeroSpace.dist_sq_le_of_dist_eq_half hx₁ hy₁ z.fst,
      IsCATZeroSpace.dist_sq_le_of_dist_eq_half hx₂ hy₂ z.snd, withLp_dist_two_sq z m,
      withLp_dist_two_sq z x, withLp_dist_two_sq z y, withLp_dist_two_sq x y]

/-- A pseudometric space $X$ is geodesically complete if every minimizing geodesic segment
$\gamma : [0, 1] \to X$ from $x$ to $y$ extends to a unit-speed isometric line
$c : \mathbb{R} \to X$ satisfying $c(t \, d(x, y)) = \gamma(t)$ for all $t \in [0, 1]$. -/
def IsGeodesicallyComplete (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ x y : X, ∀ γ : ℝ → X, IsGeodesicSegment γ x y →
    ∃ c : ℝ → X, Metric.IsIsometricLine c ∧ ∀ t ∈ Icc (0 : ℝ) 1, c (t * dist x y) = γ t

theorem isGeodesicallyComplete_def (X : Type*) [PseudoMetricSpace X] :
    IsGeodesicallyComplete X = (∀ x y : X, ∀ γ : ℝ → X, IsGeodesicSegment γ x y →
      ∃ c : ℝ → X, Metric.IsIsometricLine c ∧ ∀ t ∈ Icc (0 : ℝ) 1, c (t * dist x y) = γ t) := rfl

@[grind =]
theorem isGeodesicallyComplete_iff {X : Type*} [PseudoMetricSpace X] :
    IsGeodesicallyComplete X ↔ ∀ x y : X, ∀ γ : ℝ → X, IsGeodesicSegment γ x y →
      ∃ c : ℝ → X, Metric.IsIsometricLine c ∧ ∀ t ∈ Icc (0 : ℝ) 1, c (t * dist x y) = γ t :=
  Iff.rfl

/-- Geodesic completeness transfers along an isometric equivalence. -/
theorem IsGeodesicallyComplete.of_isometryEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (hX : IsGeodesicallyComplete X) (e : X ≃ᵢ Y) :
    IsGeodesicallyComplete Y := fun x y γ hγ ↦ by
  obtain ⟨c, hc_line, hc_ext⟩ :=
    hX (e.symm x) (e.symm y) (e.symm ∘ γ) (hγ.comp_isometry e.symm.isometry)
  refine ⟨e ∘ c, Metric.isIsometricLine_iff.2 fun s t ↦ ?_, fun t ht ↦ ?_⟩
  · simpa only [Function.comp_apply, e.dist_eq] using Metric.isIsometricLine_iff.1 hc_line s t
  · simp only [Function.comp_apply, e.symm.dist_eq] at hc_ext ⊢
    rw [hc_ext t ht, e.apply_symm_apply]

/-- Geodesic completeness is invariant under isometric equivalence. -/
theorem _root_.IsometryEquiv.isGeodesicallyComplete_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) : IsGeodesicallyComplete X ↔ IsGeodesicallyComplete Y :=
  ⟨fun h ↦ h.of_isometryEquiv e, fun h ↦ h.of_isometryEquiv e.symm⟩

/-- Every nontrivial Euclidean space `EuclideanSpace ℝ (Fin (k + 1))` is geodesically complete. -/
theorem isGeodesicallyComplete_euclideanSpace (k : ℕ) :
    IsGeodesicallyComplete (EuclideanSpace ℝ (Fin (k + 1))) := fun x y γ hγ ↦ by
  rcases eq_or_ne x y with rfl | hxy
  · refine ⟨fun s ↦ x + s • EuclideanSpace.single 0 1,
      Metric.isIsometricLine_iff.2 fun s t ↦ ?_, fun t ht ↦ ?_⟩
    · rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]; simp
    · have hd0 : dist x (γ t) = 0 := by simpa [dist_self] using hγ.dist_source_apply ht
      dsimp only; rw [dist_self, mul_zero, zero_smul, add_zero, (dist_eq_zero.1 hd0).symm]
  · have hpos : 0 < dist x y := dist_pos.2 hxy
    let v : EuclideanSpace ℝ (Fin (k + 1)) := (dist x y)⁻¹ • (y - x)
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos), ← dist_eq_norm',
        inv_mul_cancel₀ hpos.ne']
    refine ⟨fun s ↦ x + s • v, Metric.isIsometricLine_iff.2 fun s t ↦ ?_, fun t ht ↦ ?_⟩
    · rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, hv,
        mul_one]
    · rw [hγ.eq_lineMap ht, AffineMap.lineMap_apply_module']; dsimp only [v]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one, add_comm (t • (y - x)) x]

private lemma coord_geodesic_bound_of_sq {d d₁ d₂ s t u₁ u₂ v₁ v₂ w₁ w₂ : ℝ}
    (hs0 : 0 ≤ s) (hst : 0 ≤ t - s) (ht1 : 0 ≤ 1 - t) (hd_sq : d ^ 2 = d₁ ^ 2 + d₂ ^ 2)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hu : u₁ ^ 2 + u₂ ^ 2 = (s * d) ^ 2)
    (hv : v₁ ^ 2 + v₂ ^ 2 = ((t - s) * d) ^ 2) (hw : w₁ ^ 2 + w₂ ^ 2 = ((1 - t) * d) ^ 2)
    (htri₁ : d₁ ≤ u₁ + v₁ + w₁) (htri₂ : d₂ ≤ u₂ + v₂ + w₂) :
    v₁ ≤ (t - s) * d₁ ∧ v₂ ≤ (t - s) * d₂ := by
  have hcs {p₁ p₂ α : ℝ} (hα : 0 ≤ α) (hp : p₁ ^ 2 + p₂ ^ 2 = (α * d) ^ 2) :
      p₁ * d₁ + p₂ * d₂ ≤ α * d ^ 2 := by
    have : (p₁ * d₁ + p₂ * d₂) ^ 2 ≤ (α * d ^ 2) ^ 2 := by nlinarith [sq_nonneg (p₁ * d₂ - p₂ * d₁)]
    nlinarith [mul_nonneg hα (sq_nonneg d)]
  have hsum_d : s * d ^ 2 + (t - s) * d ^ 2 + (1 - t) * d ^ 2 = d₁ ^ 2 + d₂ ^ 2 := by
    linear_combination hd_sq
  have heq : v₁ * d₁ + v₂ * d₂ = (t - s) * d ^ 2 := by
    nlinarith [hcs hs0 hu, hcs hst hv, hcs ht1 hw]
  have hzero : (v₁ - (t - s) * d₁) ^ 2 + (v₂ - (t - s) * d₂) ^ 2 = 0 := by
    linear_combination hv - (t - s) ^ 2 * hd_sq - 2 * (t - s) * heq
  exact ⟨by nlinarith [sq_nonneg (v₂ - (t - s) * d₂)],
    by nlinarith [sq_nonneg (v₁ - (t - s) * d₁)]⟩

private lemma isGeodesicSegment_fst_snd_of_withLp_two {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] {x y : WithLp 2 (X × Y)} {γ : ℝ → WithLp 2 (X × Y)}
    (hγ : IsGeodesicSegment γ x y) :
    IsGeodesicSegment (fun t ↦ (γ t).fst) x.fst y.fst ∧
      IsGeodesicSegment (fun t ↦ (γ t).snd) x.snd y.snd := by
  have hstep {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
      dist (γ s).fst (γ t).fst ≤ (t - s) * dist x.fst y.fst ∧
        dist (γ s).snd (γ t).snd ≤ (t - s) * dist x.snd y.snd := by
    have hu : dist x.fst (γ s).fst ^ 2 + dist x.snd (γ s).snd ^ 2 = (s * dist x y) ^ 2 := by
      rw [← withLp_dist_two_sq, hγ.dist_source_apply hs]
    have hv : dist (γ s).fst (γ t).fst ^ 2 + dist (γ s).snd (γ t).snd ^ 2 =
        ((t - s) * dist x y) ^ 2 := by
      rw [← withLp_dist_two_sq, hγ.dist_eq s hs t ht, mul_pow, sq_abs,
        show (s - t) ^ 2 = (t - s) ^ 2 by ring, ← mul_pow]
    have hw : dist (γ t).fst y.fst ^ 2 + dist (γ t).snd y.snd ^ 2 = ((1 - t) * dist x y) ^ 2 := by
      rw [← withLp_dist_two_sq, hγ.dist_apply_target ht]
    exact coord_geodesic_bound_of_sq hs.1 (sub_nonneg.2 hst) (sub_nonneg.2 ht.2)
      (withLp_dist_two_sq x y) dist_nonneg dist_nonneg hu hv hw
      ((dist_triangle x.fst (γ s).fst y.fst).trans
        (by linarith [dist_triangle (γ s).fst (γ t).fst y.fst]))
      ((dist_triangle x.snd (γ s).snd y.snd).trans
        (by linarith [dist_triangle (γ s).snd (γ t).snd y.snd]))
  exact ⟨isGeodesicSegment_of_dist_le (congr_arg WithLp.fst hγ.source)
      (congr_arg WithLp.fst hγ.target) fun s hs t ht hst ↦ (hstep hs ht hst).1,
    isGeodesicSegment_of_dist_le (congr_arg WithLp.snd hγ.source)
      (congr_arg WithLp.snd hγ.target) fun s hs t ht hst ↦ (hstep hs ht hst).2⟩

/-- The $\ell^2$ product `WithLp 2 (X × Y)` of two geodesically complete metric spaces is
geodesically complete. -/
theorem isGeodesicallyComplete_withLp_two {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (hX : IsGeodesicallyComplete X) (hY : IsGeodesicallyComplete Y) :
    IsGeodesicallyComplete (WithLp 2 (X × Y)) := fun x y γ hγ ↦ by
  obtain ⟨hγ₁, hγ₂⟩ := isGeodesicSegment_fst_snd_of_withLp_two hγ
  obtain ⟨c₁, hc₁_line, hc₁_ext⟩ := hX x.fst y.fst (fun t ↦ (γ t).fst) hγ₁
  obtain ⟨c₂, hc₂_line, hc₂_ext⟩ := hY x.snd y.snd (fun t ↦ (γ t).snd) hγ₂
  rcases eq_or_ne (dist x y) 0 with hd0 | hd_ne
  · have hc₁0 : c₁ 0 = x.fst := by
      simpa only [zero_mul, hγ.source] using hc₁_ext 0 (left_mem_Icc.2 zero_le_one)
    refine ⟨fun s ↦ WithLp.toLp 2 (c₁ s, x.snd),
      Metric.isIsometricLine_iff.2 fun s t ↦ ?_, fun t ht ↦ ?_⟩
    · rw [WithLp.prod_dist_two_eq_sqrt]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, Metric.isIsometricLine_iff.1 hc₁_line s t,
        dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.sqrt_sq_eq_abs, abs_abs]
    · have hγt : γ t = x := dist_eq_zero.1 <| by
        rw [dist_comm, hγ.dist_source_apply ht, hd0, mul_zero]
      dsimp only; rw [hγt, hd0, mul_zero, hc₁0]; exact (WithLp.equiv 2 (X × Y)).injective rfl
  · let d := dist x y; let a₁ := dist x.fst y.fst / d; let a₂ := dist x.snd y.snd / d
    have ha_sq : a₁ ^ 2 + a₂ ^ 2 = 1 := by
      dsimp only [a₁, a₂]
      rw [div_pow, div_pow, ← add_div, ← withLp_dist_two_sq x y, div_self (pow_ne_zero 2 hd_ne)]
    refine ⟨fun s ↦ WithLp.toLp 2 (c₁ (s * a₁), c₂ (s * a₂)),
      Metric.isIsometricLine_iff.2 fun s t ↦ ?_, fun t ht ↦ ?_⟩
    · rw [WithLp.prod_dist_two_eq_sqrt]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, Metric.isIsometricLine_iff.1 hc₁_line,
        Metric.isIsometricLine_iff.1 hc₂_line, ← sub_mul, sq_abs]
      rw [mul_pow, mul_pow, ← mul_add, ha_sq, mul_one, Real.sqrt_sq_eq_abs]
    · have hmul₁ : t * d * a₁ = t * dist x.fst y.fst := by dsimp only [a₁, d]; field_simp [hd_ne]
      have hmul₂ : t * d * a₂ = t * dist x.snd y.snd := by dsimp only [a₂, d]; field_simp [hd_ne]
      change WithLp.toLp 2 (c₁ (t * d * a₁), c₂ (t * d * a₂)) = γ t
      rw [hmul₁, hmul₂, hc₁_ext t ht, hc₂_ext t ht]; exact (WithLp.equiv 2 (X × Y)).injective rfl

/-- If $X$ is geodesically complete and $Y$ is a nonempty subsingleton metric space, then
`WithLp 2 (X × Y)` is geodesically complete. -/
theorem isGeodesicallyComplete_withLp_two_of_subsingleton {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] [Subsingleton Y] [Nonempty Y] (hX : IsGeodesicallyComplete X) :
    IsGeodesicallyComplete (WithLp 2 (X × Y)) := by
  let y₀ : Y := Classical.arbitrary Y
  let _ : Unique Y := ⟨⟨y₀⟩, fun y ↦ Subsingleton.elim y y₀⟩
  exact hX.of_isometryEquiv (IsometryEquiv.withLpProdUnique 2 X Y).symm

end TauCeti

end GeodesicCompletenessAndProducts

/-! ### 2. Translation Length, Elliptic / Hyperbolic Isometries, and Free Systole -/

section IsometryClassificationAndSystole

namespace IsometryEquiv

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- The translation length $\ell(g) = \inf_{x \in X} d(x, g(x))$ of $g : X \simeq_i X$. -/
noncomputable def translationLength (g : X ≃ᵢ X) : ℝ := ⨅ x : X, dist x (g x)

theorem translationLength_def (g : X ≃ᵢ X) : g.translationLength = ⨅ x : X, dist x (g x) := rfl

@[simp, grind ←]
theorem translationLength_nonneg (g : X ≃ᵢ X) : 0 ≤ g.translationLength :=
  Real.iInf_nonneg fun _ ↦ dist_nonneg

/-- For every point $x \in X$, $\ell(g) \le d(x, g(x))$. -/
theorem translationLength_le_dist (g : X ≃ᵢ X) (x : X) : g.translationLength ≤ dist x (g x) :=
  ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact dist_nonneg⟩ x

/-- Lower bound criterion for `IsometryEquiv.translationLength` on a nonempty space. -/
theorem le_translationLength [Nonempty X] {g : X ≃ᵢ X} {c : ℝ} (hc : ∀ x : X, c ≤ dist x (g x)) :
    c ≤ g.translationLength := le_ciInf hc

@[simp, grind =]
theorem translationLength_one : (1 : X ≃ᵢ X).translationLength = 0 := by
  simp [translationLength_def]

@[simp, grind =]
theorem translationLength_inv (g : X ≃ᵢ X) : g⁻¹.translationLength = g.translationLength := by
  rw [translationLength_def, translationLength_def,
    ← Equiv.iInf_comp g.toEquiv (g := fun x ↦ dist x (g⁻¹ x))]
  exact iInf_congr fun x ↦ by rw [coe_toEquiv, inv_apply_self, dist_comm]

/-- Conjugating an isometry by `e : X ≃ᵢ Y` preserves translation length. -/
theorem translationLength_eq_of_isometryEquiv {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) (g : X ≃ᵢ X) :
    (e.symm.trans (g.trans e)).translationLength = g.translationLength := by
  rw [translationLength_def, translationLength_def,
    ← Equiv.iInf_comp e.toEquiv (g := fun y ↦ dist y ((e.symm.trans (g.trans e)) y))]
  exact iInf_congr fun x ↦ by simp [e.dist_eq]

@[simp, grind =]
theorem translationLength_conj (h g : X ≃ᵢ X) :
    (h * g * h⁻¹).translationLength = g.translationLength :=
  translationLength_eq_of_isometryEquiv h g

/-- An isometry $g : X \simeq_i X$ is elliptic if it fixes at least one point of $X$. -/
def IsElliptic (g : X ≃ᵢ X) : Prop := ∃ x : X, g x = x

theorem isElliptic_def (g : X ≃ᵢ X) : g.IsElliptic = ∃ x : X, g x = x := rfl

@[grind =]
theorem isElliptic_iff {g : X ≃ᵢ X} : g.IsElliptic ↔ ∃ x : X, g x = x := Iff.rfl

/-- Every elliptic isometry has translation length $0$. -/
theorem IsElliptic.translationLength_eq_zero {g : X ≃ᵢ X} (hg : g.IsElliptic) :
    g.translationLength = 0 :=
  let ⟨x, hx⟩ := hg
  le_antisymm ((g.translationLength_le_dist x).trans_eq (by rw [hx, dist_self]))
    g.translationLength_nonneg

@[simp, grind ←]
theorem isElliptic_one [Nonempty X] : (1 : X ≃ᵢ X).IsElliptic := ⟨Classical.arbitrary X, rfl⟩

@[simp, grind =]
theorem isElliptic_inv_iff {g : X ≃ᵢ X} : g⁻¹.IsElliptic ↔ g.IsElliptic :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨x, by simpa using congr_arg (⇑g) hx.symm⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, by simpa using congr_arg (⇑g⁻¹) hx.symm⟩⟩

/-- Conjugating an isometry by `e : X ≃ᵢ Y` preserves ellipticity. -/
theorem isElliptic_iff_of_isometryEquiv {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) {g : X ≃ᵢ X} : (e.symm.trans (g.trans e)).IsElliptic ↔ g.IsElliptic :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, by simpa using congr_arg e.symm hy⟩, fun ⟨x, hx⟩ ↦ ⟨e x, by simp [hx]⟩⟩

@[simp, grind =]
theorem isElliptic_conj_iff (h : X ≃ᵢ X) {g : X ≃ᵢ X} : (h * g * h⁻¹).IsElliptic ↔ g.IsElliptic :=
  isElliptic_iff_of_isometryEquiv h

/-- An isometry $g : X \simeq_i X$ is hyperbolic (axial) if $\ell(g) > 0$ and $\ell(g) = d(x, g(x))$
for some $x \in X$. -/
def IsHyperbolic (g : X ≃ᵢ X) : Prop :=
  0 < g.translationLength ∧ ∃ x : X, dist x (g x) = g.translationLength

theorem isHyperbolic_def (g : X ≃ᵢ X) :
    g.IsHyperbolic = (0 < g.translationLength ∧ ∃ x : X, dist x (g x) = g.translationLength) := rfl

@[grind =]
theorem isHyperbolic_iff {g : X ≃ᵢ X} :
    g.IsHyperbolic ↔ 0 < g.translationLength ∧ ∃ x : X, dist x (g x) = g.translationLength :=
  Iff.rfl

/-- A hyperbolic isometry is never elliptic. -/
theorem IsHyperbolic.not_isElliptic {g : X ≃ᵢ X} (hg : g.IsHyperbolic) : ¬ g.IsElliptic :=
  fun he ↦ hg.1.ne' he.translationLength_eq_zero

@[simp, grind =]
theorem isHyperbolic_inv_iff {g : X ≃ᵢ X} : g⁻¹.IsHyperbolic ↔ g.IsHyperbolic := by
  simp only [isHyperbolic_iff, translationLength_inv]
  exact and_congr_right fun _ ↦ ⟨fun ⟨x, hx⟩ ↦ ⟨g⁻¹ x, by rwa [apply_inv_self, dist_comm]⟩,
    fun ⟨x, hx⟩ ↦ ⟨g x, by rwa [inv_apply_self, dist_comm]⟩⟩

/-- Conjugating an isometry by `e : X ≃ᵢ Y` preserves hyperbolicity. -/
theorem isHyperbolic_iff_of_isometryEquiv {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) {g : X ≃ᵢ X} : (e.symm.trans (g.trans e)).IsHyperbolic ↔ g.IsHyperbolic := by
  simp only [isHyperbolic_iff, translationLength_eq_of_isometryEquiv]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, by rwa [← e.dist_eq, e.apply_symm_apply]⟩,
      fun ⟨x, hx⟩ ↦ ⟨e x, by simpa [e.dist_eq] using hx⟩⟩

@[simp, grind =]
theorem isHyperbolic_conj_iff (h : X ≃ᵢ X) {g : X ≃ᵢ X} :
    (h * g * h⁻¹).IsHyperbolic ↔ g.IsHyperbolic := isHyperbolic_iff_of_isometryEquiv h

end PseudoMetric

section CATZeroBruhatTits

private lemma pow_apply_eq_self {X : Type*} [PseudoMetricSpace X] {g : X ≃ᵢ X} {x : X}
    (hx : g x = x) : ∀ k : ℕ, (g ^ k) x = x
  | 0 => rfl
  | k + 1 => by rw [pow_succ', mul_apply, pow_apply_eq_self hx k, hx]

private lemma zpow_apply_eq_self {X : Type*} [PseudoMetricSpace X] {g : X ≃ᵢ X} {x : X}
    (hx : g x = x) : ∀ n : ℤ, (g ^ n) x = x
  | (k : ℕ) => by rw [zpow_natCast, pow_apply_eq_self hx k]
  | .negSucc k => (g ^ (k + 1)).injective <| by
    rw [zpow_negSucc, apply_inv_self, pow_apply_eq_self hx (k + 1)]

/-- **Bruhat–Tits fixed-point characterization of elliptic isometries**: on a complete
$\mathrm{CAT}(0)$ metric space $X$, $g : X \simeq_i X$ is elliptic iff some cyclic
$\langle g \rangle$-orbit `{g ^ n x₀ | n : ℤ}` is bounded. -/
theorem isElliptic_iff_isBounded_orbit {X : Type*} [MetricSpace X] [CompleteSpace X]
    [TauCeti.IsCATZeroSpace X] (g : X ≃ᵢ X) :
    g.IsElliptic ↔ ∃ x₀ : X, Bornology.IsBounded (range fun n : ℤ ↦ (g ^ n) x₀) := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, Bornology.isBounded_singleton (x := x) |>.subset ?_⟩,
    fun ⟨x₀, hbdd⟩ ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩; exact mem_singleton_iff.2 (zpow_apply_eq_self hx n)
  · have horb : Bornology.IsBounded (MulAction.orbit (Subgroup.zpowers g) x₀) := hbdd.subset <| by
      rintro y ⟨h, rfl⟩; obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 h.2
      exact ⟨n, congr_arg (fun f : X ≃ᵢ X ↦ f x₀) hn⟩
    obtain ⟨c, hc⟩ :=
      TauCeti.IsCATZeroSpace.exists_fixedPoint_of_isBounded_orbit (G := Subgroup.zpowers g) horb
    exact ⟨c, hc ⟨g, Subgroup.mem_zpowers g⟩⟩

/-- If `closure (Subgroup.zpowers g)` is compact in `X ≃ᵢ X` on a nonempty complete
$\mathrm{CAT}(0)$ metric space $X$, then $g$ is elliptic. -/
theorem isElliptic_of_isCompact_closure_zpowers {X : Type*} [MetricSpace X] [CompleteSpace X]
    [TauCeti.IsCATZeroSpace X] [Nonempty X] {g : X ≃ᵢ X}
    (hK : IsCompact (closure (Subgroup.zpowers g : Set (X ≃ᵢ X)))) : g.IsElliptic := by
  let x₀ : X := Classical.arbitrary X
  refine (isElliptic_iff_isBounded_orbit g).2 ⟨x₀, (hK.image (continuous_id.eval continuous_const) :
    IsCompact ((fun h : X ≃ᵢ X ↦ h x₀) ''
      closure (Subgroup.zpowers g : Set (X ≃ᵢ X)))).isBounded.subset ?_⟩
  rintro _ ⟨n, rfl⟩
  exact ⟨g ^ n, subset_closure (Subgroup.zpow_mem _ (Subgroup.mem_zpowers g) n), rfl⟩

end CATZeroBruhatTits

end IsometryEquiv

namespace Metric

section FreeSystole

variable {X : Type*} [PseudoMetricSpace X]

/-- Pointwise free systole of $G \le \mathrm{Isom}(X)$ at $x \in X$, valued in `ℝ≥0∞`. -/
noncomputable def freeSystoleAt (G : Subgroup (X ≃ᵢ X)) (x : X) : ℝ≥0∞ :=
  ⨅ g ∈ {g ∈ G | ¬ g.IsElliptic}, edist x (g x)

/-- Global free systole $\mathrm{sys}_{\mathrm{free}}(G) = \inf_{x \in X}
\mathrm{sys}_{\mathrm{free}}(G, x)$ of $G \le \mathrm{Isom}(X)$. -/
noncomputable def freeSystoleSpace (G : Subgroup (X ≃ᵢ X)) : ℝ≥0∞ := ⨅ x : X, freeSystoleAt G x

theorem freeSystoleAt_def (G : Subgroup (X ≃ᵢ X)) (x : X) :
    freeSystoleAt G x = ⨅ g ∈ {g ∈ G | ¬ g.IsElliptic}, edist x (g x) := rfl

theorem freeSystoleSpace_def (G : Subgroup (X ≃ᵢ X)) :
    freeSystoleSpace G = ⨅ x : X, freeSystoleAt G x := rfl

/-- `Metric.freeSystoleSpace` is bounded above by `Metric.freeSystoleAt` at every point. -/
theorem freeSystoleSpace_le_freeSystoleAt (G : Subgroup (X ≃ᵢ X)) (x : X) :
    freeSystoleSpace G ≤ freeSystoleAt G x := iInf_le _ x

/-- At any point $x$ and non-elliptic element $g \in G$, `freeSystoleAt G x ≤ edist x (g x)`. -/
theorem freeSystoleAt_le_edist {G : Subgroup (X ≃ᵢ X)} (x : X) {g : X ≃ᵢ X}
    (hgG : g ∈ G) (hgE : ¬ g.IsElliptic) : freeSystoleAt G x ≤ edist x (g x) :=
  iInf₂_le (f := fun (g : X ≃ᵢ X) _ ↦ edist x (g x)) g ⟨hgG, hgE⟩

/-- For any non-elliptic $g \in G$, `freeSystoleSpace G ≤ ENNReal.ofReal g.translationLength`. -/
theorem freeSystoleSpace_le_ofReal_translationLength [Nonempty X] {G : Subgroup (X ≃ᵢ X)}
    {g : X ≃ᵢ X} (hgG : g ∈ G) (hgE : ¬ g.IsElliptic) :
    freeSystoleSpace G ≤ ENNReal.ofReal g.translationLength := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_real : 0 < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ :=
    (csInf_lt_iff ⟨0, by rintro _ ⟨y, rfl⟩; exact dist_nonneg⟩ (range_nonempty _)).1
      (lt_add_of_pos_right g.translationLength hε_real)
  exact (freeSystoleSpace_le_freeSystoleAt G x).trans <| (freeSystoleAt_le_edist x hgG hgE).trans <|
    (edist_dist x (g x)).trans_le <| (ENNReal.ofReal_le_ofReal hx.le).trans_eq <| by
      rw [ENNReal.ofReal_add g.translationLength_nonneg hε_real.le, ENNReal.ofReal_coe_nnreal]

/-- When every element of $G$ is elliptic, `freeSystoleAt G x = ⊤`. -/
theorem freeSystoleAt_eq_top_of_forall_isElliptic {G : Subgroup (X ≃ᵢ X)}
    (h : ∀ g ∈ G, g.IsElliptic) (x : X) : freeSystoleAt G x = ⊤ :=
  iInf_eq_top.2 fun g ↦ iInf_eq_top.2 fun hg ↦ (hg.2 (h g hg.1)).elim

/-- When every element of $G$ is elliptic, `freeSystoleSpace G = ⊤`. -/
theorem freeSystoleSpace_eq_top_of_forall_isElliptic {G : Subgroup (X ≃ᵢ X)}
    (h : ∀ g ∈ G, g.IsElliptic) : freeSystoleSpace G = ⊤ :=
  iInf_eq_top.2 fun x ↦ freeSystoleAt_eq_top_of_forall_isElliptic h x

/-- Isometric conjugation isomorphism `(X ≃ᵢ X) ≃ₜ* (Y ≃ᵢ Y)` induced by `e : X ≃ᵢ Y`. -/
def _root_.IsometryEquiv.conjMulEquiv {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (e : X ≃ᵢ Y) : (X ≃ᵢ X) ≃ₜ* (Y ≃ᵢ Y) where
  toFun g := (e.symm.trans g).trans e
  invFun h := (e.trans h).trans e.symm
  left_inv g := IsometryEquiv.ext fun _ ↦ by simp
  right_inv h := IsometryEquiv.ext fun _ ↦ by simp
  map_mul' g₁ g₂ := IsometryEquiv.ext fun _ ↦ by simp
  continuous_toFun := IsometryEquiv.continuous_iff.2 fun y ↦
    e.continuous.comp (continuous_id.eval continuous_const)
  continuous_invFun := IsometryEquiv.continuous_iff.2 fun x ↦
    e.symm.continuous.comp (continuous_id.eval continuous_const)

theorem _root_.IsometryEquiv.conjMulEquiv_def {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] (e : X ≃ᵢ Y) (g : X ≃ᵢ X) :
    e.conjMulEquiv g = (e.symm.trans g).trans e := rfl

@[simp, grind =]
theorem _root_.IsometryEquiv.conjMulEquiv_apply {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] (e : X ≃ᵢ Y) (g : X ≃ᵢ X) :
    e.conjMulEquiv g = (e.symm.trans g).trans e := rfl

@[simp]
theorem _root_.IsometryEquiv.conjMulEquiv_symm {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] (e : X ≃ᵢ Y) :
    e.conjMulEquiv.symm = e.symm.conjMulEquiv := rfl

@[simp]
theorem _root_.IsometryEquiv.conjMulEquiv_refl (X : Type*) [PseudoEMetricSpace X] :
    (IsometryEquiv.refl X).conjMulEquiv = ContinuousMulEquiv.refl (X ≃ᵢ X) := by
  ext g x; rfl

/-- Conjugation respects composition of isometric equivalences. -/
theorem _root_.IsometryEquiv.conjMulEquiv_trans {X Y Z : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] [PseudoEMetricSpace Z] (F : X ≃ᵢ Y) (G : Y ≃ᵢ Z) :
    (F.trans G).conjMulEquiv = F.conjMulEquiv.trans G.conjMulEquiv := by
  ext g z; simp

@[simp]
theorem freeSystoleAt_map_conjMulEquiv {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) (G : Subgroup (X ≃ᵢ X)) (x : X) :
    freeSystoleAt (G.map (e.conjMulEquiv : (X ≃ᵢ X) →* (Y ≃ᵢ Y))) (e x) = freeSystoleAt G x := by
  refine le_antisymm (le_iInf₂ fun g ⟨hgG, hgE⟩ ↦ ?_) (le_iInf₂ fun h ⟨hhG, hhE⟩ ↦ ?_)
  · exact (freeSystoleAt_le_edist (e x) (Subgroup.mem_map_of_mem _ hgG)
      (mt (IsometryEquiv.isElliptic_iff_of_isometryEquiv e).1 hgE)).trans_eq (by
      change edist (e x) (e (g (e.symm (e x)))) = edist x (g x)
      rw [e.symm_apply_apply, e.edist_eq])
  · obtain ⟨g, hgG, rfl⟩ := Subgroup.mem_map.1 hhG
    exact (freeSystoleAt_le_edist x hgG
      (mt (IsometryEquiv.isElliptic_iff_of_isometryEquiv e).2 hhE)).trans_eq (by
      change edist x (g x) = edist (e x) (e (g (e.symm (e x))))
      rw [e.symm_apply_apply, e.edist_eq])

@[simp]
theorem freeSystoleSpace_map_conjMulEquiv {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) (G : Subgroup (X ≃ᵢ X)) :
    freeSystoleSpace (G.map (e.conjMulEquiv : (X ≃ᵢ X) →* (Y ≃ᵢ Y))) = freeSystoleSpace G := by
  rw [freeSystoleSpace_def, freeSystoleSpace_def, ← Equiv.iInf_comp e.toEquiv
    (g := freeSystoleAt (G.map (e.conjMulEquiv : (X ≃ᵢ X) →* (Y ≃ᵢ Y))))]
  exact iInf_congr fun x ↦ freeSystoleAt_map_conjMulEquiv e G x

@[simp]
theorem freeSystoleAt_conj (h : X ≃ᵢ X) (G : Subgroup (X ≃ᵢ X)) (x : X) :
    freeSystoleAt (G.map (MulAut.conj h : (X ≃ᵢ X) →* (X ≃ᵢ X))) (h x) = freeSystoleAt G x := by
  rw [show (MulAut.conj h : (X ≃ᵢ X) →* (X ≃ᵢ X)) = (h.conjMulEquiv : (X ≃ᵢ X) →* (X ≃ᵢ X)) from
    MonoidHom.ext fun _ ↦ IsometryEquiv.ext fun _ ↦ rfl, freeSystoleAt_map_conjMulEquiv]

@[simp]
theorem freeSystoleSpace_conj (h : X ≃ᵢ X) (G : Subgroup (X ≃ᵢ X)) :
    freeSystoleSpace (G.map (MulAut.conj h : (X ≃ᵢ X) →* (X ≃ᵢ X))) = freeSystoleSpace G := by
  rw [show (MulAut.conj h : (X ≃ᵢ X) →* (X ≃ᵢ X)) = (h.conjMulEquiv : (X ≃ᵢ X) →* (X ≃ᵢ X)) from
    MonoidHom.ext fun _ ↦ IsometryEquiv.ext fun _ ↦ rfl, freeSystoleSpace_map_conjMulEquiv]

end FreeSystole

end Metric

end IsometryClassificationAndSystole

/-! ### 3. Euclidean Splitting Rank and Pointed Gromov–Hausdorff Upper Semicontinuity -/

section EuclideanRankAndGHStability

private noncomputable def euclideanSpaceAddEquivProd (m n : ℕ) :
    EuclideanSpace ℝ (Fin (m + n)) ≃ᵢ
      WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Fin m ⊕ Fin n ↦ ℝ))).toIsometryEquiv

namespace Metric

/-- A metric space `X : Type u` splits off `EuclideanSpace ℝ (Fin k)` if there exists
`Y : Type u` with `X ≃ᵢ WithLp 2 (Y × EuclideanSpace ℝ (Fin k))`. -/
def SplitsEuclideanFactor (X : Type u) [MetricSpace X] (k : ℕ) : Prop :=
  ∃ (Y : Type u) (_ : MetricSpace Y), Nonempty (X ≃ᵢ WithLp 2 (Y × EuclideanSpace ℝ (Fin k)))

theorem splitsEuclideanFactor_def (X : Type u) [MetricSpace X] (k : ℕ) :
    SplitsEuclideanFactor X k =
      ∃ (Y : Type u) (_ : MetricSpace Y), Nonempty (X ≃ᵢ WithLp 2 (Y × EuclideanSpace ℝ (Fin k))) :=
  rfl

@[grind =]
theorem splitsEuclideanFactor_iff {X : Type u} [MetricSpace X] {k : ℕ} :
    SplitsEuclideanFactor X k ↔
      ∃ (Y : Type u) (_ : MetricSpace Y), Nonempty (X ≃ᵢ WithLp 2 (Y × EuclideanSpace ℝ (Fin k))) :=
  Iff.rfl

@[simp, grind ←]
theorem splitsEuclideanFactor_zero (X : Type u) [MetricSpace X] : SplitsEuclideanFactor X 0 :=
  ⟨X, inferInstance, ⟨(IsometryEquiv.withLpProdUnique 2 X (EuclideanSpace ℝ (Fin 0))).symm⟩⟩

/-- `Metric.SplitsEuclideanFactor` transfers along an isometric equivalence `X ≃ᵢ Z`. -/
theorem SplitsEuclideanFactor.of_isometryEquiv {X Z : Type u} [MetricSpace X] [MetricSpace Z]
    {k : ℕ} (h : SplitsEuclideanFactor X k) (e : X ≃ᵢ Z) : SplitsEuclideanFactor Z k :=
  let ⟨Y, mY, ⟨eX⟩⟩ := h; ⟨Y, mY, ⟨e.symm.trans eX⟩⟩

/-- `Metric.SplitsEuclideanFactor` is invariant under isometric equivalences in `Type u`. -/
theorem _root_.IsometryEquiv.splitsEuclideanFactor_iff {X Z : Type u} [MetricSpace X]
    [MetricSpace Z] (e : X ≃ᵢ Z) {k : ℕ} :
    SplitsEuclideanFactor X k ↔ SplitsEuclideanFactor Z k :=
  ⟨fun h ↦ h.of_isometryEquiv e, fun h ↦ h.of_isometryEquiv e.symm⟩

/-- Downward monotonicity of `Metric.SplitsEuclideanFactor` ($m \le k$). -/
theorem SplitsEuclideanFactor.mono {X : Type u} [MetricSpace X] {m k : ℕ} (hmk : m ≤ k)
    (h : SplitsEuclideanFactor X k) : SplitsEuclideanFactor X m := by
  obtain ⟨Y, mY, ⟨eX⟩⟩ := h; let _ : MetricSpace Y := mY
  let eFin := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (Nat.sub_add_cancel hmk).symm)
  exact ⟨WithLp 2 (Y × EuclideanSpace ℝ (Fin (k - m))), inferInstance,
    ⟨(eX.trans ((IsometryEquiv.refl Y).withLpProdCongr 2
        (eFin.toIsometryEquiv.trans (euclideanSpaceAddEquivProd (k - m) m)))).trans
      (IsometryEquiv.withLpProdAssoc 2 Y (EuclideanSpace ℝ (Fin (k - m)))
        (EuclideanSpace ℝ (Fin m))).symm⟩⟩

/-- Product additivity of `Metric.SplitsEuclideanFactor` under $\ell^2$ products. -/
theorem SplitsEuclideanFactor.prod {X₁ X₂ : Type u} [MetricSpace X₁] [MetricSpace X₂]
    {k₁ k₂ : ℕ} (h₁ : SplitsEuclideanFactor X₁ k₁) (h₂ : SplitsEuclideanFactor X₂ k₂) :
    SplitsEuclideanFactor (WithLp 2 (X₁ × X₂)) (k₁ + k₂) := by
  obtain ⟨Y₁, mY₁, ⟨e₁⟩⟩ := h₁; obtain ⟨Y₂, mY₂, ⟨e₂⟩⟩ := h₂
  let _ : MetricSpace Y₁ := mY₁; let _ : MetricSpace Y₂ := mY₂
  let E₁ := EuclideanSpace ℝ (Fin k₁); let E₂ := EuclideanSpace ℝ (Fin k₂)
  have hmid : WithLp 2 (WithLp 2 (Y₁ × E₁) × WithLp 2 (Y₂ × E₂)) ≃ᵢ
      WithLp 2 (WithLp 2 (Y₁ × Y₂) × WithLp 2 (E₁ × E₂)) :=
    ((IsometryEquiv.withLpProdAssoc 2 Y₁ E₁ (WithLp 2 (Y₂ × E₂))).trans
      ((IsometryEquiv.refl Y₁).withLpProdCongr 2
        (((IsometryEquiv.withLpProdAssoc 2 E₁ Y₂ E₂).symm.trans
          ((IsometryEquiv.withLpProdComm 2 E₁ Y₂).withLpProdCongr 2 (IsometryEquiv.refl E₂))).trans
          (IsometryEquiv.withLpProdAssoc 2 Y₂ E₁ E₂)))).trans
      (IsometryEquiv.withLpProdAssoc 2 Y₁ Y₂ (WithLp 2 (E₁ × E₂))).symm
  exact ⟨WithLp 2 (Y₁ × Y₂), inferInstance,
    ⟨((e₁.withLpProdCongr 2 e₂).trans hmid).trans
      ((IsometryEquiv.refl (WithLp 2 (Y₁ × Y₂))).withLpProdCongr 2
        (euclideanSpaceAddEquivProd k₁ k₂).symm)⟩⟩

@[simp, grind ←]
theorem splitsEuclideanFactor_euclideanSpace (k : ℕ) :
    SplitsEuclideanFactor (EuclideanSpace ℝ (Fin k)) k :=
  ⟨PUnit, inferInstance,
    ⟨(IsometryEquiv.withLpUniqueProd 2 PUnit (EuclideanSpace ℝ (Fin k))).symm⟩⟩

/-- Predicate asserting that `{k : ℕ | SplitsEuclideanFactor X k}` is bounded above. -/
def HasBoundedEuclideanRank (X : Type u) [MetricSpace X] : Prop :=
  BddAbove {k : ℕ | SplitsEuclideanFactor X k}

theorem hasBoundedEuclideanRank_def (X : Type u) [MetricSpace X] :
    HasBoundedEuclideanRank X = BddAbove {k : ℕ | SplitsEuclideanFactor X k} := rfl

@[grind =]
theorem hasBoundedEuclideanRank_iff {X : Type u} [MetricSpace X] :
    HasBoundedEuclideanRank X ↔ BddAbove {k : ℕ | SplitsEuclideanFactor X k} := Iff.rfl

/-- The Euclidean rank $\sup \{k \in \mathbb{N} \mid \mathrm{SplitsEuclideanFactor}\; X\; k\}$. -/
noncomputable def euclideanRank (X : Type u) [MetricSpace X] : ℕ :=
  sSup {k : ℕ | SplitsEuclideanFactor X k}

theorem euclideanRank_def (X : Type u) [MetricSpace X] :
    euclideanRank X = sSup {k : ℕ | SplitsEuclideanFactor X k} := rfl

/-- `Metric.HasBoundedEuclideanRank` is invariant under isometric equivalence in `Type u`. -/
theorem _root_.IsometryEquiv.hasBoundedEuclideanRank_iff {X Z : Type u} [MetricSpace X]
    [MetricSpace Z] (e : X ≃ᵢ Z) : HasBoundedEuclideanRank X ↔ HasBoundedEuclideanRank Z := by
  rw [hasBoundedEuclideanRank_def, hasBoundedEuclideanRank_def,
    show {k : ℕ | SplitsEuclideanFactor X k} = {k : ℕ | SplitsEuclideanFactor Z k} from
      Set.ext fun _ ↦ e.splitsEuclideanFactor_iff]

/-- `Metric.euclideanRank` is invariant under isometric equivalence in `Type u`. -/
theorem euclideanRank_eq_of_isometryEquiv {X Z : Type u} [MetricSpace X] [MetricSpace Z]
    (e : X ≃ᵢ Z) : euclideanRank X = euclideanRank Z := by
  rw [euclideanRank_def, euclideanRank_def,
    show {k : ℕ | SplitsEuclideanFactor X k} = {k : ℕ | SplitsEuclideanFactor Z k} from
      Set.ext fun _ ↦ e.splitsEuclideanFactor_iff]

/-- Under `HasBoundedEuclideanRank X`, any Euclidean factor dimension $k$ split off by $X$
satisfies $k \le \mathrm{euclideanRank}(X)$. -/
theorem SplitsEuclideanFactor.le_euclideanRank {X : Type u} [MetricSpace X] {k : ℕ}
    (hk : SplitsEuclideanFactor X k) (hbdd : HasBoundedEuclideanRank X) :
    k ≤ euclideanRank X := le_csSup hbdd hk

/-- Under `HasBoundedEuclideanRank X`, $X$ splits off a Euclidean factor of dimension
`euclideanRank X` (attained maximum in `ℕ`). -/
theorem splitsEuclideanFactor_euclideanRank {X : Type u} [MetricSpace X]
    (hbdd : HasBoundedEuclideanRank X) : SplitsEuclideanFactor X (euclideanRank X) :=
  Nat.sSup_mem ⟨0, splitsEuclideanFactor_zero X⟩ hbdd

/-- Characterization of `euclideanRank X = k` under `HasBoundedEuclideanRank X`. -/
theorem euclideanRank_eq_iff {X : Type u} [MetricSpace X] (hbdd : HasBoundedEuclideanRank X)
    {k : ℕ} : euclideanRank X = k ↔
      SplitsEuclideanFactor X k ∧ ∀ m, SplitsEuclideanFactor X m → m ≤ k :=
  ⟨fun h ↦ ⟨h ▸ splitsEuclideanFactor_euclideanRank hbdd,
      fun _ hm ↦ h ▸ hm.le_euclideanRank hbdd⟩,
    fun ⟨hk, hmax⟩ ↦ le_antisymm
      (hmax (euclideanRank X) (splitsEuclideanFactor_euclideanRank hbdd))
      (hk.le_euclideanRank hbdd)⟩

end Metric

namespace GromovHausdorff

private structure NormalizedSplitOps (Z : Type u) [MetricSpace Z] (k : ℕ) where
  proj : Z → Z
  coord : Z → EuclideanSpace ℝ (Fin k)
  trans : EuclideanSpace ℝ (Fin k) → Z → Z
  coord_proj (x : Z) : coord (proj x) = 0
  trans_proj_coord (x : Z) : trans (coord x) (proj x) = x
  trans_zero (x : Z) : trans 0 x = x
  dist_trans_sq (w₁ w₂ : EuclideanSpace ℝ (Fin k)) (x₁ x₂ : Z) :
    dist (trans w₁ x₁) (trans w₂ x₂) ^ 2 =
      dist (proj x₁) (proj x₂) ^ 2 + dist (coord x₁ + w₁) (coord x₂ + w₂) ^ 2

private lemma exists_normalizedSplitOps {Z : Type u} [MetricSpace Z] (p₀ : Z) {k : ℕ}
    (h : Metric.SplitsEuclideanFactor Z k) :
    ∃ ops : NormalizedSplitOps Z k, ops.proj p₀ = p₀ ∧ ops.coord p₀ = 0 := by
  obtain ⟨W, mW, ⟨e₀⟩⟩ := h; let _ : MetricSpace W := mW
  let e : Z ≃ᵢ WithLp 2 (W × EuclideanSpace ℝ (Fin k)) :=
    e₀.trans ((IsometryEquiv.refl W).withLpProdCongr 2 (IsometryEquiv.addRight (-(e₀ p₀).snd)))
  have hep₀ : (e p₀).snd = 0 := by simp [e]
  exact ⟨{
    proj := fun x ↦ e.symm (WithLp.toLp 2 ((e x).fst, 0))
    coord := fun x ↦ (e x).snd
    trans := fun w x ↦ e.symm (WithLp.toLp 2 ((e x).fst, (e x).snd + w))
    coord_proj := fun _ ↦ by simp
    trans_proj_coord := fun _ ↦ e.injective <| (e.apply_symm_apply _).trans <|
      (WithLp.equiv 2 _).injective (Prod.ext (by simp) (by simp))
    trans_zero := fun _ ↦ e.injective <| (e.apply_symm_apply _).trans <|
      (WithLp.equiv 2 _).injective (Prod.ext rfl (add_zero _))
    dist_trans_sq := fun _ _ _ _ ↦ by
      rw [e.symm.dist_eq, e.symm.dist_eq, withLp_dist_two_sq, withLp_dist_two_sq]; simp
  }, e.injective <| (e.apply_symm_apply _).trans <|
      (WithLp.equiv 2 _).injective (Prod.ext rfl hep₀.symm), hep₀⟩

private lemma extract_proper_limit {T M : Type*} [TopologicalSpace T]
    [TopologicalSpace.SeparableSpace T] [MetricSpace M] [ProperSpace M] {v : ℕ → T → M}
    {c : M} {rad : T → ℝ} (hv : ∀ m t, v m t ∈ closedBall c (rad t)) {ω : T → T → ℝ}
    (hω_nn : ∀ s t, 0 ≤ ω s t)
    (hω_cont : ∀ t, Tendsto (fun s ↦ ENNReal.ofReal (ω t s)) (𝓝 t) (𝓝 0))
    (hlim : ∀ s t, ∀ ε > 0, ∀ᶠ m in atTop, dist (v m s) (v m t) ≤ ω s t + ε) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ u : T → M, ∀ t, Tendsto (fun n ↦ v (ψ n) t) atTop (𝓝 (u t)) := by
  have hvω (s t : T) : limsup (fun m ↦ edist (v m s) (v m t)) atTop ≤ ENNReal.ofReal (ω s t) := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ limsup_le_of_le (by isBoundedDefault) ?_
    have hε_pos : 0 < (ε : ℝ) := by exact_mod_cast hε
    filter_upwards [hlim s t (ε : ℝ) hε_pos] with m hm
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (hω_nn s t) hε_pos.le]
    exact ENNReal.ofReal_le_ofReal hm
  obtain ⟨ψ, hψ, u, hu, -⟩ := TauCeti.tendsto_subseq_of_limsup_edist_le
    (fun _ _ _ _ ha hb ↦ ((ha.edist hb).liminf_eq).ge) hv
    (fun t _ hw ↦ by
      obtain ⟨a, -, φ, hφ, h⟩ := (isCompact_closedBall c (rad t)).tendsto_subseq hw
      exact ⟨a, φ, hφ, h⟩) hvω hω_cont
  exact ⟨ψ, hψ, u, hu⟩

/-- **Upper semicontinuity of Euclidean factor splitting under pointed Gromov–Hausdorff
convergence**: if $(X_n, p_n) \to (Y, q)$ with $Y$ proper and `SplitsEuclideanFactor (X n) k`
holds frequently, then `SplitsEuclideanFactor Y k`. -/
theorem TendstoPointedGH.splitsEuclideanFactor {X : ℕ → Type u} [∀ n, MetricSpace (X n)]
    {p : ∀ n, X n} {Y : Type v} [MetricSpace Y] [ProperSpace Y] {q : Y}
    (hGH : TendstoPointedGH X p q) {k : ℕ}
    (hfreq : ∃ᶠ n in atTop, Metric.SplitsEuclideanFactor (X n) k) :
    Metric.SplitsEuclideanFactor Y k := by
  let E := EuclideanSpace ℝ (Fin k)
  let R : ℕ → ℝ := fun m ↦ (m : ℝ) + 2; let δ : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2)
  have hR_pos (m : ℕ) : 0 < R m := by positivity
  have hδ_le_one (m : ℕ) : δ m ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hR_tendsto : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ by
      simp [δ, add_assoc]; norm_num
  have hex_approx (m : ℕ) : ∃ n, m ≤ n ∧ Metric.SplitsEuclideanFactor (X n) k ∧
      ∃ f : X n → Y, IsPointedGHApprox (R m) (δ m) (p n) q f := by
    obtain ⟨n, hsp, hn, f, hf⟩ := (hfreq.and_eventually ((eventually_ge_atTop m).and
      (tendstoPointedGH_iff.1 hGH (R m) (hR_pos m) (δ m) (by positivity)))).exists
    exact ⟨n, hn, hsp, f, hf⟩
  choose nk _ hnk_sp fk hfk using hex_approx
  choose ops hops_proj hops_coord using fun m ↦ exists_normalizedSplitOps (p (nk m)) (hnk_sp m)
  let lift (m : ℕ) (y : Y) : X (nk m) :=
    if h : dist q y + 1 ≤ R m then
      ((hfk m).exists_lift_of_dist_le (hδ_le_one m) le_rfl h).choose else p (nk m)
  have hlift_spec {m : ℕ} {y : Y} (h : dist q y + 1 ≤ R m) :
      lift m y ∈ closedBall (p (nk m)) (R m) ∧
        dist (fk m (lift m y)) y < δ m ∧ dist (lift m y) (p (nk m)) < dist q y + 2 := by
    simp only [lift, h, ↓reduceDIte]
    exact ((hfk m).exists_lift_of_dist_le (hδ_le_one m) le_rfl h).choose_spec
  have hfk_ax (m : ℕ) := isPointedGHApprox_iff.1 (hfk m)
  have hproj_coord_le (m : ℕ) (x₁ x₂ : X (nk m)) :
      dist ((ops m).proj x₁) ((ops m).proj x₂) ≤ dist x₁ x₂ ∧
        dist ((ops m).coord x₁) ((ops m).coord x₂) ≤ dist x₁ x₂ := by
    have h0 := (ops m).dist_trans_sq 0 0 x₁ x₂
    rw [(ops m).trans_zero, (ops m).trans_zero, add_zero, add_zero] at h0
    have hnn : 0 ≤ dist x₁ x₂ := dist_nonneg
    exact ⟨by have : 0 ≤ dist ((ops m).proj x₁) ((ops m).proj x₂) := dist_nonneg
              nlinarith [sq_nonneg (dist ((ops m).coord x₁) ((ops m).coord x₂))],
      by have : 0 ≤ dist ((ops m).coord x₁) ((ops m).coord x₂) := dist_nonneg
         nlinarith [sq_nonneg (dist ((ops m).proj x₁) ((ops m).proj x₂))]⟩
  have htrans_le (m : ℕ) (w₁ w₂ : E) (x₁ x₂ : X (nk m)) :
      dist ((ops m).trans w₁ x₁) ((ops m).trans w₂ x₂) ≤ dist x₁ x₂ + dist w₁ w₂ := by
    have h0 := (ops m).dist_trans_sq 0 0 x₁ x₂
    rw [(ops m).trans_zero, (ops m).trans_zero, add_zero, add_zero] at h0
    have hw := (ops m).dist_trans_sq w₁ w₂ x₁ x₂
    have htri_w : dist ((ops m).coord x₁ + w₁) ((ops m).coord x₂ + w₂) ≤
        dist ((ops m).coord x₁) ((ops m).coord x₂) + dist w₁ w₂ := by
      simpa only [dist_eq_norm, show ((ops m).coord x₁ + w₁) - ((ops m).coord x₂ + w₂) =
        ((ops m).coord x₁ - (ops m).coord x₂) + (w₁ - w₂) by abel] using
        norm_add_le ((ops m).coord x₁ - (ops m).coord x₂) (w₁ - w₂)
    rw [← Real.sqrt_sq dist_nonneg, hw, ← Real.sqrt_sq (dist_nonneg (x := x₁))]
    exact (Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ dist_nonneg htri_w 2) _)).trans
      (h0 ▸ sqrt_add_sq_le_add _ _ _ dist_nonneg)
  have hproj_in_ball {m : ℕ} {y : Y} (h : dist q y + 1 ≤ R m) :
      (ops m).proj (lift m y) ∈ closedBall (p (nk m)) (R m) := by
    rw [mem_closedBall, ← hops_proj m]; exact (hproj_coord_le m _ _).1.trans (hlift_spec h).1
  have htrans_in_ball {m : ℕ} {y : Y} {w : E} (h : dist q y + ‖w‖ + 2 ≤ R m) :
      (ops m).trans w (lift m y) ∈ closedBall (p (nk m)) (R m) := by
    have hl := hlift_spec (y := y) (by linarith [norm_nonneg w])
    have htr := htrans_le m w 0 (lift m y) (p (nk m))
    rw [(ops m).trans_zero, dist_zero_right] at htr; exact mem_closedBall.2 (by linarith [hl.2.2])
  have hlift_dist {m : ℕ} {y₁ y₂ : Y} (h₁ : dist q y₁ + 1 ≤ R m) (h₂ : dist q y₂ + 1 ≤ R m) :
      dist (lift m y₁) (lift m y₂) < dist y₁ y₂ + 3 * δ m := by
    have hl₁ := hlift_spec h₁; have hl₂ := hlift_spec h₂
    have hd_l := (abs_lt.1 ((hfk_ax m).2.1 _ hl₁.1 _ hl₂.1)).1
    have htri := dist_triangle4 (fk m (lift m y₁)) y₁ y₂ (fk m (lift m y₂))
    rw [dist_comm y₂] at htri; linarith [hl₁.2.1, hl₂.2.1]
  let Pm (m : ℕ) (y : Y) : Y :=
    if dist q y + 2 ≤ R m then fk m ((ops m).proj (lift m y)) else q
  let Vm (m : ℕ) (y : Y) : E := if dist q y + 2 ≤ R m then (ops m).coord (lift m y) else 0
  let Tm (m : ℕ) (yw : Y × E) : Y :=
    if dist q yw.1 + ‖yw.2‖ + 2 ≤ R m then fk m ((ops m).trans yw.2 (lift m yw.1)) else q
  have hPm_mem (m : ℕ) (y : Y) : Pm m y ∈ closedBall q (dist q y + 3) := by
    dsimp only [Pm]; split_ifs with h
    · have hl := hlift_spec (y := y) (by linarith)
      have hd := abs_lt.1 ((hfk_ax m).2.1 _ (hproj_in_ball (y := y) (by linarith)) _
        (mem_closedBall_self (hR_pos m).le))
      have hdp : dist ((ops m).proj (lift m y)) (p (nk m)) < dist q y + 2 := by
        rw [← hops_proj m]; exact (hproj_coord_le m _ _).1.trans_lt hl.2.2
      rw [(hfk_ax m).1] at hd; rw [mem_closedBall]; linarith [hδ_le_one m]
    · exact mem_closedBall_self (by positivity)
  have hVm_mem (m : ℕ) (y : Y) : Vm m y ∈ closedBall (0 : E) (dist q y + 2) := by
    dsimp only [Vm]; split_ifs with h
    · rw [mem_closedBall, ← hops_coord m]
      exact ((hproj_coord_le m _ _).2.trans_lt (hlift_spec (y := y) (by linarith)).2.2).le
    · exact mem_closedBall_self (by positivity)
  have hTm_mem (m : ℕ) (yw : Y × E) : Tm m yw ∈ closedBall q (dist q yw.1 + ‖yw.2‖ + 3) := by
    dsimp only [Tm]; split_ifs with h
    · have hl := hlift_spec (y := yw.1) (by linarith [norm_nonneg yw.2])
      have htr := htrans_le m yw.2 0 (lift m yw.1) (p (nk m))
      rw [(ops m).trans_zero, dist_zero_right] at htr
      have hd := abs_lt.1 ((hfk_ax m).2.1 _ (htrans_in_ball h) _
        (mem_closedBall_self (hR_pos m).le))
      rw [(hfk_ax m).1] at hd; rw [mem_closedBall]; linarith [hδ_le_one m, hl.2.2]
    · exact mem_closedBall_self (by positivity)
  have hcont_dist (y : Y) : Tendsto (fun s ↦ ENNReal.ofReal (dist y s)) (𝓝 y) (𝓝 0) := by
    simpa [edist_dist] using (continuousAt_const.edist continuousAt_id :
      Tendsto (fun s ↦ edist y s) (𝓝 y) (𝓝 (edist y y)))
  obtain ⟨ψ₁, hψ₁, P, hP_lim⟩ := extract_proper_limit hPm_mem
    (ω := fun y₁ y₂ ↦ dist y₁ y₂) (fun _ _ ↦ dist_nonneg) hcont_dist fun y₁ y₂ ε hε ↦ by
      filter_upwards [hR_tendsto.eventually_ge_atTop (dist q y₁ + 2),
        hR_tendsto.eventually_ge_atTop (dist q y₂ + 2),
        hδ_tendsto.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))] with m hm₁ hm₂ hδm
      change δ m < ε / 4 at hδm; dsimp only [Pm]; simp only [hm₁, hm₂, ↓reduceIte]
      have hd_p := (abs_lt.1 ((hfk_ax m).2.1 _ (hproj_in_ball (y := y₁) (by linarith)) _
        (hproj_in_ball (y := y₂) (by linarith)))).2
      linarith [(hproj_coord_le m (lift m y₁) (lift m y₂)).1,
        hlift_dist (y₁ := y₁) (y₂ := y₂) (by linarith) (by linarith)]
  obtain ⟨ψ₂, hψ₂, V, hV_lim⟩ := extract_proper_limit (v := fun n ↦ Vm (ψ₁ n))
    (fun n y ↦ hVm_mem (ψ₁ n) y) (ω := fun y₁ y₂ ↦ dist y₁ y₂) (fun _ _ ↦ dist_nonneg)
    hcont_dist fun y₁ y₂ ε hε ↦ hψ₁.tendsto_atTop.eventually
      (p := fun m ↦ dist (Vm m y₁) (Vm m y₂) ≤ dist y₁ y₂ + ε) <| by
        filter_upwards [hR_tendsto.eventually_ge_atTop (dist q y₁ + 2),
          hR_tendsto.eventually_ge_atTop (dist q y₂ + 2),
          hδ_tendsto.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))] with m hm₁ hm₂ hδm
        change δ m < ε / 3 at hδm; dsimp only [Vm]; simp only [hm₁, hm₂, ↓reduceIte]
        linarith [(hproj_coord_le m (lift m y₁) (lift m y₂)).2,
          hlift_dist (y₁ := y₁) (y₂ := y₂) (by linarith) (by linarith)]
  obtain ⟨ψ₃, hψ₃, T, hT_lim⟩ := extract_proper_limit (v := fun n ↦ Tm (ψ₁ (ψ₂ n)))
    (fun n yw ↦ hTm_mem (ψ₁ (ψ₂ n)) yw) (ω := fun a b ↦ dist a.1 b.1 + dist a.2 b.2)
    (fun _ _ ↦ by positivity)
    (fun a ↦ by
      have h1 : Tendsto (fun b : Y × E ↦ edist a.1 b.1) (𝓝 a) (𝓝 0) := by
        simpa using ((continuous_const : Continuous fun _ : Y × E ↦ a.1).edist
          continuous_fst).tendsto a
      have h2 : Tendsto (fun b : Y × E ↦ edist a.2 b.2) (𝓝 a) (𝓝 0) := by
        simpa using ((continuous_const : Continuous fun _ : Y × E ↦ a.2).edist
          continuous_snd).tendsto a
      simpa [edist_dist, ENNReal.ofReal_add dist_nonneg dist_nonneg] using h1.add h2)
    fun a b ε hε ↦ (hψ₁.comp hψ₂).tendsto_atTop.eventually
      (p := fun m ↦ dist (Tm m a) (Tm m b) ≤ dist a.1 b.1 + dist a.2 b.2 + ε) <| by
        filter_upwards [hR_tendsto.eventually_ge_atTop (dist q a.1 + ‖a.2‖ + 2),
          hR_tendsto.eventually_ge_atTop (dist q b.1 + ‖b.2‖ + 2),
          hδ_tendsto.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))] with m hm₁ hm₂ hδm
        change δ m < ε / 4 at hδm; dsimp only [Tm]; simp only [hm₁, hm₂, ↓reduceIte]
        have hd_t := (abs_lt.1 ((hfk_ax m).2.1 _ (htrans_in_ball hm₁) _ (htrans_in_ball hm₂))).2
        linarith [htrans_le m a.2 b.2 (lift m a.1) (lift m b.1), hlift_dist (y₁ := a.1) (y₂ := b.1)
          (by linarith [norm_nonneg a.2]) (by linarith [norm_nonneg b.2])]
  let φ : ℕ → ℕ := fun n ↦ ψ₁ (ψ₂ (ψ₃ n))
  have hφ : Tendsto φ atTop atTop := (hψ₁.comp (hψ₂.comp hψ₃)).tendsto_atTop
  have hRφ : Tendsto (fun n ↦ R (φ n)) atTop atTop := hR_tendsto.comp hφ
  have hδφ : Tendsto (fun n ↦ δ (φ n)) atTop (𝓝 0) := hδ_tendsto.comp hφ
  have hdist_fk_conv {u v : Y} {uk vk : ∀ n, X (nk (φ n))}
      (huk_ball : ∀ᶠ n in atTop, uk n ∈ closedBall (p (nk (φ n))) (R (φ n)))
      (hvk_ball : ∀ᶠ n in atTop, vk n ∈ closedBall (p (nk (φ n))) (R (φ n)))
      (huk : Tendsto (fun n ↦ fk (φ n) (uk n)) atTop (𝓝 u))
      (hvk : Tendsto (fun n ↦ fk (φ n) (vk n)) atTop (𝓝 v)) :
      Tendsto (fun n ↦ dist (uk n) (vk n)) atTop (𝓝 (dist u v)) :=
    Metric.tendsto_nhds.2 fun ε hε ↦ by
      filter_upwards [huk_ball, hvk_ball, Metric.tendsto_nhds.1 huk (ε / 3) (by positivity),
        Metric.tendsto_nhds.1 hvk (ε / 3) (by positivity),
        hδφ.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))] with n hb₁ hb₂ hu₁ hv₁ hδn
      change δ (φ n) < ε / 3 at hδn; have hd := abs_lt.1 ((hfk_ax (φ n)).2.1 _ hb₁ _ hb₂)
      have ht₁ := dist_triangle4 (fk (φ n) (uk n)) u v (fk (φ n) (vk n))
      have ht₂ := dist_triangle4 u (fk (φ n) (uk n)) (fk (φ n) (vk n)) v
      rw [dist_comm v] at ht₁; rw [dist_comm u (fk (φ n) (uk n))] at ht₂
      exact Real.dist_eq _ _ ▸ abs_lt.2 ⟨by linarith, by linarith⟩
  have hT_fk (y : Y) (w : E) :
      Tendsto (fun n ↦ fk (φ n) ((ops (φ n)).trans w (lift (φ n) y))) atTop (𝓝 (T (y, w))) :=
    (hT_lim (y, w)).congr' <|
      (hRφ.eventually_ge_atTop (dist q y + ‖w‖ + 2)).mono fun n hm ↦ by
        simp [Tm, φ] at hm ⊢; simp [hm]
  have hP_fk (y : Y) :
      Tendsto (fun n ↦ fk (φ n) ((ops (φ n)).proj (lift (φ n) y))) atTop (𝓝 (P y)) :=
    ((hP_lim y).comp (hψ₂.comp hψ₃).tendsto_atTop).congr' <|
      (hRφ.eventually_ge_atTop (dist q y + 2)).mono fun n hm ↦ by
        simp [Pm, φ] at hm ⊢; simp [hm]
  have hV_coord (y : Y) : Tendsto (fun n ↦ (ops (φ n)).coord (lift (φ n) y)) atTop (𝓝 (V y)) :=
    ((hV_lim y).comp hψ₃.tendsto_atTop).congr' <|
      (hRφ.eventually_ge_atTop (dist q y + 2)).mono fun n hm ↦ by
        simp [Vm, φ] at hm ⊢; simp [hm]
  have hdist_T_sq (y₁ y₂ : Y) (w₁ w₂ : E) : dist (T (y₁, w₁)) (T (y₂, w₂)) ^ 2 =
      dist (P y₁) (P y₂) ^ 2 + dist (V y₁ + w₁) (V y₂ + w₂) ^ 2 := by
    have h1 := (hdist_fk_conv
      ((hRφ.eventually_ge_atTop (dist q y₁ + ‖w₁‖ + 2)).mono fun _ ↦ htrans_in_ball)
      ((hRφ.eventually_ge_atTop (dist q y₂ + ‖w₂‖ + 2)).mono fun _ ↦ htrans_in_ball)
      (hT_fk y₁ w₁) (hT_fk y₂ w₂)).pow 2
    have h2 := (hdist_fk_conv
      ((hRφ.eventually_ge_atTop (dist q y₁ + 1)).mono fun _ ↦ hproj_in_ball)
      ((hRφ.eventually_ge_atTop (dist q y₂ + 1)).mono fun _ ↦ hproj_in_ball)
      (hP_fk y₁) (hP_fk y₂)).pow 2
    have h3 := (((hV_coord y₁).add (tendsto_const_nhds (x := w₁))).dist
      ((hV_coord y₂).add (tendsto_const_nhds (x := w₂)))).pow 2
    exact tendsto_nhds_unique h1
      ((h2.add h3).congr fun n ↦ ((ops (φ n)).dist_trans_sq w₁ w₂ _ _).symm)
  have hlift_fk (y : Y) : Tendsto (fun n ↦ fk (φ n) (lift (φ n) y)) atTop (𝓝 y) :=
    Metric.tendsto_nhds.2 fun ε hε ↦
      (hRφ.eventually_ge_atTop (dist q y + 1)).and (hδφ.eventually (gt_mem_nhds hε)) |>.mono
        fun _ ⟨hm, hδn⟩ ↦ (hlift_spec hm).2.1.trans hδn
  have hT_zero (y : Y) : T (y, 0) = y :=
    tendsto_nhds_unique (hT_fk y 0) ((hlift_fk y).congr fun n ↦ by rw [(ops (φ n)).trans_zero])
  have hlift_proj_dist (y : Y) :
      Tendsto (fun n ↦ dist (lift (φ n) (P y)) ((ops (φ n)).proj (lift (φ n) y))) atTop (𝓝 0) := by
    simpa only [dist_self] using hdist_fk_conv
      ((hRφ.eventually_ge_atTop (dist q (P y) + 1)).mono fun _ hm ↦ (hlift_spec hm).1)
      ((hRφ.eventually_ge_atTop (dist q y + 1)).mono fun _ ↦ hproj_in_ball)
      (hlift_fk (P y)) (hP_fk y)
  have hVP (y : Y) : V (P y) = 0 := dist_eq_zero.1 <| le_antisymm
    (le_of_tendsto_of_tendsto ((hV_coord (P y)).dist tendsto_const_nhds) (hlift_proj_dist y)
      (Eventually.of_forall fun n ↦ by
        rw [← (ops (φ n)).coord_proj (lift (φ n) y)]; exact (hproj_coord_le (φ n) _ _).2))
    dist_nonneg
  have hPP (y : Y) : P (P y) = P y := dist_eq_zero.1 <| le_antisymm
    (le_of_tendsto_of_tendsto
      (hdist_fk_conv
        ((hRφ.eventually_ge_atTop (dist q (P y) + 1)).mono fun _ ↦ hproj_in_ball)
        ((hRφ.eventually_ge_atTop (dist q y + 1)).mono fun _ ↦ hproj_in_ball)
        (hP_fk (P y)) (hP_fk y))
      (hlift_proj_dist y)
      (Eventually.of_forall fun n ↦ by
        have hp_idem := (ops (φ n)).trans_proj_coord ((ops (φ n)).proj (lift (φ n) y))
        rw [(ops (φ n)).coord_proj, (ops (φ n)).trans_zero] at hp_idem
        simpa only [hp_idem] using
          (hproj_coord_le (φ n) (lift (φ n) (P y)) ((ops (φ n)).proj (lift (φ n) y))).1))
    dist_nonneg
  have hTPV (y : Y) : T (P y, V y) = y := by
    have hsq := hdist_T_sq (P y) y (V y) 0
    rw [hT_zero, hPP, hVP, zero_add, add_zero, dist_self, dist_self] at hsq
    have : 0 ≤ dist (T (P y, V y)) y := dist_nonneg; exact eq_of_dist_eq_zero (by nlinarith)
  have hPV_T {z : Y} (hz : V z = 0) (w : E) : P (T (z, w)) = z ∧ V (T (z, w)) = w := by
    have hPz : P z = z := by simpa only [hz, hT_zero] using hTPV z
    have hsq := hdist_T_sq (T (z, w)) z 0 w
    rw [hT_zero, dist_self, hPz, hz, add_zero, zero_add] at hsq
    have : 0 ≤ dist (P (T (z, w))) z := dist_nonneg; have : 0 ≤ dist (V (T (z, w))) w := dist_nonneg
    exact ⟨eq_of_dist_eq_zero (by nlinarith [sq_nonneg (dist (V (T (z, w))) w)]),
      eq_of_dist_eq_zero (by nlinarith [sq_nonneg (dist (P (T (z, w))) z)])⟩
  exact ⟨{z : Y // V z = 0}, inferInstance, ⟨{
    toFun := fun y ↦ WithLp.toLp 2 (⟨P y, hVP y⟩, V y), invFun := fun zw ↦ T (zw.fst.1, zw.snd)
    left_inv := hTPV
    right_inv := fun zw ↦ (WithLp.equiv 2 _).injective <| Prod.ext
      (Subtype.ext (hPV_T zw.fst.2 zw.snd).1) (hPV_T zw.fst.2 zw.snd).2
    isometry_toFun := Isometry.of_dist_eq fun y₁ y₂ ↦ by
      have hsq := hdist_T_sq (P y₁) (P y₂) (V y₁) (V y₂)
      rw [hTPV, hTPV, hPP, hPP, hVP, hVP, zero_add, zero_add] at hsq
      rw [WithLp.prod_dist_two_eq_sqrt, Subtype.dist_eq]
      exact (Real.sqrt_eq_iff_eq_sq (by positivity) dist_nonneg).2 hsq.symm }⟩⟩

/-- **Upper semicontinuity of `Metric.euclideanRank` under pointed Gromov–Hausdorff convergence**:
if $(X_n, p_n) \to (Y, q)$ with $Y$ proper and `HasBoundedEuclideanRank Y`, then every $k$ for
which `SplitsEuclideanFactor (X n) k` holds frequently satisfies
$k \le \mathrm{euclideanRank}(Y)$. -/
theorem TendstoPointedGH.le_euclideanRank {X : ℕ → Type u} [∀ n, MetricSpace (X n)]
    {p : ∀ n, X n} {Y : Type v} [MetricSpace Y] [ProperSpace Y] {q : Y}
    (hGH : TendstoPointedGH X p q) (hbdd : Metric.HasBoundedEuclideanRank Y) {k : ℕ}
    (hfreq : ∃ᶠ n in atTop, Metric.SplitsEuclideanFactor (X n) k) :
    k ≤ Metric.euclideanRank Y :=
  (hGH.splitsEuclideanFactor hfreq).le_euclideanRank hbdd

end GromovHausdorff

end EuclideanRankAndGHStability

/-! ### 4. Proper Isometry Groups, Cocompactness, and Bounded Codiameter -/

section ProperIsometryGroupAndCocompactness

namespace IsometryEquiv

/-- Closed-ball displacement neighborhood $\{g \in \mathrm{Isom}(X) \mid d(x, g(x)) \le r\}$. -/
def closedBallStab {X : Type*} [PseudoMetricSpace X] (x : X) (r : ℝ) : Set (X ≃ᵢ X) :=
  {g | dist x (g x) ≤ r}

theorem closedBallStab_def {X : Type*} [PseudoMetricSpace X] (x : X) (r : ℝ) :
    closedBallStab x r = {g | dist x (g x) ≤ r} := rfl

@[simp, grind =]
theorem mem_closedBallStab_iff {X : Type*} [PseudoMetricSpace X] {x : X} {r : ℝ} {g : X ≃ᵢ X} :
    g ∈ closedBallStab x r ↔ dist x (g x) ≤ r := Iff.rfl

/-- `IsometryEquiv.closedBallStab x r` is closed in `X ≃ᵢ X`. -/
theorem isClosed_closedBallStab {X : Type*} [PseudoMetricSpace X] (x : X) (r : ℝ) :
    IsClosed (closedBallStab x r) :=
  isClosed_le (continuous_const.dist (continuous_id.eval continuous_const)) continuous_const

/-- `IsometryEquiv.closedBallStab x r` is symmetric under inversion. -/
@[grind =]
theorem inv_mem_closedBallStab_iff {X : Type*} [PseudoMetricSpace X] {x : X} {r : ℝ}
    {g : X ≃ᵢ X} : g⁻¹ ∈ closedBallStab x r ↔ g ∈ closedBallStab x r := by
  simp only [mem_closedBallStab_iff]; rw [← g.dist_eq x (g⁻¹ x), g.apply_inv_self, dist_comm]

/-- **Arzelà–Ascoli / van Dantzig–van der Waerden theorem for proper metric spaces**: in a proper
metric space $X$, `closedBallStab x r = {g : X ≃ᵢ X | dist x (g x) ≤ r}` is compact. -/
theorem isCompact_closedBallStab {X : Type*} [MetricSpace X] [ProperSpace X] (x : X) (r : ℝ) :
    IsCompact (closedBallStab x r) := by
  let P := ∀ y : X, closedBall x (r + dist x y)
  have ev₁ (y : X) : Continuous fun fh : P × P ↦ (fh.1 y).1 :=
    ((continuous_apply y).comp continuous_fst).subtype_val
  have ev₂ (y : X) : Continuous fun fh : P × P ↦ (fh.2 y).1 :=
    ((continuous_apply y).comp continuous_snd).subtype_val
  let F : Set (P × P) :=
    (⋂ (y : X) (z : X), {fh : P × P | dist (fh.1 y).1 (fh.1 z).1 = dist y z}) ∩
    (⋂ (y : X) (z : X), {fh : P × P | dist (fh.2 y).1 (fh.2 z).1 = dist y z}) ∩
    (⋂ (y : X) (z : X), {fh : P × P | dist (fh.1 y).1 z = dist y (fh.2 z).1}) ∩
    {fh : P × P | dist x (fh.1 x).1 ≤ r}
  have hF_closed : IsClosed F :=
    (((isClosed_iInter fun y ↦ isClosed_iInter fun z ↦
        isClosed_eq ((ev₁ y).dist (ev₁ z)) continuous_const).inter <|
      isClosed_iInter fun y ↦ isClosed_iInter fun z ↦
        isClosed_eq ((ev₂ y).dist (ev₂ z)) continuous_const).inter <|
      isClosed_iInter fun y ↦ isClosed_iInter fun z ↦
        isClosed_eq ((ev₁ y).dist continuous_const) (continuous_const.dist (ev₂ z))).inter <|
    isClosed_le (continuous_const.dist (ev₁ x)) continuous_const
  have hF_mem {fh : P × P} : fh ∈ F ↔
      (∀ y z, dist (fh.1 y).1 (fh.1 z).1 = dist y z) ∧
      (∀ y z, dist (fh.2 y).1 (fh.2 z).1 = dist y z) ∧
      (∀ y z, dist (fh.1 y).1 z = dist y (fh.2 z).1) ∧ dist x (fh.1 x).1 ≤ r := by
    simp only [F, mem_inter_iff, mem_iInter]; tauto
  let toIso (fh : F) : X ≃ᵢ X :=
    let h := hF_mem.1 fh.2
    { toFun := fun y ↦ (fh.1.1 y).1, invFun := fun y ↦ (fh.1.2 y).1
      left_inv := fun y ↦ dist_eq_zero.1 <| by rw [dist_comm, ← h.2.2.1 y ((fh.1.1 y).1), dist_self]
      right_inv := fun y ↦ dist_eq_zero.1 <| by rw [h.2.2.1 ((fh.1.2 y).1) y, dist_self]
      isometry_toFun := Isometry.of_dist_eq h.1 }
  have himg : range toIso = closedBallStab x r := Subset.antisymm
    (by rintro _ ⟨fh, rfl⟩; exact (hF_mem.1 fh.2).2.2.2) fun g hg ↦ by
      have hmem (h : X ≃ᵢ X) (hh : dist x (h x) ≤ r) (y : X) :
          h y ∈ closedBall x (r + dist x y) := mem_closedBall.2 <| by
        have ht := dist_triangle (h y) (h x) x
        rw [h.dist_eq, dist_comm y x, dist_comm (h x) x] at ht; linarith
      exact ⟨⟨(fun y ↦ ⟨g y, hmem g hg y⟩,
          fun y ↦ ⟨g⁻¹ y, hmem g⁻¹ (inv_mem_closedBallStab_iff.2 hg) y⟩),
        hF_mem.2 ⟨fun _ _ ↦ g.dist_eq _ _, fun _ _ ↦ g⁻¹.dist_eq _ _,
          fun y z ↦ by rw [← g⁻¹.dist_eq (g y) z, inv_apply_self], hg⟩⟩, ext fun _ ↦ rfl⟩
  have _ : CompactSpace F := isCompact_iff_compactSpace.1 hF_closed.isCompact
  exact himg ▸ isCompact_range (continuous_iff.2 fun y ↦ (ev₁ y).comp continuous_subtype_val)

/-- The isometry group `X ≃ᵢ X` of a proper metric space $X$ is weakly locally compact. -/
instance instWeaklyLocallyCompactSpace {X : Type*} [MetricSpace X] [ProperSpace X] :
    WeaklyLocallyCompactSpace (X ≃ᵢ X) where
  exists_compact_mem_nhds g := by
    by_cases hne : Nonempty X
    · obtain ⟨x₀⟩ := hne
      refine ⟨closedBallStab x₀ (dist x₀ (g x₀) + 1), isCompact_closedBallStab _ _, ?_⟩
      exact Filter.mem_of_superset ((isOpen_lt (continuous_const.dist
        (continuous_id.eval continuous_const)) continuous_const).mem_nhds (lt_add_one _))
        fun _ hh ↦ hh.le
    · have _ : Subsingleton (X ≃ᵢ X) := ⟨fun f h ↦ ext fun x ↦ (hne ⟨x⟩).elim⟩
      exact ⟨univ, isCompact_univ, univ_mem⟩

/-- The isometry group `X ≃ᵢ X` of a proper metric space $X$ is locally compact. -/
instance instLocallyCompactSpace {X : Type*} [MetricSpace X] [ProperSpace X] :
    LocallyCompactSpace (X ≃ᵢ X) := WeaklyLocallyCompactSpace.locallyCompactSpace

/-- The isometry group `X ≃ᵢ X` of a proper metric space $X$ is $\sigma$-compact. -/
instance instSigmaCompactSpace {X : Type*} [MetricSpace X] [ProperSpace X] :
    SigmaCompactSpace (X ≃ᵢ X) := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    exact ⟨⟨fun n ↦ closedBallStab x₀ n, fun n ↦ isCompact_closedBallStab x₀ n,
      eq_univ_of_forall fun g ↦ mem_iUnion.2 <|
        let ⟨n, hn⟩ := exists_nat_ge (dist x₀ (g x₀)); ⟨n, hn⟩⟩⟩
  · have _ : Subsingleton (X ≃ᵢ X) := ⟨fun f h ↦ ext fun x ↦ (hne ⟨x⟩).elim⟩; infer_instance

end IsometryEquiv

namespace Metric

/-- A subgroup $G \le \mathrm{Isom}(X)$ acts cocompactly on $X$ if some compact subset
$K \subseteq X$ intersects every $G$-orbit. -/
def IsCocompactAction {X : Type*} [PseudoMetricSpace X] (G : Subgroup (X ≃ᵢ X)) : Prop :=
  ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g ∈ G, g x ∈ K

theorem isCocompactAction_def {X : Type*} [PseudoMetricSpace X] (G : Subgroup (X ≃ᵢ X)) :
    IsCocompactAction G = (∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g ∈ G, g x ∈ K) := rfl

@[grind =]
theorem isCocompactAction_iff {X : Type*} [PseudoMetricSpace X] {G : Subgroup (X ≃ᵢ X)} :
    IsCocompactAction G ↔ ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g ∈ G, g x ∈ K := Iff.rfl

/-- A cocompact isometric action has compact orbit quotient `MulAction.orbitRel.Quotient G X`. -/
theorem IsCocompactAction.compactSpace_quotient {X : Type*} [PseudoMetricSpace X]
    {G : Subgroup (X ≃ᵢ X)} (hG : IsCocompactAction G) :
    CompactSpace (MulAction.orbitRel.Quotient G X) :=
  let ⟨_, hK, hcov⟩ := hG
  TauCeti.MulAction.compactSpace_orbitRelQuotient_of_isCompact hK fun x ↦
    let ⟨g, hgG, hgx⟩ := hcov x; ⟨⟨g, hgG⟩, hgx⟩

/-- On a weakly locally compact pseudometric space, `Metric.IsCocompactAction G` is equivalent to
`CompactSpace (MulAction.orbitRel.Quotient G X)`. -/
theorem isCocompactAction_iff_compactSpace_quotient {X : Type*} [PseudoMetricSpace X]
    [WeaklyLocallyCompactSpace X] (G : Subgroup (X ≃ᵢ X)) :
    IsCocompactAction G ↔ CompactSpace (MulAction.orbitRel.Quotient G X) := by
  rw [TauCeti.MulAction.compactSpace_orbitRelQuotient_iff_exists_isCompact, isCocompactAction_iff]
  exact exists_congr fun K ↦ and_congr_right fun _ ↦
    forall_congr' fun x ↦ ⟨fun ⟨g, hgG, hgx⟩ ↦ ⟨⟨g, hgG⟩, hgx⟩, fun ⟨g, hgx⟩ ↦ ⟨g.1, g.2, hgx⟩⟩

/-- A subgroup $G \le \mathrm{Isom}(X)$ acts with codiameter at most $D$ if every pair of points
$x, y \in X$ can be brought within distance $D$ by some $g \in G$. -/
def IsBoundedCodiameterAction {X : Type*} [PseudoMetricSpace X] (G : Subgroup (X ≃ᵢ X))
    (D : ℝ) : Prop := ∀ x y : X, ∃ g ∈ G, dist (g x) y ≤ D

theorem isBoundedCodiameterAction_def {X : Type*} [PseudoMetricSpace X] (G : Subgroup (X ≃ᵢ X))
    (D : ℝ) : IsBoundedCodiameterAction G D = (∀ x y : X, ∃ g ∈ G, dist (g x) y ≤ D) := rfl

@[grind =]
theorem isBoundedCodiameterAction_iff {X : Type*} [PseudoMetricSpace X] {G : Subgroup (X ≃ᵢ X)}
    {D : ℝ} : IsBoundedCodiameterAction G D ↔ ∀ x y : X, ∃ g ∈ G, dist (g x) y ≤ D := Iff.rfl

/-- Upward monotonicity of `Metric.IsBoundedCodiameterAction` in the bound $D$. -/
theorem IsBoundedCodiameterAction.mono {X : Type*} [PseudoMetricSpace X] {G : Subgroup (X ≃ᵢ X)}
    {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂) (h : IsBoundedCodiameterAction G D₁) :
    IsBoundedCodiameterAction G D₂ :=
  fun x y ↦ let ⟨g, hgG, hxy⟩ := h x y; ⟨g, hgG, hxy.trans hD⟩

/-- On a nonempty proper pseudometric space, a bounded-codiameter action is cocompact. -/
theorem IsBoundedCodiameterAction.isCocompactAction {X : Type*} [PseudoMetricSpace X]
    [ProperSpace X] [Nonempty X] {G : Subgroup (X ≃ᵢ X)} {D : ℝ}
    (h : IsBoundedCodiameterAction G D) : IsCocompactAction G :=
  let x₀ : X := Classical.arbitrary X
  ⟨closedBall x₀ D, isCompact_closedBall x₀ D, fun x ↦
    let ⟨g, hgG, hgx⟩ := h x x₀; ⟨g, hgG, mem_closedBall.2 hgx⟩⟩

/-- On a nonempty proper metric space, any subgroup $G \le \mathrm{Isom}(X)$ acting with bounded
codiameter is cocompact in the topological group `X ≃ᵢ X` (`G.IsCocompact`). -/
theorem IsBoundedCodiameterAction.isCocompact_subgroup {X : Type*} [MetricSpace X]
    [ProperSpace X] [Nonempty X] {G : Subgroup (X ≃ᵢ X)} {D : ℝ}
    (h : IsBoundedCodiameterAction G D) : G.IsCocompact := by
  let x₀ : X := Classical.arbitrary X
  refine Subgroup.IsCocompact.of_isCompact_coe_mul_eq_univ
    (IsometryEquiv.isCompact_closedBallStab x₀ D) (eq_univ_of_forall fun f ↦ ?_)
  obtain ⟨g, hgG, hgf⟩ := h (f x₀) x₀
  refine Set.mem_mul.2 ⟨g⁻¹, Subgroup.inv_mem G hgG, g * f, ?_, by group⟩
  simpa only [IsometryEquiv.mem_closedBallStab_iff, IsometryEquiv.mul_apply, dist_comm x₀] using hgf

/-- Conversely, every cocompact action on $X$ has bounded codiameter ($D = \mathrm{diam}(K)$). -/
theorem IsCocompactAction.exists_isBoundedCodiameterAction {X : Type*} [PseudoMetricSpace X]
    {G : Subgroup (X ≃ᵢ X)} (hG : IsCocompactAction G) :
    ∃ D : ℝ, 0 ≤ D ∧ IsBoundedCodiameterAction G D := by
  obtain ⟨K, hK, hcov⟩ := hG; refine ⟨diam K, diam_nonneg, fun x y ↦ ?_⟩
  obtain ⟨g₁, hg₁, hx₁⟩ := hcov x; obtain ⟨g₂, hg₂, hy₂⟩ := hcov y
  refine ⟨g₂⁻¹ * g₁, G.mul_mem (G.inv_mem hg₂) hg₁, ?_⟩
  rw [IsometryEquiv.mul_apply, ← g₂.dist_eq, g₂.apply_inv_self]
  exact dist_le_diam_of_mem hK.isBounded hx₁ hy₂

end Metric

end ProperIsometryGroupAndCocompactness

/-! ### 5. $(P_0, r_0)$-Packing, Cocompact Implies Packed, and Euclidean Rank Bounds -/

section PackingAndEuclideanRank

namespace Metric

/-- `Metric.IsPacked P₀ r₀` transfers along an isometric equivalence `e : X ≃ᵢ Y`. -/
theorem IsPacked.of_isometryEquiv {P₀ r₀ : ℝ} {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (h : IsPacked P₀ r₀ X) (e : X ≃ᵢ Y) : IsPacked P₀ r₀ Y := by
  refine ⟨h.1, h.2.1, fun y s hs_sub hs_sep ↦ ?_⟩
  rw [← Finset.card_map e.symm.toEquiv.toEmbedding]
  refine h.2.2 (e.symm y) (s.map e.symm.toEquiv.toEmbedding) (fun a ha ↦ ?_)
    (fun a ha b hb hab ↦ ?_)
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
    simpa [mem_closedBall, e.symm.dist_eq] using mem_closedBall.1 (hs_sub (Finset.mem_coe.2 hb))
  · obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb)
    simpa [e.symm.dist_eq] using
      hs_sep a' (Finset.mem_coe.2 ha') b' (Finset.mem_coe.2 hb')
        (fun h' ↦ hab (congr_arg e.symm h'))

/-- On a proper metric space $X$ admitting a bounded-codiameter isometric action, every positive
scale $r_0 > 0$ admits a positive packing constant $P_0 > 0$ with `IsPacked P₀ r₀ X`. -/
theorem exists_isPacked_of_isBoundedCodiameterAction {X : Type*} [MetricSpace X] [ProperSpace X]
    {G : Subgroup (X ≃ᵢ X)} {D r₀ : ℝ} (hG : IsBoundedCodiameterAction G D) (hr₀ : 0 < r₀) :
    ∃ P₀ : ℝ, 0 < P₀ ∧ IsPacked P₀ r₀ X := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    obtain ⟨t, ht_fin, ht_cov⟩ :=
      totallyBounded_iff.1 (isCompact_closedBall x₀ (D + 3 * r₀)).totallyBounded r₀ hr₀
    let tf : Finset X := ht_fin.toFinset
    refine ⟨(tf.card : ℝ) + 1, by positivity, by positivity, hr₀, fun x s hs_sub hs_sep ↦ ?_⟩
    obtain ⟨g, -, hgx⟩ := hG x x₀
    have hmem_t (a : s) : ∃ y ∈ tf, g a.1 ∈ ball y r₀ := by
      have ha_ball : g a.1 ∈ closedBall x₀ (D + 3 * r₀) := mem_closedBall.2 <| by
        have ht := dist_triangle (g a.1) (g x) x₀
        rw [g.dist_eq] at ht; linarith [mem_closedBall.1 (hs_sub a.2)]
      obtain ⟨y, hyt, hyb⟩ := mem_iUnion₂.1 (ht_cov ha_ball)
      exact ⟨y, ht_fin.mem_toFinset.2 hyt, hyb⟩
    choose f hf_mem hf_ball using hmem_t
    have hF_inj : Injective (fun a : s ↦ (⟨f a, hf_mem a⟩ : tf)) := fun a b hab ↦ by
      by_contra hne'
      have hsep := hs_sep a.1 (Finset.mem_coe.2 a.2) b.1 (Finset.mem_coe.2 b.2)
        (Subtype.coe_ne_coe.2 hne')
      have ha_d : dist (g a.1) (f a) < r₀ := mem_ball.1 (hf_ball a)
      have hb_d : dist (g b.1) (f b) < r₀ := mem_ball.1 (hf_ball b)
      rw [← show f a = f b from congr_arg Subtype.val hab] at hb_d
      have htri := dist_triangle_right (g a.1) (g b.1) (f a)
      rw [g.dist_eq] at htri; linarith
    exact (Nat.cast_le.2 (by simpa using Fintype.card_le_of_injective _ hF_inj)).trans (by linarith)
  · exact ⟨1, one_pos, one_pos, hr₀, fun x ↦ (hne ⟨x⟩).elim⟩

/-- If a nonempty metric space $X$ is $(P_0, r_0)$-packed at scale $r_0 > 0$ and splits off
`EuclideanSpace ℝ (Fin k)`, then $2 k \le P_0$ (realized by $\pm \frac{5}{2} r_0 e_i$). -/
theorem IsPacked.two_mul_le_of_splitsEuclideanFactor {X : Type u} [MetricSpace X] [Nonempty X]
    {P₀ r₀ : ℝ} (hP : IsPacked P₀ r₀ X) (hr₀ : 0 < r₀) {k : ℕ}
    (hk : SplitsEuclideanFactor X k) : (2 * k : ℝ) ≤ P₀ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simpa using hP.2.2 (Classical.arbitrary X) ∅ (by simp) (by simp)
  · obtain ⟨Y, mY, ⟨e⟩⟩ := hk; let _ : MetricSpace Y := mY
    have hPW := hP.of_isometryEquiv e
    let y₀ : Y := (e (Classical.arbitrary X)).fst; let c : ℝ := (5 / 2 : ℝ) * r₀
    have hc_pos : 0 < c := by positivity
    let vec : Fin k ⊕ Fin k → EuclideanSpace ℝ (Fin k)
      | .inl i => EuclideanSpace.single i c
      | .inr i => EuclideanSpace.single i (-c)
    have hv_norm {i j : Fin k} {α β : ℝ} (hdiff : (2 * r₀) ^ 2 < (α - β) ^ 2 ∧ i = j ∨
        i ≠ j ∧ (2 * r₀) ^ 2 < α ^ 2 + β ^ 2) : (2 * r₀) ^ 2 <
          dist (EuclideanSpace.single i α : EuclideanSpace ℝ (Fin k))
            (EuclideanSpace.single j β) ^ 2 := by
      rcases hdiff with ⟨h1, rfl⟩ | ⟨hij, h2⟩
      · rw [dist_eq_norm, ← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs, sq_abs]; exact h1
      · rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
        let diff : EuclideanSpace ℝ (Fin k) :=
          EuclideanSpace.single i α - EuclideanSpace.single j β
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun x : Fin k ↦ ‖diff.ofLp x‖ ^ 2)
          (Finset.subset_univ {i, j}) fun _ _ _ ↦ sq_nonneg _
        rw [Finset.sum_pair hij] at hsum
        have heval : ‖diff.ofLp i‖ ^ 2 + ‖diff.ofLp j‖ ^ 2 = α ^ 2 + β ^ 2 := by
          simp [diff, hij, hij.symm]
        linarith
    have hvec_sep {idx₁ idx₂ : Fin k ⊕ Fin k} (hne : idx₁ ≠ idx₂) :
        (2 * r₀) ^ 2 < dist (vec idx₁) (vec idx₂) ^ 2 := by
      rcases idx₁ with i | i <;> rcases idx₂ with j | j <;> dsimp only [vec]
      · exact hv_norm (Or.inr ⟨fun h ↦ hne (congr_arg Sum.inl h), by dsimp [c]; nlinarith⟩)
      · rcases eq_or_ne i j with rfl | hij
        · exact hv_norm (Or.inl ⟨by dsimp [c]; nlinarith, rfl⟩)
        · exact hv_norm (Or.inr ⟨hij, by dsimp [c]; nlinarith⟩)
      · rcases eq_or_ne i j with rfl | hij
        · exact hv_norm (Or.inl ⟨by dsimp [c]; nlinarith, rfl⟩)
        · exact hv_norm (Or.inr ⟨hij, by dsimp [c]; nlinarith⟩)
      · exact hv_norm (Or.inr ⟨fun h ↦ hne (congr_arg Sum.inr h), by dsimp [c]; nlinarith⟩)
    have hvec_inj : Injective vec := fun s₁ s₂ h ↦ by
      by_contra hne; have hlt := hvec_sep hne; rw [h, dist_self] at hlt; nlinarith
    let emb : Fin k ⊕ Fin k ↪ WithLp 2 (Y × EuclideanSpace ℝ (Fin k)) :=
      ⟨fun s ↦ WithLp.toLp 2 (y₀, vec s), fun s₁ s₂ h ↦ hvec_inj (congr_arg WithLp.snd h)⟩
    have hemb (idx : Fin k ⊕ Fin k) : emb idx = WithLp.toLp 2 (y₀, vec idx) := rfl
    let s : Finset (WithLp 2 (Y × EuclideanSpace ℝ (Fin k))) := Finset.univ.map emb
    have hcard : (s.card : ℝ) = 2 * k := by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, ← two_mul]
      push_cast; rfl
    rw [← hcard]
    refine hPW.2.2 (WithLp.toLp 2 (y₀, 0)) s (fun a ha ↦ ?_) (fun a ha b hb hab ↦ ?_)
    · obtain ⟨idx, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
      have hnorm : ‖vec idx‖ = c := by
        rcases idx with i | i <;>
        · simp only [vec, PiLp.norm_single, Real.norm_eq_abs]; try rw [abs_neg]
          exact abs_of_pos hc_pos
      rw [mem_closedBall, hemb, WithLp.prod_dist_two_eq_sqrt]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, dist_self, dist_zero_right, hnorm]
      rw [zero_pow (by positivity), zero_add, Real.sqrt_sq hc_pos.le]; dsimp [c]; linarith
    · obtain ⟨idx₁, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
      obtain ⟨idx₂, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb)
      have hsq : (2 * r₀) ^ 2 < dist (emb idx₁) (emb idx₂) ^ 2 := by
        rw [hemb, hemb, withLp_dist_two_sq, WithLp.toLp_fst, WithLp.toLp_fst, WithLp.toLp_snd,
          WithLp.toLp_snd, dist_self]
        linarith [hvec_sep (fun h ↦ hab (congr_arg emb h))]
      have hnn : 0 ≤ dist (emb idx₁) (emb idx₂) := dist_nonneg; nlinarith

/-- Every nonempty $(P_0, r_0)$-packed metric space ($r_0 > 0$) has bounded Euclidean rank. -/
theorem IsPacked.hasBoundedEuclideanRank {X : Type u} [MetricSpace X] [Nonempty X]
    {P₀ r₀ : ℝ} (hP : IsPacked P₀ r₀ X) (hr₀ : 0 < r₀) : HasBoundedEuclideanRank X :=
  ⟨Nat.floor P₀, fun k hk ↦ Nat.le_floor <| by
    linarith [hP.two_mul_le_of_splitsEuclideanFactor hr₀ hk, Nat.cast_nonneg (α := ℝ) k]⟩

/-- On any nonempty $(P_0, r_0)$-packed metric space ($r_0 > 0$),
$2 \, \mathrm{euclideanRank}(X) \le P_0$. -/
theorem IsPacked.two_mul_euclideanRank_le {X : Type u} [MetricSpace X] [Nonempty X]
    {P₀ r₀ : ℝ} (hP : IsPacked P₀ r₀ X) (hr₀ : 0 < r₀) : (2 * euclideanRank X : ℝ) ≤ P₀ := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hP.two_mul_le_of_splitsEuclideanFactor hr₀
    (splitsEuclideanFactor_euclideanRank (hP.hasBoundedEuclideanRank hr₀))

private lemma le_of_splitsEuclideanFactor_euclideanSpace {k m : ℕ}
    (h : SplitsEuclideanFactor (EuclideanSpace ℝ (Fin k)) m) : m ≤ k := by
  obtain ⟨Y, mY, ⟨e⟩⟩ := h; let _ : MetricSpace Y := mY
  let y₀ : Y := (e 0).fst; let p₀ : EuclideanSpace ℝ (Fin k) := e.symm (WithLp.toLp 2 (y₀, 0))
  let j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) :=
    fun v ↦ e.symm (WithLp.toLp 2 (y₀, v)) - p₀
  have hj_dist (u v : EuclideanSpace ℝ (Fin m)) : dist (j u) (j v) = dist u v := by
    dsimp only [j]; rw [dist_sub_right, e.symm.dist_eq, WithLp.prod_dist_two_eq_sqrt]
    simp [Real.sqrt_sq dist_nonneg]
  have hj_norm (u : EuclideanSpace ℝ (Fin m)) : ‖j u‖ = ‖u‖ := by
    simpa only [show j 0 = 0 from sub_self p₀, dist_zero_right] using hj_dist u 0
  have hj_inner (u v : EuclideanSpace ℝ (Fin m)) : inner ℝ (j u) (j v) = inner ℝ u v := by
    have h1 : ‖j u - j v‖ ^ 2 = ‖u - v‖ ^ 2 := by rw [← dist_eq_norm, ← dist_eq_norm, hj_dist]
    have e1 := norm_sub_sq_real (j u) (j v)
    rw [hj_norm u, hj_norm v] at e1; linarith [norm_sub_sq_real u v]
  have hj_add (u v : EuclideanSpace ℝ (Fin m)) : j (u + v) = j u + j v := by
    rw [← sub_eq_zero, ← norm_eq_zero]
    have hsq : ‖j (u + v) - (j u + j v)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hj_inner,
        inner_add_left u v, inner_add_right _ u v]; ring
    nlinarith [norm_nonneg (j (u + v) - (j u + j v))]
  have hj_smul (r : ℝ) (u : EuclideanSpace ℝ (Fin m)) : j (r • u) = r • j u := by
    rw [← sub_eq_zero, ← norm_eq_zero]
    have hsq : ‖j (r • u) - r • j u‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hj_inner]; ring
    nlinarith [norm_nonneg (j (r • u) - r • j u)]
  let L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    { toFun := j, map_add' := hj_add, map_smul' := hj_smul }
  have hL_inj : Injective L := fun u v huv ↦
    dist_eq_zero.1 (by rw [← hj_dist]; exact dist_eq_zero.2 huv)
  have hfr := LinearMap.finrank_le_finrank_of_injective hL_inj
  rwa [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hfr

/-- `EuclideanSpace ℝ (Fin k)` has bounded Euclidean rank. -/
theorem hasBoundedEuclideanRank_euclideanSpace (k : ℕ) :
    HasBoundedEuclideanRank (EuclideanSpace ℝ (Fin k)) :=
  ⟨k, fun _ ↦ le_of_splitsEuclideanFactor_euclideanSpace⟩

/-- The Euclidean rank of `EuclideanSpace ℝ (Fin k)` is $k$. -/
@[simp]
theorem euclideanRank_euclideanSpace (k : ℕ) : euclideanRank (EuclideanSpace ℝ (Fin k)) = k :=
  (euclideanRank_eq_iff (hasBoundedEuclideanRank_euclideanSpace k)).2
    ⟨splitsEuclideanFactor_euclideanSpace k, fun _ ↦ le_of_splitsEuclideanFactor_euclideanSpace⟩

end Metric

end PackingAndEuclideanRank

/-! ### 6. Nontrivial Witnesses (`ℝ`, `Bool`, and `ℤ` Translations on `ℝ`) -/

section Witnesses

/-- Isometric equivalence `ℝ ≃ᵢ EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def IsometryEquiv.realEquivEuclideanSpaceFinOne :
    ℝ ≃ᵢ EuclideanSpace ℝ (Fin 1) where
  toFun x := EuclideanSpace.single 0 x
  invFun v := v 0
  left_inv x := by simp
  right_inv v := by ext i; fin_cases i; simp
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, ← PiLp.single_sub, PiLp.norm_single, dist_eq_norm]

/-- `ℝ` is geodesically complete. -/
theorem TauCeti.isGeodesicallyComplete_real : TauCeti.IsGeodesicallyComplete ℝ :=
  (TauCeti.isGeodesicallyComplete_euclideanSpace 0).of_isometryEquiv
    IsometryEquiv.realEquivEuclideanSpaceFinOne.symm

/-- `ℝ` has bounded Euclidean rank. -/
theorem Metric.hasBoundedEuclideanRank_real : Metric.HasBoundedEuclideanRank ℝ :=
  (IsometryEquiv.realEquivEuclideanSpaceFinOne.hasBoundedEuclideanRank_iff).2
    (Metric.hasBoundedEuclideanRank_euclideanSpace 1)

/-- `ℝ` has Euclidean rank $1$. -/
@[simp, grind =]
theorem Metric.euclideanRank_real : Metric.euclideanRank ℝ = 1 := by
  rw [Metric.euclideanRank_eq_of_isometryEquiv IsometryEquiv.realEquivEuclideanSpaceFinOne,
    Metric.euclideanRank_euclideanSpace]

/-- Discrete `{0, 1}`-valued metric space structure on `Bool` for non-vacuity witnesses. -/
@[reducible]
noncomputable def Metric.boolMetricSpace : MetricSpace Bool :=
  MetricSpace.induced (fun b : Bool ↦ if b then (1 : ℝ) else 0)
    (by rintro (_ | _) (_ | _) h <;> first | rfl | norm_num at h) inferInstance

/-- Under any metric space structure on `Bool` (e.g. `Metric.boolMetricSpace`), `Bool` is NOT
geodesically complete, because `Bool` admits no isometric embedding of `ℝ`. -/
theorem TauCeti.not_isGeodesicallyComplete_bool (m : MetricSpace Bool) :
    ¬ @TauCeti.IsGeodesicallyComplete Bool m.toPseudoMetricSpace := by
  let _ : MetricSpace Bool := m; intro hgc
  obtain ⟨c, hc_line, -⟩ := hgc false false (fun _ : ℝ ↦ false)
    (isGeodesicSegment_of_dist_le rfl rfl fun _ _ _ _ _ ↦ by simp)
  have hci : Injective c := fun s t hst ↦ sub_eq_zero.1 <| abs_eq_zero.1 <| by
    simpa [hst] using (Metric.isIsometricLine_iff.1 hc_line s t).symm
  exact absurd (Fintype.card_le_of_injective (fun i : Fin 3 ↦ c (i : ℝ))
    fun i j hij ↦ Fin.ext (by exact_mod_cast hci hij)) (by decide)

/-- Under any metric space structure on `Bool`, `Metric.euclideanRank Bool = 0`. -/
@[simp]
theorem Metric.euclideanRank_bool (m : MetricSpace Bool) : @Metric.euclideanRank Bool m = 0 := by
  let _ : MetricSpace Bool := m
  have hno {k : ℕ} (hk : 1 ≤ k) : ¬ SplitsEuclideanFactor Bool k := fun hsp ↦ by
    obtain ⟨Y, mY, ⟨e⟩⟩ := hsp.mono hk; let _ : MetricSpace Y := mY
    let f : Fin 3 → Bool :=
      fun i ↦ e.symm (WithLp.toLp 2 ((e false).fst, EuclideanSpace.single 0 (i : ℝ)))
    have hf : Injective f := fun i j hij ↦ by
      have hv := congr_fun (congr_arg WithLp.ofLp (congr_arg WithLp.snd (e.symm.injective hij))) 0
      simp only [WithLp.toLp_snd, PiLp.single_apply, ↓reduceIte] at hv
      exact Fin.ext (by exact_mod_cast hv)
    exact absurd (Fintype.card_le_of_injective f hf) (by decide)
  have h0 {k : ℕ} (hk : SplitsEuclideanFactor Bool k) : k ≤ 0 := by
    by_contra hlt; exact hno (Nat.one_le_iff_ne_zero.2 (Nat.ne_of_gt (not_le.1 hlt))) hk
  exact (euclideanRank_eq_iff ⟨0, fun _ ↦ h0⟩).2 ⟨splitsEuclideanFactor_zero Bool, fun _ ↦ h0⟩

/-- Subgroup of integer translations $x \mapsto x + n$ on $\mathbb{R}$. -/
noncomputable def Metric.intTranslationsReal : Subgroup (ℝ ≃ᵢ ℝ) :=
  Subgroup.zpowers (IsometryEquiv.addRight (1 : ℝ))

private lemma zpow_addRight_apply (n : ℤ) :
    ∀ x : ℝ, ((IsometryEquiv.addRight (1 : ℝ)) ^ n) x = x + (n : ℝ) := by
  induction n with
  | zero => intro x; simp
  | succ k ih =>
    intro x; rw [zpow_add_one, IsometryEquiv.mul_apply, ih, IsometryEquiv.addRight_apply]
    push_cast; ring
  | pred k ih =>
    intro x
    have hinv : (IsometryEquiv.addRight (1 : ℝ))⁻¹ = IsometryEquiv.addRight (-1 : ℝ) := by
      ext y; have h1 := IsometryEquiv.apply_inv_self (IsometryEquiv.addRight (1 : ℝ)) y
      simp only [IsometryEquiv.addRight_apply] at h1 ⊢; linarith
    rw [zpow_sub_one, IsometryEquiv.mul_apply, hinv, IsometryEquiv.addRight_apply, ih]
    push_cast; ring

/-- The generator $x \mapsto x + 1$ of `Metric.intTranslationsReal` is hyperbolic. -/
theorem Metric.isHyperbolic_addRight_one : (IsometryEquiv.addRight (1 : ℝ)).IsHyperbolic := by
  have htl : (IsometryEquiv.addRight (1 : ℝ)).translationLength = 1 := le_antisymm
    (((IsometryEquiv.addRight (1 : ℝ)).translationLength_le_dist 0).trans_eq (by simp))
    (IsometryEquiv.le_translationLength fun _ ↦ by simp)
  exact ⟨by rw [htl]; exact one_pos, 0, by simp [htl]⟩

/-- `Metric.intTranslationsReal` acts on $\mathbb{R}$ with codiameter $\le 1$. -/
theorem Metric.isBoundedCodiameterAction_intTranslationsReal :
    Metric.IsBoundedCodiameterAction Metric.intTranslationsReal 1 := fun x y ↦
  ⟨(IsometryEquiv.addRight (1 : ℝ)) ^ Int.floor (y - x),
    Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _, by
      rw [zpow_addRight_apply, Real.dist_eq, abs_le]
      constructor <;> linarith [Int.floor_le (y - x), Int.lt_floor_add_one (y - x)]⟩

/-- Non-vacuity witness: `ℝ` admits a positive $(P_0, 1)$-packing constant. -/
theorem Metric.exists_isPacked_real_one : ∃ P₀ : ℝ, 0 < P₀ ∧ Metric.IsPacked P₀ 1 ℝ :=
  Metric.exists_isPacked_of_isBoundedCodiameterAction
    Metric.isBoundedCodiameterAction_intTranslationsReal one_pos

/-- Concrete calculation: the global free systole of $\mathbb{Z}$-translations on $\mathbb{R}$ is
$1$. -/
@[simp, grind =]
theorem Metric.freeSystoleSpace_intTranslationsReal :
    Metric.freeSystoleSpace Metric.intTranslationsReal = 1 := by
  refine le_antisymm ?_ (le_iInf fun x ↦ le_iInf₂ fun g ⟨hgG, hgE⟩ ↦ ?_)
  · have h1 := Metric.freeSystoleSpace_le_ofReal_translationLength
      (G := Metric.intTranslationsReal) (Subgroup.mem_zpowers (IsometryEquiv.addRight (1 : ℝ)))
      Metric.isHyperbolic_addRight_one.not_isElliptic
    obtain ⟨_, _, hy⟩ := Metric.isHyperbolic_addRight_one
    simpa [show (IsometryEquiv.addRight (1 : ℝ)).translationLength = 1 by simpa using hy.symm]
      using h1
  · obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hgG
    have hn0 : n ≠ 0 := by rintro rfl; exact hgE ⟨0, by simp⟩
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    rw [edist_dist, zpow_addRight_apply, Real.dist_eq,
      show x - (x + (n : ℝ)) = -(n : ℝ) by ring, abs_neg]
    simpa using ENNReal.ofReal_le_ofReal h1
end Witnesses
