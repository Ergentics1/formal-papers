module

public import PaperLib.Combinatorics.Polytope.CubeCover.AffineHyperplane
public import PaperLib.Geometry.WeakFinsler.Basic
public import TauCeti.Analysis.Convex.Intrinsic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Minkowski Functionals, Support Hyperplanes, Strict Convexity, and Minkowski Weak Metrics

This module develops the radial extent and basepoint-dependent extended Minkowski functional
(`Convex.radialExtent`, `Convex.minkowskiFun`) of subsets $\Omega \subseteq E$ of a real vector
space, support hyperplanes and strict convexity of open convex domains in real inner product spaces
(`Convex.IsSupportHyperplane`, `Convex.IsSupportHyperplaneAt`, `Convex.IsStrictlyConvexDomain`),
and the translation-invariant extended weak metric (`Metric.minkowskiWeakMetric`) induced by a
convex set containing the origin.

## Main declarations

- `Convex.radialExtent`, `Convex.minkowskiFun`: radial extent
  $r_\Omega(x, \xi) = \sup\{t \ge 0 \mid x + t\xi \in \Omega\}$ in $\mathbb{R}_{\ge 0}^\infty$ and
  extended Minkowski functional $\mu_{\Omega, x}(\xi) = r_\Omega(x, \xi)^{-1}$, together with
  infimum and `gauge` representations, ray characterization of vanishing, positive homogeneity,
  subadditivity, convexity, finiteness/continuity/Lipschitz regularity at interior basepoints,
  closed and intrinsic-interior sublevel characterizations, invariance under passing to
  `intrinsicInterior` / `interior` / `closure`, and explicit closed-form formulas on Euclidean
  balls and half-spaces.
- `Convex.IsSupportHyperplane`, `Convex.IsSupportHyperplaneAt`,
  `Convex.exists_isSupportHyperplaneAt_of_mem_frontier`: affine support hyperplanes of subsets of
  real inner product spaces and Hahn–Banach existence at every frontier point of a convex set in
  finite dimensions.
- `Convex.IsStrictlyConvexDomain`,
  `Convex.isStrictlyConvexDomain_iff_unique_frontier_inter`,
  `Convex.isStrictlyConvexDomain_iff_disjoint_supportHyperplaneAt`,
  `Convex.isStrictlyConvexDomain_iff_unique_max_on_frontier`,
  `Convex.isStrictlyConvexDomain_ball`, `Convex.not_isStrictlyConvexDomain_unitSquare`: strict
  convexity of open convex domains, its support-hyperplane and linear-functional characterizations,
  and positive/negative witnesses (Euclidean balls vs. the open unit square in $\mathbb{R}^2$).
- `Metric.minkowskiWeakMetric`, `Metric.isWeakEMetric_minkowskiWeakMetric`,
  `Metric.isFinite_minkowskiWeakMetric_iff`,
  `Metric.isSymmetric_minkowskiWeakMetric_iff_of_isClosed`,
  `Metric.isSymmetric_minkowskiWeakMetric_iff_of_isOpen`,
  `Metric.isStronglySeparating_minkowskiWeakMetric_iff_of_isClosed`,
  `Metric.isStronglySeparating_minkowskiWeakMetric_iff_of_isOpen`,
  `Metric.isWeaklySeparating_minkowskiWeakMetric_iff_of_isClosed`,
  `Metric.isWeaklySeparating_minkowskiWeakMetric_iff_of_isOpen`,
  `Metric.forwardESphere_minkowskiWeakMetric_eq`,
  `Metric.forwardESphere_minkowskiWeakMetric_one_eq_frontier_of_isOpen`,
  `Metric.forwardESphere_minkowskiWeakMetric_one_eq_frontier_of_isClosed`,
  `Metric.isWeakGeodesicOn_line_minkowskiWeakMetric`: the Minkowski extended weak metric
  $\delta_\Omega(x, y) = \mu_{\Omega, 0}(y - x)$, exact geometric characterizations of finiteness,
  symmetry, strong separation, and weak separation, forward sphere homothety and unit-sphere
  boundary identification, and straight-ray weak geodesics.
-/

@[expose] public section

open Set Filter
open scoped ENNReal NNReal Pointwise Topology RealInnerProductSpace

namespace Convex

/-! ### 1. Radial Extent and Basepoint Minkowski Functional -/

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The *radial extent* $r_\Omega(x, \xi) \in \mathbb{R}_{\ge 0}^\infty$ of $\Omega \subseteq E$
from basepoint $x$ in direction $\xi$, defined as the supremum in $\mathbb{R}_{\ge 0}^\infty$ of
$\{t \in \mathbb{R} \mid 0 \le t \wedge x + t\xi \in \Omega\}$. -/
noncomputable def radialExtent (Ω : Set E) (x ξ : E) : ℝ≥0∞ :=
  sSup ((fun t : ℝ ↦ ENNReal.ofReal t) '' {t : ℝ | 0 ≤ t ∧ x + t • ξ ∈ Ω})

lemma radialExtent_def (Ω : Set E) (x ξ : E) :
    radialExtent Ω x ξ =
      sSup ((fun t : ℝ ↦ ENNReal.ofReal t) '' {t : ℝ | 0 ≤ t ∧ x + t • ξ ∈ Ω}) := rfl

@[simp, grind =]
lemma radialExtent_empty (x ξ : E) : radialExtent (∅ : Set E) x ξ = 0 := by simp [radialExtent]

/-- At direction $\xi = 0$, the radial extent from any $x \in \Omega$ is $\top$. -/
theorem radialExtent_zero {Ω : Set E} {x : E} (hx : x ∈ Ω) : radialExtent Ω x 0 = ⊤ := by
  rw [radialExtent_def, sSup_eq_top]; intro b hb; lift b to ℝ≥0 using hb.ne
  refine ⟨ENNReal.ofReal ((b : ℝ) + 1), ⟨(b : ℝ) + 1, ⟨by positivity, by simp [hx]⟩, rfl⟩, ?_⟩
  rw [← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one _)

/-- Since `ENNReal.ofReal` vanishes on $(-\infty, 0]$, `radialExtent` agrees with the unrestricted
supremum over $\{t \in \mathbb{R} \mid x + t\xi \in \Omega\}$. -/
theorem radialExtent_eq_sSup_unrestricted (Ω : Set E) (x ξ : E) :
    radialExtent Ω x ξ =
      sSup ((fun t : ℝ ↦ ENNReal.ofReal t) '' {t : ℝ | x + t • ξ ∈ Ω}) := by
  refine le_antisymm (sSup_le_sSup (image_mono fun _ h ↦ h.2)) (sSup_le ?_)
  rintro _ ⟨t, ht, rfl⟩
  rcases le_or_gt 0 t with ht0 | ht0
  · exact le_sSup ⟨t, ⟨ht0, ht⟩, rfl⟩
  · simp [ENNReal.ofReal_of_nonpos ht0.le]

private lemma radialExtent_eq_sSup_pos (Ω : Set E) (x ξ : E) :
    radialExtent Ω x ξ =
      sSup ((fun t : ℝ ↦ ENNReal.ofReal t) '' {t : ℝ | 0 < t ∧ x + t • ξ ∈ Ω}) := by
  refine le_antisymm (sSup_le ?_) (sSup_le_sSup (image_mono fun _ h ↦ ⟨h.1.le, h.2⟩))
  rintro _ ⟨t, ⟨ht0, ht⟩, rfl⟩
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simp
  · exact le_sSup ⟨t, ⟨ht_pos, ht⟩, rfl⟩

/-- The *Minkowski functional* $\mu_{\Omega, x}(\xi) = r_\Omega(x, \xi)^{-1} \in
\mathbb{R}_{\ge 0}^\infty$ of $\Omega \subseteq E$ centered at $x \in E$. -/
noncomputable def minkowskiFun (Ω : Set E) (x ξ : E) : ℝ≥0∞ := (radialExtent Ω x ξ)⁻¹

lemma minkowskiFun_def (Ω : Set E) (x ξ : E) : minkowskiFun Ω x ξ = (radialExtent Ω x ξ)⁻¹ := rfl

@[simp, grind =]
lemma minkowskiFun_empty (x ξ : E) : minkowskiFun (∅ : Set E) x ξ = ⊤ := by simp [minkowskiFun]

/-- For $x \in \Omega$, $\mu_{\Omega, x}(0) = 0$. -/
theorem minkowskiFun_zero {Ω : Set E} {x : E} (hx : x ∈ Ω) : minkowskiFun Ω x 0 = 0 := by
  rw [minkowskiFun_def, radialExtent_zero hx, ENNReal.inv_top]

/-- Representation of `minkowskiFun` as an infimum over positive scales $t > 0$ with
$t^{-1}\xi \in -x + \Omega$. -/
theorem minkowskiFun_eq_sInf_pos (Ω : Set E) (x ξ : E) :
    minkowskiFun Ω x ξ =
      sInf ((fun t : ℝ ↦ ENNReal.ofReal t) '' {t : ℝ | 0 < t ∧ t⁻¹ • ξ ∈ (-x) +ᵥ Ω}) := by
  rw [minkowskiFun_def, radialExtent_eq_sSup_pos]
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨t, ⟨ht, hmem⟩, rfl⟩
    rw [ENNReal.inv_le_iff_inv_le, ← ENNReal.ofReal_inv_of_pos ht]
    refine le_sSup ⟨t⁻¹, ⟨inv_pos.mpr ht, ?_⟩, rfl⟩
    rwa [mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add] at hmem
  · rw [ENNReal.le_inv_iff_le_inv]; refine sSup_le ?_
    rintro _ ⟨s, ⟨hs, hmem⟩, rfl⟩
    rw [ENNReal.le_inv_iff_le_inv, ← ENNReal.ofReal_inv_of_pos hs]
    refine sInf_le ⟨s⁻¹, ⟨inv_pos.mpr hs, ?_⟩, rfl⟩
    rwa [inv_inv, mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]

/-- Representation of `minkowskiFun` for $x \in \Omega$ as the infimum of $t \ge 0$ such that
$\xi \in t \cdot (-x + \Omega)$. -/
theorem minkowskiFun_eq_sInf_smul {Ω : Set E} {x : E} (hx : x ∈ Ω) (ξ : E) :
    minkowskiFun Ω x ξ =
      sInf ((fun t : ℝ ↦ ENNReal.ofReal t) '' {t : ℝ | 0 ≤ t ∧ ξ ∈ t • ((-x) +ᵥ Ω)}) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [minkowskiFun_zero hx]
    have h0mem : (0 : E) ∈ (0 : ℝ) • ((-x) +ᵥ Ω) := ⟨0, ⟨x, hx, by simp⟩, zero_smul ℝ 0⟩
    have him : (0 : ℝ≥0∞) ∈
        (fun t : ℝ ↦ ENNReal.ofReal t) '' {t : ℝ | 0 ≤ t ∧ (0 : E) ∈ t • ((-x) +ᵥ Ω)} :=
      ⟨0, ⟨le_rfl, h0mem⟩, ENNReal.ofReal_zero⟩
    exact le_antisymm zero_le (sInf_le him)
  · rw [minkowskiFun_eq_sInf_pos]; congr 2; ext t
    refine ⟨fun ⟨ht, hmem⟩ ↦ ⟨ht.le, (mem_smul_set_iff_inv_smul_mem₀ ht.ne' _ _).mpr hmem⟩, ?_⟩
    rintro ⟨ht0, hmem⟩
    rcases ht0.eq_or_lt with rfl | ht
    · exact False.elim (hξ (mem_singleton_iff.mp (zero_smul_set_subset _ hmem)))
    · exact ⟨ht, (mem_smul_set_iff_inv_smul_mem₀ ht.ne' _ _).mp hmem⟩

private lemma ofReal_csInf_eq_sInf_image {T : Set ℝ} (hne : T.Nonempty) (h0 : ∀ t ∈ T, 0 ≤ t) :
    ENNReal.ofReal (sInf T) = sInf ((fun t : ℝ ↦ ENNReal.ofReal t) '' T) := by
  set S : Set ℝ≥0∞ := (fun t : ℝ ↦ ENNReal.ofReal t) '' T
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨t, ht, rfl⟩; exact ENNReal.ofReal_le_ofReal (csInf_le ⟨0, h0⟩ ht)
  · obtain ⟨t₀, ht₀⟩ := hne
    have ht₀S : ENNReal.ofReal t₀ ∈ S := ⟨t₀, ht₀, rfl⟩
    have hm_top : sInf S ≠ ⊤ := ((sInf_le ht₀S).trans_lt ENNReal.ofReal_lt_top).ne
    rw [← ENNReal.ofReal_toReal hm_top]
    refine ENNReal.ofReal_le_ofReal (le_csInf ⟨t₀, ht₀⟩ fun t ht ↦ ?_)
    have htS : ENNReal.ofReal t ∈ S := ⟨t, ht, rfl⟩
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (sInf_le htS)).trans_eq
      (ENNReal.toReal_ofReal (h0 t ht))

/-- When $-x + \Omega$ is absorbent over $\mathbb{R}$, `minkowskiFun Ω x` agrees with Mathlib's
real-valued `gauge ((-x) +ᵥ Ω)` via `ENNReal.ofReal`. -/
theorem minkowskiFun_eq_ofReal_gauge {Ω : Set E} {x : E} (habs : Absorbent ℝ ((-x) +ᵥ Ω))
    (ξ : E) : minkowskiFun Ω x ξ = ENNReal.ofReal (gauge ((-x) +ᵥ Ω) ξ) := by
  rw [minkowskiFun_eq_sInf_pos, gauge_def']
  have hset : {r ∈ Ioi (0 : ℝ) | r⁻¹ • ξ ∈ (-x) +ᵥ Ω} =
      {t : ℝ | 0 < t ∧ t⁻¹ • ξ ∈ (-x) +ᵥ Ω} := by ext r; simp
  rw [hset]
  refine (ofReal_csInf_eq_sInf_image (T := {t : ℝ | 0 < t ∧ t⁻¹ • ξ ∈ (-x) +ᵥ Ω}) ?_
    (fun _ h ↦ h.1.le)).symm
  obtain ⟨r, hr, hmem⟩ := habs.gauge_set_nonempty (x := ξ)
  exact ⟨r, hr, (mem_smul_set_iff_inv_smul_mem₀ hr.ne' _ _).mp hmem⟩

/-- If the ray $\{x + t\xi \mid t \ge 0\}$ lies inside $\Omega$, then $\mu_{\Omega, x}(\xi) = 0$. -/
theorem minkowskiFun_eq_zero_of_ray_subset {Ω : Set E} {x ξ : E}
    (hray : ∀ t : ℝ, 0 ≤ t → x + t • ξ ∈ Ω) : minkowskiFun Ω x ξ = 0 := by
  rw [minkowskiFun_def, ENNReal.inv_eq_zero, radialExtent_def, sSup_eq_top]
  intro b hb; lift b to ℝ≥0 using hb.ne
  refine ⟨ENNReal.ofReal ((b : ℝ) + 1),
    ⟨(b : ℝ) + 1, ⟨by positivity, hray _ (by positivity)⟩, rfl⟩, ?_⟩
  rw [← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one _)

/-- For convex $\Omega$ and $x \in \Omega$, $\mu_{\Omega, x}(\xi) = 0$ if and only if the entire
ray $\{x + t\xi \mid t \ge 0\}$ is contained in $\Omega$. -/
theorem minkowskiFun_eq_zero_iff {Ω : Set E} (hconv : Convex ℝ Ω) {x : E} (hx : x ∈ Ω) {ξ : E} :
    minkowskiFun Ω x ξ = 0 ↔ ∀ t : ℝ, 0 ≤ t → x + t • ξ ∈ Ω := by
  refine ⟨fun h0 t ht ↦ ?_, minkowskiFun_eq_zero_of_ray_subset⟩
  rw [minkowskiFun_def, ENNReal.inv_eq_zero] at h0
  obtain ⟨_, ⟨s, ⟨_, hsΩ⟩, rfl⟩, hts⟩ :=
    lt_sSup_iff.mp (h0 ▸ ENNReal.ofReal_lt_top : ENNReal.ofReal t < radialExtent Ω x ξ)
  have hs_pos : 0 < s := by
    by_contra hle; push Not at hle; simp [ENNReal.ofReal_of_nonpos hle] at hts
  have hts' : t < s := (ENNReal.ofReal_lt_ofReal_iff hs_pos).mp hts
  have hcomb : (1 - t / s) • x + (t / s) • (x + s • ξ) = x + t • ξ := by
    rw [sub_smul, one_smul, smul_add, smul_smul, div_mul_cancel₀ _ hs_pos.ne']; abel
  exact hcomb ▸ hconv hx hsΩ (sub_nonneg.mpr ((div_le_one hs_pos).mpr hts'.le))
    (div_nonneg ht hs_pos.le) (sub_add_cancel 1 (t / s))

private lemma minkowskiFun_smul_le_of_pos (Ω : Set E) (x ξ : E) {c : ℝ} (hc : 0 < c) :
    minkowskiFun Ω x (c • ξ) ≤ ENNReal.ofReal c * minkowskiFun Ω x ξ := by
  set k : ℝ≥0∞ := ENNReal.ofReal c
  have hk0 : k ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hktop : k ≠ ⊤ := ENNReal.ofReal_ne_top
  suffices h : k⁻¹ * minkowskiFun Ω x (c • ξ) ≤ minkowskiFun Ω x ξ by
    calc
      minkowskiFun Ω x (c • ξ) = k * (k⁻¹ * minkowskiFun Ω x (c • ξ)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hk0 hktop, one_mul]
      _ ≤ k * minkowskiFun Ω x ξ := mul_le_mul_of_nonneg_left h zero_le
  rw [minkowskiFun_eq_sInf_pos Ω x ξ]; refine le_sInf ?_
  rintro _ ⟨t, ⟨ht, htΩ⟩, rfl⟩
  have hmem : (c * t)⁻¹ • (c • ξ) ∈ (-x) +ᵥ Ω := by
    rwa [mul_inv, mul_comm c⁻¹ t⁻¹, mul_smul, inv_smul_smul₀ hc.ne']
  have hle : minkowskiFun Ω x (c • ξ) ≤ k * ENNReal.ofReal t := by
    rw [minkowskiFun_eq_sInf_pos, ← ENNReal.ofReal_mul hc.le]
    exact sInf_le ⟨c * t, ⟨mul_pos hc ht, hmem⟩, rfl⟩
  calc
    k⁻¹ * minkowskiFun Ω x (c • ξ) ≤ k⁻¹ * (k * ENNReal.ofReal t) :=
      mul_le_mul_of_nonneg_left hle zero_le
    _ = ENNReal.ofReal t := by rw [← mul_assoc, ENNReal.inv_mul_cancel hk0 hktop, one_mul]

/-- Positive homogeneity for $c > 0$ (requiring no membership assumption on $x$). -/
theorem minkowskiFun_smul_of_pos (Ω : Set E) (x ξ : E) {c : ℝ} (hc : 0 < c) :
    minkowskiFun Ω x (c • ξ) = ENNReal.ofReal c * minkowskiFun Ω x ξ := by
  refine le_antisymm (minkowskiFun_smul_le_of_pos Ω x ξ hc) ?_
  have hrev := minkowskiFun_smul_le_of_pos Ω x (c • ξ) (inv_pos.mpr hc)
  rw [inv_smul_smul₀ hc.ne', ENNReal.ofReal_inv_of_pos hc] at hrev
  have hk0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hktop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    ENNReal.ofReal c * minkowskiFun Ω x ξ
        ≤ ENNReal.ofReal c * ((ENNReal.ofReal c)⁻¹ * minkowskiFun Ω x (c • ξ)) :=
      mul_le_mul_of_nonneg_left hrev zero_le
    _ = minkowskiFun Ω x (c • ξ) := by rw [← mul_assoc, ENNReal.mul_inv_cancel hk0 hktop, one_mul]

/-- Nonnegative homogeneity: for $x \in \Omega$ and $c \ge 0$,
$\mu_{\Omega, x}(c\xi) = c \cdot \mu_{\Omega, x}(\xi)$ in $\mathbb{R}_{\ge 0}^\infty$ (including
$c = 0$, where $0 \cdot \top = 0$). -/
theorem minkowskiFun_smul_of_nonneg {Ω : Set E} {x : E} (hx : x ∈ Ω) (ξ : E) {c : ℝ}
    (hc : 0 ≤ c) : minkowskiFun Ω x (c • ξ) = ENNReal.ofReal c * minkowskiFun Ω x ξ := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [minkowskiFun_zero hx]
  · exact minkowskiFun_smul_of_pos Ω x ξ hc_pos

/-- Subadditivity of `minkowskiFun` for any convex set $\Omega \subseteq E$. -/
theorem minkowskiFun_add_le {Ω : Set E} (hconv : Convex ℝ Ω) (x ξ η : E) :
    minkowskiFun Ω x (ξ + η) ≤ minkowskiFun Ω x ξ + minkowskiFun Ω x η := by
  rcases eq_or_ne (minkowskiFun Ω x ξ) ⊤ with hξ | hξ
  · simp [hξ]
  rcases eq_or_ne (minkowskiFun Ω x η) ⊤ with hη | hη
  · simp [hη]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal ((ε : ℝ) / 2) :=
    ENNReal.ofReal_pos.mpr (half_pos (NNReal.coe_pos.mpr hε))
  have hlt₁ : sInf ((fun t : ℝ ↦ ENNReal.ofReal t) '' {t : ℝ | 0 < t ∧ t⁻¹ • ξ ∈ (-x) +ᵥ Ω}) <
      minkowskiFun Ω x ξ + ENNReal.ofReal ((ε : ℝ) / 2) :=
    minkowskiFun_eq_sInf_pos Ω x ξ ▸ ENNReal.lt_add_right hξ hε2.ne'
  have hlt₂ : sInf ((fun t : ℝ ↦ ENNReal.ofReal t) '' {t : ℝ | 0 < t ∧ t⁻¹ • η ∈ (-x) +ᵥ Ω}) <
      minkowskiFun Ω x η + ENNReal.ofReal ((ε : ℝ) / 2) :=
    minkowskiFun_eq_sInf_pos Ω x η ▸ ENNReal.lt_add_right hη hε2.ne'
  obtain ⟨_, ⟨a, ⟨ha, haΩ⟩, rfl⟩, ha_lt⟩ := sInf_lt_iff.mp hlt₁
  obtain ⟨_, ⟨b, ⟨hb, hbΩ⟩, rfl⟩, hb_lt⟩ := sInf_lt_iff.mp hlt₂
  dsimp only at ha_lt hb_lt
  rw [mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add] at haΩ hbΩ
  have hab_pos : 0 < a + b := add_pos ha hb
  have hcomb : (a / (a + b)) • (x + a⁻¹ • ξ) + (b / (a + b)) • (x + b⁻¹ • η) =
      x + (a + b)⁻¹ • (ξ + η) := by
    have ha' : a / (a + b) * a⁻¹ = (a + b)⁻¹ := by field_simp [ha.ne', hab_pos.ne']
    have hb' : b / (a + b) * b⁻¹ = (a + b)⁻¹ := by field_simp [hb.ne', hab_pos.ne']
    have hsum : a / (a + b) + b / (a + b) = 1 := by field_simp [hab_pos.ne']
    rw [smul_add, smul_add, smul_smul, smul_smul, ha', hb', smul_add]
    calc
      (a / (a + b)) • x + (a + b)⁻¹ • ξ + ((b / (a + b)) • x + (a + b)⁻¹ • η)
          = (a / (a + b) + b / (a + b)) • x + ((a + b)⁻¹ • ξ + (a + b)⁻¹ • η) := by
            rw [add_smul]; abel
      _ = x + ((a + b)⁻¹ • ξ + (a + b)⁻¹ • η) := by rw [hsum, one_smul]
  have hmem : (a + b)⁻¹ • (ξ + η) ∈ (-x) +ᵥ Ω := by
    rw [mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, ← hcomb]
    exact hconv haΩ hbΩ (div_nonneg ha.le hab_pos.le) (div_nonneg hb.le hab_pos.le)
      (by field_simp [hab_pos.ne'])
  have hle : minkowskiFun Ω x (ξ + η) ≤ ENNReal.ofReal (a + b) := by
    rw [minkowskiFun_eq_sInf_pos]; exact sInf_le ⟨a + b, ⟨hab_pos, hmem⟩, rfl⟩
  have hhalf : ENNReal.ofReal ((ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 2) = ε := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, ENNReal.ofReal_coe_nnreal]
  calc
    minkowskiFun Ω x (ξ + η) ≤ ENNReal.ofReal a + ENNReal.ofReal b :=
      hle.trans_eq (ENNReal.ofReal_add ha.le hb.le)
    _ ≤ (minkowskiFun Ω x ξ + ENNReal.ofReal ((ε : ℝ) / 2)) +
          (minkowskiFun Ω x η + ENNReal.ofReal ((ε : ℝ) / 2)) := add_le_add ha_lt.le hb_lt.le
    _ = minkowskiFun Ω x ξ + minkowskiFun Ω x η +
          (ENNReal.ofReal ((ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 2)) := by ac_rfl
    _ = minkowskiFun Ω x ξ + minkowskiFun Ω x η + ε := by rw [hhalf]

/-- Sublinear combination bound for convex $\Omega$ and $x \in \Omega$. -/
theorem minkowskiFun_smul_add_smul_le {Ω : Set E} (hconv : Convex ℝ Ω) {x : E} (hx : x ∈ Ω)
    (ξ η : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    minkowskiFun Ω x (a • ξ + b • η) ≤
      ENNReal.ofReal a * minkowskiFun Ω x ξ + ENNReal.ofReal b * minkowskiFun Ω x η := by
  refine (minkowskiFun_add_le hconv x _ _).trans_eq ?_
  rw [minkowskiFun_smul_of_nonneg hx ξ ha, minkowskiFun_smul_of_nonneg hx η hb]

/-- Convexity inequality for `minkowskiFun Ω x` when $\Omega$ is convex and $a, b \ge 0$ satisfy
$a + b = 1$. -/
theorem minkowskiFun_convex_ineq {Ω : Set E} (hconv : Convex ℝ Ω) (x ξ η : E) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    minkowskiFun Ω x (a • ξ + b • η) ≤
      ENNReal.ofReal a * minkowskiFun Ω x ξ + ENNReal.ofReal b * minkowskiFun Ω x η := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simp
  · rcases hb.eq_or_lt with rfl | hb_pos
    · obtain rfl : a = 1 := by linarith
      simp
    · refine (minkowskiFun_add_le hconv x _ _).trans_eq ?_
      rw [minkowskiFun_smul_of_pos Ω x ξ ha_pos, minkowskiFun_smul_of_pos Ω x η hb_pos]

/-- For every $y \in \Omega$, $\mu_{\Omega, x}(y - x) \le 1$. -/
theorem minkowskiFun_sub_le_one_of_mem {Ω : Set E} (x : E) {y : E} (hy : y ∈ Ω) :
    minkowskiFun Ω x (y - x) ≤ 1 := by
  rw [minkowskiFun_def, ← inv_one, ENNReal.inv_le_inv]
  exact le_sSup ⟨1, ⟨zero_le_one, by simpa using hy⟩, ENNReal.ofReal_one⟩

end Module

/-! ### 2. Topological, Intrinsic-Interior, and Normed-Space Properties -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private lemma vadd_neg_mem_nhds_zero {Ω : Set E} {x : E} (hx : x ∈ interior Ω) :
    (-x) +ᵥ Ω ∈ 𝓝 (0 : E) := by
  have hcont : ContinuousAt (fun v : E ↦ x + v) 0 := by fun_prop
  convert hcont.preimage_mem_nhds (by simpa using mem_interior_iff_mem_nhds.mp hx) using 1
  ext v; simp [mem_vadd_set_iff_neg_vadd_mem]

/-- For $x \in \mathrm{int}(\Omega)$, `minkowskiFun Ω x` agrees with
`ENNReal.ofReal ∘ gauge ((-x) +ᵥ Ω)`. -/
theorem minkowskiFun_eq_ofReal_gauge_of_mem_interior {Ω : Set E} {x : E}
    (hx : x ∈ interior Ω) (ξ : E) :
    minkowskiFun Ω x ξ = ENNReal.ofReal (gauge ((-x) +ᵥ Ω) ξ) :=
  minkowskiFun_eq_ofReal_gauge (absorbent_nhds_zero (vadd_neg_mem_nhds_zero hx)) ξ

/-- For $x \in \mathrm{int}(\Omega)$, `(minkowskiFun Ω x ξ).toReal = gauge ((-x) +ᵥ Ω) ξ`. -/
theorem toReal_minkowskiFun_eq_gauge_of_mem_interior {Ω : Set E} {x : E}
    (hx : x ∈ interior Ω) (ξ : E) :
    (minkowskiFun Ω x ξ).toReal = gauge ((-x) +ᵥ Ω) ξ := by
  rw [minkowskiFun_eq_ofReal_gauge_of_mem_interior hx ξ, ENNReal.toReal_ofReal (gauge_nonneg ξ)]

/-- When $x \in \mathrm{int}(\Omega)$, $\mu_{\Omega, x}(\xi) < \top$ for every $\xi \in E$. -/
theorem minkowskiFun_lt_top_of_mem_interior {Ω : Set E} {x : E} (hx : x ∈ interior Ω) (ξ : E) :
    minkowskiFun Ω x ξ < ⊤ := by
  rw [minkowskiFun_eq_ofReal_gauge_of_mem_interior hx ξ]; exact ENNReal.ofReal_lt_top

/-- When $\Omega$ is convex and $x \in \mathrm{int}(\Omega)$, `minkowskiFun Ω x` is continuous. -/
theorem continuous_minkowskiFun_of_mem_interior {Ω : Set E} (hconv : Convex ℝ Ω) {x : E}
    (hx : x ∈ interior Ω) : Continuous (minkowskiFun Ω x) := by
  rw [funext (minkowskiFun_eq_ofReal_gauge_of_mem_interior hx)]
  exact ENNReal.continuous_ofReal.comp (continuous_gauge (hconv.vadd (-x))
    (vadd_neg_mem_nhds_zero hx))

/-- When $\Omega$ is convex and $x \in \mathrm{int}(\Omega)$, the real-valued functional
`ξ ↦ (minkowskiFun Ω x ξ).toReal` is globally Lipschitz on $E$. -/
theorem lipschitz_toReal_minkowskiFun_of_mem_interior {Ω : Set E} (hconv : Convex ℝ Ω) {x : E}
    (hx : x ∈ interior Ω) :
    ∃ K : ℝ≥0, LipschitzWith K (fun ξ ↦ (minkowskiFun Ω x ξ).toReal) := by
  rw [funext (toReal_minkowskiFun_eq_gauge_of_mem_interior hx)]
  exact (hconv.vadd (-x)).lipschitz_gauge (vadd_neg_mem_nhds_zero hx)

/-- For closed convex $\Omega$ and $x \in \Omega$,
$\mu_{\Omega, x}(y - x) \le 1 \iff y \in \Omega$. -/
theorem minkowskiFun_sub_le_one_iff {Ω : Set E} (hconv : Convex ℝ Ω) (hcl : IsClosed Ω)
    {x : E} (hx : x ∈ Ω) {y : E} :
    minkowskiFun Ω x (y - x) ≤ 1 ↔ y ∈ Ω := by
  refine ⟨fun hle ↦ ?_, minkowskiFun_sub_le_one_of_mem x⟩
  rw [minkowskiFun_def, ← inv_one, ENNReal.inv_le_inv] at hle
  have hev : ∀ᶠ r : ℝ in 𝓝[<] 1, x + r • (y - x) ∈ Ω := by
    filter_upwards [Ioo_mem_nhdsLT one_pos] with r ⟨hr0, hr1⟩
    have hlt : ENNReal.ofReal r < radialExtent Ω x (y - x) :=
      ((ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hr1).trans_le (ENNReal.ofReal_one.trans_le hle)
    obtain ⟨_, ⟨s, ⟨_, hsΩ⟩, rfl⟩, hrs⟩ := lt_sSup_iff.mp hlt
    have hs_pos : 0 < s := by
      by_contra hnp; push Not at hnp; simp [ENNReal.ofReal_of_nonpos hnp] at hrs
    have hrs' : r < s := (ENNReal.ofReal_lt_ofReal_iff hs_pos).mp hrs
    have hcomb : (1 - r / s) • x + (r / s) • (x + s • (y - x)) = x + r • (y - x) := by
      rw [sub_smul, one_smul, smul_add, smul_smul, div_mul_cancel₀ _ hs_pos.ne']; abel
    exact hcomb ▸ hconv hx hsΩ (sub_nonneg.mpr ((div_le_one hs_pos).mpr hrs'.le))
      (div_nonneg hr0.le hs_pos.le) (sub_add_cancel 1 (r / s))
  have hc : Continuous (fun r : ℝ ↦ x + r • (y - x)) := by fun_prop
  exact hcl.mem_of_tendsto (by simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds) hev

/-- Closed sublevel-one recovery: if $\Omega \subseteq E$ is closed and convex and $x \in \Omega$,
then $\{y \in E \mid \mu_{\Omega, x}(y - x) \le 1\} = \Omega$. -/
theorem setOf_minkowskiFun_le_one_eq {Ω : Set E} (hconv : Convex ℝ Ω) (hcl : IsClosed Ω)
    {x : E} (hx : x ∈ Ω) : {y : E | minkowskiFun Ω x (y - x) ≤ 1} = Ω := by
  ext y; exact minkowskiFun_sub_le_one_iff hconv hcl hx

/-- Intrinsic-interior sublevel-one characterization: if $\Omega \subseteq E$ is convex and
$x \in \mathrm{ri}(\Omega)$, then
$\{y \in E \mid \mu_{\Omega, x}(y - x) < 1\} = \mathrm{ri}(\Omega)$. -/
theorem setOf_minkowskiFun_lt_one_eq_intrinsicInterior {Ω : Set E} (hconv : Convex ℝ Ω)
    {x : E} (hx : x ∈ intrinsicInterior ℝ Ω) :
    {y : E | minkowskiFun Ω x (y - x) < 1} = intrinsicInterior ℝ Ω := by
  ext y
  rw [Set.mem_ofPred_eq, minkowskiFun_def, ← inv_one, ENNReal.inv_lt_inv]
  refine ⟨fun hlt ↦ ?_, fun hy ↦ ?_⟩
  · obtain ⟨_, ⟨s, ⟨_, hsΩ⟩, rfl⟩, h1s⟩ := lt_sSup_iff.mp hlt
    have hs_pos : 0 < s := by
      by_contra hnp; push Not at hnp; simp [ENNReal.ofReal_of_nonpos hnp] at h1s
    have h1s' : 1 < s := (ENNReal.ofReal_lt_ofReal_iff hs_pos).mp (ENNReal.ofReal_one.symm ▸ h1s)
    have hy_seg : y ∈ openSegment ℝ x (x + s • (y - x)) := by
      refine ⟨1 - s⁻¹, s⁻¹, sub_pos.mpr (inv_lt_one_of_one_lt₀ h1s'), inv_pos.mpr hs_pos,
        sub_add_cancel 1 s⁻¹, ?_⟩
      rw [sub_smul, one_smul, smul_add, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]; abel
    exact hconv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx
      (subset_intrinsicClosure hsΩ) hy_seg
  · have hv : y - x ∈ (affineSpan ℝ Ω).direction :=
      direction_affineSpan ℝ Ω ▸ vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hy)
        (intrinsicInterior_subset hx)
    obtain ⟨ε, hεΩ, hε_pos⟩ :=
      (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hy hv).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have hε0 : 0 < ε := hε_pos
    have hmem : x + (1 + ε) • (y - x) ∈ Ω := by convert hεΩ using 1; rw [add_smul, one_smul]; abel
    calc
      (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ < ENNReal.ofReal (1 + ε) :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (lt_add_of_pos_right 1 hε0)
      _ ≤ radialExtent Ω x (y - x) := le_sSup ⟨1 + ε, ⟨by linarith, hmem⟩, rfl⟩

/-- Open sublevel-one characterization: if $\Omega \subseteq E$ is open and convex and
$x \in \Omega$, then $\{y \in E \mid \mu_{\Omega, x}(y - x) < 1\} = \Omega$. -/
theorem setOf_minkowskiFun_lt_one_eq_of_isOpen {Ω : Set E} (hconv : Convex ℝ Ω)
    (hopen : IsOpen Ω) {x : E} (hx : x ∈ Ω) :
    {y : E | minkowskiFun Ω x (y - x) < 1} = Ω := by
  have hri : intrinsicInterior ℝ Ω = Ω := Subset.antisymm intrinsicInterior_subset
    (hopen.interior_eq.symm.trans_subset (interior_subset_intrinsicInterior (𝕜 := ℝ) (s := Ω)))
  rw [← hri] at hx
  exact (setOf_minkowskiFun_lt_one_eq_intrinsicInterior hconv hx).trans hri

private lemma radialExtent_eq_of_subset_of_openSegment_subset {A B : Set E} (hAB : A ⊆ B)
    {x : E} (hseg : ∀ y ∈ B, openSegment ℝ x y ⊆ A) (ξ : E) :
    radialExtent A x ξ = radialExtent B x ξ := by
  refine le_antisymm (sSup_le_sSup (image_mono fun _ h ↦ ⟨h.1, hAB h.2⟩)) (sSup_le ?_)
  rintro _ ⟨t, ⟨ht0, htB⟩, rfl⟩
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simp
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rcases le_or_gt t (ε : ℝ) with htε | hεt
    · exact (ENNReal.ofReal_le_ofReal htε).trans (ENNReal.ofReal_coe_nnreal.trans_le le_add_self)
    · set r := t - (ε : ℝ) / 2
      have hr_pos : 0 < r := by dsimp [r]; linarith [NNReal.coe_pos.mpr hε]
      have hrt : r < t := by dsimp [r]; linarith [NNReal.coe_pos.mpr hε]
      have hrA : x + r • ξ ∈ A := by
        refine hseg (x + t • ξ) htB ⟨1 - r / t, r / t,
          sub_pos.mpr ((div_lt_one ht_pos).mpr hrt), div_pos hr_pos ht_pos,
          sub_add_cancel 1 (r / t), ?_⟩
        rw [sub_smul, one_smul, smul_add, smul_smul, div_mul_cancel₀ _ ht_pos.ne']; abel
      have hle : ENNReal.ofReal r ≤ radialExtent A x ξ := le_sSup ⟨r, ⟨hr_pos.le, hrA⟩, rfl⟩
      calc
        ENNReal.ofReal t ≤ ENNReal.ofReal (r + (ε : ℝ)) :=
          ENNReal.ofReal_le_ofReal (by dsimp [r]; linarith [NNReal.coe_pos.mpr hε])
        _ = ENNReal.ofReal r + ε := by
          rw [ENNReal.ofReal_add hr_pos.le (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
        _ ≤ radialExtent A x ξ + ε := by gcongr

/-- For convex $\Omega$ and $x \in \mathrm{ri}(\Omega)$, passing from $\Omega$ to
$\mathrm{ri}(\Omega)$ leaves `minkowskiFun` unchanged. -/
theorem minkowskiFun_intrinsicInterior {Ω : Set E} (hconv : Convex ℝ Ω)
    {x : E} (hx : x ∈ intrinsicInterior ℝ Ω) :
    minkowskiFun (intrinsicInterior ℝ Ω) x = minkowskiFun Ω x := by
  ext ξ; simp only [minkowskiFun_def]; congr 1
  exact radialExtent_eq_of_subset_of_openSegment_subset intrinsicInterior_subset
    (fun y hy ↦ hconv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx
      (subset_intrinsicClosure hy)) ξ

/-- For convex $\Omega$ and $x \in \mathrm{int}(\Omega)$, passing from $\Omega$ to
$\mathrm{int}(\Omega)$ leaves `minkowskiFun` unchanged. -/
theorem minkowskiFun_interior_of_mem_interior {Ω : Set E} (hconv : Convex ℝ Ω)
    {x : E} (hx : x ∈ interior Ω) : minkowskiFun (interior Ω) x = minkowskiFun Ω x := by
  ext ξ; simp only [minkowskiFun_def]; congr 1
  exact radialExtent_eq_of_subset_of_openSegment_subset interior_subset
    (fun y hy ↦ hconv.openSegment_interior_closure_subset_interior hx (subset_closure hy)) ξ

/-- For convex $\Omega$ and $x \in \mathrm{int}(\Omega)$, passing from $\Omega$ to
$\overline{\Omega}$ leaves `minkowskiFun` unchanged. -/
theorem minkowskiFun_closure_of_mem_interior {Ω : Set E} (hconv : Convex ℝ Ω)
    {x : E} (hx : x ∈ interior Ω) : minkowskiFun (closure Ω) x = minkowskiFun Ω x := by
  rw [← minkowskiFun_interior_of_mem_interior hconv hx]; symm
  ext ξ; simp only [minkowskiFun_def]; congr 1
  exact radialExtent_eq_of_subset_of_openSegment_subset (interior_subset.trans subset_closure)
    (fun y hy ↦ hconv.openSegment_interior_closure_subset_interior hx hy) ξ

end NormedSpace

/-! ### 3. Explicit Formulas on Euclidean Balls and Half-Spaces -/

section ExplicitFormulas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sSup_ofReal_Ico {t₀ : ℝ} (ht₀ : 0 < t₀) :
    sSup ((fun t : ℝ ↦ ENNReal.ofReal t) '' Ico 0 t₀) = ENNReal.ofReal t₀ := by
  refine le_antisymm (sSup_le ?_) (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  · rintro _ ⟨t, ht, rfl⟩; exact ENNReal.ofReal_le_ofReal ht.2.le
  · rcases le_or_gt t₀ (ε : ℝ) with htε | hεt
    · exact (ENNReal.ofReal_le_ofReal htε).trans (ENNReal.ofReal_coe_nnreal.trans_le le_add_self)
    · set r := t₀ - (ε : ℝ) / 2
      have hr0 : 0 < r := by dsimp [r]; linarith [NNReal.coe_pos.mpr hε]
      have hrt : r < t₀ := by dsimp [r]; linarith [NNReal.coe_pos.mpr hε]
      have hle : ENNReal.ofReal r ≤ sSup ((fun t : ℝ ↦ ENNReal.ofReal t) '' Ico 0 t₀) :=
        le_sSup ⟨r, ⟨hr0.le, hrt⟩, rfl⟩
      calc
        ENNReal.ofReal t₀ ≤ ENNReal.ofReal (r + (ε : ℝ)) :=
          ENNReal.ofReal_le_ofReal (by dsimp [r]; linarith [NNReal.coe_pos.mpr hε])
        _ = ENNReal.ofReal r + ε := by
          rw [ENNReal.ofReal_add hr0.le (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
        _ ≤ sSup ((fun t : ℝ ↦ ENNReal.ofReal t) '' Ico 0 t₀) + ε := by gcongr

private lemma sSup_ofReal_Icc {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    sSup ((fun t : ℝ ↦ ENNReal.ofReal t) '' Icc 0 t₀) = ENNReal.ofReal t₀ := by
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨t₀, ⟨ht₀, le_rfl⟩, rfl⟩)
  rintro _ ⟨t, ht, rfl⟩; exact ENNReal.ofReal_le_ofReal ht.2

/-- Explicit Minkowski functional of the open Euclidean ball $B(0, R)$ at $x \in B(0, R)$:
$$\mu_{B(0, R), x}(\xi) =
\frac{\sqrt{\langle \xi, x \rangle^2 + (R^2 - \|x\|^2)\|\xi\|^2} + \langle \xi, x \rangle}
{R^2 - \|x\|^2}.$$ -/
theorem minkowskiFun_ball {R : ℝ} {x : E} (hx : ‖x‖ < R) (ξ : E) :
    minkowskiFun (Metric.ball 0 R) x ξ =
      ENNReal.ofReal
        ((√(⟪ξ, x⟫ ^ 2 + (R ^ 2 - ‖x‖ ^ 2) * ‖ξ‖ ^ 2) + ⟪ξ, x⟫) / (R ^ 2 - ‖x‖ ^ 2)) := by
  have hR : 0 < R := (norm_nonneg x).trans_lt hx
  have hx_mem : x ∈ Metric.ball (0 : E) R := by simpa using hx
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [minkowskiFun_zero hx_mem]
  set D : ℝ := R ^ 2 - ‖x‖ ^ 2
  have hD : 0 < D := sub_pos.mpr (sq_lt_sq' (by linarith [norm_nonneg x]) hx)
  have hξ_sq : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
  set Δ : ℝ := ⟪ξ, x⟫ ^ 2 + D * ‖ξ‖ ^ 2
  have hΔ_gt : ⟪ξ, x⟫ ^ 2 < Δ := lt_add_of_pos_right _ (mul_pos hD hξ_sq)
  have hΔ_nonneg : 0 ≤ Δ := (sq_nonneg _).trans hΔ_gt.le
  have habs_lt : |⟪ξ, x⟫| < √Δ :=
    (Real.sqrt_sq_eq_abs _).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _) hΔ_gt)
  have hsqrt_pos : 0 < √Δ := (abs_nonneg _).trans_lt habs_lt
  have hsub_pos : 0 < √Δ - ⟪ξ, x⟫ := by linarith [(abs_lt.mp habs_lt).2]
  set t₀ : ℝ := (√Δ - ⟪ξ, x⟫) / ‖ξ‖ ^ 2
  have ht₀_pos : 0 < t₀ := div_pos hsub_pos hξ_sq
  have hset : {t : ℝ | 0 ≤ t ∧ x + t • ξ ∈ Metric.ball (0 : E) R} = Ico 0 t₀ := by
    ext t; rw [Set.mem_ofPred_eq, Set.mem_Ico, Metric.mem_ball, dist_zero_right]
    refine and_congr_right fun ht0 ↦ ?_
    have hnorm_iff : ‖x + t • ξ‖ < R ↔ ‖x + t • ξ‖ ^ 2 < R ^ 2 :=
      ⟨fun h ↦ sq_lt_sq' (by linarith [norm_nonneg (x + t • ξ)]) h,
       fun h ↦ lt_of_pow_lt_pow_left₀ 2 hR.le h⟩
    rw [hnorm_iff, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0,
      mul_pow, real_inner_comm ξ x]
    have hquad : ‖x‖ ^ 2 + 2 * (t * ⟪ξ, x⟫) + t ^ 2 * ‖ξ‖ ^ 2 < R ^ 2 ↔
        (t * ‖ξ‖ ^ 2 + ⟪ξ, x⟫) ^ 2 < (√Δ) ^ 2 := by
      rw [Real.sq_sqrt hΔ_nonneg]; dsimp only [Δ, D]; constructor <;> intro h <;> nlinarith [hξ_sq]
    rw [hquad, sq_lt_sq, abs_of_pos hsqrt_pos, abs_lt]
    have hlow : -√Δ < t * ‖ξ‖ ^ 2 + ⟪ξ, x⟫ := by
      linarith [mul_nonneg ht0 hξ_sq.le, (abs_lt.mp habs_lt).1]
    exact ⟨fun h ↦ (lt_div_iff₀ hξ_sq).mpr (by linarith [h.2]),
      fun h ↦ ⟨hlow, by linarith [(lt_div_iff₀ hξ_sq).mp h]⟩⟩
  rw [minkowskiFun_def, radialExtent_def, hset, sSup_ofReal_Ico ht₀_pos,
    ← ENNReal.ofReal_inv_of_pos ht₀_pos]
  congr 1; dsimp only [t₀]; rw [inv_div, div_eq_div_iff hsub_pos.ne' hD.ne']
  have hsq : (√Δ) ^ 2 = Δ := Real.sq_sqrt hΔ_nonneg
  dsimp only [Δ] at hsq; nlinarith [hsq]

/-- Explicit Minkowski functional of the closed Euclidean ball $\overline{B}(0, R)$ at
$x \in B(0, R)$: agrees with `minkowskiFun_ball`. -/
theorem minkowskiFun_closedBall {R : ℝ} {x : E} (hx : ‖x‖ < R) (ξ : E) :
    minkowskiFun (Metric.closedBall 0 R) x ξ =
      ENNReal.ofReal
        ((√(⟪ξ, x⟫ ^ 2 + (R ^ 2 - ‖x‖ ^ 2) * ‖ξ‖ ^ 2) + ⟪ξ, x⟫) / (R ^ 2 - ‖x‖ ^ 2)) := by
  have hR : 0 < R := (norm_nonneg x).trans_lt hx
  have hx_int : x ∈ interior (Metric.ball (0 : E) R) := by
    rw [Metric.isOpen_ball.interior_eq]; simpa using hx
  rw [← closure_ball (0 : E) hR.ne',
    minkowskiFun_closure_of_mem_interior (convex_ball 0 R) hx_int, minkowskiFun_ball hx ξ]

/-- Explicit Minkowski functional of the open half-space
$\{z \in E \mid \langle \nu, z \rangle < s\}$ at any $x$ satisfying $\langle \nu, x \rangle < s$. -/
theorem minkowskiFun_halfSpace_lt {ν x : E} {s : ℝ} (hνx : ⟪ν, x⟫ < s) (ξ : E) :
    minkowskiFun {z : E | ⟪ν, z⟫ < s} x ξ =
      ENNReal.ofReal (max (⟪ν, ξ⟫ / (s - ⟪ν, x⟫)) 0) := by
  have hden : 0 < s - ⟪ν, x⟫ := sub_pos.mpr hνx
  rcases le_or_gt ⟪ν, ξ⟫ 0 with hle | hpos
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hle hden.le), ENNReal.ofReal_zero]
    refine minkowskiFun_eq_zero_of_ray_subset fun t ht ↦ ?_
    change ⟪ν, x + t • ξ⟫ < s; rw [inner_add_right, real_inner_smul_right]; nlinarith
  · rw [max_eq_left (div_pos hpos hden).le]
    set t₀ : ℝ := (s - ⟪ν, x⟫) / ⟪ν, ξ⟫
    have ht₀ : 0 < t₀ := div_pos hden hpos
    have hset : {t : ℝ | 0 ≤ t ∧ x + t • ξ ∈ {z : E | ⟪ν, z⟫ < s}} = Ico 0 t₀ := by
      ext t; rw [Set.mem_ofPred_eq, Set.mem_Ico]
      refine and_congr_right fun _ ↦ ?_
      rw [Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right]
      dsimp only [t₀]; rw [lt_div_iff₀ hpos]; constructor <;> intro h <;> linarith
    rw [minkowskiFun_def, radialExtent_def, hset, sSup_ofReal_Ico ht₀,
      ← ENNReal.ofReal_inv_of_pos ht₀, inv_div]

/-- Explicit Minkowski functional of the closed half-space
$\{z \in E \mid \langle \nu, z \rangle \le s\}$ at any $x$ with $\langle \nu, x \rangle < s$. -/
theorem minkowskiFun_halfSpace_le {ν x : E} {s : ℝ} (hνx : ⟪ν, x⟫ < s) (ξ : E) :
    minkowskiFun {z : E | ⟪ν, z⟫ ≤ s} x ξ =
      ENNReal.ofReal (max (⟪ν, ξ⟫ / (s - ⟪ν, x⟫)) 0) := by
  have hden : 0 < s - ⟪ν, x⟫ := sub_pos.mpr hνx
  rcases le_or_gt ⟪ν, ξ⟫ 0 with hle | hpos
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hle hden.le), ENNReal.ofReal_zero]
    refine minkowskiFun_eq_zero_of_ray_subset fun t ht ↦ ?_
    change ⟪ν, x + t • ξ⟫ ≤ s; rw [inner_add_right, real_inner_smul_right]; nlinarith
  · rw [max_eq_left (div_pos hpos hden).le]
    set t₀ : ℝ := (s - ⟪ν, x⟫) / ⟪ν, ξ⟫
    have ht₀ : 0 < t₀ := div_pos hden hpos
    have hset : {t : ℝ | 0 ≤ t ∧ x + t • ξ ∈ {z : E | ⟪ν, z⟫ ≤ s}} = Icc 0 t₀ := by
      ext t; rw [Set.mem_ofPred_eq, Set.mem_Icc]
      refine and_congr_right fun _ ↦ ?_
      rw [Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right]
      dsimp only [t₀]; rw [le_div_iff₀ hpos]; constructor <;> intro h <;> linarith
    rw [minkowskiFun_def, radialExtent_def, hset, sSup_ofReal_Icc ht₀.le,
      ← ENNReal.ofReal_inv_of_pos ht₀, inv_div]

end ExplicitFormulas

/-! ### 4. Support Hyperplanes and Strict Convexity -/

section SupportHyperplanesAndStrictConvexity

open PaperLib.AffineSubspace (IsHyperplane innerEqHyperplane isHyperplane_innerEqHyperplane
  mem_innerEqHyperplane_iff)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An affine subspace $A \subseteq E$ is a *support hyperplane* of $\Omega \subseteq E$ if
$\overline{\Omega} \cap A \ne \emptyset$ and $A = \{z \mid \langle a, z \rangle = b\}$ for some
$a \ne 0$ and $b \in \mathbb{R}$ with $\langle a, y \rangle \le b$ for all $y \in \Omega$
(equivalently, by continuity of $\langle a, \cdot \rangle$, for all $y \in \overline{\Omega}$). -/
def IsSupportHyperplane (Ω : Set E) (A : AffineSubspace ℝ E) : Prop :=
  (closure Ω ∩ (A : Set E)).Nonempty ∧
    ∃ (a : E) (b : ℝ), a ≠ 0 ∧ A = innerEqHyperplane a b ∧
      ∀ y ∈ Ω, ⟪a, y⟫ ≤ b

lemma isSupportHyperplane_def (Ω : Set E) (A : AffineSubspace ℝ E) :
    IsSupportHyperplane Ω A =
      ((closure Ω ∩ (A : Set E)).Nonempty ∧
        ∃ (a : E) (b : ℝ), a ≠ 0 ∧ A = innerEqHyperplane a b ∧
          ∀ y ∈ Ω, ⟪a, y⟫ ≤ b) := rfl

@[simp, grind =]
lemma isSupportHyperplane_iff {Ω : Set E} {A : AffineSubspace ℝ E} :
    IsSupportHyperplane Ω A ↔
      (closure Ω ∩ (A : Set E)).Nonempty ∧
        ∃ (a : E) (b : ℝ), a ≠ 0 ∧ A = innerEqHyperplane a b ∧
          ∀ y ∈ Ω, ⟪a, y⟫ ≤ b := Iff.rfl

/-- Every support hyperplane of $\Omega$ meets $\overline{\Omega}$. -/
lemma IsSupportHyperplane.closure_inter_nonempty {Ω : Set E} {A : AffineSubspace ℝ E}
    (h : IsSupportHyperplane Ω A) : (closure Ω ∩ (A : Set E)).Nonempty := h.1

/-- Every support hyperplane is an affine hyperplane (`PaperLib.AffineSubspace.IsHyperplane`). -/
theorem IsSupportHyperplane.isHyperplane {Ω : Set E} {A : AffineSubspace ℝ E}
    (h : IsSupportHyperplane Ω A) : IsHyperplane A := by
  obtain ⟨_, a, b, ha, rfl, _⟩ := h
  exact isHyperplane_innerEqHyperplane ha b

/-- An affine subspace $A \subseteq E$ is a *support hyperplane of $\Omega$ at $x$* if $A$ is a
support hyperplane of $\Omega$ and $x \in \overline{\Omega} \cap A$. -/
def IsSupportHyperplaneAt (Ω : Set E) (A : AffineSubspace ℝ E) (x : E) : Prop :=
  IsSupportHyperplane Ω A ∧ x ∈ closure Ω ∩ (A : Set E)

lemma isSupportHyperplaneAt_def (Ω : Set E) (A : AffineSubspace ℝ E) (x : E) :
    IsSupportHyperplaneAt Ω A x = (IsSupportHyperplane Ω A ∧ x ∈ closure Ω ∩ (A : Set E)) := rfl

@[simp, grind =]
lemma isSupportHyperplaneAt_iff {Ω : Set E} {A : AffineSubspace ℝ E} {x : E} :
    IsSupportHyperplaneAt Ω A x ↔ IsSupportHyperplane Ω A ∧ x ∈ closure Ω ∩ (A : Set E) := Iff.rfl

/-- Projection from `IsSupportHyperplaneAt` to `IsSupportHyperplane`. -/
lemma IsSupportHyperplaneAt.isSupportHyperplane {Ω : Set E} {A : AffineSubspace ℝ E} {x : E}
    (h : IsSupportHyperplaneAt Ω A x) : IsSupportHyperplane Ω A := h.1

/-- The contact point of `IsSupportHyperplaneAt` lies in $\overline{\Omega}$. -/
lemma IsSupportHyperplaneAt.mem_closure {Ω : Set E} {A : AffineSubspace ℝ E} {x : E}
    (h : IsSupportHyperplaneAt Ω A x) : x ∈ closure Ω := h.2.1

/-- The contact point of `IsSupportHyperplaneAt` lies in $A$. -/
lemma IsSupportHyperplaneAt.mem_affineSubspace {Ω : Set E} {A : AffineSubspace ℝ E} {x : E}
    (h : IsSupportHyperplaneAt Ω A x) : x ∈ A := h.2.2

/-- In a finite-dimensional real inner product space, every frontier point $x \in \partial\Omega$
of a convex set $\Omega \subseteq E$ admits a support hyperplane of $\Omega$ at $x$. -/
theorem exists_isSupportHyperplaneAt_of_mem_frontier [FiniteDimensional ℝ E]
    {Ω : Set E} (hconv : Convex ℝ Ω) {x : E} (hx : x ∈ frontier Ω) :
    ∃ A : AffineSubspace ℝ E, IsSupportHyperplaneAt Ω A x := by
  by_cases hint : (interior Ω).Nonempty
  · obtain ⟨f, hf_ne, hle⟩ := geometric_hahn_banach_of_nonempty_interior_point hconv hx.2 hint
    let a : E := (InnerProductSpace.toDual ℝ E).symm f
    have ha_ne : a ≠ 0 :=
      fun h0 ↦ hf_ne ((InnerProductSpace.toDual ℝ E).symm.map_eq_zero_iff.mp h0)
    have hfa : ∀ z : E, ⟪a, z⟫ = f z := fun _ ↦ InnerProductSpace.toDual_symm_apply
    have hx_mem : x ∈ closure Ω ∩ (innerEqHyperplane a ⟪a, x⟫ : Set E) :=
      ⟨hx.1, by simp⟩
    exact ⟨innerEqHyperplane a ⟪a, x⟫, ⟨⟨x, hx_mem⟩, a, ⟪a, x⟫, ha_ne, rfl,
      fun y hy ↦ by rw [hfa y, hfa x]; exact hle y hy⟩, hx_mem⟩
  · have hspan_ne : affineSpan ℝ Ω ≠ ⊤ :=
      fun htop ↦ hint (hconv.interior_nonempty_iff_affineSpan_eq_top.mpr htop)
    have hx_span : x ∈ affineSpan ℝ Ω :=
      closure_minimal (subset_affineSpan ℝ Ω) (affineSpan ℝ Ω).isClosed_of_finiteDimensional hx.1
    set W := (affineSpan ℝ Ω).direction
    have hW_ne : W ≠ ⊤ := fun hW ↦ hspan_ne <| eq_top_iff.mpr fun z _ ↦ by
      simpa using AffineSubspace.vadd_mem_of_mem_direction (hW ▸ Submodule.mem_top : z -ᵥ x ∈ W)
        hx_span
    have horth_ne : Wᗮ ≠ ⊥ := fun hb ↦ hW_ne <| by
      rw [← Submodule.orthogonal_orthogonal W, hb, Submodule.bot_orthogonal_eq_top]
    obtain ⟨a, haW, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    have hx_mem : x ∈ closure Ω ∩ (innerEqHyperplane a ⟪a, x⟫ : Set E) :=
      ⟨hx.1, by simp⟩
    refine ⟨innerEqHyperplane a ⟪a, x⟫,
      ⟨⟨x, hx_mem⟩, a, ⟪a, x⟫, ha_ne, rfl, fun y hy ↦ ?_⟩, hx_mem⟩
    have hyx : y - x ∈ W := by
      simpa [vsub_eq_sub] using
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ Ω hy) hx_span
    have horth : ⟪a, y - x⟫ = 0 := (Submodule.mem_orthogonal' W a).mp haW (y - x) hyx
    rw [inner_sub_right] at horth; linarith

private lemma exists_add_smul_mem_of_isOpen {Ω : Set E} (hopen : IsOpen Ω) {z : E} (hz : z ∈ Ω)
    {v : E} (hv : v ≠ 0) : ∃ t : ℝ, 0 < t ∧ z + t • v ∈ Ω := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen z hz
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have ht_pos : 0 < ε / (2 * ‖v‖) := div_pos hε (mul_pos two_pos hv_pos)
  refine ⟨ε / (2 * ‖v‖), ht_pos, hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
  calc
    ε / (2 * ‖v‖) * ‖v‖ = ε / 2 := by field_simp [hv_pos.ne']
    _ < ε := half_lt_self hε

private lemma closure_inter_eq_frontier_inter_of_isSupportHyperplane {Ω : Set E}
    (hopen : IsOpen Ω) {A : AffineSubspace ℝ E} (hA : IsSupportHyperplane Ω A) :
    closure Ω ∩ (A : Set E) = frontier Ω ∩ (A : Set E) := by
  obtain ⟨_, a, b, ha_ne, rfl, hle⟩ := hA
  ext z
  simp only [mem_inter_iff, SetLike.mem_coe, mem_innerEqHyperplane_iff, frontier,
    Set.mem_sdiff, hopen.interior_eq]
  refine ⟨fun ⟨hz_cl, hza⟩ ↦ ⟨⟨hz_cl, fun hzΩ ↦ ?_⟩, hza⟩, fun ⟨⟨hz_cl, _⟩, hza⟩ ↦ ⟨hz_cl, hza⟩⟩
  obtain ⟨t, ht_pos, hwΩ⟩ := exists_add_smul_mem_of_isOpen hopen hzΩ ha_ne
  have hle_w := hle _ hwΩ
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hza] at hle_w
  linarith [mul_pos ht_pos (sq_pos_of_pos (norm_pos_iff.mpr ha_ne))]

private lemma inner_le_on_closure {Ω : Set E} {a : E} {b : ℝ}
    (hle : ∀ y ∈ Ω, ⟪a, y⟫ ≤ b) : ∀ y ∈ closure Ω, ⟪a, y⟫ ≤ b :=
  closure_minimal (fun y hy ↦ hle y hy) (isClosed_le (innerSL ℝ a).continuous continuous_const)

/-- An open convex subset $\Omega \subseteq E$ is a *strictly convex domain* if its boundary
$\partial\Omega$ contains no nontrivial open line segment. -/
def IsStrictlyConvexDomain (Ω : Set E) : Prop :=
  IsOpen Ω ∧ Convex ℝ Ω ∧
    ∀ ⦃x y : E⦄, x ∈ frontier Ω → y ∈ frontier Ω → x ≠ y → ¬ (openSegment ℝ x y ⊆ frontier Ω)

lemma isStrictlyConvexDomain_def (Ω : Set E) :
    IsStrictlyConvexDomain Ω =
      (IsOpen Ω ∧ Convex ℝ Ω ∧
        ∀ ⦃x y : E⦄, x ∈ frontier Ω → y ∈ frontier Ω → x ≠ y →
          ¬ (openSegment ℝ x y ⊆ frontier Ω)) := rfl

@[simp, grind =]
lemma isStrictlyConvexDomain_iff {Ω : Set E} :
    IsStrictlyConvexDomain Ω ↔
      IsOpen Ω ∧ Convex ℝ Ω ∧
        ∀ ⦃x y : E⦄, x ∈ frontier Ω → y ∈ frontier Ω → x ≠ y →
          ¬ (openSegment ℝ x y ⊆ frontier Ω) := Iff.rfl

/-- Every strictly convex domain is open. -/
lemma IsStrictlyConvexDomain.isOpen {Ω : Set E} (h : IsStrictlyConvexDomain Ω) : IsOpen Ω := h.1

/-- Every strictly convex domain is convex. -/
lemma IsStrictlyConvexDomain.convex {Ω : Set E} (h : IsStrictlyConvexDomain Ω) : Convex ℝ Ω :=
  h.2.1

/-- Support-hyperplane intersection characterization of strict convexity: in a complete real inner
product space, an open convex set $\Omega$ is strictly convex if and only if every support
hyperplane of $\Omega$ meets $\partial\Omega$ in a unique point. -/
theorem isStrictlyConvexDomain_iff_unique_frontier_inter [CompleteSpace E] {Ω : Set E}
    (hopen : IsOpen Ω) (hconv : Convex ℝ Ω) :
    IsStrictlyConvexDomain Ω ↔
      ∀ A : AffineSubspace ℝ E, IsSupportHyperplane Ω A →
        ∃! x : E, x ∈ frontier Ω ∩ (A : Set E) := by
  refine ⟨fun hsc A hA ↦ ?_, fun huniq ↦ ⟨hopen, hconv, fun x y hx hy hxy hseg ↦ ?_⟩⟩
  · have heq := closure_inter_eq_frontier_inter_of_isSupportHyperplane hopen hA
    obtain ⟨x₀, hx₀⟩ := hA.closure_inter_nonempty; rw [heq] at hx₀
    refine ⟨x₀, hx₀, fun y hy ↦ ?_⟩
    by_contra hyx₀; apply hsc.2.2 hx₀.1 hy.1 (Ne.symm hyx₀); intro z hz
    exact ((Set.ext_iff.mp heq z).mp
      ⟨hconv.closure.openSegment_subset hx₀.1.1 hy.1.1 hz,
        A.convex.openSegment_subset hx₀.2 hy.2 hz⟩).1
  · have hne : Ω.Nonempty := closure_nonempty_iff.mp ⟨x, hx.1⟩
    set m : E := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
    have hm_fr : m ∈ frontier Ω :=
      hseg ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv hopen (hopen.interior_eq ▸ hm_fr.2)
    let a : E := (InnerProductSpace.toDual ℝ E).symm f
    have hfa : ∀ z : E, ⟪a, z⟫ = f z := fun _ ↦ InnerProductSpace.toDual_symm_apply
    have ha_ne : a ≠ 0 := fun h0 ↦ by
      obtain ⟨z₀, hz₀⟩ := hne; have hlt := hf z₀ hz₀
      rw [← hfa z₀, ← hfa m, h0, inner_zero_left, inner_zero_left] at hlt
      exact lt_irrefl 0 hlt
    let A := innerEqHyperplane a ⟪a, m⟫
    have hle_Ω : ∀ z ∈ Ω, ⟪a, z⟫ ≤ ⟪a, m⟫ := fun z hz ↦ by
      rw [hfa z, hfa m]; exact (hf z hz).le
    have hA : IsSupportHyperplane Ω A :=
      ⟨⟨m, hm_fr.1, by simp [A]⟩, a, ⟪a, m⟫, ha_ne, rfl, hle_Ω⟩
    have hle_cl := inner_le_on_closure hle_Ω
    have hxm : ⟪a, x⟫ ≤ ⟪a, m⟫ := hle_cl x hx.1
    have hym : ⟪a, y⟫ ≤ ⟪a, m⟫ := hle_cl y hy.1
    have hmid : ⟪a, m⟫ = (1 / 2 : ℝ) * ⟪a, x⟫ + (1 / 2 : ℝ) * ⟪a, y⟫ := by
      simp only [m, inner_add_right, real_inner_smul_right]
    obtain ⟨z₀, _, hz₀⟩ := huniq A hA
    exact hxy ((hz₀ x ⟨hx, by change ⟪a, x⟫ = ⟪a, m⟫; linarith⟩).trans
      (hz₀ y ⟨hy, by change ⟪a, y⟫ = ⟪a, m⟫; linarith⟩).symm)

/-- Pointwise disjointness characterization of strict convexity: in a complete real inner product
space, an open convex set $\Omega$ is strictly convex if and only if no affine subspace supports
$\Omega$ simultaneously at two distinct boundary points. -/
theorem isStrictlyConvexDomain_iff_disjoint_supportHyperplaneAt [CompleteSpace E] {Ω : Set E}
    (hopen : IsOpen Ω) (hconv : Convex ℝ Ω) :
    IsStrictlyConvexDomain Ω ↔
      ∀ ⦃x y : E⦄, x ∈ frontier Ω → y ∈ frontier Ω → x ≠ y →
        ∀ A : AffineSubspace ℝ E,
          ¬ (IsSupportHyperplaneAt Ω A x ∧ IsSupportHyperplaneAt Ω A y) := by
  rw [isStrictlyConvexDomain_iff_unique_frontier_inter hopen hconv]
  refine ⟨fun huniq x y hx hy hxy A ⟨hxA, hyA⟩ ↦ ?_, fun hdisj A hA ↦ ?_⟩
  · obtain ⟨z₀, _, hz₀⟩ := huniq A hxA.1
    exact hxy ((hz₀ x ⟨hx, hxA.2.2⟩).trans (hz₀ y ⟨hy, hyA.2.2⟩).symm)
  · have heq := closure_inter_eq_frontier_inter_of_isSupportHyperplane hopen hA
    obtain ⟨x₀, hx₀⟩ := hA.closure_inter_nonempty
    have hx₀_fr : x₀ ∈ frontier Ω ∩ (A : Set E) := heq ▸ hx₀
    refine ⟨x₀, hx₀_fr, fun y hy ↦ ?_⟩
    by_contra hyx₀
    exact hdisj hy.1 hx₀_fr.1 hyx₀ A ⟨⟨hA, heq.symm ▸ hy⟩, ⟨hA, hx₀⟩⟩

/-- Linear-functional maximum characterization of strict convexity: in a finite-dimensional real
inner product space, a nonempty bounded open convex set $\Omega$ is strictly convex if and only if
every nonzero continuous linear functional attains its maximum on $\partial\Omega$ at a unique
boundary point. -/
theorem isStrictlyConvexDomain_iff_unique_max_on_frontier [FiniteDimensional ℝ E] {Ω : Set E}
    (hopen : IsOpen Ω) (hconv : Convex ℝ Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) :
    IsStrictlyConvexDomain Ω ↔
      ∀ f : E →L[ℝ] ℝ, f ≠ 0 → ∃! x : E, x ∈ frontier Ω ∧ ∀ y ∈ frontier Ω, f y ≤ f x := by
  rw [isStrictlyConvexDomain_iff_unique_frontier_inter hopen hconv]
  have hnot_mem_of_max : ∀ {f : E →L[ℝ] ℝ}, f ≠ 0 →
      ∀ {z : E}, z ∈ closure Ω → (∀ w ∈ closure Ω, f w ≤ f z) → z ∈ frontier Ω := by
    intro f hf z hz_cl hmax
    refine ⟨hz_cl, hopen.interior_eq.symm ▸ fun hzΩ ↦ ?_⟩
    have hex : ∃ v : E, f v ≠ 0 := by
      by_contra hall; push Not at hall; exact hf (ContinuousLinearMap.ext hall)
    obtain ⟨v, hfv⟩ := hex
    set w : E := if 0 < f v then v else -v
    have hfw_pos : 0 < f w := by
      dsimp only [w]; split_ifs with hpos
      · exact hpos
      · rw [map_neg]; linarith [lt_of_le_of_ne (not_lt.mp hpos) hfv]
    obtain ⟨t, ht_pos, hz'_mem⟩ :=
      exists_add_smul_mem_of_isOpen hopen hzΩ (v := w) (fun h0 ↦ by simp [h0] at hfw_pos)
    have hle := hmax _ (subset_closure hz'_mem)
    rw [map_add, map_smul, smul_eq_mul] at hle; linarith [mul_pos ht_pos hfw_pos]
  refine ⟨fun huniq f hf ↦ ?_, fun hmax A hA ↦ ?_⟩
  · obtain ⟨x₀, hx₀_cl, hx₀_max⟩ :=
      hbdd.isCompact_closure.exists_isMaxOn hne.closure f.continuous.continuousOn
    have hx₀_fr : x₀ ∈ frontier Ω := hnot_mem_of_max hf hx₀_cl hx₀_max
    let a : E := (InnerProductSpace.toDual ℝ E).symm f
    have ha_ne : a ≠ 0 :=
      fun h0 ↦ hf ((InnerProductSpace.toDual ℝ E).symm.map_eq_zero_iff.mp h0)
    have hfa : ∀ z : E, ⟪a, z⟫ = f z := fun _ ↦ InnerProductSpace.toDual_symm_apply
    let A := innerEqHyperplane a (f x₀)
    have hA : IsSupportHyperplane Ω A :=
      ⟨⟨x₀, hx₀_cl, by simp [A, hfa]⟩, a, f x₀, ha_ne, rfl,
        fun y hy ↦ by rw [hfa y]; exact hx₀_max (subset_closure hy)⟩
    obtain ⟨z₀, _, hz₀_uniq⟩ := huniq A hA
    obtain rfl : z₀ = x₀ := (hz₀_uniq x₀ ⟨hx₀_fr, by simp [A, hfa]⟩).symm
    refine ⟨z₀, ⟨hx₀_fr, fun y hy ↦ hx₀_max hy.1⟩, fun y ⟨hy_fr, hy_max⟩ ↦ ?_⟩
    have hfy_eq : f y = f z₀ := le_antisymm (hx₀_max hy_fr.1) (hy_max z₀ hx₀_fr)
    exact hz₀_uniq y ⟨hy_fr, by simp [A, hfa, hfy_eq]⟩
  · have heq := closure_inter_eq_frontier_inter_of_isSupportHyperplane hopen hA
    obtain ⟨⟨x₀, hx₀_cl, hx₀A⟩, a, b, ha_ne, rfl, hle_Ω⟩ := hA
    have hle_cl := inner_le_on_closure hle_Ω
    have hx₀_eq : ⟪a, x₀⟫ = b := hx₀A
    have hx₀_fr : x₀ ∈ frontier Ω := ((Set.ext_iff.mp heq x₀).mp ⟨hx₀_cl, hx₀A⟩).1
    let f : E →L[ℝ] ℝ := innerSL ℝ a
    have hf_ne : f ≠ 0 :=
      fun h0 ↦ ha_ne (inner_self_eq_zero.mp (ContinuousLinearMap.ext_iff.mp h0 a))
    obtain ⟨z₀, _, hz₀_uniq⟩ := hmax f hf_ne
    obtain rfl : x₀ = z₀ := hz₀_uniq x₀
      ⟨hx₀_fr, fun y hy ↦ by change ⟪a, y⟫ ≤ ⟪a, x₀⟫; rw [hx₀_eq]; exact hle_cl y hy.1⟩
    refine ⟨x₀, ⟨hx₀_fr, hx₀A⟩, fun y ⟨hy_fr, hyA⟩ ↦ hz₀_uniq y ⟨hy_fr, fun w hw ↦ ?_⟩⟩
    change ⟪a, w⟫ ≤ ⟪a, y⟫; have hy_eq : ⟪a, y⟫ = b := hyA; rw [hy_eq]; exact hle_cl w hw.1

/-- Positive witness: every open Euclidean ball `Metric.ball c R` in any real inner product space
is a strictly convex domain. -/
theorem isStrictlyConvexDomain_ball (c : E) (R : ℝ) :
    IsStrictlyConvexDomain (Metric.ball c R) := by
  refine ⟨Metric.isOpen_ball, convex_ball c R, fun x y hx hy hxy hseg ↦ ?_⟩
  have hx_cl : ‖x - c‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using Metric.closure_ball_subset_closedBall hx.1
  have hy_cl : ‖y - c‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using Metric.closure_ball_subset_closedBall hy.1
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hR_pos : 0 < R := by
    have htri : ‖x - y‖ ≤ ‖x - c‖ + ‖y - c‖ :=
      (congr_arg norm (by abel : x - y = (x - c) - (y - c))).trans_le (norm_sub_le _ _)
    linarith
  set m : E := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hm_seg : m ∈ openSegment ℝ x y := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hm_not : m ∉ Metric.ball c R := by
    have hfr := (hseg hm_seg).2; rwa [(Metric.isOpen_ball (x := c) (ε := R)).interior_eq] at hfr
  rw [Metric.mem_ball, dist_eq_norm, not_lt] at hm_not
  have hmc : m - c = (1 / 2 : ℝ) • ((x - c) + (y - c)) := by
    calc
      m - c = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y - ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • c := by
        rw [show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, one_smul]
      _ = (1 / 2 : ℝ) • ((x - c) + (y - c)) := by
        rw [add_smul, smul_add, smul_sub, smul_sub]; abel
  have hm_sq : 4 * ‖m - c‖ ^ 2 = ‖(x - c) + (y - c)‖ ^ 2 := by
    rw [hmc, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
  have hpara : ‖(x - c) + (y - c)‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x - c‖ ^ 2 + 2 * ‖y - c‖ ^ 2 := by
    have h1 := norm_add_sq_real (x - c) (y - c)
    have h2 := norm_sub_sq_real (x - c) (y - c)
    rw [show (x - c) - (y - c) = x - y by abel] at h2; linarith
  have hx_sq : ‖x - c‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg (x - c)]) hx_cl
  have hy_sq : ‖y - c‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg (y - c)]) hy_cl
  have hm_ge : R ^ 2 ≤ ‖m - c‖ ^ 2 := sq_le_sq' (by linarith) hm_not
  nlinarith [sq_pos_of_pos hxy_pos]

end SupportHyperplanesAndStrictConvexity

section UnitSquareWitness

/-- Negative witness: the open unit square $(-1, 1)^2 \subseteq \mathbb{R}^2$ is open and convex,
yet fails `Convex.IsStrictlyConvexDomain` because its top boundary edge contains a nontrivial open
segment. -/
theorem not_isStrictlyConvexDomain_unitSquare :
    ¬ IsStrictlyConvexDomain
      ({x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Ioo (-1 : ℝ) 1}) := by
  set Q : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, x i ∈ Ioo (-1 : ℝ) 1}
  intro hsc
  have hmem_fr : ∀ a ∈ Ioo (-1 : ℝ) 1,
      (WithLp.toLp 2 ![a, 1] : EuclideanSpace ℝ (Fin 2)) ∈ frontier Q := fun a ha ↦ by
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_,
      hsc.isOpen.interior_eq.symm ▸ fun hQ ↦ (hQ 1).2.ne rfl⟩
    set δ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have h1δ : 1 - δ ∈ Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [min_le_right (ε / 2) (1 / 2)], by linarith⟩
    refine ⟨WithLp.toLp 2 ![a, 1 - δ], fun i ↦ by fin_cases i; exacts [ha, h1δ], ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖(WithLp.toLp 2 ![a, 1] : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![a, 1 - δ]‖ ^ 2 = δ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    have hle : δ < ε := (min_le_left (ε / 2) (1 / 2)).trans_lt (half_lt_self hε)
    nlinarith [norm_nonneg ((WithLp.toLp 2 ![a, 1] : EuclideanSpace ℝ (Fin 2)) -
      WithLp.toLp 2 ![a, 1 - δ])]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, 1]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1]
  have hne : p₁ ≠ p₂ := fun heq ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [p₁, p₂] at h0; norm_num at h0
  refine hsc.2.2 (hmem_fr (-1 / 2) (by norm_num)) (hmem_fr (1 / 2) (by norm_num)) hne fun z hz ↦ ?_
  rcases hz with ⟨u, v, hu, hv, huv, rfl⟩
  have hz_eq : u • p₁ + v • p₂ = WithLp.toLp 2 ![u * (-1 / 2) + v * (1 / 2), 1] := by
    ext i; fin_cases i
    · simp [p₁, p₂]
    · simp [p₁, p₂, huv]
  rw [hz_eq]; exact hmem_fr _ ⟨by nlinarith, by nlinarith⟩

end UnitSquareWitness

end Convex

/-! ### 5. Minkowski Extended Weak Metric -/

namespace Metric

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The translation-invariant *Minkowski extended weak metric* on $E$ induced by
$\Omega \subseteq E$, defined by $\delta_\Omega(x, y) = \mu_{\Omega, 0}(y - x)$. -/
noncomputable def minkowskiWeakMetric (Ω : Set E) (x y : E) : ℝ≥0∞ :=
  Convex.minkowskiFun Ω 0 (y - x)

lemma minkowskiWeakMetric_def (Ω : Set E) :
    minkowskiWeakMetric Ω = fun x y ↦ Convex.minkowskiFun Ω 0 (y - x) := rfl

@[simp, grind =]
lemma minkowskiWeakMetric_apply (Ω : Set E) (x y : E) :
    minkowskiWeakMetric Ω x y = Convex.minkowskiFun Ω 0 (y - x) := rfl

/-- For any convex set $\Omega \subseteq E$ containing $0$, `minkowskiWeakMetric Ω` is an extended
weak metric on $E$. -/
theorem isWeakEMetric_minkowskiWeakMetric {Ω : Set E} (hconv : Convex ℝ Ω) (h0 : (0 : E) ∈ Ω) :
    IsWeakEMetric (minkowskiWeakMetric Ω) := by
  rw [isWeakEMetric_iff]
  refine ⟨fun x ↦ by simp [Convex.minkowskiFun_zero h0], fun x y z ↦ ?_⟩
  simp only [minkowskiWeakMetric_apply]
  rw [show z - x = (y - x) + (z - y) by abel]
  exact Convex.minkowskiFun_add_le hconv 0 (y - x) (z - y)

/-- Translation formula for forward extended spheres of `minkowskiWeakMetric Ω`. -/
theorem forwardESphere_minkowskiWeakMetric_vadd (Ω : Set E) (x : E) (r : ℝ≥0∞) :
    forwardESphere (minkowskiWeakMetric Ω) x r =
      x +ᵥ forwardESphere (minkowskiWeakMetric Ω) 0 r := by
  ext y
  simp [mem_forwardESphere, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, sub_eq_add_neg, add_comm]

/-- Right-sphere homothety: for $r > 0$, the forward extended sphere of `minkowskiWeakMetric Ω` of
radius `ENNReal.ofReal r` at $x$ is the translate and positive dilate
$x + r \cdot S^+_{\delta_\Omega}(0, 1)$. -/
theorem forwardESphere_minkowskiWeakMetric_eq (Ω : Set E) (x : E) {r : ℝ} (hr : 0 < r) :
    forwardESphere (minkowskiWeakMetric Ω) x (ENNReal.ofReal r) =
      x +ᵥ (r • forwardESphere (minkowskiWeakMetric Ω) 0 1) := by
  ext y
  rw [mem_forwardESphere, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub,
    mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_forwardESphere]
  simp only [minkowskiWeakMetric_apply, sub_zero]
  have hpos : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have htop : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    Convex.minkowskiFun Ω 0 (y - x) = ENNReal.ofReal r
        ↔ Convex.minkowskiFun Ω 0 (r • (r⁻¹ • (y - x))) = ENNReal.ofReal r * 1 := by
          rw [smul_inv_smul₀ hr.ne', mul_one]
    _ ↔ ENNReal.ofReal r * Convex.minkowskiFun Ω 0 (r⁻¹ • (y - x)) = ENNReal.ofReal r * 1 := by
          rw [Convex.minkowskiFun_smul_of_pos Ω 0 _ hr]
    _ ↔ Convex.minkowskiFun Ω 0 (r⁻¹ • (y - x)) = 1 := ENNReal.mul_right_inj hpos htop

/-- Every ray $t \mapsto x + t \cdot v$ on $[0, \infty)$ is a weak geodesic for
`minkowskiWeakMetric Ω` whenever $0 \in \Omega$. -/
theorem isWeakGeodesicOn_line_minkowskiWeakMetric {Ω : Set E} (h0 : (0 : E) ∈ Ω) (x v : E) :
    IsWeakGeodesicOn (minkowskiWeakMetric Ω) (Ici 0) (fun t ↦ x + t • v) := by
  rw [isWeakGeodesicOn_iff]; intro t₁ t₂ t₃ _ _ _ h₁₂ h₂₃; simp only [minkowskiWeakMetric_apply]
  have hd : ∀ a b : ℝ, x + b • v - (x + a • v) = (b - a) • v := fun a b ↦ by rw [sub_smul]; abel
  rw [hd t₁ t₂, hd t₂ t₃, hd t₁ t₃,
    Convex.minkowskiFun_smul_of_nonneg h0 v (sub_nonneg.mpr h₁₂),
    Convex.minkowskiFun_smul_of_nonneg h0 v (sub_nonneg.mpr h₂₃),
    Convex.minkowskiFun_smul_of_nonneg h0 v (sub_nonneg.mpr (h₁₂.trans h₂₃)),
    ← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr h₁₂) (sub_nonneg.mpr h₂₃),
    sub_add_sub_cancel']

end Module

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma isSymmetric_minkowskiWeakMetric_of_neg_eq {Ω : Set E} (hsym : -Ω = Ω) :
    IsWeakEMetric.IsSymmetric (minkowskiWeakMetric Ω) := by
  rw [IsWeakEMetric.isSymmetric_iff]; intro x y
  simp only [minkowskiWeakMetric_apply, Convex.minkowskiFun_def, Convex.radialExtent_def, zero_add]
  congr 3; ext t; refine and_congr_right fun _ ↦ ?_
  conv_lhs => rw [← hsym]
  rw [Set.mem_neg, ← smul_neg, neg_sub]

/-- For a closed convex set $\Omega \subseteq E$ containing $0$, `minkowskiWeakMetric Ω` is
symmetric if and only if $-\Omega = \Omega$. -/
theorem isSymmetric_minkowskiWeakMetric_iff_of_isClosed {Ω : Set E} (hconv : Convex ℝ Ω)
    (hcl : IsClosed Ω) (h0 : (0 : E) ∈ Ω) :
    IsWeakEMetric.IsSymmetric (minkowskiWeakMetric Ω) ↔ -Ω = Ω := by
  refine ⟨fun hsym ↦ ?_, isSymmetric_minkowskiWeakMetric_of_neg_eq⟩
  rw [IsWeakEMetric.isSymmetric_iff] at hsym; ext z
  rw [Set.mem_neg, ← Convex.minkowskiFun_sub_le_one_iff hconv hcl h0,
    ← Convex.minkowskiFun_sub_le_one_iff hconv hcl h0]
  simp only [sub_zero]; have h := hsym z 0
  simp only [minkowskiWeakMetric_apply, zero_sub, sub_zero] at h; rw [h]

/-- For an open convex set $\Omega \subseteq E$ containing $0$, `minkowskiWeakMetric Ω` is
symmetric if and only if $-\Omega = \Omega$. -/
theorem isSymmetric_minkowskiWeakMetric_iff_of_isOpen {Ω : Set E} (hconv : Convex ℝ Ω)
    (hopen : IsOpen Ω) (h0 : (0 : E) ∈ Ω) :
    IsWeakEMetric.IsSymmetric (minkowskiWeakMetric Ω) ↔ -Ω = Ω := by
  refine ⟨fun hsym ↦ ?_, isSymmetric_minkowskiWeakMetric_of_neg_eq⟩
  rw [IsWeakEMetric.isSymmetric_iff] at hsym
  have hsub := Set.ext_iff.mp (Convex.setOf_minkowskiFun_lt_one_eq_of_isOpen hconv hopen h0)
  ext z; rw [Set.mem_neg, ← hsub (-z), ← hsub z]; simp only [Set.mem_ofPred_eq, sub_zero]
  have h := hsym 0 z; simp only [minkowskiWeakMetric_apply, sub_zero, zero_sub] at h; rw [h]

private lemma line_through_zero_of_isClosed {Ω : Set E} (hconv : Convex ℝ Ω) (hcl : IsClosed Ω)
    (h0 : (0 : E) ∈ Ω) {x₀ u : E} (hline : ∀ t : ℝ, x₀ + t • u ∈ Ω) (t : ℝ) : t • u ∈ Ω := by
  have hev : ∀ᶠ n : ℕ in atTop, (((n : ℝ) + 1)⁻¹) • x₀ + t • u ∈ Ω := by
    refine Filter.Eventually.of_forall fun n ↦ ?_
    set r : ℝ := (n : ℝ) + 1
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hr1 : 1 ≤ r := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hcomb : (1 - r⁻¹) • (0 : E) + r⁻¹ • (x₀ + (r * t) • u) = r⁻¹ • x₀ + t • u := by
      rw [smul_zero, zero_add, smul_add, smul_smul, inv_mul_cancel_left₀ hr_pos.ne']
    exact hcomb ▸ hconv h0 (hline (r * t)) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr1))
      (inv_nonneg.mpr hr_pos.le) (sub_add_cancel 1 r⁻¹)
  have htend_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact hcl.mem_of_tendsto (by simpa using (htend_inv.smul_const x₀).add_const (t • u)) hev

private lemma smul_mem_of_two_mul_smul_mem_closure {Ω : Set E} (hconv : Convex ℝ Ω)
    (h0_int : (0 : E) ∈ interior Ω) {u : E} {t : ℝ} (hcl : (2 * t) • u ∈ closure Ω) :
    t • u ∈ Ω := by
  have hseg : t • u ∈ openSegment ℝ (0 : E) ((2 * t) • u) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
      by rw [smul_zero, zero_add, smul_smul, show (1 / 2 : ℝ) * (2 * t) = t by ring]⟩
  exact interior_subset (hconv.openSegment_interior_closure_subset_interior h0_int hcl hseg)

private lemma isWeaklySeparating_minkowskiWeakMetric_iff_no_origin_line {Ω : Set E}
    (hconv : Convex ℝ Ω) (h0 : (0 : E) ∈ Ω) :
    IsWeakEMetric.IsWeaklySeparating (minkowskiWeakMetric Ω) ↔
      ¬ ∃ u : E, u ≠ 0 ∧ ∀ t : ℝ, t • u ∈ Ω := by
  rw [(isWeakEMetric_minkowskiWeakMetric hconv h0).isWeaklySeparating_iff_eq_of_eq_zero]
  refine ⟨fun hsep ⟨u, hu_ne, hline⟩ ↦ hu_ne ?_, fun hno x y hxy hyx ↦ ?_⟩
  · have h1 : minkowskiWeakMetric Ω 0 u = 0 := by
      rw [minkowskiWeakMetric_apply, sub_zero, Convex.minkowskiFun_eq_zero_iff hconv h0]
      exact fun t _ ↦ by simpa using hline t
    have h2 : minkowskiWeakMetric Ω u 0 = 0 := by
      rw [minkowskiWeakMetric_apply, zero_sub, Convex.minkowskiFun_eq_zero_iff hconv h0]
      exact fun t _ ↦ by simpa [smul_neg, ← neg_smul] using hline (-t)
    exact (hsep h1 h2).symm
  · by_contra hne; apply hno; refine ⟨y - x, sub_ne_zero.mpr (Ne.symm hne), fun t ↦ ?_⟩
    rw [minkowskiWeakMetric_apply, Convex.minkowskiFun_eq_zero_iff hconv h0] at hxy hyx
    rcases le_or_gt 0 t with ht | ht
    · simpa using hxy t ht
    · have h := hyx (-t) (by linarith)
      rwa [show 0 + (-t) • (x - y) = t • (y - x) by rw [zero_add, neg_smul, ← smul_neg, neg_sub]]
        at h

/-- For a closed convex set $\Omega \subseteq E$ containing $0$, `minkowskiWeakMetric Ω` is weakly
separating if and only if $\Omega$ contains no full affine line. -/
theorem isWeaklySeparating_minkowskiWeakMetric_iff_of_isClosed {Ω : Set E} (hconv : Convex ℝ Ω)
    (hcl : IsClosed Ω) (h0 : (0 : E) ∈ Ω) :
    IsWeakEMetric.IsWeaklySeparating (minkowskiWeakMetric Ω) ↔
      ¬ ∃ x₀ u : E, u ≠ 0 ∧ ∀ t : ℝ, x₀ + t • u ∈ Ω := by
  rw [isWeaklySeparating_minkowskiWeakMetric_iff_no_origin_line hconv h0]
  refine not_congr ⟨fun ⟨u, hu, hline⟩ ↦ ⟨0, u, hu, fun t ↦ by simpa using hline t⟩, ?_⟩
  rintro ⟨x₀, u, hu, hline⟩
  exact ⟨u, hu, line_through_zero_of_isClosed hconv hcl h0 hline⟩

/-- For an open convex set $\Omega \subseteq E$ containing $0$, `minkowskiWeakMetric Ω` is weakly
separating if and only if $\Omega$ contains no full affine line. -/
theorem isWeaklySeparating_minkowskiWeakMetric_iff_of_isOpen {Ω : Set E} (hconv : Convex ℝ Ω)
    (hopen : IsOpen Ω) (h0 : (0 : E) ∈ Ω) :
    IsWeakEMetric.IsWeaklySeparating (minkowskiWeakMetric Ω) ↔
      ¬ ∃ x₀ u : E, u ≠ 0 ∧ ∀ t : ℝ, x₀ + t • u ∈ Ω := by
  rw [isWeaklySeparating_minkowskiWeakMetric_iff_no_origin_line hconv h0]
  refine not_congr ⟨fun ⟨u, hu, hline⟩ ↦ ⟨0, u, hu, fun t ↦ by simpa using hline t⟩, ?_⟩
  rintro ⟨x₀, u, hu, hline⟩
  have hcl_line : ∀ s : ℝ, s • u ∈ closure Ω :=
    line_through_zero_of_isClosed hconv.closure isClosed_closure (subset_closure h0)
      fun s ↦ subset_closure (hline s)
  exact ⟨u, hu, fun t ↦
    smul_mem_of_two_mul_smul_mem_closure hconv (hopen.interior_eq.symm ▸ h0) (hcl_line (2 * t))⟩

/-- Unit forward extended sphere at $0$ for any convex set $\Omega$ with
$0 \in \mathrm{int}(\Omega)$: $S^+_{\delta_\Omega}(0, 1) = \partial\Omega$. -/
theorem forwardESphere_minkowskiWeakMetric_one_eq_frontier_of_mem_interior {Ω : Set E}
    (hconv : Convex ℝ Ω) (h0 : (0 : E) ∈ interior Ω) :
    forwardESphere (minkowskiWeakMetric Ω) 0 1 = frontier Ω := by
  ext y
  rw [mem_forwardESphere, minkowskiWeakMetric_apply, sub_zero,
    Convex.minkowskiFun_eq_ofReal_gauge_of_mem_interior h0 y, show (-(0 : E)) +ᵥ Ω = Ω by simp,
    ← ENNReal.ofReal_one]
  have hg_iff : ENNReal.ofReal (gauge Ω y) = ENNReal.ofReal 1 ↔ gauge Ω y = 1 :=
    ⟨fun h ↦ by
      have ht := congr_arg ENNReal.toReal h
      rwa [ENNReal.toReal_ofReal (gauge_nonneg y), ENNReal.toReal_ofReal zero_le_one] at ht,
     fun h ↦ h ▸ rfl⟩
  rw [hg_iff]
  exact gauge_eq_one_iff_mem_frontier hconv (mem_interior_iff_mem_nhds.mp h0)

/-- For an open convex set $\Omega$ containing $0$, the unit forward sphere at $0$ equals
$\partial\Omega$. -/
theorem forwardESphere_minkowskiWeakMetric_one_eq_frontier_of_isOpen {Ω : Set E}
    (hconv : Convex ℝ Ω) (hopen : IsOpen Ω) (h0 : (0 : E) ∈ Ω) :
    forwardESphere (minkowskiWeakMetric Ω) 0 1 = frontier Ω :=
  forwardESphere_minkowskiWeakMetric_one_eq_frontier_of_mem_interior hconv
    (hopen.interior_eq.symm ▸ h0)

/-- For a closed convex set $\Omega$ with $0 \in \mathrm{int}(\Omega)$, the unit forward sphere at
$0$ equals $\partial\Omega$. -/
theorem forwardESphere_minkowskiWeakMetric_one_eq_frontier_of_isClosed {Ω : Set E}
    (hconv : Convex ℝ Ω) (hcl : IsClosed Ω) (h0 : (0 : E) ∈ interior Ω) :
    forwardESphere (minkowskiWeakMetric Ω) 0 1 = frontier Ω := by
  ext y
  have hint_open := Convex.setOf_minkowskiFun_lt_one_eq_of_isOpen hconv.interior isOpen_interior h0
  rw [mem_forwardESphere, minkowskiWeakMetric_apply, sub_zero, frontier, Set.mem_sdiff,
    hcl.closure_eq, ← Convex.minkowskiFun_sub_le_one_iff hconv hcl (interior_subset h0) (y := y),
    ← Set.ext_iff.mp hint_open y]
  simp only [Set.mem_ofPred_eq, sub_zero, Convex.minkowskiFun_interior_of_mem_interior hconv h0]
  exact eq_iff_le_not_lt

/-- In finite dimensions, for a convex set $\Omega \subseteq E$ containing $0$,
`minkowskiWeakMetric Ω` is finite everywhere if and only if $0 \in \mathrm{int}(\Omega)$. -/
theorem isFinite_minkowskiWeakMetric_iff [FiniteDimensional ℝ E] {Ω : Set E}
    (hconv : Convex ℝ Ω) (h0 : (0 : E) ∈ Ω) :
    IsWeakEMetric.IsFinite (minkowskiWeakMetric Ω) ↔ (0 : E) ∈ interior Ω := by
  rw [IsWeakEMetric.isFinite_iff]
  refine ⟨fun hfin ↦ ?_, fun h0_int x y ↦ Convex.minkowskiFun_lt_top_of_mem_interior h0_int (y - x)⟩
  have hpos_ray : ∀ v : E, ∃ t : ℝ, 0 < t ∧ t • v ∈ Ω := fun v ↦ by
    have hlt := hfin 0 v
    rw [minkowskiWeakMetric_apply, sub_zero, Convex.minkowskiFun_def, ENNReal.inv_lt_top] at hlt
    obtain ⟨_, ⟨t, ⟨_, htΩ⟩, rfl⟩, ht_pos⟩ := lt_sSup_iff.mp hlt
    exact ⟨t, ENNReal.ofReal_pos.mp ht_pos, zero_add (t • v) ▸ htΩ⟩
  let n := Module.finrank ℝ E
  let b := Module.finBasis ℝ E
  choose tPos htPos_pos htPos_mem using fun i : Fin n ↦ hpos_ray (b i)
  choose tNeg htNeg_pos htNeg_mem using fun i : Fin n ↦ hpos_ray (-b i)
  let S : ℝ := 1 + ∑ i : Fin n, ((tPos i)⁻¹ + (tNeg i)⁻¹)
  have hS_pos : 0 < S :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ ↦
      add_nonneg (inv_nonneg.mpr (htPos_pos i).le) (inv_nonneg.mpr (htNeg_pos i).le))
  let c : ℝ := S⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hS_pos
  have hc_scale : ∀ {v : E} {tv : ℝ}, 0 < tv → tv • v ∈ Ω → c < tv → c • v ∈ Ω :=
    fun {v tv} htv htv_mem hct ↦ by
      have hcomb : (1 - c / tv) • (0 : E) + (c / tv) • (tv • v) = c • v := by
        rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ htv.ne']
      exact hcomb ▸ hconv h0 htv_mem (sub_nonneg.mpr ((div_le_one htv).mpr hct.le))
        (div_nonneg hc_pos.le htv.le) (sub_add_cancel 1 (c / tv))
  have hc_mem_pos : ∀ i : Fin n, c • b i ∈ Ω := fun i ↦ by
    have hle_sum : (tPos i)⁻¹ ≤ ∑ j : Fin n, ((tPos j)⁻¹ + (tNeg j)⁻¹) :=
      (le_add_of_nonneg_right (inv_nonneg.mpr (htNeg_pos i).le)).trans
        (Finset.single_le_sum (fun j _ ↦ add_nonneg (inv_nonneg.mpr (htPos_pos j).le)
          (inv_nonneg.mpr (htNeg_pos j).le)) (Finset.mem_univ i))
    exact hc_scale (htPos_pos i) (htPos_mem i)
      ((inv_lt_comm₀ hS_pos (htPos_pos i)).mpr (by dsimp [S]; linarith))
  have hc_mem_neg : ∀ i : Fin n, c • (-b i) ∈ Ω := fun i ↦ by
    have hle_sum : (tNeg i)⁻¹ ≤ ∑ j : Fin n, ((tPos j)⁻¹ + (tNeg j)⁻¹) :=
      (le_add_of_nonneg_left (inv_nonneg.mpr (htPos_pos i).le)).trans
        (Finset.single_le_sum (fun j _ ↦ add_nonneg (inv_nonneg.mpr (htPos_pos j).le)
          (inv_nonneg.mpr (htNeg_pos j).le)) (Finset.mem_univ i))
    exact hc_scale (htNeg_pos i) (htNeg_mem i)
      ((inv_lt_comm₀ hS_pos (htNeg_pos i)).mpr (by dsimp [S]; linarith))
  let r : ℝ := c / ((n : ℝ) + 1)
  have hr_pos : 0 < r := div_pos hc_pos (by positivity)
  let U : Set E := {w : E | ∀ i : Fin n, |b.repr w i| < r}
  have hU_open : IsOpen U := by
    rw [show U = ⋂ i : Fin n, (fun w : E ↦ |b.repr w i|) ⁻¹' Iio r by ext w; simp [U]]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Iio.preimage (continuous_abs.comp (b.coord i).continuous_of_finiteDimensional)
  refine interior_maximal (fun w hw ↦ ?_) hU_open (fun _ ↦ by simp [hr_pos])
  let α : Option (Fin n) → ℝ := fun
    | none => 1 - ∑ i : Fin n, |b.repr w i| / c
    | some i => |b.repr w i| / c
  let u : Option (Fin n) → E := fun
    | none => 0
    | some i => if 0 ≤ b.repr w i then c • b i else c • (-b i)
  have hsum_lt : ∑ i : Fin n, |b.repr w i| / c ≤ (n : ℝ) / ((n : ℝ) + 1) := by
    calc
      ∑ i : Fin n, |b.repr w i| / c ≤ ∑ _i : Fin n, r / c :=
        Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right (hw i).le hc_pos.le
      _ = (n : ℝ) * (r / c) := by simp
      _ = (n : ℝ) / ((n : ℝ) + 1) := by dsimp only [r]; field_simp [hc_pos.ne']
  have hα_nonneg : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))), 0 ≤ α o := by
    rintro (_ | i) _
    · have hle1 : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      dsimp only [α]; linarith
    · exact div_nonneg (abs_nonneg _) hc_pos.le
  have hα_sum : ∑ o ∈ (Finset.univ : Finset (Option (Fin n))), α o = 1 := by
    rw [Fintype.sum_option]; exact sub_add_cancel 1 _
  have hu_mem : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))), u o ∈ Ω := by
    rintro (_ | i) _; exacts [h0, by dsimp only [u]; split_ifs; exacts [hc_mem_pos i, hc_mem_neg i]]
  have hcombo_mem := hconv.sum_mem hα_nonneg hα_sum hu_mem
  have hcombo_eq : ∑ o ∈ (Finset.univ : Finset (Option (Fin n))), α o • u o = w := by
    rw [Fintype.sum_option]; dsimp only [α, u]; rw [smul_zero, zero_add]
    conv_rhs => rw [← b.sum_repr w]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hsign
    · rw [abs_of_nonneg hsign, smul_smul, div_mul_cancel₀ _ hc_pos.ne']
    · rw [abs_of_neg (not_le.mp hsign), smul_neg, smul_neg, smul_smul, neg_div, neg_mul,
        div_mul_cancel₀ _ hc_pos.ne', neg_smul, neg_neg]
  rwa [hcombo_eq] at hcombo_mem

private lemma isStronglySeparating_minkowskiWeakMetric_iff_no_ray {Ω : Set E}
    (hconv : Convex ℝ Ω) (h0 : (0 : E) ∈ Ω) :
    IsWeakEMetric.IsStronglySeparating (minkowskiWeakMetric Ω) ↔
      ¬ ∃ v : E, v ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → t • v ∈ Ω := by
  rw [(isWeakEMetric_minkowskiWeakMetric hconv h0).isStronglySeparating_iff_eq_of_eq_zero]
  refine ⟨fun hsep ⟨v, hv_ne, hray⟩ ↦ hv_ne ?_, fun hno x y hxy ↦ ?_⟩
  · have hzero : minkowskiWeakMetric Ω 0 v = 0 := by
      rw [minkowskiWeakMetric_apply, sub_zero, Convex.minkowskiFun_eq_zero_iff hconv h0]
      exact fun t ht ↦ by simpa using hray t ht
    exact (hsep hzero).symm
  · by_contra hne; apply hno
    rw [minkowskiWeakMetric_apply, Convex.minkowskiFun_eq_zero_iff hconv h0] at hxy
    exact ⟨y - x, sub_ne_zero.mpr (Ne.symm hne), fun t ht ↦ by simpa using hxy t ht⟩

private lemma exists_ray_of_not_isBounded_of_isClosed [FiniteDimensional ℝ E] {Ω : Set E}
    (hconv : Convex ℝ Ω) (hcl : IsClosed Ω) (h0 : (0 : E) ∈ Ω)
    (hunbdd : ¬ Bornology.IsBounded Ω) :
    ∃ u : E, u ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → t • u ∈ Ω := by
  have hex : ∀ n : ℕ, ∃ x ∈ Ω, (n : ℝ) + 1 < ‖x‖ := fun n ↦ by
    by_contra hsub; push Not at hsub
    exact hunbdd ((Metric.isBounded_closedBall (x := (0 : E)) (r := (n : ℝ) + 1)).subset
      fun x hx ↦ by simpa using hsub x hx)
  choose xSeq hxSeq_mem hxSeq_norm using hex
  have hx_pos : ∀ n : ℕ, 0 < ‖xSeq n‖ := fun n ↦ by
    linarith [hxSeq_norm n, Nat.cast_nonneg (α := ℝ) n]
  let uSeq : ℕ → E := fun n ↦ ‖xSeq n‖⁻¹ • xSeq n
  have hu_mem : ∀ n : ℕ, uSeq n ∈ sphere (0 : E) 1 := fun n ↦ by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hx_pos n).le),
      inv_mul_cancel₀ (hx_pos n).ne']
  obtain ⟨u, hu_sp, φ, hφ_mono, hφ_tend⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hu_mem
  have hu_ne : u ≠ 0 := by
    rw [mem_sphere, dist_zero_right] at hu_sp; exact norm_ne_zero_iff.mp (hu_sp ▸ one_ne_zero)
  refine ⟨u, hu_ne, fun t ht ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · simpa using h0
  · obtain ⟨N, hN⟩ := exists_nat_gt t
    have hev : ∀ᶠ k : ℕ in atTop, t • uSeq (φ k) ∈ Ω := by
      filter_upwards [Filter.eventually_ge_atTop N] with k hk
      have hcast : (N : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hk.trans (hφ_mono.id_le k))
      have hnorm_gt : t < ‖xSeq (φ k)‖ := by linarith [hxSeq_norm (φ k)]
      have hcomb : (1 - t / ‖xSeq (φ k)‖) • (0 : E) + (t / ‖xSeq (φ k)‖) • xSeq (φ k) =
          t • uSeq (φ k) := by dsimp only [uSeq]; rw [smul_zero, zero_add, div_eq_mul_inv, mul_smul]
      exact hcomb ▸ hconv h0 (hxSeq_mem (φ k))
        (sub_nonneg.mpr ((div_le_one (hx_pos (φ k))).mpr hnorm_gt.le))
        (div_nonneg ht_pos.le (hx_pos (φ k)).le) (sub_add_cancel 1 _)
    exact hcl.mem_of_tendsto (hφ_tend.const_smul t) hev

private lemma no_ray_of_isBounded {Ω : Set E} (hbdd : Bornology.IsBounded Ω) :
    ¬ ∃ v : E, v ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → t • v ∈ Ω := by
  rintro ⟨v, hv_ne, hray⟩
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E)
  have h0R : 0 ≤ R := by
    have h0mem := hR (by simpa using hray 0 le_rfl)
    simpa [mem_closedBall, dist_zero_right] using h0mem
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  set t : ℝ := (R + 1) / ‖v‖
  have ht_nonneg : 0 ≤ t := div_nonneg (by linarith) hv_pos.le
  have hmem := hR (hray t ht_nonneg)
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_nonneg] at hmem
  linarith [div_mul_cancel₀ (R + 1) hv_pos.ne']

/-- In finite dimensions, for a closed convex set $\Omega \subseteq E$ containing $0$,
`minkowskiWeakMetric Ω` is strongly separating if and only if $\Omega$ is bounded. -/
theorem isStronglySeparating_minkowskiWeakMetric_iff_of_isClosed [FiniteDimensional ℝ E]
    {Ω : Set E} (hconv : Convex ℝ Ω) (hcl : IsClosed Ω) (h0 : (0 : E) ∈ Ω) :
    IsWeakEMetric.IsStronglySeparating (minkowskiWeakMetric Ω) ↔ Bornology.IsBounded Ω := by
  rw [isStronglySeparating_minkowskiWeakMetric_iff_no_ray hconv h0]
  refine ⟨fun hno ↦ ?_, no_ray_of_isBounded⟩
  by_contra hunbdd
  exact hno (exists_ray_of_not_isBounded_of_isClosed hconv hcl h0 hunbdd)

/-- In finite dimensions, for an open convex set $\Omega \subseteq E$ containing $0$,
`minkowskiWeakMetric Ω` is strongly separating if and only if $\Omega$ is bounded. -/
theorem isStronglySeparating_minkowskiWeakMetric_iff_of_isOpen [FiniteDimensional ℝ E]
    {Ω : Set E} (hconv : Convex ℝ Ω) (hopen : IsOpen Ω) (h0 : (0 : E) ∈ Ω) :
    IsWeakEMetric.IsStronglySeparating (minkowskiWeakMetric Ω) ↔ Bornology.IsBounded Ω := by
  rw [isStronglySeparating_minkowskiWeakMetric_iff_no_ray hconv h0]
  refine ⟨fun hno ↦ ?_, no_ray_of_isBounded⟩
  by_contra hunbdd
  obtain ⟨u, hu_ne, hray_cl⟩ :=
    exists_ray_of_not_isBounded_of_isClosed hconv.closure isClosed_closure (subset_closure h0)
      (fun hb ↦ hunbdd (hb.subset subset_closure))
  refine hno ⟨u, hu_ne, fun t ht ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · simpa using h0
  · exact smul_mem_of_two_mul_smul_mem_closure hconv (hopen.interior_eq.symm ▸ h0)
      (hray_cl (2 * t) (by linarith))

end NormedSpace

end Metric
