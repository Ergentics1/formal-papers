/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.RetardedWellPosedness
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Linear History Spaces, Delay Solution Predicates, and Grönwall Bounds

This module builds on `ODE.historySlice` from `PaperLib.Analysis.ODE.RetardedWellPosedness`
for the continuous history-segment map $x_t \in C([-r, 0], E)$, defines the solution
predicates for nonhomogeneous and homogeneous linear delay differential equations
$$x'(t) = L(t) x_t + z(t), \qquad t \ge s,$$
with finite delay $r \ge 0$ and continuous operator family
$L : [s, \infty) \to \mathcal{L}(C([-r, 0], E), E)$ over a real Banach space $E$, and proves the
integral Grönwall estimate, uniqueness of initial-value solutions, and continuous dependence on
the initial history $\phi$ and forcing $z$ (Hale, *Theory of Functional Differential Equations*,
Chapters 2 and 6).

## Main declarations

* History slices (building on `ODE.historySlice`): `ODE.historySliceBCF`, linearity, norm, and
  continuity lemmas (`ODE.historySlice_continuousOn`, `ODE.historySlice_continuous`).
* Solution predicates: `ODE.IsNonhomDelaySolOn`, `ODE.IsHomDelaySolOn`,
  `ODE.isNonhomDelaySolOn_iff_differentiableOn`, and linear closure properties.
* Grönwall bound, uniqueness, and continuous dependence:
  `ODE.integral_eq_sub_of_isNonhomDelaySolOn`, `ODE.norm_historySlice_le_of_integral_bound`,
  `ODE.norm_historySlice_le_of_isNonhomDelaySolOn`, `ODE.eqOn_of_isNonhomDelaySolOn`,
  `ODE.norm_sub_historySlice_le_of_isNonhomDelaySolOn`.
-/

open BoundedContinuousFunction Filter MeasureTheory Set Topology

public noncomputable section

universe u

namespace ODE

/-! ### 1. History Slice Maps on $C([-r, 0], E)$ -/

section HistorySlice

variable {E : Type u} [NormedAddCommGroup E]

lemma historySlice_apply {r t : ℝ} {x : ℝ → E}
    (hx : ContinuousOn x (Set.Icc (t - r) t)) (θ : Set.Icc (-r) (0 : ℝ)) :
    historySlice r x t θ = x (t + θ) :=
  historySlice_apply_of_continuousOn hx θ

lemma historySlice_apply_of_continuousOn_Ici {r a t : ℝ} {x : ℝ → E}
    (hx : ContinuousOn x (Set.Ici a)) (hat : a ≤ t - r) (θ : Set.Icc (-r) (0 : ℝ)) :
    historySlice r x t θ = x (t + θ) :=
  historySlice_apply (hx.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hat))) θ

@[simp]
lemma historySlice_zero (r t : ℝ) : historySlice r (0 : ℝ → E) t = 0 := by
  ext θ
  rw [historySlice_apply continuous_zero.continuousOn]
  rfl

lemma historySlice_congr {r t : ℝ} {x y : ℝ → E}
    (hxy : ∀ τ ∈ Set.Icc (t - r) t, x τ = y τ) :
    historySlice r x t = historySlice r y t := by
  have hiff : ContinuousOn x (Set.Icc (t - r) t) ↔ ContinuousOn y (Set.Icc (t - r) t) :=
    ⟨fun hx ↦ hx.congr fun τ hτ ↦ (hxy τ hτ).symm, fun hy ↦ hy.congr hxy⟩
  by_cases hx : ContinuousOn x (Set.Icc (t - r) t)
  · ext θ
    rw [historySlice_apply hx, historySlice_apply (hiff.mp hx)]
    exact hxy (t + θ) ⟨by linarith [θ.2.1], by linarith [θ.2.2]⟩
  · have hy : ¬ ContinuousOn y (Set.Icc (t - r) t) := mt hiff.mpr hx
    simp [historySlice_def, hx, hy]

lemma historySlice_add {r t : ℝ} {x y : ℝ → E}
    (hx : ContinuousOn x (Set.Icc (t - r) t)) (hy : ContinuousOn y (Set.Icc (t - r) t)) :
    historySlice r (x + y) t = historySlice r x t + historySlice r y t := by
  ext θ
  rw [historySlice_apply (hx.add hy), ContinuousMap.add_apply, historySlice_apply hx,
    historySlice_apply hy]
  rfl

lemma historySlice_sub {r t : ℝ} {x y : ℝ → E}
    (hx : ContinuousOn x (Set.Icc (t - r) t)) (hy : ContinuousOn y (Set.Icc (t - r) t)) :
    historySlice r (x - y) t = historySlice r x t - historySlice r y t := by
  ext θ
  rw [historySlice_apply (hx.sub hy), ContinuousMap.sub_apply, historySlice_apply hx,
    historySlice_apply hy]
  rfl

lemma historySlice_neg {r t : ℝ} {x : ℝ → E} (hx : ContinuousOn x (Set.Icc (t - r) t)) :
    historySlice r (-x) t = -historySlice r x t := by
  ext θ
  rw [historySlice_apply hx.neg, ContinuousMap.neg_apply, historySlice_apply hx]
  rfl

lemma historySlice_smul [NormedSpace ℝ E] {r t : ℝ} (c : ℝ) {x : ℝ → E}
    (hx : ContinuousOn x (Set.Icc (t - r) t)) :
    historySlice r (c • x) t = c • historySlice r x t := by
  ext θ
  rw [historySlice_apply (hx.const_smul c), ContinuousMap.smul_apply, historySlice_apply hx]
  rfl

lemma norm_historySlice_le {r t M : ℝ} {x : ℝ → E} (hM : 0 ≤ M)
    (hx : ContinuousOn x (Set.Icc (t - r) t)) (hbdd : ∀ τ ∈ Set.Icc (t - r) t, ‖x τ‖ ≤ M) :
    ‖historySlice r x t‖ ≤ M := by
  rw [ContinuousMap.norm_le _ hM]
  intro θ
  rw [historySlice_apply hx]
  exact hbdd (t + θ) ⟨by linarith [θ.2.1], by linarith [θ.2.2]⟩

lemma norm_eval_le_norm_historySlice {r t : ℝ} (hr : 0 ≤ r) {x : ℝ → E}
    (hx : ContinuousOn x (Set.Icc (t - r) t)) :
    ‖x t‖ ≤ ‖historySlice r x t‖ := by
  let θ0 : Set.Icc (-r) (0 : ℝ) := ⟨0, neg_nonpos.mpr hr, le_rfl⟩
  have heq : x t = historySlice r x t θ0 := by
    rw [historySlice_apply hx]
    simp [θ0]
  rw [heq]
  exact ContinuousMap.norm_coe_le_norm _ θ0

lemma norm_mem_Icc_le_norm_historySlice {r t τ : ℝ} {x : ℝ → E}
    (hx : ContinuousOn x (Set.Icc (t - r) t)) (hτ : τ ∈ Set.Icc (t - r) t) :
    ‖x τ‖ ≤ ‖historySlice r x t‖ := by
  let θ : Set.Icc (-r) (0 : ℝ) := ⟨τ - t, by linarith [hτ.1], by linarith [hτ.2]⟩
  have heq : x τ = historySlice r x t θ := by
    rw [historySlice_apply hx]
    simp [θ]
  rw [heq]
  exact ContinuousMap.norm_coe_le_norm _ θ

private lemma historySlice_dist_le_of_Icc {r t₁ t₂ a b δ ε : ℝ} {x : ℝ → E}
    (hx : ContinuousOn x (Set.Icc (a - r) b))
    (ha₁ : a ≤ t₁) (hb₁ : t₁ ≤ b) (ha₂ : a ≤ t₂) (hb₂ : t₂ ≤ b)
    (hunif : ∀ u v : ℝ, u ∈ Set.Icc (a - r) b → v ∈ Set.Icc (a - r) b →
      dist u v < δ → dist (x u) (x v) ≤ ε)
    (hε : 0 ≤ ε) (hdist : dist t₁ t₂ < δ) :
    dist (historySlice r x t₁) (historySlice r x t₂) ≤ ε := by
  rw [ContinuousMap.dist_le hε]
  intro θ
  have hx₁ : ContinuousOn x (Set.Icc (t₁ - r) t₁) :=
    hx.mono (Set.Icc_subset_Icc (by linarith) hb₁)
  have hx₂ : ContinuousOn x (Set.Icc (t₂ - r) t₂) :=
    hx.mono (Set.Icc_subset_Icc (by linarith) hb₂)
  rw [historySlice_apply hx₁, historySlice_apply hx₂]
  refine hunif (t₁ + θ) (t₂ + θ) ⟨by linarith [θ.2.1], by linarith [θ.2.2]⟩
    ⟨by linarith [θ.2.1], by linarith [θ.2.2]⟩ ?_
  simpa [Real.dist_eq] using hdist

/-- Continuity of the history trajectory $t \mapsto x_t \in C([-r, 0], E)$ on $[s, \infty)$ for any
function $x$ continuous on $[a, \infty)$ with $a \le s - r$. -/
theorem historySlice_continuousOn {r a s : ℝ} {x : ℝ → E}
    (hx : ContinuousOn x (Set.Ici a)) (has : a ≤ s - r) :
    ContinuousOn (fun t ↦ historySlice r x t) (Set.Ici s) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let b := t + 1
  have hcomp : IsCompact (Set.Icc (s - r) b) := isCompact_Icc
  have hxIcc : ContinuousOn x (Set.Icc (s - r) b) :=
    hx.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr has))
  have hunif := Metric.uniformContinuousOn_iff.mp (hcomp.uniformContinuousOn_of_continuous hxIcc)
    (ε / 2) (half_pos hε)
  rcases hunif with ⟨δ, hδ_pos, hδ⟩
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun u hu hdu ↦ ?_⟩
  have hu_le : u ≤ b := by
    have hlt : dist u t < 1 := lt_of_lt_of_le hdu (min_le_right _ _)
    rw [Real.dist_eq, abs_lt] at hlt
    linarith
  have hdu_lt : dist u t < δ := lt_of_lt_of_le hdu (min_le_left _ _)
  have hdist : dist (historySlice r x u) (historySlice r x t) ≤ ε / 2 :=
    historySlice_dist_le_of_Icc hxIcc hu hu_le ht (by dsimp [b]; linarith)
      (fun u' v' hu' hv' huv ↦ le_of_lt (hδ u' hu' v' hv' huv))
      (half_pos hε).le hdu_lt
  linarith

/-- Continuity of $t \mapsto x_t$ on $\mathbb{R}$ when $x : \mathbb{R} \to E$ is globally
continuous. -/
theorem historySlice_continuous (r : ℝ) {x : ℝ → E} (hx : Continuous x) :
    Continuous (fun t ↦ historySlice r x t) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hc : ContinuousOn (fun τ ↦ historySlice r x τ) (Set.Ici (t - 1)) :=
    historySlice_continuousOn (a := t - 1 - r) hx.continuousOn le_rfl
  exact hc.continuousAt (Ici_mem_nhds (by linarith))

variable [NormedSpace ℝ E]

/-- Bounded linear slice extraction $([a, \infty) \to_b E) \to_L C([-r, 0], E)$ for
$a \le t - r$. -/
def historySliceBCF (r : ℝ) (a t : ℝ) (hat : a ≤ t - r) :
    (Set.Ici a →ᵇ E) →L[ℝ] C(Set.Icc (-r) (0 : ℝ), E) :=
  LinearMap.mkContinuous
    { toFun := fun (x : Set.Ici a →ᵇ E) ↦
        { toFun := fun θ : Set.Icc (-r) (0 : ℝ) ↦
            x ⟨t + θ, le_trans hat (by linarith [θ.2.1])⟩
          continuous_toFun :=
            x.continuous.comp (Continuous.subtype_mk (continuous_const.add
              continuous_subtype_val) _) }
      map_add' := fun x y ↦ by ext θ; rfl
      map_smul' := fun c x ↦ by ext θ; rfl }
    1
    (fun x ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg x)]
      intro θ
      exact x.norm_coe_le_norm _)

@[simp]
lemma historySliceBCF_apply (r a t : ℝ) (hat : a ≤ t - r)
    (x : Set.Ici a →ᵇ E) (θ : Set.Icc (-r) (0 : ℝ)) :
    historySliceBCF r a t hat x θ = x ⟨t + θ, le_trans hat (by linarith [θ.2.1])⟩ := by
  unfold historySliceBCF
  rw [LinearMap.mkContinuous_apply]
  rfl

lemma norm_historySliceBCF_le_one (r a t : ℝ) (hat : a ≤ t - r) :
    ‖historySliceBCF (E := E) r a t hat‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end HistorySlice

/-! ### 2. Nonhomogeneous and Homogeneous Solution Predicates -/

section SolutionPredicates

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `IsNonhomDelaySolOn r L z s x` holds if `x` is continuous on `[s - r, ∞)` and satisfies
$x'(t) = L(t) x_t + z(t)$ within `[s, ∞)` (right-hand derivative at `s` and two-sided derivative
for `t > s`). -/
@[expose] def IsNonhomDelaySolOn (r : ℝ)
    (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E) (z : ℝ → E) (s : ℝ) (x : ℝ → E) : Prop :=
  ContinuousOn x (Set.Ici (s - r)) ∧
    ∀ t ≥ s, HasDerivWithinAt x (L t (historySlice r x t) + z t) (Set.Ici s) t

lemma isNonhomDelaySolOn_def (r : ℝ)
    (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E) (z : ℝ → E) (s : ℝ) (x : ℝ → E) :
    IsNonhomDelaySolOn r L z s x =
      (ContinuousOn x (Set.Ici (s - r)) ∧
        ∀ t ≥ s, HasDerivWithinAt x (L t (historySlice r x t) + z t) (Set.Ici s) t) :=
  rfl

@[simp, grind =]
lemma isNonhomDelaySolOn_iff {r : ℝ}
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {z : ℝ → E} {s : ℝ} {x : ℝ → E} :
    IsNonhomDelaySolOn r L z s x ↔
      ContinuousOn x (Set.Ici (s - r)) ∧
        ∀ t ≥ s, HasDerivWithinAt x (L t (historySlice r x t) + z t) (Set.Ici s) t :=
  Iff.rfl

/-- `IsHomDelaySolOn r L s x` states that `x` solves $x'(t) = L(t) x_t$ on `[s, ∞)`. -/
@[expose] def IsHomDelaySolOn (r : ℝ)
    (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E) (s : ℝ) (x : ℝ → E) : Prop :=
  IsNonhomDelaySolOn r L 0 s x

lemma isHomDelaySolOn_def (r : ℝ)
    (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E) (s : ℝ) (x : ℝ → E) :
    IsHomDelaySolOn r L s x = IsNonhomDelaySolOn r L 0 s x :=
  rfl

@[simp, grind =]
lemma isHomDelaySolOn_iff {r : ℝ}
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {s : ℝ} {x : ℝ → E} :
    IsHomDelaySolOn r L s x ↔ IsNonhomDelaySolOn r L 0 s x :=
  Iff.rfl

/-- Equivalence between `IsNonhomDelaySolOn` and differentiability within `[s, ∞)` together with the
pointwise `derivWithin` equation. -/
theorem isNonhomDelaySolOn_iff_differentiableOn {r : ℝ}
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {z : ℝ → E} {s : ℝ} {x : ℝ → E} :
    IsNonhomDelaySolOn r L z s x ↔
      ContinuousOn x (Set.Ici (s - r)) ∧ DifferentiableOn ℝ x (Set.Ici s) ∧
        ∀ t ≥ s, derivWithin x (Set.Ici s) t = L t (historySlice r x t) + z t := by
  constructor
  · rintro ⟨hc, hd⟩
    refine ⟨hc, fun t ht ↦ (hd t ht).differentiableWithinAt, fun t ht ↦ ?_⟩
    exact (hd t ht).derivWithin (uniqueDiffOn_Ici s t ht)
  · rintro ⟨hc, hdiff, heq⟩
    refine ⟨hc, fun t ht ↦ ?_⟩
    rw [← heq t ht]
    exact (hdiff t ht).hasDerivWithinAt

lemma IsNonhomDelaySolOn.hasDerivAt {r : ℝ}
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {z : ℝ → E} {s : ℝ} {x : ℝ → E}
    (hx : IsNonhomDelaySolOn r L z s x) {t : ℝ} (ht : s < t) :
    HasDerivAt x (L t (historySlice r x t) + z t) t :=
  (hx.2 t ht.le).hasDerivAt (Ici_mem_nhds ht)

lemma IsHomDelaySolOn.hasDerivWithinAt {r : ℝ}
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {s : ℝ} {x : ℝ → E}
    (hx : IsHomDelaySolOn r L s x) {t : ℝ} (ht : s ≤ t) :
    HasDerivWithinAt x (L t (historySlice r x t)) (Set.Ici s) t := by
  simpa using hx.2 t ht

lemma IsHomDelaySolOn.hasDerivAt {r : ℝ}
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {s : ℝ} {x : ℝ → E}
    (hx : IsHomDelaySolOn r L s x) {t : ℝ} (ht : s < t) :
    HasDerivAt x (L t (historySlice r x t)) t :=
  (hx.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

lemma IsNonhomDelaySolOn.mono {r : ℝ}
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {z : ℝ → E} {s s' : ℝ} {x : ℝ → E}
    (hx : IsNonhomDelaySolOn r L z s x) (hss' : s ≤ s') :
    IsNonhomDelaySolOn r L z s' x :=
  ⟨hx.1.mono (Set.Ici_subset_Ici.mpr (by linarith)),
    fun t ht ↦ (hx.2 t (le_trans hss' ht)).mono (Set.Ici_subset_Ici.mpr hss')⟩

lemma IsHomDelaySolOn.mono {r : ℝ}
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {s s' : ℝ} {x : ℝ → E}
    (hx : IsHomDelaySolOn r L s x) (hss' : s ≤ s') :
    IsHomDelaySolOn r L s' x :=
  IsNonhomDelaySolOn.mono hx hss'

lemma isHomDelaySolOn_zero (r : ℝ)
    (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E) (s : ℝ) :
    IsHomDelaySolOn r L s 0 := by
  refine ⟨continuous_zero.continuousOn, fun t _ ↦ ?_⟩
  change HasDerivWithinAt (fun _ : ℝ ↦ (0 : E)) (L t (historySlice r 0 t) + 0) (Set.Ici s) t
  simp only [historySlice_zero, map_zero, add_zero]
  exact hasDerivWithinAt_const t (Set.Ici s) (0 : E)

lemma IsNonhomDelaySolOn.add {r : ℝ}
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {z₁ z₂ : ℝ → E} {s : ℝ} {x₁ x₂ : ℝ → E}
    (h₁ : IsNonhomDelaySolOn r L z₁ s x₁) (h₂ : IsNonhomDelaySolOn r L z₂ s x₂) :
    IsNonhomDelaySolOn r L (z₁ + z₂) s (x₁ + x₂) := by
  refine ⟨h₁.1.add h₂.1, fun t ht ↦ ?_⟩
  have h1c : ContinuousOn x₁ (Set.Icc (t - r) t) :=
    h₁.1.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith)))
  have h2c : ContinuousOn x₂ (Set.Icc (t - r) t) :=
    h₂.1.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith)))
  have hd := (h₁.2 t ht).add (h₂.2 t ht)
  rw [historySlice_add h1c h2c, map_add]
  have heq : L t (historySlice r x₁ t) + z₁ t + (L t (historySlice r x₂ t) + z₂ t) =
      L t (historySlice r x₁ t) + L t (historySlice r x₂ t) + (z₁ + z₂) t := by
    change _ = _ + (z₁ t + z₂ t)
    abel
  rwa [← heq]

lemma IsNonhomDelaySolOn.sub {r : ℝ}
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {z₁ z₂ : ℝ → E} {s : ℝ} {x₁ x₂ : ℝ → E}
    (h₁ : IsNonhomDelaySolOn r L z₁ s x₁) (h₂ : IsNonhomDelaySolOn r L z₂ s x₂) :
    IsNonhomDelaySolOn r L (z₁ - z₂) s (x₁ - x₂) := by
  refine ⟨h₁.1.sub h₂.1, fun t ht ↦ ?_⟩
  have h1c : ContinuousOn x₁ (Set.Icc (t - r) t) :=
    h₁.1.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith)))
  have h2c : ContinuousOn x₂ (Set.Icc (t - r) t) :=
    h₂.1.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith)))
  have hd := (h₁.2 t ht).sub (h₂.2 t ht)
  rw [historySlice_sub h1c h2c, map_sub]
  have heq : L t (historySlice r x₁ t) + z₁ t - (L t (historySlice r x₂ t) + z₂ t) =
      L t (historySlice r x₁ t) - L t (historySlice r x₂ t) + (z₁ - z₂) t := by
    change _ = _ + (z₁ t - z₂ t)
    abel
  rwa [← heq]

lemma IsNonhomDelaySolOn.smul {r : ℝ}
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {z : ℝ → E} {s : ℝ} (c : ℝ) {x : ℝ → E}
    (hx : IsNonhomDelaySolOn r L z s x) :
    IsNonhomDelaySolOn r L (c • z) s (c • x) := by
  refine ⟨hx.1.const_smul c, fun t ht ↦ ?_⟩
  have hxc : ContinuousOn x (Set.Icc (t - r) t) :=
    hx.1.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith)))
  have hd := (hx.2 t ht).const_smul c
  rw [historySlice_smul c hxc, map_smul]
  simpa [smul_add] using hd

lemma IsHomDelaySolOn.add {r : ℝ}
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {s : ℝ} {x₁ x₂ : ℝ → E}
    (h₁ : IsHomDelaySolOn r L s x₁) (h₂ : IsHomDelaySolOn r L s x₂) :
    IsHomDelaySolOn r L s (x₁ + x₂) := by
  simpa using IsNonhomDelaySolOn.add h₁ h₂

lemma IsHomDelaySolOn.sub {r : ℝ}
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {s : ℝ} {x₁ x₂ : ℝ → E}
    (h₁ : IsHomDelaySolOn r L s x₁) (h₂ : IsHomDelaySolOn r L s x₂) :
    IsHomDelaySolOn r L s (x₁ - x₂) := by
  simpa using IsNonhomDelaySolOn.sub h₁ h₂

lemma IsHomDelaySolOn.smul {r : ℝ}
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {s : ℝ} (c : ℝ) {x : ℝ → E}
    (hx : IsHomDelaySolOn r L s x) :
    IsHomDelaySolOn r L s (c • x) := by
  simpa using IsNonhomDelaySolOn.smul c hx

lemma IsNonhomDelaySolOn.congr_eqOn {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {z₁ z₂ : ℝ → E} {s : ℝ} {x₁ x₂ : ℝ → E}
    (hx : IsNonhomDelaySolOn r L z₁ s x₁)
    (heq : EqOn x₁ x₂ (Set.Ici (s - r))) (hz : EqOn z₁ z₂ (Set.Ici s)) :
    IsNonhomDelaySolOn r L z₂ s x₂ := by
  refine ⟨hx.1.congr fun τ hτ ↦ (heq hτ).symm, fun t ht ↦ ?_⟩
  have hsub : Set.Ici s ⊆ Set.Ici (s - r) := Set.Ici_subset_Ici.mpr (by linarith)
  have hev : x₂ =ᶠ[𝓝[Set.Ici s] t] x₁ :=
    eventually_nhdsWithin_of_forall fun τ hτ ↦ (heq (hsub hτ)).symm
  have hd : HasDerivWithinAt x₂ (L t (historySlice r x₁ t) + z₁ t) (Set.Ici s) t :=
    (hx.2 t ht).congr_of_eventuallyEq hev (heq (hsub ht)).symm
  have hsl : historySlice r x₁ t = historySlice r x₂ t :=
    historySlice_congr fun τ hτ ↦ heq (Set.mem_Ici.mpr (by linarith [hτ.1, ht]))
  rwa [hsl, hz ht] at hd

end SolutionPredicates

/-! ### 3. Grönwall Bound, Uniqueness, and Continuous Dependence -/

section GronwallAndUniqueness

variable {E : Type u} [NormedAddCommGroup E]

/-- Continuity of $t \mapsto x_t$ on $[s, b]$ for $x$ continuous on $[s - r, b]$. -/
lemma continuousOn_historySlice_Icc {r s b : ℝ} (hr : 0 ≤ r) (hsb : s ≤ b) {x : ℝ → E}
    (hx : ContinuousOn x (Set.Icc (s - r) b)) :
    ContinuousOn (fun τ ↦ historySlice r x τ) (Set.Icc s b) := by
  have hsr : s - r ≤ b := by linarith
  let xExt : ℝ → E := fun τ ↦ x (Set.projIcc (s - r) b hsr τ)
  have hxExt : Continuous xExt :=
    hx.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun τ ↦ (Set.projIcc (s - r) b hsr τ).2
  have hc : Continuous (fun τ ↦ historySlice r xExt τ) := historySlice_continuous r hxExt
  refine hc.continuousOn.congr fun τ hτ ↦ ?_
  refine historySlice_congr fun u hu ↦ ?_
  have hum : u ∈ Set.Icc (s - r) b := ⟨by linarith [hu.1, hτ.1], by linarith [hu.2, hτ.2]⟩
  simp [xExt, Set.projIcc_of_mem hsr hum]

/-- Continuity of the forcing trajectory $\tau \mapsto L(\tau) x_\tau + z(\tau)$ on $[s, b]$. -/
lemma continuousOn_delayForcing_Icc [NormedSpace ℝ E] {r s b : ℝ} (hr : 0 ≤ r) (hsb : s ≤ b)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {z : ℝ → E} {x : ℝ → E}
    (hL : ContinuousOn L (Set.Icc s b)) (hz : ContinuousOn z (Set.Icc s b))
    (hx : ContinuousOn x (Set.Icc (s - r) b)) :
    ContinuousOn (fun τ ↦ L τ (historySlice r x τ) + z τ) (Set.Icc s b) :=
  (hL.clm_apply (continuousOn_historySlice_Icc hr hsb hx)).add hz

variable [NormedSpace ℝ E]

/-- Integral identity for any solution of $x'(t) = L(t) x_t + z(t)$ on $[s, \infty)$. -/
theorem integral_eq_sub_of_isNonhomDelaySolOn [CompleteSpace E] {r s t : ℝ} (hr : 0 ≤ r)
    (hst : s ≤ t) {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {z : ℝ → E} {x : ℝ → E}
    (hL : ContinuousOn L (Set.Ici s)) (hz : ContinuousOn z (Set.Ici s))
    (hx : IsNonhomDelaySolOn r L z s x) :
    ∫ τ in s..t, (L τ (historySlice r x τ) + z τ) = x t - x s := by
  have hxIcc : ContinuousOn x (Set.Icc (s - r) t) := hx.1.mono Set.Icc_subset_Ici_self
  have hcont_x : ContinuousOn x (Set.Icc s t) :=
    hx.1.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith)))
  have hf_cont : ContinuousOn (fun τ ↦ L τ (historySlice r x τ) + z τ) (Set.Icc s t) :=
    continuousOn_delayForcing_Icc hr hst (hL.mono Set.Icc_subset_Ici_self)
      (hz.mono Set.Icc_subset_Ici_self) hxIcc
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hcont_x
    (fun τ hτ ↦ hx.hasDerivAt hτ.1) (Set.uIcc_of_le hst ▸ hf_cont).intervalIntegrable

/-- Integral-equation Grönwall bound on $C([-r, 0], E)$ over $[s, b]$. -/
theorem norm_historySlice_le_of_integral_bound {r s b M : ℝ} (hr : 0 ≤ r) (hsb : s ≤ b)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {z : ℝ → E} {x : ℝ → E}
    (hM : 0 ≤ M) (hLM : ∀ τ ∈ Set.Icc s b, ‖L τ‖ ≤ M)
    (hx : ContinuousOn x (Set.Icc (s - r) b))
    (hz : ContinuousOn z (Set.Icc s b))
    (hint : ContinuousOn (fun τ ↦ L τ (historySlice r x τ) + z τ) (Set.Icc s b))
    (heq : ∀ t ∈ Set.Icc s b, x t = x s + ∫ τ in s..t, (L τ (historySlice r x τ) + z τ)) :
    ∀ t ∈ Set.Icc s b,
      ‖historySlice r x t‖ ≤
        (‖historySlice r x s‖ + ∫ τ in s..b, ‖z τ‖) * Real.exp (M * (t - s)) := by
  let g : ℝ → ℝ := fun ξ ↦ ‖x ξ‖
  have hg : ContinuousOn g (Set.Icc (s - r) b) := hx.norm
  let W : ℝ → ℝ := fun t ↦ sSup (g '' Set.Icc (s - r) t)
  have hne : ∀ t ∈ Set.Icc s b, (g '' Set.Icc (s - r) t).Nonempty := fun t ht ↦
    ⟨g (s - r), s - r, ⟨le_rfl, by linarith [ht.1]⟩, rfl⟩
  have hbdd : ∀ t ∈ Set.Icc s b, BddAbove (g '' Set.Icc (s - r) t) := fun t ht ↦
    ((isCompact_Icc (a := s - r) (b := t)).image_of_continuousOn
      (hg.mono (Set.Icc_subset_Icc le_rfl ht.2))).bddAbove
  have hg_le_W : ∀ {t ξ : ℝ}, t ∈ Set.Icc s b → ξ ∈ Set.Icc (s - r) t → ‖x ξ‖ ≤ W t :=
    fun {t ξ} ht hξ ↦ le_csSup (hbdd t ht) ⟨ξ, hξ, rfl⟩
  have hW_mono : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc s b → t₂ ∈ Set.Icc s b → t₁ ≤ t₂ → W t₁ ≤ W t₂ :=
    fun {t₁ t₂} ht₁ ht₂ hle ↦ csSup_le (hne t₁ ht₁) fun _ ⟨ξ, hξ, hy⟩ ↦
      hy ▸ hg_le_W ht₂ ⟨hξ.1, le_trans hξ.2 hle⟩
  have hW_cont : ContinuousOn W (Set.Icc s b) := by
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hunif := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a := s - r) (b := b)).uniformContinuousOn_of_continuous hg)
      (ε / 2) (half_pos hε)
    rcases hunif with ⟨δ, hδ_pos, hδ⟩
    refine ⟨δ, hδ_pos, fun u hu hdu ↦ ?_⟩
    have hdiff_le : ∀ {a₁ a₂ : ℝ}, a₁ ∈ Set.Icc s b → a₂ ∈ Set.Icc s b →
        a₁ ≤ a₂ → dist a₂ a₁ < δ → W a₂ ≤ W a₁ + ε / 2 := by
      intro a₁ a₂ ha₁ ha₂ ha hdist
      refine csSup_le (hne a₂ ha₂) ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      rcases le_or_gt ξ a₁ with hξ1 | hξ1
      · linarith [hg_le_W ha₁ ⟨hξ.1, hξ1⟩]
      · have hdξ : dist ξ a₁ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]
          rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hdist
          linarith [hξ.2]
        have hgd := hδ ξ ⟨hξ.1, le_trans hξ.2 ha₂.2⟩ a₁
          ⟨by linarith [ha₁.1], ha₁.2⟩ hdξ
        rw [Real.dist_eq, abs_lt] at hgd
        linarith [hg_le_W ha₁ ⟨by linarith [ha₁.1], le_rfl⟩]
    rw [Real.dist_eq, abs_lt]
    rcases le_total u t with hut | htu
    · have h1 := hW_mono hu ht hut
      have h2 := hdiff_le hu ht hut (by rwa [dist_comm])
      constructor <;> linarith
    · have h1 := hW_mono ht hu htu
      have h2 := hdiff_le ht hu htu hdu
      constructor <;> linarith
  let C := ‖historySlice r x s‖ + ∫ τ in s..b, ‖z τ‖
  have hint_norm : ContinuousOn (fun τ ↦ M * W τ) (Set.Icc s b) :=
    continuousOn_const.mul hW_cont
  have hz_int : IntervalIntegrable (fun τ ↦ ‖z τ‖) volume s b :=
    (Set.uIcc_of_le hsb ▸ hz.norm).intervalIntegrable
  have h_gron : ∀ t ∈ Set.Icc s b, W t ≤ C + M * ∫ τ in s..t, W τ := by
    intro t ht
    refine csSup_le (hne t ht) ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    rcases le_or_gt ξ s with hξs | hξs
    · have hmem : ξ ∈ Set.Icc (s - r) s := ⟨hξ.1, hξs⟩
      have hxs : ‖x ξ‖ ≤ ‖historySlice r x s‖ :=
        norm_mem_Icc_le_norm_historySlice (hx.mono (Set.Icc_subset_Icc le_rfl hsb)) hmem
      have hW_nonneg : 0 ≤ ∫ τ in s..t, W τ := by
        refine intervalIntegral.integral_nonneg ht.1 fun τ hτ ↦ ?_
        exact le_trans (norm_nonneg (x (s - r))) (hg_le_W ⟨hτ.1, le_trans hτ.2 ht.2⟩
          ⟨le_rfl, by linarith [hτ.1]⟩)
      have hz_nonneg : 0 ≤ ∫ τ in s..b, ‖z τ‖ :=
        intervalIntegral.integral_nonneg hsb fun τ _ ↦ norm_nonneg _
      nlinarith
    · have hξIcc : ξ ∈ Set.Icc s b := ⟨hξs.le, le_trans hξ.2 ht.2⟩
      have heqξ := heq ξ hξIcc
      have h_int_sub : ContinuousOn (fun τ ↦ L τ (historySlice r x τ) + z τ) (Set.Icc s ξ) :=
        hint.mono (Set.Icc_subset_Icc le_rfl hξIcc.2)
      have hnorm_sub :
          ‖∫ τ in s..ξ, (L τ (historySlice r x τ) + z τ)‖ ≤
            ∫ τ in s..ξ, ‖L τ (historySlice r x τ) + z τ‖ :=
        intervalIntegral.norm_integral_le_integral_norm hξs.le
      have h_integrand : ∀ τ ∈ Set.Icc s ξ,
          ‖L τ (historySlice r x τ) + z τ‖ ≤ M * W τ + ‖z τ‖ := by
        intro τ hτ
        have hτb : τ ∈ Set.Icc s b := ⟨hτ.1, le_trans hτ.2 hξIcc.2⟩
        have hsl_le : ‖historySlice r x τ‖ ≤ W τ := by
          refine norm_historySlice_le ?_
            (hx.mono (Set.Icc_subset_Icc (by linarith [hτ.1]) hτb.2))
            fun u hu ↦ hg_le_W hτb ⟨by linarith [hu.1, hτ.1], hu.2⟩
          exact le_trans (norm_nonneg (x (s - r))) (hg_le_W hτb ⟨le_rfl, by linarith [hτ.1]⟩)
        calc ‖L τ (historySlice r x τ) + z τ‖
            ≤ ‖L τ (historySlice r x τ)‖ + ‖z τ‖ := norm_add_le _ _
          _ ≤ ‖L τ‖ * ‖historySlice r x τ‖ + ‖z τ‖ :=
              add_le_add ((L τ).le_opNorm _) le_rfl
          _ ≤ M * W τ + ‖z τ‖ :=
              add_le_add (mul_le_mul (hLM τ hτb) hsl_le (norm_nonneg _) hM) le_rfl
      have hW_int_ξ : IntervalIntegrable (fun τ ↦ M * W τ) volume s ξ :=
        (Set.uIcc_of_le hξs.le ▸
          hint_norm.mono (Set.Icc_subset_Icc le_rfl hξIcc.2)).intervalIntegrable
      have hz_int_ξ : IntervalIntegrable (fun τ ↦ ‖z τ‖) volume s ξ :=
        hz_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨hξs.le, hξIcc.2⟩)))
      have hint_mono : ∫ τ in s..ξ, ‖L τ (historySlice r x τ) + z τ‖ ≤
          ∫ τ in s..ξ, (M * W τ + ‖z τ‖) :=
        intervalIntegral.integral_mono_on hξs.le
          (Set.uIcc_of_le hξs.le ▸ h_int_sub.norm).intervalIntegrable
          (hW_int_ξ.add hz_int_ξ) h_integrand
      have hint_add : ∫ τ in s..ξ, (M * W τ + ‖z τ‖) =
          M * (∫ τ in s..ξ, W τ) + ∫ τ in s..ξ, ‖z τ‖ := by
        rw [intervalIntegral.integral_add hW_int_ξ hz_int_ξ,
          intervalIntegral.integral_const_mul]
      have hW_int_t : IntervalIntegrable W volume s t :=
        (Set.uIcc_of_le ht.1 ▸ hW_cont.mono (Set.Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
      have hW_nonneg_on : ∀ τ ∈ Set.Icc s t, 0 ≤ W τ := fun τ hτ ↦
        le_trans (norm_nonneg (x (s - r))) (hg_le_W ⟨hτ.1, le_trans hτ.2 ht.2⟩
          ⟨le_rfl, by linarith [hτ.1]⟩)
      have h_sub_W : ∫ τ in s..ξ, W τ ≤ ∫ τ in s..t, W τ := by
        have hW_ξt : IntervalIntegrable W volume ξ t :=
          hW_int_t.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨hξs.le, hξ.2⟩))
            Set.right_mem_uIcc)
        have hW_sξ : IntervalIntegrable W volume s ξ :=
          hW_int_t.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
            (Set.mem_uIcc.mpr (Or.inl ⟨hξs.le, hξ.2⟩)))
        rw [← intervalIntegral.integral_add_adjacent_intervals hW_sξ hW_ξt]
        have hnon : 0 ≤ ∫ τ in ξ..t, W τ :=
          intervalIntegral.integral_nonneg hξ.2 fun τ hτ ↦
            hW_nonneg_on τ ⟨le_trans hξs.le hτ.1, hτ.2⟩
        linarith
      have h_sub_z : ∫ τ in s..ξ, ‖z τ‖ ≤ ∫ τ in s..b, ‖z τ‖ := by
        have hz_ξb : IntervalIntegrable (fun τ ↦ ‖z τ‖) volume ξ b :=
          hz_int.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl hξIcc))
            Set.right_mem_uIcc)
        rw [← intervalIntegral.integral_add_adjacent_intervals hz_int_ξ hz_ξb]
        have hnon : 0 ≤ ∫ τ in ξ..b, ‖z τ‖ :=
          intervalIntegral.integral_nonneg hξIcc.2 fun _ _ ↦ norm_nonneg _
        linarith
      have hxs_le : ‖x s‖ ≤ ‖historySlice r x s‖ :=
        norm_eval_le_norm_historySlice hr (hx.mono (Set.Icc_subset_Icc le_rfl hsb))
      calc g ξ = ‖x ξ‖ := rfl
        _ = ‖x s + ∫ τ in s..ξ, (L τ (historySlice r x τ) + z τ)‖ := by rw [heqξ]
        _ ≤ ‖x s‖ + ‖∫ τ in s..ξ, (L τ (historySlice r x τ) + z τ)‖ := norm_add_le _ _
        _ ≤ ‖historySlice r x s‖ + (M * ∫ τ in s..ξ, W τ) + ∫ τ in s..ξ, ‖z τ‖ := by
            linarith [hxs_le, hnorm_sub, hint_mono, hint_add]
        _ ≤ C + M * ∫ τ in s..t, W τ := by
            nlinarith [h_sub_W, h_sub_z]
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hW_cont hM h_gron
  intro t ht
  refine le_trans (norm_historySlice_le ?_
    (hx.mono (Set.Icc_subset_Icc (by linarith [ht.1]) ht.2))
    fun ξ hξ ↦ hg_le_W ht ⟨by linarith [hξ.1, ht.1], hξ.2⟩) (hgron t ht)
  exact le_trans (norm_nonneg (x (s - r))) (hg_le_W ht ⟨le_rfl, by linarith [ht.1]⟩)

/-- **Grönwall bound for linear delay differential equations**: on any compact $[s, b]$, the
history norm $\|x_t\|$ of a solution to $x'(t) = L(t) x_t + z(t)$ satisfies
$$\|x_t\| \le \bigl(\|x_s\| + \int_s^b \|z(\tau)\|\,d\tau\bigr) e^{M (t - s)},$$
where $M \ge 0$ bounds $\|L(\tau)\|$ on $[s, b]$. -/
theorem norm_historySlice_le_of_isNonhomDelaySolOn [CompleteSpace E] {r s b M : ℝ} (hr : 0 ≤ r)
    (hsb : s ≤ b) {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {z : ℝ → E} {x : ℝ → E}
    (hL : ContinuousOn L (Set.Ici s)) (hz : ContinuousOn z (Set.Ici s))
    (hx : IsNonhomDelaySolOn r L z s x) (hM : 0 ≤ M) (hLM : ∀ τ ∈ Set.Icc s b, ‖L τ‖ ≤ M) :
    ∀ t ∈ Set.Icc s b,
      ‖historySlice r x t‖ ≤ (‖historySlice r x s‖ + ∫ τ in s..b, ‖z τ‖) * Real.exp (M * (t - s)) :=
  norm_historySlice_le_of_integral_bound hr hsb hM hLM
    (hx.1.mono Set.Icc_subset_Ici_self) (hz.mono Set.Icc_subset_Ici_self)
    (continuousOn_delayForcing_Icc hr hsb (hL.mono Set.Icc_subset_Ici_self)
      (hz.mono Set.Icc_subset_Ici_self) (hx.1.mono Set.Icc_subset_Ici_self))
    fun t ht ↦ by
      have hi := integral_eq_sub_of_isNonhomDelaySolOn hr ht.1 hL hz hx
      exact eq_add_of_sub_eq' hi.symm

/-- **Uniqueness of solutions** to $x'(t) = L(t) x_t + z(t)$ with initial history $x_s$ on
$[s, \infty)$. -/
theorem eqOn_of_isNonhomDelaySolOn [CompleteSpace E] {r s : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {z : ℝ → E} {x₁ x₂ : ℝ → E}
    (hL : ContinuousOn L (Set.Ici s))
    (hx₁ : IsNonhomDelaySolOn r L z s x₁) (hx₂ : IsNonhomDelaySolOn r L z s x₂)
    (hinit : historySlice r x₁ s = historySlice r x₂ s) :
    EqOn x₁ x₂ (Set.Ici (s - r)) := by
  intro t ht
  rcases le_or_gt t s with hts | hst
  · have h1c : ContinuousOn x₁ (Set.Icc (s - r) s) := hx₁.1.mono Set.Icc_subset_Ici_self
    have h2c : ContinuousOn x₂ (Set.Icc (s - r) s) := hx₂.1.mono Set.Icc_subset_Ici_self
    let θ : Set.Icc (-r) (0 : ℝ) := ⟨t - s, by linarith [Set.mem_Ici.mp ht], by linarith⟩
    have h1 := historySlice_apply h1c θ
    have h2 := historySlice_apply h2c θ
    rw [hinit] at h1
    have h1' : historySlice r x₂ s θ = x₁ t := by simpa [θ] using h1
    have h2' : historySlice r x₂ s θ = x₂ t := by simpa [θ] using h2
    exact h1'.symm.trans h2'
  · have hsub : IsNonhomDelaySolOn r L 0 s (x₁ - x₂) := by
      simpa using hx₁.sub hx₂
    have hLc : ContinuousOn (fun τ ↦ ‖L τ‖) (Set.Icc s t) :=
      (hL.mono Set.Icc_subset_Ici_self).norm
    have hcomp : IsCompact ((fun τ ↦ ‖L τ‖) '' Set.Icc s t) :=
      isCompact_Icc.image_of_continuousOn hLc
    obtain ⟨M_val, _, hM_max⟩ := hcomp.exists_isMaxOn
      ⟨‖L s‖, s, ⟨le_rfl, hst.le⟩, rfl⟩ continuousOn_id
    have hLM : ∀ τ ∈ Set.Icc s t, ‖L τ‖ ≤ M_val := fun τ hτ ↦ hM_max ⟨τ, hτ, rfl⟩
    have hM0 : 0 ≤ M_val := le_trans (norm_nonneg (L s)) (hLM s ⟨le_rfl, hst.le⟩)
    have hinit_sub : historySlice r (x₁ - x₂) s = 0 := by
      rw [historySlice_sub (hx₁.1.mono Set.Icc_subset_Ici_self)
        (hx₂.1.mono Set.Icc_subset_Ici_self), hinit, sub_self]
    have hbound := norm_historySlice_le_of_isNonhomDelaySolOn hr hst.le hL
      continuous_zero.continuousOn hsub hM0 hLM t ⟨hst.le, le_rfl⟩
    simp only [hinit_sub, norm_zero, Pi.zero_apply, intervalIntegral.integral_zero, add_zero,
      zero_mul] at hbound
    have hxt : ‖(x₁ - x₂) t‖ ≤ ‖historySlice r (x₁ - x₂) t‖ :=
      norm_eval_le_norm_historySlice hr (hsub.1.mono (Set.Icc_subset_Ici_self.trans
        (Set.Ici_subset_Ici.mpr (by linarith))))
    have h0 : ‖x₁ t - x₂ t‖ = 0 := le_antisymm (le_trans hxt hbound) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- **Continuous dependence** of solutions $x(s, \phi, z)$ on the initial history $\phi$ and the
nonhomogeneity $z$ over $[s, b]$. -/
theorem norm_sub_historySlice_le_of_isNonhomDelaySolOn [CompleteSpace E] {r s b M : ℝ}
    (hr : 0 ≤ r) (hsb : s ≤ b) {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E}
    {z₁ z₂ x₁ x₂ : ℝ → E} (hL : ContinuousOn L (Set.Ici s)) (hz₁ : ContinuousOn z₁ (Set.Ici s))
    (hz₂ : ContinuousOn z₂ (Set.Ici s)) (hx₁ : IsNonhomDelaySolOn r L z₁ s x₁)
    (hx₂ : IsNonhomDelaySolOn r L z₂ s x₂) (hM : 0 ≤ M)
    (hLM : ∀ τ ∈ Set.Icc s b, ‖L τ‖ ≤ M) :
    ∀ t ∈ Set.Icc s b,
      ‖historySlice r x₁ t - historySlice r x₂ t‖ ≤
        (‖historySlice r x₁ s - historySlice r x₂ s‖ + ∫ τ in s..b, ‖z₁ τ - z₂ τ‖) *
          Real.exp (M * (t - s)) := by
  intro t ht
  have hdiff := norm_historySlice_le_of_isNonhomDelaySolOn hr hsb hL (hz₁.sub hz₂) (hx₁.sub hx₂)
    hM hLM t ht
  have h1c : ContinuousOn x₁ (Set.Icc (t - r) t) :=
    hx₁.1.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith [ht.1])))
  have h2c : ContinuousOn x₂ (Set.Icc (t - r) t) :=
    hx₂.1.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith [ht.1])))
  have h1s : ContinuousOn x₁ (Set.Icc (s - r) s) := hx₁.1.mono Set.Icc_subset_Ici_self
  have h2s : ContinuousOn x₂ (Set.Icc (s - r) s) := hx₂.1.mono Set.Icc_subset_Ici_self
  rw [historySlice_sub h1c h2c, historySlice_sub h1s h2s] at hdiff
  exact hdiff

end GronwallAndUniqueness

end ODE

end
