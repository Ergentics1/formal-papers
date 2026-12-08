module

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.QuasiFejer
public import PaperLib.Optimization.Control.Passivity.LocalLaSalle

import PaperLib.Analysis.ODE.OmegaLimitCompact

/-!
# Domain-Restricted ODE Stability, LaSalle Invariance, and Pointwise Convergence

Paper-independent, universe-polymorphic stability theory for autonomous ordinary differential
equations `x'(t) = v(x(t))` evolving on a domain `D ⊆ E` in a real normed space `E`, proved
entirely under standard Lean axioms.

## Main declarations

- **Equilibria & set convergence**: `ODE.IsFixedPoint`,
  `ODE.isGlobalForwardODESol_const_of_isFixedPoint`, `ODE.ApproachesSet` (guarded by nonemptiness
  of the target set), `ODE.not_approachesSet_empty`, `ODE.approachesSet_iff_forall_lt`,
  `ODE.approachesSet_mono`, `ODE.approachesSet_singleton_iff`, `ODE.approachesSet_of_tendsto`,
  `ODE.locallyLipschitzOn_of_contDiffOn_isOpen`.
- **Invariance & compact trapping**: `ODE.IsDomainForwardInvariant`, `ODE.IsDomainInvariant`,
  `ODE.largestInvariantSubset`, `ODE.isDomainInvariant_largestInvariantSubset`,
  `ODE.subset_largestInvariantSubset_of_isDomainInvariant`, `ODE.IsDomainCompactTrapping`,
  `ODE.IsDomainCompactTrapping.existsUnique_globalForwardODESol`,
  `ODE.isDomainForwardInvariant_sublevel_of_hasFDerivAt`,
  `ODE.isDomainForwardInvariant_localSublevel_of_hasFDerivAt`.
- **Domain stability predicates & `ω`-limit sets**: `ODE.IsDomainLyapunovStable` (requiring
  `x₀ ∈ D` and `ODE.IsFixedPoint v x₀`), `ODE.not_isDomainLyapunovStable_of_not_mem`,
  `ODE.not_isDomainLyapunovStable_of_not_isFixedPoint`, `ODE.isDomainLyapunovStable_iff_nhds`,
  `ODE.IsDomainAsymptoticallyStable`, `ODE.IsDomainAsymptoticallyStable.exists_ball_tendsto`,
  `ODE.isDomainAsymptoticallyStable_iff_nhds`,
  `ODE.isDomainLyapunovStable_of_isDomainCompactTrapping_nhds`, `ODE.IsDomainUnstable`,
  `ODE.IsDomainSetLyapunovStable`, `ODE.isDomainSetLyapunovStable_of_isClosed`,
  `ODE.isDomainSetLyapunovStable_singleton_iff`, `ODE.IsDomainSetAsymptoticallyStable`,
  `ODE.isDomainSetAsymptoticallyStable_singleton_iff`,
  `ODE.isDomainSetAsymptoticallyStable_iff_exists_open`,
  `ODE.IsDomainGloballySetAsymptoticallyStable`, `ODE.approachesSet_omegaLimitSet_of_isCompact`.
- **Lyapunov's direct method**: `ODE.lyapunov_stable`, `ODE.lyapunov_stable_of_contDiffOn`,
  `ODE.lyapunov_asymptoticallyStable`, `ODE.lyapunov_asymptoticallyStable_of_contDiffOn`.
- **Krasovskii–LaSalle invariance principle**: `ODE.lasalle_invariance_of_continuousOn`,
  `ODE.lasalle_invariance`, `ODE.lasalle_invariance_of_isDomainCompactTrapping`.
- **Bhat–Bernstein pointwise convergence**:
  `ODE.tendsto_of_mem_omegaLimitSet_of_isDomainLyapunovStable`,
  `ODE.exists_tendsto_of_isCompact_of_subset_isDomainLyapunovStable`.
- **Non-vacuity and sharpness witnesses**: `ODE.isDomainAsymptoticallyStable_neg_id`,
  `ODE.isDomainUnstable_pos_id`, `ODE.isDomainGloballySetAsymptoticallyStable_neg_id_zero`,
  `ODE.not_isDomainSetLyapunovStable_neg_id_pair`,
  `ODE.not_isDomainSetAsymptoticallyStable_neg_id_pair`,
  `ODE.not_isDomainGloballySetAsymptoticallyStable_neg_id_pair`.
-/

public section

open Filter Metric Set Topology

namespace ODE

/-! ### 1. Equilibria, Set Convergence, and Local Lipschitz Regularity -/

section EquilibriaAndSetConvergence

/-- A point `x₀` is a **fixed point** (equilibrium) of vector field `v` if `v x₀ = 0`. -/
def IsFixedPoint {E : Type*} [Zero E] (v : E → E) (x₀ : E) : Prop :=
  v x₀ = 0

/-- Definitional equality for `IsFixedPoint`. -/
theorem isFixedPoint_def {E : Type*} [Zero E] (v : E → E) (x₀ : E) :
    IsFixedPoint v x₀ = (v x₀ = 0) := by
  rfl

/-- Characterization of `IsFixedPoint`. -/
@[simp, grind =]
theorem isFixedPoint_iff {E : Type*} [Zero E] {v : E → E} {x₀ : E} :
    IsFixedPoint v x₀ ↔ v x₀ = 0 := by
  rfl

/-- The constant curve at a fixed point `x₀ ∈ D` is a global forward ODE solution. -/
theorem isGlobalForwardODESol_const_of_isFixedPoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} {D : Set E} {x₀ : E} (hx₀ : x₀ ∈ D)
    (hfix : IsFixedPoint v x₀) :
    IsGlobalForwardODESol v D x₀ (fun _ ↦ x₀) := by
  refine isGlobalForwardODESol_iff.mpr ⟨rfl, fun _ _ ↦ hx₀, fun t _ ↦ ?_⟩
  rw [isFixedPoint_iff.mp hfix]
  exact (hasDerivAt_const t x₀).hasDerivWithinAt

/-- A trajectory `γ : ℝ → E` **approaches a set** `M` as `t → +∞` if `M` is nonempty and
`Metric.infDist (γ t) M → 0`. -/
def ApproachesSet {E : Type*} [PseudoMetricSpace E] (γ : ℝ → E) (M : Set E) : Prop :=
  M.Nonempty ∧ Tendsto (fun t ↦ Metric.infDist (γ t) M) atTop (𝓝 0)

/-- Definitional equality for `ApproachesSet`. -/
theorem approachesSet_def {E : Type*} [PseudoMetricSpace E] (γ : ℝ → E) (M : Set E) :
    ApproachesSet γ M =
      (M.Nonempty ∧ Tendsto (fun t ↦ Metric.infDist (γ t) M) atTop (𝓝 0)) := by
  rfl

/-- Characterization of `ApproachesSet`. -/
@[simp, grind =]
theorem approachesSet_iff {E : Type*} [PseudoMetricSpace E] {γ : ℝ → E} {M : Set E} :
    ApproachesSet γ M ↔ M.Nonempty ∧ Tendsto (fun t ↦ Metric.infDist (γ t) M) atTop (𝓝 0) := by
  rfl

/-- No trajectory approaches the empty set (sharpness guard against `Metric.infDist _ ∅ = 0`). -/
theorem not_approachesSet_empty {E : Type*} [PseudoMetricSpace E] (γ : ℝ → E) :
    ¬ ApproachesSet γ (∅ : Set E) :=
  fun h ↦ h.1.ne_empty rfl

/-- Epsilon-horizon characterization of `ApproachesSet`. -/
theorem approachesSet_iff_forall_lt {E : Type*} [PseudoMetricSpace E] {γ : ℝ → E} {M : Set E} :
    ApproachesSet γ M ↔
      M.Nonempty ∧ ∀ ε > 0, ∃ T > 0, ∀ t > T, Metric.infDist (γ t) M < ε := by
  rw [approachesSet_iff, Metric.tendsto_atTop]
  refine and_congr_right fun _ ↦ ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨T₀, hT₀⟩ := h ε hε
    refine ⟨max T₀ 1, by positivity, fun t ht ↦ ?_⟩
    have h1 := hT₀ t ((le_max_left T₀ 1).trans ht.le)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at h1
  · obtain ⟨T, _, hT⟩ := h ε hε
    refine ⟨T + 1, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    exact hT t (by linarith)

/-- Monotonicity of `ApproachesSet` under set inclusion. -/
theorem approachesSet_mono {E : Type*} [PseudoMetricSpace E] {γ : ℝ → E} {M₁ M₂ : Set E}
    (hsub : M₁ ⊆ M₂) (h : ApproachesSet γ M₁) :
    ApproachesSet γ M₂ :=
  ⟨h.1.mono hsub, squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
    (fun _ ↦ Metric.infDist_le_infDist_of_subset hsub h.1) h.2⟩

/-- Approaching a singleton set `{x₀}` is equivalent to converging to `x₀`. -/
theorem approachesSet_singleton_iff {E : Type*} [PseudoMetricSpace E] {γ : ℝ → E} {x₀ : E} :
    ApproachesSet γ {x₀} ↔ Tendsto γ atTop (𝓝 x₀) := by
  simp [approachesSet_iff, Metric.infDist_singleton, tendsto_iff_dist_tendsto_zero]

/-- If `γ t → xStar` with `xStar ∈ M`, then `γ` approaches `M`. -/
theorem approachesSet_of_tendsto {E : Type*} [PseudoMetricSpace E] {γ : ℝ → E} {xStar : E}
    {M : Set E} (hx : xStar ∈ M) (ht : Tendsto γ atTop (𝓝 xStar)) :
    ApproachesSet γ M :=
  ⟨⟨xStar, hx⟩, PaperLib.Dynamics.tendsto_infDist_zero_of_tendsto hx ht⟩

/-- Every `C¹` map on an open set `D` is locally Lipschitz on `D`. -/
theorem locallyLipschitzOn_of_contDiffOn_isOpen {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Set E} (hD : IsOpen D)
    {v : E → F} (hv : ContDiffOn ℝ 1 v D) :
    LocallyLipschitzOn D v := by
  intro x hx
  obtain ⟨K, t, ht, hlip⟩ := (hv.contDiffAt (hD.mem_nhds hx)).exists_lipschitzOnWith
  exact ⟨K, t, nhdsWithin_le_nhds ht, hlip⟩

end EquilibriaAndSetConvergence

/-! ### 2. Domain-Restricted Invariance and Compact Trapping -/

section DomainInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset `Ω ⊆ D` is **positively (forward) invariant** for `v` on `D` if every local forward
ODE solution in `D` starting in `Ω` remains in `Ω`. -/
@[expose] def IsDomainForwardInvariant (v : E → E) (D Ω : Set E) : Prop :=
  Ω ⊆ D ∧ ∀ y ∈ Ω, ∀ T ≥ 0, ∀ γ : ℝ → E,
    IsLocalForwardODESol v D y T γ → ∀ t ∈ Icc 0 T, γ t ∈ Ω

/-- Definitional equality for `IsDomainForwardInvariant`. -/
theorem isDomainForwardInvariant_def (v : E → E) (D Ω : Set E) :
    IsDomainForwardInvariant v D Ω =
      (Ω ⊆ D ∧ ∀ y ∈ Ω, ∀ T ≥ 0, ∀ γ : ℝ → E,
        IsLocalForwardODESol v D y T γ → ∀ t ∈ Icc 0 T, γ t ∈ Ω) :=
  rfl

/-- Characterization of `IsDomainForwardInvariant`. -/
@[simp, grind =]
theorem isDomainForwardInvariant_iff {v : E → E} {D Ω : Set E} :
    IsDomainForwardInvariant v D Ω ↔
      Ω ⊆ D ∧ ∀ y ∈ Ω, ∀ T ≥ 0, ∀ γ : ℝ → E,
        IsLocalForwardODESol v D y T γ → ∀ t ∈ Icc 0 T, γ t ∈ Ω :=
  Iff.rfl

/-- A domain-forward-invariant set `Ω` is contained in `D`. -/
theorem IsDomainForwardInvariant.subset {v : E → E} {D Ω : Set E}
    (h : IsDomainForwardInvariant v D Ω) :
    Ω ⊆ D :=
  h.1

/-- Any local forward solution starting in a domain-forward-invariant set remains in it. -/
theorem IsDomainForwardInvariant.mem_of_isLocalForwardODESol {v : E → E} {D Ω : Set E}
    (h : IsDomainForwardInvariant v D Ω) {y : E} (hy : y ∈ Ω) {T : ℝ} (hT : 0 ≤ T) {γ : ℝ → E}
    (hγ : IsLocalForwardODESol v D y T γ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    γ t ∈ Ω :=
  h.2 y hy T hT γ hγ t ht

/-- Any global forward solution starting in a domain-forward-invariant set remains in it for
`t ≥ 0`. -/
theorem IsDomainForwardInvariant.mem_of_isGlobalForwardODESol {v : E → E} {D Ω : Set E}
    (h : IsDomainForwardInvariant v D Ω) {y : E} (hy : y ∈ Ω) {γ : ℝ → E}
    (hγ : IsGlobalForwardODESol v D y γ) {t : ℝ} (ht : 0 ≤ t) :
    γ t ∈ Ω :=
  h.2 y hy t ht γ (hγ.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- A subset `Ω ⊆ D` is **invariant** for `v` on `D` if every point `y ∈ Ω` lies at `t = 0` on
a two-sided ODE solution staying in `Ω` for all `t ∈ ℝ`. -/
def IsDomainInvariant (v : E → E) (D Ω : Set E) : Prop :=
  Ω ⊆ D ∧ ∀ y ∈ Ω, ∃ δ : ℝ → E, δ 0 = y ∧ ∀ t : ℝ, δ t ∈ Ω ∧ HasDerivAt δ (v (δ t)) t

/-- Definitional equality for `IsDomainInvariant`. -/
theorem isDomainInvariant_def (v : E → E) (D Ω : Set E) :
    IsDomainInvariant v D Ω =
      (Ω ⊆ D ∧ ∀ y ∈ Ω, ∃ δ : ℝ → E,
        δ 0 = y ∧ ∀ t : ℝ, δ t ∈ Ω ∧ HasDerivAt δ (v (δ t)) t) := by
  rfl

/-- Characterization of `IsDomainInvariant`. -/
@[simp, grind =]
theorem isDomainInvariant_iff {v : E → E} {D Ω : Set E} :
    IsDomainInvariant v D Ω ↔
      Ω ⊆ D ∧ ∀ y ∈ Ω, ∃ δ : ℝ → E, δ 0 = y ∧ ∀ t : ℝ, δ t ∈ Ω ∧ HasDerivAt δ (v (δ t)) t := by
  rfl

/-- The **largest invariant subset** of `S : Set E` under `v`, consisting of points admitting a
two-sided solution `δ : ℝ → E` remaining in `S` for all `t ∈ ℝ`. -/
@[expose] def largestInvariantSubset (v : E → E) (S : Set E) : Set E :=
  {z ∈ S | ∃ δ : ℝ → E, δ 0 = z ∧ ∀ t : ℝ, δ t ∈ S ∧ HasDerivAt δ (v (δ t)) t}

/-- Definitional equality for `largestInvariantSubset`. -/
theorem largestInvariantSubset_def (v : E → E) (S : Set E) :
    largestInvariantSubset v S =
      {z ∈ S | ∃ δ : ℝ → E, δ 0 = z ∧ ∀ t : ℝ, δ t ∈ S ∧ HasDerivAt δ (v (δ t)) t} :=
  rfl

/-- Membership characterization for `largestInvariantSubset`. -/
@[simp, grind =]
theorem mem_largestInvariantSubset_iff {v : E → E} {S : Set E} {z : E} :
    z ∈ largestInvariantSubset v S ↔
      z ∈ S ∧ ∃ δ : ℝ → E, δ 0 = z ∧ ∀ t : ℝ, δ t ∈ S ∧ HasDerivAt δ (v (δ t)) t :=
  Iff.rfl

/-- `largestInvariantSubset v S` is contained in `S`. -/
theorem largestInvariantSubset_subset (v : E → E) (S : Set E) :
    largestInvariantSubset v S ⊆ S :=
  fun _ hz ↦ hz.1

/-- `largestInvariantSubset v S` is itself domain-invariant whenever `S ⊆ D`. -/
theorem isDomainInvariant_largestInvariantSubset {v : E → E} {D S : Set E} (hSD : S ⊆ D) :
    IsDomainInvariant v D (largestInvariantSubset v S) := by
  refine ⟨(largestInvariantSubset_subset v S).trans hSD, fun y hy ↦ ?_⟩
  obtain ⟨_, δ, hδ0, hδ⟩ := hy
  refine ⟨δ, hδ0, fun s ↦ ⟨⟨(hδ s).1, fun t ↦ δ (t + s), by simp, fun t ↦ ?_⟩, (hδ s).2⟩⟩
  refine ⟨(hδ (t + s)).1, ?_⟩
  simpa only [Function.comp_def, one_smul] using
    (hδ (t + s)).2.scomp t ((hasDerivAt_id' t).add_const s)

/-- Every domain-invariant subset `T ⊆ S` is contained in `largestInvariantSubset v S`. -/
theorem subset_largestInvariantSubset_of_isDomainInvariant {v : E → E} {D S T : Set E}
    (hTS : T ⊆ S) (hinv : IsDomainInvariant v D T) :
    T ⊆ largestInvariantSubset v S := by
  intro y hy
  obtain ⟨δ, hδ0, hδ⟩ := hinv.2 y hy
  exact ⟨hTS hy, δ, hδ0, fun t ↦ ⟨hTS (hδ t).1, (hδ t).2⟩⟩

/-- A compact domain-forward-invariant subset `K ⊆ D` is **compact trapping** for `(v, D)`. -/
@[expose] def IsDomainCompactTrapping (v : E → E) (D K : Set E) : Prop :=
  IsCompact K ∧ IsDomainForwardInvariant v D K

/-- Definitional equality for `IsDomainCompactTrapping`. -/
theorem isDomainCompactTrapping_def (v : E → E) (D K : Set E) :
    IsDomainCompactTrapping v D K = (IsCompact K ∧ IsDomainForwardInvariant v D K) :=
  rfl

/-- Characterization of `IsDomainCompactTrapping`. -/
@[simp, grind =]
theorem isDomainCompactTrapping_iff {v : E → E} {D K : Set E} :
    IsDomainCompactTrapping v D K ↔ IsCompact K ∧ IsDomainForwardInvariant v D K :=
  Iff.rfl

/-- Global forward existence and uniqueness on `[0, ∞)` from a compact trapping set `K ⊆ D`
when `E` is complete, `D` is open, and `v` is locally Lipschitz on `D`. -/
theorem IsDomainCompactTrapping.existsUnique_globalForwardODESol [CompleteSpace E] {v : E → E}
    {D K : Set E} (hD : IsOpen D) (hv : LocallyLipschitzOn D v)
    (htrap : IsDomainCompactTrapping v D K) {y : E} (hy : y ∈ K) :
    ∃ γ : ℝ → E, IsGlobalForwardODESol v D y γ ∧ (∀ t ∈ Ici 0, γ t ∈ K) ∧
      ∀ η : ℝ → E, IsGlobalForwardODESol v D y η → EqOn η γ (Ici 0) :=
  existsUnique_globalForwardODESol_of_compact_trap hD hv htrap.1 htrap.2.1 hy
    fun T hT γ hγ t ht ↦ htrap.2.2 y hy T hT γ hγ t ht

/-- A sublevel set `{x ∈ D | V x ≤ c}` of a differentiable Lyapunov function (`V'(x)(v(x)) ≤ 0`
on `D`) is domain-forward-invariant on `D`. -/
theorem isDomainForwardInvariant_sublevel_of_hasFDerivAt {v : E → E} {D : Set E} {V : E → ℝ}
    {V' : E → E →L[ℝ] ℝ} (hV : ∀ x ∈ D, HasFDerivAt V (V' x) x)
    (hV_nonpos : ∀ x ∈ D, V' x (v x) ≤ 0) (c : ℝ) :
    IsDomainForwardInvariant v D {x ∈ D | V x ≤ c} := by
  refine ⟨fun _ hx ↦ hx.1, fun y hy T hT γ hγ t ht ↦ ?_⟩
  refine ⟨hγ.mem_domain ht, ?_⟩
  have hanti : AntitoneOn (V ∘ γ) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s ↦ V' (γ s) (v (γ s)))
      (convex_Icc 0 T)
      (fun s hs ↦ ((hV (γ s) (hγ.mem_domain hs)).comp_hasDerivWithinAt s
        (hγ.hasDerivWithinAt hs)).continuousWithinAt)
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      exact ((hV (γ s) (hγ.mem_domain (Ioo_subset_Icc_self hs))).comp_hasDerivAt s
        (hγ.hasDerivAt hs)).hasDerivWithinAt
    · rw [interior_Icc] at hs
      exact hV_nonpos (γ s) (hγ.mem_domain (Ioo_subset_Icc_self hs))
  have hle := hanti ⟨le_rfl, hT⟩ ht ht.1
  change V (γ t) ≤ V (γ 0) at hle
  rw [hγ.apply_zero] at hle
  exact hle.trans hy.2

/-- A localized Lyapunov sublevel `PaperLib.Dynamics.localSublevelSet x₀ V r c` with strict
sphere separation `∀ p ∈ sphere x₀ r, c < V p` is domain-forward-invariant inside `D`. -/
theorem isDomainForwardInvariant_localSublevel_of_hasFDerivAt {v : E → E} {D : Set E}
    {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} {x₀ : E} {r c : ℝ}
    (hcb : Metric.closedBall x₀ r ⊆ D) (hsphere : ∀ p ∈ Metric.sphere x₀ r, c < V p)
    (hV : ∀ x ∈ D, HasFDerivAt V (V' x) x) (hV_nonpos : ∀ x ∈ D, V' x (v x) ≤ 0) :
    IsDomainForwardInvariant v D (PaperLib.Dynamics.localSublevelSet x₀ V r c) := by
  refine ⟨PaperLib.Dynamics.localSublevelSet_subset_closedBall.trans hcb,
    fun y hy T hT γ hγ t ht ↦ ?_⟩
  have hy_lt : dist y x₀ < r := (Metric.mem_closedBall.mp hy.1).lt_or_eq.elim id fun heq ↦
    (not_lt_of_ge hy.2 (hsphere y (Metric.mem_sphere.mpr heq))).elim
  have hanti_on : ∀ u ∈ Icc 0 T, AntitoneOn (V ∘ γ) (Icc 0 u) := fun u hu ↦ by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s ↦ V' (γ s) (v (γ s)))
      (convex_Icc 0 u)
      (fun s hs ↦ ((hV (γ s) (hγ.mem_domain ⟨hs.1, hs.2.trans hu.2⟩)).comp_hasDerivWithinAt s
        ((hγ.hasDerivWithinAt ⟨hs.1, hs.2.trans hu.2⟩).mono
          (Icc_subset_Icc_right hu.2))).continuousWithinAt)
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      exact ((hV (γ s) (hγ.mem_domain ⟨hs.1.le, hs.2.le.trans hu.2⟩)).comp_hasDerivAt s
        (hγ.hasDerivAt ⟨hs.1, hs.2.trans_le hu.2⟩)).hasDerivWithinAt
    · rw [interior_Icc] at hs
      exact hV_nonpos (γ s) (hγ.mem_domain ⟨hs.1.le, hs.2.le.trans hu.2⟩)
  have hball : ∀ s ∈ Icc 0 T, γ s ∈ Metric.ball x₀ r := fun s hs ↦ by
    by_contra hnot
    have hrs : r ≤ dist (γ s) x₀ := not_lt.mp (by simpa only [Metric.mem_ball] using hnot)
    let S : Set ℝ := {u ∈ Icc 0 s | r ≤ dist (γ u) x₀}
    have hdist_cont : ContinuousOn (fun u ↦ dist (γ u) x₀) (Icc 0 s) :=
      (continuous_id.dist continuous_const).comp_continuousOn
        (hγ.continuousOn.mono (Icc_subset_Icc_right hs.2))
    have hS_closed : IsClosed S :=
      hdist_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let tstar := sInf S
    have hS_bdd : BddBelow S := ⟨0, fun _ hu ↦ hu.1.1⟩
    have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨s, ⟨hs.1, le_rfl⟩, hrs⟩ hS_bdd
    have hpos : 0 < tstar := lt_of_le_of_ne hmem.1.1 fun h0 ↦ by
      have : r ≤ dist (γ 0) x₀ := h0 ▸ hmem.2
      rw [hγ.apply_zero] at this
      linarith
    have hlt_ball : ∀ u ∈ Ico 0 tstar, dist (γ u) x₀ < r := fun u hu ↦ by
      by_contra hge
      exact not_le_of_gt hu.2 (csInf_le hS_bdd ⟨⟨hu.1, hu.2.le.trans hmem.1.2⟩, not_lt.mp hge⟩)
    have hdist_le : dist (γ tstar) x₀ ≤ r := by
      have hcwa : ContinuousWithinAt (fun u ↦ dist (γ u) x₀) (Ico 0 tstar) tstar :=
        (hdist_cont tstar hmem.1).mono fun _ hu ↦ ⟨hu.1, hu.2.le.trans hmem.1.2⟩
      have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT hpos]; infer_instance
      exact le_of_tendsto hcwa
        (eventually_nhdsWithin_of_forall fun u hu ↦ (hlt_ball u hu).le)
    have htstar_T : tstar ∈ Icc 0 T := ⟨hmem.1.1, hmem.1.2.trans hs.2⟩
    have hV_le : V (γ tstar) ≤ V y := by
      have h1 := hanti_on tstar htstar_T ⟨le_rfl, hpos.le⟩ ⟨hpos.le, le_rfl⟩ hpos.le
      simpa [hγ.apply_zero] using h1
    exact not_lt_of_ge (hV_le.trans hy.2)
      (hsphere (γ tstar) (Metric.mem_sphere.mpr (le_antisymm hdist_le hmem.2)))
  have hV_le : V (γ t) ≤ V y := by
    have h1 := hanti_on T ⟨hT, le_rfl⟩ ⟨le_rfl, hT⟩ ht ht.1
    simpa [hγ.apply_zero] using h1
  exact ⟨Metric.ball_subset_closedBall (hball t ht), hV_le.trans hy.2⟩

end DomainInvariance

/-! ### 3. Domain Stability Predicates and Compact `ω`-Limit Sets -/

section StabilityPredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Domain-restricted Lyapunov stability** of an equilibrium `x₀ ∈ D` for the autonomous ODE `v`
on `D`: `x₀ ∈ D`, `IsFixedPoint v x₀`, and for every `ε > 0`, there exists `δ > 0` such that every
`y ∈ ball x₀ δ ∩ D` admits a global forward solution in `D`, and every global forward solution in
`D` starting at `y ∈ ball x₀ δ ∩ D` stays within `ball x₀ ε` for all `t ≥ 0`. -/
def IsDomainLyapunovStable (v : E → E) (D : Set E) (x₀ : E) : Prop :=
  x₀ ∈ D ∧ IsFixedPoint v x₀ ∧
    ∀ ε > 0, ∃ δ > 0,
      (∀ y ∈ Metric.ball x₀ δ ∩ D, ∃ γ : ℝ → E, IsGlobalForwardODESol v D y γ) ∧
      ∀ y ∈ Metric.ball x₀ δ ∩ D, ∀ γ : ℝ → E, IsGlobalForwardODESol v D y γ →
        ∀ t ≥ 0, dist (γ t) x₀ < ε

/-- Definitional equality for `IsDomainLyapunovStable`. -/
theorem isDomainLyapunovStable_def (v : E → E) (D : Set E) (x₀ : E) :
    IsDomainLyapunovStable v D x₀ =
      (x₀ ∈ D ∧ IsFixedPoint v x₀ ∧
        ∀ ε > 0, ∃ δ > 0,
          (∀ y ∈ Metric.ball x₀ δ ∩ D, ∃ γ : ℝ → E, IsGlobalForwardODESol v D y γ) ∧
          ∀ y ∈ Metric.ball x₀ δ ∩ D, ∀ γ : ℝ → E, IsGlobalForwardODESol v D y γ →
            ∀ t ≥ 0, dist (γ t) x₀ < ε) := by
  rfl

/-- Characterization of `IsDomainLyapunovStable`. -/
@[simp, grind =]
theorem isDomainLyapunovStable_iff {v : E → E} {D : Set E} {x₀ : E} :
    IsDomainLyapunovStable v D x₀ ↔
      x₀ ∈ D ∧ IsFixedPoint v x₀ ∧
        ∀ ε > 0, ∃ δ > 0,
          (∀ y ∈ Metric.ball x₀ δ ∩ D, ∃ γ : ℝ → E, IsGlobalForwardODESol v D y γ) ∧
          ∀ y ∈ Metric.ball x₀ δ ∩ D, ∀ γ : ℝ → E, IsGlobalForwardODESol v D y γ →
            ∀ t ≥ 0, dist (γ t) x₀ < ε := by
  rfl

/-- A domain-Lyapunov-stable point belongs to the domain `D`. -/
theorem IsDomainLyapunovStable.mem_domain {v : E → E} {D : Set E} {x₀ : E}
    (h : IsDomainLyapunovStable v D x₀) :
    x₀ ∈ D :=
  h.1

/-- A domain-Lyapunov-stable point is a fixed point of `v`. -/
theorem IsDomainLyapunovStable.isFixedPoint {v : E → E} {D : Set E} {x₀ : E}
    (h : IsDomainLyapunovStable v D x₀) :
    IsFixedPoint v x₀ :=
  h.2.1

/-- No point outside `D` is domain-Lyapunov-stable on `D` (anti-vacuity guard). -/
theorem not_isDomainLyapunovStable_of_not_mem {v : E → E} {D : Set E} {x₀ : E} (hx₀ : x₀ ∉ D) :
    ¬ IsDomainLyapunovStable v D x₀ :=
  fun h ↦ hx₀ h.1

/-- No non-equilibrium point is domain-Lyapunov-stable (anti-vacuity guard). -/
theorem not_isDomainLyapunovStable_of_not_isFixedPoint {v : E → E} {D : Set E} {x₀ : E}
    (hfix : ¬ IsFixedPoint v x₀) :
    ¬ IsDomainLyapunovStable v D x₀ :=
  fun h ↦ hfix h.2.1

/-- Neighborhood characterization of `IsDomainLyapunovStable` on open `D ∋ x₀`. -/
theorem isDomainLyapunovStable_iff_nhds {v : E → E} {D : Set E} {x₀ : E}
    (hD : IsOpen D) (hx₀ : x₀ ∈ D) :
    IsDomainLyapunovStable v D x₀ ↔
      IsFixedPoint v x₀ ∧
        ∀ U ∈ 𝓝 x₀, ∃ V ∈ 𝓝 x₀, V ⊆ D ∧
          (∀ y ∈ V, ∃ γ : ℝ → E, IsGlobalForwardODESol v D y γ) ∧
          ∀ y ∈ V, ∀ γ : ℝ → E, IsGlobalForwardODESol v D y γ → ∀ t ≥ 0, γ t ∈ U := by
  constructor
  · intro ⟨_, hfix, h⟩
    refine ⟨hfix, fun U hU ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨δ, hδ, hex, hstab⟩ := h ε hε
    refine ⟨Metric.ball x₀ δ ∩ D, inter_mem (Metric.ball_mem_nhds x₀ hδ) (hD.mem_nhds hx₀),
      inter_subset_right, hex, fun y hy γ hγ t ht ↦ hball (hstab y hy γ hγ t ht)⟩
  · intro ⟨hfix, h⟩
    refine ⟨hx₀, hfix, fun ε hε ↦ ?_⟩
    obtain ⟨V, hV, _, hex, hstab⟩ := h (Metric.ball x₀ ε) (Metric.ball_mem_nhds x₀ hε)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨δ, hδ, fun y hy ↦ hex y (hball hy.1),
      fun y hy γ hγ t ht ↦ Metric.mem_ball.mp (hstab y (hball hy.1) γ hγ t ht)⟩

/-- **Domain-restricted asymptotic stability** of `x₀` for `v` on `D`: domain Lyapunov stability
plus attraction of all global forward solutions starting sufficiently close to `x₀` in `D`. -/
def IsDomainAsymptoticallyStable (v : E → E) (D : Set E) (x₀ : E) : Prop :=
  IsDomainLyapunovStable v D x₀ ∧
    ∃ δ > 0, ∀ y ∈ Metric.ball x₀ δ ∩ D, ∀ γ : ℝ → E, IsGlobalForwardODESol v D y γ →
      Tendsto γ atTop (𝓝 x₀)

/-- Definitional equality for `IsDomainAsymptoticallyStable`. -/
theorem isDomainAsymptoticallyStable_def (v : E → E) (D : Set E) (x₀ : E) :
    IsDomainAsymptoticallyStable v D x₀ =
      (IsDomainLyapunovStable v D x₀ ∧
        ∃ δ > 0, ∀ y ∈ Metric.ball x₀ δ ∩ D, ∀ γ : ℝ → E, IsGlobalForwardODESol v D y γ →
          Tendsto γ atTop (𝓝 x₀)) := by
  rfl

/-- Characterization of `IsDomainAsymptoticallyStable`. -/
@[simp, grind =]
theorem isDomainAsymptoticallyStable_iff {v : E → E} {D : Set E} {x₀ : E} :
    IsDomainAsymptoticallyStable v D x₀ ↔
      IsDomainLyapunovStable v D x₀ ∧
        ∃ δ > 0, ∀ y ∈ Metric.ball x₀ δ ∩ D, ∀ γ : ℝ → E, IsGlobalForwardODESol v D y γ →
          Tendsto γ atTop (𝓝 x₀) := by
  rfl

/-- Domain asymptotic stability implies domain Lyapunov stability. -/
theorem IsDomainAsymptoticallyStable.isDomainLyapunovStable {v : E → E} {D : Set E} {x₀ : E}
    (h : IsDomainAsymptoticallyStable v D x₀) :
    IsDomainLyapunovStable v D x₀ :=
  h.1

/-- Extracting a ball around `x₀` inside `D` on which global forward solutions exist and converge
to `x₀` from `IsDomainAsymptoticallyStable`. -/
theorem IsDomainAsymptoticallyStable.exists_ball_tendsto {v : E → E} {D : Set E} {x₀ : E}
    (h : IsDomainAsymptoticallyStable v D x₀) :
    ∃ δ > 0,
      (∀ y ∈ Metric.ball x₀ δ ∩ D, ∃ γ : ℝ → E, IsGlobalForwardODESol v D y γ) ∧
      ∀ y ∈ Metric.ball x₀ δ ∩ D, ∀ γ : ℝ → E, IsGlobalForwardODESol v D y γ →
        Tendsto γ atTop (𝓝 x₀) := by
  obtain ⟨δ₁, hδ₁, hex, _⟩ := h.1.2.2 1 zero_lt_one
  obtain ⟨δ₂, hδ₂, htend⟩ := h.2
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_, ?_⟩
  · intro y hy
    exact hex y ⟨Metric.ball_subset_ball (min_le_left _ _) hy.1, hy.2⟩
  · intro y hy γ hγ
    exact htend y ⟨Metric.ball_subset_ball (min_le_right _ _) hy.1, hy.2⟩ γ hγ

/-- Neighborhood characterization of `IsDomainAsymptoticallyStable` on open `D ∋ x₀`. -/
theorem isDomainAsymptoticallyStable_iff_nhds {v : E → E} {D : Set E} {x₀ : E}
    (hD : IsOpen D) (hx₀ : x₀ ∈ D) :
    IsDomainAsymptoticallyStable v D x₀ ↔
      IsDomainLyapunovStable v D x₀ ∧
        ∃ V ∈ 𝓝 x₀, V ⊆ D ∧
          ∀ y ∈ V, ∀ γ : ℝ → E, IsGlobalForwardODESol v D y γ → Tendsto γ atTop (𝓝 x₀) := by
  refine and_congr_right fun _ ↦ ⟨fun ⟨δ, hδ, h⟩ ↦ ?_, fun ⟨V, hV, _, h⟩ ↦ ?_⟩
  · exact ⟨Metric.ball x₀ δ ∩ D, inter_mem (Metric.ball_mem_nhds x₀ hδ) (hD.mem_nhds hx₀),
      inter_subset_right, h⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
    exact ⟨δ, hδ, fun y hy γ hγ ↦ h y (hball hy.1) γ hγ⟩

/-- If `x₀` is a fixed point and every `ε`-ball around `x₀` contains a compact trapping
neighborhood of `x₀` in `D`, then `x₀` is domain-Lyapunov-stable. -/
theorem isDomainLyapunovStable_of_isDomainCompactTrapping_nhds [CompleteSpace E] {v : E → E}
    {D : Set E} {x₀ : E} (hD : IsOpen D) (hv : LocallyLipschitzOn D v) (hfix : IsFixedPoint v x₀)
    (htrap : ∀ ε > 0,
      ∃ K : Set E, IsDomainCompactTrapping v D K ∧ K ∈ 𝓝 x₀ ∧ K ⊆ Metric.ball x₀ ε) :
    IsDomainLyapunovStable v D x₀ := by
  have hx₀ : x₀ ∈ D := by
    obtain ⟨K, hK_trap, hK_nhds, _⟩ := htrap 1 zero_lt_one
    exact hK_trap.2.1 (mem_of_mem_nhds hK_nhds)
  refine ⟨hx₀, hfix, fun ε hε ↦ ?_⟩
  obtain ⟨K, hK_trap, hK_nhds, hK_ball⟩ := htrap ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hK_nhds
  refine ⟨δ, hδ, fun y hy ↦ ?_, fun y hy γ hγ t ht ↦ ?_⟩
  · obtain ⟨γ, hγ, -⟩ := hK_trap.existsUnique_globalForwardODESol hD hv (hball hy.1)
    exact ⟨γ, hγ⟩
  · exact Metric.mem_ball.mp (hK_ball (hK_trap.2.mem_of_isGlobalForwardODESol (hball hy.1) hγ ht))

/-- An equilibrium `x₀ ∈ D` is **domain-unstable** for `v` on `D` if it is a fixed point in `D`
that is not domain-Lyapunov-stable. -/
def IsDomainUnstable (v : E → E) (D : Set E) (x₀ : E) : Prop :=
  x₀ ∈ D ∧ IsFixedPoint v x₀ ∧ ¬ IsDomainLyapunovStable v D x₀

/-- Definitional equality for `IsDomainUnstable`. -/
theorem isDomainUnstable_def (v : E → E) (D : Set E) (x₀ : E) :
    IsDomainUnstable v D x₀ = (x₀ ∈ D ∧ IsFixedPoint v x₀ ∧ ¬ IsDomainLyapunovStable v D x₀) := by
  rfl

/-- Characterization of `IsDomainUnstable`. -/
@[simp, grind =]
theorem isDomainUnstable_iff {v : E → E} {D : Set E} {x₀ : E} :
    IsDomainUnstable v D x₀ ↔ x₀ ∈ D ∧ IsFixedPoint v x₀ ∧ ¬ IsDomainLyapunovStable v D x₀ := by
  rfl

/-- **Domain-restricted set Lyapunov stability** of a nonempty subset `S ⊆ D` for the autonomous
ODE `v` on `D`: `S` is nonempty, contained in `D`, positively invariant under global forward
solutions in `D`, and for every `ε > 0`, there exists `δ > 0` such that every
`y ∈ Metric.thickening δ S ∩ D` admits a global forward solution in `D`, and every global forward
solution in `D` starting at `y ∈ Metric.thickening δ S ∩ D` stays within distance `< ε` of `S` for
all `t ≥ 0`. -/
@[expose] def IsDomainSetLyapunovStable (v : E → E) (D S : Set E) : Prop :=
  S.Nonempty ∧ S ⊆ D ∧
    (∀ y ∈ S, ∀ γ : ℝ → E, IsGlobalForwardODESol v D y γ → ∀ t ≥ 0, γ t ∈ S) ∧
    ∀ ε > 0, ∃ δ > 0,
      (∀ y ∈ Metric.thickening δ S ∩ D, ∃ γ : ℝ → E, IsGlobalForwardODESol v D y γ) ∧
      ∀ y ∈ Metric.thickening δ S ∩ D, ∀ γ : ℝ → E, IsGlobalForwardODESol v D y γ →
        ∀ t ≥ 0, Metric.infDist (γ t) S < ε

/-- Definitional equality for `IsDomainSetLyapunovStable`. -/
theorem isDomainSetLyapunovStable_def (v : E → E) (D S : Set E) :
    IsDomainSetLyapunovStable v D S =
      (S.Nonempty ∧ S ⊆ D ∧
        (∀ y ∈ S, ∀ γ : ℝ → E, IsGlobalForwardODESol v D y γ → ∀ t ≥ 0, γ t ∈ S) ∧
        ∀ ε > 0, ∃ δ > 0,
          (∀ y ∈ Metric.thickening δ S ∩ D, ∃ γ : ℝ → E, IsGlobalForwardODESol v D y γ) ∧
          ∀ y ∈ Metric.thickening δ S ∩ D, ∀ γ : ℝ → E, IsGlobalForwardODESol v D y γ →
            ∀ t ≥ 0, Metric.infDist (γ t) S < ε) :=
  rfl

/-- Characterization of `IsDomainSetLyapunovStable`. -/
@[simp, grind =]
theorem isDomainSetLyapunovStable_iff {v : E → E} {D S : Set E} :
    IsDomainSetLyapunovStable v D S ↔
      S.Nonempty ∧ S ⊆ D ∧
        (∀ y ∈ S, ∀ γ : ℝ → E, IsGlobalForwardODESol v D y γ → ∀ t ≥ 0, γ t ∈ S) ∧
        ∀ ε > 0, ∃ δ > 0,
          (∀ y ∈ Metric.thickening δ S ∩ D, ∃ γ : ℝ → E, IsGlobalForwardODESol v D y γ) ∧
          ∀ y ∈ Metric.thickening δ S ∩ D, ∀ γ : ℝ → E, IsGlobalForwardODESol v D y γ →
            ∀ t ≥ 0, Metric.infDist (γ t) S < ε :=
  Iff.rfl

/-- A domain-set-Lyapunov-stable set is nonempty. -/
theorem IsDomainSetLyapunovStable.nonempty {v : E → E} {D S : Set E}
    (h : IsDomainSetLyapunovStable v D S) :
    S.Nonempty :=
  h.1

/-- A domain-set-Lyapunov-stable set is contained in the domain `D`. -/
theorem IsDomainSetLyapunovStable.subset_domain {v : E → E} {D S : Set E}
    (h : IsDomainSetLyapunovStable v D S) :
    S ⊆ D :=
  h.2.1

/-- Any global forward ODE solution starting in a domain-set-Lyapunov-stable set `S` remains in `S`
for all `t ≥ 0`. -/
theorem IsDomainSetLyapunovStable.mem_of_isGlobalForwardODESol {v : E → E} {D S : Set E}
    (h : IsDomainSetLyapunovStable v D S) {y : E} (hy : y ∈ S) {γ : ℝ → E}
    (hγ : IsGlobalForwardODESol v D y γ) {t : ℝ} (ht : 0 ≤ t) :
    γ t ∈ S :=
  h.2.2.1 y hy γ hγ t ht

/-- The empty set is never domain-set-Lyapunov-stable (anti-vacuity guard). -/
theorem not_isDomainSetLyapunovStable_empty (v : E → E) (D : Set E) :
    ¬ IsDomainSetLyapunovStable v D (∅ : Set E) :=
  fun h ↦ h.1.ne_empty rfl

/-- No set outside `D` is domain-set-Lyapunov-stable on `D`. -/
theorem not_isDomainSetLyapunovStable_of_not_subset {v : E → E} {D S : Set E} (hsub : ¬ S ⊆ D) :
    ¬ IsDomainSetLyapunovStable v D S :=
  fun h ↦ hsub h.2.1

/-- For a closed nonempty subset `S ⊆ D`, the metric `ε`-`δ` Lyapunov stability condition
automatically implies positive invariance of `S` under global forward solutions, hence yields
`IsDomainSetLyapunovStable v D S`. -/
theorem isDomainSetLyapunovStable_of_isClosed {v : E → E} {D S : Set E} (hS_ne : S.Nonempty)
    (hSD : S ⊆ D) (hS_closed : IsClosed S)
    (hlyap : ∀ ε > 0, ∃ δ > 0,
      (∀ y ∈ Metric.thickening δ S ∩ D, ∃ γ : ℝ → E, IsGlobalForwardODESol v D y γ) ∧
      ∀ y ∈ Metric.thickening δ S ∩ D, ∀ γ : ℝ → E, IsGlobalForwardODESol v D y γ →
        ∀ t ≥ 0, Metric.infDist (γ t) S < ε) :
    IsDomainSetLyapunovStable v D S := by
  refine ⟨hS_ne, hSD, fun y hy γ hγ t ht ↦ ?_, hlyap⟩
  have hzero : Metric.infDist (γ t) S = 0 := by
    refine le_antisymm ?_ Metric.infDist_nonneg
    by_contra hle
    have hpos : 0 < Metric.infDist (γ t) S := lt_of_not_ge hle
    obtain ⟨δ, hδ, -, hbound⟩ := hlyap (Metric.infDist (γ t) S) hpos
    have hlt := hbound y ⟨Metric.self_subset_thickening hδ S hy, hSD hy⟩ γ hγ t ht
    exact lt_irrefl _ hlt
  have hcl : γ t ∈ closure S := (Metric.mem_closure_iff_infDist_zero hS_ne).mpr hzero
  rwa [hS_closed.closure_eq] at hcl

/-- Set Lyapunov stability of a singleton `{x₀}` is equivalent to point Lyapunov stability
`IsDomainLyapunovStable v D x₀`. -/
theorem isDomainSetLyapunovStable_singleton_iff {v : E → E} {D : Set E} {x₀ : E} :
    IsDomainSetLyapunovStable v D {x₀} ↔ IsDomainLyapunovStable v D x₀ := by
  constructor
  · intro ⟨_, hsub, hinv, hlyap⟩
    have hx₀ : x₀ ∈ D := hsub (mem_singleton x₀)
    have hfix : IsFixedPoint v x₀ := by
      obtain ⟨δ, hδ, hex, -⟩ := hlyap 1 zero_lt_one
      obtain ⟨γ, hγ⟩ := hex x₀ ⟨Metric.self_subset_thickening hδ {x₀} (mem_singleton x₀), hx₀⟩
      have hconst : ∀ t ∈ Ici (0 : ℝ), γ t = x₀ := fun t ht ↦
        mem_singleton_iff.mp (hinv x₀ (mem_singleton x₀) γ hγ t ht)
      have hd1 : HasDerivWithinAt γ (v x₀) (Ici 0) 0 := by
        simpa only [hγ.apply_zero] using hγ.hasDerivWithinAt le_rfl
      have hd0 : HasDerivWithinAt γ 0 (Ici 0) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Ici 0) x₀).congr hconst hγ.apply_zero
      exact isFixedPoint_iff.mpr
        ((hd1.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
          (hd0.derivWithin (uniqueDiffWithinAt_Ici 0)))
    refine ⟨hx₀, hfix, ?_⟩
    simpa only [Metric.thickening_singleton, Metric.infDist_singleton] using hlyap
  · intro ⟨hx₀, _, hlyap⟩
    refine isDomainSetLyapunovStable_of_isClosed (singleton_nonempty x₀)
      (singleton_subset_iff.mpr hx₀) isClosed_singleton ?_
    simpa only [Metric.thickening_singleton, Metric.infDist_singleton] using hlyap

/-- A nonempty subset `S ⊆ D` is **(locally) set-asymptotically-stable** for `v` on `D` if `S` is
domain-set-Lyapunov-stable on `D` and there exists `δ > 0` such that every global forward ODE
solution in `D` starting in `Metric.thickening δ S ∩ D` approaches `S` as `t → +∞`. -/
@[expose] def IsDomainSetAsymptoticallyStable (v : E → E) (D S : Set E) : Prop :=
  IsDomainSetLyapunovStable v D S ∧
    ∃ δ > 0, ∀ y ∈ Metric.thickening δ S ∩ D, ∀ γ : ℝ → E, IsGlobalForwardODESol v D y γ →
      ApproachesSet γ S

/-- Definitional equality for `IsDomainSetAsymptoticallyStable`. -/
theorem isDomainSetAsymptoticallyStable_def (v : E → E) (D S : Set E) :
    IsDomainSetAsymptoticallyStable v D S =
      (IsDomainSetLyapunovStable v D S ∧
        ∃ δ > 0, ∀ y ∈ Metric.thickening δ S ∩ D, ∀ γ : ℝ → E, IsGlobalForwardODESol v D y γ →
          ApproachesSet γ S) :=
  rfl

/-- Characterization of `IsDomainSetAsymptoticallyStable`. -/
@[simp, grind =]
theorem isDomainSetAsymptoticallyStable_iff {v : E → E} {D S : Set E} :
    IsDomainSetAsymptoticallyStable v D S ↔
      IsDomainSetLyapunovStable v D S ∧
        ∃ δ > 0, ∀ y ∈ Metric.thickening δ S ∩ D, ∀ γ : ℝ → E, IsGlobalForwardODESol v D y γ →
          ApproachesSet γ S :=
  Iff.rfl

/-- Domain set asymptotic stability implies domain set Lyapunov stability. -/
theorem IsDomainSetAsymptoticallyStable.isDomainSetLyapunovStable {v : E → E} {D S : Set E}
    (h : IsDomainSetAsymptoticallyStable v D S) :
    IsDomainSetLyapunovStable v D S :=
  h.1

/-- A domain-set-asymptotically-stable set is nonempty. -/
theorem IsDomainSetAsymptoticallyStable.nonempty {v : E → E} {D S : Set E}
    (h : IsDomainSetAsymptoticallyStable v D S) :
    S.Nonempty :=
  h.1.1

/-- A domain-set-asymptotically-stable set is contained in `D`. -/
theorem IsDomainSetAsymptoticallyStable.subset_domain {v : E → E} {D S : Set E}
    (h : IsDomainSetAsymptoticallyStable v D S) :
    S ⊆ D :=
  h.1.2.1

/-- Extracting a uniform thickening around `S` inside `D` on which global forward solutions exist
and approach `S` from `IsDomainSetAsymptoticallyStable`. -/
theorem IsDomainSetAsymptoticallyStable.exists_thickening_approachesSet {v : E → E} {D S : Set E}
    (h : IsDomainSetAsymptoticallyStable v D S) :
    ∃ δ > 0,
      (∀ y ∈ Metric.thickening δ S ∩ D, ∃ γ : ℝ → E, IsGlobalForwardODESol v D y γ) ∧
      ∀ y ∈ Metric.thickening δ S ∩ D, ∀ γ : ℝ → E, IsGlobalForwardODESol v D y γ →
        ApproachesSet γ S := by
  obtain ⟨δ₁, hδ₁, hex, -⟩ := h.1.2.2.2 1 zero_lt_one
  obtain ⟨δ₂, hδ₂, happ⟩ := h.2
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_, ?_⟩
  · intro y hy
    exact hex y ⟨Metric.thickening_mono (min_le_left _ _) S hy.1, hy.2⟩
  · intro y hy γ hγ
    exact happ y ⟨Metric.thickening_mono (min_le_right _ _) S hy.1, hy.2⟩ γ hγ

/-- Set asymptotic stability of a singleton `{x₀}` is equivalent to point asymptotic stability
`IsDomainAsymptoticallyStable v D x₀`. -/
theorem isDomainSetAsymptoticallyStable_singleton_iff {v : E → E} {D : Set E} {x₀ : E} :
    IsDomainSetAsymptoticallyStable v D {x₀} ↔ IsDomainAsymptoticallyStable v D x₀ := by
  rw [isDomainSetAsymptoticallyStable_iff, isDomainAsymptoticallyStable_iff,
    isDomainSetLyapunovStable_singleton_iff]
  simp only [Metric.thickening_singleton, approachesSet_singleton_iff]

/-- On an open domain `D`, a compact subset `S` is domain-set-asymptotically-stable if and only if
it is domain-set-Lyapunov-stable and admits an open attracting basin `R` with `S ⊆ R ⊆ D`. -/
theorem isDomainSetAsymptoticallyStable_iff_exists_open {v : E → E} {D S : Set E}
    (hD : IsOpen D) (hS : IsCompact S) :
    IsDomainSetAsymptoticallyStable v D S ↔
      IsDomainSetLyapunovStable v D S ∧
        ∃ R : Set E, IsOpen R ∧ S ⊆ R ∧ R ⊆ D ∧
          (∀ y ∈ R, ∃ γ : ℝ → E, IsGlobalForwardODESol v D y γ) ∧
          ∀ y ∈ R, ∀ γ : ℝ → E, IsGlobalForwardODESol v D y γ → ApproachesSet γ S := by
  refine and_congr_right fun hstab ↦ ⟨fun ⟨δ₂, hδ₂, happ⟩ ↦ ?_, fun ⟨R, hR, hSR, _, _, happ⟩ ↦ ?_⟩
  · obtain ⟨δ₁, hδ₁, hex, -⟩ := hstab.2.2.2 1 zero_lt_one
    refine ⟨Metric.thickening (min δ₁ δ₂) S ∩ D, Metric.isOpen_thickening.inter hD,
      subset_inter (Metric.self_subset_thickening (lt_min hδ₁ hδ₂) S) hstab.subset_domain,
      inter_subset_right, fun y hy ↦ ?_, fun y hy γ hγ ↦ ?_⟩
    · exact hex y ⟨Metric.thickening_mono (min_le_left _ _) S hy.1, hy.2⟩
    · exact happ y ⟨Metric.thickening_mono (min_le_right _ _) S hy.1, hy.2⟩ γ hγ
  · obtain ⟨δ, hδ, hthick⟩ := hS.exists_thickening_subset_open hR hSR
    exact ⟨δ, hδ, fun y hy γ hγ ↦ happ y (hthick hy.1) γ hγ⟩

/-- The empty set is never domain-set-asymptotically-stable. -/
theorem not_isDomainSetAsymptoticallyStable_empty (v : E → E) (D : Set E) :
    ¬ IsDomainSetAsymptoticallyStable v D (∅ : Set E) :=
  fun h ↦ not_isDomainSetLyapunovStable_empty v D h.1

/-- No set outside `D` is domain-set-asymptotically-stable on `D`. -/
theorem not_isDomainSetAsymptoticallyStable_of_not_subset {v : E → E} {D S : Set E}
    (hsub : ¬ S ⊆ D) :
    ¬ IsDomainSetAsymptoticallyStable v D S :=
  fun h ↦ hsub h.subset_domain

/-- No domain-unstable equilibrium (even if attractive) is set-asymptotically-stable as a
singleton. -/
theorem not_isDomainSetAsymptoticallyStable_singleton_of_isDomainUnstable {v : E → E} {D : Set E}
    {x₀ : E} (hu : IsDomainUnstable v D x₀) :
    ¬ IsDomainSetAsymptoticallyStable v D {x₀} :=
  fun h ↦ hu.2.2 (isDomainSetLyapunovStable_singleton_iff.mp h.1)

/-- A nonempty subset `S ⊆ D` is **globally set-asymptotically-stable** on `D` for `v` if `S` is
domain-set-Lyapunov-stable on `D`, every initial state in `D` admits a global forward ODE solution
in `D`, and every global forward ODE solution in `D` approaches `S` as `t → +∞`. -/
@[expose] def IsDomainGloballySetAsymptoticallyStable (v : E → E) (D S : Set E) : Prop :=
  IsDomainSetLyapunovStable v D S ∧
    (∀ y ∈ D, ∃ γ : ℝ → E, IsGlobalForwardODESol v D y γ) ∧
    ∀ y ∈ D, ∀ γ : ℝ → E, IsGlobalForwardODESol v D y γ → ApproachesSet γ S

/-- Definitional equality for `IsDomainGloballySetAsymptoticallyStable`. -/
theorem isDomainGloballySetAsymptoticallyStable_def (v : E → E) (D S : Set E) :
    IsDomainGloballySetAsymptoticallyStable v D S =
      (IsDomainSetLyapunovStable v D S ∧
        (∀ y ∈ D, ∃ γ : ℝ → E, IsGlobalForwardODESol v D y γ) ∧
        ∀ y ∈ D, ∀ γ : ℝ → E, IsGlobalForwardODESol v D y γ → ApproachesSet γ S) :=
  rfl

/-- Characterization of `IsDomainGloballySetAsymptoticallyStable`. -/
@[simp, grind =]
theorem isDomainGloballySetAsymptoticallyStable_iff {v : E → E} {D S : Set E} :
    IsDomainGloballySetAsymptoticallyStable v D S ↔
      IsDomainSetLyapunovStable v D S ∧
        (∀ y ∈ D, ∃ γ : ℝ → E, IsGlobalForwardODESol v D y γ) ∧
        ∀ y ∈ D, ∀ γ : ℝ → E, IsGlobalForwardODESol v D y γ → ApproachesSet γ S :=
  Iff.rfl

/-- Global set asymptotic stability implies domain set Lyapunov stability. -/
theorem IsDomainGloballySetAsymptoticallyStable.isDomainSetLyapunovStable {v : E → E} {D S : Set E}
    (h : IsDomainGloballySetAsymptoticallyStable v D S) :
    IsDomainSetLyapunovStable v D S :=
  h.1

/-- Global set asymptotic stability implies local set asymptotic stability. -/
theorem IsDomainGloballySetAsymptoticallyStable.isDomainSetAsymptoticallyStable {v : E → E}
    {D S : Set E} (h : IsDomainGloballySetAsymptoticallyStable v D S) :
    IsDomainSetAsymptoticallyStable v D S :=
  ⟨h.1, 1, zero_lt_one, fun y hy γ hγ ↦ h.2.2 y hy.2 γ hγ⟩

/-- A globally set-asymptotically-stable set is nonempty. -/
theorem IsDomainGloballySetAsymptoticallyStable.nonempty {v : E → E} {D S : Set E}
    (h : IsDomainGloballySetAsymptoticallyStable v D S) :
    S.Nonempty :=
  h.1.1

/-- A globally set-asymptotically-stable set is contained in `D`. -/
theorem IsDomainGloballySetAsymptoticallyStable.subset_domain {v : E → E} {D S : Set E}
    (h : IsDomainGloballySetAsymptoticallyStable v D S) :
    S ⊆ D :=
  h.1.2.1

/-- The empty set is never globally set-asymptotically-stable. -/
theorem not_isDomainGloballySetAsymptoticallyStable_empty (v : E → E) (D : Set E) :
    ¬ IsDomainGloballySetAsymptoticallyStable v D (∅ : Set E) :=
  fun h ↦ not_isDomainSetLyapunovStable_empty v D h.1

/-- No set outside `D` is globally set-asymptotically-stable on `D`. -/
theorem not_isDomainGloballySetAsymptoticallyStable_of_not_subset {v : E → E} {D S : Set E}
    (hsub : ¬ S ⊆ D) :
    ¬ IsDomainGloballySetAsymptoticallyStable v D S :=
  fun h ↦ hsub h.subset_domain

end StabilityPredicates

section CompactOmegaLimit

/-- Any trajectory contained in a compact subset `K` for `t ≥ 0` has nonempty compact `ω`-limit
set contained in `K` and approaches it as `t → +∞`. -/
theorem approachesSet_omegaLimitSet_of_isCompact {E : Type*} [MetricSpace E]
    {γ : ℝ → E} {K : Set E} (hK : IsCompact K) (hγK : ∀ t ≥ 0, γ t ∈ K) :
    (omegaLimitSet γ).Nonempty ∧ IsCompact (omegaLimitSet γ) ∧
      omegaLimitSet γ ⊆ K ∧ ApproachesSet γ (omegaLimitSet γ) := by
  have hsub : γ '' Ici 0 ⊆ K := by
    rintro _ ⟨t, ht, rfl⟩
    exact hγK t ht
  have hcl_sub : closure (γ '' Ici 0) ⊆ K := closure_minimal hsub hK.isClosed
  have hcl_comp : IsCompact (closure (γ '' Ici 0)) :=
    hK.of_isClosed_subset isClosed_closure hcl_sub
  have hne : (omegaLimitSet γ).Nonempty := nonempty_omegaLimitSet_of_isCompact_closure hcl_comp
  refine ⟨hne, isCompact_omegaLimitSet_of_isCompact_closure hcl_comp, fun x hx ↦ ?_,
    ⟨hne, tendsto_infDist_omegaLimitSet_zero_of_isCompact_closure hcl_comp⟩⟩
  rw [omegaLimitSet_eq_iInter_closure] at hx
  exact hcl_sub (mem_iInter.mp hx 0)

end CompactOmegaLimit

/-! ### 4. Lyapunov's Direct Method -/

section LyapunovTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- **Lyapunov Stability Theorem** (first part): if `x₀ ∈ D` is a fixed point of locally Lipschitz
`v` on open `D`, and `V` is Fréchet differentiable on `D` with `V x₀ = 0`, `V x > 0` on `D \ {x₀}`,
and `V' x (v x) ≤ 0` on `D`, then `x₀` is domain-Lyapunov-stable. -/
theorem lyapunov_stable {v : E → E} {D : Set E} {x₀ : E} {V : E → ℝ} {V' : E → E →L[ℝ] ℝ}
    (hD : IsOpen D) (hx₀ : x₀ ∈ D) (hv : LocallyLipschitzOn D v) (hfix : IsFixedPoint v x₀)
    (hV : ∀ x ∈ D, HasFDerivAt V (V' x) x) (hV₀ : V x₀ = 0)
    (hV_pos : ∀ x ∈ D, x ≠ x₀ → 0 < V x) (hV_nonpos : ∀ x ∈ D, V' x (v x) ≤ 0) :
    IsDomainLyapunovStable v D x₀ := by
  have hV_cont : ContinuousOn V D := fun x hx ↦ (hV x hx).continuousAt.continuousWithinAt
  refine isDomainLyapunovStable_of_isDomainCompactTrapping_nhds hD hv hfix fun ε hε ↦ ?_
  obtain ⟨r, hr, c, hc, hU_open, hx₀U, hU_sub, hcb_sub, hK_comp, hsphere⟩ :=
    PaperLib.Dynamics.exists_local_invariant_sublevel
      (Metric.ball_mem_nhds x₀ hε) hD hx₀ hV_cont hV₀ hV_pos
  have hcb_D : Metric.closedBall x₀ r ⊆ D := hcb_sub.trans inter_subset_right
  have hK_ball : PaperLib.Dynamics.localSublevelSet x₀ V r c ⊆ Metric.ball x₀ ε :=
    PaperLib.Dynamics.localSublevelSet_subset_closedBall.trans (hcb_sub.trans inter_subset_left)
  have hinv := isDomainForwardInvariant_localSublevel_of_hasFDerivAt hcb_D hsphere hV hV_nonpos
  exact ⟨PaperLib.Dynamics.localSublevelSet x₀ V r c, ⟨hK_comp, hinv⟩,
    mem_of_superset (hU_open.mem_nhds hx₀U) hU_sub, hK_ball⟩

/-- **Lyapunov Stability Theorem** (`ContDiffOn ℝ 1` form). -/
theorem lyapunov_stable_of_contDiffOn {v : E → E} {D : Set E} {x₀ : E} {V : E → ℝ}
    {V' : E → E →L[ℝ] ℝ} (hD : IsOpen D) (hx₀ : x₀ ∈ D) (hv : ContDiffOn ℝ 1 v D)
    (hfix : IsFixedPoint v x₀) (hV : ∀ x ∈ D, HasFDerivAt V (V' x) x) (hV₀ : V x₀ = 0)
    (hV_pos : ∀ x ∈ D, x ≠ x₀ → 0 < V x) (hV_nonpos : ∀ x ∈ D, V' x (v x) ≤ 0) :
    IsDomainLyapunovStable v D x₀ :=
  lyapunov_stable hD hx₀ (locallyLipschitzOn_of_contDiffOn_isOpen hD hv) hfix hV hV₀ hV_pos
    hV_nonpos

/-- **Lyapunov Asymptotic Stability Theorem** (second part): if additionally `V' x (v x) < 0` on
`D \ {x₀}`, then `x₀` is domain-asymptotically-stable. -/
theorem lyapunov_asymptoticallyStable {v : E → E} {D : Set E} {x₀ : E} {V : E → ℝ}
    {V' : E → E →L[ℝ] ℝ} (hD : IsOpen D) (hx₀ : x₀ ∈ D) (hv : LocallyLipschitzOn D v)
    (hfix : IsFixedPoint v x₀) (hV : ∀ x ∈ D, HasFDerivAt V (V' x) x) (hV₀ : V x₀ = 0)
    (hV_pos : ∀ x ∈ D, x ≠ x₀ → 0 < V x) (hV_neg : ∀ x ∈ D, x ≠ x₀ → V' x (v x) < 0) :
    IsDomainAsymptoticallyStable v D x₀ := by
  have hV_nonpos : ∀ x ∈ D, V' x (v x) ≤ 0 := fun x hx ↦ by
    rcases eq_or_ne x x₀ with rfl | hne
    · rw [isFixedPoint_iff.mp hfix, map_zero]
    · exact (hV_neg x hx hne).le
  refine ⟨lyapunov_stable hD hx₀ hv hfix hV hV₀ hV_pos hV_nonpos, ?_⟩
  have hV_cont : ContinuousOn V D := fun x hx ↦ (hV x hx).continuousAt.continuousWithinAt
  obtain ⟨r, hr, c, hc, hU_open, hx₀U, hU_sub, hcb_sub, hK_comp, hsphere⟩ :=
    PaperLib.Dynamics.exists_local_invariant_sublevel
      (hD.mem_nhds hx₀) hD hx₀ hV_cont hV₀ hV_pos
  have hcb_D : Metric.closedBall x₀ r ⊆ D := hcb_sub.trans inter_subset_right
  let K : Set E := PaperLib.Dynamics.localSublevelSet x₀ V r c
  have hK_inv : IsDomainForwardInvariant v D K :=
    isDomainForwardInvariant_localSublevel_of_hasFDerivAt hcb_D hsphere hV hV_nonpos
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hx₀U)
  refine ⟨δ, hδ, fun y hy γ hγ ↦ ?_⟩
  have hγK : ∀ t ≥ 0, γ t ∈ K := fun t ht ↦
    hK_inv.mem_of_isGlobalForwardODESol (hU_sub (hball_sub hy.1)) hγ ht
  have hanti : AntitoneOn (V ∘ γ) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ V' (γ t) (v (γ t)))
      (convex_Ici 0)
      (fun t ht ↦ ((hV (γ t) (hγ.mem_domain ht)).comp_hasDerivWithinAt t
        (hγ.hasDerivWithinAt ht)).continuousWithinAt)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht
      exact ((hV (γ t) (hγ.mem_domain ht.le)).comp_hasDerivAt t
        (hγ.hasDerivAt ht)).hasDerivWithinAt
    · rw [interior_Ici] at ht
      exact hV_nonpos (γ t) (hγ.mem_domain ht.le)
  refine PaperLib.Dynamics.tendsto_of_local_lasalle hK_comp
    (hv.continuousOn.mono hK_inv.subset) hγK
    (fun t ht ↦ hγ.hasDerivWithinAt ht) (hV_cont.mono hK_inv.subset) hV₀
    (fun p hp hne ↦ hV_pos p (hK_inv.subset hp) hne) hanti ?_
  intro z_tilde hztK hzd hconst
  have hd_const : HasDerivWithinAt (V ∘ z_tilde) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (V (z_tilde 0))).congr
      (fun s hs ↦ hconst s hs) rfl
  have hd_chain : HasDerivWithinAt (V ∘ z_tilde) (V' (z_tilde 0) (v (z_tilde 0))) (Ici 0) 0 :=
    ((hV (z_tilde 0) (hK_inv.subset (hztK 0 le_rfl))).comp_hasDerivAt 0
      (hzd 0 le_rfl)).hasDerivWithinAt
  have hder0 : V' (z_tilde 0) (v (z_tilde 0)) = 0 :=
    (hd_chain.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hd_const.derivWithin (uniqueDiffWithinAt_Ici 0))
  have hz0_eq : z_tilde 0 = x₀ := by
    by_contra hne
    exact (hV_neg (z_tilde 0) (hK_inv.subset (hztK 0 le_rfl)) hne).ne hder0
  have hzt_eq : ∀ t ≥ 0, z_tilde t = x₀ := fun t ht ↦ by
    have hVt0 : V (z_tilde t) = 0 := (hconst t ht).trans (hz0_eq ▸ hV₀)
    by_contra hne
    exact (hV_pos (z_tilde t) (hK_inv.subset (hztK t ht)) hne).ne' hVt0
  exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ (hzt_eq t ht).symm⟩)

/-- **Lyapunov Asymptotic Stability Theorem** (`ContDiffOn ℝ 1` form). -/
theorem lyapunov_asymptoticallyStable_of_contDiffOn {v : E → E} {D : Set E} {x₀ : E}
    {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} (hD : IsOpen D) (hx₀ : x₀ ∈ D)
    (hv : ContDiffOn ℝ 1 v D) (hfix : IsFixedPoint v x₀)
    (hV : ∀ x ∈ D, HasFDerivAt V (V' x) x) (hV₀ : V x₀ = 0)
    (hV_pos : ∀ x ∈ D, x ≠ x₀ → 0 < V x) (hV_neg : ∀ x ∈ D, x ≠ x₀ → V' x (v x) < 0) :
    IsDomainAsymptoticallyStable v D x₀ :=
  lyapunov_asymptoticallyStable hD hx₀ (locallyLipschitzOn_of_contDiffOn_isOpen hD hv) hfix hV hV₀
    hV_pos hV_neg

end LyapunovTheorem

/-! ### 5. Krasovskii–LaSalle Invariance Principle -/

section LaSalleInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Krasovskii–LaSalle Invariance Principle** (general continuous-field form on a compact set
`Ω ⊆ D`): every forward ODE trajectory staying in compact `Ω` has its `ω`-limit set inside the
largest invariant subset `M` of `{x ∈ Ω | V' x (v x) = 0}`, and approaches `M` as `t → +∞`. -/
theorem lasalle_invariance_of_continuousOn {v : E → E} {D Ω : Set E} {V : E → ℝ}
    {V' : E → E →L[ℝ] ℝ} {γ : ℝ → E} (hΩ_comp : IsCompact Ω) (hΩ_sub : Ω ⊆ D)
    (hv : ContinuousOn v Ω) (hV : ∀ x ∈ D, HasFDerivAt V (V' x) x)
    (hV_nonpos : ∀ x ∈ Ω, V' x (v x) ≤ 0)
    (hγ : ∀ t ≥ 0, γ t ∈ Ω ∧ HasDerivWithinAt γ (v (γ t)) (Ici 0) t) :
    let E₀ : Set E := {x ∈ Ω | V' x (v x) = 0}
    omegaLimitSet γ ⊆ largestInvariantSubset v E₀ ∧
      ApproachesSet γ (largestInvariantSubset v E₀) := by
  classical
  intro E₀
  have hγΩ : ∀ t ≥ 0, γ t ∈ Ω := fun t ht ↦ (hγ t ht).1
  obtain ⟨_, _, hlim_sub_Ω, happ_lim⟩ := approachesSet_omegaLimitSet_of_isCompact hΩ_comp hγΩ
  have hV_cont_D : ContinuousOn V D := fun x hx ↦ (hV x hx).continuousAt.continuousWithinAt
  have hV_cont_Ω : ContinuousOn V Ω := hV_cont_D.mono hΩ_sub
  have hanti : AntitoneOn (V ∘ γ) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ V' (γ t) (v (γ t)))
      (convex_Ici 0)
      (fun t ht ↦ ((hV (γ t) (hΩ_sub (hγΩ t ht))).comp_hasDerivWithinAt t
        (hγ t ht).2).continuousWithinAt)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht
      exact ((hV (γ t) (hΩ_sub (hγΩ t ht.le))).comp_hasDerivAt t
        ((hγ t ht.le).2.hasDerivAt (Ici_mem_nhds ht))).hasDerivWithinAt
    · rw [interior_Ici] at ht
      exact hV_nonpos (γ t) (hγΩ t ht.le)
  have hV_bdd : BddBelow ((V ∘ γ) '' Ici 0) := by
    obtain ⟨m, hm⟩ := (hΩ_comp.image_of_continuousOn hV_cont_Ω).bddBelow
    exact ⟨m, by rintro _ ⟨t, ht, rfl⟩; exact hm ⟨γ t, hγΩ t ht, rfl⟩⟩
  let c : ℝ := sInf ((V ∘ γ) '' Ici 0)
  have hV_tendsto : Tendsto (V ∘ γ) atTop (𝓝 c) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hne : ((V ∘ γ) '' Ici (0 : ℝ)).Nonempty := ⟨V (γ 0), 0, le_rfl, rfl⟩
    obtain ⟨_, ⟨T, hT, rfl⟩, hTc⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right c hε)
    refine ⟨max T 0, fun s hs ↦ ?_⟩
    have hs0 : 0 ≤ s := (le_max_right T 0).trans hs
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hV_bdd ⟨s, hs0, rfl⟩))]
    linarith [hanti hT hs0 ((le_max_left T 0).trans hs)]
  obtain ⟨M₀, hM₀_bound⟩ := (hΩ_comp.image_of_continuousOn hv).isBounded.exists_norm_le
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right M₀ 0
  have hγ_lip : ∀ s ≥ 0, ∀ t ≥ 0, ‖γ t - γ s‖ ≤ M * |t - s| := fun s hs t ht ↦ by
    have hle := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ (hγ r hr).2)
      (fun r hr ↦ (hM₀_bound (v (γ r)) ⟨γ r, hγΩ r hr, rfl⟩).trans (le_max_left M₀ 0)) hs ht
    simpa only [Real.norm_eq_abs] using hle
  have hsub : omegaLimitSet γ ⊆ largestInvariantSubset v E₀ := by
    intro z hz
    have hzΩ : z ∈ Ω := hlim_sub_Ω hz
    obtain ⟨τ, hτ0, hτ_top, hτ_lim⟩ := (mem_omegaLimitSet_iff_exists_seq_ge 0).mp hz
    have : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ_comp
    obtain ⟨L, φ, hφ, hφ_lim⟩ := CompactSpace.tendsto_subseq
      (fun k : ℕ ↦ fun q : ℚ ↦ (⟨γ (max (τ k + (q : ℝ)) 0), hγΩ _ (le_max_right _ _)⟩ : Ω))
    let τ' : ℕ → ℝ := τ ∘ φ
    have hτ'_top : Tendsto τ' atTop atTop := hτ_top.comp hφ.tendsto_atTop
    have hclamp_lip : ∀ k : ℕ, ∀ s t : ℝ,
        ‖γ (max (τ' k + t) 0) - γ (max (τ' k + s) 0)‖ ≤ M * |t - s| := fun k s t ↦ by
      refine (hγ_lip (max (τ' k + s) 0) (le_max_right _ _)
        (max (τ' k + t) 0) (le_max_right _ _)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hM
      calc |max (τ' k + t) 0 - max (τ' k + s) 0|
          ≤ |(τ' k + t) - (τ' k + s)| := abs_max_sub_max_le_abs _ _ _
        _ = |t - s| := by rw [add_sub_add_left_eq_sub]
    have hM'pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hconv_clamped : ∀ t : ℝ, ∃ y ∈ Ω,
        Tendsto (fun k ↦ γ (max (τ' k + t) 0)) atTop (𝓝 y) := fun t ↦ by
      refine cauchySeq_tendsto_of_isComplete hΩ_comp.isComplete
        (fun k ↦ hγΩ _ (le_max_right _ _)) (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
      have hgap : 0 < ε / (3 * max M 1) := div_pos hε (mul_pos (by norm_num) hM'pos)
      obtain ⟨q, hqt, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right t hgap)
      have hstep : ∀ k, dist (γ (max (τ' k + t) 0)) (γ (max (τ' k + (q : ℝ)) 0)) < ε / 3 := by
        intro k
        rw [dist_eq_norm]
        calc ‖γ (max (τ' k + t) 0) - γ (max (τ' k + (q : ℝ)) 0)‖
            ≤ M * |t - (q : ℝ)| := hclamp_lip k q t
          _ ≤ max M 1 * |t - (q : ℝ)| :=
              mul_le_mul_of_nonneg_right (le_max_left M 1) (abs_nonneg _)
          _ < max M 1 * (ε / (3 * max M 1)) := by
              rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hqt)]
              exact mul_lt_mul_of_pos_left (by linarith) hM'pos
          _ = ε / 3 := by field_simp [hM'pos.ne']
      have hrat := continuous_subtype_val.continuousAt.tendsto.comp
        ((tendsto_pi_nhds.mp hφ_lim) q)
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hrat.cauchySeq (ε / 3) (by positivity)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hm_q : dist (γ (max (τ' m + (q : ℝ)) 0)) (γ (max (τ' n + (q : ℝ)) 0)) < ε / 3 :=
        hN m hm n hn
      have hsymm : dist (γ (max (τ' n + (q : ℝ)) 0)) (γ (max (τ' n + t) 0)) < ε / 3 := by
        rw [dist_comm]; exact hstep n
      linarith [dist_triangle4 (γ (max (τ' m + t) 0)) (γ (max (τ' m + (q : ℝ)) 0))
        (γ (max (τ' n + (q : ℝ)) 0)) (γ (max (τ' n + t) 0)), hstep m, hm_q, hsymm]
    choose δ hδΩ hδ_lim using hconv_clamped
    have hlim_shift : ∀ t : ℝ, Tendsto (fun k ↦ γ (τ' k + t)) atTop (𝓝 (δ t)) := fun t ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hτ'_top.eventually (eventually_ge_atTop (-t)))
      refine (hδ_lim t).congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
      have hnn : 0 ≤ τ' k + t := by linarith [hN k hk]
      rw [max_eq_left hnn]
    have hδ0 : δ 0 = z := by
      have h0 : Tendsto (fun k ↦ γ (τ' k)) atTop (𝓝 (δ 0)) := by
        simpa only [add_zero] using hlim_shift 0
      exact tendsto_nhds_unique h0 (hτ_lim.comp hφ.tendsto_atTop)
    have hδ_deriv : ∀ t : ℝ, HasDerivAt δ (v (δ t)) t := fun t ↦ by
      rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      obtain ⟨η, hη, hvη⟩ := Metric.continuousOn_iff.mp hv (δ t) (hδΩ t) ε hε
      let r : ℝ := η / (2 * max M 1)
      have hr : 0 < r := div_pos hη (mul_pos zero_lt_two hM'pos)
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hlim_shift t) (η / 2) (half_pos hη)
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
        (hτ'_top.eventually (eventually_gt_atTop (r - t)))
      let N : ℕ := max N₁ N₂
      refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun u hu ↦ ?_⟩
      have hut : |u - t| < r := by simpa [Real.dist_eq] using hu
      have hbound : ∀ k ≥ N,
          ‖γ (τ' k + u) - γ (τ' k + t) - (u - t) • v (δ t)‖ ≤ ε * ‖u - t‖ := fun k hk ↦ by
        have hk₁ : N₁ ≤ k := (le_max_left N₁ N₂).trans hk
        have hk₂ : N₂ ≤ k := (le_max_right N₁ N₂).trans hk
        have hpos_all : ∀ s ∈ uIcc t u, 0 < τ' k + s := fun s hs ↦ by
          have hs_t : |s - t| < r := by
            rcases le_total t u with htu | hut_le
            · rw [uIcc_of_le htu] at hs
              rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
              have := (abs_lt.mp hut).2
              linarith [hs.2]
            · rw [uIcc_of_ge hut_le] at hs
              rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
              have := (abs_lt.mp hut).1
              linarith [hs.1]
          linarith [hN₂ k hk₂, (abs_lt.mp hs_t).1]
        let fk : ℝ → E := fun s ↦ γ (τ' k + s) - s • v (δ t)
        have hfk_deriv : ∀ s ∈ uIcc t u,
            HasDerivWithinAt fk (v (γ (τ' k + s)) - v (δ t)) (uIcc t u) s := fun s hs ↦ by
          have hγ_at : HasDerivAt (fun s' ↦ γ (τ' k + s')) (v (γ (τ' k + s))) s := by
            have h1 := ((hγ (τ' k + s) (hpos_all s hs).le).2.hasDerivAt
              (Ici_mem_nhds (hpos_all s hs)))
            simpa only [Function.comp_def, one_smul] using
              h1.scomp s ((hasDerivAt_id' s).const_add (τ' k))
          exact (hγ_at.sub (((hasDerivAt_id' s).smul_const (v (δ t))).congr_deriv
            (one_smul ℝ _))).hasDerivWithinAt
        have hfk_le : ∀ s ∈ uIcc t u, ‖v (γ (τ' k + s)) - v (δ t)‖ ≤ ε := fun s hs ↦ by
          have hs_t : |s - t| ≤ r := by
            rcases le_total t u with htu | hut_le
            · rw [uIcc_of_le htu] at hs
              rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
              linarith [(abs_lt.mp hut).2, hs.2]
            · rw [uIcc_of_ge hut_le] at hs
              rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
              linarith [(abs_lt.mp hut).1, hs.1]
          have hdist : dist (γ (τ' k + s)) (δ t) < η := by
            calc dist (γ (τ' k + s)) (δ t)
                ≤ dist (γ (τ' k + s)) (γ (τ' k + t)) + dist (γ (τ' k + t)) (δ t) :=
                  dist_triangle _ _ _
              _ ≤ M * |(τ' k + s) - (τ' k + t)| + dist (γ (τ' k + t)) (δ t) := by
                  gcongr
                  rw [dist_eq_norm]
                  exact hγ_lip (τ' k + t) (hpos_all t left_mem_uIcc).le
                    (τ' k + s) (hpos_all s hs).le
              _ ≤ max M 1 * |s - t| + dist (γ (τ' k + t)) (δ t) := by
                  rw [add_sub_add_left_eq_sub]
                  gcongr
                  exact le_max_left M 1
              _ < max M 1 * r + η / 2 := by
                  refine add_lt_add_of_le_of_lt
                    (mul_le_mul_of_nonneg_left hs_t hM'pos.le) (hN₁ k hk₁)
              _ = η := by dsimp [r]; field_simp [hM'pos.ne']; ring
          simpa [dist_eq_norm] using (hvη (γ (τ' k + s)) (hγΩ _ (hpos_all s hs).le) hdist).le
        have hmvi := (convex_uIcc t u).norm_image_sub_le_of_norm_hasDerivWithin_le
          hfk_deriv hfk_le left_mem_uIcc right_mem_uIcc
        have heq : fk u - fk t = γ (τ' k + u) - γ (τ' k + t) - (u - t) • v (δ t) := by
          simp only [fk, sub_smul]; abel
        rwa [heq] at hmvi
      exact le_of_tendsto (((hlim_shift u).sub (hlim_shift t)).sub_const _).norm
        (eventually_atTop.mpr ⟨N, hbound⟩)
    have hVδ_const : ∀ t : ℝ, V (δ t) = c := fun t ↦ by
      have h1 : Tendsto (fun k ↦ V (γ (τ' k + t))) atTop (𝓝 c) :=
        hV_tendsto.comp (tendsto_atTop_add_const_right atTop t hτ'_top)
      have h2 : Tendsto (fun k ↦ V (γ (τ' k + t))) atTop (𝓝 (V (δ t))) :=
        (hV (δ t) (hΩ_sub (hδΩ t))).continuousAt.tendsto.comp (hlim_shift t)
      exact tendsto_nhds_unique h2 h1
    have hδ_E₀ : ∀ t : ℝ, δ t ∈ E₀ := fun t ↦ by
      refine ⟨hδΩ t, ?_⟩
      have hd1 : HasDerivAt (V ∘ δ) 0 t :=
        (hasDerivAt_const t c).congr_of_eventuallyEq (Filter.Eventually.of_forall hVδ_const)
      have hd2 : HasDerivAt (V ∘ δ) (V' (δ t) (v (δ t))) t :=
        (hV (δ t) (hΩ_sub (hδΩ t))).comp_hasDerivAt t (hδ_deriv t)
      exact hd2.unique hd1
    refine ⟨⟨hzΩ, ?_⟩, δ, hδ0, fun t ↦ ⟨hδ_E₀ t, hδ_deriv t⟩⟩
    have hd1 : HasDerivAt (V ∘ δ) 0 0 :=
      (hasDerivAt_const 0 c).congr_of_eventuallyEq (Filter.Eventually.of_forall hVδ_const)
    have hd2 : HasDerivAt (V ∘ δ) (V' (δ 0) (v (δ 0))) 0 :=
      (hV (δ 0) (hΩ_sub (hδΩ 0))).comp_hasDerivAt 0 (hδ_deriv 0)
    simpa only [hδ0] using hd2.unique hd1
  exact ⟨hsub, approachesSet_mono hsub happ_lim⟩

/-- **Krasovskii–LaSalle Invariance Principle** (locally Lipschitz field form). -/
theorem lasalle_invariance {v : E → E} {D Ω : Set E} {V : E → ℝ} {V' : E → E →L[ℝ] ℝ}
    {γ : ℝ → E} (hΩ_comp : IsCompact Ω) (hΩ_sub : Ω ⊆ D) (hv : LocallyLipschitzOn D v)
    (hV : ∀ x ∈ D, HasFDerivAt V (V' x) x) (hV_nonpos : ∀ x ∈ Ω, V' x (v x) ≤ 0)
    (hγ : ∀ t ≥ 0, γ t ∈ Ω ∧ HasDerivWithinAt γ (v (γ t)) (Ici 0) t) :
    let E₀ : Set E := {x ∈ Ω | V' x (v x) = 0}
    omegaLimitSet γ ⊆ largestInvariantSubset v E₀ ∧
      ApproachesSet γ (largestInvariantSubset v E₀) :=
  lasalle_invariance_of_continuousOn hΩ_comp hΩ_sub (hv.continuousOn.mono hΩ_sub) hV hV_nonpos hγ

/-- **Krasovskii–LaSalle Invariance Principle** for global forward solutions in a compact trapping
set `Ω ⊆ D`. -/
theorem lasalle_invariance_of_isDomainCompactTrapping {v : E → E} {D Ω : Set E} {V : E → ℝ}
    {V' : E → E →L[ℝ] ℝ} {y : E} {γ : ℝ → E} (hv : LocallyLipschitzOn D v)
    (htrap : IsDomainCompactTrapping v D Ω) (hy : y ∈ Ω)
    (hγ : IsGlobalForwardODESol v D y γ)
    (hV : ∀ x ∈ D, HasFDerivAt V (V' x) x) (hV_nonpos : ∀ x ∈ Ω, V' x (v x) ≤ 0) :
    let E₀ : Set E := {x ∈ Ω | V' x (v x) = 0}
    omegaLimitSet γ ⊆ largestInvariantSubset v E₀ ∧
      ApproachesSet γ (largestInvariantSubset v E₀) :=
  lasalle_invariance htrap.1 htrap.2.1 hv hV hV_nonpos fun _ ht ↦
    ⟨htrap.2.mem_of_isGlobalForwardODESol hy hγ ht, hγ.hasDerivWithinAt ht⟩

end LaSalleInvariance

/-! ### 6. Bhat–Bernstein Pointwise Convergence Theorem -/

section BhatBernstein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Bhat–Bernstein Pointwise Convergence Theorem**: if a global forward ODE solution `γ` in open
`D` has an `ω`-limit point `z₀` that is domain-Lyapunov-stable on `D`, then the full trajectory
`γ t` converges to `z₀` as `t → +∞`. -/
theorem tendsto_of_mem_omegaLimitSet_of_isDomainLyapunovStable {v : E → E} {D : Set E}
    {y z₀ : E} {γ : ℝ → E} (hD : IsOpen D) (hγ : IsGlobalForwardODESol v D y γ)
    (hz₀_lim : z₀ ∈ omegaLimitSet γ) (hstab : IsDomainLyapunovStable v D z₀) :
    Tendsto γ atTop (𝓝 z₀) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, _, hbound⟩ := hstab.2.2 ε hε
  have hnbhd : Metric.ball z₀ δ ∩ D ∈ 𝓝 z₀ :=
    inter_mem (Metric.ball_mem_nhds z₀ hδ) (hD.mem_nhds hstab.mem_domain)
  have hfreq : ∃ᶠ t in atTop, γ t ∈ Metric.ball z₀ δ ∩ D :=
    (mem_omegaLimitSet_iff.mp hz₀_lim).frequently hnbhd
  obtain ⟨T, hT_mem, hT0⟩ := (hfreq.and_eventually (eventually_ge_atTop (0 : ℝ))).exists
  refine ⟨T, fun t ht ↦ ?_⟩
  have hshift : IsGlobalForwardODESol v D (γ T) (fun s ↦ γ (s + T)) := hγ.shift hT0
  have htT : 0 ≤ t - T := sub_nonneg.mpr ht
  simpa only [sub_add_cancel] using hbound (γ T) hT_mem (fun s ↦ γ (s + T)) hshift (t - T) htT

/-- Combined compact `ω`-limit + Bhat–Bernstein pointwise convergence corollary: if `γ` remains in
a compact set `K` and its `ω`-limit set is contained in a set `Z` of domain-Lyapunov-stable points,
then `γ` converges to some point `z₀ ∈ Z`. -/
theorem exists_tendsto_of_isCompact_of_subset_isDomainLyapunovStable {v : E → E} {D K Z : Set E}
    {y : E} {γ : ℝ → E} (hD : IsOpen D) (hK : IsCompact K)
    (hγ : IsGlobalForwardODESol v D y γ) (hγK : ∀ t ≥ 0, γ t ∈ K)
    (hsub : omegaLimitSet γ ⊆ Z) (hstab : ∀ z ∈ Z, IsDomainLyapunovStable v D z) :
    ∃ z₀ ∈ Z, Tendsto γ atTop (𝓝 z₀) := by
  obtain ⟨z₀, hz₀⟩ := (approachesSet_omegaLimitSet_of_isCompact hK hγK).1
  exact ⟨z₀, hsub hz₀,
    tendsto_of_mem_omegaLimitSet_of_isDomainLyapunovStable hD hγ hz₀ (hstab z₀ (hsub hz₀))⟩

end BhatBernstein

/-! ### 7. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Active witness: the origin is domain-asymptotically-stable for `x' = -x` on `ℝ`, established
via `lyapunov_asymptoticallyStable` with quadratic Lyapunov function `V(x) = x²`. -/
theorem isDomainAsymptoticallyStable_neg_id :
    IsDomainAsymptoticallyStable (fun x : ℝ ↦ -x) Set.univ (0 : ℝ) := by
  refine lyapunov_asymptoticallyStable_of_contDiffOn isOpen_univ (mem_univ 0)
    contDiff_neg.contDiffOn (by simp)
    (V := fun x : ℝ ↦ x ^ 2) (V' := fun x : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (2 * x))
    (fun x _ ↦ ?_) (by norm_num) (fun x _ hx ↦ sq_pos_of_ne_zero hx) (fun x _ hx ↦ ?_)
  · have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    exact hd.hasFDerivAt
  · simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    nlinarith [sq_pos_of_ne_zero hx]

/-- Sharpness witness: the origin is domain-unstable for `x' = x` on `ℝ`. -/
theorem isDomainUnstable_pos_id :
    IsDomainUnstable (fun x : ℝ ↦ x) Set.univ (0 : ℝ) := by
  refine ⟨mem_univ 0, rfl, fun hstab ↦ ?_⟩
  obtain ⟨δ, hδ, -, hbound⟩ := hstab.2.2 1 zero_lt_one
  have hy : δ / 2 ∈ Metric.ball (0 : ℝ) δ ∩ Set.univ := by
    refine ⟨?_, mem_univ _⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    linarith
  let γ : ℝ → ℝ := fun t ↦ (δ / 2) * Real.exp t
  have hγ : IsGlobalForwardODESol (fun x : ℝ ↦ x) Set.univ (δ / 2) γ := by
    refine isGlobalForwardODESol_iff.mpr ⟨by simp [γ], fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
    exact ((Real.hasDerivAt_exp t).const_mul (δ / 2)).hasDerivWithinAt
  have ht0 : 0 ≤ 2 / δ := by positivity
  have hlt := hbound (δ / 2) hy γ hγ (2 / δ) ht0
  have hexp : 1 + 2 / δ ≤ Real.exp (2 / δ) := by
    linarith [Real.add_one_le_exp (2 / δ)]
  have hge : 1 ≤ γ (2 / δ) := by
    have hmul : (δ / 2) * (1 + 2 / δ) ≤ (δ / 2) * Real.exp (2 / δ) :=
      mul_le_mul_of_nonneg_left hexp (half_pos hδ).le
    have hcalc : (δ / 2) * (1 + 2 / δ) = δ / 2 + 1 := by field_simp [hδ.ne']
    dsimp only [γ]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)] at hlt
  linarith

private lemma isGlobalForwardODESol_neg_id (y : ℝ) :
    IsGlobalForwardODESol (fun x : ℝ ↦ -x) Set.univ y (fun t ↦ y * Real.exp (-t)) := by
  refine isGlobalForwardODESol_iff.mpr ⟨by simp, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
  have hd : HasDerivAt (fun s : ℝ ↦ y * Real.exp (-s)) (-(y * Real.exp (-t))) t := by
    simpa only [mul_neg, mul_one] using ((hasDerivAt_neg t).exp).const_mul y
  exact hd.hasDerivWithinAt

/-- Active witness: `{0}` is globally set-asymptotically-stable for `x' = -x` on `ℝ`. -/
theorem isDomainGloballySetAsymptoticallyStable_neg_id_zero :
    IsDomainGloballySetAsymptoticallyStable (fun x : ℝ ↦ -x) Set.univ ({0} : Set ℝ) := by
  refine ⟨isDomainSetLyapunovStable_singleton_iff.mpr
    isDomainAsymptoticallyStable_neg_id.isDomainLyapunovStable,
    fun y _ ↦ ⟨fun t ↦ y * Real.exp (-t), isGlobalForwardODESol_neg_id y⟩,
    fun y _ γ hγ ↦ ?_⟩
  have hlip : LocallyLipschitzOn Set.univ (fun x : ℝ ↦ -x) :=
    locallyLipschitzOn_of_contDiffOn_isOpen isOpen_univ contDiff_neg.contDiffOn
  have heq : ∀ t ≥ 0, γ t = y * Real.exp (-t) := fun t ht ↦
    eqOn_Ici_of_locallyLipschitzOn hlip hγ (isGlobalForwardODESol_neg_id y) ht
  have hlim : Tendsto (fun t : ℝ ↦ y * Real.exp (-t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul y
  exact approachesSet_singleton_iff.mpr
    (hlim.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ (heq t ht).symm⟩))

/-- Sharpness witness: the non-invariant set `{0, 2}` is NOT domain-set-Lyapunov-stable for
`x' = -x` on `ℝ`, since the trajectory starting at `2 ∈ {0, 2}` leaves `{0, 2}`. -/
theorem not_isDomainSetLyapunovStable_neg_id_pair :
    ¬ IsDomainSetLyapunovStable (fun x : ℝ ↦ -x) Set.univ ({0, 2} : Set ℝ) := by
  intro h
  have hmem := h.mem_of_isGlobalForwardODESol (by simp) (isGlobalForwardODESol_neg_id 2) zero_le_one
  rw [mem_insert_iff, mem_singleton_iff] at hmem
  have hpos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  rcases hmem with h0 | h2
  · linarith
  · linarith

/-- Sharpness witness: the non-invariant set `{0, 2}` is NOT locally set-asymptotically-stable for
`x' = -x` on `ℝ`. -/
theorem not_isDomainSetAsymptoticallyStable_neg_id_pair :
    ¬ IsDomainSetAsymptoticallyStable (fun x : ℝ ↦ -x) Set.univ ({0, 2} : Set ℝ) :=
  fun h ↦ not_isDomainSetLyapunovStable_neg_id_pair h.isDomainSetLyapunovStable

/-- Sharpness witness: the non-invariant set `{0, 2}` is NOT globally set-asymptotically-stable
for `x' = -x` on `ℝ`. -/
theorem not_isDomainGloballySetAsymptoticallyStable_neg_id_pair :
    ¬ IsDomainGloballySetAsymptoticallyStable (fun x : ℝ ↦ -x) Set.univ ({0, 2} : Set ℝ) :=
  fun h ↦ not_isDomainSetLyapunovStable_neg_id_pair h.isDomainSetLyapunovStable

end Witnesses

end ODE
