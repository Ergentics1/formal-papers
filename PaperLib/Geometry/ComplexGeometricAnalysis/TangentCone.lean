module

public import PaperLib.AlgebraicGeometry.GIT.ConstructibleStability
public import PaperLib.Geometry.Metric.GromovHausdorff.Correspondence
public import PaperLib.Topology.MetricSpace.Correspondence

import PaperLib.Geometry.Metric.GromovHausdorff.Precompactness

/-!
# Scaled Metric Spaces, Metric Tangent Cones, and Gromov–Hausdorff Moduli Descent

Scaled metric blow-ups, sequential pointed metric tangent cones, and Polish Gromov–Hausdorff coarse
moduli separation on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
1. **Scaled metric spaces and GH homogeneity**: `Metric.WithScaledDist s X` (`[Fact (0 < s)]`),
   `Metric.toWithScaledDist`, `Metric.ofWithScaledDist`, `Metric.ball_withScaledDist`,
   `Metric.withScaledDistUniformEquiv`, `Metric.withScaledDistHomeomorph`, preservation of
   `Nonempty`, `Nontrivial`, `CompactSpace`, `CompleteSpace`, and `ProperSpace`, iterated scaling
   (`Metric.withScaledDistOneIsometryEquiv`, `Metric.withScaledDistMulIsometryEquiv`,
   `Metric.withScaledDistMulCommIsometryEquiv`), and Gromov–Hausdorff homogeneity
   (`GromovHausdorff.ghDist_withScaledDist`, `GromovHausdorff.continuous_toGHSpace_withScaledDist`).
2. **Pointed metric tangent cones**: `GromovHausdorff.IsTangentConeAlong`,
   `GromovHausdorff.IsMetricTangentCone`, `GromovHausdorff.normedSpaceBlowUpIsometryEquiv`,
   self-similarity (`GromovHausdorff.isTangentConeAlong_normedSpace`,
   `GromovHausdorff.isMetricTangentCone_normedSpace`), and proper tangent cone uniqueness
   (`GromovHausdorff.exists_isometryEquiv_of_isTangentConeAlong`).
3. **Polish `GHSpace` convergence and Hausdorff coarse moduli descent**: filter convergence
   `GromovHausdorff.ConvergesInGHSpace`, `GromovHausdorff.isometryEquiv_of_convergesInGHSpace`,
   `MulAction.isOrbitSpecializationClosed_of_gh_continuity`, and
   `MulAction.IsGeometricQuotient.t2Space_of_gh_continuity`, with `[Nontrivial]` witnesses.

## Main declarations
- `Metric.WithScaledDist`, `Metric.withScaledDistUniformEquiv`, `Metric.withScaledDistHomeomorph`,
  `Metric.withScaledDistMulIsometryEquiv`, `GromovHausdorff.ghDist_withScaledDist`.
- `GromovHausdorff.IsTangentConeAlong`, `GromovHausdorff.IsMetricTangentCone`,
  `GromovHausdorff.normedSpaceBlowUpIsometryEquiv`,
  `GromovHausdorff.isMetricTangentCone_normedSpace`,
  `GromovHausdorff.exists_isometryEquiv_of_isTangentConeAlong`.
- `GromovHausdorff.ConvergesInGHSpace`, `GromovHausdorff.isometryEquiv_of_convergesInGHSpace`,
  `MulAction.isOrbitSpecializationClosed_of_gh_continuity`,
  `MulAction.IsGeometricQuotient.t2Space_of_gh_continuity`.
-/

@[expose] public section

open Filter Metric Set
open scoped ENNReal NNReal Topology Uniformity

/-! ### Scaled Metric Space Carrier and Bi-Lipschitz Functoriality -/
namespace Metric

/-- Type synonym for `X` with metric rescaled by $s > 0$: $d_{X_s}(x, y) = s \, d_X(x, y)$. -/
@[nolint unusedArguments] def WithScaledDist.{u} (_s : ℝ) (X : Type u) : Type u := X

/-- Canonical equivalence from `X` to `Metric.WithScaledDist s X`. -/
@[implicit_reducible] def toWithScaledDist {s : ℝ} {X : Type*} : X ≃ WithScaledDist s X :=
  Equiv.refl _

/-- Canonical equivalence from `Metric.WithScaledDist s X` to `X`. -/
@[implicit_reducible] def ofWithScaledDist {s : ℝ} {X : Type*} : WithScaledDist s X ≃ X :=
  Equiv.refl _

/-- The inverse of `toWithScaledDist` is `ofWithScaledDist`. -/
@[simp] lemma toWithScaledDist_symm_eq {s : ℝ} {X : Type*} :
    (@toWithScaledDist s X).symm = ofWithScaledDist := rfl

/-- The inverse of `ofWithScaledDist` is `toWithScaledDist`. -/
@[simp] lemma ofWithScaledDist_symm_eq {s : ℝ} {X : Type*} :
    (@ofWithScaledDist s X).symm = toWithScaledDist := rfl

/-- Round-trip cancellation `ofWithScaledDist (toWithScaledDist x) = x`. -/
@[simp, grind =] lemma ofWithScaledDist_toWithScaledDist {s : ℝ} {X : Type*} (x : X) :
    ofWithScaledDist (toWithScaledDist (s := s) x) = x := rfl

/-- Round-trip cancellation `toWithScaledDist (ofWithScaledDist x) = x`. -/
@[simp, grind =] lemma toWithScaledDist_ofWithScaledDist {s : ℝ} {X : Type*}
    (x : WithScaledDist s X) : toWithScaledDist (ofWithScaledDist x) = x := rfl

/-- Injectivity of `toWithScaledDist`. -/
lemma toWithScaledDist_inj {s : ℝ} {X : Type*} {x y : X} :
    toWithScaledDist (s := s) x = toWithScaledDist (s := s) y ↔ x = y := Iff.rfl

/-- Injectivity of `ofWithScaledDist`. -/
lemma ofWithScaledDist_inj {s : ℝ} {X : Type*} {x y : WithScaledDist s X} :
    ofWithScaledDist x = ofWithScaledDist y ↔ x = y := Iff.rfl

/-- Extensionality for elements of `Metric.WithScaledDist s X`. -/
@[ext] lemma WithScaledDist.ext {s : ℝ} {X : Type*} {x y : WithScaledDist s X}
    (h : ofWithScaledDist x = ofWithScaledDist y) : x = y := h

/-- `Metric.WithScaledDist s X` inherits nonemptiness from `X`. -/
instance instNonemptyWithScaledDist {s : ℝ} {X : Type*} [Nonempty X] :
    Nonempty (WithScaledDist s X) := toWithScaledDist.symm.nonempty

/-- `Metric.WithScaledDist s X` inherits `Subsingleton` from `X`. -/
instance instSubsingletonWithScaledDist {s : ℝ} {X : Type*} [Subsingleton X] :
    Subsingleton (WithScaledDist s X) := ofWithScaledDist.subsingleton

/-- `Metric.WithScaledDist s X` inherits `Nontrivial` from `X`. -/
instance instNontrivialWithScaledDist {s : ℝ} {X : Type*} [Nontrivial X] :
    Nontrivial (WithScaledDist s X) := toWithScaledDist.symm.nontrivial

/-- `Metric.WithScaledDist s X` inherits `Inhabited` from `X`. -/
instance instInhabitedWithScaledDist {s : ℝ} {X : Type*} [Inhabited X] :
    Inhabited (WithScaledDist s X) := ⟨toWithScaledDist default⟩

/-- Positivity witness `0 < (1 : ℝ)` for unit-scale `Metric.WithScaledDist`. -/
scoped instance instFactOnePosReal : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- Positivity of the reciprocal `s⁻¹` from `[Fact (0 < s)]`. -/
scoped instance instFactInvPosReal {s : ℝ} [Fact (0 < s)] : Fact (0 < s⁻¹) := ⟨inv_pos.mpr Fact.out⟩

/-- Positivity of the product `s₂ * s₁` from `[Fact (0 < s₁)]` and `[Fact (0 < s₂)]`. -/
scoped instance instFactMulPosReal {s₁ s₂ : ℝ} [Fact (0 < s₁)] [Fact (0 < s₂)] :
    Fact (0 < s₂ * s₁) := ⟨mul_pos Fact.out Fact.out⟩

section PseudoMetricSpace
/-- Pseudometric space structure on `Metric.WithScaledDist s X` ($s > 0$). -/
instance instPseudoMetricSpaceWithScaledDist (s : ℝ) (X : Type*) [Fact (0 < s)]
    [PseudoMetricSpace X] : PseudoMetricSpace (WithScaledDist s X) where
  dist x y := s * dist (ofWithScaledDist x) (ofWithScaledDist y)
  dist_self _ := by simp
  dist_comm _ _ := by rw [dist_comm]
  dist_triangle x y z := by
    simpa only [mul_add] using mul_le_mul_of_nonneg_left
      (dist_triangle (ofWithScaledDist x) (ofWithScaledDist y) (ofWithScaledDist z))
      (Fact.out : 0 < s).le

/-- Distance on `Metric.WithScaledDist s X` scales $d_X$ by $s > 0$. -/
@[simp, grind =] lemma dist_withScaledDist {s : ℝ} {X : Type*} [Fact (0 < s)] [PseudoMetricSpace X]
    (x y : WithScaledDist s X) :
    dist x y = s * dist (ofWithScaledDist x) (ofWithScaledDist y) := rfl

/-- Distance between images under `toWithScaledDist` scales $d_X$ by $s > 0$. -/
@[grind =] lemma dist_toWithScaledDist {s : ℝ} {X : Type*} [Fact (0 < s)] [PseudoMetricSpace X]
    (x y : X) :
    dist (toWithScaledDist (s := s) x) (toWithScaledDist (s := s) y) = s * dist x y := rfl

/-- Extended distance on `Metric.WithScaledDist s X` scales `edist` by `ENNReal.ofReal s`. -/
@[simp, grind =] lemma edist_withScaledDist {s : ℝ} {X : Type*} [Fact (0 < s)] [PseudoMetricSpace X]
    (x y : WithScaledDist s X) :
    edist x y = ENNReal.ofReal s * edist (ofWithScaledDist x) (ofWithScaledDist y) := by
  rw [edist_dist, dist_withScaledDist, ENNReal.ofReal_mul (Fact.out : 0 < s).le, ← edist_dist]

/-- Nonnegative distance on `Metric.WithScaledDist s X` scales `nndist` by `Real.toNNReal s`. -/
@[simp, grind =] lemma nndist_withScaledDist {s : ℝ} {X : Type*} [Fact (0 < s)]
    [PseudoMetricSpace X] (x y : WithScaledDist s X) :
    nndist x y = Real.toNNReal s * nndist (ofWithScaledDist x) (ofWithScaledDist y) :=
  NNReal.eq (by rw [coe_nndist, dist_withScaledDist, NNReal.coe_mul,
    Real.coe_toNNReal s (Fact.out : 0 < s).le, coe_nndist])

/-- Membership characterization for open balls in `Metric.WithScaledDist s X`. -/
@[grind =] lemma mem_ball_withScaledDist {s : ℝ} {X : Type*} [Fact (0 < s)]
    [PseudoMetricSpace X] {x y : WithScaledDist s X} {R : ℝ} :
    y ∈ ball x R ↔ ofWithScaledDist y ∈ ball (ofWithScaledDist x) (s⁻¹ * R) := by
  have hs : 0 < s := Fact.out; simp only [mem_ball, dist_withScaledDist]
  exact ⟨fun h ↦ by
      simpa [inv_mul_cancel_left₀ hs.ne'] using mul_lt_mul_of_pos_left h (inv_pos.mpr hs),
    fun h ↦ by simpa [mul_inv_cancel_left₀ hs.ne'] using mul_lt_mul_of_pos_left h hs⟩

/-- Open balls in `Metric.WithScaledDist s X` satisfy $B_{X_s}(x, R) = B_X(x, s^{-1} R)$. -/
theorem ball_withScaledDist {s : ℝ} {X : Type*} [Fact (0 < s)] [PseudoMetricSpace X]
    (x : WithScaledDist s X) (R : ℝ) :
    ball x R = toWithScaledDist '' ball (ofWithScaledDist x) (s⁻¹ * R) := by
  ext y; simp only [mem_ball_withScaledDist, Set.mem_image]
  exact ⟨fun hy ↦ ⟨ofWithScaledDist y, hy, toWithScaledDist_ofWithScaledDist y⟩,
    by rintro ⟨z, hz, rfl⟩; simpa using hz⟩

/-- Membership characterization for closed balls in `Metric.WithScaledDist s X`. -/
@[grind =] lemma mem_closedBall_withScaledDist {s : ℝ} {X : Type*} [Fact (0 < s)]
    [PseudoMetricSpace X] {x y : WithScaledDist s X} {R : ℝ} :
    y ∈ closedBall x R ↔ ofWithScaledDist y ∈ closedBall (ofWithScaledDist x) (s⁻¹ * R) := by
  have hs : 0 < s := Fact.out; simp only [mem_closedBall, dist_withScaledDist]
  exact ⟨fun h ↦ by
      simpa [inv_mul_cancel_left₀ hs.ne'] using mul_le_mul_of_nonneg_left h (inv_pos.mpr hs).le,
    fun h ↦ by simpa [mul_inv_cancel_left₀ hs.ne'] using mul_le_mul_of_nonneg_left h hs.le⟩

/-- Closed balls in `Metric.WithScaledDist s X` equal $\overline{B}_X(x, s^{-1} R)$. -/
theorem closedBall_withScaledDist {s : ℝ} {X : Type*} [Fact (0 < s)] [PseudoMetricSpace X]
    (x : WithScaledDist s X) (R : ℝ) :
    closedBall x R = toWithScaledDist '' closedBall (ofWithScaledDist x) (s⁻¹ * R) := by
  ext y; simp only [mem_closedBall_withScaledDist, Set.mem_image]
  exact ⟨fun hy ↦ ⟨ofWithScaledDist y, hy, toWithScaledDist_ofWithScaledDist y⟩,
    by rintro ⟨z, hz, rfl⟩; simpa using hz⟩

/-- The canonical map `toWithScaledDist : X → WithScaledDist s X` is `s`-Lipschitz. -/
theorem lipschitzWith_toWithScaledDist (s : ℝ) (X : Type*) [Fact (0 < s)] [PseudoMetricSpace X] :
    LipschitzWith (Real.toNNReal s) (toWithScaledDist (s := s) (X := X)) := fun x y ↦ by
  rw [edist_withScaledDist, ofWithScaledDist_toWithScaledDist, ofWithScaledDist_toWithScaledDist]
  exact le_rfl

/-- The canonical map `toWithScaledDist : X → WithScaledDist s X` is `s⁻¹`-anti-Lipschitz. -/
theorem antilipschitzWith_toWithScaledDist (s : ℝ) (X : Type*) [Fact (0 < s)]
    [PseudoMetricSpace X] :
    AntilipschitzWith (Real.toNNReal s⁻¹) (toWithScaledDist (s := s) (X := X)) := fun x y ↦ by
  have hs : 0 < s := Fact.out
  rw [edist_withScaledDist, ofWithScaledDist_toWithScaledDist, ofWithScaledDist_toWithScaledDist,
    ← mul_assoc]
  have hmul : (↑(Real.toNNReal s⁻¹) : ℝ≥0∞) * ENNReal.ofReal s = 1 := by
    change ENNReal.ofReal s⁻¹ * ENNReal.ofReal s = 1
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le), inv_mul_cancel₀ hs.ne', ENNReal.ofReal_one]
  rw [hmul, one_mul]

/-- The canonical map `ofWithScaledDist : WithScaledDist s X → X` is `s⁻¹`-Lipschitz. -/
theorem lipschitzWith_ofWithScaledDist (s : ℝ) (X : Type*) [Fact (0 < s)] [PseudoMetricSpace X] :
    LipschitzWith (Real.toNNReal s⁻¹) (ofWithScaledDist (s := s) (X := X)) :=
  fun x y ↦ antilipschitzWith_toWithScaledDist s X (ofWithScaledDist x) (ofWithScaledDist y)

/-- The canonical map `ofWithScaledDist : WithScaledDist s X → X` is `s`-anti-Lipschitz. -/
theorem antilipschitzWith_ofWithScaledDist (s : ℝ) (X : Type*) [Fact (0 < s)]
    [PseudoMetricSpace X] :
    AntilipschitzWith (Real.toNNReal s) (ofWithScaledDist (s := s) (X := X)) :=
  fun x y ↦ lipschitzWith_toWithScaledDist s X (ofWithScaledDist x) (ofWithScaledDist y)

/-- Canonical uniform equivalence $X \simeq_u X_s$ between $X$ and `Metric.WithScaledDist s X`. -/
def withScaledDistUniformEquiv (s : ℝ) (X : Type*) [Fact (0 < s)] [PseudoMetricSpace X] :
    X ≃ᵤ WithScaledDist s X :=
  ⟨toWithScaledDist, (lipschitzWith_toWithScaledDist s X).uniformContinuous,
    (lipschitzWith_ofWithScaledDist s X).uniformContinuous⟩

/-- Definitional unfolding of `Metric.withScaledDistUniformEquiv`. -/
lemma withScaledDistUniformEquiv_def (s : ℝ) (X : Type*) [Fact (0 < s)] [PseudoMetricSpace X] :
    withScaledDistUniformEquiv s X = ⟨toWithScaledDist,
      (lipschitzWith_toWithScaledDist s X).uniformContinuous,
      (lipschitzWith_ofWithScaledDist s X).uniformContinuous⟩ := rfl

/-- Pointwise evaluation of `Metric.withScaledDistUniformEquiv`. -/
@[simp, grind =] lemma withScaledDistUniformEquiv_apply {s : ℝ} {X : Type*} [Fact (0 < s)]
    [PseudoMetricSpace X] (x : X) : withScaledDistUniformEquiv s X x = toWithScaledDist x := rfl

/-- Pointwise evaluation of `(Metric.withScaledDistUniformEquiv s X).symm`. -/
@[simp, grind =] lemma withScaledDistUniformEquiv_symm_apply {s : ℝ} {X : Type*} [Fact (0 < s)]
    [PseudoMetricSpace X] (x : WithScaledDist s X) :
    (withScaledDistUniformEquiv s X).symm x = ofWithScaledDist x := rfl

/-- Canonical homeomorphism $X \simeq_t X_s$ between $X$ and `Metric.WithScaledDist s X`. -/
def withScaledDistHomeomorph (s : ℝ) (X : Type*) [Fact (0 < s)] [PseudoMetricSpace X] :
    X ≃ₜ WithScaledDist s X := (withScaledDistUniformEquiv s X).toHomeomorph

/-- Definitional unfolding of `Metric.withScaledDistHomeomorph`. -/
lemma withScaledDistHomeomorph_def (s : ℝ) (X : Type*) [Fact (0 < s)] [PseudoMetricSpace X] :
    withScaledDistHomeomorph s X = (withScaledDistUniformEquiv s X).toHomeomorph := rfl

/-- Underlying equivalence of `Metric.withScaledDistHomeomorph`. -/
@[simp] lemma withScaledDistHomeomorph_toEquiv (s : ℝ) (X : Type*) [Fact (0 < s)]
    [PseudoMetricSpace X] : (withScaledDistHomeomorph s X).toEquiv = toWithScaledDist := rfl

/-- Pointwise evaluation of `Metric.withScaledDistHomeomorph`. -/
@[simp, grind =] lemma withScaledDistHomeomorph_apply {s : ℝ} {X : Type*} [Fact (0 < s)]
    [PseudoMetricSpace X] (x : X) : withScaledDistHomeomorph s X x = toWithScaledDist x := rfl

/-- Pointwise evaluation of `(Metric.withScaledDistHomeomorph s X).symm`. -/
@[simp, grind =] lemma withScaledDistHomeomorph_symm_apply {s : ℝ} {X : Type*} [Fact (0 < s)]
    [PseudoMetricSpace X] (x : WithScaledDist s X) :
    (withScaledDistHomeomorph s X).symm x = ofWithScaledDist x := rfl

/-- Pulling back the topology of `Metric.WithScaledDist s X` recovers the metric topology on `X`. -/
theorem induced_toWithScaledDist_eq (s : ℝ) (X : Type*) [Fact (0 < s)] [PseudoMetricSpace X] :
    TopologicalSpace.induced (toWithScaledDist (s := s) (X := X)) inferInstance =
      (inferInstance : TopologicalSpace X) :=
  (withScaledDistHomeomorph s X).isInducing.eq_induced.symm

/-- Pulling back the uniformity of `Metric.WithScaledDist s X` recovers the uniformity on `X`. -/
theorem comap_toWithScaledDist_eq (s : ℝ) (X : Type*) [Fact (0 < s)] [PseudoMetricSpace X] :
    UniformSpace.comap (toWithScaledDist (s := s) (X := X)) inferInstance =
      (inferInstance : UniformSpace X) :=
  (withScaledDistUniformEquiv s X).isUniformInducing.comap_uniformSpace

/-- `Metric.WithScaledDist s X` preserves compactness. -/
instance instCompactSpaceWithScaledDist (s : ℝ) (X : Type*) [Fact (0 < s)] [PseudoMetricSpace X]
    [CompactSpace X] : CompactSpace (WithScaledDist s X) :=
  (withScaledDistHomeomorph s X).compactSpace

/-- `Metric.WithScaledDist s X` is compact if and only if `X` is compact. -/
theorem compactSpace_withScaledDist_iff (s : ℝ) (X : Type*) [Fact (0 < s)] [PseudoMetricSpace X] :
    CompactSpace (WithScaledDist s X) ↔ CompactSpace X :=
  ⟨fun h ↦ @Homeomorph.compactSpace _ _ _ _ h (withScaledDistHomeomorph s X).symm,
    fun _ ↦ inferInstance⟩

/-- `Metric.WithScaledDist s X` preserves uniform/metric completeness. -/
instance instCompleteSpaceWithScaledDist (s : ℝ) (X : Type*) [Fact (0 < s)] [PseudoMetricSpace X]
    [CompleteSpace X] : CompleteSpace (WithScaledDist s X) :=
  (UniformEquiv.completeSpace_iff (withScaledDistUniformEquiv s X)).mp inferInstance

/-- `Metric.WithScaledDist s X` is complete if and only if `X` is complete. -/
theorem completeSpace_withScaledDist_iff (s : ℝ) (X : Type*) [Fact (0 < s)] [PseudoMetricSpace X] :
    CompleteSpace (WithScaledDist s X) ↔ CompleteSpace X :=
  (UniformEquiv.completeSpace_iff (withScaledDistUniformEquiv s X)).symm

/-- `Metric.WithScaledDist s X` preserves properness (compactness of closed balls). -/
instance instProperSpaceWithScaledDist (s : ℝ) (X : Type*) [Fact (0 < s)] [PseudoMetricSpace X]
    [ProperSpace X] : ProperSpace (WithScaledDist s X) where
  isCompact_closedBall x R := by
    rw [closedBall_withScaledDist]
    exact (isCompact_closedBall _ _).image (withScaledDistHomeomorph s X).continuous

/-- `Metric.WithScaledDist s X` is proper if and only if `X` is proper. -/
theorem properSpace_withScaledDist_iff (s : ℝ) (X : Type*) [Fact (0 < s)] [PseudoMetricSpace X] :
    ProperSpace (WithScaledDist s X) ↔ ProperSpace X := by
  refine ⟨fun h ↦ ⟨fun x R ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have hs : s ≠ 0 := (Fact.out : 0 < s).ne'
  have hball : closedBall x R =
      ofWithScaledDist '' closedBall (toWithScaledDist (s := s) x) (s * R) := by
    ext y; simp only [Set.mem_image, mem_closedBall_withScaledDist,
      ofWithScaledDist_toWithScaledDist, inv_mul_cancel_left₀ hs]
    exact ⟨fun hy ↦ ⟨toWithScaledDist y, hy, rfl⟩, by rintro ⟨_, hz, rfl⟩; exact hz⟩
  rw [hball]
  exact (@isCompact_closedBall (WithScaledDist s X) _ h (toWithScaledDist x) (s * R)).image
    (withScaledDistHomeomorph s X).symm.continuous
end PseudoMetricSpace

/-- Metric space structure on `Metric.WithScaledDist s X` for $s > 0$. -/
instance instMetricSpaceWithScaledDist (s : ℝ) (X : Type*) [Fact (0 < s)] [MetricSpace X] :
    MetricSpace (WithScaledDist s X) where
  eq_of_dist_eq_zero h := WithScaledDist.ext
    (dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (Fact.out : 0 < s).ne'))

section IteratedScaling
/-- Unit-scale isometric equivalence $X_1 \simeq_{\mathrm{iso}} X$. -/
def withScaledDistOneIsometryEquiv (X : Type*) [PseudoMetricSpace X] :
    WithScaledDist 1 X ≃ᵢ X := ⟨ofWithScaledDist, Isometry.of_dist_eq fun _ _ ↦ by simp⟩

/-- Pointwise evaluation of `Metric.withScaledDistOneIsometryEquiv`. -/
@[simp, grind =] lemma withScaledDistOneIsometryEquiv_apply {X : Type*} [PseudoMetricSpace X]
    (x : WithScaledDist 1 X) : withScaledDistOneIsometryEquiv X x = ofWithScaledDist x := rfl

/-- Pointwise evaluation of `(Metric.withScaledDistOneIsometryEquiv X).symm`. -/
@[simp, grind =] lemma withScaledDistOneIsometryEquiv_symm_apply {X : Type*} [PseudoMetricSpace X]
    (x : X) : (withScaledDistOneIsometryEquiv X).symm x = toWithScaledDist x := rfl

/-- Iterated scaling isometry $(X_{s_1})_{s_2} \simeq_{\mathrm{iso}} X_{s_2 s_1}$. -/
def withScaledDistMulIsometryEquiv (s₂ s₁ : ℝ) (X : Type*) [Fact (0 < s₁)] [Fact (0 < s₂)]
    [PseudoMetricSpace X] :
    WithScaledDist s₂ (WithScaledDist s₁ X) ≃ᵢ WithScaledDist (s₂ * s₁) X :=
  ⟨ofWithScaledDist.trans (ofWithScaledDist.trans toWithScaledDist),
    Isometry.of_dist_eq fun _ _ ↦ by simp [mul_assoc]⟩

/-- Pointwise evaluation of `Metric.withScaledDistMulIsometryEquiv`. -/
@[simp, grind =] lemma withScaledDistMulIsometryEquiv_apply {s₁ s₂ : ℝ} {X : Type*} [Fact (0 < s₁)]
    [Fact (0 < s₂)] [PseudoMetricSpace X] (x : WithScaledDist s₂ (WithScaledDist s₁ X)) :
    withScaledDistMulIsometryEquiv s₂ s₁ X x =
      toWithScaledDist (ofWithScaledDist (ofWithScaledDist x)) := rfl

/-- Pointwise evaluation of `(Metric.withScaledDistMulIsometryEquiv s₂ s₁ X).symm`. -/
@[simp, grind =] lemma withScaledDistMulIsometryEquiv_symm_apply {s₁ s₂ : ℝ} {X : Type*}
    [Fact (0 < s₁)] [Fact (0 < s₂)] [PseudoMetricSpace X] (x : WithScaledDist (s₂ * s₁) X) :
    (withScaledDistMulIsometryEquiv s₂ s₁ X).symm x =
      toWithScaledDist (toWithScaledDist (ofWithScaledDist x)) := rfl

/-- Commuted iterated scaling isometry $(X_{s_1})_{s_2} \simeq_{\mathrm{iso}} X_{s_1 s_2}$. -/
def withScaledDistMulCommIsometryEquiv (s₁ s₂ : ℝ) (X : Type*) [Fact (0 < s₁)] [Fact (0 < s₂)]
    [PseudoMetricSpace X] :
    WithScaledDist s₂ (WithScaledDist s₁ X) ≃ᵢ WithScaledDist (s₁ * s₂) X :=
  ⟨ofWithScaledDist.trans (ofWithScaledDist.trans toWithScaledDist),
    Isometry.of_dist_eq fun _ _ ↦ by
      simp only [Equiv.toFun_as_coe, Equiv.trans_apply, dist_withScaledDist,
        ofWithScaledDist_toWithScaledDist]; ring⟩

/-- Pointwise evaluation of `Metric.withScaledDistMulCommIsometryEquiv`. -/
@[simp, grind =] lemma withScaledDistMulCommIsometryEquiv_apply {s₁ s₂ : ℝ} {X : Type*}
    [Fact (0 < s₁)] [Fact (0 < s₂)] [PseudoMetricSpace X]
    (x : WithScaledDist s₂ (WithScaledDist s₁ X)) :
    withScaledDistMulCommIsometryEquiv s₁ s₂ X x =
      toWithScaledDist (ofWithScaledDist (ofWithScaledDist x)) := rfl

/-- Pointwise evaluation of `(Metric.withScaledDistMulCommIsometryEquiv s₁ s₂ X).symm`. -/
@[simp, grind =] lemma withScaledDistMulCommIsometryEquiv_symm_apply {s₁ s₂ : ℝ} {X : Type*}
    [Fact (0 < s₁)] [Fact (0 < s₂)] [PseudoMetricSpace X] (x : WithScaledDist (s₁ * s₂) X) :
    (withScaledDistMulCommIsometryEquiv s₁ s₂ X).symm x =
      toWithScaledDist (toWithScaledDist (ofWithScaledDist x)) := rfl
end IteratedScaling
end Metric

/-! ### Correspondence Distortion Scaling and Gromov–Hausdorff Homogeneity -/
namespace GromovHausdorff
section ScalingHomogeneity

/-- Product equivalence `X × Y ≃ WithScaledDist s X × WithScaledDist s Y`. -/
def withScaledDistProdEquiv (s : ℝ) (X Y : Type*) :
    X × Y ≃ WithScaledDist s X × WithScaledDist s Y :=
  toWithScaledDist.prodCongr toWithScaledDist

/-- Definitional unfolding of `GromovHausdorff.withScaledDistProdEquiv`. -/
lemma withScaledDistProdEquiv_def (s : ℝ) (X Y : Type*) :
    withScaledDistProdEquiv s X Y = toWithScaledDist.prodCongr toWithScaledDist := rfl

/-- Pointwise evaluation of `GromovHausdorff.withScaledDistProdEquiv`. -/
@[simp, grind =] lemma withScaledDistProdEquiv_apply {s : ℝ} {X Y : Type*} (p : X × Y) :
    withScaledDistProdEquiv s X Y p = (toWithScaledDist p.1, toWithScaledDist p.2) := rfl

/-- Pointwise evaluation of `(GromovHausdorff.withScaledDistProdEquiv s X Y).symm`. -/
@[simp, grind =] lemma withScaledDistProdEquiv_symm_apply {s : ℝ} {X Y : Type*}
    (p : WithScaledDist s X × WithScaledDist s Y) :
    (withScaledDistProdEquiv s X Y).symm p = (ofWithScaledDist p.1, ofWithScaledDist p.2) := rfl

/-- Transport along `withScaledDistProdEquiv` preserves and reflects metric correspondences. -/
@[simp, grind =] lemma isMetricCorrespondence_withScaledDist_iff {s : ℝ} {X Y : Type*}
    {R : Set (X × Y)} :
    IsMetricCorrespondence (withScaledDistProdEquiv s X Y '' R) ↔ IsMetricCorrespondence R := by
  rw [isMetricCorrespondence_iff, isMetricCorrespondence_iff]
  refine ⟨fun ⟨hL, hR⟩ ↦ ⟨fun x ↦ ?_, fun y ↦ ?_⟩, fun ⟨hL, hR⟩ ↦ ?_⟩
  · obtain ⟨_, ⟨⟨x₀, y₀⟩, hmem, heq⟩⟩ := hL (toWithScaledDist x)
    exact ⟨y₀, toWithScaledDist_inj.mp (Prod.mk.inj heq).1 ▸ hmem⟩
  · obtain ⟨_, ⟨⟨x₀, y₀⟩, hmem, heq⟩⟩ := hR (toWithScaledDist y)
    exact ⟨x₀, toWithScaledDist_inj.mp (Prod.mk.inj heq).2 ▸ hmem⟩
  · exact ⟨fun x ↦ let ⟨y₀, hmem⟩ := hL (ofWithScaledDist x)
      ⟨toWithScaledDist y₀, ⟨(ofWithScaledDist x, y₀), hmem, by simp⟩⟩,
      fun y ↦ let ⟨x₀, hmem⟩ := hR (ofWithScaledDist y)
      ⟨toWithScaledDist x₀, ⟨(x₀, ofWithScaledDist y), hmem, by simp⟩⟩⟩

private lemma edist_mul_left_of_nonneg {s : ℝ} (hs : 0 ≤ s) (a b : ℝ) :
    edist (s * a) (s * b) = ENNReal.ofReal s * edist a b := by
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hs,
    ENNReal.ofReal_mul hs]

/-- Extended correspondence distortion scales homogeneously by `ENNReal.ofReal s` for $s > 0$. -/
theorem correspondenceEDistortion_withScaledDist (s : ℝ) [Fact (0 < s)]
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (R : Set (X × Y)) :
    correspondenceEDistortion (withScaledDistProdEquiv s X Y '' R) =
      ENNReal.ofReal s * correspondenceEDistortion R := by
  have hs : 0 < s := Fact.out
  have hs_ne_zero : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have hs_ne_top : ENNReal.ofReal s ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [correspondenceEDistortion_def, correspondenceEDistortion_def]
  refine le_antisymm (iSup₂_le fun p' hp' ↦ iSup₂_le fun q' hq' ↦ ?_) ?_
  · obtain ⟨p, hp, rfl⟩ := hp'; obtain ⟨q, hq, rfl⟩ := hq'
    simp only [withScaledDistProdEquiv_apply, dist_withScaledDist,
      ofWithScaledDist_toWithScaledDist, edist_mul_left_of_nonneg hs.le]
    gcongr; exact le_iSup₂_of_le p hp (le_iSup₂_of_le q hq le_rfl)
  · rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hs_ne_zero) (Or.inl hs_ne_top)]
    refine iSup₂_le fun p hp ↦ iSup₂_le fun q hq ↦ ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl hs_ne_zero) (Or.inl hs_ne_top), mul_comm,
      ← edist_mul_left_of_nonneg hs.le]
    exact le_iSup₂_of_le (withScaledDistProdEquiv s X Y p) ⟨p, hp, rfl⟩
      (le_iSup₂_of_le (withScaledDistProdEquiv s X Y q) ⟨q, hq, rfl⟩ (by simp))

/-- Real correspondence distortion scales homogeneously by $s > 0$:
$\mathrm{dis}(R_s) = s \, \mathrm{dis}(R)$. -/
theorem correspondenceDistortion_withScaledDist (s : ℝ) [Fact (0 < s)]
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (R : Set (X × Y)) :
    correspondenceDistortion (withScaledDistProdEquiv s X Y '' R) =
      s * correspondenceDistortion R := by
  rw [correspondenceDistortion_def, correspondenceDistortion_def,
    correspondenceEDistortion_withScaledDist, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Fact.out : 0 < s).le]

/-- **Gromov–Hausdorff Scaling Homogeneity**: for nonempty compact metric spaces $X, Y$ and $s > 0$,
$d_{\mathrm{GH}}(X_s, Y_s) = s \cdot d_{\mathrm{GH}}(X, Y)$. -/
theorem ghDist_withScaledDist (s : ℝ) [Fact (0 < s)]
    (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (Y : Type*) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    ghDist (WithScaledDist s X) (WithScaledDist s Y) = s * ghDist X Y := by
  have hs : 0 < s := Fact.out
  rw [ghDist_eq_half_sInf_correspondenceDistortion (X := WithScaledDist s X),
    ghDist_eq_half_sInf_correspondenceDistortion (X := X)]
  set S := correspondenceDistortion '' {R : Set (X × Y) | IsMetricCorrespondence R}
  set Ss := correspondenceDistortion ''
    {R' : Set (WithScaledDist s X × WithScaledDist s Y) | IsMetricCorrespondence R'}
  have hS_ne : S.Nonempty := ⟨_, univ, isMetricCorrespondence_univ, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨R, _, rfl⟩; exact correspondenceDistortion_nonneg R⟩
  have hSs_ne : Ss.Nonempty := ⟨_, univ, isMetricCorrespondence_univ, rfl⟩
  have hSs_bdd : BddBelow Ss :=
    ⟨0, by rintro _ ⟨R', _, rfl⟩; exact correspondenceDistortion_nonneg R'⟩
  have hsInf : sInf Ss = s * sInf S := le_antisymm ?_ ?_
  · rw [hsInf]; ring
  · have hinv : s⁻¹ * sInf Ss ≤ sInf S := le_csInf hS_ne fun _ ⟨R, hR, hd⟩ ↦ by
      rw [← hd]
      have hle : sInf Ss ≤ correspondenceDistortion (withScaledDistProdEquiv s X Y '' R) :=
        csInf_le hSs_bdd ⟨_, isMetricCorrespondence_withScaledDist_iff.mpr hR, rfl⟩
      rw [correspondenceDistortion_withScaledDist] at hle
      simpa [inv_mul_cancel_left₀ hs.ne'] using mul_le_mul_of_nonneg_left hle (inv_pos.mpr hs).le
    simpa [mul_inv_cancel_left₀ hs.ne'] using mul_le_mul_of_nonneg_left hinv hs.le
  · refine le_csInf hSs_ne fun _ ⟨R', hR', hd⟩ ↦ ?_
    rw [← hd]
    let R : Set (X × Y) := (withScaledDistProdEquiv s X Y).symm '' R'
    have hRR' : withScaledDistProdEquiv s X Y '' R = R' := by ext p; simp [R]
    have hR : IsMetricCorrespondence R := by
      rw [← isMetricCorrespondence_withScaledDist_iff (s := s), hRR']; exact hR'
    rw [← hRR', correspondenceDistortion_withScaledDist]
    exact mul_le_mul_of_nonneg_left (csInf_le hS_bdd ⟨R, hR, rfl⟩) hs.le

/-- Quantitative Lipschitz bound for scale variation on a nonempty compact metric space $X$:
$d_{\mathrm{GH}}(X_{s_1}, X_{s_2}) \le \frac{1}{2} |s_1 - s_2| \, \mathrm{diam}(X)$. -/
theorem ghDist_withScaledDist_le (s₁ s₂ : ℝ) [Fact (0 < s₁)] [Fact (0 < s₂)]
    (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    ghDist (WithScaledDist s₁ X) (WithScaledDist s₂ X) ≤
      (1 / 2) * |s₁ - s₂| * diam (univ : Set X) := by
  let diag : X → WithScaledDist s₁ X × WithScaledDist s₂ X :=
    fun x ↦ (toWithScaledDist x, toWithScaledDist x)
  have hcorr : IsMetricCorrespondence (range diag) := by
    rw [isMetricCorrespondence_iff]
    exact ⟨fun x ↦ ⟨toWithScaledDist (ofWithScaledDist x), ⟨ofWithScaledDist x, by simp [diag]⟩⟩,
      fun y ↦ ⟨toWithScaledDist (ofWithScaledDist y), ⟨ofWithScaledDist y, by simp [diag]⟩⟩⟩
  refine ghDist_le_of_isMetricCorrespondence hcorr fun p hp q hq ↦ ?_
  obtain ⟨x, rfl⟩ := hp; obtain ⟨y, rfl⟩ := hq
  have hxy : dist x y ≤ diam (univ : Set X) :=
    dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)
  have hsub : |dist (diag x).1 (diag y).1 - dist (diag x).2 (diag y).2| = |s₁ - s₂| * dist x y := by
    simp only [diag, dist_withScaledDist, ofWithScaledDist_toWithScaledDist]
    rw [← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]
  rw [hsub]; linarith [mul_le_mul_of_nonneg_left hxy (abs_nonneg (s₁ - s₂))]

/-- Continuity in `GHSpace` of metric rescaling along any continuous positive scale function
$s : U \to \mathbb{R}_{>0}$ for a fixed nonempty compact metric space $X$. -/
theorem continuous_toGHSpace_withScaledDist {U : Type*} [TopologicalSpace U]
    (s : U → ℝ) [∀ u, Fact (0 < s u)] (hs : Continuous s)
    (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    Continuous (fun u : U ↦ toGHSpace (WithScaledDist (s u) X)) := by
  rw [continuous_iff_continuousAt]; intro u₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  let C : ℝ := (1 / 2) * diam (univ : Set X) + 1
  have hC_pos : 0 < C := by have : 0 ≤ diam (univ : Set X) := diam_nonneg; positivity
  filter_upwards [Metric.tendsto_nhds.mp hs.continuousAt (ε / C) (div_pos hε hC_pos)] with u hu
  have hgh : dist (toGHSpace (WithScaledDist (s u) X)) (toGHSpace (WithScaledDist (s u₀) X)) ≤
      (1 / 2) * |s u - s u₀| * diam (univ : Set X) := ghDist_withScaledDist_le (s u) (s u₀) X
  have hs_lt : |s u - s u₀| < ε / C := by simpa [Real.dist_eq] using hu
  calc dist (toGHSpace (WithScaledDist (s u) X)) (toGHSpace (WithScaledDist (s u₀) X))
    _ ≤ (1 / 2) * |s u - s u₀| * diam (univ : Set X) := hgh
    _ ≤ |s u - s u₀| * C := by
        have : 0 ≤ diam (univ : Set X) := diam_nonneg
        have habs : 0 ≤ |s u - s u₀| := abs_nonneg _; dsimp only [C]; nlinarith
    _ < (ε / C) * C := mul_lt_mul_of_pos_right hs_lt hC_pos
    _ = ε := div_mul_cancel₀ ε hC_pos.ne'
end ScalingHomogeneity

/-! ### Pointed Metric Tangent Cones, Normed Self-Similarity, and Uniqueness -/
section TangentCone

/-- A pointed metric space $(C, o)$ is a **pointed metric tangent cone of $(X, p)$ along** a
sequence of positive radii $r : \mathbb{N} \to \mathbb{R}$ (`hr : ∀ k, 0 < r k`) if $r_k \to 0$ and
$(X_{r_k^{-1}}, p)$ converges in the pointed Gromov–Hausdorff sense to $(C, o)$. -/
def IsTangentConeAlong (X : Type*) [MetricSpace X] (p : X) (r : ℕ → ℝ) (hr : ∀ k, 0 < r k)
    (C : Type*) [MetricSpace C] (o : C) : Prop :=
  Tendsto r atTop (𝓝 0) ∧
    let _ : ∀ k, Fact (0 < (r k)⁻¹) := fun k ↦ ⟨inv_pos.mpr (hr k)⟩
    TendstoPointedGH (fun k ↦ WithScaledDist (r k)⁻¹ X) (fun _ ↦ toWithScaledDist p) o

/-- Definitional unfolding of `GromovHausdorff.IsTangentConeAlong`. -/
lemma isTangentConeAlong_def (X : Type*) [MetricSpace X] (p : X) (r : ℕ → ℝ) (hr : ∀ k, 0 < r k)
    (C : Type*) [MetricSpace C] (o : C) :
    IsTangentConeAlong X p r hr C o =
      (Tendsto r atTop (𝓝 0) ∧
        let _ : ∀ k, Fact (0 < (r k)⁻¹) := fun k ↦ ⟨inv_pos.mpr (hr k)⟩
        TendstoPointedGH (fun k ↦ WithScaledDist (r k)⁻¹ X) (fun _ ↦ toWithScaledDist p) o) := rfl

/-- Equivalence unfolding of `GromovHausdorff.IsTangentConeAlong`. -/
@[simp, grind =] lemma isTangentConeAlong_iff {X : Type*} [MetricSpace X] {p : X} {r : ℕ → ℝ}
    {hr : ∀ k, 0 < r k} {C : Type*} [MetricSpace C] {o : C} :
    IsTangentConeAlong X p r hr C o ↔
      Tendsto r atTop (𝓝 0) ∧
        let _ : ∀ k, Fact (0 < (r k)⁻¹) := fun k ↦ ⟨inv_pos.mpr (hr k)⟩
        TendstoPointedGH (fun k ↦ WithScaledDist (r k)⁻¹ X) (fun _ ↦ toWithScaledDist p) o :=
  Iff.rfl

/-- The blow-up scale sequence of `IsTangentConeAlong` tends to `0`. -/
lemma IsTangentConeAlong.tendsto_zero {X : Type*} [MetricSpace X] {p : X} {r : ℕ → ℝ}
    {hr : ∀ k, 0 < r k} {C : Type*} [MetricSpace C] {o : C}
    (h : IsTangentConeAlong X p r hr C o) : Tendsto r atTop (𝓝 0) := h.1

/-- The rescaled spaces in `IsTangentConeAlong` converge in the pointed GH sense to `(C, o)`. -/
lemma IsTangentConeAlong.tendstoPointedGH {X : Type*} [MetricSpace X] {p : X} {r : ℕ → ℝ}
    {hr : ∀ k, 0 < r k} {C : Type*} [MetricSpace C] {o : C}
    (h : IsTangentConeAlong X p r hr C o) :
    let _ : ∀ k, Fact (0 < (r k)⁻¹) := fun k ↦ ⟨inv_pos.mpr (hr k)⟩
    TendstoPointedGH (fun k ↦ WithScaledDist (r k)⁻¹ X) (fun _ ↦ toWithScaledDist p) o := h.2

/-- Transporting a pointed tangent cone along a right-hand isometry equivalence `e : C₁ ≃ᵢ C₂`. -/
lemma IsTangentConeAlong.congr_right {X : Type*} [MetricSpace X] {p : X} {r : ℕ → ℝ}
    {hr : ∀ k, 0 < r k} {C₁ C₂ : Type*} [MetricSpace C₁] [MetricSpace C₂] {o₁ : C₁}
    (e : C₁ ≃ᵢ C₂) (h : IsTangentConeAlong X p r hr C₁ o₁) :
    IsTangentConeAlong X p r hr C₂ (e o₁) :=
  let _ : ∀ k, Fact (0 < (r k)⁻¹) := fun k ↦ ⟨inv_pos.mpr (hr k)⟩; ⟨h.1, h.2.congr_right e⟩

/-- Passing to a subsequence preserves `IsTangentConeAlong`. -/
lemma IsTangentConeAlong.comp_tendsto {X : Type*} [MetricSpace X] {p : X} {r : ℕ → ℝ}
    {hr : ∀ k, 0 < r k} {C : Type*} [MetricSpace C] {o : C}
    (h : IsTangentConeAlong X p r hr C o) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    IsTangentConeAlong X p (r ∘ φ) (fun k ↦ hr (φ k)) C o :=
  let _ : ∀ k, Fact (0 < (r k)⁻¹) := fun k ↦ ⟨inv_pos.mpr (hr k)⟩
  ⟨h.1.comp hφ, h.2.comp_tendsto hφ⟩

/-- A pointed metric space $(C, o)$ is a **sequential pointed metric tangent cone of $(X, p)$** if
$(X_{r_k^{-1}}, p) \to (C, o)$ in the pointed GH sense along some $r_k > 0$ with $r_k \to 0$. -/
def IsMetricTangentCone (X : Type*) [MetricSpace X] (p : X) (C : Type*) [MetricSpace C]
    (o : C) : Prop :=
  ∃ (r : ℕ → ℝ) (hr : ∀ k, 0 < r k), IsTangentConeAlong X p r hr C o

/-- Definitional unfolding of `GromovHausdorff.IsMetricTangentCone`. -/
lemma isMetricTangentCone_def (X : Type*) [MetricSpace X] (p : X) (C : Type*) [MetricSpace C]
    (o : C) : IsMetricTangentCone X p C o =
      ∃ (r : ℕ → ℝ) (hr : ∀ k, 0 < r k), IsTangentConeAlong X p r hr C o := rfl

/-- Equivalence unfolding of `GromovHausdorff.IsMetricTangentCone`. -/
@[simp, grind =] lemma isMetricTangentCone_iff {X : Type*} [MetricSpace X] {p : X} {C : Type*}
    [MetricSpace C] {o : C} : IsMetricTangentCone X p C o ↔
      ∃ (r : ℕ → ℝ) (hr : ∀ k, 0 < r k), IsTangentConeAlong X p r hr C o := Iff.rfl

/-- Any tangent cone along a specific sequence `r` is a sequential metric tangent cone. -/
lemma IsTangentConeAlong.isMetricTangentCone {X : Type*} [MetricSpace X] {p : X} {r : ℕ → ℝ}
    {hr : ∀ k, 0 < r k} {C : Type*} [MetricSpace C] {o : C}
    (h : IsTangentConeAlong X p r hr C o) : IsMetricTangentCone X p C o := ⟨r, hr, h⟩

/-- Transporting a metric tangent cone along a right-hand isometry equivalence `e : C₁ ≃ᵢ C₂`. -/
lemma IsMetricTangentCone.congr_right {X : Type*} [MetricSpace X] {p : X}
    {C₁ C₂ : Type*} [MetricSpace C₁] [MetricSpace C₂] {o₁ : C₁}
    (e : C₁ ≃ᵢ C₂) (h : IsMetricTangentCone X p C₁ o₁) : IsMetricTangentCone X p C₂ (e o₁) := by
  obtain ⟨r, hr, hcone⟩ := h; exact ⟨r, hr, hcone.congr_right e⟩

/-- Affine blow-up isometric equivalence $x \mapsto r^{-1}(x - p)$ from `WithScaledDist r⁻¹ E`
($r > 0$, via `[Fact (0 < r⁻¹)]`) onto $E$, sending $p$ to $0$. -/
noncomputable def normedSpaceBlowUpIsometryEquiv (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : E) (r : ℝ) [Fact (0 < r⁻¹)] : WithScaledDist r⁻¹ E ≃ᵢ E where
  toEquiv :=
    { toFun := fun x ↦ r⁻¹ • (ofWithScaledDist x - p)
      invFun := fun y ↦ toWithScaledDist (p + r • y)
      left_inv := fun x ↦ by
        ext; simp [smul_smul, mul_inv_cancel₀ (inv_pos.mp (Fact.out : 0 < r⁻¹)).ne']
      right_inv := fun y ↦ by
        simp [smul_smul, inv_mul_cancel₀ (inv_pos.mp (Fact.out : 0 < r⁻¹)).ne'] }
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (Fact.out : 0 < r⁻¹).le, ← dist_eq_norm, dist_withScaledDist]

/-- Pointwise evaluation of `GromovHausdorff.normedSpaceBlowUpIsometryEquiv`. -/
@[simp, grind =] lemma normedSpaceBlowUpIsometryEquiv_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : E) (r : ℝ) [Fact (0 < r⁻¹)] (x : WithScaledDist r⁻¹ E) :
    normedSpaceBlowUpIsometryEquiv E p r x = r⁻¹ • (ofWithScaledDist x - p) := rfl

/-- Pointwise evaluation of `(GromovHausdorff.normedSpaceBlowUpIsometryEquiv E p r).symm`. -/
@[simp, grind =] lemma normedSpaceBlowUpIsometryEquiv_symm_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : E) (r : ℝ) [Fact (0 < r⁻¹)] (y : E) :
    (normedSpaceBlowUpIsometryEquiv E p r).symm y = toWithScaledDist (p + r • y) := rfl

/-- `GromovHausdorff.normedSpaceBlowUpIsometryEquiv` sends the basepoint `p` to `0`. -/
@[grind =] lemma normedSpaceBlowUpIsometryEquiv_basepoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : E) (r : ℝ) [Fact (0 < r⁻¹)] :
    normedSpaceBlowUpIsometryEquiv E p r (toWithScaledDist p) = 0 := by simp

/-- **Self-Similarity of Real Normed Spaces Along Any Blow-Up Sequence**: for every real normed
space $E$, $p \in E$, and $r_k > 0$ with $r_k \to 0$, $(E, 0)$ is a tangent cone of $(E, p)$. -/
theorem isTangentConeAlong_normedSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E) {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) (hr0 : Tendsto r atTop (𝓝 0)) :
    IsTangentConeAlong E p r hr E 0 := by
  refine ⟨hr0, ?_⟩
  let _ : ∀ k, Fact (0 < (r k)⁻¹) := fun k ↦ ⟨inv_pos.mpr (hr k)⟩
  rw [tendstoPointedGH_iff]; intro R _ ε hε; refine Eventually.of_forall fun k ↦ ?_
  let e := normedSpaceBlowUpIsometryEquiv E p (r k)
  exact ⟨e, by simpa [e] using e.isPointedGHApprox R hε (toWithScaledDist p)⟩

/-- **Self-Similarity of Real Normed Spaces**: $(E, 0)$ is a pointed metric tangent cone of $(E, p)$
for every real normed vector space $E$ and $p \in E$. -/
theorem isMetricTangentCone_normedSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E) : IsMetricTangentCone E p E 0 :=
  ⟨fun k ↦ (1 / 2 : ℝ) ^ k, fun _ ↦ by positivity,
    isTangentConeAlong_normedSpace E p (fun _ ↦ by positivity)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))⟩

/-- **Uniqueness of Proper Tangent Cones Along a Common Blow-Up Sequence**: proper pointed metric
tangent cones $(C_1, o_1)$ and $(C_2, o_2)$ of $(X, p)$ along the same sequence $r$ are pointed
isometric. -/
theorem exists_isometryEquiv_of_isTangentConeAlong {X : Type*} [MetricSpace X] {p : X}
    {r : ℕ → ℝ} {hr : ∀ k, 0 < r k} {C₁ : Type*} [MetricSpace C₁] [ProperSpace C₁] {o₁ : C₁}
    {C₂ : Type*} [MetricSpace C₂] [ProperSpace C₂] {o₂ : C₂}
    (h₁ : IsTangentConeAlong X p r hr C₁ o₁) (h₂ : IsTangentConeAlong X p r hr C₂ o₂) :
    ∃ φ : C₁ ≃ᵢ C₂, φ o₁ = o₂ := by
  let _ : ∀ k, Fact (0 < (r k)⁻¹) := fun k ↦ ⟨inv_pos.mpr (hr k)⟩
  exact exists_isometryEquiv_of_tendstoPointedGH h₁.2 h₂.2
end TangentCone

/-! ### Polish `GHSpace` Convergence and Limit Uniqueness -/
section PolishGHSpace

/-- Convergence of $(F_t)_{t \in T}$ along $l$ to $W$ in `GromovHausdorff.GHSpace`. -/
def ConvergesInGHSpace {T : Type*} (F : T → Type*) [∀ t, MetricSpace (F t)]
    [∀ t, CompactSpace (F t)] [∀ t, Nonempty (F t)] (l : Filter T)
    (W : Type*) [MetricSpace W] [CompactSpace W] [Nonempty W] : Prop :=
  Tendsto (fun t ↦ toGHSpace (F t)) l (𝓝 (toGHSpace W))

/-- Definitional unfolding of `GromovHausdorff.ConvergesInGHSpace`. -/
lemma convergesInGHSpace_def {T : Type*} (F : T → Type*) [∀ t, MetricSpace (F t)]
    [∀ t, CompactSpace (F t)] [∀ t, Nonempty (F t)] (l : Filter T)
    (W : Type*) [MetricSpace W] [CompactSpace W] [Nonempty W] :
    ConvergesInGHSpace F l W = Tendsto (fun t ↦ toGHSpace (F t)) l (𝓝 (toGHSpace W)) := rfl

/-- Equivalence unfolding of `GromovHausdorff.ConvergesInGHSpace`. -/
@[simp, grind =] lemma convergesInGHSpace_iff {T : Type*} {F : T → Type*} [∀ t, MetricSpace (F t)]
    [∀ t, CompactSpace (F t)] [∀ t, Nonempty (F t)] {l : Filter T}
    {W : Type*} [MetricSpace W] [CompactSpace W] [Nonempty W] :
    ConvergesInGHSpace F l W ↔ Tendsto (fun t ↦ toGHSpace (F t)) l (𝓝 (toGHSpace W)) := Iff.rfl

/-- Characterization of `GromovHausdorff.ConvergesInGHSpace` via $d_{\mathrm{GH}}(F_t, W) \to 0$. -/
theorem convergesInGHSpace_iff_tendsto_ghDist_zero {T : Type*} {F : T → Type*}
    [∀ t, MetricSpace (F t)] [∀ t, CompactSpace (F t)] [∀ t, Nonempty (F t)] {l : Filter T}
    {W : Type*} [MetricSpace W] [CompactSpace W] [Nonempty W] :
    ConvergesInGHSpace F l W ↔ Tendsto (fun t ↦ ghDist (F t) W) l (𝓝 0) :=
  tendsto_iff_dist_tendsto_zero

/-- Every constant family of nonempty compact metric spaces converges to itself in `GHSpace`. -/
theorem convergesInGHSpace_const {T : Type*} (l : Filter T) (W : Type*) [MetricSpace W]
    [CompactSpace W] [Nonempty W] : ConvergesInGHSpace (fun _ : T ↦ W) l W := tendsto_const_nhds

/-- Pulling back `ConvergesInGHSpace` along a filter-tending map `φ : T₁ → T₂`. -/
lemma ConvergesInGHSpace.comp_tendsto {T₁ T₂ : Type*} {F : T₂ → Type*}
    [∀ t, MetricSpace (F t)] [∀ t, CompactSpace (F t)] [∀ t, Nonempty (F t)]
    {l₁ : Filter T₁} {l₂ : Filter T₂} {W : Type*} [MetricSpace W] [CompactSpace W] [Nonempty W]
    (h : ConvergesInGHSpace F l₂ W) {φ : T₁ → T₂} (hφ : Tendsto φ l₁ l₂) :
    ConvergesInGHSpace (fun s ↦ F (φ s)) l₁ W := h.comp hφ

/-- Transporting a `GHSpace` limit along a right-hand isometry equivalence `e : W₁ ≃ᵢ W₂`. -/
lemma ConvergesInGHSpace.congr_right {T : Type*} {F : T → Type*} [∀ t, MetricSpace (F t)]
    [∀ t, CompactSpace (F t)] [∀ t, Nonempty (F t)] {l : Filter T}
    {W₁ W₂ : Type*} [MetricSpace W₁] [CompactSpace W₁] [Nonempty W₁]
    [MetricSpace W₂] [CompactSpace W₂] [Nonempty W₂]
    (e : W₁ ≃ᵢ W₂) (h : ConvergesInGHSpace F l W₁) : ConvergesInGHSpace F l W₂ := by
  rwa [convergesInGHSpace_iff, ← toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨e⟩]

/-- Positive metric rescaling preserves `GromovHausdorff.ConvergesInGHSpace`. -/
theorem ConvergesInGHSpace.withScaledDist {T : Type*} {F : T → Type*} [∀ t, MetricSpace (F t)]
    [∀ t, CompactSpace (F t)] [∀ t, Nonempty (F t)] {l : Filter T}
    {W : Type*} [MetricSpace W] [CompactSpace W] [Nonempty W]
    (s : ℝ) [Fact (0 < s)] (h : ConvergesInGHSpace F l W) :
    ConvergesInGHSpace (fun t ↦ WithScaledDist s (F t)) l (WithScaledDist s W) := by
  rw [convergesInGHSpace_iff_tendsto_ghDist_zero] at h ⊢
  simpa [ghDist_withScaledDist] using h.const_mul s

/-- Isometric uniqueness of Polish `GHSpace` limits for eventually isometric families. -/
theorem isometryEquiv_of_convergesInGHSpace_eventually {T : Type*} {l : Filter T} [l.NeBot]
    {F₁ : T → Type*} [∀ t, MetricSpace (F₁ t)] [∀ t, CompactSpace (F₁ t)] [∀ t, Nonempty (F₁ t)]
    {F₂ : T → Type*} [∀ t, MetricSpace (F₂ t)] [∀ t, CompactSpace (F₂ t)] [∀ t, Nonempty (F₂ t)]
    {W₁ W₂ : Type*} [MetricSpace W₁] [CompactSpace W₁] [Nonempty W₁]
    [MetricSpace W₂] [CompactSpace W₂] [Nonempty W₂]
    (h₁ : ConvergesInGHSpace F₁ l W₁) (h₂ : ConvergesInGHSpace F₂ l W₂)
    (hisom : ∀ᶠ t in l, Nonempty (F₁ t ≃ᵢ F₂ t)) : Nonempty (W₁ ≃ᵢ W₂) :=
  toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp (tendsto_nhds_unique
    (h₁.congr' (hisom.mono fun _ ht ↦ toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ht)) h₂)

/-- **Uniqueness of Polish `GHSpace` Limits**: if $(F_t)_{t \in T}$ converges in `GHSpace` along a
nontrivial filter $l$ to both $W_1$ and $W_2$, then $W_1 \simeq_{\mathrm{iso}} W_2$. -/
theorem isometryEquiv_of_convergesInGHSpace {T : Type*} {l : Filter T} [l.NeBot]
    {F : T → Type*} [∀ t, MetricSpace (F t)] [∀ t, CompactSpace (F t)] [∀ t, Nonempty (F t)]
    {W₁ W₂ : Type*} [MetricSpace W₁] [CompactSpace W₁] [Nonempty W₁]
    [MetricSpace W₂] [CompactSpace W₂] [Nonempty W₂]
    (h₁ : ConvergesInGHSpace F l W₁) (h₂ : ConvergesInGHSpace F l W₂) : Nonempty (W₁ ≃ᵢ W₂) :=
  isometryEquiv_of_convergesInGHSpace_eventually h₁ h₂
    (Eventually.of_forall fun _ ↦ ⟨IsometryEquiv.refl _⟩)
end PolishGHSpace
end GromovHausdorff

/-! ### Orbit-Specialization Closedness and Hausdorff Coarse Moduli Descent -/
namespace MulAction

/-- **Orbit-Specialization Closedness from Gromov–Hausdorff Continuity**: if $G$ acts on $U$
carrying nonempty compact metric fibers $(F_u)_{u \in U}$ with $u \mapsto [F_u]_{\mathrm{GH}}$
continuous and $u' \in G \cdot u \iff F_u \simeq_{\mathrm{iso}} F_{u'}$, then the $G$-action on $U$
is orbit-specialization closed (`MulAction.IsOrbitSpecializationClosed G U`). -/
theorem isOrbitSpecializationClosed_of_gh_continuity {G U : Type*} [Group G] [MulAction G U]
    [TopologicalSpace U] {F : U → Type*} [∀ u, MetricSpace (F u)] [∀ u, CompactSpace (F u)]
    [∀ u, Nonempty (F u)]
    (hcont : Continuous (fun u : U ↦ GromovHausdorff.toGHSpace (F u)))
    (horb : ∀ u u' : U, u' ∈ orbit G u ↔ Nonempty (F u ≃ᵢ F u')) :
    IsOrbitSpecializationClosed G U := by
  rw [isOrbitSpecializationClosed_iff]
  have heq : {p : U × U | (orbitRel G U).r p.1 p.2} =
      {p : U × U | GromovHausdorff.toGHSpace (F p.1) = GromovHausdorff.toGHSpace (F p.2)} := by
    ext ⟨u₁, u₂⟩; simp only [Set.mem_ofPred_eq, orbitRel_apply, horb u₂ u₁,
      GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv]
    exact ⟨fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩⟩
  rw [heq]; exact isClosed_eq (hcont.comp continuous_fst) (hcont.comp continuous_snd)

/-- Filter-limit orbit uniqueness under GH continuity and orbit-to-isometry rigidity. -/
theorem orbitRel_of_tendsto_of_gh_continuity {G U T : Type*} [Group G] [MulAction G U]
    [TopologicalSpace U] {F : U → Type*} [∀ u, MetricSpace (F u)] [∀ u, CompactSpace (F u)]
    [∀ u, Nonempty (F u)]
    (hcont : Continuous (fun u : U ↦ GromovHausdorff.toGHSpace (F u)))
    (horb : ∀ u u' : U, u' ∈ orbit G u ↔ Nonempty (F u ≃ᵢ F u'))
    {l : Filter T} [l.NeBot] {u₁ u₂ : T → U} {x₁ x₂ : U}
    (hx₁ : Tendsto u₁ l (𝓝 x₁)) (hx₂ : Tendsto u₂ l (𝓝 x₂))
    (hrel : ∀ᶠ t in l, ∃ g : G, g • u₂ t = u₁ t) : ∃ g : G, g • x₂ = x₁ :=
  orbitRel_of_tendsto_of_isOrbitSpecializationClosed
    (isOrbitSpecializationClosed_of_gh_continuity hcont horb) hx₁ hx₂ hrel

/-- **Hausdorff Coarse Moduli Descent from Gromov–Hausdorff Continuity**: if $q : U \to M$ is an
open geometric quotient for $G \curvearrowright U$ carrying nonempty compact metric fibers
$(F_u)_{u \in U}$ with $u \mapsto [F_u]_{\mathrm{GH}}$ continuous and
$u' \in G \cdot u \iff F_u \simeq_{\mathrm{iso}} F_{u'}$, then $M$ is Hausdorff (`T2Space M`). -/
theorem IsGeometricQuotient.t2Space_of_gh_continuity {G U M : Type*} [Group G] [MulAction G U]
    [TopologicalSpace U] [TopologicalSpace M] {q : U → M}
    (hq : PaperLib.MulAction.IsGeometricQuotient G q) (hop : IsOpenMap q)
    {F : U → Type*} [∀ u, MetricSpace (F u)] [∀ u, CompactSpace (F u)] [∀ u, Nonempty (F u)]
    (hcont : Continuous (fun u : U ↦ GromovHausdorff.toGHSpace (F u)))
    (horb : ∀ u u' : U, u' ∈ orbit G u ↔ Nonempty (F u ≃ᵢ F u')) : T2Space M :=
  MulAction.IsGeometricQuotient.t2Space_of_isOpenMap_of_isOrbitSpecializationClosed hq hop
    (isOrbitSpecializationClosed_of_gh_continuity hcont horb)
end MulAction

/-! ### Nontrivial Positive and Negative Witnesses -/
namespace GromovHausdorff
section Witnesses
open scoped Metric

/-- Positivity witness `0 < (2 : ℝ)` for scale-`2` metric rescalings. -/
scoped instance instFactTwoPosReal : Fact (0 < (2 : ℝ)) := ⟨two_pos⟩

/-- Positivity witness for the shrinking scale sequence $1 + (k + 1)^{-1}$. -/
scoped instance instFactOneAddInvPos (k : ℕ) : Fact (0 < 1 + 1 / ((k : ℝ) + 1)) := ⟨by positivity⟩

/-- Isometric equivalence `WithScaledDist 2 (Icc (0 : ℝ) 1) ≃ᵢ Icc (0 : ℝ) 2` ($x \mapsto 2x$). -/
noncomputable def withScaledDistTwoIccOneEquiv :
    WithScaledDist 2 (Icc (0 : ℝ) 1) ≃ᵢ Icc (0 : ℝ) 2 where
  toEquiv :=
    { toFun := fun x ↦ ⟨2 * (ofWithScaledDist x).1,
        by linarith [(ofWithScaledDist x).2.1], by linarith [(ofWithScaledDist x).2.2]⟩
      invFun := fun y ↦ toWithScaledDist ⟨y.1 / 2, by linarith [y.2.1], by linarith [y.2.2]⟩
      left_inv := fun x ↦ by ext; dsimp; ring
      right_inv := fun y ↦ by ext; dsimp; ring }
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    change |(2 : ℝ) * (ofWithScaledDist x).1 - 2 * (ofWithScaledDist y).1| =
      2 * |(ofWithScaledDist x).1 - (ofWithScaledDist y).1|
    rw [← mul_sub, abs_mul, abs_of_pos two_pos]

private lemma le_of_isometryEquiv_withScaledDist_icc (a b : ℝ) [Fact (0 < a)] [Fact (0 < b)]
    (φ : WithScaledDist a (Icc (0 : ℝ) 1) ≃ᵢ WithScaledDist b (Icc (0 : ℝ) 1)) : a ≤ b := by
  have hb : 0 ≤ b := (Fact.out : 0 < b).le
  let p₀ : WithScaledDist a (Icc (0 : ℝ) 1) := toWithScaledDist ⟨0, le_rfl, zero_le_one⟩
  let p₁ : WithScaledDist a (Icc (0 : ℝ) 1) := toWithScaledDist ⟨1, zero_le_one, le_rfl⟩
  have hd_a : dist p₀ p₁ = a := by rw [dist_withScaledDist]; change a * |(0 : ℝ) - 1| = a; norm_num
  have hd_b : dist (φ p₀) (φ p₁) ≤ b := by
    rw [dist_withScaledDist]
    have hsub : dist (ofWithScaledDist (φ p₀)) (ofWithScaledDist (φ p₁)) ≤ 1 := by
      change |(ofWithScaledDist (φ p₀)).1 - (ofWithScaledDist (φ p₁)).1| ≤ 1
      exact abs_le.2 ⟨by linarith [(ofWithScaledDist (φ p₀)).2.1, (ofWithScaledDist (φ p₁)).2.2],
        by linarith [(ofWithScaledDist (φ p₀)).2.2, (ofWithScaledDist (φ p₁)).2.1]⟩
    simpa using mul_le_mul_of_nonneg_left hsub hb
  rw [φ.dist_eq p₀ p₁, hd_a] at hd_b; exact hd_b

/-- Positive rescalings of $[0, 1]$ are isometric if and only if their scale factors coincide. -/
theorem nonempty_isometryEquiv_withScaledDist_icc_iff (s₁ s₂ : ℝ) [Fact (0 < s₁)] [Fact (0 < s₂)] :
    Nonempty (WithScaledDist s₁ (Icc (0 : ℝ) 1) ≃ᵢ WithScaledDist s₂ (Icc (0 : ℝ) 1)) ↔
      s₁ = s₂ := by
  refine ⟨fun ⟨e⟩ ↦ le_antisymm (le_of_isometryEquiv_withScaledDist_icc s₁ s₂ e)
    (le_of_isometryEquiv_withScaledDist_icc s₂ s₁ e.symm), fun h ↦ ?_⟩
  subst h; exact ⟨IsometryEquiv.refl _⟩

/-- `[Nontrivial]` separation witness: $[0, 1]$ and $[0, 2]$ are not isometric. -/
theorem not_nonempty_isometryEquiv_icc_one_two :
    ¬ Nonempty (Icc (0 : ℝ) 1 ≃ᵢ Icc (0 : ℝ) 2) := by
  rintro ⟨e⟩
  have h12 : Nonempty (WithScaledDist 1 (Icc (0 : ℝ) 1) ≃ᵢ WithScaledDist 2 (Icc (0 : ℝ) 1)) :=
    ⟨(withScaledDistOneIsometryEquiv _).trans (e.trans withScaledDistTwoIccOneEquiv.symm)⟩
  have heq := (nonempty_isometryEquiv_withScaledDist_icc_iff 1 2).mp h12; norm_num at heq

/-- `[Nontrivial]` positive witness: `WithScaledDist (1 + 1 / (k + 1)) [0, 1]` converges in
`GHSpace` to `[0, 1]`. -/
theorem convergesInGHSpace_withScaledDist_icc_inv :
    ConvergesInGHSpace
      (fun k : ℕ ↦ WithScaledDist (1 + 1 / ((k : ℝ) + 1)) (Icc (0 : ℝ) 1))
      atTop (Icc (0 : ℝ) 1) := by
  rw [convergesInGHSpace_iff_tendsto_ghDist_zero]
  have h0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1)) *
      diam (univ : Set (Icc (0 : ℝ) 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)).mul_const
      (diam (univ : Set (Icc (0 : ℝ) 1)))
  refine squeeze_zero (fun _ ↦ by rw [ghDist]; exact dist_nonneg) (fun k ↦ ?_) h0
  have heq1 : toGHSpace (Icc (0 : ℝ) 1) = toGHSpace (WithScaledDist 1 (Icc (0 : ℝ) 1)) :=
    toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨(withScaledDistOneIsometryEquiv _).symm⟩
  have hgh : ghDist (WithScaledDist (1 + 1 / ((k : ℝ) + 1)) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) =
      ghDist (WithScaledDist (1 + 1 / ((k : ℝ) + 1)) (Icc (0 : ℝ) 1))
        (WithScaledDist 1 (Icc (0 : ℝ) 1)) := by simp only [ghDist, heq1]
  rw [hgh]
  refine (ghDist_withScaledDist_le (1 + 1 / ((k : ℝ) + 1)) 1 (Icc (0 : ℝ) 1)).trans ?_
  rw [add_sub_cancel_left, abs_of_nonneg (by positivity : 0 ≤ 1 / ((k : ℝ) + 1))]

/-- `[Nontrivial]` negative witness: the constant family $[0, 1]$ does not converge to $[0, 2]$. -/
theorem not_convergesInGHSpace_icc_one_two :
    ¬ ConvergesInGHSpace (fun _ : ℕ ↦ Icc (0 : ℝ) 1) atTop (Icc (0 : ℝ) 2) :=
  fun h ↦ not_nonempty_isometryEquiv_icc_one_two
    (isometryEquiv_of_convergesInGHSpace (convergesInGHSpace_const atTop (Icc (0 : ℝ) 1)) h)

/-- `[Nontrivial]` positive witness for `IsTangentConeAlong` on $(\mathbb{R}, 0)$ along $2^{-k}$. -/
theorem isTangentConeAlong_real_halves :
    IsTangentConeAlong ℝ (0 : ℝ) (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) (fun _ ↦ by positivity) ℝ 0 :=
  isTangentConeAlong_normedSpace ℝ 0 (fun _ ↦ by positivity)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))

/-- `[Nontrivial]` positive witness for `IsMetricTangentCone` on $(\mathbb{R}, 0)$. -/
theorem isMetricTangentCone_real_zero : IsMetricTangentCone ℝ (0 : ℝ) ℝ 0 :=
  isMetricTangentCone_normedSpace ℝ 0

/-- `[Nontrivial]` negative witness: $([0, 1], 0)$ is not a tangent cone of $(\mathbb{R}, 0)$. -/
theorem not_isMetricTangentCone_real_icc :
    ¬ IsMetricTangentCone ℝ (0 : ℝ) (Icc (0 : ℝ) 1) ⟨0, le_rfl, zero_le_one⟩ := by
  rintro ⟨r, hr, hcone⟩
  obtain ⟨φ, -⟩ := exists_isometryEquiv_of_isTangentConeAlong
    (isTangentConeAlong_normedSpace ℝ 0 hr hcone.tendsto_zero) hcone
  have hd : dist (φ 0) (φ 2) = 2 := by rw [φ.dist_eq, Real.dist_eq]; norm_num
  have hle : dist (φ 0) (φ 2) ≤ 1 := by
    change |(φ 0).1 - (φ 2).1| ≤ 1
    exact abs_le.2 ⟨by linarith [(φ 0).2.1, (φ 2).2.2], by linarith [(φ 0).2.2, (φ 2).2.1]⟩
  linarith

/-- `[Nontrivial]` negative witness: $(\mathbb{R}, 0)$ is not a tangent cone of $([0, 1], 0)$. -/
theorem not_isMetricTangentCone_icc_zero_real :
    ¬ IsMetricTangentCone (Icc (0 : ℝ) 1) ⟨0, le_rfl, zero_le_one⟩ ℝ 0 := by
  rintro ⟨r, hr, -, hgh⟩
  let _ : ∀ k, Fact (0 < (r k)⁻¹) := fun k ↦ ⟨inv_pos.mpr (hr k)⟩
  obtain ⟨k, f, happrox⟩ := ((tendstoPointedGH_iff.mp hgh) 2 two_pos (1 / 4) (by norm_num)).exists
  obtain ⟨hf0, hdis, hsurj⟩ := isPointedGHApprox_iff.mp happrox
  obtain ⟨xp, hxp_ball, hxp_ap⟩ := hsurj 1 (by rw [mem_closedBall, Real.dist_eq]; norm_num)
  obtain ⟨xm, hxm_ball, hxm_ap⟩ := hsurj (-1) (by rw [mem_closedBall, Real.dist_eq]; norm_num)
  let o₀ : WithScaledDist (r k)⁻¹ (Icc (0 : ℝ) 1) := toWithScaledDist ⟨0, le_rfl, zero_le_one⟩
  have ho₀_ball : o₀ ∈ closedBall o₀ 2 := mem_closedBall_self zero_le_two
  have hdp := abs_lt.1 (hdis xp hxp_ball o₀ ho₀_ball)
  have hdm := abs_lt.1 (hdis xm hxm_ball o₀ ho₀_ball)
  have hd_pm := abs_lt.1 (hdis xp hxp_ball xm hxm_ball)
  rw [hf0] at hdp hdm; rw [Real.dist_eq] at hxp_ap hxm_ap hdp hdm hd_pm
  have hlin : dist xp xm = |dist xp o₀ - dist xm o₀| := by
    have h0 : ∀ z : WithScaledDist (r k)⁻¹ (Icc (0 : ℝ) 1),
        dist z o₀ = (r k)⁻¹ * (ofWithScaledDist z).1 := fun z ↦ by
      rw [dist_withScaledDist]; change (r k)⁻¹ * |(ofWithScaledDist z).1 - 0| = _
      rw [sub_zero, abs_of_nonneg (ofWithScaledDist z).2.1]
    rw [h0 xp, h0 xm, dist_withScaledDist, ← mul_sub, abs_mul,
      abs_of_nonneg (inv_pos.mpr (hr k)).le]; rfl
  have hap1 := abs_lt.1 hxp_ap; have hap2 := abs_lt.1 hxm_ap
  rw [abs_of_pos (by linarith : 0 < f xp - 0)] at hdp
  rw [abs_of_neg (by linarith : f xm - 0 < 0)] at hdm
  rw [abs_of_pos (by linarith : 0 < f xp - f xm), hlin] at hd_pm
  linarith [(abs_lt.2 ⟨by linarith, by linarith⟩ : |dist xp o₀ - dist xm o₀| < 1)]
end Witnesses
end GromovHausdorff

namespace MulAction
section Witnesses
attribute [local instance] zmodTwoSignMulAction

/-- Positivity witness `0 < |u| + 1` for the scale family on $\mathbb{R}$. -/
scoped instance instFactAbsAddOnePos (u : ℝ) : Fact (0 < |u| + 1) := ⟨by positivity⟩

private lemma zmodTwoSign_orbit_iff_isometryEquiv (u u' : ℝ) :
    u' ∈ orbit (Multiplicative (ZMod 2)) u ↔
      Nonempty (Metric.WithScaledDist (|u| + 1) (Set.Icc (0 : ℝ) 1) ≃ᵢ
        Metric.WithScaledDist (|u'| + 1) (Set.Icc (0 : ℝ) 1)) := by
  rw [GromovHausdorff.nonempty_isometryEquiv_withScaledDist_icc_iff, mem_orbit_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨g, rfl⟩; change |u| + 1 = |zmodTwoSignAct g u| + 1; rw [zmodTwoSignAct_apply]
    split_ifs <;> simp
  · rcases abs_eq_abs.mp (by linarith : |u| = |u'|) with rfl | hneg
    · exact ⟨1, one_smul _ _⟩
    · refine ⟨Multiplicative.ofAdd 1, ?_⟩; change zmodTwoSignAct (Multiplicative.ofAdd 1) u = u'
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [zmodTwoSignAct_apply, h10, hneg]

/-- `[Nontrivial]` witness: `MulAction.isOrbitSpecializationClosed_of_gh_continuity` and
`MulAction.IsGeometricQuotient.t2Space_of_gh_continuity` certify orbit-specialization
closedness and Hausdorff ($T_2$) quotient separation of $\mathbb{R} / (\mathbb{Z}/2\mathbb{Z})$
via the scaled interval family $[0, 1]_{|u| + 1}$. -/
theorem isOrbitSpecializationClosed_and_t2Space_quotient_zmodTwoSign_gh :
    IsOrbitSpecializationClosed (Multiplicative (ZMod 2)) ℝ ∧
      T2Space (orbitRel.Quotient (Multiplicative (ZMod 2)) ℝ) := by
  have hcont := GromovHausdorff.continuous_toGHSpace_withScaledDist (fun u : ℝ ↦ |u| + 1)
    (continuous_abs.add continuous_const) (Set.Icc (0 : ℝ) 1)
  have : ContinuousConstSMul (Multiplicative (ZMod 2)) ℝ := ⟨fun g ↦ by
    have hfun : (fun x : ℝ ↦ g • x) =
        fun x : ℝ ↦ if Multiplicative.toAdd g = 0 then x else -x := by
      ext x; exact zmodTwoSignAct_apply g x
    rw [hfun]; split_ifs; exacts [continuous_id, continuous_neg]⟩
  exact ⟨isOrbitSpecializationClosed_of_gh_continuity
      (F := fun u : ℝ ↦ Metric.WithScaledDist (|u| + 1) (Set.Icc (0 : ℝ) 1))
      hcont zmodTwoSign_orbit_iff_isometryEquiv,
    IsGeometricQuotient.t2Space_of_gh_continuity PaperLib.MulAction.isGeometricQuotient_quotientMk
      isOpenMap_quotient_mk'_mul
      (F := fun u : ℝ ↦ Metric.WithScaledDist (|u| + 1) (Set.Icc (0 : ℝ) 1))
      hcont zmodTwoSign_orbit_iff_isometryEquiv⟩
end Witnesses
end MulAction
