module

public import PaperLib.Geometry.Riemannian.BonnetMyers
public import TauCeti.Geometry.Manifold.Riemannian.Circle
public import TauCeti.Geometry.Manifold.Riemannian.GeometricStructure.Basic
public import TauCeti.Geometry.Manifold.Riemannian.PositiveScalarCurvature.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import PaperLib.Geometry.GeometricFlowsMinMax.RicciDeTurck
import Mathlib.Topology.Covering.Quotient
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Geometry.Manifold.DeRham.Map
import TauCeti.Geometry.Manifold.DeRham.Sphere
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Compact
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Action
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod

/-!
# Hamilton's Positive-Ricci 3-Manifold Theorem and Curvature Pinching

Canonical curvature pinching predicates (`HasPositiveRicciCurvature`, `IsStrictQuarterPinched`)
and smooth spherical space forms (`IsSmoothSphericalSpaceForm`) on smooth Riemannian manifolds,
their structural consequences, base-case witnesses and hypothesis-sharpness counterexamples
(`Sⁿ`, `Sⁿ(r)`, `S² × S¹`, `S² × S²`, `ℝ³`), a complete Ricci-flow proof of Hamilton's 1982
positive-Ricci 3-manifold theorem (via `RicciDeTurck` and `FlowExtension`), and its standard
corollaries for positive Ricci curvature and 3-dimensional strict quarter-pinching.

The general-dimension (`n ≥ 4`) Brendle–Schoen differentiable `1/4`-pinched sphere theorem is not
formalised in this module, though `IsStrictQuarterPinched` and the sharpness counterexample
`S² × S²` are stated in general dimension and the 3-dimensional case follows from Hamilton's
theorem.

## Main declarations

* Curvature pinching predicates & spherical space-form structural consequences:
  `HasPositiveRicciCurvature`, `IsStrictQuarterPinched`, `IsSmoothSphericalSpaceForm`,
  `exists_isConstantCurvatureTensor`, `exists_hasPositiveScalarCurvature`, `compactSpace`,
  `hasGeometricStructure_spherical`, `nonempty_diffeomorph_sphere`, `finite_fundamentalGroup`.
* Base-case witnesses & sharpness counterexamples: `Sⁿ`, `S³`, `Sⁿ(r)`, `S³(r)`,
  `S² × S¹` (sharpness of strict `Ric > 0`), `S² × S²` (sharpness of `dim = 3` and of strict
  `1/4`-pinching via `H²_dR`), and `ℝ³` (sharpness of compactness).
* Hamilton's 1982 Positive-Ricci 3-Manifold Theorem & corollaries:
  `hamilton_positive_ricci_three_manifold`,
  `hamilton_positive_ricci_hasGeometricStructure_spherical`,
  `hamilton_positive_ricci_diffeomorph_sphere_three`,
  `hamilton_positive_ricci_exists_isConstantCurvatureTensor`,
  `hamilton_positive_ricci_exists_hasPositiveScalarCurvature`,
  `hamilton_positive_ricci_finite_fundamentalGroup`.
* 3-Dimensional strict quarter-pinching corollaries (from Hamilton's theorem):
  `strict_quarter_pinched_three_manifold`,
  `strict_quarter_pinched_hasGeometricStructure_spherical`,
  `strict_quarter_pinched_diffeomorph_sphere_three`,
  `strict_quarter_pinched_exists_isConstantCurvatureTensor`,
  `strict_quarter_pinched_exists_hasPositiveScalarCurvature`,
  `strict_quarter_pinched_finite_fundamentalGroup`,
  `global_quarter_pinched_diffeomorph_sphere_three`.
-/

public noncomputable section

open Bundle CovariantDerivative Function Manifold Metric Module Set
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

open scoped TauCeti.WithMetric

namespace TauCeti.Manifold

/-! ### 1. Curvature Pinching Predicates -/

section CurvaturePredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- `(M, g)` has strictly positive Ricci curvature: `Ric_x(v, v) > 0` for all `x` and `v ≠ 0`. -/
def HasPositiveRicciCurvature : Prop :=
  ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < (leviCivitaConnection I M).ricciTensor x v v

@[grind =]
theorem hasPositiveRicciCurvature_iff :
    HasPositiveRicciCurvature I M ↔
      ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < (leviCivitaConnection I M).ricciTensor x v v :=
  Iff.rfl

/-- Strictly positive Ricci curvature in dimension `≥ 1` implies positive scalar curvature. -/
theorem HasPositiveRicciCurvature.hasPositiveScalarCurvature
    (hRic : HasPositiveRicciCurvature I M) (hn : 1 ≤ finrank ℝ E) (x : M) :
    0 < (leviCivitaConnection I M).scalarCurvature x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [(leviCivitaConnection I M).scalarCurvature_eq_sum x b]
  have hfin : 0 < finrank ℝ (TangentSpace I x) := by rw [finrank_tangentSpace]; omega
  refine Finset.sum_pos (fun i _ ↦ hRic x (b i) fun h0 ↦ ?_)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hfin))
  have hnorm := b.orthonormal.1 i
  rw [h0, norm_zero] at hnorm
  norm_num at hnorm

/-- Constant positive sectional curvature `k > 0` in dimension `≥ 2` implies `Ric > 0`. -/
theorem _root_.CovariantDerivative.HasConstantSectionalCurvature.hasPositiveRicciCurvature
    {k : ℝ}
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) k)
    (hk : 0 < k) (hn : 2 ≤ finrank ℝ E) :
    HasPositiveRicciCurvature I M := by
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro x v hv
  exact (leviCivitaConnection I M).ricciTensor_pos_of_sectionalCurvature_pos
    (isMetricCompatible_leviCivitaConnection I) hn hv
    (fun u huv ↦ by rw [(hK.hasSectionalCurvatureAt x).sectionalCurvature_eq u v huv]; exact hk)

variable (I M) in
/-- `(M, g)` is **pointwise strictly quarter-pinched** if every tangent 2-plane has `K > 0` and
any two tangent 2-planes at the same point satisfy `K(x; u₂, v₂) < 4 * K(x; u₁, v₁)`. -/
def IsStrictQuarterPinched : Prop :=
  ∀ (x : M),
    (∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      0 < (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v) ∧
    (∀ u₁ v₁ u₂ v₂ : TangentSpace I x,
      LinearIndependent ℝ ![u₁, v₁] → LinearIndependent ℝ ![u₂, v₂] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u₂ v₂ <
      4 * (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u₁ v₁)

@[grind =]
theorem isStrictQuarterPinched_iff :
    IsStrictQuarterPinched I M ↔
      ∀ (x : M),
        (∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
          0 < (leviCivitaConnection I M).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I) x u v) ∧
        (∀ u₁ v₁ u₂ v₂ : TangentSpace I x,
          LinearIndependent ℝ ![u₁, v₁] → LinearIndependent ℝ ![u₂, v₂] →
          (leviCivitaConnection I M).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I) x u₂ v₂ <
          4 * (leviCivitaConnection I M).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I) x u₁ v₁) :=
  Iff.rfl

/-- Pointwise bounds `κ(x) / 4 < K(x, σ) ≤ κ(x)` (`κ(x) > 0`) imply `IsStrictQuarterPinched`. -/
theorem isStrictQuarterPinched_of_pointwise_bounds
    (h : ∀ x : M, ∃ κ : ℝ, 0 < κ ∧
      ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
        κ / 4 < (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u v ∧
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u v ≤ κ) :
    IsStrictQuarterPinched I M := by
  intro x
  obtain ⟨κ, hκ, hx⟩ := h x
  exact ⟨fun u v huv ↦ by linarith [(hx u v huv).1],
    fun u₁ v₁ u₂ v₂ h₁ h₂ ↦ by linarith [(hx u₁ v₁ h₁).1, (hx u₂ v₂ h₂).2]⟩

/-- Global bounds `κ / 4 < K ≤ κ` (`κ > 0`) imply `IsStrictQuarterPinched`. -/
theorem isStrictQuarterPinched_of_global_bounds
    {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      κ / 4 < (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ∧
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ κ) :
    IsStrictQuarterPinched I M :=
  isStrictQuarterPinched_of_pointwise_bounds fun x ↦ ⟨κ, hκ, h x⟩

/-- Constant positive sectional curvature `k > 0` implies `IsStrictQuarterPinched`. -/
theorem _root_.CovariantDerivative.HasConstantSectionalCurvature.isStrictQuarterPinched
    {k : ℝ}
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) k)
    (hk : 0 < k) :
    IsStrictQuarterPinched I M := by
  intro x
  have hx := hK.hasSectionalCurvatureAt x
  exact ⟨fun u v huv ↦ by rw [hx.sectionalCurvature_eq u v huv]; exact hk,
    fun u₁ v₁ u₂ v₂ h₁ h₂ ↦ by
      rw [hx.sectionalCurvature_eq u₁ v₁ h₁, hx.sectionalCurvature_eq u₂ v₂ h₂]; linarith⟩

/-- Pointwise strict quarter-pinching in dimension `≥ 2` implies strictly positive Ricci. -/
theorem IsStrictQuarterPinched.hasPositiveRicciCurvature
    (hpinch : IsStrictQuarterPinched I M) (hn : 2 ≤ finrank ℝ E) :
    HasPositiveRicciCurvature I M := by
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro x v hv
  exact (leviCivitaConnection I M).ricciTensor_pos_of_sectionalCurvature_pos
    (isMetricCompatible_leviCivitaConnection I) hn hv (fun u huv ↦ (hpinch x).1 u v huv)

end CurvaturePredicates

/-! ### 2. Smooth Spherical Space Forms and Structural Consequences -/

section SmoothSphericalSpaceForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable (I M) in
/-- A smooth manifold `M` is a **smooth spherical space form** of dimension `n` if it carries a
smooth Riemannian metric `g` of constant curvature `1`, a finite subgroup `Γ ≤ Isom(Sⁿ)` acting
freely on `Sⁿ`, and a surjective Riemannian covering `p : Sⁿ → M` with fibers equal to the
`Γ`-orbits. -/
def IsSmoothSphericalSpaceForm (n : ℕ) : Prop :=
  ∃ (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (Γ : Subgroup (Isom (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))
    (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → M),
    g.IsConstantCurvatureTensor 1 ∧ Finite Γ ∧
    IsCancelSMul Γ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
    IsCoveringMap p ∧ Surjective p ∧
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
      IsLocalRiemannianIsometry (𝓡 n) I p) ∧
    (∀ x y, p x = p y ↔
      MulAction.orbitRel Γ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x y)

/-- Explicit unfolding of `IsSmoothSphericalSpaceForm`. -/
theorem isSmoothSphericalSpaceForm_iff (n : ℕ) :
    IsSmoothSphericalSpaceForm I M n ↔
      ∃ (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
        (Γ : Subgroup (Isom (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))
        (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → M),
        g.IsConstantCurvatureTensor 1 ∧ Finite Γ ∧
        IsCancelSMul Γ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
        IsCoveringMap p ∧ Surjective p ∧
        (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
          IsLocalRiemannianIsometry (𝓡 n) I p) ∧
        (∀ x y, p x = p y ↔
          MulAction.orbitRel Γ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x y) :=
  Iff.rfl

/-- Pulling back along a smooth diffeomorphism preserves `IsSmoothSphericalSpaceForm`. -/
theorem IsSmoothSphericalSpaceForm.of_diffeomorph
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
    {n : ℕ} (h : IsSmoothSphericalSpaceForm J N n) (Φ : M ≃ₘ^∞⟮I, J⟯ N) :
    IsSmoothSphericalSpaceForm I M n := by
  obtain ⟨g, Γ, p, hg, hΓfin, hcancel, hcov, hsurj, hisom, hfib⟩ := h
  have hΦsmooth : ContMDiff I J (∞ + 1) Φ := by simpa using Φ.contMDiff
  have hΦinv : ∀ x, (mfderiv I J Φ x).IsInvertible := fun x ↦ Φ.isInvertible_mfderiv (by simp)
  let g' : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    g.pullback Φ hΦsmooth fun x ↦ (hΦinv x).injective
  have hΦisom :
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
      let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.toRiemannianMetric⟩
      IsLocalRiemannianIsometry I J Φ :=
    g.isLocalRiemannianIsometry_pullback_of_isInvertible hΦsmooth hΦinv
  have hΦsymm_isom :
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
      let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.toRiemannianMetric⟩
      IsLocalRiemannianIsometry J I Φ.symm := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.toRiemannianMetric⟩
    refine ⟨Φ.symm.contMDiff, fun y ↦ Φ.symm.isInvertible_mfderiv (by simp), fun y ↦ ?_⟩
    rcases Φ.surjective y with ⟨x, hxy⟩; change Φ x = y at hxy; subst hxy
    intro v w
    have hcomp (u : TangentSpace J (Φ x)) :
        mfderiv I J Φ x (mfderiv J I Φ.symm (Φ x) u) = u := by
      have h1 := mfderiv_comp (Φ x)
        ((Φ.contMDiff.mdifferentiable (by simp)) (Φ.symm (Φ x)))
        ((Φ.symm.contMDiff.mdifferentiable (by simp)) (Φ x))
      rw [Φ.symm_apply_apply, show Φ ∘ Φ.symm = id from funext Φ.apply_symm_apply,
        mfderiv_id] at h1
      exact (DFunLike.congr_fun h1 u).symm
    have hinner := hΦisom.inner_mfderiv x
      (show TangentSpace I x from mfderiv J I Φ.symm (Φ x) v)
      (show TangentSpace I x from mfderiv J I Φ.symm (Φ x) w)
    rw [hcomp v, hcomp w] at hinner
    change g'.inner (Φ.symm (Φ x)) _ _ = g.inner (Φ x) v w
    rw [Φ.symm_apply_apply]; exact hinner.symm
  have hg' : g'.IsConstantCurvatureTensor 1 := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.toRiemannianMetric⟩
    rw [ContMDiffRiemannianMetric.isConstantCurvatureTensor_iff]
    intro x w u v
    apply hΦisom.mfderiv_injective x
    rw [hΦisom.mfderiv_curvatureTensor, hg.curvatureTensor_eq g 1]
    simp only [map_smul, map_sub, hΦisom.inner_mfderiv]
  have hcov' : IsCoveringMap (Φ.symm ∘ p) :=
    isLocalHomeomorph_iff_isCoveringMap.mp
      (Φ.symm.toHomeomorph.isLocalHomeomorph.comp hcov.isLocalHomeomorph)
  refine ⟨g', Γ, Φ.symm ∘ p, hg', hΓfin, hcancel, hcov', Φ.symm.surjective.comp hsurj, ?_,
    fun x y ↦ Φ.symm.injective.eq_iff.trans (hfib x y)⟩
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.toRiemannianMetric⟩
  exact hΦsymm_isom.comp hisom

/-- Being a smooth spherical space form is invariant under smooth diffeomorphism. -/
theorem IsSmoothSphericalSpaceForm.diffeomorph_iff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
    {n : ℕ} (Φ : M ≃ₘ^∞⟮I, J⟯ N) :
    IsSmoothSphericalSpaceForm I M n ↔ IsSmoothSphericalSpaceForm J N n :=
  ⟨fun h ↦ h.of_diffeomorph Φ.symm, fun h ↦ h.of_diffeomorph Φ⟩

/-- A smooth spherical space form of dimension `n` has real model dimension `n`. -/
theorem IsSmoothSphericalSpaceForm.finrank_eq
    {n : ℕ} (h : IsSmoothSphericalSpaceForm I M n) : finrank ℝ E = n := by
  obtain ⟨g, _, p, _, _, _, _, _, hisom, _⟩ := h
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨y⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  obtain ⟨e, _⟩ := hisom.exists_linearIsometryEquiv_eq_mfderiv y
  have h1 := e.toLinearEquiv.finrank_eq
  rw [finrank_tangentSpace, finrank_tangentSpace, finrank_euclideanSpace_fin] at h1
  exact h1.symm

/-- Every smooth spherical space form admits a smooth metric of constant curvature `k > 0`. -/
theorem IsSmoothSphericalSpaceForm.exists_isConstantCurvatureTensor
    {n : ℕ} (h : IsSmoothSphericalSpaceForm I M n) {k : ℝ} (hk : 0 < k) :
    ∃ g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      g.IsConstantCurvatureTensor k := by
  obtain ⟨g, _, _, hg, _⟩ := h
  refine ⟨g.rescale (fun _ ↦ k⁻¹) contMDiff_const (fun _ ↦ inv_pos.mpr hk), ?_⟩
  rw [ContMDiffRiemannianMetric.isConstantCurvatureTensor_rescale_const_iff,
    inv_mul_cancel₀ hk.ne']
  exact hg

/-- Every smooth spherical space form of dimension `n ≥ 2` admits a smooth metric of strictly
positive scalar curvature. -/
theorem IsSmoothSphericalSpaceForm.exists_hasPositiveScalarCurvature
    {n : ℕ} (h : IsSmoothSphericalSpaceForm I M n) (hn : 2 ≤ n) :
    ∃ g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      g.HasPositiveScalarCurvature := by
  have hdim : finrank ℝ E = n := h.finrank_eq
  obtain ⟨g, _, _, hg, _⟩ := h
  refine ⟨g, (ContMDiffRiemannianMetric.hasPositiveScalarCurvature_iff g).mpr fun x ↦ ?_⟩
  rw [ContMDiffRiemannianMetric.scalarCurvature_def]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [scalarCurvature_eq_of_curvatureTensor_eq_smul_inner_sub
      (leviCivitaConnection I M) x 1 (hg.curvatureTensor_eq g 1 x),
    finrank_tangentSpace, hdim, mul_one]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- Every smooth spherical space form is compact. -/
theorem IsSmoothSphericalSpaceForm.compactSpace
    {n : ℕ} (h : IsSmoothSphericalSpaceForm I M n) : CompactSpace M := by
  obtain ⟨_, _, p, _, _, _, hcov, hsurj, _⟩ := h
  rw [← isCompact_univ_iff, ← hsurj.range_eq, ← image_univ]
  exact isCompact_univ.image hcov.continuous

/-- Every 3-dimensional smooth spherical space form carries a Thurston spherical geometry. -/
theorem IsSmoothSphericalSpaceForm.hasGeometricStructure_spherical
    (h : IsSmoothSphericalSpaceForm I M 3) : HasGeometricStructure M .spherical := by
  obtain ⟨_, Γ, p, _, hΓfin, hcancel, hcov, hsurj, _, hfib⟩ := h
  exact hasGeometricStructure_of_isQuotientMap Γ
    (hcov.isOpenMap.isQuotientMap hcov.continuous hsurj) hfib

/-- Every simply connected smooth spherical space form of dimension `n ≥ 2` is smoothly
diffeomorphic to `Sⁿ`. -/
theorem IsSmoothSphericalSpaceForm.nonempty_diffeomorph_sphere
    [SimplyConnectedSpace M] {n : ℕ} (h : IsSmoothSphericalSpaceForm I M n) (hn : 2 ≤ n) :
    Nonempty (M ≃ₘ^∞⟮I, 𝓡 n⟯ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  obtain ⟨g, _, p, _, _, _, _, _, hisom, _⟩ := h
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : NeZero n := ⟨by omega⟩
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    connectedSpace_sphere n
  have hloc : IsLocalDiffeomorph (𝓡 n) I ∞ p :=
    isLocalDiffeomorph_of_mfderiv_eq hisom.contMDiff (by simp) hisom.isInvertible_mfderiv
  exact ⟨(hloc.diffeomorphOfBijective hloc.bijective_of_compactSpace).symm⟩

/-- Every smooth spherical space form of dimension `n ≥ 2` has a finite fundamental group at every
basepoint `x₀ : M`, isomorphic to the opposite of its finite deck group `Γ`. -/
theorem IsSmoothSphericalSpaceForm.finite_fundamentalGroup
    {n : ℕ} (h : IsSmoothSphericalSpaceForm I M n) (hn : 2 ≤ n) (x₀ : M) :
    Finite (FundamentalGroup M x₀) := by
  obtain ⟨_, Γ, p, _, hΓfin, hcancel, hcov, hsurj, _, hfib⟩ := h
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace hn
  have hquot : Topology.IsQuotientMap p := hcov.isOpenMap.isQuotientMap hcov.continuous hsurj
  have hqc : IsQuotientCoveringMap p Γ :=
    hquot.isQuotientCoveringMap_of_properlyDiscontinuousSMul fun {e₁ e₂} ↦
      (hfib e₁ e₂).trans MulAction.orbitRel_apply
  obtain ⟨y, hy⟩ := hsurj x₀
  exact Finite.of_equiv Γ
    (MulOpposite.opEquiv.trans (hqc.fundamentalGroupEquiv ⟨y, hy⟩).toEquiv.symm)

end SmoothSphericalSpaceForm

/-! ### 3. Base-Case Witnesses on `Sⁿ` and `Sⁿ(r)` -/

section BaseCaseWitnesses

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- The round unit sphere `Sⁿ` (`2 ≤ n`) has strictly positive Ricci curvature. -/
theorem hasPositiveRicciCurvature_sphere {n : ℕ} (hn : 2 ≤ n) :
    HasPositiveRicciCurvature (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  (hasConstantSectionalCurvature_sphere
    (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)).hasPositiveRicciCurvature one_pos
    (by rwa [finrank_euclideanSpace_fin])

/-- The round unit sphere `Sⁿ` is pointwise strictly quarter-pinched. -/
theorem isStrictQuarterPinched_sphere (n : ℕ) :
    IsStrictQuarterPinched (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  (hasConstantSectionalCurvature_sphere
    (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)).isStrictQuarterPinched one_pos

/-- The round unit sphere `Sⁿ` is a smooth spherical space form (with `Γ = ⊥`, `p = id`). -/
theorem isSmoothSphericalSpaceForm_sphere (n : ℕ) :
    IsSmoothSphericalSpaceForm (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) n := by
  let g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ TangentSpace (𝓡 n) x) :=
    (sphereRoundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)).ofLE le_top
  refine ⟨g, ⊥, id, isConstantCurvatureTensor_sphereRoundMetric_ofLE, inferInstance,
    isCancelSMul_iff_eq_one_of_smul_eq.mpr fun γ _ _ ↦ Subsingleton.elim γ 1,
    isLocalHomeomorph_iff_isCoveringMap.mp (Homeomorph.refl _).isLocalHomeomorph,
    surjective_id, ?_, fun x y ↦ ?_⟩
  · exact @IsLocalRiemannianIsometry.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ⟨g.toRiemannianMetric⟩ _ contMDiff_id
      (fun x ↦ ⟨ContinuousLinearEquiv.refl ℝ _, by rw [mfderiv_id]; rfl⟩)
      (fun x v w ↦ by
        simp only [mfderiv_id, ContinuousLinearMap.id_apply]
        change g.inner x v w =
          (sphereRoundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)).inner x v w
        rw [ContMDiffRiemannianMetric.ofLE_inner])
  · rw [MulAction.orbitRel_apply]
    refine ⟨fun (hxy : x = y) ↦ hxy ▸ MulAction.mem_orbit_self x, ?_⟩
    rintro ⟨γ, rfl⟩
    simp [Subsingleton.elim γ 1]

/-- The round unit 3-sphere `S³` has strictly positive Ricci curvature. -/
theorem hasPositiveRicciCurvature_sphere_three :
    HasPositiveRicciCurvature (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  hasPositiveRicciCurvature_sphere (by decide)

/-- The round unit 3-sphere `S³` is pointwise strictly quarter-pinched. -/
theorem isStrictQuarterPinched_sphere_three :
    IsStrictQuarterPinched (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  isStrictQuarterPinched_sphere 3

/-- The round unit 3-sphere `S³` is a smooth 3-dimensional spherical space form. -/
theorem isSmoothSphericalSpaceForm_sphere_three :
    IsSmoothSphericalSpaceForm (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 :=
  isSmoothSphericalSpaceForm_sphere 3

private theorem hasConstantSectionalCurvature_withMetric_sphereRoundMetricOfRadius
    {n : ℕ} {r : ℝ} (hr : 0 < r) :
    (leviCivitaConnection (𝓡 n)
      (WithMetric (sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) r hr))).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 n)) (r ^ 2)⁻¹ := by
  let g := sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) r hr
  have hK := hasConstantSectionalCurvature_sphereRoundMetricOfRadius
    (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) hr
  let _ : RiemannianBundle
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ TangentSpace (𝓡 n) x) :=
    ⟨g.toRiemannianMetric⟩
  have hisom : IsLocalRiemannianIsometry (𝓡 n) (𝓡 n)
      (WithMetric.ofWithMetric : WithMetric g → _) :=
    ⟨WithMetric.contMDiff_ofWithMetric,
      fun x ↦ ⟨ContinuousLinearEquiv.refl ℝ _, by rw [WithMetric.mfderiv_ofWithMetric]; rfl⟩,
      fun x v w ↦ by rw [WithMetric.inner_def]; rfl⟩
  rw [hasConstantSectionalCurvature_iff]
  intro x
  rw [hasSectionalCurvatureAt_iff]
  intro u v huv
  rw [← hisom.sectionalCurvature_mfderiv x u v]
  obtain ⟨e, he⟩ := hisom.exists_linearIsometryEquiv_eq_mfderiv x
  have huv' : LinearIndependent ℝ
      ![mfderiv (𝓡 n) (𝓡 n) (WithMetric.ofWithMetric (g := g)) x u,
        mfderiv (𝓡 n) (𝓡 n) (WithMetric.ofWithMetric (g := g)) x v] := by
    have h1 : ![mfderiv (𝓡 n) (𝓡 n) (WithMetric.ofWithMetric (g := g)) x u,
        mfderiv (𝓡 n) (𝓡 n) (WithMetric.ofWithMetric (g := g)) x v] =
        e.toLinearMap ∘ ![u, v] := by
      funext i; fin_cases i
      · exact (he u).symm
      · exact (he v).symm
    rw [h1]; exact huv.map' e.toLinearMap e.ker
  exact (hK.hasSectionalCurvatureAt x.ofWithMetric).sectionalCurvature_eq _ _ huv'

/-- The rescaled round sphere `Sⁿ(r)` (`0 < r`, `2 ≤ n`) has strictly positive Ricci curvature. -/
theorem hasPositiveRicciCurvature_withMetric_sphereRoundMetricOfRadius
    {n : ℕ} {r : ℝ} (hr : 0 < r) (hn : 2 ≤ n) :
    HasPositiveRicciCurvature (𝓡 n)
      (WithMetric (sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) r hr)) :=
  (hasConstantSectionalCurvature_withMetric_sphereRoundMetricOfRadius hr).hasPositiveRicciCurvature
    (inv_pos.mpr (pow_pos hr 2)) (by rwa [finrank_euclideanSpace_fin])

/-- The rescaled round sphere `Sⁿ(r)` (`0 < r`) is pointwise strictly quarter-pinched. -/
theorem isStrictQuarterPinched_withMetric_sphereRoundMetricOfRadius
    {n : ℕ} {r : ℝ} (hr : 0 < r) :
    IsStrictQuarterPinched (𝓡 n)
      (WithMetric (sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) r hr)) :=
  (hasConstantSectionalCurvature_withMetric_sphereRoundMetricOfRadius hr).isStrictQuarterPinched
    (inv_pos.mpr (pow_pos hr 2))

/-- The rescaled round sphere `Sⁿ(r)` (`0 < r`) is a smooth spherical space form. -/
theorem isSmoothSphericalSpaceForm_withMetric_sphereRoundMetricOfRadius
    {n : ℕ} {r : ℝ} (hr : 0 < r) :
    IsSmoothSphericalSpaceForm (𝓡 n)
      (WithMetric (sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) r hr)) n :=
  (isSmoothSphericalSpaceForm_sphere n).of_diffeomorph (WithMetric.diffeomorph _ ∞)

/-- The rescaled round 3-sphere `S³(r)` (`0 < r`) has strictly positive Ricci curvature. -/
theorem hasPositiveRicciCurvature_withMetric_sphereRoundMetricOfRadius_three
    {r : ℝ} (hr : 0 < r) :
    HasPositiveRicciCurvature (𝓡 3)
      (WithMetric (sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 4)) (n := 3) r hr)) :=
  hasPositiveRicciCurvature_withMetric_sphereRoundMetricOfRadius hr (by decide)

/-- The rescaled round 3-sphere `S³(r)` (`0 < r`) is pointwise strictly quarter-pinched. -/
theorem isStrictQuarterPinched_withMetric_sphereRoundMetricOfRadius_three
    {r : ℝ} (hr : 0 < r) :
    IsStrictQuarterPinched (𝓡 3)
      (WithMetric (sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 4)) (n := 3) r hr)) :=
  isStrictQuarterPinched_withMetric_sphereRoundMetricOfRadius hr

/-- The rescaled round 3-sphere `S³(r)` (`0 < r`) is a smooth 3-dimensional spherical space
form. -/
theorem isSmoothSphericalSpaceForm_withMetric_sphereRoundMetricOfRadius_three
    {r : ℝ} (hr : 0 < r) :
    IsSmoothSphericalSpaceForm (𝓡 3)
      (WithMetric (sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 4)) (n := 3) r hr)) 3 :=
  isSmoothSphericalSpaceForm_withMetric_sphereRoundMetricOfRadius hr

end BaseCaseWitnesses

/-! ### 4. Hypothesis-Sharpness Counterexamples -/

section DimOneCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem curvatureTensor_eq_zero_of_finrank_eq_one
    (hdim : finrank ℝ E = 1) (x : M) (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v w = 0 := by
  let b' := (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
    (finCongr (by rw [finrank_tangentSpace, hdim]))
  have hu : u = ⟪b' 0, u⟫_ℝ • b' 0 := by simpa [Fin.sum_univ_one] using (b'.sum_repr' u).symm
  have hv : v = ⟪b' 0, v⟫_ℝ • b' 0 := by simpa [Fin.sum_univ_one] using (b'.sum_repr' v).symm
  rw [hu, hv, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, curvatureTensor_self]
  simp

private theorem ricciTensor_eq_zero_of_finrank_eq_one (hdim : finrank ℝ E = 1) (x : M) :
    (leviCivitaConnection I M).ricciTensor x = 0 :=
  (leviCivitaConnection I M).ricciTensor_eq_zero_of_curvatureTensor_eq_zero x
    (by ext u v w; exact curvatureTensor_eq_zero_of_finrank_eq_one hdim x u v w)

private theorem scalarCurvature_eq_zero_of_finrank_eq_one (hdim : finrank ℝ E = 1) (x : M) :
    (leviCivitaConnection I M).scalarCurvature x = 0 :=
  (leviCivitaConnection I M).scalarCurvature_eq_zero_of_ricciTensor_eq_zero x
    (ricciTensor_eq_zero_of_finrank_eq_one hdim x)

end DimOneCurvature

section SharpnessCounterexamples

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- The smooth round metric on `Circle`, reusing `TauCeti.sphereRoundMetric` on `ℂ`. -/
def circleRoundMetric :
    ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
  let _ : Fact (finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
  (TauCeti.sphereRoundMetric (E := ℂ) (n := 1)).ofLE le_top

@[simp]
theorem circleRoundMetric_inner (x : Circle) (v w : TangentSpace (𝓡 1) x) :
    let _ : Fact (finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
    circleRoundMetric.inner x v w =
      inner ℝ (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) x v)
        (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) x w) := by
  dsimp only [circleRoundMetric]
  let _ : Fact (finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
  rw [ContMDiffRiemannianMetric.ofLE_inner,
    ← mvfderiv_apply_eq_mfderiv_apply, ← mvfderiv_apply_eq_mfderiv_apply]
  exact TauCeti.sphereRoundMetric_inner (E := ℂ) (n := 1) x v w

/-- On `S² × S¹` with the product round metric, the Ricci tensor is everywhere nonnegative. -/
theorem ricciTensor_nonneg_sphere_two_prod_circle
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
    (v : TangentSpace ((𝓡 2).prod (𝓡 1)) p) :
    let _ : RiemannianBundle (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
      ⟨circleRoundMetric.toRiemannianMetric⟩
    0 ≤ (leviCivitaConnection ((𝓡 2).prod (𝓡 1))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)).ricciTensor p v v := by
  dsimp only
  let _ : RiemannianBundle (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
    ⟨circleRoundMetric.toRiemannianMetric⟩
  rw [ricciTensor_leviCivitaConnection_prod,
    ricciTensor_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2),
    ricciTensor_eq_zero_of_finrank_eq_one (by rw [finrank_euclideanSpace_fin])]
  simp only [LinearMap.zero_apply, add_zero, Nat.cast_ofNat, real_inner_self_eq_norm_sq]
  linarith [sq_nonneg ‖(tangentSpaceProdEquiv (I := 𝓡 2) (J := 𝓡 1) p v).1‖]

/-- On `S² × S¹` with the product round metric, the scalar curvature is identically `2 > 0`. -/
theorem scalarCurvature_sphere_two_prod_circle
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :
    let _ : RiemannianBundle (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
      ⟨circleRoundMetric.toRiemannianMetric⟩
    (leviCivitaConnection ((𝓡 2).prod (𝓡 1))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)).scalarCurvature p = 2 := by
  dsimp only
  let _ : RiemannianBundle (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
    ⟨circleRoundMetric.toRiemannianMetric⟩
  rw [scalarCurvature_leviCivitaConnection_prod,
    scalarCurvature_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2),
    scalarCurvature_eq_zero_of_finrank_eq_one (by rw [finrank_euclideanSpace_fin])]
  norm_num

/-- On `S² × S¹` with the product round metric, strict Ricci positivity fails along `Circle`. -/
theorem not_hasPositiveRicciCurvature_sphere_two_prod_circle :
    let _ : RiemannianBundle (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
      ⟨circleRoundMetric.toRiemannianMetric⟩
    ¬ HasPositiveRicciCurvature ((𝓡 2).prod (𝓡 1))
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  intro _ hRic
  obtain ⟨p₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  let p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle := (p₀, 1)
  have hnt : Nontrivial (TangentSpace (𝓡 1) (1 : Circle)) :=
    nontrivial_of_finrank_pos (by rw [finrank_tangentSpace, finrank_euclideanSpace_fin]; decide)
  obtain ⟨w, hw⟩ := exists_ne (0 : TangentSpace (𝓡 1) (1 : Circle))
  let e := tangentSpaceProdEquiv (I := 𝓡 2) (J := 𝓡 1) p
  let v : TangentSpace ((𝓡 2).prod (𝓡 1)) p := e.symm (0, w)
  have hv : v ≠ 0 := fun h0 ↦ hw <| by simpa [v] using congrArg (fun z ↦ (e z).2) h0
  have hpos := hRic p v hv
  rw [ricciTensor_leviCivitaConnection_prod,
    ricciTensor_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2),
    ricciTensor_eq_zero_of_finrank_eq_one (by rw [finrank_euclideanSpace_fin])] at hpos
  change 0 < ((2 : ℝ) - 1) * ⟪(e v).1, (e v).1⟫_ℝ + (0 : _ →ₗ[ℝ] _ →ₗ[ℝ] ℝ) (e v).2 (e v).2 at hpos
  simp [v] at hpos

/-- The fundamental group of `S² × S¹` is infinite (`π₁(S² × S¹) ≃* π₁(S²) × π₁(S¹)`). -/
theorem infinite_fundamentalGroup_sphere_two_prod_circle
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :
    Infinite (FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) p) := by
  have : Infinite (FundamentalGroup Circle p.2) := Circle.infinite_fundamentalGroup p.2
  exact (FundamentalGroup.prodMulEquiv p.1 p.2).toEquiv.infinite_iff.mpr inferInstance

/-- **Sharpness of strict `Ric > 0` in Hamilton's 3-manifold theorem:** `S² × S¹` is compact,
connected, boundaryless, and 3-dimensional with `Ric ≥ 0` and `Scal = 2`, yet is not a smooth
spherical space form since its fundamental group is infinite. -/
theorem not_isSmoothSphericalSpaceForm_sphere_two_prod_circle :
    ¬ IsSmoothSphericalSpaceForm ((𝓡 2).prod (𝓡 1))
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) 3 := by
  intro h
  obtain ⟨p₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  have hfin := h.finite_fundamentalGroup (by decide) (p₀, (1 : Circle))
  exact @not_finite _ (infinite_fundamentalGroup_sphere_two_prod_circle (p₀, (1 : Circle))) hfin

/-- On `S² × S²` with the product round metric, Ricci curvature is strictly positive everywhere. -/
theorem hasPositiveRicciCurvature_sphere_two_prod_sphere_two :
    HasPositiveRicciCurvature ((𝓡 2).prod (𝓡 2))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  intro p v hv
  rw [ricciTensor_leviCivitaConnection_prod,
    ricciTensor_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2),
    ricciTensor_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)]
  set e := tangentSpaceProdEquiv (I := 𝓡 2) (J := 𝓡 2) p
  have h12 : (e v).1 ≠ 0 ∨ (e v).2 ≠ 0 := by
    by_contra h; push Not at h
    have hev : e v = 0 := Prod.ext h.1 h.2
    exact hv (e.injective (by simpa using hev))
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  simp only [Nat.cast_ofNat]
  rcases h12 with h1 | h2
  · linarith [pow_pos (norm_pos_iff.mpr h1) 2, sq_nonneg ‖(e v).2‖]
  · linarith [sq_nonneg ‖(e v).1‖, pow_pos (norm_pos_iff.mpr h2) 2]

private theorem prod_sphere_sectional_bound {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (h₁ : |c₁| ≤ a₁ * b₁) (h₂ : |c₂| ≤ a₂ * b₂) :
    0 ≤ (a₁ ^ 2 * b₁ ^ 2 - c₁ ^ 2) + (a₂ ^ 2 * b₂ ^ 2 - c₂ ^ 2) ∧
    0 ≤ a₁ ^ 2 * b₂ ^ 2 + a₂ ^ 2 * b₁ ^ 2 - 2 * c₁ * c₂ := by
  have hsq₁ : c₁ ^ 2 ≤ a₁ ^ 2 * b₁ ^ 2 := by
    rw [← sq_abs c₁, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg c₁) h₁ 2
  have hsq₂ : c₂ ^ 2 ≤ a₂ ^ 2 * b₂ ^ 2 := by
    rw [← sq_abs c₂, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg c₂) h₂ 2
  have hprod : c₁ * c₂ ≤ (a₁ * b₁) * (a₂ * b₂) :=
    (le_abs_self _).trans <| (abs_mul c₁ c₂).le.trans <|
      mul_le_mul h₁ h₂ (abs_nonneg _) (mul_nonneg ha₁ hb₁)
  exact ⟨by linarith, by nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]⟩

/-- Every tangent 2-plane of `S² × S²` with the product round metric has `K ∈ [0, 1]`. -/
theorem sectionalCurvature_mem_Icc_sphere_two_prod_sphere_two
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (u v : TangentSpace ((𝓡 2).prod (𝓡 2)) p) (huv : LinearIndependent ℝ ![u, v]) :
    (leviCivitaConnection ((𝓡 2).prod (𝓡 2))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection ((𝓡 2).prod (𝓡 2))) p u v ∈ Icc (0 : ℝ) 1 := by
  let e := tangentSpaceProdEquiv (I := 𝓡 2) (J := 𝓡 2) p
  let u₁ := (e u).1; let u₂ := (e u).2; let v₁ := (e v).1; let v₂ := (e v).2
  have hdet : 0 < (Matrix.gram ℝ ![u, v]).det :=
    (Matrix.posDef_gram_of_linearIndependent huv).det_pos
  have hnum :
      ⟪(leviCivitaConnection ((𝓡 2).prod (𝓡 2))
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).curvatureTensor p u v v, u⟫_ℝ =
      (‖u₁‖ ^ 2 * ‖v₁‖ ^ 2 - ⟪u₁, v₁⟫_ℝ ^ 2) + (‖u₂‖ ^ 2 * ‖v₂‖ ^ 2 - ⟪u₂, v₂⟫_ℝ ^ 2) := by
    rw [inner_tangentSpace_prod, tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod,
      curvatureTensor_sphere, curvatureTensor_sphere]
    simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    change (‖v₁‖ ^ 2 * ‖u₁‖ ^ 2 - ⟪u₁, v₁⟫_ℝ * ⟪v₁, u₁⟫_ℝ) +
      (‖v₂‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₂, v₂⟫_ℝ * ⟪v₂, u₂⟫_ℝ) = _
    rw [real_inner_comm u₁ v₁, real_inner_comm u₂ v₂]; ring
  have hden :
      (Matrix.gram ℝ ![u, v]).det =
      (‖u₁‖ ^ 2 * ‖v₁‖ ^ 2 - ⟪u₁, v₁⟫_ℝ ^ 2) + (‖u₂‖ ^ 2 * ‖v₂‖ ^ 2 - ⟪u₂, v₂⟫_ℝ ^ 2) +
      (‖u₁‖ ^ 2 * ‖v₂‖ ^ 2 + ‖u₂‖ ^ 2 * ‖v₁‖ ^ 2 - 2 * ⟪u₁, v₁⟫_ℝ * ⟪u₂, v₂⟫_ℝ) := by
    rw [Matrix.real_det_gram_fin_two, inner_tangentSpace_prod, inner_tangentSpace_prod,
      inner_tangentSpace_prod, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    change (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) - (⟪u₁, v₁⟫_ℝ + ⟪u₂, v₂⟫_ℝ) ^ 2 = _
    ring
  obtain ⟨hnn, hcross⟩ := prod_sphere_sectional_bound
    (norm_nonneg u₁) (norm_nonneg v₁)
    (abs_real_inner_le_norm u₁ v₁) (abs_real_inner_le_norm u₂ v₂)
  rw [mem_Icc, sectionalCurvature_apply]
  exact ⟨div_nonneg (hnum.symm ▸ hnn) hdet.le, by rw [div_le_one hdet, hnum, hden]; linarith⟩

/-- `S² × S²` is not strictly quarter-pinched: every mixed 2-plane has sectional curvature `0`. -/
theorem not_isStrictQuarterPinched_sphere_two_prod_sphere_two :
    ¬ IsStrictQuarterPinched ((𝓡 2).prod (𝓡 2))
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  intro hpinch
  obtain ⟨p₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  let p := (p₀, p₀)
  have hnt : Nontrivial (TangentSpace (𝓡 2) p₀) :=
    nontrivial_of_finrank_pos (by rw [finrank_tangentSpace, finrank_euclideanSpace_fin]; decide)
  obtain ⟨w, hw⟩ := exists_ne (0 : TangentSpace (𝓡 2) p₀)
  let e := tangentSpaceProdEquiv (I := 𝓡 2) (J := 𝓡 2) p
  let u : TangentSpace ((𝓡 2).prod (𝓡 2)) p := e.symm (w, 0)
  let v : TangentSpace ((𝓡 2).prod (𝓡 2)) p := e.symm (0, w)
  have hdet : 0 < (Matrix.gram ℝ ![u, v]).det := by
    rw [Matrix.real_det_gram_fin_two, inner_tangentSpace_prod, inner_tangentSpace_prod,
      inner_tangentSpace_prod]
    change 0 < (⟪(e u).1, (e u).1⟫_ℝ + ⟪(e u).2, (e u).2⟫_ℝ) *
        (⟪(e v).1, (e v).1⟫_ℝ + ⟪(e v).2, (e v).2⟫_ℝ) -
        (⟪(e u).1, (e v).1⟫_ℝ + ⟪(e u).2, (e v).2⟫_ℝ) ^ 2
    simp only [u, v, e.apply_symm_apply, inner_zero_left, inner_zero_right, add_zero, zero_add,
      real_inner_self_eq_norm_sq, zero_pow (by decide : 2 ≠ 0), sub_zero]
    positivity
  have hpos := (hpinch p).1 u v (Matrix.det_gram_ne_zero_iff_linearIndependent.mp hdet.ne')
  have hcurv :
      (leviCivitaConnection ((𝓡 2).prod (𝓡 2))
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).curvatureTensor p u v v = 0 := by
    apply e.injective
    rw [tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod, map_zero]
    change ((leviCivitaConnection (𝓡 2)
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).curvatureTensor p.1 (e u).1 (e v).1 (e v).1,
      (leviCivitaConnection (𝓡 2)
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).curvatureTensor p.2 (e u).2 (e v).2 (e v).2) =
      (0, 0)
    simp only [u, v, e.apply_symm_apply, map_zero, LinearMap.zero_apply]
  rw [sectionalCurvature_apply, hcurv, inner_zero_left, zero_div] at hpos
  exact lt_irrefl 0 hpos

/-- `S² × S²` is not smoothly diffeomorphic to `S⁴`, because `H²_dR(S² × S²)` is nontrivial while
`H²_dR(S⁴) = 0`. -/
theorem isEmpty_diffeomorph_sphere_two_prod_sphere_two_sphere_four :
    IsEmpty
      ((sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 2), 𝓡 4⟯
        sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := by
  refine ⟨fun Φ ↦ ?_⟩
  have hS4 : Subsingleton (deRhamCohomology (𝓡 4) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) 2) :=
    subsingleton_deRhamCohomology_sphere (E := EuclideanSpace ℝ (Fin 5))
      (n := 4) (k := 2) (by decide) (by decide)
  have hS2_nt : Nontrivial (deRhamCohomology (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2) :=
    nontrivial_of_finrank_pos <| by
      rw [finrank_deRhamCohomology_sphere_self (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
        (by decide)]; decide
  obtain ⟨p₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  let ι : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := (·, p₀)
  let pr : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := Prod.fst
  have hι : ContMDiff (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ ι := contMDiff_id.prodMk contMDiff_const
  have hpr : ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡 2) ∞ pr := contMDiff_fst
  have hinj : Injective (deRhamCohomology.map (I := (𝓡 2).prod (𝓡 2)) (I' := 𝓡 2) pr hpr 2) := by
    intro a b hab
    have hcomp := deRhamCohomology.map_comp
      (I := 𝓡 2) (I' := (𝓡 2).prod (𝓡 2)) (I'' := 𝓡 2) ι pr hι hpr 2
    have h1 := LinearMap.congr_fun hcomp a; have h2 := LinearMap.congr_fun hcomp b
    simp only [show pr ∘ ι = id from rfl, deRhamCohomology.map_id, LinearMap.id_apply,
      LinearMap.comp_apply] at h1 h2
    rw [h1, h2, hab]
  exact not_subsingleton_iff_nontrivial.mpr hinj.nontrivial
    (deRhamCohomology.equivOfDiffeomorph Φ 2).symm.toEquiv.subsingleton

/-- **Sharpness of `dim = 3` in Hamilton's theorem and of strict `1/4`-pinching:**
`S² × S²` is compact, simply connected, and 4-dimensional with `Ric > 0` and `0 ≤ K ≤ 1`, yet is
not a smooth 4-dimensional spherical space form since it is not diffeomorphic to `S⁴`. -/
theorem not_isSmoothSphericalSpaceForm_sphere_two_prod_sphere_two :
    ¬ IsSmoothSphericalSpaceForm ((𝓡 2).prod (𝓡 2))
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 4 := by
  intro h
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (by decide)
  exact isEmpty_diffeomorph_sphere_two_prod_sphere_two_sphere_four.false
    (h.nonempty_diffeomorph_sphere (by decide)).some

/-- **Sharpness of compactness:** `EuclideanSpace ℝ (Fin 3)` is simply connected, boundaryless,
complete, and non-compact, and therefore is not a smooth spherical space form. -/
theorem not_isSmoothSphericalSpaceForm_euclideanSpace_three :
    SimplyConnectedSpace (EuclideanSpace ℝ (Fin 3)) ∧
    CompleteSpace (EuclideanSpace ℝ (Fin 3)) ∧
    ¬ CompactSpace (EuclideanSpace ℝ (Fin 3)) ∧
    ¬ IsSmoothSphericalSpaceForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) 3 := by
  have hnc : ¬ CompactSpace (EuclideanSpace ℝ (Fin 3)) := not_compactSpace_iff.mpr inferInstance
  exact ⟨inferInstance, inferInstance, hnc, fun h ↦ hnc h.compactSpace⟩

end SharpnessCounterexamples

/-! ### 5. Hamilton's Positive-Ricci 3-Manifold Theorem -/

/-- **Hamilton's Positive-Ricci 3-Manifold Theorem** (Hamilton 1982, *J. Differential Geom.*
17(2), 255–306): every compact, connected, boundaryless, Hausdorff smooth 3-dimensional Riemannian
manifold with strictly positive Ricci curvature is a smooth spherical space form `S³ / Γ`. -/
theorem hamilton_positive_ricci_three_manifold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hdim : finrank ℝ E = 3)
    (hRic : HasPositiveRicciCurvature I M) :
    IsSmoothSphericalSpaceForm I M 3 :=
  (isSmoothSphericalSpaceForm_iff (I := I) (M := M) 3).2 <|
    hamilton_positive_ricci_of_short_time_existence hdim
      (hasPositiveRicciCurvature_iff.1 hRic)
      exists_short_time_smooth_ricci_flow

/-! ### 6. Corollaries of Hamilton's Theorem and 3D Quarter-Pinching -/

section HamiltonCorollaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [CompactSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A closed connected smooth 3-manifold with `Ric > 0` carries a Thurston spherical geometry. -/
theorem hamilton_positive_ricci_hasGeometricStructure_spherical
    [ConnectedSpace M] (hdim : finrank ℝ E = 3) (hRic : HasPositiveRicciCurvature I M) :
    HasGeometricStructure M .spherical :=
  (hamilton_positive_ricci_three_manifold hdim hRic).hasGeometricStructure_spherical

/-- A closed simply connected smooth 3-manifold with `Ric > 0` is diffeomorphic to `S³`. -/
theorem hamilton_positive_ricci_diffeomorph_sphere_three
    [SimplyConnectedSpace M] (hdim : finrank ℝ E = 3) (hRic : HasPositiveRicciCurvature I M) :
    Nonempty (M ≃ₘ^∞⟮I, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  (hamilton_positive_ricci_three_manifold hdim hRic).nonempty_diffeomorph_sphere (by decide)

/-- A closed connected smooth 3-manifold with `Ric > 0` admits a metric of constant curvature
`k > 0`. -/
theorem hamilton_positive_ricci_exists_isConstantCurvatureTensor
    [ConnectedSpace M] (hdim : finrank ℝ E = 3) (hRic : HasPositiveRicciCurvature I M)
    {k : ℝ} (hk : 0 < k) :
    ∃ g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      g.IsConstantCurvatureTensor k :=
  (hamilton_positive_ricci_three_manifold hdim hRic).exists_isConstantCurvatureTensor hk

/-- A closed connected smooth 3-manifold with `Ric > 0` admits a metric of strictly positive scalar
curvature. -/
theorem hamilton_positive_ricci_exists_hasPositiveScalarCurvature
    [ConnectedSpace M] (hdim : finrank ℝ E = 3) (hRic : HasPositiveRicciCurvature I M) :
    ∃ g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      g.HasPositiveScalarCurvature :=
  (hamilton_positive_ricci_three_manifold hdim hRic).exists_hasPositiveScalarCurvature (by decide)

/-- A closed connected smooth 3-manifold with `Ric > 0` has finite fundamental group. -/
theorem hamilton_positive_ricci_finite_fundamentalGroup
    [ConnectedSpace M] (hdim : finrank ℝ E = 3) (hRic : HasPositiveRicciCurvature I M) (x₀ : M) :
    Finite (FundamentalGroup M x₀) :=
  (hamilton_positive_ricci_three_manifold hdim hRic).finite_fundamentalGroup (by decide) x₀

/-- **3-Dimensional Differentiable Strict Quarter-Pinched Sphere Theorem** (from Hamilton 1982):
every compact, connected, boundaryless, Hausdorff smooth 3-dimensional Riemannian manifold that is
pointwise strictly quarter-pinched is a smooth 3-dimensional spherical space form `S³ / Γ`. -/
theorem strict_quarter_pinched_three_manifold
    [ConnectedSpace M] (hdim : finrank ℝ E = 3) (hpinch : IsStrictQuarterPinched I M) :
    IsSmoothSphericalSpaceForm I M 3 :=
  hamilton_positive_ricci_three_manifold hdim (hpinch.hasPositiveRicciCurvature (by omega))

/-- A closed connected pointwise strictly quarter-pinched smooth 3-manifold carries a Thurston
spherical geometry. -/
theorem strict_quarter_pinched_hasGeometricStructure_spherical
    [ConnectedSpace M] (hdim : finrank ℝ E = 3) (hpinch : IsStrictQuarterPinched I M) :
    HasGeometricStructure M .spherical :=
  (strict_quarter_pinched_three_manifold hdim hpinch).hasGeometricStructure_spherical

/-- A closed simply connected pointwise strictly quarter-pinched smooth 3-manifold is smoothly
diffeomorphic to `S³`. -/
theorem strict_quarter_pinched_diffeomorph_sphere_three
    [SimplyConnectedSpace M] (hdim : finrank ℝ E = 3) (hpinch : IsStrictQuarterPinched I M) :
    Nonempty (M ≃ₘ^∞⟮I, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  (strict_quarter_pinched_three_manifold hdim hpinch).nonempty_diffeomorph_sphere (by decide)

/-- A closed connected pointwise strictly quarter-pinched smooth 3-manifold admits a smooth metric
of constant curvature `k > 0`. -/
theorem strict_quarter_pinched_exists_isConstantCurvatureTensor
    [ConnectedSpace M] (hdim : finrank ℝ E = 3) (hpinch : IsStrictQuarterPinched I M)
    {k : ℝ} (hk : 0 < k) :
    ∃ g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      g.IsConstantCurvatureTensor k :=
  (strict_quarter_pinched_three_manifold hdim hpinch).exists_isConstantCurvatureTensor hk

/-- A closed connected pointwise strictly quarter-pinched smooth 3-manifold admits a smooth metric
of strictly positive scalar curvature. -/
theorem strict_quarter_pinched_exists_hasPositiveScalarCurvature
    [ConnectedSpace M] (hdim : finrank ℝ E = 3) (hpinch : IsStrictQuarterPinched I M) :
    ∃ g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      g.HasPositiveScalarCurvature :=
  (strict_quarter_pinched_three_manifold hdim hpinch).exists_hasPositiveScalarCurvature (by decide)

/-- A closed connected pointwise strictly quarter-pinched smooth 3-manifold has finite fundamental
group. -/
theorem strict_quarter_pinched_finite_fundamentalGroup
    [ConnectedSpace M] (hdim : finrank ℝ E = 3) (hpinch : IsStrictQuarterPinched I M) (x₀ : M) :
    Finite (FundamentalGroup M x₀) :=
  (strict_quarter_pinched_three_manifold hdim hpinch).finite_fundamentalGroup (by decide) x₀

/-- A closed simply connected smooth 3-manifold with global sectional curvature bounds
`κ / 4 < K ≤ κ` (`κ > 0`) is smoothly diffeomorphic to `S³`. -/
theorem global_quarter_pinched_diffeomorph_sphere_three
    [SimplyConnectedSpace M] (hdim : finrank ℝ E = 3) {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      κ / 4 < (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ∧
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ κ) :
    Nonempty (M ≃ₘ^∞⟮I, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  strict_quarter_pinched_diffeomorph_sphere_three hdim
    (isStrictQuarterPinched_of_global_bounds hκ h)

end HamiltonCorollaries

end TauCeti.Manifold

end
