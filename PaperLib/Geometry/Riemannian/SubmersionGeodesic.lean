module

public import PaperLib.Geometry.Riemannian.SubmersionCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Nil.Connection
public import TauCeti.Geometry.Manifold.Riemannian.Submersion.Geodesic
public import TauCeti.Geometry.Manifold.Riemannian.Submersion.Prod

import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Nil.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Submersion.Connection
import TauCeti.Geometry.Manifold.Riemannian.Submersion.Integrability
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod

-- Nil inherits the model-space charts of ℝ³; read coordinate regularity of its frame in that atlas.
import all TauCeti.Geometry.Manifold.Riemannian.Nil.Basic

/-!
# Horizontal Geodesics of Riemannian Submersions and Product vs. Heisenberg Witnesses

Building on `PaperLib.Geometry.Riemannian.SubmersionCurvature`, this module develops:

1. **Horizontal geodesic lifting, projection, and preservation of horizontality**:
   horizontal $C^2$ curves satisfy $D_t^M \gamma'(t) = \mathsf{L}_{\gamma(t)}(D_t^N(f \circ
   \gamma)'(t))$, so $\gamma$ is a geodesic in $(M, g_M)$ iff $f \circ \gamma$ is a geodesic in
   $(N, g_N)$; moreover, any geodesic on a preconnected set (with $M$ boundaryless) whose velocity
   is horizontal at one parameter stays horizontal everywhere and projects to a base geodesic.
2. **Integrable witness (Riemannian product projection)**: for $\pi_1 : M \times N \to M$, both
   O'Neill tensors vanish ($A = 0$, $T = 0$), preserving horizontal sectional curvatures.
3. **Non-integrable witness (Heisenberg submersion $\pi : \mathrm{Nil} \to \mathbb{R}^2$)**:
   $\pi(x, y, z) = (x, y)$ is a smooth Riemannian submersion with totally geodesic fibers ($T = 0$)
   and $A(E_1, E_2) = \frac{1}{2} E_3 \neq 0$, realizing $K^{\mathrm{Nil}}(E_1, E_2) = -3/4 < 0$.

## Main declarations

- `TauCeti.IsRiemannianSubmersion.accelerationWithin_eq_horizontalLift_of_mem_orthogonal_ker`,
  `TauCeti.IsRiemannianSubmersion.alongCurveWithin_curveVelocityWithin_eq_horizontalLift`,
  `TauCeti.IsRiemannianSubmersion.isGeodesicCurveOn_iff_comp_of_mem_orthogonal_ker`,
  `TauCeti.IsRiemannianSubmersion.curveVelocityWithin_mem_orthogonal_ker_of_isGeodesicCurveOn`:
  horizontal curve acceleration comparison, geodesic projection equivalence, and preservation of
  horizontality along geodesics (re-exporting `acceleration_eq_horizontalLift`,
  `isGeodesicCurveOn_comp_of_mem_orthogonal_ker`, and
  `isGeodesicCurve_comp_of_mem_orthogonal_ker` from
  `TauCeti.Geometry.Manifold.Riemannian.Submersion.Geodesic`).
- `TauCeti.oneillA_fst_eq_zero`, `TauCeti.oneillT_fst_eq_zero`,
  `TauCeti.exists_isRiemannianSubmersion_oneillA_eq_zero`: integrable product submersion witness
  (re-exporting `TauCeti.sectionalCurvature_horizontalLift_fst` from
  `TauCeti.Geometry.Manifold.Riemannian.Submersion.Prod`).
- `TauCeti.Nil.baseProj`, `TauCeti.Nil.isRiemannianSubmersion_baseProj`,
  `TauCeti.Nil.horizontalLift_baseProj`, `TauCeti.Nil.oneillT_baseProj_eq_zero`,
  `TauCeti.Nil.oneillA_baseProj_mulInvariantVectorField`,
  `TauCeti.Nil.sectionalCurvature_baseProj_mulInvariantVectorField`,
  `TauCeti.Nil.sectionalCurvature_baseProj_lt_base`,
  `TauCeti.Nil.exists_oneillA_baseProj_ne_zero`: non-integrable Heisenberg submersion witness.
-/

public section

open Bundle CovariantDerivative Filter Manifold Set VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix Topology TauCeti

noncomputable section

/-! ### 1. Horizontal geodesics and preservation of horizontality -/

namespace TauCeti.IsRiemannianSubmersion

section Geodesics

open TauCeti.Manifold

variable {E H M F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J ∞ N] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  {f : M → N} (h : IsRiemannianSubmersion I J f)

include h

/-- **Covariant acceleration of a horizontal $C^2$ curve.** If $\gamma : \mathbb{R} \to M$ is $C^2$
on a parameter set $s$ with unique derivatives and its within-set velocity $\gamma'(r)$ is
horizontal for every $r \in s$, then at every $t \in s$,
$D_t^M \gamma'(t) = \mathsf{L}_{\gamma(t)}(D_t^N (f \circ \gamma)'(t))$. -/
theorem accelerationWithin_eq_horizontalLift_of_mem_orthogonal_ker
    {γ : ℝ → M} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffOn ℝ s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s)
    (hhor : ∀ r ∈ s, curveVelocityWithin I γ s r ∈ (mfderiv I J f (γ r)).kerᗮ) (ht : t ∈ s) :
    accelerationWithin (leviCivitaConnection I M) γ s t =
      h.horizontalLift (γ t) (accelerationWithin (leviCivitaConnection J N) (f ∘ γ) s t) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := .of_le (n := ∞) (by simp)
  have hγd : MDifferentiableOn 𝓘(ℝ, ℝ) I γ s := hγ.mdifferentiableOn (by norm_num)
  have hfγ : ContMDiffOn 𝓘(ℝ, ℝ) J 2 (f ∘ γ) s :=
    (h.isSubmersion.contMDiff.of_le (by simp)).comp_contMDiffOn hγ
  have hfγd : MDifferentiableOn 𝓘(ℝ, ℝ) J (f ∘ γ) s := hfγ.mdifferentiableOn (by norm_num)
  have hvel (r : ℝ) (hr : r ∈ s) :
      curveVelocityWithin I γ s r = h.horizontalLift (γ r) (curveVelocityWithin J (f ∘ γ) s r) := by
    rw [curveVelocityWithin_map
      (h.isSubmersion.contMDiff.mdifferentiableAt (by simp)) (hs r hr) (hγd r hr),
      h.horizontalLift_mfderiv_of_mem (γ r) (hhor r hr)]
  apply ext_inner_right ℝ
  intro w
  conv_lhs =>
    rw [← (mfderiv I J f (γ t)).ker.starProjection_add_starProjection_orthogonal w]
  conv_rhs =>
    rw [← (mfderiv I J f (γ t)).ker.starProjection_add_starProjection_orthogonal w]
  rw [inner_add_right, inner_add_right]
  have hmM_compat := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hmN_compat := isMetricCompatible_leviCivitaConnection (I := J) (M := N)
  have hvert_rhs : ⟪h.horizontalLift (γ t)
      (accelerationWithin (leviCivitaConnection J N) (f ∘ γ) s t),
      (mfderiv I J f (γ t)).ker.starProjection w⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans <| Submodule.inner_right_of_mem_orthogonal
      (Submodule.starProjection_apply_mem _ _) (h.horizontalLift_mem_orthogonal_ker (γ t) _)
  have hvert_lhs : ⟪accelerationWithin (leviCivitaConnection I M) γ s t,
      (mfderiv I J f (γ t)).ker.starProjection w⟫_ℝ = 0 := by
    set v₀ := (mfderiv I J f (γ t)).ker.starProjection w
    have hv₀ : v₀ ∈ (mfderiv I J f (γ t)).ker := Submodule.starProjection_apply_mem _ _
    set V : Π y : M, TangentSpace I y :=
      fun y ↦ (mfderiv I J f y).ker.starProjection (FiberBundle.extend E v₀ y)
    have hVd : MDiffAt (T% V) (γ t) :=
      ((h.contMDiff_starProjection_ker (n := ∞) (by simp)).mdifferentiableAt
        (by simp)).clm_bundle_apply (FiberBundle.mdifferentiableAt_extend I E v₀)
    have hVv : ∀ y, V y ∈ (mfderiv I J f y).ker := fun _ ↦ Submodule.starProjection_apply_mem _ _
    have hVt : V (γ t) = v₀ := by
      simp [V, FiberBundle.extend_apply_self, Submodule.starProjection_eq_self_iff.mpr hv₀]
    have hbase := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
    have hγcoord := differentiableWithinAt_sectionCoord_curveVelocityWithin γ hs hγ ht hbase
    have hVcoord := differentiableWithinAt_sectionCoord γ (fun r ↦ V (γ r))
      (hVd.comp_mdifferentiableWithinAt t (hγd t ht)) hbase
    have hm := hmM_compat.hasDerivWithinAt_inner_alongCurveWithin (hγd t ht) hγcoord hVcoord
    have heq0 : (fun r ↦ ⟪curveVelocityWithin I γ s r, V (γ r)⟫_ℝ) =ᶠ[𝓝[s] t] fun _ ↦ 0 := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (real_inner_comm _ _).trans <|
        Submodule.inner_right_of_mem_orthogonal (hVv (γ r)) (hhor r hr)
    have h0deriv : HasDerivWithinAt (fun r ↦ ⟪curveVelocityWithin I γ s r, V (γ r)⟫_ℝ) 0 s t :=
      (hasDerivWithinAt_const t s (0 : ℝ)).congr_of_eventuallyEq heq0
        ((real_inner_comm _ _).trans <|
          Submodule.inner_right_of_mem_orthogonal (hVv (γ t)) (hhor t ht))
    have hsum := (hm.derivWithin (hs t ht)).symm.trans (h0deriv.derivWithin (hs t ht))
    rw [← accelerationWithin_def,
      alongCurveWithin_pullback_curveVelocityWithin (leviCivitaConnection I M) γ V
        (hs t ht) (hγd t ht) hVd, hVt] at hsum
    have hAV := h.oneillA_apply_of_eventually_mem_ker hVd (.of_forall hVv)
      (curveVelocityWithin I γ s t)
    rw [Submodule.starProjection_eq_self_iff.mpr (hhor t ht), hVt] at hAV
    have hterm2 : ⟪curveVelocityWithin I γ s t,
        leviCivitaConnection I M V (γ t) (curveVelocityWithin I γ s t)⟫_ℝ = 0 := by
      rw [← Submodule.starProjection_eq_self_iff.mpr (hhor t ht),
        Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (hhor t ht), ← hAV,
        real_inner_comm, h.inner_oneillA, h.oneillA_self (hhor t ht), inner_zero_right, neg_zero]
    linarith
  rw [hvert_lhs, hvert_rhs, zero_add, zero_add, ← h.horizontalLift_mfderiv]
  set u₀ := mfderiv I J f (γ t) w
  set X : Π y : N, TangentSpace J y := FiberBundle.extend F u₀
  have hX : CMDiffAt 1 (T% X) (f (γ t)) := FiberBundle.contMDiffAt_extend ..
  have hXt : X (f (γ t)) = u₀ := FiberBundle.extend_apply_self ..
  set Xbar : Π y : M, TangentSpace I y := fun y ↦ h.horizontalLift y (X (f y))
  have hXbard : MDiffAt (T% Xbar) (γ t) :=
    (h.contMDiffAt_horizontalLift hX (by norm_num)).mdifferentiableAt one_ne_zero
  have hXd : MDiffAt (T% X) (f (γ t)) := hX.mdifferentiableAt one_ne_zero
  have hbaseM := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have hbaseN := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) ((f ∘ γ) t)
  have hγcoord := differentiableWithinAt_sectionCoord_curveVelocityWithin γ hs hγ ht hbaseM
  have hfγcoord := differentiableWithinAt_sectionCoord_curveVelocityWithin (f ∘ γ) hs hfγ ht hbaseN
  have hXbarcoord := differentiableWithinAt_sectionCoord γ (fun r ↦ Xbar (γ r))
    (hXbard.comp_mdifferentiableWithinAt t (hγd t ht)) hbaseM
  have hXcoord := differentiableWithinAt_sectionCoord (f ∘ γ) (fun r ↦ X ((f ∘ γ) r))
    (hXd.comp_mdifferentiableWithinAt t (hfγd t ht)) hbaseN
  have hmM := hmM_compat.hasDerivWithinAt_inner_alongCurveWithin (hγd t ht) hγcoord hXbarcoord
  have hmN := hmN_compat.hasDerivWithinAt_inner_alongCurveWithin (hfγd t ht) hfγcoord hXcoord
  have heq_inner : (fun r ↦ ⟪curveVelocityWithin I γ s r, Xbar (γ r)⟫_ℝ) =ᶠ[𝓝[s] t]
      fun r ↦ ⟪curveVelocityWithin J (f ∘ γ) s r, X ((f ∘ γ) r)⟫_ℝ := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [hvel r hr]; exact (h.horizontalLift (γ r)).inner_map_map _ _
  have hpt_inner : ⟪curveVelocityWithin I γ s t, Xbar (γ t)⟫_ℝ =
      ⟪curveVelocityWithin J (f ∘ γ) s t, X ((f ∘ γ) t)⟫_ℝ := by
    rw [hvel t ht]; exact (h.horizontalLift (γ t)).inner_map_map _ _
  have heq_deriv :=
    ((hmM.congr_of_eventuallyEq heq_inner.symm hpt_inner.symm).derivWithin (hs t ht)).symm.trans
      (hmN.derivWithin (hs t ht))
  rw [← accelerationWithin_def, ← accelerationWithin_def,
    alongCurveWithin_pullback_curveVelocityWithin (leviCivitaConnection I M) γ Xbar
      (hs t ht) (hγd t ht) hXbard,
    alongCurveWithin_pullback_curveVelocityWithin (leviCivitaConnection J N) (f ∘ γ) X
      (hs t ht) (hfγd t ht) hXd] at heq_deriv
  have hcov_comp : ⟪curveVelocityWithin I γ s t,
      leviCivitaConnection I M Xbar (γ t) (curveVelocityWithin I γ s t)⟫_ℝ =
      ⟪curveVelocityWithin J (f ∘ γ) s t,
        leviCivitaConnection J N X ((f ∘ γ) t) (curveVelocityWithin J (f ∘ γ) s t)⟫_ℝ := by
    rw [hvel t ht, h.leviCivitaConnection_horizontalLift_submersion_curvature hX,
      inner_add_right,
      (real_inner_comm _ _).trans
        (Submodule.inner_right_of_mem_orthogonal
          (h.oneillA_apply_mem_ker _ (h.horizontalLift_mem_orthogonal_ker (γ t) _))
          (h.horizontalLift_mem_orthogonal_ker (γ t) _)),
      add_zero]
    exact (h.horizontalLift (γ t)).inner_map_map _ _
  have hXbart : Xbar (γ t) = h.horizontalLift (γ t) u₀ := by simp [Xbar, hXt]
  rw [hXbart] at heq_deriv
  change _ + _ = ⟪accelerationWithin (leviCivitaConnection J N) (f ∘ γ) s t, X (f (γ t))⟫_ℝ + _
    at heq_deriv
  rw [hXt] at heq_deriv
  rw [(h.horizontalLift (γ t)).inner_map_map]
  linarith

/-- Along-curve form of horizontal curve acceleration: for a $C^2$ curve $\gamma$ on $s$ with
unique derivatives and everywhere horizontal velocity on $s$,
`alongCurveWithin (leviCivitaConnection I M) γ (curveVelocityWithin I γ s) s t` equals the
horizontal lift of the base along-curve derivative. -/
theorem alongCurveWithin_curveVelocityWithin_eq_horizontalLift
    {γ : ℝ → M} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffOn ℝ s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s)
    (hhor : ∀ r ∈ s, curveVelocityWithin I γ s r ∈ (mfderiv I J f (γ r)).kerᗮ) (ht : t ∈ s) :
    alongCurveWithin (leviCivitaConnection I M) γ (curveVelocityWithin I γ s) s t =
      h.horizontalLift (γ t) (alongCurveWithin (leviCivitaConnection J N) (f ∘ γ)
        (curveVelocityWithin J (f ∘ γ) s) s t) := by
  rw [← accelerationWithin_def, ← accelerationWithin_def]
  exact h.accelerationWithin_eq_horizontalLift_of_mem_orthogonal_ker hs hγ hhor ht

/-- On an open parameter set $s$, the unrestricted covariant acceleration of a horizontal $C^2$
curve is the horizontal lift of the unrestricted covariant acceleration of its projection. -/
theorem acceleration_eq_horizontalLift_of_isOpen {γ : ℝ → M} {s : Set ℝ} {t : ℝ}
    (hs : IsOpen s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s)
    (hhor : ∀ r ∈ s, curveVelocity I γ r ∈ (mfderiv I J f (γ r)).kerᗮ) (ht : t ∈ s) :
    acceleration (leviCivitaConnection I M) γ t =
      h.horizontalLift (γ t) (acceleration (leviCivitaConnection J N) (f ∘ γ) t) := by
  rw [← accelerationWithin_of_mem_nhds _ γ (hs.mem_nhds ht),
    ← accelerationWithin_of_mem_nhds _ (f ∘ γ) (hs.mem_nhds ht)]
  refine h.accelerationWithin_eq_horizontalLift_of_mem_orthogonal_ker hs.uniqueDiffOn hγ
    (fun r hr ↦ ?_) ht
  rw [curveVelocityWithin_of_mem_nhds (hs.mem_nhds hr)]
  exact hhor r hr

/-- **Horizontal geodesic lifting and projection equivalence.** A $C^2$ curve $\gamma$ on $s$
(with `UniqueDiffOn ℝ s`) whose velocity is horizontal everywhere on $s$ is a geodesic in $M$ if
and only if its projection $f \circ \gamma$ is a geodesic in $N$. -/
theorem isGeodesicCurveOn_iff_comp_of_mem_orthogonal_ker
    {γ : ℝ → M} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s)
    (hhor : ∀ r ∈ s, curveVelocityWithin I γ s r ∈ (mfderiv I J f (γ r)).kerᗮ) :
    IsGeodesicCurveOn I γ s ↔ IsGeodesicCurveOn J (f ∘ γ) s := by
  have hfγ : ContMDiffOn 𝓘(ℝ, ℝ) J 2 (f ∘ γ) s :=
    (h.isSubmersion.contMDiff.of_le (by simp)).comp_contMDiffOn hγ
  constructor
  · intro hgeo
    refine ⟨hs, hfγ, fun r hr ↦ ?_⟩
    apply (h.horizontalLift (γ r)).injective
    rw [map_zero, ← h.accelerationWithin_eq_horizontalLift_of_mem_orthogonal_ker hs hγ hhor hr]
    exact hgeo.accelerationWithin_eq_zero r hr
  · intro hgeo
    refine ⟨hs, hγ, fun r hr ↦ ?_⟩
    rw [h.accelerationWithin_eq_horizontalLift_of_mem_orthogonal_ker hs hγ hhor hr,
      hgeo.accelerationWithin_eq_zero r hr, map_zero]

/-- All-time horizontal geodesic equivalence: a $C^2$ curve $\gamma : \mathbb{R} \to M$ with
everywhere horizontal velocity is a geodesic in $M$ if and only if $f \circ \gamma$ is a geodesic
in $N$. -/
theorem isGeodesicCurve_iff_comp_of_mem_orthogonal_ker
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 2 γ)
    (hhor : ∀ r, curveVelocity I γ r ∈ (mfderiv I J f (γ r)).kerᗮ) :
    IsGeodesicCurve I γ ↔ IsGeodesicCurve J (f ∘ γ) := by
  rw [← isGeodesicCurveOn_univ, ← isGeodesicCurveOn_univ]
  exact h.isGeodesicCurveOn_iff_comp_of_mem_orthogonal_ker uniqueDiffOn_univ hγ.contMDiffOn
    fun r _ ↦ by simpa only [curveVelocityWithin_univ] using hhor r

private theorem ker_starProjection_hom_leviCivita_starProjection_orthogonal_ker
    (x : M) (u w : TangentSpace I x) :
    (mfderiv I J f x).ker.starProjection
      ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
        (fun y ↦ (mfderiv I J f y).kerᗮ.starProjection) x u w) =
      h.oneillA x u ((mfderiv I J f x).kerᗮ.starProjection w) +
        h.oneillT x u ((mfderiv I J f x).kerᗮ.starProjection w) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let P : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y :=
    fun y ↦ (mfderiv I J f y).kerᗮ.starProjection
  let Q : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y :=
    fun y ↦ (mfderiv I J f y).ker.starProjection
  have hP : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (P y)) x :=
    (h.contMDiff_starProjection_orthogonal_ker (n := ∞) (by simp)).mdifferentiableAt (by simp)
  have hQ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (Q y)) x :=
    (h.contMDiff_starProjection_ker (n := ∞) (by simp)).mdifferentiableAt (by simp)
  let WH : ∀ y : M, TangentSpace I y := fun y ↦ P y (FiberBundle.extend E w y)
  let WV : ∀ y : M, TangentSpace I y := fun y ↦ Q y (FiberBundle.extend E w y)
  have hWH : MDiffAt (T% WH) x := hP.clm_bundle_apply (FiberBundle.mdifferentiableAt_extend I E w)
  have hWV : MDiffAt (T% WV) x := hQ.clm_bundle_apply (FiberBundle.mdifferentiableAt_extend I E w)
  have hWHh : ∀ y, WH y ∈ (mfderiv I J f y).kerᗮ := fun y ↦ Submodule.starProjection_apply_mem _ _
  have hPW : (fun y ↦ P y (WH y)) = WH := funext fun y ↦
    Submodule.starProjection_eq_self_iff.mpr (hWHh y)
  have hPV : (fun y ↦ P y (WV y)) = 0 := funext fun y ↦
    (Submodule.starProjection_apply_eq_zero_iff _).mpr <| by
      rw [Submodule.orthogonal_orthogonal]
      exact Submodule.starProjection_apply_mem _ _
  have hWHx : WH x = P x w := by simp [WH, FiberBundle.extend_apply_self]
  have hWVx : WV x = Q x w := by simp [WV, FiberBundle.extend_apply_self]
  have hhomH := CovariantDerivative.hom_apply (leviCivitaConnection I M) (leviCivitaConnection I M)
    hP hWH u
  have hhomV := CovariantDerivative.hom_apply (leviCivitaConnection I M) (leviCivitaConnection I M)
    hP hWV u
  rw [hPW, hWHx] at hhomH
  rw [hPV, hWVx, show leviCivitaConnection I M (0 : Π y : M, TangentSpace I y) x = 0 from
    congrFun (CovariantDerivative.zero _) x, zero_apply, zero_sub] at hhomV
  have hzeroH : Q x (P x (leviCivitaConnection I M WH x u)) = 0 := by
    simpa only [P, Q, Submodule.orthogonal_orthogonal] using
      Submodule.starProjection_orthogonal_apply_eq_zero
        (Submodule.starProjection_apply_mem (mfderiv I J f x).kerᗮ _)
  have hzeroV : Q x (-P x (leviCivitaConnection I M WV x u)) = 0 := by
    rw [map_neg, neg_eq_zero]
    simpa only [P, Q, Submodule.orthogonal_orthogonal] using
      Submodule.starProjection_orthogonal_apply_eq_zero
        (Submodule.starProjection_apply_mem (mfderiv I J f x).kerᗮ _)
  change Q x (((leviCivitaConnection I M).hom (leviCivitaConnection I M) P x u) w) = _
  conv_lhs =>
    rw [← (mfderiv I J f x).ker.starProjection_add_starProjection_orthogonal w, add_comm]
  change Q x (((leviCivitaConnection I M).hom (leviCivitaConnection I M) P x u) (P x w + Q x w)) = _
  rw [map_add, map_add, hhomH, hhomV, map_sub, hzeroH, hzeroV, sub_zero, add_zero]
  conv_lhs =>
    rw [← (mfderiv I J f x).ker.starProjection_add_starProjection_orthogonal u, add_comm]
  rw [map_add, map_add,
    ← h.oneillA_apply_of_eventually_mem_orthogonal_ker hWH (.of_forall hWHh) u,
    ← h.oneillT_apply_of_eventually_mem_orthogonal_ker hWH (.of_forall hWHh) u, hWHx]

variable [T2Space M]

/-- **Preservation of horizontality along geodesics.** If $(M, g_M)$ is boundaryless and $\gamma$
is a geodesic on a preconnected parameter set $s$ whose velocity $\gamma'(t_0)$ is horizontal at a
single parameter $t_0 \in s$, then $\gamma'(t)$ is horizontal at every parameter $t \in s$. -/
theorem curveVelocityWithin_mem_orthogonal_ker_of_isGeodesicCurveOn [I.Boundaryless]
    {γ : ℝ → M} {s : Set ℝ} {t₀ t : ℝ} (hγ : IsGeodesicCurveOn I γ s)
    (hs : IsPreconnected s) (ht₀ : t₀ ∈ s)
    (h₀ : curveVelocityWithin I γ s t₀ ∈ (mfderiv I J f (γ t₀)).kerᗮ) (ht : t ∈ s) :
    curveVelocityWithin I γ s t ∈ (mfderiv I J f (γ t)).kerᗮ := by
  let _ := ‹T2Space M›
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  set P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x :=
    fun x ↦ (mfderiv I J f x).kerᗮ.starProjection
  set Q : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x :=
    fun x ↦ (mfderiv I J f x).ker.starProjection
  set V : ∀ r, TangentSpace I (γ r) := fun r ↦ Q (γ r) (curveVelocityWithin I γ s r)
  set Hvec : ∀ r, TangentSpace I (γ r) := fun r ↦ P (γ r) (curveVelocityWithin I γ s r)
  have hP := h.contMDiff_starProjection_orthogonal_ker (n := ∞) (by simp)
  have hQ := h.contMDiff_starProjection_ker (n := ∞) (by simp)
  have hvelLift := hγ.contMDiffOn_curveVelocityLiftWithin_infty
  have hvelEq : (fun q ↦ TotalSpace.mk' E (γ q) (curveVelocityWithin I γ s q)) =
      curveVelocityLiftWithin I γ s := funext fun q ↦ (curveVelocityLiftWithin_apply γ s q).symm
  have hvelmdiff (r : ℝ) (hr : r ∈ s) :
      MDifferentiableWithinAt 𝓘(ℝ, ℝ) I.tangent
        (fun q ↦ TotalSpace.mk' E (γ q) (curveVelocityWithin I γ s q)) s r := by
    rw [hvelEq]; exact (hvelLift r hr).mdifferentiableWithinAt (by simp)
  have hVmdiff (r : ℝ) (hr : r ∈ s) :
      MDifferentiableWithinAt 𝓘(ℝ, ℝ) I.tangent
        (fun q ↦ TotalSpace.mk' E (γ q) (V q)) s r :=
    ((hQ.mdifferentiable (by simp) (γ r)).comp_mdifferentiableWithinAt r
      (hγ.mdifferentiableOn r hr)).clm_bundle_apply (hvelmdiff r hr)
  have hHmdiff (r : ℝ) (hr : r ∈ s) :
      MDifferentiableWithinAt 𝓘(ℝ, ℝ) I.tangent
        (fun q ↦ TotalSpace.mk' E (γ q) (Hvec q)) s r :=
    ((hP.mdifferentiable (by simp) (γ r)).comp_mdifferentiableWithinAt r
      (hγ.mdifferentiableOn r hr)).clm_bundle_apply (hvelmdiff r hr)
  have hderiv (r : ℝ) (hr : r ∈ s) :
      HasDerivWithinAt (fun q ↦ ‖V q‖ ^ 2)
        (-2 * ⟪h.oneillT (γ r) (V r) (Hvec r), V r⟫_ℝ) s r := by
    have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
    have hbase := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ r)
    have hVcoord := differentiableWithinAt_sectionCoord γ V (hVmdiff r hr) hbase
    have hHcoord := differentiableWithinAt_sectionCoord γ Hvec (hHmdiff r hr) hbase
    have hd := hm.hasDerivWithinAt_inner_alongCurveWithin (hγ.mdifferentiableOn r hr)
      hVcoord hVcoord
    simp only [real_inner_self_eq_norm_sq, real_inner_comm (V r), ← two_mul] at hd
    refine hd.congr_deriv ?_
    have hsplit : (fun q ↦ Hvec q + V q) = curveVelocityWithin I γ s :=
      funext fun q ↦ (add_comm _ _).trans
        (Submodule.starProjection_add_starProjection_orthogonal _)
    have hsum := alongCurveWithin_add (leviCivitaConnection I M) γ Hvec V s hHcoord hVcoord
    rw [hsplit, ← accelerationWithin_def, hγ.accelerationWithin_eq_zero r hr] at hsum
    have hDV : alongCurveWithin (leviCivitaConnection I M) γ V s r =
        -alongCurveWithin (leviCivitaConnection I M) γ Hvec s r :=
      eq_neg_of_add_eq_zero_right hsum.symm
    have hDH := alongCurveWithin_clm_apply (leviCivitaConnection I M) γ
      (curveVelocityWithin I γ s) P (hγ.uniqueDiffOn r hr)
      (hP.mdifferentiable (by simp) (γ r)) (hvelmdiff r hr)
    rw [← accelerationWithin_def, hγ.accelerationWithin_eq_zero r hr, map_zero, add_zero] at hDH
    have hQV : Q (γ r) (V r) = V r :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
    have hVinner : ⟪V r, alongCurveWithin (leviCivitaConnection I M) γ Hvec s r⟫_ℝ =
        ⟪Q (γ r) (alongCurveWithin (leviCivitaConnection I M) γ Hvec s r), V r⟫_ℝ := by
      symm
      rw [Submodule.inner_starProjection_left_eq_right, hQV, real_inner_comm]
    have hAself : h.oneillA (γ r) (curveVelocityWithin I γ s r)
        ((mfderiv I J f (γ r)).kerᗮ.starProjection (curveVelocityWithin I γ s r)) = 0 := by
      rw [← h.oneillA_starProjection_orthogonal_ker]
      exact h.oneillA_self (Submodule.starProjection_apply_mem _ _)
    rw [hDV, inner_neg_right, hVinner,
      show Q (γ r) (alongCurveWithin (leviCivitaConnection I M) γ Hvec s r) =
        (mfderiv I J f (γ r)).ker.starProjection
          (alongCurveWithin (leviCivitaConnection I M) γ
            (fun q ↦ P (γ q) (curveVelocityWithin I γ s q)) s r) from rfl,
      hDH, h.ker_starProjection_hom_leviCivita_starProjection_orthogonal_ker, hAself, zero_add]
    change 2 * -⟪h.oneillT (γ r) (curveVelocityWithin I γ s r) (Hvec r), V r⟫_ℝ = _
    rw [← h.oneillT_starProjection_ker]; ring
  have hab : Icc (min t₀ t) (max t₀ t) ⊆ s := hs.Icc_subset
    (by rcases min_choice t₀ t with hmin | hmin <;> rw [hmin] <;> assumption)
    (by rcases max_choice t₀ t with hmax | hmax <;> rw [hmax] <;> assumption)
  obtain ⟨C, _, hC⟩ := h.exists_norm_oneillT_le_of_isCompact
    (isCompact_Icc.image_of_continuousOn (hγ.contMDiffOn.continuousOn.mono hab))
  set c := ‖curveVelocityWithin I γ s t₀‖
  have hbound (r : ℝ) (hr : r ∈ Icc (min t₀ t) (max t₀ t)) :
      ‖-2 * ⟪h.oneillT (γ r) (V r) (Hvec r), V r⟫_ℝ‖ ≤
        (2 * max C 0 * c) * ‖‖V r‖ ^ 2‖ := by
    have hspeed : ‖curveVelocityWithin I γ s r‖ = c :=
      hγ.norm_curveVelocityWithin_eq hs (hab hr) ht₀
    have hHnorm : ‖Hvec r‖ ≤ c :=
      (Submodule.norm_starProjection_apply_le _ _).trans hspeed.le
    have hTle : ‖h.oneillT (γ r) (V r) (Hvec r)‖ ≤ max C 0 * ‖V r‖ * c :=
      (hC (γ r) (mem_image_of_mem γ hr) (V r) (Hvec r)).trans <|
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hHnorm (mul_nonneg (le_max_right C 0) (norm_nonneg _)))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖V r‖),
      abs_mul, abs_neg, abs_two]
    calc 2 * |⟪h.oneillT (γ r) (V r) (Hvec r), V r⟫_ℝ|
        ≤ 2 * (‖h.oneillT (γ r) (V r) (Hvec r)‖ * ‖V r‖) := by
          gcongr; exact abs_real_inner_le_norm _ _
      _ ≤ 2 * ((max C 0 * ‖V r‖ * c) * ‖V r‖) := by gcongr
      _ = (2 * max C 0 * c) * ‖V r‖ ^ 2 := by ring
  have hVt₀ : ‖V t₀‖ ^ 2 = 0 := by
    have hVz : V t₀ = 0 := (Submodule.starProjection_apply_eq_zero_iff _).mpr h₀
    simp [hVz]
  have hVt : ‖V t‖ ^ 2 = 0 :=
    TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
      (fun r hr ↦ (hderiv r (hab hr)).mono hab) hbound
      ⟨min_le_left t₀ t, le_max_left t₀ t⟩ hVt₀ t ⟨min_le_right t₀ t, le_max_right t₀ t⟩
  exact (Submodule.starProjection_apply_eq_zero_iff _).mp
    (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hVt))

end Geodesics

end TauCeti.IsRiemannianSubmersion

/-! ### 2. Integrable witness: Riemannian product projection -/

namespace TauCeti

section ProductProjection

open TauCeti.Manifold

variable {E H M F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J ∞ N] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- **Integrable witness (horizontal tensor):** for the first projection $\pi_1 : M \times N \to M$
of a Riemannian product, O'Neill's horizontal integrability tensor $A$ vanishes identically. -/
theorem oneillA_fst_eq_zero (p : M × N) :
    (isRiemannianSubmersion_fst (I := I) (J := J) (M := M) (N := N)).oneillA p = 0 :=
  oneillA_fst p

/-- **Integrable witness (vertical tensor):** for the first projection $\pi_1 : M \times N \to M$
of a Riemannian product, O'Neill's vertical tensor $T$ vanishes identically (fibers are totally
geodesic). -/
theorem oneillT_fst_eq_zero (p : M × N) :
    (isRiemannianSubmersion_fst (I := I) (J := J) (M := M) (N := N)).oneillT p = 0 :=
  oneillT_fst p

/-- Non-vacuity witness on nontrivial Euclidean factors: the product projection
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2) \times \mathbb{R} \to
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$ is a Riemannian submersion with
nontrivial fibers whose horizontal O'Neill tensor $A$ and vertical tensor $T$ vanish everywhere. -/
theorem exists_isRiemannianSubmersion_oneillA_eq_zero :
    ∃ (f : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
      (h : IsRiemannianSubmersion (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f),
      Function.Surjective f ∧ (¬Function.Injective f) ∧
        (∀ p, h.oneillA p = 0) ∧ (∀ p, h.oneillT p = 0) := by
  refine ⟨Prod.fst, isRiemannianSubmersion_fst, Prod.fst_surjective, ?_,
    oneillA_fst_eq_zero, oneillT_fst_eq_zero⟩
  intro hinj
  have h01 : ((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) =
      ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) := hinj rfl
  exact zero_ne_one (congrArg Prod.snd h01)

end ProductProjection

end TauCeti

/-! ### 3. Non-integrable witness: Heisenberg submersion $\mathrm{Nil} \to \mathbb{R}^2$ -/

namespace TauCeti.Nil

/-- Base projection $\pi : \mathrm{Nil} \to \mathbb{R}^2$ onto the Euclidean plane
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$ equipped with its $L^2$ Riemannian metric,
sending $(x, y, z) \mapsto (x, y)$. -/
def baseProj (p : Nil) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p.x, p.y]

/-- Explicit coordinate formula for `Nil.baseProj`. -/
theorem baseProj_def (p : Nil) : baseProj p = WithLp.toLp 2 ![p.x, p.y] := by rw [baseProj]

/-- First Euclidean coordinate of `Nil.baseProj`. -/
@[simp, grind =]
theorem baseProj_apply_zero (p : Nil) : (baseProj p).ofLp 0 = p.x := by simp [baseProj]

/-- Second Euclidean coordinate of `Nil.baseProj`. -/
@[simp, grind =]
theorem baseProj_apply_one (p : Nil) : (baseProj p).ofLp 1 = p.y := by simp [baseProj]

private def coordProjCLM : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ),
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))])

private theorem baseProj_eq_coordProjCLM_comp :
    baseProj = coordProjCLM ∘ toProdDiffeomorph := by
  funext p; ext i; fin_cases i
  · simp [coordProjCLM, ← fst_toProd]
  · simp [coordProjCLM, ← fst_snd_toProd]

/-- The Heisenberg base projection $\pi : \mathrm{Nil} \to \mathbb{R}^2$ is $C^\infty$. -/
theorem contMDiff_baseProj :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ baseProj := by
  rw [baseProj_eq_coordProjCLM_comp]
  exact coordProjCLM.contDiff.contMDiff.comp toProdDiffeomorph.contMDiff

private theorem mfderiv_toProdDiffeomorph_apply (p : Nil)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) toProdDiffeomorph p v =
      tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v :=
  congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p →L[ℝ]
      TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (toProd p) ↦ L v)
    (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)).mfderiv_eq

/-- In global coordinates, the differential of $\pi : \mathrm{Nil} \to \mathbb{R}^2$ projects
$(v_1, v_2, v_3)$ to $(v_1, v_2)$. -/
@[simp]
theorem tangentSpaceCastModel_mfderiv_baseProj (p : Nil)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (baseProj p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) baseProj p v) =
      WithLp.toLp 2 ![(tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).1,
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).2.1] := by
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) baseProj p v =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) coordProjCLM (toProdDiffeomorph p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) toProdDiffeomorph p v) := by
    rw [baseProj_eq_coordProjCLM_comp]
    exact DFunLike.congr_fun
      (mfderiv_comp p
        (coordProjCLM.contDiff.contMDiff (n := ∞) |>.mdifferentiableAt (by simp))
        (toProdDiffeomorph.contMDiff.mdifferentiableAt (by simp))) v
  rw [hcomp, mfderiv_toProdDiffeomorph_apply, coordProjCLM.mfderiv_eq]
  ext i; fin_cases i <;> rfl

private theorem mfderiv_baseProj_surjective (p : Nil) :
    Function.Surjective
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) baseProj p) := by
  intro u
  let U := tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (baseProj p) u
  refine ⟨(tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).symm (U.ofLp 0, U.ofLp 1, 0), ?_⟩
  apply (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (baseProj p)).injective
  rw [tangentSpaceCastModel_mfderiv_baseProj, ContinuousLinearEquiv.apply_symm_apply]
  ext i; fin_cases i <;> rfl

/-- **The Heisenberg projection $\pi : \mathrm{Nil} \to \mathbb{R}^2$ is a smooth Riemannian
submersion** from $(\mathrm{Nil}, dx^2 + dy^2 + (dz - x\,dy)^2)$ onto Euclidean $\mathbb{R}^2$. -/
theorem isRiemannianSubmersion_baseProj :
    IsRiemannianSubmersion 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) baseProj := by
  refine ⟨(contMDiff_baseProj.isSubmersionOfComplement_of_surjective_mfderiv (by simp)
      mfderiv_baseProj_surjective).isSubmersion, fun p v hv ↦ ?_⟩
  let zvec : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p :=
    (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).symm (0, 0, 1)
  have hzker : zvec ∈
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) baseProj p).ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    apply (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (baseProj p)).injective
    rw [map_zero, tangentSpaceCastModel_mfderiv_baseProj]
    simp only [zvec, ContinuousLinearEquiv.apply_symm_apply]
    ext i; fin_cases i <;> rfl
  have horth : ⟪zvec, v⟫_ℝ = 0 := hv zvec hzker
  rw [inner_def] at horth
  simp only [zvec, ContinuousLinearEquiv.apply_symm_apply] at horth
  have hv3 : (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).2.2 -
      p.x * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).2.1 = 0 := by linarith
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_def, hv3, zero_mul, add_zero]
  congr 1
  have hcast := tangentSpaceCastModel_mfderiv_baseProj p v
  change ∑ i : Fin 2,
      ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (baseProj p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) baseProj p v)).ofLp i *
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (baseProj p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) baseProj p v)).ofLp i) = _
  rw [hcast, Fin.sum_univ_two]; rfl

/-- The horizontal lift of a base tangent vector $u = (u_0, u_1) \in T_{\pi(p)} \mathbb{R}^2$ at
$p \in \mathrm{Nil}$ is the left-invariant horizontal vector $u_0 E_1(p) + u_1 E_2(p) =
(u_0, u_1, p.x \cdot u_1)$. -/
@[simp]
theorem horizontalLift_baseProj (p : Nil)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (baseProj p)) :
    isRiemannianSubmersion_baseProj.horizontalLift p u =
      mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := Nil)
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (baseProj p) u).ofLp 0,
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (baseProj p) u).ofLp 1, 0) p := by
  symm
  rw [isRiemannianSubmersion_baseProj.eq_horizontalLift_iff]
  refine ⟨?_, ?_⟩
  · intro w hw
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw
    have hw0 := congrArg
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (baseProj p)) hw
    rw [map_zero, tangentSpaceCastModel_mfderiv_baseProj] at hw0
    have hw1 : (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p w).1 = 0 := by
      simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp 0) hw0
    have hw2 : (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p w).2.1 = 0 := by
      simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp 1) hw0
    rw [inner_def, tangentSpaceCastModel_mulInvariantVectorField, hw1, hw2]; ring
  · apply (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (baseProj p)).injective
    rw [tangentSpaceCastModel_mfderiv_baseProj, tangentSpaceCastModel_mulInvariantVectorField]
    ext i; fin_cases i <;> rfl

/-- The horizontal lift of the first standard Euclidean basis vector $e_0 = (1, 0)$ at
$p \in \mathrm{Nil}$ is the left-invariant vector $E_1(p) = (1, 0, 0)$. -/
theorem horizontalLift_baseProj_single_zero (p : Nil) :
    isRiemannianSubmersion_baseProj.horizontalLift p
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (baseProj p)).symm
          (EuclideanSpace.single 0 1)) =
      mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := Nil) (1, 0, 0) p := by
  rw [horizontalLift_baseProj]; simp

/-- The horizontal lift of the second standard Euclidean basis vector $e_1 = (0, 1)$ at
$p \in \mathrm{Nil}$ is the left-invariant vector $E_2(p) = (0, 1, p.x)$. -/
theorem horizontalLift_baseProj_single_one (p : Nil) :
    isRiemannianSubmersion_baseProj.horizontalLift p
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (baseProj p)).symm
          (EuclideanSpace.single 1 1)) =
      mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := Nil) (0, 1, 0) p := by
  rw [horizontalLift_baseProj]; simp

private theorem starProjection_orthogonal_ker_baseProj (p : Nil)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) baseProj p).kerᗮ.starProjection v =
      mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := Nil)
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).1,
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).2.1, 0) p := by
  rw [← isRiemannianSubmersion_baseProj.horizontalLift_mfderiv, horizontalLift_baseProj,
    tangentSpaceCastModel_mfderiv_baseProj]
  rfl

private theorem starProjection_ker_baseProj (p : Nil)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) baseProj p).ker.starProjection v =
      mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := Nil)
        (0, 0, (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).2.2 -
          p.x * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).2.1) p := by
  apply (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).injective
  have hsub :
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) baseProj p).ker.starProjection v =
      v - (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        baseProj p).kerᗮ.starProjection v :=
    eq_sub_of_add_eq (Submodule.starProjection_add_starProjection_orthogonal v)
  rw [hsub, map_sub, starProjection_orthogonal_ker_baseProj,
    tangentSpaceCastModel_mulInvariantVectorField, tangentSpaceCastModel_mulInvariantVectorField]
  ext <;> simp

private theorem contMDiff_mulInvariantVectorField_nil (a : ℝ × ℝ × ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) ∞
      (fun q : Nil ↦ (⟨q, mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := Nil) a q⟩ :
        TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) Nil)) := by
  have heq : mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := Nil) a =
      fun q : Nil ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) q).symm
        (a.1, a.2.1, a.2.2 + q.x * a.2.1) := by
    funext q
    rw [ContinuousLinearEquiv.eq_symm_apply, tangentSpaceCastModel_mulInvariantVectorField]
  rw [heq]
  exact (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞)
    (V := fun p : ℝ × ℝ × ℝ ↦ (a.1, a.2.1, a.2.2 + p.1 * a.2.1))).2 (by fun_prop)

/-- **Totally geodesic fibers of the Heisenberg submersion:** O'Neill's vertical tensor $T$ vanishes
identically at every point $p \in \mathrm{Nil}$. -/
@[simp]
theorem oneillT_baseProj_eq_zero (p : Nil) :
    isRiemannianSubmersion_baseProj.oneillT p = 0 := by
  ext u w
  let W := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p w
  let Y := mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := Nil)
    (W.1, W.2.1, W.2.2 - p.x * W.2.1)
  have hY : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent
      (fun q : Nil ↦ (⟨q, Y q⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) Nil)) p :=
    (contMDiff_mulInvariantVectorField_nil _).mdifferentiable (by simp) p
  have hYp : Y p = w := by
    apply (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).injective
    simp [Y, W, tangentSpaceCastModel_mulInvariantVectorField]
  have hH : (fun q ↦ (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        baseProj q).kerᗮ.starProjection (Y q)) =
      mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := Nil) (W.1, W.2.1, 0) := by
    funext q; rw [starProjection_orthogonal_ker_baseProj]
    simp [Y, tangentSpaceCastModel_mulInvariantVectorField]
  have hV : (fun q ↦ (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        baseProj q).ker.starProjection (Y q)) =
      mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := Nil) (0, 0, W.2.2 - p.x * W.2.1) := by
    funext q; rw [starProjection_ker_baseProj]
    simp [Y, tangentSpaceCastModel_mulInvariantVectorField]
  rw [← hYp, isRiemannianSubmersion_baseProj.oneillT_apply hY, hH, hV,
    starProjection_ker_baseProj p u,
    leviCivitaConnection_mulInvariantVectorField, leviCivitaConnection_mulInvariantVectorField,
    starProjection_orthogonal_ker_baseProj, starProjection_ker_baseProj]
  apply (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).injective
  simp [tangentSpaceCastModel_mulInvariantVectorField]

/-- **Non-integrability of the Heisenberg horizontal distribution:** on the horizontal orthonormal
frame $E_1 = \partial_x$, $E_2 = \partial_y + x \partial_z$, O'Neill's horizontal tensor equals
$A_p(E_1, E_2) = \frac{1}{2} E_3$, where $E_3 = \partial_z$ spans the vertical fiber. -/
theorem oneillA_baseProj_mulInvariantVectorField (p : Nil) :
    isRiemannianSubmersion_baseProj.oneillA p
        (mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := Nil) (1, 0, 0) p)
        (mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := Nil) (0, 1, 0) p) =
      (1 / 2 : ℝ) • mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := Nil) (0, 0, 1) p := by
  let Y := mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := Nil) (0, 1, 0)
  have hY : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent
      (fun q : Nil ↦ (⟨q, Y q⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) Nil)) p :=
    (contMDiff_mulInvariantVectorField_nil _).mdifferentiable (by simp) p
  have hYh : ∀ q, Y q ∈ (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      baseProj q).kerᗮ := fun q ↦ by
    rw [← Submodule.starProjection_eq_self_iff, starProjection_orthogonal_ker_baseProj]
    simp [Y, tangentSpaceCastModel_mulInvariantVectorField]
  have hXh : mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := Nil) (1, 0, 0) p ∈
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) baseProj p).kerᗮ := by
    rw [← Submodule.starProjection_eq_self_iff, starProjection_orthogonal_ker_baseProj]
    simp [tangentSpaceCastModel_mulInvariantVectorField]
  rw [isRiemannianSubmersion_baseProj.oneillA_apply_of_eventually_mem_orthogonal_ker hY
      (.of_forall hYh),
    Submodule.starProjection_eq_self_iff.mpr hXh,
    leviCivitaConnection_mulInvariantVectorField, starProjection_ker_baseProj]
  apply (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).injective
  simp [tangentSpaceCastModel_mulInvariantVectorField]

/-- At every point $p \in \mathrm{Nil}$, $A_p(E_1(p), E_2(p)) \neq 0$. -/
theorem oneillA_baseProj_ne_zero (p : Nil) :
    isRiemannianSubmersion_baseProj.oneillA p
        (mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := Nil) (1, 0, 0) p)
        (mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := Nil) (0, 1, 0) p) ≠ 0 := by
  rw [oneillA_baseProj_mulInvariantVectorField]
  intro hzero
  have hcast := congrArg (fun v ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).2.2) hzero
  simp [tangentSpaceCastModel_mulInvariantVectorField] at hcast

/-- The squared vertical norm of O'Neill's integrability tensor on the horizontal frame $(E_1, E_2)$
of $\mathrm{Nil}$ is $\|A_p(E_1, E_2)\|^2 = 1/4$. -/
theorem norm_sq_oneillA_baseProj_mulInvariantVectorField (p : Nil) :
    ‖isRiemannianSubmersion_baseProj.oneillA p
        (mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := Nil) (1, 0, 0) p)
        (mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := Nil) (0, 1, 0) p)‖ ^ 2 =
      1 / 4 := by
  rw [← real_inner_self_eq_norm_sq, oneillA_baseProj_mulInvariantVectorField,
    real_inner_smul_left, real_inner_smul_right, inner_def,
    tangentSpaceCastModel_mulInvariantVectorField]
  ring

private theorem orthonormal_horizontal_frame_nil (p : Nil) :
    Orthonormal ℝ ![mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := Nil) (1, 0, 0) p,
      mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := Nil) (0, 1, 0) p] := by
  let e₀ := mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := Nil) (1, 0, 0) p
  let e₁ := mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := Nil) (0, 1, 0) p
  have hn0 : ‖e₀‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, inner_def]
    simp [e₀, tangentSpaceCastModel_mulInvariantVectorField]
  have hn1 : ‖e₁‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, inner_def]
    have h1 : (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p e₁) = (0, 1, p.x) := by
      simp [e₁, tangentSpaceCastModel_mulInvariantVectorField]
    rw [h1]; norm_num
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := by
    simp [e₀, e₁, inner_def, tangentSpaceCastModel_mulInvariantVectorField]
  refine ⟨fun i ↦ by fin_cases i <;> assumption, fun {i j} hij ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h01
  · exact (real_inner_comm _ _).trans h01
  · exact absurd rfl hij

/-- **Horizontal sectional curvature of $\mathrm{Nil}$:** on the horizontal plane spanned by
$E_1(p)$ and $E_2(p)$, the sectional curvature of $\mathrm{Nil}$ equals $-3/4$. -/
theorem sectionalCurvature_baseProj_mulInvariantVectorField (p : Nil) :
    (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) Nil).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ)) p
        (mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := Nil) (1, 0, 0) p)
        (mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := Nil) (0, 1, 0) p) = -3 / 4 := by
  rw [sectionalCurvature_eq_of_orthonormal _ _ _ _ _ (orthonormal_horizontal_frame_nil p),
    inner_def, curvatureTensor_eq]
  simp [tangentSpaceCastModel_mulInvariantVectorField]

/-- **Strict Gray–O'Neill sectional curvature gap for the Heisenberg submersion:** at every
$p \in \mathrm{Nil}$, the horizontal plane spanned by $E_1(p), E_2(p)$ has sectional curvature
$-3/4$, strictly less than the flat Euclidean base sectional curvature $0$ of $(e_0, e_1)$, with
exact difference $3 \|A_p(E_1, E_2)\|^2 = 3/4$. -/
theorem sectionalCurvature_baseProj_lt_base (p : Nil) :
    let e₀ := (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (baseProj p)).symm
      (EuclideanSpace.single 0 1)
    let e₁ := (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (baseProj p)).symm
      (EuclideanSpace.single 1 1)
    (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) Nil).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ)) p
        (isRiemannianSubmersion_baseProj.horizontalLift p e₀)
        (isRiemannianSubmersion_baseProj.horizontalLift p e₁) = -3 / 4 ∧
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2))).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (baseProj p) e₀ e₁ = 0 ∧
      (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) Nil).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ)) p
          (isRiemannianSubmersion_baseProj.horizontalLift p e₀)
          (isRiemannianSubmersion_baseProj.horizontalLift p e₁) <
        (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (EuclideanSpace ℝ (Fin 2))).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          (baseProj p) e₀ e₁ := by
  intro e₀ e₁
  have hK_nil : (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) Nil).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ)) p
      (isRiemannianSubmersion_baseProj.horizontalLift p e₀)
      (isRiemannianSubmersion_baseProj.horizontalLift p e₁) = -3 / 4 := by
    rw [horizontalLift_baseProj_single_zero, horizontalLift_baseProj_single_one]
    exact sectionalCurvature_baseProj_mulInvariantVectorField p
  have hK_eucl : (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (baseProj p) e₀ e₁ = 0 := by
    rw [sectionalCurvature_apply,
      TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space]
    simp
  exact ⟨hK_nil, hK_eucl, by linarith⟩

/-- Non-integrable witness: on the nontrivial Heisenberg manifold $\mathrm{Nil}$, the Riemannian
submersion $\pi : \mathrm{Nil} \to \mathbb{R}^2$ has totally geodesic fibers ($T = 0$) yet non-zero
horizontal integrability tensor $A_p \neq 0$ at every point. -/
theorem exists_oneillA_baseProj_ne_zero :
    ∃ p : Nil, isRiemannianSubmersion_baseProj.oneillT p = 0 ∧
      isRiemannianSubmersion_baseProj.oneillA p ≠ 0 := by
  refine ⟨1, oneillT_baseProj_eq_zero 1, ?_⟩
  intro hA
  exact oneillA_baseProj_ne_zero 1 (by simp [hA])

end TauCeti.Nil
