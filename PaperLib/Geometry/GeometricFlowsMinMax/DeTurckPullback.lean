module

public import PaperLib.Geometry.GeometricFlowsMinMax.CurvatureVariation
public import PaperLib.Geometry.GeometricFlowsMinMax.DeTurckField
public import PaperLib.Geometry.GeometricFlowsMinMax.SeeleyExtension
public import TauCeti.Geometry.Manifold.Flow.TimeDependent
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# DeTurck Pullback and Diffeomorphism Invariance of Ricci Flow

1. **Diffeomorphism invariance of Ricci curvature**: `metricRicciCLM_pullback_of_isInvertible` and
   `metricRicciCLM_pullback`.
2. **Time-dependent pullback calculus**: chart formula for `metricLieDeriv`
   (`lieDerivMetric_eq_chartFormula`), joint `C^∞` smoothness of
   `(t, x) ↦ (g_D t).pullback (φ t)` (`contMDiffOn_pullback_timeDependentFlow`), and time
   derivative `hasDerivWithinAt_pullback_timeDependentFlow`.
3. **DeTurck Pullback Theorem (`isSmoothRicciFlowOn_pullback_of_ricciDeTurck`)**: pulls back a
   smooth Ricci–DeTurck flow on `Icc 0 T` on a compact boundaryless manifold to a smooth Ricci
   flow `IsSmoothRicciFlowOn g (Ico 0 T)` with `g 0 = g₀`.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold Module Filter Set TauCeti Topology
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti.Manifold

/-! ### 1. Diffeomorphism Invariance of Ricci Curvature -/

section PullbackRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- **Naturality of `metricRicciCLM` under local diffeomorphisms**: for any smooth map
`f : M → N` with invertible differential at every point, the Ricci tensor of the pullback metric
`f^* g` equals the pullback of the Ricci tensor of `g`. -/
theorem metricRicciCLM_pullback_of_isInvertible [T2Space M] [T2Space N]
    (g : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    {f : M → N} (hf : ContMDiff I J (∞ + 1) f)
    (hinv : ∀ x, (mfderiv I J f x).IsInvertible)
    (x : M) (v w : TangentSpace I x) :
    metricRicciCLM (g.pullback f hf fun y ↦ (hinv y).injective) x v w =
      metricRicciCLM g (f x) (mfderiv I J f x v) (mfderiv I J f x w) := by
  let g₁ := g.pullback f hf fun y ↦ (hinv y).injective
  let _ : T2Space (WithMetric g₁) := (WithMetric.homeomorph g₁).symm.t2Space
  let _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space
  let Φ : WithMetric g₁ → WithMetric g :=
    fun p ↦ WithMetric.toWithMetric g (f p.ofWithMetric)
  have hf_inf : ContMDiff I J ∞ f := hf.of_le le_self_add
  have hΦ_cm : ContMDiff I J ∞ Φ :=
    WithMetric.contMDiff_toWithMetric.comp (hf_inf.comp WithMetric.contMDiff_ofWithMetric)
  have hΦ_mfderiv (p : WithMetric g₁) :
      mfderiv I J Φ p =
        (mfderiv J J (WithMetric.toWithMetric g) (f p.ofWithMetric)).comp
          ((mfderiv I J f p.ofWithMetric).comp (mfderiv I I WithMetric.ofWithMetric p)) := by
    have h1 : MDifferentiableAt J J (WithMetric.toWithMetric g) (f p.ofWithMetric) :=
      (WithMetric.contMDiff_toWithMetric (g := g) (k := ∞)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt I J f p.ofWithMetric := hf_inf.mdifferentiableAt (by simp)
    have h3 : MDifferentiableAt I I (WithMetric.ofWithMetric : WithMetric g₁ → M) p :=
      (WithMetric.contMDiff_ofWithMetric (g := g₁) (k := ∞)).mdifferentiableAt (by simp)
    rw [show Φ = (WithMetric.toWithMetric g) ∘ (f ∘ WithMetric.ofWithMetric) from rfl,
      mfderiv_comp p h1 (h2.comp p h3), mfderiv_comp p h2 h3]
    rfl
  have hΦ_inv (p : WithMetric g₁) : (mfderiv I J Φ p).IsInvertible := by
    rw [hΦ_mfderiv]
    obtain ⟨e, he⟩ := hinv p.ofWithMetric
    refine ⟨((ContinuousLinearEquiv.refl ℝ _).trans e).trans (ContinuousLinearEquiv.refl ℝ _), ?_⟩
    ext u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_toWithMetric_apply, ← he]
    rfl
  have hΦ_isom : TauCeti.IsLocalRiemannianIsometry I J Φ :=
    { contMDiff := hΦ_cm
      isInvertible_mfderiv := hΦ_inv
      inner_mfderiv := fun p u₁ u₂ ↦ by
        rw [hΦ_mfderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          WithMetric.inner_def, WithMetric.inner_def,
          WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
          WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
        exact (g.pullback_inner f hf _ p.ofWithMetric _ _).symm }
  have hric := hΦ_isom.ricciTensor_mfderiv (WithMetric.toWithMetric g₁ x)
    (mfderiv I I (WithMetric.toWithMetric g₁) x v)
    (mfderiv I I (WithMetric.toWithMetric g₁) x w)
  have hvΦ : mfderiv I J Φ (WithMetric.toWithMetric g₁ x)
      (mfderiv I I (WithMetric.toWithMetric g₁) x v) =
      mfderiv J J (WithMetric.toWithMetric g) (f x) (mfderiv I J f x v) := by
    rw [hΦ_mfderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric, WithMetric.ofWithMetric_toWithMetric]
  have hwΦ : mfderiv I J Φ (WithMetric.toWithMetric g₁ x)
      (mfderiv I I (WithMetric.toWithMetric g₁) x w) =
      mfderiv J J (WithMetric.toWithMetric g) (f x) (mfderiv I J f x w) := by
    rw [hΦ_mfderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric, WithMetric.ofWithMetric_toWithMetric]
  have hpt : Φ (WithMetric.toWithMetric g₁ x) = WithMetric.toWithMetric g (f x) := rfl
  rw [hpt, hvΦ, hwΦ] at hric
  rw [metricRicciCLM_eq_toNondegenerateMetric, metricRicciCLM_eq_toNondegenerateMetric,
    ricciTensor_toNondegenerateMetric_eq_withMetric g₁ x v w,
    ricciTensor_toNondegenerateMetric_eq_withMetric g (f x)
      (mfderiv I J f x v) (mfderiv I J f x w)]
  exact hric.symm

/-- **Diffeomorphism invariance of `metricRicciCLM`**: for any `C^∞` diffeomorphism `φ`,
`Ric(φ^* g)_x(v, w) = Ric(g)_{φ x}(dφ_x v, dφ_x w)`. -/
theorem metricRicciCLM_pullback [T2Space M] [T2Space N]
    (g : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    (φ : M ≃ₘ^∞⟮I, J⟯ N) (hf : ContMDiff I J (∞ + 1) φ)
    (hinj : ∀ x, Function.Injective (mfderiv I J φ x))
    (x : M) (v w : TangentSpace I x) :
    metricRicciCLM (g.pullback φ hf hinj) x v w =
      metricRicciCLM g (φ x) (mfderiv I J φ x v) (mfderiv I J φ x w) :=
  metricRicciCLM_pullback_of_isInvertible g hf (fun _ ↦ φ.isInvertible_mfderiv (by simp)) x v w

end PullbackRicci

/-! ### 2. Time-Dependent Pullback Calculus -/

section PullbackCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- At the center `y` of the tangent trivialization, `e.symm y` is the identity on `E`. -/
private theorem trivializationAt_symm_self (y : M) (u : E) :
    (trivializationAt E (TangentSpace I) y).symm y u = u := by
  have hbase : y ∈ (trivializationAt E (TangentSpace I) y).baseSet :=
    mem_baseSet_trivializationAt _ _ y
  have h1 : (trivializationAt E (TangentSpace I) y).symm y u =
      tangentCoordChange I y y y u := by
    rw [← (trivializationAt E (TangentSpace I) y).symmL_apply (R := ℝ) hbase,
      TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source H y)]
    rfl
  have h2 : tangentCoordChange I y y y u = u :=
    tangentCoordChange_self (I := I) (x := y) (v := u) (mem_extChartAt_source y)
  exact h1.trans h2

omit [FiniteDimensional ℝ E] in
/-- At the center `y` of the tangent trivialization, `e ⟨y, u⟩` has fiber coordinate `u`. -/
private theorem trivializationAt_snd_self (y : M) (u : TangentSpace I y) :
    (trivializationAt E (TangentSpace I) y ⟨y, u⟩).2 = (u : E) := by
  have hbase : y ∈ (trivializationAt E (TangentSpace I) y).baseSet :=
    mem_baseSet_trivializationAt _ _ y
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
      (trivializationAt E (TangentSpace I) y) hbase,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (mem_chart_source H y)]
  exact tangentCoordChange_self (mem_extChartAt_source y)

omit [FiniteDimensional ℝ E] in
/-- Express `mfderiv I I f y u` via the chart-coordinate Jacobian of `f` at `z₀ = extChartAt I y y`
when `f y` lies in the chart source at `y`. -/
private theorem mfderiv_eq_symm_fderiv_extChartAt [I.Boundaryless] {f : M → M} {y : M}
    (hf : MDifferentiableAt I I f y) (hfy : f y ∈ (extChartAt I y).source)
    (u : TangentSpace I y) :
    mfderiv I I f y u =
      (trivializationAt E (TangentSpace I) y).symm (f y)
        (fderiv ℝ (fun z ↦ extChartAt I y (f ((extChartAt I y).symm z)))
          (extChartAt I y y) (trivializationAt E (TangentSpace I) y ⟨y, u⟩).2) := by
  let e := trivializationAt E (TangentSpace I) y
  have hfy_ch : f y ∈ (chartAt H y).source := by simpa using hfy
  have hfy_base : f y ∈ e.baseSet := by simpa [e] using hfy
  have hg : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I y ∘ f) y :=
    (mdifferentiableAt_extChartAt hfy_ch).comp y hf
  have h1 : (e ⟨f y, mfderiv I I f y u⟩).2 =
      (mfderiv I 𝓘(ℝ, E) (extChartAt I y) (f y)) (mfderiv I I f y u) := by
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hfy_base,
      TangentBundle.continuousLinearMapAt_trivializationAt hfy_ch]
    rfl
  have h2 : (mfderiv I 𝓘(ℝ, E) (extChartAt I y) (f y)) (mfderiv I I f y u) =
      (mfderiv I 𝓘(ℝ, E) (extChartAt I y ∘ f) y) u := by
    rw [mfderiv_comp y (mdifferentiableAt_extChartAt hfy_ch) hf]
    rfl
  have h3 : (mfderiv I 𝓘(ℝ, E) (extChartAt I y ∘ f) y) u =
      fderiv ℝ (fun z ↦ extChartAt I y (f ((extChartAt I y).symm z)))
        (extChartAt I y y) u := by
    have hgv := hg.mvfderiv
    rw [I.range_eq_univ, fderivWithin_univ] at hgv
    exact congrArg (fun L : TangentSpace I y →L[ℝ] E ↦ L u) hgv
  have hchart := h1.trans (h2.trans h3)
  rw [trivializationAt_snd_self y u, ← hchart, e.symm_apply_apply_mk hfy_base]

/-- **Chart formula for `metricLieDeriv`**: in the preferred chart centered at `y`,
`(ℒ_W g)_y(v, w) = (D_{z₀} G)(W_ch z₀) v_E w_E + G z₀ (D_{z₀} W_ch v_E) w_E +
G z₀ v_E (D_{z₀} W_ch w_E)` where `v_E, w_E` are the coordinates of `v, w` at `y`. -/
theorem lieDerivMetric_eq_chartFormula [I.Boundaryless]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {W : Π x : M, TangentSpace I x} {y : M} (hW : MDiffAt (T% W) y)
    (v w : TangentSpace I y) :
    let e := trivializationAt E (TangentSpace I) y
    let G := g.toNondegenerateMetric.chartMetric y
    let Wch : E → E := fun z ↦
      VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I y).symm W (range I) z
    let z₀ := extChartAt I y y
    let vE : E := (e ⟨y, v⟩).2
    let wE : E := (e ⟨y, w⟩).2
    metricLieDeriv g W y v w =
      fderiv ℝ G z₀ (Wch z₀) vE wE +
        G z₀ (fderiv ℝ Wch z₀ vE) wE +
        G z₀ vE (fderiv ℝ Wch z₀ wE) := by
  intro e G Wch z₀ vE wE
  let b := finBasis ℝ E
  let ι := Fin (finrank ℝ E)
  have hy_src : y ∈ (extChartAt I y).source := mem_extChartAt_source y
  have hbase : y ∈ e.baseSet := mem_baseSet_trivializationAt _ _ y
  have hint : z₀ ∈ interior (range I) := by rw [I.range_eq_univ, interior_univ]; exact mem_univ _
  have hframe_self (j : ι) : e.localFrame b j y = e.symm y (b j) := by
    rw [← symmL_basis_eq_localFrame b hbase j, e.symmL_apply hbase]
  have hWch_ev : Wch =ᶠ[𝓝 z₀]
      fun z ↦ (e ⟨(extChartAt I y).symm z, W ((extChartAt I y).symm z)⟩).2 := by
    filter_upwards [extChartAt_target_mem_nhds y] with z hz
    have hsrc := (extChartAt I y).map_target hz
    have h := VectorField.mpullbackWithin_extChartAt_symm_apply W hsrc
    rwa [(extChartAt I y).right_inv hz] at h
  have hWch_diff : DifferentiableAt ℝ Wch z₀ := by
    have hwCoord : MDifferentiableAt I 𝓘(ℝ, E) (fun y' ↦ (e ⟨y', W y'⟩).2) y :=
      (e.mdifferentiableAt_section_iff I W hbase).mp hW
    have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I y).symm z₀ := by
      have h := mdifferentiableWithinAt_extChartAt_symm (I := I) (x := y) (mem_extChartAt_target y)
      rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at h
    have hcomp : DifferentiableAt ℝ
        (fun z ↦ (e ⟨(extChartAt I y).symm z, W ((extChartAt I y).symm z)⟩).2) z₀ :=
      mdifferentiableAt_iff_differentiableAt.mp
        (hwCoord.comp_of_eq z₀ hsymm (extChartAt_to_inv y))
    exact hcomp.congr_of_eventuallyEq hWch_ev
  have hG_diff : DifferentiableAt ℝ G z₀ :=
    ((g.toNondegenerateMetric.contDiffOn_chartMetric y).contDiffAt
      (extChartAt_target_mem_nhds y)).differentiableAt (by simp)
  have hbasis_eq (j k : ι) :
      metricLieDeriv g W y (e.localFrame b j y) (e.localFrame b k y) =
        fderiv ℝ G z₀ (Wch z₀) (b j) (b k) +
          G z₀ (fderiv ℝ Wch z₀ (b j)) (b k) +
          G z₀ (b j) (fderiv ℝ Wch z₀ (b k)) := by
    have hlie_split :
        metricLieDeriv g W y (e.localFrame b j y) (e.localFrame b k y) =
          g.inner y (g.toNondegenerateMetric.leviCivitaConnection W y (e.localFrame b j y))
              (e.localFrame b k y) +
            g.inner y (g.toNondegenerateMetric.leviCivitaConnection W y (e.localFrame b k y))
              (e.localFrame b j y) := by
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      have hlc : g.toNondegenerateMetric.IsLeviCivitaConnection (leviCivitaConnection I M) :=
        (ContMDiffNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner fun x u₁ u₂ ↦
          g.toNondegenerateMetric_apply x u₁ u₂).mpr (isLeviCivitaConnection_leviCivitaConnection I)
      have heq (u : TangentSpace I y) :
          g.toNondegenerateMetric.leviCivitaConnection W y u =
            leviCivitaConnection I M W y u :=
        g.toNondegenerateMetric.isLeviCivitaConnection_leviCivitaConnection.uniqueness hlc hW u
      rw [lieDerivMetric_eq_leviCivita g (fun _ _ _ ↦ rfl) hW, ← heq, ← heq,
        real_inner_comm (g.toNondegenerateMetric.leviCivitaConnection W y (e.localFrame b k y))
          (e.localFrame b j y)]
      rfl
    rw [hlie_split, inner_leviCivita_localFrame_eq_sum b g hy_src hint hW j k,
      inner_leviCivita_localFrame_eq_sum b g hy_src hint hW k j]
    let Gmat : Matrix ι ι ℝ := LinearMap.toMatrix₂ b b (G z₀).toBilinForm
    let dG : ι → ι → ι → ℝ := fun m a c ↦ fderiv ℝ (fun z ↦ G z (b a) (b c)) z₀ (b m)
    have hG_det : Gmat.det ≠ 0 :=
      (LinearMap.nondegenerate_iff_det_ne_zero b).1
        (g.toNondegenerateMetric.nondegenerate_chartMetric (mem_extChartAt_target y))
    have hmulR : Gmat * Gmat⁻¹ = 1 :=
      Matrix.mul_nonsing_inv Gmat (isUnit_iff_ne_zero.mpr hG_det)
    have hdG_symm (m a c : ι) : dG m a c = dG m c a := by
      have hev : (fun z ↦ G z (b a) (b c)) =ᶠ[𝓝 z₀] fun z ↦ G z (b c) (b a) := by
        filter_upwards [extChartAt_target_mem_nhds y] with z hz
        exact (g.toNondegenerateMetric.isSymm_chartMetric hz).eq (b a) (b c)
      exact congrArg (fun L : E →L[ℝ] ℝ ↦ L (b m)) hev.fderiv_eq
    have hΓ_sum (a c s : ι) :
        ∑ r, Gmat a r * christoffelOfJet Gmat dG c s r =
          2⁻¹ * (dG c s a + dG s c a - dG a c s) := by
      calc ∑ r, Gmat a r * christoffelOfJet Gmat dG c s r
          = ∑ r, 2⁻¹ * ∑ l, Gmat a r * Gmat⁻¹ r l * (dG c s l + dG s c l - dG l c s) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [christoffelOfJet_def, mul_left_comm, Finset.mul_sum]
            exact congrArg (2⁻¹ * ·) (Finset.sum_congr rfl fun l _ ↦ by ring)
        _ = 2⁻¹ * ∑ l, (∑ r, Gmat a r * Gmat⁻¹ r l) * (dG c s l + dG s c l - dG l c s) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            exact congrArg (2⁻¹ * ·) (Finset.sum_congr rfl fun l _ ↦ by rw [Finset.sum_mul])
        _ = 2⁻¹ * ∑ l, (if a = l then (1 : ℝ) else 0) * (dG c s l + dG s c l - dG l c s) := by
            congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
            have h1 := congrArg (fun M : Matrix ι ι ℝ ↦ M a l) hmulR
            simpa only [Matrix.mul_apply, Matrix.one_apply] using
              congrArg (· * (dG c s l + dG s c l - dG l c s)) h1
        _ = 2⁻¹ * (dG c s a + dG s c a - dG a c s) := by simp
    have hmvf (r a : ι) :
        mvfderiv I (fun y' ↦ e.localFrameCoeff I b r y' (W y')) y (e.localFrame b a y) =
          b.repr (fderiv ℝ Wch z₀ (b a)) r := by
      have hcoeff_mdiff : MDifferentiableAt I 𝓘(ℝ)
          (fun y' ↦ e.localFrameCoeff I b r y' (W y')) y := by
        have h1 : (fun y' ↦ e.localFrameCoeff I b r y' (W y')) =ᶠ[𝓝 y]
            fun y' ↦ (b.coord r).toContinuousLinearMap ((e ⟨y', W y'⟩).2) := by
          filter_upwards [e.open_baseSet.mem_nhds hbase] with y' hy'
          rw [e.localFrameCoeff_eq_coeff (I := I) (b := b) (s := W) hy']; rfl
        exact ((b.coord r).toContinuousLinearMap.mdifferentiableAt.comp y
          ((e.mdifferentiableAt_section_iff I W hbase).mp hW)).congr_of_eventuallyEq h1
      rw [hframe_self a, trivializationAt_symm_self, hcoeff_mdiff.mvfderiv, I.range_eq_univ,
        fderivWithin_univ]
      have hcomp_ev : (writtenInExtChartAt I 𝓘(ℝ) y (fun y' ↦ e.localFrameCoeff I b r y' (W y')))
          =ᶠ[𝓝 z₀] fun z ↦ (b.coord r).toContinuousLinearMap (Wch z) := by
        filter_upwards [extChartAt_target_mem_nhds y, hWch_ev] with z hz hzW
        have hsrc : (extChartAt I y).symm z ∈ e.baseSet := by
          simpa [e] using (extChartAt I y).map_target hz
        simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
          Function.comp_apply, id_eq, e.localFrameCoeff_eq_coeff (I := I) (b := b) (s := W) hsrc,
          hzW]
        rfl
      rw [hcomp_ev.fderiv_eq]
      have hfd := ((b.coord r).toContinuousLinearMap.hasFDerivAt.comp z₀ hWch_diff.hasFDerivAt)
      exact congrArg (fun L : E →L[ℝ] ℝ ↦ L (b a)) hfd.fderiv
    have hcoeff_self (s : ι) : e.localFrameCoeff I b s y (W y) = b.repr (Wch z₀) s := by
      have hW0 : Wch z₀ = (e ⟨y, W y⟩).2 :=
        VectorField.mpullbackWithin_extChartAt_symm_apply W hy_src
      rw [e.localFrameCoeff_eq_coeff (I := I) (b := b) (s := W) hbase, hW0]
    have hG_repr (a : ι) (u : E) : ∑ r, Gmat a r * b.repr u r = G z₀ (b a) u := by
      conv_rhs => rw [← b.sum_repr u]
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      simp only [Gmat, LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply]
    have hG_fderiv_sum :
        ∑ s, dG s j k * b.repr (Wch z₀) s = fderiv ℝ G z₀ (Wch z₀) (b j) (b k) := by
      let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ (b k)).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b j))
      have hev_fd : fderiv ℝ (fun z ↦ G z (b j) (b k)) z₀ = ev.comp (fderiv ℝ G z₀) :=
        (ev.hasFDerivAt.comp z₀ hG_diff.hasFDerivAt).fderiv
      conv_rhs => rw [← b.sum_repr (Wch z₀)]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [dG, hev_fd, ContinuousLinearMap.comp_apply, ev, ContinuousLinearMap.apply_apply,
        mul_comm]
    have hsplit_sum (a c : ι) :
        ∑ r, Gmat a r * (mvfderiv I (fun y' ↦ e.localFrameCoeff I b r y' (W y')) y
            (e.localFrame b c y) +
          ∑ s, christoffelOfJet Gmat dG c s r * e.localFrameCoeff I b s y (W y)) =
        G z₀ (b a) (fderiv ℝ Wch z₀ (b c)) +
          ∑ s, (∑ r, Gmat a r * christoffelOfJet Gmat dG c s r) * b.repr (Wch z₀) s := by
      simp_rw [mul_add, Finset.sum_add_distrib, hmvf, hG_repr, hcoeff_self, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    change (∑ r, Gmat k r * (mvfderiv I (fun y' ↦ e.localFrameCoeff I b r y' (W y')) y
          (e.localFrame b j y) +
        ∑ s, christoffelOfJet Gmat dG j s r * e.localFrameCoeff I b s y (W y))) +
      (∑ r, Gmat j r * (mvfderiv I (fun y' ↦ e.localFrameCoeff I b r y' (W y')) y
          (e.localFrame b k y) +
        ∑ s, christoffelOfJet Gmat dG k s r * e.localFrameCoeff I b s y (W y))) = _
    rw [hsplit_sum k j, hsplit_sum j k]
    have hsym_jk : G z₀ (b k) (fderiv ℝ Wch z₀ (b j)) = G z₀ (fderiv ℝ Wch z₀ (b j)) (b k) :=
      (g.toNondegenerateMetric.isSymm_chartMetric (mem_extChartAt_target y)).eq _ _
    have hchrist :
        (∑ s, (∑ r, Gmat k r * christoffelOfJet Gmat dG j s r) * b.repr (Wch z₀) s) +
          (∑ s, (∑ r, Gmat j r * christoffelOfJet Gmat dG k s r) * b.repr (Wch z₀) s) =
        fderiv ℝ G z₀ (Wch z₀) (b j) (b k) := by
      rw [← Finset.sum_add_distrib, ← hG_fderiv_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hΓ_sum k j s, hΓ_sum j k s, ← add_mul]
      congr 1
      rw [hdG_symm j s k, hdG_symm k s j, hdG_symm s k j]
      ring
    linarith [hsym_jk, hchrist]
  have hvec_expand (u : TangentSpace I y) :
      u = ∑ j, b.repr (e ⟨y, u⟩).2 j • e.localFrame b j y := by
    have h1 : (e ⟨y, u⟩).2 = ∑ j, b.repr (e ⟨y, u⟩).2 j • b j := (b.sum_repr _).symm
    have h2 := congrArg (e.symmL ℝ y) h1
    rw [e.symmL_apply hbase, e.symm_apply_apply_mk hbase, map_sum] at h2
    refine h2.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [map_smul, e.symmL_apply hbase, hframe_self j]
  have hbilin_L : metricLieDeriv g W y v w =
      ∑ j, ∑ k, b.repr vE j * b.repr wE k *
        metricLieDeriv g W y (e.localFrame b j y) (e.localFrame b k y) := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    rw [lieDerivMetric_eq_leviCivita g (fun _ _ _ ↦ rfl) hW]
    conv_lhs => rw [hvec_expand v, hvec_expand w]
    simp_rw [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      ← Finset.sum_add_distrib, lieDerivMetric_eq_leviCivita g (fun _ _ _ ↦ rfl) hW]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      simp only [vE, wE]; ring
  rw [hbilin_L]
  have hbilin_R (B : E →L[ℝ] E →L[ℝ] ℝ) :
      B vE wE = ∑ j, ∑ k, b.repr vE j * b.repr wE k * B (b j) (b k) := by
    conv_lhs => rw [← b.sum_repr vE, ← b.sum_repr wE]
    simp_rw [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hT2 : G z₀ (fderiv ℝ Wch z₀ vE) wE = ((G z₀).comp (fderiv ℝ Wch z₀)) vE wE := rfl
  have hT3 : G z₀ vE (fderiv ℝ Wch z₀ wE) =
      ((ContinuousLinearMap.precomp ℝ (fderiv ℝ Wch z₀)).comp (G z₀)) vE wE := rfl
  rw [hT2, hT3, hbilin_R (fderiv ℝ G z₀ (Wch z₀)),
    hbilin_R ((G z₀).comp (fderiv ℝ Wch z₀)),
    hbilin_R ((ContinuousLinearMap.precomp ℝ (fderiv ℝ Wch z₀)).comp (G z₀))]
  simp_rw [← Finset.sum_add_distrib, hbasis_eq]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply]
  ring

omit [FiniteDimensional ℝ E] in
/-- **Joint `C^∞` smoothness of pulled-back bilinear forms within a subset**: `ContMDiffWithinAt`
counterpart of `Bundle.contMDiffAt_trivializationAt_bilinearForm_pullback`. -/
private theorem contMDiffWithinAt_trivializationAt_bilinearForm_pullback
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] {S : Set P} {p₀ : P}
    {g f : P → M}
    {b : ∀ p : P, TangentSpace I (f p) →L[ℝ] TangentSpace I (f p) →L[ℝ] ℝ}
    {L : ∀ p : P, TangentSpace I (g p) →L[ℝ] TangentSpace I (f p)}
    (hg : ContinuousWithinAt g S p₀)
    (hb : ContMDiffWithinAt IP (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) (f p) (b p)) S p₀)
    (hL : ContMDiffWithinAt IP 𝓘(ℝ, E →L[ℝ] E) ∞ (inTangentCoordinates I I g f L p₀) S p₀) :
    ContMDiffWithinAt IP 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun p ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (g p₀)
        ⟨g p, (ContinuousLinearMap.precomp ℝ (L p)).comp ((b p).comp (L p))⟩).2) S p₀ := by
  obtain ⟨hfn, hb'⟩ := contMDiffWithinAt_totalSpace_iff.1 hb
  have hcomp :=
    ContinuousLinearMap.contDiff_precomp_comp.contMDiff.contMDiffAt.comp_contMDiffWithinAt
      p₀ (hb'.prodMk_space hL)
  have heq (y : P)
      (hy : g y ∈ (trivializationAt E (TangentSpace I : M → Type _) (g p₀)).baseSet)
      (hfy : f y ∈ (trivializationAt E (TangentSpace I : M → Type _) (f p₀)).baseSet) :
      (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (g p₀)
          ⟨g y, (ContinuousLinearMap.precomp ℝ (L y)).comp ((b y).comp (L y))⟩).2 =
        (ContinuousLinearMap.precomp ℝ (inTangentCoordinates I I g f L p₀ y)).comp
          (((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
            (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (f p₀)
            ⟨f y, b y⟩).2).comp (inTangentCoordinates I I g f L p₀ y)) := by
    have hyhom : g y ∈ (trivializationAt (E →L[ℝ] ℝ)
        (fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) (g p₀)).baseSet := by simpa using hy
    have hfyhom : f y ∈ (trivializationAt (E →L[ℝ] ℝ)
        (fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) (f p₀)).baseSet := by simpa using hfy
    ext v w
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, inTangentCoordinates,
      Function.comp_apply, ContinuousLinearMap.coe_comp,
      Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply, hyhom, hfyhom,
      ite_true, Trivial.fiberBundle_trivializationAt', Trivial.trivialization_baseSet, Set.mem_univ,
      Trivial.trivialization_apply, hfy, ContinuousLinearMap.precomp_apply]
    have key (u : TangentSpace I (f y)) :
        (trivializationAt E (TangentSpace I) (f p₀)).symmL ℝ (f y)
          ((trivializationAt E (TangentSpace I) (f p₀)) ⟨f y, u⟩).2 = u := by
      rw [Trivialization.symmL_apply _ hfy]
      exact Trivialization.symm_apply_apply_mk _ hfy u
    rw [key, key]
  refine hcomp.congr_of_eventuallyEq ?_ (heq p₀ (mem_baseSet_trivializationAt _ _ _)
    (mem_baseSet_trivializationAt _ _ _))
  filter_upwards [hg.preimage_mem_nhdsWithin
      ((trivializationAt E (TangentSpace I : M → Type _) (g p₀)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) (g p₀))),
    hfn.continuousWithinAt.preimage_mem_nhdsWithin
      ((trivializationAt E (TangentSpace I : M → Type _) (f p₀)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) (f p₀)))] with y hy hfy
  exact heq y hy hfy

omit [FiniteDimensional ℝ E] in
/-- Joint `C^∞` smoothness of pulling back a metric family `g_D` along a smooth family of maps
`f : ℝ → M → M`. -/
private theorem contMDiffOn_pullback_family [I.Boundaryless]
    {f : ℝ → M → M}
    (hf : ContMDiff (𝓘(ℝ).prod I) I ∞ (fun q : ℝ × M ↦ f q.1 q.2))
    {g_D : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {s : Set ℝ}
    (hg_D : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g_D q.1).inner q.2)) (s ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((ContinuousLinearMap.precomp ℝ (mfderiv I I (f q.1) q.2)).comp
          (((g_D q.1).inner (f q.1 q.2)).comp (mfderiv I I (f q.1) q.2))))
      (s ×ˢ Set.univ) := by
  intro p₀ hp₀
  rw [contMDiffWithinAt_totalSpace_iff]
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  have hpair_cm : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞ (fun q : ℝ × M ↦ (q.1, f q.1 q.2)) :=
    contMDiff_fst.prodMk hf
  have hmaps : MapsTo (fun q : ℝ × M ↦ (q.1, f q.1 q.2)) (s ×ˢ Set.univ) (s ×ˢ Set.univ) :=
    fun q hq ↦ ⟨hq.1, mem_univ _⟩
  have hb : ContMDiffWithinAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        (f q.1 q.2) ((g_D q.1).inner (f q.1 q.2))) (s ×ˢ Set.univ) p₀ :=
    (hg_D (p₀.1, f p₀.1 p₀.2) ⟨hp₀.1, mem_univ _⟩).comp p₀ (hpair_cm p₀).contMDiffWithinAt hmaps
  -- Compute `inTangentCoordinates` of `mfderiv I I (f q.1) q.2` directly in charts on `ℝ × E`.
  let x₀ : M := p₀.2
  let y₀ : M := f p₀.1 x₀
  let z₀ : E := extChartAt I x₀ x₀
  let F : ℝ × E → E := fun p ↦ extChartAt I y₀ (f p.1 ((extChartAt I x₀).symm p.2))
  have hsymm_at : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ).prod I) ∞
      (fun p : ℝ × E ↦ (p.1, (extChartAt I x₀).symm p.2)) (p₀.1, z₀) := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x₀).symm z₀ :=
      (contMDiffOn_extChartAt_symm x₀).contMDiffAt (extChartAt_target_mem_nhds x₀)
    exact contMDiffAt_fst.prodMk (h1.comp (p₀.1, z₀) contMDiffAt_snd)
  have hF_cm : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ F (p₀.1, z₀) := by
    have h1 : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I y₀) y₀ := contMDiffAt_extChartAt
    have h2 : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) I ∞
        (fun p : ℝ × E ↦ f p.1 ((extChartAt I x₀).symm p.2)) (p₀.1, z₀) :=
      (hf p₀).comp_of_eq hsymm_at (by simp [z₀, x₀])
    exact h1.comp_of_eq h2 (by simp [z₀, x₀, y₀])
  have hF_cd : ContDiffAt ℝ ∞ F (p₀.1, z₀) := by
    have hid : ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ).prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × E ↦ (p.1, p.2)) (p₀.1, z₀) :=
      (contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff).contMDiffAt
    have hcomp : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞
        (F ∘ fun p : ℝ × E ↦ (p.1, p.2)) (p₀.1, z₀) := hF_cm.comp (p₀.1, z₀) hid
    exact contMDiffAt_iff_contDiffAt.mp hcomp
  have hDF_cd : ContDiffAt ℝ ∞
      (fun p : ℝ × E ↦ (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ E)) (p₀.1, z₀) :=
    (hF_cd.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const
  have hch_pair : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞
      (fun q : ℝ × M ↦ (q.1, extChartAt I x₀ q.2)) p₀ :=
    contMDiffAt_fst.prodMk_space (contMDiffAt_extChartAt.comp p₀ contMDiffAt_snd)
  have hDF_cm : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun q : ℝ × M ↦ (fderiv ℝ F (q.1, extChartAt I x₀ q.2)).comp
        (ContinuousLinearMap.inr ℝ ℝ E)) p₀ :=
    ContMDiffAt.comp p₀ hDF_cd.contMDiffAt hch_pair
  have hL_at : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTangentCoordinates I I Prod.snd (fun q : ℝ × M ↦ f q.1 q.2)
        (fun q : ℝ × M ↦ mfderiv I I (f q.1) q.2) p₀) p₀ := by
    refine hDF_cm.congr_of_eventuallyEq ?_
    have hF_ev_diff : ∀ᶠ p in 𝓝 (p₀.1, z₀), DifferentiableAt ℝ F p := by
      filter_upwards [(hF_cd.of_le (m := (1 : ℕ∞ω)) (by simp)).eventually (by simp)] with p hp
      exact hp.differentiableAt (by simp)
    filter_upwards [continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) x₀),
      (hf p₀).continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) y₀),
      hch_pair.continuousAt.preimage_mem_nhds hF_ev_diff] with q hqx hqfy hFdiff
    have hqx_ch : q.2 ∈ (chartAt H x₀).source := by simpa using hqx
    have hqfy_ch : f q.1 q.2 ∈ (chartAt H y₀).source := by simpa using hqfy
    have hft_mdiff : MDifferentiableAt I I (f q.1) q.2 :=
      ((hf.comp ((contMDiff_const (c := q.1)).prodMk contMDiff_id)).mdifferentiable (by simp)) q.2
    have hsymm_mdiff :
        MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₀).symm (extChartAt I x₀ q.2) := by
      have h := mdifferentiableWithinAt_extChartAt_symm (I := I) (x := x₀)
        ((extChartAt I x₀).map_source hqx)
      rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at h
    have hsymm_eq : (extChartAt I x₀).symm (extChartAt I x₀ q.2) = q.2 :=
      (extChartAt I x₀).left_inv hqx
    have hft_at : MDifferentiableAt I I (f q.1) ((extChartAt I x₀).symm (extChartAt I x₀ q.2)) := by
      rwa [hsymm_eq]
    have hch_at : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I y₀)
        (f q.1 ((extChartAt I x₀).symm (extChartAt I x₀ q.2))) := by
      rw [hsymm_eq]; exact mdifferentiableAt_extChartAt hqfy_ch
    have hslice_fd : fderiv ℝ (fun z ↦ F (q.1, z)) (extChartAt I x₀ q.2) =
        (fderiv ℝ F (q.1, extChartAt I x₀ q.2)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
      (hFdiff.hasFDerivAt.comp (extChartAt I x₀ q.2)
        ((hasFDerivAt_const (𝕜 := ℝ) q.1 (extChartAt I x₀ q.2)).prodMk
          (hasFDerivAt_id (extChartAt I x₀ q.2)))).fderiv
    have hslice_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E)
        (fun z ↦ F (q.1, z)) (extChartAt I x₀ q.2) :=
      hch_at.comp (extChartAt I x₀ q.2) (hft_at.comp (extChartAt I x₀ q.2) hsymm_mdiff)
    ext u
    let u' : TangentSpace 𝓘(ℝ, E) (extChartAt I x₀ q.2) := u
    have h1 : inTangentCoordinates I I Prod.snd (fun q : ℝ × M ↦ f q.1 q.2)
        (fun q : ℝ × M ↦ mfderiv I I (f q.1) q.2) p₀ q u =
        (mfderiv I 𝓘(ℝ, E) (extChartAt I y₀) (f q.1 q.2))
          ((mfderiv I I (f q.1) q.2)
            ((mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm (extChartAt I x₀ q.2)) u')) := by
      simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
        ContinuousLinearMap.comp_apply]
      rw [TangentBundle.continuousLinearMapAt_trivializationAt hqfy_ch,
        TangentBundle.symmL_trivializationAt hqx_ch, I.range_eq_univ, mfderivWithin_univ]
      rfl
    have h2 : (mfderiv I 𝓘(ℝ, E) (extChartAt I y₀) (f q.1 q.2))
        ((mfderiv I I (f q.1) q.2)
          ((mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm (extChartAt I x₀ q.2)) u')) =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z ↦ F (q.1, z)) (extChartAt I x₀ q.2)) u' := by
      have hcomp1 := mfderiv_comp (extChartAt I x₀ q.2) hch_at
        (hft_at.comp (extChartAt I x₀ q.2) hsymm_mdiff)
      have hcomp2 := mfderiv_comp (extChartAt I x₀ q.2) hft_at hsymm_mdiff
      have hcomp3 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z ↦ F (q.1, z)) (extChartAt I x₀ q.2) =
          (mfderiv I 𝓘(ℝ, E) (extChartAt I y₀)
            (f q.1 ((extChartAt I x₀).symm (extChartAt I x₀ q.2)))).comp
            ((mfderiv I I (f q.1) ((extChartAt I x₀).symm (extChartAt I x₀ q.2))).comp
              (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm (extChartAt I x₀ q.2))) := by
        rw [show (fun z ↦ F (q.1, z)) = extChartAt I y₀ ∘ (f q.1 ∘ (extChartAt I x₀).symm) from rfl,
          hcomp1, hcomp2]
        rfl
      have hval := (congrArg (fun L ↦ L u') hcomp3).symm
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hval
      revert hval
      generalize (extChartAt I x₀).symm (extChartAt I x₀ q.2) = x' at hsymm_eq ⊢
      subst hsymm_eq
      intro hval
      exact hval
    have h3 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z ↦ F (q.1, z)) (extChartAt I x₀ q.2)) u' =
        fderiv ℝ (fun z ↦ F (q.1, z)) (extChartAt I x₀ q.2) u := by
      have hmv := hslice_mdiff.mvfderiv
      simp only [writtenInExtChartAt_model_space, modelWithCornersSelf_coe, range_id,
        fderivWithin_univ, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] at hmv
      exact congrArg (fun L : TangentSpace 𝓘(ℝ, E) (extChartAt I x₀ q.2) →L[ℝ] E ↦ L u') hmv
    rw [h1, h2, h3, hslice_fd]
  exact contMDiffWithinAt_trivializationAt_bilinearForm_pullback
    (g := Prod.snd) (f := fun q : ℝ × M ↦ f q.1 q.2)
    (b := fun q : ℝ × M ↦ (g_D q.1).inner (f q.1 q.2))
    (L := fun q : ℝ × M ↦ mfderiv I I (f q.1) q.2)
    continuousWithinAt_snd hb hL_at.contMDiffWithinAt

/-- **Joint `C^∞` smoothness of time-dependent pullbacks**: pulling back a jointly `C^∞` metric
family `g_D` on `s ×ˢ univ` by the time-dependent flow diffeomorphisms `φ t = φ_{0, t}` yields a
jointly `C^∞` metric family on `s ×ˢ univ`. -/
theorem contMDiffOn_pullback_timeDependentFlow [I.Boundaryless] [T2Space M]
    {X : ℝ → Π x : M, TangentSpace I x}
    (hcomplete : IsCompleteVectorField (timeDependentSuspensionField X))
    (hX : ContMDiff (𝓘(ℝ).prod I) I.tangent ∞
      (fun q : ℝ × M ↦ (⟨q.2, X q.1 q.2⟩ : TangentBundle I M)))
    {g_D : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {s : Set ℝ}
    (hg_D : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g_D q.1).inner q.2)) (s ×ˢ Set.univ)) :
    let φ : ℝ → M ≃ₘ^(⊤ : ℕ∞)⟮I, I⟯ M :=
      fun t ↦ timeDependentFlowDiffeomorph (n := ⊤) hcomplete le_top hX 0 t
    ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 (((g_D q.1).pullback (φ q.1) (by simpa using (φ q.1).contMDiff)
          (fun y ↦ ((φ q.1).isInvertible_mfderiv (x := y) (by simp)).injective)).inner q.2))
      (s ×ˢ Set.univ) := by
  intro φ
  have hflow_all : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × M ↦ timeDependentFlowOf X p.1.1 p.1.2 p.2) :=
    contMDiff_timeDependentFlowOf hcomplete le_top hX
  have hflow_cm : ContMDiff (𝓘(ℝ).prod I) I ∞ (fun q : ℝ × M ↦ φ q.1 q.2) := by
    have h := hflow_all.comp
      (((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_fst).prodMk contMDiff_snd)
    exact h.congr fun q ↦ timeDependentFlowDiffeomorph_apply hcomplete le_top hX 0 q.1 q.2
  refine (contMDiffOn_pullback_family (f := fun t ↦ (φ t : M → M)) hflow_cm hg_D).congr
    fun q _ ↦ ?_
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  ext v w
  exact ContMDiffRiemannianMetric.pullback_inner (g_D q.1) (φ q.1) _ _ q.2 v w

/-- **Time derivative of a pulled-back metric family along a time-dependent flow**:
`d/dτ|_{τ=t} ((φ_{0, τ})^* g_D(τ))_x(v, w) = c + (ℒ_{X_t} g_D(t))_{φ_t x}(dφ_t v, dφ_t w)`
whenever `d/dτ|_{τ=t} g_D(τ)_{φ_t x}(dφ_t v, dφ_t w) = c` within `s` at `t`
(`UniqueDiffWithinAt ℝ s t`). -/
theorem hasDerivWithinAt_pullback_timeDependentFlow [I.Boundaryless] [T2Space M]
    {X : ℝ → Π x : M, TangentSpace I x}
    (hcomplete : IsCompleteVectorField (timeDependentSuspensionField X))
    (hX : ContMDiff (𝓘(ℝ).prod I) I.tangent ∞
      (fun q : ℝ × M ↦ (⟨q.2, X q.1 q.2⟩ : TangentBundle I M)))
    {g_D : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {s : Set ℝ} {t : ℝ} (ht : t ∈ s) (hst : UniqueDiffWithinAt ℝ s t)
    (hg_D : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g_D q.1).inner q.2)) (s ×ˢ Set.univ))
    (x : M) (v w : TangentSpace I x) {c : ℝ}
    (hderiv : HasDerivWithinAt
      (fun τ ↦ (g_D τ).inner (timeDependentFlowOf X 0 t x)
        (mfderiv I I (timeDependentFlowOf X 0 t) x v)
        (mfderiv I I (timeDependentFlowOf X 0 t) x w)) c s t) :
    let φ : ℝ → M ≃ₘ^(⊤ : ℕ∞)⟮I, I⟯ M :=
      fun τ ↦ timeDependentFlowDiffeomorph (n := ⊤) hcomplete le_top hX 0 τ
    HasDerivWithinAt
      (fun τ ↦ ((g_D τ).pullback (φ τ) (by simpa using (φ τ).contMDiff)
        (fun y ↦ ((φ τ).isInvertible_mfderiv (x := y) (by simp)).injective)).inner x v w)
      (c + metricLieDeriv (g_D t) (X t) (φ t x)
        (mfderiv I I (φ t) x v) (mfderiv I I (φ t) x w)) s t := by
  intro φ
  have hX₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun q : ℝ × M ↦ (⟨q.2, X q.1 q.2⟩ : TangentBundle I M)) :=
    hX.of_le (by simp)
  have hflow_all : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × M ↦ timeDependentFlowOf X p.1.1 p.1.2 p.2) :=
    contMDiff_timeDependentFlowOf hcomplete le_top hX
  have hflow_mdiff (a b : ℝ) : MDifferentiable I I (timeDependentFlowOf X a b) :=
    (hflow_all.comp ((contMDiff_const (c := (a, b))).prodMk contMDiff_id)).mdifferentiable
      (by simp)
  let y : M := timeDependentFlowOf X 0 t x
  let v' : TangentSpace I y := mfderiv I I (timeDependentFlowOf X 0 t) x v
  let w' : TangentSpace I y := mfderiv I I (timeDependentFlowOf X 0 t) x w
  let ψ : ℝ → M → M := timeDependentFlowOf X t
  -- Rewrite `φ τ` as `ψ τ ∘ φ t` using the two-time flow composition law.
  have hpull_eq (τ : ℝ) :
      ((g_D τ).pullback (φ τ) (by simpa using (φ τ).contMDiff)
          (fun z ↦ ((φ τ).isInvertible_mfderiv (x := z) (by simp)).injective)).inner x v w =
        (g_D τ).inner (ψ τ y) (mfderiv I I (ψ τ) y v') (mfderiv I I (ψ τ) y w') := by
    have hcomp_fun : timeDependentFlowOf X 0 τ = ψ τ ∘ timeDependentFlowOf X 0 t :=
      funext fun z ↦ (timeDependentFlowOf_trans hcomplete hX₁ 0 t τ z).symm
    have hφ_fun : (φ τ : M → M) = timeDependentFlowOf X 0 τ :=
      funext (timeDependentFlowDiffeomorph_apply hcomplete le_top hX 0 τ)
    rw [ContMDiffRiemannianMetric.pullback_inner, hφ_fun, hcomp_fun,
      Function.comp_apply, mfderiv_comp x (hflow_mdiff t τ y) (hflow_mdiff 0 t x)]
    rfl
  -- Chart coordinates centered at `y`.
  let e := trivializationAt E (TangentSpace I) y
  let U := (extChartAt I y).target
  let z₀ := extChartAt I y y
  let vE : E := (e ⟨y, v'⟩).2
  let wE : E := (e ⟨y, w'⟩).2
  have hU_open : IsOpen U := isOpen_extChartAt_target y
  have hz₀U : z₀ ∈ U := mem_extChartAt_target y
  let G_D : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ :=
    fun p ↦ (g_D p.1).toNondegenerateMetric.chartMetric y p.2
  let Ψ : ℝ × E → E := fun p ↦ extChartAt I y (ψ p.1 ((extChartAt I y).symm p.2))
  let Wch : E → E := fun z ↦
    VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I y).symm (X t) (range I) z
  have hψ_cm : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ ψ p.1 p.2) :=
    (hflow_all.of_le (by simp)).comp
      (((contMDiff_const (c := t)).prodMk contMDiff_fst).prodMk contMDiff_snd)
  have hΨ_cd : ContDiffAt ℝ 2 Ψ (t, z₀) :=
    Manifold.contDiffAt_extChartAt_family (timeDependentFlowOf_self X t y) hψ_cm.contMDiffAt
  have hΨ_id : (fun z ↦ Ψ (t, z)) =ᶠ[𝓝 z₀] id :=
    Manifold.eventuallyEq_extChartAt_family_of_eq_id (Eventually.of_forall
      (timeDependentFlowOf_self X t))
  have hΨ_vel : ∀ᶠ z in 𝓝 z₀, HasDerivAt (fun τ ↦ Ψ (τ, z)) (Wch z) t :=
    eventually_hasDerivAt_extChartAt_family (Eventually.of_forall (timeDependentFlowOf_self X t))
      (Eventually.of_forall fun z ↦ hasMFDerivAt_timeDependentFlowOf hX₁ (by
        rw [timeDependentFlowDomain_eq_univ hcomplete]; exact mem_univ _))
  have hγ_deriv : HasDerivAt (fun τ ↦ Ψ (τ, z₀)) (Wch z₀) t := hΨ_vel.self_of_nhds
  have hγ_t : Ψ (t, z₀) = z₀ := hΨ_id.self_of_nhds
  have hA_deriv : HasDerivAt (fun τ ↦ fderiv ℝ (fun z ↦ Ψ (τ, z)) z₀) (fderiv ℝ Wch z₀) t :=
    ContDiffAt.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt
      (by simpa only [minSmoothness_of_isRCLikeNormedField] using hΨ_cd) hΨ_vel
  have hA_t : fderiv ℝ (fun z ↦ Ψ (t, z)) z₀ = ContinuousLinearMap.id ℝ E := by
    rw [hΨ_id.fderiv_eq, fderiv_id]
  -- Smoothness of `G_D` on `s ×ˢ U`.
  have hG_D_cd : ContDiffOn ℝ ∞ G_D (s ×ˢ U) := by
    have hsymm : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ).prod I) ∞
        (fun p : ℝ × E ↦ (p.1, (extChartAt I y).symm p.2)) (s ×ˢ U) :=
      contMDiffOn_fst.prodMk ((contMDiffOn_extChartAt_symm y).comp contMDiffOn_snd fun _ hp ↦ hp.2)
    have hcomp := hg_D.comp hsymm fun _ hp ↦ ⟨hp.1, mem_univ _⟩
    let eB := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y
    have heB : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
        (fun p : ℝ × E ↦ (eB ⟨(extChartAt I y).symm p.2,
          (g_D p.1).inner ((extChartAt I y).symm p.2)⟩).2) (s ×ˢ U) := fun p hp ↦
      ((eB.contMDiffWithinAt_iff (IB := I) (n := ∞) (eB.mem_source.mpr
        (by simpa [eB] using (extChartAt I y).map_target hp.2))).mp (hcomp p hp)).2
    have hcd : ContDiffOn ℝ ∞
        (fun p : ℝ × E ↦ (eB ⟨(extChartAt I y).symm p.2,
          (g_D p.1).inner ((extChartAt I y).symm p.2)⟩).2) (s ×ˢ U) :=
      contMDiffOn_iff_contDiffOn.mp <|
        heB.comp (contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff).contMDiffOn fun _ hp ↦ hp
    refine hcd.congr fun p hp ↦ ?_
    have hsrc : (extChartAt I y).symm p.2 ∈ (extChartAt I y).source :=
      (extChartAt I y).map_target hp.2
    have hsrc_ch : (extChartAt I y).symm p.2 ∈ (chartAt H y).source := by simpa using hsrc
    have hbase' : (extChartAt I y).symm p.2 ∈ e.baseSet := by simpa [e] using hsrc
    ext u₁ u₂
    have h1 := Bundle.trivializationAt_bilinearForm_apply hsrc_ch
      ((g_D p.1).inner ((extChartAt I y).symm p.2)) u₁ u₂
    have h2 (u : E) : tangentCoordChange I y ((extChartAt I y).symm p.2)
        ((extChartAt I y).symm p.2) u = e.symm ((extChartAt I y).symm p.2) u := by
      rw [← e.symmL_apply (R := ℝ) hbase', TangentBundle.symmL_trivializationAt_eq_core hsrc_ch]
      rfl
    change (g_D p.1).toNondegenerateMetric.chartMetric y p.2 u₁ u₂ =
      (eB ⟨(extChartAt I y).symm p.2, (g_D p.1).inner ((extChartAt I y).symm p.2)⟩).2 u₁ u₂
    rw [h1, h2 u₁, h2 u₂, (g_D p.1).toNondegenerateMetric.chartMetric_apply hp.2 u₁ u₂,
      (g_D p.1).toNondegenerateMetric_apply]
  -- Differentiate `τ ↦ G_D (τ, Ψ (τ, z₀))` within `s` at `t`.
  let L_G : ℝ × E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := fderivWithin ℝ G_D (s ×ˢ U) (t, z₀)
  have hG_fderiv : HasFDerivWithinAt G_D L_G (s ×ˢ U) (t, z₀) :=
    (hG_D_cd.differentiableOn (by simp) (t, z₀) ⟨ht, hz₀U⟩).hasFDerivWithinAt
  have hG_curve : HasDerivWithinAt (fun τ ↦ G_D (τ, Ψ (τ, z₀))) (L_G (1, Wch z₀)) s t := by
    let s' : Set ℝ := s ∩ (fun τ ↦ Ψ (τ, z₀)) ⁻¹' U
    have hpre : (fun τ ↦ Ψ (τ, z₀)) ⁻¹' U ∈ 𝓝 t :=
      hγ_deriv.continuousAt.preimage_mem_nhds (by rw [hγ_t]; exact hU_open.mem_nhds hz₀U)
    have hpair : HasDerivWithinAt (fun τ ↦ (τ, Ψ (τ, z₀))) (1, Wch z₀) s' t :=
      (hasDerivWithinAt_id t s').prodMk hγ_deriv.hasDerivWithinAt
    have hmaps : MapsTo (fun τ ↦ (τ, Ψ (τ, z₀))) s' (s ×ˢ U) := fun τ hτ ↦ ⟨hτ.1, hτ.2⟩
    have hcomp := (by simpa [hγ_t] using hG_fderiv :
      HasFDerivWithinAt G_D L_G (s ×ˢ U) (t, Ψ (t, z₀))).comp_hasDerivWithinAt t hpair hmaps
    exact (hasDerivWithinAt_inter hpre).mp hcomp
  have hLG_time : L_G (1, 0) vE wE = c := by
    have hpair : HasDerivWithinAt (fun τ ↦ (τ, z₀)) (1, (0 : E)) s t :=
      (hasDerivWithinAt_id t s).prodMk (hasDerivWithinAt_const t s z₀)
    have hmaps : MapsTo (fun τ ↦ (τ, z₀)) s (s ×ˢ U) := fun τ hτ ↦ ⟨hτ, hz₀U⟩
    have hcomp := hG_fderiv.comp_hasDerivWithinAt t hpair hmaps
    have heval : HasDerivWithinAt (fun τ ↦ G_D (τ, z₀) vE wE) (L_G (1, 0) vE wE) s t :=
      ((hcomp.clm_apply (hasDerivWithinAt_const t s vE)).clm_apply
        (hasDerivWithinAt_const t s wE)).congr_deriv (by simp)
    have hEq_fun : (fun τ ↦ G_D (τ, z₀) vE wE) = fun τ ↦ (g_D τ).inner y v' w' := by
      funext τ
      have hbase_y : y ∈ e.baseSet := mem_baseSet_trivializationAt _ _ y
      simp only [G_D, z₀]
      rw [(g_D τ).toNondegenerateMetric.chartMetric_extChartAt_apply (mem_extChartAt_source y),
        (g_D τ).toNondegenerateMetric_apply]
      change (g_D τ).inner y (e.symm y (e ⟨y, v'⟩).2) (e.symm y (e ⟨y, w'⟩).2) = _
      rw [e.symm_apply_apply_mk hbase_y v', e.symm_apply_apply_mk hbase_y w']
    rw [hEq_fun] at heval
    exact (heval.derivWithin hst).symm.trans (hderiv.derivWithin hst)
  have hLG_space : L_G (0, Wch z₀) = fderiv ℝ (fun z ↦ G_D (t, z)) z₀ (Wch z₀) := by
    have hinr : HasFDerivWithinAt (fun z : E ↦ (t, z)) (ContinuousLinearMap.inr ℝ ℝ E) U z₀ :=
      ((hasFDerivAt_const (𝕜 := ℝ) t z₀).prodMk (hasFDerivAt_id z₀)).hasFDerivWithinAt
    have hcomp : HasFDerivWithinAt (fun z ↦ G_D (t, z))
        (L_G.comp (ContinuousLinearMap.inr ℝ ℝ E)) U z₀ :=
      hG_fderiv.comp z₀ hinr fun z hz ↦ ⟨ht, hz⟩
    have hat : HasFDerivAt (fun z ↦ G_D (t, z)) (L_G.comp (ContinuousLinearMap.inr ℝ ℝ E)) z₀ :=
      hcomp.hasFDerivAt (hU_open.mem_nhds hz₀U)
    rw [hat.fderiv]; rfl
  -- Combine the derivatives of `G_D`, `A τ vE`, and `A τ wE`.
  have hAv : HasDerivWithinAt (fun τ ↦ fderiv ℝ (fun z ↦ Ψ (τ, z)) z₀ vE)
      (fderiv ℝ Wch z₀ vE) s t := by
    simpa only [map_zero, add_zero] using
      (hA_deriv.clm_apply (hasDerivAt_const t vE)).hasDerivWithinAt
  have hAw : HasDerivWithinAt (fun τ ↦ fderiv ℝ (fun z ↦ Ψ (τ, z)) z₀ wE)
      (fderiv ℝ Wch z₀ wE) s t := by
    simpa only [map_zero, add_zero] using
      (hA_deriv.clm_apply (hasDerivAt_const t wE)).hasDerivWithinAt
  have hprod := (hG_curve.clm_apply hAv).clm_apply hAw
  -- Match the chart expression to the pullback metric near `t`.
  have hev_eq : (fun τ ↦ ((g_D τ).pullback (φ τ) (by simpa using (φ τ).contMDiff)
      (fun z ↦ ((φ τ).isInvertible_mfderiv (x := z) (by simp)).injective)).inner x v w) =ᶠ[𝓝 t]
      fun τ ↦ G_D (τ, Ψ (τ, z₀)) (fderiv ℝ (fun z ↦ Ψ (τ, z)) z₀ vE)
        (fderiv ℝ (fun z ↦ Ψ (τ, z)) z₀ wE) := by
    have hψ_cont : ContinuousAt (fun τ ↦ ψ τ y) t :=
      ((hψ_cm.comp (contMDiff_id.prodMk (contMDiff_const (c := y)))).continuous).continuousAt
    have hsrc_ev : ∀ᶠ τ in 𝓝 t, ψ τ y ∈ (extChartAt I y).source :=
      hψ_cont.preimage_mem_nhds (by
        dsimp only [ψ]
        rw [timeDependentFlowOf_self X t y]
        exact extChartAt_source_mem_nhds y)
    filter_upwards [hsrc_ev] with τ hτ_src
    rw [hpull_eq τ]
    have hΨ_pt : Ψ (τ, z₀) = extChartAt I y (ψ τ y) := by simp [Ψ, z₀]
    have hGD_pt : G_D (τ, Ψ (τ, z₀)) =
        (g_D τ).toNondegenerateMetric.chartMetric y (extChartAt I y (ψ τ y)) := by
      rw [hΨ_pt]
    rw [hGD_pt, (g_D τ).toNondegenerateMetric.chartMetric_extChartAt_apply hτ_src,
      (g_D τ).toNondegenerateMetric_apply,
      mfderiv_eq_symm_fderiv_extChartAt (hflow_mdiff t τ y) hτ_src v',
      mfderiv_eq_symm_fderiv_extChartAt (hflow_mdiff t τ y) hτ_src w']
  have hval_t : ((g_D t).pullback (φ t) (by simpa using (φ t).contMDiff)
      (fun z ↦ ((φ t).isInvertible_mfderiv (x := z) (by simp)).injective)).inner x v w =
      G_D (t, Ψ (t, z₀)) (fderiv ℝ (fun z ↦ Ψ (t, z)) z₀ vE)
        (fderiv ℝ (fun z ↦ Ψ (t, z)) z₀ wE) := hev_eq.self_of_nhds
  refine (hprod.congr_of_eventuallyEq (nhdsWithin_le_nhds hev_eq) hval_t).congr_deriv ?_
  have hXt_mdiff : MDiffAt (T% (X t)) y :=
    ((hX.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)).mdifferentiable (by simp)) y
  have hLG_split : L_G (1, Wch z₀) = L_G (1, 0) + L_G (0, Wch z₀) := by
    rw [← map_add]; congr 1; ext <;> simp
  have hlie := lieDerivMetric_eq_chartFormula (g_D t) hXt_mdiff v' w'
  simp only [hγ_t, hA_t, ContinuousLinearMap.id_apply, hLG_split, add_apply, hLG_time, hLG_space]
  have hφt_fun : (φ t : M → M) = timeDependentFlowOf X 0 t :=
    funext (timeDependentFlowDiffeomorph_apply hcomplete le_top hX 0 t)
  have htarget :
      metricLieDeriv (g_D t) (X t) (φ t x) (mfderiv I I (φ t) x v) (mfderiv I I (φ t) x w) =
        metricLieDeriv (g_D t) (X t) y v' w' := by
    revert hφt_fun
    generalize (φ t : M → M) = f
    rintro rfl
    rfl
  rw [htarget, hlie]
  ring

end PullbackCalculus

/-! ### 3. DeTurck Pullback Theorem -/

section DeTurckPullbackTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- On a compact manifold, the Ricci tensor of a smooth metric `g₀` is uniformly bounded by a
constant multiple of `g₀`. -/
private theorem exists_ricci_bound_compact [CompactSpace M] [T2Space M]
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : M) (v : TangentSpace I x),
      |metricRicciCLM g₀ x v v| ≤ K * g₀.inner x v v := by
  have hnorm_cd : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ metricRicciNormSq g₀ q.2) (Set.univ ×ˢ Set.univ) :=
    contMDiffOn_metricRicciNormSq_family (g := fun _ ↦ g₀) isOpen_univ
      (g₀.contMDiff.comp contMDiff_snd).contMDiffOn
  have hnorm_cont : Continuous (fun x : M ↦ metricRicciNormSq g₀ x) := by
    rw [univ_prod_univ, contMDiffOn_univ] at hnorm_cd
    exact (hnorm_cd.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)).continuous
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hnorm_cont.continuousOn
  let K : ℝ := max C 0 + 1
  have hK_nn : 0 ≤ K := by positivity
  refine ⟨K, hK_nn, fun x v ↦ ?_⟩
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hv_inner : ∑ i, (b.repr v i) ^ 2 = g₀.inner x v v := by
    have h1 : ∑ i, (b.repr v i) ^ 2 = ‖b.repr v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [h1, LinearIsometryEquiv.norm_map, ← real_inner_self_eq_norm_sq]; rfl
  let ι := Fin (finrank ℝ (TangentSpace I x))
  let a : ι × ι → ℝ := fun p ↦ b.repr v p.1 * b.repr v p.2
  let c : ι × ι → ℝ := fun p ↦ metricRicciCLM g₀ x (b p.1) (b p.2)
  have hRic_expand : metricRicciCLM g₀ x v v = ∑ p : ι × ι, a p * c p := by
    rw [Fintype.sum_prod_type]
    conv_lhs => rw [← b.sum_repr v]
    simp_rw [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [a, c]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι)) a c
  have hnorm_v4 : ∑ p : ι × ι, a p ^ 2 = (g₀.inner x v v) ^ 2 := by
    rw [Fintype.sum_prod_type, ← hv_inner, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by simp only [a]; ring
  have hnorm_ric : ∑ p : ι × ι, c p ^ 2 = metricRicciNormSq g₀ x := by
    rw [Fintype.sum_prod_type, metricRicciNormSq_eq_bilinTensorNormSq g₀ (fun _ _ _ ↦ rfl) x,
      bilinTensorNormSq_def, bilinTensorInner_eq_sum I M b]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [c]
    rw [metricRicciCLM_eq_ricciTensorCLM g₀ (fun _ _ _ ↦ rfl), sq]
  have hRic_abs_le : |metricRicciNormSq g₀ x| ≤ C := by
    simpa [Real.norm_eq_abs] using hC x (mem_univ x)
  have hRic_le_C : metricRicciNormSq g₀ x ≤ max C 0 :=
    (le_abs_self _).trans (hRic_abs_le.trans (le_max_left C 0))
  have hC_le_K2 : max C 0 ≤ K ^ 2 := by
    have h0 : 0 ≤ max C 0 := le_max_right C 0
    have : K ^ 2 = (max C 0) ^ 2 + 2 * max C 0 + 1 := by simp only [K]; ring
    nlinarith
  have hsq : (metricRicciCLM g₀ x v v) ^ 2 ≤ (K * g₀.inner x v v) ^ 2 := by
    rw [hRic_expand]
    rw [hnorm_v4, hnorm_ric] at hcs
    calc (∑ p : ι × ι, a p * c p) ^ 2
        ≤ (g₀.inner x v v) ^ 2 * metricRicciNormSq g₀ x := hcs
      _ ≤ (g₀.inner x v v) ^ 2 * K ^ 2 :=
          mul_le_mul_of_nonneg_left (hRic_le_C.trans hC_le_K2) (sq_nonneg _)
      _ = (K * g₀.inner x v v) ^ 2 := by ring
  have hgv_nn : 0 ≤ g₀.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g₀.pos x v hv).le
  exact abs_le_of_sq_le_sq hsq (mul_nonneg hK_nn hgv_nn)

/-- Short linear left extension `g_left(t) = g₀ - 2 t Ric(g₀)` of `g₀` on `Icc (-ε) 0` for
sufficiently small `ε > 0`, giving a smooth Riemannian metric for every `t ∈ Icc (-ε) 0`. -/
private theorem exists_left_metric_extension [CompactSpace M] [T2Space M]
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    ∃ ε > (0 : ℝ), ∃ g_left : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      ∀ t ∈ Icc (-ε) 0, ∀ (x : M) (v w : TangentSpace I x),
        (g_left t).inner x v w = g₀.inner x v w + t * (-2 * metricRicciCLM g₀ x v w) := by
  obtain ⟨K, hK_nn, hK⟩ := exists_ricci_bound_compact g₀
  let ε : ℝ := (4 * (K + 1))⁻¹
  have hε : 0 < ε := by positivity
  have hRic_cm : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        x (metricRicciCLM g₀ x)) := by
    have hfam := contMDiffOn_metricRicciCLM_family (g := fun _ ↦ g₀) isOpen_univ
      (g₀.contMDiff.comp contMDiff_snd).contMDiffOn
    rw [univ_prod_univ, contMDiffOn_univ] at hfam
    exact hfam.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  have hsec_cm (t : ℝ) : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        x (g₀.inner x + (-2 * t) • metricRicciCLM g₀ x)) :=
    g₀.contMDiff.add_section (contMDiff_const.smul_section hRic_cm)
  have hpos (t : ℝ) (ht : t ∈ Icc (-ε) 0) (x : M) (v : TangentSpace I x) (hv : v ≠ 0) :
      0 < (g₀.inner x + (-2 * t) • metricRicciCLM g₀ x) v v := by
    have hgv : 0 < g₀.inner x v v := g₀.pos x v hv
    have habs : |t * (-2 * metricRicciCLM g₀ x v v)| ≤ (1 / 2 : ℝ) * g₀.inner x v v := by
      have ht_abs : |t| ≤ ε := by
        rw [abs_of_nonpos ht.2]; linarith [ht.1]
      have h1 : |t * (-2 * metricRicciCLM g₀ x v v)| = 2 * |t| * |metricRicciCLM g₀ x v v| := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      rw [h1]
      have h2 : 2 * ε * K ≤ 1 / 2 := by
        have hKpos : (0 : ℝ) < K + 1 := by positivity
        have : 2 * ε * (K + 1) = 1 / 2 := by simp only [ε]; field_simp; ring
        nlinarith
      calc 2 * |t| * |metricRicciCLM g₀ x v v|
          ≤ 2 * ε * (K * g₀.inner x v v) := by
            gcongr
            exact hK x v
        _ = (2 * ε * K) * g₀.inner x v v := by ring
        _ ≤ (1 / 2 : ℝ) * g₀.inner x v v := by gcongr
    have hle := neg_abs_le (t * (-2 * metricRicciCLM g₀ x v v))
    simp only [add_apply, smul_apply, smul_eq_mul]
    linarith
  let g_left (t : ℝ) : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    if ht : t ∈ Icc (-ε) 0 then
      Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection
        ⟨fun x ↦ g₀.inner x + (-2 * t) • metricRicciCLM g₀ x, hsec_cm t⟩
        ((mem_positiveDefiniteBilinearSections _).2
          ⟨(mem_symmetricBilinearSections _).2 fun x v w ↦ by
              simp only [ContMDiffSection.coeFn_mk, add_apply, smul_apply, smul_eq_mul,
                g₀.symm x v w, metricRicciCLM_symm g₀ x v w],
            hpos t ht⟩)
    else g₀
  refine ⟨ε, hε, g_left, fun t ht x v w ↦ ?_⟩
  simp only [g_left, ht, ↓reduceDIte,
    Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner,
    ContMDiffSection.coeFn_mk, add_apply, smul_apply, smul_eq_mul]
  ring

/-- **DeTurck Pullback Theorem**: on a compact boundaryless smooth manifold `M`, any smooth
solution `g_D` of the Ricci–DeTurck flow `∂_t g_D = -2 Ric(g_D) + ℒ_{W(g_D, g₀)} g_D` on
`Icc 0 T` (`0 < T`) with `g_D 0 = g₀` pulls back along the time-dependent flow of `-W(g_D, g₀)`
to a smooth Ricci flow `IsSmoothRicciFlowOn g (Ico 0 T)` with `g 0 = g₀`. -/
theorem isSmoothRicciFlowOn_pullback_of_ricciDeTurck
    [CompactSpace M] [T2Space M] [I.Boundaryless]
    {T : ℝ} (hT : 0 < T)
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {g_D : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hg_D : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        q.2 ((g_D q.1).inner q.2)) (Icc 0 T ×ˢ Set.univ))
    (hg_D0 : g_D 0 = g₀)
    (hpde : ∀ t ∈ Icc 0 T, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun τ ↦ (g_D τ).inner x v w)
        (-2 * metricRicciCLM (g_D t) x v w +
          metricLieDeriv (g_D t) (deTurckField (g_D t) g₀) x v w) (Icc 0 T) t) :
    ∃ g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      g 0 = g₀ ∧ IsSmoothRicciFlowOn g (Ico 0 T) := by
  -- 1. Build the negated DeTurck field on `Icc 0 T × M` and extend it smoothly to `ℝ × M`.
  have hW_cm : ContMDiffOn (𝓘(ℝ).prod I) I.tangent ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' E (E := TangentSpace I) q.2
        (deTurckField (g_D q.1) g₀ q.2)) (Icc 0 T ×ˢ Set.univ) :=
    contMDiffOn_deTurckField_family g₀ (uniqueDiffOn_Icc hT) hg_D
  have hnegW_cm : ContMDiffOn (𝓘(ℝ).prod I) I.tangent ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' E (E := TangentSpace I) q.2
        (-deTurckField (g_D q.1) g₀ q.2)) (Icc 0 T ×ˢ Set.univ) := by
    intro q₀ hq₀
    rw [contMDiffWithinAt_totalSpace_iff]
    refine ⟨contMDiffWithinAt_snd, ?_⟩
    have hW0 := (contMDiffWithinAt_totalSpace_iff.mp (hW_cm q₀ hq₀)).2
    refine hW0.neg.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [continuousWithinAt_snd.preimage_mem_nhdsWithin
        ((trivializationAt E (TangentSpace I) q₀.2).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt E (TangentSpace I) q₀.2))] with q hq
      have hlin := (trivializationAt E (TangentSpace I) q₀.2).linear ℝ hq
      change (trivializationAt E (TangentSpace I) q₀.2 ⟨q.2, -deTurckField (g_D q.1) g₀ q.2⟩).2 =
        -(trivializationAt E (TangentSpace I) q₀.2 ⟨q.2, deTurckField (g_D q.1) g₀ q.2⟩).2
      rw [← hlin.map_neg]
    · have hlin := (trivializationAt E (TangentSpace I) q₀.2).linear ℝ
        (mem_baseSet_trivializationAt E (TangentSpace I) q₀.2)
      change (trivializationAt E (TangentSpace I) q₀.2 ⟨q₀.2, -deTurckField (g_D q₀.1) g₀ q₀.2⟩).2 =
        -(trivializationAt E (TangentSpace I) q₀.2 ⟨q₀.2, deTurckField (g_D q₀.1) g₀ q₀.2⟩).2
      rw [← hlin.map_neg]
  obtain ⟨X, hX, hX_eq⟩ := exists_contMDiff_extend_vectorField_Icc
    (W := fun t x ↦ -deTurckField (g_D t) g₀ x) hT hnegW_cm
  -- 2. Complete time-dependent flow on compact `M` and pulled-back metrics `g_raw`.
  have hcomplete : IsCompleteVectorField (timeDependentSuspensionField X) :=
    isCompleteVectorField_timeDependentSuspensionField (hX.of_le (by simp)) isCompact_univ
      fun _ _ hy ↦ (hy (mem_univ _)).elim
  let φ : ℝ → M ≃ₘ^(⊤ : ℕ∞)⟮I, I⟯ M :=
    fun t ↦ timeDependentFlowDiffeomorph (n := ⊤) hcomplete le_top hX 0 t
  let g_raw (t : ℝ) : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    (g_D t).pullback (φ t) (by simpa using (φ t).contMDiff)
      (fun y ↦ ((φ t).isInvertible_mfderiv (x := y) (by simp)).injective)
  have hg_raw0 : g_raw 0 = g₀ := by
    ext x v w
    have hφ0 : (φ 0 : M → M) = id := funext fun z ↦
      (timeDependentFlowDiffeomorph_apply hcomplete le_top hX 0 0 z).trans
        (timeDependentFlowOf_self X 0 z)
    rw [ContMDiffRiemannianMetric.pullback_inner]
    revert hφ0
    generalize (φ 0 : M → M) = f
    rintro rfl
    rw [mfderiv_id, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, id_eq, hg_D0]
  have hg_raw_cm : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g_raw q.1).inner q.2)) (Icc 0 T ×ˢ Set.univ) :=
    contMDiffOn_pullback_timeDependentFlow hcomplete hX hg_D
  -- 3. `g_raw` satisfies `∂_t g_raw = -2 Ric(g_raw)` within `Icc 0 T`.
  have hg_raw_pde (t : ℝ) (ht : t ∈ Icc 0 T) (x : M) (v w : TangentSpace I x) :
      HasDerivWithinAt (fun τ ↦ (g_raw τ).inner x v w)
        (-2 * metricRicciCLM (g_raw t) x v w) (Icc 0 T) t := by
    have hderiv_D := hpde t ht (timeDependentFlowOf X 0 t x)
      (mfderiv I I (timeDependentFlowOf X 0 t) x v)
      (mfderiv I I (timeDependentFlowOf X 0 t) x w)
    have hpull := hasDerivWithinAt_pullback_timeDependentFlow hcomplete hX ht
      (uniqueDiffOn_Icc hT t ht) hg_D x v w hderiv_D
    refine hpull.congr_deriv ?_
    have hXt_fun : X t = fun z ↦ -deTurckField (g_D t) g₀ z := funext (hX_eq t ht)
    have hWt_mdiff : MDiffAt (T% (deTurckField (g_D t) g₀)) (φ t x) :=
      ((contMDiff_deTurckField (g_D t) g₀).mdifferentiable (by simp)) (φ t x)
    have hlie_neg :
        metricLieDeriv (g_D t) (X t) (φ t x) (mfderiv I I (φ t) x v) (mfderiv I I (φ t) x w) =
          -metricLieDeriv (g_D t) (deTurckField (g_D t) g₀) (φ t x)
            (mfderiv I I (φ t) x v) (mfderiv I I (φ t) x w) := by
      rw [hXt_fun]
      exact lieDerivMetric_neg (g_D t) hWt_mdiff _ _
    have hric_pull :
        metricRicciCLM (g_raw t) x v w =
          metricRicciCLM (g_D t) (φ t x) (mfderiv I I (φ t) x v) (mfderiv I I (φ t) x w) :=
      metricRicciCLM_pullback (g_D t) (φ t) _ _ x v w
    rw [hlie_neg, hric_pull]
    have hφt : (φ t : M → M) = timeDependentFlowOf X 0 t :=
      funext (timeDependentFlowDiffeomorph_apply hcomplete le_top hX 0 t)
    revert hφt
    generalize (φ t : M → M) = f
    rintro rfl
    ring
  -- 4. Glue a linear left extension `g_left` on `t < 0` for two-sided `HasDerivAt` at `t = 0`.
  obtain ⟨ε, hε, g_left, hg_left⟩ := exists_left_metric_extension g₀
  let g (t : ℝ) : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    if 0 ≤ t then g_raw t else g_left t
  have hg_eq_raw : ∀ t ≥ 0, g t = g_raw t := fun t ht ↦ by simp [g, ht]
  refine ⟨g, by rw [hg_eq_raw 0 le_rfl, hg_raw0], ?_⟩
  refine { smooth := ?_, flow := ?_ }
  · refine (hg_raw_cm.mono (Set.prod_mono Ico_subset_Icc_self Subset.rfl)).congr fun q hq ↦ ?_
    rw [hg_eq_raw q.1 hq.1.1]
  · intro t ht x v w
    dsimp only
    let _ : T2Space (WithMetric (g t)) := (WithMetric.homeomorph (g t)).symm.t2Space
    have hric_eq :
        (leviCivitaConnection I (WithMetric (g t))).ricciTensor
            (WithMetric.toWithMetric (g t) x)
            (mfderiv I I (WithMetric.toWithMetric (g t)) x v)
            (mfderiv I I (WithMetric.toWithMetric (g t)) x w) =
          metricRicciCLM (g t) x v w := by
      rw [metricRicciCLM_eq_toNondegenerateMetric,
        ricciTensor_toNondegenerateMetric_eq_withMetric (g t) x v w]
    rw [hric_eq]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · -- Boundary `t = 0`: glue right derivative from `g_raw` with left derivative from `g_left`.
      have hgt0 : g 0 = g₀ := by rw [hg_eq_raw 0 le_rfl, hg_raw0]
      have hright : HasDerivWithinAt (fun τ ↦ (g τ).inner x v w)
          (-2 * metricRicciCLM (g 0) x v w) (Ici 0) 0 := by
        have h1 : HasDerivWithinAt (fun τ ↦ (g_raw τ).inner x v w)
            (-2 * metricRicciCLM (g 0) x v w) (Icc 0 T) 0 := by
          rw [hg_eq_raw 0 le_rfl]
          exact hg_raw_pde 0 ⟨le_rfl, hT.le⟩ x v w
        have hmem : Icc 0 T ∈ 𝓝[Ici (0 : ℝ)] 0 := by
          refine Filter.mem_of_superset
            (inter_mem_nhdsWithin (Ici (0 : ℝ)) (isOpen_Iio.mem_nhds hT)) ?_
          rintro τ ⟨hτ1, hτ2⟩; exact ⟨hτ1, le_of_lt hτ2⟩
        have h2 := h1.mono_of_mem_nhdsWithin hmem
        refine h2.congr (fun τ hτ ↦ by rw [hg_eq_raw τ hτ]) (by rw [hg_eq_raw 0 le_rfl])
      have hleft : HasDerivWithinAt (fun τ ↦ (g τ).inner x v w)
          (-2 * metricRicciCLM (g 0) x v w) (Iic 0) 0 := by
        have hlin : HasDerivAt
            (fun τ ↦ g₀.inner x v w + τ * (-2 * metricRicciCLM g₀ x v w))
            (-2 * metricRicciCLM g₀ x v w) 0 := by
          have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const
            (-2 * metricRicciCLM g₀ x v w)).const_add (g₀.inner x v w)
          simpa only [one_mul, id_eq] using h1
        have hmem : Icc (-ε) 0 ∈ 𝓝[Iic (0 : ℝ)] 0 := by
          refine Filter.mem_of_superset
            (inter_mem_nhdsWithin (Iic (0 : ℝ)) (isOpen_Ioi.mem_nhds (neg_lt_zero.mpr hε))) ?_
          rintro τ ⟨hτ1, hτ2⟩; exact ⟨le_of_lt hτ2, hτ1⟩
        rw [hgt0]
        refine hlin.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [hgt0])
        filter_upwards [hmem] with τ hτ
        rcases eq_or_lt_of_le hτ.2 with rfl | hτ_neg
        · simp [hgt0]
        · simp only [g, not_le.mpr hτ_neg, ↓reduceIte]
          exact hg_left τ hτ x v w
      have hunion := hright.union hleft
      have hIci_Iic : Ici (0 : ℝ) ∪ Iic (0 : ℝ) = univ := by
        ext τ; simp
      rwa [hIci_Iic, hasDerivWithinAt_univ] at hunion
    · -- Interior `0 < t < T`: `Ioo 0 T ∈ 𝓝 t` and `g = g_raw` on `Ioo 0 T`.
      have hnhds : Icc 0 T ∈ 𝓝 t :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨ht_pos, ht.2⟩) Ioo_subset_Icc_self
      have h1 : HasDerivAt (fun τ ↦ (g_raw τ).inner x v w)
          (-2 * metricRicciCLM (g t) x v w) t := by
        rw [hg_eq_raw t ht.1]
        exact (hg_raw_pde t ⟨ht.1, ht.2.le⟩ x v w).hasDerivAt hnhds
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds ht_pos] with τ hτ
      rw [hg_eq_raw τ hτ.le]

end DeTurckPullbackTheorem

end TauCeti.Manifold

end
