module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.LorentzModel
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.UpperHalfSpace

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Cayley Transform, Isometry Group Identification, and Hyperbolic Distance

This module constructs the explicit Cayley transform between `TauCeti.UpperHalfSpace E` and
`TauCeti.hyperboloid (WithLp 2 (E × ℝ))` and establishes:

1. **Householder reflections and spatial rotations**: `lorentzOfLinearIsometryEquiv` and
   `exists_linearIsometryEquiv_map_eq`.
2. **Cayley homeomorphism and smooth derivative**: `cayleyToHyperboloid`,
   `hyperboloidToUpperHalfSpace`,
   `PaperLib.Dynamics.HomogeneousTeichmullerRigidity.cayleyHomeomorph`,
   smoothness `contDiffAt_cayleyAmbient` /
   `contDiffAt_cayleyInvAmbient`, and the exact Riemannian metric pullback
   `lorentzForm (cayleyDeriv p u) (cayleyDeriv p v) = (p.snd ^ 2)⁻¹ * ⟪u, v⟫_ℝ`.
3. **Isometry group isomorphism**: `upperHalfSpaceIsomMulEquivLorentz` identifying
   `Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E) ≃* OrthochronousLorentz (WithLp 2 (E × ℝ))`,
   realizing similarities (`lorentzSimilarity`) and unit inversion (`lorentzUnitInversion`).
4. **Stereographic boundary and Busemann kernel**: `stereoToSphere`, `sphereInfinity`,
   `sphereZero`, and `neg_lorentzForm_cayley_stereo`.
5. **Hyperbolic distance equality**: `riemannianEDist_upperHalfSpace_eq_hyperboloidDist`, proving
   that the Riemannian extended distance on `UpperHalfSpace E` equals `Hyperboloid.hyperboloidDist`
   via the Cayley transform.

## Main declarations

- `TauCeti.lorentzOfLinearIsometryEquiv`, `TauCeti.exists_linearIsometryEquiv_map_eq`.
- `TauCeti.cayleyToHyperboloid`, `TauCeti.hyperboloidToUpperHalfSpace`,
  `PaperLib.Dynamics.HomogeneousTeichmullerRigidity.cayleyHomeomorph`.
- `TauCeti.lorentzToUpperHalfSpaceIsom`, `TauCeti.upperHalfSpaceIsomMulEquivLorentz`.
- `TauCeti.stereoToSphere`, `TauCeti.sphereInfinity`, `TauCeti.sphereZero`,
  `TauCeti.neg_lorentzForm_cayley_stereo`.
- `TauCeti.riemannianEDist_upperHalfSpace_eq_hyperboloidDist`.
-/

@[expose] public section

noncomputable section

open Bundle Filter Manifold Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace TauCeti

/-! ### 1. Householder reflections and spatial rotations in `O⁺(V)` -/

section SpatialRotation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Lift a linear isometry equivalence `R : V ≃ₗᵢ[ℝ] V` to a basepoint-fixing element of
`O⁺(V)`. -/
def lorentzOfLinearIsometryEquiv (R : V ≃ₗᵢ[ℝ] V) : OrthochronousLorentz V where
  toEquiv := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr R.toContinuousLinearEquiv
  lorentzForm_map' u v := by
    simp [lorentzForm_apply, LinearIsometryEquiv.inner_map_map]
  future_pos' := zero_lt_one

@[simp]
theorem lorentzOfLinearIsometryEquiv_apply (R : V ≃ₗᵢ[ℝ] V) (v : ℝ × V) :
    lorentzOfLinearIsometryEquiv R v = (v.1, R v.2) := rfl

/-- Householder reflection sending `v` to `w` whenever `‖v‖ = ‖w‖`. -/
theorem exists_linearIsometryEquiv_map_eq {v w : V} (hvw : ‖v‖ = ‖w‖) :
    ∃ R : V ≃ₗᵢ[ℝ] V, R v = w := by
  by_cases h : v = w
  · exact ⟨LinearIsometryEquiv.refl ℝ V, h⟩
  · set u := v - w
    have hu : u ≠ 0 := sub_ne_zero.mpr h
    have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    let f : V →ₗ[ℝ] V :=
      { toFun := fun x ↦ x - ((2 * ⟪x, u⟫_ℝ) / ‖u‖ ^ 2) • u
        map_add' := fun x y ↦ by
          rw [inner_add_left]
          have : (2 * (⟪x, u⟫_ℝ + ⟪y, u⟫_ℝ)) / ‖u‖ ^ 2 =
              (2 * ⟪x, u⟫_ℝ) / ‖u‖ ^ 2 + (2 * ⟪y, u⟫_ℝ) / ‖u‖ ^ 2 := by ring
          rw [this, add_smul]
          abel
        map_smul' := fun r x ↦ by
          rw [inner_smul_left, RCLike.conj_to_real, RingHom.id_apply]
          have : (2 * (r * ⟪x, u⟫_ℝ)) / ‖u‖ ^ 2 = r * ((2 * ⟪x, u⟫_ℝ) / ‖u‖ ^ 2) := by ring
          rw [this, mul_smul, ← smul_sub] }
    have hinv : ∀ x, f (f x) = x := fun x ↦ by
      change (x - ((2 * ⟪x, u⟫_ℝ) / ‖u‖ ^ 2) • u) -
          ((2 * ⟪x - ((2 * ⟪x, u⟫_ℝ) / ‖u‖ ^ 2) • u, u⟫_ℝ) / ‖u‖ ^ 2) • u = x
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      have hc : (2 * (⟪x, u⟫_ℝ - (2 * ⟪x, u⟫_ℝ) / ‖u‖ ^ 2 * ‖u‖ ^ 2)) / ‖u‖ ^ 2 =
          -((2 * ⟪x, u⟫_ℝ) / ‖u‖ ^ 2) := by
        field_simp [hu2]
        ring
      rw [hc, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hnorm : ∀ x, ‖f x‖ = ‖x‖ := fun x ↦ by
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        change ‖x - ((2 * ⟪x, u⟫_ℝ) / ‖u‖ ^ 2) • u‖ ^ 2 = ‖x‖ ^ 2
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
        field_simp [hu2]
        ring
      nlinarith [norm_nonneg (f x), norm_nonneg x]
    let R : V ≃ₗᵢ[ℝ] V :=
      { LinearEquiv.ofInvolutive f hinv with norm_map' := hnorm }
    refine ⟨R, ?_⟩
    change v - ((2 * ⟪v, u⟫_ℝ) / ‖u‖ ^ 2) • u = w
    have hnum : 2 * ⟪v, u⟫_ℝ = ‖u‖ ^ 2 := by
      have hu_sq : ‖u‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, w⟫_ℝ + ‖w‖ ^ 2 := norm_sub_sq_real v w
      rw [hu_sq, hvw, inner_sub_right, real_inner_self_eq_norm_sq, hvw]
      ring
    rw [hnum, div_self hu2, one_smul]
    simp [u]

end SpatialRotation

/-! ### 2. Cayley Transform and Isomorphism `Isom(UpperHalfSpace E) ≃* O⁺(WithLp 2 (E × ℝ))` -/

section CayleyTransform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Standard basepoint `(0, 1)` of `UpperHalfSpace E`. -/
def upperHalfSpaceBasePoint : UpperHalfSpace E :=
  UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) zero_lt_one

omit [InnerProductSpace ℝ E] in
@[simp]
theorem coe_upperHalfSpaceBasePoint :
    (upperHalfSpaceBasePoint (E := E) : WithLp 2 (E × ℝ)) = WithLp.toLp 2 (0, 1) :=
  UpperHalfSpace.coe_mk _ _

omit [InnerProductSpace ℝ E] in
@[simp]
theorem height_upperHalfSpaceBasePoint :
    UpperHalfSpace.height (upperHalfSpaceBasePoint (E := E)) = 1 :=
  UpperHalfSpace.height_mk _ _

omit [InnerProductSpace ℝ E] in
/-- Continuity criterion into `UpperHalfSpace E` via `UpperHalfSpace.coe`. -/
theorem continuous_upperHalfSpace_of_coe {X : Type*} [TopologicalSpace X]
    {f : X → UpperHalfSpace E} (hf : Continuous (UpperHalfSpace.coe ∘ f)) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro a
  let e := chartAt (WithLp 2 (E × ℝ)) (f a)
  have hefa : e (f a) = UpperHalfSpace.coe (f a) := UpperHalfSpace.chartAt_apply (f a) (f a)
  have hmem : UpperHalfSpace.coe (f a) ∈ e.target :=
    hefa ▸ e.map_source (mem_chart_source _ (f a))
  have htarget : e.target ∈ 𝓝 (UpperHalfSpace.coe (f a)) := e.open_target.mem_nhds hmem
  have hev : (fun x ↦ e.symm (UpperHalfSpace.coe (f x))) =ᶠ[𝓝 a] f := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds htarget] with x hx
    apply UpperHalfSpace.coe_injective
    rw [← UpperHalfSpace.chartAt_apply (f a)]
    exact e.right_inv hx
  exact (ContinuousAt.comp (g := e.symm) (f := UpperHalfSpace.coe ∘ f)
    (e.continuousAt_symm hmem) (hf.continuousAt (x := a))).congr hev

/-- Ambient Cayley map from `WithLp 2 (E × ℝ)` (for `t > 0`) to `ℝ × WithLp 2 (E × ℝ)`. -/
def cayleyAmbient (p : WithLp 2 (E × ℝ)) : ℝ × WithLp 2 (E × ℝ) :=
  ((1 + ‖p.fst‖ ^ 2 + p.snd ^ 2) / (2 * p.snd),
    WithLp.toLp 2 (p.snd⁻¹ • p.fst, (‖p.fst‖ ^ 2 + p.snd ^ 2 - 1) / (2 * p.snd)))

theorem cayleyAmbient_mem_hyperboloid {p : WithLp 2 (E × ℝ)} (hp : 0 < p.snd) :
    cayleyAmbient p ∈ hyperboloid (WithLp 2 (E × ℝ)) := by
  rw [mem_hyperboloid, minkowskiNormSq_def]
  refine ⟨by dsimp only [cayleyAmbient]; positivity, ?_⟩
  have hnorm : ‖(cayleyAmbient p).2‖ ^ 2 =
      ‖p.snd⁻¹ • p.fst‖ ^ 2 + ((‖p.fst‖ ^ 2 + p.snd ^ 2 - 1) / (2 * p.snd)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    simp only [cayleyAmbient, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [hnorm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
  dsimp only [cayleyAmbient]
  have ht : p.snd ≠ 0 := hp.ne'
  field_simp [ht]
  ring

/-- The **Cayley transform** `UpperHalfSpace E → hyperboloid (WithLp 2 (E × ℝ))`. -/
def cayleyToHyperboloid (p : UpperHalfSpace E) : hyperboloid (WithLp 2 (E × ℝ)) :=
  ⟨cayleyAmbient (p : WithLp 2 (E × ℝ)),
    cayleyAmbient_mem_hyperboloid (UpperHalfSpace.snd_coe p ▸ UpperHalfSpace.height_pos p)⟩

@[simp]
theorem coe_cayleyToHyperboloid (p : UpperHalfSpace E) :
    (cayleyToHyperboloid p : ℝ × WithLp 2 (E × ℝ)) = cayleyAmbient (p : WithLp 2 (E × ℝ)) := rfl

theorem cayleyToHyperboloid_basePoint :
    (cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E)) : ℝ × WithLp 2 (E × ℝ)) =
      (1, 0) := by
  simp only [coe_cayleyToHyperboloid, cayleyAmbient, coe_upperHalfSpaceBasePoint,
    WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, inv_one, one_smul]
  refine Prod.ext (by norm_num) ?_
  apply (WithLp.ext_iff 2).mpr
  refine Prod.ext rfl (by norm_num)

theorem hyperboloid_sub_last_pos (q : hyperboloid (WithLp 2 (E × ℝ))) :
    0 < (q : ℝ × WithLp 2 (E × ℝ)).1 - (q : ℝ × WithLp 2 (E × ℝ)).2.snd := by
  have ht : 0 < (q : ℝ × WithLp 2 (E × ℝ)).1 := Hyperboloid.time_pos q
  have hsq : (q : ℝ × WithLp 2 (E × ℝ)).1 ^ 2 =
      1 + ‖(q : ℝ × WithLp 2 (E × ℝ)).2.fst‖ ^ 2 + (q : ℝ × WithLp 2 (E × ℝ)).2.snd ^ 2 := by
    have h := Hyperboloid.time_sq q
    have hn : ‖(q : ℝ × WithLp 2 (E × ℝ)).2‖ ^ 2 =
        ‖(q : ℝ × WithLp 2 (E × ℝ)).2.fst‖ ^ 2 + (q : ℝ × WithLp 2 (E × ℝ)).2.snd ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
      simp
    linarith
  nlinarith [sq_nonneg ‖(q : ℝ × WithLp 2 (E × ℝ)).2.fst‖]

/-- Ambient inverse Cayley map `ℝ × WithLp 2 (E × ℝ) → WithLp 2 (E × ℝ)`. -/
def cayleyInvAmbient (v : ℝ × WithLp 2 (E × ℝ)) : WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 ((v.1 - v.2.snd)⁻¹ • v.2.fst, (v.1 - v.2.snd)⁻¹)

/-- The inverse Cayley transform `hyperboloid (WithLp 2 (E × ℝ)) → UpperHalfSpace E`. -/
def hyperboloidToUpperHalfSpace (q : hyperboloid (WithLp 2 (E × ℝ))) : UpperHalfSpace E :=
  UpperHalfSpace.mk (cayleyInvAmbient (q : ℝ × WithLp 2 (E × ℝ)))
    (inv_pos.mpr (hyperboloid_sub_last_pos q))

@[simp]
theorem coe_hyperboloidToUpperHalfSpace (q : hyperboloid (WithLp 2 (E × ℝ))) :
    (hyperboloidToUpperHalfSpace q : WithLp 2 (E × ℝ)) =
      cayleyInvAmbient (q : ℝ × WithLp 2 (E × ℝ)) :=
  UpperHalfSpace.coe_mk _ _

@[simp]
theorem hyperboloidToUpperHalfSpace_cayley (p : UpperHalfSpace E) :
    hyperboloidToUpperHalfSpace (cayleyToHyperboloid p) = p := by
  apply UpperHalfSpace.ext
  apply (WithLp.ext_iff 2).mpr
  have ht : (p : WithLp 2 (E × ℝ)).snd ≠ 0 :=
    (UpperHalfSpace.snd_coe p ▸ UpperHalfSpace.height_pos p).ne'
  have hsub : (cayleyAmbient (p : WithLp 2 (E × ℝ))).1 -
      (cayleyAmbient (p : WithLp 2 (E × ℝ))).2.snd = ((p : WithLp 2 (E × ℝ)).snd)⁻¹ := by
    simp only [cayleyAmbient, WithLp.toLp_snd]
    field_simp [ht]
    ring
  rw [coe_hyperboloidToUpperHalfSpace, coe_cayleyToHyperboloid, cayleyInvAmbient, hsub, inv_inv]
  refine Prod.ext ?_ rfl
  simp only [cayleyAmbient, WithLp.toLp_fst, smul_smul, mul_inv_cancel₀ ht, one_smul]
  rfl

@[simp]
theorem cayley_hyperboloidToUpperHalfSpace (q : hyperboloid (WithLp 2 (E × ℝ))) :
    cayleyToHyperboloid (hyperboloidToUpperHalfSpace q) = q := by
  apply Subtype.ext
  rw [coe_cayleyToHyperboloid, coe_hyperboloidToUpperHalfSpace, cayleyInvAmbient]
  have hu : 0 < (q : ℝ × WithLp 2 (E × ℝ)).1 - (q : ℝ × WithLp 2 (E × ℝ)).2.snd :=
    hyperboloid_sub_last_pos q
  have hsq : (q : ℝ × WithLp 2 (E × ℝ)).1 ^ 2 =
      1 + ‖(q : ℝ × WithLp 2 (E × ℝ)).2.fst‖ ^ 2 + (q : ℝ × WithLp 2 (E × ℝ)).2.snd ^ 2 := by
    have h := Hyperboloid.time_sq q
    have hn : ‖(q : ℝ × WithLp 2 (E × ℝ)).2‖ ^ 2 =
        ‖(q : ℝ × WithLp 2 (E × ℝ)).2.fst‖ ^ 2 + (q : ℝ × WithLp 2 (E × ℝ)).2.snd ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
      simp
    linarith
  set s := (q : ℝ × WithLp 2 (E × ℝ)).1
  set y := (q : ℝ × WithLp 2 (E × ℝ)).2.fst
  set z := (q : ℝ × WithLp 2 (E × ℝ)).2.snd
  have hnorm_scaled : ‖(s - z)⁻¹ • y‖ ^ 2 = ‖y‖ ^ 2 / (s - z) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu), mul_pow, inv_pow,
      div_eq_inv_mul]
  simp only [cayleyAmbient, WithLp.toLp_fst, WithLp.toLp_snd, hnorm_scaled, inv_inv, smul_smul,
    mul_inv_cancel₀ hu.ne', one_smul]
  refine Prod.ext ?_ ?_
  · have : ‖y‖ ^ 2 = s ^ 2 - z ^ 2 - 1 := by linarith
    rw [this]
    field_simp [hu.ne']
    ring
  · apply (WithLp.ext_iff 2).mpr
    refine Prod.ext rfl ?_
    change (‖y‖ ^ 2 / (s - z) ^ 2 + ((s - z)⁻¹) ^ 2 - 1) / (2 * (s - z)⁻¹) = z
    have : ‖y‖ ^ 2 = s ^ 2 - z ^ 2 - 1 := by linarith
    rw [this]
    field_simp [hu.ne']
    ring

end CayleyTransform

end TauCeti

namespace PaperLib.Dynamics.HomogeneousTeichmullerRigidity

open TauCeti

/-- The Cayley transform as a homeomorphism `UpperHalfSpace E ≃ₜ hyperboloid (WithLp 2 (E × ℝ))`. -/
def cayleyHomeomorph {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    UpperHalfSpace E ≃ₜ hyperboloid (WithLp 2 (E × ℝ)) where
  toFun := cayleyToHyperboloid
  invFun := hyperboloidToUpperHalfSpace
  left_inv := hyperboloidToUpperHalfSpace_cayley
  right_inv := cayley_hyperboloidToUpperHalfSpace
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hcoe : Continuous (UpperHalfSpace.coe (E := E)) := UpperHalfSpace.contMDiff_coe.continuous
    have hx : Continuous (fun p : UpperHalfSpace E ↦ (p : WithLp 2 (E × ℝ)).fst) :=
      (WithLp.fstL 2 ℝ E ℝ).continuous.comp hcoe
    have ht : Continuous (fun p : UpperHalfSpace E ↦ (p : WithLp 2 (E × ℝ)).snd) :=
      (WithLp.sndL 2 ℝ E ℝ).continuous.comp hcoe
    have htne : ∀ p : UpperHalfSpace E, 2 * (p : WithLp 2 (E × ℝ)).snd ≠ 0 := fun p ↦
      mul_ne_zero two_ne_zero (UpperHalfSpace.snd_coe p ▸ UpperHalfSpace.height_pos p).ne'
    have hfst : Continuous (fun p : UpperHalfSpace E ↦
        (1 + ‖(p : WithLp 2 (E × ℝ)).fst‖ ^ 2 + (p : WithLp 2 (E × ℝ)).snd ^ 2) /
          (2 * (p : WithLp 2 (E × ℝ)).snd)) :=
      ((continuous_const.add (hx.norm.pow 2)).add (ht.pow 2)).div
        (continuous_const.mul ht) htne
    have hsnd : Continuous (fun p : UpperHalfSpace E ↦
        WithLp.toLp 2 (((p : WithLp 2 (E × ℝ)).snd)⁻¹ • (p : WithLp 2 (E × ℝ)).fst,
          (‖(p : WithLp 2 (E × ℝ)).fst‖ ^ 2 + (p : WithLp 2 (E × ℝ)).snd ^ 2 - 1) /
            (2 * (p : WithLp 2 (E × ℝ)).snd))) :=
      (WithLp.homeomorphProd 2 E ℝ).symm.continuous.comp <|
        ((ht.inv₀ fun p ↦
          (UpperHalfSpace.snd_coe p ▸ UpperHalfSpace.height_pos p).ne').smul hx).prodMk
          ((((hx.norm.pow 2).add (ht.pow 2)).sub continuous_const).div
            (continuous_const.mul ht) htne)
    exact hfst.prodMk hsnd
  continuous_invFun := by
    refine continuous_upperHalfSpace_of_coe ?_
    have hfun : UpperHalfSpace.coe ∘ (hyperboloidToUpperHalfSpace (E := E)) =
        fun q : hyperboloid (WithLp 2 (E × ℝ)) ↦ cayleyInvAmbient (q : ℝ × WithLp 2 (E × ℝ)) :=
      funext coe_hyperboloidToUpperHalfSpace
    rw [hfun]
    have hs : Continuous (fun q : hyperboloid (WithLp 2 (E × ℝ)) ↦
        (q : ℝ × WithLp 2 (E × ℝ)).1) := continuous_fst.comp continuous_subtype_val
    have hy : Continuous (fun q : hyperboloid (WithLp 2 (E × ℝ)) ↦
        (q : ℝ × WithLp 2 (E × ℝ)).2.fst) :=
      (WithLp.fstL 2 ℝ E ℝ).continuous.comp (continuous_snd.comp continuous_subtype_val)
    have hz : Continuous (fun q : hyperboloid (WithLp 2 (E × ℝ)) ↦
        (q : ℝ × WithLp 2 (E × ℝ)).2.snd) :=
      (WithLp.sndL 2 ℝ E ℝ).continuous.comp (continuous_snd.comp continuous_subtype_val)
    have hinv : Continuous (fun q : hyperboloid (WithLp 2 (E × ℝ)) ↦
        ((q : ℝ × WithLp 2 (E × ℝ)).1 - (q : ℝ × WithLp 2 (E × ℝ)).2.snd)⁻¹) :=
      (hs.sub hz).inv₀ fun q ↦ (hyperboloid_sub_last_pos q).ne'
    exact (WithLp.homeomorphProd 2 E ℝ).symm.continuous.comp ((hinv.smul hy).prodMk hinv)

end PaperLib.Dynamics.HomogeneousTeichmullerRigidity

namespace TauCeti

section CayleyTransform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Smoothness of `cayleyAmbient` at any point with strictly positive height. -/
theorem contDiffAt_cayleyAmbient {p : WithLp 2 (E × ℝ)} (hp : 0 < p.snd) :
    ContDiffAt ℝ ∞ cayleyAmbient p := by
  have hx : ContDiffAt ℝ ∞ (fun q : WithLp 2 (E × ℝ) ↦ q.fst) p :=
    (WithLp.fstL 2 ℝ E ℝ).contDiff.contDiffAt
  have ht : ContDiffAt ℝ ∞ (fun q : WithLp 2 (E × ℝ) ↦ q.snd) p :=
    (WithLp.sndL 2 ℝ E ℝ).contDiff.contDiffAt
  have hnx : ContDiffAt ℝ ∞ (fun q : WithLp 2 (E × ℝ) ↦ ‖q.fst‖ ^ 2) p := by
    have : (fun q : WithLp 2 (E × ℝ) ↦ ‖q.fst‖ ^ 2) = fun q ↦ ⟪q.fst, q.fst⟫_ℝ :=
      funext fun q ↦ (real_inner_self_eq_norm_sq _).symm
    rw [this]
    exact hx.inner ℝ hx
  have h1 : ContDiffAt ℝ ∞ (fun q : WithLp 2 (E × ℝ) ↦
      (1 + ‖q.fst‖ ^ 2 + q.snd ^ 2) / (2 * q.snd)) p :=
    ((contDiffAt_const.add hnx).add (ht.pow 2)).div
      (contDiffAt_const.mul ht) (mul_ne_zero two_ne_zero hp.ne')
  have h2 : ContDiffAt ℝ ∞ (fun q : WithLp 2 (E × ℝ) ↦ q.snd⁻¹ • q.fst) p :=
    (ht.inv hp.ne').smul hx
  have h3 : ContDiffAt ℝ ∞ (fun q : WithLp 2 (E × ℝ) ↦
      (‖q.fst‖ ^ 2 + q.snd ^ 2 - 1) / (2 * q.snd)) p :=
    ((hnx.add (ht.pow 2)).sub contDiffAt_const).div
      (contDiffAt_const.mul ht) (mul_ne_zero two_ne_zero hp.ne')
  exact h1.prodMk
    ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.contDiffAt.comp p (h2.prodMk h3))

/-- Smoothness of `cayleyInvAmbient` at any point with `v.1 ≠ v.2.snd`. -/
theorem contDiffAt_cayleyInvAmbient {v : ℝ × WithLp 2 (E × ℝ)} (hv : v.1 - v.2.snd ≠ 0) :
    ContDiffAt ℝ ∞ cayleyInvAmbient v := by
  have hs : ContDiffAt ℝ ∞ (fun w : ℝ × WithLp 2 (E × ℝ) ↦ w.1) v := contDiffAt_fst
  have hy : ContDiffAt ℝ ∞ (fun w : ℝ × WithLp 2 (E × ℝ) ↦ w.2.fst) v :=
    (WithLp.fstL 2 ℝ E ℝ).contDiff.contDiffAt.comp v contDiffAt_snd
  have hz : ContDiffAt ℝ ∞ (fun w : ℝ × WithLp 2 (E × ℝ) ↦ w.2.snd) v :=
    (WithLp.sndL 2 ℝ E ℝ).contDiff.contDiffAt.comp v contDiffAt_snd
  have hinv : ContDiffAt ℝ ∞ (fun w : ℝ × WithLp 2 (E × ℝ) ↦ (w.1 - w.2.snd)⁻¹) v :=
    (hs.sub hz).inv hv
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.contDiffAt.comp v
    ((hinv.smul hy).prodMk hinv)

/-- Explicit Fréchet derivative of `cayleyAmbient` at `p` with `0 < p.snd`. -/
def cayleyDeriv (p : WithLp 2 (E × ℝ)) : WithLp 2 (E × ℝ) →L[ℝ] ℝ × WithLp 2 (E × ℝ) :=
  let eL : WithLp 2 (E × ℝ) →L[ℝ] E := WithLp.fstL 2 ℝ E ℝ
  let rL : WithLp 2 (E × ℝ) →L[ℝ] ℝ := WithLp.sndL 2 ℝ E ℝ
  let toL2 : (E × ℝ) →L[ℝ] WithLp 2 (E × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap
  let dfst : WithLp 2 (E × ℝ) →L[ℝ] ℝ :=
    p.snd⁻¹ • (innerSL ℝ p.fst).comp eL +
      ((p.snd ^ 2 - ‖p.fst‖ ^ 2 - 1) / (2 * p.snd ^ 2)) • rL
  let dy : WithLp 2 (E × ℝ) →L[ℝ] E :=
    p.snd⁻¹ • eL - (p.snd ^ 2)⁻¹ • (rL.smulRight p.fst)
  let dz : WithLp 2 (E × ℝ) →L[ℝ] ℝ :=
    p.snd⁻¹ • (innerSL ℝ p.fst).comp eL +
      ((p.snd ^ 2 - ‖p.fst‖ ^ 2 + 1) / (2 * p.snd ^ 2)) • rL
  dfst.prod (toL2.comp (dy.prod dz))

theorem hasFDerivAt_cayleyAmbient {p : WithLp 2 (E × ℝ)} (hp : 0 < p.snd) :
    HasFDerivAt cayleyAmbient (cayleyDeriv p) p := by
  have ht : p.snd ≠ 0 := hp.ne'
  let eL : WithLp 2 (E × ℝ) →L[ℝ] E := WithLp.fstL 2 ℝ E ℝ
  let rL : WithLp 2 (E × ℝ) →L[ℝ] ℝ := WithLp.sndL 2 ℝ E ℝ
  let toL2 : (E × ℝ) →L[ℝ] WithLp 2 (E × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap
  have he : HasFDerivAt (fun q : WithLp 2 (E × ℝ) ↦ q.fst) eL p := eL.hasFDerivAt
  have hr : HasFDerivAt (fun q : WithLp 2 (E × ℝ) ↦ q.snd) rL p := rL.hasFDerivAt
  have hnx : HasFDerivAt (fun q : WithLp 2 (E × ℝ) ↦ ‖q.fst‖ ^ 2)
      ((2 : ℝ) • (innerSL ℝ p.fst).comp eL) p := by
    have h1 := (hasStrictFDerivAt_norm_sq p.fst).hasFDerivAt.comp p he
    exact h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [eL])
  have hnt : HasFDerivAt (fun q : WithLp 2 (E × ℝ) ↦ q.snd ^ 2) ((2 * p.snd) • rL) p := by
    have := hr.pow 2
    exact this.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [rL])
  have hnum1 : HasFDerivAt (fun q : WithLp 2 (E × ℝ) ↦ 1 + ‖q.fst‖ ^ 2 + q.snd ^ 2)
      ((2 : ℝ) • (innerSL ℝ p.fst).comp eL + (2 * p.snd) • rL) p :=
    (hnx.const_add 1).add hnt
  have hnum2 : HasFDerivAt (fun q : WithLp 2 (E × ℝ) ↦ ‖q.fst‖ ^ 2 + q.snd ^ 2 - 1)
      ((2 : ℝ) • (innerSL ℝ p.fst).comp eL + (2 * p.snd) • rL) p :=
    (hnx.add hnt).sub_const 1
  have hden : HasFDerivAt (fun q : WithLp 2 (E × ℝ) ↦ 2 * q.snd) ((2 : ℝ) • rL) p :=
    hr.const_mul 2
  have hden_inv := (hasDerivAt_inv (mul_ne_zero two_ne_zero ht)).comp_hasFDerivAt p hden
  have hr_inv := (hasDerivAt_inv ht).comp_hasFDerivAt p hr
  have hfst : HasFDerivAt (fun q : WithLp 2 (E × ℝ) ↦ (1 + ‖q.fst‖ ^ 2 + q.snd ^ 2) / (2 * q.snd))
      (p.snd⁻¹ • (innerSL ℝ p.fst).comp eL +
        ((p.snd ^ 2 - ‖p.fst‖ ^ 2 - 1) / (2 * p.snd ^ 2)) • rL) p :=
    ((hnum1.mul hden_inv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ div_eq_mul_inv _ _)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
          innerSL_apply_apply, smul_eq_mul, eL, rL, WithLp.fstL_apply, WithLp.sndL_apply]
        field_simp [ht]
        ring)
  have hz : HasFDerivAt (fun q : WithLp 2 (E × ℝ) ↦ (‖q.fst‖ ^ 2 + q.snd ^ 2 - 1) / (2 * q.snd))
      (p.snd⁻¹ • (innerSL ℝ p.fst).comp eL +
        ((p.snd ^ 2 - ‖p.fst‖ ^ 2 + 1) / (2 * p.snd ^ 2)) • rL) p :=
    ((hnum2.mul hden_inv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ div_eq_mul_inv _ _)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
          innerSL_apply_apply, smul_eq_mul, eL, rL, WithLp.fstL_apply, WithLp.sndL_apply]
        field_simp [ht]
        ring)
  have hy : HasFDerivAt (fun q : WithLp 2 (E × ℝ) ↦ q.snd⁻¹ • q.fst)
      (p.snd⁻¹ • eL - (p.snd ^ 2)⁻¹ • (rL.smulRight p.fst)) p :=
    (HasFDerivAt.smul hr_inv he).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by
        simp only [sub_apply, add_apply, neg_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          Function.comp_apply, eL, rL, WithLp.fstL_apply, WithLp.sndL_apply, smul_eq_mul, neg_smul,
          smul_smul]
        rw [sub_eq_add_neg, add_comm])
  exact hfst.prodMk (toL2.hasFDerivAt.comp p (hy.prodMk hz))

/-- Exact pullback of `lorentzForm` along `cayleyDeriv`: it equals the upper half-space metric
`t⁻² * ⟪u, v⟫` on `WithLp 2 (E × ℝ)`. -/
theorem lorentzForm_cayleyDeriv {p : WithLp 2 (E × ℝ)} (hp : 0 < p.snd)
    (u v : WithLp 2 (E × ℝ)) :
    lorentzForm (cayleyDeriv p u) (cayleyDeriv p v) = (p.snd ^ 2)⁻¹ * ⟪u, v⟫_ℝ := by
  have ht : p.snd ≠ 0 := hp.ne'
  have hc : ∀ w : WithLp 2 (E × ℝ), cayleyDeriv p w =
      (p.snd⁻¹ * ⟪p.fst, w.fst⟫_ℝ + ((p.snd ^ 2 - ‖p.fst‖ ^ 2 - 1) / (2 * p.snd ^ 2)) * w.snd,
        WithLp.toLp 2 (p.snd⁻¹ • w.fst - ((p.snd ^ 2)⁻¹ * w.snd) • p.fst,
          p.snd⁻¹ * ⟪p.fst, w.fst⟫_ℝ +
            ((p.snd ^ 2 - ‖p.fst‖ ^ 2 + 1) / (2 * p.snd ^ 2)) * w.snd)) := fun w ↦ by
    simp only [cayleyDeriv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      WithLp.fstL_apply, WithLp.sndL_apply, smul_eq_mul, smul_smul]
    rfl
  rw [hc u, hc v, lorentzForm_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  have huf : u.ofLp.1 = u.fst := rfl
  have hvf : v.ofLp.1 = v.fst := rfl
  have hus : u.ofLp.2 = u.snd := rfl
  have hvs : v.ofLp.2 = v.snd := rfl
  have hR : ∀ a b : ℝ, ⟪a, b⟫_ℝ = b * a := fun _ _ ↦ rfl
  simp only [huf, hvf, hus, hvs, hR, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    real_inner_comm p.fst u.fst]
  field_simp [ht]
  ring

/-- Helper linear map for `lorentzSimilarity`. -/
def lorentzSimilarityLinear (c : ℝ) (A : E ≃ₗᵢ[ℝ] E) (b : E) :
    (ℝ × WithLp 2 (E × ℝ)) →ₗ[ℝ] (ℝ × WithLp 2 (E × ℝ)) where
  toFun v :=
    let u := v.1 - v.2.snd
    let w := v.1 + v.2.snd
    let y := v.2.fst
    let u' := c⁻¹ * u
    let w' := c * w + 2 * ⟪A y, b⟫_ℝ + c⁻¹ * ‖b‖ ^ 2 * u
    let y' := A y + (c⁻¹ * u) • b
    ((w' + u') / 2, WithLp.toLp 2 (y', (w' - u') / 2))
  map_add' v₁ v₂ := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.snd_add, WithLp.add_fst, WithLp.add_snd, map_add,
        inner_add_left]
      ring
    · apply (WithLp.ext_iff 2).mpr
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.snd_add, WithLp.add_fst, WithLp.add_snd,
          WithLp.ofLp_add, map_add]
        module
      · simp only [Prod.fst_add, Prod.snd_add, WithLp.add_fst, WithLp.add_snd,
          WithLp.ofLp_add, map_add, inner_add_left]
        ring
  map_smul' r v := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, Prod.smul_snd, WithLp.smul_fst, WithLp.smul_snd, smul_eq_mul,
        RingHom.id_apply, map_smul, inner_smul_left, RCLike.conj_to_real]
      ring
    · apply (WithLp.ext_iff 2).mpr
      refine Prod.ext ?_ ?_
      · simp only [Prod.smul_fst, Prod.smul_snd, WithLp.smul_fst, WithLp.smul_snd,
          WithLp.ofLp_smul, smul_eq_mul, RingHom.id_apply, map_smul]
        module
      · simp only [Prod.smul_fst, Prod.smul_snd, WithLp.smul_fst, WithLp.smul_snd,
          WithLp.ofLp_smul, smul_eq_mul, RingHom.id_apply, map_smul, inner_smul_left,
          RCLike.conj_to_real]
        ring

theorem continuous_lorentzSimilarityLinear (c : ℝ) (A : E ≃ₗᵢ[ℝ] E) (b : E) :
    Continuous (lorentzSimilarityLinear c A b) := by
  have hs : Continuous (fun v : ℝ × WithLp 2 (E × ℝ) ↦ v.1) := continuous_fst
  have hy : Continuous (fun v : ℝ × WithLp 2 (E × ℝ) ↦ v.2.fst) :=
    (WithLp.fstL 2 ℝ E ℝ).continuous.comp continuous_snd
  have hz : Continuous (fun v : ℝ × WithLp 2 (E × ℝ) ↦ v.2.snd) :=
    (WithLp.sndL 2 ℝ E ℝ).continuous.comp continuous_snd
  have hu : Continuous (fun v : ℝ × WithLp 2 (E × ℝ) ↦ v.1 - v.2.snd) := hs.sub hz
  have hw : Continuous (fun v : ℝ × WithLp 2 (E × ℝ) ↦ v.1 + v.2.snd) := hs.add hz
  have hAy : Continuous (fun v : ℝ × WithLp 2 (E × ℝ) ↦ A v.2.fst) := A.continuous.comp hy
  have hu' : Continuous (fun v : ℝ × WithLp 2 (E × ℝ) ↦ c⁻¹ * (v.1 - v.2.snd)) :=
    continuous_const.mul hu
  have hw' : Continuous (fun v : ℝ × WithLp 2 (E × ℝ) ↦
      c * (v.1 + v.2.snd) + 2 * ⟪A v.2.fst, b⟫_ℝ + c⁻¹ * ‖b‖ ^ 2 * (v.1 - v.2.snd)) :=
    ((continuous_const.mul hw).add (continuous_const.mul (hAy.inner continuous_const))).add
      (continuous_const.mul hu)
  have hy' : Continuous (fun v : ℝ × WithLp 2 (E × ℝ) ↦
      A v.2.fst + (c⁻¹ * (v.1 - v.2.snd)) • b) :=
    hAy.add (hu'.smul continuous_const)
  exact ((hw'.add hu').div_const 2).prodMk
    ((WithLp.homeomorphProd 2 E ℝ).symm.continuous.comp (hy'.prodMk ((hw'.sub hu').div_const 2)))

/-- Lorentz realization of an upper half-space similarity `(x, t) ↦ (c • A x + b, c * t)`. -/
def lorentzSimilarity (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E) (b : E) :
    OrthochronousLorentz (WithLp 2 (E × ℝ)) := by
  let L : (ℝ × WithLp 2 (E × ℝ)) →L[ℝ] (ℝ × WithLp 2 (E × ℝ)) :=
    { toLinearMap := lorentzSimilarityLinear c A b
      cont := continuous_lorentzSimilarityLinear c A b }
  let Linv : (ℝ × WithLp 2 (E × ℝ)) →L[ℝ] (ℝ × WithLp 2 (E × ℝ)) :=
    { toLinearMap := lorentzSimilarityLinear c⁻¹ A.symm (-(c⁻¹ • A.symm b))
      cont := continuous_lorentzSimilarityLinear c⁻¹ A.symm (-(c⁻¹ • A.symm b)) }
  have hinv_b : ‖-(c⁻¹ • A.symm b)‖ ^ 2 = c⁻¹ ^ 2 * ‖b‖ ^ 2 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc),
      LinearIsometryEquiv.norm_map, mul_pow]
  have hleft : ∀ v, Linv (L v) = v := fun v ↦ by
    have hinner_b : ⟪A.symm (A v.2.fst), -(c⁻¹ • A.symm b)⟫_ℝ = -(c⁻¹ * ⟪A v.2.fst, b⟫_ℝ) := by
      rw [A.symm_apply_apply, inner_neg_right, inner_smul_right,
        ← LinearIsometryEquiv.inner_map_map A, A.apply_symm_apply]
    have hinner_bb : ⟪A.symm b, -(c⁻¹ • A.symm b)⟫_ℝ = -(c⁻¹ * ‖b‖ ^ 2) := by
      rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
        LinearIsometryEquiv.norm_map]
    refine Prod.ext ?_ ?_
    · change (((c⁻¹ * (((c * (v.1 + v.2.snd) + 2 * ⟪A v.2.fst, b⟫_ℝ +
        c⁻¹ * ‖b‖ ^ 2 * (v.1 - v.2.snd) + c⁻¹ * (v.1 - v.2.snd)) / 2) +
        ((c * (v.1 + v.2.snd) + 2 * ⟪A v.2.fst, b⟫_ℝ +
          c⁻¹ * ‖b‖ ^ 2 * (v.1 - v.2.snd) - c⁻¹ * (v.1 - v.2.snd)) / 2)) +
        2 * ⟪A.symm (A v.2.fst + (c⁻¹ * (v.1 - v.2.snd)) • b), -(c⁻¹ • A.symm b)⟫_ℝ +
        c⁻¹⁻¹ * ‖-(c⁻¹ • A.symm b)‖ ^ 2 *
          (((c * (v.1 + v.2.snd) + 2 * ⟪A v.2.fst, b⟫_ℝ +
            c⁻¹ * ‖b‖ ^ 2 * (v.1 - v.2.snd) + c⁻¹ * (v.1 - v.2.snd)) / 2) -
            ((c * (v.1 + v.2.snd) + 2 * ⟪A v.2.fst, b⟫_ℝ +
              c⁻¹ * ‖b‖ ^ 2 * (v.1 - v.2.snd) - c⁻¹ * (v.1 - v.2.snd)) / 2))) +
        c⁻¹⁻¹ * (((c * (v.1 + v.2.snd) + 2 * ⟪A v.2.fst, b⟫_ℝ +
          c⁻¹ * ‖b‖ ^ 2 * (v.1 - v.2.snd) + c⁻¹ * (v.1 - v.2.snd)) / 2) -
          ((c * (v.1 + v.2.snd) + 2 * ⟪A v.2.fst, b⟫_ℝ +
            c⁻¹ * ‖b‖ ^ 2 * (v.1 - v.2.snd) - c⁻¹ * (v.1 - v.2.snd)) / 2))) / 2) = v.1
      rw [map_add, map_smul, inner_add_left, inner_smul_left, RCLike.conj_to_real, hinner_b,
        hinner_bb, hinv_b, inv_inv]
      field_simp [hc.ne']
      ring
    · apply (WithLp.ext_iff 2).mpr
      refine Prod.ext ?_ ?_
      · change A.symm (A v.2.fst + (c⁻¹ * (v.1 - v.2.snd)) • b) +
          (c⁻¹⁻¹ * (((c * (v.1 + v.2.snd) + 2 * ⟪A v.2.fst, b⟫_ℝ +
            c⁻¹ * ‖b‖ ^ 2 * (v.1 - v.2.snd) + c⁻¹ * (v.1 - v.2.snd)) / 2) -
            ((c * (v.1 + v.2.snd) + 2 * ⟪A v.2.fst, b⟫_ℝ +
              c⁻¹ * ‖b‖ ^ 2 * (v.1 - v.2.snd) - c⁻¹ * (v.1 - v.2.snd)) / 2))) •
            (-(c⁻¹ • A.symm b)) = v.2.fst
        rw [map_add, map_smul, A.symm_apply_apply, inv_inv, smul_neg, smul_smul]
        have hcoeff : c * (((c * (v.1 + v.2.snd) + 2 * ⟪A v.2.fst, b⟫_ℝ +
            c⁻¹ * ‖b‖ ^ 2 * (v.1 - v.2.snd) + c⁻¹ * (v.1 - v.2.snd)) / 2 -
            (c * (v.1 + v.2.snd) + 2 * ⟪A v.2.fst, b⟫_ℝ +
              c⁻¹ * ‖b‖ ^ 2 * (v.1 - v.2.snd) - c⁻¹ * (v.1 - v.2.snd)) / 2)) * c⁻¹ =
            c⁻¹ * (v.1 - v.2.snd) := by
          field_simp [hc.ne']
          ring
        rw [hcoeff, add_neg_cancel_right]
      · change (((c⁻¹ * (((c * (v.1 + v.2.snd) + 2 * ⟪A v.2.fst, b⟫_ℝ +
          c⁻¹ * ‖b‖ ^ 2 * (v.1 - v.2.snd) + c⁻¹ * (v.1 - v.2.snd)) / 2) +
          ((c * (v.1 + v.2.snd) + 2 * ⟪A v.2.fst, b⟫_ℝ +
            c⁻¹ * ‖b‖ ^ 2 * (v.1 - v.2.snd) - c⁻¹ * (v.1 - v.2.snd)) / 2)) +
          2 * ⟪A.symm (A v.2.fst + (c⁻¹ * (v.1 - v.2.snd)) • b), -(c⁻¹ • A.symm b)⟫_ℝ +
          c⁻¹⁻¹ * ‖-(c⁻¹ • A.symm b)‖ ^ 2 *
            (((c * (v.1 + v.2.snd) + 2 * ⟪A v.2.fst, b⟫_ℝ +
              c⁻¹ * ‖b‖ ^ 2 * (v.1 - v.2.snd) + c⁻¹ * (v.1 - v.2.snd)) / 2) -
              ((c * (v.1 + v.2.snd) + 2 * ⟪A v.2.fst, b⟫_ℝ +
                c⁻¹ * ‖b‖ ^ 2 * (v.1 - v.2.snd) - c⁻¹ * (v.1 - v.2.snd)) / 2))) -
          c⁻¹⁻¹ * (((c * (v.1 + v.2.snd) + 2 * ⟪A v.2.fst, b⟫_ℝ +
            c⁻¹ * ‖b‖ ^ 2 * (v.1 - v.2.snd) + c⁻¹ * (v.1 - v.2.snd)) / 2) -
            ((c * (v.1 + v.2.snd) + 2 * ⟪A v.2.fst, b⟫_ℝ +
              c⁻¹ * ‖b‖ ^ 2 * (v.1 - v.2.snd) - c⁻¹ * (v.1 - v.2.snd)) / 2))) / 2) = v.2.snd
        rw [map_add, map_smul, inner_add_left, inner_smul_left, RCLike.conj_to_real, hinner_b,
          hinner_bb, hinv_b, inv_inv]
        field_simp [hc.ne']
        ring
  have hright : ∀ v, L (Linv v) = v := fun v ↦ by
    have hinner_y : ⟪A.symm v.2.fst, -(c⁻¹ • A.symm b)⟫_ℝ = -(c⁻¹ * ⟪v.2.fst, b⟫_ℝ) := by
      rw [inner_neg_right, inner_smul_right, LinearIsometryEquiv.inner_map_map]
    refine Prod.ext ?_ ?_
    · change (((c * (((c⁻¹ * (v.1 + v.2.snd) + 2 * ⟪A.symm v.2.fst, -(c⁻¹ • A.symm b)⟫_ℝ +
        c⁻¹⁻¹ * ‖-(c⁻¹ • A.symm b)‖ ^ 2 * (v.1 - v.2.snd) + c⁻¹⁻¹ * (v.1 - v.2.snd)) / 2) +
        ((c⁻¹ * (v.1 + v.2.snd) + 2 * ⟪A.symm v.2.fst, -(c⁻¹ • A.symm b)⟫_ℝ +
          c⁻¹⁻¹ * ‖-(c⁻¹ • A.symm b)‖ ^ 2 * (v.1 - v.2.snd) - c⁻¹⁻¹ * (v.1 - v.2.snd)) / 2)) +
        2 * ⟪A (A.symm v.2.fst + (c⁻¹⁻¹ * (v.1 - v.2.snd)) • -(c⁻¹ • A.symm b)), b⟫_ℝ +
        c⁻¹ * ‖b‖ ^ 2 *
          (((c⁻¹ * (v.1 + v.2.snd) + 2 * ⟪A.symm v.2.fst, -(c⁻¹ • A.symm b)⟫_ℝ +
            c⁻¹⁻¹ * ‖-(c⁻¹ • A.symm b)‖ ^ 2 * (v.1 - v.2.snd) + c⁻¹⁻¹ * (v.1 - v.2.snd)) / 2) -
            ((c⁻¹ * (v.1 + v.2.snd) + 2 * ⟪A.symm v.2.fst, -(c⁻¹ • A.symm b)⟫_ℝ +
              c⁻¹⁻¹ * ‖-(c⁻¹ • A.symm b)‖ ^ 2 * (v.1 - v.2.snd) - c⁻¹⁻¹ * (v.1 - v.2.snd)) / 2))) +
        c⁻¹ * (((c⁻¹ * (v.1 + v.2.snd) + 2 * ⟪A.symm v.2.fst, -(c⁻¹ • A.symm b)⟫_ℝ +
          c⁻¹⁻¹ * ‖-(c⁻¹ • A.symm b)‖ ^ 2 * (v.1 - v.2.snd) + c⁻¹⁻¹ * (v.1 - v.2.snd)) / 2) -
          ((c⁻¹ * (v.1 + v.2.snd) + 2 * ⟪A.symm v.2.fst, -(c⁻¹ • A.symm b)⟫_ℝ +
            c⁻¹⁻¹ * ‖-(c⁻¹ • A.symm b)‖ ^ 2 * (v.1 - v.2.snd) -
              c⁻¹⁻¹ * (v.1 - v.2.snd)) / 2))) / 2) = v.1
      rw [map_add, map_smul, map_neg, map_smul, A.apply_symm_apply, A.apply_symm_apply,
        inner_add_left, inner_smul_left, inner_neg_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hinner_y, hinv_b, inv_inv]
      field_simp [hc.ne']
      ring
    · apply (WithLp.ext_iff 2).mpr
      refine Prod.ext ?_ ?_
      · change A (A.symm v.2.fst + (c⁻¹⁻¹ * (v.1 - v.2.snd)) • -(c⁻¹ • A.symm b)) +
          (c⁻¹ * (((c⁻¹ * (v.1 + v.2.snd) + 2 * ⟪A.symm v.2.fst, -(c⁻¹ • A.symm b)⟫_ℝ +
            c⁻¹⁻¹ * ‖-(c⁻¹ • A.symm b)‖ ^ 2 * (v.1 - v.2.snd) + c⁻¹⁻¹ * (v.1 - v.2.snd)) / 2) -
            ((c⁻¹ * (v.1 + v.2.snd) + 2 * ⟪A.symm v.2.fst, -(c⁻¹ • A.symm b)⟫_ℝ +
              c⁻¹⁻¹ * ‖-(c⁻¹ • A.symm b)‖ ^ 2 * (v.1 - v.2.snd) -
                c⁻¹⁻¹ * (v.1 - v.2.snd)) / 2))) • b = v.2.fst
        rw [map_add, map_smul, map_neg, map_smul, A.apply_symm_apply, A.apply_symm_apply,
          inv_inv, smul_neg, smul_smul]
        have hcoeff : c⁻¹ * (((c⁻¹ * (v.1 + v.2.snd) + 2 * ⟪A.symm v.2.fst, -(c⁻¹ • A.symm b)⟫_ℝ +
            c * ‖-(c⁻¹ • A.symm b)‖ ^ 2 * (v.1 - v.2.snd) + c * (v.1 - v.2.snd)) / 2) -
            ((c⁻¹ * (v.1 + v.2.snd) + 2 * ⟪A.symm v.2.fst, -(c⁻¹ • A.symm b)⟫_ℝ +
              c * ‖-(c⁻¹ • A.symm b)‖ ^ 2 * (v.1 - v.2.snd) - c * (v.1 - v.2.snd)) / 2)) =
            c * (v.1 - v.2.snd) * c⁻¹ := by
          field_simp [hc.ne']
          ring
        rw [hcoeff, add_assoc, neg_add_cancel, add_zero]
      · change (((c * (((c⁻¹ * (v.1 + v.2.snd) + 2 * ⟪A.symm v.2.fst, -(c⁻¹ • A.symm b)⟫_ℝ +
          c⁻¹⁻¹ * ‖-(c⁻¹ • A.symm b)‖ ^ 2 * (v.1 - v.2.snd) + c⁻¹⁻¹ * (v.1 - v.2.snd)) / 2) +
          ((c⁻¹ * (v.1 + v.2.snd) + 2 * ⟪A.symm v.2.fst, -(c⁻¹ • A.symm b)⟫_ℝ +
            c⁻¹⁻¹ * ‖-(c⁻¹ • A.symm b)‖ ^ 2 * (v.1 - v.2.snd) - c⁻¹⁻¹ * (v.1 - v.2.snd)) / 2)) +
          2 * ⟪A (A.symm v.2.fst + (c⁻¹⁻¹ * (v.1 - v.2.snd)) • -(c⁻¹ • A.symm b)), b⟫_ℝ +
          c⁻¹ * ‖b‖ ^ 2 *
            (((c⁻¹ * (v.1 + v.2.snd) + 2 * ⟪A.symm v.2.fst, -(c⁻¹ • A.symm b)⟫_ℝ +
              c⁻¹⁻¹ * ‖-(c⁻¹ • A.symm b)‖ ^ 2 * (v.1 - v.2.snd) + c⁻¹⁻¹ * (v.1 - v.2.snd)) / 2) -
              ((c⁻¹ * (v.1 + v.2.snd) + 2 * ⟪A.symm v.2.fst, -(c⁻¹ • A.symm b)⟫_ℝ +
                c⁻¹⁻¹ * ‖-(c⁻¹ • A.symm b)‖ ^ 2 * (v.1 - v.2.snd) -
                  c⁻¹⁻¹ * (v.1 - v.2.snd)) / 2))) -
          c⁻¹ * (((c⁻¹ * (v.1 + v.2.snd) + 2 * ⟪A.symm v.2.fst, -(c⁻¹ • A.symm b)⟫_ℝ +
            c⁻¹⁻¹ * ‖-(c⁻¹ • A.symm b)‖ ^ 2 * (v.1 - v.2.snd) + c⁻¹⁻¹ * (v.1 - v.2.snd)) / 2) -
            ((c⁻¹ * (v.1 + v.2.snd) + 2 * ⟪A.symm v.2.fst, -(c⁻¹ • A.symm b)⟫_ℝ +
              c⁻¹⁻¹ * ‖-(c⁻¹ • A.symm b)‖ ^ 2 * (v.1 - v.2.snd) -
                c⁻¹⁻¹ * (v.1 - v.2.snd)) / 2))) / 2) = v.2.snd
        rw [map_add, map_smul, map_neg, map_smul, A.apply_symm_apply, A.apply_symm_apply,
          inner_add_left, inner_smul_left, inner_neg_left, inner_smul_left, RCLike.conj_to_real,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, hinner_y, hinv_b, inv_inv]
        field_simp [hc.ne']
        ring
  have hdiag : ∀ v, lorentzForm (L v) (L v) = lorentzForm v v := fun v ↦ by
    rw [lorentzForm_apply, lorentzForm_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    have hvf : v.2.ofLp.1 = v.2.fst := rfl
    have hvs : v.2.ofLp.2 = v.2.snd := rfl
    have hR : ∀ a b : ℝ, ⟪a, b⟫_ℝ = b * a := fun _ _ ↦ rfl
    simp only [L, lorentzSimilarityLinear, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, hvf, hvs, hR, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      LinearIsometryEquiv.norm_map, real_inner_comm b (A v.2.fst)]
    field_simp [hc.ne']
    ring
  refine
    { toEquiv :=
        { toLinearEquiv := LinearEquiv.ofLinearMap L.toLinearMap Linv.toLinearMap
            (LinearMap.ext hright) (LinearMap.ext hleft)
          continuous_toFun := L.continuous
          continuous_invFun := Linv.continuous }
      lorentzForm_map' := lorentzForm_map_of_diag hdiag
      future_pos' := ?_ }
  change 0 < (c * (1 + 0) + 2 * ⟪A 0, b⟫_ℝ + c⁻¹ * ‖b‖ ^ 2 * (1 - 0) + c⁻¹ * (1 - 0)) / 2
  simp only [add_zero, map_zero, inner_zero_left, mul_zero, sub_zero, mul_one]
  positivity

theorem lorentzSimilarity_apply (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E) (b : E)
    (v : ℝ × WithLp 2 (E × ℝ)) :
    lorentzSimilarity c hc A b v = lorentzSimilarityLinear c A b v := rfl

theorem cayleyToHyperboloid_similarity (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E) (b : E)
    (p : UpperHalfSpace E) :
    cayleyToHyperboloid (UpperHalfSpace.similarity c hc A b p) =
      lorentzSimilarity c hc A b • cayleyToHyperboloid p := by
  apply Subtype.ext
  have ht : UpperHalfSpace.height p ≠ 0 := (UpperHalfSpace.height_pos p).ne'
  have hsnd : (p : WithLp 2 (E × ℝ)).snd = UpperHalfSpace.height p := UpperHalfSpace.snd_coe p
  have hnorm : ‖c • A (p : WithLp 2 (E × ℝ)).fst + b‖ ^ 2 =
      c ^ 2 * ‖(p : WithLp 2 (E × ℝ)).fst‖ ^ 2 + 2 * c * ⟪A (p : WithLp 2 (E × ℝ)).fst, b⟫_ℝ +
        ‖b‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hc, LinearIsometryEquiv.norm_map,
      inner_smul_left, RCLike.conj_to_real]
    ring
  rw [coe_cayleyToHyperboloid, OrthochronousLorentz.coe_smul_hyperboloid, coe_cayleyToHyperboloid,
    lorentzSimilarity_apply]
  simp only [UpperHalfSpace.coe_similarity_apply, cayleyAmbient, lorentzSimilarityLinear,
    LinearMap.coe_mk, AddHom.coe_mk, WithLp.toLp_fst, WithLp.toLp_snd, hsnd, hnorm, map_smul,
    inner_smul_left, RCLike.conj_to_real]
  refine Prod.ext ?_ ?_
  · field_simp [hc.ne', ht]
    ring
  · apply (WithLp.ext_iff 2).mpr
    refine Prod.ext ?_ ?_
    · simp only [smul_add, smul_smul, mul_inv]
      refine congrArg₂ (· + ·) ?_ ?_
      · congr 1
        field_simp [hc.ne', ht]
      · congr 1
        field_simp [hc.ne', ht]
        ring
    · field_simp [hc.ne', ht]
      ring

/-- Lorentz realization of unit-sphere inversion: `(s, (y, z)) ↦ (s, (y, -z))`. -/
def lorentzUnitInversion : OrthochronousLorentz (WithLp 2 (E × ℝ)) where
  toEquiv :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr <|
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).trans <|
        ((ContinuousLinearEquiv.refl ℝ E).prodCongr (ContinuousLinearEquiv.neg ℝ)).trans
          (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
  lorentzForm_map' u v := by
    rw [lorentzForm_apply, lorentzForm_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp
  future_pos' := zero_lt_one

@[simp]
theorem lorentzUnitInversion_apply (v : ℝ × WithLp 2 (E × ℝ)) :
    lorentzUnitInversion v = (v.1, WithLp.toLp 2 (v.2.fst, -v.2.snd)) := rfl

theorem cayleyToHyperboloid_unitInversion (p : UpperHalfSpace E) :
    cayleyToHyperboloid (UpperHalfSpace.inversion (0 : E) 1 one_ne_zero p) =
      (lorentzUnitInversion (E := E)) • cayleyToHyperboloid p := by
  apply Subtype.ext
  have ht : 0 < UpperHalfSpace.height p := UpperHalfSpace.height_pos p
  have hsnd : (p : WithLp 2 (E × ℝ)).snd = UpperHalfSpace.height p := UpperHalfSpace.snd_coe p
  have hdist_sq : ‖(p : WithLp 2 (E × ℝ))‖ ^ 2 =
      ‖(p : WithLp 2 (E × ℝ)).fst‖ ^ 2 + UpperHalfSpace.height p ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    simp [hsnd]
  have hr2 : 0 < ‖(p : WithLp 2 (E × ℝ)).fst‖ ^ 2 + UpperHalfSpace.height p ^ 2 := by positivity
  have hinv_coe : (UpperHalfSpace.inversion (0 : E) 1 one_ne_zero p : WithLp 2 (E × ℝ)) =
      WithLp.toLp 2 ((‖(p : WithLp 2 (E × ℝ)).fst‖ ^ 2 + UpperHalfSpace.height p ^ 2)⁻¹ •
        (p : WithLp 2 (E × ℝ)).fst,
        (‖(p : WithLp 2 (E × ℝ)).fst‖ ^ 2 + UpperHalfSpace.height p ^ 2)⁻¹ *
          UpperHalfSpace.height p) := by
    rw [UpperHalfSpace.coe_inversion_apply]
    have hzero : WithLp.toLp 2 ((0 : E), (0 : ℝ)) = 0 := rfl
    simp only [EuclideanGeometry.inversion, vsub_eq_sub, vadd_eq_add, hzero, sub_zero, add_zero,
      one_div, dist_zero_right, inv_pow, hdist_sq]
    apply (WithLp.ext_iff 2).mpr
    exact Prod.ext rfl (by simp [hsnd])
  have hnorm_inv : ‖(‖(p : WithLp 2 (E × ℝ)).fst‖ ^ 2 + UpperHalfSpace.height p ^ 2)⁻¹ •
      (p : WithLp 2 (E × ℝ)).fst‖ ^ 2 =
      ‖(p : WithLp 2 (E × ℝ)).fst‖ ^ 2 /
        (‖(p : WithLp 2 (E × ℝ)).fst‖ ^ 2 + UpperHalfSpace.height p ^ 2) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr2), mul_pow, inv_pow,
      div_eq_inv_mul]
  rw [coe_cayleyToHyperboloid, OrthochronousLorentz.coe_smul_hyperboloid, coe_cayleyToHyperboloid,
    lorentzUnitInversion_apply]
  simp only [hinv_coe, cayleyAmbient, WithLp.toLp_fst, WithLp.toLp_snd, hsnd, hnorm_inv]
  refine Prod.ext ?_ ?_
  · field_simp [hr2.ne', ht.ne']
    ring
  · apply (WithLp.ext_iff 2).mpr
    refine Prod.ext ?_ ?_
    · simp only [smul_smul]
      congr 1
      field_simp [hr2.ne', ht.ne']
    · field_simp [hr2.ne', ht.ne']
      ring

/-- Smoothness of the Lorentz action conjugated to `UpperHalfSpace E` via the Cayley transform. -/
theorem contMDiff_lorentzToUpperHalfSpace (g : OrthochronousLorentz (WithLp 2 (E × ℝ))) :
    ContMDiff 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) ∞
      (fun p : UpperHalfSpace E ↦ hyperboloidToUpperHalfSpace (g • cayleyToHyperboloid p)) := by
  rw [← UpperHalfSpace.contMDiff_coe_comp_iff]
  intro p
  have hp : 0 < (p : WithLp 2 (E × ℝ)).snd :=
    UpperHalfSpace.snd_coe p ▸ UpperHalfSpace.height_pos p
  have hcomp : UpperHalfSpace.coe ∘
        (fun q : UpperHalfSpace E ↦ hyperboloidToUpperHalfSpace (g • cayleyToHyperboloid q)) =
      (cayleyInvAmbient ∘ (fun x ↦ g.toCLM x) ∘ cayleyAmbient) ∘ UpperHalfSpace.coe :=
    funext fun q ↦ coe_hyperboloidToUpperHalfSpace _
  rw [hcomp]
  have h1 : ContDiffAt ℝ ∞ (cayleyInvAmbient ∘ (fun x ↦ g.toCLM x) ∘ cayleyAmbient)
      (p : WithLp 2 (E × ℝ)) := by
    have hmid : ContDiffAt ℝ ∞ ((fun x ↦ g.toCLM x) ∘ cayleyAmbient) (p : WithLp 2 (E × ℝ)) :=
      (g.toCLM.contDiff.contDiffAt (x := cayleyAmbient (p : WithLp 2 (E × ℝ)))).comp
        (p : WithLp 2 (E × ℝ)) (contDiffAt_cayleyAmbient hp)
    exact (contDiffAt_cayleyInvAmbient
      (v := g.toCLM (cayleyAmbient (p : WithLp 2 (E × ℝ))))
      (hyperboloid_sub_last_pos (g • cayleyToHyperboloid p)).ne').comp
      (p : WithLp 2 (E × ℝ)) hmid
  exact h1.contMDiffAt.comp p ((UpperHalfSpace.contMDiff_coe (E := E)).of_le le_top p)

/-- Transporting an orthochronous Lorentz transformation `g ∈ O⁺(WithLp 2 (E × ℝ))` along the
Cayley transform produces a smooth Riemannian isometry of `UpperHalfSpace E`. -/
def lorentzToUpperHalfSpaceIsom (g : OrthochronousLorentz (WithLp 2 (E × ℝ))) :
    Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E) where
  toFun p := hyperboloidToUpperHalfSpace (g • cayleyToHyperboloid p)
  invFun p := hyperboloidToUpperHalfSpace (g⁻¹ • cayleyToHyperboloid p)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := contMDiff_lorentzToUpperHalfSpace g
  contMDiff_invFun := contMDiff_lorentzToUpperHalfSpace g⁻¹
  inner_mfderiv' p v w := by
    let f : UpperHalfSpace E → UpperHalfSpace E :=
      fun q ↦ hyperboloidToUpperHalfSpace (g • cayleyToHyperboloid q)
    change inner ℝ
        (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) f p v)
        (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) f p w) =
      inner ℝ v w
    rw [UpperHalfSpace.inner_def, UpperHalfSpace.inner_def]
    set u := tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) p v
    set u' := tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) p w
    set fp : WithLp 2 (E × ℝ) := (f p : WithLp 2 (E × ℝ))
    have hp : 0 < (p : WithLp 2 (E × ℝ)).snd :=
      UpperHalfSpace.snd_coe p ▸ UpperHalfSpace.height_pos p
    have hfp : 0 < fp.snd :=
      UpperHalfSpace.snd_coe (f p) ▸ UpperHalfSpace.height_pos (f p)
    let F : WithLp 2 (E × ℝ) → WithLp 2 (E × ℝ) :=
      cayleyInvAmbient ∘ (fun x ↦ g.toCLM x) ∘ cayleyAmbient
    have hF_diff : DifferentiableAt ℝ F (p : WithLp 2 (E × ℝ)) := by
      have hmid : ContDiffAt ℝ ∞ ((fun x ↦ g.toCLM x) ∘ cayleyAmbient) (p : WithLp 2 (E × ℝ)) :=
        (g.toCLM.contDiff.contDiffAt (x := cayleyAmbient (p : WithLp 2 (E × ℝ)))).comp
          (p : WithLp 2 (E × ℝ)) (contDiffAt_cayleyAmbient hp)
      have h1 : ContDiffAt ℝ ∞ F (p : WithLp 2 (E × ℝ)) :=
        (contDiffAt_cayleyInvAmbient
          (v := g.toCLM (cayleyAmbient (p : WithLp 2 (E × ℝ))))
          (hyperboloid_sub_last_pos (g • cayleyToHyperboloid p)).ne').comp
          (p : WithLp 2 (E × ℝ)) hmid
      exact h1.differentiableAt (by simp)
    have hF_comp : UpperHalfSpace.coe ∘ f = F ∘ UpperHalfSpace.coe :=
      funext fun q ↦ coe_hyperboloidToUpperHalfSpace _
    have hcast_f : ∀ z : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) p,
        tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (f p)
          (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) f p z) =
          fderiv ℝ F (p : WithLp 2 (E × ℝ))
            (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) p z) := fun z ↦
      UpperHalfSpace.tangentSpaceCastModel_mfderiv_apply hF_diff.hasFDerivAt hF_comp z
    rw [hcast_f v, hcast_f w]
    have hcomp_eq : cayleyAmbient ∘ F =ᶠ[𝓝 (p : WithLp 2 (E × ℝ))]
        (fun x ↦ g.toCLM x) ∘ cayleyAmbient := by
      filter_upwards [(isOpen_lt continuous_const (WithLp.sndL 2 ℝ E ℝ).continuous).mem_nhds hp]
        with q hq
      let qU : UpperHalfSpace E := UpperHalfSpace.mk q hq
      have hq_coe : (qU : WithLp 2 (E × ℝ)) = q := UpperHalfSpace.coe_mk q hq
      have hq1 : F q = (f qU : WithLp 2 (E × ℝ)) := by
        have := congrFun hF_comp qU
        simpa only [Function.comp_apply, hq_coe] using this.symm
      have hq2 : cayleyAmbient (f qU : WithLp 2 (E × ℝ)) =
          (cayleyToHyperboloid (f qU) : ℝ × WithLp 2 (E × ℝ)) := rfl
      rw [Function.comp_apply, hq1, hq2]
      simp only [f, cayley_hyperboloidToUpperHalfSpace, OrthochronousLorentz.coe_smul_hyperboloid,
        coe_cayleyToHyperboloid, hq_coe, Function.comp_apply]
      rfl
    have hFp : F (p : WithLp 2 (E × ℝ)) = fp := (congrFun hF_comp p).symm
    have hca_fp : HasFDerivAt cayleyAmbient (cayleyDeriv fp) (F (p : WithLp 2 (E × ℝ))) := by
      rw [hFp]
      exact hasFDerivAt_cayleyAmbient hfp
    have hderiv_lhs : HasFDerivAt (cayleyAmbient ∘ F)
        ((cayleyDeriv fp).comp (fderiv ℝ F (p : WithLp 2 (E × ℝ)))) (p : WithLp 2 (E × ℝ)) :=
      hca_fp.comp (p : WithLp 2 (E × ℝ)) hF_diff.hasFDerivAt
    have hderiv_rhs : HasFDerivAt ((fun x ↦ g.toCLM x) ∘ cayleyAmbient)
        (g.toCLM.comp (cayleyDeriv (p : WithLp 2 (E × ℝ)))) (p : WithLp 2 (E × ℝ)) :=
      g.toCLM.hasFDerivAt.comp (p : WithLp 2 (E × ℝ)) (hasFDerivAt_cayleyAmbient hp)
    have hchain : (cayleyDeriv fp).comp (fderiv ℝ F (p : WithLp 2 (E × ℝ))) =
        g.toCLM.comp (cayleyDeriv (p : WithLp 2 (E × ℝ))) :=
      (hderiv_lhs.congr_of_eventuallyEq hcomp_eq.symm).unique hderiv_rhs
    have h1 := lorentzForm_cayleyDeriv hfp
      (fderiv ℝ F (p : WithLp 2 (E × ℝ)) u) (fderiv ℝ F (p : WithLp 2 (E × ℝ)) u')
    have h2 : cayleyDeriv fp (fderiv ℝ F (p : WithLp 2 (E × ℝ)) u) =
        g (cayleyDeriv (p : WithLp 2 (E × ℝ)) u) :=
      congrArg (fun L : WithLp 2 (E × ℝ) →L[ℝ] ℝ × WithLp 2 (E × ℝ) ↦ L u) hchain
    have h3 : cayleyDeriv fp (fderiv ℝ F (p : WithLp 2 (E × ℝ)) u') =
        g (cayleyDeriv (p : WithLp 2 (E × ℝ)) u') :=
      congrArg (fun L : WithLp 2 (E × ℝ) →L[ℝ] ℝ × WithLp 2 (E × ℝ) ↦ L u') hchain
    rw [h2, h3, g.lorentzForm_map, lorentzForm_cayleyDeriv hp] at h1
    have hhs1 : UpperHalfSpace.height (f p) = fp.snd := (UpperHalfSpace.snd_coe (f p)).symm
    have hhs2 : UpperHalfSpace.height p = (p : WithLp 2 (E × ℝ)).snd :=
      (UpperHalfSpace.snd_coe p).symm
    rw [hhs1, hhs2]
    simpa [div_eq_inv_mul] using h1.symm

@[simp]
theorem lorentzToUpperHalfSpaceIsom_apply (g : OrthochronousLorentz (WithLp 2 (E × ℝ)))
    (p : UpperHalfSpace E) :
    lorentzToUpperHalfSpaceIsom g p = hyperboloidToUpperHalfSpace (g • cayleyToHyperboloid p) :=
  rfl

theorem cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom
    (g : OrthochronousLorentz (WithLp 2 (E × ℝ))) (p : UpperHalfSpace E) :
    cayleyToHyperboloid (lorentzToUpperHalfSpaceIsom g p) = g • cayleyToHyperboloid p :=
  cayley_hyperboloidToUpperHalfSpace _

/-- Group homomorphism `O⁺(WithLp 2 (E × ℝ)) →* Isom (UpperHalfSpace E)`. -/
def lorentzToUpperHalfSpaceIsomHom :
    OrthochronousLorentz (WithLp 2 (E × ℝ)) →*
      Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E) where
  toFun := lorentzToUpperHalfSpaceIsom
  map_one' := by
    ext p
    simp [lorentzToUpperHalfSpaceIsom_apply]
  map_mul' g₁ g₂ := by
    ext p
    simp [lorentzToUpperHalfSpaceIsom_apply, mul_smul]

theorem lorentzToUpperHalfSpaceIsomHom_injective :
    Function.Injective (lorentzToUpperHalfSpaceIsomHom (E := E)) := by
  intro g₁ g₂ h
  apply OrthochronousLorentz.ext_on_hyperboloid
  intro q
  have hp := congrArg (fun Φ : Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E) ↦
    (cayleyToHyperboloid (Φ (hyperboloidToUpperHalfSpace q)) : ℝ × WithLp 2 (E × ℝ))) h
  simpa [lorentzToUpperHalfSpaceIsomHom] using hp

theorem lorentzToUpperHalfSpaceIsomHom_similarity (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E) (b : E) :
    lorentzToUpperHalfSpaceIsomHom (lorentzSimilarity c hc A b) =
      UpperHalfSpace.similarity c hc A b := by
  ext p
  simp only [lorentzToUpperHalfSpaceIsomHom, MonoidHom.coe_mk, OneHom.coe_mk,
    lorentzToUpperHalfSpaceIsom_apply, ← cayleyToHyperboloid_similarity,
    hyperboloidToUpperHalfSpace_cayley]

theorem lorentzToUpperHalfSpaceIsomHom_unitInversion :
    lorentzToUpperHalfSpaceIsomHom (lorentzUnitInversion (E := E)) =
      UpperHalfSpace.inversion (0 : E) 1 one_ne_zero := by
  ext p
  simp only [lorentzToUpperHalfSpaceIsomHom, MonoidHom.coe_mk, OneHom.coe_mk,
    lorentzToUpperHalfSpaceIsom_apply, ← cayleyToHyperboloid_unitInversion,
    hyperboloidToUpperHalfSpace_cayley]

theorem lorentzToUpperHalfSpaceIsomHom_surjective [FiniteDimensional ℝ E] :
    Function.Surjective (lorentzToUpperHalfSpaceIsomHom (E := E)) := by
  intro Φ
  rcases UpperHalfSpace.exists_eq_similarity_or_exists_eq_inversion_mul_similarity Φ with
    ⟨c, hc, A, b, rfl⟩ | ⟨a, R, hR, c, hc, A, b, rfl⟩
  · exact ⟨lorentzSimilarity c hc A b, lorentzToUpperHalfSpaceIsomHom_similarity c hc A b⟩
  · rw [UpperHalfSpace.inversion_eq_similarity_mul_inversion_mul_similarity a R hR]
    refine ⟨lorentzSimilarity (R ^ 2) (sq_pos_of_ne_zero hR) (.refl ℝ E) a *
      lorentzUnitInversion * lorentzSimilarity 1 one_pos (.refl ℝ E) (-a) *
      lorentzSimilarity c hc A b, ?_⟩
    simp only [map_mul, lorentzToUpperHalfSpaceIsomHom_similarity,
      lorentzToUpperHalfSpaceIsomHom_unitInversion]

/-- Group isomorphism `Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E) ≃* O⁺(WithLp 2 (E × ℝ))`. -/
def upperHalfSpaceIsomMulEquivLorentz [FiniteDimensional ℝ E] :
    Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E) ≃*
      OrthochronousLorentz (WithLp 2 (E × ℝ)) :=
  (MulEquiv.ofBijective lorentzToUpperHalfSpaceIsomHom
    ⟨lorentzToUpperHalfSpaceIsomHom_injective, lorentzToUpperHalfSpaceIsomHom_surjective⟩).symm

@[simp]
theorem cayleyToHyperboloid_isom [FiniteDimensional ℝ E]
    (Φ : Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)) (p : UpperHalfSpace E) :
    cayleyToHyperboloid (Φ p) =
      upperHalfSpaceIsomMulEquivLorentz Φ • cayleyToHyperboloid p := by
  have h : lorentzToUpperHalfSpaceIsomHom (upperHalfSpaceIsomMulEquivLorentz Φ) = Φ :=
    (MulEquiv.ofBijective lorentzToUpperHalfSpaceIsomHom
      ⟨lorentzToUpperHalfSpaceIsomHom_injective,
        lorentzToUpperHalfSpaceIsomHom_surjective⟩).apply_symm_apply Φ
  conv_lhs => rw [← h]
  exact cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom _ p

/-! ### 3. Stereographic Boundary Identification and Busemann Formula -/

/-- Stereographic embedding `E → Metric.sphere (0 : WithLp 2 (E × ℝ)) 1` sending `z` to
`(2 z / (1 + ‖z‖²), (‖z‖² - 1) / (1 + ‖z‖²))`. -/
def stereoToSphere (z : E) : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 :=
  ⟨WithLp.toLp 2 ((2 / (1 + ‖z‖ ^ 2)) • z, (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2)), by
    rw [mem_sphere_zero_iff_norm]
    have hden : 0 < 1 + ‖z‖ ^ 2 := by positivity
    have hsq : ‖WithLp.toLp 2 ((2 / (1 + ‖z‖ ^ 2)) • z, (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2))‖ ^ 2 =
        1 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
      simp only [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos two_pos hden), sq_abs]
      field_simp [hden.ne']
      ring
    nlinarith [norm_nonneg
      (WithLp.toLp 2 ((2 / (1 + ‖z‖ ^ 2)) • z, (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2)))]⟩

/-- The north pole `(0, 1) ∈ S^{n-1}`, corresponding to `∞` in the upper half-space model. -/
def sphereInfinity : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 :=
  ⟨WithLp.toLp 2 (0, 1), by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ((0 : E), (1 : ℝ)))‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
      simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : E), (1 : ℝ)))]⟩

/-- The south pole `(0, -1) ∈ S^{n-1}`, corresponding to `0` in the upper half-space model. -/
def sphereZero : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 :=
  ⟨WithLp.toLp 2 (0, -1), by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ((0 : E), (-1 : ℝ)))‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
      simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : E), (-1 : ℝ)))]⟩

/-- **Upper half-space Busemann identity**:
`-lorentzForm (cayleyToHyperboloid (x, t)) (1, stereoToSphere z)`
equals `(‖x - z‖² + t²) / (t (1 + ‖z‖²))`. -/
theorem neg_lorentzForm_cayley_stereo (p : UpperHalfSpace E) (z : E) :
    -lorentzForm (cayleyToHyperboloid p : ℝ × WithLp 2 (E × ℝ))
        (1, (stereoToSphere z : WithLp 2 (E × ℝ))) =
      (‖(p : WithLp 2 (E × ℝ)).fst - z‖ ^ 2 + UpperHalfSpace.height p ^ 2) /
        (UpperHalfSpace.height p * (1 + ‖z‖ ^ 2)) := by
  have ht : UpperHalfSpace.height p ≠ 0 := (UpperHalfSpace.height_pos p).ne'
  have hden : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  have hsnd : (p : WithLp 2 (E × ℝ)).snd = UpperHalfSpace.height p := UpperHalfSpace.snd_coe p
  have hR : ∀ a b : ℝ, ⟪a, b⟫_ℝ = b * a := fun _ _ ↦ rfl
  simp only [coe_cayleyToHyperboloid, cayleyAmbient, stereoToSphere, lorentzForm_apply,
    WithLp.prod_inner_apply, hsnd, mul_one, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hR, norm_sub_sq_real]
  field_simp [ht, hden]
  ring

/-! ### 4. Hyperbolic Distance Identity `riemannianEDist = hyperboloidDist` -/

/-- For a curve `γ : ℝ → UpperHalfSpace E` differentiable at `t`, the model-space representation of
its manifold velocity `mfderiv γ t 1` is `deriv (UpperHalfSpace.coe ∘ γ) t`. -/
theorem tangentSpaceCastModel_mfderiv_curve {γ : ℝ → UpperHalfSpace E} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, WithLp 2 (E × ℝ)) γ t) :
    tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (γ t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, WithLp 2 (E × ℝ)) γ t 1) =
      deriv (UpperHalfSpace.coe ∘ γ) t := by
  have h1 := TauCeti.Manifold.hasDerivAt_extChartAt_comp_curve
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ)
  have h2 : extChartAt 𝓘(ℝ, WithLp 2 (E × ℝ)) (γ t) ∘ γ = UpperHalfSpace.coe ∘ γ :=
    funext fun s ↦ by
      simp [UpperHalfSpace.chartAt_apply]
  rw [h2, TauCeti.Manifold.curveVelocity_apply] at h1
  exact h1.deriv.symm

/-- Along any vertical ray `(0, e^u)` for `u ∈ [0, d]`, the Riemannian distance on
`UpperHalfSpace E` from `(0, 1)` to `(0, e^d)` equals `ENNReal.ofReal d`. -/
theorem riemannianEDist_basePoint_vertical {d : ℝ} (hd : 0 ≤ d) :
    riemannianEDist 𝓘(ℝ, WithLp 2 (E × ℝ)) (upperHalfSpaceBasePoint (E := E))
        (UpperHalfSpace.mk (WithLp.toLp 2 ((0 : E), Real.exp d)) (by simpa using Real.exp_pos d)) =
      ENNReal.ofReal d := by
  let p₀ : UpperHalfSpace E := upperHalfSpaceBasePoint
  let p₁ : UpperHalfSpace E :=
    UpperHalfSpace.mk (WithLp.toLp 2 ((0 : E), Real.exp d)) (by simpa using Real.exp_pos d)
  apply le_antisymm
  · let γ : ℝ → UpperHalfSpace E := fun t ↦
      UpperHalfSpace.mk (WithLp.toLp 2 ((0 : E), Real.exp t)) (by simpa using Real.exp_pos t)
    have hγ_coe : UpperHalfSpace.coe ∘ γ = fun t : ℝ ↦ WithLp.toLp 2 ((0 : E), Real.exp t) :=
      funext fun t ↦ UpperHalfSpace.coe_mk _ _
    have hall : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, WithLp 2 (E × ℝ)) ∞ γ := by
      rw [← UpperHalfSpace.contMDiff_coe_comp_iff, hγ_coe]
      exact ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
        (contDiff_const.prodMk Real.contDiff_exp)).contMDiff
    have hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, WithLp 2 (E × ℝ)) 1 γ (Icc 0 d) :=
      (hall.of_le (by simp)).contMDiffOn
    have hγ0 : γ 0 = p₀ := UpperHalfSpace.ext (by simp [γ, p₀])
    have hγd : γ d = p₁ := rfl
    have hspeed : ∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, WithLp 2 (E × ℝ)) γ t 1‖ₑ = 1 := fun t ↦ by
      have hderiv :
          HasDerivAt (UpperHalfSpace.coe ∘ γ) (WithLp.toLp 2 ((0 : E), Real.exp t)) t := by
        rw [hγ_coe]
        exact ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_const t (0 : E)).prodMk (Real.hasDerivAt_exp t)))
      have hcast : tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (γ t)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, WithLp 2 (E × ℝ)) γ t 1) =
          WithLp.toLp 2 ((0 : E), Real.exp t) := by
        rw [tangentSpaceCastModel_mfderiv_curve ((hall t).mdifferentiableAt (by simp)),
          hderiv.deriv]
      rw [UpperHalfSpace.eNorm_def, hcast]
      have hnorm : ‖WithLp.toLp 2 ((0 : E), Real.exp t)‖ = Real.exp t := by
        have hsq : ‖WithLp.toLp 2 ((0 : E), Real.exp t)‖ ^ 2 = (Real.exp t) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
          simp
        nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : E), Real.exp t)), Real.exp_pos t]
      rw [← ofReal_norm, hnorm, UpperHalfSpace.height_mk, WithLp.toLp_snd]
      exact ENNReal.div_self (ENNReal.ofReal_pos.mpr (Real.exp_pos t)).ne' ENNReal.ofReal_ne_top
    calc riemannianEDist 𝓘(ℝ, WithLp 2 (E × ℝ)) p₀ p₁
        ≤ pathELength 𝓘(ℝ, WithLp 2 (E × ℝ)) γ 0 d :=
          Manifold.riemannianEDist_le_pathELength hγ_smooth hγ0 hγd hd
      _ = ∫⁻ _ in Icc 0 d, (1 : ℝ≥0∞) := by
          rw [pathELength_eq_lintegral_mfderiv_Icc]
          exact MeasureTheory.setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ hspeed t
      _ = ENNReal.ofReal d := by
          simp [Real.volume_Icc]
  · refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦ ?_
    have hcoe_c1 : ContDiffOn ℝ 1 (UpperHalfSpace.coe ∘ γ) (Icc 0 1) := by
      have hm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, WithLp 2 (E × ℝ)) 1 (UpperHalfSpace.coe ∘ γ) (Icc 0 1) :=
        (UpperHalfSpace.contMDiff_coe.of_le le_top).comp_contMDiffOn hγ
      exact contMDiffOn_iff_contDiffOn.mp hm
    have hht_eq : (fun t ↦ UpperHalfSpace.height (γ t)) =
        (WithLp.sndL 2 ℝ E ℝ) ∘ (UpperHalfSpace.coe ∘ γ) :=
      funext fun t ↦ (UpperHalfSpace.snd_coe (γ t)).symm
    have hht_c1 : ContDiffOn ℝ 1 (fun t ↦ UpperHalfSpace.height (γ t)) (Icc 0 1) := by
      rw [hht_eq]
      exact ((WithLp.sndL 2 ℝ E ℝ).contDiff.of_le le_top).comp_contDiffOn hcoe_c1
    let h : ℝ → ℝ := fun t ↦ Real.log (UpperHalfSpace.height (γ t))
    have hh_c1 : ContDiffOn ℝ 1 h (Icc 0 1) :=
      hht_c1.log fun t _ ↦ (UpperHalfSpace.height_pos (γ t)).ne'
    have hh_cont : ContinuousOn h (Icc 0 1) := hh_c1.continuousOn
    have hderiv_open : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt h (deriv h t) t ∧
          deriv h t ≤ ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, WithLp 2 (E × ℝ)) γ t 1‖ := fun t ht ↦ by
      have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, WithLp 2 (E × ℝ)) γ t :=
        (hγ.contMDiffAt hnhds).mdifferentiableAt one_ne_zero
      have hcoe_diff : DifferentiableAt ℝ (UpperHalfSpace.coe ∘ γ) t :=
        (hcoe_c1.contDiffAt hnhds).differentiableAt one_ne_zero
      have hht_deriv : HasDerivAt (fun s ↦ UpperHalfSpace.height (γ s))
          (deriv (UpperHalfSpace.coe ∘ γ) t).snd t := by
        rw [hht_eq]
        exact (WithLp.sndL 2 ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t hcoe_diff.hasDerivAt
      have hh_deriv : HasDerivAt h
          ((deriv (UpperHalfSpace.coe ∘ γ) t).snd / UpperHalfSpace.height (γ t)) t :=
        hht_deriv.log (UpperHalfSpace.height_pos (γ t)).ne'
      refine ⟨hh_deriv.deriv.symm ▸ hh_deriv, ?_⟩
      rw [hh_deriv.deriv, UpperHalfSpace.norm_def, tangentSpaceCastModel_mfderiv_curve hγ_diff]
      refine div_le_div_of_nonneg_right ?_ (UpperHalfSpace.height_pos (γ t)).le
      have hsq : (deriv (UpperHalfSpace.coe ∘ γ) t).snd ^ 2 ≤
          ‖deriv (UpperHalfSpace.coe ∘ γ) t‖ ^ 2 := by
        have hn : ‖deriv (UpperHalfSpace.coe ∘ γ) t‖ ^ 2 =
            ‖(deriv (UpperHalfSpace.coe ∘ γ) t).fst‖ ^ 2 +
              (deriv (UpperHalfSpace.coe ∘ γ) t).snd ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
          simp
        linarith [sq_nonneg ‖(deriv (UpperHalfSpace.coe ∘ γ) t).fst‖]
      nlinarith [norm_nonneg (deriv (UpperHalfSpace.coe ∘ γ) t)]
    have hcont_dw : ContinuousOn (derivWithin h (Icc 0 1)) (Icc 0 1) :=
      hh_c1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hint : IntervalIntegrable (deriv h) MeasureTheory.volume 0 1 := by
      have hint_dw : IntervalIntegrable (derivWithin h (Icc 0 1)) MeasureTheory.volume 0 1 :=
        hcont_dw.intervalIntegrable_of_Icc zero_le_one
      refine hint_dw.congr_ae ?_
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc,
        Set.uIoc_of_le zero_le_one]
      have hne1 : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ 1 := by
        rw [MeasureTheory.ae_iff]
        simp
      filter_upwards [hne1] with t ht hmem
      have htoo : t ∈ Ioo (0 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
      exact derivWithin_of_mem_nhds (Icc_mem_nhds htoo.1 htoo.2)
    have hftc : ∫ t in (0 : ℝ)..1, deriv h t = d := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hh_cont
        (fun t ht ↦ (hderiv_open t ht).1) hint]
      simp [h, hγ0, hγ1, UpperHalfSpace.height_mk]
    have hle_lint : ENNReal.ofReal (∫ t in (0 : ℝ)..1, deriv h t) ≤
        ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (deriv h t) := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
      have hint_oo : MeasureTheory.IntegrableOn (deriv h) (Ioo 0 1) MeasureTheory.volume := by
        have := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint
        exact this.mono_set Ioo_subset_Ioc_self
      have hpos : ∫ t in Ioo (0 : ℝ) 1, deriv h t ≤
          ∫ t in Ioo (0 : ℝ) 1, max (deriv h t) 0 :=
        MeasureTheory.integral_mono hint_oo (hint_oo.sup (MeasureTheory.integrableOn_const
          (by simp))) fun t ↦ le_max_left _ _
      calc ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1, deriv h t)
          ≤ ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1, max (deriv h t) 0) :=
            ENNReal.ofReal_le_ofReal hpos
        _ = ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (max (deriv h t) 0) :=
            MeasureTheory.ofReal_integral_eq_lintegral_ofReal
              (hint_oo.sup (MeasureTheory.integrableOn_const (by simp)))
              (Filter.Eventually.of_forall fun t ↦ le_max_right _ _)
        _ = ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (deriv h t) := by
            refine MeasureTheory.lintegral_congr fun t ↦ ?_
            by_cases h0 : 0 ≤ deriv h t
            · rw [max_eq_left h0]
            · push Not at h0
              rw [max_eq_right h0.le, ENNReal.ofReal_of_nonpos h0.le, ENNReal.ofReal_zero]
    rw [← hftc, pathELength_eq_lintegral_mfderiv_Ioo]
    refine hle_lint.trans (MeasureTheory.setLIntegral_mono_ae' measurableSet_Ioo ?_)
    filter_upwards with t ht
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hderiv_open t ht).2

/-- **Hyperbolic distance equality**: the Riemannian extended distance on `UpperHalfSpace E`
coincides with `Hyperboloid.hyperboloidDist` under the Cayley transform. -/
theorem riemannianEDist_upperHalfSpace_eq_hyperboloidDist (p q : UpperHalfSpace E) :
    riemannianEDist 𝓘(ℝ, WithLp 2 (E × ℝ)) p q =
      ENNReal.ofReal (Hyperboloid.hyperboloidDist (cayleyToHyperboloid p)
        (cayleyToHyperboloid q)) := by
  let c := UpperHalfSpace.height p
  have hc : 0 < c := UpperHalfSpace.height_pos p
  let x := (p : WithLp 2 (E × ℝ)).fst
  let Φ₁ : Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E) :=
    UpperHalfSpace.similarity c⁻¹ (inv_pos.mpr hc) (.refl ℝ E) (-(c⁻¹ • x))
  have hΦ₁p : Φ₁ p = upperHalfSpaceBasePoint := by
    apply UpperHalfSpace.ext
    apply (WithLp.ext_iff 2).mpr
    simp only [Φ₁, UpperHalfSpace.coe_similarity_apply, LinearIsometryEquiv.coe_refl, id_eq,
      coe_upperHalfSpaceBasePoint, WithLp.ofLp_toLp]
    exact Prod.ext (add_neg_cancel _) (inv_mul_cancel₀ hc.ne')
  let q₁ := Φ₁ q
  let g₁ := lorentzSimilarity c⁻¹ (inv_pos.mpr hc) (.refl ℝ E) (-(c⁻¹ • x))
  have hg₁_p : cayleyToHyperboloid (Φ₁ p) = g₁ • cayleyToHyperboloid p :=
    cayleyToHyperboloid_similarity _ _ _ _ p
  have hg₁_q : cayleyToHyperboloid q₁ = g₁ • cayleyToHyperboloid q :=
    cayleyToHyperboloid_similarity _ _ _ _ q
  let v := (cayleyToHyperboloid q₁ : ℝ × WithLp 2 (E × ℝ)).2
  let s := (cayleyToHyperboloid q₁ : ℝ × WithLp 2 (E × ℝ)).1
  let e₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (0, 1)
  have he₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
      simp [e₀]
    nlinarith [norm_nonneg e₀]
  have hnorm_eq : ‖v‖ = ‖‖v‖ • e₀‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v), he₀, mul_one]
  obtain ⟨R, hRv⟩ := exists_linearIsometryEquiv_map_eq hnorm_eq
  let g₂ : OrthochronousLorentz (WithLp 2 (E × ℝ)) := lorentzOfLinearIsometryEquiv R
  let Φ₂ : Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E) := lorentzToUpperHalfSpaceIsom g₂
  have hΦ₂_base : Φ₂ upperHalfSpaceBasePoint = upperHalfSpaceBasePoint := by
    apply PaperLib.Dynamics.HomogeneousTeichmullerRigidity.cayleyHomeomorph.injective
    change cayleyToHyperboloid (Φ₂ upperHalfSpaceBasePoint) =
      cayleyToHyperboloid upperHalfSpaceBasePoint
    rw [cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom]
    apply Subtype.ext
    simp only [OrthochronousLorentz.coe_smul_hyperboloid, cayleyToHyperboloid_basePoint,
      g₂, lorentzOfLinearIsometryEquiv_apply, map_zero]
  set d := Hyperboloid.hyperboloidDist (cayleyToHyperboloid p) (cayleyToHyperboloid q)
  have hd_eq : d = Real.arcosh s := by
    have hdist : d = Hyperboloid.hyperboloidDist (cayleyToHyperboloid (Φ₁ p))
        (cayleyToHyperboloid q₁) := by
      rw [hg₁_p, hg₁_q, OrthochronousLorentz.hyperboloidDist_smul]
    rw [hdist, hΦ₁p, Hyperboloid.hyperboloidDist_def, cayleyToHyperboloid_basePoint]
    simp only [lorentzForm_apply, inner_zero_left, one_mul, zero_sub, neg_neg, s]
  have hs_ge : 1 ≤ s := by
    have hsq := Hyperboloid.time_sq (cayleyToHyperboloid q₁)
    nlinarith [sq_nonneg ‖v‖, Hyperboloid.time_pos (cayleyToHyperboloid q₁)]
  have hv_sq : ‖v‖ ^ 2 = s ^ 2 - 1 := by
    have hsq := Hyperboloid.time_sq (cayleyToHyperboloid q₁)
    linarith
  have hv_eq : ‖v‖ = Real.sqrt (s ^ 2 - 1) := by
    rw [← hv_sq, Real.sqrt_sq (norm_nonneg v)]
  have hexp_d : Real.exp d = s + ‖v‖ := by
    rw [hd_eq, Real.arcosh, Real.exp_log (by linarith [Real.sqrt_nonneg (s ^ 2 - 1)]), hv_eq]
  have hΦ₂_q₁ : Φ₂ q₁ =
      UpperHalfSpace.mk (WithLp.toLp 2 ((0 : E), Real.exp d)) (by simpa using Real.exp_pos d) := by
    apply UpperHalfSpace.ext
    rw [lorentzToUpperHalfSpaceIsom_apply, coe_hyperboloidToUpperHalfSpace,
      OrthochronousLorentz.coe_smul_hyperboloid, UpperHalfSpace.coe_mk]
    have hgv : g₂ (cayleyToHyperboloid q₁ : ℝ × WithLp 2 (E × ℝ)) = (s, ‖v‖ • e₀) := by
      change (s, R v) = (s, ‖v‖ • e₀)
      rw [hRv]
    rw [hgv, cayleyInvAmbient]
    apply (WithLp.ext_iff 2).mpr
    have hsub_ne : s - ‖v‖ ≠ 0 := by nlinarith [hv_sq, hs_ge, norm_nonneg v]
    have hinv_eq : (s - ‖v‖)⁻¹ = s + ‖v‖ := by
      rw [inv_eq_iff_eq_inv]
      field_simp [hsub_ne]
      nlinarith [hv_sq]
    simp only [e₀, WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_fst,
      WithLp.toLp_snd, smul_zero, smul_eq_mul, mul_one, hinv_eq, hexp_d]
  have hd_nonneg : 0 ≤ d := Hyperboloid.hyperboloidDist_nonneg _ _
  calc riemannianEDist 𝓘(ℝ, WithLp 2 (E × ℝ)) p q
      = riemannianEDist 𝓘(ℝ, WithLp 2 (E × ℝ)) (Φ₁ p) (Φ₁ q) :=
        (RiemannianIsometry.riemannianEDist_eq Φ₁ p q).symm
    _ = riemannianEDist 𝓘(ℝ, WithLp 2 (E × ℝ)) (Φ₂ (Φ₁ p)) (Φ₂ q₁) :=
        (RiemannianIsometry.riemannianEDist_eq Φ₂ (Φ₁ p) q₁).symm
    _ = riemannianEDist 𝓘(ℝ, WithLp 2 (E × ℝ)) upperHalfSpaceBasePoint
          (UpperHalfSpace.mk (WithLp.toLp 2 ((0 : E), Real.exp d))
            (by simpa using Real.exp_pos d)) := by
        rw [hΦ₁p, hΦ₂_base, hΦ₂_q₁]
    _ = ENNReal.ofReal d := riemannianEDist_basePoint_vertical hd_nonneg

end CayleyTransform

end TauCeti
end
