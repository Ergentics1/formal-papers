module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Semigroups.Group.Unitary

import PaperLib.Analysis.Semigroups.Duhamel
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Unitary Propagator API, HUM Observability Duality, and Closed-Loop Semigroups

This module establishes the foundational propagator, mild-evolution, HUM observability duality,
and bounded-feedback closed-loop semigroup API for rapid stabilization of unitary groups:

* `Semigroups.RapidStabilization.unitaryCLM`, `Semigroups.RapidStabilization.unitaryLIE`:
  complex-linear bounded and isometric propagator API for a unitary strongly continuous group.
* `Semigroups.mildEvolution`, `Semigroups.continuousOn_mildEvolution`,
  `Semigroups.norm_mildEvolution_le`, `Semigroups.mildEvolution_eq_iff_forall_inner`:
  finite-horizon $L^2([0, T]; E)$ Duhamel mild evolution and its adjoint moment duality
  characterization.
* `Semigroups.observability_of_bounded_steering`: HUM observability inequality deduced from
  bounded exact steering at horizon `T > 0`.
* `Semigroups.closedLoopSemigroup`, `Semigroups.closedLoopSemigroup_generator`,
  `Semigroups.closedLoopSemigroup_realOperator_eq_duhamel`,
  `Semigroups.eq_closedLoopSemigroup_of_continuousOn_duhamel`: global bounded-feedback closed-loop
  semigroup `∂_t u = A u + B K u`, its complex linearity, and variation-of-constants
  characterization.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace Semigroups.RapidStabilization

open TauCeti.Semigroups

/-! ### 1. Complex-Linear Unitary Propagator API -/

section UnitaryPropagator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Complex-linear continuous operator `U(t) : H →L[ℂ] H` associated with a unitary strongly
continuous group `U`. -/
@[expose]
def unitaryCLM (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (t : ℝ) : H →L[ℂ] H where
  toFun := U t
  map_add' := (U t).map_add
  map_smul' := hU.map_smul t
  cont := (U t).continuous

/-- Equational unfolding of `Semigroups.RapidStabilization.unitaryCLM`. -/
theorem unitaryCLM_def (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (t : ℝ) :
    unitaryCLM U hU t =
      { toFun := U t
        map_add' := (U t).map_add
        map_smul' := hU.map_smul t
        cont := (U t).continuous } := rfl

/-- Pointwise action of `unitaryCLM U hU t`. -/
@[simp]
theorem unitaryCLM_apply (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (t : ℝ) (x : H) :
    unitaryCLM U hU t x = U t x := rfl

/-- Restricting `unitaryCLM U hU t` to real scalars recovers `U t`. -/
@[simp]
theorem unitaryCLM_restrictScalars (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (t : ℝ) :
    (unitaryCLM U hU t).restrictScalars ℝ = U t := rfl

/-- At time `0`, `unitaryCLM U hU 0` is the complex identity operator. -/
@[simp]
theorem unitaryCLM_zero (U : StronglyContinuousGroup H) (hU : U.IsUnitary) :
    unitaryCLM U hU 0 = ContinuousLinearMap.id ℂ H := by
  ext x; simp

/-- Composition law for `unitaryCLM U hU`. -/
@[simp]
theorem unitaryCLM_add (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (s t : ℝ) :
    unitaryCLM U hU (s + t) = (unitaryCLM U hU s).comp (unitaryCLM U hU t) := by
  ext x; simp

/-- Pointwise composition law for `unitaryCLM U hU`. -/
theorem unitaryCLM_add_apply (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (s t : ℝ)
    (x : H) : unitaryCLM U hU (s + t) x = unitaryCLM U hU s (unitaryCLM U hU t x) := by
  rw [unitaryCLM_add U hU, ContinuousLinearMap.comp_apply]

/-- Left inverse identity `U(-t) ∘ U(t) = id`. -/
@[simp]
theorem unitaryCLM_neg_comp (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (t : ℝ) :
    (unitaryCLM U hU (-t)).comp (unitaryCLM U hU t) = ContinuousLinearMap.id ℂ H := by
  rw [← unitaryCLM_add U hU, neg_add_cancel, unitaryCLM_zero]

/-- Right inverse identity `U(t) ∘ U(-t) = id`. -/
@[simp]
theorem unitaryCLM_comp_neg (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (t : ℝ) :
    (unitaryCLM U hU t).comp (unitaryCLM U hU (-t)) = ContinuousLinearMap.id ℂ H := by
  rw [← unitaryCLM_add U hU, add_neg_cancel, unitaryCLM_zero]

/-- Norm preservation for `unitaryCLM U hU t`. -/
theorem norm_unitaryCLM_apply (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (t : ℝ) (x : H) :
    ‖unitaryCLM U hU t x‖ = ‖x‖ :=
  hU.norm_map t x

/-- Operator norm bound `‖unitaryCLM U hU t‖ ≤ 1`. -/
theorem opNorm_unitaryCLM_le_one (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (t : ℝ) :
    ‖unitaryCLM U hU t‖ ≤ 1 :=
  (unitaryCLM U hU t).opNorm_le_bound zero_le_one fun x ↦ by
    rw [norm_unitaryCLM_apply, one_mul]

/-- Complex inner-product preservation for `unitaryCLM U hU t`. -/
theorem inner_unitaryCLM (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (t : ℝ) (x y : H) :
    ⟪unitaryCLM U hU t x, unitaryCLM U hU t y⟫_ℂ = ⟪x, y⟫_ℂ :=
  hU.inner_map_map t x y

/-- Strong continuity of `t ↦ unitaryCLM U hU t x` on `ℝ`. -/
theorem continuous_unitaryCLM_apply (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (x : H) :
    Continuous (fun t : ℝ ↦ unitaryCLM U hU t x) :=
  U.continuous_orbit x

/-- Joint strong continuity `(t, x) ↦ unitaryCLM U hU t x` on a complex Hilbert space. -/
theorem continuous_uncurry_unitaryCLM [CompleteSpace H] (U : StronglyContinuousGroup H)
    (hU : U.IsUnitary) :
    Continuous (fun p : ℝ × H ↦ unitaryCLM U hU p.1 p.2) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    U.tendsto_apply continuousAt_fst continuousAt_snd

/-- Complex-linear isometric equivalence `H ≃ₗᵢ[ℂ] H` induced by `U` at time `t`. -/
@[expose]
def unitaryLIE (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (t : ℝ) : H ≃ₗᵢ[ℂ] H where
  toLinearEquiv :=
    { toFun := U t
      invFun := U (-t)
      left_inv := U.map_neg_apply_map_apply t
      right_inv := U.map_apply_map_neg_apply t
      map_add' := (U t).map_add
      map_smul' := hU.map_smul t }
  norm_map' := hU.norm_map t

/-- Equational unfolding of `Semigroups.RapidStabilization.unitaryLIE`. -/
theorem unitaryLIE_def (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (t : ℝ) :
    (unitaryLIE U hU t).toContinuousLinearEquiv.toContinuousLinearMap = unitaryCLM U hU t := rfl

/-- Pointwise evaluation of `unitaryLIE U hU t`. -/
@[simp]
theorem unitaryLIE_apply (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (t : ℝ) (x : H) :
    unitaryLIE U hU t x = U t x := rfl

/-- Pointwise evaluation of the inverse `(unitaryLIE U hU t).symm`. -/
@[simp]
theorem unitaryLIE_symm_apply (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (t : ℝ) (x : H) :
    (unitaryLIE U hU t).symm x = U (-t) x := rfl

/-- On a complete complex inner product space, the Hilbert-space adjoint of `unitaryCLM U hU t`
is `unitaryCLM U hU (-t)`. -/
@[simp]
theorem adjoint_unitaryCLM [CompleteSpace H] (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (t : ℝ) : (unitaryCLM U hU t).adjoint = unitaryCLM U hU (-t) := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff (unitaryCLM U hU (-t)) (unitaryCLM U hU t)).mpr
    fun x y ↦ ?_
  calc ⟪unitaryCLM U hU (-t) x, y⟫_ℂ
      = ⟪unitaryCLM U hU t (unitaryCLM U hU (-t) x), unitaryCLM U hU t y⟫_ℂ :=
        (inner_unitaryCLM U hU t _ _).symm
    _ = ⟪x, unitaryCLM U hU t y⟫_ℂ := by
        rw [← unitaryCLM_add_apply U hU, add_neg_cancel, unitaryCLM_zero,
          ContinuousLinearMap.id_apply]

end UnitaryPropagator

end Semigroups.RapidStabilization

namespace Semigroups

open TauCeti.Semigroups
open Semigroups.RapidStabilization

/-! ### 2. Finite-Horizon $L^2([0, T]; E)$ Duhamel Mild Evolution & Adjoint Moment Duality -/

section MildEvolutionAlgebra

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Finite-horizon Duhamel mild evolution driven by a unitary group `U`, input `B : E →L[ℂ] H`,
initial datum `u₀ : H`, and control `h : ℝ → E`:
`mildEvolution U hU B u₀ h t = U(t) u₀ + ∫ s in 0..t, U(t - s) (B (h s))`. -/
@[expose] def mildEvolution (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (B : E →L[ℂ] H)
    (u₀ : H) (h : ℝ → E) (t : ℝ) : H :=
  unitaryCLM U hU t u₀ + ∫ s in (0 : ℝ)..t, unitaryCLM U hU (t - s) (B (h s))

/-- Function-level unfolding of `mildEvolution`. -/
theorem mildEvolution_def (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (B : E →L[ℂ] H)
    (u₀ : H) (h : ℝ → E) :
    mildEvolution U hU B u₀ h = fun t ↦
      unitaryCLM U hU t u₀ + ∫ s in (0 : ℝ)..t, unitaryCLM U hU (t - s) (B (h s)) := rfl

/-- Pointwise evaluation of `mildEvolution`. -/
@[simp, grind =]
theorem mildEvolution_apply (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (B : E →L[ℂ] H)
    (u₀ : H) (h : ℝ → E) (t : ℝ) :
    mildEvolution U hU B u₀ h t =
      unitaryCLM U hU t u₀ + ∫ s in (0 : ℝ)..t, unitaryCLM U hU (t - s) (B (h s)) := rfl

/-- At `t = 0`, `mildEvolution` returns the initial state `u₀`. -/
theorem mildEvolution_zero_time (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (B : E →L[ℂ] H)
    (u₀ : H) (h : ℝ → E) : mildEvolution U hU B u₀ h 0 = u₀ := by
  simp [mildEvolution_apply]

/-- With zero control `h = 0`, `mildEvolution` reduces to the homogeneous unitary orbit. -/
theorem mildEvolution_zero_control (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) (u₀ : H) (t : ℝ) :
    mildEvolution U hU B u₀ 0 t = unitaryCLM U hU t u₀ := by
  simp [mildEvolution_apply]

/-- Splitting `mildEvolution` into homogeneous free evolution plus zero-initial response. -/
theorem mildEvolution_eq_add_zero_init (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) (u₀ : H) (h : ℝ → E) (t : ℝ) :
    mildEvolution U hU B u₀ h t =
      unitaryCLM U hU t u₀ + mildEvolution U hU B 0 h t := by
  simp [mildEvolution_apply]

/-- Complex scalar homogeneity of `mildEvolution` jointly in `(u₀, h)`. -/
theorem mildEvolution_smul (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (B : E →L[ℂ] H)
    (c : ℂ) (u₀ : H) (h : ℝ → E) (t : ℝ) :
    mildEvolution U hU B (c • u₀) (c • h) t = c • mildEvolution U hU B u₀ h t := by
  simp only [mildEvolution_apply, map_smul, Pi.smul_apply, smul_add]
  congr 1
  exact intervalIntegral.integral_smul c (fun s ↦ unitaryCLM U hU (t - s) (B (h s)))

end MildEvolutionAlgebra

section MildEvolutionAnalytic

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [CompleteSpace H] [InnerProductSpace ℂ H] [InnerProductSpace ℂ E] in
private lemma integrableOn_Icc_of_memLp {T : ℝ}
    {h : ℝ → E} (hh : MemLp h 2 (volume.restrict (Icc 0 T))) :
    IntegrableOn h (Icc 0 T) volume := by
  have : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  exact hh.integrable one_le_two

omit [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℂ E] in
private lemma aestronglyMeasurable_unitary_apply {U : StronglyContinuousGroup H} (hU : U.IsUnitary)
    {g : ℝ → H} {s : Set ℝ} (r : ℝ) (hg : AEStronglyMeasurable g (volume.restrict s)) :
    AEStronglyMeasurable (fun τ ↦ unitaryCLM U hU (r - τ) (g τ)) (volume.restrict s) :=
  hg.apply_of_forall_of_continuousAt (g := fun τ z ↦ unitaryCLM U hU (r - τ) z)
    (fun z ↦ ((continuous_unitaryCLM_apply U hU z).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun τ ↦ (unitaryCLM U hU (r - τ)).continuous.continuousAt)

omit [CompleteSpace H] in
private lemma integrableOn_Icc_unitary_apply {U : StronglyContinuousGroup H} (hU : U.IsUnitary)
    (B : E →L[ℂ] H) {T : ℝ} {h : ℝ → E}
    (hh : MemLp h 2 (volume.restrict (Icc 0 T))) (r : ℝ) :
    IntegrableOn (fun s ↦ unitaryCLM U hU (r - s) (B (h s))) (Icc 0 T) volume := by
  have hL1 : IntegrableOn (fun s ↦ B (h s)) (Icc 0 T) volume :=
    B.integrable_comp (integrableOn_Icc_of_memLp hh)
  refine hL1.norm.mono' (aestronglyMeasurable_unitary_apply hU r hL1.aestronglyMeasurable) ?_
  exact ae_of_all _ fun s ↦ by rw [norm_unitaryCLM_apply]

omit [CompleteSpace H] in
private lemma intervalIntegrable_unitary_apply {U : StronglyContinuousGroup H} (hU : U.IsUnitary)
    (B : E →L[ℂ] H) {T t : ℝ} (ht : t ∈ Icc 0 T) {h : ℝ → E}
    (hh : MemLp h 2 (volume.restrict (Icc 0 T))) (r : ℝ) :
    IntervalIntegrable (fun s ↦ unitaryCLM U hU (r - s) (B (h s))) volume 0 t := by
  have huIcc : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  exact ((integrableOn_Icc_unitary_apply hU B hh r).mono_set huIcc).intervalIntegrable

omit [CompleteSpace H] in
private lemma integrableOn_Icc_unitary_neg_apply {U : StronglyContinuousGroup H} (hU : U.IsUnitary)
    (B : E →L[ℂ] H) {T : ℝ} {h : ℝ → E} (hh : MemLp h 2 (volume.restrict (Icc 0 T))) :
    IntegrableOn (fun s ↦ unitaryCLM U hU (-s) (B (h s))) (Icc 0 T) volume := by
  simpa only [zero_sub] using integrableOn_Icc_unitary_apply hU B hh 0

omit [CompleteSpace H] in
/-- Additivity of `mildEvolution` jointly in `(u₀, h)` on `[0, T]` for $L^2([0, T]; E)$ controls. -/
theorem mildEvolution_add (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (B : E →L[ℂ] H)
    {T : ℝ} {h₁ h₂ : ℝ → E}
    (hh₁ : MemLp h₁ 2 (volume.restrict (Icc 0 T)))
    (hh₂ : MemLp h₂ 2 (volume.restrict (Icc 0 T)))
    (u₁ u₂ : H) {t : ℝ} (ht : t ∈ Icc 0 T) :
    mildEvolution U hU B (u₁ + u₂) (h₁ + h₂) t =
      mildEvolution U hU B u₁ h₁ t + mildEvolution U hU B u₂ h₂ t := by
  have hint₁ := intervalIntegrable_unitary_apply hU B ht hh₁ t
  have hint₂ := intervalIntegrable_unitary_apply hU B ht hh₂ t
  rw [mildEvolution_apply, mildEvolution_apply, mildEvolution_apply, map_add]
  have hint : (∫ s in (0 : ℝ)..t, unitaryCLM U hU (t - s) (B ((h₁ + h₂) s))) =
      (∫ s in (0 : ℝ)..t, unitaryCLM U hU (t - s) (B (h₁ s))) +
        ∫ s in (0 : ℝ)..t, unitaryCLM U hU (t - s) (B (h₂ s)) := by
    simp only [Pi.add_apply, map_add]
    exact intervalIntegral.integral_add hint₁ hint₂
  rw [hint]; abel

/-- Continuity of the mild evolution trajectory `t ↦ mildEvolution U hU B u₀ h t` on `[0, T]`
for every `T : ℝ`, `u₀ : H`, and `h ∈ L²([0, T]; E)`. -/
theorem continuousOn_mildEvolution (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) {T : ℝ} (u₀ : H) {h : ℝ → E}
    (hh : MemLp h 2 (volume.restrict (Icc 0 T))) :
    ContinuousOn (mildEvolution U hU B u₀ h) (Icc 0 T) := by
  rcases lt_or_ge T 0 with hTlt | hT
  · rw [Icc_eq_empty_of_lt hTlt]; exact continuousOn_empty _
  · let P : ℝ → H := fun t ↦ ∫ s in (0 : ℝ)..t, unitaryCLM U hU (-s) (B (h s))
    have hP_cont : ContinuousOn P (Icc 0 T) := by
      have hint_Icc := integrableOn_Icc_unitary_neg_apply hU B hh
      rw [← uIcc_of_le hT] at hint_Icc
      simpa only [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval hint_Icc
    have h_eq : EqOn (mildEvolution U hU B u₀ h)
        (fun t ↦ unitaryCLM U hU t u₀ + unitaryCLM U hU t (P t)) (Icc 0 T) := by
      intro t ht
      rw [mildEvolution_apply]
      congr 1
      have hcomm := (unitaryCLM U hU t).intervalIntegral_comp_comm
        (by simpa only [zero_sub] using intervalIntegrable_unitary_apply hU B ht hh 0)
      rw [← hcomm]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← unitaryCLM_add_apply U hU, sub_eq_add_neg]
    have h_orb : ContinuousOn (fun t ↦ unitaryCLM U hU t u₀) (Icc 0 T) :=
      (continuous_unitaryCLM_apply U hU u₀).continuousOn
    have h_conv : ContinuousOn (fun t ↦ unitaryCLM U hU t (P t)) (Icc 0 T) :=
      (continuous_uncurry_unitaryCLM U hU).comp_continuousOn
        (continuousOn_id.prodMk hP_cont)
    exact (h_orb.add h_conv).congr h_eq

omit [InnerProductSpace ℂ E] in
private lemma setIntegral_norm_Icc_le_sqrt_mul_eLpNorm {T : ℝ} (hT : 0 ≤ T) {h : ℝ → E}
    (hh : MemLp h 2 (volume.restrict (Icc 0 T))) :
    ∫ s in Icc 0 T, ‖h s‖ ≤ Real.sqrt T * (eLpNorm h 2 (volume.restrict (Icc 0 T))).toReal := by
  have : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  have h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Icc 0 T)) := memLp_const 1
  have hnorm_lp : MemLp (fun s ↦ ‖h s‖) 2 (volume.restrict (Icc 0 T)) := hh.norm
  have hinner : ∫ s in Icc 0 T, ‖h s‖ = ⟪h1.toLp (fun _ ↦ (1 : ℝ)), hnorm_lp.toLp _⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae ((h1.coeFn_toLp.and hnorm_lp.coeFn_toLp).mono fun s ⟨h₁, h₂⟩ ↦ by
      dsimp only; rw [h₁, h₂, real_inner_comm, RCLike.inner_apply, conj_trivial, one_mul])
  have hnorm1 : ‖h1.toLp (fun _ ↦ (1 : ℝ))‖ = Real.sqrt T := by
    have hsq : ‖h1.toLp (fun _ ↦ (1 : ℝ))‖ ^ 2 = T := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      calc ∫ s in Icc 0 T, ⟪h1.toLp (fun _ ↦ (1 : ℝ)) s, h1.toLp (fun _ ↦ (1 : ℝ)) s⟫_ℝ
          = ∫ _ in Icc 0 T, (1 : ℝ) :=
            integral_congr_ae (h1.coeFn_toLp.mono fun _ hs ↦ by dsimp only; rw [hs]; norm_num)
        _ = T := by simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hT]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hnorm2 : ‖hnorm_lp.toLp (fun s ↦ ‖h s‖)‖ =
      (eLpNorm h 2 (volume.restrict (Icc 0 T))).toReal := by
    rw [Lp.norm_toLp _ hnorm_lp, eLpNorm_norm]
    exact hh.aestronglyMeasurable
  rw [hinner, ← hnorm1, ← hnorm2]
  exact real_inner_le_norm _ _

omit [CompleteSpace H] in
/-- Norm estimate for the Duhamel mild evolution on `[0, T]` in terms of `‖u₀‖` and the $L^2(0, T)$
norm of `h`. -/
theorem norm_mildEvolution_le (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (B : E →L[ℂ] H)
    {T : ℝ} (hT : 0 ≤ T) (u₀ : H) {h : ℝ → E}
    (hh : MemLp h 2 (volume.restrict (Icc 0 T))) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖mildEvolution U hU B u₀ h t‖ ≤
      ‖u₀‖ + ‖B‖ * Real.sqrt T * (eLpNorm h 2 (volume.restrict (Icc 0 T))).toReal := by
  rw [mildEvolution_apply]
  have hint_t : IntervalIntegrable (fun s ↦ unitaryCLM U hU (t - s) (B (h s))) volume 0 t :=
    intervalIntegrable_unitary_apply hU B ht hh t
  have hL1_h := integrableOn_Icc_of_memLp hh
  have hbound : ‖∫ s in (0 : ℝ)..t, unitaryCLM U hU (t - s) (B (h s))‖ ≤
      ‖B‖ * Real.sqrt T * (eLpNorm h 2 (volume.restrict (Icc 0 T))).toReal := by
    rw [intervalIntegral.integral_of_le ht.1]
    calc ‖∫ s in Ioc 0 t, unitaryCLM U hU (t - s) (B (h s))‖
        ≤ ∫ s in Ioc 0 t, ‖unitaryCLM U hU (t - s) (B (h s))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioc 0 t, ‖B‖ * ‖h s‖ := by
          have hint_norm : IntegrableOn (fun s ↦ ‖B‖ * ‖h s‖) (Ioc 0 t) volume :=
            (hL1_h.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).norm.const_mul
              ‖B‖
          refine setIntegral_mono_on ?_ hint_norm measurableSet_Ioc fun s _ ↦ ?_
          · exact ((intervalIntegrable_iff.mp hint_t).mono_set (by rw [uIoc_of_le ht.1])).norm
          · rw [norm_unitaryCLM_apply]
            exact B.le_opNorm (h s)
      _ = ‖B‖ * ∫ s in Ioc 0 t, ‖h s‖ := integral_const_mul _ _
      _ ≤ ‖B‖ * ∫ s in Icc 0 T, ‖h s‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg B)
          exact setIntegral_mono_set hL1_h.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)).eventuallySubset
      _ ≤ ‖B‖ * (Real.sqrt T * (eLpNorm h 2 (volume.restrict (Icc 0 T))).toReal) :=
          mul_le_mul_of_nonneg_left (setIntegral_norm_Icc_le_sqrt_mul_eLpNorm hT hh)
            (norm_nonneg B)
      _ = ‖B‖ * Real.sqrt T * (eLpNorm h 2 (volume.restrict (Icc 0 T))).toReal := by ring
  calc ‖unitaryCLM U hU t u₀ + ∫ s in (0 : ℝ)..t, unitaryCLM U hU (t - s) (B (h s))‖
      ≤ ‖unitaryCLM U hU t u₀‖ + ‖∫ s in (0 : ℝ)..t, unitaryCLM U hU (t - s) (B (h s))‖ :=
        norm_add_le _ _
    _ ≤ ‖u₀‖ + ‖B‖ * Real.sqrt T * (eLpNorm h 2 (volume.restrict (Icc 0 T))).toReal := by
        rw [norm_unitaryCLM_apply]
        exact add_le_add_right hbound ‖u₀‖

private lemma inner_mildEvolution_zero_eq {U : StronglyContinuousGroup H} (hU : U.IsUnitary)
    (B : E →L[ℂ] H) {T : ℝ} (hT : 0 ≤ T) {h : ℝ → E}
    (hh : MemLp h 2 (volume.restrict (Icc 0 T))) (φ₀ : H) :
    ⟪φ₀, mildEvolution U hU B 0 h T⟫_ℂ =
      ∫ t in (0 : ℝ)..T, ⟪unitaryCLM U hU (t - T) φ₀, B (h t)⟫_ℂ := by
  have hint := intervalIntegrable_unitary_apply hU B ⟨hT, le_rfl⟩ hh T
  rw [mildEvolution_apply, map_zero, zero_add]
  have hinner := (innerSL ℂ φ₀).intervalIntegral_comp_comm hint
  simp only [innerSL_apply_apply] at hinner
  rw [← hinner]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_unitaryCLM, neg_sub]

/-- **Adjoint moment duality characterization of exact steering from zero.** For `0 < T` and
`h ∈ L²([0, T]; E)`, `mildEvolution U hU B 0 h T = u₁` holds if and only if for every terminal
adjoint state `φ₀ : H`, the backward unitary orbit `t ↦ unitaryCLM U hU (t - T) φ₀` satisfies
`∫ t in (0 : ℝ)..T, ⟪unitaryCLM U hU (t - T) φ₀, B (h t)⟫_ℂ = ⟪φ₀, u₁⟫_ℂ`. -/
theorem mildEvolution_eq_iff_forall_inner (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) {T : ℝ} (hT : 0 < T) {h : ℝ → E}
    (hh : MemLp h 2 (volume.restrict (Icc 0 T))) (u₁ : H) :
    mildEvolution U hU B 0 h T = u₁ ↔
      ∀ φ₀ : H,
        ∫ t in (0 : ℝ)..T, ⟪unitaryCLM U hU (t - T) φ₀, B (h t)⟫_ℂ = ⟪φ₀, u₁⟫_ℂ := by
  refine ⟨fun heq φ₀ ↦ ?_, fun hfor ↦ ext_inner_right ℂ fun φ₀ ↦ ?_⟩
  · rw [← heq, inner_mildEvolution_zero_eq hU B hT.le hh φ₀]
  · rw [← inner_conj_symm (mildEvolution U hU B 0 h T) φ₀,
      inner_mildEvolution_zero_eq hU B hT.le hh φ₀, hfor φ₀, inner_conj_symm]

/-- Conjugate-symmetric adjoint moment duality characterization of exact steering from zero. -/
theorem mildEvolution_eq_iff_forall_inner_symm (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) {T : ℝ} (hT : 0 < T) {h : ℝ → E}
    (hh : MemLp h 2 (volume.restrict (Icc 0 T))) (u₁ : H) :
    mildEvolution U hU B 0 h T = u₁ ↔
      ∀ φ₀ : H,
        ∫ t in (0 : ℝ)..T, ⟪B (h t), unitaryCLM U hU (t - T) φ₀⟫_ℂ = ⟪u₁, φ₀⟫_ℂ := by
  rw [mildEvolution_eq_iff_forall_inner U hU B hT hh u₁]
  refine forall_congr' fun φ₀ ↦ ?_
  have hconj : ∫ t in (0 : ℝ)..T, ⟪B (h t), unitaryCLM U hU (t - T) φ₀⟫_ℂ =
      starRingEnd ℂ (∫ t in (0 : ℝ)..T, ⟪unitaryCLM U hU (t - T) φ₀, B (h t)⟫_ℂ) := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
      ← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [inner_conj_symm]
  rw [hconj, ← inner_conj_symm u₁ φ₀, (starRingEnd ℂ).injective.eq_iff]

/-- Adjoint-operator moment duality characterization of exact steering from zero, moving `B` to
`B.adjoint` on the backward unitary orbit. -/
theorem mildEvolution_eq_iff_forall_inner_adjoint [CompleteSpace E]
    (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (B : E →L[ℂ] H) {T : ℝ} (hT : 0 < T)
    {h : ℝ → E} (hh : MemLp h 2 (volume.restrict (Icc 0 T))) (u₁ : H) :
    mildEvolution U hU B 0 h T = u₁ ↔
      ∀ φ₀ : H,
        ∫ t in (0 : ℝ)..T, ⟪B.adjoint (unitaryCLM U hU (t - T) φ₀), h t⟫_ℂ = ⟪φ₀, u₁⟫_ℂ := by
  rw [mildEvolution_eq_iff_forall_inner U hU B hT hh u₁]
  refine forall_congr' fun φ₀ ↦ ?_
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩ <;>
  · convert h1 using 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]

end MildEvolutionAnalytic

/-! ### 3. Observability Inequality from Bounded Exact Steering (HUM Duality) -/

section HUMObservability

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Pointwise norm simplification `‖B† ((U(-t))† φ)‖ = ‖B† (U(t) φ)‖` for a unitary group `U`. -/
theorem norm_adjoint_adjoint_unitaryCLM (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) (t : ℝ) (φ : H) :
    ‖B.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ = ‖B.adjoint (unitaryCLM U hU t φ)‖ := by
  rw [adjoint_unitaryCLM, neg_neg]

/-- **HUM Observability Inequality from Bounded Exact Steering.** If every target state `u₁ : H`
can be reached at time `T > 0` from initial state `0` by a control `h ∈ L²([0, T]; E)` with
`‖h‖ ≤ ν * ‖u₁‖`, then the adjoint unitary system satisfies the observability inequality
`(1 / ν)^2 * ‖φ‖^2 ≤ ∫ t in 0..T, ‖B† ((U(-t))† φ)‖^2` for every `φ : H`. -/
theorem observability_of_bounded_steering (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (hctrl : ∀ u₁ : H, ∃ h : Lp E 2 (volume.restrict (Icc 0 T)),
      mildEvolution U hU B 0 h T = u₁ ∧ ‖h‖ ≤ ν * ‖u₁‖) (φ : H) :
    (1 / ν) ^ 2 * ‖φ‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, ‖B.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2 := by
  have heq : (∫ t in (0 : ℝ)..T, ‖B.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2) =
      ∫ t in (0 : ℝ)..T, ‖B.adjoint (unitaryCLM U hU t φ)‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [norm_adjoint_adjoint_unitaryCLM]
  rw [heq]
  by_cases hφ : φ = 0
  · subst hφ
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      map_zero, intervalIntegral.integral_zero, le_refl]
  · have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
    set u₁ : H := unitaryCLM U hU T φ
    have hu₁_norm : ‖u₁‖ = ‖φ‖ := norm_unitaryCLM_apply U hU T φ
    obtain ⟨h, hh_reach, hh_norm⟩ := hctrl u₁
    have hdual := (mildEvolution_eq_iff_forall_inner_adjoint U hU B hT (Lp.memLp h) u₁).mp
      hh_reach u₁
    have h_inner_eq : ((‖φ‖ ^ 2 : ℝ) : ℂ) =
        ∫ t in (0 : ℝ)..T, ⟪B.adjoint (unitaryCLM U hU t φ), h t⟫_ℂ := by
      calc ((‖φ‖ ^ 2 : ℝ) : ℂ) = ((‖u₁‖ ^ 2 : ℝ) : ℂ) := by rw [hu₁_norm]
        _ = ⟪u₁, u₁⟫_ℂ := by
            rw [Complex.ofReal_pow, ← Complex.coe_algebraMap,
              ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u₁]
        _ = ∫ t in (0 : ℝ)..T, ⟪B.adjoint (unitaryCLM U hU (t - T) u₁), h t⟫_ℂ := hdual.symm
        _ = ∫ t in (0 : ℝ)..T, ⟪B.adjoint (unitaryCLM U hU t φ), h t⟫_ℂ := by
            refine intervalIntegral.integral_congr fun t _ ↦ ?_
            dsimp only [u₁]
            rw [← unitaryCLM_add_apply U hU, sub_add_cancel]
    let g : ℝ → E := fun t ↦ B.adjoint (unitaryCLM U hU t φ)
    have hg_cont : Continuous g :=
      B.adjoint.continuous.comp (continuous_unitaryCLM_apply U hU φ)
    have hg_lp : MemLp g 2 (volume.restrict (Icc 0 T)) := by
      have : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
      obtain ⟨C, hC⟩ :=
        isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hg_cont.continuousOn
      exact MemLp.of_bound hg_cont.aestronglyMeasurable C
        (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hC t ht)
    let gLp : Lp E 2 (volume.restrict (Icc 0 T)) := hg_lp.toLp g
    have hg_norm_sq : ‖gLp‖ ^ 2 = ∫ t in (0 : ℝ)..T, ‖B.adjoint (unitaryCLM U hU t φ)‖ ^ 2 := by
      have hre : ((‖gLp‖ ^ 2 : ℝ) : ℂ) = ⟪gLp, gLp⟫_ℂ := by
        rw [Complex.ofReal_pow, ← Complex.coe_algebraMap,
          ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) gLp]
      have hre' : ‖gLp‖ ^ 2 = Complex.re ⟪gLp, gLp⟫_ℂ := by
        simpa only [Complex.ofReal_re] using congrArg Complex.re hre
      rw [hre', L2.inner_def, intervalIntegral.integral_of_le hT.le]
      have hint_gLp : Integrable (fun t ↦ ⟪gLp t, gLp t⟫_ℂ) (volume.restrict (Icc 0 T)) :=
        L2.integrable_inner gLp gLp
      rw [← RCLike.re_eq_complex_re, ← integral_re hint_gLp, ← integral_Icc_eq_integral_Ioc]
      refine integral_congr_ae (hg_lp.coeFn_toLp.mono fun t ht ↦ ?_)
      dsimp only
      rw [ht, inner_self_eq_norm_sq (𝕜 := ℂ)]
    have h_l2_inner : ⟪gLp, h⟫_ℂ = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
      rw [L2.inner_def, h_inner_eq, intervalIntegral.integral_of_le hT.le,
        ← integral_Icc_eq_integral_Ioc]
      exact integral_congr_ae (hg_lp.coeFn_toLp.mono fun t ht ↦ by dsimp only; rw [ht])
    have hcs : ‖φ‖ ^ 2 ≤ ‖gLp‖ * ‖h‖ := by
      calc ‖φ‖ ^ 2 = ‖((‖φ‖ ^ 2 : ℝ) : ℂ)‖ := by simp
        _ = ‖⟪gLp, h⟫_ℂ‖ := by rw [h_l2_inner]
        _ ≤ ‖gLp‖ * ‖h‖ := norm_inner_le_norm gLp h
    have hcs' : ‖φ‖ ^ 2 ≤ ‖gLp‖ * (ν * ‖φ‖) :=
      hcs.trans (mul_le_mul_of_nonneg_left (hh_norm.trans_eq (congrArg (ν * ·) hu₁_norm))
        (norm_nonneg gLp))
    have hdiv : (1 / ν) * ‖φ‖ ≤ ‖gLp‖ := by
      rw [one_div, inv_mul_le_iff₀ hν]
      nlinarith [hφ_pos]
    calc (1 / ν) ^ 2 * ‖φ‖ ^ 2 = ((1 / ν) * ‖φ‖) ^ 2 := by ring
      _ ≤ ‖gLp‖ ^ 2 := pow_le_pow_left₀ (by positivity) hdiv 2
      _ = ∫ t in (0 : ℝ)..T, ‖B.adjoint (unitaryCLM U hU t φ)‖ ^ 2 := hg_norm_sq

end HUMObservability

/-! ### 4. Global Closed-Loop Feedback Semigroup (`∂_t u = A u + B K u`) -/

section ClosedLoopSemigroup

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Bounded-perturbation closed-loop semigroup generated by `(B ∘L K).restrictScalars ℝ +ᵥ A`
on `H` for any bounded complex-linear feedback `K : H →L[ℂ] E`. -/
def closedLoopSemigroup (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (B : E →L[ℂ] H)
    (K : H →L[ℂ] E) : StronglyContinuousSemigroup H :=
  (U.toSemigroup.exists_generator_eq_vadd hU.hasGrowthBound_zero_one.toSemigroup
    ((B.comp K).restrictScalars ℝ)).choose

private lemma closedLoopSemigroup_spec (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) (K : H →L[ℂ] E) :
    (closedLoopSemigroup U hU B K).generator =
        (((B.comp K).restrictScalars ℝ : H →L[ℝ] H) : H →ₗ[ℝ] H) +ᵥ U.toSemigroup.generator ∧
      (closedLoopSemigroup U hU B K).HasGrowthBound (0 + 1 * ‖(B.comp K).restrictScalars ℝ‖) 1 :=
  (U.toSemigroup.exists_generator_eq_vadd hU.hasGrowthBound_zero_one.toSemigroup
    ((B.comp K).restrictScalars ℝ)).choose_spec

/-- The infinitesimal generator of `closedLoopSemigroup U hU B K` is `(B ∘L K).restrictScalars ℝ +ᵥ
U.toSemigroup.generator`. -/
@[simp]
theorem closedLoopSemigroup_generator (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) (K : H →L[ℂ] E) :
    (closedLoopSemigroup U hU B K).generator =
      (((B.comp K).restrictScalars ℝ : H →L[ℝ] H) : H →ₗ[ℝ] H) +ᵥ U.toSemigroup.generator :=
  (closedLoopSemigroup_spec U hU B K).1

/-- Exponential growth bound `(‖B ∘L K‖, 1)` of the closed-loop semigroup. -/
theorem closedLoopSemigroup_hasGrowthBound (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) (K : H →L[ℂ] E) :
    (closedLoopSemigroup U hU B K).HasGrowthBound ‖B.comp K‖ 1 := by
  simpa only [zero_add, one_mul, ContinuousLinearMap.norm_restrictScalars] using
    (closedLoopSemigroup_spec U hU B K).2

/-- Generator domain of `closedLoopSemigroup U hU B K` equals `U.domain`. -/
@[simp]
theorem closedLoopSemigroup_domain (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) (K : H →L[ℂ] E) :
    (closedLoopSemigroup U hU B K).domain = U.domain := by
  rw [← (closedLoopSemigroup U hU B K).generator_domain, closedLoopSemigroup_generator,
    LinearPMap.vadd_domain, U.toSemigroup.generator_domain, U.domain_def]

/-- The closed-loop generator is the real restriction of `(B ∘L K : H →ₗ[ℂ] H) +ᵥ
U.complexGenerator hU`. -/
theorem closedLoopSemigroup_generator_eq_restrictScalars (U : StronglyContinuousGroup H)
    (hU : U.IsUnitary) (B : E →L[ℂ] H) (K : H →L[ℂ] E) :
    (closedLoopSemigroup U hU B K).generator =
      (((B.comp K : H →ₗ[ℂ] H) +ᵥ U.complexGenerator hU).restrictScalars ℝ) := by
  refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
  · rw [LinearPMap.restrictScalars_domain, LinearPMap.vadd_domain, U.complexGenerator_domain,
      (closedLoopSemigroup U hU B K).generator_domain, closedLoopSemigroup_domain]
    ext y
    simp [U.mem_complexDomain_iff hU]
  · have hxU : x ∈ U.complexDomain hU := by
      simpa [LinearPMap.restrictScalars_domain, LinearPMap.vadd_domain,
        U.complexGenerator_domain] using hx₂
    have hxU' : x ∈ U.toSemigroup.generator.domain := by
      rw [U.toSemigroup.generator_domain, ← U.domain_def, ← U.mem_complexDomain_iff hU]
      exact hxU
    have hgen₁ := LinearPMap.congr_fun (closedLoopSemigroup_generator U hU B K) hx₁
      (by rw [LinearPMap.vadd_domain]; exact hxU')
    rw [hgen₁, LinearPMap.vadd_apply, LinearPMap.restrictScalars_apply, LinearPMap.vadd_apply]
    change (B.comp K) x + U.toSemigroup.generator ⟨x, hxU'⟩ =
      (B.comp K) x + U.complexGenerator hU ⟨x, by rw [U.complexGenerator_domain]; exact hxU⟩
    congr 1
    exact ((U.complexGenerator_apply hU ⟨x, by rw [U.complexGenerator_domain]; exact hxU⟩).trans
      (LinearPMap.congr_fun U.generator_def _ hxU')).symm

/-- The closed-loop semigroup is complex linear. -/
theorem closedLoopSemigroup_isComplexLinear (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) (K : H →L[ℂ] E) :
    (closedLoopSemigroup U hU B K).IsComplexLinear :=
  (closedLoopSemigroup U hU B K).isComplexLinear_of_generator_eq_restrictScalars
    (closedLoopSemigroup_generator_eq_restrictScalars U hU B K)

/-- Complex scalar homogeneity of `closedLoopSemigroup U hU B K` for `t : ℝ≥0`. -/
@[simp]
theorem closedLoopSemigroup_smul (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) (K : H →L[ℂ] E) (t : ℝ≥0) (c : ℂ) (x : H) :
    closedLoopSemigroup U hU B K t (c • x) = c • closedLoopSemigroup U hU B K t x :=
  (closedLoopSemigroup_isComplexLinear U hU B K).map_smul t c x

/-- Complex scalar homogeneity of `(closedLoopSemigroup U hU B K).realOperator`. -/
@[simp]
theorem closedLoopSemigroup_realOperator_smul (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) (K : H →L[ℂ] E) (t : ℝ) (c : ℂ) (x : H) :
    (closedLoopSemigroup U hU B K).realOperator t (c • x) =
      c • (closedLoopSemigroup U hU B K).realOperator t x :=
  (closedLoopSemigroup_isComplexLinear U hU B K).realOperator_map_smul t c x

/-- Continuity of `t : ℝ≥0 ↦ closedLoopSemigroup U hU B K t u₀`. -/
theorem continuous_closedLoopSemigroup_apply (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) (K : H →L[ℂ] E) (u₀ : H) :
    Continuous (fun t : ℝ≥0 ↦ closedLoopSemigroup U hU B K t u₀) := by
  have h := (closedLoopSemigroup U hU B K).realOperator_continuousOn_Ici u₀
  have h' : Continuous (fun t : ℝ≥0 ↦ (closedLoopSemigroup U hU B K).realOperator t u₀) :=
    h.comp_continuous NNReal.continuous_coe fun t ↦ t.coe_nonneg
  exact h'.congr fun t ↦ by rw [(closedLoopSemigroup U hU B K).realOperator_coe]

/-- Continuity of `t : ℝ ↦ (closedLoopSemigroup U hU B K).realOperator t u₀` on `Set.Ici 0`. -/
theorem closedLoopSemigroup_realOperator_continuousOn_Ici (U : StronglyContinuousGroup H)
    (hU : U.IsUnitary) (B : E →L[ℂ] H) (K : H →L[ℂ] E) (u₀ : H) :
    ContinuousOn (fun t : ℝ ↦ (closedLoopSemigroup U hU B K).realOperator t u₀) (Set.Ici 0) :=
  (closedLoopSemigroup U hU B K).realOperator_continuousOn_Ici u₀

/-- Satisfaction of the variation-of-constants mild equation on `[0, ∞)` for the closed-loop
semigroup. -/
theorem closedLoopSemigroup_realOperator_eq_duhamel (U : StronglyContinuousGroup H)
    (hU : U.IsUnitary) (B : E →L[ℂ] H) (K : H →L[ℂ] E) (u₀ : H) {t : ℝ} (ht : 0 ≤ t) :
    (closedLoopSemigroup U hU B K).realOperator t u₀ =
      unitaryCLM U hU t u₀ +
        ∫ s in (0 : ℝ)..t,
          unitaryCLM U hU (t - s) (B (K ((closedLoopSemigroup U hU B K).realOperator s u₀))) := by
  have hduh := StronglyContinuousSemigroup.realOperator_eq_duhamel_of_generator_eq_vadd
    (closedLoopSemigroup_generator U hU B K) u₀ ht
  rw [hduh, U.toSemigroup.duhamel_eq_add_intervalIntegral _ _ ht,
    U.toSemigroup_realOperator_of_nonneg ht]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [U.toSemigroup_realOperator_of_nonneg (sub_nonneg.mpr (uIcc_of_le ht ▸ hs).2)]
  rfl

/-- Uniqueness of the closed-loop mild trajectory on `[0, ∞)`: any continuous curve on `[0, ∞)`
solving the Duhamel fixed-point equation equals `(closedLoopSemigroup U hU B K).realOperator · u₀`
on `[0, ∞)`. -/
theorem eq_closedLoopSemigroup_of_continuousOn_duhamel (U : StronglyContinuousGroup H)
    (hU : U.IsUnitary) (B : E →L[ℂ] H) (K : H →L[ℂ] E) (u₀ : H) {u : ℝ → H}
    (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_eq : ∀ t : ℝ, 0 ≤ t → u t = unitaryCLM U hU t u₀ +
      ∫ s in (0 : ℝ)..t, unitaryCLM U hU (t - s) (B (K (u s)))) :
    Set.EqOn u (fun t ↦ (closedLoopSemigroup U hU B K).realOperator t u₀) (Set.Ici 0) := by
  let S := closedLoopSemigroup U hU B K
  let f : ℝ → H := fun s ↦ B (K (u s))
  have hf_cont : ContinuousOn f (Set.Ici 0) := (B.comp K).continuous.comp_continuousOn hu_cont
  have hu_duh : Set.EqOn u (U.toSemigroup.duhamelFlow f u₀) (Set.Ici 0) := by
    intro t ht
    rw [hu_eq t ht, U.toSemigroup.duhamel_eq_add_intervalIntegral f u₀ ht,
      U.toSemigroup_realOperator_of_nonneg ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [U.toSemigroup_realOperator_of_nonneg (sub_nonneg.mpr (uIcc_of_le ht ▸ hs).2)]
    rfl
  have hmU : IsInhomogeneousMildSolution U.toSemigroup.generator f u₀ u :=
    (isInhomogeneousMildSolution_iff_eqOn_duhamel hf_cont).mpr ⟨hu_cont, hu_duh⟩
  have hmS : IsMildSolution S.generator u₀ u := by
    rw [isMildSolution_iff]
    refine ⟨inferInstance, hu_cont, hmU.apply_zero, fun t ht ↦ ?_⟩
    have hdomU := hmU.integral_mem_domain ht
    have hdomS : (∫ s in Set.Ioc 0 t, u s) ∈ S.generator.domain := by
      rwa [S.generator_domain, closedLoopSemigroup_domain, U.domain_def,
        ← U.toSemigroup.generator_domain]
    refine ⟨hdomS, ?_⟩
    have hvadd : S.generator ⟨∫ s in Set.Ioc 0 t, u s, hdomS⟩ =
        (B.comp K) (∫ s in Set.Ioc 0 t, u s) +
          U.toSemigroup.generator ⟨∫ s in Set.Ioc 0 t, u s, hdomU⟩ := by
      rw [LinearPMap.congr_fun (closedLoopSemigroup_generator U hU B K) hdomS
        (by rw [LinearPMap.vadd_domain]; exact hdomU)]
      rfl
    have hu_int : IntegrableOn u (Set.Ioc 0 t) volume :=
      (hu_cont.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc |>.mono_set
        Ioc_subset_Icc_self
    have hBK_int : (B.comp K) (∫ s in Set.Ioc 0 t, u s) = ∫ s in Set.Ioc 0 t, f s :=
      (((B.comp K).restrictScalars ℝ).integral_comp_comm hu_int).symm
    rw [hvadd, hBK_int, hmU.map_integral_eq ht]
    abel
  intro t ht
  exact hmS.eq_realOperator ht

end ClosedLoopSemigroup

end Semigroups

section CompatShims

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `Semigroups.RapidStabilization.unitaryCLM`. -/
abbrev TauCeti.Semigroups.StronglyContinuousGroup.unitaryCLM
    (U : TauCeti.Semigroups.StronglyContinuousGroup H) (hU : U.IsUnitary) (t : ℝ) : H →L[ℂ] H :=
  Semigroups.RapidStabilization.unitaryCLM U hU t

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `Semigroups.RapidStabilization.unitaryCLM_def`. -/
theorem TauCeti.Semigroups.StronglyContinuousGroup.unitaryCLM_def
    (U : TauCeti.Semigroups.StronglyContinuousGroup H) (hU : U.IsUnitary) (t : ℝ) :
    Semigroups.RapidStabilization.unitaryCLM U hU t =
      { toFun := U t
        map_add' := (U t).map_add
        map_smul' := hU.map_smul t
        cont := (U t).continuous } :=
  Semigroups.RapidStabilization.unitaryCLM_def U hU t

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `Semigroups.RapidStabilization.unitaryCLM_apply`. -/
theorem TauCeti.Semigroups.StronglyContinuousGroup.unitaryCLM_apply
    (U : TauCeti.Semigroups.StronglyContinuousGroup H) (hU : U.IsUnitary) (t : ℝ) (x : H) :
    Semigroups.RapidStabilization.unitaryCLM U hU t x = U t x :=
  Semigroups.RapidStabilization.unitaryCLM_apply U hU t x

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `Semigroups.RapidStabilization.unitaryCLM_restrictScalars`. -/
theorem TauCeti.Semigroups.StronglyContinuousGroup.unitaryCLM_restrictScalars
    (U : TauCeti.Semigroups.StronglyContinuousGroup H) (hU : U.IsUnitary) (t : ℝ) :
    (Semigroups.RapidStabilization.unitaryCLM U hU t).restrictScalars ℝ = U t :=
  Semigroups.RapidStabilization.unitaryCLM_restrictScalars U hU t

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `Semigroups.RapidStabilization.unitaryCLM_zero`. -/
theorem TauCeti.Semigroups.StronglyContinuousGroup.unitaryCLM_zero
    (U : TauCeti.Semigroups.StronglyContinuousGroup H) (hU : U.IsUnitary) :
    Semigroups.RapidStabilization.unitaryCLM U hU 0 = ContinuousLinearMap.id ℂ H :=
  Semigroups.RapidStabilization.unitaryCLM_zero U hU

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `Semigroups.RapidStabilization.unitaryCLM_add`. -/
theorem TauCeti.Semigroups.StronglyContinuousGroup.unitaryCLM_add
    (U : TauCeti.Semigroups.StronglyContinuousGroup H) (hU : U.IsUnitary) (s t : ℝ) :
    Semigroups.RapidStabilization.unitaryCLM U hU (s + t) =
      (Semigroups.RapidStabilization.unitaryCLM U hU s).comp
        (Semigroups.RapidStabilization.unitaryCLM U hU t) :=
  Semigroups.RapidStabilization.unitaryCLM_add U hU s t

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `Semigroups.RapidStabilization.unitaryCLM_add_apply`. -/
theorem TauCeti.Semigroups.StronglyContinuousGroup.unitaryCLM_add_apply
    (U : TauCeti.Semigroups.StronglyContinuousGroup H) (hU : U.IsUnitary) (s t : ℝ) (x : H) :
    Semigroups.RapidStabilization.unitaryCLM U hU (s + t) x =
      Semigroups.RapidStabilization.unitaryCLM U hU s
        (Semigroups.RapidStabilization.unitaryCLM U hU t x) :=
  Semigroups.RapidStabilization.unitaryCLM_add_apply U hU s t x

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `Semigroups.RapidStabilization.unitaryCLM_neg_comp`. -/
theorem TauCeti.Semigroups.StronglyContinuousGroup.unitaryCLM_neg_comp
    (U : TauCeti.Semigroups.StronglyContinuousGroup H) (hU : U.IsUnitary) (t : ℝ) :
    (Semigroups.RapidStabilization.unitaryCLM U hU (-t)).comp
        (Semigroups.RapidStabilization.unitaryCLM U hU t) =
      ContinuousLinearMap.id ℂ H :=
  Semigroups.RapidStabilization.unitaryCLM_neg_comp U hU t

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `Semigroups.RapidStabilization.unitaryCLM_comp_neg`. -/
theorem TauCeti.Semigroups.StronglyContinuousGroup.unitaryCLM_comp_neg
    (U : TauCeti.Semigroups.StronglyContinuousGroup H) (hU : U.IsUnitary) (t : ℝ) :
    (Semigroups.RapidStabilization.unitaryCLM U hU t).comp
        (Semigroups.RapidStabilization.unitaryCLM U hU (-t)) =
      ContinuousLinearMap.id ℂ H :=
  Semigroups.RapidStabilization.unitaryCLM_comp_neg U hU t

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `Semigroups.RapidStabilization.norm_unitaryCLM_apply`. -/
theorem TauCeti.Semigroups.StronglyContinuousGroup.norm_unitaryCLM_apply
    (U : TauCeti.Semigroups.StronglyContinuousGroup H) (hU : U.IsUnitary) (t : ℝ) (x : H) :
    ‖Semigroups.RapidStabilization.unitaryCLM U hU t x‖ = ‖x‖ :=
  Semigroups.RapidStabilization.norm_unitaryCLM_apply U hU t x

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `Semigroups.RapidStabilization.opNorm_unitaryCLM_le_one`. -/
theorem TauCeti.Semigroups.StronglyContinuousGroup.opNorm_unitaryCLM_le_one
    (U : TauCeti.Semigroups.StronglyContinuousGroup H) (hU : U.IsUnitary) (t : ℝ) :
    ‖Semigroups.RapidStabilization.unitaryCLM U hU t‖ ≤ 1 :=
  Semigroups.RapidStabilization.opNorm_unitaryCLM_le_one U hU t

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `Semigroups.RapidStabilization.inner_unitaryCLM`. -/
theorem TauCeti.Semigroups.StronglyContinuousGroup.inner_unitaryCLM
    (U : TauCeti.Semigroups.StronglyContinuousGroup H) (hU : U.IsUnitary) (t : ℝ) (x y : H) :
    ⟪Semigroups.RapidStabilization.unitaryCLM U hU t x,
      Semigroups.RapidStabilization.unitaryCLM U hU t y⟫_ℂ = ⟪x, y⟫_ℂ :=
  Semigroups.RapidStabilization.inner_unitaryCLM U hU t x y

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `Semigroups.RapidStabilization.continuous_unitaryCLM_apply`. -/
theorem TauCeti.Semigroups.StronglyContinuousGroup.continuous_unitaryCLM_apply
    (U : TauCeti.Semigroups.StronglyContinuousGroup H) (hU : U.IsUnitary) (x : H) :
    Continuous (fun t : ℝ ↦ Semigroups.RapidStabilization.unitaryCLM U hU t x) :=
  Semigroups.RapidStabilization.continuous_unitaryCLM_apply U hU x

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`Semigroups.RapidStabilization.continuous_uncurry_unitaryCLM`. -/
theorem TauCeti.Semigroups.StronglyContinuousGroup.continuous_uncurry_unitaryCLM [CompleteSpace H]
    (U : TauCeti.Semigroups.StronglyContinuousGroup H) (hU : U.IsUnitary) :
    Continuous (fun p : ℝ × H ↦ Semigroups.RapidStabilization.unitaryCLM U hU p.1 p.2) :=
  Semigroups.RapidStabilization.continuous_uncurry_unitaryCLM U hU

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `Semigroups.RapidStabilization.unitaryLIE`. -/
abbrev TauCeti.Semigroups.StronglyContinuousGroup.unitaryLIE
    (U : TauCeti.Semigroups.StronglyContinuousGroup H) (hU : U.IsUnitary) (t : ℝ) : H ≃ₗᵢ[ℂ] H :=
  Semigroups.RapidStabilization.unitaryLIE U hU t

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `Semigroups.RapidStabilization.unitaryLIE_def`. -/
theorem TauCeti.Semigroups.StronglyContinuousGroup.unitaryLIE_def
    (U : TauCeti.Semigroups.StronglyContinuousGroup H) (hU : U.IsUnitary) (t : ℝ) :
    (Semigroups.RapidStabilization.unitaryLIE U hU t).toContinuousLinearEquiv.toContinuousLinearMap
      = Semigroups.RapidStabilization.unitaryCLM U hU t :=
  Semigroups.RapidStabilization.unitaryLIE_def U hU t

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `Semigroups.RapidStabilization.unitaryLIE_apply`. -/
theorem TauCeti.Semigroups.StronglyContinuousGroup.unitaryLIE_apply
    (U : TauCeti.Semigroups.StronglyContinuousGroup H) (hU : U.IsUnitary) (t : ℝ) (x : H) :
    Semigroups.RapidStabilization.unitaryLIE U hU t x = U t x :=
  Semigroups.RapidStabilization.unitaryLIE_apply U hU t x

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `Semigroups.RapidStabilization.unitaryLIE_symm_apply`. -/
theorem TauCeti.Semigroups.StronglyContinuousGroup.unitaryLIE_symm_apply
    (U : TauCeti.Semigroups.StronglyContinuousGroup H) (hU : U.IsUnitary) (t : ℝ) (x : H) :
    (Semigroups.RapidStabilization.unitaryLIE U hU t).symm x = U (-t) x :=
  Semigroups.RapidStabilization.unitaryLIE_symm_apply U hU t x

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `Semigroups.RapidStabilization.adjoint_unitaryCLM`. -/
theorem TauCeti.Semigroups.StronglyContinuousGroup.adjoint_unitaryCLM [CompleteSpace H]
    (U : TauCeti.Semigroups.StronglyContinuousGroup H) (hU : U.IsUnitary) (t : ℝ) :
    (Semigroups.RapidStabilization.unitaryCLM U hU t).adjoint =
      Semigroups.RapidStabilization.unitaryCLM U hU (-t) :=
  Semigroups.RapidStabilization.adjoint_unitaryCLM U hU t

end CompatShims
