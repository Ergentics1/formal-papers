module

public import PaperLib.Analysis.OperatorSemigroup.Extrapolation
public import PaperLib.Analysis.Semigroups.Duhamel
public import Mathlib.Analysis.Normed.Order.Lattice
public import TauCeti.Analysis.Semigroups.Generator.ExponentialShift

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponentially Shifted Duhamel Formula and Banach-Lattice Monotone Comparison

This module develops exponentially shifted variation-of-constants representations and Banach-lattice
monotone comparison principles for semilinear evolution equations governed by positive
strongly continuous semigroups, including embedded mild solutions in non-lattice energy spaces
`Y →L[ℝ] X` (such as higher-order Sobolev spaces `H_0^m(Ω) ↪ L^2(Ω)`).

## Main declarations

* `Analysis.Semigroups.IsEmbeddedMildSolutionOn`,
  `Analysis.Semigroups.IsMildSolutionOn`: mild solutions on compact intervals `[t₀, t₁]` via a
  bounded linear embedding `ι : Y →L[ℝ] X` and the `Y = X` specialization.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.duhamel_isInhomogeneousMildSolution_expShift`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.duhamel_eq_expShift_duhamel`,
  `Analysis.Semigroups.IsEmbeddedMildSolutionOn.expShift`: exponentially shifted
  variation-of-constants identities on `[0, ∞)` and `[t₀, t₁]`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.IsPositive.expShift`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.isPositive_expShift_iff`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.IsPositive.duhamel_nonneg`,
  `Analysis.Semigroups.IsEmbeddedMildSolutionOn.nonneg_of_isPositive`,
  `Analysis.Semigroups.norm_posPart_sub_le_of_monotoneOn`,
  `Analysis.Semigroups.eq_zero_of_le_mul_setIntegral_Ioc`: positivity of shifted semigroups and
  Duhamel trajectories on closed cones, Banach-lattice positive-part Lipschitz estimates, and the
  integral Grönwall inequality.
* `Analysis.Semigroups.le_of_isEmbeddedMildSolutionOn_sandwich`,
  `Analysis.Semigroups.le_of_isEmbeddedMildSolutionOn_sandwich_of_resolvent_nonneg`,
  `Analysis.Semigroups.le_of_isEmbeddedMildSolutionOn_quasimonotone`,
  `Analysis.Semigroups.le_of_isEmbeddedMildSolutionOn_ordered_reaction`,
  `Analysis.Semigroups.le_of_isEmbeddedMildSolutionOn_ordered_reaction_left`,
  `Analysis.Semigroups.le_of_isMildSolutionOn_sandwich_monotone`: Carvalho–Langa–Robinson
  monotone comparison theorems for embedded and direct Banach-lattice mild solutions.
* `Analysis.Semigroups.exists_scalar_exp_mildSolutions_and_comparison`,
  `Analysis.Semigroups.exists_mildSolutionOn_not_le_without_quasimonotonicity`: scalar exponential
  comparison witness and 2D sharpness counterexample showing quasimonotonicity cannot be omitted.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

private lemma integrableOn_Ioc_of_continuousOn_Icc {X : Type*} [NormedAddCommGroup X]
    {φ : ℝ → X} {a b t : ℝ} (ht : t ∈ Icc a b) (hφ : ContinuousOn φ (Icc a b)) :
    IntegrableOn φ (Ioc a t) volume :=
  ((hφ.mono (Icc_subset_Icc_right ht.2)).integrableOn_compact isCompact_Icc).mono_set
    Ioc_subset_Icc_self

private lemma setIntegral_nonneg_of_isClosed_nonneg {X α : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [MeasurableSpace α] {μ : Measure α} (hclosed : IsClosed {x : X | 0 ≤ x})
    {s : Set α} (hs : MeasurableSet s) {f : α → X} (hf : IntegrableOn f s μ)
    (hnn : ∀ x ∈ s, 0 ≤ f x) :
    0 ≤ ∫ x in s, f x ∂μ := by
  by_contra hnot
  have hconv : Convex ℝ {x : X | 0 ≤ x} := fun x hx y hy a b ha hb _ ↦
    add_nonneg (smul_nonneg ha hx) (smul_nonneg hb hy)
  obtain ⟨φ, u, hφ_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hconv hclosed hnot
  have hφ_nonpos (y : X) (hy : 0 ≤ y) : φ y ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hu_pos : 0 < u := by
      have h0 := hφ_lt 0 (le_refl (0 : X))
      rwa [_root_.map_zero φ] at h0
    let c : ℝ := (u + 1) / φ y
    have hc : 0 ≤ c := div_nonneg (by linarith) hpos.le
    have hlt := hφ_lt (c • y) (smul_nonneg hc hy)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hlt
    linarith
  have hint_nonpos : ∫ x in s, φ (f x) ∂μ ≤ 0 :=
    integral_nonpos_of_ae (ae_restrict_of_forall_mem hs fun x hx ↦ hφ_nonpos (f x) (hnn x hx))
  have hu_pos : 0 < u := by
    have h0 := hφ_lt 0 (le_refl (0 : X))
    rwa [_root_.map_zero φ] at h0
  rw [φ.integral_comp_comm hf] at hint_nonpos
  linarith

namespace Analysis.Semigroups

open TauCeti.Semigroups

/-! ### Embedded mild solutions on compact time intervals -/

section EmbeddedMildSolutions

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- An `ι`-embedded mild solution of `u'(t) = A u(t) + g(t, u(t))` on `[t₀, t₁]` via a bounded
linear map `ι : Y →L[ℝ] X`: `X` is complete, `u` and `t ↦ g(t, u(t))` are continuous on
`[t₀, t₁]`, and `ι(u(t))` satisfies Duhamel's variation-of-constants identity from `t₀` to `t`. -/
def IsEmbeddedMildSolutionOn (S : StronglyContinuousSemigroup X) (ι : Y →L[ℝ] X)
    (g : ℝ → Y → X) (t₀ t₁ : ℝ) (u : ℝ → Y) : Prop :=
  CompleteSpace X ∧ ContinuousOn u (Set.Icc t₀ t₁) ∧
    ContinuousOn (fun t ↦ g t (u t)) (Set.Icc t₀ t₁) ∧
    ∀ t ∈ Set.Icc t₀ t₁,
      ι (u t) = S.realOperator (t - t₀) (ι (u t₀)) +
        ∫ ξ in Set.Ioc t₀ t, S.realOperator (t - ξ) (g ξ (u ξ))

/-- Equational unfolding of `IsEmbeddedMildSolutionOn`. -/
theorem isEmbeddedMildSolutionOn_def (S : StronglyContinuousSemigroup X) (ι : Y →L[ℝ] X)
    (g : ℝ → Y → X) (t₀ t₁ : ℝ) (u : ℝ → Y) :
    IsEmbeddedMildSolutionOn S ι g t₀ t₁ u =
      (CompleteSpace X ∧ ContinuousOn u (Set.Icc t₀ t₁) ∧
        ContinuousOn (fun t ↦ g t (u t)) (Set.Icc t₀ t₁) ∧
        ∀ t ∈ Set.Icc t₀ t₁,
          ι (u t) = S.realOperator (t - t₀) (ι (u t₀)) +
            ∫ ξ in Set.Ioc t₀ t, S.realOperator (t - ξ) (g ξ (u ξ))) := by
  rw [IsEmbeddedMildSolutionOn]

/-- Logical unfolding of `IsEmbeddedMildSolutionOn`. -/
@[simp, grind =]
theorem isEmbeddedMildSolutionOn_iff {S : StronglyContinuousSemigroup X} {ι : Y →L[ℝ] X}
    {g : ℝ → Y → X} {t₀ t₁ : ℝ} {u : ℝ → Y} :
    IsEmbeddedMildSolutionOn S ι g t₀ t₁ u ↔
      CompleteSpace X ∧ ContinuousOn u (Set.Icc t₀ t₁) ∧
        ContinuousOn (fun t ↦ g t (u t)) (Set.Icc t₀ t₁) ∧
        ∀ t ∈ Set.Icc t₀ t₁,
          ι (u t) = S.realOperator (t - t₀) (ι (u t₀)) +
            ∫ ξ in Set.Ioc t₀ t, S.realOperator (t - ξ) (g ξ (u ξ)) := Iff.rfl

/-- Extracting completeness of `X` from an embedded mild solution witness. -/
theorem IsEmbeddedMildSolutionOn.completeSpace {S : StronglyContinuousSemigroup X} {ι : Y →L[ℝ] X}
    {g : ℝ → Y → X} {t₀ t₁ : ℝ} {u : ℝ → Y} (hu : IsEmbeddedMildSolutionOn S ι g t₀ t₁ u) :
    CompleteSpace X := hu.1

/-- Trajectory continuity on `[t₀, t₁]` of an embedded mild solution. -/
theorem IsEmbeddedMildSolutionOn.continuousOn {S : StronglyContinuousSemigroup X} {ι : Y →L[ℝ] X}
    {g : ℝ → Y → X} {t₀ t₁ : ℝ} {u : ℝ → Y} (hu : IsEmbeddedMildSolutionOn S ι g t₀ t₁ u) :
    ContinuousOn u (Set.Icc t₀ t₁) := hu.2.1

/-- Continuity of `t ↦ g(t, u(t))` on `[t₀, t₁]` for an embedded mild solution. -/
theorem IsEmbeddedMildSolutionOn.continuousOn_forcing {S : StronglyContinuousSemigroup X}
    {ι : Y →L[ℝ] X} {g : ℝ → Y → X} {t₀ t₁ : ℝ} {u : ℝ → Y}
    (hu : IsEmbeddedMildSolutionOn S ι g t₀ t₁ u) :
    ContinuousOn (fun t ↦ g t (u t)) (Set.Icc t₀ t₁) := hu.2.2.1

/-- Variation-of-constants evaluation at `t ∈ [t₀, t₁]` for an embedded mild solution. -/
theorem IsEmbeddedMildSolutionOn.eq_add_integral {S : StronglyContinuousSemigroup X} {ι : Y →L[ℝ] X}
    {g : ℝ → Y → X} {t₀ t₁ : ℝ} {u : ℝ → Y} (hu : IsEmbeddedMildSolutionOn S ι g t₀ t₁ u)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    ι (u t) = S.realOperator (t - t₀) (ι (u t₀)) +
      ∫ ξ in Set.Ioc t₀ t, S.realOperator (t - ξ) (g ξ (u ξ)) := hu.2.2.2 t ht

/-- Restricting an embedded mild solution from `[t₀, t₁]` to a right-shortened interval
`[t₀, t₂]` preserves the variation-of-constants relation. -/
theorem IsEmbeddedMildSolutionOn.mono_right {S : StronglyContinuousSemigroup X} {ι : Y →L[ℝ] X}
    {g : ℝ → Y → X} {t₀ t₁ t₂ : ℝ} {u : ℝ → Y} (hu : IsEmbeddedMildSolutionOn S ι g t₀ t₁ u)
    (ht : t₂ ≤ t₁) : IsEmbeddedMildSolutionOn S ι g t₀ t₂ u :=
  ⟨hu.completeSpace, hu.continuousOn.mono (Icc_subset_Icc_right ht),
    hu.continuousOn_forcing.mono (Icc_subset_Icc_right ht),
    fun _ hs ↦ hu.eq_add_integral (Icc_subset_Icc_right ht hs)⟩

/-- Direct mild solution of `u'(t) = A u(t) + g(t, u(t))` on `[t₀, t₁]` inside `X`, defined as
`IsEmbeddedMildSolutionOn` along `ContinuousLinearMap.id ℝ X`. -/
def IsMildSolutionOn (S : StronglyContinuousSemigroup X) (g : ℝ → X → X) (t₀ t₁ : ℝ)
    (u : ℝ → X) : Prop :=
  IsEmbeddedMildSolutionOn S (ContinuousLinearMap.id ℝ X) g t₀ t₁ u

/-- Equational unfolding of `IsMildSolutionOn`. -/
theorem isMildSolutionOn_def (S : StronglyContinuousSemigroup X) (g : ℝ → X → X) (t₀ t₁ : ℝ)
    (u : ℝ → X) :
    IsMildSolutionOn S g t₀ t₁ u =
      (CompleteSpace X ∧ ContinuousOn u (Set.Icc t₀ t₁) ∧
        ContinuousOn (fun t ↦ g t (u t)) (Set.Icc t₀ t₁) ∧
        ∀ t ∈ Set.Icc t₀ t₁,
          u t = S.realOperator (t - t₀) (u t₀) +
            ∫ ξ in Set.Ioc t₀ t, S.realOperator (t - ξ) (g ξ (u ξ))) := by
  rw [IsMildSolutionOn, isEmbeddedMildSolutionOn_def]
  simp only [ContinuousLinearMap.id_apply]

/-- Logical unfolding of `IsMildSolutionOn`. -/
@[simp, grind =]
theorem isMildSolutionOn_iff {S : StronglyContinuousSemigroup X} {g : ℝ → X → X} {t₀ t₁ : ℝ}
    {u : ℝ → X} :
    IsMildSolutionOn S g t₀ t₁ u ↔
      CompleteSpace X ∧ ContinuousOn u (Set.Icc t₀ t₁) ∧
        ContinuousOn (fun t ↦ g t (u t)) (Set.Icc t₀ t₁) ∧
        ∀ t ∈ Set.Icc t₀ t₁,
          u t = S.realOperator (t - t₀) (u t₀) +
            ∫ ξ in Set.Ioc t₀ t, S.realOperator (t - ξ) (g ξ (u ξ)) := by
  rw [isMildSolutionOn_def]

/-- Viewing a direct mild solution as an embedded mild solution along `id`. -/
theorem IsMildSolutionOn.isEmbeddedMildSolutionOn {S : StronglyContinuousSemigroup X}
    {g : ℝ → X → X} {t₀ t₁ : ℝ} {u : ℝ → X} (hu : IsMildSolutionOn S g t₀ t₁ u) :
    IsEmbeddedMildSolutionOn S (ContinuousLinearMap.id ℝ X) g t₀ t₁ u := hu

/-- Any inhomogeneous mild solution on `[0, ∞)` restricts to a mild solution on `[0, T]` with
time-dependent forcing `fun t _ ↦ f t`. -/
theorem isMildSolutionOn_of_isInhomogeneousMildSolution [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {f : ℝ → X} {x : X} {u : ℝ → X}
    (hu : IsInhomogeneousMildSolution S.generator f x u) (T : ℝ) :
    IsMildSolutionOn S (fun t _ ↦ f t) 0 T u := by
  rw [isMildSolutionOn_iff]
  refine ⟨inferInstance, hu.continuousOn.mono Icc_subset_Ici_self,
    hu.continuousOn_forcing.mono Icc_subset_Ici_self, fun t ht ↦ ?_⟩
  simpa only [sub_zero, hu.apply_zero, S.duhamel_apply] using hu.eq_duhamel ht.1

end EmbeddedMildSolutions

/-! ### Exponentially shifted variation-of-constants formula -/

end Analysis.Semigroups

namespace TauCeti.Semigroups

section ExponentialShiftDuhamel

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Exponentially shifted inhomogeneous mild solution:** for forcing `f` continuous on `[0, ∞)`,
`u := S.duhamelFlow f x` is also an inhomogeneous mild solution for `(S.expShift γ).generator` with
compensated forcing `s ↦ γ • u s + f s`. -/
theorem StronglyContinuousSemigroup.duhamel_isInhomogeneousMildSolution_expShift [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {f : ℝ → X} (hf : ContinuousOn f (Set.Ici 0))
    (x : X) (γ : ℝ) :
    IsInhomogeneousMildSolution (S.expShift γ).generator
      (fun s ↦ γ • S.duhamelFlow f x s + f s) x (S.duhamelFlow f x) := by
  have hm := S.isInhomogeneousMildSolution_duhamel hf x
  have hcont_u : ContinuousOn (S.duhamelFlow f x) (Ici 0) := hm.continuousOn
  have hcont_f : ContinuousOn (fun s ↦ γ • S.duhamelFlow f x s + f s) (Ici 0) :=
    (continuousOn_const.smul hcont_u).add hf
  rw [isInhomogeneousMildSolution_iff]
  refine ⟨inferInstance, hcont_f, hcont_u, hm.apply_zero, fun t ht ↦ ?_⟩
  have hdomS : (∫ s in Ioc 0 t, S.duhamelFlow f x s) ∈ S.generator.domain :=
    hm.integral_mem_domain ht
  have hdom_shift : (∫ s in Ioc 0 t, S.duhamelFlow f x s) ∈ (S.expShift γ).generator.domain := by
    rw [S.generator_expShift γ, LinearPMap.subScalar_domain]
    exact hdomS
  have hu_int : IntegrableOn (S.duhamelFlow f x) (Ioc 0 t) volume :=
    ((hcont_u.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hgu_int : IntegrableOn (fun s ↦ γ • S.duhamelFlow f x s) (Ioc 0 t) volume := hu_int.smul γ
  have hf_int : IntegrableOn f (Ioc 0 t) volume :=
    ((hf.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hmap_shift :
      (S.expShift γ).generator ⟨∫ s in Ioc 0 t, S.duhamelFlow f x s, hdom_shift⟩ =
        S.generator ⟨∫ s in Ioc 0 t, S.duhamelFlow f x s, hdomS⟩ -
          γ • ∫ s in Ioc 0 t, S.duhamelFlow f x s := by
    have hdom_sub : (∫ s in Ioc 0 t, S.duhamelFlow f x s) ∈ (S.generator.subScalar γ).domain := by
      rw [LinearPMap.subScalar_domain]
      exact hdomS
    have hcongr := (LinearPMap.ext_iff.mp (S.generator_expShift γ)).2 (hf := hdom_shift)
      (hg := hdom_sub)
    exact hcongr.trans (LinearPMap.subScalar_apply S.generator γ ⟨_, hdom_sub⟩)
  refine ⟨hdom_shift, ?_⟩
  rw [hmap_shift, hm.map_integral_eq ht, ← integral_smul γ (S.duhamelFlow f x),
    integral_add hgu_int hf_int]
  abel

/-- **Exponentially shifted Duhamel identity on `[0, ∞)`**: shifting `S` by `γ` replaces `f(s)`
by `γ • S.duhamelFlow f x s + f s`. -/
theorem StronglyContinuousSemigroup.duhamel_eq_expShift_duhamel [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {f : ℝ → X} (hf : ContinuousOn f (Set.Ici 0))
    (x : X) (γ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    S.duhamelFlow f x t =
      (S.expShift γ).duhamelFlow (fun s ↦ γ • S.duhamelFlow f x s + f s) x t :=
  (S.duhamel_isInhomogeneousMildSolution_expShift hf x γ).eq_duhamel ht

end ExponentialShiftDuhamel

end TauCeti.Semigroups

namespace Analysis.Semigroups

open TauCeti.Semigroups

section ExponentialShiftEmbedded

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Exponentially shifted variation of constants on `[t₀, t₁]`**: any `ι`-embedded mild solution
for `(S, g)` on `[t₀, t₁]` is also an `ι`-embedded mild solution for
`(S.expShift γ, fun ξ y ↦ γ • ι y + g ξ y)` on `[t₀, t₁]`. -/
theorem IsEmbeddedMildSolutionOn.expShift {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : StronglyContinuousSemigroup X} {ι : Y →L[ℝ] X} {g : ℝ → Y → X} {t₀ t₁ : ℝ} {u : ℝ → Y}
    (hu : IsEmbeddedMildSolutionOn S ι g t₀ t₁ u) (γ : ℝ) :
    IsEmbeddedMildSolutionOn (S.expShift γ) ι (fun ξ y ↦ γ • ι y + g ξ y) t₀ t₁ u := by
  have : CompleteSpace X := hu.completeSpace
  have hcont_shift : ContinuousOn (fun t ↦ γ • ι (u t) + g t (u t)) (Icc t₀ t₁) :=
    (continuousOn_const.smul (ι.continuous.comp_continuousOn hu.continuousOn)).add
      hu.continuousOn_forcing
  refine ⟨hu.completeSpace, hu.continuousOn, hcont_shift, fun t ht ↦ ?_⟩
  set d : ℝ := t₁ - t₀
  have hd : 0 ≤ d := sub_nonneg.mpr (ht.1.trans ht.2)
  let clamp : ℝ → ℝ := fun r ↦ t₀ + max 0 (min r d)
  have hclamp_cont : Continuous clamp :=
    continuous_const.add (continuous_const.max (continuous_id.min continuous_const))
  have hclamp_mem : ∀ r : ℝ, clamp r ∈ Icc t₀ t₁ := fun r ↦ by
    have h0 : 0 ≤ max 0 (min r d) := le_max_left 0 (min r d)
    have hd_le : max 0 (min r d) ≤ d := max_le hd (min_le_right r d)
    exact ⟨by dsimp only [clamp]; linarith, by dsimp only [clamp, d] at hd_le ⊢; linarith⟩
  have hclamp_eq : ∀ {r : ℝ}, r ∈ Icc 0 d → clamp r = t₀ + r := fun {r} hr ↦ by
    simp only [clamp, min_eq_left hr.2, max_eq_right hr.1]
  let w : ℝ → X := fun r ↦ ι (u (clamp r))
  let ftilde : ℝ → X := fun r ↦ g (clamp r) (u (clamp r))
  have hftilde_cont : ContinuousOn ftilde (Ici 0) :=
    hu.continuousOn_forcing.comp hclamp_cont.continuousOn fun r _ ↦ hclamp_mem r
  have hw_eq_duhamel : ∀ r ∈ Icc 0 d, w r = S.duhamelFlow ftilde (ι (u t₀)) r := fun r hr ↦ by
    have htr : t₀ + r ∈ Icc t₀ t₁ := hclamp_eq hr ▸ hclamp_mem r
    have hsol := hu.eq_add_integral htr
    have htr_sub : t₀ + r - t₀ = r := by ring
    have htrans : ∫ ξ in Ioc t₀ (t₀ + r), S.realOperator (t₀ + r - ξ) (g ξ (u ξ)) =
        ∫ s in Ioc 0 r, S.realOperator (r - s) (ftilde s) := by
      rw [← intervalIntegral.integral_of_le (by linarith [hr.1] : t₀ ≤ t₀ + r),
        ← intervalIntegral.integral_of_le hr.1]
      have hcomp := intervalIntegral.integral_comp_add_left
        (fun ξ ↦ S.realOperator (t₀ + r - ξ) (g ξ (u ξ))) t₀ (a := 0) (b := r)
      rw [add_zero] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hsIcc : s ∈ Icc 0 d := by
        rw [uIcc_of_le hr.1] at hs
        exact ⟨hs.1, hs.2.trans hr.2⟩
      have hclamp_s : clamp s = t₀ + s := hclamp_eq hsIcc
      have hsub : t₀ + r - (t₀ + s) = r - s := by ring
      dsimp only [ftilde]
      rw [hclamp_s, hsub]
    dsimp only [w]
    rw [hclamp_eq hr, hsol, htr_sub, htrans, S.duhamel_apply]
  have hs_mem : t - t₀ ∈ Icc 0 d := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 t₀⟩
  have hshift := S.duhamel_eq_expShift_duhamel hftilde_cont (ι (u t₀)) γ hs_mem.1
  rw [← hw_eq_duhamel (t - t₀) hs_mem] at hshift
  have hw_t : w (t - t₀) = ι (u t) := by
    dsimp only [w]
    rw [hclamp_eq hs_mem, add_sub_cancel]
  have hint_back :
      ∫ s in Ioc 0 (t - t₀),
          (S.expShift γ).realOperator (t - t₀ - s)
            (γ • S.duhamelFlow ftilde (ι (u t₀)) s + ftilde s) =
        ∫ ξ in Ioc t₀ t,
          (S.expShift γ).realOperator (t - ξ) (γ • ι (u ξ) + g ξ (u ξ)) := by
    rw [← intervalIntegral.integral_of_le hs_mem.1, ← intervalIntegral.integral_of_le ht.1]
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun ξ ↦ (S.expShift γ).realOperator (t - ξ) (γ • ι (u ξ) + g ξ (u ξ)))
      t₀ (a := 0) (b := t - t₀)
    rw [add_zero, add_sub_cancel] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsIcc : s ∈ Icc 0 d := by
      rw [uIcc_of_le hs_mem.1] at hs
      exact ⟨hs.1, hs.2.trans hs_mem.2⟩
    have hclamp_s : clamp s = t₀ + s := hclamp_eq hsIcc
    have hsub : t - (t₀ + s) = t - t₀ - s := by ring
    rw [← hw_eq_duhamel s hsIcc]
    dsimp only [w, ftilde]
    rw [hclamp_s, hsub]
  rw [hw_t, (S.expShift γ).duhamel_apply, hint_back] at hshift
  exact hshift

end ExponentialShiftEmbedded

/-! ### Shifted cone positivity, positive-part bounds, and integral Grönwall inequality -/

end Analysis.Semigroups

namespace TauCeti.Semigroups

section PositiveShift

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [PartialOrder X] [PosSMulMono ℝ X]

/-- Exponential shifting preserves semigroup positivity for every shift parameter `γ : ℝ`. -/
theorem StronglyContinuousSemigroup.IsPositive.expShift
    {S : StronglyContinuousSemigroup X} (hS : S.IsPositive) (γ : ℝ) :
    (S.expShift γ).IsPositive := by
  intro t x hx
  rw [StronglyContinuousSemigroup.expShift_apply_apply]
  exact smul_nonneg (Real.exp_pos _).le (hS.apply_nonneg t hx)

/-- Semigroup positivity is invariant under arbitrary exponential shifts. -/
theorem StronglyContinuousSemigroup.isPositive_expShift_iff
    (S : StronglyContinuousSemigroup X) (γ : ℝ) :
    (S.expShift γ).IsPositive ↔ S.IsPositive :=
  ⟨fun h ↦ by simpa using h.expShift (-γ), fun h ↦ h.expShift γ⟩

end PositiveShift

section ClosedConeDuhamel

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]

/-- On an ordered real Banach space with a norm-closed positive cone, Duhamel's operator
preserves nonnegativity of initial states and continuous forcing terms. -/
theorem StronglyContinuousSemigroup.IsPositive.duhamel_nonneg
    {S : StronglyContinuousSemigroup X} (hclosed : IsClosed {x : X | 0 ≤ x})
    (hS : S.IsPositive) {f : ℝ → X} (hf : ContinuousOn f (Set.Ici 0))
    (hf_nonneg : ∀ s ∈ Set.Ici 0, 0 ≤ f s) {x : X} (hx : 0 ≤ x) (t : ℝ) :
    0 ≤ S.duhamelFlow f x t := by
  rcases le_or_gt t 0 with ht | ht
  · rwa [S.duhamelFlow_of_nonpos f x ht]
  · rw [S.duhamel_apply]
    have hcont : ContinuousOn (fun s ↦ S.realOperator (t - s) (f s)) (Icc 0 t) :=
      S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
        (hf.mono Icc_subset_Ici_self)
    have hint : IntegrableOn (fun s ↦ S.realOperator (t - s) (f s)) (Ioc 0 t) volume :=
      (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    refine add_nonneg (hS.realOperator_nonneg t hx)
      (setIntegral_nonneg_of_isClosed_nonneg hclosed measurableSet_Ioc hint fun s hs ↦ ?_)
    exact hS.realOperator_nonneg (t - s) (hf_nonneg s hs.1.le)

end ClosedConeDuhamel

end TauCeti.Semigroups

namespace Analysis.Semigroups

open TauCeti.Semigroups

section ClosedConeDuhamel

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]

/-- Resolvent-positivity form of `IsPositive.duhamel_nonneg`: if `{x : X | 0 ≤ x}` is closed and
`R(μ, A)` preserves nonnegativity for all `μ > ω` above a growth exponent `ω`, then Duhamel's
formula preserves nonnegativity. -/
theorem duhamel_nonneg_of_resolvent_nonneg {S : StronglyContinuousSemigroup X}
    (hclosed : IsClosed {x : X | 0 ≤ x}) {ω M : ℝ} (hb : S.HasGrowthBound ω M)
    (hres : ∀ μ : ℝ, ω < μ → ∀ x : X, 0 ≤ x → 0 ≤ S.generator.resolvent μ x)
    {f : ℝ → X} (hf : ContinuousOn f (Set.Ici 0)) (hf_nonneg : ∀ s ∈ Set.Ici 0, 0 ≤ f s)
    {x : X} (hx : 0 ≤ x) (t : ℝ) :
    0 ≤ S.duhamelFlow f x t :=
  (S.isPositive_of_resolvent_nonneg hclosed hb hres).duhamel_nonneg hclosed hf hf_nonneg hx t

omit [CompleteSpace X] in
/-- Embedded mild solutions governed by a positive semigroup and nonnegative forcing preserve
nonnegativity from `t₀` to `[t₀, t₁]` along any order-reflecting bounded linear map `ι`. -/
theorem IsEmbeddedMildSolutionOn.nonneg_of_isPositive {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [PartialOrder Y]
    {S : StronglyContinuousSemigroup X} (hclosed : IsClosed {x : X | 0 ≤ x})
    (hS : S.IsPositive) {ι : Y →L[ℝ] X} (hι : ∀ y : Y, 0 ≤ y ↔ 0 ≤ ι y)
    {g : ℝ → Y → X} {t₀ t₁ : ℝ} {u : ℝ → Y} (hu : IsEmbeddedMildSolutionOn S ι g t₀ t₁ u)
    (hu₀ : 0 ≤ u t₀) (hg : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ g t (u t)) :
    ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ u t := by
  have : CompleteSpace X := hu.completeSpace
  intro t ht
  rw [hι, hu.eq_add_integral ht]
  have hcont : ContinuousOn (fun ξ ↦ S.realOperator (t - ξ) (g ξ (u ξ))) (Icc t₀ t₁) :=
    S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      hu.continuousOn_forcing
  have hint := integrableOn_Ioc_of_continuousOn_Icc ht hcont
  refine add_nonneg (hS.realOperator_nonneg (t - t₀) ((hι (u t₀)).mp hu₀))
    (setIntegral_nonneg_of_isClosed_nonneg hclosed measurableSet_Ioc hint fun ξ hξ ↦ ?_)
  exact hS.realOperator_nonneg (t - ξ) (hg ξ ⟨hξ.1.le, hξ.2.trans ht.2⟩)

end ClosedConeDuhamel

section PositivePartLipschitz

variable {X : Type*} [NormedAddCommGroup X] [Lattice X] [HasSolidNorm X] [IsOrderedAddMonoid X]

/-- **Banach-lattice positive-part Lipschitz bound:** if `F : X → X` is monotone and `K`-Lipschitz
(`K ≥ 0`) on a subset `B ⊆ X` containing `x`, `y`, and `x ⊔ y`, then
`‖(F x - F y)⁺‖ ≤ K * ‖(x - y)⁺‖`. -/
theorem norm_posPart_sub_le_of_monotoneOn {F : X → X} {B : Set X} {x y : X}
    (hxB : x ∈ B) (hyB : y ∈ B) (hsupB : x ⊔ y ∈ B) {K : ℝ}
    (hmono : MonotoneOn F B) (hLip : ∀ a ∈ B, ∀ b ∈ B, ‖F a - F b‖ ≤ K * ‖a - b‖) :
    ‖(F x - F y)⁺‖ ≤ K * ‖(x - y)⁺‖ := by
  have hpos_le : (F x - F y)⁺ ≤ F (x ⊔ y) - F y :=
    sup_le (sub_le_sub_right (hmono hxB hsupB le_sup_left) (F y))
      (sub_nonneg.mpr (hmono hyB hsupB le_sup_right))
  have hnorm_le : ‖(F x - F y)⁺‖ ≤ ‖F (x ⊔ y) - F y‖ := by
    refine HasSolidNorm.solid ?_
    rwa [abs_of_nonneg (posPart_nonneg _),
      abs_of_nonneg (sub_nonneg.mpr (hmono hyB hsupB le_sup_right))]
  have hsub_sup : (x ⊔ y) - y = (x - y)⁺ := by
    refine le_antisymm ?_ ?_
    · rw [sub_le_iff_le_add]
      exact sup_le (sub_le_iff_le_add.mp (le_posPart (x - y)))
        (le_add_of_nonneg_left (posPart_nonneg _))
    · exact sup_le (sub_le_sub_right le_sup_left y) (sub_nonneg.mpr le_sup_right)
  exact hnorm_le.trans ((hLip (x ⊔ y) hsupB y hyB).trans_eq (by rw [hsub_sup]))

end PositivePartLipschitz

section IntegralGronwall

/-- **Integral Grönwall inequality:** if `φ : ℝ → ℝ` is continuous and nonnegative on `[a, b]` and
satisfies `φ t ≤ C * ∫ s in Ioc a t, φ s` for some `C ≥ 0` and all `t ∈ [a, b]`, then `φ t = 0` on
`[a, b]`. -/
theorem eq_zero_of_le_mul_setIntegral_Ioc {φ : ℝ → ℝ} {a b C : ℝ} (hC : 0 ≤ C)
    (hcont : ContinuousOn φ (Set.Icc a b)) (hnn : ∀ t ∈ Set.Icc a b, 0 ≤ φ t)
    (hle : ∀ t ∈ Set.Icc a b, φ t ≤ C * ∫ s in Set.Ioc a t, φ s) :
    ∀ t ∈ Set.Icc a b, φ t = 0 := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  let I : ℝ → ℝ := fun r ↦ ∫ s in a..r, φ s
  let J : ℝ → ℝ := fun r ↦ Real.exp (-C * (r - a)) * I r
  have hint_ab : IntegrableOn φ (uIcc a b) volume := by
    rw [uIcc_of_le hab]
    exact hcont.integrableOn_compact isCompact_Icc
  have hI_cont : ContinuousOn I (Icc a b) := by
    simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hint_ab
  have hJ_cont : ContinuousOn J (Icc a b) :=
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn).mul hI_cont
  have hJ_deriv : ∀ r ∈ interior (Icc a b),
      HasDerivWithinAt J
        (Real.exp (-C * (r - a)) * (φ r - C * I r)) (interior (Icc a b)) r := by
    intro r hr
    rw [interior_Icc] at hr
    have hrIcc : r ∈ Icc a b := Ioo_subset_Icc_self hr
    have hiiv : IntervalIntegrable φ volume a r := by
      have hsub : uIcc a r ⊆ Icc a b := by
        rw [uIcc_of_le hr.1.le]
        exact Icc_subset_Icc_right hr.2.le
      exact (hcont.mono hsub).integrableOn_compact isCompact_Icc |>.intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter φ (𝓝 r) :=
      (hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr
    have hr_contAt : ContinuousAt φ r :=
      (hcont r hrIcc).continuousAt (Icc_mem_nhds hr.1 hr.2)
    have hI_d : HasDerivAt I (φ r) r :=
      intervalIntegral.integral_hasDerivAt_right hiiv hmeas hr_contAt
    have hexp_d : HasDerivAt (fun x ↦ Real.exp (-C * (x - a)))
        (Real.exp (-C * (r - a)) * (-C)) r := by
      have hlin : HasDerivAt (fun x ↦ -C * (x - a)) (-C) r := by
        simpa using ((hasDerivAt_id r).sub_const a).const_mul (-C)
      exact hlin.exp
    have hmul_d : HasDerivAt J
        (Real.exp (-C * (r - a)) * (-C) * I r + Real.exp (-C * (r - a)) * φ r) r :=
      hexp_d.mul hI_d
    have hmul_eq :
        Real.exp (-C * (r - a)) * (-C) * I r + Real.exp (-C * (r - a)) * φ r =
          Real.exp (-C * (r - a)) * (φ r - C * I r) := by ring
    exact (hmul_eq ▸ hmul_d).hasDerivWithinAt
  have hJ_nonpos : ∀ r ∈ interior (Icc a b),
      Real.exp (-C * (r - a)) * (φ r - C * I r) ≤ 0 := by
    intro r hr
    rw [interior_Icc] at hr
    have hrIcc : r ∈ Icc a b := Ioo_subset_Icc_self hr
    have hI_eq : I r = ∫ s in Ioc a r, φ s := intervalIntegral.integral_of_le hr.1.le
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    rw [hI_eq]
    exact sub_nonpos.mpr (hle r hrIcc)
  have hJ_anti : AntitoneOn J (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hJ_cont hJ_deriv hJ_nonpos
  have hJa : J a = 0 := by simp [J, I]
  have hJt : J t ≤ 0 := hJa ▸ hJ_anti ⟨le_rfl, hab⟩ ht ht.1
  have hIt : I t ≤ 0 := nonpos_of_mul_nonpos_right hJt (Real.exp_pos _)
  have hIt_eq : ∫ s in Ioc a t, φ s ≤ 0 := by
    rwa [← intervalIntegral.integral_of_le ht.1]
  have hφt_le : φ t ≤ 0 := (hle t ht).trans (mul_nonpos_of_nonneg_of_nonpos hC hIt_eq)
  exact le_antisymm hφt_le (hnn t ht)

end IntegralGronwall

/-! ### Carvalho–Langa–Robinson Banach-lattice monotone comparison theorem -/

section MonotoneComparison

section GeneralLattice

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [HasSolidNorm X]
  [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [PartialOrder Y]

omit [NormedSpace ℝ X] [PosSMulMono ℝ X] in
private lemma norm_posPart_le_of_nonneg_le {a b : X} (hb : 0 ≤ b) (hab : a ≤ b) :
    ‖a⁺‖ ≤ ‖b‖ := by
  have hpos : a⁺ ≤ b := sup_le hab hb
  refine HasSolidNorm.solid ?_
  rwa [abs_of_nonneg (posPart_nonneg a), abs_of_nonneg hb]

private lemma le_of_isEmbeddedMildSolutionOn_pointwise_sandwich
    {S : StronglyContinuousSemigroup X} (hS : S.IsPositive)
    {ι : Y →L[ℝ] X} (hι : ∀ y₁ y₂ : Y, y₁ ≤ y₂ ↔ ι y₁ ≤ ι y₂)
    {g ℓ h : ℝ → Y → X} {t₀ t₁ : ℝ} {u v : ℝ → Y}
    (hu : IsEmbeddedMildSolutionOn S ι g t₀ t₁ u)
    (hv : IsEmbeddedMildSolutionOn S ι ℓ t₀ t₁ v)
    (ht₀ : v t₀ ≤ u t₀) (γ : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hsandwich : ∀ ξ ∈ Set.Icc t₀ t₁,
      γ • ι (v ξ) + ℓ ξ (v ξ) ≤ h ξ (v ξ) ∧ h ξ (u ξ) ≤ γ • ι (u ξ) + g ξ (u ξ))
    (hlip : ∀ ξ ∈ Set.Icc t₀ t₁, ‖(h ξ (v ξ) - h ξ (u ξ))⁺‖ ≤ L * ‖(ι (v ξ) - ι (u ξ))⁺‖) :
    ∀ t ∈ Set.Icc t₀ t₁, v t ≤ u t := by
  have : CompleteSpace X := hu.completeSpace
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let Sγ := S.expShift γ
  have hSγ_pos : Sγ.IsPositive := hS.expShift γ
  have hbγ : Sγ.HasGrowthBound (ω - γ) M := hb.expShift
  set ωγ : ℝ := ω - γ
  have hu_shift := hu.expShift γ
  have hv_shift := hv.expShift γ
  let F : ℝ → X := fun ξ ↦ (γ • ι (v ξ) + ℓ ξ (v ξ)) - (γ • ι (u ξ) + g ξ (u ξ))
  have hF_cont : ContinuousOn F (Icc t₀ t₁) :=
    hv_shift.continuousOn_forcing.sub hu_shift.continuousOn_forcing
  have hF_pos_cont : ContinuousOn (fun ξ ↦ (F ξ)⁺) (Icc t₀ t₁) :=
    continuous_posPart.comp_continuousOn hF_cont
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-ωγ * t) * ‖(ι (v t) - ι (u t))⁺‖
  have hφ_cont : ContinuousOn φ (Icc t₀ t₁) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((continuous_posPart.comp_continuousOn
        ((ι.continuous.comp_continuousOn hv.continuousOn).sub
          (ι.continuous.comp_continuousOn hu.continuousOn))).norm)
  have hφ_nn : ∀ t ∈ Icc t₀ t₁, 0 ≤ φ t := fun t _ ↦
    mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hφ_gronwall : ∀ t ∈ Icc t₀ t₁, φ t ≤ (M * L) * ∫ ξ in Ioc t₀ t, φ ξ := by
    intro t ht
    have hdiff_eq : ι (v t) - ι (u t) =
        Sγ.realOperator (t - t₀) (ι (v t₀) - ι (u t₀)) +
          ∫ ξ in Ioc t₀ t, Sγ.realOperator (t - ξ) (F ξ) := by
      have hint_v := integrableOn_Ioc_of_continuousOn_Icc ht
        (Sγ.continuousOn_realOperator_apply
          ((continuous_const (y := t)).sub continuous_id).continuousOn
          hv_shift.continuousOn_forcing)
      have hint_u := integrableOn_Ioc_of_continuousOn_Icc ht
        (Sγ.continuousOn_realOperator_apply
          ((continuous_const (y := t)).sub continuous_id).continuousOn
          hu_shift.continuousOn_forcing)
      rw [hv_shift.eq_add_integral ht, hu_shift.eq_add_integral ht]
      have hsub_hom :
          Sγ.realOperator (t - t₀) (ι (v t₀)) - Sγ.realOperator (t - t₀) (ι (u t₀)) =
            Sγ.realOperator (t - t₀) (ι (v t₀) - ι (u t₀)) := by
        rw [map_sub]
      have hsub_int :
          (∫ ξ in Ioc t₀ t, Sγ.realOperator (t - ξ) (γ • ι (v ξ) + ℓ ξ (v ξ))) -
              (∫ ξ in Ioc t₀ t, Sγ.realOperator (t - ξ) (γ • ι (u ξ) + g ξ (u ξ))) =
            ∫ ξ in Ioc t₀ t, Sγ.realOperator (t - ξ) (F ξ) := by
        dsimp only [Pi.sub_apply, id_eq] at hint_v hint_u
        rw [← integral_sub hint_v hint_u]
        refine setIntegral_congr_fun measurableSet_Ioc fun ξ _ ↦ ?_
        rw [← map_sub]
      calc (Sγ.realOperator (t - t₀) (ι (v t₀)) +
              (∫ ξ in Ioc t₀ t, Sγ.realOperator (t - ξ) (γ • ι (v ξ) + ℓ ξ (v ξ)))) -
              (Sγ.realOperator (t - t₀) (ι (u t₀)) +
                ∫ ξ in Ioc t₀ t, Sγ.realOperator (t - ξ) (γ • ι (u ξ) + g ξ (u ξ)))
          = (Sγ.realOperator (t - t₀) (ι (v t₀)) - Sγ.realOperator (t - t₀) (ι (u t₀))) +
              ((∫ ξ in Ioc t₀ t, Sγ.realOperator (t - ξ) (γ • ι (v ξ) + ℓ ξ (v ξ))) -
                ∫ ξ in Ioc t₀ t, Sγ.realOperator (t - ξ) (γ • ι (u ξ) + g ξ (u ξ))) := by abel
        _ = Sγ.realOperator (t - t₀) (ι (v t₀) - ι (u t₀)) +
              ∫ ξ in Ioc t₀ t, Sγ.realOperator (t - ξ) (F ξ) := by
            rw [hsub_hom, hsub_int]
    have hhom_nonpos : Sγ.realOperator (t - t₀) (ι (v t₀) - ι (u t₀)) ≤ 0 := by
      have hneg_nonneg : 0 ≤ Sγ.realOperator (t - t₀) (ι (u t₀) - ι (v t₀)) :=
        hSγ_pos.realOperator_nonneg (t - t₀) (sub_nonneg.mpr ((hι (v t₀) (u t₀)).mp ht₀))
      rwa [← neg_sub (ι (v t₀)) (ι (u t₀)), map_neg, neg_nonneg] at hneg_nonneg
    have hF_int : IntegrableOn (fun ξ ↦ Sγ.realOperator (t - ξ) (F ξ)) (Ioc t₀ t) volume :=
      integrableOn_Ioc_of_continuousOn_Icc ht
        (Sγ.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
          hF_cont)
    have hFp_int : IntegrableOn (fun ξ ↦ Sγ.realOperator (t - ξ) (F ξ)⁺) (Ioc t₀ t) volume :=
      integrableOn_Ioc_of_continuousOn_Icc ht
        (Sγ.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
          hF_pos_cont)
    have hdiff_le : ι (v t) - ι (u t) ≤ ∫ ξ in Ioc t₀ t, Sγ.realOperator (t - ξ) (F ξ)⁺ := by
      have h1 : ι (v t) - ι (u t) ≤ ∫ ξ in Ioc t₀ t, Sγ.realOperator (t - ξ) (F ξ) := by
        rw [hdiff_eq]
        exact add_le_of_nonpos_left hhom_nonpos
      have h2 :
          ∫ ξ in Ioc t₀ t, Sγ.realOperator (t - ξ) (F ξ) ≤
            ∫ ξ in Ioc t₀ t, Sγ.realOperator (t - ξ) (F ξ)⁺ := by
        rw [← sub_nonneg, ← integral_sub hFp_int hF_int]
        refine setIntegral_nonneg_of_isClosed_nonneg isClosed_Ici measurableSet_Ioc
          (hFp_int.sub hF_int) fun ξ _ ↦ ?_
        rw [← map_sub]
        exact hSγ_pos.realOperator_nonneg (t - ξ) (sub_nonneg.mpr (le_posPart (F ξ)))
      exact h1.trans h2
    have hint_nonneg : 0 ≤ ∫ ξ in Ioc t₀ t, Sγ.realOperator (t - ξ) (F ξ)⁺ :=
      setIntegral_nonneg_of_isClosed_nonneg isClosed_Ici measurableSet_Ioc hFp_int fun ξ _ ↦
        hSγ_pos.realOperator_nonneg (t - ξ) (posPart_nonneg _)
    have hnorm_pos_le :
        ‖(ι (v t) - ι (u t))⁺‖ ≤ ‖∫ ξ in Ioc t₀ t, Sγ.realOperator (t - ξ) (F ξ)⁺‖ :=
      norm_posPart_le_of_nonneg_le hint_nonneg hdiff_le
    have hpt_bound : ∀ ξ ∈ Ioc t₀ t,
        ‖Sγ.realOperator (t - ξ) (F ξ)⁺‖ ≤
          M * L * (Real.exp (ωγ * (t - ξ)) * ‖(ι (v ξ) - ι (u ξ))⁺‖) := by
      intro ξ hξ
      have hξIcc : ξ ∈ Icc t₀ t₁ := ⟨hξ.1.le, hξ.2.trans ht.2⟩
      have hF_sand : (F ξ)⁺ ≤ (h ξ (v ξ) - h ξ (u ξ))⁺ := by
        have hs := hsandwich ξ hξIcc
        exact sup_le ((sub_le_sub hs.1 hs.2).trans (le_posPart _)) (posPart_nonneg _)
      have hF_norm : ‖(F ξ)⁺‖ ≤ L * ‖(ι (v ξ) - ι (u ξ))⁺‖ := by
        have hsol : ‖(F ξ)⁺‖ ≤ ‖(h ξ (v ξ) - h ξ (u ξ))⁺‖ :=
          norm_posPart_le_of_nonneg_le (posPart_nonneg _)
            ((hsandwich ξ hξIcc |> fun hs ↦ (sub_le_sub hs.1 hs.2).trans (le_posPart _)))
        exact hsol.trans (hlip ξ hξIcc)
      calc ‖Sγ.realOperator (t - ξ) (F ξ)⁺‖
          ≤ ‖Sγ.realOperator (t - ξ)‖ * ‖(F ξ)⁺‖ := (Sγ.realOperator (t - ξ)).le_opNorm _
        _ ≤ (M * Real.exp (ωγ * (t - ξ))) * (L * ‖(ι (v ξ) - ι (u ξ))⁺‖) :=
            mul_le_mul (hbγ.bound (t - ξ) (sub_nonneg.mpr hξ.2)) hF_norm
              (norm_nonneg _) (mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_pos _).le)
        _ = M * L * (Real.exp (ωγ * (t - ξ)) * ‖(ι (v ξ) - ι (u ξ))⁺‖) := by ring
    have hrhs_int : IntegrableOn
        (fun ξ ↦ M * L * (Real.exp (ωγ * (t - ξ)) * ‖(ι (v ξ) - ι (u ξ))⁺‖))
        (Ioc t₀ t) volume :=
      integrableOn_Ioc_of_continuousOn_Icc ht <| continuousOn_const.mul <|
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).mul
          ((continuous_posPart.comp_continuousOn
            ((ι.continuous.comp_continuousOn hv.continuousOn).sub
              (ι.continuous.comp_continuousOn hu.continuousOn))).norm)
    have hnorm_int_le :
        ‖∫ ξ in Ioc t₀ t, Sγ.realOperator (t - ξ) (F ξ)⁺‖ ≤
          M * L * ∫ ξ in Ioc t₀ t, Real.exp (ωγ * (t - ξ)) * ‖(ι (v ξ) - ι (u ξ))⁺‖ := by
      calc ‖∫ ξ in Ioc t₀ t, Sγ.realOperator (t - ξ) (F ξ)⁺‖
          ≤ ∫ ξ in Ioc t₀ t, ‖Sγ.realOperator (t - ξ) (F ξ)⁺‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ ξ in Ioc t₀ t,
              M * L * (Real.exp (ωγ * (t - ξ)) * ‖(ι (v ξ) - ι (u ξ))⁺‖) :=
            setIntegral_mono_on hFp_int.norm hrhs_int measurableSet_Ioc hpt_bound
        _ = M * L * ∫ ξ in Ioc t₀ t, Real.exp (ωγ * (t - ξ)) * ‖(ι (v ξ) - ι (u ξ))⁺‖ :=
            integral_const_mul _ _
    have hmul_exp := mul_le_mul_of_nonneg_left (hnorm_pos_le.trans hnorm_int_le)
      (Real.exp_pos (-ωγ * t)).le
    have hleft : φ t = Real.exp (-ωγ * t) * ‖(ι (v t) - ι (u t))⁺‖ := rfl
    have hint_φ :
        Real.exp (-ωγ * t) *
            (M * L * ∫ ξ in Ioc t₀ t, Real.exp (ωγ * (t - ξ)) * ‖(ι (v ξ) - ι (u ξ))⁺‖) =
          (M * L) * ∫ ξ in Ioc t₀ t, φ ξ := by
      rw [← mul_left_comm, ← integral_const_mul]
      refine congrArg ((M * L) * ·) ?_
      refine setIntegral_congr_fun measurableSet_Ioc fun ξ _ ↦ ?_
      have hexp_eq : Real.exp (-ωγ * t) * Real.exp (ωγ * (t - ξ)) = Real.exp (-ωγ * ξ) := by
        rw [← Real.exp_add]
        congr 1
        ring
      dsimp only [φ]
      rw [← mul_assoc, hexp_eq]
    exact hleft ▸ hmul_exp.trans_eq hint_φ
  have hML : 0 ≤ M * L := mul_nonneg (zero_le_one.trans hb.one_le) hL
  have hφ_zero := eq_zero_of_le_mul_setIntegral_Ioc hML hφ_cont hφ_nn hφ_gronwall
  intro t ht
  have hnorm0 : ‖(ι (v t) - ι (u t))⁺‖ = 0 := by
    have h := hφ_zero t ht
    dsimp only [φ] at h
    exact (mul_eq_zero.mp h).resolve_left (Real.exp_pos _).ne'
  rw [hι, ← sub_nonpos, ← posPart_eq_zero, ← norm_eq_zero]
  exact hnorm0

/-- **Carvalho–Langa–Robinson Banach-lattice sandwich comparison theorem:** let `S` be a positive
strongly continuous semigroup on a real Banach lattice `X`, `ι : Y →L[ℝ] X` an order-preserving
and order-reflecting bounded linear map from a partially ordered normed space `Y`, and `u, v`
`ι`-embedded mild solutions on `[t₀, t₁]` staying inside `B₀ ⊆ Y` with `v t₀ ≤ u t₀`. If there
exist `γ : ℝ`, `L ≥ 0`, and `h : ℝ → Y → X` such that `γ • ι y + ℓ t y ≤ h t y ≤ γ • ι y + g t y`
and `‖(h t y₁ - h t y₂)⁺‖ ≤ L * ‖(ι y₁ - ι y₂)⁺‖` on `[t₀, t₁] × B₀`, then `v t ≤ u t` on
`[t₀, t₁]`. -/
theorem le_of_isEmbeddedMildSolutionOn_sandwich
    {S : StronglyContinuousSemigroup X} (hS : S.IsPositive)
    {ι : Y →L[ℝ] X} (hι : ∀ y₁ y₂ : Y, y₁ ≤ y₂ ↔ ι y₁ ≤ ι y₂)
    {g ℓ h : ℝ → Y → X} {t₀ t₁ : ℝ} {B₀ : Set Y} {u v : ℝ → Y}
    (hu : IsEmbeddedMildSolutionOn S ι g t₀ t₁ u)
    (hv : IsEmbeddedMildSolutionOn S ι ℓ t₀ t₁ v)
    (huB : ∀ t ∈ Set.Icc t₀ t₁, u t ∈ B₀)
    (hvB : ∀ t ∈ Set.Icc t₀ t₁, v t ∈ B₀)
    (ht₀ : v t₀ ≤ u t₀) (γ : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hsandwich : ∀ t ∈ Set.Icc t₀ t₁, ∀ y ∈ B₀,
      γ • ι y + ℓ t y ≤ h t y ∧ h t y ≤ γ • ι y + g t y)
    (hlip : ∀ t ∈ Set.Icc t₀ t₁, ∀ y₁ ∈ B₀, ∀ y₂ ∈ B₀,
      ‖(h t y₁ - h t y₂)⁺‖ ≤ L * ‖(ι y₁ - ι y₂)⁺‖) :
    ∀ t ∈ Set.Icc t₀ t₁, v t ≤ u t :=
  le_of_isEmbeddedMildSolutionOn_pointwise_sandwich hS hι hu hv ht₀ γ hL
    (fun ξ hξ ↦ ⟨(hsandwich ξ hξ (v ξ) (hvB ξ hξ)).1, (hsandwich ξ hξ (u ξ) (huB ξ hξ)).2⟩)
    (fun ξ hξ ↦ hlip ξ hξ (v ξ) (hvB ξ hξ) (u ξ) (huB ξ hξ))

/-- **Resolvent-positivity form of the Carvalho–Langa–Robinson sandwich comparison theorem:**
replaces `S.IsPositive` by positivity of `S.generator.resolvent μ` for all `μ > ω` above a growth
exponent `ω` of `S`. -/
theorem le_of_isEmbeddedMildSolutionOn_sandwich_of_resolvent_nonneg [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {ω M : ℝ} (hb : S.HasGrowthBound ω M)
    (hres : ∀ μ : ℝ, ω < μ → ∀ x : X, 0 ≤ x → 0 ≤ S.generator.resolvent μ x)
    {ι : Y →L[ℝ] X} (hι : ∀ y₁ y₂ : Y, y₁ ≤ y₂ ↔ ι y₁ ≤ ι y₂)
    {g ℓ h : ℝ → Y → X} {t₀ t₁ : ℝ} {B₀ : Set Y} {u v : ℝ → Y}
    (hu : IsEmbeddedMildSolutionOn S ι g t₀ t₁ u)
    (hv : IsEmbeddedMildSolutionOn S ι ℓ t₀ t₁ v)
    (huB : ∀ t ∈ Set.Icc t₀ t₁, u t ∈ B₀)
    (hvB : ∀ t ∈ Set.Icc t₀ t₁, v t ∈ B₀)
    (ht₀ : v t₀ ≤ u t₀) (γ : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hsandwich : ∀ t ∈ Set.Icc t₀ t₁, ∀ y ∈ B₀,
      γ • ι y + ℓ t y ≤ h t y ∧ h t y ≤ γ • ι y + g t y)
    (hlip : ∀ t ∈ Set.Icc t₀ t₁, ∀ y₁ ∈ B₀, ∀ y₂ ∈ B₀,
      ‖(h t y₁ - h t y₂)⁺‖ ≤ L * ‖(ι y₁ - ι y₂)⁺‖) :
    ∀ t ∈ Set.Icc t₀ t₁, v t ≤ u t :=
  le_of_isEmbeddedMildSolutionOn_sandwich
    (S.isPositive_of_resolvent_nonneg isClosed_Ici hb hres)
    hι hu hv huB hvB ht₀ γ hL hsandwich hlip

/-- **Quasimonotone same-reaction comparison:** order preservation of `ι`-embedded mild solutions
for a common reaction `g` whose shift `y ↦ γ • ι y + g t y` is positive-part `L`-Lipschitz on
`B₀`. -/
theorem le_of_isEmbeddedMildSolutionOn_quasimonotone
    {S : StronglyContinuousSemigroup X} (hS : S.IsPositive)
    {ι : Y →L[ℝ] X} (hι : ∀ y₁ y₂ : Y, y₁ ≤ y₂ ↔ ι y₁ ≤ ι y₂)
    {g : ℝ → Y → X} {t₀ t₁ : ℝ} {B₀ : Set Y} {u v : ℝ → Y}
    (hu : IsEmbeddedMildSolutionOn S ι g t₀ t₁ u)
    (hv : IsEmbeddedMildSolutionOn S ι g t₀ t₁ v)
    (huB : ∀ t ∈ Set.Icc t₀ t₁, u t ∈ B₀)
    (hvB : ∀ t ∈ Set.Icc t₀ t₁, v t ∈ B₀)
    (ht₀ : v t₀ ≤ u t₀) (γ : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Set.Icc t₀ t₁, ∀ y₁ ∈ B₀, ∀ y₂ ∈ B₀,
      ‖((γ • ι y₁ + g t y₁) - (γ • ι y₂ + g t y₂))⁺‖ ≤ L * ‖(ι y₁ - ι y₂)⁺‖) :
    ∀ t ∈ Set.Icc t₀ t₁, v t ≤ u t :=
  le_of_isEmbeddedMildSolutionOn_sandwich hS hι (h := fun t y ↦ γ • ι y + g t y) hu hv huB hvB
    ht₀ γ hL (fun _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩) hlip

/-- **Ordered-reaction comparison under upper shifted quasimonotonicity:** if `ℓ ≤ g` on
`[t₀, t₁] × B₀` and `y ↦ γ • ι y + g t y` is positive-part `L`-Lipschitz on `B₀`, then `v ≤ u`
on `[t₀, t₁]`. -/
theorem le_of_isEmbeddedMildSolutionOn_ordered_reaction
    {S : StronglyContinuousSemigroup X} (hS : S.IsPositive)
    {ι : Y →L[ℝ] X} (hι : ∀ y₁ y₂ : Y, y₁ ≤ y₂ ↔ ι y₁ ≤ ι y₂)
    {g ℓ : ℝ → Y → X} {t₀ t₁ : ℝ} {B₀ : Set Y} {u v : ℝ → Y}
    (hu : IsEmbeddedMildSolutionOn S ι g t₀ t₁ u)
    (hv : IsEmbeddedMildSolutionOn S ι ℓ t₀ t₁ v)
    (huB : ∀ t ∈ Set.Icc t₀ t₁, u t ∈ B₀)
    (hvB : ∀ t ∈ Set.Icc t₀ t₁, v t ∈ B₀)
    (ht₀ : v t₀ ≤ u t₀)
    (hle : ∀ t ∈ Set.Icc t₀ t₁, ∀ y ∈ B₀, ℓ t y ≤ g t y)
    (γ : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Set.Icc t₀ t₁, ∀ y₁ ∈ B₀, ∀ y₂ ∈ B₀,
      ‖((γ • ι y₁ + g t y₁) - (γ • ι y₂ + g t y₂))⁺‖ ≤ L * ‖(ι y₁ - ι y₂)⁺‖) :
    ∀ t ∈ Set.Icc t₀ t₁, v t ≤ u t :=
  le_of_isEmbeddedMildSolutionOn_sandwich hS hι (h := fun t y ↦ γ • ι y + g t y) hu hv huB hvB
    ht₀ γ hL (fun t ht y hy ↦ ⟨add_le_add le_rfl (hle t ht y hy), le_rfl⟩) hlip

/-- **Ordered-reaction comparison under lower shifted quasimonotonicity:** if `ℓ ≤ g` on
`[t₀, t₁] × B₀` and `y ↦ γ • ι y + ℓ t y` is positive-part `L`-Lipschitz on `B₀`, then `v ≤ u`
on `[t₀, t₁]`. -/
theorem le_of_isEmbeddedMildSolutionOn_ordered_reaction_left
    {S : StronglyContinuousSemigroup X} (hS : S.IsPositive)
    {ι : Y →L[ℝ] X} (hι : ∀ y₁ y₂ : Y, y₁ ≤ y₂ ↔ ι y₁ ≤ ι y₂)
    {g ℓ : ℝ → Y → X} {t₀ t₁ : ℝ} {B₀ : Set Y} {u v : ℝ → Y}
    (hu : IsEmbeddedMildSolutionOn S ι g t₀ t₁ u)
    (hv : IsEmbeddedMildSolutionOn S ι ℓ t₀ t₁ v)
    (huB : ∀ t ∈ Set.Icc t₀ t₁, u t ∈ B₀)
    (hvB : ∀ t ∈ Set.Icc t₀ t₁, v t ∈ B₀)
    (ht₀ : v t₀ ≤ u t₀)
    (hle : ∀ t ∈ Set.Icc t₀ t₁, ∀ y ∈ B₀, ℓ t y ≤ g t y)
    (γ : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Set.Icc t₀ t₁, ∀ y₁ ∈ B₀, ∀ y₂ ∈ B₀,
      ‖((γ • ι y₁ + ℓ t y₁) - (γ • ι y₂ + ℓ t y₂))⁺‖ ≤ L * ‖(ι y₁ - ι y₂)⁺‖) :
    ∀ t ∈ Set.Icc t₀ t₁, v t ≤ u t :=
  le_of_isEmbeddedMildSolutionOn_sandwich hS hι (h := fun t y ↦ γ • ι y + ℓ t y) hu hv huB hvB
    ht₀ γ hL (fun t ht y hy ↦ ⟨le_rfl, add_le_add le_rfl (hle t ht y hy)⟩) hlip

end GeneralLattice

section DirectLattice

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [HasSolidNorm X]
  [IsOrderedAddMonoid X] [PosSMulMono ℝ X]

/-- **Direct Banach-lattice monotone comparison (`Y = X`, `ι = id`):** if `h t` is monotone and
`L`-Lipschitz on a subset `B₁ ⊆ X` containing `u t`, `v t`, and `u t ⊔ v t` on `[t₀, t₁]`, and
`γ • y + ℓ t y ≤ h t y ≤ γ • y + g t y` on `[t₀, t₁] × B₁`, then `v t ≤ u t` on `[t₀, t₁]`. -/
theorem le_of_isMildSolutionOn_sandwich_monotone
    {S : StronglyContinuousSemigroup X} (hS : S.IsPositive)
    {g ℓ h : ℝ → X → X} {t₀ t₁ : ℝ} {B₁ : Set X} {u v : ℝ → X}
    (hu : IsMildSolutionOn S g t₀ t₁ u)
    (hv : IsMildSolutionOn S ℓ t₀ t₁ v)
    (huB : ∀ t ∈ Set.Icc t₀ t₁, u t ∈ B₁)
    (hvB : ∀ t ∈ Set.Icc t₀ t₁, v t ∈ B₁)
    (hsupB : ∀ t ∈ Set.Icc t₀ t₁, u t ⊔ v t ∈ B₁)
    (ht₀ : v t₀ ≤ u t₀) (γ : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hsandwich : ∀ t ∈ Set.Icc t₀ t₁, ∀ y ∈ B₁, γ • y + ℓ t y ≤ h t y ∧ h t y ≤ γ • y + g t y)
    (hmono : ∀ t ∈ Set.Icc t₀ t₁, MonotoneOn (h t) B₁)
    (hlip : ∀ t ∈ Set.Icc t₀ t₁, ∀ y₁ ∈ B₁, ∀ y₂ ∈ B₁, ‖h t y₁ - h t y₂‖ ≤ L * ‖y₁ - y₂‖) :
    ∀ t ∈ Set.Icc t₀ t₁, v t ≤ u t := by
  refine le_of_isEmbeddedMildSolutionOn_pointwise_sandwich hS (fun _ _ ↦ Iff.rfl)
    hu.isEmbeddedMildSolutionOn hv.isEmbeddedMildSolutionOn ht₀ γ hL
    (fun ξ hξ ↦ ⟨(hsandwich ξ hξ (v ξ) (hvB ξ hξ)).1, (hsandwich ξ hξ (u ξ) (huB ξ hξ)).2⟩)
    (fun ξ hξ ↦ ?_)
  exact norm_posPart_sub_le_of_monotoneOn (hvB ξ hξ) (huB ξ hξ)
    (sup_comm (v ξ) (u ξ) ▸ hsupB ξ hξ) (hmono ξ hξ) (hlip ξ hξ)

end DirectLattice

end MonotoneComparison

/-! ### Scalar exponential witness and 2D sharpness counterexample -/

section Witnesses

/-- **Scalar exponential comparison witness on `ℝ`:** for `S(t) = e^t` (`expShift (id ℝ) (-1)`),
reactions `g(t, y) = 2 y` and `ℓ(t, y) = y`, every pair of mild solutions `v, u` on `[0, T]` with
`v 0 ≤ u 0` satisfies `v t ≤ u t` on `[0, T]`, realized non-vacuously by `t ↦ e^{2 t} v₀` and
`t ↦ e^{3 t} u₀`. -/
theorem exists_scalar_exp_mildSolutions_and_comparison :
    let S : StronglyContinuousSemigroup ℝ := (StronglyContinuousSemigroup.id ℝ).expShift (-1)
    (∀ (T : ℝ) (v u : ℝ → ℝ),
      IsMildSolutionOn S (fun _ y ↦ y) 0 T v →
      IsMildSolutionOn S (fun _ y ↦ 2 * y) 0 T u →
      (∀ t ∈ Set.Icc 0 T, 0 ≤ v t ∧ 0 ≤ u t) →
      v 0 ≤ u 0 → ∀ t ∈ Set.Icc 0 T, v t ≤ u t) ∧
    (∀ (T v₀ u₀ : ℝ), 0 ≤ T → 0 ≤ v₀ → v₀ ≤ u₀ →
      IsMildSolutionOn S (fun _ y ↦ y) 0 T (fun t ↦ Real.exp (2 * t) * v₀) ∧
      IsMildSolutionOn S (fun _ y ↦ 2 * y) 0 T (fun t ↦ Real.exp (3 * t) * u₀)) := by
  let S : StronglyContinuousSemigroup ℝ := (StronglyContinuousSemigroup.id ℝ).expShift (-1)
  have hS_pos : S.IsPositive :=
    ((StronglyContinuousSemigroup.id ℝ).isPositive_expShift_iff (-1)).mpr fun _ _ hx ↦ by
      rw [StronglyContinuousSemigroup.id_apply_apply]
      exact hx
  have hS_eval : ∀ {r x : ℝ}, 0 ≤ r → S.realOperator r x = Real.exp r * x := fun {r x} hr ↦ by
    rw [StronglyContinuousSemigroup.expShift_realOperator_apply_of_nonneg _ (-1) r hr,
      ← Real.coe_toNNReal r hr, StronglyContinuousSemigroup.realOperator_coe,
      Real.coe_toNNReal r hr, StronglyContinuousSemigroup.id_apply_apply,
      neg_mul, neg_neg, smul_eq_mul, one_mul]
  have hcomp : ∀ (T : ℝ) (v u : ℝ → ℝ),
      IsMildSolutionOn S (fun _ y ↦ y) 0 T v →
      IsMildSolutionOn S (fun _ y ↦ 2 * y) 0 T u →
      (∀ t ∈ Set.Icc 0 T, 0 ≤ v t ∧ 0 ≤ u t) →
      v 0 ≤ u 0 → ∀ t ∈ Set.Icc 0 T, v t ≤ u t := by
    intro T v u hv hu hnn hv0
    refine le_of_isEmbeddedMildSolutionOn_ordered_reaction hS_pos (fun _ _ ↦ Iff.rfl)
      (B₀ := Ici 0) hu.isEmbeddedMildSolutionOn hv.isEmbeddedMildSolutionOn
      (fun t ht ↦ (hnn t ht).2) (fun t ht ↦ (hnn t ht).1) hv0
      (fun _ _ y hy ↦ by linarith [Set.mem_Ici.mp hy]) 0 (L := 2) (by norm_num)
      fun _ _ y₁ _ y₂ _ ↦ by
      rw [zero_smul, zero_smul, zero_add, zero_add, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.id_apply, Real.norm_eq_abs, Real.norm_eq_abs]
      have hpos_sub : (2 * y₁ - 2 * y₂)⁺ = 2 * (y₁ - y₂)⁺ := by
        rcases le_total y₁ y₂ with h | h
        · rw [posPart_eq_zero.mpr (by linarith), posPart_eq_zero.mpr (by linarith), mul_zero]
        · rw [posPart_eq_self.mpr (by linarith), posPart_eq_self.mpr (by linarith)]; ring
      rw [hpos_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp_sol : ∀ (k c T : ℝ),
      IsMildSolutionOn S (fun _ y ↦ k * y) 0 T (fun t ↦ Real.exp ((1 + k) * t) * c) := by
    intro k c T
    rw [isMildSolutionOn_iff]
    refine ⟨inferInstance, ?_, ?_, fun t ht ↦ ?_⟩
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const).continuousOn
    · exact (continuousOn_const.mul ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).mul continuous_const).continuousOn)
    · have hy0 : Real.exp ((1 + k) * 0) * c = c := by simp
      rw [sub_zero, hy0, hS_eval ht.1]
      have hint_eq :
          ∫ ξ in Ioc 0 t, S.realOperator (t - ξ) (k * (Real.exp ((1 + k) * ξ) * c)) =
            ∫ ξ in Ioc 0 t, (Real.exp t * c) * (k * Real.exp (k * ξ)) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun ξ hξ ↦ ?_
        rw [hS_eval (sub_nonneg.mpr hξ.2)]
        have hexp_mul :
            Real.exp (t - ξ) * Real.exp ((1 + k) * ξ) = Real.exp t * Real.exp (k * ξ) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        calc Real.exp (t - ξ) * (k * (Real.exp ((1 + k) * ξ) * c))
            = k * c * (Real.exp (t - ξ) * Real.exp ((1 + k) * ξ)) := by ring
          _ = k * c * (Real.exp t * Real.exp (k * ξ)) := by rw [hexp_mul]
          _ = (Real.exp t * c) * (k * Real.exp (k * ξ)) := by ring
      have hftc : ∫ ξ in (0 : ℝ)..t, k * Real.exp (k * ξ) = Real.exp (k * t) - 1 := by
        have hderiv : ∀ x ∈ uIcc (0 : ℝ) t,
            HasDerivAt (fun s ↦ Real.exp (k * s)) (k * Real.exp (k * x)) x := fun x _ ↦ by
          have hk : HasDerivAt (fun s : ℝ ↦ k * s) k x := by
            simpa using (hasDerivAt_id x).const_mul k
          simpa only [mul_comm (Real.exp (k * x)) k] using hk.exp
        have hiiv : IntervalIntegrable (fun s ↦ k * Real.exp (k * s)) volume 0 t :=
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).intervalIntegrable 0 t
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hiiv, mul_zero, Real.exp_zero]
      have hsub_add :
          Real.exp t * c + (Real.exp t * c) * (Real.exp (k * t) - 1) =
            Real.exp ((1 + k) * t) * c := by
        have hexp_t : Real.exp t * Real.exp (k * t) = Real.exp ((1 + k) * t) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc Real.exp t * c + (Real.exp t * c) * (Real.exp (k * t) - 1)
            = (Real.exp t * Real.exp (k * t)) * c := by ring
          _ = Real.exp ((1 + k) * t) * c := by rw [hexp_t]
      rw [hint_eq, integral_const_mul, ← intervalIntegral.integral_of_le ht.1, hftc, hsub_add]
  refine ⟨hcomp, fun T v₀ u₀ _ _ _ ↦ ?_⟩
  have heq1 : (fun t : ℝ ↦ Real.exp ((1 + 1) * t) * v₀) = fun t ↦ Real.exp (2 * t) * v₀ := by
    ext t; ring_nf
  have heq2 : (fun t : ℝ ↦ Real.exp ((1 + 2) * t) * u₀) = fun t ↦ Real.exp (3 * t) * u₀ := by
    ext t; ring_nf
  refine ⟨?_, ?_⟩
  · simpa only [one_mul, heq1] using hexp_sol 1 v₀ T
  · exact heq2 ▸ hexp_sol 2 u₀ T

/-- **Sharpness counterexample: quasimonotonicity cannot be dropped from monotone comparison.**
On `X = Fin 2 → ℝ` with `S = StronglyContinuousSemigroup.id X` (`A = 0`, positive resolvent for all
`μ > 0`), the reactions `ℓ _ x := ![0, max (1 - max (x 0) 0) 0]` and
`g _ x := ![1, max (1 - max (x 0) 0) 0]` are globally `1`-Lipschitz, satisfy
`0 ≤ γ • x + ℓ t x ≤ γ • x + g t x` on `[0, ∞)^2` for all `γ ≥ 0`, and `ℓ ≤ g` everywhere, yet
starting at `0` yields mild solutions `v(t) = ![0, t]` and `u(t) = ![t, t - t^2 / 2]` on `[0, 1]`
with `v 1 1 = 1 > 1 / 2 = u 1 1`, so `¬ v 1 ≤ u 1`. -/
theorem exists_mildSolutionOn_not_le_without_quasimonotonicity :
    let X := Fin 2 → ℝ
    let S : StronglyContinuousSemigroup X := StronglyContinuousSemigroup.id X
    let ψ : ℝ → ℝ := fun s ↦ max (1 - max s 0) 0
    let ℓ : ℝ → X → X := fun _ x ↦ ![0, ψ (x 0)]
    let g : ℝ → X → X := fun _ x ↦ ![1, ψ (x 0)]
    let v : ℝ → X := fun t ↦ ![0, t]
    let u : ℝ → X := fun t ↦ ![t, t - t ^ 2 / 2]
    S.IsPositive ∧
      (∀ μ : ℝ, 0 < μ → ∀ x : X, 0 ≤ x → 0 ≤ S.generator.resolvent μ x) ∧
      (∀ t x y, ‖ℓ t x - ℓ t y‖ ≤ ‖x - y‖ ∧ ‖g t x - g t y‖ ≤ ‖x - y‖) ∧
      (∀ (γ : ℝ), 0 ≤ γ → ∀ (t : ℝ) (x : X), 0 ≤ x → 0 ≤ γ • x + ℓ t x ∧ 0 ≤ γ • x + g t x) ∧
      (∀ t x, ℓ t x ≤ g t x) ∧
      IsMildSolutionOn S ℓ 0 1 v ∧
      IsMildSolutionOn S g 0 1 u ∧
      v 0 = 0 ∧ u 0 = 0 ∧ ¬ v 1 ≤ u 1 := by
  dsimp only
  let X := Fin 2 → ℝ
  let S : StronglyContinuousSemigroup X := StronglyContinuousSemigroup.id X
  let ψ : ℝ → ℝ := fun s ↦ max (1 - max s 0) 0
  let ℓ : ℝ → X → X := fun _ x ↦ ![0, ψ (x 0)]
  let g : ℝ → X → X := fun _ x ↦ ![1, ψ (x 0)]
  let v : ℝ → X := fun t ↦ ![0, t]
  let u : ℝ → X := fun t ↦ ![t, t - t ^ 2 / 2]
  have hS_pos : S.IsPositive := fun _ _ hx ↦ by
    rw [StronglyContinuousSemigroup.id_apply_apply]
    exact hx
  have hS_gb : S.HasGrowthBound 0 1 := StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl
    fun t ht ↦ by
      rw [← Real.coe_toNNReal t ht, S.realOperator_coe, StronglyContinuousSemigroup.id_apply,
        zero_mul, Real.exp_zero, mul_one]
      exact ContinuousLinearMap.norm_id_le
  have hres : ∀ μ : ℝ, 0 < μ → ∀ x : X, 0 ≤ x → 0 ≤ S.generator.resolvent μ x := fun μ hμ x hx ↦
    hS_pos.resolvent_nonneg isClosed_Ici hS_gb hμ hx
  have hmax_lip : ∀ p q : ℝ, |max p 0 - max q 0| ≤ |p - q| := fun p q ↦ by
    rw [abs_sub_le_iff]
    refine ⟨sub_le_iff_le_add.mpr (max_le ?_ ?_), sub_le_iff_le_add.mpr (max_le ?_ ?_)⟩ <;>
      linarith [le_max_left p 0, le_max_right p 0, le_max_left q 0, le_max_right q 0,
        le_abs_self (p - q), abs_sub_comm p q ▸ le_abs_self (q - p), abs_nonneg (p - q)]
  have hψ_lip : ∀ p q : ℝ, |ψ p - ψ q| ≤ |p - q| := fun p q ↦ by
    have h1 := hmax_lip (1 - max p 0) (1 - max q 0)
    have h2 : |(1 - max p 0) - (1 - max q 0)| = |max p 0 - max q 0| := by
      rw [show (1 - max p 0) - (1 - max q 0) = -(max p 0 - max q 0) by ring, abs_neg]
    exact h1.trans (h2 ▸ hmax_lip p q)
  have hlip : ∀ t (x y : X), ‖ℓ t x - ℓ t y‖ ≤ ‖x - y‖ ∧ ‖g t x - g t y‖ ≤ ‖x - y‖ := by
    intro t x y
    have hbound : ∀ (c : ℝ), ‖(fun i : Fin 2 ↦ if i = 0 then c else ψ (x 0)) -
        (fun i : Fin 2 ↦ if i = 0 then c else ψ (y 0))‖ ≤ ‖x - y‖ := fun c ↦ by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))).mpr fun i ↦ ?_
      fin_cases i
      · simp [norm_nonneg]
      · simp only [Fin.mk_one, Fin.isValue, Pi.sub_apply, Fin.reduceEq, ↓reduceIte,
          Real.norm_eq_abs]
        have h0 := norm_le_pi_norm (x - y) 0
        rw [Pi.sub_apply, Real.norm_eq_abs] at h0
        exact (hψ_lip (x 0) (y 0)).trans h0
    have hℓ_eq : ∀ z : X, ℓ t z = fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else ψ (z 0) := by
      intro z; ext i; fin_cases i <;> rfl
    have hg_eq : ∀ z : X, g t z = fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else ψ (z 0) := by
      intro z; ext i; fin_cases i <;> rfl
    exact ⟨by rw [hℓ_eq x, hℓ_eq y]; exact hbound 0,
      by rw [hg_eq x, hg_eq y]; exact hbound 1⟩
  have hnn : ∀ (γ : ℝ), 0 ≤ γ → ∀ (t : ℝ) (x : X), 0 ≤ x →
      0 ≤ γ • x + ℓ t x ∧ 0 ≤ γ • x + g t x := by
    intro γ hγ t x hx
    have hψ_nn : ∀ s : ℝ, 0 ≤ ψ s := fun s ↦ le_max_right _ _
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      dsimp only [ℓ, g] <;> rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · simp only [Matrix.cons_val_zero, add_zero]
      exact mul_nonneg hγ (hx 0)
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      exact add_nonneg (mul_nonneg hγ (hx 1)) (hψ_nn (x 0))
    · simp only [Matrix.cons_val_zero]
      exact add_nonneg (mul_nonneg hγ (hx 0)) zero_le_one
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      exact add_nonneg (mul_nonneg hγ (hx 1)) (hψ_nn (x 0))
  have hle : ∀ t x, ℓ t x ≤ g t x := fun t x i ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [ℓ, g]
  have hv_sol : IsMildSolutionOn S ℓ 0 1 v := by
    rw [isMildSolutionOn_iff]
    have hv_cont : Continuous v := continuous_pi fun i ↦ by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · change Continuous (fun _ : ℝ ↦ (0 : ℝ)); fun_prop
      · change Continuous (fun t : ℝ ↦ t); fun_prop
    have hℓ_cont : Continuous (fun t ↦ ℓ t (v t)) := continuous_pi fun i ↦ by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · change Continuous (fun _ : ℝ ↦ (0 : ℝ)); exact continuous_const
      · change Continuous (fun _ : ℝ ↦ ψ 0); exact continuous_const
    refine ⟨inferInstance, hv_cont.continuousOn, hℓ_cont.continuousOn, fun t ht ↦ ?_⟩
    ext i
    have hS_id : ∀ (r : ℝ) (x : X), S.realOperator r x = x := fun r x ↦ by
      rw [S.realOperator_def, StronglyContinuousSemigroup.id_apply, ContinuousLinearMap.id_apply]
    have hint_ℓ : IntegrableOn (fun ξ ↦ ℓ ξ (v ξ)) (Ioc 0 t) volume :=
      (hℓ_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).integral_comp_comm
      hint_ℓ
    simp only [hS_id, ContinuousLinearMap.proj_apply] at hproj ⊢
    rw [Pi.add_apply, ← hproj]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have h0 : (fun ξ ↦ ℓ ξ (v ξ) 0) = fun _ ↦ (0 : ℝ) := funext fun _ ↦ rfl
      simp [v, h0]
    · have h1 : (fun ξ ↦ ℓ ξ (v ξ) 1) = fun _ ↦ (1 : ℝ) := funext fun ξ ↦ by
        simp [ℓ, v, ψ]
      simp [v, h1, Real.volume_real_Ioc_of_le ht.1]
  have hu_sol : IsMildSolutionOn S g 0 1 u := by
    rw [isMildSolutionOn_iff]
    have hu_cont : Continuous u := continuous_pi fun i ↦ by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · change Continuous (fun t : ℝ ↦ t); fun_prop
      · change Continuous (fun t : ℝ ↦ t - t ^ 2 / 2); fun_prop
    have hg_cont : Continuous (fun t ↦ g t (u t)) := continuous_pi fun i ↦ by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · change Continuous (fun _ : ℝ ↦ (1 : ℝ)); exact continuous_const
      · change Continuous (fun t : ℝ ↦ ψ t); fun_prop
    refine ⟨inferInstance, hu_cont.continuousOn, hg_cont.continuousOn, fun t ht ↦ ?_⟩
    ext i
    have hS_id : ∀ (r : ℝ) (x : X), S.realOperator r x = x := fun r x ↦ by
      rw [S.realOperator_def, StronglyContinuousSemigroup.id_apply, ContinuousLinearMap.id_apply]
    have hint_g : IntegrableOn (fun ξ ↦ g ξ (u ξ)) (Ioc 0 t) volume :=
      (hg_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).integral_comp_comm
      hint_g
    simp only [hS_id, ContinuousLinearMap.proj_apply] at hproj ⊢
    rw [Pi.add_apply, ← hproj]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have h0 : (fun ξ ↦ g ξ (u ξ) 0) = fun _ ↦ (1 : ℝ) := funext fun _ ↦ rfl
      simp [u, h0, Real.volume_real_Ioc_of_le ht.1]
    · have h1 : EqOn (fun ξ ↦ g ξ (u ξ) 1) (fun ξ ↦ 1 - ξ) (Ioc 0 t) := fun ξ hξ ↦ by
        have hξ1 : ξ ≤ 1 := hξ.2.trans ht.2
        simp only [g, u, ψ, Matrix.cons_val_one, Matrix.cons_val_zero, max_eq_left hξ.1.le,
          max_eq_left (sub_nonneg.mpr hξ1)]
      rw [setIntegral_congr_fun measurableSet_Ioc h1, ← intervalIntegral.integral_of_le ht.1]
      have hderiv : ∀ x ∈ uIcc (0 : ℝ) t, HasDerivAt (fun s ↦ s - s ^ 2 / 2) (1 - x) x :=
        fun x _ ↦ by
          have hp := ((hasDerivAt_pow 2 x).div_const 2)
          have hp' : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) x x := by
            simpa [mul_comm, mul_div_cancel_left₀] using hp
          exact (hasDerivAt_id x).sub hp'
      have hiiv : IntervalIntegrable (fun s : ℝ ↦ 1 - s) volume 0 t :=
        (continuous_const.sub continuous_id).intervalIntegrable 0 t
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hiiv]
      simp [u]
  have hv0 : v 0 = 0 := by
    ext i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
  have hu0 : u 0 = 0 := by
    ext i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rfl
    · simp [u]; rfl
  have hnot_le : ¬ v 1 ≤ u 1 := fun hle1 ↦ by
    have h1 := hle1 1
    simp only [v, u, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    norm_num at h1
  exact ⟨hS_pos, hres, hlip, hnn, hle, hv_sol, hu_sol, hv0, hu0, hnot_le⟩

end Witnesses

end Analysis.Semigroups
