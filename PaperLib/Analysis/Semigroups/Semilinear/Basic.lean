module

public import PaperLib.Analysis.Semigroups.Duhamel

/-!
# Mild Solutions of Semilinear Abstract Cauchy Problems

This file defines mild solutions of semilinear abstract Cauchy problems

`u'(t) = A u(t) + f(t, u(t))` (`t ∈ [0, T]`), `u(0) = x`,

on a real normed space `X` where `A` is the infinitesimal generator of a strongly continuous
semigroup `S : StronglyContinuousSemigroup X`.

A trajectory `u : ℝ → X` is a semilinear mild solution on `[0, T]` when `X` is complete, `u` is
continuous on `[0, T]`, and for every `t ∈ [0, T]` the Duhamel integrand
`s ↦ S.realOperator (t - s) (f s (u s))` is Bochner integrable on `(0, t]` with
`u t = S.duhamelFlow (fun s ↦ f s (u s)) x t`. Explicitly requiring `CompleteSpace X` and
`IntegrableOn` on `(0, t]` guards against Mathlib's totalized zero value for unintegrable Bochner
integrals.

## Main declarations

* `SemilinearEvolution.IsSemilinearMildSolution`: semilinear mild solution predicate on `[0, T]`.
* `SemilinearEvolution.isSemilinearMildSolution_def`,
  `SemilinearEvolution.isSemilinearMildSolution_iff`: equational and logical unfoldings.
* `SemilinearEvolution.isSemilinearMildSolution_of_continuousOn`: constructor from continuous
  forcing `s ↦ f s (u s)` on `[0, T]`.
* `SemilinearEvolution.IsSemilinearMildSolution.isInhomogeneousMildSolution_projIcc`:
  bridge to `IsInhomogeneousMildSolution` by constant extension outside `[0, T]`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped Topology

namespace SemilinearEvolution

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A mild solution of the semilinear abstract Cauchy problem `u'(t) = A u(t) + f(t, u(t))`,
`u(0) = x` on `[0, T]`, where `A` is the generator of `S`. Requires `CompleteSpace X`, continuity
of `u` on `[0, T]`, integrability of `s ↦ S(t - s) f(s, u(s))` on `(0, t]`, and the Duhamel
variation-of-constants identity for every `t ∈ [0, T]`. -/
def IsSemilinearMildSolution (S : StronglyContinuousSemigroup X) (f : ℝ → X → X)
    (T : ℝ) (x : X) (u : ℝ → X) : Prop :=
  CompleteSpace X ∧ ContinuousOn u (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc 0 T,
      IntegrableOn (fun s ↦ S.realOperator (t - s) (f s (u s))) (Set.Ioc 0 t) volume ∧
        u t = S.duhamelFlow (fun s ↦ f s (u s)) x t

/-- Equational unfolding of `IsSemilinearMildSolution`. -/
theorem isSemilinearMildSolution_def (S : StronglyContinuousSemigroup X) (f : ℝ → X → X)
    (T : ℝ) (x : X) (u : ℝ → X) :
    IsSemilinearMildSolution S f T x u =
      (CompleteSpace X ∧ ContinuousOn u (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T,
          IntegrableOn (fun s ↦ S.realOperator (t - s) (f s (u s))) (Set.Ioc 0 t) volume ∧
            u t = S.duhamelFlow (fun s ↦ f s (u s)) x t) := by
  rw [IsSemilinearMildSolution]

/-- Logical unfolding of `IsSemilinearMildSolution`. -/
@[simp, grind =]
theorem isSemilinearMildSolution_iff {S : StronglyContinuousSemigroup X} {f : ℝ → X → X}
    {T : ℝ} {x : X} {u : ℝ → X} :
    IsSemilinearMildSolution S f T x u ↔
      CompleteSpace X ∧ ContinuousOn u (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T,
          IntegrableOn (fun s ↦ S.realOperator (t - s) (f s (u s))) (Set.Ioc 0 t) volume ∧
            u t = S.duhamelFlow (fun s ↦ f s (u s)) x t :=
  Iff.rfl

/-- Extracting `CompleteSpace X` from a semilinear mild solution witness. -/
theorem IsSemilinearMildSolution.completeSpace {S : StronglyContinuousSemigroup X}
    {f : ℝ → X → X} {T : ℝ} {x : X} {u : ℝ → X}
    (hu : IsSemilinearMildSolution S f T x u) : CompleteSpace X :=
  hu.1

/-- Extracting continuity of `u` on `[0, T]` from a semilinear mild solution witness. -/
theorem IsSemilinearMildSolution.continuousOn {S : StronglyContinuousSemigroup X}
    {f : ℝ → X → X} {T : ℝ} {x : X} {u : ℝ → X}
    (hu : IsSemilinearMildSolution S f T x u) : ContinuousOn u (Set.Icc 0 T) :=
  hu.2.1

/-- Extracting integrability of the Duhamel integrand on `(0, t]` for `t ∈ [0, T]`. -/
theorem IsSemilinearMildSolution.integrableOn {S : StronglyContinuousSemigroup X}
    {f : ℝ → X → X} {T : ℝ} {x : X} {u : ℝ → X}
    (hu : IsSemilinearMildSolution S f T x u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntegrableOn (fun s ↦ S.realOperator (t - s) (f s (u s))) (Set.Ioc 0 t) volume :=
  (hu.2.2 t ht).1

/-- Extracting Duhamel's identity on `[0, T]` from a semilinear mild solution witness. -/
theorem IsSemilinearMildSolution.eq_duhamel {S : StronglyContinuousSemigroup X}
    {f : ℝ → X → X} {T : ℝ} {x : X} {u : ℝ → X}
    (hu : IsSemilinearMildSolution S f T x u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    u t = S.duhamelFlow (fun s ↦ f s (u s)) x t :=
  (hu.2.2 t ht).2

/-- A semilinear mild solution on `[0, T]` (`0 ≤ T`) takes its prescribed initial value at `0`. -/
theorem IsSemilinearMildSolution.apply_zero {S : StronglyContinuousSemigroup X}
    {f : ℝ → X → X} {T : ℝ} (hT : 0 ≤ T) {x : X} {u : ℝ → X}
    (hu : IsSemilinearMildSolution S f T x u) : u 0 = x := by
  rw [hu.eq_duhamel (left_mem_Icc.mpr hT), S.duhamel_zero_right]

/-- Congruence of `IsSemilinearMildSolution` under agreement of `f` and `u` on `[0, T]`. -/
theorem IsSemilinearMildSolution.congr {S : StronglyContinuousSemigroup X}
    {f₁ f₂ : ℝ → X → X} {T : ℝ} {x : X} {u₁ u₂ : ℝ → X}
    (hu : IsSemilinearMildSolution S f₁ T x u₁)
    (hf : ∀ s ∈ Set.Icc 0 T, ∀ y : X, f₁ s y = f₂ s y)
    (hu_eq : Set.EqOn u₁ u₂ (Set.Icc 0 T)) :
    IsSemilinearMildSolution S f₂ T x u₂ := by
  refine ⟨hu.completeSpace, hu.continuousOn.congr hu_eq.symm, fun t ht ↦ ?_⟩
  have hintegrand : Set.EqOn (fun s ↦ S.realOperator (t - s) (f₁ s (u₁ s)))
      (fun s ↦ S.realOperator (t - s) (f₂ s (u₂ s))) (Set.Ioc 0 t) := fun s hs ↦ by
    dsimp only
    have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    rw [hf s hs_mem, hu_eq hs_mem]
  have hint1 := hu.integrableOn ht
  refine ⟨hint1.congr_fun hintegrand measurableSet_Ioc, ?_⟩
  rw [← hu_eq ht, hu.eq_duhamel ht, S.duhamel_apply, S.duhamel_apply,
    setIntegral_congr_fun measurableSet_Ioc hintegrand]

/-- On a complete normed space, if `u` is continuous on `[0, T]`, `s ↦ f s (u s)` is continuous
on `[0, T]`, and `u t = S.duhamelFlow (fun s ↦ f s (u s)) x t` on `[0, T]`, then `u` is a
semilinear mild solution on `[0, T]`. -/
theorem isSemilinearMildSolution_of_continuousOn [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {f : ℝ → X → X} {T : ℝ} {x : X} {u : ℝ → X}
    (hu : ContinuousOn u (Set.Icc 0 T))
    (hf : ContinuousOn (fun s ↦ f s (u s)) (Set.Icc 0 T))
    (heq : ∀ t ∈ Set.Icc 0 T, u t = S.duhamelFlow (fun s ↦ f s (u s)) x t) :
    IsSemilinearMildSolution S f T x u := by
  refine ⟨inferInstance, hu, fun t ht ↦ ⟨?_, heq t ht⟩⟩
  have hcont : ContinuousOn (fun s ↦ S.realOperator (t - s) (f s (u s))) (Set.Icc 0 t) :=
    S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      (hf.mono (Icc_subset_Icc_right ht.2))
  exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

/-- Extending a semilinear mild solution with continuous composition `s ↦ f s (u s)` by clamping
time to `[0, T]` via `Set.projIcc 0 T hT` produces an inhomogeneous mild solution on `[0, ∞)` that
coincides with `u` on `[0, T]`. -/
theorem IsSemilinearMildSolution.isInhomogeneousMildSolution_projIcc
    {S : StronglyContinuousSemigroup X} {f : ℝ → X → X} {T : ℝ} (hT : 0 ≤ T)
    {x : X} {u : ℝ → X} (hu : IsSemilinearMildSolution S f T x u)
    (hf : ContinuousOn (fun s ↦ f s (u s)) (Set.Icc 0 T)) :
    let g : ℝ → X := fun s ↦ f (Set.projIcc 0 T hT s) (u (Set.projIcc 0 T hT s))
    IsInhomogeneousMildSolution S.generator g x (S.duhamelFlow g x) ∧
      Set.EqOn (S.duhamelFlow g x) u (Set.Icc 0 T) := by
  have : CompleteSpace X := hu.completeSpace
  intro g
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    (hf.comp (continuous_subtype_val.comp continuous_projIcc).continuousOn
      fun s _ ↦ (Set.projIcc 0 T hT s).property).mono (subset_univ _)
  refine ⟨S.isInhomogeneousMildSolution_duhamel hg_cont x, fun t ht ↦ ?_⟩
  rw [hu.eq_duhamel ht, S.duhamel_apply, S.duhamel_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
  simp only [g, Set.projIcc_of_mem hT hs_mem]

end SemilinearEvolution

end
