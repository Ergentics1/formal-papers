/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.NonautonomousDichotomy.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Autonomous Topological Conjugacies and Hartman–Grobman Regularity Sharpness Conjectures

This module formalizes autonomous specializations of nonautonomous topological conjugacies together
with the open global and local regularity sharpness conjectures for the Hartman–Grobman theorem on
real Banach spaces:

* `PaperLib.ODE.IsAutonomousTopologicalConjugacy`,
  `PaperLib.ODE.IsLocalAutonomousTopologicalConjugacy`: autonomous specializations of
  `ODE.IsNonautonomousTopologicalConjugacy` and `ODE.IsLocalNonautonomousTopologicalConjugacy` for
  time-independent maps `(H, G)`, together with their extracted homeomorphisms, equivalence-relation
  properties (`refl`, `symm`, `trans`), local restriction, and fixed-point preservation
  (`H 0 = 0`, `G 0 = 0`) on Banach spaces under a uniform exponential dichotomy.
* `PaperLib.ODE.HartmanGrobmanGlobalSharpnessConjectureFor`,
  `PaperLib.ODE.HartmanGrobmanGlobalSharpnessConjecture`: open conjecture in the uniform
  exponential dichotomy Green-operator contraction regime `2 * r * K < α`, asserting that no
  global autonomous topological conjugacy can in general improve simultaneously beyond Lipschitz
  forward regularity (`¬ ContDiff ℝ 1 H`) or beyond sub-Lipschitz Hölder inverse regularity
  (`∀ L, ¬ LipschitzWith L G`).
* `PaperLib.ODE.HartmanGrobmanLocalSharpnessConjectureFor`,
  `PaperLib.ODE.HartmanGrobmanLocalSharpnessConjecture`: open local counterpart for `C¹`
  perturbations on `Metric.closedBall 0 ε`, asserting that no local autonomous topological conjugacy
  `(H, G)` on `Metric.closedBall 0 ε` can be `C¹` on `Metric.ball 0 ε` in `H` or Lipschitz on
  `G ⁻¹' Metric.closedBall 0 ε` in `G`.
* `PaperLib.ODE.not_contDiff_or_not_lipschitzWith_of_globalSharpnessConjecture`: conditional
  consequence under standard Lean axioms.

## Main declarations

* `PaperLib.ODE.IsAutonomousTopologicalConjugacy`,
  `PaperLib.ODE.IsLocalAutonomousTopologicalConjugacy`
* `PaperLib.ODE.IsAutonomousTopologicalConjugacy.homeomorph`,
  `PaperLib.ODE.IsLocalAutonomousTopologicalConjugacy.homeomorph`
* `PaperLib.ODE.isAutonomousTopologicalConjugacy_refl`,
  `PaperLib.ODE.IsAutonomousTopologicalConjugacy.symm`,
  `PaperLib.ODE.IsAutonomousTopologicalConjugacy.trans`,
  `PaperLib.ODE.IsAutonomousTopologicalConjugacy.toLocal`,
  `PaperLib.ODE.IsAutonomousTopologicalConjugacy.eq_zero_at_zero`
* `PaperLib.ODE.HartmanGrobmanGlobalSharpnessConjectureFor`,
  `PaperLib.ODE.HartmanGrobmanGlobalSharpnessConjecture`
* `PaperLib.ODE.HartmanGrobmanLocalSharpnessConjectureFor`,
  `PaperLib.ODE.HartmanGrobmanLocalSharpnessConjecture`
* `PaperLib.ODE.not_contDiff_or_not_lipschitzWith_of_globalSharpnessConjecture`
-/

public section

noncomputable section

namespace PaperLib.ODE

open Filter Set _root_.ODE
open scoped NNReal Topology

section AutonomousConjugacy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An autonomous pair `(H, G)` of maps `E → E` is a **global autonomous topological conjugacy**
from `x' = F(x)` to `y' = L(y)` if the constant-in-time lift `(fun _ ↦ H, fun _ ↦ G)` is a global
nonautonomous topological conjugacy from `fun _ ↦ F` to `fun _ ↦ L`. -/
@[expose] def IsAutonomousTopologicalConjugacy (F L H G : E → E) : Prop :=
  IsNonautonomousTopologicalConjugacy (fun _ ↦ F) (fun _ ↦ L) (fun _ ↦ H) (fun _ ↦ G)

/-- Characterization of `PaperLib.ODE.IsAutonomousTopologicalConjugacy`. -/
theorem isAutonomousTopologicalConjugacy_iff {F L H G : E → E} :
    IsAutonomousTopologicalConjugacy F L H G ↔
      IsNonautonomousTopologicalConjugacy (fun _ ↦ F) (fun _ ↦ L) (fun _ ↦ H) (fun _ ↦ G) :=
  Iff.rfl

/-- An autonomous pair `(H, G)` is a **local autonomous topological conjugacy on `S ⊆ E`** from
`x' = F(x)` to `y' = L(y)` if `(fun _ ↦ H, fun _ ↦ G)` is a local nonautonomous topological
conjugacy on `S`. -/
@[expose] def IsLocalAutonomousTopologicalConjugacy (S : Set E) (F L H G : E → E) : Prop :=
  IsLocalNonautonomousTopologicalConjugacy S (fun _ ↦ F) (fun _ ↦ L) (fun _ ↦ H) (fun _ ↦ G)

/-- Characterization of `PaperLib.ODE.IsLocalAutonomousTopologicalConjugacy`. -/
theorem isLocalAutonomousTopologicalConjugacy_iff {S : Set E} {F L H G : E → E} :
    IsLocalAutonomousTopologicalConjugacy S F L H G ↔
      IsLocalNonautonomousTopologicalConjugacy S (fun _ ↦ F) (fun _ ↦ L)
        (fun _ ↦ H) (fun _ ↦ G) := Iff.rfl

/-- Homeomorphism `E ≃ₜ E` extracted from a global autonomous topological conjugacy. -/
@[expose] def IsAutonomousTopologicalConjugacy.homeomorph {F L H G : E → E}
    (h : IsAutonomousTopologicalConjugacy F L H G) : E ≃ₜ E :=
  h.homeomorphAt 0

/-- Forward evaluation of `PaperLib.ODE.IsAutonomousTopologicalConjugacy.homeomorph`. -/
@[simp]
theorem IsAutonomousTopologicalConjugacy.homeomorph_apply {F L H G : E → E}
    (h : IsAutonomousTopologicalConjugacy F L H G) (x : E) :
    h.homeomorph x = H x := rfl

/-- Inverse evaluation of `PaperLib.ODE.IsAutonomousTopologicalConjugacy.homeomorph`. -/
@[simp]
theorem IsAutonomousTopologicalConjugacy.homeomorph_symm_apply {F L H G : E → E}
    (h : IsAutonomousTopologicalConjugacy F L H G) (y : E) :
    h.homeomorph.symm y = G y := rfl

/-- Homeomorphism `E ≃ₜ E` extracted from a local autonomous topological conjugacy. -/
@[expose] def IsLocalAutonomousTopologicalConjugacy.homeomorph {S : Set E} {F L H G : E → E}
    (h : IsLocalAutonomousTopologicalConjugacy S F L H G) : E ≃ₜ E :=
  h.homeomorphAt 0

/-- Forward evaluation of `PaperLib.ODE.IsLocalAutonomousTopologicalConjugacy.homeomorph`. -/
@[simp]
theorem IsLocalAutonomousTopologicalConjugacy.homeomorph_apply {S : Set E} {F L H G : E → E}
    (h : IsLocalAutonomousTopologicalConjugacy S F L H G) (x : E) :
    h.homeomorph x = H x := rfl

/-- Inverse evaluation of `PaperLib.ODE.IsLocalAutonomousTopologicalConjugacy.homeomorph`. -/
@[simp]
theorem IsLocalAutonomousTopologicalConjugacy.homeomorph_symm_apply {S : Set E} {F L H G : E → E}
    (h : IsLocalAutonomousTopologicalConjugacy S F L H G) (y : E) :
    h.homeomorph.symm y = G y := rfl

/-- Reflexivity of global autonomous topological conjugacy via the identity map. -/
@[simp]
theorem isAutonomousTopologicalConjugacy_refl (F : E → E) :
    IsAutonomousTopologicalConjugacy F F id id :=
  isNonautonomousTopologicalConjugacy_refl (fun _ ↦ F)

/-- Symmetry of global autonomous topological conjugacy by swapping `(H, G)`. -/
theorem IsAutonomousTopologicalConjugacy.symm {F L H G : E → E}
    (h : IsAutonomousTopologicalConjugacy F L H G) :
    IsAutonomousTopologicalConjugacy L F G H :=
  IsNonautonomousTopologicalConjugacy.symm h

/-- Transitivity of global autonomous topological conjugacy by composition. -/
theorem IsAutonomousTopologicalConjugacy.trans {F L K H₁ G₁ H₂ G₂ : E → E}
    (h₁ : IsAutonomousTopologicalConjugacy F L H₁ G₁)
    (h₂ : IsAutonomousTopologicalConjugacy L K H₂ G₂) :
    IsAutonomousTopologicalConjugacy F K (H₂ ∘ H₁) (G₁ ∘ G₂) :=
  IsNonautonomousTopologicalConjugacy.trans
    (H₁ := fun _ ↦ H₁) (G₁ := fun _ ↦ G₁) (H₂ := fun _ ↦ H₂) (G₂ := fun _ ↦ G₂) h₁ h₂

/-- Every global autonomous topological conjugacy restricts to a local autonomous topological
conjugacy on any subset `S ⊆ E`. -/
theorem IsAutonomousTopologicalConjugacy.toLocal {F L H G : E → E}
    (h : IsAutonomousTopologicalConjugacy F L H G) (S : Set E) :
    IsLocalAutonomousTopologicalConjugacy S F L H G :=
  IsNonautonomousTopologicalConjugacy.toLocal h S

/-- Reflexivity of local autonomous topological conjugacy on any subset `S ⊆ E`. -/
@[simp]
theorem isLocalAutonomousTopologicalConjugacy_refl (S : Set E) (F : E → E) :
    IsLocalAutonomousTopologicalConjugacy S F F id id :=
  (isAutonomousTopologicalConjugacy_refl F).toLocal S

/-- Under a uniform exponential dichotomy for the autonomous linear part `A` and `f(0) = 0` on a
real Banach space `E`, every global autonomous topological conjugacy `(H, G)` from `x' = A x + f(x)`
to `y' = A y` fixes the origin: `H 0 = 0` and `G 0 = 0`. -/
theorem IsAutonomousTopologicalConjugacy.eq_zero_at_zero [CompleteSpace E]
    {A P : E →L[ℝ] E} {K α : ℝ} {f H G : E → E}
    (hD : HasUniformExpDichotomy (fun _ : ℝ ↦ A) (fun _ : ℝ ↦ P) K α)
    (hf0 : f 0 = 0)
    (hConj : IsAutonomousTopologicalConjugacy (fun x ↦ A x + f x) (fun y ↦ A y) H G) :
    H 0 = 0 ∧ G 0 = 0 := by
  have hConj' := isNonautonomousTopologicalConjugacy_iff.mp
    (isAutonomousTopologicalConjugacy_iff.mp hConj)
  have hsol0 : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ (0 : E)) (A 0 + f 0) t := fun t ↦ by
    simpa only [map_zero, hf0, add_zero] using hasDerivAt_const t (0 : E)
  have hHsol : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ H 0) (A (H 0)) t :=
    hConj.map_global_sol_forward hsol0
  have hHbdd : ∃ M : ℝ, ∀ s : ℝ, ‖H 0‖ ≤ M := ⟨‖H 0‖, fun _ ↦ le_rfl⟩
  have hH0 : H 0 = 0 :=
    eq_zero_of_hasNonuniformExpDichotomy_of_bdd continuous_const hD.toNonuniform hHsol hHbdd 0
  refine ⟨hH0, ?_⟩
  have hGH : G (H 0) = 0 := (hConj'.1 0).2.2.1 0
  rwa [hH0] at hGH

end AutonomousConjugacy

section SharpnessConjectures

/-- **Global Hartman–Grobman Regularity Sharpness Conjecture on a Banach space `E`**:
in the standard uniform exponential dichotomy Green-operator contraction regime `2 * r * K < α`
(equivalently `(2 * K / α) * r < 1`), there exist an autonomous linear operator `A : E →L[ℝ] E`
with a uniform exponential dichotomy `(K, α)`, constants `r, μ > 0`, and a `C¹` perturbation
`f : E → E` with `f 0 = 0`, `‖f x‖ ≤ μ`, and `‖f x - f y‖ ≤ r * ‖x - y‖` such that
`x' = A x + f(x)` admits a global autonomous topological conjugacy `(H₀, G₀)` to `y' = A y` with
`H₀` globally Lipschitz and `G₀` Hölder continuous of exponent `β₀ ∈ (0, 1)`, while **every**
global autonomous topological conjugacy `(H, G)` from `x' = A x + f(x)` to `y' = A y` fails to be
`C¹` in `H` and fails to be globally Lipschitz in `G`. -/
@[expose, nolint unusedArguments] def HartmanGrobmanGlobalSharpnessConjectureFor (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] : Prop :=
  ∃ (A P : E →L[ℝ] E) (K α r μ : ℝ) (f : E → E),
    HasUniformExpDichotomy (fun _ : ℝ ↦ A) (fun _ : ℝ ↦ P) K α ∧
    0 < r ∧ 0 < μ ∧ 2 * r * K < α ∧
    ContDiff ℝ 1 f ∧ f 0 = 0 ∧
    (∀ x : E, ‖f x‖ ≤ μ) ∧
    (∀ x y : E, ‖f x - f y‖ ≤ r * ‖x - y‖) ∧
    (∃ (H₀ G₀ : E → E) (L₀ C₀ : ℝ≥0) (β₀ : ℝ≥0),
      0 < β₀ ∧ (β₀ : ℝ) < 1 ∧
      IsAutonomousTopologicalConjugacy (fun x ↦ A x + f x) (fun y ↦ A y) H₀ G₀ ∧
      LipschitzWith L₀ H₀ ∧ HolderWith C₀ β₀ G₀) ∧
    ∀ H G : E → E,
      IsAutonomousTopologicalConjugacy (fun x ↦ A x + f x) (fun y ↦ A y) H G →
        ¬ ContDiff ℝ 1 H ∧ ∀ L : ℝ≥0, ¬ LipschitzWith L G

/-- Characterization of `PaperLib.ODE.HartmanGrobmanGlobalSharpnessConjectureFor`. -/
theorem hartmanGrobmanGlobalSharpnessConjectureFor_iff (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    HartmanGrobmanGlobalSharpnessConjectureFor E ↔
      ∃ (A P : E →L[ℝ] E) (K α r μ : ℝ) (f : E → E),
        HasUniformExpDichotomy (fun _ : ℝ ↦ A) (fun _ : ℝ ↦ P) K α ∧
        0 < r ∧ 0 < μ ∧ 2 * r * K < α ∧
        ContDiff ℝ 1 f ∧ f 0 = 0 ∧
        (∀ x : E, ‖f x‖ ≤ μ) ∧
        (∀ x y : E, ‖f x - f y‖ ≤ r * ‖x - y‖) ∧
        (∃ (H₀ G₀ : E → E) (L₀ C₀ : ℝ≥0) (β₀ : ℝ≥0),
          0 < β₀ ∧ (β₀ : ℝ) < 1 ∧
          IsAutonomousTopologicalConjugacy (fun x ↦ A x + f x) (fun y ↦ A y) H₀ G₀ ∧
          LipschitzWith L₀ H₀ ∧ HolderWith C₀ β₀ G₀) ∧
        ∀ H G : E → E,
          IsAutonomousTopologicalConjugacy (fun x ↦ A x + f x) (fun y ↦ A y) H G →
            ¬ ContDiff ℝ 1 H ∧ ∀ L : ℝ≥0, ¬ LipschitzWith L G := Iff.rfl

/-- **Global Hartman–Grobman Regularity Sharpness Conjecture** across all Euclidean dimensions
`n ≥ 2`. -/
@[expose] def HartmanGrobmanGlobalSharpnessConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → HartmanGrobmanGlobalSharpnessConjectureFor (EuclideanSpace ℝ (Fin n))

/-- Characterization of `PaperLib.ODE.HartmanGrobmanGlobalSharpnessConjecture`. -/
theorem hartmanGrobmanGlobalSharpnessConjecture_iff :
    HartmanGrobmanGlobalSharpnessConjecture ↔
      ∀ n : ℕ, 2 ≤ n → HartmanGrobmanGlobalSharpnessConjectureFor (EuclideanSpace ℝ (Fin n)) :=
  Iff.rfl

/-- **Local Hartman–Grobman Regularity Sharpness Conjecture on a Banach space `E`**:
local closed-ball counterpart asserting the existence of an autonomous hyperbolic linear operator
`A` with uniform exponential dichotomy `(K, α)`, radius `ε > 0`, and `C¹` local perturbation `f` on
`Metric.closedBall 0 ε` with `f 0 = 0` and contraction-regime Lipschitz rate `2 * r * K < α`
admitting a local autonomous topological conjugacy `(H₀, G₀)` on `Metric.closedBall 0 ε` with `H₀`
Lipschitz on `Metric.closedBall 0 ε` and `G₀` Hölder continuous on `G₀ ⁻¹' Metric.closedBall 0 ε`,
while no local autonomous topological conjugacy `(H, G)` on `Metric.closedBall 0 ε` can be `C¹` on
`Metric.ball 0 ε` in `H` or Lipschitz on `G ⁻¹' Metric.closedBall 0 ε` in `G`. -/
@[expose, nolint unusedArguments] def HartmanGrobmanLocalSharpnessConjectureFor (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] : Prop :=
  ∃ (A P : E →L[ℝ] E) (K α r ε : ℝ) (f : E → E),
    HasUniformExpDichotomy (fun _ : ℝ ↦ A) (fun _ : ℝ ↦ P) K α ∧
    0 < r ∧ 0 < ε ∧ 2 * r * K < α ∧
    ContDiffOn ℝ 1 f (Metric.closedBall 0 ε) ∧ f 0 = 0 ∧
    (∀ x ∈ Metric.closedBall (0 : E) ε, ∀ y ∈ Metric.closedBall (0 : E) ε,
      ‖f x - f y‖ ≤ r * ‖x - y‖) ∧
    (∃ (H₀ G₀ : E → E) (L₀ C₀ : ℝ≥0) (β₀ : ℝ≥0),
      0 < β₀ ∧ (β₀ : ℝ) < 1 ∧
      IsLocalAutonomousTopologicalConjugacy (Metric.closedBall 0 ε)
        (fun x ↦ A x + f x) (fun y ↦ A y) H₀ G₀ ∧
      LipschitzOnWith L₀ H₀ (Metric.closedBall 0 ε) ∧
      HolderOnWith C₀ β₀ G₀ (G₀ ⁻¹' Metric.closedBall 0 ε)) ∧
    ∀ H G : E → E,
      IsLocalAutonomousTopologicalConjugacy (Metric.closedBall 0 ε)
        (fun x ↦ A x + f x) (fun y ↦ A y) H G →
        ¬ ContDiffOn ℝ 1 H (Metric.ball 0 ε) ∧
          ∀ L : ℝ≥0, ¬ LipschitzOnWith L G (G ⁻¹' Metric.closedBall 0 ε)

/-- Characterization of `PaperLib.ODE.HartmanGrobmanLocalSharpnessConjectureFor`. -/
theorem hartmanGrobmanLocalSharpnessConjectureFor_iff (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    HartmanGrobmanLocalSharpnessConjectureFor E ↔
      ∃ (A P : E →L[ℝ] E) (K α r ε : ℝ) (f : E → E),
        HasUniformExpDichotomy (fun _ : ℝ ↦ A) (fun _ : ℝ ↦ P) K α ∧
        0 < r ∧ 0 < ε ∧ 2 * r * K < α ∧
        ContDiffOn ℝ 1 f (Metric.closedBall 0 ε) ∧ f 0 = 0 ∧
        (∀ x ∈ Metric.closedBall (0 : E) ε, ∀ y ∈ Metric.closedBall (0 : E) ε,
          ‖f x - f y‖ ≤ r * ‖x - y‖) ∧
        (∃ (H₀ G₀ : E → E) (L₀ C₀ : ℝ≥0) (β₀ : ℝ≥0),
          0 < β₀ ∧ (β₀ : ℝ) < 1 ∧
          IsLocalAutonomousTopologicalConjugacy (Metric.closedBall 0 ε)
            (fun x ↦ A x + f x) (fun y ↦ A y) H₀ G₀ ∧
          LipschitzOnWith L₀ H₀ (Metric.closedBall 0 ε) ∧
          HolderOnWith C₀ β₀ G₀ (G₀ ⁻¹' Metric.closedBall 0 ε)) ∧
        ∀ H G : E → E,
          IsLocalAutonomousTopologicalConjugacy (Metric.closedBall 0 ε)
            (fun x ↦ A x + f x) (fun y ↦ A y) H G →
            ¬ ContDiffOn ℝ 1 H (Metric.ball 0 ε) ∧
              ∀ L : ℝ≥0, ¬ LipschitzOnWith L G (G ⁻¹' Metric.closedBall 0 ε) := Iff.rfl

/-- **Local Hartman–Grobman Regularity Sharpness Conjecture** across all Euclidean dimensions
`n ≥ 2`. -/
@[expose] def HartmanGrobmanLocalSharpnessConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → HartmanGrobmanLocalSharpnessConjectureFor (EuclideanSpace ℝ (Fin n))

/-- Characterization of `PaperLib.ODE.HartmanGrobmanLocalSharpnessConjecture`. -/
theorem hartmanGrobmanLocalSharpnessConjecture_iff :
    HartmanGrobmanLocalSharpnessConjecture ↔
      ∀ n : ℕ, 2 ≤ n → HartmanGrobmanLocalSharpnessConjectureFor (EuclideanSpace ℝ (Fin n)) :=
  Iff.rfl

/-- Conditional consequence under standard Lean axioms: assuming
`PaperLib.ODE.HartmanGrobmanGlobalSharpnessConjecture`, in every Euclidean dimension `n ≥ 2` there
is a `C¹` bounded-Lipschitz perturbation of a spectrally hyperbolic autonomous linear system
admitting a Lipschitz-forward / Hölder-inverse global conjugacy for which every global autonomous
conjugacy fixes `0`, fails to be `C¹` in `H`, and fails to be globally Lipschitz in `G`. -/
theorem not_contDiff_or_not_lipschitzWith_of_globalSharpnessConjecture
    (hConj : HartmanGrobmanGlobalSharpnessConjecture) {n : ℕ} (hn : 2 ≤ n) :
    ∃ (A P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (K α r μ : ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      HasUniformExpDichotomy (fun _ : ℝ ↦ A) (fun _ : ℝ ↦ P) K α ∧
      0 < r ∧ 0 < μ ∧ 2 * r * K < α ∧ ContDiff ℝ 1 f ∧ f 0 = 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin n), ‖f x‖ ≤ μ) ∧
      (∀ x y : EuclideanSpace ℝ (Fin n), ‖f x - f y‖ ≤ r * ‖x - y‖) ∧
      (∃ (H₀ G₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (L₀ C₀ : ℝ≥0) (β₀ : ℝ≥0),
        0 < β₀ ∧ (β₀ : ℝ) < 1 ∧
        IsAutonomousTopologicalConjugacy (fun x ↦ A x + f x) (fun y ↦ A y) H₀ G₀ ∧
        LipschitzWith L₀ H₀ ∧ HolderWith C₀ β₀ G₀) ∧
      (∀ H G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        IsAutonomousTopologicalConjugacy (fun x ↦ A x + f x) (fun y ↦ A y) H G →
          H 0 = 0 ∧ G 0 = 0 ∧ ¬ ContDiff ℝ 1 H ∧ ∀ L : ℝ≥0, ¬ LipschitzWith L G) := by
  obtain ⟨A, P, K, α, r, μ, f, hD, hr, hμ, hgap, hfC1, hf0, hfbdd, hflip, hEx, hno⟩ := hConj n hn
  refine ⟨A, P, K, α, r, μ, f, hD, hr, hμ, hgap, hfC1, hf0, hfbdd, hflip, hEx, fun H G hHG ↦ ?_⟩
  obtain ⟨hH0, hG0⟩ := hHG.eq_zero_at_zero hD hf0
  obtain ⟨hnC1, hnLip⟩ := hno H G hHG
  exact ⟨hH0, hG0, hnC1, hnLip⟩

end SharpnessConjectures

end PaperLib.ODE
