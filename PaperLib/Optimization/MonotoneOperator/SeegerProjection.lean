/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
public import TauCeti.Analysis.Convex.Recession.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Support-Function Duality and Seeger's Alternating Projection Theorem

Support-function calculus, recession-cone polarity, normal-cone subdifferential inversion, and
Seeger's alternating projection algorithm onto the closure of a Minkowski sum in a real Hilbert
space:

1. **Support-function, normal-cone, and recession-cone duality**: topological closure invariance
   (`VariationalAnalysis.supportFun_closure`), Minkowski-sum additivity
   (`VariationalAnalysis.supportFun_add`), effective-domain containment in the polar of the
   recession cone (`VariationalAnalysis.supportFun_ne_top_mem_polarCone_recessionCone`), and
   exact subdifferential inversion for convex support functions
   (`MonotoneOperator.subdifferential_supportFun_eq_opInv_convexNormalCone_closure`,
   `MonotoneOperator.mem_subdifferential_supportFun_iff_mem_convexNormalCone_closure`).
2. **Seeger's alternating projection algorithm**: the coupled alternating projection sequences
   `MonotoneOperator.seegerLeft`, `MonotoneOperator.seegerRight`, and
   `MonotoneOperator.seegerSum` satisfying $c_{n+1} = P_C(x - d_n)$ and
   $d_{n+1} = P_D(x - c_{n+1})$, residual norm-squared descent, square-summability of step
   differences, and unconditional strong convergence
   `MonotoneOperator.tendsto_seegerSum_nearestPointProj_closure_add` to
   $P_{\overline{C + D}}(x)$ without boundedness assumptions on $(c_n)$ or $(d_n)$.
3. **Non-vacuity and sharpness witnesses**: concrete Euclidean examples exhibiting unbounded
   alternating iterates converging in sum onto a non-closed Minkowski sum, failure of convergence
   when convexity is omitted, and failure of projection-step existence when closedness is omitted
   (contrasted with `MonotoneOperator.tendsto_seegerSum_nearestPointProj_closure_add_of_convex`,
   which shows convexity alone suffices whenever all orbit projections exist, and
   `MonotoneOperator.isClosed_iff_forall_metricProjSet_nonempty`, which characterizes closedness as
   global nearest-point existence).

## Main declarations

- `VariationalAnalysis.supportFun_ne_bot`, `VariationalAnalysis.supportFun_lowerSemicontinuous`,
  `VariationalAnalysis.supportFun_closure`, `VariationalAnalysis.supportFun_add`,
  `VariationalAnalysis.supportFun_ne_top_mem_polarCone_recessionCone`.
- `MonotoneOperator.subdifferential_supportFun_eq_opInv_convexNormalCone_closure`,
  `MonotoneOperator.mem_subdifferential_supportFun_iff_mem_convexNormalCone_closure`.
- `MonotoneOperator.seegerRight`, `MonotoneOperator.seegerLeft`, `MonotoneOperator.seegerSum`,
  `MonotoneOperator.seeger_norm_sub_sq_add_le`,
  `MonotoneOperator.antitone_norm_sub_seegerSum_succ`,
  `MonotoneOperator.tendsto_seegerSum_nearestPointProj_closure_add_of_convex`,
  `MonotoneOperator.tendsto_seegerSum_nearestPointProj_closure_add`,
  `MonotoneOperator.isClosed_iff_forall_metricProjSet_nonempty`.
- `MonotoneOperator.exists_supportFun_recession_polarity_witness`,
  `MonotoneOperator.exists_seegerSum_tendsto_with_unbounded_iterates`,
  `MonotoneOperator.exists_seegerSum_not_tendsto_nearestPointProj_of_nonconvex`,
  `MonotoneOperator.exists_seegerStep_metricProjSet_empty_of_not_isClosed`.
-/

public section

/-! ### Support-Function Calculus and Recession-Cone Polarity -/

namespace VariationalAnalysis

open Filter Set
open scoped Pointwise InnerProductSpace

section SupportFunCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The support function of any nonempty subset $S \subseteq H$ never takes the value
$-\infty$. -/
theorem supportFun_ne_bot {S : Set H} (hS : S.Nonempty) (y : H) :
    supportFun (innerₗ H) S y ≠ ⊥ := by
  obtain ⟨x₀, hx₀⟩ := hS
  intro hbot
  have hle := le_supportFun (innerₗ H) hx₀ y
  rw [hbot, le_bot_iff] at hle
  exact EReal.coe_ne_bot _ hle

/-- The support function $\sigma_S$ of any subset $S \subseteq H$ is lower semicontinuous. -/
theorem supportFun_lowerSemicontinuous (S : Set H) :
    LowerSemicontinuous (supportFun (innerₗ H) S) := by
  rw [← fenchelConjugate_charIndicator (innerₗ H) S]
  exact TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ (charIndicator S)

/-- Closure invariance of the support function: $\sigma_{\overline{S}} = \sigma_S$ for every
$S \subseteq H$. -/
theorem supportFun_closure (S : Set H) :
    supportFun (innerₗ H) (closure S) = supportFun (innerₗ H) S := by
  ext y
  refine le_antisymm ((supportFun_le_iff (innerₗ H)).2 fun x hx ↦ ?_)
    (supportFun_mono (innerₗ H) subset_closure y)
  have hclosed : IsClosed {z : H | (innerₗ H z y : EReal) ≤ supportFun (innerₗ H) S y} :=
    isClosed_le (continuous_coe_real_ereal.comp (continuous_id.inner continuous_const))
      continuous_const
  exact closure_minimal (fun z hz ↦ le_supportFun (innerₗ H) hz y) hclosed hx

/-- Additivity of the support function under Minkowski sum for nonempty subsets
$C, D \subseteq H$: $\sigma_{C + D} = \sigma_C + \sigma_D$. -/
theorem supportFun_add {C D : Set H} (hC : C.Nonempty) (hD : D.Nonempty) :
    supportFun (innerₗ H) (C + D) = supportFun (innerₗ H) C + supportFun (innerₗ H) D := by
  ext y
  refine le_antisymm ((supportFun_le_iff (innerₗ H)).2 fun z hz ↦ ?_) ?_
  · rcases Set.mem_add.1 hz with ⟨c, hc, d, hd, rfl⟩
    rw [map_add, LinearMap.add_apply, EReal.coe_add]
    exact add_le_add (le_supportFun (innerₗ H) hc y) (le_supportFun (innerₗ H) hd y)
  · rcases eq_or_ne (supportFun (innerₗ H) (C + D) y) ⊤ with htop | hne_top
    · rw [htop]; exact le_top
    · obtain ⟨c₀, hc₀⟩ := hC
      obtain ⟨d₀, hd₀⟩ := hD
      have hCD_nb : supportFun (innerₗ H) (C + D) y ≠ ⊥ :=
        supportFun_ne_bot (Set.Nonempty.add ⟨c₀, hc₀⟩ ⟨d₀, hd₀⟩) y
      set M : ℝ := (supportFun (innerₗ H) (C + D) y).toReal
      have hM : (M : EReal) = supportFun (innerₗ H) (C + D) y :=
        EReal.coe_toReal hne_top hCD_nb
      have hC_le : supportFun (innerₗ H) C y ≤ ((M - ⟪d₀, y⟫_ℝ : ℝ) : EReal) :=
        (supportFun_le_iff (innerₗ H)).2 fun c hc ↦ EReal.coe_le_coe_iff.2 <| by
          have hle : (innerₗ H (c + d₀) y : EReal) ≤ (M : EReal) := by
            rw [hM]; exact le_supportFun (innerₗ H) (Set.add_mem_add hc hd₀) y
          rw [EReal.coe_le_coe_iff, innerₗ_apply_apply, inner_add_left] at hle
          rw [innerₗ_apply_apply]; linarith
      have hC_nt : supportFun (innerₗ H) C y ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top _) hC_le
      have hC_nb : supportFun (innerₗ H) C y ≠ ⊥ := supportFun_ne_bot ⟨c₀, hc₀⟩ y
      set a : ℝ := (supportFun (innerₗ H) C y).toReal
      have ha : (a : EReal) = supportFun (innerₗ H) C y := EReal.coe_toReal hC_nt hC_nb
      have hD_le : supportFun (innerₗ H) D y ≤ ((M - a : ℝ) : EReal) :=
        (supportFun_le_iff (innerₗ H)).2 fun d hd ↦ EReal.coe_le_coe_iff.2 <| by
          have hC_le' : supportFun (innerₗ H) C y ≤ ((M - ⟪d, y⟫_ℝ : ℝ) : EReal) :=
            (supportFun_le_iff (innerₗ H)).2 fun c hc ↦ EReal.coe_le_coe_iff.2 <| by
              have hle : (innerₗ H (c + d) y : EReal) ≤ (M : EReal) := by
                rw [hM]; exact le_supportFun (innerₗ H) (Set.add_mem_add hc hd) y
              rw [EReal.coe_le_coe_iff, innerₗ_apply_apply, inner_add_left] at hle
              rw [innerₗ_apply_apply]; linarith
          rw [← ha, EReal.coe_le_coe_iff] at hC_le'
          rw [innerₗ_apply_apply]; linarith
      have hD_nt : supportFun (innerₗ H) D y ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top _) hD_le
      have hD_nb : supportFun (innerₗ H) D y ≠ ⊥ := supportFun_ne_bot ⟨d₀, hd₀⟩ y
      set b : ℝ := (supportFun (innerₗ H) D y).toReal
      have hb : (b : EReal) = supportFun (innerₗ H) D y := EReal.coe_toReal hD_nt hD_nb
      change supportFun (innerₗ H) C y + supportFun (innerₗ H) D y ≤ _
      rw [← ha, ← hb, ← hM, ← EReal.coe_add, EReal.coe_le_coe_iff]
      rw [← hb, EReal.coe_le_coe_iff] at hD_le
      linarith

/-- Effective-domain polarity with the recession cone: if $C \subseteq H$ is nonempty and
$\sigma_C(y) \neq +\infty$, then $y$ belongs to the polar cone of the recession cone of $C$. -/
theorem supportFun_ne_top_mem_polarCone_recessionCone {C : Set H} (hC : C.Nonempty) {y : H}
    (hy : supportFun (innerₗ H) C y ≠ ⊤) :
    y ∈ Metric.polarCone (Set.recessionCone ℝ C : Set H) := by
  rw [Metric.mem_polarCone_iff]
  intro v hv
  obtain ⟨x₀, hx₀⟩ := hC
  have hbot : supportFun (innerₗ H) C y ≠ ⊥ := supportFun_ne_bot ⟨x₀, hx₀⟩ y
  set M : ℝ := (supportFun (innerₗ H) C y).toReal
  have hM : (M : EReal) = supportFun (innerₗ H) C y := EReal.coe_toReal hy hbot
  by_contra! hpos
  let t : ℝ := (|M - ⟪x₀, y⟫_ℝ| + 1) / ⟪v, y⟫_ℝ
  have hvy_pos : 0 < ⟪v, y⟫_ℝ := by rwa [real_inner_comm] at hpos
  have ht_nonneg : 0 ≤ t := by positivity
  have hmem : x₀ + t • v ∈ C := (Set.mem_recessionCone).1 hv x₀ hx₀ t ht_nonneg
  have hle : (innerₗ H (x₀ + t • v) y : EReal) ≤ (M : EReal) := by
    rw [hM]; exact le_supportFun (innerₗ H) hmem y
  rw [EReal.coe_le_coe_iff, innerₗ_apply_apply, inner_add_left, real_inner_smul_left] at hle
  have hmul : t * ⟪v, y⟫_ℝ = |M - ⟪x₀, y⟫_ℝ| + 1 := by
    dsimp only [t]; exact div_mul_cancel₀ _ hvy_pos.ne'
  linarith [le_abs_self (M - ⟪x₀, y⟫_ℝ)]

end SupportFunCalculus

end VariationalAnalysis

/-! ### Support-Function Subdifferential Inversion and Seeger's Theorem -/

namespace MonotoneOperator

open Filter Set Topology
open scoped Pointwise InnerProductSpace

section SupportNormalDuality

private lemma subdifferential_charIndicator_eq_convexNormalCone {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (K : Set H) :
    TauCeti.subdifferential (innerₗ H) (VariationalAnalysis.charIndicator K) =
      VariationalAnalysis.convexNormalCone K := by
  funext x; ext y
  rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff,
    VariationalAnalysis.mem_convexNormalCone_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ by
    rw [innerₗ_apply_apply, real_inner_comm]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Support-function / normal-cone subdifferential duality**: for any convex subset
$S \subseteq H$ of a real Hilbert space, $\partial \sigma_S = N_{\overline{S}}^{-1}$. -/
theorem subdifferential_supportFun_eq_opInv_convexNormalCone_closure {S : Set H}
    (hS_conv : Convex ℝ S) :
    TauCeti.subdifferential (innerₗ H) (VariationalAnalysis.supportFun (innerₗ H) S) =
      opInv (VariationalAnalysis.convexNormalCone (closure S)) := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · funext y; ext x
    rw [mem_opInv_iff, closure_empty,
      VariationalAnalysis.convexNormalCone_of_notMem (Set.notMem_empty x),
      TauCeti.subdifferential_eq_empty_of_eq_bot (innerₗ H)
        (VariationalAnalysis.supportFun_empty (innerₗ H) y)]
    rfl
  · set K : Set H := closure S
    have hK_ne : K.Nonempty := hS_ne.mono subset_closure
    have hK_closed : IsClosed K := isClosed_closure
    have hK_conv : Convex ℝ K := hS_conv.closure
    obtain ⟨x₀, hx₀⟩ := hK_ne
    have hprop_ind :
        VariationalAnalysis.IsProperPotential (VariationalAnalysis.charIndicator K) :=
      ⟨VariationalAnalysis.charIndicator_ne_bot K, x₀, by
        rw [VariationalAnalysis.charIndicator_of_mem hx₀]; exact EReal.coe_ne_top 0⟩
    have hconv_ind :
        Convex ℝ {q : H × ℝ | VariationalAnalysis.charIndicator K q.1 ≤ (q.2 : EReal)} :=
      VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr hK_conv
    have hlsc_ind : LowerSemicontinuous (VariationalAnalysis.charIndicator K) :=
      VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr hK_closed
    have hreg := VariationalAnalysis.fenchelConjugate_innerₗ_regularity (H := H)
      hprop_ind hconv_ind hlsc_ind
    rw [VariationalAnalysis.fenchelConjugate_charIndicator (innerₗ H) K] at hreg
    have hop := VariationalAnalysis.opInv_subdifferential_fenchelConjugate
      hreg.1 hreg.2.1 hreg.2.2
    rw [VariationalAnalysis.fenchelConjugate_innerₗ_supportFun_eq_charIndicator
      hK_conv hK_closed, subdifferential_charIndicator_eq_convexNormalCone K] at hop
    rw [← VariationalAnalysis.supportFun_closure S, ← hop]

/-- Pointwise equivalence for convex support-function subgradients:
$x \in \partial \sigma_S(y) \iff y \in N_{\overline{S}}(x)$. -/
theorem mem_subdifferential_supportFun_iff_mem_convexNormalCone_closure {S : Set H}
    (hS_conv : Convex ℝ S) {y x : H} :
    x ∈ TauCeti.subdifferential (innerₗ H) (VariationalAnalysis.supportFun (innerₗ H) S) y ↔
      y ∈ VariationalAnalysis.convexNormalCone (closure S) x := by
  rw [← mem_opInv_iff (A := VariationalAnalysis.convexNormalCone (closure S)),
    ← subdifferential_supportFun_eq_opInv_convexNormalCone_closure hS_conv]

end SupportNormalDuality

/-! ### Seeger's Alternating Projection Iteration -/

section SeegerDefs

variable {H : Type*} [SeminormedAddCommGroup H]

/-- Right iterate sequence $(d_n)_{n \ge 0}$ of Seeger's alternating projection algorithm, given
by $d_0 := \text{initial } d_0$ and $d_{n+1} = P_D(x - P_C(x - d_n))$. -/
noncomputable def seegerRight (C D : Set H) (x d₀ : H) : ℕ → H
  | 0 => d₀
  | n + 1 =>
    Metric.nearestPointProj D (x - Metric.nearestPointProj C (x - seegerRight C D x d₀ n))

/-- Definitional unfolding of `MonotoneOperator.seegerRight`. -/
theorem seegerRight_def (C D : Set H) (x d₀ : H) :
    ∀ n : ℕ, seegerRight C D x d₀ n =
      match n with
      | 0 => d₀
      | m + 1 =>
        Metric.nearestPointProj D
          (x - Metric.nearestPointProj C (x - seegerRight C D x d₀ m))
  | 0 => by rfl
  | _ + 1 => by rfl

/-- Base step of `MonotoneOperator.seegerRight`: $d_0$ equals the initial vector. -/
@[simp, grind =]
theorem seegerRight_zero (C D : Set H) (x d₀ : H) : seegerRight C D x d₀ 0 = d₀ := by rfl

/-- Recursive step of `MonotoneOperator.seegerRight`. -/
@[simp, grind =]
theorem seegerRight_succ (C D : Set H) (x d₀ : H) (n : ℕ) :
    seegerRight C D x d₀ (n + 1) =
      Metric.nearestPointProj D
        (x - Metric.nearestPointProj C (x - seegerRight C D x d₀ n)) := by rfl

/-- Left iterate sequence $(c_n)_{n \ge 0}$ of Seeger's alternating projection algorithm,
satisfying $c_0 = P_C(x - d_0)$ and $c_{n+1} = P_C(x - d_n)$ for all $n \ge 0$. -/
noncomputable def seegerLeft (C D : Set H) (x d₀ : H) (n : ℕ) : H :=
  Metric.nearestPointProj C (x - seegerRight C D x d₀ (n - 1))

/-- Definitional unfolding of `MonotoneOperator.seegerLeft`. -/
theorem seegerLeft_def (C D : Set H) (x d₀ : H) :
    seegerLeft C D x d₀ =
      fun n ↦ Metric.nearestPointProj C (x - seegerRight C D x d₀ (n - 1)) := by rfl

/-- Initial evaluation of `MonotoneOperator.seegerLeft`. -/
@[simp, grind =]
theorem seegerLeft_zero (C D : Set H) (x d₀ : H) :
    seegerLeft C D x d₀ 0 = Metric.nearestPointProj C (x - d₀) := by rfl

/-- Recursive step of `MonotoneOperator.seegerLeft`: $c_{n+1} = P_C(x - d_n)$. -/
@[simp, grind =]
theorem seegerLeft_succ (C D : Set H) (x d₀ : H) (n : ℕ) :
    seegerLeft C D x d₀ (n + 1) = Metric.nearestPointProj C (x - seegerRight C D x d₀ n) := by
  rfl

/-- Coupled projection equation relating $d_{n+1}$ and $c_{n+1}$:
$d_{n+1} = P_D(x - c_{n+1})$. -/
theorem seegerRight_succ_eq_proj_sub_seegerLeft (C D : Set H) (x d₀ : H) (n : ℕ) :
    seegerRight C D x d₀ (n + 1) =
      Metric.nearestPointProj D (x - seegerLeft C D x d₀ (n + 1)) := by rfl

/-- Sum sequence $s_n := c_n + d_n$ of Seeger's alternating projection algorithm. -/
noncomputable def seegerSum (C D : Set H) (x d₀ : H) (n : ℕ) : H :=
  seegerLeft C D x d₀ n + seegerRight C D x d₀ n

/-- Definitional unfolding of `MonotoneOperator.seegerSum`. -/
theorem seegerSum_def (C D : Set H) (x d₀ : H) :
    seegerSum C D x d₀ = fun n ↦ seegerLeft C D x d₀ n + seegerRight C D x d₀ n := by rfl

/-- Pointwise evaluation formula for `MonotoneOperator.seegerSum`. -/
@[simp, grind =]
theorem seegerSum_apply (C D : Set H) (x d₀ : H) (n : ℕ) :
    seegerSum C D x d₀ n = seegerLeft C D x d₀ n + seegerRight C D x d₀ n := by rfl

end SeegerDefs

/-! ### Convergence Proof Without Boundedness Assumptions -/

section SeegerConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma metricProjSet_nonempty_of_isClosed_convex {S : Set H} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (y : H) :
    (Metric.metricProjSet S y).Nonempty := by
  have hunp : y ∈ Metric.unpSet S := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hS_ne hS_closed hS_conv]; trivial
  exact Metric.metricProjSet_nonempty_of_mem_unpSet hunp

private lemma nearestPointProj_mem_of_isClosed_convex {S : Set H} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (y : H) :
    Metric.nearestPointProj S y ∈ S :=
  Metric.nearestPointProj_mem (metricProjSet_nonempty_of_isClosed_convex hS_ne hS_closed hS_conv y)

omit [CompleteSpace H] in
private lemma inner_sub_nearestPointProj_le_zero_of_nonempty {S : Set H} (hS_conv : Convex ℝ S)
    {y : H} (hne : (Metric.metricProjSet S y).Nonempty) {q : H} (hq : q ∈ S) :
    ⟪y - Metric.nearestPointProj S y, q - Metric.nearestPointProj S y⟫_ℝ ≤ 0 :=
  ((Metric.mem_metricProjSet_iff_inner_le_zero hS_conv).mp
    (Metric.nearestPointProj_mem_metricProjSet hne)).2 q hq

private lemma inner_sub_nearestPointProj_le_zero {S : Set H} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (y : H) {q : H} (hq : q ∈ S) :
    ⟪y - Metric.nearestPointProj S y, q - Metric.nearestPointProj S y⟫_ℝ ≤ 0 :=
  inner_sub_nearestPointProj_le_zero_of_nonempty hS_conv
    (metricProjSet_nonempty_of_isClosed_convex hS_ne hS_closed hS_conv y) hq

/-- Every left Seeger iterate $c_n$ belongs to $C$. -/
theorem seegerLeft_mem {C D : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (x d₀ : H) (n : ℕ) :
    seegerLeft C D x d₀ n ∈ C := by
  rw [seegerLeft_def]
  exact nearestPointProj_mem_of_isClosed_convex hC_ne hC_closed hC_conv _

/-- Every positive-index right Seeger iterate $d_{n+1}$ belongs to $D$. -/
theorem seegerRight_succ_mem {C D : Set H} (hD_ne : D.Nonempty) (hD_closed : IsClosed D)
    (hD_conv : Convex ℝ D) (x d₀ : H) (n : ℕ) :
    seegerRight C D x d₀ (n + 1) ∈ D := by
  rw [seegerRight_succ_eq_proj_sub_seegerLeft]
  exact nearestPointProj_mem_of_isClosed_convex hD_ne hD_closed hD_conv _

/-- Every positive-index Seeger sum $c_{n+1} + d_{n+1}$ belongs to $C + D$. -/
theorem seegerSum_succ_mem_add {C D : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hD_ne : D.Nonempty) (hD_closed : IsClosed D)
    (hD_conv : Convex ℝ D) (x d₀ : H) (n : ℕ) :
    seegerSum C D x d₀ (n + 1) ∈ C + D :=
  Set.add_mem_add (seegerLeft_mem hC_ne hC_closed hC_conv x d₀ (n + 1))
    (seegerRight_succ_mem hD_ne hD_closed hD_conv x d₀ n)

omit [CompleteSpace H] in
private lemma seeger_norm_sub_sq_add_le_of_convex {C D : Set H} (hC_conv : Convex ℝ C)
    (hD_conv : Convex ℝ D) (x d₀ : H)
    (hC_proj : ∀ n : ℕ, (Metric.metricProjSet C (x - seegerRight C D x d₀ n)).Nonempty)
    (hD_proj : ∀ n : ℕ, (Metric.metricProjSet D (x - seegerLeft C D x d₀ (n + 1))).Nonempty)
    (n : ℕ) :
    ‖x - seegerSum C D x d₀ (n + 2)‖ ^ 2 +
        ‖seegerLeft C D x d₀ (n + 2) - seegerLeft C D x d₀ (n + 1)‖ ^ 2 +
        ‖seegerRight C D x d₀ (n + 2) - seegerRight C D x d₀ (n + 1)‖ ^ 2 ≤
      ‖x - seegerSum C D x d₀ (n + 1)‖ ^ 2 := by
  let c₁ : H := seegerLeft C D x d₀ (n + 1)
  let c₂ : H := seegerLeft C D x d₀ (n + 2)
  let d₁ : H := seegerRight C D x d₀ (n + 1)
  let d₂ : H := seegerRight C D x d₀ (n + 2)
  let r₁ : H := x - (c₁ + d₁)
  let rHalf : H := x - (c₂ + d₁)
  let r₂ : H := x - (c₂ + d₂)
  have hc₁_mem : c₁ ∈ C := by
    dsimp only [c₁]; rw [seegerLeft_succ]; exact Metric.nearestPointProj_mem (hC_proj n)
  have hd₁_mem : d₁ ∈ D := by
    dsimp only [d₁]; rw [seegerRight_succ_eq_proj_sub_seegerLeft]
    exact Metric.nearestPointProj_mem (hD_proj n)
  have h1 : ⟪rHalf, c₁ - c₂⟫_ℝ ≤ 0 := by
    have hle := inner_sub_nearestPointProj_le_zero_of_nonempty hC_conv (hC_proj (n + 1)) hc₁_mem
    have hc₂_eq : Metric.nearestPointProj C (x - d₁) = c₂ :=
      (seegerLeft_succ C D x d₀ (n + 1)).symm
    have hres : (x - d₁) - c₂ = rHalf := by dsimp only [rHalf]; abel
    rwa [hc₂_eq, hres] at hle
  have h2 : ⟪r₂, d₁ - d₂⟫_ℝ ≤ 0 := by
    have hle := inner_sub_nearestPointProj_le_zero_of_nonempty hD_conv (hD_proj (n + 1)) hd₁_mem
    have hd₂_eq : Metric.nearestPointProj D (x - c₂) = d₂ :=
      (seegerRight_succ_eq_proj_sub_seegerLeft C D x d₀ (n + 1)).symm
    have hres : (x - c₂) - d₂ = r₂ := by dsimp only [r₂]; abel
    rwa [hd₂_eq, hres] at hle
  have hstep1 : ‖rHalf‖ ^ 2 + ‖c₂ - c₁‖ ^ 2 ≤ ‖r₁‖ ^ 2 := by
    have hsplit : r₁ = rHalf - (c₁ - c₂) := by dsimp only [r₁, rHalf]; abel
    have hnorm : ‖r₁‖ ^ 2 = ‖rHalf‖ ^ 2 - 2 * ⟪rHalf, c₁ - c₂⟫_ℝ + ‖c₂ - c₁‖ ^ 2 := by
      rw [hsplit, norm_sub_sq_real, norm_sub_rev c₁ c₂]
    linarith
  have hstep2 : ‖r₂‖ ^ 2 + ‖d₂ - d₁‖ ^ 2 ≤ ‖rHalf‖ ^ 2 := by
    have hsplit : rHalf = r₂ - (d₁ - d₂) := by dsimp only [rHalf, r₂]; abel
    have hnorm : ‖rHalf‖ ^ 2 = ‖r₂‖ ^ 2 - 2 * ⟪r₂, d₁ - d₂⟫_ℝ + ‖d₂ - d₁‖ ^ 2 := by
      rw [hsplit, norm_sub_sq_real, norm_sub_rev d₁ d₂]
    linarith
  have hs₁ : x - seegerSum C D x d₀ (n + 1) = r₁ := by
    dsimp only [r₁, c₁, d₁]; rw [seegerSum_apply]
  have hs₂ : x - seegerSum C D x d₀ (n + 2) = r₂ := by
    dsimp only [r₂, c₂, d₂]; rw [seegerSum_apply]
  rw [hs₁, hs₂]; linarith

/-- **One-step residual norm-squared descent** for Seeger's alternating projection algorithm:
for all $n \ge 0$,
$\|x - s_{n+2}\|^2 + \|c_{n+2} - c_{n+1}\|^2 + \|d_{n+2} - d_{n+1}\|^2 \le \|x - s_{n+1}\|^2$. -/
theorem seeger_norm_sub_sq_add_le {C D : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hD_ne : D.Nonempty) (hD_closed : IsClosed D)
    (hD_conv : Convex ℝ D) (x d₀ : H) (n : ℕ) :
    ‖x - seegerSum C D x d₀ (n + 2)‖ ^ 2 +
        ‖seegerLeft C D x d₀ (n + 2) - seegerLeft C D x d₀ (n + 1)‖ ^ 2 +
        ‖seegerRight C D x d₀ (n + 2) - seegerRight C D x d₀ (n + 1)‖ ^ 2 ≤
      ‖x - seegerSum C D x d₀ (n + 1)‖ ^ 2 :=
  seeger_norm_sub_sq_add_le_of_convex hC_conv hD_conv x d₀
    (fun _ ↦ metricProjSet_nonempty_of_isClosed_convex hC_ne hC_closed hC_conv _)
    (fun _ ↦ metricProjSet_nonempty_of_isClosed_convex hD_ne hD_closed hD_conv _) n

omit [CompleteSpace H] in
private lemma antitone_norm_sub_seegerSum_succ_of_convex {C D : Set H} (hC_conv : Convex ℝ C)
    (hD_conv : Convex ℝ D) (x d₀ : H)
    (hC_proj : ∀ n : ℕ, (Metric.metricProjSet C (x - seegerRight C D x d₀ n)).Nonempty)
    (hD_proj : ∀ n : ℕ, (Metric.metricProjSet D (x - seegerLeft C D x d₀ (n + 1))).Nonempty) :
    Antitone (fun n : ℕ ↦ ‖x - seegerSum C D x d₀ (n + 1)‖) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hdesc := seeger_norm_sub_sq_add_le_of_convex hC_conv hD_conv x d₀ hC_proj hD_proj n
  have hsq : ‖x - seegerSum C D x d₀ (n + 2)‖ ^ 2 ≤ ‖x - seegerSum C D x d₀ (n + 1)‖ ^ 2 := by
    linarith [sq_nonneg ‖seegerLeft C D x d₀ (n + 2) - seegerLeft C D x d₀ (n + 1)‖,
      sq_nonneg ‖seegerRight C D x d₀ (n + 2) - seegerRight C D x d₀ (n + 1)‖]
  nlinarith [norm_nonneg (x - seegerSum C D x d₀ (n + 2)),
    norm_nonneg (x - seegerSum C D x d₀ (n + 1))]

/-- Monotonicity of the residual norms $\|x - s_{n+1}\|$ in Seeger's algorithm. -/
theorem antitone_norm_sub_seegerSum_succ {C D : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hD_ne : D.Nonempty)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (x d₀ : H) :
    Antitone (fun n : ℕ ↦ ‖x - seegerSum C D x d₀ (n + 1)‖) :=
  antitone_norm_sub_seegerSum_succ_of_convex hC_conv hD_conv x d₀
    (fun _ ↦ metricProjSet_nonempty_of_isClosed_convex hC_ne hC_closed hC_conv _)
    (fun _ ↦ metricProjSet_nonempty_of_isClosed_convex hD_ne hD_closed hD_conv _)

omit [CompleteSpace H] in
private lemma summable_norm_seegerLeft_succ_sub_sq_of_convex {C D : Set H} (hC_conv : Convex ℝ C)
    (hD_conv : Convex ℝ D) (x d₀ : H)
    (hC_proj : ∀ n : ℕ, (Metric.metricProjSet C (x - seegerRight C D x d₀ n)).Nonempty)
    (hD_proj : ∀ n : ℕ, (Metric.metricProjSet D (x - seegerLeft C D x d₀ (n + 1))).Nonempty) :
    Summable (fun n : ℕ ↦ ‖seegerLeft C D x d₀ (n + 2) - seegerLeft C D x d₀ (n + 1)‖ ^ 2) := by
  refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
    (c := ‖x - seegerSum C D x d₀ 1‖ ^ 2) fun N ↦ ?_
  have hstep : ∀ k : ℕ, ‖seegerLeft C D x d₀ (k + 2) - seegerLeft C D x d₀ (k + 1)‖ ^ 2 ≤
      ‖x - seegerSum C D x d₀ (k + 1)‖ ^ 2 - ‖x - seegerSum C D x d₀ (k + 2)‖ ^ 2 := fun k ↦ by
    have hdesc := seeger_norm_sub_sq_add_le_of_convex hC_conv hD_conv x d₀ hC_proj hD_proj k
    linarith [sq_nonneg ‖seegerRight C D x d₀ (k + 2) - seegerRight C D x d₀ (k + 1)‖]
  calc ∑ k ∈ Finset.range N, ‖seegerLeft C D x d₀ (k + 2) - seegerLeft C D x d₀ (k + 1)‖ ^ 2
      ≤ ∑ k ∈ Finset.range N,
          (‖x - seegerSum C D x d₀ (k + 1)‖ ^ 2 - ‖x - seegerSum C D x d₀ (k + 2)‖ ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
    _ = ‖x - seegerSum C D x d₀ 1‖ ^ 2 - ‖x - seegerSum C D x d₀ (N + 1)‖ ^ 2 := by
        induction N with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    _ ≤ ‖x - seegerSum C D x d₀ 1‖ ^ 2 :=
        sub_le_self _ (sq_nonneg _)

/-- Square-summability of the left-iterate differences $\|c_{n+2} - c_{n+1}\|^2$. -/
theorem summable_norm_seegerLeft_succ_sub_sq {C D : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hD_ne : D.Nonempty)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (x d₀ : H) :
    Summable (fun n : ℕ ↦ ‖seegerLeft C D x d₀ (n + 2) - seegerLeft C D x d₀ (n + 1)‖ ^ 2) :=
  summable_norm_seegerLeft_succ_sub_sq_of_convex hC_conv hD_conv x d₀
    (fun _ ↦ metricProjSet_nonempty_of_isClosed_convex hC_ne hC_closed hC_conv _)
    (fun _ ↦ metricProjSet_nonempty_of_isClosed_convex hD_ne hD_closed hD_conv _)

omit [CompleteSpace H] in
private lemma summable_norm_seegerRight_succ_sub_sq_of_convex {C D : Set H} (hC_conv : Convex ℝ C)
    (hD_conv : Convex ℝ D) (x d₀ : H)
    (hC_proj : ∀ n : ℕ, (Metric.metricProjSet C (x - seegerRight C D x d₀ n)).Nonempty)
    (hD_proj : ∀ n : ℕ, (Metric.metricProjSet D (x - seegerLeft C D x d₀ (n + 1))).Nonempty) :
    Summable (fun n : ℕ ↦ ‖seegerRight C D x d₀ (n + 2) - seegerRight C D x d₀ (n + 1)‖ ^ 2) := by
  refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
    (c := ‖x - seegerSum C D x d₀ 1‖ ^ 2) fun N ↦ ?_
  have hstep : ∀ k : ℕ, ‖seegerRight C D x d₀ (k + 2) - seegerRight C D x d₀ (k + 1)‖ ^ 2 ≤
      ‖x - seegerSum C D x d₀ (k + 1)‖ ^ 2 - ‖x - seegerSum C D x d₀ (k + 2)‖ ^ 2 := fun k ↦ by
    have hdesc := seeger_norm_sub_sq_add_le_of_convex hC_conv hD_conv x d₀ hC_proj hD_proj k
    linarith [sq_nonneg ‖seegerLeft C D x d₀ (k + 2) - seegerLeft C D x d₀ (k + 1)‖]
  calc ∑ k ∈ Finset.range N, ‖seegerRight C D x d₀ (k + 2) - seegerRight C D x d₀ (k + 1)‖ ^ 2
      ≤ ∑ k ∈ Finset.range N,
          (‖x - seegerSum C D x d₀ (k + 1)‖ ^ 2 - ‖x - seegerSum C D x d₀ (k + 2)‖ ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
    _ = ‖x - seegerSum C D x d₀ 1‖ ^ 2 - ‖x - seegerSum C D x d₀ (N + 1)‖ ^ 2 := by
        induction N with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    _ ≤ ‖x - seegerSum C D x d₀ 1‖ ^ 2 :=
        sub_le_self _ (sq_nonneg _)

/-- Square-summability of the right-iterate differences $\|d_{n+2} - d_{n+1}\|^2$. -/
theorem summable_norm_seegerRight_succ_sub_sq {C D : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hD_ne : D.Nonempty)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (x d₀ : H) :
    Summable (fun n : ℕ ↦ ‖seegerRight C D x d₀ (n + 2) - seegerRight C D x d₀ (n + 1)‖ ^ 2) :=
  summable_norm_seegerRight_succ_sub_sq_of_convex hC_conv hD_conv x d₀
    (fun _ ↦ metricProjSet_nonempty_of_isClosed_convex hC_ne hC_closed hC_conv _)
    (fun _ ↦ metricProjSet_nonempty_of_isClosed_convex hD_ne hD_closed hD_conv _)

/-- The consecutive left-iterate differences satisfy $c_{n+2} - c_{n+1} \to 0$. -/
theorem tendsto_seegerLeft_succ_sub_zero {C D : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hD_ne : D.Nonempty)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (x d₀ : H) :
    Tendsto (fun n : ℕ ↦ seegerLeft C D x d₀ (n + 2) - seegerLeft C D x d₀ (n + 1))
      atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ ↦
      ‖seegerLeft C D x d₀ (n + 2) - seegerLeft C D x d₀ (n + 1)‖ ^ 2) atTop (𝓝 0) :=
    (summable_norm_seegerLeft_succ_sub_sq hC_ne hC_closed hC_conv hD_ne hD_closed hD_conv
      x d₀).tendsto_atTop_zero
  have hnorm : Tendsto (fun n : ℕ ↦
      ‖seegerLeft C D x d₀ (n + 2) - seegerLeft C D x d₀ (n + 1)‖) atTop (𝓝 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hcomp
    exact hcomp.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- The consecutive right-iterate differences satisfy $d_{n+2} - d_{n+1} \to 0$. -/
theorem tendsto_seegerRight_succ_sub_zero {C D : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hD_ne : D.Nonempty)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (x d₀ : H) :
    Tendsto (fun n : ℕ ↦ seegerRight C D x d₀ (n + 2) - seegerRight C D x d₀ (n + 1))
      atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ ↦
      ‖seegerRight C D x d₀ (n + 2) - seegerRight C D x d₀ (n + 1)‖ ^ 2) atTop (𝓝 0) :=
    (summable_norm_seegerRight_succ_sub_sq hC_ne hC_closed hC_conv hD_ne hD_closed hD_conv
      x d₀).tendsto_atTop_zero
  have hnorm : Tendsto (fun n : ℕ ↦
      ‖seegerRight C D x d₀ (n + 2) - seegerRight C D x d₀ (n + 1)‖) atTop (𝓝 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hcomp
    exact hcomp.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

private lemma sum_le_sqrt_card_mul_sqrt_sum_sq {s : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s, f i ≤ Real.sqrt s.card * Real.sqrt (∑ i ∈ s, f i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hnonneg : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i _ ↦ hf i
  calc ∑ i ∈ s, f i
      = Real.sqrt ((∑ i ∈ s, f i) ^ 2) := (Real.sqrt_sq hnonneg).symm
    _ ≤ Real.sqrt ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt s.card * Real.sqrt (∑ i ∈ s, f i ^ 2) :=
        Real.sqrt_mul (Nat.cast_nonneg s.card) _

private lemma tendsto_cesaro_mul_sum_sq_summable {α β : ℕ → ℝ} (hα_nn : ∀ k, 0 ≤ α k)
    (hβ_nn : ∀ k, 0 ≤ β k) (hα_sum : Summable (fun k ↦ α k ^ 2))
    (hβ_sum : Summable (fun k ↦ β k ^ 2)) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun N : ℕ ↦
      (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, β k * (a + ∑ j ∈ Finset.range (k + 1), α j))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set Sα : ℝ := ∑' k, α k ^ 2
  have hSα_nn : 0 ≤ Sα := tsum_nonneg fun _ ↦ sq_nonneg _
  set M : ℝ := Real.sqrt Sα + 1
  have hM_pos : 0 < M := by positivity
  set δ : ℝ := ε / (2 * M)
  have hδ_pos : 0 < δ := by positivity
  have hβ_lim : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, β k ^ 2) atTop
      (𝓝 (∑' k, β k ^ 2)) := hβ_sum.hasSum.tendsto_sum_nat
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hβ_lim (δ ^ 2) (sq_pos_of_pos hδ_pos)
  have htail_lt : ∀ {N : ℕ}, K ≤ N → ∑ k ∈ Finset.Ico K N, β k ^ 2 < δ ^ 2 := fun {N} hKN ↦ by
    have hsplit : ∑ k ∈ Finset.range K, β k ^ 2 + ∑ k ∈ Finset.Ico K N, β k ^ 2 =
        ∑ k ∈ Finset.range N, β k ^ 2 := Finset.sum_range_add_sum_Ico (fun k ↦ β k ^ 2) hKN
    have hle_tsum : ∑ k ∈ Finset.range N, β k ^ 2 ≤ ∑' k, β k ^ 2 :=
      hβ_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _
    have hdist := hK K le_rfl
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
      (hβ_sum.sum_le_tsum (Finset.range K) fun _ _ ↦ sq_nonneg _))] at hdist
    linarith
  set C_K : ℝ := ∑ k ∈ Finset.range K, β k * (a + ∑ j ∈ Finset.range (k + 1), α j)
  have hC_K_nn : 0 ≤ C_K :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hβ_nn k)
      (add_nonneg ha (Finset.sum_nonneg fun j _ ↦ hα_nn j))
  have hvan : Tendsto (fun N : ℕ ↦ C_K / (N : ℝ) + a * δ / Real.sqrt N) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ C_K / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun N : ℕ ↦ a * δ / Real.sqrt N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using h1.add h2
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hvan (ε / 2) (half_pos hε)
  refine ⟨max (max K 1) N₀, fun N hN ↦ ?_⟩
  have hKN : K ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN1 : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNN₀ : N₀ ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hsum_α : ∀ k ∈ Finset.Ico K N,
      ∑ j ∈ Finset.range (k + 1), α j ≤ Real.sqrt N * Real.sqrt Sα := fun k hk ↦ by
    have hk_lt : k < N := (Finset.mem_Ico.1 hk).2
    calc ∑ j ∈ Finset.range (k + 1), α j
        ≤ ∑ j ∈ Finset.range N, α j :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.succ_le_of_lt hk_lt)) fun j _ _ ↦ hα_nn j
      _ ≤ Real.sqrt (Finset.range N).card *
            Real.sqrt (∑ j ∈ Finset.range N, α j ^ 2) :=
          sum_le_sqrt_card_mul_sqrt_sum_sq hα_nn
      _ ≤ Real.sqrt N * Real.sqrt Sα := by
          rw [Finset.card_range]
          exact mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (hα_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _))
            (Real.sqrt_nonneg N)
  have hsum_β : ∑ k ∈ Finset.Ico K N, β k ≤ Real.sqrt N * δ := by
    calc ∑ k ∈ Finset.Ico K N, β k
        ≤ Real.sqrt (Finset.Ico K N).card *
            Real.sqrt (∑ k ∈ Finset.Ico K N, β k ^ 2) :=
          sum_le_sqrt_card_mul_sqrt_sum_sq hβ_nn
      _ ≤ Real.sqrt N * δ := by
          have hcard : ((Finset.Ico K N).card : ℝ) ≤ (N : ℝ) := by
            rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le N K
          have hsqrt_sq : Real.sqrt (∑ k ∈ Finset.Ico K N, β k ^ 2) ≤ δ := by
            rw [← Real.sqrt_sq hδ_pos.le]
            exact Real.sqrt_le_sqrt (htail_lt hKN).le
          exact mul_le_mul (Real.sqrt_le_sqrt hcard) hsqrt_sq (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg N)
  have hsplit :
      ∑ k ∈ Finset.range N, β k * (a + ∑ j ∈ Finset.range (k + 1), α j) =
        C_K + ∑ k ∈ Finset.Ico K N, β k * (a + ∑ j ∈ Finset.range (k + 1), α j) :=
    (Finset.sum_range_add_sum_Ico _ hKN).symm
  have htail_bd :
      ∑ k ∈ Finset.Ico K N, β k * (a + ∑ j ∈ Finset.range (k + 1), α j) ≤
        (a + Real.sqrt N * Real.sqrt Sα) * (Real.sqrt N * δ) := by
    calc ∑ k ∈ Finset.Ico K N, β k * (a + ∑ j ∈ Finset.range (k + 1), α j)
        ≤ ∑ k ∈ Finset.Ico K N, β k * (a + Real.sqrt N * Real.sqrt Sα) :=
          Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_left (add_le_add le_rfl (hsum_α k hk)) (hβ_nn k)
      _ = (∑ k ∈ Finset.Ico K N, β k) * (a + Real.sqrt N * Real.sqrt Sα) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (Real.sqrt N * δ) * (a + Real.sqrt N * Real.sqrt Sα) :=
          mul_le_mul_of_nonneg_right hsum_β (by positivity)
      _ = (a + Real.sqrt N * Real.sqrt Sα) * (Real.sqrt N * δ) := mul_comm _ _
  have havg_nn :
      0 ≤ (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, β k * (a + ∑ j ∈ Finset.range (k + 1), α j) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hβ_nn k) (add_nonneg ha (Finset.sum_nonneg fun j _ ↦ hα_nn j)))
  have hsq_div : (1 / (N : ℝ)) * (Real.sqrt N * Real.sqrt N) = 1 := by
    rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]; field_simp [hNpos.ne']
  have hdiv_sqrt : (1 / (N : ℝ)) * (a * (Real.sqrt N * δ)) = a * δ / Real.sqrt N := by
    calc (1 / (N : ℝ)) * (a * (Real.sqrt N * δ))
        = a * δ * (Real.sqrt N / (Real.sqrt N * Real.sqrt N)) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]; ring
      _ = a * δ / Real.sqrt N := by rw [div_mul_cancel_left₀ hsqrtN_pos.ne']; ring
  have hbound :
      (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, β k * (a + ∑ j ∈ Finset.range (k + 1), α j) ≤
        (C_K / (N : ℝ) + a * δ / Real.sqrt N) + Real.sqrt Sα * δ := by
    rw [hsplit, mul_add]
    have hmul := mul_le_mul_of_nonneg_left htail_bd (show 0 ≤ 1 / (N : ℝ) by positivity)
    have hrhs :
        (1 / (N : ℝ)) * ((a + Real.sqrt N * Real.sqrt Sα) * (Real.sqrt N * δ)) =
          a * δ / Real.sqrt N + Real.sqrt Sα * δ := by
      calc (1 / (N : ℝ)) * ((a + Real.sqrt N * Real.sqrt Sα) * (Real.sqrt N * δ))
          = (1 / (N : ℝ)) * (a * (Real.sqrt N * δ)) +
              ((1 / (N : ℝ)) * (Real.sqrt N * Real.sqrt N)) * (Real.sqrt Sα * δ) := by ring
        _ = a * δ / Real.sqrt N + Real.sqrt Sα * δ := by rw [hdiv_sqrt, hsq_div, one_mul]
    rw [hrhs] at hmul
    linarith [show (1 / (N : ℝ)) * C_K = C_K / (N : ℝ) by ring]
  have hvan_N : C_K / (N : ℝ) + a * δ / Real.sqrt N < ε / 2 := by
    have hd := hN₀ N hNN₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact hd
  have hrem_bd : Real.sqrt Sα * δ < ε / 2 := by
    have hlt : Real.sqrt Sα < M := lt_add_one (Real.sqrt Sα)
    calc Real.sqrt Sα * δ
        < M * δ := mul_lt_mul_of_pos_right hlt hδ_pos
      _ = ε / 2 := by dsimp only [δ]; field_simp [hM_pos.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg havg_nn]
  linarith

/-- **Seeger's alternating projection theorem under convex orbit-projection existence**: for
convex subsets $C, D \subseteq H$ in a real Hilbert space and arbitrary $x, d_0 \in H$, if the
nearest-point projection sets $\Pi_C(x - d_n)$ and $\Pi_D(x - c_{n+1})$ are nonempty at every
step $n \in \mathbb{N}$, then the sum sequence $s_n = c_n + d_n$ converges strongly to
$P_{\overline{C + D}}(x)$ with no closedness assumption on $C$ or $D$ and no boundedness
assumption on $(c_n)$ or $(d_n)$. -/
theorem tendsto_seegerSum_nearestPointProj_closure_add_of_convex {C D : Set H}
    (hC_conv : Convex ℝ C) (hD_conv : Convex ℝ D) (x d₀ : H)
    (hC_proj : ∀ n : ℕ, (Metric.metricProjSet C (x - seegerRight C D x d₀ n)).Nonempty)
    (hD_proj : ∀ n : ℕ, (Metric.metricProjSet D (x - seegerLeft C D x d₀ (n + 1))).Nonempty) :
    Tendsto (seegerSum C D x d₀) atTop (𝓝 (Metric.nearestPointProj (closure (C + D)) x)) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  set K : Set H := closure (C + D)
  let c : ℕ → H := fun n ↦ seegerLeft C D x d₀ (n + 1)
  let d : ℕ → H := fun n ↦ seegerRight C D x d₀ (n + 1)
  let s : ℕ → H := fun n ↦ seegerSum C D x d₀ (n + 1)
  let r : ℕ → H := fun n ↦ x - s n
  have hc_mem : ∀ n, c n ∈ C := fun n ↦ by
    dsimp only [c]; rw [seegerLeft_succ]; exact Metric.nearestPointProj_mem (hC_proj n)
  have hd_mem : ∀ n, d n ∈ D := fun n ↦ by
    dsimp only [d]; rw [seegerRight_succ_eq_proj_sub_seegerLeft]
    exact Metric.nearestPointProj_mem (hD_proj n)
  have hs_mem : ∀ n, s n ∈ K := fun n ↦
    subset_closure (Set.add_mem_add (hc_mem n) (hd_mem n))
  have hK_ne : K.Nonempty := ⟨s 0, hs_mem 0⟩
  have hK_closed : IsClosed K := isClosed_closure
  have hK_conv : Convex ℝ K := (hC_conv.add hD_conv).closure
  set p : H := Metric.nearestPointProj K x
  set rStar : H := x - p
  have hrStar_le : ∀ n, ‖rStar‖ ≤ ‖r n‖ := fun n ↦ by
    have hunp : x ∈ Metric.unpSet K := by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex hK_ne hK_closed hK_conv]; trivial
    have hdist := Metric.dist_nearestPointProj_le
      (Metric.metricProjSet_nonempty_of_mem_unpSet hunp) (hs_mem n)
    simpa [dist_eq_norm, rStar, r] using hdist
  have hproj_pyth : ∀ n, ‖s n - p‖ ^ 2 ≤ ‖r n‖ ^ 2 - ‖rStar‖ ^ 2 := fun n ↦ by
    have hnorm := inner_sub_nearestPointProj_le_zero hK_ne hK_closed hK_conv x (hs_mem n)
    have hr_sub : s n - p = rStar - r n := by dsimp only [rStar, r]; abel
    have hinner : ‖rStar‖ ^ 2 ≤ ⟪rStar, r n⟫_ℝ := by
      rw [hr_sub, inner_sub_right, real_inner_self_eq_norm_sq] at hnorm
      linarith
    rw [hr_sub, norm_sub_sq_real]
    linarith
  have hant : Antitone (fun n : ℕ ↦ ‖r n‖) :=
    antitone_norm_sub_seegerSum_succ_of_convex hC_conv hD_conv x d₀ hC_proj hD_proj
  have hr_le_r0 : ∀ n, ‖r n‖ ≤ ‖r 0‖ := fun n ↦ hant (Nat.zero_le n)
  let α : ℕ → ℝ := fun k ↦ ‖c (k + 1) - c k‖
  let β : ℕ → ℝ := fun k ↦ ‖d (k + 1) - d k‖
  have hα_sum : Summable (fun k ↦ α k ^ 2) :=
    summable_norm_seegerLeft_succ_sub_sq_of_convex hC_conv hD_conv x d₀ hC_proj hD_proj
  have hβ_sum : Summable (fun k ↦ β k ^ 2) :=
    summable_norm_seegerRight_succ_sub_sq_of_convex hC_conv hD_conv x d₀ hC_proj hD_proj
  have hc_bound : ∀ (u : H) (k : ℕ),
      ‖c (k + 1) - u‖ ≤ ‖c 0 - u‖ + ∑ j ∈ Finset.range (k + 1), α j := by
    intro u k
    induction k with
    | zero =>
      simp only [Nat.reduceAdd, Finset.range_one, Finset.sum_singleton, α]
      calc ‖c 1 - u‖ = ‖(c 1 - c 0) + (c 0 - u)‖ := by abel_nf
        _ ≤ ‖c 1 - c 0‖ + ‖c 0 - u‖ := norm_add_le _ _
        _ = ‖c 0 - u‖ + ‖c (0 + 1) - c 0‖ := by ring
    | succ m ih =>
      rw [Finset.sum_range_succ]
      calc ‖c (m + 2) - u‖ = ‖(c (m + 2) - c (m + 1)) + (c (m + 1) - u)‖ := by abel_nf
        _ ≤ ‖c (m + 2) - c (m + 1)‖ + ‖c (m + 1) - u‖ := norm_add_le _ _
        _ ≤ α (m + 1) + (‖c 0 - u‖ + ∑ j ∈ Finset.range (m + 1), α j) :=
            add_le_add le_rfl ih
        _ = ‖c 0 - u‖ + (∑ j ∈ Finset.range (m + 1), α j + α (m + 1)) := by ring
  have hstep_ineq : ∀ {u v : H}, u ∈ C → v ∈ D → ∀ k : ℕ,
      ‖r (k + 1)‖ ^ 2 - ⟪r (k + 1), x - (u + v)⟫_ℝ ≤
        β k * (‖c 0 - u‖ + ∑ j ∈ Finset.range (k + 1), α j) := by
    intro u v hu hv k
    have hc_vi : ⟪(x - d k) - c (k + 1), u - c (k + 1)⟫_ℝ ≤ 0 := by
      have h := inner_sub_nearestPointProj_le_zero_of_nonempty hC_conv (hC_proj (k + 1)) hu
      have hceq : Metric.nearestPointProj C (x - d k) = c (k + 1) :=
        (seegerLeft_succ C D x d₀ (k + 1)).symm
      rwa [hceq] at h
    have hd_vi : ⟪r (k + 1), v - d (k + 1)⟫_ℝ ≤ 0 := by
      have h := inner_sub_nearestPointProj_le_zero_of_nonempty hD_conv (hD_proj (k + 1)) hv
      have hdeq : Metric.nearestPointProj D (x - c (k + 1)) = d (k + 1) :=
        (seegerRight_succ_eq_proj_sub_seegerLeft C D x d₀ (k + 1)).symm
      have hres : (x - c (k + 1)) - d (k + 1) = r (k + 1) := by
        dsimp only [r, s, c, d]; rw [seegerSum_apply]; abel
      rwa [hdeq, hres] at h
    have hsplit : (x - d k) - c (k + 1) = r (k + 1) + (d (k + 1) - d k) := by
      dsimp only [r, s, c, d]; rw [seegerSum_apply]; abel
    rw [hsplit, inner_add_left] at hc_vi
    have hcs : ⟪d (k + 1) - d k, c (k + 1) - u⟫_ℝ ≤
        β k * (‖c 0 - u‖ + ∑ j ∈ Finset.range (k + 1), α j) :=
      (real_inner_le_norm (d (k + 1) - d k) (c (k + 1) - u)).trans
        (mul_le_mul_of_nonneg_left (hc_bound u k) (norm_nonneg _))
    have hcomb : ‖r (k + 1)‖ ^ 2 - ⟪r (k + 1), x - (u + v)⟫_ℝ =
        ⟪r (k + 1), u - c (k + 1)⟫_ℝ + ⟪r (k + 1), v - d (k + 1)⟫_ℝ := by
      rw [← inner_add_right, ← real_inner_self_eq_norm_sq, ← inner_sub_right]
      congr 1; dsimp only [r, s, c, d]; rw [seegerSum_apply]; abel
    have hneg : ⟪d (k + 1) - d k, u - c (k + 1)⟫_ℝ = -⟪d (k + 1) - d k, c (k + 1) - u⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ (‖rStar‖ + ε) ^ 2 - ‖rStar‖ ^ 2 < δ ^ 2 := by
    let ε : ℝ := min 1 (δ ^ 2 / (2 * (2 * ‖rStar‖ + 2)))
    refine ⟨ε, lt_min zero_lt_one (div_pos (sq_pos_of_pos hδ) (by positivity)), ?_⟩
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε2 : ε ≤ δ ^ 2 / (2 * (2 * ‖rStar‖ + 2)) := min_le_right _ _
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (sq_pos_of_pos hδ) (by positivity))
    have hfac : (‖rStar‖ + ε) ^ 2 - ‖rStar‖ ^ 2 = ε * (2 * ‖rStar‖ + ε) := by ring
    rw [hfac]
    have hle1 : ε * (2 * ‖rStar‖ + ε) ≤ ε * (2 * ‖rStar‖ + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
    have hle2 : ε * (2 * ‖rStar‖ + 2) ≤ δ ^ 2 / 2 := by
      calc ε * (2 * ‖rStar‖ + 2)
          ≤ (δ ^ 2 / (2 * (2 * ‖rStar‖ + 2))) * (2 * ‖rStar‖ + 2) :=
            mul_le_mul_of_nonneg_right hε2 (by positivity)
        _ = δ ^ 2 / 2 := by field_simp [show (2 * ‖rStar‖ + 2) ≠ 0 by positivity]
    linarith [sq_pos_of_pos hδ]
  obtain ⟨ε, hε_pos, hε_sq⟩ := hε_ex
  let η : ℝ := ε ^ 2 / (4 * (‖r 0‖ + 1))
  have hη_pos : 0 < η := by positivity
  have hp_clos : p ∈ closure (C + D) :=
    nearestPointProj_mem_of_isClosed_convex hK_ne hK_closed hK_conv x
  obtain ⟨w, hw_mem, hw_dist⟩ := Metric.mem_closure_iff.1 hp_clos η hη_pos
  obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.1 hw_mem
  have hr_approx : ∀ k : ℕ, ‖r (k + 1) - rStar‖ ^ 2 ≤
      2 * (β k * (‖c 0 - u‖ + ∑ j ∈ Finset.range (k + 1), α j)) + 2 * ‖r 0‖ * η := by
    intro k
    have hpw : ‖p - (u + v)‖ < η := by rwa [dist_eq_norm] at hw_dist
    have hin : ⟪r (k + 1), p - (u + v)⟫_ℝ ≤ ‖r 0‖ * η :=
      (real_inner_le_norm (r (k + 1)) (p - (u + v))).trans
        (mul_le_mul (hr_le_r0 (k + 1)) hpw.le (norm_nonneg _) (norm_nonneg _))
    have hsub_eq : x - (u + v) = rStar + (p - (u + v)) := by dsimp only [rStar]; abel
    have hineq := hstep_ineq hu hv k
    rw [hsub_eq, inner_add_right] at hineq
    have hnorm_sq : ‖r (k + 1) - rStar‖ ^ 2 =
        (‖rStar‖ ^ 2 - ‖r (k + 1)‖ ^ 2) + 2 * (‖r (k + 1)‖ ^ 2 - ⟪r (k + 1), rStar⟫_ℝ) := by
      rw [norm_sub_sq_real]; ring
    have hrStar_sq : ‖rStar‖ ^ 2 - ‖r (k + 1)‖ ^ 2 ≤ 0 := by
      have h1 := hrStar_le (k + 1); nlinarith [norm_nonneg rStar, norm_nonneg (r (k + 1))]
    linarith
  have hces := tendsto_cesaro_mul_sum_sq_summable (fun k ↦ norm_nonneg _) (fun k ↦ norm_nonneg _)
    hα_sum hβ_sum (norm_nonneg (c 0 - u))
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hces (ε ^ 2 / 4) (by positivity)
  set N : ℕ := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right _ _
  have havg_bd :
      (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, ‖r (k + 1) - rStar‖ ^ 2 < ε ^ 2 := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hsum_le :
        ∑ k ∈ Finset.range N, ‖r (k + 1) - rStar‖ ^ 2 ≤
          2 * ∑ k ∈ Finset.range N, β k * (‖c 0 - u‖ + ∑ j ∈ Finset.range (k + 1), α j) +
            (N : ℝ) * (2 * ‖r 0‖ * η) := by
      calc ∑ k ∈ Finset.range N, ‖r (k + 1) - rStar‖ ^ 2
          ≤ ∑ k ∈ Finset.range N,
              (2 * (β k * (‖c 0 - u‖ + ∑ j ∈ Finset.range (k + 1), α j)) +
                2 * ‖r 0‖ * η) :=
            Finset.sum_le_sum fun k _ ↦ hr_approx k
        _ = 2 * ∑ k ∈ Finset.range N, β k * (‖c 0 - u‖ + ∑ j ∈ Finset.range (k + 1), α j) +
              (N : ℝ) * (2 * ‖r 0‖ * η) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]
    have hces_N :
        (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
          β k * (‖c 0 - u‖ + ∑ j ∈ Finset.range (k + 1), α j) < ε ^ 2 / 4 := by
      have hd := hN₀ N (le_max_left _ _)
      have hnn : 0 ≤ (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
          β k * (‖c 0 - u‖ + ∑ j ∈ Finset.range (k + 1), α j) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
          mul_nonneg (norm_nonneg _)
            (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun j _ ↦ norm_nonneg _)))
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
    have heta_bd : 2 * ‖r 0‖ * η < ε ^ 2 / 2 := by
      dsimp only [η]
      have hpos : 0 < ‖r 0‖ + 1 := by positivity
      calc 2 * ‖r 0‖ * (ε ^ 2 / (4 * (‖r 0‖ + 1)))
          < 2 * (‖r 0‖ + 1) * (ε ^ 2 / (4 * (‖r 0‖ + 1))) :=
            mul_lt_mul_of_pos_right (by linarith [lt_add_one ‖r 0‖]) (by positivity)
        _ = ε ^ 2 / 2 := by field_simp [hpos.ne']; norm_num
    have hmul_le := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 1 / (N : ℝ) by positivity)
    set S_ces : ℝ := ∑ k ∈ Finset.range N,
      β k * (‖c 0 - u‖ + ∑ j ∈ Finset.range (k + 1), α j)
    have hrhs_eq :
        (1 / (N : ℝ)) * (2 * S_ces + (N : ℝ) * (2 * ‖r 0‖ * η)) =
          2 * ((1 / (N : ℝ)) * S_ces) + 2 * ‖r 0‖ * η := by
      have hinv : (1 / (N : ℝ)) * (N : ℝ) = 1 := one_div_mul_cancel hNpos.ne'
      calc (1 / (N : ℝ)) * (2 * S_ces + (N : ℝ) * (2 * ‖r 0‖ * η))
          = 2 * ((1 / (N : ℝ)) * S_ces) + ((1 / (N : ℝ)) * (N : ℝ)) * (2 * ‖r 0‖ * η) := by
            ring
        _ = 2 * ((1 / (N : ℝ)) * S_ces) + 2 * ‖r 0‖ * η := by rw [hinv, one_mul]
    change (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, ‖r (k + 1) - rStar‖ ^ 2 ≤
      (1 / (N : ℝ)) * (2 * S_ces + (N : ℝ) * (2 * ‖r 0‖ * η)) at hmul_le
    rw [hrhs_eq] at hmul_le
    change (1 / (N : ℝ)) * S_ces < ε ^ 2 / 4 at hces_N
    linarith
  have hex_k : ∃ k ∈ Finset.range N, ‖r (k + 1) - rStar‖ ^ 2 < ε ^ 2 := by
    by_contra hnot
    push Not at hnot
    have hge : (N : ℝ) * ε ^ 2 ≤ ∑ k ∈ Finset.range N, ‖r (k + 1) - rStar‖ ^ 2 := by
      calc (N : ℝ) * ε ^ 2
          = ∑ _ ∈ Finset.range N, ε ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range N, ‖r (k + 1) - rStar‖ ^ 2 := Finset.sum_le_sum hnot
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hmul := mul_le_mul_of_nonneg_left hge (show 0 ≤ 1 / (N : ℝ) by positivity)
    have hlhs : (1 / (N : ℝ)) * ((N : ℝ) * ε ^ 2) = ε ^ 2 := by
      rw [← mul_assoc, one_div_mul_cancel hNpos.ne', one_mul]
    rw [hlhs] at hmul
    linarith
  obtain ⟨k₀, -, hk₀⟩ := hex_k
  have hrk_lt : ‖r (k₀ + 1)‖ < ‖rStar‖ + ε := by
    have hdiff_lt : ‖r (k₀ + 1) - rStar‖ < ε := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hε_pos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hk₀
    calc ‖r (k₀ + 1)‖ = ‖(r (k₀ + 1) - rStar) + rStar‖ := by abel_nf
      _ ≤ ‖r (k₀ + 1) - rStar‖ + ‖rStar‖ := norm_add_le _ _
      _ < ‖rStar‖ + ε := by linarith
  refine ⟨k₀ + 1, fun m hm ↦ ?_⟩
  rw [dist_eq_norm]
  have hm_sq : ‖s m - p‖ ^ 2 < δ ^ 2 := by
    have h1 := hproj_pyth m
    have h2 : ‖r m‖ ≤ ‖r (k₀ + 1)‖ := hant hm
    have h3 : ‖r m‖ ^ 2 ≤ ‖r (k₀ + 1)‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h4 : ‖r (k₀ + 1)‖ ^ 2 < (‖rStar‖ + ε) ^ 2 :=
      pow_lt_pow_left₀ hrk_lt (norm_nonneg _) two_ne_zero
    linarith
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hδ.le]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hm_sq

/-- **Seeger's alternating projection theorem** (`[Seeger 1998]`): for arbitrary nonempty closed
convex subsets $C, D \subseteq H$ in a real Hilbert space and arbitrary $x, d_0 \in H$, the
sum sequence $s_n = c_n + d_n$ converges strongly to $P_{\overline{C + D}}(x)$ with no
boundedness assumption on $(c_n)$ or $(d_n)$. -/
theorem tendsto_seegerSum_nearestPointProj_closure_add {C D : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hD_ne : D.Nonempty)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (x d₀ : H) :
    Tendsto (seegerSum C D x d₀) atTop (𝓝 (Metric.nearestPointProj (closure (C + D)) x)) :=
  tendsto_seegerSum_nearestPointProj_closure_add_of_convex hC_conv hD_conv x d₀
    (fun _ ↦ metricProjSet_nonempty_of_isClosed_convex hC_ne hC_closed hC_conv _)
    (fun _ ↦ metricProjSet_nonempty_of_isClosed_convex hD_ne hD_closed hD_conv _)

/-- **Closedness characterization for global nearest-point existence**: in a real Hilbert space,
a nonempty convex subset $C \subseteq H$ admits a nearest point to every $y \in H$ if and only
if $C$ is closed. Thus closedness in Seeger's theorem is precisely the condition ensuring that
every alternating projection step is globally well-defined. -/
theorem isClosed_iff_forall_metricProjSet_nonempty {C : Set H} (hC_ne : C.Nonempty)
    (hC_conv : Convex ℝ C) :
    IsClosed C ↔ ∀ y : H, (Metric.metricProjSet C y).Nonempty := by
  refine ⟨fun hC_closed y ↦ metricProjSet_nonempty_of_isClosed_convex hC_ne hC_closed hC_conv y,
    fun hproj ↦ ?_⟩
  rw [← closure_subset_iff_isClosed]
  intro y hy
  obtain ⟨p, hp⟩ := hproj y
  have hdist : dist y p = Metric.infDist y C :=
    (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hp).2
  have hinf : Metric.infDist y C = 0 :=
    (Metric.mem_closure_iff_infDist_zero hC_ne).mp hy
  exact (dist_eq_zero.mp (hdist.trans hinf)) ▸ Metric.metricProjSet_subset C y hp

end SeegerConvergence

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Support-function and recession-cone polarity witness on $\mathbb{R}$: for the closed ray
$C = [0, \infty)$, $\sigma_C(-1) \neq +\infty$ with $-1 \in (C^\infty)^\circ$,
$\sigma_C(1) = +\infty$ with $1 \notin (C^\infty)^\circ$, and
$0 \in \partial \sigma_C(-1) \iff -1 \in N_C(0)$. -/
theorem exists_supportFun_recession_polarity_witness :
    ∃ (C : Set ℝ) (y₀ y₁ : ℝ),
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      VariationalAnalysis.supportFun (innerₗ ℝ) C y₀ ≠ ⊤ ∧
      y₀ ∈ Metric.polarCone (Set.recessionCone ℝ C : Set ℝ) ∧
      VariationalAnalysis.supportFun (innerₗ ℝ) C y₁ = ⊤ ∧
      y₁ ∉ Metric.polarCone (Set.recessionCone ℝ C : Set ℝ) ∧
      ((0 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ)
          (VariationalAnalysis.supportFun (innerₗ ℝ) C) y₀ ↔
        y₀ ∈ VariationalAnalysis.convexNormalCone (closure C) 0) := by
  have hle : VariationalAnalysis.supportFun (innerₗ ℝ) (Set.Ici (0 : ℝ)) (-1) ≤ 0 := by
    rw [VariationalAnalysis.supportFun_le_iff]
    intro x hx
    rw [innerₗ_apply_apply]
    simp only [RCLike.inner_apply, conj_trivial, EReal.coe_nonpos]
    nlinarith [Set.mem_Ici.1 hx]
  have hnt : VariationalAnalysis.supportFun (innerₗ ℝ) (Set.Ici (0 : ℝ)) (-1) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top 0) hle
  have hrec : (1 : ℝ) ∈ Set.recessionCone ℝ (Set.Ici (0 : ℝ)) := by
    rw [Set.mem_recessionCone]
    intro x hx t ht
    rw [Set.mem_Ici] at hx ⊢
    rw [smul_eq_mul]; linarith
  have hnot : (1 : ℝ) ∉ Metric.polarCone (Set.recessionCone ℝ (Set.Ici (0 : ℝ)) : Set ℝ) := by
    rw [Metric.mem_polarCone_iff]
    push Not
    refine ⟨1, hrec, ?_⟩
    simp
  refine ⟨Set.Ici (0 : ℝ), -1, 1, ⟨0, le_rfl⟩, isClosed_Ici, convex_Ici 0, hnt,
    VariationalAnalysis.supportFun_ne_top_mem_polarCone_recessionCone ⟨0, le_rfl⟩ hnt, ?_, hnot,
    mem_subdifferential_supportFun_iff_mem_convexNormalCone_closure (convex_Ici 0)⟩
  by_contra hnt1
  exact hnot (VariationalAnalysis.supportFun_ne_top_mem_polarCone_recessionCone ⟨0, le_rfl⟩ hnt1)

/-- Unbounded-iterates witness in $\mathbb{R}^2$: for the horizontal axis $C = \{p : p_1 = 0\}$
and the closed convex hyperbolic region $D = \{p : p_0 > 0,\ p_0 p_1 \ge 1\}$, the Minkowski sum
$C + D$ is not closed, yet $c_n + d_n \to P_{\overline{C + D}}(0) = 0$ even though both
$\|c_n\| \to \infty$ and $\|d_n\| \to \infty$. -/
theorem exists_seegerSum_tendsto_with_unbounded_iterates :
    ∃ (C D : Set (EuclideanSpace ℝ (Fin 2))) (x d₀ : EuclideanSpace ℝ (Fin 2)),
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      D.Nonempty ∧ IsClosed D ∧ Convex ℝ D ∧
      ¬ IsClosed (C + D) ∧
      Metric.nearestPointProj (closure (C + D)) x = 0 ∧
      Tendsto (seegerSum C D x d₀) atTop (𝓝 (Metric.nearestPointProj (closure (C + D)) x)) ∧
      Tendsto (fun n : ℕ ↦ ‖seegerLeft C D x d₀ n‖) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ ‖seegerRight C D x d₀ n‖) atTop atTop := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = 0}
  let D : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 < p 0 ∧ 1 ≤ p 0 * p 1}
  let d₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hC_ne : C.Nonempty := ⟨0, rfl⟩
  have hC_closed : IsClosed C :=
    isClosed_eq (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1) continuous_const
  have hC_conv : Convex ℝ C := fun p hp q hq a b _ _ _ ↦ by
    change (a • p + b • q) 1 = 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show p 1 = 0 from hp, show q 1 = 0 from hq]; ring
  have hd₀_mem : d₀ ∈ D := by
    refine ⟨?_, ?_⟩ <;> simp [d₀]
  have hD_ne : D.Nonempty := ⟨d₀, hd₀_mem⟩
  have hD_eq : D = {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ 1 ≤ p 0 * p 1} := by
    ext p; refine ⟨fun ⟨h0, h1⟩ ↦ ⟨h0.le, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨?_, h1⟩⟩
    rcases eq_or_lt_of_le h0 with hp0 | hp0
    · rw [← hp0, zero_mul] at h1; linarith
    · exact hp0
  have hD_closed : IsClosed D := by
    rw [hD_eq]
    exact (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).inter
      (isClosed_le continuous_const ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).mul
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)))
  have hD_conv : Convex ℝ D := fun p hp q hq a b ha hb hab ↦ by
    rcases hp with ⟨hp0, hp1⟩; rcases hq with ⟨hq0, hq1⟩
    have hx0 : 0 < (a • p + b • q) 0 := by
      change 0 < a * p 0 + b * q 0
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · have ha1 : 0 < a * p 0 := mul_pos ha_pos hp0
        have hb1 : 0 ≤ b * q 0 := mul_nonneg hb hq0.le
        linarith
    refine ⟨hx0, ?_⟩
    change 1 ≤ (a * p 0 + b * q 0) * (a * p 1 + b * q 1)
    have hp_inv : 1 / p 0 ≤ p 1 := (div_le_iff₀ hp0).2 (by linarith)
    have hq_inv : 1 / q 0 ≤ q 1 := (div_le_iff₀ hq0).2 (by linarith)
    have hlow : a / p 0 + b / q 0 ≤ a * p 1 + b * q 1 := by
      have h1 := mul_le_mul_of_nonneg_left hp_inv ha
      have h2 := mul_le_mul_of_nonneg_left hq_inv hb
      rw [mul_one_div] at h1 h2; linarith
    have hprod_le : (a * p 0 + b * q 0) * (a / p 0 + b / q 0) ≤
        (a * p 0 + b * q 0) * (a * p 1 + b * q 1) :=
      mul_le_mul_of_nonneg_left hlow hx0.le
    have hcross : 2 ≤ p 0 / q 0 + q 0 / p 0 := by
      have hsq : 0 ≤ (p 0 - q 0) ^ 2 / (p 0 * q 0) :=
        div_nonneg (sq_nonneg _) (mul_pos hp0 hq0).le
      have heq : p 0 / q 0 + q 0 / p 0 - 2 = (p 0 - q 0) ^ 2 / (p 0 * q 0) := by
        field_simp [hp0.ne', hq0.ne']; ring
      linarith
    have hexpand : (a * p 0 + b * q 0) * (a / p 0 + b / q 0) =
        a ^ 2 + b ^ 2 + a * b * (p 0 / q 0 + q 0 / p 0) := by
      field_simp [hp0.ne', hq0.ne']; ring
    have hab_sq : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
    have h1_le : 1 ≤ a ^ 2 + b ^ 2 + a * b * (p 0 / q 0 + q 0 / p 0) := by
      have hmul := mul_le_mul_of_nonneg_left hcross (mul_nonneg ha hb)
      rw [hab, one_pow] at hab_sq
      linarith
    linarith
  have hzero_notMem : (0 : EuclideanSpace ℝ (Fin 2)) ∉ C + D := by
    rintro ⟨c, hc, d, ⟨-, hd1⟩, hsum⟩
    have hcoord : c 1 + d 1 = 0 := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hsum
      simpa using this
    have hc1 : c 1 = 0 := hc
    have hd1z : d 1 = 0 := by linarith
    rw [hd1z, mul_zero] at hd1
    linarith
  have hzero_clos : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure (C + D) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    let cn : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(n + 1 : ℝ), 0]
    let dn : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(n + 1 : ℝ), 1 / (n + 1 : ℝ)]
    have hcn : cn ∈ C := by simp [cn, C]
    have hdn : dn ∈ D := by
      have hn_pos : (0 : ℝ) < n + 1 := by positivity
      refine ⟨by simpa [dn] using hn_pos, ?_⟩
      simp only [dn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [mul_one_div_cancel hn_pos.ne']
    refine ⟨cn + dn, Set.add_mem_add hcn hdn, ?_⟩
    have hdiff : cn + dn = WithLp.toLp 2 ![0, 1 / (n + 1 : ℝ)] := by
      ext i; fin_cases i <;> simp [cn, dn]
    rw [dist_zero_left, hdiff]
    have hnorm : ‖WithLp.toLp 2 ![(0 : ℝ), 1 / (n + 1 : ℝ)]‖ = 1 / (n + 1 : ℝ) := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, one_div, Real.norm_eq_abs, sq_abs, zero_add, inv_pow]
      rw [Real.sqrt_inv, Real.sqrt_sq (by positivity)]
    rwa [hnorm]
  have hnot_closed : ¬ IsClosed (C + D) := fun hcl ↦
    hzero_notMem (hcl.closure_eq ▸ hzero_clos)
  have hproj0 : Metric.nearestPointProj (closure (C + D)) 0 = 0 :=
    Metric.nearestPointProj_of_mem hzero_clos
  have hconv : Tendsto (seegerSum C D 0 d₀) atTop
      (𝓝 (Metric.nearestPointProj (closure (C + D)) 0)) :=
    tendsto_seegerSum_nearestPointProj_closure_add hC_ne hC_closed hC_conv hD_ne hD_closed hD_conv
      0 d₀
  have hconv0 : Tendsto (seegerSum C D 0 d₀) atTop (𝓝 0) := by
    simpa [hproj0] using hconv
  have hleft_unbdd : Tendsto (fun n : ℕ ↦ ‖seegerLeft C D 0 d₀ n‖) atTop atTop := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    by_contra hnot
    rw [Filter.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨R, hR⟩ := hnot
    have hfreq : ∃ᶠ k in atTop, seegerLeft C D 0 d₀ (k + 1) ∈ Metric.closedBall 0 R :=
      hR.mono fun k hk ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hk.le
    obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hfreq
    obtain ⟨cStar, -, ψ, hψ_mono, hψ⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).tendsto_subseq hφ
    have hcStar : cStar ∈ C := hC_closed.mem_of_tendsto hψ (Eventually.of_forall fun j ↦
      seegerLeft_mem hC_ne hC_closed hC_conv 0 d₀ (φ (ψ j) + 1))
    have hsum_sub : Tendsto (fun j ↦ seegerSum C D 0 d₀ (φ (ψ j) + 1)) atTop (𝓝 0) := by
      have hshift : Tendsto (fun k ↦ seegerSum C D 0 d₀ (k + 1)) atTop (𝓝 0) :=
        (Filter.tendsto_add_atTop_iff_nat 1).2 hconv0
      exact hshift.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
    have hd_sub : Tendsto (fun j ↦ seegerRight C D 0 d₀ (φ (ψ j) + 1)) atTop (𝓝 (-cStar)) := by
      have heq : (fun j ↦ seegerRight C D 0 d₀ (φ (ψ j) + 1)) =
          fun j ↦ seegerSum C D 0 d₀ (φ (ψ j) + 1) - seegerLeft C D 0 d₀ (φ (ψ j) + 1) :=
        funext fun j ↦ by rw [seegerSum_apply, add_sub_cancel_left]
      rw [heq, show -cStar = 0 - cStar from (zero_sub cStar).symm]
      exact hsum_sub.sub hψ
    have hdStar : -cStar ∈ D := hD_closed.mem_of_tendsto hd_sub (Eventually.of_forall fun j ↦
      seegerRight_succ_mem hD_ne hD_closed hD_conv 0 d₀ (φ (ψ j)))
    exact hzero_notMem ⟨cStar, hcStar, -cStar, hdStar, add_neg_cancel cStar⟩
  have hright_unbdd : Tendsto (fun n : ℕ ↦ ‖seegerRight C D 0 d₀ n‖) atTop atTop := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    by_contra hnot
    rw [Filter.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨R, hR⟩ := hnot
    have hfreq : ∃ᶠ k in atTop, seegerRight C D 0 d₀ (k + 1) ∈ Metric.closedBall 0 R :=
      hR.mono fun k hk ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hk.le
    obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hfreq
    obtain ⟨dStar, -, ψ, hψ_mono, hψ⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).tendsto_subseq hφ
    have hdStar : dStar ∈ D := hD_closed.mem_of_tendsto hψ (Eventually.of_forall fun j ↦
      seegerRight_succ_mem hD_ne hD_closed hD_conv 0 d₀ (φ (ψ j)))
    have hsum_sub : Tendsto (fun j ↦ seegerSum C D 0 d₀ (φ (ψ j) + 1)) atTop (𝓝 0) := by
      have hshift : Tendsto (fun k ↦ seegerSum C D 0 d₀ (k + 1)) atTop (𝓝 0) :=
        (Filter.tendsto_add_atTop_iff_nat 1).2 hconv0
      exact hshift.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
    have hc_sub : Tendsto (fun j ↦ seegerLeft C D 0 d₀ (φ (ψ j) + 1)) atTop (𝓝 (-dStar)) := by
      have heq : (fun j ↦ seegerLeft C D 0 d₀ (φ (ψ j) + 1)) =
          fun j ↦ seegerSum C D 0 d₀ (φ (ψ j) + 1) - seegerRight C D 0 d₀ (φ (ψ j) + 1) :=
        funext fun j ↦ by rw [seegerSum_apply, add_sub_cancel_right]
      rw [heq, show -dStar = 0 - dStar from (zero_sub dStar).symm]
      exact hsum_sub.sub hψ
    have hcStar : -dStar ∈ C := hC_closed.mem_of_tendsto hc_sub (Eventually.of_forall fun j ↦
      seegerLeft_mem hC_ne hC_closed hC_conv 0 d₀ (φ (ψ j) + 1))
    exact hzero_notMem ⟨-dStar, hcStar, dStar, hdStar, neg_add_cancel dStar⟩
  exact ⟨C, D, 0, d₀, hC_ne, hC_closed, hC_conv, hD_ne, hD_closed, hD_conv,
    hnot_closed, hproj0, hconv, hleft_unbdd, hright_unbdd⟩

/-- Sharpness of convexity: on $\mathbb{R}$, for the closed non-convex two-point set
$C = \{-2, 2\}$ and the closed convex interval $D = [-1, 1]$, starting from $x = 1/2$ and
$d_0 = 1$, the Seeger sum satisfies $s_n = -1$ for all $n \ge 1$ and fails to converge to
$P_{\overline{C + D}}(1/2) = 1$. -/
theorem exists_seegerSum_not_tendsto_nearestPointProj_of_nonconvex :
    ∃ (C D : Set ℝ) (x d₀ : ℝ),
      C.Nonempty ∧ IsClosed C ∧ ¬ Convex ℝ C ∧
      D.Nonempty ∧ IsClosed D ∧ Convex ℝ D ∧
      ¬ Tendsto (seegerSum C D x d₀) atTop
          (𝓝 (Metric.nearestPointProj (closure (C + D)) x)) := by
  let C : Set ℝ := {-2, 2}
  let D : Set ℝ := Set.Icc (-1) 1
  have hC_ne : C.Nonempty := ⟨-2, by simp [C]⟩
  have hC_closed : IsClosed C := ((finite_singleton (2 : ℝ)).insert (-2)).isClosed
  have hC_nonconv : ¬ Convex ℝ C := fun hconv ↦ by
    have hmem : (1 / 2 : ℝ) • (-2 : ℝ) + (1 / 2 : ℝ) • (2 : ℝ) ∈ C :=
      hconv (by simp [C] : (-2 : ℝ) ∈ C) (by simp [C] : (2 : ℝ) ∈ C)
        (by norm_num) (by norm_num) (by norm_num)
    norm_num [C] at hmem
  have hD_ne : D.Nonempty := ⟨0, by norm_num [D]⟩
  have hD_closed : IsClosed D := isClosed_Icc
  have hD_conv : Convex ℝ D := convex_Icc (-1) 1
  have hC_comp : IsCompact C := ((finite_singleton (2 : ℝ)).insert (-2)).isCompact
  have hCD_closed : IsClosed (C + D) := (hC_comp.add isCompact_Icc).isClosed
  have hproj_CD : Metric.nearestPointProj (closure (C + D)) (1 / 2 : ℝ) = 1 := by
    rw [hCD_closed.closure_eq]
    have hmem_CD : (1 : ℝ) ∈ C + D := ⟨2, by simp [C], -1, by norm_num [D], by norm_num⟩
    have hset : Metric.metricProjSet (C + D) (1 / 2 : ℝ) = {1} := by
      ext q
      rw [Metric.mem_metricProjSet_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨c, hc, d, hd, rfl⟩, hmin⟩
        have hle := hmin 1 hmem_CD
        change dist (1 / 2 : ℝ) (c + d) ≤ dist (1 / 2 : ℝ) 1 at hle
        rw [Real.dist_eq, Real.dist_eq,
          abs_of_neg (by norm_num : (1 / 2 : ℝ) - 1 < 0)] at hle
        simp only [C, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
        simp only [D, Set.mem_Icc] at hd
        rcases hc with rfl | rfl
        · rw [abs_of_nonneg (by linarith)] at hle
          linarith
        · have h1 : |1 / 2 - (2 + d)| ≤ 1 / 2 := by linarith
          have h2 := abs_le.1 h1
          linarith
      · rintro rfl
        refine ⟨hmem_CD, ?_⟩
        rintro _ ⟨c, hc, d, hd, rfl⟩
        change dist (1 / 2 : ℝ) 1 ≤ dist (1 / 2 : ℝ) (c + d)
        rw [Real.dist_eq, Real.dist_eq, abs_of_neg (by norm_num : (1 / 2 : ℝ) - 1 < 0)]
        simp only [C, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
        simp only [D, Set.mem_Icc] at hd
        rcases hc with rfl | rfl
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith)]; linarith
    have hunp : (1 / 2 : ℝ) ∈ Metric.unpSet (C + D) := by
      rw [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff, hset]
      exact ⟨1, rfl, fun _ h ↦ h⟩
    exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp (by rw [hset]; rfl)).symm
  have hproj_C : Metric.nearestPointProj C (-1 / 2 : ℝ) = -2 := by
    have hmemC : (-2 : ℝ) ∈ C := by simp [C]
    have hset : Metric.metricProjSet C (-1 / 2 : ℝ) = {-2} := by
      ext q
      rw [Metric.mem_metricProjSet_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hq, hmin⟩
        have hle := hmin (-2) hmemC
        simp only [C, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl
        · rfl
        · norm_num [Real.dist_eq] at hle
      · rintro rfl
        refine ⟨hmemC, fun y hy ↦ ?_⟩
        simp only [C, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl <;> norm_num [Real.dist_eq]
    have hunp : (-1 / 2 : ℝ) ∈ Metric.unpSet C := by
      rw [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff, hset]
      exact ⟨-2, rfl, fun _ h ↦ h⟩
    exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp (by rw [hset]; rfl)).symm
  have hproj_D : Metric.nearestPointProj D (5 / 2 : ℝ) = 1 := by
    have hmemD : (1 : ℝ) ∈ D := by norm_num [D]
    have hset : Metric.metricProjSet D (5 / 2 : ℝ) = {1} := by
      ext q
      rw [Metric.mem_metricProjSet_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hq, hmin⟩
        have hle := hmin 1 hmemD
        rw [Real.dist_eq, Real.dist_eq] at hle
        simp only [D, Set.mem_Icc] at hq
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by norm_num)] at hle
        linarith
      · rintro rfl
        refine ⟨hmemD, fun y hy ↦ ?_⟩
        rw [Real.dist_eq, Real.dist_eq]
        simp only [D, Set.mem_Icc] at hy
        rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith)]
        linarith
    have hunp : (5 / 2 : ℝ) ∈ Metric.unpSet D := by
      rw [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff, hset]
      exact ⟨1, rfl, fun _ h ↦ h⟩
    exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp (by rw [hset]; rfl)).symm
  have hright_const : ∀ n : ℕ, seegerRight C D (1 / 2 : ℝ) 1 n = 1 := by
    intro n
    induction n with
    | zero => rw [seegerRight_zero]
    | succ m ih =>
      rw [seegerRight_succ, ih, show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num, hproj_C,
        show (1 / 2 : ℝ) - (-2) = 5 / 2 by norm_num, hproj_D]
  have hsum_const : ∀ n : ℕ, seegerSum C D (1 / 2 : ℝ) 1 (n + 1) = -1 := fun n ↦ by
    rw [seegerSum_apply, seegerLeft_succ, hright_const n, hright_const (n + 1),
      show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num, hproj_C]
    norm_num
  refine ⟨C, D, 1 / 2, 1, hC_ne, hC_closed, hC_nonconv, hD_ne, hD_closed, hD_conv, fun hlim ↦ ?_⟩
  rw [hproj_CD, ← Filter.tendsto_add_atTop_iff_nat 1] at hlim
  have hconst : Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) atTop (𝓝 1) :=
    hlim.congr fun n ↦ hsum_const n
  have heq : (-1 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hconst
  norm_num at heq

/-- Sharpness of closedness for Seeger's projection step: on $\mathbb{R}$, for the nonempty
convex non-closed interval $C = (-1, 1)$ and $D = \{0\}$, starting from $x = 2$ and $d_0 = 0$,
the target point $x = 2$ admits a unique nearest point $P_{\overline{C + D}}(2) = 1$ in
$\overline{C + D} = [-1, 1]$, yet the first Seeger projection step onto $C$ at $x - d_0 = 2$
admits no nearest point ($\Pi_C(x - d_0) = \emptyset$). By
`MonotoneOperator.tendsto_seegerSum_nearestPointProj_closure_add_of_convex`, nonexistence of
nearest-point projections is the sole obstruction when closedness is omitted. -/
theorem exists_seegerStep_metricProjSet_empty_of_not_isClosed :
    ∃ (C D : Set ℝ) (x d₀ : ℝ),
      C.Nonempty ∧ Convex ℝ C ∧ ¬ IsClosed C ∧
      D.Nonempty ∧ IsClosed D ∧ Convex ℝ D ∧
      x ∈ Metric.unpSet (closure (C + D)) ∧
      Metric.metricProjSet C (x - d₀) = ∅ := by
  let C : Set ℝ := Set.Ioo (-1) 1
  let D : Set ℝ := {0}
  have hC_ne : C.Nonempty := ⟨0, by norm_num [C]⟩
  have hC_conv : Convex ℝ C := convex_Ioo (-1) 1
  have hC_not_closed : ¬ IsClosed C := fun hcl ↦ by
    have h1 : (1 : ℝ) ∈ closure C := by
      rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]; norm_num
    rw [hcl.closure_eq] at h1
    norm_num [C] at h1
  have hD_ne : D.Nonempty := ⟨0, rfl⟩
  have hD_closed : IsClosed D := isClosed_singleton
  have hD_conv : Convex ℝ D := convex_singleton 0
  have hCD_eq : C + D = C := by
    ext z; simp only [Set.mem_add, D, Set.mem_singleton_iff]
    exact ⟨fun ⟨c, hc, d, hd, h⟩ ↦ by simpa [hd, ← h] using hc,
      fun hz ↦ ⟨z, hz, 0, rfl, add_zero z⟩⟩
  have hclos : closure (C + D) = Set.Icc (-1) 1 := by
    rw [hCD_eq]; exact closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)
  have hunp_clos : (2 : ℝ) ∈ Metric.unpSet (closure (C + D)) := by
    rw [hclos]
    have hmem : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    have hset : Metric.metricProjSet (Set.Icc (-1 : ℝ) 1) 2 = {1} := by
      ext q
      rw [Metric.mem_metricProjSet_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hq, hmin⟩
        have hle := hmin 1 hmem
        rw [Real.dist_eq, Real.dist_eq] at hle
        rw [abs_of_nonneg (by linarith [hq.2]), abs_of_nonneg (by norm_num)] at hle
        linarith [hq.2]
      · rintro rfl
        refine ⟨hmem, fun y hy ↦ ?_⟩
        simp only [Set.mem_Icc] at hy
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (by norm_num),
          abs_of_nonneg (by linarith [hy.2])]
        linarith [hy.2]
    rw [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff, hset]
    exact ⟨1, rfl, fun _ h ↦ h⟩
  have hempty : Metric.metricProjSet C ((2 : ℝ) - 0) = ∅ := by
    rw [sub_zero, Set.eq_empty_iff_forall_notMem]
    intro p hp
    rw [Metric.mem_metricProjSet_iff] at hp
    obtain ⟨hpC, hpmin⟩ := hp
    simp only [C, Set.mem_Ioo] at hpC
    have hmid : (p + 1) / 2 ∈ C := by simp only [C, Set.mem_Ioo]; constructor <;> linarith
    have hle := hpmin ((p + 1) / 2) hmid
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      at hle
    linarith
  exact ⟨C, D, 2, 0, hC_ne, hC_conv, hC_not_closed, hD_ne, hD_closed, hD_conv, hunp_clos, hempty⟩

end Witnesses

end MonotoneOperator
