/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ProximalStepSize

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.GradientFlow.MoreauYosida.Derivative

/-!
# Parameter Regularity and Differential Calculus of the Moreau–Yosida Envelope

Parametric regularity, joint Fréchet differentiability, and subgradient inequalities for the
Moreau–Yosida envelope $e_r \varphi(x)$ and proximal operator $\mathrm{prox}_{r \varphi}(x)$ as
functions of both the step-size parameter $r > 0$ and the spatial variable $x$ on an arbitrary
complete real inner product space $H$, without finite-dimensionality assumptions.

## Main declarations

1. **Step-size proximal Lipschitz inequality and continuity**:
   `VariationalAnalysis.norm_proximalOp_sub_proximalOp_le`,
   `VariationalAnalysis.norm_proximalOp_toNNReal_sub_le`,
   `VariationalAnalysis.continuousOn_proximalOp_param`,
   `VariationalAnalysis.continuousAt_proximalOp_param`.
2. **Envelope-gradient parameter variation, growth, and joint continuity**:
   `VariationalAnalysis.norm_gradient_toReal_moreauYosida_sub_le`,
   `VariationalAnalysis.norm_gradient_toReal_moreauYosida_toNNReal_sub_le`,
   `VariationalAnalysis.norm_gradient_toReal_moreauYosida_le_of_le`,
   `VariationalAnalysis.norm_gradient_toReal_moreauYosida_le_add_inv_mul_norm`,
   `VariationalAnalysis.norm_gradient_toReal_moreauYosida_toNNReal_le_of_le`,
   `VariationalAnalysis.norm_gradient_toReal_moreauYosida_toNNReal_le_add_inv_mul_norm`,
   `VariationalAnalysis.continuousOn_gradient_toReal_moreauYosida_prod`,
   `VariationalAnalysis.gradient_toReal_moreauYosida_eq_zero_of_isMinOn`,
   `VariationalAnalysis.norm_gradient_toReal_moreauYosida_le_inv_mul_norm_sub`.
3. **Parameter derivative, joint Fréchet differentiability, and chain rules**:
   `VariationalAnalysis.hasDerivAt_toReal_moreauYosida_param`,
   `VariationalAnalysis.hasFDerivAt_toReal_moreauYosida_prod`,
   `VariationalAnalysis.hasDerivAt_toReal_moreauYosida_comp`,
   `VariationalAnalysis.hasDerivWithinAt_toReal_moreauYosida_comp`.
4. **Convex subgradient and infimal inequalities**:
   `VariationalAnalysis.toReal_moreauYosida_sub_add_le_inner_gradient`,
   `VariationalAnalysis.toReal_moreauYosida_sub_le_inner_gradient`,
   `VariationalAnalysis.iInf_le_toReal_moreauYosida`,
   `VariationalAnalysis.toReal_moreauYosida_sub_min_eq`.
5. **Non-vacuity, tightness, and sharpness witnesses** on `[Nontrivial H]`:
   `VariationalAnalysis.exists_nontrivial_moreauParameter_quadratic`,
   `VariationalAnalysis.exists_nontrivial_tight_proximalOp_sub`,
   `VariationalAnalysis.exists_nontrivial_not_moreauParameter_of_nonconvex`,
   `VariationalAnalysis.exists_nontrivial_not_moreauParameter_of_nonpos`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Gradient

namespace VariationalAnalysis

section MoreauParameterTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal}

/-! ### Step-size proximal Lipschitz inequality and continuity -/

section StepSizeProximalLipschitz

private lemma scaled_gradient_sub_identity (hφ : IsProperPotential φ)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    {τ₁ τ₂ : ℝ≥0} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (x : H) :
    let g₁ := gradient (fun z ↦ (TauCeti.moreauYosida φ τ₁ z).toReal) x
    let g₂ := gradient (fun z ↦ (TauCeti.moreauYosida φ τ₂ z).toReal) x
    (τ₂ : ℝ) • (g₁ - g₂) =
      ((τ₂ : ℝ) - τ₁) • g₁ - (proximalOp φ τ₁ x - proximalOp φ τ₂ x) := by
  intro g₁ g₂
  have hτ₁_ne : (τ₁ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hτ₁).ne'
  have hτ₂_ne : (τ₂ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hτ₂).ne'
  have hg₁ : g₁ = (τ₁ : ℝ)⁻¹ • (x - proximalOp φ τ₁ x) :=
    gradient_toReal_moreauYosida hφ hconv hlsc hτ₁ x
  have hg₂ : g₂ = (τ₂ : ℝ)⁻¹ • (x - proximalOp φ τ₂ x) :=
    gradient_toReal_moreauYosida hφ hconv hlsc hτ₂ x
  have h1 : (τ₁ : ℝ) • g₁ = x - proximalOp φ τ₁ x := by
    rw [hg₁, smul_smul, mul_inv_cancel₀ hτ₁_ne, one_smul]
  have h2 : (τ₂ : ℝ) • g₂ = x - proximalOp φ τ₂ x := by
    rw [hg₂, smul_smul, mul_inv_cancel₀ hτ₂_ne, one_smul]
  calc
    (τ₂ : ℝ) • (g₁ - g₂) = (τ₂ : ℝ) • g₁ - (τ₂ : ℝ) • g₂ := smul_sub _ _ _
    _ = (τ₂ : ℝ) • g₁ - (x - proximalOp φ τ₂ x) := by rw [h2]
    _ = (τ₂ : ℝ) • g₁ - ((x - proximalOp φ τ₁ x) +
          (proximalOp φ τ₁ x - proximalOp φ τ₂ x)) := by abel_nf
    _ = ((τ₂ : ℝ) - τ₁) • g₁ - (proximalOp φ τ₁ x - proximalOp φ τ₂ x) := by
          rw [← h1, sub_smul]; abel

/-- **Step-size proximal Lipschitz inequality**: for a proper, convex, lower semicontinuous
potential $\varphi$ on a Hilbert space and any $\tau_1, \tau_2 > 0$,
$\|\mathrm{prox}_{\tau_1 \varphi}(x) - \mathrm{prox}_{\tau_2 \varphi}(x)\| \le
|\tau_1 - \tau_2| \|\nabla (e_{\tau_1} \varphi)(x)\|$. -/
theorem norm_proximalOp_sub_proximalOp_le {τ₁ τ₂ : ℝ≥0}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (x : H) :
    ‖proximalOp φ τ₁ x - proximalOp φ τ₂ x‖ ≤
      |(τ₁ : ℝ) - τ₂| * ‖gradient (fun z ↦ (TauCeti.moreauYosida φ τ₁ z).toReal) x‖ := by
  set p₁ := proximalOp φ τ₁ x
  set p₂ := proximalOp φ τ₂ x
  set g₁ := gradient (fun z ↦ (TauCeti.moreauYosida φ τ₁ z).toReal) x
  set g₂ := gradient (fun z ↦ (TauCeti.moreauYosida φ τ₂ z).toReal) x
  have hg₁_mem : g₁ ∈ TauCeti.subdifferential (innerₗ H) φ p₁ := by
    simpa only [g₁, gradient_toReal_moreauYosida hφ hconv hlsc hτ₁ x] using
      smul_sub_proximalOp_mem_subdifferential hφ hconv hlsc hτ₁ x
  have hg₂_mem : g₂ ∈ TauCeti.subdifferential (innerₗ H) φ p₂ := by
    simpa only [g₂, gradient_toReal_moreauYosida hφ hconv hlsc hτ₂ x] using
      smul_sub_proximalOp_mem_subdifferential hφ hconv hlsc hτ₂ x
  have hmono : 0 ≤ ⟪p₁ - p₂, g₁ - g₂⟫_ℝ := by
    have hsub := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H) hg₂_mem hg₁_mem
    rw [innerₗ_apply_apply, innerₗ_apply_apply] at hsub
    rw [inner_sub_right, sub_nonneg]
    exact hsub
  have hτ₂_pos : (0 : ℝ) < τ₂ := NNReal.coe_pos.2 hτ₂
  have hid := scaled_gradient_sub_identity hφ hconv hlsc hτ₁ hτ₂ x
  have hinner_nonneg : 0 ≤ ⟪p₁ - p₂, (τ₂ : ℝ) • (g₁ - g₂)⟫_ℝ := by
    rw [real_inner_smul_right]; exact mul_nonneg hτ₂_pos.le hmono
  have hsq : ‖p₁ - p₂‖ ^ 2 ≤ ((τ₂ : ℝ) - τ₁) * ⟪p₁ - p₂, g₁⟫_ℝ := by
    rw [hid, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hinner_nonneg
    linarith
  have hcs : ((τ₂ : ℝ) - τ₁) * ⟪p₁ - p₂, g₁⟫_ℝ ≤ |(τ₁ : ℝ) - τ₂| * (‖p₁ - p₂‖ * ‖g₁‖) := by
    calc ((τ₂ : ℝ) - τ₁) * ⟪p₁ - p₂, g₁⟫_ℝ
        ≤ |((τ₂ : ℝ) - τ₁) * ⟪p₁ - p₂, g₁⟫_ℝ| := le_abs_self _
      _ = |(τ₁ : ℝ) - τ₂| * |⟪p₁ - p₂, g₁⟫_ℝ| := by rw [abs_mul, abs_sub_comm]
      _ ≤ |(τ₁ : ℝ) - τ₂| * (‖p₁ - p₂‖ * ‖g₁‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (p₁ - p₂) g₁) (abs_nonneg _)
  have hquad : ‖p₁ - p₂‖ * ‖p₁ - p₂‖ ≤ ‖p₁ - p₂‖ * (|(τ₁ : ℝ) - τ₂| * ‖g₁‖) := by
    have : ‖p₁ - p₂‖ ^ 2 = ‖p₁ - p₂‖ * ‖p₁ - p₂‖ := sq _
    linarith
  by_cases hp : ‖p₁ - p₂‖ = 0
  · rw [hp]; positivity
  · exact le_of_mul_le_mul_left hquad (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp))

/-- Real-parameter (`r.toNNReal`) version of the step-size proximal Lipschitz inequality for
$r_1, r_2 > 0$. -/
theorem norm_proximalOp_toNNReal_sub_le {r₁ r₂ : ℝ}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (x : H) :
    ‖proximalOp φ r₁.toNNReal x - proximalOp φ r₂.toNNReal x‖ ≤
      |r₁ - r₂| * ‖gradient (fun z ↦ (TauCeti.moreauYosida φ r₁.toNNReal z).toReal) x‖ := by
  simpa only [Real.coe_toNNReal _ hr₁.le, Real.coe_toNNReal _ hr₂.le] using
    norm_proximalOp_sub_proximalOp_le hφ hconv hlsc (Real.toNNReal_pos.2 hr₁)
      (Real.toNNReal_pos.2 hr₂) x

/-- **Step-size continuity of the proximal operator**: for every fixed $x \in H$, the map
$r \mapsto \mathrm{prox}_{r \varphi}(x)$ is continuous on $(0, +\infty)$. -/
theorem continuousOn_proximalOp_param
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (x : H) :
    ContinuousOn (fun r : ℝ ↦ proximalOp φ r.toNNReal x) (Ioi 0) := by
  rw [Metric.continuousOn_iff]
  intro r₁ hr₁ ε hε
  set C : ℝ := ‖gradient (fun z ↦ (TauCeti.moreauYosida φ r₁.toNNReal z).toReal) x‖
  refine ⟨ε / (C + 1), div_pos hε (by positivity), fun r₂ hr₂ hdist ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  calc
    ‖proximalOp φ r₁.toNNReal x - proximalOp φ r₂.toNNReal x‖
        ≤ |r₁ - r₂| * C := norm_proximalOp_toNNReal_sub_le hφ hconv hlsc hr₁ hr₂ x
    _ = dist r₂ r₁ * C := by rw [Real.dist_eq, abs_sub_comm]
    _ ≤ dist r₂ r₁ * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
    _ < (ε / (C + 1)) * (C + 1) := mul_lt_mul_of_pos_right hdist (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- Pointwise parameter continuity of $r \mapsto \mathrm{prox}_{r \varphi}(x)$ at any $r > 0$. -/
theorem continuousAt_proximalOp_param {r : ℝ}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hr : 0 < r) (x : H) :
    ContinuousAt (fun s : ℝ ↦ proximalOp φ s.toNNReal x) r :=
  (continuousOn_proximalOp_param hφ hconv hlsc x).continuousAt (isOpen_Ioi.mem_nhds hr)

end StepSizeProximalLipschitz

/-! ### Envelope-gradient parameter variation, growth, and joint continuity -/

section GradientParameterRegularity

/-- **Envelope-gradient parameter variation estimate**: for proper, convex, lower semicontinuous
$\varphi$ and $\tau_1, \tau_2 > 0$,
$\|\nabla (e_{\tau_1} \varphi)(x) - \nabla (e_{\tau_2} \varphi)(x)\| \le
\frac{2}{\tau_2} |\tau_1 - \tau_2| \|\nabla (e_{\tau_1} \varphi)(x)\|$. -/
theorem norm_gradient_toReal_moreauYosida_sub_le {τ₁ τ₂ : ℝ≥0}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (x : H) :
    ‖gradient (fun z ↦ (TauCeti.moreauYosida φ τ₁ z).toReal) x -
        gradient (fun z ↦ (TauCeti.moreauYosida φ τ₂ z).toReal) x‖ ≤
      (2 / (τ₂ : ℝ)) * |(τ₁ : ℝ) - τ₂| *
        ‖gradient (fun z ↦ (TauCeti.moreauYosida φ τ₁ z).toReal) x‖ := by
  set g₁ := gradient (fun z ↦ (TauCeti.moreauYosida φ τ₁ z).toReal) x
  set g₂ := gradient (fun z ↦ (TauCeti.moreauYosida φ τ₂ z).toReal) x
  have hτ₂_pos : (0 : ℝ) < τ₂ := NNReal.coe_pos.2 hτ₂
  have hid := scaled_gradient_sub_identity hφ hconv hlsc hτ₁ hτ₂ x
  have hprox := norm_proximalOp_sub_proximalOp_le hφ hconv hlsc hτ₁ hτ₂ x
  have hnorm : (τ₂ : ℝ) * ‖g₁ - g₂‖ ≤ 2 * |(τ₁ : ℝ) - τ₂| * ‖g₁‖ := by
    calc
      (τ₂ : ℝ) * ‖g₁ - g₂‖ = ‖(τ₂ : ℝ) • (g₁ - g₂)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hτ₂_pos.le]
      _ = ‖((τ₂ : ℝ) - τ₁) • g₁ - (proximalOp φ τ₁ x - proximalOp φ τ₂ x)‖ := by rw [hid]
      _ ≤ ‖((τ₂ : ℝ) - τ₁) • g₁‖ + ‖proximalOp φ τ₁ x - proximalOp φ τ₂ x‖ := norm_sub_le _ _
      _ = |(τ₁ : ℝ) - τ₂| * ‖g₁‖ + ‖proximalOp φ τ₁ x - proximalOp φ τ₂ x‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
      _ ≤ |(τ₁ : ℝ) - τ₂| * ‖g₁‖ + |(τ₁ : ℝ) - τ₂| * ‖g₁‖ := by gcongr
      _ = 2 * |(τ₁ : ℝ) - τ₂| * ‖g₁‖ := by ring
  calc
    ‖g₁ - g₂‖ ≤ (2 * |(τ₁ : ℝ) - τ₂| * ‖g₁‖) / (τ₂ : ℝ) := (le_div_iff₀' hτ₂_pos).2 hnorm
    _ = (2 / (τ₂ : ℝ)) * |(τ₁ : ℝ) - τ₂| * ‖g₁‖ := by ring

/-- Real-parameter (`r.toNNReal`) version of the envelope-gradient parameter variation estimate
for $r_1, r_2 > 0$. -/
theorem norm_gradient_toReal_moreauYosida_toNNReal_sub_le {r₁ r₂ : ℝ}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (x : H) :
    ‖gradient (fun z ↦ (TauCeti.moreauYosida φ r₁.toNNReal z).toReal) x -
        gradient (fun z ↦ (TauCeti.moreauYosida φ r₂.toNNReal z).toReal) x‖ ≤
      (2 / r₂) * |r₁ - r₂| *
        ‖gradient (fun z ↦ (TauCeti.moreauYosida φ r₁.toNNReal z).toReal) x‖ := by
  simpa only [Real.coe_toNNReal _ hr₁.le, Real.coe_toNNReal _ hr₂.le] using
    norm_gradient_toReal_moreauYosida_sub_le hφ hconv hlsc (Real.toNNReal_pos.2 hr₁)
      (Real.toNNReal_pos.2 hr₂) x

/-- **Monotonicity of the Moreau envelope gradient norm in the step size**: for $0 < \tau_0 \le
\tau$, $\|\nabla (e_\tau \varphi)(x)\| \le \|\nabla (e_{\tau_0} \varphi)(x)\|$. -/
theorem norm_gradient_toReal_moreauYosida_le_of_le {τ₀ τ : ℝ≥0}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hτ₀ : 0 < τ₀) (hτ : τ₀ ≤ τ) (x : H) :
    ‖gradient (fun z ↦ (TauCeti.moreauYosida φ τ z).toReal) x‖ ≤
      ‖gradient (fun z ↦ (TauCeti.moreauYosida φ τ₀ z).toReal) x‖ := by
  have hτ_pos : 0 < τ := hτ₀.trans_le hτ
  rw [gradient_toReal_moreauYosida hφ hconv hlsc hτ_pos x,
    gradient_toReal_moreauYosida hφ hconv hlsc hτ₀ x,
    norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (NNReal.coe_nonneg _)),
    Real.norm_of_nonneg (inv_nonneg.2 (NNReal.coe_nonneg _)), inv_mul_eq_div, inv_mul_eq_div]
  exact norm_sub_proximalOp_div_le hφ hconv hlsc hτ₀ hτ x

/-- **Uniform linear spatial growth of the Moreau envelope gradient** for $\tau \ge \tau_0 > 0$:
$\|\nabla (e_\tau \varphi)(x)\| \le \|\nabla (e_{\tau_0} \varphi)(0)\| + \tau_0^{-1} \|x\|$. -/
theorem norm_gradient_toReal_moreauYosida_le_add_inv_mul_norm {τ₀ τ : ℝ≥0}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hτ₀ : 0 < τ₀) (hτ : τ₀ ≤ τ) (x : H) :
    ‖gradient (fun z ↦ (TauCeti.moreauYosida φ τ z).toReal) x‖ ≤
      ‖gradient (fun z ↦ (TauCeti.moreauYosida φ τ₀ z).toReal) 0‖ + (τ₀ : ℝ)⁻¹ * ‖x‖ := by
  set g₀ := gradient (fun z ↦ (TauCeti.moreauYosida φ τ₀ z).toReal)
  have hmono := norm_gradient_toReal_moreauYosida_le_of_le hφ hconv hlsc hτ₀ hτ x
  have hlip := (lipschitzWith_gradient_toReal_moreauYosida hφ hconv hlsc hτ₀).dist_le_mul x 0
  rw [dist_eq_norm, dist_zero_right, NNReal.coe_inv] at hlip
  calc
    ‖gradient (fun z ↦ (TauCeti.moreauYosida φ τ z).toReal) x‖ ≤ ‖g₀ x‖ := hmono
    _ = ‖g₀ 0 + (g₀ x - g₀ 0)‖ := by rw [add_sub_cancel]
    _ ≤ ‖g₀ 0‖ + ‖g₀ x - g₀ 0‖ := norm_add_le _ _
    _ ≤ ‖g₀ 0‖ + (τ₀ : ℝ)⁻¹ * ‖x‖ := by gcongr

/-- Real-parameter (`r.toNNReal`) monotonicity of the Moreau envelope gradient norm for
$0 < r_0 \le r$. -/
theorem norm_gradient_toReal_moreauYosida_toNNReal_le_of_le {r₀ r : ℝ}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hr₀ : 0 < r₀) (hr : r₀ ≤ r) (x : H) :
    ‖gradient (fun z ↦ (TauCeti.moreauYosida φ r.toNNReal z).toReal) x‖ ≤
      ‖gradient (fun z ↦ (TauCeti.moreauYosida φ r₀.toNNReal z).toReal) x‖ :=
  norm_gradient_toReal_moreauYosida_le_of_le hφ hconv hlsc (Real.toNNReal_pos.2 hr₀)
    (Real.toNNReal_mono hr) x

/-- Real-parameter (`r.toNNReal`) uniform linear growth of the Moreau envelope gradient for
$0 < r_0 \le r$. -/
theorem norm_gradient_toReal_moreauYosida_toNNReal_le_add_inv_mul_norm {r₀ r : ℝ}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hr₀ : 0 < r₀) (hr : r₀ ≤ r) (x : H) :
    ‖gradient (fun z ↦ (TauCeti.moreauYosida φ r.toNNReal z).toReal) x‖ ≤
      ‖gradient (fun z ↦ (TauCeti.moreauYosida φ r₀.toNNReal z).toReal) 0‖ + r₀⁻¹ * ‖x‖ := by
  simpa only [Real.coe_toNNReal _ hr₀.le] using
    norm_gradient_toReal_moreauYosida_le_add_inv_mul_norm hφ hconv hlsc
      (Real.toNNReal_pos.2 hr₀) (Real.toNNReal_mono hr) x

/-- **Joint continuity of the Moreau envelope gradient** on $(0, +\infty) \times H$:
$(r, x) \mapsto \nabla (e_r \varphi)(x)$ is continuous on `Ioi 0 ×ˢ Set.univ`. -/
theorem continuousOn_gradient_toReal_moreauYosida_prod
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) :
    ContinuousOn
      (fun p : ℝ × H ↦ gradient (fun z ↦ (TauCeti.moreauYosida φ p.1.toNNReal z).toReal) p.2)
      (Ioi 0 ×ˢ Set.univ) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨r₀, x₀⟩ ⟨hr₀ : 0 < r₀, -⟩ ε hε
  set G : ℝ → H → H := fun r x ↦ gradient (fun z ↦ (TauCeti.moreauYosida φ r.toNNReal z).toReal) x
  set g₀ : ℝ := ‖G r₀ x₀‖
  set δ : ℝ := min (r₀ / 2) (min (ε * r₀ / 5) (ε * r₀ / (9 * (g₀ + 1))))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨r, x⟩ ⟨hr : 0 < r, -⟩ hdist
  have hdist_r : |r - r₀| < δ := by
    rw [← Real.dist_eq]; exact (max_lt_iff.1 (by simpa [Prod.dist_eq] using hdist)).1
  have hdist_x : ‖x - x₀‖ < δ := by
    rw [← dist_eq_norm]; exact (max_lt_iff.1 (by simpa [Prod.dist_eq] using hdist)).2
  have hr_half : r₀ / 2 < r := by linarith [(abs_lt.1 (hdist_r.trans_le (min_le_left _ _))).1]
  have hlip_x : ‖G r x - G r x₀‖ ≤ 2 / 5 * ε := by
    have hlip := (lipschitzWith_gradient_toReal_moreauYosida hφ hconv hlsc
      (Real.toNNReal_pos.2 hr)).dist_le_mul x x₀
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_inv, Real.coe_toNNReal _ hr.le] at hlip
    have h1 : r⁻¹ ≤ 2 / r₀ := by
      rw [inv_eq_one_div]
      calc
        1 / r ≤ 1 / (r₀ / 2) := one_div_le_one_div_of_le (by positivity) hr_half.le
        _ = 2 / r₀ := by ring
    have h2 : r⁻¹ * ‖x - x₀‖ ≤ (2 / r₀) * (ε * r₀ / 5) :=
      mul_le_mul h1 (hdist_x.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (norm_nonneg _) (by positivity)
    calc
      ‖G r x - G r x₀‖ ≤ r⁻¹ * ‖x - x₀‖ := hlip
      _ ≤ (2 / r₀) * (ε * r₀ / 5) := h2
      _ = 2 / 5 * ε := by field_simp [hr₀.ne']
  have hparam_r : ‖G r x₀ - G r₀ x₀‖ ≤ 4 / 9 * ε := by
    have hsub := norm_gradient_toReal_moreauYosida_toNNReal_sub_le hφ hconv hlsc hr₀ hr x₀
    rw [norm_sub_rev]
    have h1 : 2 / r ≤ 4 / r₀ := by
      calc
        2 / r ≤ 2 / (r₀ / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hr_half.le
        _ = 4 / r₀ := by ring
    have h2 : |r₀ - r| ≤ ε * r₀ / (9 * (g₀ + 1)) := by
      rw [abs_sub_comm]; exact hdist_r.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h3 : ‖G r₀ x₀‖ ≤ g₀ + 1 := by dsimp only [g₀]; linarith
    calc
      ‖G r₀ x₀ - G r x₀‖ ≤ (2 / r) * |r₀ - r| * ‖G r₀ x₀‖ := hsub
      _ ≤ (4 / r₀) * (ε * r₀ / (9 * (g₀ + 1))) * (g₀ + 1) := by gcongr
      _ = 4 / 9 * ε := by
          have hg : g₀ + 1 ≠ 0 := by positivity
          field_simp [hr₀.ne', hg]
  calc
    dist (G r x) (G r₀ x₀) = ‖G r x - G r₀ x₀‖ := dist_eq_norm _ _
    _ = ‖(G r x - G r x₀) + (G r x₀ - G r₀ x₀)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖G r x - G r x₀‖ + ‖G r x₀ - G r₀ x₀‖ := norm_add_le _ _
    _ ≤ 2 / 5 * ε + 4 / 9 * ε := add_le_add hlip_x hparam_r
    _ < ε := by linarith

/-- At any global minimizer $z$ of $\varphi$ and any $r > 0$, the gradient of the Moreau–Yosida
envelope $e_r \varphi$ vanishes at $z$. -/
theorem gradient_toReal_moreauYosida_eq_zero_of_isMinOn {r : ℝ} {z : H}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hr : 0 < r) (hz : IsMinOn φ Set.univ z) :
    gradient (fun w ↦ (TauCeti.moreauYosida φ r.toNNReal w).toReal) z = 0 := by
  have hτ : 0 < r.toNNReal := Real.toNNReal_pos.2 hr
  rw [gradient_toReal_moreauYosida hφ hconv hlsc hτ z,
    (proximalOp_eq_self_iff_isMinOn hφ hconv hlsc hτ).mpr hz, sub_self, smul_zero]

/-- **Minimizer distance bound for the Moreau envelope gradient**: if $z$ globally minimizes
$\varphi$ and $r > 0$, then $\|\nabla (e_r \varphi)(x)\| \le r^{-1} \|x - z\|$ for all $x \in H$. -/
theorem norm_gradient_toReal_moreauYosida_le_inv_mul_norm_sub {r : ℝ} {z : H}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hr : 0 < r) (hz : IsMinOn φ Set.univ z) (x : H) :
    ‖gradient (fun w ↦ (TauCeti.moreauYosida φ r.toNNReal w).toReal) x‖ ≤ r⁻¹ * ‖x - z‖ := by
  have hτ : 0 < r.toNNReal := Real.toNNReal_pos.2 hr
  have hlip := (lipschitzWith_gradient_toReal_moreauYosida hφ hconv hlsc hτ).dist_le_mul x z
  rw [gradient_toReal_moreauYosida_eq_zero_of_isMinOn hφ hconv hlsc hr hz, dist_zero_right,
    dist_eq_norm, NNReal.coe_inv, Real.coe_toNNReal _ hr.le] at hlip
  exact hlip

end GradientParameterRegularity

/-! ### Parameter derivative, joint Fréchet differentiability, and chain rules -/

section ParameterDifferentiability

/-- **Parameter derivative of the Moreau–Yosida envelope**: for proper, convex, lower
semicontinuous $\varphi$, any $x \in H$, and any $r > 0$,
$\frac{\mathrm{d}}{\mathrm{d}s}\bigl|_{s=r} \mathrm{re}(e_s \varphi(x)) =
-\frac{1}{2} \|\nabla (e_r \varphi)(x)\|^2$. -/
theorem hasDerivAt_toReal_moreauYosida_param {r : ℝ}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hr : 0 < r) (x : H) :
    HasDerivAt (fun s : ℝ ↦ (TauCeti.moreauYosida φ s.toNNReal x).toReal)
      (-(1 / 2 : ℝ) *
        ‖gradient (fun z ↦ (TauCeti.moreauYosida φ r.toNNReal z).toReal) x‖ ^ 2) r := by
  have hτ : 0 < r.toNNReal := Real.toNNReal_pos.2 hr
  have hy : ∀ᶠ s in 𝓝 r,
      proximalOp φ s.toNNReal x ∈ TauCeti.moreauYosidaResolvent φ s.toNNReal x := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
    exact proximalOp_mem_moreauYosidaResolvent hφ hconv hlsc (Real.toNNReal_pos.2 hs) x
  have hc : ContinuousAt (fun s : ℝ ↦ (edist x (proximalOp φ s.toNNReal x)).toReal) r := by
    simp_rw [← dist_edist]
    exact continuousAt_const.dist (continuousAt_proximalOp_param hφ hconv hlsc hr x)
  have hderiv := TauCeti.hasDerivAt_toReal_moreauYosida hr hy
    (moreauYosida_ne_top hφ hτ x) (moreauYosida_ne_bot hφ hconv hlsc hτ x) hc
  refine hderiv.congr_deriv ?_
  rw [← dist_edist, dist_eq_norm,
    gradient_toReal_moreauYosida hφ hconv hlsc hτ x, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 (NNReal.coe_nonneg _)),
    Real.coe_toNNReal _ hr.le, mul_pow]
  field_simp [hr.ne']

/-- **Joint Fréchet differentiability of the Moreau–Yosida envelope** in `(r, x)` on
$(0, +\infty) \times H$: at any `(r, x)` with `0 < r`,
$D\bigl((s, y) \mapsto \mathrm{re}(e_s \varphi(y))\bigr)(r, x)(h_r, h_x) =
\langle \nabla (e_r \varphi)(x), h_x \rangle -
\frac{1}{2} \|\nabla (e_r \varphi)(x)\|^2 h_r$. -/
theorem hasFDerivAt_toReal_moreauYosida_prod {r : ℝ}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hr : 0 < r) (x : H) :
    HasFDerivAt (fun p : ℝ × H ↦ (TauCeti.moreauYosida φ p.1.toNNReal p.2).toReal)
      ((innerSL ℝ (gradient (fun z ↦ (TauCeti.moreauYosida φ r.toNNReal z).toReal) x)).comp
          (ContinuousLinearMap.snd ℝ ℝ H) -
        ((1 / 2 : ℝ) *
          ‖gradient (fun z ↦ (TauCeti.moreauYosida φ r.toNNReal z).toReal) x‖ ^ 2) •
          ContinuousLinearMap.fst ℝ ℝ H)
      (r, x) := by
  set M : ℝ × H → ℝ := fun p ↦ (TauCeti.moreauYosida φ p.1.toNNReal p.2).toReal
  set G : ℝ × H → H := fun p ↦
    gradient (fun z ↦ (TauCeti.moreauYosida φ p.1.toNNReal z).toReal) p.2
  set g₀ : H := G (r, x)
  set L : ℝ × H →L[ℝ] ℝ :=
    (innerSL ℝ g₀).comp (ContinuousLinearMap.snd ℝ ℝ H) -
      ((1 / 2 : ℝ) * ‖g₀‖ ^ 2) • ContinuousLinearMap.fst ℝ ℝ H
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hc2 : 0 < c / 2 := half_pos hc
  have hcontG : ContinuousAt G (r, x) :=
    (continuousOn_gradient_toReal_moreauYosida_prod hφ hconv hlsc).continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hr, Set.mem_univ x⟩)
  obtain ⟨δ₁, hδ₁_pos, hG_ball⟩ := Metric.continuousAt_iff.1 hcontG (c / 2) hc2
  set δ : ℝ := min δ₁ (r / 2)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (half_pos hr)
  have hparam_o := (hasDerivAt_toReal_moreauYosida_param hφ hconv hlsc hr x).isLittleO
  have hparam_ev : ∀ᶠ s in 𝓝 r,
      |M (s, x) - M (r, x) - (-(1 / 2 : ℝ) * ‖g₀‖ ^ 2) * (s - r)| ≤ (c / 2) * |s - r| := by
    filter_upwards [Asymptotics.isLittleO_iff.1 hparam_o hc2] with s hs
    simpa only [Real.norm_eq_abs, smul_eq_mul, mul_comm (s - r), M, g₀, G] using hs
  have hprod_ev : ∀ᶠ p : ℝ × H in 𝓝 (r, x),
      p ∈ Metric.ball (r, x) δ ∧
        |M (p.1, x) - M (r, x) - (-(1 / 2 : ℝ) * ‖g₀‖ ^ 2) * (p.1 - r)| ≤
          (c / 2) * |p.1 - r| :=
    Filter.inter_mem (Metric.ball_mem_nhds (r, x) hδ_pos) (continuousAt_fst.eventually hparam_ev)
  filter_upwards [hprod_ev] with ⟨s, y⟩ ⟨hball, hparam⟩
  have hsr : |s - r| < δ := by
    rw [← Real.dist_eq]; exact (max_lt_iff.1 (by simpa [Prod.dist_eq] using hball)).1
  have hyx : ‖y - x‖ < δ := by
    rw [← dist_eq_norm]; exact (max_lt_iff.1 (by simpa [Prod.dist_eq] using hball)).2
  have hs_pos : 0 < s := by linarith [(abs_lt.1 (hsr.trans_le (min_le_right _ _))).1]
  have hgrad_bound : ∀ z ∈ Metric.ball x δ,
      ‖InnerProductSpace.toDual ℝ H (G (s, z)) - InnerProductSpace.toDual ℝ H g₀‖ ≤ c / 2 := by
    intro z hz
    have hqz : dist (s, z) (r, x) < δ₁ := by
      rw [Prod.dist_eq, Real.dist_eq, max_lt_iff]
      exact ⟨hsr.trans_le (min_le_left _ _), (Metric.mem_ball.1 hz).trans_le (min_le_left _ _)⟩
    have hGz := (hG_ball hqz).le
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    simpa only [dist_eq_norm] using hGz
  have hderiv_s : ∀ z ∈ Metric.ball x δ,
      HasFDerivWithinAt (fun w ↦ M (s, w)) (InnerProductSpace.toDual ℝ H (G (s, z)))
        (Metric.ball x δ) z := fun z _ ↦ by
    have hτs : 0 < s.toNNReal := Real.toNNReal_pos.2 hs_pos
    have hg : G (s, z) = (s.toNNReal : ℝ)⁻¹ • (z - proximalOp φ s.toNNReal z) :=
      gradient_toReal_moreauYosida hφ hconv hlsc hτs z
    rw [hg]
    exact (hasGradientAt_toReal_moreauYosida hφ hconv hlsc hτs z).hasFDerivAt.hasFDerivWithinAt
  have hmvt := (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    hderiv_s hgrad_bound (Metric.mem_ball_self hδ_pos)
    (Metric.mem_ball.2 (by simpa [dist_eq_norm] using hyx))
  rw [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply] at hmvt
  have hnorm_fst : |s - r| ≤ ‖(s, y) - (r, x)‖ := by
    rw [← Real.norm_eq_abs]; exact norm_fst_le ((s, y) - (r, x))
  have hnorm_snd : ‖y - x‖ ≤ ‖(s, y) - (r, x)‖ := norm_snd_le ((s, y) - (r, x))
  have hL_eval : L ((s, y) - (r, x)) = ⟪g₀, y - x⟫_ℝ - (1 / 2 : ℝ) * ‖g₀‖ ^ 2 * (s - r) := by
    simp [L, smul_eq_mul, mul_assoc]
  rw [Real.norm_eq_abs, hL_eval]
  have hsplit : M (s, y) - M (r, x) - (⟪g₀, y - x⟫_ℝ - (1 / 2 : ℝ) * ‖g₀‖ ^ 2 * (s - r)) =
      (M (s, y) - M (s, x) - ⟪g₀, y - x⟫_ℝ) +
        (M (s, x) - M (r, x) - (-(1 / 2 : ℝ) * ‖g₀‖ ^ 2) * (s - r)) := by ring
  calc
    |M (s, y) - M (r, x) - (⟪g₀, y - x⟫_ℝ - (1 / 2 : ℝ) * ‖g₀‖ ^ 2 * (s - r))|
        ≤ |M (s, y) - M (s, x) - ⟪g₀, y - x⟫_ℝ| +
            |M (s, x) - M (r, x) - (-(1 / 2 : ℝ) * ‖g₀‖ ^ 2) * (s - r)| := by
          rw [hsplit]; exact abs_add_le _ _
    _ ≤ (c / 2) * ‖y - x‖ + (c / 2) * |s - r| := add_le_add hmvt hparam
    _ ≤ (c / 2) * ‖(s, y) - (r, x)‖ + (c / 2) * ‖(s, y) - (r, x)‖ := by gcongr
    _ = c * ‖(s, y) - (r, x)‖ := by ring

/-- **Chain rule along a curve $(r(t), x(t))$**: if `lam` and `x` are differentiable at `t` with
`0 < lam t`, then $s \mapsto \mathrm{re}(e_{\lambda(s)} \varphi(x(s)))$ has derivative
$\langle \nabla (e_{\lambda(t)} \varphi)(x(t)), x'(t) \rangle -
\frac{1}{2} \|\nabla (e_{\lambda(t)} \varphi)(x(t))\|^2 \lambda'(t)$ at `t`. -/
theorem hasDerivAt_toReal_moreauYosida_comp {lam : ℝ → ℝ} {x : ℝ → H} {t lam' : ℝ} {x' : H}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam_pos : 0 < lam t)
    (hlam : HasDerivAt lam lam' t) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ (TauCeti.moreauYosida φ (lam s).toNNReal (x s)).toReal)
      (⟪gradient (fun z ↦ (TauCeti.moreauYosida φ (lam t).toNNReal z).toReal) (x t), x'⟫_ℝ -
        (1 / 2 : ℝ) * ‖gradient (fun z ↦ (TauCeti.moreauYosida φ (lam t).toNNReal z).toReal)
          (x t)‖ ^ 2 * lam') t := by
  have hcomp := ((hasFDerivAt_toReal_moreauYosida_prod hφ hconv hlsc hlam_pos (x t)).comp t
    (hlam.hasFDerivAt.prodMk hx.hasFDerivAt)).hasDerivAt
  refine hcomp.congr_deriv ?_
  simp [smul_eq_mul, mul_assoc]

/-- **Within-set chain rule along $(r(t), x(t))$**: if `lam` and `x` have derivatives within `S`
at `t` with `0 < lam t`, then $s \mapsto \mathrm{re}(e_{\lambda(s)} \varphi(x(s)))$ has the
corresponding chain-rule derivative within `S` at `t`. -/
theorem hasDerivWithinAt_toReal_moreauYosida_comp {lam : ℝ → ℝ} {x : ℝ → H} {S : Set ℝ}
    {t lam' : ℝ} {x' : H}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam_pos : 0 < lam t)
    (hlam : HasDerivWithinAt lam lam' S t) (hx : HasDerivWithinAt x x' S t) :
    HasDerivWithinAt (fun s ↦ (TauCeti.moreauYosida φ (lam s).toNNReal (x s)).toReal)
      (⟪gradient (fun z ↦ (TauCeti.moreauYosida φ (lam t).toNNReal z).toReal) (x t), x'⟫_ℝ -
        (1 / 2 : ℝ) * ‖gradient (fun z ↦ (TauCeti.moreauYosida φ (lam t).toNNReal z).toReal)
          (x t)‖ ^ 2 * lam') S t := by
  have hcomp :=
    ((hasFDerivAt_toReal_moreauYosida_prod hφ hconv hlsc hlam_pos (x t)).comp_hasFDerivWithinAt
      t (hlam.hasFDerivWithinAt.prodMk hx.hasFDerivWithinAt)).hasDerivWithinAt
  refine hcomp.congr_deriv ?_
  simp [smul_eq_mul, mul_assoc]

end ParameterDifferentiability

/-! ### Convex subgradient and infimal inequalities -/

section SubgradientAndInfimalInequalities

/-- **Sharpened convex subgradient inequality for the Moreau–Yosida envelope**: for $r > 0$ and any
$y \in H$ with $\varphi(y) \neq +\infty$,
$\mathrm{re}(e_r \varphi(x)) - \mathrm{re}(\varphi(y)) + \frac{r}{2} \|\nabla(e_r \varphi)(x)\|^2
\le \langle \nabla(e_r \varphi)(x), x - y \rangle$. -/
theorem toReal_moreauYosida_sub_add_le_inner_gradient {r : ℝ} {x y : H}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hr : 0 < r) (hy : φ y ≠ ⊤) :
    (TauCeti.moreauYosida φ r.toNNReal x).toReal - (φ y).toReal +
        (r / 2) *
          ‖gradient (fun z ↦ (TauCeti.moreauYosida φ r.toNNReal z).toReal) x‖ ^ 2 ≤
      ⟪gradient (fun z ↦ (TauCeti.moreauYosida φ r.toNNReal z).toReal) x, x - y⟫_ℝ := by
  have hτ : 0 < r.toNNReal := Real.toNNReal_pos.2 hr
  set p := proximalOp φ r.toNNReal x
  set g := gradient (fun z ↦ (TauCeti.moreauYosida φ r.toNNReal z).toReal) x
  have hg_eq : g = r⁻¹ • (x - p) := by
    simpa only [Real.coe_toNNReal _ hr.le] using gradient_toReal_moreauYosida hφ hconv hlsc hτ x
  have hxp : x - p = r • g := by rw [hg_eq, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hsub_mem : g ∈ TauCeti.subdifferential (innerₗ H) φ p := by
    rw [hg_eq]; simpa only [Real.coe_toNNReal _ hr.le] using
      smul_sub_proximalOp_mem_subdifferential hφ hconv hlsc hτ x
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub_mem hy
  rw [innerₗ_apply_apply] at hsub
  have hinner : ⟪y - p, g⟫_ℝ = -⟪g, x - y⟫_ℝ + r * ‖g‖ ^ 2 := by
    rw [real_inner_comm, show y - p = (x - p) - (x - y) by abel, inner_sub_right, hxp,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hM := toReal_moreauYosida_eq hφ hconv hlsc hτ x
  have hquad : ‖x - p‖ ^ 2 / (2 * r) = (r / 2) * ‖g‖ ^ 2 := by
    rw [hxp, norm_smul, Real.norm_of_nonneg hr.le, mul_pow]
    field_simp [hr.ne']
  rw [Real.coe_toNNReal _ hr.le] at hM
  linarith

/-- **Convex subgradient inequality for the Moreau–Yosida envelope**: for $r > 0$ and any $y \in H$
with $\varphi(y) \neq +\infty$,
$\mathrm{re}(e_r \varphi(x)) - \mathrm{re}(\varphi(y)) \le
\langle \nabla(e_r \varphi)(x), x - y \rangle$. -/
theorem toReal_moreauYosida_sub_le_inner_gradient {r : ℝ} {x y : H}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hr : 0 < r) (hy : φ y ≠ ⊤) :
    (TauCeti.moreauYosida φ r.toNNReal x).toReal - (φ y).toReal ≤
      ⟪gradient (fun z ↦ (TauCeti.moreauYosida φ r.toNNReal z).toReal) x, x - y⟫_ℝ := by
  have hslack := toReal_moreauYosida_sub_add_le_inner_gradient (x := x) hφ hconv hlsc hr hy
  have hnonneg : 0 ≤ (r / 2) *
      ‖gradient (fun z ↦ (TauCeti.moreauYosida φ r.toNNReal z).toReal) x‖ ^ 2 := by
    positivity
  linarith

/-- **Lower bound by the global minimum**: if $z$ globally minimizes $\varphi$ and $r > 0$, then
$\mathrm{re}(\varphi(z)) \le \mathrm{re}(e_r \varphi(x))$ for every $x \in H$. -/
theorem iInf_le_toReal_moreauYosida {r : ℝ} {z : H}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hr : 0 < r) (hz : IsMinOn φ Set.univ z) (x : H) :
    (φ z).toReal ≤ (TauCeti.moreauYosida φ r.toNNReal x).toReal := by
  have hτ : 0 < r.toNNReal := Real.toNNReal_pos.2 hr
  have hM := toReal_moreauYosida_eq hφ hconv hlsc hτ x
  have hle : (φ z).toReal ≤ (φ (proximalOp φ r.toNNReal x)).toReal :=
    EReal.toReal_le_toReal (isMinOn_univ_iff.1 hz (proximalOp φ r.toNNReal x)) (hφ.ne_bot z)
      (apply_proximalOp_ne_top hφ hconv hlsc hτ x)
  have hnonneg : 0 ≤ ‖x - proximalOp φ r.toNNReal x‖ ^ 2 / (2 * (r.toNNReal : ℝ)) := by positivity
  linarith

private lemma toReal_moreauYosida_sub_eq_of_ne_top {r : ℝ} {z : H}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hr : 0 < r) (hz : φ z ≠ ⊤) (x : H) :
    (TauCeti.moreauYosida φ r.toNNReal x).toReal - (φ z).toReal =
      (φ (proximalOp φ r.toNNReal x)).toReal - (φ z).toReal +
        ‖proximalOp φ r.toNNReal x - x‖ ^ 2 / (2 * r) := by
  have hτ : 0 < r.toNNReal := Real.toNNReal_pos.2 hr
  have hp_top := apply_proximalOp_ne_top hφ hconv hlsc hτ x
  have hM_top := moreauYosida_ne_top hφ hτ x
  have hM_bot := moreauYosida_ne_bot hφ hconv hlsc hτ x
  have hz_coe : ((φ z).toReal : EReal) = φ z := EReal.coe_toReal hz (hφ.ne_bot z)
  have h_ereal : TauCeti.moreauYosida φ r.toNNReal x - φ z =
      (φ (proximalOp φ r.toNNReal x) - φ z) +
        ((‖proximalOp φ r.toNNReal x - x‖ ^ 2 / (2 * r) : ℝ) : EReal) := by
    have hadd : TauCeti.moreauYosida φ r.toNNReal x =
        φ (proximalOp φ r.toNNReal x) +
          ((‖proximalOp φ r.toNNReal x - x‖ ^ 2 / (2 * r) : ℝ) : EReal) := by
      simpa only [Real.coe_toNNReal _ hr.le, norm_sub_rev] using
        moreauYosida_eq_apply_proximalOp_add hφ hconv hlsc hτ x
    rw [hadd, ← EReal.coe_toReal hp_top (apply_proximalOp_ne_bot hφ r.toNNReal x), ← hz_coe,
      ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    ring
  rw [← EReal.coe_toReal hM_top hM_bot, ← hz_coe, ← EReal.coe_sub,
    ← EReal.coe_toReal hp_top (apply_proximalOp_ne_bot hφ r.toNNReal x),
    ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h_ereal
  exact h_ereal

/-- **Surplus decomposition above the global minimum**: if $z$ globally minimizes $\varphi$ and
$r > 0$, then
$\mathrm{re}(e_r \varphi(x)) - \mathrm{re}(\varphi(z)) =
\bigl(\mathrm{re}(\varphi(\mathrm{prox}_{r\varphi}(x))) - \mathrm{re}(\varphi(z))\bigr) +
\frac{\|\mathrm{prox}_{r\varphi}(x) - x\|^2}{2r}$. -/
theorem toReal_moreauYosida_sub_min_eq {r : ℝ} {z : H}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hr : 0 < r) (hz : IsMinOn φ Set.univ z) (x : H) :
    (TauCeti.moreauYosida φ r.toNNReal x).toReal - (φ z).toReal =
      (φ (proximalOp φ r.toNNReal x)).toReal - (φ z).toReal +
        ‖proximalOp φ r.toNNReal x - x‖ ^ 2 / (2 * r) := by
  obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
  have hz_top : φ z ≠ ⊤ := ne_top_of_le_ne_top hz₀ (isMinOn_univ_iff.1 hz z₀)
  exact toReal_moreauYosida_sub_eq_of_ne_top hφ hconv hlsc hr hz_top x

end SubgradientAndInfimalInequalities

end MoreauParameterTheory

/-! ### Non-vacuity, tightness, and sharpness witnesses -/

section Witnesses

private lemma isProperPotential_half_norm_sq {H : Type*} [NormedAddCommGroup H] :
    IsProperPotential (fun z : H ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) :=
  ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

private lemma convex_epigraph_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    Convex ℝ {q : H × ℝ | ((‖q.1‖ ^ 2 / 2 : ℝ) : EReal) ≤ q.2} := by
  have hepi : {q : H × ℝ | ((‖q.1‖ ^ 2 / 2 : ℝ) : EReal) ≤ q.2} =
      {q : H × ℝ | (((1 / 2 : ℝ) * ‖q.1‖ ^ 2 : ℝ) : EReal) ≤ q.2} := by
    ext ⟨z, r⟩; simp [div_eq_mul_inv, mul_comm]
  rw [hepi]
  exact (isStronglyConvexWith_half_mul_norm_sq 1).convex_epigraph zero_le_one

private lemma lsc_half_norm_sq {H : Type*} [NormedAddCommGroup H] :
    LowerSemicontinuous (fun z : H ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) :=
  (continuous_coe_real_ereal.comp
    ((continuous_norm.pow 2).div_const 2)).lowerSemicontinuous

private lemma gradient_toReal_moreauYosida_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (τ : ℝ≥0) (x : H) :
    gradient (fun z ↦ (TauCeti.moreauYosida
        (fun y : H ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) τ z).toReal) x =
      (1 + (τ : ℝ))⁻¹ • x := by
  have heq : (fun z ↦ (TauCeti.moreauYosida
      (fun y : H ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) τ z).toReal) =
      fun z : H ↦ (1 + (τ : ℝ))⁻¹ / 2 * ‖z‖ ^ 2 + 0 := by
    ext z
    rw [TauCeti.moreauYosida_half_norm_sq, EReal.toReal_coe]
    have hpos : (0 : ℝ) < 1 + τ := by positivity
    field_simp [hpos.ne']
    ring
  rw [heq, TauCeti.gradient_mul_norm_sq_add]

private lemma isProperPotential_norm {H : Type*} [NormedAddCommGroup H] :
    IsProperPotential (fun z : H ↦ (‖z‖ : EReal)) :=
  ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

private lemma convex_epigraph_norm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] :
    Convex ℝ {q : H × ℝ | (‖q.1‖ : EReal) ≤ q.2} := by
  have hconv_on : ConvexOn ℝ Set.univ (fun z : H ↦ ‖z‖) :=
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ (norm_add_le _ _).trans_eq <| by
      simp only [smul_eq_mul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]⟩
  convert hconv_on.convex_epigraph using 1
  ext ⟨z, r⟩
  simp [EReal.coe_le_coe_iff]

private lemma lsc_norm {H : Type*} [NormedAddCommGroup H] :
    LowerSemicontinuous (fun z : H ↦ (‖z‖ : EReal)) :=
  (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous

private noncomputable def twoPointFun {H : Type*} [Zero H] [SMul ℝ H] (v z : H) : EReal := by
  classical exact if z = 0 then (1 : EReal) else if z = (2 : ℝ) • v then (0 : EReal) else ⊤

private lemma twoPointFun_zero {H : Type*} [Zero H] [SMul ℝ H] (v : H) :
    twoPointFun v 0 = 1 := by
  classical simp [twoPointFun]

private lemma twoPointFun_two_smul {H : Type*} [Zero H] [SMul ℝ H] {v : H}
    (hv2 : (2 : ℝ) • v ≠ 0) : twoPointFun v ((2 : ℝ) • v) = 0 := by
  classical simp [twoPointFun, hv2]

private lemma twoPointFun_of_ne {H : Type*} [Zero H] [SMul ℝ H] {v z : H}
    (hz0 : z ≠ 0) (hz2 : z ≠ (2 : ℝ) • v) : twoPointFun v z = ⊤ := by
  classical simp [twoPointFun, hz0, hz2]

private lemma twoPoint_proper_lsc_nonconvex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {v : H} (hv : ‖v‖ = 1) :
    IsProperPotential (twoPointFun v) ∧ LowerSemicontinuous (twoPointFun v) ∧
      ¬ Convex ℝ {q : H × ℝ | twoPointFun v q.1 ≤ q.2} := by
  have hv2_ne : (2 : ℝ) • v ≠ 0 := by
    intro h0
    have hnorm := congrArg norm h0
    rw [norm_smul, Real.norm_ofNat, hv, mul_one, norm_zero] at hnorm
    norm_num at hnorm
  have hv_ne0 : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv; norm_num at hv
  have hv_ne2 : v ≠ (2 : ℝ) • v := fun h2 ↦ by
    have hnorm := congrArg norm h2
    rw [norm_smul, Real.norm_ofNat, hv, mul_one] at hnorm
    norm_num at hnorm
  refine ⟨⟨fun z ↦ ?_, (2 : ℝ) • v, by simp [twoPointFun_two_smul hv2_ne]⟩, ?_, ?_⟩
  · by_cases h0 : z = 0
    · rw [h0, twoPointFun_zero, ← EReal.coe_one]; exact EReal.coe_ne_bot 1
    · by_cases h2 : z = (2 : ℝ) • v
      · simp [h2, twoPointFun_two_smul hv2_ne]
      · simp [twoPointFun_of_ne h0 h2]
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    rcases eq_or_ne a ⊤ with rfl | ha_top
    · convert isClosed_univ using 1
      ext z; simp
    · refine ((Set.finite_singleton (0 : H)).insert ((2 : ℝ) • v)).subset
        (fun z hz ↦ ?_) |>.isClosed
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff]
        at hz ⊢
      by_contra hnot
      push Not at hnot
      rw [twoPointFun_of_ne hnot.2 hnot.1, top_le_iff] at hz
      exact ha_top hz
  · intro hconv
    have h0_mem : ((0 : H), (1 : ℝ)) ∈ {q : H × ℝ | twoPointFun v q.1 ≤ q.2} := by
      simp [Set.mem_ofPred_eq, twoPointFun_zero]
    have h2_mem : ((2 : ℝ) • v, (0 : ℝ)) ∈ {q : H × ℝ | twoPointFun v q.1 ≤ q.2} := by
      simp [Set.mem_ofPred_eq, twoPointFun_two_smul hv2_ne]
    have hmid := hconv h0_mem h2_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, zero_add, smul_smul, Set.mem_ofPred_eq]
      at hmid
    have hmid_val : ((1 / 2 : ℝ) * 2) • v = v := by norm_num
    rw [hmid_val, twoPointFun_of_ne hv_ne0 hv_ne2, top_le_iff] at hmid
    exact EReal.coe_ne_top _ hmid

private lemma twoPoint_moreauYosida_small_ball {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {v : H} (hv : ‖v‖ = 1) {τ : ℝ≥0} (hτ_pos : 0 < τ)
    (hτ_lt : (τ : ℝ) < 3 / 2) {x : H} (hx : x ∈ Metric.ball (0 : H) (1 / 4)) :
    TauCeti.moreauYosida (twoPointFun v) τ x = ((1 + ‖x‖ ^ 2 / (2 * τ) : ℝ) : EReal) ∧
      TauCeti.moreauYosidaResolvent (twoPointFun v) τ x = {0} := by
  have hx_norm : ‖x‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hτ_r : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ_pos
  have hv2_norm : ‖(2 : ℝ) • v‖ = 2 := by rw [norm_smul, Real.norm_ofNat, hv, mul_one]
  have hv2_ne : (2 : ℝ) • v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv2_norm; norm_num at hv2_norm
  have h2_gt : 1 + ‖x‖ ^ 2 / (2 * (τ : ℝ)) < ‖x - (2 : ℝ) • v‖ ^ 2 / (2 * τ) := by
    have htri : 7 / 4 < ‖x - (2 : ℝ) • v‖ := by
      have h1 := norm_sub_norm_le ((2 : ℝ) • v) x
      rw [hv2_norm, norm_sub_rev] at h1
      linarith
    have hsq1 : (49 / 16 : ℝ) < ‖x - (2 : ℝ) • v‖ ^ 2 := by nlinarith
    have hsq2 : ‖x‖ ^ 2 < 1 / 16 := by nlinarith [norm_nonneg x]
    have hdiff : (48 / 16 : ℝ) < ‖x - (2 : ℝ) • v‖ ^ 2 - ‖x‖ ^ 2 := by linarith
    have hτ2 : 2 * (τ : ℝ) < 3 := by linarith
    have h1 : 1 < (‖x - (2 : ℝ) • v‖ ^ 2 - ‖x‖ ^ 2) / (2 * τ) :=
      (one_lt_div (by positivity)).2 (by linarith)
    rw [sub_div] at h1
    linarith
  have hle_all : ∀ y : H, ((1 + ‖x‖ ^ 2 / (2 * τ) : ℝ) : EReal) ≤
      twoPointFun v y + (edist x y ^ 2 / (2 * τ) : ℝ≥0∞) := fun y ↦ by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ_pos, dist_eq_norm]
    by_cases hy0 : y = 0
    · simp [hy0, twoPointFun_zero]
    · by_cases hy2 : y = (2 : ℝ) • v
      · rw [hy2, twoPointFun_two_smul hv2_ne, zero_add, EReal.coe_le_coe_iff]
        exact h2_gt.le
      · rw [twoPointFun_of_ne hy0 hy2, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
  have hM : TauCeti.moreauYosida (twoPointFun v) τ x =
      ((1 + ‖x‖ ^ 2 / (2 * τ) : ℝ) : EReal) := by
    refine le_antisymm ?_ (TauCeti.le_moreauYosida_iff.2 fun y _ ↦ hle_all y)
    have h0 := TauCeti.moreauYosida_le (twoPointFun v) τ (x := x) (y := 0) (edist_ne_top x 0)
    rwa [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ_pos, dist_zero_right,
      twoPointFun_zero, ← EReal.coe_one, ← EReal.coe_add] at h0
  refine ⟨hM, ?_⟩
  ext y
  rw [TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida, hM, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, heq⟩ ↦ ?_, fun hy0 ↦ ?_⟩
  · by_contra hy_ne
    by_cases hy2 : y = (2 : ℝ) • v
    · rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ_pos, dist_eq_norm, hy2,
        twoPointFun_two_smul hv2_ne, zero_add, EReal.coe_eq_coe_iff] at heq
      linarith
    · rw [twoPointFun_of_ne hy_ne hy2, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)] at heq
      exact EReal.coe_ne_top _ heq.symm
  · subst hy0
    refine ⟨edist_ne_top x 0, ?_⟩
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ_pos, dist_zero_right, twoPointFun_zero,
      ← EReal.coe_one, ← EReal.coe_add]

private lemma twoPoint_moreauYosida_large_ball {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {v : H} (hv : ‖v‖ = 1) {τ : ℝ≥0} (hτ_gt : (11 / 4 : ℝ) < τ)
    {x : H} (hx : x ∈ Metric.ball (0 : H) (1 / 4)) :
    TauCeti.moreauYosida (twoPointFun v) τ x = ((‖x - (2 : ℝ) • v‖ ^ 2 / (2 * τ) : ℝ) : EReal) ∧
      TauCeti.moreauYosidaResolvent (twoPointFun v) τ x = {(2 : ℝ) • v} := by
  have hx_norm : ‖x‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hτ_pos : 0 < τ := NNReal.coe_pos.1 (by linarith)
  have hτ_r : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ_pos
  have hv2_norm : ‖(2 : ℝ) • v‖ = 2 := by rw [norm_smul, Real.norm_ofNat, hv, mul_one]
  have hv2_ne : (2 : ℝ) • v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv2_norm; norm_num at hv2_norm
  have h0_gt : ‖x - (2 : ℝ) • v‖ ^ 2 / (2 * (τ : ℝ)) < 1 + ‖x‖ ^ 2 / (2 * τ) := by
    have htri : ‖x - (2 : ℝ) • v‖ < 9 / 4 := by
      calc ‖x - (2 : ℝ) • v‖ ≤ ‖x‖ + ‖(2 : ℝ) • v‖ := norm_sub_le _ _
        _ < 1 / 4 + 2 := by linarith
        _ = 9 / 4 := by norm_num
    have hsq : ‖x - (2 : ℝ) • v‖ ^ 2 < 81 / 16 := by nlinarith [norm_nonneg (x - (2 : ℝ) • v)]
    have h2τ : (11 / 2 : ℝ) < 2 * (τ : ℝ) := by linarith
    have h1 : ‖x - (2 : ℝ) • v‖ ^ 2 / (2 * (τ : ℝ)) < (81 / 16) / (2 * (τ : ℝ)) := by gcongr
    have h2 : (81 / 16 : ℝ) / (2 * (τ : ℝ)) < (81 / 16) / (11 / 2) := by gcongr
    have h3 : (0 : ℝ) ≤ ‖x‖ ^ 2 / (2 * τ) := by positivity
    linarith
  have hle_all : ∀ y : H, ((‖x - (2 : ℝ) • v‖ ^ 2 / (2 * τ) : ℝ) : EReal) ≤
      twoPointFun v y + (edist x y ^ 2 / (2 * τ) : ℝ≥0∞) := fun y ↦ by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ_pos, dist_eq_norm]
    by_cases hy0 : y = 0
    · rw [hy0, twoPointFun_zero, sub_zero, ← EReal.coe_one, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact h0_gt.le
    · by_cases hy2 : y = (2 : ℝ) • v
      · simp [hy2, twoPointFun_two_smul hv2_ne]
      · rw [twoPointFun_of_ne hy0 hy2, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
  have hM : TauCeti.moreauYosida (twoPointFun v) τ x =
      ((‖x - (2 : ℝ) • v‖ ^ 2 / (2 * τ) : ℝ) : EReal) := by
    refine le_antisymm ?_ (TauCeti.le_moreauYosida_iff.2 fun y _ ↦ hle_all y)
    have h2 := TauCeti.moreauYosida_le (twoPointFun v) τ (x := x) (y := (2 : ℝ) • v)
      (edist_ne_top x _)
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ_pos, dist_eq_norm,
      twoPointFun_two_smul hv2_ne, zero_add] at h2
    exact h2
  refine ⟨hM, ?_⟩
  ext y
  rw [TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida, hM, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, heq⟩ ↦ ?_, fun hy2 ↦ ?_⟩
  · by_contra hy_ne
    by_cases hy0 : y = 0
    · rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ_pos, dist_eq_norm, hy0,
        twoPointFun_zero, sub_zero, ← EReal.coe_one, ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
      linarith
    · rw [twoPointFun_of_ne hy0 hy_ne, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)] at heq
      exact EReal.coe_ne_top _ heq.symm
  · subst hy2
    refine ⟨edist_ne_top x _, ?_⟩
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ_pos, dist_eq_norm,
      twoPointFun_two_smul hv2_ne, zero_add]

private lemma twoPoint_moreauYosida_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {v : H} (hv : ‖v‖ = 1) {τ : ℝ≥0} (hτ_pos : 0 < τ) :
    TauCeti.moreauYosida (twoPointFun v) τ 0 = ((min (1 : ℝ) (2 / τ) : ℝ) : EReal) ∧
      ((τ : ℝ) < 2 → TauCeti.moreauYosidaResolvent (twoPointFun v) τ 0 = {0}) ∧
      (2 < (τ : ℝ) → TauCeti.moreauYosidaResolvent (twoPointFun v) τ 0 = {(2 : ℝ) • v}) := by
  have hτ_r : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ_pos
  have hv2_norm : ‖(2 : ℝ) • v‖ = 2 := by rw [norm_smul, Real.norm_ofNat, hv, mul_one]
  have hv2_ne : (2 : ℝ) • v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv2_norm; norm_num at hv2_norm
  have hpen0 : twoPointFun v 0 + (edist (0 : H) 0 ^ 2 / (2 * τ) : ℝ≥0∞) = (1 : ℝ) := by
    simp [twoPointFun_zero]
  have hpen2 : twoPointFun v ((2 : ℝ) • v) +
      (edist (0 : H) ((2 : ℝ) • v) ^ 2 / (2 * τ) : ℝ≥0∞) = ((2 / (τ : ℝ) : ℝ) : EReal) := by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ_pos, dist_zero_left, hv2_norm,
      twoPointFun_two_smul hv2_ne, zero_add, EReal.coe_eq_coe_iff]
    field_simp [hτ_r.ne']
  have hM : TauCeti.moreauYosida (twoPointFun v) τ 0 = ((min (1 : ℝ) (2 / τ) : ℝ) : EReal) := by
    refine le_antisymm ?_ (TauCeti.le_moreauYosida_iff.2 fun y _ ↦ ?_)
    · exact le_min
        ((TauCeti.moreauYosida_le (twoPointFun v) τ (edist_ne_top 0 0)).trans_eq hpen0)
        ((TauCeti.moreauYosida_le (twoPointFun v) τ
          (edist_ne_top 0 ((2 : ℝ) • v))).trans_eq hpen2)
    · by_cases hy0 : y = 0
      · rw [hy0, hpen0, EReal.coe_le_coe_iff]; exact min_le_left _ _
      · by_cases hy2 : y = (2 : ℝ) • v
        · rw [hy2, hpen2, EReal.coe_le_coe_iff]; exact min_le_right _ _
        · rw [twoPointFun_of_ne hy0 hy2, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
          exact le_top
  refine ⟨hM, fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have h1lt : (1 : ℝ) < 2 / τ := (one_lt_div hτ_r).2 hlt
    ext y
    rw [TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida, hM, min_eq_left h1lt.le,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨_, heq⟩ ↦ ?_, fun hy0 ↦ ⟨edist_ne_top 0 y, by rw [hy0, hpen0]⟩⟩
    by_contra hy_ne
    by_cases hy2 : y = (2 : ℝ) • v
    · rw [hy2, hpen2, EReal.coe_eq_coe_iff] at heq; linarith
    · rw [twoPointFun_of_ne hy_ne hy2,
        EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)] at heq
      exact EReal.coe_ne_top _ heq.symm
  · have h2lt : 2 / (τ : ℝ) < 1 := (div_lt_one hτ_r).2 hgt
    ext y
    rw [TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida, hM, min_eq_right h2lt.le,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨_, heq⟩ ↦ ?_, fun hy2 ↦ ⟨edist_ne_top 0 y, by rw [hy2, hpen2]⟩⟩
    by_contra hy_ne
    by_cases hy0 : y = 0
    · rw [hy0, hpen0, EReal.coe_eq_coe_iff] at heq; linarith
    · rw [twoPointFun_of_ne hy0 hy_ne,
        EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)] at heq
      exact EReal.coe_ne_top _ heq.symm

/-- **Non-vacuity and closed-form quadratic witness**: on any nontrivial complete real inner
product space $H$, the quadratic potential $\varphi(z) = \frac{1}{2}\|z\|^2$ satisfies all standing
hypotheses, attains its global minimum at $0$, and gives exact closed-form evaluations for the
envelope, gradient, parameter derivative, and proximal operator. -/
theorem exists_nontrivial_moreauParameter_quadratic (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    let φ : H → EReal := fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)
    IsProperPotential φ ∧ Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2} ∧ LowerSemicontinuous φ ∧
      IsMinOn φ Set.univ 0 ∧
      ∃ x : H, x ≠ 0 ∧ ∀ {r : ℝ}, 0 < r →
        (TauCeti.moreauYosida φ r.toNNReal x).toReal = ‖x‖ ^ 2 / (2 * (1 + r)) ∧
        gradient (fun z ↦ (TauCeti.moreauYosida φ r.toNNReal z).toReal) x = (1 + r)⁻¹ • x ∧
        HasDerivAt (fun s : ℝ ↦ (TauCeti.moreauYosida φ s.toNNReal x).toReal)
          (-(1 / 2 : ℝ) * ‖(1 + r)⁻¹ • x‖ ^ 2) r ∧
        proximalOp φ r.toNNReal x = (1 + r)⁻¹ • x := by
  refine ⟨isProperPotential_half_norm_sq, convex_epigraph_half_norm_sq, lsc_half_norm_sq,
    isMinOn_univ_iff.2 fun z ↦ EReal.coe_le_coe_iff.2 (by
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
      positivity), ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  refine ⟨x, hx, fun {r} hr ↦ ?_⟩
  have hM : (TauCeti.moreauYosida (fun z : H ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal))
      r.toNNReal x).toReal = ‖x‖ ^ 2 / (2 * (1 + r)) := by
    rw [TauCeti.moreauYosida_half_norm_sq, Real.coe_toNNReal _ hr.le, EReal.toReal_coe]
  have hg : gradient (fun z ↦ (TauCeti.moreauYosida
      (fun y : H ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) r.toNNReal z).toReal) x = (1 + r)⁻¹ • x := by
    rw [gradient_toReal_moreauYosida_half_norm_sq, Real.coe_toNNReal _ hr.le]
  have hd := hasDerivAt_toReal_moreauYosida_param isProperPotential_half_norm_sq
    convex_epigraph_half_norm_sq lsc_half_norm_sq hr x
  rw [hg] at hd
  have hp : proximalOp (fun z : H ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) r.toNNReal x =
      (1 + r)⁻¹ • x := by
    rw [proximalOp_eq_of_moreauYosidaResolvent_eq_singleton
      (TauCeti.moreauYosidaResolvent_half_norm_sq r.toNNReal x), Real.coe_toNNReal _ hr.le]
  exact ⟨hM, hg, hd, hp⟩

/-- **Exact step-size tightness witness**: on any nontrivial complete real inner product space $H$,
the norm potential $\varphi(z) = \|z\|$ satisfies all standing hypotheses and achieves exact
equality in `norm_proximalOp_sub_proximalOp_le` for all $\tau_1, \tau_2 > 0$ at sufficiently large
$x \neq 0$. -/
theorem exists_nontrivial_tight_proximalOp_sub (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    let φ : H → EReal := fun z ↦ (‖z‖ : EReal)
    IsProperPotential φ ∧ Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2} ∧ LowerSemicontinuous φ ∧
      ∀ {τ₁ τ₂ : ℝ≥0}, 0 < τ₁ → 0 < τ₂ → ∃ x : H, x ≠ 0 ∧
        ‖proximalOp φ τ₁ x - proximalOp φ τ₂ x‖ =
          |(τ₁ : ℝ) - τ₂| * ‖gradient (fun z ↦ (TauCeti.moreauYosida φ τ₁ z).toReal) x‖ := by
  refine ⟨isProperPotential_norm, convex_epigraph_norm, lsc_norm, fun {τ₁ τ₂} hτ₁ hτ₂ ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  set c : ℝ := ((τ₁ : ℝ) + τ₂ + 1) / ‖u‖
  have hc_pos : 0 < c := by positivity
  set x : H := c • u
  have hx_norm : ‖x‖ = (τ₁ : ℝ) + τ₂ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
    dsimp only [c]; field_simp [hu_pos.ne']
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hx_norm
    linarith [NNReal.coe_nonneg τ₁, NNReal.coe_nonneg τ₂]
  have hlt₁ : (τ₁ : ℝ) < ‖x‖ := by linarith [NNReal.coe_nonneg τ₂]
  have hlt₂ : (τ₂ : ℝ) < ‖x‖ := by linarith [NNReal.coe_nonneg τ₁]
  have hp₁ := proximalOp_norm_of_lt_norm hτ₁ hlt₁
  have hp₂ := proximalOp_norm_of_lt_norm hτ₂ hlt₂
  have hτ₁_ne : (τ₁ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hτ₁).ne'
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx_ne
  have hg : gradient (fun z ↦ (TauCeti.moreauYosida (fun y : H ↦ (‖y‖ : EReal)) τ₁ z).toReal) x =
      ‖x‖⁻¹ • x := by
    rw [gradient_toReal_moreauYosida isProperPotential_norm convex_epigraph_norm lsc_norm hτ₁ x,
      hp₁, show x - (1 - (τ₁ : ℝ) / ‖x‖) • x = ((τ₁ : ℝ) / ‖x‖) • x by module, smul_smul]
    congr 1; field_simp [hτ₁_ne, hx_pos.ne']
  have hg_norm : ‖gradient (fun z ↦ (TauCeti.moreauYosida (fun y : H ↦ (‖y‖ : EReal))
      τ₁ z).toReal) x‖ = 1 := by
    rw [hg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
  have hdiff : proximalOp (fun z : H ↦ (‖z‖ : EReal)) τ₁ x -
      proximalOp (fun z : H ↦ (‖z‖ : EReal)) τ₂ x = (((τ₂ : ℝ) - τ₁) / ‖x‖) • x := by
    rw [hp₁, hp₂]; module
  refine ⟨x, hx_ne, ?_⟩
  rw [hdiff, hg_norm, mul_one, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos hx_pos, div_mul_cancel₀ _ hx_pos.ne', abs_sub_comm]

/-- **Nonconvexity sharpness witness**: on any nontrivial complete real inner product space $H$,
there exists a proper, lower semicontinuous, nonconvex potential $\psi$ for which the step-size
proximal Lipschitz inequality, parameter continuity of `proximalOp`, envelope-gradient parameter
variation estimate, parameter differentiability of `moreauYosida`, and convex subgradient
inequality all simultaneously fail. -/
theorem exists_nontrivial_not_moreauParameter_of_nonconvex (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ ψ : H → EReal, IsProperPotential ψ ∧ LowerSemicontinuous ψ ∧
      ¬ Convex ℝ {q : H × ℝ | ψ q.1 ≤ q.2} ∧
      (∃ x : H, ∃ τ₁ τ₂ : ℝ≥0, 0 < τ₁ ∧ 0 < τ₂ ∧
        ¬ (‖proximalOp ψ τ₁ x - proximalOp ψ τ₂ x‖ ≤
          |(τ₁ : ℝ) - τ₂| * ‖gradient (fun z ↦ (TauCeti.moreauYosida ψ τ₁ z).toReal) x‖) ∧
        ¬ (‖gradient (fun z ↦ (TauCeti.moreauYosida ψ τ₁ z).toReal) x -
            gradient (fun z ↦ (TauCeti.moreauYosida ψ τ₂ z).toReal) x‖ ≤
          (2 / (τ₂ : ℝ)) * |(τ₁ : ℝ) - τ₂| *
            ‖gradient (fun z ↦ (TauCeti.moreauYosida ψ τ₁ z).toReal) x‖)) ∧
      (∃ x : H, ¬ ContinuousOn (fun r : ℝ ↦ proximalOp ψ r.toNNReal x) (Ioi 0) ∧
        ∃ r : ℝ, 0 < r ∧ ¬ DifferentiableAt ℝ
          (fun s : ℝ ↦ (TauCeti.moreauYosida ψ s.toNNReal x).toReal) r) ∧
      (∃ r : ℝ, 0 < r ∧ ∃ x y : H, ψ y ≠ ⊤ ∧
        ¬ ((TauCeti.moreauYosida ψ r.toNNReal x).toReal - (ψ y).toReal ≤
          ⟪gradient (fun z ↦ (TauCeti.moreauYosida ψ r.toNNReal z).toReal) x, x - y⟫_ℝ)) := by
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  set v : H := ‖u‖⁻¹ • u
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  set ψ : H → EReal := twoPointFun v
  obtain ⟨hψ_prop, hψ_lsc, hψ_nconv⟩ := twoPoint_proper_lsc_nonconvex hv
  have hv2_norm : ‖(2 : ℝ) • v‖ = 2 := by rw [norm_smul, Real.norm_ofNat, hv, mul_one]
  have hv2_ne : (2 : ℝ) • v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv2_norm; norm_num at hv2_norm
  have hball0 : Metric.ball (0 : H) (1 / 4) ∈ 𝓝 (0 : H) := Metric.ball_mem_nhds 0 (by norm_num)
  have h1_ball (z : H) (hz : z ∈ Metric.ball (0 : H) (1 / 4)) :=
    twoPoint_moreauYosida_small_ball hv (τ := 1) zero_lt_one (by norm_num) hz
  have h3_ball (z : H) (hz : z ∈ Metric.ball (0 : H) (1 / 4)) :=
    twoPoint_moreauYosida_large_ball hv (τ := (3 : ℝ≥0)) (by norm_num) hz
  have hprox1 : proximalOp ψ 1 0 = 0 :=
    proximalOp_eq_of_moreauYosidaResolvent_eq_singleton
      (h1_ball 0 (Metric.mem_ball_self (by norm_num))).2
  have hprox3 : proximalOp ψ (3 : ℝ≥0) 0 = (2 : ℝ) • v :=
    proximalOp_eq_of_moreauYosidaResolvent_eq_singleton
      (h3_ball 0 (Metric.mem_ball_self (by norm_num))).2
  have hgrad1 : gradient (fun z ↦ (TauCeti.moreauYosida ψ 1 z).toReal) 0 = 0 := by
    have hev : (fun z ↦ (TauCeti.moreauYosida ψ 1 z).toReal) =ᶠ[𝓝 (0 : H)]
        fun z ↦ (1 : ℝ) / 2 * ‖z‖ ^ 2 + 1 := by
      filter_upwards [hball0] with z hz
      rw [(h1_ball z hz).1, EReal.toReal_coe]
      norm_num; ring
    rw [hev.gradient_eq, TauCeti.gradient_mul_norm_sq_add, smul_zero]
  have hgrad3 : gradient (fun z ↦ (TauCeti.moreauYosida ψ (3 : ℝ≥0) z).toReal) 0 =
      -(2 / 3 : ℝ) • v := by
    have hev : (fun z ↦ (TauCeti.moreauYosida ψ (3 : ℝ≥0) z).toReal) =ᶠ[𝓝 (0 : H)]
        fun z ↦ (1 / 6 : ℝ) * ‖z - (2 : ℝ) • v‖ ^ 2 := by
      filter_upwards [hball0] with z hz
      rw [(h3_ball z hz).1, EReal.toReal_coe]
      norm_num; ring
    have h0 := ((TauCeti.hasGradientAt_norm_sq_sub ((2 : ℝ) • v) (0 : H)).hasFDerivAt.const_mul
      (1 / 6 : ℝ)).hasGradientAt
    rw [hev.gradient_eq, h0.gradient, map_smul, LinearIsometryEquiv.symm_apply_apply]
    module
  have hnot_cont : ¬ ContinuousOn (fun r : ℝ ↦ proximalOp ψ r.toNNReal 0) (Ioi 0) := by
    intro hcont
    have hcat : ContinuousAt (fun r : ℝ ↦ proximalOp ψ r.toNNReal 0) 2 :=
      hcont.continuousAt (isOpen_Ioi.mem_nhds (by norm_num))
    have hleft : ∀ᶠ r : ℝ in 𝓝[<] 2, proximalOp ψ r.toNNReal 0 = 0 := by
      filter_upwards [inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2)))
        self_mem_nhdsWithin] with r ⟨hr0, hr2⟩
      exact proximalOp_eq_of_moreauYosidaResolvent_eq_singleton
        ((twoPoint_moreauYosida_zero hv (Real.toNNReal_pos.2 hr0)).2.1
          (by rw [Real.coe_toNNReal _ hr0.le]; exact hr2))
    have hright : ∀ᶠ r : ℝ in 𝓝[>] 2, proximalOp ψ r.toNNReal 0 = (2 : ℝ) • v := by
      filter_upwards [self_mem_nhdsWithin] with r (hr2 : 2 < r)
      have hr0 : 0 < r := by linarith
      exact proximalOp_eq_of_moreauYosidaResolvent_eq_singleton
        ((twoPoint_moreauYosida_zero hv (Real.toNNReal_pos.2 hr0)).2.2
          (by rw [Real.coe_toNNReal _ hr0.le]; exact hr2))
    have h0_eq : proximalOp ψ (2 : ℝ).toNNReal 0 = 0 :=
      tendsto_nhds_unique (hcat.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (hleft.mono fun _ h ↦ h.symm))
    have h2_eq : proximalOp ψ (2 : ℝ).toNNReal 0 = (2 : ℝ) • v :=
      tendsto_nhds_unique (hcat.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (hright.mono fun _ h ↦ h.symm))
    exact hv2_ne (h2_eq.symm.trans h0_eq)
  have hnot_diff : ¬ DifferentiableAt ℝ
      (fun s : ℝ ↦ (TauCeti.moreauYosida ψ s.toNNReal 0).toReal) 2 := by
    intro hdiff
    have hm := hdiff.hasDerivAt
    have hM2 : (TauCeti.moreauYosida ψ (2 : ℝ).toNNReal 0).toReal = 1 := by
      rw [(twoPoint_moreauYosida_zero hv (Real.toNNReal_pos.2 (by norm_num))).1,
        Real.coe_toNNReal _ (by norm_num), EReal.toReal_coe]
      norm_num
    have hleft_ev : (fun s : ℝ ↦ (TauCeti.moreauYosida ψ s.toNNReal 0).toReal) =ᶠ[𝓝[Iio 2] 2]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2)))
        self_mem_nhdsWithin] with s ⟨hs0, hs2⟩
      rw [(twoPoint_moreauYosida_zero hv (Real.toNNReal_pos.2 hs0)).1,
        Real.coe_toNNReal _ hs0.le, EReal.toReal_coe]
      exact min_eq_left ((one_lt_div hs0).2 hs2).le
    have hright_ev : (fun s : ℝ ↦ (TauCeti.moreauYosida ψ s.toNNReal 0).toReal) =ᶠ[𝓝[Ioi 2] 2]
        fun s : ℝ ↦ 2 / s := by
      filter_upwards [self_mem_nhdsWithin] with s (hs2 : 2 < s)
      have hs0 : 0 < s := by linarith
      rw [(twoPoint_moreauYosida_zero hv (Real.toNNReal_pos.2 hs0)).1,
        Real.coe_toNNReal _ hs0.le, EReal.toReal_coe]
      exact min_eq_right ((div_lt_one hs0).2 hs2).le
    have hm0 : deriv (fun s : ℝ ↦ (TauCeti.moreauYosida ψ s.toNNReal 0).toReal) 2 = 0 := by
      have h1 := (hasDerivWithinAt_const 2 (Iio 2) (1 : ℝ)).congr_of_eventuallyEq hleft_ev hM2
      exact (hm.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 2)).symm.trans
        (h1.derivWithin (uniqueDiffWithinAt_Iio 2))
    have hm1 : deriv (fun s : ℝ ↦ (TauCeti.moreauYosida ψ s.toNNReal 0).toReal) 2 =
        -(1 / 2 : ℝ) := by
      have hdiv : HasDerivAt (fun s : ℝ ↦ 2 / s) (-(1 / 2 : ℝ)) 2 :=
        ((hasDerivAt_const 2 (2 : ℝ)).fun_div (hasDerivAt_id 2) (by norm_num)).congr_deriv
          (by norm_num)
      have h2 := hdiv.hasDerivWithinAt.congr_of_eventuallyEq hright_ev (by rw [hM2]; norm_num)
      exact (hm.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 2)).symm.trans
        (h2.derivWithin (uniqueDiffWithinAt_Ioi 2))
    linarith
  have hM1_0 : (TauCeti.moreauYosida ψ 1 0).toReal = 1 := by
    rw [(h1_ball 0 (Metric.mem_ball_self (by norm_num))).1, norm_zero]
    simp
  have hψ2 : ψ ((2 : ℝ) • v) = 0 := twoPointFun_two_smul hv2_ne
  refine ⟨ψ, hψ_prop, hψ_lsc, hψ_nconv, ⟨0, 1, 3, zero_lt_one, by norm_num, ?_, ?_⟩,
    ⟨0, hnot_cont, 2, by norm_num, hnot_diff⟩,
    ⟨1, zero_lt_one, 0, (2 : ℝ) • v, by simp [hψ2], ?_⟩⟩
  · rw [hprox1, hprox3, hgrad1, zero_sub, norm_neg, hv2_norm, norm_zero, mul_zero]
    norm_num
  · rw [hgrad1, hgrad3, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, hv, mul_one,
      norm_zero, mul_zero]
    norm_num
  · rw [show (1 : ℝ).toNNReal = 1 by norm_num, hM1_0, hgrad1, hψ2, EReal.toReal_zero, sub_zero,
      inner_zero_left]
    norm_num

private noncomputable def zeroIndicator {H : Type*} [Zero H] (z : H) : EReal := by
  classical exact if z = 0 then (0 : EReal) else ⊤

private lemma zeroIndicator_zero {H : Type*} [Zero H] :
    zeroIndicator (0 : H) = 0 := by
  classical simp [zeroIndicator]

private lemma zeroIndicator_of_ne {H : Type*} [Zero H] {z : H} (hz : z ≠ 0) :
    zeroIndicator z = ⊤ := by
  classical simp [zeroIndicator, hz]

private lemma zeroIndicator_proper_convex_lsc_min {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] :
    IsProperPotential (zeroIndicator (H := H)) ∧
      Convex ℝ {q : H × ℝ | zeroIndicator q.1 ≤ q.2} ∧
      LowerSemicontinuous (zeroIndicator (H := H)) ∧
      IsMinOn (zeroIndicator (H := H)) Set.univ 0 := by
  refine ⟨⟨fun z ↦ ?_, 0, by simp [zeroIndicator_zero]⟩, ?_, ?_, ?_⟩
  · by_cases hz : z = 0
    · simp [hz, zeroIndicator_zero]
    · simp [zeroIndicator_of_ne hz]
  · intro q₁ hq₁ q₂ hq₂ a b ha hb _
    simp only [Set.mem_ofPred_eq] at hq₁ hq₂ ⊢
    have h1 : q₁.1 = 0 := by
      by_contra hne
      rw [zeroIndicator_of_ne hne, top_le_iff] at hq₁
      exact EReal.coe_ne_top _ hq₁
    have h2 : q₂.1 = 0 := by
      by_contra hne
      rw [zeroIndicator_of_ne hne, top_le_iff] at hq₂
      exact EReal.coe_ne_top _ hq₂
    rw [h1, zeroIndicator_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hq₁
    rw [h2, zeroIndicator_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hq₂
    have hfst : (a • q₁ + b • q₂).1 = 0 := by
      simp only [Prod.fst_add, Prod.smul_fst, h1, h2, smul_zero, add_zero]
    rw [hfst, zeroIndicator_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    positivity
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    rcases eq_or_ne a ⊤ with rfl | ha_top
    · convert isClosed_univ using 1
      ext z; simp
    · refine (Set.finite_singleton (0 : H)).subset (fun z hz ↦ ?_) |>.isClosed
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_singleton_iff] at hz ⊢
      by_contra hne
      rw [zeroIndicator_of_ne hne, top_le_iff] at hz
      exact ha_top hz
  · refine isMinOn_univ_iff.2 fun z ↦ ?_
    by_cases hz : z = 0
    · simp [hz]
    · rw [zeroIndicator_zero, zeroIndicator_of_ne hz]; exact le_top

private lemma moreauYosida_zeroIndicator_zero {H : Type*} [NormedAddCommGroup H] {x : H}
    (hx : x ≠ 0) : TauCeti.moreauYosida zeroIndicator 0 x = ⊤ := by
  rw [eq_top_iff]
  refine TauCeti.le_moreauYosida_iff.2 fun y _ ↦ ?_
  by_cases hy : y = 0
  · have hxy : edist x 0 ≠ 0 := by simpa using hx
    rw [hy, zeroIndicator_zero, zero_add, ENNReal.coe_zero, mul_zero,
      ENNReal.div_zero (pow_ne_zero 2 hxy), EReal.coe_ennreal_top]
  · rw [zeroIndicator_of_ne hy, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]

private lemma moreauYosida_zeroIndicator_of_pos {H : Type*} [NormedAddCommGroup H] {τ : ℝ≥0}
    (hτ : 0 < τ) (x : H) :
    TauCeti.moreauYosida zeroIndicator τ x = ((‖x‖ ^ 2 / (2 * τ) : ℝ) : EReal) := by
  refine le_antisymm ?_ (TauCeti.le_moreauYosida_iff.2 fun y _ ↦ ?_)
  · have h0 := TauCeti.moreauYosida_le zeroIndicator τ (x := x) (y := 0) (edist_ne_top x 0)
    rwa [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_zero_right,
      zeroIndicator_zero, zero_add] at h0
  · by_cases hy : y = 0
    · rw [hy, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_zero_right,
        zeroIndicator_zero, zero_add]
    · rw [zeroIndicator_of_ne hy, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
      exact le_top

private lemma gradient_toReal_moreauYosida_zeroIndicator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    gradient (fun z ↦ (TauCeti.moreauYosida zeroIndicator τ z).toReal) x =
      (τ : ℝ)⁻¹ • x := by
  have heq : (fun z ↦ (TauCeti.moreauYosida zeroIndicator τ z).toReal) =
      fun z : H ↦ (τ : ℝ)⁻¹ / 2 * ‖z‖ ^ 2 + 0 := by
    ext z
    rw [moreauYosida_zeroIndicator_of_pos hτ z, EReal.toReal_coe]
    have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
    field_simp [hτ_pos.ne']
    ring
  rw [heq, TauCeti.gradient_mul_norm_sq_add]

/-- **Positivity sharpness witness**: on any nontrivial complete real inner product space $H$,
strict positivity of the step-size parameter is genuinely indispensable:
1. For the quadratic potential $\varphi(z) = \frac{1}{2}\|z\|^2$ and $x \neq 0$, the map
   $s \mapsto \mathrm{re}(e_{s_+}\varphi(x))$ fails to be differentiable at $r = 0$ (and hence the
   joint map $(s, y) \mapsto \mathrm{re}(e_{s_+}\varphi(y))$ fails to be Fréchet differentiable at
   $(0, x)$), and the parameter derivative formula
   $\frac{\mathrm{d}}{\mathrm{d}s}\mathrm{re}(e_{s_+}\varphi(x)) =
   -\frac{1}{2}\|\nabla(e_{r_+}\varphi)(x)\|^2$ fails at every $r \le 0$.
2. For the proper, convex, lower semicontinuous indicator potential $\psi = \iota_{\{0\}}$
   (globally minimized at $0$) and $x \neq 0$, we have $e_0\psi(x) = +\infty$,
   $\|\nabla(e_r\psi)(x)\| \to +\infty$ as $r \to 0^+$, no finite constant can replace the
   singular factors $r^{-1}$, $2/\tau_2$, or $\tau_0^{-1}$ uniformly as the step size approaches
   $0^+$, and $(r, y) \mapsto \nabla(e_{r_+}\psi)(y)$ cannot be continuous on $[0, +\infty) \times
   H$. -/
theorem exists_nontrivial_not_moreauParameter_of_nonpos (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    let φ : H → EReal := fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)
    (IsProperPotential φ ∧ Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2} ∧ LowerSemicontinuous φ ∧
      IsMinOn φ Set.univ 0 ∧
      ∃ x : H, x ≠ 0 ∧
        ¬ DifferentiableAt ℝ (fun s : ℝ ↦ (TauCeti.moreauYosida φ s.toNNReal x).toReal) 0 ∧
        ¬ DifferentiableAt ℝ
          (fun p : ℝ × H ↦ (TauCeti.moreauYosida φ p.1.toNNReal p.2).toReal) (0, x) ∧
        (∀ r ≤ (0 : ℝ), ¬ HasDerivAt (fun s : ℝ ↦ (TauCeti.moreauYosida φ s.toNNReal x).toReal)
          (-(1 / 2 : ℝ) * ‖gradient (fun z ↦ (TauCeti.moreauYosida φ r.toNNReal z).toReal) x‖ ^ 2)
          r)) ∧
    (∃ ψ : H → EReal, IsProperPotential ψ ∧ Convex ℝ {q : H × ℝ | ψ q.1 ≤ q.2} ∧
      LowerSemicontinuous ψ ∧ IsMinOn ψ Set.univ 0 ∧
      ∃ x : H, x ≠ 0 ∧
        TauCeti.moreauYosida ψ 0 x = ⊤ ∧
        Tendsto
          (fun r : ℝ ↦ ‖gradient (fun z ↦ (TauCeti.moreauYosida ψ r.toNNReal z).toReal) x‖)
          (𝓝[>] 0) atTop ∧
        (∀ C : ℝ, ∃ r : ℝ, 0 < r ∧
          C * ‖x - 0‖ < ‖gradient (fun z ↦ (TauCeti.moreauYosida ψ r.toNNReal z).toReal) x‖) ∧
        (∀ {τ₁ : ℝ≥0}, 0 < τ₁ → ∀ C : ℝ, ∃ τ₂ : ℝ≥0, 0 < τ₂ ∧
          C * |(τ₁ : ℝ) - τ₂| *
              ‖gradient (fun z ↦ (TauCeti.moreauYosida ψ τ₁ z).toReal) x‖ <
            ‖gradient (fun z ↦ (TauCeti.moreauYosida ψ τ₁ z).toReal) x -
              gradient (fun z ↦ (TauCeti.moreauYosida ψ τ₂ z).toReal) x‖) ∧
        (∀ A B : ℝ, ∃ τ : ℝ≥0, 0 < τ ∧
          A + B * ‖x‖ < ‖gradient (fun z ↦ (TauCeti.moreauYosida ψ τ z).toReal) x‖) ∧
        ¬ ContinuousOn
          (fun p : ℝ × H ↦ gradient (fun z ↦ (TauCeti.moreauYosida ψ p.1.toNNReal z).toReal) p.2)
          (Ici 0 ×ˢ Set.univ)) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  refine ⟨?_, ?_⟩
  · refine ⟨isProperPotential_half_norm_sq, convex_epigraph_half_norm_sq, lsc_half_norm_sq,
      isMinOn_univ_iff.2 fun z ↦ EReal.coe_le_coe_iff.2 (by
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
        positivity), x, hx, ?_⟩
    have hg0 : gradient (fun z ↦ (TauCeti.moreauYosida
        (fun y : H ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) 0 z).toReal) x = x := by
      simpa using gradient_toReal_moreauYosida_half_norm_sq 0 x
    have hval0 : (TauCeti.moreauYosida (fun y : H ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal))
        (0 : ℝ).toNNReal x).toReal = ‖x‖ ^ 2 / 2 := by
      rw [Real.toNNReal_zero, TauCeti.moreauYosida_half_norm_sq]; simp
    have hnot_diff0 : ¬ DifferentiableAt ℝ (fun s : ℝ ↦ (TauCeti.moreauYosida
        (fun y : H ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) s.toNNReal x).toReal) 0 := by
      intro hdiff
      have hm := hdiff.hasDerivAt
      have hleft_ev : (fun s : ℝ ↦ (TauCeti.moreauYosida
          (fun y : H ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) s.toNNReal x).toReal) =ᶠ[𝓝[Iic 0] 0]
          fun _ ↦ ‖x‖ ^ 2 / 2 := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ 0)
        rw [Real.toNNReal_of_nonpos hs, TauCeti.moreauYosida_half_norm_sq]; simp
      have hright_ev : (fun s : ℝ ↦ (TauCeti.moreauYosida
          (fun y : H ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) s.toNNReal x).toReal) =ᶠ[𝓝[Ici 0] 0]
          fun s : ℝ ↦ ‖x‖ ^ 2 / (2 * (1 + s)) := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
        rw [TauCeti.moreauYosida_half_norm_sq, Real.coe_toNNReal _ hs, EReal.toReal_coe]
      have hd0 : deriv (fun s : ℝ ↦ (TauCeti.moreauYosida
          (fun y : H ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) s.toNNReal x).toReal) 0 = 0 := by
        have h1 := (hasDerivWithinAt_const 0 (Iic 0) (‖x‖ ^ 2 / 2)).congr_of_eventuallyEq
          hleft_ev hval0
        exact (hm.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
          (h1.derivWithin (uniqueDiffWithinAt_Iic 0))
      have hd1 : deriv (fun s : ℝ ↦ (TauCeti.moreauYosida
          (fun y : H ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) s.toNNReal x).toReal) 0 =
          -(1 / 2 : ℝ) * ‖x‖ ^ 2 := by
        have hden : HasDerivAt (fun s : ℝ ↦ 2 * (1 + s)) 2 0 := by
          simpa using (((hasDerivAt_const 0 (1 : ℝ)).add (hasDerivAt_id 0)).const_mul (2 : ℝ))
        have hquot : HasDerivAt (fun s : ℝ ↦ ‖x‖ ^ 2 / (2 * (1 + s)))
            (-(1 / 2 : ℝ) * ‖x‖ ^ 2) 0 := by
          refine ((hasDerivAt_const 0 (‖x‖ ^ 2)).fun_div hden (by norm_num)).congr_deriv ?_
          ring
        have h2 := hquot.hasDerivWithinAt.congr_of_eventuallyEq hright_ev (by rw [hval0]; ring)
        exact (hm.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
          (h2.derivWithin (uniqueDiffWithinAt_Ici 0))
      have hsq_pos : 0 < (1 / 2 : ℝ) * ‖x‖ ^ 2 := by positivity
      linarith
    refine ⟨hnot_diff0, fun hdiff ↦ hnot_diff0 ?_, fun r hr hderiv ↦ ?_⟩
    · have hpair : DifferentiableAt ℝ (fun s : ℝ ↦ (s, x)) 0 :=
        differentiableAt_fun_id.prodMk (differentiableAt_const x)
      exact hdiff.comp (0 : ℝ) hpair
    · have hr_nn : r.toNNReal = 0 := Real.toNNReal_of_nonpos hr
      have hconst : (fun s : ℝ ↦ (TauCeti.moreauYosida
          (fun y : H ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) s.toNNReal x).toReal) =ᶠ[𝓝[Iic 0] r]
          fun _ ↦ ‖x‖ ^ 2 / 2 := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ 0)
        rw [Real.toNNReal_of_nonpos hs, TauCeti.moreauYosida_half_norm_sq]; simp
      have hval : (TauCeti.moreauYosida (fun y : H ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal))
          r.toNNReal x).toReal = ‖x‖ ^ 2 / 2 := by
        rw [hr_nn, TauCeti.moreauYosida_half_norm_sq]; simp
      have h0 := (hasDerivWithinAt_const r (Iic 0) (‖x‖ ^ 2 / 2)).congr_of_eventuallyEq hconst hval
      have hud : UniqueDiffWithinAt ℝ (Iic 0) r :=
        (uniqueDiffWithinAt_Iic r).mono (Iic_subset_Iic.2 hr)
      have huniq := (hderiv.hasDerivWithinAt.derivWithin hud).symm.trans (h0.derivWithin hud)
      rw [hr_nn, hg0] at huniq
      have hsq_pos : 0 < (1 / 2 : ℝ) * ‖x‖ ^ 2 := by positivity
      linarith
  · obtain ⟨hprop, hconv, hlsc, hmin⟩ := zeroIndicator_proper_convex_lsc_min (H := H)
    have htendsto : Tendsto
        (fun r : ℝ ↦ ‖gradient (fun z ↦ (TauCeti.moreauYosida zeroIndicator r.toNNReal z).toReal)
          x‖) (𝓝[>] 0) atTop := by
      have hev : (fun r : ℝ ↦ r⁻¹ * ‖x‖) =ᶠ[𝓝[>] 0]
          fun r : ℝ ↦ ‖gradient (fun z ↦ (TauCeti.moreauYosida zeroIndicator r.toNNReal z).toReal)
            x‖ := by
        filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        rw [gradient_toReal_moreauYosida_zeroIndicator (Real.toNNReal_pos.2 hr) x,
          Real.coe_toNNReal _ hr.le, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
      exact (tendsto_inv_nhdsGT_zero.atTop_mul_const hx_pos).congr' hev
    refine ⟨zeroIndicator, hprop, hconv, hlsc, hmin, x, hx,
      moreauYosida_zeroIndicator_zero hx, htendsto, ?_, ?_, ?_, ?_⟩
    · intro C
      set r : ℝ := (max C 0 + 1)⁻¹
      have hr : 0 < r := by positivity
      refine ⟨r, hr, ?_⟩
      rw [gradient_toReal_moreauYosida_zeroIndicator (Real.toNNReal_pos.2 hr) x,
        Real.coe_toNNReal _ hr.le, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
        sub_zero]
      have hr_inv : r⁻¹ = max C 0 + 1 := inv_inv _
      rw [hr_inv]
      have hC : C < max C 0 + 1 := lt_of_le_of_lt (le_max_left C 0) (lt_add_one _)
      exact mul_lt_mul_of_pos_right hC hx_pos
    · intro τ₁ hτ₁ C
      have hτ₁_pos : (0 : ℝ) < τ₁ := NNReal.coe_pos.2 hτ₁
      set M : ℝ := max C 0 + 1 + (τ₁ : ℝ)⁻¹
      have hM_pos : 0 < M := by positivity
      set τ₂ : ℝ≥0 := ⟨M⁻¹, by positivity⟩
      have hτ₂ : 0 < τ₂ := NNReal.coe_pos.1 (inv_pos.2 hM_pos)
      have hτ₂_inv : (τ₂ : ℝ)⁻¹ = M := inv_inv M
      have hlt_inv : (τ₁ : ℝ)⁻¹ < (τ₂ : ℝ)⁻¹ := by
        rw [hτ₂_inv]; dsimp only [M]; linarith [le_max_right C 0]
      have hτ₂_lt : (τ₂ : ℝ) < τ₁ := by
        have h := inv_strictAnti₀ (inv_pos.2 hτ₁_pos) hlt_inv
        rwa [inv_inv, inv_inv] at h
      refine ⟨τ₂, hτ₂, ?_⟩
      rw [gradient_toReal_moreauYosida_zeroIndicator hτ₁ x,
        gradient_toReal_moreauYosida_zeroIndicator hτ₂ x,
        show (τ₁ : ℝ)⁻¹ • x - (τ₂ : ℝ)⁻¹ • x = ((τ₁ : ℝ)⁻¹ - (τ₂ : ℝ)⁻¹) • x by module,
        norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hτ₁_pos.le),
        Real.norm_eq_abs, abs_of_neg (sub_neg.2 hlt_inv), neg_sub,
        abs_of_pos (sub_pos.2 hτ₂_lt)]
      have hsub_inv : (τ₂ : ℝ)⁻¹ - (τ₁ : ℝ)⁻¹ = max C 0 + 1 := by
        rw [hτ₂_inv]; dsimp only [M]; ring
      rw [hsub_inv]
      have h1 : C * ((τ₁ : ℝ) - τ₂) * ((τ₁ : ℝ)⁻¹ * ‖x‖) ≤ max C 0 * ‖x‖ := by
        have hτ₂_nonneg : (0 : ℝ) ≤ τ₂ := NNReal.coe_nonneg τ₂
        have hmul : C * ((τ₁ : ℝ) - τ₂) ≤ max C 0 * (τ₁ : ℝ) := by
          calc C * ((τ₁ : ℝ) - τ₂)
              ≤ max C 0 * ((τ₁ : ℝ) - τ₂) :=
                mul_le_mul_of_nonneg_right (le_max_left C 0) (sub_nonneg.2 hτ₂_lt.le)
            _ ≤ max C 0 * (τ₁ : ℝ) :=
                mul_le_mul_of_nonneg_left (by linarith) (le_max_right C 0)
        calc C * ((τ₁ : ℝ) - τ₂) * ((τ₁ : ℝ)⁻¹ * ‖x‖)
            ≤ max C 0 * (τ₁ : ℝ) * ((τ₁ : ℝ)⁻¹ * ‖x‖) :=
              mul_le_mul_of_nonneg_right hmul (by positivity)
          _ = max C 0 * ‖x‖ := by field_simp [hτ₁_pos.ne']
      have h2 : max C 0 * ‖x‖ < (max C 0 + 1) * ‖x‖ := by nlinarith
      linarith
    · intro A B
      set M : ℝ := (max A 0 + 1) / ‖x‖ + max B 0
      have hM_pos : 0 < M := by positivity
      set τ : ℝ≥0 := ⟨M⁻¹, by positivity⟩
      have hτ : 0 < τ := NNReal.coe_pos.1 (inv_pos.2 hM_pos)
      refine ⟨τ, hτ, ?_⟩
      rw [gradient_toReal_moreauYosida_zeroIndicator hτ x, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (NNReal.coe_nonneg τ))]
      have hτ_inv : (τ : ℝ)⁻¹ = M := inv_inv M
      rw [hτ_inv]
      have hM_mul : M * ‖x‖ = max A 0 + 1 + max B 0 * ‖x‖ := by
        dsimp only [M]; field_simp [hx_pos.ne']
      rw [hM_mul]
      have hA : A < max A 0 + 1 := lt_of_le_of_lt (le_max_left A 0) (lt_add_one _)
      have hB : B * ‖x‖ ≤ max B 0 * ‖x‖ :=
        mul_le_mul_of_nonneg_right (le_max_left B 0) hx_pos.le
      linarith
    · intro hcont
      have hcat := hcont (0, x) ⟨le_rfl, Set.mem_univ x⟩
      have hmaps : MapsTo (fun r : ℝ ↦ (r, x)) (Ioi 0) (Ici 0 ×ˢ Set.univ) :=
        fun r hr ↦ ⟨le_of_lt hr, Set.mem_univ x⟩
      have hcomp : Tendsto
          (fun r : ℝ ↦ ‖gradient (fun z ↦ (TauCeti.moreauYosida zeroIndicator r.toNNReal z).toReal)
            x‖)
          (𝓝[>] 0)
          (𝓝 ‖gradient (fun z ↦ (TauCeti.moreauYosida zeroIndicator (0 : ℝ).toNNReal z).toReal)
            x‖) := by
        have hpath : Tendsto (fun r : ℝ ↦ (r, x)) (𝓝[>] 0) (𝓝[Ici 0 ×ˢ Set.univ] (0, x)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds)
            (eventually_of_mem self_mem_nhdsWithin hmaps)
        exact (hcat.tendsto.comp hpath).norm
      exact not_tendsto_atTop_of_tendsto_nhds hcomp htendsto

end Witnesses

end VariationalAnalysis
