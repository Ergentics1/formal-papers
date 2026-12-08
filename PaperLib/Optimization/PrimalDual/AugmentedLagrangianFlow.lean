module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Primal–Dual Gradient Flows for Proximal and Generalized Augmented Lagrangians

Global Lipschitz continuity, existence and uniqueness of primal–dual equilibria, explicit
quadratic Lyapunov functions with Lipschitz gradients, and positive orthant invariance for
primal–dual gradient flows associated with proximal augmented Lagrangians and generalized
augmented Lagrangians on real Hilbert spaces:

1. **Proximal augmented Lagrangian primal–dual gradient flow**
   (`Optimization.proxAugLag`, `Optimization.proxAugLagField`,
   `Optimization.lipschitzWith_proxAugLagField`,
   `Optimization.existsUnique_proxAugLag_equilibrium`,
   `Optimization.proxAugLagField_quadraticLyapunov`): for $\mu_f$-strongly convex $f$ with
   $L_f$-Lipschitz gradient, proper lower semicontinuous convex $g$, penalty $\mu > 0$, and
   bounded linear $T : H_1 \to H_2$ with $\|T^* y\| \ge \sigma_{\min}\|y\|$,
   $F_{\mathrm{PAL}}$ has a unique equilibrium $z^\star$ and admits a $C^1$ quadratic Lyapunov
   function $V(z) = \frac{1}{2}\|z - z^\star\|^2 +
   \epsilon\langle T(x - x^\star), y - y^\star\rangle$
   with Lipschitz gradient certifying global exponential decay.
2. **Generalized augmented Lagrangian primal–dual gradient flow**
   (`Optimization.genLagPenalty`, `Optimization.genAugLag`, `Optimization.genAugLagField`,
   `Optimization.lipschitzWith_genAugLagField`,
   `Optimization.existsUnique_genAugLag_equilibrium`,
   `Optimization.genAugLagField_quadraticLyapunov`,
   `Optimization.genAugLag_dual_nonneg_of_scaled_flow`): analogous equilibrium, quadratic
   Lyapunov, and nonnegative-rescaling dual orthant invariance results for mixed inequality and
   equality linear constraints (`genAugLag` gives the inequality-constrained potential, while
   `genAugLagField` supports mixed inequality and equality masks).
3. **Quadratic example** (`Optimization.proxAugLag_quadratic_witness`).

## Main declarations

* `Optimization.proxAugLag`, `Optimization.proxAugLagField`,
  `Optimization.lipschitzWith_proxAugLagField`, `Optimization.existsUnique_proxAugLag_equilibrium`,
  `Optimization.proxAugLagField_quadraticLyapunov`.
* `Optimization.genLagPenalty`, `Optimization.genAugLag`, `Optimization.genAugLagField`,
  `Optimization.lipschitzWith_genAugLagField`, `Optimization.existsUnique_genAugLag_equilibrium`,
  `Optimization.genAugLagField_quadraticLyapunov`,
  `Optimization.genAugLag_dual_nonneg_of_scaled_flow`.
* `Optimization.proxAugLag_quadratic_witness`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open PaperLib.Optimization.FirstOrder
open scoped NNReal RealInnerProductSpace

namespace Optimization

/-! ### 1. Shared Tilted-Inner-Product Contraction and Quadratic Lyapunov Lemma -/

section TiltedLyapunov

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

private noncomputable def tiltOp (T : H₁ →L[ℝ] H₂) (ε : ℝ)
    (z : WithLp 2 (H₁ × H₂)) : WithLp 2 (H₁ × H₂) :=
  WithLp.toLp 2 (z.fst + ε • T.adjoint z.snd, z.snd + ε • T z.fst)

private noncomputable def tiltQuad (T : H₁ →L[ℝ] H₂) (ε : ℝ) (z : WithLp 2 (H₁ × H₂)) : ℝ :=
  (1 / 2) * ‖z‖ ^ 2 + ε * inner ℝ (T z.fst) z.snd

private lemma tiltQuad_eq_half_inner_tiltOp (T : H₁ →L[ℝ] H₂) (ε : ℝ)
    (z : WithLp 2 (H₁ × H₂)) :
    tiltQuad T ε z = (1 / 2) * inner ℝ (tiltOp T ε z) z := by
  dsimp [tiltQuad, tiltOp]
  rw [WithLp.prod_norm_sq_eq_of_L2, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    real_inner_comm z.snd (T z.fst), starRingEnd_apply, star_trivial]
  ring

private lemma inner_tiltOp_symm (T : H₁ →L[ℝ] H₂) (ε : ℝ) (u v : WithLp 2 (H₁ × H₂)) :
    inner ℝ (tiltOp T ε u) v = inner ℝ u (tiltOp T ε v) := by
  dsimp [tiltOp]
  simp only [inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right, starRingEnd_apply, star_trivial]
  ring

private lemma tiltOp_sub (T : H₁ →L[ℝ] H₂) (ε : ℝ) (u v : WithLp 2 (H₁ × H₂)) :
    tiltOp T ε u - tiltOp T ε v = tiltOp T ε (u - v) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp [tiltOp, smul_sub] <;> abel

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private lemma tiltQuad_bounds {T : H₁ →L[ℝ] H₂} {ε : ℝ} (hε₀ : 0 ≤ ε) (hεT : ε * ‖T‖ ≤ 1 / 2)
    (z : WithLp 2 (H₁ × H₂)) :
    (1 / 4) * ‖z‖ ^ 2 ≤ tiltQuad T ε z ∧ tiltQuad T ε z ≤ (3 / 4) * ‖z‖ ^ 2 := by
  have hnorm_sq : ‖z‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
  have hcs : |inner ℝ (T z.fst) z.snd| ≤ ‖T‖ * (‖z.fst‖ * ‖z.snd‖) := by
    calc |inner ℝ (T z.fst) z.snd|
        ≤ ‖T z.fst‖ * ‖z.snd‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖T‖ * ‖z.fst‖) * ‖z.snd‖ :=
          mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)
      _ = ‖T‖ * (‖z.fst‖ * ‖z.snd‖) := by ring
  have hamgm : 2 * (‖z.fst‖ * ‖z.snd‖) ≤ ‖z‖ ^ 2 := by
    rw [hnorm_sq]; nlinarith [sq_nonneg (‖z.fst‖ - ‖z.snd‖)]
  have hcross : |ε * inner ℝ (T z.fst) z.snd| ≤ (1 / 4) * ‖z‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg hε₀]
    calc ε * |inner ℝ (T z.fst) z.snd|
        ≤ ε * (‖T‖ * (‖z.fst‖ * ‖z.snd‖)) := mul_le_mul_of_nonneg_left hcs hε₀
      _ = (ε * ‖T‖) * (‖z.fst‖ * ‖z.snd‖) := by ring
      _ ≤ (1 / 2) * (‖z.fst‖ * ‖z.snd‖) :=
          mul_le_mul_of_nonneg_right hεT (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ (1 / 4) * ‖z‖ ^ 2 := by linarith
  have habs := abs_le.mp hcross
  dsimp [tiltQuad]
  constructor <;> linarith

private lemma hasLipschitzGrad_tiltQuad_shift {T : H₁ →L[ℝ] H₂} {ε : ℝ}
    (hε₀ : 0 ≤ ε) (zStar : WithLp 2 (H₁ × H₂)) :
    TauCeti.HasLipschitzGrad (1 + ε * ‖T‖)
      (fun z ↦ tiltQuad T ε (z - zStar)) (fun z ↦ tiltOp T ε (z - zStar)) := by
  refine (TauCeti.hasLipschitzGrad_iff).mpr ⟨by positivity, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
  · refine (hasFDerivAt_iff_isLittleO_nhds_zero).mpr ?_
    have heq : (fun h : WithLp 2 (H₁ × H₂) ↦
        tiltQuad T ε (z + h - zStar) - tiltQuad T ε (z - zStar) -
          innerSL ℝ (tiltOp T ε (z - zStar)) h) =
        fun h ↦ tiltQuad T ε h := by
      ext h
      have hsub : z + h - zStar = (z - zStar) + h := by abel
      rw [hsub, tiltQuad_eq_half_inner_tiltOp, tiltQuad_eq_half_inner_tiltOp,
        tiltQuad_eq_half_inner_tiltOp]
      have hlin : tiltOp T ε ((z - zStar) + h) = tiltOp T ε (z - zStar) + tiltOp T ε h := by
        refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp [tiltOp, smul_add] <;> abel
      simp only [innerSL_apply_apply]
      rw [hlin, inner_add_left, inner_add_right, inner_add_right]
      have hsymm := inner_tiltOp_symm T ε (z - zStar) h
      have hcomm := real_inner_comm (tiltOp T ε h) (z - zStar)
      linarith
    rw [heq]
    have hbigO : (fun h : WithLp 2 (H₁ × H₂) ↦ tiltQuad T ε h) =O[𝓝 0]
        fun h ↦ ‖h‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound (3 / 4 + ε * ‖T‖) (Filter.Eventually.of_forall fun h ↦ ?_)
      have hcs : |inner ℝ (T h.fst) h.snd| ≤ ‖T‖ * (‖h.fst‖ * ‖h.snd‖) :=
        (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)).trans_eq (mul_assoc _ _ _))
      have hnorm_sq : ‖h‖ ^ 2 = ‖h.fst‖ ^ 2 + ‖h.snd‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
      have hfst : ‖h.fst‖ ≤ ‖h‖ := by
        nlinarith [norm_nonneg h, norm_nonneg h.fst, sq_nonneg ‖h.snd‖]
      have hsnd : ‖h.snd‖ ≤ ‖h‖ := by
        nlinarith [norm_nonneg h, norm_nonneg h.snd, sq_nonneg ‖h.fst‖]
      dsimp [tiltQuad]
      rw [abs_of_nonneg (sq_nonneg ‖h‖)]
      calc |(1 / 2) * ‖h‖ ^ 2 + ε * inner ℝ (T h.fst) h.snd|
          ≤ |(1 / 2) * ‖h‖ ^ 2| + |ε * inner ℝ (T h.fst) h.snd| := abs_add_le _ _
        _ = (1 / 2) * ‖h‖ ^ 2 + ε * |inner ℝ (T h.fst) h.snd| := by
            rw [abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg hε₀]
        _ ≤ (1 / 2) * ‖h‖ ^ 2 + ε * (‖T‖ * (‖h.fst‖ * ‖h.snd‖)) := by gcongr
        _ ≤ (1 / 2) * ‖h‖ ^ 2 + ε * (‖T‖ * (‖h‖ * ‖h‖)) := by gcongr
        _ ≤ (3 / 4 + ε * ‖T‖) * ‖h‖ ^ 2 := by nlinarith [sq_nonneg ‖h‖]
    have hlo : (fun h : WithLp 2 (H₁ × H₂) ↦ ‖h‖ ^ 2) =o[𝓝 0] fun h ↦ h :=
      Asymptotics.isLittleO_norm_right.mp
        ((Asymptotics.isLittleO_pow_id one_lt_two).comp_tendsto tendsto_norm_zero)
    exact hbigO.trans_isLittleO hlo
  · have hdiff : tiltOp T ε (z₁ - zStar) - tiltOp T ε (z₂ - zStar) = tiltOp T ε (z₁ - z₂) := by
      rw [tiltOp_sub]; congr 1; abel
    rw [hdiff]
    let d := z₁ - z₂
    have hnorm_sq : ‖tiltOp T ε d‖ ^ 2 =
        ‖d.fst + ε • T.adjoint d.snd‖ ^ 2 + ‖d.snd + ε • T d.fst‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [tiltOp]
    have hd_sq : ‖d‖ ^ 2 = ‖d.fst‖ ^ 2 + ‖d.snd‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
    have h1 : ‖d.fst + ε • T.adjoint d.snd‖ ≤ ‖d.fst‖ + ε * ‖T‖ * ‖d.snd‖ := by
      calc ‖d.fst + ε • T.adjoint d.snd‖
          ≤ ‖d.fst‖ + ‖ε • T.adjoint d.snd‖ := norm_add_le _ _
        _ = ‖d.fst‖ + ε * ‖T.adjoint d.snd‖ := by rw [norm_smul, Real.norm_of_nonneg hε₀]
        _ ≤ ‖d.fst‖ + ε * (‖T.adjoint‖ * ‖d.snd‖) := by gcongr; exact (T.adjoint).le_opNorm _
        _ = ‖d.fst‖ + ε * ‖T‖ * ‖d.snd‖ := by rw [LinearIsometryEquiv.norm_map]; ring
    have h2 : ‖d.snd + ε • T d.fst‖ ≤ ‖d.snd‖ + ε * ‖T‖ * ‖d.fst‖ := by
      calc ‖d.snd + ε • T d.fst‖
          ≤ ‖d.snd‖ + ‖ε • T d.fst‖ := norm_add_le _ _
        _ = ‖d.snd‖ + ε * ‖T d.fst‖ := by rw [norm_smul, Real.norm_of_nonneg hε₀]
        _ ≤ ‖d.snd‖ + ε * (‖T‖ * ‖d.fst‖) := by gcongr; exact T.le_opNorm _
        _ = ‖d.snd‖ + ε * ‖T‖ * ‖d.fst‖ := by ring
    have hsq : ‖tiltOp T ε d‖ ^ 2 ≤ ((1 + ε * ‖T‖) * ‖d‖) ^ 2 := by
      rw [hnorm_sq]
      have hp1 : ‖d.fst + ε • T.adjoint d.snd‖ ^ 2 ≤ (‖d.fst‖ + ε * ‖T‖ * ‖d.snd‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hp2 : ‖d.snd + ε • T d.fst‖ ^ 2 ≤ (‖d.snd‖ + ε * ‖T‖ * ‖d.fst‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
      have hamgm : 2 * ‖d.fst‖ * ‖d.snd‖ ≤ ‖d.fst‖ ^ 2 + ‖d.snd‖ ^ 2 := by
        nlinarith [sq_nonneg (‖d.fst‖ - ‖d.snd‖)]
      have hc : 0 ≤ ε * ‖T‖ := by positivity
      calc ‖d.fst + ε • T.adjoint d.snd‖ ^ 2 + ‖d.snd + ε • T d.fst‖ ^ 2
          ≤ (‖d.fst‖ + ε * ‖T‖ * ‖d.snd‖) ^ 2 + (‖d.snd‖ + ε * ‖T‖ * ‖d.fst‖) ^ 2 := by linarith
        _ = (1 + (ε * ‖T‖) ^ 2) * (‖d.fst‖ ^ 2 + ‖d.snd‖ ^ 2) +
              2 * (ε * ‖T‖) * (2 * ‖d.fst‖ * ‖d.snd‖) := by ring
        _ ≤ (1 + (ε * ‖T‖) ^ 2) * (‖d.fst‖ ^ 2 + ‖d.snd‖ ^ 2) +
              2 * (ε * ‖T‖) * (‖d.fst‖ ^ 2 + ‖d.snd‖ ^ 2) := by gcongr
        _ = ((1 + ε * ‖T‖) * ‖d‖) ^ 2 := by rw [← hd_sq]; ring
    have h1' : 0 ≤ 1 + ε * ‖T‖ := by positivity
    nlinarith [norm_nonneg (tiltOp T ε d), norm_nonneg d, mul_nonneg h1' (norm_nonneg d)]

private lemma tiltedDissipative_existsUnique_and_lyapunov {T : H₁ →L[ℝ] H₂}
    {F : WithLp 2 (H₁ × H₂) → WithLp 2 (H₁ × H₂)} {K : ℝ≥0} {ε k₃ : ℝ}
    (hK : LipschitzWith K F) (hε₀ : 0 < ε) (hεT : ε * ‖T‖ ≤ 1 / 2) (hk₃ : 0 < k₃)
    (hdiss : ∀ z₁ z₂ : WithLp 2 (H₁ × H₂),
      inner ℝ (tiltOp T ε z₁ - tiltOp T ε z₂) (F z₁ - F z₂) ≤ -k₃ * ‖z₁ - z₂‖ ^ 2) :
    (∃! zStar : WithLp 2 (H₁ × H₂), F zStar = 0) ∧
    (∀ zStar : WithLp 2 (H₁ × H₂), F zStar = 0 →
      ∃ (V : WithLp 2 (H₁ × H₂) → ℝ) (gradV : WithLp 2 (H₁ × H₂) → WithLp 2 (H₁ × H₂))
        (L_V k₁ k₂ : ℝ),
        TauCeti.HasLipschitzGrad L_V V gradV ∧ 0 < k₁ ∧ 0 < k₂ ∧ V zStar = 0 ∧
        (∀ z : WithLp 2 (H₁ × H₂), k₁ * ‖z - zStar‖ ^ 2 ≤ V z ∧ V z ≤ k₂ * ‖z - zStar‖ ^ 2) ∧
        (∀ z : WithLp 2 (H₁ × H₂), inner ℝ (gradV z) (F z) ≤ -k₃ * ‖z - zStar‖ ^ 2)) := by
  let D : ℝ := 3 * (K : ℝ) ^ 2 + 3 * k₃ ^ 2 + 1
  have hD : 0 < D := by positivity
  let α : ℝ := 2 * k₃ / D
  have hα : 0 < α := div_pos (by positivity) hD
  let q : ℝ := 1 - (4 / 3) * α * k₃ + α ^ 2 * (K : ℝ) ^ 2
  have hαK : α * (K : ℝ) ^ 2 ≤ (2 / 3) * k₃ := by
    dsimp [α, D]
    rw [div_mul_eq_mul_div, div_le_iff₀ hD]
    nlinarith [sq_nonneg (K : ℝ), sq_nonneg k₃]
  have hαk₃ : (4 / 3) * α * k₃ ≤ 8 / 9 := by
    dsimp [α, D]
    have heq : (4 / 3) * (2 * k₃ / D) * k₃ = (8 * k₃ ^ 2) / (3 * D) := by
      field_simp [hD.ne']; ring
    rw [heq, div_le_iff₀ (by positivity)]
    dsimp [D]
    nlinarith [sq_nonneg (K : ℝ), sq_nonneg k₃]
  have hq_pos : 0 < q := by
    dsimp [q]
    nlinarith [sq_nonneg α, sq_nonneg (K : ℝ)]
  have hq_lt : q < 1 := by
    dsimp [q]
    nlinarith [mul_pos hα hk₃]
  let r : ℝ := Real.sqrt q
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg q
  have hr_lt : r < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hq_lt)
  let G : WithLp 2 (H₁ × H₂) → WithLp 2 (H₁ × H₂) := fun z ↦ z + α • F z
  have hG_step : ∀ u v : WithLp 2 (H₁ × H₂),
      tiltQuad T ε (G u - G v) ≤ r ^ 2 * tiltQuad T ε (u - v) := fun u v ↦ by
    have hdiff : G u - G v = (u - v) + α • (F u - F v) := by dsimp [G]; rw [smul_sub]; abel
    rw [hdiff, tiltQuad_eq_half_inner_tiltOp]
    have hlin : tiltOp T ε ((u - v) + α • (F u - F v)) =
        tiltOp T ε (u - v) + α • tiltOp T ε (F u - F v) := by
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
        simp [tiltOp, smul_add, smul_smul, mul_comm] <;> abel
    rw [hlin, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_tiltOp_symm T ε (u - v) (F u - F v)]
    simp only [starRingEnd_apply, star_trivial]
    have hQ1 : (1 / 2) * inner ℝ (tiltOp T ε (u - v)) (u - v) = tiltQuad T ε (u - v) :=
      (tiltQuad_eq_half_inner_tiltOp T ε (u - v)).symm
    have hQ2 : (1 / 2) * inner ℝ (tiltOp T ε (F u - F v)) (F u - F v) = tiltQuad T ε (F u - F v) :=
      (tiltQuad_eq_half_inner_tiltOp T ε (F u - F v)).symm
    have hdiss' : inner ℝ (tiltOp T ε (u - v)) (F u - F v) ≤ -k₃ * ‖u - v‖ ^ 2 := by
      simpa [tiltOp_sub] using hdiss u v
    have hF_lip : ‖F u - F v‖ ≤ (K : ℝ) * ‖u - v‖ := by
      simpa [dist_eq_norm] using hK.dist_le_mul u v
    have hQ2_le : tiltQuad T ε (F u - F v) ≤ (3 / 4) * (K : ℝ) ^ 2 * ‖u - v‖ ^ 2 := by
      calc tiltQuad T ε (F u - F v)
          ≤ (3 / 4) * ‖F u - F v‖ ^ 2 := (tiltQuad_bounds hε₀.le hεT _).2
        _ ≤ (3 / 4) * ((K : ℝ) * ‖u - v‖) ^ 2 := by gcongr
        _ = (3 / 4) * (K : ℝ) ^ 2 * ‖u - v‖ ^ 2 := by ring
    have hQ1_le : tiltQuad T ε (u - v) ≤ (3 / 4) * ‖u - v‖ ^ 2 :=
      (tiltQuad_bounds hε₀.le hεT _).2
    have hcoeff : 0 ≤ α * k₃ - (3 / 4) * α ^ 2 * (K : ℝ) ^ 2 := by
      have : (3 / 4) * α * (K : ℝ) ^ 2 ≤ (1 / 2) * k₃ := by linarith
      nlinarith
    have hnorm_ge : (4 / 3) * tiltQuad T ε (u - v) ≤ ‖u - v‖ ^ 2 := by linarith
    have hexpand :
        (1 / 2) * (inner ℝ (tiltOp T ε (u - v)) (u - v) +
          α * inner ℝ (u - v) (tiltOp T ε (F u - F v)) +
          (α * inner ℝ (tiltOp T ε (F u - F v)) (u - v) +
            α * (α * inner ℝ (tiltOp T ε (F u - F v)) (F u - F v)))) =
        (1 / 2) * inner ℝ (tiltOp T ε (u - v)) (u - v) +
          α * inner ℝ (tiltOp T ε (u - v)) (F u - F v) +
          α ^ 2 * ((1 / 2) * inner ℝ (tiltOp T ε (F u - F v)) (F u - F v)) := by
      have hsym : inner ℝ (tiltOp T ε (F u - F v)) (u - v) =
          inner ℝ (tiltOp T ε (u - v)) (F u - F v) := by
        rw [real_inner_comm, inner_tiltOp_symm]
      rw [← inner_tiltOp_symm T ε (u - v) (F u - F v), hsym]
      ring
    rw [hexpand, hQ1, hQ2, Real.sq_sqrt hq_pos.le]
    have hq_def : q = 1 - (4 / 3) * α * k₃ + α ^ 2 * (K : ℝ) ^ 2 := rfl
    rw [hq_def]
    nlinarith [sq_nonneg α, hQ1_le]
  have hiter : ∀ n : ℕ, tiltQuad T ε ((G^[n + 1]) 0 - (G^[n]) 0) ≤
      (r ^ 2) ^ n * tiltQuad T ε (G 0 - 0) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hsucc : (G^[n + 2]) 0 - (G^[n + 1]) 0 = G ((G^[n + 1]) 0) - G ((G^[n]) 0) := by
        rw [Function.iterate_succ_apply' G (n + 1), Function.iterate_succ_apply' G n]
      rw [hsucc, pow_succ', mul_assoc]
      exact (hG_step _ _).trans (mul_le_mul_of_nonneg_left ih (sq_nonneg r))
  have hdist_iter : ∀ n : ℕ,
      dist ((G^[n]) 0) ((G^[n + 1]) 0) ≤ (2 * Real.sqrt (tiltQuad T ε (G 0 - 0))) * r ^ n :=
    fun n ↦ by
      rw [dist_comm, dist_eq_norm]
      have h1 : (1 / 4) * ‖(G^[n + 1]) 0 - (G^[n]) 0‖ ^ 2 ≤
          (r ^ n * Real.sqrt (tiltQuad T ε (G 0 - 0))) ^ 2 := by
        have hQ := (tiltQuad_bounds hε₀.le hεT ((G^[n + 1]) 0 - (G^[n]) 0)).1.trans (hiter n)
        have hQ0 : 0 ≤ tiltQuad T ε (G 0 - 0) :=
          (mul_nonneg (by norm_num) (sq_nonneg _)).trans (tiltQuad_bounds hε₀.le hεT _).1
        rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hQ0]
        exact hQ
      have h2 : ‖(G^[n + 1]) 0 - (G^[n]) 0‖ ^ 2 ≤
          (2 * Real.sqrt (tiltQuad T ε (G 0 - 0)) * r ^ n) ^ 2 := by linarith
      have hrhs_nn : 0 ≤ 2 * Real.sqrt (tiltQuad T ε (G 0 - 0)) * r ^ n := by positivity
      nlinarith [norm_nonneg ((G^[n + 1]) 0 - (G^[n]) 0)]
  obtain ⟨zStar, hzStar⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric r (2 * Real.sqrt (tiltQuad T ε (G 0 - 0))) hr_lt hdist_iter)
  have hG_cont : Continuous G := continuous_id.add (hK.continuous.const_smul α)
  have hG_fix : G zStar = zStar := by
    have h1 : Tendsto (fun n ↦ (G^[n + 1]) 0) atTop (𝓝 (G zStar)) := by
      simpa only [Function.iterate_succ_apply', Function.comp_def] using
        (hG_cont.tendsto zStar).comp hzStar
    have h2 : Tendsto (fun n ↦ (G^[n + 1]) 0) atTop (𝓝 zStar) :=
      (tendsto_add_atTop_iff_nat 1).mpr hzStar
    exact tendsto_nhds_unique h1 h2
  have hFzStar : F zStar = 0 := by
    have h1 : α • F zStar = 0 := by
      have := congrArg (fun w ↦ w - zStar) hG_fix
      simpa [G] using this
    exact (smul_eq_zero.mp h1).resolve_left hα.ne'
  refine ⟨⟨zStar, hFzStar, fun w hw ↦ ?_⟩, fun z₀ hz₀ ↦ ?_⟩
  · have h1 := hdiss w zStar
    rw [hw, hFzStar, sub_zero, inner_zero_right] at h1
    have hnorm0 : ‖w - zStar‖ ^ 2 ≤ 0 := by nlinarith
    have hnorm_eq : ‖w - zStar‖ = 0 := by nlinarith [sq_nonneg ‖w - zStar‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_eq)
  · refine ⟨fun z ↦ tiltQuad T ε (z - z₀), fun z ↦ tiltOp T ε (z - z₀),
      1 + ε * ‖T‖, 1 / 4, 3 / 4, hasLipschitzGrad_tiltQuad_shift hε₀.le z₀,
      by norm_num, by norm_num, by simp [tiltQuad],
      fun z ↦ tiltQuad_bounds hε₀.le hεT (z - z₀), fun z ↦ ?_⟩
    have h1 := hdiss z z₀
    rw [hz₀, sub_zero] at h1
    simpa [tiltOp_sub] using h1

private lemma young_sq_div {a b c : ℝ} (hc : 0 < c) :
    a * b ≤ (c / 4) * a ^ 2 + (1 / c) * b ^ 2 := by
  have hsq : 0 ≤ (Real.sqrt c * a / 2 - (1 / Real.sqrt c) * b) ^ 2 := sq_nonneg _
  have hrt : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsq_c : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have h1 : a * b ≤ (Real.sqrt c ^ 2 / 4) * a ^ 2 + (1 / Real.sqrt c ^ 2) * b ^ 2 := by
    field_simp [hrt.ne'] at hsq ⊢
    linarith
  rwa [hsq_c] at h1

private lemma exists_tilted_params {μ_f L_f ρ_dual σ_min normT : ℝ}
    (hμf : 0 < μ_f) (_hLf : 0 ≤ L_f) (hρ : 0 < ρ_dual) (hσ : 0 < σ_min) (hT : 0 ≤ normT) :
    ∃ (ε k₃ : ℝ), 0 < ε ∧ ε * normT ≤ 1 / 2 ∧ 0 < k₃ ∧
      ε * normT ^ 2 * L_f ^ 2 / σ_min ^ 2 ≤ μ_f / 4 ∧
      ε * normT ^ 4 / σ_min ^ 2 ≤ ρ_dual / 2 ∧
      ε ^ 2 * ρ_dual ^ 2 * normT ^ 2 / μ_f ≤ ρ_dual / 2 ∧
      k₃ ≤ μ_f / 2 ∧
      k₃ ≤ ε * σ_min ^ 2 / 2 := by
  let b₁ : ℝ := 1 / (2 * (normT + 1))
  let b₂ : ℝ := μ_f * σ_min ^ 2 / (4 * (normT ^ 2 * L_f ^ 2 + 1))
  let b₃ : ℝ := ρ_dual * σ_min ^ 2 / (2 * (normT ^ 4 + 1))
  let b₄ : ℝ := ρ_dual * μ_f / (2 * (ρ_dual ^ 2 * normT ^ 2 + 1))
  let ε : ℝ := min (min (min 1 b₁) (min b₂ b₃)) b₄
  have hε₀ : 0 < ε := by
    dsimp [ε, b₁, b₂, b₃, b₄]
    positivity
  have hε_le_one : ε ≤ 1 :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_b₁ : ε ≤ b₁ :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε_b₂ : ε ≤ b₂ :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_b₃ : ε ≤ b₃ :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε_b₄ : ε ≤ b₄ := min_le_right _ _
  refine ⟨ε, min (μ_f / 2) (ε * σ_min ^ 2 / 2), hε₀, ?_, by positivity, ?_, ?_, ?_,
    min_le_left _ _, min_le_right _ _⟩
  · have hb : b₁ * normT ≤ 1 / 2 := by
      dsimp [b₁]; rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
    exact (mul_le_mul_of_nonneg_right hε_b₁ hT).trans hb
  · rw [div_le_iff₀ (by positivity)]
    dsimp [b₂] at hε_b₂
    have h1 : ε * (4 * (normT ^ 2 * L_f ^ 2 + 1)) ≤ μ_f * σ_min ^ 2 :=
      (le_div_iff₀ (by positivity)).mp hε_b₂
    nlinarith [sq_nonneg normT, sq_nonneg L_f, sq_nonneg σ_min]
  · rw [div_le_iff₀ (by positivity)]
    dsimp [b₃] at hε_b₃
    have h1 : ε * (2 * (normT ^ 4 + 1)) ≤ ρ_dual * σ_min ^ 2 :=
      (le_div_iff₀ (by positivity)).mp hε_b₃
    nlinarith [sq_nonneg (normT ^ 2), sq_nonneg σ_min]
  · rw [div_le_iff₀ hμf]
    dsimp [b₄] at hε_b₄
    have h1 : ε * (2 * (ρ_dual ^ 2 * normT ^ 2 + 1)) ≤ ρ_dual * μ_f :=
      (le_div_iff₀ (by positivity)).mp hε_b₄
    have hε_sq : ε ^ 2 ≤ ε := by nlinarith [hε₀, hε_le_one]
    nlinarith [sq_nonneg ε, sq_nonneg ρ_dual, sq_nonneg normT,
      mul_nonneg (sub_nonneg.mpr hε_sq) (mul_nonneg (sq_nonneg ρ_dual) (sq_nonneg normT))]

private lemma tiltedDissipative_inner_split {T : H₁ →L[ℝ] H₂}
    {gradf : H₁ → H₁} {μ_f L_f ρ_dual σ_min ε : ℝ}
    (hε₀ : 0 < ε) (hρ : 0 < ρ_dual) (hσ : 0 < σ_min)
    (hT_lb : ∀ y : H₂, σ_min * ‖y‖ ≤ ‖T.adjoint y‖)
    (hf_sm : ∀ x₁ x₂ : H₁, μ_f * ‖x₁ - x₂‖ ^ 2 ≤ inner ℝ (gradf x₁ - gradf x₂) (x₁ - x₂))
    (hf_lip : ∀ x₁ x₂ : H₁, ‖gradf x₁ - gradf x₂‖ ≤ L_f * ‖x₁ - x₂‖)
    (x₁ x₂ : H₁) (y₁ y₂ u₁ u₂ : H₂)
    (hco : ρ_dual * ‖u₁ - u₂‖ ^ 2 ≤
      inner ℝ (T.adjoint (u₁ - u₂)) (x₁ - x₂) + ρ_dual * inner ℝ (u₁ - u₂) (y₁ - y₂)) :
    inner ℝ
        (tiltOp T ε (WithLp.toLp 2 (x₁, y₁)) - tiltOp T ε (WithLp.toLp 2 (x₂, y₂)))
        (WithLp.toLp 2 (-(gradf x₁ - gradf x₂) - T.adjoint (u₁ - u₂),
          ρ_dual • ((u₁ - u₂) - (y₁ - y₂)))) ≤
      (-μ_f * ‖x₁ - x₂‖ ^ 2 - ρ_dual * ‖(u₁ - u₂) - (y₁ - y₂)‖ ^ 2) +
        (-ε * σ_min ^ 2 * ‖y₁ - y₂‖ ^ 2 +
          ε * ‖T‖ ^ 2 * (‖y₁ - y₂‖ * ‖(u₁ - u₂) - (y₁ - y₂)‖)) +
        ε * ‖T‖ * L_f * (‖y₁ - y₂‖ * ‖x₁ - x₂‖) +
        ε * ρ_dual * ‖T‖ * (‖x₁ - x₂‖ * ‖(u₁ - u₂) - (y₁ - y₂)‖) := by
  let dx := x₁ - x₂
  let dy := y₁ - y₂
  let du := u₁ - u₂
  let dg := gradf x₁ - gradf x₂
  have hsub1 : (x₁ + ε • T.adjoint y₁) - (x₂ + ε • T.adjoint y₂) = dx + ε • T.adjoint dy := by
    dsimp [dx, dy]; rw [map_sub, smul_sub]; abel
  have hsub2 : (y₁ + ε • T x₁) - (y₂ + ε • T x₂) = dy + ε • T dx := by
    dsimp [dx, dy]; rw [map_sub, smul_sub]; abel
  have hexpand :
      inner ℝ (tiltOp T ε (WithLp.toLp 2 (x₁, y₁)) - tiltOp T ε (WithLp.toLp 2 (x₂, y₂)))
        (WithLp.toLp 2 (-dg - T.adjoint du, ρ_dual • (du - dy))) =
      (-inner ℝ dx dg - inner ℝ (T.adjoint du) dx + ρ_dual * inner ℝ du dy -
          ρ_dual * ‖dy‖ ^ 2) +
        (-ε * inner ℝ (T.adjoint dy) dg - ε * inner ℝ (T.adjoint dy) (T.adjoint du) +
          ε * ρ_dual * inner ℝ (T dx) (du - dy)) := by
    change inner ℝ ((x₁ + ε • T.adjoint y₁) - (x₂ + ε • T.adjoint y₂)) (-dg - T.adjoint du) +
      inner ℝ ((y₁ + ε • T x₁) - (y₂ + ε • T x₂)) (ρ_dual • (du - dy)) = _
    rw [hsub1, hsub2, real_inner_comm dx (T.adjoint du), real_inner_comm dy du]
    simp only [inner_add_left, inner_sub_right, inner_neg_right, inner_smul_left,
      inner_smul_right, real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial]
    ring
  rw [hexpand]
  have hstd : -inner ℝ dx dg - inner ℝ (T.adjoint du) dx + ρ_dual * inner ℝ du dy -
      ρ_dual * ‖dy‖ ^ 2 ≤ -μ_f * ‖dx‖ ^ 2 - ρ_dual * ‖du - dy‖ ^ 2 := by
    have hnorm_du_dy : ρ_dual * ‖du - dy‖ ^ 2 =
        ρ_dual * ‖du‖ ^ 2 - 2 * (ρ_dual * inner ℝ du dy) + ρ_dual * ‖dy‖ ^ 2 := by
      rw [norm_sub_sq_real du dy]; ring
    have h1 : μ_f * ‖dx‖ ^ 2 ≤ inner ℝ dx dg := by
      simpa [dx, dg, real_inner_comm] using hf_sm x₁ x₂
    have hco' : ρ_dual * ‖du‖ ^ 2 ≤ inner ℝ (T.adjoint du) dx + ρ_dual * inner ℝ du dy := hco
    linarith
  have hsplit_u : T.adjoint du = T.adjoint (du - dy) + T.adjoint dy := by
    rw [← map_add, sub_add_cancel]
  have hterm_y : -ε * inner ℝ (T.adjoint dy) (T.adjoint du) ≤
      -ε * σ_min ^ 2 * ‖dy‖ ^ 2 + ε * ‖T‖ ^ 2 * (‖dy‖ * ‖du - dy‖) := by
    rw [hsplit_u, inner_add_right, real_inner_self_eq_norm_sq]
    have hlb : σ_min ^ 2 * ‖dy‖ ^ 2 ≤ ‖T.adjoint dy‖ ^ 2 := by
      have hp : (σ_min * ‖dy‖) ^ 2 ≤ ‖T.adjoint dy‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hT_lb dy) 2
      linarith [show (σ_min * ‖dy‖) ^ 2 = σ_min ^ 2 * ‖dy‖ ^ 2 by ring]
    have hcs : -inner ℝ (T.adjoint dy) (T.adjoint (du - dy)) ≤
        ‖T‖ ^ 2 * (‖dy‖ * ‖du - dy‖) := by
      have h1 : -inner ℝ (T.adjoint dy) (T.adjoint (du - dy)) ≤
          ‖T.adjoint dy‖ * ‖T.adjoint (du - dy)‖ := by
        linarith [(abs_le.mp (abs_real_inner_le_norm (T.adjoint dy) (T.adjoint (du - dy)))).1]
      have h2 : ‖T.adjoint dy‖ ≤ ‖T‖ * ‖dy‖ := by
        simpa [LinearIsometryEquiv.norm_map] using (T.adjoint).le_opNorm dy
      have h3 : ‖T.adjoint (du - dy)‖ ≤ ‖T‖ * ‖du - dy‖ := by
        simpa [LinearIsometryEquiv.norm_map] using (T.adjoint).le_opNorm (du - dy)
      calc -inner ℝ (T.adjoint dy) (T.adjoint (du - dy))
          ≤ ‖T.adjoint dy‖ * ‖T.adjoint (du - dy)‖ := h1
        _ ≤ (‖T‖ * ‖dy‖) * (‖T‖ * ‖du - dy‖) := mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
        _ = ‖T‖ ^ 2 * (‖dy‖ * ‖du - dy‖) := by ring
    have hlb_ε : ε * (σ_min ^ 2 * ‖dy‖ ^ 2) ≤ ε * ‖T.adjoint dy‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hlb hε₀.le
    have hcs_ε : ε * (-inner ℝ (T.adjoint dy) (T.adjoint (du - dy))) ≤
        ε * (‖T‖ ^ 2 * (‖dy‖ * ‖du - dy‖)) :=
      mul_le_mul_of_nonneg_left hcs hε₀.le
    linarith
  have hterm_g : -ε * inner ℝ (T.adjoint dy) dg ≤ ε * ‖T‖ * L_f * (‖dy‖ * ‖dx‖) := by
    have h1 : -inner ℝ (T.adjoint dy) dg ≤ ‖T.adjoint dy‖ * ‖dg‖ := by
      linarith [(abs_le.mp (abs_real_inner_le_norm (T.adjoint dy) dg)).1]
    have h2 : ‖T.adjoint dy‖ ≤ ‖T‖ * ‖dy‖ := by
      simpa [LinearIsometryEquiv.norm_map] using (T.adjoint).le_opNorm dy
    have h3 : ‖dg‖ ≤ L_f * ‖dx‖ := hf_lip x₁ x₂
    have h4 : ‖T.adjoint dy‖ * ‖dg‖ ≤ ‖T‖ * L_f * (‖dy‖ * ‖dx‖) := by
      calc ‖T.adjoint dy‖ * ‖dg‖
          ≤ (‖T‖ * ‖dy‖) * (L_f * ‖dx‖) := mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
        _ = ‖T‖ * L_f * (‖dy‖ * ‖dx‖) := by ring
    have h4_ε : ε * (-inner ℝ (T.adjoint dy) dg) ≤ ε * (‖T‖ * L_f * (‖dy‖ * ‖dx‖)) :=
      mul_le_mul_of_nonneg_left (h1.trans h4) hε₀.le
    linarith
  have hterm_x : ε * ρ_dual * inner ℝ (T dx) (du - dy) ≤
      ε * ρ_dual * ‖T‖ * (‖dx‖ * ‖du - dy‖) := by
    have h1 : inner ℝ (T dx) (du - dy) ≤ ‖T‖ * (‖dx‖ * ‖du - dy‖) :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)).trans_eq (mul_assoc _ _ _)))
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
  change (-inner ℝ dx dg - inner ℝ (T.adjoint du) dx + ρ_dual * inner ℝ du dy -
      ρ_dual * ‖dy‖ ^ 2) +
    (-ε * inner ℝ (T.adjoint dy) dg - ε * inner ℝ (T.adjoint dy) (T.adjoint du) +
      ε * ρ_dual * inner ℝ (T dx) (du - dy)) ≤
    (-μ_f * ‖dx‖ ^ 2 - ρ_dual * ‖du - dy‖ ^ 2) +
      (-ε * σ_min ^ 2 * ‖dy‖ ^ 2 + ε * ‖T‖ ^ 2 * (‖dy‖ * ‖du - dy‖)) +
      ε * ‖T‖ * L_f * (‖dy‖ * ‖dx‖) + ε * ρ_dual * ‖T‖ * (‖dx‖ * ‖du - dy‖)
  linarith

private lemma tiltedDissipative_step_bound {T : H₁ →L[ℝ] H₂}
    {gradf : H₁ → H₁} {μ_f L_f ρ_dual σ_min : ℝ}
    (hμf : 0 < μ_f) (hLf : 0 ≤ L_f) (hρ : 0 < ρ_dual) (hσ : 0 < σ_min)
    (hT_lb : ∀ y : H₂, σ_min * ‖y‖ ≤ ‖T.adjoint y‖)
    (hf_sm : ∀ x₁ x₂ : H₁, μ_f * ‖x₁ - x₂‖ ^ 2 ≤ inner ℝ (gradf x₁ - gradf x₂) (x₁ - x₂))
    (hf_lip : ∀ x₁ x₂ : H₁, ‖gradf x₁ - gradf x₂‖ ≤ L_f * ‖x₁ - x₂‖) :
    ∃ (ε k₃ : ℝ), 0 < ε ∧ ε * ‖T‖ ≤ 1 / 2 ∧ 0 < k₃ ∧
      ∀ (x₁ x₂ : H₁) (y₁ y₂ u₁ u₂ : H₂),
        ρ_dual * ‖u₁ - u₂‖ ^ 2 ≤
          inner ℝ (T.adjoint (u₁ - u₂)) (x₁ - x₂) + ρ_dual * inner ℝ (u₁ - u₂) (y₁ - y₂) →
        inner ℝ
            (tiltOp T ε (WithLp.toLp 2 (x₁, y₁)) - tiltOp T ε (WithLp.toLp 2 (x₂, y₂)))
            (WithLp.toLp 2 (-(gradf x₁ - gradf x₂) - T.adjoint (u₁ - u₂),
              ρ_dual • ((u₁ - u₂) - (y₁ - y₂)))) ≤
          -k₃ * ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖ ^ 2 := by
  obtain ⟨ε, k₃, hε₀, hεT, hk₃, hc_x, hc_u1, hc_u2, hk₃_x, hk₃_y⟩ :=
    exists_tilted_params hμf hLf hρ hσ (norm_nonneg T)
  refine ⟨ε, k₃, hε₀, hεT, hk₃, fun x₁ x₂ y₁ y₂ u₁ u₂ hco ↦ ?_⟩
  have hsplit := tiltedDissipative_inner_split hε₀ hρ hσ hT_lb hf_sm hf_lip x₁ x₂ y₁ y₂ u₁ u₂ hco
  have hnorm_sq : ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖ ^ 2 =
      ‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  rw [hnorm_sq]
  set ndx : ℝ := ‖x₁ - x₂‖
  set ndy : ℝ := ‖y₁ - y₂‖
  set nduy : ℝ := ‖(u₁ - u₂) - (y₁ - y₂)‖
  set nT : ℝ := ‖T‖
  clear_value ndx ndy nduy nT
  have hyoung1 : ε * nT * L_f * (ndy * ndx) ≤
      (ε * σ_min ^ 2 / 4) * ndy ^ 2 + (ε * nT ^ 2 * L_f ^ 2 / σ_min ^ 2) * ndx ^ 2 := by
    have hy := young_sq_div (a := ndy) (b := nT * L_f * ndx) (c := σ_min ^ 2) (sq_pos_of_pos hσ)
    have hmul : nT * L_f * (ndy * ndx) ≤
        (σ_min ^ 2 / 4) * ndy ^ 2 + (nT ^ 2 * L_f ^ 2 / σ_min ^ 2) * ndx ^ 2 := by
      calc nT * L_f * (ndy * ndx) = ndy * (nT * L_f * ndx) := by ring
        _ ≤ (σ_min ^ 2 / 4) * ndy ^ 2 + (1 / σ_min ^ 2) * (nT * L_f * ndx) ^ 2 := hy
        _ = (σ_min ^ 2 / 4) * ndy ^ 2 + (nT ^ 2 * L_f ^ 2 / σ_min ^ 2) * ndx ^ 2 := by ring
    calc ε * nT * L_f * (ndy * ndx)
        = ε * (nT * L_f * (ndy * ndx)) := by ring
      _ ≤ ε * ((σ_min ^ 2 / 4) * ndy ^ 2 + (nT ^ 2 * L_f ^ 2 / σ_min ^ 2) * ndx ^ 2) :=
          mul_le_mul_of_nonneg_left hmul hε₀.le
      _ = (ε * σ_min ^ 2 / 4) * ndy ^ 2 + (ε * nT ^ 2 * L_f ^ 2 / σ_min ^ 2) * ndx ^ 2 := by ring
  have hyoung2 : ε * nT ^ 2 * (ndy * nduy) ≤
      (ε * σ_min ^ 2 / 4) * ndy ^ 2 + (ε * nT ^ 4 / σ_min ^ 2) * nduy ^ 2 := by
    have hy := young_sq_div (a := ndy) (b := nT ^ 2 * nduy) (c := σ_min ^ 2) (sq_pos_of_pos hσ)
    have hmul : nT ^ 2 * (ndy * nduy) ≤
        (σ_min ^ 2 / 4) * ndy ^ 2 + (nT ^ 4 / σ_min ^ 2) * nduy ^ 2 := by
      calc nT ^ 2 * (ndy * nduy) = ndy * (nT ^ 2 * nduy) := by ring
        _ ≤ (σ_min ^ 2 / 4) * ndy ^ 2 + (1 / σ_min ^ 2) * (nT ^ 2 * nduy) ^ 2 := hy
        _ = (σ_min ^ 2 / 4) * ndy ^ 2 + (nT ^ 4 / σ_min ^ 2) * nduy ^ 2 := by ring
    calc ε * nT ^ 2 * (ndy * nduy)
        = ε * (nT ^ 2 * (ndy * nduy)) := by ring
      _ ≤ ε * ((σ_min ^ 2 / 4) * ndy ^ 2 + (nT ^ 4 / σ_min ^ 2) * nduy ^ 2) :=
          mul_le_mul_of_nonneg_left hmul hε₀.le
      _ = (ε * σ_min ^ 2 / 4) * ndy ^ 2 + (ε * nT ^ 4 / σ_min ^ 2) * nduy ^ 2 := by ring
  have hyoung3 : ε * ρ_dual * nT * (ndx * nduy) ≤
      (μ_f / 4) * ndx ^ 2 + (ε ^ 2 * ρ_dual ^ 2 * nT ^ 2 / μ_f) * nduy ^ 2 := by
    have hy := young_sq_div (a := ndx) (b := ε * ρ_dual * nT * nduy) (c := μ_f) hμf
    calc ε * ρ_dual * nT * (ndx * nduy)
        = ndx * (ε * ρ_dual * nT * nduy) := by ring
      _ ≤ (μ_f / 4) * ndx ^ 2 + (1 / μ_f) * (ε * ρ_dual * nT * nduy) ^ 2 := hy
      _ = (μ_f / 4) * ndx ^ 2 + (ε ^ 2 * ρ_dual ^ 2 * nT ^ 2 / μ_f) * nduy ^ 2 := by ring
  have hx_coef : (ε * nT ^ 2 * L_f ^ 2 / σ_min ^ 2) * ndx ^ 2 ≤ (μ_f / 4) * ndx ^ 2 :=
    mul_le_mul_of_nonneg_right hc_x (sq_nonneg _)
  have hu1_coef : (ε * nT ^ 4 / σ_min ^ 2) * nduy ^ 2 ≤ (ρ_dual / 2) * nduy ^ 2 :=
    mul_le_mul_of_nonneg_right hc_u1 (sq_nonneg _)
  have hu2_coef : (ε ^ 2 * ρ_dual ^ 2 * nT ^ 2 / μ_f) * nduy ^ 2 ≤ (ρ_dual / 2) * nduy ^ 2 :=
    mul_le_mul_of_nonneg_right hc_u2 (sq_nonneg _)
  have hk₃_x' : k₃ * ndx ^ 2 ≤ (μ_f / 2) * ndx ^ 2 :=
    mul_le_mul_of_nonneg_right hk₃_x (sq_nonneg _)
  have hk₃_y' : k₃ * ndy ^ 2 ≤ (ε * σ_min ^ 2 / 2) * ndy ^ 2 :=
    mul_le_mul_of_nonneg_right hk₃_y (sq_nonneg _)
  linarith

end TiltedLyapunov

/-! ### 2. Proximal Augmented Lagrangian Primal–Dual Gradient Flow -/

section ProximalAugmentedLagrangian

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- **Proximal augmented Lagrangian**
$\mathcal{L}_\mu(x, y) = f(x) + \mathcal{M}_{\mu g}(Tx + \mu y) - \frac{\mu}{2}\|y\|^2$
associated with $\min_x f(x) + g(Tx)$. -/
@[expose] noncomputable def proxAugLag (f : H₁ → ℝ) (g : H₂ → EReal) (T : H₁ →L[ℝ] H₂) (μ : ℝ≥0)
    (x : H₁) (y : H₂) : ℝ :=
  f x + TauCeti.moreauEnvelope g μ (T x + (μ : ℝ) • y) - ((μ : ℝ) / 2) * ‖y‖ ^ 2

omit [CompleteSpace H₁] [CompleteSpace H₂] in
theorem proxAugLag_def (f : H₁ → ℝ) (g : H₂ → EReal) (T : H₁ →L[ℝ] H₂) (μ : ℝ≥0)
    (x : H₁) (y : H₂) :
    proxAugLag f g T μ x y =
      f x + TauCeti.moreauEnvelope g μ (T x + (μ : ℝ) • y) - ((μ : ℝ) / 2) * ‖y‖ ^ 2 :=
  rfl

/-- **Proximal augmented Lagrangian primal–dual gradient flow vector field**
$F_{\mathrm{PAL}}(x, y) = (-\nabla f(x) - T^* u(x, y),\, \mu(u(x, y) - y))$ where
$u(x, y) = \mu^{-1}(Tx + \mu y - \mathrm{prox}_{\mu g}(Tx + \mu y))$. -/
@[expose] noncomputable def proxAugLagField (gradf : H₁ → H₁) (g : H₂ → EReal) (T : H₁ →L[ℝ] H₂)
    (μ : ℝ≥0) (z : WithLp 2 (H₁ × H₂)) : WithLp 2 (H₁ × H₂) :=
  let u := (μ : ℝ)⁻¹ •
    (T z.fst + (μ : ℝ) • z.snd - TauCeti.proximalMap g μ (T z.fst + (μ : ℝ) • z.snd))
  WithLp.toLp 2 (-gradf z.fst - T.adjoint u, (μ : ℝ) • (u - z.snd))

theorem proxAugLagField_def (gradf : H₁ → H₁) (g : H₂ → EReal) (T : H₁ →L[ℝ] H₂) (μ : ℝ≥0)
    (z : WithLp 2 (H₁ × H₂)) :
    proxAugLagField gradf g T μ z =
      let u := (μ : ℝ)⁻¹ •
        (T z.fst + (μ : ℝ) • z.snd - TauCeti.proximalMap g μ (T z.fst + (μ : ℝ) • z.snd))
      WithLp.toLp 2 (-gradf z.fst - T.adjoint u, (μ : ℝ) • (u - z.snd)) :=
  rfl

@[simp] theorem proxAugLagField_fst (gradf : H₁ → H₁) (g : H₂ → EReal) (T : H₁ →L[ℝ] H₂) (μ : ℝ≥0)
    (z : WithLp 2 (H₁ × H₂)) :
    (proxAugLagField gradf g T μ z).fst =
      -gradf z.fst -
        T.adjoint ((μ : ℝ)⁻¹ •
          (T z.fst + (μ : ℝ) • z.snd - TauCeti.proximalMap g μ (T z.fst + (μ : ℝ) • z.snd))) :=
  rfl

@[simp] theorem proxAugLagField_snd (gradf : H₁ → H₁) (g : H₂ → EReal) (T : H₁ →L[ℝ] H₂) (μ : ℝ≥0)
    (z : WithLp 2 (H₁ × H₂)) :
    (proxAugLagField gradf g T μ z).snd =
      (μ : ℝ) • ((μ : ℝ)⁻¹ •
        (T z.fst + (μ : ℝ) • z.snd - TauCeti.proximalMap g μ (T z.fst + (μ : ℝ) • z.snd)) -
        z.snd) :=
  rfl

private noncomputable def palAux (g : H₂ → EReal) (T : H₁ →L[ℝ] H₂) (μ : ℝ≥0)
    (z : WithLp 2 (H₁ × H₂)) : H₂ :=
  (μ : ℝ)⁻¹ •
    (T z.fst + (μ : ℝ) • z.snd - TauCeti.proximalMap g μ (T z.fst + (μ : ℝ) • z.snd))

omit [CompleteSpace H₁] in
private lemma palAux_lipschitz (g : H₂ → EReal) (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {μ : ℝ≥0} (hμ : 0 < μ) (T : H₁ →L[ℝ] H₂) (z₁ z₂ : WithLp 2 (H₁ × H₂)) :
    ‖palAux g T μ z₁ - palAux g T μ z₂‖ ≤
      (μ : ℝ)⁻¹ * (‖T‖ * ‖z₁.fst - z₂.fst‖ + (μ : ℝ) * ‖z₁.snd - z₂.snd‖) := by
  have hlip := (TauCeti.lipschitzWith_smul_sub_proximalMap hg_prop hg_conv hg_lsc hμ).dist_le_mul
    (T z₁.fst + (μ : ℝ) • z₁.snd) (T z₂.fst + (μ : ℝ) • z₂.snd)
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_inv] at hlip
  have hv : ‖(T z₁.fst + (μ : ℝ) • z₁.snd) - (T z₂.fst + (μ : ℝ) • z₂.snd)‖ ≤
      ‖T‖ * ‖z₁.fst - z₂.fst‖ + (μ : ℝ) * ‖z₁.snd - z₂.snd‖ := by
    calc ‖(T z₁.fst + (μ : ℝ) • z₁.snd) - (T z₂.fst + (μ : ℝ) • z₂.snd)‖
        = ‖T (z₁.fst - z₂.fst) + (μ : ℝ) • (z₁.snd - z₂.snd)‖ := by
            rw [map_sub, smul_sub]; congr 1; abel
      _ ≤ ‖T (z₁.fst - z₂.fst)‖ + ‖(μ : ℝ) • (z₁.snd - z₂.snd)‖ := norm_add_le _ _
      _ ≤ ‖T‖ * ‖z₁.fst - z₂.fst‖ + (μ : ℝ) * ‖z₁.snd - z₂.snd‖ := by
            rw [norm_smul, Real.norm_of_nonneg μ.coe_nonneg]
            exact add_le_add_left (T.le_opNorm _) _
  exact hlip.trans (mul_le_mul_of_nonneg_left hv (by positivity))

private lemma palAux_cocoercive (g : H₂ → EReal) (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {μ : ℝ≥0} (hμ : 0 < μ) (T : H₁ →L[ℝ] H₂) (z₁ z₂ : WithLp 2 (H₁ × H₂)) :
    (μ : ℝ) * ‖palAux g T μ z₁ - palAux g T μ z₂‖ ^ 2 ≤
      inner ℝ (T.adjoint (palAux g T μ z₁ - palAux g T μ z₂)) (z₁.fst - z₂.fst) +
        (μ : ℝ) * inner ℝ (palAux g T μ z₁ - palAux g T μ z₂) (z₁.snd - z₂.snd) := by
  let v₁ := T z₁.fst + (μ : ℝ) • z₁.snd
  let v₂ := T z₂.fst + (μ : ℝ) • z₂.snd
  let w := (v₁ - TauCeti.proximalMap g μ v₁) - (v₂ - TauCeti.proximalMap g μ v₂)
  have hco := TauCeti.norm_sub_proximalMap_sub_sq_le_inner hg_prop hg_conv hg_lsc hμ v₁ v₂
  have hdu : palAux g T μ z₁ - palAux g T μ z₂ = (μ : ℝ)⁻¹ • w := by
    dsimp [palAux, w, v₁, v₂]; rw [← smul_sub]
  rw [hdu, map_smul, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
    inner_smul_left, inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
  simp only [starRingEnd_apply, star_trivial]
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := hμ
  have hstep : (μ : ℝ) * (((μ : ℝ) ^ 2)⁻¹ * ‖w‖ ^ 2) = (μ : ℝ)⁻¹ * ‖w‖ ^ 2 := by
    field_simp [hμ_pos.ne']
  rw [hstep]
  have hv_sub : v₁ - v₂ = T (z₁.fst - z₂.fst) + (μ : ℝ) • (z₁.snd - z₂.snd) := by
    dsimp [v₁, v₂]; rw [map_sub, smul_sub]; abel
  have hinner : inner ℝ w (T (z₁.fst - z₂.fst)) + (μ : ℝ) * inner ℝ w (z₁.snd - z₂.snd) =
      inner ℝ w (v₁ - v₂) := by
    rw [hv_sub, inner_add_right, inner_smul_right]
  calc (μ : ℝ)⁻¹ * ‖w‖ ^ 2
      ≤ (μ : ℝ)⁻¹ * inner ℝ w (v₁ - v₂) :=
          mul_le_mul_of_nonneg_left hco (by positivity)
    _ = (μ : ℝ)⁻¹ * inner ℝ w (T (z₁.fst - z₂.fst)) +
          (μ : ℝ) * ((μ : ℝ)⁻¹ * inner ℝ w (z₁.snd - z₂.snd)) := by
          rw [← hinner]; field_simp [hμ_pos.ne']

/-- **Global Lipschitz continuity of the proximal augmented Lagrangian vector field**
`proxAugLagField gradf g T μ`. -/
theorem lipschitzWith_proxAugLagField {f : H₁ → ℝ} {gradf : H₁ → H₁} {L_f : ℝ}
    (hf_lip : TauCeti.HasLipschitzGrad L_f f gradf)
    {g : H₂ → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (T : H₁ →L[ℝ] H₂) {μ : ℝ≥0} (hμ : 0 < μ) :
    LipschitzWith
      ⟨L_f + 2 * ‖T‖ + ‖T‖ ^ 2 / (μ : ℝ) + 2 * (μ : ℝ),
        by have := hf_lip.1; positivity⟩
      (proxAugLagField gradf g T μ) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := hμ
  have hdu := palAux_lipschitz g hg_prop hg_conv hg_lsc hμ T z₁ z₂
  have hz_sq : ‖z₁ - z₂‖ ^ 2 = ‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd - z₂.snd‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hfst : ‖z₁.fst - z₂.fst‖ ≤ ‖z₁ - z₂‖ := by
    nlinarith [norm_nonneg (z₁ - z₂), norm_nonneg (z₁.fst - z₂.fst), sq_nonneg ‖z₁.snd - z₂.snd‖]
  have hsnd : ‖z₁.snd - z₂.snd‖ ≤ ‖z₁ - z₂‖ := by
    nlinarith [norm_nonneg (z₁ - z₂), norm_nonneg (z₁.snd - z₂.snd), sq_nonneg ‖z₁.fst - z₂.fst‖]
  have hdu' : ‖palAux g T μ z₁ - palAux g T μ z₂‖ ≤
      ((μ : ℝ)⁻¹ * ‖T‖ + 1) * ‖z₁ - z₂‖ := by
    calc ‖palAux g T μ z₁ - palAux g T μ z₂‖
        ≤ (μ : ℝ)⁻¹ * (‖T‖ * ‖z₁.fst - z₂.fst‖ + (μ : ℝ) * ‖z₁.snd - z₂.snd‖) := hdu
      _ ≤ (μ : ℝ)⁻¹ * (‖T‖ * ‖z₁ - z₂‖ + (μ : ℝ) * ‖z₁ - z₂‖) := by gcongr
      _ = ((μ : ℝ)⁻¹ * ‖T‖ + 1) * ‖z₁ - z₂‖ := by field_simp [hμ_pos.ne']
  have h1 : ‖(proxAugLagField gradf g T μ z₁ - proxAugLagField gradf g T μ z₂).fst‖ ≤
      (L_f + ‖T‖ ^ 2 / (μ : ℝ) + ‖T‖) * ‖z₁ - z₂‖ := by
    have heq : (proxAugLagField gradf g T μ z₁ - proxAugLagField gradf g T μ z₂).fst =
        -(gradf z₁.fst - gradf z₂.fst) - T.adjoint (palAux g T μ z₁ - palAux g T μ z₂) := by
      simp only [proxAugLagField]
      change (-gradf z₁.fst - T.adjoint (palAux g T μ z₁)) -
        (-gradf z₂.fst - T.adjoint (palAux g T μ z₂)) = _
      rw [map_sub]; abel
    rw [heq]
    calc ‖-(gradf z₁.fst - gradf z₂.fst) - T.adjoint (palAux g T μ z₁ - palAux g T μ z₂)‖
        ≤ ‖-(gradf z₁.fst - gradf z₂.fst)‖ +
            ‖T.adjoint (palAux g T μ z₁ - palAux g T μ z₂)‖ := norm_sub_le _ _
      _ = ‖gradf z₁.fst - gradf z₂.fst‖ +
            ‖T.adjoint (palAux g T μ z₁ - palAux g T μ z₂)‖ := by rw [norm_neg]
      _ ≤ L_f * ‖z₁.fst - z₂.fst‖ + ‖T‖ * ‖palAux g T μ z₁ - palAux g T μ z₂‖ := by
            have hTadj : ‖T.adjoint (palAux g T μ z₁ - palAux g T μ z₂)‖ ≤
                ‖T‖ * ‖palAux g T μ z₁ - palAux g T μ z₂‖ := by
              simpa [LinearIsometryEquiv.norm_map] using
                (T.adjoint).le_opNorm (palAux g T μ z₁ - palAux g T μ z₂)
            exact add_le_add (hf_lip.2.2 _ _) hTadj
      _ ≤ L_f * ‖z₁ - z₂‖ + ‖T‖ * (((μ : ℝ)⁻¹ * ‖T‖ + 1) * ‖z₁ - z₂‖) := by
            have := hf_lip.1; gcongr
      _ = (L_f + ‖T‖ ^ 2 / (μ : ℝ) + ‖T‖) * ‖z₁ - z₂‖ := by field_simp [hμ_pos.ne']; ring
  have h2 : ‖(proxAugLagField gradf g T μ z₁ - proxAugLagField gradf g T μ z₂).snd‖ ≤
      (‖T‖ + 2 * (μ : ℝ)) * ‖z₁ - z₂‖ := by
    have heq : (proxAugLagField gradf g T μ z₁ - proxAugLagField gradf g T μ z₂).snd =
        (μ : ℝ) • ((palAux g T μ z₁ - palAux g T μ z₂) - (z₁.snd - z₂.snd)) := by
      simp only [proxAugLagField]
      change (μ : ℝ) • (palAux g T μ z₁ - z₁.snd) - (μ : ℝ) • (palAux g T μ z₂ - z₂.snd) = _
      rw [← smul_sub]; congr 1; abel
    rw [heq, norm_smul, Real.norm_of_nonneg μ.coe_nonneg]
    calc (μ : ℝ) * ‖(palAux g T μ z₁ - palAux g T μ z₂) - (z₁.snd - z₂.snd)‖
        ≤ (μ : ℝ) * (‖palAux g T μ z₁ - palAux g T μ z₂‖ + ‖z₁.snd - z₂.snd‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) μ.coe_nonneg
      _ ≤ (μ : ℝ) * (((μ : ℝ)⁻¹ * ‖T‖ + 1) * ‖z₁ - z₂‖ + ‖z₁ - z₂‖) := by gcongr
      _ = (‖T‖ + 2 * (μ : ℝ)) * ‖z₁ - z₂‖ := by field_simp [hμ_pos.ne']; ring
  have hprod : ‖proxAugLagField gradf g T μ z₁ - proxAugLagField gradf g T μ z₂‖ ≤
      ‖(proxAugLagField gradf g T μ z₁ - proxAugLagField gradf g T μ z₂).fst‖ +
        ‖(proxAugLagField gradf g T μ z₁ - proxAugLagField gradf g T μ z₂).snd‖ := by
    have hnorm_sq : ‖proxAugLagField gradf g T μ z₁ - proxAugLagField gradf g T μ z₂‖ ^ 2 =
        ‖(proxAugLagField gradf g T μ z₁ - proxAugLagField gradf g T μ z₂).fst‖ ^ 2 +
          ‖(proxAugLagField gradf g T μ z₁ - proxAugLagField gradf g T μ z₂).snd‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [norm_nonneg (proxAugLagField gradf g T μ z₁ - proxAugLagField gradf g T μ z₂),
      norm_nonneg (proxAugLagField gradf g T μ z₁ - proxAugLagField gradf g T μ z₂).fst,
      norm_nonneg (proxAugLagField gradf g T μ z₁ - proxAugLagField gradf g T μ z₂).snd]
  calc ‖proxAugLagField gradf g T μ z₁ - proxAugLagField gradf g T μ z₂‖
      ≤ ‖(proxAugLagField gradf g T μ z₁ - proxAugLagField gradf g T μ z₂).fst‖ +
          ‖(proxAugLagField gradf g T μ z₁ - proxAugLagField gradf g T μ z₂).snd‖ := hprod
    _ ≤ (L_f + ‖T‖ ^ 2 / (μ : ℝ) + ‖T‖) * ‖z₁ - z₂‖ +
          (‖T‖ + 2 * (μ : ℝ)) * ‖z₁ - z₂‖ := add_le_add h1 h2
    _ = (L_f + 2 * ‖T‖ + ‖T‖ ^ 2 / (μ : ℝ) + 2 * (μ : ℝ)) * ‖z₁ - z₂‖ := by ring

private lemma pal_tilted_step {f : H₁ → ℝ} {gradf : H₁ → H₁} {μ_f L_f σ_min : ℝ}
    (hμf : 0 < μ_f) (hf_sc : StrongConvexOn Set.univ μ_f f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f gradf)
    {g : H₂ → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {T : H₁ →L[ℝ] H₂} {μ : ℝ≥0} (hμ : 0 < μ) (hσ : 0 < σ_min)
    (hT_lb : ∀ y : H₂, σ_min * ‖y‖ ≤ ‖T.adjoint y‖) :
    ∃ (ε k₃ : ℝ), 0 < ε ∧ ε * ‖T‖ ≤ 1 / 2 ∧ 0 < k₃ ∧
      ∀ z₁ z₂ : WithLp 2 (H₁ × H₂),
        inner ℝ (tiltOp T ε z₁ - tiltOp T ε z₂)
          (proxAugLagField gradf g T μ z₁ - proxAugLagField gradf g T μ z₂) ≤
          -k₃ * ‖z₁ - z₂‖ ^ 2 := by
  have hf_sm : ∀ x₁ x₂ : H₁, μ_f * ‖x₁ - x₂‖ ^ 2 ≤ inner ℝ (gradf x₁ - gradf x₂) (x₁ - x₂) := by
    have hgrad : ∀ x ∈ (Set.univ : Set H₁), HasGradientAt f (gradf x) x := fun x _ ↦
      hasGradientAt_iff_hasFDerivAt.mpr (hf_lip.2.1 x)
    have hiff := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ hgrad).mp hf_sc
    exact fun x₁ x₂ ↦ hiff x₂ (mem_univ _) x₁ (mem_univ _)
  obtain ⟨ε, k₃, hε₀, hεT, hk₃, hstep⟩ :=
    tiltedDissipative_step_bound hμf hf_lip.1 hμ hσ hT_lb hf_sm hf_lip.2.2
  refine ⟨ε, k₃, hε₀, hεT, hk₃, fun z₁ z₂ ↦ ?_⟩
  have hdiff : proxAugLagField gradf g T μ z₁ - proxAugLagField gradf g T μ z₂ =
      WithLp.toLp 2 (-(gradf z₁.fst - gradf z₂.fst) -
          T.adjoint (palAux g T μ z₁ - palAux g T μ z₂),
        (μ : ℝ) • ((palAux g T μ z₁ - palAux g T μ z₂) - (z₁.snd - z₂.snd))) := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · simp only [proxAugLagField]
      change (-gradf z₁.fst - T.adjoint (palAux g T μ z₁)) -
        (-gradf z₂.fst - T.adjoint (palAux g T μ z₂)) = _
      rw [map_sub]; abel
    · simp only [proxAugLagField]
      change (μ : ℝ) • (palAux g T μ z₁ - z₁.snd) - (μ : ℝ) • (palAux g T μ z₂ - z₂.snd) = _
      rw [← smul_sub]; congr 1; abel
  have hz₁ : WithLp.toLp 2 (z₁.fst, z₁.snd) = z₁ := rfl
  have hz₂ : WithLp.toLp 2 (z₂.fst, z₂.snd) = z₂ := rfl
  rw [hdiff, ← hz₁, ← hz₂]
  exact hstep z₁.fst z₂.fst z₁.snd z₂.snd (palAux g T μ z₁) (palAux g T μ z₂)
    (palAux_cocoercive g hg_prop hg_conv hg_lsc hμ T z₁ z₂)

/-- **Existence and uniqueness of the proximal augmented Lagrangian equilibrium** and
characterization as a primal–dual saddle point `yStar ∈ ∂g(T xStar)` with
`gradf xStar + T^* yStar = 0`. -/
theorem existsUnique_proxAugLag_equilibrium {f : H₁ → ℝ} {gradf : H₁ → H₁} {μ_f L_f σ_min : ℝ}
    (hμf : 0 < μ_f) (hf_sc : StrongConvexOn Set.univ μ_f f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f gradf)
    {g : H₂ → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {T : H₁ →L[ℝ] H₂} {μ : ℝ≥0} (hμ : 0 < μ) (hσ : 0 < σ_min)
    (hT_lb : ∀ y : H₂, σ_min * ‖y‖ ≤ ‖T.adjoint y‖) :
    ∃! zStar : WithLp 2 (H₁ × H₂),
      proxAugLagField gradf g T μ zStar = 0 ∧
      zStar.snd ∈ TauCeti.subdifferential (innerₗ H₂) g (T zStar.fst) ∧
      gradf zStar.fst + T.adjoint zStar.snd = 0 := by
  obtain ⟨ε, k₃, hε₀, hεT, hk₃, hdiss⟩ :=
    pal_tilted_step hμf hf_sc hf_lip hg_prop hg_conv hg_lsc hμ hσ hT_lb
  obtain ⟨⟨zStar, hzStar_eq, hzStar_uniq⟩, _⟩ :=
    tiltedDissipative_existsUnique_and_lyapunov
      (lipschitzWith_proxAugLagField hf_lip hg_prop hg_conv hg_lsc T hμ) hε₀ hεT hk₃ hdiss
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := hμ
  have hiff : ∀ z : WithLp 2 (H₁ × H₂),
      proxAugLagField gradf g T μ z = 0 ↔
        z.snd ∈ TauCeti.subdifferential (innerₗ H₂) g (T z.fst) ∧
        gradf z.fst + T.adjoint z.snd = 0 := fun z ↦ by
    constructor
    · intro h0
      have hfst0 : -gradf z.fst - T.adjoint (palAux g T μ z) = 0 := by
        simpa [proxAugLagField, palAux] using congrArg WithLp.fst h0
      have hsnd0 : (μ : ℝ) • (palAux g T μ z - z.snd) = 0 := by
        simpa [proxAugLagField, palAux] using congrArg WithLp.snd h0
      have hu_eq : palAux g T μ z = z.snd :=
        sub_eq_zero.mp ((smul_eq_zero.mp hsnd0).resolve_left hμ_pos.ne')
      have hprox : TauCeti.proximalMap g μ (T z.fst + (μ : ℝ) • z.snd) = T z.fst := by
        have h1 : T z.fst + (μ : ℝ) • z.snd -
            TauCeti.proximalMap g μ (T z.fst + (μ : ℝ) • z.snd) = (μ : ℝ) • z.snd := by
          have := congrArg ((μ : ℝ) • ·) hu_eq
          dsimp [palAux] at this
          rwa [smul_inv_smul₀ hμ_pos.ne'] at this
        have h2 := sub_eq_iff_eq_add.mp h1
        exact add_left_cancel (h2.symm.trans (add_comm _ _))
      have hsub : z.snd ∈ TauCeti.subdifferential (innerₗ H₂) g (T z.fst) := by
        have hmem := TauCeti.smul_sub_proximalMap_mem_subdifferential
          hg_prop hg_conv hg_lsc hμ (T z.fst + (μ : ℝ) • z.snd)
        rw [hprox, add_sub_cancel_left, inv_smul_smul₀ hμ_pos.ne'] at hmem
        exact hmem
      refine ⟨hsub, ?_⟩
      rw [hu_eq] at hfst0
      have hneg := congrArg Neg.neg hfst0
      simpa [sub_eq_add_neg, add_comm] using hneg
    · rintro ⟨hsub, hgrad⟩
      have hprox : TauCeti.proximalMap g μ (T z.fst + (μ : ℝ) • z.snd) = T z.fst := by
        symm
        refine (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
          hg_prop hg_conv hg_lsc hμ).mpr ?_
        refine (TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential
          hg_prop hg_conv hμ).mpr ?_
        rwa [add_sub_cancel_left, inv_smul_smul₀ hμ_pos.ne']
      have hu_eq : palAux g T μ z = z.snd := by
        dsimp [palAux]
        rw [hprox, add_sub_cancel_left, inv_smul_smul₀ hμ_pos.ne']
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · change -gradf z.fst - T.adjoint (palAux g T μ z) = 0
        rw [hu_eq]
        have hneg := congrArg Neg.neg hgrad
        simpa [sub_eq_add_neg, add_comm] using hneg
      · change (μ : ℝ) • (palAux g T μ z - z.snd) = 0
        rw [hu_eq, sub_self, smul_zero]
  refine ⟨zStar, ⟨hzStar_eq, (hiff zStar).mp hzStar_eq⟩, fun w hw ↦ hzStar_uniq w hw.1⟩

/-- **Quadratic Lyapunov function with Lipschitz gradient for the proximal augmented Lagrangian
primal–dual gradient flow** around its unique equilibrium `zStar`. -/
theorem proxAugLagField_quadraticLyapunov {f : H₁ → ℝ} {gradf : H₁ → H₁} {μ_f L_f σ_min : ℝ}
    (hμf : 0 < μ_f) (hf_sc : StrongConvexOn Set.univ μ_f f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f gradf)
    {g : H₂ → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {T : H₁ →L[ℝ] H₂} {μ : ℝ≥0} (hμ : 0 < μ) (hσ : 0 < σ_min)
    (hT_lb : ∀ y : H₂, σ_min * ‖y‖ ≤ ‖T.adjoint y‖)
    {zStar : WithLp 2 (H₁ × H₂)} (hzStar : proxAugLagField gradf g T μ zStar = 0) :
    ∃ (V : WithLp 2 (H₁ × H₂) → ℝ) (gradV : WithLp 2 (H₁ × H₂) → WithLp 2 (H₁ × H₂))
      (L_V k₁ k₂ k₃ : ℝ),
      TauCeti.HasLipschitzGrad L_V V gradV ∧ 0 < k₁ ∧ 0 < k₂ ∧ 0 < k₃ ∧ V zStar = 0 ∧
      (∀ z : WithLp 2 (H₁ × H₂), k₁ * ‖z - zStar‖ ^ 2 ≤ V z ∧ V z ≤ k₂ * ‖z - zStar‖ ^ 2) ∧
      (∀ z : WithLp 2 (H₁ × H₂),
        inner ℝ (gradV z) (proxAugLagField gradf g T μ z) ≤ -k₃ * ‖z - zStar‖ ^ 2) := by
  obtain ⟨ε, k₃, hε₀, hεT, hk₃, hdiss⟩ :=
    pal_tilted_step hμf hf_sc hf_lip hg_prop hg_conv hg_lsc hμ hσ hT_lb
  obtain ⟨_, hlyap⟩ :=
    tiltedDissipative_existsUnique_and_lyapunov
      (lipschitzWith_proxAugLagField hf_lip hg_prop hg_conv hg_lsc T hμ) hε₀ hεT hk₃ hdiss
  obtain ⟨V, gradV, L_V, k₁, k₂, hV_lip, hk₁, hk₂, hV0, hbounds, hdec⟩ := hlyap zStar hzStar
  exact ⟨V, gradV, L_V, k₁, k₂, k₃, hV_lip, hk₁, hk₂, hk₃, hV0, hbounds, hdec⟩

end ProximalAugmentedLagrangian

/-! ### 3. Generalized Augmented Lagrangian Primal–Dual Gradient Flow -/

section GeneralizedAugmentedLagrangian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- **Generalized augmented Lagrangian scalar penalty** $h_\mu(v, w)$. -/
@[expose] noncomputable def genLagPenalty (μ v w : ℝ) : ℝ :=
  if 0 ≤ μ * v + w then v * w + μ * v ^ 2 / 2 else -w ^ 2 / (2 * μ)

omit [CompleteSpace H] in
theorem genLagPenalty_def (μ v w : ℝ) :
    genLagPenalty μ v w =
      if 0 ≤ μ * v + w then v * w + μ * v ^ 2 / 2 else -w ^ 2 / (2 * μ) :=
  rfl

omit [CompleteSpace H] in
/-- **Generalized augmented Lagrangian** for inequality constraints $Ax \le b$,
$\mathcal{G}_\mu(x, y) = f(x) + \sum_{i=1}^d h_\mu((Ax - b)_i, y_i)$. For mixed constraints in
`genAugLagField`, inequality coordinates (`isIneq i = true`) match this potential while equality
coordinates (`isIneq i = false`) correspond to the unclamped term
$(Ax - b)_i y_i + \frac{\mu}{2}(Ax - b)_i^2$. -/
@[expose] noncomputable def genAugLag {d : ℕ} (f : H → ℝ) (A : H →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (μ : ℝ) (x : H) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f x + ∑ i : Fin d, genLagPenalty μ ((A x - b) i) (y i)

omit [CompleteSpace H] in
theorem genAugLag_def {d : ℕ} (f : H → ℝ) (A : H →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (μ : ℝ) (x : H) (y : EuclideanSpace ℝ (Fin d)) :
    genAugLag f A b μ x y = f x + ∑ i : Fin d, genLagPenalty μ ((A x - b) i) (y i) :=
  rfl

/-- **Generalized augmented Lagrangian primal–dual gradient flow vector field**
$F_{\mathrm{GL}}(x, y) = (-\nabla f(x) - A^* s(x, y),\, \mu^{-1}(s(x, y) - y))$ supporting mixed
inequality (`isIneq i = true`, $s_i = \max(\mu(Ax - b)_i + y_i, 0)$) and equality
(`isIneq i = false`, $s_i = \mu(Ax - b)_i + y_i$) constraints. -/
@[expose] noncomputable def genAugLagField {d : ℕ} (gradf : H → H)
    (A : H →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (μ : ℝ) (isIneq : Fin d → Bool)
    (z : WithLp 2 (H × EuclideanSpace ℝ (Fin d))) : WithLp 2 (H × EuclideanSpace ℝ (Fin d)) :=
  let s : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦
    if isIneq i then max (μ * ((A z.fst - b) i) + z.snd i) 0
    else μ * ((A z.fst - b) i) + z.snd i
  WithLp.toLp 2 (-gradf z.fst - A.adjoint s, μ⁻¹ • (s - z.snd))

theorem genAugLagField_def {d : ℕ} (gradf : H → H) (A : H →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (μ : ℝ) (isIneq : Fin d → Bool)
    (z : WithLp 2 (H × EuclideanSpace ℝ (Fin d))) :
    genAugLagField gradf A b μ isIneq z =
      let s : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦
        if isIneq i then max (μ * ((A z.fst - b) i) + z.snd i) 0
        else μ * ((A z.fst - b) i) + z.snd i
      WithLp.toLp 2 (-gradf z.fst - A.adjoint s, μ⁻¹ • (s - z.snd)) :=
  rfl

@[simp] theorem genAugLagField_fst {d : ℕ} (gradf : H → H) (A : H →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (μ : ℝ) (isIneq : Fin d → Bool)
    (z : WithLp 2 (H × EuclideanSpace ℝ (Fin d))) :
    (genAugLagField gradf A b μ isIneq z).fst =
      -gradf z.fst - A.adjoint (WithLp.toLp 2 fun i ↦
        if isIneq i then max (μ * ((A z.fst - b) i) + z.snd i) 0
        else μ * ((A z.fst - b) i) + z.snd i) :=
  rfl

@[simp] theorem genAugLagField_snd {d : ℕ} (gradf : H → H) (A : H →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (μ : ℝ) (isIneq : Fin d → Bool)
    (z : WithLp 2 (H × EuclideanSpace ℝ (Fin d))) :
    (genAugLagField gradf A b μ isIneq z).snd =
      μ⁻¹ • ((WithLp.toLp 2 fun i ↦
        if isIneq i then max (μ * ((A z.fst - b) i) + z.snd i) 0
        else μ * ((A z.fst - b) i) + z.snd i) - z.snd) :=
  rfl

omit [CompleteSpace H] in
private noncomputable def glAux {d : ℕ} (A : H →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (μ : ℝ) (isIneq : Fin d → Bool)
    (z : WithLp 2 (H × EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    if isIneq i then max (μ * ((A z.fst - b) i) + z.snd i) 0
    else μ * ((A z.fst - b) i) + z.snd i

private lemma clamp_cocoercive (flag : Bool) (u v : ℝ) :
    ((if flag then max u 0 else u) - (if flag then max v 0 else v)) ^ 2 ≤
      ((if flag then max u 0 else u) - (if flag then max v 0 else v)) * (u - v) := by
  cases flag with
  | false => simp [sq]
  | true =>
    simp only [↓reduceIte]
    rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
    · rw [max_eq_left hu, max_eq_left hv, sq]
    · rw [max_eq_left hu, max_eq_right hv]; nlinarith
    · rw [max_eq_right hu, max_eq_left hv]; nlinarith
    · rw [max_eq_right hu, max_eq_right hv]; simp

private lemma clamp_abs_sub_le (flag : Bool) (u v : ℝ) :
    |(if flag then max u 0 else u) - (if flag then max v 0 else v)| ≤ |u - v| := by
  cases flag with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
    · rw [max_eq_left hu, max_eq_left hv]
    · rw [max_eq_left hu, max_eq_right hv]
      rw [sub_zero, abs_of_nonneg hu, abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_right hu, max_eq_left hv]
      rw [zero_sub, abs_neg, abs_of_nonneg hv, abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_right hu, max_eq_right hv, sub_self, abs_zero]
      exact abs_nonneg _

omit [CompleteSpace H] in
private lemma glAux_lipschitz {d : ℕ} (A : H →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) {μ : ℝ} (hμ : 0 < μ) (isIneq : Fin d → Bool)
    (z₁ z₂ : WithLp 2 (H × EuclideanSpace ℝ (Fin d))) :
    ‖glAux A b μ isIneq z₁ - glAux A b μ isIneq z₂‖ ≤
      μ * ‖A‖ * ‖z₁.fst - z₂.fst‖ + ‖z₁.snd - z₂.snd‖ := by
  let w : EuclideanSpace ℝ (Fin d) := μ • A (z₁.fst - z₂.fst) + (z₁.snd - z₂.snd)
  have hcomp : ∀ i : Fin d,
      ‖(glAux A b μ isIneq z₁ - glAux A b μ isIneq z₂) i‖ ≤ ‖w i‖ := fun i ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hw_i : w i =
        (μ * ((A z₁.fst - b) i) + z₁.snd i) - (μ * ((A z₂.fst - b) i) + z₂.snd i) := by
      dsimp [w]; simp [map_sub]; ring
    rw [hw_i]
    exact clamp_abs_sub_le (isIneq i) _ _
  have hnorm_le : ‖glAux A b μ isIneq z₁ - glAux A b μ isIneq z₂‖ ≤ ‖w‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    exact sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using hcomp i)
  calc ‖glAux A b μ isIneq z₁ - glAux A b μ isIneq z₂‖
      ≤ ‖w‖ := hnorm_le
    _ ≤ ‖μ • A (z₁.fst - z₂.fst)‖ + ‖z₁.snd - z₂.snd‖ := norm_add_le _ _
    _ ≤ μ * ‖A‖ * ‖z₁.fst - z₂.fst‖ + ‖z₁.snd - z₂.snd‖ := by
          rw [norm_smul, Real.norm_of_nonneg hμ.le]
          have hA : μ * ‖A (z₁.fst - z₂.fst)‖ ≤ μ * (‖A‖ * ‖z₁.fst - z₂.fst‖) :=
            mul_le_mul_of_nonneg_left (A.le_opNorm _) hμ.le
          linarith

private lemma glAux_cocoercive {d : ℕ} (A : H →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) {μ : ℝ} (hμ : 0 < μ) (isIneq : Fin d → Bool)
    (z₁ z₂ : WithLp 2 (H × EuclideanSpace ℝ (Fin d))) :
    μ⁻¹ * ‖glAux A b μ isIneq z₁ - glAux A b μ isIneq z₂‖ ^ 2 ≤
      inner ℝ (A.adjoint (glAux A b μ isIneq z₁ - glAux A b μ isIneq z₂)) (z₁.fst - z₂.fst) +
        μ⁻¹ * inner ℝ (glAux A b μ isIneq z₁ - glAux A b μ isIneq z₂) (z₁.snd - z₂.snd) := by
  let ds := glAux A b μ isIneq z₁ - glAux A b μ isIneq z₂
  let dw : EuclideanSpace ℝ (Fin d) := μ • A (z₁.fst - z₂.fst) + (z₁.snd - z₂.snd)
  have hsum : ‖ds‖ ^ 2 ≤ inner ℝ ds dw := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, mul_comm (dw _)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    have hw_i : dw i =
        (μ * ((A z₁.fst - b) i) + z₁.snd i) - (μ * ((A z₂.fst - b) i) + z₂.snd i) := by
      dsimp [dw]; simp [map_sub]; ring
    rw [hw_i]
    exact clamp_cocoercive (isIneq i) _ _
  have hinner_dw : inner ℝ ds dw =
      μ * inner ℝ (A.adjoint ds) (z₁.fst - z₂.fst) + inner ℝ ds (z₁.snd - z₂.snd) := by
    dsimp [dw]
    rw [inner_add_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_left]
  calc μ⁻¹ * ‖ds‖ ^ 2
      ≤ μ⁻¹ * inner ℝ ds dw := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = inner ℝ (A.adjoint ds) (z₁.fst - z₂.fst) + μ⁻¹ * inner ℝ ds (z₁.snd - z₂.snd) := by
          rw [hinner_dw]; field_simp [hμ.ne']

/-- **Global Lipschitz continuity of the generalized augmented Lagrangian vector field**
`genAugLagField gradf A b μ isIneq`. -/
theorem lipschitzWith_genAugLagField {d : ℕ} {f : H → ℝ} {gradf : H → H} {L_f : ℝ}
    (hf_lip : TauCeti.HasLipschitzGrad L_f f gradf)
    (A : H →L[ℝ] EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin d))
    {μ : ℝ} (hμ : 0 < μ) (isIneq : Fin d → Bool) :
    LipschitzWith
      ⟨L_f + μ * ‖A‖ ^ 2 + 2 * ‖A‖ + 2 * μ⁻¹, by have := hf_lip.1; positivity⟩
      (genAugLagField gradf A b μ isIneq) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hds := glAux_lipschitz A b hμ isIneq z₁ z₂
  have hz_sq : ‖z₁ - z₂‖ ^ 2 = ‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd - z₂.snd‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hfst : ‖z₁.fst - z₂.fst‖ ≤ ‖z₁ - z₂‖ := by
    nlinarith [norm_nonneg (z₁ - z₂), norm_nonneg (z₁.fst - z₂.fst), sq_nonneg ‖z₁.snd - z₂.snd‖]
  have hsnd : ‖z₁.snd - z₂.snd‖ ≤ ‖z₁ - z₂‖ := by
    nlinarith [norm_nonneg (z₁ - z₂), norm_nonneg (z₁.snd - z₂.snd), sq_nonneg ‖z₁.fst - z₂.fst‖]
  have hds' : ‖glAux A b μ isIneq z₁ - glAux A b μ isIneq z₂‖ ≤
      (μ * ‖A‖ + 1) * ‖z₁ - z₂‖ := by
    calc ‖glAux A b μ isIneq z₁ - glAux A b μ isIneq z₂‖
        ≤ μ * ‖A‖ * ‖z₁.fst - z₂.fst‖ + ‖z₁.snd - z₂.snd‖ := hds
      _ ≤ μ * ‖A‖ * ‖z₁ - z₂‖ + ‖z₁ - z₂‖ := by gcongr
      _ = (μ * ‖A‖ + 1) * ‖z₁ - z₂‖ := by ring
  have h1 : ‖(genAugLagField gradf A b μ isIneq z₁ - genAugLagField gradf A b μ isIneq z₂).fst‖ ≤
      (L_f + μ * ‖A‖ ^ 2 + ‖A‖) * ‖z₁ - z₂‖ := by
    have heq : (genAugLagField gradf A b μ isIneq z₁ -
          genAugLagField gradf A b μ isIneq z₂).fst =
        -(gradf z₁.fst - gradf z₂.fst) -
          A.adjoint (glAux A b μ isIneq z₁ - glAux A b μ isIneq z₂) := by
      simp only [genAugLagField]
      change (-gradf z₁.fst - A.adjoint (glAux A b μ isIneq z₁)) -
        (-gradf z₂.fst - A.adjoint (glAux A b μ isIneq z₂)) = _
      rw [map_sub]; abel
    rw [heq]
    calc ‖-(gradf z₁.fst - gradf z₂.fst) -
            A.adjoint (glAux A b μ isIneq z₁ - glAux A b μ isIneq z₂)‖
        ≤ ‖-(gradf z₁.fst - gradf z₂.fst)‖ +
            ‖A.adjoint (glAux A b μ isIneq z₁ - glAux A b μ isIneq z₂)‖ := norm_sub_le _ _
      _ = ‖gradf z₁.fst - gradf z₂.fst‖ +
            ‖A.adjoint (glAux A b μ isIneq z₁ - glAux A b μ isIneq z₂)‖ := by rw [norm_neg]
      _ ≤ L_f * ‖z₁.fst - z₂.fst‖ + ‖A‖ * ‖glAux A b μ isIneq z₁ - glAux A b μ isIneq z₂‖ := by
            have hAadj : ‖A.adjoint (glAux A b μ isIneq z₁ - glAux A b μ isIneq z₂)‖ ≤
                ‖A‖ * ‖glAux A b μ isIneq z₁ - glAux A b μ isIneq z₂‖ := by
              simpa [LinearIsometryEquiv.norm_map] using
                (A.adjoint).le_opNorm (glAux A b μ isIneq z₁ - glAux A b μ isIneq z₂)
            exact add_le_add (hf_lip.2.2 _ _) hAadj
      _ ≤ L_f * ‖z₁ - z₂‖ + ‖A‖ * ((μ * ‖A‖ + 1) * ‖z₁ - z₂‖) := by
            have := hf_lip.1; gcongr
      _ = (L_f + μ * ‖A‖ ^ 2 + ‖A‖) * ‖z₁ - z₂‖ := by ring
  have h2 : ‖(genAugLagField gradf A b μ isIneq z₁ - genAugLagField gradf A b μ isIneq z₂).snd‖ ≤
      (‖A‖ + 2 * μ⁻¹) * ‖z₁ - z₂‖ := by
    have heq : (genAugLagField gradf A b μ isIneq z₁ -
          genAugLagField gradf A b μ isIneq z₂).snd =
        μ⁻¹ • ((glAux A b μ isIneq z₁ - glAux A b μ isIneq z₂) - (z₁.snd - z₂.snd)) := by
      simp only [genAugLagField]
      change μ⁻¹ • (glAux A b μ isIneq z₁ - z₁.snd) -
        μ⁻¹ • (glAux A b μ isIneq z₂ - z₂.snd) = _
      rw [← smul_sub]; congr 1; abel
    rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc μ⁻¹ * ‖(glAux A b μ isIneq z₁ - glAux A b μ isIneq z₂) - (z₁.snd - z₂.snd)‖
        ≤ μ⁻¹ * (‖glAux A b μ isIneq z₁ - glAux A b μ isIneq z₂‖ + ‖z₁.snd - z₂.snd‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ μ⁻¹ * ((μ * ‖A‖ + 1) * ‖z₁ - z₂‖ + ‖z₁ - z₂‖) := by gcongr
      _ = (‖A‖ + 2 * μ⁻¹) * ‖z₁ - z₂‖ := by field_simp [hμ.ne']; ring
  have hprod : ‖genAugLagField gradf A b μ isIneq z₁ - genAugLagField gradf A b μ isIneq z₂‖ ≤
      ‖(genAugLagField gradf A b μ isIneq z₁ - genAugLagField gradf A b μ isIneq z₂).fst‖ +
        ‖(genAugLagField gradf A b μ isIneq z₁ - genAugLagField gradf A b μ isIneq z₂).snd‖ := by
    have hnorm_sq :
        ‖genAugLagField gradf A b μ isIneq z₁ - genAugLagField gradf A b μ isIneq z₂‖ ^ 2 =
        ‖(genAugLagField gradf A b μ isIneq z₁ - genAugLagField gradf A b μ isIneq z₂).fst‖ ^ 2 +
          ‖(genAugLagField gradf A b μ isIneq z₁ -
            genAugLagField gradf A b μ isIneq z₂).snd‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [norm_nonneg (genAugLagField gradf A b μ isIneq z₁ -
        genAugLagField gradf A b μ isIneq z₂),
      norm_nonneg (genAugLagField gradf A b μ isIneq z₁ -
        genAugLagField gradf A b μ isIneq z₂).fst,
      norm_nonneg (genAugLagField gradf A b μ isIneq z₁ -
        genAugLagField gradf A b μ isIneq z₂).snd]
  calc ‖genAugLagField gradf A b μ isIneq z₁ - genAugLagField gradf A b μ isIneq z₂‖
      ≤ ‖(genAugLagField gradf A b μ isIneq z₁ -
            genAugLagField gradf A b μ isIneq z₂).fst‖ +
          ‖(genAugLagField gradf A b μ isIneq z₁ -
            genAugLagField gradf A b μ isIneq z₂).snd‖ := hprod
    _ ≤ (L_f + μ * ‖A‖ ^ 2 + ‖A‖) * ‖z₁ - z₂‖ +
          (‖A‖ + 2 * μ⁻¹) * ‖z₁ - z₂‖ := add_le_add h1 h2
    _ = (L_f + μ * ‖A‖ ^ 2 + 2 * ‖A‖ + 2 * μ⁻¹) * ‖z₁ - z₂‖ := by ring

private lemma gl_tilted_step {d : ℕ} {f : H → ℝ} {gradf : H → H} {μ_f L_f σ_min : ℝ}
    (hμf : 0 < μ_f) (hf_sc : StrongConvexOn Set.univ μ_f f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f gradf)
    (A : H →L[ℝ] EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin d))
    {μ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ_min) (isIneq : Fin d → Bool)
    (hA_lb : ∀ y : EuclideanSpace ℝ (Fin d), σ_min * ‖y‖ ≤ ‖A.adjoint y‖) :
    ∃ (ε k₃ : ℝ), 0 < ε ∧ ε * ‖A‖ ≤ 1 / 2 ∧ 0 < k₃ ∧
      ∀ z₁ z₂ : WithLp 2 (H × EuclideanSpace ℝ (Fin d)),
        inner ℝ (tiltOp A ε z₁ - tiltOp A ε z₂)
          (genAugLagField gradf A b μ isIneq z₁ - genAugLagField gradf A b μ isIneq z₂) ≤
          -k₃ * ‖z₁ - z₂‖ ^ 2 := by
  have hf_sm : ∀ x₁ x₂ : H, μ_f * ‖x₁ - x₂‖ ^ 2 ≤ inner ℝ (gradf x₁ - gradf x₂) (x₁ - x₂) := by
    have hgrad : ∀ x ∈ (Set.univ : Set H), HasGradientAt f (gradf x) x := fun x _ ↦
      hasGradientAt_iff_hasFDerivAt.mpr (hf_lip.2.1 x)
    have hiff := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ hgrad).mp hf_sc
    exact fun x₁ x₂ ↦ hiff x₂ (mem_univ _) x₁ (mem_univ _)
  obtain ⟨ε, k₃, hε₀, hεA, hk₃, hstep⟩ :=
    tiltedDissipative_step_bound hμf hf_lip.1 (inv_pos.mpr hμ) hσ hA_lb hf_sm hf_lip.2.2
  refine ⟨ε, k₃, hε₀, hεA, hk₃, fun z₁ z₂ ↦ ?_⟩
  have hdiff : genAugLagField gradf A b μ isIneq z₁ - genAugLagField gradf A b μ isIneq z₂ =
      WithLp.toLp 2 (-(gradf z₁.fst - gradf z₂.fst) -
          A.adjoint (glAux A b μ isIneq z₁ - glAux A b μ isIneq z₂),
        μ⁻¹ • ((glAux A b μ isIneq z₁ - glAux A b μ isIneq z₂) - (z₁.snd - z₂.snd))) := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · simp only [genAugLagField]
      change (-gradf z₁.fst - A.adjoint (glAux A b μ isIneq z₁)) -
        (-gradf z₂.fst - A.adjoint (glAux A b μ isIneq z₂)) = _
      rw [map_sub]; abel
    · simp only [genAugLagField]
      change μ⁻¹ • (glAux A b μ isIneq z₁ - z₁.snd) -
        μ⁻¹ • (glAux A b μ isIneq z₂ - z₂.snd) = _
      rw [← smul_sub]; congr 1; abel
  have hz₁ : WithLp.toLp 2 (z₁.fst, z₁.snd) = z₁ := rfl
  have hz₂ : WithLp.toLp 2 (z₂.fst, z₂.snd) = z₂ := rfl
  rw [hdiff, ← hz₁, ← hz₂]
  exact hstep z₁.fst z₂.fst z₁.snd z₂.snd (glAux A b μ isIneq z₁) (glAux A b μ isIneq z₂)
    (glAux_cocoercive A b hμ isIneq z₁ z₂)

/-- **Existence and uniqueness of the generalized augmented Lagrangian equilibrium** for any
mixed inequality/equality constraint mask `isIneq`. -/
theorem existsUnique_genAugLag_equilibrium {d : ℕ} {f : H → ℝ} {gradf : H → H} {μ_f L_f σ_min : ℝ}
    (hμf : 0 < μ_f) (hf_sc : StrongConvexOn Set.univ μ_f f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f gradf)
    (A : H →L[ℝ] EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin d))
    {μ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ_min) (isIneq : Fin d → Bool)
    (hA_lb : ∀ y : EuclideanSpace ℝ (Fin d), σ_min * ‖y‖ ≤ ‖A.adjoint y‖) :
    ∃! zStar : WithLp 2 (H × EuclideanSpace ℝ (Fin d)),
      genAugLagField gradf A b μ isIneq zStar = 0 := by
  obtain ⟨ε, k₃, hε₀, hεA, hk₃, hdiss⟩ :=
    gl_tilted_step hμf hf_sc hf_lip A b hμ hσ isIneq hA_lb
  exact (tiltedDissipative_existsUnique_and_lyapunov
    (lipschitzWith_genAugLagField hf_lip A b hμ isIneq) hε₀ hεA hk₃ hdiss).1

/-- **Quadratic Lyapunov function with Lipschitz gradient for the generalized augmented
Lagrangian primal–dual gradient flow** around its unique equilibrium `zStar`. -/
theorem genAugLagField_quadraticLyapunov {d : ℕ} {f : H → ℝ} {gradf : H → H} {μ_f L_f σ_min : ℝ}
    (hμf : 0 < μ_f) (hf_sc : StrongConvexOn Set.univ μ_f f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f gradf)
    (A : H →L[ℝ] EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin d))
    {μ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ_min) (isIneq : Fin d → Bool)
    (hA_lb : ∀ y : EuclideanSpace ℝ (Fin d), σ_min * ‖y‖ ≤ ‖A.adjoint y‖)
    {zStar : WithLp 2 (H × EuclideanSpace ℝ (Fin d))}
    (hzStar : genAugLagField gradf A b μ isIneq zStar = 0) :
    ∃ (V : WithLp 2 (H × EuclideanSpace ℝ (Fin d)) → ℝ)
      (gradV : WithLp 2 (H × EuclideanSpace ℝ (Fin d)) → WithLp 2 (H × EuclideanSpace ℝ (Fin d)))
      (L_V k₁ k₂ k₃ : ℝ),
      TauCeti.HasLipschitzGrad L_V V gradV ∧ 0 < k₁ ∧ 0 < k₂ ∧ 0 < k₃ ∧ V zStar = 0 ∧
      (∀ z : WithLp 2 (H × EuclideanSpace ℝ (Fin d)),
        k₁ * ‖z - zStar‖ ^ 2 ≤ V z ∧ V z ≤ k₂ * ‖z - zStar‖ ^ 2) ∧
      (∀ z : WithLp 2 (H × EuclideanSpace ℝ (Fin d)),
        inner ℝ (gradV z) (genAugLagField gradf A b μ isIneq z) ≤ -k₃ * ‖z - zStar‖ ^ 2) := by
  obtain ⟨ε, k₃, hε₀, hεA, hk₃, hdiss⟩ :=
    gl_tilted_step hμf hf_sc hf_lip A b hμ hσ isIneq hA_lb
  obtain ⟨_, hlyap⟩ :=
    tiltedDissipative_existsUnique_and_lyapunov
      (lipschitzWith_genAugLagField hf_lip A b hμ isIneq) hε₀ hεA hk₃ hdiss
  obtain ⟨V, gradV, L_V, k₁, k₂, hV_lip, hk₁, hk₂, hV0, hbounds, hdec⟩ := hlyap zStar hzStar
  exact ⟨V, gradV, L_V, k₁, k₂, k₃, hV_lip, hk₁, hk₂, hk₃, hV0, hbounds, hdec⟩

/-- **Positive orthant invariance of dual variables** along any global forward trajectory of
$\dot{z} = \sigma(z) F_{\mathrm{GL}}(z)$ for inequality constraints (`isIneq = fun _ ↦ true`)
under any continuous nonnegative time-scaling $\sigma(z) \ge 0$. -/
theorem genAugLag_dual_nonneg_of_scaled_flow {d : ℕ} (gradf : H → H)
    (A : H →L[ℝ] EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin d))
    {μ : ℝ} (hμ : 0 < μ)
    {σ : WithLp 2 (H × EuclideanSpace ℝ (Fin d)) → ℝ}
    (hσ_cont : Continuous σ) (hσ_nn : ∀ w, 0 ≤ σ w)
    {z : ℝ → WithLp 2 (H × EuclideanSpace ℝ (Fin d))}
    (hz : ODE.IsGlobalForwardODESol
      (fun w ↦ σ w • genAugLagField gradf A b μ (fun _ ↦ true) w) Set.univ (z 0) z)
    (hy₀ : ∀ i : Fin d, 0 ≤ (z 0).snd i)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    0 ≤ (z t).snd i := by
  let z_ext : ℝ → WithLp 2 (H × EuclideanSpace ℝ (Fin d)) := fun s ↦ z (max s 0)
  have hz_ext_cont : Continuous z_ext :=
    hz.continuousOn.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  let q : ℝ → ℝ := fun s ↦ μ⁻¹ * σ (z_ext s)
  have hq_cont : Continuous q := continuous_const.mul (hσ_cont.comp hz_ext_cont)
  let I : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, q r
  have hI_deriv : ∀ s : ℝ, HasDerivAt I (q s) s := fun s ↦
    (hq_cont.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hI0 : I 0 = 0 := intervalIntegral.integral_same
  let coord : WithLp 2 (H × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp (WithLp.sndL 2 ℝ H (EuclideanSpace ℝ (Fin d)))
  have hy_deriv : ∀ s ≥ (0 : ℝ), HasDerivWithinAt (fun r ↦ (z r).snd i)
      (q s * (max (μ * ((A (z s).fst - b) i) + (z s).snd i) 0 - (z s).snd i)) (Ici s) s :=
    fun s hs ↦ by
      have hd := (coord.hasFDerivAt.comp_hasDerivWithinAt s (hz.2.2 s hs)).mono
        (Ici_subset_Ici.mpr hs)
      have hval : coord (σ (z s) • genAugLagField gradf A b μ (fun _ ↦ true) (z s)) =
          q s * (max (μ * ((A (z s).fst - b) i) + (z s).snd i) 0 - (z s).snd i) := by
        have hzs : z_ext s = z s := by dsimp [z_ext]; rw [max_eq_left hs]
        dsimp [coord, genAugLagField, q]
        rw [hzs]
        change σ (z s) * (μ⁻¹ * (max (μ * ((A (z s).fst - b) i) + (z s).snd i) 0 - (z s).snd i)) = _
        simp only [PiLp.sub_apply]
        ring
      rwa [hval] at hd
  have hI_cont : Continuous I :=
    continuous_iff_continuousAt.mpr fun s ↦ (hI_deriv s).continuousAt
  let φ : ℝ → ℝ := fun s ↦ Real.exp (I s) * (z s).snd i
  have hφ_cont : ContinuousOn φ (Ici 0) :=
    (Real.continuous_exp.comp hI_cont).continuousOn.mul
      (coord.continuous.comp_continuousOn hz.continuousOn)
  have hφ_deriv : ∀ s ≥ (0 : ℝ), HasDerivWithinAt φ
      (q s * Real.exp (I s) * max (μ * ((A (z s).fst - b) i) + (z s).snd i) 0) (Ici s) s :=
    fun s hs ↦ by
      have h1 := ((hI_deriv s).exp.hasDerivWithinAt).mul (hy_deriv s hs)
      refine h1.congr_deriv ?_
      ring
  have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    (V := fun s ↦ -φ s)
    (V' := fun s ↦ -(q s * Real.exp (I s) * max (μ * ((A (z s).fst - b) i) + (z s).snd i) 0))
    (a := 0) (b := t) (lam := 0)
    (hφ_cont.neg.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hφ_deriv s hs.1).neg)
    (fun s hs ↦ by
      have hq_nn : 0 ≤ q s := mul_nonneg (by positivity) (hσ_nn (z_ext s))
      have hmax_nn : 0 ≤ max (μ * ((A (z s).fst - b) i) + (z s).snd i) 0 := le_max_right _ _
      simp only [zero_mul, neg_zero]
      exact neg_nonpos.mpr (by positivity))
    ⟨ht, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hcomp
  have hφ0 : 0 ≤ φ 0 := by
    dsimp [φ]; rw [hI0, Real.exp_zero, one_mul]; exact hy₀ i
  have hφt : φ 0 ≤ φ t := by linarith
  have hexp_pos : 0 < Real.exp (I t) := Real.exp_pos _
  have hmul_nn : 0 ≤ Real.exp (I t) * (z t).snd i := hφ0.trans hφt
  exact nonneg_of_mul_nonneg_right hmul_nn hexp_pos

end GeneralizedAugmentedLagrangian

/-! ### 4. Active Quadratic Witness -/

section Witness

/-- **Active quadratic witness** for `proxAugLagField`: on $H_1 = H_2 = \mathbb{R}$ with
$f(x) = \frac{1}{2}x^2$, $g \equiv 0$, $T = \mathrm{id}_{\mathbb{R}}$, and $\mu = 1$, the unique
equilibrium is $0$ and $V(x, y) = \frac{1}{2}(x^2 + y^2) + \frac{1}{4}xy$ has
$(5/4)$-Lipschitz gradient $\nabla V(x, y) = (x + \frac{1}{4}y, y + \frac{1}{4}x)$ and satisfies
$V(0) = 0$, $\frac{3}{8}\|z\|^2 \le V(z) \le \frac{5}{8}\|z\|^2$, and
$\langle \nabla V(z), F_{\mathrm{PAL}}(z) \rangle \le -\frac{3}{4}\|z\|^2$. -/
theorem proxAugLag_quadratic_witness :
    let gradf : ℝ → ℝ := id
    let g : ℝ → EReal := fun _ ↦ (0 : EReal)
    let T : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let μ : ℝ≥0 := 1
    let V : WithLp 2 (ℝ × ℝ) → ℝ :=
      fun z ↦ (1 / 2) * ‖z‖ ^ 2 + (1 / 4) * (z.fst * z.snd)
    let gradV : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) :=
      fun z ↦ WithLp.toLp 2 (z.fst + (1 / 4) * z.snd, z.snd + (1 / 4) * z.fst)
    (∀ z : WithLp 2 (ℝ × ℝ), proxAugLagField gradf g T μ z = 0 ↔ z = 0) ∧
      TauCeti.HasLipschitzGrad (5 / 4) V gradV ∧
      V 0 = 0 ∧
      (∀ z : WithLp 2 (ℝ × ℝ),
        (3 / 8) * ‖z‖ ^ 2 ≤ V z ∧ V z ≤ (5 / 8) * ‖z‖ ^ 2) ∧
      (∀ z : WithLp 2 (ℝ × ℝ),
        inner ℝ (gradV z) (proxAugLagField gradf g T μ z) ≤ -(3 / 4) * ‖z‖ ^ 2) := by
  dsimp only
  let g₀ : ℝ → ℝ := fun _ ↦ (0 : ℝ)
  have hg₀_prop : TauCeti.IsProper (fun x : ℝ ↦ (g₀ x : EReal)) := TauCeti.isProper_coe g₀
  have hg₀_conv : Convex ℝ {p : ℝ × ℝ | (g₀ p.1 : EReal) ≤ p.2} := by
    simpa [g₀] using convex_halfSpace_ge (LinearMap.snd ℝ ℝ ℝ).isLinear (0 : ℝ)
  have hg₀_lsc : LowerSemicontinuous (fun x : ℝ ↦ (g₀ x : EReal)) :=
    (continuous_const : Continuous (fun _ : ℝ ↦ (0 : EReal))).lowerSemicontinuous
  have hprox : ∀ v : ℝ, TauCeti.proximalMap (fun _ : ℝ ↦ (0 : EReal)) (1 : ℝ≥0) v = v := fun v ↦ by
    symm
    refine (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
      hg₀_prop hg₀_conv hg₀_lsc zero_lt_one).mpr ?_
    refine (TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential
      hg₀_prop hg₀_conv zero_lt_one).mpr ?_
    rw [sub_self, smul_zero]
    exact (TauCeti.zero_mem_subdifferential_iff_forall_le
      (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) hg₀_prop v).mpr fun (_ : ℝ) ↦ le_rfl
  have hfield : ∀ z : WithLp 2 (ℝ × ℝ),
      proxAugLagField id (fun _ : ℝ ↦ (0 : EReal)) (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ≥0) z =
        WithLp.toLp 2 (-z.fst, -z.snd) := fun z ↦ by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change -id z.fst - (ContinuousLinearMap.id ℝ ℝ).adjoint
        ((1 : ℝ≥0).1⁻¹ • ((ContinuousLinearMap.id ℝ ℝ) z.fst + (1 : ℝ≥0).1 • z.snd -
          TauCeti.proximalMap (fun _ : ℝ ↦ (0 : EReal)) (1 : ℝ≥0)
            ((ContinuousLinearMap.id ℝ ℝ) z.fst + (1 : ℝ≥0).1 • z.snd))) = -z.fst
      rw [hprox]; simp
    · change (1 : ℝ≥0).1 •
        ((1 : ℝ≥0).1⁻¹ • ((ContinuousLinearMap.id ℝ ℝ) z.fst + (1 : ℝ≥0).1 • z.snd -
          TauCeti.proximalMap (fun _ : ℝ ↦ (0 : EReal)) (1 : ℝ≥0)
            ((ContinuousLinearMap.id ℝ ℝ) z.fst + (1 : ℝ≥0).1 • z.snd)) - z.snd) = -z.snd
      rw [hprox]; simp
  have hlip : TauCeti.HasLipschitzGrad (5 / 4)
      (fun z : WithLp 2 (ℝ × ℝ) ↦ (1 / 2) * ‖z‖ ^ 2 + (1 / 4) * (z.fst * z.snd))
      (fun z : WithLp 2 (ℝ × ℝ) ↦
        WithLp.toLp 2 (z.fst + (1 / 4) * z.snd, z.snd + (1 / 4) * z.fst)) := by
    have h0 := hasLipschitzGrad_tiltQuad_shift (T := ContinuousLinearMap.id ℝ ℝ)
      (ε := (1 / 4 : ℝ)) (by norm_num) (0 : WithLp 2 (ℝ × ℝ))
    have hL : (1 : ℝ) + (1 / 4 : ℝ) * ‖ContinuousLinearMap.id ℝ ℝ‖ = 5 / 4 := by
      rw [ContinuousLinearMap.norm_id]; norm_num
    have hV : (fun z : WithLp 2 (ℝ × ℝ) ↦
          tiltQuad (ContinuousLinearMap.id ℝ ℝ) (1 / 4) (z - 0)) =
        fun z : WithLp 2 (ℝ × ℝ) ↦ (1 / 2) * ‖z‖ ^ 2 + (1 / 4) * (z.fst * z.snd) := by
      funext z
      simp [tiltQuad, mul_comm]
    have hgradV : (fun z : WithLp 2 (ℝ × ℝ) ↦
          tiltOp (ContinuousLinearMap.id ℝ ℝ) (1 / 4) (z - 0)) =
        fun z : WithLp 2 (ℝ × ℝ) ↦
          WithLp.toLp 2 (z.fst + (1 / 4) * z.snd, z.snd + (1 / 4) * z.fst) := by
      funext z
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
        simp [tiltOp, ContinuousLinearMap.adjoint_id]
    rwa [hL, hV, hgradV] at h0
  refine ⟨fun z ↦ ?_, hlip, by simp, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [hfield]
    constructor
    · intro hz
      have h1 : -z.fst = 0 := congrArg WithLp.fst hz
      have h2 : -z.snd = 0 := congrArg WithLp.snd hz
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · exact neg_eq_zero.mp h1
      · exact neg_eq_zero.mp h2
    · rintro rfl
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp
  · have hnorm_sq : ‖z‖ ^ 2 = z.fst ^ 2 + z.snd ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp
    rw [hnorm_sq]
    constructor <;> nlinarith [sq_nonneg (z.fst - z.snd), sq_nonneg (z.fst + z.snd)]
  · rw [hfield, WithLp.prod_inner_apply]
    have hnorm_sq : ‖z‖ ^ 2 = z.fst ^ 2 + z.snd ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp
    rw [hnorm_sq]
    simp only [RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (z.fst + z.snd)]

end Witness

end Optimization
