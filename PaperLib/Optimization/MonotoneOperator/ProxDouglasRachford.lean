module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.GameTheory.VariationalInequality

import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Proximal Douglas–Rachford Splitting and Minimal Displacement Theory

Standard and relaxed proximal Douglas–Rachford splitting operators for proper convex lower
semicontinuous extended-real functionals on real Hilbert spaces, reflected-proximal
nonexpansiveness and Fejér-type descent inequalities, Karush–Kuhn–Tucker fixed-point
characterizations, finite-dimensional convergence under exact and summable-error iterations, and
minimal displacement vectors with strong hyperplane separation.

## Main declarations

- Proximal Douglas–Rachford operators: `MonotoneOperator.proxDouglasRachfordOp`,
  `MonotoneOperator.proxDouglasRachfordOp_def`, `MonotoneOperator.proxDouglasRachfordOp_apply`,
  `MonotoneOperator.sub_proxDouglasRachfordOp_eq_sub`,
  `MonotoneOperator.relaxedProxDouglasRachfordOp`,
  `MonotoneOperator.relaxedProxDouglasRachfordOp_def`,
  `MonotoneOperator.relaxedProxDouglasRachfordOp_apply`,
  `MonotoneOperator.relaxedProxDouglasRachfordOp_one`,
  `MonotoneOperator.relaxedProxDouglasRachfordOp_eq_add_smul_sub`,
  `MonotoneOperator.sub_relaxedProxDouglasRachfordOp_eq_smul`.
- Nonexpansiveness & Fejér descent inequalities:
  `MonotoneOperator.lipschitzWith_one_two_smul_proximalMap_sub_id`,
  `MonotoneOperator.norm_relaxedProxDouglasRachfordOp_sub_sq_add_le`,
  `MonotoneOperator.norm_proxDouglasRachfordOp_sub_sq_add_le`,
  `MonotoneOperator.lipschitzWith_one_proxDouglasRachfordOp`,
  `MonotoneOperator.lipschitzWith_one_relaxedProxDouglasRachfordOp`,
  `MonotoneOperator.norm_relaxedProxDouglasRachfordOp_sub_fixedPt_sq_add_le`.
- Fixed points & KKT optimality: `MonotoneOperator.isMinOn_add_of_subdifferential_pair`,
  `MonotoneOperator.mem_fixedPoints_proxDouglasRachfordOp_iff`,
  `MonotoneOperator.fixedPoints_relaxedProxDouglasRachfordOp`,
  `MonotoneOperator.mem_fixedPoints_proxDouglasRachfordOp_of_subdifferential_pair`.
- Finite-dimensional convergence: `MonotoneOperator.tendsto_inexact_relaxedProxDouglasRachford`,
  `MonotoneOperator.tendsto_relaxedProxDouglasRachford`,
  `MonotoneOperator.tendsto_proxDouglasRachford_iterate`.
- Minimal displacement & strong separation: `MonotoneOperator.isClosed_sub_of_isCompact_isClosed`,
  `MonotoneOperator.minimalDisplacementVec`, `MonotoneOperator.minimalDisplacementVec_def`,
  `MonotoneOperator.minimalDisplacementVec_mem_sub`,
  `MonotoneOperator.minimalDisplacementVec_eq_zero_iff`,
  `MonotoneOperator.norm_sq_le_inner_minimalDisplacementVec_sub`,
  `MonotoneOperator.norm_minimalDisplacementVec_le_norm_sub`,
  `MonotoneOperator.strongly_separating_hyperplane_of_disjoint`.
-/

public section

noncomputable section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal Pointwise

namespace MonotoneOperator

/-! ### Proximal Douglas–Rachford Operators -/

section OperatorDefs

/-- The proximal Douglas–Rachford operator
$T_{\mathrm{DR}}^{f,g,\sigma}(w) = w + \mathrm{prox}_{\sigma g}(2\,\mathrm{prox}_{\sigma f}(w) - w)
- \mathrm{prox}_{\sigma f}(w)$ for $f, g : H \to \overline{\mathbb{R}}$,
$\sigma \in \mathbb{R}_{\ge 0}$. -/
@[expose] def proxDouglasRachfordOp {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    (f g : H → EReal) (σ : ℝ≥0) (w : H) : H :=
  let d := TauCeti.proximalMap f σ w
  let z := TauCeti.proximalMap g σ ((2 : ℝ) • d - w)
  w + (z - d)

/-- Definitional unfolding of `MonotoneOperator.proxDouglasRachfordOp`. -/
theorem proxDouglasRachfordOp_def {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    (f g : H → EReal) (σ : ℝ≥0) :
    proxDouglasRachfordOp f g σ = fun w ↦
      let d := TauCeti.proximalMap f σ w
      let z := TauCeti.proximalMap g σ ((2 : ℝ) • d - w)
      w + (z - d) := rfl

/-- Pointwise evaluation of `MonotoneOperator.proxDouglasRachfordOp`. -/
@[simp, grind =]
theorem proxDouglasRachfordOp_apply {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    (f g : H → EReal) (σ : ℝ≥0) (w : H) :
    proxDouglasRachfordOp f g σ w =
      w + (TauCeti.proximalMap g σ ((2 : ℝ) • TauCeti.proximalMap f σ w - w) -
        TauCeti.proximalMap f σ w) := rfl

/-- Step-residual identity
$w - T_{\mathrm{DR}}^{f,g,\sigma}(w) = \mathrm{prox}_{\sigma f}(w) -
\mathrm{prox}_{\sigma g}(2\,\mathrm{prox}_{\sigma f}(w) - w)$. -/
theorem sub_proxDouglasRachfordOp_eq_sub {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    (f g : H → EReal) (σ : ℝ≥0) (w : H) :
    w - proxDouglasRachfordOp f g σ w =
      TauCeti.proximalMap f σ w -
        TauCeti.proximalMap g σ ((2 : ℝ) • TauCeti.proximalMap f σ w - w) := by
  simp only [proxDouglasRachfordOp_apply]
  abel

/-- The relaxed proximal Douglas–Rachford operator
$T_{\mathrm{DR},\omega}^{f,g,\sigma}(w) = (1 - \omega) w + \omega T_{\mathrm{DR}}^{f,g,\sigma}(w)$.
-/
@[expose] def relaxedProxDouglasRachfordOp {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    (f g : H → EReal) (σ : ℝ≥0) (ω : ℝ) (w : H) : H :=
  (1 - ω) • w + ω • proxDouglasRachfordOp f g σ w

/-- Definitional unfolding of `MonotoneOperator.relaxedProxDouglasRachfordOp`. -/
theorem relaxedProxDouglasRachfordOp_def {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    (f g : H → EReal) (σ : ℝ≥0) (ω : ℝ) :
    relaxedProxDouglasRachfordOp f g σ ω =
      fun w ↦ (1 - ω) • w + ω • proxDouglasRachfordOp f g σ w := rfl

/-- Pointwise evaluation of `MonotoneOperator.relaxedProxDouglasRachfordOp`. -/
@[simp, grind =]
theorem relaxedProxDouglasRachfordOp_apply {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    (f g : H → EReal) (σ : ℝ≥0) (ω : ℝ) (w : H) :
    relaxedProxDouglasRachfordOp f g σ ω w =
      (1 - ω) • w + ω • proxDouglasRachfordOp f g σ w := rfl

/-- Unit relaxation $\omega = 1$ recovers `proxDouglasRachfordOp`. -/
@[simp]
theorem relaxedProxDouglasRachfordOp_one {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    (f g : H → EReal) (σ : ℝ≥0) :
    relaxedProxDouglasRachfordOp f g σ 1 = proxDouglasRachfordOp f g σ := by
  funext w; simp [relaxedProxDouglasRachfordOp_apply]

/-- Shadow-difference form of `relaxedProxDouglasRachfordOp`. -/
theorem relaxedProxDouglasRachfordOp_eq_add_smul_sub {H : Type*} [NormedAddCommGroup H]
    [Module ℝ H] (f g : H → EReal) (σ : ℝ≥0) (ω : ℝ) (w : H) :
    relaxedProxDouglasRachfordOp f g σ ω w =
      w + ω • (TauCeti.proximalMap g σ ((2 : ℝ) • TauCeti.proximalMap f σ w - w) -
        TauCeti.proximalMap f σ w) := by
  simp only [relaxedProxDouglasRachfordOp_apply, proxDouglasRachfordOp_apply]
  module

/-- Identity relating `w - T_ω w` and `w - T_1 w`. -/
theorem sub_relaxedProxDouglasRachfordOp_eq_smul {H : Type*} [NormedAddCommGroup H]
    [Module ℝ H] (f g : H → EReal) (σ : ℝ≥0) (ω : ℝ) (w : H) :
    w - relaxedProxDouglasRachfordOp f g σ ω w =
      ω • (w - proxDouglasRachfordOp f g σ w) := by
  simp only [relaxedProxDouglasRachfordOp_apply]
  module

end OperatorDefs

/-! ### Nonexpansiveness and Fejér-Type Descent Inequalities -/

section OperatorProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The reflected proximal operator $R_{\tau \varphi}(x) = 2\,\mathrm{prox}_{\tau\varphi}(x) - x$
is nonexpansive (`LipschitzWith 1`) for any proper, epigraph-convex, lower semicontinuous
functional $\varphi : H \to \overline{\mathbb{R}}$ and $\tau > 0$. -/
theorem lipschitzWith_one_two_smul_proximalMap_sub_id {φ : H → EReal}
    (hφ_prop : TauCeti.IsProper φ)
    (hφ_conv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hφ_lsc : LowerSemicontinuous φ)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    LipschitzWith 1 (fun x ↦ (2 : ℝ) • TauCeti.proximalMap φ τ x - x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hfirm := TauCeti.norm_proximalMap_sub_sq_add_norm_sub_sq_le hφ_prop hφ_conv hφ_lsc hτ x y
  set u : H := TauCeti.proximalMap φ τ x - TauCeti.proximalMap φ τ y
  set v : H := (x - TauCeti.proximalMap φ τ x) - (y - TauCeti.proximalMap φ τ y)
  have huv_add : u + v = x - y := by dsimp only [u, v]; abel
  have huv_sub :
      u - v =
        ((2 : ℝ) • TauCeti.proximalMap φ τ x - x) -
          ((2 : ℝ) • TauCeti.proximalMap φ τ y - y) := by
    dsimp only [u, v]
    module
  have hsq : ‖u - v‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have h1 := norm_add_sq_real u v
    have h2 := norm_sub_sq_real u v
    rw [huv_add] at h1
    linarith
  rw [← huv_sub]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

section ProximalOperatorProperties

variable {f g : H → EReal}
  (hf_prop : TauCeti.IsProper f)
  (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
  (hg_prop : TauCeti.IsProper g)
  (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
  {σ : ℝ≥0} (hσ : 0 < σ)

include hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hσ

/-- Two-point Fejér-type inequality for `relaxedProxDouglasRachfordOp` with $\omega \in (0, 2)$. -/
theorem norm_relaxedProxDouglasRachfordOp_sub_sq_add_le {ω : ℝ} (hω0 : 0 < ω) (_hω2 : ω < 2)
    (x y : H) :
    ‖relaxedProxDouglasRachfordOp f g σ ω x - relaxedProxDouglasRachfordOp f g σ ω y‖ ^ 2 +
        ω * (2 - ω) *
          ‖(x - proxDouglasRachfordOp f g σ x) - (y - proxDouglasRachfordOp f g σ y)‖ ^ 2 ≤
      ‖x - y‖ ^ 2 := by
  let Rf : H → H := fun w ↦ (2 : ℝ) • TauCeti.proximalMap f σ w - w
  let Rg : H → H := fun w ↦ (2 : ℝ) • TauCeti.proximalMap g σ w - w
  let R : H → H := Rg ∘ Rf
  have hRf_lip : LipschitzWith 1 Rf :=
    lipschitzWith_one_two_smul_proximalMap_sub_id hf_prop hf_conv hf_lsc hσ
  have hRg_lip : LipschitzWith 1 Rg :=
    lipschitzWith_one_two_smul_proximalMap_sub_id hg_prop hg_conv hg_lsc hσ
  have hR_lip : LipschitzWith 1 R := by
    simpa using hRg_lip.comp hRf_lip
  have hR_norm_sq : ‖R x - R y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have hdist : ‖R x - R y‖ ≤ ‖x - y‖ := by
      simpa [dist_eq_norm] using hR_lip.dist_le_mul x y
    nlinarith [norm_nonneg (R x - R y), norm_nonneg (x - y)]
  have havg_eq : ∀ w : H,
      krasnoselskiiAvg (ω / 2) R w = relaxedProxDouglasRachfordOp f g σ ω w := by
    intro w
    rw [krasnoselskiiAvg_apply, relaxedProxDouglasRachfordOp_eq_add_smul_sub]
    dsimp only [R, Function.comp_apply, Rg, Rf]
    module
  have hres_eq :
      (x - y) - (R x - R y) =
        (2 : ℝ) • ((x - proxDouglasRachfordOp f g σ x) - (y - proxDouglasRachfordOp f g σ y)) := by
    rw [sub_proxDouglasRachfordOp_eq_sub, sub_proxDouglasRachfordOp_eq_sub]
    dsimp only [R, Function.comp_apply, Rg, Rf]
    module
  have hid := norm_krasnoselskiiAvg_sub_sq (ω / 2) R x y
  rw [havg_eq x, havg_eq y, hres_eq, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow] at hid
  have hwt : 0 ≤ ω / 2 := by linarith
  nlinarith

/-- Two-point firm nonexpansiveness inequality for `proxDouglasRachfordOp`:
$\|T_1 x - T_1 y\|^2 + \|(x - T_1 x) - (y - T_1 y)\|^2 \le \|x - y\|^2$. -/
theorem norm_proxDouglasRachfordOp_sub_sq_add_le (x y : H) :
    ‖proxDouglasRachfordOp f g σ x - proxDouglasRachfordOp f g σ y‖ ^ 2 +
        ‖(x - proxDouglasRachfordOp f g σ x) - (y - proxDouglasRachfordOp f g σ y)‖ ^ 2 ≤
      ‖x - y‖ ^ 2 := by
  have h := norm_relaxedProxDouglasRachfordOp_sub_sq_add_le
    hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hσ zero_lt_one one_lt_two x y
  rw [relaxedProxDouglasRachfordOp_one] at h
  linarith

/-- `proxDouglasRachfordOp f g σ` is nonexpansive (`LipschitzWith 1`). -/
theorem lipschitzWith_one_proxDouglasRachfordOp :
    LipschitzWith 1 (proxDouglasRachfordOp f g σ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have h := norm_proxDouglasRachfordOp_sub_sq_add_le
    hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hσ x y
  exact (abs_le_of_sq_le_sq'
    (by nlinarith [sq_nonneg ‖(x - proxDouglasRachfordOp f g σ x) -
      (y - proxDouglasRachfordOp f g σ y)‖])
    (norm_nonneg _)).2

/-- For $\omega \in (0, 2)$, `relaxedProxDouglasRachfordOp f g σ ω` is nonexpansive
(`LipschitzWith 1`). -/
theorem lipschitzWith_one_relaxedProxDouglasRachfordOp {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) :
    LipschitzWith 1 (relaxedProxDouglasRachfordOp f g σ ω) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have h := norm_relaxedProxDouglasRachfordOp_sub_sq_add_le
    hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hσ hω0 hω2 x y
  have hnn : 0 ≤ ω * (2 - ω) := mul_nonneg hω0.le (by linarith)
  exact (abs_le_of_sq_le_sq'
    (by nlinarith [sq_nonneg ‖(x - proxDouglasRachfordOp f g σ x) -
      (y - proxDouglasRachfordOp f g σ y)‖])
    (norm_nonneg _)).2

/-- Fejér descent inequality at any fixed point
$w^\star \in \mathrm{Fix}(T_{\mathrm{DR}}^{f,g,\sigma})$:
$\|T_\omega w - w^\star\|^2 + \omega(2 - \omega)\|w - T_1 w\|^2 \le \|w - w^\star\|^2$. -/
theorem norm_relaxedProxDouglasRachfordOp_sub_fixedPt_sq_add_le {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2)
    {wStar : H} (hwStar : wStar ∈ Function.fixedPoints (proxDouglasRachfordOp f g σ)) (w : H) :
    ‖relaxedProxDouglasRachfordOp f g σ ω w - wStar‖ ^ 2 +
        ω * (2 - ω) * ‖w - proxDouglasRachfordOp f g σ w‖ ^ 2 ≤
      ‖w - wStar‖ ^ 2 := by
  have hfix1 : proxDouglasRachfordOp f g σ wStar = wStar := hwStar
  have hfixw : relaxedProxDouglasRachfordOp f g σ ω wStar = wStar := by
    rw [relaxedProxDouglasRachfordOp_apply, hfix1]
    module
  have h := norm_relaxedProxDouglasRachfordOp_sub_sq_add_le
    hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hσ hω0 hω2 w wStar
  rw [hfixw, hfix1, sub_self, sub_zero] at h
  exact h

end ProximalOperatorProperties

end OperatorProperties

/-! ### Fixed-Point and Karush–Kuhn–Tucker Characterization -/

section FixedPointsAndKKT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Any KKT primal-dual pair $(d^\star, \nu^\star)$ with $\nu^\star \in \partial f(d^\star)$ and
$-\nu^\star \in \partial g(d^\star)$ for proper $f, g$ yields a global minimizer $d^\star$ of
$f + g$ on $H$. -/
theorem isMinOn_add_of_subdifferential_pair {f g : H → EReal}
    (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g) {dStar νStar : H}
    (hsub_f : νStar ∈ TauCeti.subdifferential (innerₗ H) f dStar)
    (hsub_g : -νStar ∈ TauCeti.subdifferential (innerₗ H) g dStar) :
    IsMinOn (fun x ↦ f x + g x) Set.univ dStar := by
  rw [isMinOn_univ_iff]
  intro x
  rcases eq_or_ne (f x) ⊤ with hfx | hfx
  · rw [hfx, EReal.top_add_of_ne_bot (hg.ne_bot x)]; exact le_top
  rcases eq_or_ne (g x) ⊤ with hgx | hgx
  · rw [hgx, EReal.add_top_of_ne_bot (hf.ne_bot x)]; exact le_top
  have hfd_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hsub_f
  have hgd_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hsub_g
  have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub_f hfx
  have h2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub_g hgx
  rw [innerₗ_apply_apply, inner_neg_right] at h2
  rw [innerₗ_apply_apply] at h1
  rw [← EReal.coe_toReal hfd_top (hf.ne_bot dStar), ← EReal.coe_toReal hgd_top (hg.ne_bot dStar),
    ← EReal.coe_toReal hfx (hf.ne_bot x), ← EReal.coe_toReal hgx (hg.ne_bot x),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- **Fixed-point / KKT characterization of proximal Douglas–Rachford splitting**: for proper,
epigraph-convex, lower semicontinuous $f, g : H \to \overline{\mathbb{R}}$ and $\sigma > 0$,
$w$ is a fixed point of `proxDouglasRachfordOp f g σ` if and only if
$d^\star = \mathrm{prox}_{\sigma f}(w)$ and $\nu^\star = \sigma^{-1}(w - d^\star)$ satisfy
$\nu^\star \in \partial f(d^\star)$ and $-\nu^\star \in \partial g(d^\star)$. -/
theorem mem_fixedPoints_proxDouglasRachfordOp_iff {f g : H → EReal}
    (hf_prop : TauCeti.IsProper f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {σ : ℝ≥0} (hσ : 0 < σ) (w : H) :
    w ∈ Function.fixedPoints (proxDouglasRachfordOp f g σ) ↔
      ∃ dStar νStar, dStar = TauCeti.proximalMap f σ w ∧
        νStar = (σ : ℝ)⁻¹ • (w - dStar) ∧
        νStar ∈ TauCeti.subdifferential (innerₗ H) f dStar ∧
        -νStar ∈ TauCeti.subdifferential (innerₗ H) g dStar := by
  have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  have hd_sub : (σ : ℝ)⁻¹ • (w - TauCeti.proximalMap f σ w) ∈
      TauCeti.subdifferential (innerₗ H) f (TauCeti.proximalMap f σ w) :=
    (TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hf_prop hf_conv hσ).mp
      (TauCeti.proximalMap_mem_moreauYosidaResolvent hf_prop hf_conv hf_lsc hσ w)
  constructor
  · intro hw
    change proxDouglasRachfordOp f g σ w = w at hw
    set d := TauCeti.proximalMap f σ w
    set z := TauCeti.proximalMap g σ ((2 : ℝ) • d - w)
    have hzd : z = d := by
      have hsub : z - d = 0 := by
        have h1 : w + (z - d) = w := hw
        exact add_left_cancel (h1.trans (add_zero w).symm)
      exact sub_eq_zero.mp hsub
    refine ⟨d, (σ : ℝ)⁻¹ • (w - d), rfl, rfl, hd_sub, ?_⟩
    have hz_sub : (σ : ℝ)⁻¹ • (((2 : ℝ) • d - w) - z) ∈
        TauCeti.subdifferential (innerₗ H) g z :=
      (TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hg_prop hg_conv hσ).mp
        (TauCeti.proximalMap_mem_moreauYosidaResolvent hg_prop hg_conv hg_lsc hσ _)
    rw [hzd] at hz_sub
    have heq : (σ : ℝ)⁻¹ • (((2 : ℝ) • d - w) - d) = -((σ : ℝ)⁻¹ • (w - d)) := by
      rw [← smul_neg]; congr 1; module
    rwa [heq] at hz_sub
  · rintro ⟨dStar, νStar, hd_eq, hν_eq, _, hsub_g⟩
    change proxDouglasRachfordOp f g σ w = w
    rw [proxDouglasRachfordOp_apply, ← hd_eq]
    have hz_eq : dStar = TauCeti.proximalMap g σ ((2 : ℝ) • dStar - w) := by
      rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hg_prop hg_conv hg_lsc hσ,
        TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hg_prop hg_conv hσ]
      have heq : (σ : ℝ)⁻¹ • (((2 : ℝ) • dStar - w) - dStar) = -νStar := by
        rw [hν_eq, ← smul_neg]; congr 1; module
      rwa [heq]
    rw [← hz_eq, sub_self, add_zero]

omit [CompleteSpace H] in
/-- For nonzero relaxation $\omega \ne 0$, fixed points of `relaxedProxDouglasRachfordOp f g σ ω`
coincide with fixed points of `proxDouglasRachfordOp f g σ`. -/
theorem fixedPoints_relaxedProxDouglasRachfordOp {f g : H → EReal} (σ : ℝ≥0) {ω : ℝ} (hω : ω ≠ 0) :
    Function.fixedPoints (relaxedProxDouglasRachfordOp f g σ ω) =
      Function.fixedPoints (proxDouglasRachfordOp f g σ) := by
  ext w
  simp only [Function.mem_fixedPoints_iff, relaxedProxDouglasRachfordOp_apply]
  constructor
  · intro hw
    have hzero : ω • (proxDouglasRachfordOp f g σ w - w) = 0 := by
      have : w + ω • (proxDouglasRachfordOp f g σ w - w) = w := by
        calc w + ω • (proxDouglasRachfordOp f g σ w - w)
            = (1 - ω) • w + ω • proxDouglasRachfordOp f g σ w := by module
          _ = w := hw
      exact add_left_cancel (this.trans (add_zero w).symm)
    exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left hω)
  · intro hw
    rw [hw]
    module

/-- Every KKT pair $(d^\star, \nu^\star)$ generates a fixed point
$w^\star = d^\star + \sigma \nu^\star \in \mathrm{Fix}(T_{\mathrm{DR}}^{f,g,\sigma})$. -/
theorem mem_fixedPoints_proxDouglasRachfordOp_of_subdifferential_pair {f g : H → EReal}
    (hf_prop : TauCeti.IsProper f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {σ : ℝ≥0} (hσ : 0 < σ) {dStar νStar : H}
    (hsub_f : νStar ∈ TauCeti.subdifferential (innerₗ H) f dStar)
    (hsub_g : -νStar ∈ TauCeti.subdifferential (innerₗ H) g dStar) :
    dStar + (σ : ℝ) • νStar ∈ Function.fixedPoints (proxDouglasRachfordOp f g σ) := by
  have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  have hd_eq : dStar = TauCeti.proximalMap f σ (dStar + (σ : ℝ) • νStar) := by
    rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hf_prop hf_conv hf_lsc hσ,
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hf_prop hf_conv hσ]
    simpa [add_sub_cancel_left, inv_smul_smul₀ hσ_pos.ne'] using hsub_f
  have hν_eq : νStar = (σ : ℝ)⁻¹ • ((dStar + (σ : ℝ) • νStar) - dStar) := by
    simp [add_sub_cancel_left, inv_smul_smul₀ hσ_pos.ne']
  exact (mem_fixedPoints_proxDouglasRachfordOp_iff
    hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hσ _).mpr
    ⟨dStar, νStar, hd_eq, hν_eq, hsub_f, hsub_g⟩

end FixedPointsAndKKT

/-! ### Finite-Dimensional Convergence (Exact and Inexact) -/

section Convergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [FiniteDimensional ℝ H]

private lemma summable_sq_of_summable_nonneg {e : ℕ → ℝ} (he_nn : ∀ k, 0 ≤ e k)
    (he_sum : Summable e) : Summable (fun k ↦ e k ^ 2) := by
  have hev : ∀ᶠ k in atTop, e k ^ 2 ≤ e k := by
    filter_upwards [he_sum.tendsto_atTop_zero.eventually (eventually_le_nhds zero_lt_one)] with k hk
    nlinarith [he_nn k]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun k ↦ hN (k + N) (Nat.le_add_left N k)) ((summable_nat_add_iff N).mpr he_sum)

omit [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H] in
private lemma norm_sub_le_init_add_tsum {T : H → H} (hT : LipschitzWith 1 T)
    {w : ℕ → H} {e : ℕ → ℝ} (he_nn : ∀ k, 0 ≤ e k) (he_sum : Summable e)
    (herr : ∀ k, ‖w (k + 1) - T (w k)‖ ≤ e k) {z : H} (hz : T z = z) (k : ℕ) :
    ‖w k - z‖ ≤ ‖w 0 - z‖ + ∑' i, e i := by
  have hstep : ∀ n, ‖w n - z‖ ≤ ‖w 0 - z‖ + ∑ i ∈ Finset.range n, e i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hlip : ‖T (w n) - z‖ ≤ ‖w n - z‖ := by
        simpa [dist_eq_norm, hz] using hT.dist_le_mul (w n) z
      have htri : ‖w (n + 1) - z‖ ≤ ‖w (n + 1) - T (w n)‖ + ‖T (w n) - z‖ := by
        simpa using norm_add_le (w (n + 1) - T (w n)) (T (w n) - z)
      rw [Finset.sum_range_succ]
      linarith [herr n]
  linarith [hstep k, he_sum.sum_le_tsum (Finset.range k) fun i _ ↦ he_nn i]

private lemma quasi_fejer_additive {u b ε : ℕ → ℝ} (hu_nn : ∀ k, 0 ≤ u k)
    (hb_nn : ∀ k, 0 ≤ b k) (hε_nn : ∀ k, 0 ≤ ε k)
    (hstep : ∀ k, u (k + 1) + b k ≤ u k + ε k) (hε_sum : Summable ε) :
    Summable b ∧ Tendsto b atTop (𝓝 0) ∧ ∃ l ≥ 0, Tendsto u atTop (𝓝 l) := by
  have hε_tail_sum : ∀ k, Summable (fun i ↦ ε (k + i)) := fun k ↦ by
    simpa [add_comm] using (summable_nat_add_iff k).mpr hε_sum
  let tail : ℕ → ℝ := fun k ↦ ∑' i, ε (k + i)
  have htail_nn : ∀ k, 0 ≤ tail k := fun k ↦ tsum_nonneg fun i ↦ hε_nn (k + i)
  have htail_succ : ∀ k, tail k = ε k + tail (k + 1) := fun k ↦ by
    dsimp only [tail]
    rw [(hε_tail_sum k).tsum_eq_zero_add, add_zero]
    congr 1
    refine tsum_congr fun i ↦ ?_
    rw [show k + (i + 1) = (k + 1) + i by omega]
  let v : ℕ → ℝ := fun k ↦ u k + tail k
  have hv_nn : ∀ k, 0 ≤ v k := fun k ↦ add_nonneg (hu_nn k) (htail_nn k)
  have hv_step : ∀ k, v (k + 1) + b k ≤ v k := fun k ↦ by
    dsimp only [v]
    linarith [hstep k, htail_succ k]
  have hv_anti : Antitone v := antitone_nat_of_succ_le fun k ↦ by linarith [hv_step k, hb_nn k]
  have hv_bdd : BddBelow (Set.range v) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hv_nn k⟩
  let l : ℝ := ⨅ k, v k
  have hl_nn : 0 ≤ l := le_ciInf hv_nn
  have hv_lim : Tendsto v atTop (𝓝 l) := tendsto_atTop_ciInf hv_anti hv_bdd
  have htail_eq : ∀ k, tail k = (∑' i, ε i) - ∑ i ∈ Finset.range k, ε i := fun k ↦ by
    dsimp only [tail]
    have hsplit := hε_sum.sum_add_tsum_nat_add k
    have hcomm : (∑' i, ε (i + k)) = ∑' i, ε (k + i) := tsum_congr fun i ↦ by rw [add_comm]
    linarith
  have htail_lim : Tendsto tail atTop (𝓝 0) := by
    have hsub : Tendsto (fun k ↦ (∑' i, ε i) - ∑ i ∈ Finset.range k, ε i) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := ∑' i, ε i)).sub hε_sum.hasSum.tendsto_sum_nat
      rwa [sub_self] at h
    exact hsub.congr fun k ↦ (htail_eq k).symm
  have hu_lim : Tendsto u atTop (𝓝 l) := by
    have heq : u = fun k ↦ v k - tail k := funext fun k ↦ by dsimp only [v]; ring
    rw [heq]
    simpa [sub_zero] using hv_lim.sub htail_lim
  have hb_sum_bd : ∀ N : ℕ, ∑ k ∈ Finset.range N, b k ≤ v 0 := by
    intro N
    have hall : v N + ∑ k ∈ Finset.range N, b k ≤ v 0 := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        linarith [hv_step N]
    linarith [hv_nn N]
  have hb_sum : Summable b := summable_of_sum_range_le hb_nn hb_sum_bd
  exact ⟨hb_sum, hb_sum.tendsto_atTop_zero, ⟨l, hl_nn, hu_lim⟩⟩

/-- **Inexact relaxed Douglas–Rachford convergence in finite dimensions**: if $f, g$ are proper,
epigraph-convex, lower semicontinuous, $\sigma > 0$, $\omega \in (0, 2)$, a KKT pair
$(d^\star, \nu^\star)$ exists, and $\|w_{k+1} - T_{\mathrm{DR},\omega}^{f,g,\sigma}(w_k)\| \le e_k$
with $\sum_{k=0}^\infty e_k < \infty$, then $w_k \to \bar{w}$,
$d_k = \mathrm{prox}_{\sigma f}(w_k) \to \bar{d}$,
$z_k = \mathrm{prox}_{\sigma g}(2 d_k - w_k) \to \bar{d}$, and
$\nu_k = \sigma^{-1}(w_k - d_k) \to \bar{\nu}$ where $(\bar{d}, \bar{\nu})$ is a KKT pair and
$\bar{d}$ minimizes $f + g$ on $H$. -/
theorem tendsto_inexact_relaxedProxDouglasRachford {f g : H → EReal}
    (hf_prop : TauCeti.IsProper f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {σ : ℝ≥0} (hσ : 0 < σ) {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2)
    (hkkt : ∃ dStar νStar, νStar ∈ TauCeti.subdifferential (innerₗ H) f dStar ∧
      -νStar ∈ TauCeti.subdifferential (innerₗ H) g dStar)
    {w : ℕ → H} {e : ℕ → ℝ} (he_sum : Summable e)
    (herr : ∀ k, ‖w (k + 1) - relaxedProxDouglasRachfordOp f g σ ω (w k)‖ ≤ e k) :
    ∃ wBar dBar νBar,
      Tendsto w atTop (𝓝 wBar) ∧
      Tendsto (fun k ↦ TauCeti.proximalMap f σ (w k)) atTop (𝓝 dBar) ∧
      Tendsto (fun k ↦ TauCeti.proximalMap g σ
        ((2 : ℝ) • TauCeti.proximalMap f σ (w k) - w k)) atTop (𝓝 dBar) ∧
      Tendsto (fun k ↦ (σ : ℝ)⁻¹ • (w k - TauCeti.proximalMap f σ (w k))) atTop (𝓝 νBar) ∧
      dBar = TauCeti.proximalMap f σ wBar ∧
      νBar = (σ : ℝ)⁻¹ • (wBar - dBar) ∧
      νBar ∈ TauCeti.subdifferential (innerₗ H) f dBar ∧
      -νBar ∈ TauCeti.subdifferential (innerₗ H) g dBar ∧
      IsMinOn (fun x ↦ f x + g x) Set.univ dBar := by
  obtain ⟨d₀, ν₀, hsub_f₀, hsub_g₀⟩ := hkkt
  set T₁ := proxDouglasRachfordOp f g σ
  set Tω := relaxedProxDouglasRachfordOp f g σ ω
  have hT₁_lip : LipschitzWith 1 T₁ :=
    lipschitzWith_one_proxDouglasRachfordOp hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hσ
  have hTω_lip : LipschitzWith 1 Tω :=
    lipschitzWith_one_relaxedProxDouglasRachfordOp
      hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hσ hω0 hω2
  have he_nn : ∀ k, 0 ≤ e k := fun k ↦ (norm_nonneg _).trans (herr k)
  have he_sq_sum : Summable (fun k ↦ e k ^ 2) := summable_sq_of_summable_nonneg he_nn he_sum
  have hfejer_fix : ∀ z ∈ Function.fixedPoints T₁,
      Tendsto (fun k ↦ ω * (2 - ω) * ‖w k - T₁ (w k)‖ ^ 2) atTop (𝓝 0) ∧
        ∃ l ≥ 0, Tendsto (fun k ↦ ‖w k - z‖ ^ 2) atTop (𝓝 l) := by
    intro z hz
    have hTz : Tω z = z := by
      have hz1 : T₁ z = z := hz
      dsimp only [Tω, T₁] at hz1 ⊢
      rw [relaxedProxDouglasRachfordOp_apply, hz1]; module
    set R : ℝ := ‖w 0 - z‖ + ∑' i, e i
    have hR_nn : 0 ≤ R := add_nonneg (norm_nonneg _) (tsum_nonneg he_nn)
    have hbd : ∀ k, ‖w k - z‖ ≤ R := norm_sub_le_init_add_tsum hTω_lip he_nn he_sum herr hTz
    have hfejer := quasi_fejer_additive
      (u := fun k ↦ ‖w k - z‖ ^ 2)
      (b := fun k ↦ ω * (2 - ω) * ‖w k - T₁ (w k)‖ ^ 2)
      (ε := fun k ↦ 2 * R * e k + e k ^ 2)
      (fun _ ↦ sq_nonneg _)
      (fun _ ↦ mul_nonneg (mul_nonneg hω0.le (by linarith)) (sq_nonneg _))
      (fun k ↦ add_nonneg (mul_nonneg (by positivity) (he_nn k)) (sq_nonneg _))
      (fun k ↦ by
        have htri : ‖w (k + 1) - z‖ ≤ ‖Tω (w k) - z‖ + e k := by
          have := norm_add_le (w (k + 1) - Tω (w k)) (Tω (w k) - z)
          rw [sub_add_sub_cancel] at this; linarith [herr k]
        have hTω_le : ‖Tω (w k) - z‖ ≤ R :=
          (by simpa [dist_eq_norm, hTz] using hTω_lip.dist_le_mul (w k) z :
            ‖Tω (w k) - z‖ ≤ ‖w k - z‖).trans (hbd k)
        have hsq : ‖w (k + 1) - z‖ ^ 2 ≤ ‖Tω (w k) - z‖ ^ 2 + (2 * R * e k + e k ^ 2) := by
          nlinarith [norm_nonneg (w (k + 1) - z), norm_nonneg (Tω (w k) - z), he_nn k]
        have hdesc := norm_relaxedProxDouglasRachfordOp_sub_fixedPt_sq_add_le
          hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hσ hω0 hω2 hz (w k)
        dsimp only [Tω, T₁] at hsq ⊢; linarith)
      ((he_sum.mul_left (2 * R)).add he_sq_sum)
    exact ⟨hfejer.2.1, hfejer.2.2⟩
  have hwStar_fix : d₀ + (σ : ℝ) • ν₀ ∈ Function.fixedPoints T₁ :=
    mem_fixedPoints_proxDouglasRachfordOp_of_subdifferential_pair
      hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hσ hsub_f₀ hsub_g₀
  set wStar := d₀ + (σ : ℝ) • ν₀
  have hTwStar : Tω wStar = wStar := by
    have hz1 : T₁ wStar = wStar := hwStar_fix
    dsimp only [Tω, T₁] at hz1 ⊢
    rw [relaxedProxDouglasRachfordOp_apply, hz1]; module
  set R₀ : ℝ := ‖w 0 - wStar‖ + ∑' i, e i
  have hbd_w : Bornology.IsBounded (Set.range w) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨R₀ + ‖wStar‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hk := norm_sub_le_init_add_tsum hTω_lip he_nn he_sum herr hTwStar k
    linarith [norm_le_norm_sub_add (w k) wStar]
  have hres_tendsto : Tendsto (fun k ↦ ‖w k - T₁ (w k)‖) atTop (𝓝 0) := by
    have hc : 0 < ω * (2 - ω) := mul_pos hω0 (by linarith)
    have hsq0 : Tendsto (fun k ↦ ‖w k - T₁ (w k)‖ ^ 2) atTop (𝓝 0) := by
      have := (hfejer_fix wStar hwStar_fix).1.const_mul (ω * (2 - ω))⁻¹
      rw [mul_zero] at this
      exact this.congr fun k ↦ by field_simp [hc.ne']
    simpa using hsq0.sqrt
  obtain ⟨wBar, _, φ, hφ_mono, hφ_lim⟩ :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hbd_w.closure).tendsto_subseq
      fun k ↦ subset_closure (mem_range_self k)
  have hwBar_fix : wBar ∈ Function.fixedPoints T₁ := by
    change T₁ wBar = wBar
    have h1 : Tendsto (fun j ↦ T₁ (w (φ j))) atTop (𝓝 (T₁ wBar)) :=
      hT₁_lip.continuous.continuousAt.tendsto.comp hφ_lim
    have h2 : Tendsto (fun j ↦ w (φ j) - T₁ (w (φ j))) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (hres_tendsto.comp hφ_mono.tendsto_atTop)
    have h3 : Tendsto (fun j ↦ w (φ j) - T₁ (w (φ j))) atTop (𝓝 (wBar - T₁ wBar)) :=
      hφ_lim.sub h1
    exact (sub_eq_zero.mp (tendsto_nhds_unique h3 h2)).symm
  obtain ⟨l, _, hl⟩ := (hfejer_fix wBar hwBar_fix).2
  have hl_zero : l = 0 := by
    have hsub_sq : Tendsto (fun j ↦ ‖w (φ j) - wBar‖ ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun j ↦ ‖w (φ j) - wBar‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (by simpa using hφ_lim.sub_const wBar)
      simpa using h0.pow 2
    exact tendsto_nhds_unique (hl.comp hφ_mono.tendsto_atTop) hsub_sq
  rw [hl_zero] at hl
  have hw_lim : Tendsto w atTop (𝓝 wBar) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using hl.sqrt)
  set dBar := TauCeti.proximalMap f σ wBar
  set νBar := (σ : ℝ)⁻¹ • (wBar - dBar)
  have hprox_f_cont : Continuous (TauCeti.proximalMap f σ) :=
    (TauCeti.lipschitzWith_proximalMap hf_prop hf_conv hf_lsc hσ).continuous
  have hprox_g_cont : Continuous (TauCeti.proximalMap g σ) :=
    (TauCeti.lipschitzWith_proximalMap hg_prop hg_conv hg_lsc hσ).continuous
  have hd_lim : Tendsto (fun k ↦ TauCeti.proximalMap f σ (w k)) atTop (𝓝 dBar) :=
    hprox_f_cont.continuousAt.tendsto.comp hw_lim
  have hz_arg_lim : Tendsto (fun k ↦ (2 : ℝ) • TauCeti.proximalMap f σ (w k) - w k) atTop
      (𝓝 ((2 : ℝ) • dBar - wBar)) :=
    (hd_lim.const_smul (2 : ℝ)).sub hw_lim
  have hz_lim_raw : Tendsto (fun k ↦ TauCeti.proximalMap g σ
      ((2 : ℝ) • TauCeti.proximalMap f σ (w k) - w k)) atTop
      (𝓝 (TauCeti.proximalMap g σ ((2 : ℝ) • dBar - wBar))) :=
    hprox_g_cont.continuousAt.tendsto.comp hz_arg_lim
  have hz_eq_dBar : TauCeti.proximalMap g σ ((2 : ℝ) • dBar - wBar) = dBar := by
    have hfix_eq : proxDouglasRachfordOp f g σ wBar = wBar := hwBar_fix
    rw [proxDouglasRachfordOp_apply] at hfix_eq
    exact sub_eq_zero.mp (add_left_cancel (hfix_eq.trans (add_zero wBar).symm))
  rw [hz_eq_dBar] at hz_lim_raw
  have hν_lim : Tendsto (fun k ↦ (σ : ℝ)⁻¹ • (w k - TauCeti.proximalMap f σ (w k))) atTop
      (𝓝 νBar) :=
    (hw_lim.sub hd_lim).const_smul (σ : ℝ)⁻¹
  obtain ⟨d', ν', hd'_eq, hν'_eq, hsub_f, hsub_g⟩ :=
    (mem_fixedPoints_proxDouglasRachfordOp_iff
      hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hσ wBar).mp hwBar_fix
  have hd_ident : d' = dBar := hd'_eq
  have hν_ident : ν' = νBar := by rw [hν'_eq, hd_ident]
  rw [hd_ident] at hsub_f hsub_g
  rw [hν_ident] at hsub_f hsub_g
  exact ⟨wBar, dBar, νBar, hw_lim, hd_lim, hz_lim_raw, hν_lim, rfl, rfl, hsub_f, hsub_g,
    isMinOn_add_of_subdifferential_pair hf_prop hg_prop hsub_f hsub_g⟩

/-- **Exact relaxed Douglas–Rachford convergence in finite dimensions** ($\omega \in (0, 2)$). -/
theorem tendsto_relaxedProxDouglasRachford {f g : H → EReal}
    (hf_prop : TauCeti.IsProper f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {σ : ℝ≥0} (hσ : 0 < σ) {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2)
    (hkkt : ∃ dStar νStar, νStar ∈ TauCeti.subdifferential (innerₗ H) f dStar ∧
      -νStar ∈ TauCeti.subdifferential (innerₗ H) g dStar)
    (w₀ : H) :
    let w : ℕ → H := fun k ↦ (relaxedProxDouglasRachfordOp f g σ ω)^[k] w₀
    ∃ wBar dBar νBar,
      Tendsto w atTop (𝓝 wBar) ∧
      Tendsto (fun k ↦ TauCeti.proximalMap f σ (w k)) atTop (𝓝 dBar) ∧
      Tendsto (fun k ↦ TauCeti.proximalMap g σ
        ((2 : ℝ) • TauCeti.proximalMap f σ (w k) - w k)) atTop (𝓝 dBar) ∧
      Tendsto (fun k ↦ (σ : ℝ)⁻¹ • (w k - TauCeti.proximalMap f σ (w k))) atTop (𝓝 νBar) ∧
      dBar = TauCeti.proximalMap f σ wBar ∧
      νBar = (σ : ℝ)⁻¹ • (wBar - dBar) ∧
      νBar ∈ TauCeti.subdifferential (innerₗ H) f dBar ∧
      -νBar ∈ TauCeti.subdifferential (innerₗ H) g dBar ∧
      IsMinOn (fun x ↦ f x + g x) Set.univ dBar := by
  intro w
  refine tendsto_inexact_relaxedProxDouglasRachford
    hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hσ hω0 hω2 hkkt (e := fun _ ↦ 0) summable_zero
    fun k ↦ ?_
  have hk : w (k + 1) = relaxedProxDouglasRachfordOp f g σ ω (w k) :=
    Function.iterate_succ_apply' (relaxedProxDouglasRachfordOp f g σ ω) k w₀
  simp [hk]

/-- **Standard proximal Douglas–Rachford convergence in finite dimensions** ($\omega = 1$). -/
theorem tendsto_proxDouglasRachford_iterate {f g : H → EReal}
    (hf_prop : TauCeti.IsProper f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {σ : ℝ≥0} (hσ : 0 < σ)
    (hkkt : ∃ dStar νStar, νStar ∈ TauCeti.subdifferential (innerₗ H) f dStar ∧
      -νStar ∈ TauCeti.subdifferential (innerₗ H) g dStar)
    (w₀ : H) :
    let w : ℕ → H := fun k ↦ (proxDouglasRachfordOp f g σ)^[k] w₀
    ∃ wBar dBar νBar,
      Tendsto w atTop (𝓝 wBar) ∧
      Tendsto (fun k ↦ TauCeti.proximalMap f σ (w k)) atTop (𝓝 dBar) ∧
      Tendsto (fun k ↦ TauCeti.proximalMap g σ
        ((2 : ℝ) • TauCeti.proximalMap f σ (w k) - w k)) atTop (𝓝 dBar) ∧
      Tendsto (fun k ↦ (σ : ℝ)⁻¹ • (w k - TauCeti.proximalMap f σ (w k))) atTop (𝓝 νBar) ∧
      dBar = TauCeti.proximalMap f σ wBar ∧
      νBar = (σ : ℝ)⁻¹ • (wBar - dBar) ∧
      νBar ∈ TauCeti.subdifferential (innerₗ H) f dBar ∧
      -νBar ∈ TauCeti.subdifferential (innerₗ H) g dBar ∧
      IsMinOn (fun x ↦ f x + g x) Set.univ dBar := by
  have h := tendsto_relaxedProxDouglasRachford
    hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hσ zero_lt_one one_lt_two hkkt w₀
  simpa only [relaxedProxDouglasRachfordOp_one] using h

end Convergence

/-! ### Minimal Displacement Vector and Strong Hyperplane Separation -/

section MinimalDisplacement

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
/-- The Minkowski difference $C_1 - C_2$ of a compact set $C_1$ and a closed set $C_2$ in a
normed additive group is closed. -/
theorem isClosed_sub_of_isCompact_isClosed {C₁ C₂ : Set H}
    (hC₁_comp : IsCompact C₁) (hC₂_closed : IsClosed C₂) : IsClosed (C₁ - C₂) := by
  refine IsSeqClosed.isClosed fun u y hu hy ↦ ?_
  choose a ha b hb hab using fun n ↦ Set.mem_sub.mp (hu n)
  obtain ⟨aBar, haBar, φ, hφ_mono, hφ_lim⟩ := hC₁_comp.tendsto_subseq ha
  have hb_lim : Tendsto (fun j ↦ b (φ j)) atTop (𝓝 (aBar - y)) := by
    have heq : (fun j ↦ b (φ j)) = fun j ↦ a (φ j) - u (φ j) := by
      funext j; rw [← hab (φ j)]; abel
    rw [heq]
    exact hφ_lim.sub (hy.comp hφ_mono.tendsto_atTop)
  have hbBar : aBar - y ∈ C₂ := hC₂_closed.mem_of_tendsto hb_lim (Eventually.of_forall fun j ↦ hb _)
  exact Set.mem_sub.mpr ⟨aBar, haBar, aBar - y, hbBar, sub_sub_cancel aBar y⟩

/-- The minimal displacement vector $v = \mathrm{proj}_{C_1 - C_2}(0)$ between a nonempty compact
convex set $C_1$ and a nonempty closed convex set $C_2$ in a finite-dimensional real inner
product space. -/
@[expose] def minimalDisplacementVec (C₁ C₂ : Set H)
    (hC₁_ne : C₁.Nonempty) (hC₁_comp : IsCompact C₁) (hC₁_conv : Convex ℝ C₁)
    (hC₂_ne : C₂.Nonempty) (hC₂_closed : IsClosed C₂) (hC₂_conv : Convex ℝ C₂) : H :=
  GameTheory.hilbertProjection (C₁ - C₂) (hC₁_ne.sub hC₂_ne)
    (isClosed_sub_of_isCompact_isClosed hC₁_comp hC₂_closed).isComplete
    (hC₁_conv.sub hC₂_conv) 0

/-- Definitional unfolding of `MonotoneOperator.minimalDisplacementVec`. -/
theorem minimalDisplacementVec_def (C₁ C₂ : Set H)
    (hC₁_ne : C₁.Nonempty) (hC₁_comp : IsCompact C₁) (hC₁_conv : Convex ℝ C₁)
    (hC₂_ne : C₂.Nonempty) (hC₂_closed : IsClosed C₂) (hC₂_conv : Convex ℝ C₂) :
    minimalDisplacementVec C₁ C₂ hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv =
      GameTheory.hilbertProjection (C₁ - C₂) (hC₁_ne.sub hC₂_ne)
        (isClosed_sub_of_isCompact_isClosed hC₁_comp hC₂_closed).isComplete
        (hC₁_conv.sub hC₂_conv) 0 := rfl

/-- The minimal displacement vector belongs to the Minkowski difference $C_1 - C_2$. -/
theorem minimalDisplacementVec_mem_sub {C₁ C₂ : Set H}
    (hC₁_ne : C₁.Nonempty) (hC₁_comp : IsCompact C₁) (hC₁_conv : Convex ℝ C₁)
    (hC₂_ne : C₂.Nonempty) (hC₂_closed : IsClosed C₂) (hC₂_conv : Convex ℝ C₂) :
    minimalDisplacementVec C₁ C₂ hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv ∈
      C₁ - C₂ :=
  GameTheory.hilbertProjection_mem _ _ _ _ 0

/-- The minimal displacement vector vanishes if and only if $C_1 \cap C_2 \neq \varnothing$. -/
theorem minimalDisplacementVec_eq_zero_iff {C₁ C₂ : Set H}
    (hC₁_ne : C₁.Nonempty) (hC₁_comp : IsCompact C₁) (hC₁_conv : Convex ℝ C₁)
    (hC₂_ne : C₂.Nonempty) (hC₂_closed : IsClosed C₂) (hC₂_conv : Convex ℝ C₂) :
    minimalDisplacementVec C₁ C₂ hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv = 0 ↔
      (C₁ ∩ C₂).Nonempty := by
  constructor
  · intro hv
    have h0 : (0 : H) ∈ C₁ - C₂ :=
      hv ▸ minimalDisplacementVec_mem_sub hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv
    obtain ⟨x₁, hx₁, x₂, hx₂, hsub⟩ := Set.mem_sub.mp h0
    exact ⟨x₁, hx₁, (sub_eq_zero.mp hsub) ▸ hx₂⟩
  · rintro ⟨x, hx₁, hx₂⟩
    exact GameTheory.hilbertProjection_eq_self _ _ _
      (Set.mem_sub.mpr ⟨x, hx₁, x, hx₂, sub_self x⟩)

/-- **Variational inequality for the minimal displacement vector**: for all $x \in C_1$ and
$z \in C_2$, the minimal displacement vector $v = \mathrm{proj}_{C_1 - C_2}(0)$ satisfies
$\|v\|^2 \le \langle v, x - z \rangle$. -/
theorem norm_sq_le_inner_minimalDisplacementVec_sub {C₁ C₂ : Set H}
    (hC₁_ne : C₁.Nonempty) (hC₁_comp : IsCompact C₁) (hC₁_conv : Convex ℝ C₁)
    (hC₂_ne : C₂.Nonempty) (hC₂_closed : IsClosed C₂) (hC₂_conv : Convex ℝ C₂)
    {x z : H} (hx : x ∈ C₁) (hz : z ∈ C₂) :
    let v := minimalDisplacementVec C₁ C₂ hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv
    ‖v‖ ^ 2 ≤ ⟪v, x - z⟫_ℝ := by
  dsimp only
  rw [minimalDisplacementVec_def]
  have h := GameTheory.inner_hilbertProjection_le_zero (hC₁_ne.sub hC₂_ne)
    (isClosed_sub_of_isCompact_isClosed hC₁_comp hC₂_closed).isComplete
    (hC₁_conv.sub hC₂_conv) 0 (Set.mem_sub.mpr ⟨x, hx, z, hz, rfl⟩)
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
  linarith

/-- **Minimal-norm property of the minimal displacement vector**: for all $x \in C_1$ and
$z \in C_2$, the minimal displacement vector satisfies $\|v\| \le \|x - z\|$. -/
theorem norm_minimalDisplacementVec_le_norm_sub {C₁ C₂ : Set H}
    (hC₁_ne : C₁.Nonempty) (hC₁_comp : IsCompact C₁) (hC₁_conv : Convex ℝ C₁)
    (hC₂_ne : C₂.Nonempty) (hC₂_closed : IsClosed C₂) (hC₂_conv : Convex ℝ C₂)
    {x z : H} (hx : x ∈ C₁) (hz : z ∈ C₂) :
    ‖minimalDisplacementVec C₁ C₂ hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv‖ ≤
      ‖x - z‖ := by
  set v := minimalDisplacementVec C₁ C₂ hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv
  rcases eq_or_ne v 0 with hv0 | hv_ne
  · simp [hv0]
  · have h1 := norm_sq_le_inner_minimalDisplacementVec_sub
      hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv hx hz
    dsimp only at h1
    have h2 : ⟪v, x - z⟫_ℝ ≤ ‖v‖ * ‖x - z‖ := real_inner_le_norm v (x - z)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    nlinarith

/-- **Strong hyperplane separation via the minimal displacement vector**: if $C_1$ is nonempty
compact convex, $C_2$ is nonempty closed convex, and $C_1 \cap C_2 = \varnothing$, then the minimal
displacement vector $v = \mathrm{proj}_{C_1 - C_2}(0)$ satisfies $\|v\|^2 > 0$ and strongly
separates $C_1$ from $C_2$ with total margin $\|v\|^2$: there exists $m \in \mathbb{R}$ such that
$m + \tfrac{1}{2}\|v\|^2 \le \langle v, x \rangle$ for all $x \in C_1$ and
$\langle v, z \rangle + \tfrac{1}{2}\|v\|^2 \le m$ for all $z \in C_2$ (in particular,
$\langle v, z \rangle < m < \langle v, x \rangle$ and
$\langle v, z \rangle + \|v\|^2 \le \langle v, x \rangle$). -/
theorem strongly_separating_hyperplane_of_disjoint {C₁ C₂ : Set H}
    (hC₁_ne : C₁.Nonempty) (hC₁_comp : IsCompact C₁) (hC₁_conv : Convex ℝ C₁)
    (hC₂_ne : C₂.Nonempty) (hC₂_closed : IsClosed C₂) (hC₂_conv : Convex ℝ C₂)
    (hdisj : Disjoint C₁ C₂) :
    let v := minimalDisplacementVec C₁ C₂ hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv
    0 < ‖v‖ ^ 2 ∧ ∃ m : ℝ,
      (∀ x ∈ C₁, m + ‖v‖ ^ 2 / 2 ≤ ⟪v, x⟫_ℝ) ∧
      (∀ z ∈ C₂, ⟪v, z⟫_ℝ + ‖v‖ ^ 2 / 2 ≤ m) := by
  intro v
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hinter := (minimalDisplacementVec_eq_zero_iff
      hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv).mp hv0
    exact Set.not_disjoint_iff_nonempty_inter.mpr hinter hdisj
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩ := Set.mem_sub.mp (minimalDisplacementVec_mem_sub
    hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv)
  have hdiff : ⟪v, x₁⟫_ℝ - ⟪v, x₂⟫_ℝ = ‖v‖ ^ 2 := by
    rw [← inner_sub_right, hx₁₂, real_inner_self_eq_norm_sq]
  refine ⟨hv_sq_pos, (⟪v, x₁⟫_ℝ + ⟪v, x₂⟫_ℝ) / 2, fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · have h1 := norm_sq_le_inner_minimalDisplacementVec_sub
      hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv hx hx₂
    dsimp only at h1
    rw [inner_sub_right] at h1
    linarith
  · have h2 := norm_sq_le_inner_minimalDisplacementVec_sub
      hC₁_ne hC₁_comp hC₁_conv hC₂_ne hC₂_closed hC₂_conv hx₁ hz
    dsimp only at h2
    rw [inner_sub_right] at h2
    linarith

end MinimalDisplacement

end MonotoneOperator
