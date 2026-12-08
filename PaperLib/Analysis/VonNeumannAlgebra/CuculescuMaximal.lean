module

public import PaperLib.Analysis.VonNeumannAlgebra.TracialSubadditivity
public import TauCeti.Analysis.InnerProductSpace.UltraweakTopology

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.CStarAlgebra.GNS.Basic
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Cuculescu Projections, Weak-Type $(1, 1)$ Inequality, Calderón–Zygmund, and Yeadon's Theorem

This module formalizes discrete tracial filtrations and Cuculescu's decreasing spectral projections
on a concrete von Neumann algebra `M : VonNeumannAlgebra H`, establishes Cuculescu's noncommutative
maximal weak-type $(1, 1)$ inequality (at both finite and infinite horizons), proves the
noncommutative Calderón–Zygmund decomposition and boundedness of its good part under martingale
regularity, and proves Yeadon's finite-horizon noncommutative maximal ergodic inequality together
with concrete two-dimensional `[Nontrivial]` witnesses.

## Main declarations

* `VonNeumannAlgebra.inclusion`, `VonNeumannAlgebra.IsTracialFiltration`,
  `VonNeumannAlgebra.isTracialFiltration_iff`, `VonNeumannAlgebra.martingaleElem`,
  `VonNeumannAlgebra.cuculescuProj`, `VonNeumannAlgebra.cuculescuInc`,
  `VonNeumannAlgebra.cuculescuInfProj`: canonical subalgebra inclusions, discrete tracial
  filtrations, adapted martingale elements, and Cuculescu's decreasing and increment projections.
* `VonNeumannAlgebra.cuculescuProj_succ_eq_projMeet`,
  `VonNeumannAlgebra.cuculescu_step_properties`, `VonNeumannAlgebra.cuculescuInc_mul_eq_zero`,
  `VonNeumannAlgebra.sum_cuculescuInc_eq_one_sub`, `VonNeumannAlgebra.cuculescu_horizon_bounds`,
  `VonNeumannAlgebra.trace_one_sub_cuculescuProj_le`,
  `VonNeumannAlgebra.norm_cuculescuInfProj_martingaleElem_le`,
  `VonNeumannAlgebra.trace_one_sub_cuculescuInfProj_le`: Cuculescu's step calculus and
  noncommutative maximal weak-type $(1, 1)$ inequality.
* `VonNeumannAlgebra.czGood`, `VonNeumannAlgebra.czBad`, `VonNeumannAlgebra.cz_decomposition`,
  `VonNeumannAlgebra.czGood_le_and_norm_le`: noncommutative Calderón–Zygmund decomposition and
  operator-norm bound on the good part.
* `VonNeumannAlgebra.IsNormal`, `VonNeumannAlgebra.cesaroAvg`,
  `VonNeumannAlgebra.cesaro_properties`, `VonNeumannAlgebra.yeadon_maximal_ergodic`,
  `VonNeumannAlgebra.twoDimVectorState`, `VonNeumannAlgebra.isNormal_twoDimVectorState`,
  `VonNeumannAlgebra.idExpectation`,
  `VonNeumannAlgebra.exists_isTracialFiltration_and_not_isTracialFiltration_twoDim`: ultraweakly
  continuous (normal) positive functionals, Cesàro ergodic averages, Yeadon's finite-horizon
  maximal ergodic inequality, and `[Nontrivial]` positive and negative witnesses on
  `EuclideanSpace ℂ (Fin 2)`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder
open TauCeti

namespace VonNeumannAlgebra

section CuculescuHelpers
private lemma projle_conjugate_le_smul {A : Type*} [Ring A] [StarRing A] [PartialOrder A]
    [StarOrderedRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    {e r a : A} (he : IsStarProjection e) (hr : IsStarProjection r)
    (hle : StarProjection.ProjLe e r) {c : ℂ} (h : r * a * r ≤ c • r) : e * a * e ≤ c • e := by
  have hconj := he.isSelfAdjoint.conjugate_le_conjugate h
  have lhs_eq : e * (r * a * r) * e = e * a * e := by
    calc e * (r * a * r) * e = (e * r) * a * (r * e) := by simp only [mul_assoc]
      _ = e * a * e := by rw [hle.mul_eq, hle.mul_eq_right he hr]
  rwa [lhs_eq, mul_smul_comm, smul_mul_assoc, hle.mul_eq, he.isIdempotentElem.eq] at hconj

private lemma commute_conjugate_eq {A : Type*} [Semigroup A] {q r a : A} (hq : IsIdempotentElem q)
    (hcomm : Commute q r) : q * (r * (q * a * q) * r) * q = (q * r) * a * (q * r) := by
  calc q * (r * (q * a * q) * r) * q = ((q * r) * q) * a * (q * (r * q)) := by simp only [mul_assoc]
    _ = (q * r) * a * (q * r) := by
        rw [hcomm.eq, mul_assoc r q q, hq.eq, ← hcomm.eq, ← mul_assoc q q r, hq.eq]

private lemma commute_mul_conj_self {A : Type*} [Semigroup A] {q a : A} (hq : IsIdempotentElem q) :
    Commute q (q * a * q) := by
  rw [commute_iff_eq, ← mul_assoc q (q * a) q, ← mul_assoc q q a, hq.eq, mul_assoc (q * a) q q,
    hq.eq]
end CuculescuHelpers

/-! ### Section 1: Tracial Filtrations, Cuculescu Projections, and Weak-Type $(1, 1)$ Inequality -/

section CuculescuProcess
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Canonical unital $*$-algebra inclusion $N \hookrightarrow M$ for $N \le M$. -/
noncomputable def inclusion {M N : VonNeumannAlgebra H} (h : N ≤ M) : N →⋆ₐ[ℂ] M :=
  StarSubalgebra.inclusion h

/-- Coercion of `VonNeumannAlgebra.inclusion h x` to `H →L[ℂ] H` is `x`. -/
@[simp, grind =] lemma coe_inclusion {M N : VonNeumannAlgebra H} (h : N ≤ M) (x : N) :
    ((inclusion h x : M) : H →L[ℂ] H) = (x : H →L[ℂ] H) := rfl

variable {M : VonNeumannAlgebra H}

/-- Discrete tracial filtration $(M_k, E_k)_{k \ge 0}$ of $(M, \tau)$: $\tau$ is a tracial state,
$(M_k)$ is monotone, each $E_k$ is $\tau$-preserving, and $E_j \circ E_k = E_j$ for $j \le k$. -/
def IsTracialFiltration (τ : M →ₚ[ℂ] ℂ) (subalg : ℕ → VonNeumannAlgebra H)
    (hsub : ∀ k, subalg k ≤ M) (exp : ∀ k, CStarConditionalExpectation (inclusion (hsub k))) :
    Prop :=
  τ.IsTracialState ∧ Monotone subalg ∧ (∀ k, (exp k).IsTracePreserving τ) ∧
    ∀ ⦃j k : ℕ⦄, j ≤ k → ∀ x : M, exp j (inclusion (hsub k) (exp k x)) = exp j x

/-- Defining equivalence for `VonNeumannAlgebra.IsTracialFiltration`. -/
@[grind =] lemma isTracialFiltration_iff {τ : M →ₚ[ℂ] ℂ} {subalg : ℕ → VonNeumannAlgebra H}
    {hsub : ∀ k, subalg k ≤ M} {exp : ∀ k, CStarConditionalExpectation (inclusion (hsub k))} :
    IsTracialFiltration τ subalg hsub exp ↔
      τ.IsTracialState ∧ Monotone subalg ∧ (∀ k, (exp k).IsTracePreserving τ) ∧
        ∀ ⦃j k : ℕ⦄, j ≤ k → ∀ x : M, exp j (inclusion (hsub k) (exp k x)) = exp j x := Iff.rfl

variable {subalg : ℕ → VonNeumannAlgebra H}

/-- Extract the tracial-state hypothesis from `IsTracialFiltration`. -/
lemma IsTracialFiltration.isTracialState {τ : M →ₚ[ℂ] ℂ} {hsub : ∀ k, subalg k ≤ M}
    {exp : ∀ k, CStarConditionalExpectation (inclusion (hsub k))}
    (hF : IsTracialFiltration τ subalg hsub exp) : τ.IsTracialState := hF.1

/-- Extract monotonicity of the filtration subalgebras from `IsTracialFiltration`. -/
lemma IsTracialFiltration.monotone {τ : M →ₚ[ℂ] ℂ} {hsub : ∀ k, subalg k ≤ M}
    {exp : ∀ k, CStarConditionalExpectation (inclusion (hsub k))}
    (hF : IsTracialFiltration τ subalg hsub exp) : Monotone subalg := hF.2.1

/-- Extract trace preservation of `exp k` from `IsTracialFiltration`. -/
lemma IsTracialFiltration.isTracePreserving {τ : M →ₚ[ℂ] ℂ} {hsub : ∀ k, subalg k ≤ M}
    {exp : ∀ k, CStarConditionalExpectation (inclusion (hsub k))}
    (hF : IsTracialFiltration τ subalg hsub exp) (k : ℕ) : (exp k).IsTracePreserving τ := hF.2.2.1 k

/-- Extract the conditional expectation tower property $E_j \circ E_k = E_j$ ($j \le k$) from
`IsTracialFiltration`. -/
lemma IsTracialFiltration.tower {τ : M →ₚ[ℂ] ℂ} {hsub : ∀ k, subalg k ≤ M}
    {exp : ∀ k, CStarConditionalExpectation (inclusion (hsub k))}
    (hF : IsTracialFiltration τ subalg hsub exp) {j k : ℕ} (hjk : j ≤ k) (x : M) :
    exp j (inclusion (hsub k) (exp k x)) = exp j x := hF.2.2.2 hjk x

section MartingaleAndProjections
variable (hsub : ∀ k, subalg k ≤ M) (exp : ∀ k, CStarConditionalExpectation (inclusion (hsub k)))

/-- Adapted martingale element $x_k \coloneqq \iota_k(E_k(x)) \in M$ at time $k \ge 0$. -/
noncomputable def martingaleElem (k : ℕ) (x : M) : M := inclusion (hsub k) (exp k x)

/-- Definitional unfolding of `martingaleElem`. -/
lemma martingaleElem_def (k : ℕ) (x : M) :
    martingaleElem hsub exp k x = inclusion (hsub k) (exp k x) := rfl

/-- Conditional expectation preserves positivity of adapted martingale elements. -/
lemma martingaleElem_nonneg (k : ℕ) {x : M} (hx : 0 ≤ x) : 0 ≤ martingaleElem hsub exp k x :=
  Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr (map_nonneg (exp k) hx))

section CuculescuDefs
variable (x : M) (hx : 0 ≤ x) (lam : ℝ)

/-- Ambient Cuculescu projection $q_k \in \mathcal{P}(M)$ ($q_0 = 1_M$ and
$q_{k+1} = q_k e_{[0, \lambda]}(q_k^* x_{k+1} q_k)$). -/
noncomputable def cuculescuProj : ℕ → M
  | 0 => 1
  | k + 1 =>
      let qk := cuculescuProj k
      qk * spectralProjLe (star qk * martingaleElem hsub exp (k + 1) x * qk)
        (star_left_conjugate_nonneg (martingaleElem_nonneg hsub exp (k + 1) hx) qk) lam

/-- Initial Cuculescu projection $q_0 = 1_M$. -/
@[simp] lemma cuculescuProj_zero : cuculescuProj hsub exp x hx lam 0 = 1 := rfl

/-- Recursive step $q_{k+1} = q_k e_{[0, \lambda]}(q_k^* x_{k+1} q_k)$ of `cuculescuProj`. -/
lemma cuculescuProj_succ (k : ℕ) :
    let qk := cuculescuProj hsub exp x hx lam k
    cuculescuProj hsub exp x hx lam (k + 1) = qk * spectralProjLe
      (star qk * martingaleElem hsub exp (k + 1) x * qk)
      (star_left_conjugate_nonneg (martingaleElem_nonneg hsub exp (k + 1) hx) qk) lam := rfl

/-- Cuculescu increment projection $p_k \in \mathcal{P}(M)$ ($p_0 = 0$, $p_{k+1} = q_k - q_{k+1}$).
-/
noncomputable def cuculescuInc : ℕ → M
  | 0 => 0
  | k + 1 => cuculescuProj hsub exp x hx lam k - cuculescuProj hsub exp x hx lam (k + 1)

/-- Initial Cuculescu increment projection $p_0 = 0$. -/
@[simp] lemma cuculescuInc_zero : cuculescuInc hsub exp x hx lam 0 = 0 := rfl

/-- Recursive identity $p_{k+1} = q_k - q_{k+1}$ for `cuculescuInc`. -/
@[simp] lemma cuculescuInc_succ (k : ℕ) : cuculescuInc hsub exp x hx lam (k + 1) =
    cuculescuProj hsub exp x hx lam k - cuculescuProj hsub exp x hx lam (k + 1) := rfl

/-- Infinite-horizon Cuculescu projection $q_\infty \coloneqq \bigwedge_{k=1}^\infty q_k \in
\mathcal{P}(M)$. -/
noncomputable def cuculescuInfProj : M :=
  projInfFamily (fun k : ℕ ↦ cuculescuProj hsub exp x hx lam (k + 1))

/-- Definitional unfolding of `cuculescuInfProj`. -/
lemma cuculescuInfProj_def : cuculescuInfProj hsub exp x hx lam =
    projInfFamily (fun k : ℕ ↦ cuculescuProj hsub exp x hx lam (k + 1)) := rfl

/-- Every Cuculescu projection `cuculescuProj ... k` is a $*$-projection in $M$. -/
@[simp] lemma isStarProjection_cuculescuProj (k : ℕ) :
    IsStarProjection (cuculescuProj hsub exp x hx lam k) := by
  induction k with
  | zero => exact .one M
  | succ k ih =>
    let qk := cuculescuProj hsub exp x hx lam k
    let y := star qk * martingaleElem hsub exp (k + 1) x * qk
    have hy : 0 ≤ y := star_left_conjugate_nonneg (martingaleElem_nonneg hsub exp (k + 1) hx) qk
    have hcomm_y : Commute qk y := by
      dsimp [y]; rw [ih.isSelfAdjoint.star_eq]; exact commute_mul_conj_self ih.isIdempotentElem
    exact ih.mul (isStarProjection_spectralProjLe y hy lam)
      (commute_spectralProjLe_of_commute hy hcomm_y lam)

/-- Ambient recursion and meet characterization
$q_{k+1} = q_k e_{[0, \lambda]}(q_k x_{k+1} q_k) = q_k \wedge e_{[0, \lambda]}(q_k x_{k+1} q_k)$. -/
theorem cuculescuProj_succ_eq_projMeet (k : ℕ) :
    let qk := cuculescuProj hsub exp x hx lam k
    let yk := qk * martingaleElem hsub exp (k + 1) x * qk
    have hyk : 0 ≤ yk := by
      have h0 := star_left_conjugate_nonneg (martingaleElem_nonneg hsub exp (k + 1) hx) qk
      rwa [(isStarProjection_cuculescuProj hsub exp x hx lam k).isSelfAdjoint.star_eq] at h0
    cuculescuProj hsub exp x hx lam (k + 1) = qk * spectralProjLe yk hyk lam ∧
      cuculescuProj hsub exp x hx lam (k + 1) = projMeet qk (spectralProjLe yk hyk lam) := by
  dsimp only; let qk := cuculescuProj hsub exp x hx lam k
  let yk := qk * martingaleElem hsub exp (k + 1) x * qk
  have hqk := isStarProjection_cuculescuProj hsub exp x hx lam k
  have hyk : 0 ≤ yk :=
    hqk.isSelfAdjoint.conjugate_nonneg (martingaleElem_nonneg hsub exp (k + 1) hx)
  have hy_eq : star qk * martingaleElem hsub exp (k + 1) x * qk = yk := by
    dsimp [yk]; rw [hqk.isSelfAdjoint.star_eq]
  have hspec_eq : ∀ {x₁ x₂ : M} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂), x₁ = x₂ →
      spectralProjLe x₁ hx₁ lam = spectralProjLe x₂ hx₂ lam := by rintro _ _ _ _ rfl; rfl
  have hmul : cuculescuProj hsub exp x hx lam (k + 1) = qk * spectralProjLe yk hyk lam := by
    rw [cuculescuProj_succ, hspec_eq _ hyk hy_eq]
  exact ⟨hmul, hmul.trans (projMeet_eq_mul_of_commute hqk
    (isStarProjection_spectralProjLe yk hyk lam)
    (commute_spectralProjLe_of_commute hyk (commute_mul_conj_self hqk.isIdempotentElem) lam)).symm⟩

private lemma cuculescu_step_core (n : ℕ) :
    let q := cuculescuProj hsub exp x hx lam; let p := cuculescuInc hsub exp x hx lam
    let xn := martingaleElem hsub exp (n + 1) x
    StarProjection.ProjLe (q (n + 1)) (q n) ∧ IsStarProjection (p (n + 1)) ∧
      q (n + 1) * xn * q (n + 1) ≤ (lam : ℂ) • q (n + 1) ∧
      (lam : ℂ) • p (n + 1) ≤ p (n + 1) * xn * p (n + 1) ∧
      p (n + 1) * xn * q (n + 1) = 0 ∧ q (n + 1) * xn * p (n + 1) = 0 := by
  dsimp only
  let qn := cuculescuProj hsub exp x hx lam n; let qn1 := cuculescuProj hsub exp x hx lam (n + 1)
  let pn1 := cuculescuInc hsub exp x hx lam (n + 1); let xn := martingaleElem hsub exp (n + 1) x
  have hqn := isStarProjection_cuculescuProj hsub exp x hx lam n
  have hqn1 := isStarProjection_cuculescuProj hsub exp x hx lam (n + 1)
  have hxn : 0 ≤ xn := martingaleElem_nonneg hsub exp (n + 1) hx
  let yn := qn * xn * qn; have hyn : 0 ≤ yn := hqn.isSelfAdjoint.conjugate_nonneg hxn
  let rn := spectralProjLe yn hyn lam; let gn := spectralProjGt yn hyn lam
  have hstep : qn1 = qn * rn := (cuculescuProj_succ_eq_projMeet hsub exp x hx lam n).1
  have hcomm_rn : Commute qn rn :=
    commute_spectralProjLe_of_commute hyn (commute_mul_conj_self hqn.isIdempotentElem) lam
  have hle_qn : StarProjection.ProjLe qn1 qn := by
    rw [StarProjection.projLe_iff, hstep, hcomm_rn.eq, mul_assoc, hqn.isIdempotentElem.eq,
      ← hcomm_rn.eq]
  have hpn_proj : IsStarProjection pn1 := hle_qn.isStarProjection_sub hqn1 hqn
  have hpn_eq : pn1 = qn * gn := by
    change qn - qn1 = qn * spectralProjGt yn hyn lam
    rw [spectralProjGt_def, mul_sub, mul_one, hstep]
  have hcomm_gt : Commute qn gn := by
    rw [commute_iff_eq]; change qn * spectralProjGt yn hyn lam = spectralProjGt yn hyn lam * qn
    rw [spectralProjGt_def, mul_sub, sub_mul, mul_one, one_mul, hcomm_rn.eq]
  have hupper : qn1 * xn * qn1 ≤ (lam : ℂ) • qn1 := by
    have h1 := hqn.isSelfAdjoint.conjugate_le_conjugate (spectralProjLe_mul_le yn hyn lam)
    rwa [show qn * (rn * yn * rn) * qn = qn1 * xn * qn1 by
        rw [hstep]; exact commute_conjugate_eq hqn.isIdempotentElem hcomm_rn,
      mul_smul_comm, smul_mul_assoc, show qn * rn * qn = qn1 by
        rw [mul_assoc, ← hcomm_rn.eq, ← mul_assoc, hqn.isIdempotentElem.eq, ← hstep]] at h1
  have hlower : (lam : ℂ) • pn1 ≤ pn1 * xn * pn1 := by
    have h1 := hqn.isSelfAdjoint.conjugate_le_conjugate (le_spectralProjGt_mul yn hyn lam)
    rwa [mul_smul_comm, smul_mul_assoc, show qn * gn * qn = pn1 by
        rw [mul_assoc, ← hcomm_gt.eq, ← mul_assoc, hqn.isIdempotentElem.eq, ← hpn_eq],
      show qn * (gn * yn * gn) * qn = pn1 * xn * pn1 by
        rw [hpn_eq]; exact commute_conjugate_eq hqn.isIdempotentElem hcomm_gt] at h1
  have horth1 : pn1 * xn * qn1 = 0 := by
    rw [hpn_eq, hstep, hcomm_gt.eq]
    exact (by dsimp [yn]; simp only [mul_assoc] : (gn * qn) * xn * (qn * rn) = gn * yn * rn).trans
      (spectralProjGt_mul_mul_spectralProjLe yn hyn lam)
  have horth2 : qn1 * xn * pn1 = 0 := by
    have hst := congrArg star horth1
    rwa [star_zero, star_mul, star_mul, hpn_proj.isSelfAdjoint.star_eq,
      hqn1.isSelfAdjoint.star_eq, hxn.isSelfAdjoint.star_eq, ← mul_assoc] at hst
  exact ⟨hle_qn, hpn_proj, hupper, hlower, horth1, horth2⟩

/-- Every Cuculescu increment `cuculescuInc ... k` is a $*$-projection in $M$. -/
@[simp] lemma isStarProjection_cuculescuInc (k : ℕ) :
    IsStarProjection (cuculescuInc hsub exp x hx lam k) := by
  cases k with
  | zero => exact .zero M
  | succ k => exact (cuculescu_step_core hsub exp x hx lam k).2.1

/-- Each increment projection $p_{k+1}$ lies below $q_k$ in the projection order. -/
lemma projLe_cuculescuInc_succ (k : ℕ) :
    StarProjection.ProjLe (cuculescuInc hsub exp x hx lam (k + 1))
      (cuculescuProj hsub exp x hx lam k) := by
  rw [StarProjection.projLe_iff, cuculescuInc_succ, sub_mul,
    (isStarProjection_cuculescuProj hsub exp x hx lam k).isIdempotentElem.eq,
    (cuculescu_step_core hsub exp x hx lam k).1.mul_eq]

/-- The Cuculescu projections $q_k$ are antitone in $k$: $q_m \le_{\mathrm{proj}} q_k$ for
$k \le m$. -/
lemma projLe_cuculescuProj_of_le {k m : ℕ} (hkm : k ≤ m) :
    StarProjection.ProjLe (cuculescuProj hsub exp x hx lam m)
      (cuculescuProj hsub exp x hx lam k) := by
  induction hkm with
  | refl => exact StarProjection.projLe_refl (isStarProjection_cuculescuProj _ _ _ _ _ _)
  | @step m _ ih => exact (cuculescu_step_core hsub exp x hx lam m).1.trans ih

/-- Pairwise orthogonality $p_j p_k = 0$ ($j \ne k$) of the Cuculescu increment projections. -/
theorem cuculescuInc_mul_eq_zero {j k : ℕ} (hjk : j ≠ k) :
    cuculescuInc hsub exp x hx lam j * cuculescuInc hsub exp x hx lam k = 0 := by
  have hlt : ∀ {a b : ℕ}, a < b →
      cuculescuInc hsub exp x hx lam a * cuculescuInc hsub exp x hx lam b = 0 := by
    intro a b hab; cases a with
    | zero => simp
    | succ a =>
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
      have hqa1 := isStarProjection_cuculescuProj hsub exp x hx lam (a + 1)
      have hp_a : cuculescuInc hsub exp x hx lam (a + 1) *
          cuculescuProj hsub exp x hx lam (a + 1) = 0 :=
        (cuculescu_step_core hsub exp x hx lam a).1.sub_mul hqa1
          (isStarProjection_cuculescuProj hsub exp x hx lam a)
      have hqp := ((projLe_cuculescuInc_succ hsub exp x hx lam (a + 1 + c)).trans
        (projLe_cuculescuProj_of_le hsub exp x hx lam (Nat.le_add_right (a + 1) c))).mul_eq_right
        (isStarProjection_cuculescuInc _ _ _ _ _ _) hqa1
      rw [← hqp, ← mul_assoc, hp_a, zero_mul]
  rcases lt_or_gt_of_ne hjk with h | h
  · exact hlt h
  · exact StarProjection.mul_eq_zero_symm_of_isStarProjection
      (isStarProjection_cuculescuInc _ _ _ _ _ k)
      (isStarProjection_cuculescuInc _ _ _ _ _ j) (hlt h)

/-- Telescoping identity $\sum_{k=1}^m p_k = 1_M - q_m$ for every $m \ge 0$. -/
theorem sum_cuculescuInc_eq_one_sub (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, cuculescuInc hsub exp x hx lam k =
      1 - cuculescuProj hsub exp x hx lam m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih, cuculescuInc_succ]; abel

/-- The infinite-horizon Cuculescu projection `cuculescuInfProj` is a $*$-projection in $M$. -/
@[simp] lemma isStarProjection_cuculescuInfProj :
    IsStarProjection (cuculescuInfProj hsub exp x hx lam) := isStarProjection_projInfFamily _

/-- Good part $g \coloneqq q_m x q_m + \sum_{k=1}^m p_k x_k p_k \in M_+$ at horizon $m$. -/
noncomputable def czGood (m : ℕ) : M :=
  cuculescuProj hsub exp x hx lam m * x * cuculescuProj hsub exp x hx lam m +
    ∑ k ∈ Finset.Icc 1 m,
      cuculescuInc hsub exp x hx lam k * martingaleElem hsub exp k x *
        cuculescuInc hsub exp x hx lam k

/-- Definitional unfolding of `czGood`. -/
lemma czGood_def (m : ℕ) : czGood hsub exp x hx lam m =
    cuculescuProj hsub exp x hx lam m * x * cuculescuProj hsub exp x hx lam m +
      ∑ k ∈ Finset.Icc 1 m,
        cuculescuInc hsub exp x hx lam k * martingaleElem hsub exp k x *
          cuculescuInc hsub exp x hx lam k := rfl

/-- Bad summand $b_k \coloneqq p_k(x - x_k)p_k + p_k x q_k + q_k x p_k \in M$. -/
noncomputable def czBad (k : ℕ) : M :=
  cuculescuInc hsub exp x hx lam k * (x - martingaleElem hsub exp k x) *
      cuculescuInc hsub exp x hx lam k +
    cuculescuInc hsub exp x hx lam k * x * cuculescuProj hsub exp x hx lam k +
    cuculescuProj hsub exp x hx lam k * x * cuculescuInc hsub exp x hx lam k

/-- Definitional unfolding of `czBad`. -/
lemma czBad_def (k : ℕ) : czBad hsub exp x hx lam k =
    cuculescuInc hsub exp x hx lam k * (x - martingaleElem hsub exp k x) *
      cuculescuInc hsub exp x hx lam k +
    cuculescuInc hsub exp x hx lam k * x * cuculescuProj hsub exp x hx lam k +
    cuculescuProj hsub exp x hx lam k * x * cuculescuInc hsub exp x hx lam k := rfl
end CuculescuDefs

/-- Adaptedness: each Cuculescu projection $q_k$ lies in the filtration subalgebra `subalg k`. -/
lemma cuculescuProj_mem (hmono : Monotone subalg) (x : M) (hx : 0 ≤ x) (lam : ℝ) (k : ℕ) :
    (cuculescuProj hsub exp x hx lam k : H →L[ℂ] H) ∈ subalg k := by
  induction k with
  | zero => exact one_mem _
  | succ k ih =>
    let qk := cuculescuProj hsub exp x hx lam k
    have hqk_mem : (qk : H →L[ℂ] H) ∈ subalg (k + 1) := hmono (Nat.le_succ k) ih
    let ySub : subalg (k + 1) :=
      star ⟨(qk : H →L[ℂ] H), hqk_mem⟩ * exp (k + 1) x * ⟨(qk : H →L[ℂ] H), hqk_mem⟩
    have hySub : 0 ≤ ySub :=
      star_left_conjugate_nonneg (map_nonneg (exp (k + 1)) hx) ⟨(qk : H →L[ℂ] H), hqk_mem⟩
    have hspec : (spectralProjLe (star qk * martingaleElem hsub exp (k + 1) x * qk)
        (star_left_conjugate_nonneg (martingaleElem_nonneg hsub exp (k + 1) hx) qk) lam :
        H →L[ℂ] H) = (spectralProjLe ySub hySub lam : H →L[ℂ] H) := by
      rfl
    rw [cuculescuProj_succ, MulMemClass.coe_mul, hspec]
    exact mul_mem hqk_mem (spectralProjLe ySub hySub lam).2

/-- **Cuculescu step properties:** for every $k \ge 1$, $q_k \in \mathcal{P}(M_k)$,
$q_k \le_{\mathrm{proj}} q_{k-1}$, $p_k \in \mathcal{P}(M_k)$, $q_k x_k q_k \le \lambda q_k$,
$\lambda p_k \le p_k x_k p_k$, and $p_k x_k q_k = q_k x_k p_k = 0$. -/
theorem cuculescu_step_properties (hmono : Monotone subalg) (x : M) (hx : 0 ≤ x) (lam : ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    let q := cuculescuProj hsub exp x hx lam; let p := cuculescuInc hsub exp x hx lam
    let xk := martingaleElem hsub exp k x
    (q k : H →L[ℂ] H) ∈ subalg k ∧ IsStarProjection (q k) ∧
      StarProjection.ProjLe (q k) (q (k - 1)) ∧ (p k : H →L[ℂ] H) ∈ subalg k ∧
      IsStarProjection (p k) ∧ q k * xk * q k ≤ (lam : ℂ) • q k ∧
      (lam : ℂ) • p k ≤ p k * xk * p k ∧ p k * xk * q k = 0 ∧ q k * xk * p k = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp only [Nat.add_sub_cancel]
  have hc := cuculescu_step_core hsub exp x hx lam n
  exact ⟨cuculescuProj_mem hsub exp hmono x hx lam (n + 1),
    isStarProjection_cuculescuProj hsub exp x hx lam (n + 1), hc.1,
    sub_mem (hmono (Nat.le_succ n) (cuculescuProj_mem hsub exp hmono x hx lam n))
      (cuculescuProj_mem hsub exp hmono x hx lam (n + 1)),
    hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2⟩

/-- Horizon bounds $q_m x_k q_m \le \lambda q_m$ and $\|q_m x_k q_m\| \le \lambda$ for
$1 \le k \le m$ and $\lambda > 0$. -/
theorem cuculescu_horizon_bounds (x : M) (hx : 0 ≤ x) {lam : ℝ} (hlam : 0 < lam) {k m : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) :
    let q := cuculescuProj hsub exp x hx lam
    q m * martingaleElem hsub exp k x * q m ≤ (lam : ℂ) • q m ∧
      ‖q m * martingaleElem hsub exp k x * q m‖ ≤ lam := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hqm := isStarProjection_cuculescuProj hsub exp x hx lam m
  have hord := projle_conjugate_le_smul hqm
    (isStarProjection_cuculescuProj hsub exp x hx lam (n + 1))
    (projLe_cuculescuProj_of_le hsub exp x hx lam hkm)
    (cuculescu_step_core hsub exp x hx lam n).2.2.1
  exact ⟨hord, (CStarAlgebra.norm_le_iff_le_algebraMap _ hlam.le
    (hqm.isSelfAdjoint.conjugate_nonneg (martingaleElem_nonneg hsub exp (n + 1) hx))).mpr
    (by simpa [Algebra.algebraMap_eq_smul_one, Complex.real_smul] using
      hord.trans (smul_le_smul_of_nonneg_left (sub_nonneg.mp hqm.one_sub.nonneg)
        (Complex.zero_le_real.mpr hlam.le)))⟩

/-- Infinite-horizon bounds $q_\infty x_k q_\infty \le \lambda q_\infty$ and
$\|q_\infty x_k q_\infty\| \le \lambda$ for all $k \ge 1$ and $\lambda > 0$. -/
theorem norm_cuculescuInfProj_martingaleElem_le (x : M) (hx : 0 ≤ x) {lam : ℝ} (hlam : 0 < lam)
    {k : ℕ} (hk : 1 ≤ k) :
    let qInf := cuculescuInfProj hsub exp x hx lam
    qInf * martingaleElem hsub exp k x * qInf ≤ (lam : ℂ) • qInf ∧
      ‖qInf * martingaleElem hsub exp k x * qInf‖ ≤ lam := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hqInf := isStarProjection_cuculescuInfProj hsub exp x hx lam
  have hle : StarProjection.ProjLe (cuculescuInfProj hsub exp x hx lam)
      (cuculescuProj hsub exp x hx lam (n + 1)) := by
    rw [cuculescuInfProj_def]
    exact projLe_projInfFamily (fun j : ℕ ↦ cuculescuProj hsub exp x hx lam (j + 1))
      (fun _ ↦ isStarProjection_cuculescuProj _ _ _ _ _ _) n
  have hord := projle_conjugate_le_smul hqInf
    (isStarProjection_cuculescuProj hsub exp x hx lam (n + 1)) hle
    (cuculescu_step_core hsub exp x hx lam n).2.2.1
  exact ⟨hord, (CStarAlgebra.norm_le_iff_le_algebraMap _ hlam.le
    (hqInf.isSelfAdjoint.conjugate_nonneg (martingaleElem_nonneg hsub exp (n + 1) hx))).mpr
    (by simpa [Algebra.algebraMap_eq_smul_one, Complex.real_smul] using
      hord.trans (smul_le_smul_of_nonneg_left (sub_nonneg.mp hqInf.one_sub.nonneg)
        (Complex.zero_le_real.mpr hlam.le)))⟩
end MartingaleAndProjections

/-- **Cuculescu's weak-type $(1, 1)$ maximal inequality:** for every discrete tracial filtration,
$x \in M_+$, $\lambda > 0$, and $m \ge 0$,
$\tau(1_M - q_m) = \sum_{k=1}^m \tau(p_k) \le \lambda^{-1} \tau(x)$. -/
theorem trace_one_sub_cuculescuProj_le {τ : M →ₚ[ℂ] ℂ} {hsub : ∀ k, subalg k ≤ M}
    {exp : ∀ k, CStarConditionalExpectation (inclusion (hsub k))}
    (hF : IsTracialFiltration τ subalg hsub exp)
    (x : M) (hx : 0 ≤ x) {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    τ (1 - cuculescuProj hsub exp x hx lam m) =
        ∑ k ∈ Finset.Icc 1 m, τ (cuculescuInc hsub exp x hx lam k) ∧
      τ (1 - cuculescuProj hsub exp x hx lam m) ≤ ((lam⁻¹ : ℝ) : ℂ) * τ x := by
  let q := cuculescuProj hsub exp x hx lam; let p := cuculescuInc hsub exp x hx lam
  have htr_sum : τ (1 - q m) = ∑ k ∈ Finset.Icc 1 m, τ (p k) := by
    rw [← sum_cuculescuInc_eq_one_sub hsub exp x hx lam m, map_sum]
  refine ⟨htr_sum, ?_⟩
  have hstep_tr : ∀ k ∈ Finset.Icc 1 m, (lam : ℂ) * τ (p k) ≤ τ (p k * x * p k) := fun k hk ↦ by
    have hstep := cuculescu_step_properties hsub exp hF.monotone x hx lam (Finset.mem_Icc.mp hk).1
    let pSub : subalg k := ⟨(p k : H →L[ℂ] H), hstep.2.2.2.1⟩
    have hp_eq : p k = inclusion (hsub k) pSub := Subtype.ext rfl
    have hbimod : p k * martingaleElem hsub exp k x * p k =
        inclusion (hsub k) (exp k (p k * x * p k)) := by
      rw [martingaleElem_def, hp_eq, ← map_mul, ← map_mul, ← (exp k).map_mul_left,
        ← (exp k).map_mul_right, mul_assoc]
    calc (lam : ℂ) * τ (p k) = τ ((lam : ℂ) • p k) := by rw [map_smul, smul_eq_mul]
      _ ≤ τ (p k * martingaleElem hsub exp k x * p k) := τ.monotone hstep.2.2.2.2.2.2.1
      _ = τ (p k * x * p k) := by rw [hbimod, hF.isTracePreserving k]
  let s : M := CFC.sqrt x; have hs_mul : s * s = x := CFC.sqrt_mul_sqrt_self x hx
  have htr_s : ∀ r : M, IsStarProjection r → τ (r * x * r) = τ (s * r * s) := fun r hr ↦ by
    calc τ (r * x * r) = τ ((r * s) * (s * r)) := by rw [← hs_mul]; simp only [mul_assoc]
      _ = τ ((s * r) * (r * s)) := hF.isTracialState.map_mul_comm (r * s) (s * r)
      _ = τ (s * r * s) := by
          rw [mul_assoc s r (r * s), ← mul_assoc r r s, hr.isIdempotentElem.eq, ← mul_assoc]
  have hsum_le : (lam : ℂ) * τ (1 - q m) ≤ τ x := by
    calc (lam : ℂ) * τ (1 - q m) = ∑ k ∈ Finset.Icc 1 m, (lam : ℂ) * τ (p k) := by
          rw [htr_sum, Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.Icc 1 m, τ (p k * x * p k) := Finset.sum_le_sum hstep_tr
      _ = ∑ k ∈ Finset.Icc 1 m, τ (s * p k * s) :=
          Finset.sum_congr rfl fun k _ ↦ htr_s (p k) (isStarProjection_cuculescuInc _ _ _ _ _ k)
      _ = τ ((1 - q m) * x * (1 - q m)) := by
          rw [← map_sum, ← Finset.sum_mul, ← Finset.mul_sum,
            sum_cuculescuInc_eq_one_sub hsub exp x hx lam m,
            ← htr_s (1 - q m) (isStarProjection_cuculescuProj _ _ _ _ _ m).one_sub]
      _ ≤ τ x := trace_proj_mul_proj_le hF.isTracialState
          (isStarProjection_cuculescuProj _ _ _ _ _ m).one_sub hx
  have hmul := mul_le_mul_of_nonneg_left hsum_le (Complex.zero_le_real.mpr (inv_nonneg.mpr hlam.le))
  rwa [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hlam.ne', Complex.ofReal_one,
    one_mul] at hmul

/-- **Infinite-horizon Cuculescu weak-type $(1, 1)$ bound:** when $\tau(1_M - q_\infty) =
\sup_{m \ge 1} \tau(1_M - q_m)$, $\tau(1_M - q_\infty) \le \lambda^{-1} \tau(x)$. -/
theorem trace_one_sub_cuculescuInfProj_le {τ : M →ₚ[ℂ] ℂ} {hsub : ∀ k, subalg k ≤ M}
    {exp : ∀ k, CStarConditionalExpectation (inclusion (hsub k))}
    (hF : IsTracialFiltration τ subalg hsub exp) (x : M) (hx : 0 ≤ x) {lam : ℝ} (hlam : 0 < lam)
    (hnorm : IsLUB (Set.range fun m : ℕ ↦
      τ (1 - cuculescuProj hsub exp x hx lam (m + 1)))
      (τ (1 - cuculescuInfProj hsub exp x hx lam))) :
    τ (1 - cuculescuInfProj hsub exp x hx lam) ≤ ((lam⁻¹ : ℝ) : ℂ) * τ x := by
  rw [isLUB_le_iff hnorm]; rintro _ ⟨m, rfl⟩
  exact (trace_one_sub_cuculescuProj_le hF x hx hlam (m + 1)).2

/-! ### Section 2: Noncommutative Calderón–Zygmund Decomposition -/

/-- The Calderón–Zygmund good part $g = q_m x q_m + \sum_{k=1}^m p_k x_k p_k$ is nonnegative for
every $x \ge 0$. -/
theorem czGood_nonneg {hsub : ∀ k, subalg k ≤ M}
    (exp : ∀ k, CStarConditionalExpectation (inclusion (hsub k)))
    (x : M) (hx : 0 ≤ x) (lam : ℝ) (m : ℕ) :
    0 ≤ czGood hsub exp x hx lam m := by
  rw [czGood_def]
  exact add_nonneg ((isStarProjection_cuculescuProj _ _ _ _ _ m).isSelfAdjoint.conjugate_nonneg hx)
    (Finset.sum_nonneg fun k _ ↦
      (isStarProjection_cuculescuInc _ _ _ _ _ k).isSelfAdjoint.conjugate_nonneg
        (martingaleElem_nonneg hsub exp k hx))

/-- **Noncommutative Calderón–Zygmund decomposition:** $x = g + \sum_{k=1}^m b_k$, $0 \le g$,
$\tau(g) = \tau(x)$, $E_j(b_k) = 0$ ($1 \le j \le k$), and $\tau(b_k) = 0$ ($1 \le k$). -/
theorem cz_decomposition {τ : M →ₚ[ℂ] ℂ} {hsub : ∀ k, subalg k ≤ M}
    {exp : ∀ k, CStarConditionalExpectation (inclusion (hsub k))}
    (hF : IsTracialFiltration τ subalg hsub exp) (x : M) (hx : 0 ≤ x) (lam : ℝ) (m : ℕ) :
    x = czGood hsub exp x hx lam m + ∑ k ∈ Finset.Icc 1 m, czBad hsub exp x hx lam k ∧
      0 ≤ czGood hsub exp x hx lam m ∧ τ (czGood hsub exp x hx lam m) = τ x ∧
      (∀ ⦃j k : ℕ⦄, 1 ≤ k → j ≤ k → exp j (czBad hsub exp x hx lam k) = 0) ∧
      ∀ ⦃k : ℕ⦄, 1 ≤ k → τ (czBad hsub exp x hx lam k) = 0 := by
  let q := cuculescuProj hsub exp x hx lam; let p := cuculescuInc hsub exp x hx lam
  have hdecomp : ∀ n : ℕ,
      x = czGood hsub exp x hx lam n + ∑ k ∈ Finset.Icc 1 n, czBad hsub exp x hx lam k := by
    have hstep : ∀ k : ℕ, q k * x * q k - q (k + 1) * x * q (k + 1) =
        p (k + 1) * martingaleElem hsub exp (k + 1) x * p (k + 1) +
          czBad hsub exp x hx lam (k + 1) := fun k ↦ by
      have hqk : q k = p (k + 1) + q (k + 1) := by
        change q k = (q k - q (k + 1)) + q (k + 1); abel
      rw [czBad_def]
      change q k * x * q k - q (k + 1) * x * q (k + 1) =
        p (k + 1) * martingaleElem hsub exp (k + 1) x * p (k + 1) +
          (p (k + 1) * (x - martingaleElem hsub exp (k + 1) x) * p (k + 1) +
            p (k + 1) * x * q (k + 1) + q (k + 1) * x * p (k + 1))
      rw [hqk]; noncomm_ring
    intro n; induction n with
    | zero => simp [czGood_def]
    | succ n ih =>
      rw [czGood_def] at ih ⊢
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), Finset.sum_Icc_succ_top (Nat.succ_pos n)]
      refine ih.trans ?_
      have hsplit : q n * x * q n = q (n + 1) * x * q (n + 1) +
          (q n * x * q n - q (n + 1) * x * q (n + 1)) := by abel
      change q n * x * q n + (∑ k ∈ Finset.Icc 1 n, p k * martingaleElem hsub exp k x * p k) +
          ∑ k ∈ Finset.Icc 1 n, czBad hsub exp x hx lam k = _
      rw [hsplit, hstep n]; abel
  have hnonneg : 0 ≤ czGood hsub exp x hx lam m := czGood_nonneg exp x hx lam m
  have hexp_bad : ∀ ⦃j k : ℕ⦄, 1 ≤ k → j ≤ k → exp j (czBad hsub exp x hx lam k) = 0 := by
    intro j k hk hjk
    have hexpk : exp k (czBad hsub exp x hx lam k) = 0 := by
      apply (exp k).inclusion_injective
      rw [map_zero, czBad_def, map_add, map_add, map_add, map_add]
      have hstep := cuculescu_step_properties hsub exp hF.monotone x hx lam hk
      let qSub : subalg k := ⟨(q k : H →L[ℂ] H), hstep.1⟩
      let pSub : subalg k := ⟨(p k : H →L[ℂ] H), hstep.2.2.2.1⟩
      have hq_eq : cuculescuProj hsub exp x hx lam k = inclusion (hsub k) qSub := Subtype.ext rfl
      have hp_eq : cuculescuInc hsub exp x hx lam k = inclusion (hsub k) pSub := Subtype.ext rfl
      have ht1 : inclusion (hsub k) (exp k (cuculescuInc hsub exp x hx lam k *
          (x - martingaleElem hsub exp k x) * cuculescuInc hsub exp x hx lam k)) = 0 := by
        rw [hp_eq, martingaleElem_def, (exp k).map_mul_right, (exp k).map_mul_left,
          (exp k).map_sub_inclusion, mul_zero, zero_mul, map_zero]
      have ht2 : inclusion (hsub k) (exp k (cuculescuInc hsub exp x hx lam k * x *
          cuculescuProj hsub exp x hx lam k)) = 0 := by
        rw [hp_eq, hq_eq, (exp k).map_mul_right, (exp k).map_mul_left, map_mul, map_mul,
          ← hp_eq, ← hq_eq, ← martingaleElem_def, hstep.2.2.2.2.2.2.2.1]
      have ht3 : inclusion (hsub k) (exp k (cuculescuProj hsub exp x hx lam k * x *
          cuculescuInc hsub exp x hx lam k)) = 0 := by
        rw [hp_eq, hq_eq, (exp k).map_mul_right, (exp k).map_mul_left, map_mul, map_mul,
          ← hp_eq, ← hq_eq, ← martingaleElem_def, hstep.2.2.2.2.2.2.2.2]
      rw [ht1, ht2, ht3, add_zero, add_zero]
    rw [← hF.tower hjk, hexpk, map_zero, map_zero]
  have htr_bad : ∀ ⦃k : ℕ⦄, 1 ≤ k → τ (czBad hsub exp x hx lam k) = 0 := fun k hk ↦ by
    rw [← hF.isTracePreserving k, hexp_bad hk le_rfl, map_zero, map_zero]
  have htr_good : τ (czGood hsub exp x hx lam m) = τ x := by
    conv_rhs => rw [hdecomp m]
    rw [map_add, map_sum, Finset.sum_eq_zero fun k hk ↦ htr_bad (Finset.mem_Icc.mp hk).1, add_zero]
  exact ⟨hdecomp m, hnonneg, htr_good, hexp_bad, htr_bad⟩

/-- **Boundedness of the Calderón–Zygmund good part:** under $x \in M_m$ ($m \ge 1$), regularity
$x_k \le \kappa x_{k-1}$ ($2 \le k \le m$, $\kappa \ge 1$), and $x_1 \le \lambda 1_M$
($\lambda > 0$), $g \le \kappa\lambda 1_M$ and $\|g\| \le \kappa\lambda$. -/
theorem czGood_le_and_norm_le {hsub : ∀ k, subalg k ≤ M}
    (exp : ∀ k, CStarConditionalExpectation (inclusion (hsub k)))
    (x : M) (hx : 0 ≤ x) {lam κ : ℝ} (hlam : 0 < lam) (hκ : 1 ≤ κ)
    {m : ℕ} (hm : 1 ≤ m) (hx_mem : (x : H →L[ℂ] H) ∈ subalg m)
    (hreg : ∀ k : ℕ, 2 ≤ k → k ≤ m →
      martingaleElem hsub exp k x ≤ (κ : ℂ) • martingaleElem hsub exp (k - 1) x)
    (hx1 : martingaleElem hsub exp 1 x ≤ (lam : ℂ) • (1 : M)) :
    czGood hsub exp x hx lam m ≤ ((κ * lam : ℝ) : ℂ) • (1 : M) ∧
      ‖czGood hsub exp x hx lam m‖ ≤ κ * lam := by
  let q := cuculescuProj hsub exp x hx lam; let p := cuculescuInc hsub exp x hx lam
  have hxm : martingaleElem hsub exp m x = x := by
    rw [martingaleElem_def, ← (Subtype.ext rfl : inclusion (hsub m) ⟨(x : H →L[ℂ] H), hx_mem⟩ = x),
      (exp m).map_inclusion]
  have hqm := isStarProjection_cuculescuProj hsub exp x hx lam m
  have hlam_c : (lam : ℂ) ≤ ((κ * lam : ℝ) : ℂ) := by
    rw [← sub_nonneg, ← Complex.ofReal_sub]
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr (le_mul_of_one_le_left hlam.le hκ))
  have hhead : q m * x * q m ≤ ((κ * lam : ℝ) : ℂ) • q m := by
    calc q m * x * q m = q m * martingaleElem hsub exp m x * q m := by rw [hxm]
      _ ≤ (lam : ℂ) • q m := (cuculescu_horizon_bounds hsub exp x hx hlam hm le_rfl).1
      _ ≤ ((κ * lam : ℝ) : ℂ) • q m := smul_le_smul_of_nonneg_right hlam_c hqm.nonneg
  have hterm : ∀ k ∈ Finset.Icc 1 m,
      p k * martingaleElem hsub exp k x * p k ≤ ((κ * lam : ℝ) : ℂ) • p k := fun k hk ↦ by
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · have hp1_zero : p 1 = 0 := by
        have hstep1 := (cuculescuProj_succ_eq_projMeet hsub exp x hx lam 0).1
        have hy0_eq : cuculescuProj hsub exp x hx lam 0 *
            martingaleElem hsub exp (0 + 1) x * cuculescuProj hsub exp x hx lam 0 =
            martingaleElem hsub exp 1 x := by rw [cuculescuProj_zero, one_mul, mul_one]
        have hspec1 := spectralProjLe_eq_one_of_le
          ((isStarProjection_cuculescuProj hsub exp x hx lam 0).isSelfAdjoint.conjugate_nonneg
            (martingaleElem_nonneg hsub exp (0 + 1) hx)) (hy0_eq.symm ▸ hx1)
        change cuculescuProj hsub exp x hx lam 0 - cuculescuProj hsub exp x hx lam 1 = 0
        rw [hstep1, hspec1, cuculescuProj_zero, mul_one, sub_self]
      rw [hp1_zero, zero_mul, mul_zero, smul_zero]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hk2)
      have hpk_proj := isStarProjection_cuculescuInc hsub exp x hx lam (n + 2)
      have h1 := hpk_proj.isSelfAdjoint.conjugate_le_conjugate
        (hreg (n + 2) (Nat.le_add_left 2 n) hkm : martingaleElem hsub exp (n + 2) x ≤
          (κ : ℂ) • martingaleElem hsub exp (n + 1) x)
      have h2 := smul_le_smul_of_nonneg_left
        (projle_conjugate_le_smul hpk_proj
          (isStarProjection_cuculescuProj hsub exp x hx lam (n + 1))
          (projLe_cuculescuInc_succ hsub exp x hx lam (n + 1))
          (cuculescu_step_core hsub exp x hx lam n).2.2.1)
        (Complex.zero_le_real.mpr (zero_le_one.trans hκ))
      rw [smul_smul, ← Complex.ofReal_mul] at h2
      exact h1.trans (by rwa [mul_smul_comm, smul_mul_assoc])
  have hgood_le : czGood hsub exp x hx lam m ≤ ((κ * lam : ℝ) : ℂ) • (1 : M) := by
    rw [czGood_def]
    exact (add_le_add hhead (Finset.sum_le_sum hterm)).trans_eq (by
      rw [← Finset.smul_sum, ← smul_add, sum_cuculescuInc_eq_one_sub hsub exp x hx lam m,
        add_sub_cancel])
  exact ⟨hgood_le, (CStarAlgebra.norm_le_iff_le_algebraMap _
    (mul_nonneg (zero_le_one.trans hκ) hlam.le) (czGood_nonneg exp x hx lam m)).mpr
    (by simpa only [Algebra.algebraMap_eq_smul_one, Complex.coe_smul] using hgood_le)⟩
end CuculescuProcess

/-! ### Section 3: Yeadon's Maximal Ergodic Inequality and Two-Dimensional Witnesses -/

section Yeadon
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- A positive linear functional $\tau : M \to \mathbb{C}$ on a concrete von Neumann algebra
$M \subseteq \mathcal{B}(H)$ is *normal* (ultraweakly continuous) if it is continuous with respect
to the ultraweak operator topology restricted to $M$. -/
def IsNormal (τ : M →ₚ[ℂ] ℂ) : Prop :=
  Continuous fun a : {A : ContinuousLinearMapUltraweak ℂ H H // A.toCLM ∈ M} ↦
    τ ⟨a.1.toCLM, a.2⟩

/-- Cesàro ergodic average $A_n(x) \coloneqq n^{-1} \sum_{k=0}^{n-1} T^k(x)$ of $T : M \to M$. -/
noncomputable def cesaroAvg (T : M →ₚ[ℂ] M) (n : ℕ) (x : M) : M :=
  (((n : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k ∈ Finset.range n, (T.toLinearMap ^ k) x

/-- Definitional unfolding of `cesaroAvg`. -/
lemma cesaroAvg_def (T : M →ₚ[ℂ] M) (n : ℕ) (x : M) :
    cesaroAvg T n x = (((n : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k ∈ Finset.range n, (T.toLinearMap ^ k) x := rfl

private lemma pow_positiveLinearMap_nonneg (T : M →ₚ[ℂ] M) (k : ℕ) {x : M} (hx : 0 ≤ x) :
    0 ≤ (T.toLinearMap ^ k) x := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact map_nonneg T ih

/-- The Cesàro average of a positive operator under a positive linear map is positive. -/
lemma cesaroAvg_nonneg (T : M →ₚ[ℂ] M) (n : ℕ) {x : M} (hx : 0 ≤ x) : 0 ≤ cesaroAvg T n x :=
  smul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg n)))
    (Finset.sum_nonneg fun k _ ↦ pow_positiveLinearMap_nonneg T k hx)

/-- Positivity, unital sub-invariance, trace contractivity, and weak-type $(1, 1)$ bound for
Cesàro averages $A_n(x)$ ($n \ge 1$). -/
theorem cesaro_properties {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (T : M →ₚ[ℂ] M) (hT1 : T 1 ≤ 1)
    (hTτ : ∀ y : M, 0 ≤ y → τ (T y) ≤ τ y) {n : ℕ} (hn : 1 ≤ n) {x : M} (hx : 0 ≤ x)
    {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ cesaroAvg T n x ∧ cesaroAvg T n 1 ≤ 1 ∧ τ (cesaroAvg T n x) ≤ τ x ∧
      τ (spectralProjGt (cesaroAvg T n x) (cesaroAvg_nonneg T n hx) lam) ≤
        ((lam⁻¹ : ℝ) : ℂ) * τ x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hinv_nn : (0 : ℂ) ≤ (((n : ℝ)⁻¹ : ℝ) : ℂ) :=
    Complex.zero_le_real.mpr (inv_nonneg.mpr hn_pos.le)
  have hpow1 : ∀ k : ℕ, (T.toLinearMap ^ k) 1 ≤ 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact (T.monotone ih).trans hT1
  have hpowτ : ∀ k : ℕ, τ ((T.toLinearMap ^ k) x) ≤ τ x := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact (hTτ _ (pow_positiveLinearMap_nonneg T k hx)).trans ih
  have hone : cesaroAvg T n 1 ≤ 1 := by
    rw [cesaroAvg_def]
    refine (smul_le_smul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hpow1 k) hinv_nn).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀ hn_pos.ne',
      Complex.ofReal_one, one_smul]
  have htr : τ (cesaroAvg T n x) ≤ τ x := by
    rw [cesaroAvg_def, map_smul, map_sum, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hpowτ k) hinv_nn).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀ hn_pos.ne',
      Complex.ofReal_one, one_mul]
  exact ⟨cesaroAvg_nonneg T n hx, hone, htr,
    (trace_spectralProjGt_le hτ (cesaroAvg_nonneg T n hx) hlam).trans
      (mul_le_mul_of_nonneg_left htr (Complex.zero_le_real.mpr (inv_nonneg.mpr hlam.le)))⟩

private lemma tracial_mul_nonneg {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) {a b : M}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ τ (a * b) := by
  have heq : τ (a * b) = τ (CFC.sqrt a * b * CFC.sqrt a) := by
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self a ha, mul_assoc, hτ.map_mul_comm (CFC.sqrt a)]
  exact heq ▸ map_nonneg τ ((CFC.sqrt_nonneg a).isSelfAdjoint.conjugate_nonneg hb)
private lemma tracial_mul_le_right {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) {a b : M}
    (ha1 : a ≤ 1) (hb : 0 ≤ b) : τ (a * b) ≤ τ b := by
  rw [← sub_nonneg, ← map_sub, show b - a * b = (1 - a) * b by rw [sub_mul, one_mul]]
  exact tracial_mul_nonneg hτ (sub_nonneg.mpr ha1) hb
private lemma tracial_mul_eq_zero_of_proj_trace_zero {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {p : M} (hp : IsStarProjection p) (hp0 : τ p = 0) (y : M) :
    τ (p * y) = 0 ∧ τ (y * p) = 0 := by
  have hcs := PositiveLinearMap.norm_map_star_mul_sq_le τ p y
  rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq, hp0, norm_zero, zero_mul] at hcs
  have h1 : τ (p * y) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (τ (p * y))])
  exact ⟨h1, by rwa [hτ.map_mul_comm]⟩
private lemma norm_le_one_of_nonneg_le_one {x : M} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖(x : H →L[ℂ] H)‖ ≤ 1 :=
  (CStarAlgebra.norm_le_iff_le_algebraMap _ zero_le_one (Subtype.coe_le_coe.mpr hx0)).mpr
    (by simpa using Subtype.coe_le_coe.mpr hx1)
private lemma split_by_proj_of_commute {a p : M} (hp : IsStarProjection p) (hcomm : Commute a p) :
    a = p * a * p + (1 - p) * a * (1 - p) := by
  have h : p * a * p = p * a := by rw [← hcomm.eq, mul_assoc, hp.isIdempotentElem.eq]
  rw [sub_mul, one_mul, mul_sub, mul_one, sub_mul, hcomm.eq, h]; abel
private abbrev WotSub (M : VonNeumannAlgebra H) := {A : H →WOT[ℂ] H // A.toCLM ∈ M}
private abbrev toVN {M : VonNeumannAlgebra H} (a : WotSub M) : M := ⟨a.1.toCLM, a.2⟩
private abbrev ofVN {M : VonNeumannAlgebra H} (x : M) : WotSub M :=
  ⟨ContinuousLinearMapWOT.ofCLM (x : H →L[ℂ] H), x.2⟩
private lemma isNormal_tendsto_of_tendsto_wot {τ : M →ₚ[ℂ] ℂ} (hnorm : IsNormal τ)
    {α : Type*} {l : Filter α} {f : α → M} {x : M} {C : ℝ}
    (hbdd : ∀ᶠ a in l, ‖(f a : H →L[ℂ] H)‖ ≤ C)
    (hwot : Filter.Tendsto (fun a ↦ ContinuousLinearMapWOT.ofCLM (f a : H →L[ℂ] H)) l
      (nhds (ContinuousLinearMapWOT.ofCLM (x : H →L[ℂ] H)))) :
    Filter.Tendsto (fun a ↦ τ (f a)) l (nhds (τ x)) := by
  let fuw : α → ContinuousLinearMapUltraweak ℂ H H :=
    fun a ↦ ContinuousLinearMapUltraweak.ofCLM (f a : H →L[ℂ] H)
  let xuw := ContinuousLinearMapUltraweak.ofCLM (x : H →L[ℂ] H)
  have huw : Filter.Tendsto fuw l (nhds xuw) :=
    (ContinuousLinearMapUltraweak.tendsto_iff_tendsto_toWOT_of_eventually_norm_le
      (f := fuw) (A := xuw) hbdd).2 hwot
  have hsub : Filter.Tendsto
      (fun a ↦ (⟨fuw a, (f a).2⟩ : {A : ContinuousLinearMapUltraweak ℂ H H // A.toCLM ∈ M}))
      l (nhds ⟨xuw, x.2⟩) := tendsto_subtype_rng.2 huw
  exact (hnorm.tendsto ⟨xuw, x.2⟩).comp hsub
private lemma isNormal_tendsto_mul_right_of_tendsto_wot {τ : M →ₚ[ℂ] ℂ} (hnorm : IsNormal τ)
    {α : Type*} {l : Filter α} {f : α → M} {x : M} (y : M) {C : ℝ}
    (hbdd : ∀ᶠ a in l, ‖(f a : H →L[ℂ] H)‖ ≤ C)
    (hwot : Filter.Tendsto (fun a ↦ ContinuousLinearMapWOT.ofCLM (f a : H →L[ℂ] H)) l
      (nhds (ContinuousLinearMapWOT.ofCLM (x : H →L[ℂ] H)))) :
    Filter.Tendsto (fun a ↦ τ (f a * y)) l (nhds (τ (x * y))) :=
  isNormal_tendsto_of_tendsto_wot hnorm (C := C * ‖(y : H →L[ℂ] H)‖)
    (hbdd.mono fun _ ha ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _)))
    (by
      rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto] at hwot ⊢
      exact fun u v ↦ by simpa [mul_apply_eq_comp] using hwot ((y : H →L[ℂ] H) u) v)
private lemma isClosed_wot_nonneg : IsClosed {A : H →WOT[ℂ] H | (0 : H →L[ℂ] H) ≤ A.toCLM} := by
  have heq : {A : H →WOT[ℂ] H | (0 : H →L[ℂ] H) ≤ A.toCLM} =
      ⋂ v : H, {A : H →WOT[ℂ] H | 0 ≤ ⟪v, A.toCLM v⟫_ℂ} := Set.ext fun A ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, ContinuousLinearMap.nonneg_iff_isPositive,
      ContinuousLinearMap.isPositive_iff_complex]
    refine forall_congr' fun v ↦ ?_
    have hconj : ⟪v, A.toCLM v⟫_ℂ = starRingEnd ℂ ⟪A.toCLM v, v⟫_ℂ := (inner_conj_symm _ _).symm
    rw [hconj, Complex.nonneg_iff, Complex.conj_re, Complex.conj_im, Complex.ext_iff]
    simp [RCLike.re_to_complex, eq_comm, and_comm]
  exact heq ▸ isClosed_iInter fun v ↦ isClosed_Ici.preimage
    (ContinuousLinearMapWOT.continuous_inner_apply continuous_id v v)

private lemma isCompact_wot_unitInterval (M : VonNeumannAlgebra H) :
    IsCompact {a : WotSub M | 0 ≤ toVN a ∧ toVN a ≤ 1} := by
  have hB : IsCompact (Subtype.val ⁻¹' (ContinuousLinearMapWOT.ofCLM ''
      ((M : Set (H →L[ℂ] H)) ∩ Metric.closedBall (0 : H →L[ℂ] H) 1)) : Set (WotSub M)) :=
    (Topology.IsInducing.subtypeVal (t := {A : H →WOT[ℂ] H | A.toCLM ∈ M})).isCompact_preimage'
      (M.isCompact_image_ofCLM_inter_closedBall 0 1)
      (by rintro _ ⟨T, ⟨hTM, _⟩, rfl⟩; exact ⟨⟨ContinuousLinearMapWOT.ofCLM T, hTM⟩, rfl⟩)
  have hc1 : IsClosed {a : WotSub M | 0 ≤ toVN a} := by
    rw [show {a : WotSub M | 0 ≤ toVN a} =
        Subtype.val ⁻¹' {A : H →WOT[ℂ] H | (0 : H →L[ℂ] H) ≤ A.toCLM} from Set.ext fun _ ↦ by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]; exact Subtype.coe_le_coe.symm]
    exact isClosed_wot_nonneg.preimage continuous_subtype_val
  have hc2 : IsClosed {a : WotSub M | toVN a ≤ 1} := by
    rw [show {a : WotSub M | toVN a ≤ 1} =
        (fun a : WotSub M ↦ ContinuousLinearMapWOT.ofCLM (1 : H →L[ℂ] H) - a.1) ⁻¹'
          {A : H →WOT[ℂ] H | (0 : H →L[ℂ] H) ≤ A.toCLM} from
      Set.ext fun _ ↦ by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        rw [← sub_nonneg, ← Subtype.coe_le_coe]; rfl]
    exact isClosed_wot_nonneg.preimage (continuous_const.sub continuous_subtype_val)
  exact hB.of_isClosed_subset (hc1.inter hc2) fun a ha ↦ ⟨a.1.toCLM, ⟨a.2, by
    rw [Metric.mem_closedBall, dist_zero_right]; exact norm_le_one_of_nonneg_le_one ha.1 ha.2⟩,
    ContinuousLinearMapWOT.ofCLM_toCLM a.1⟩

private lemma isCompact_wot_simplex (M : VonNeumannAlgebra H) (N : ℕ) :
    IsCompact {f : Fin N → WotSub M | (∀ i, 0 ≤ toVN (f i)) ∧ (∑ i : Fin N, toVN (f i)) ≤ 1} := by
  have hc1 : IsClosed {f : Fin N → WotSub M | ∀ i, 0 ≤ toVN (f i)} := by
    rw [show {f : Fin N → WotSub M | ∀ i, 0 ≤ toVN (f i)} =
        ⋂ i : Fin N, (fun f : Fin N → WotSub M ↦ (f i).1) ⁻¹'
          {A : H →WOT[ℂ] H | (0 : H →L[ℂ] H) ≤ A.toCLM} from Set.ext fun _ ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
      exact forall_congr' fun _ ↦ Subtype.coe_le_coe.symm]
    exact isClosed_iInter fun i ↦ isClosed_wot_nonneg.preimage
      (continuous_subtype_val.comp (continuous_apply i))
  have hc2 : IsClosed {f : Fin N → WotSub M | (∑ i : Fin N, toVN (f i)) ≤ 1} := by
    have hsum : Continuous (fun f : Fin N → WotSub M ↦ ∑ i : Fin N, (f i).1) :=
      continuous_finsetSum Finset.univ fun i _ ↦ continuous_subtype_val.comp (continuous_apply i)
    rw [show {f : Fin N → WotSub M | (∑ i : Fin N, toVN (f i)) ≤ 1} =
        (fun f : Fin N → WotSub M ↦
          ContinuousLinearMapWOT.ofCLM (1 : H →L[ℂ] H) - ∑ i : Fin N, (f i).1) ⁻¹'
          {A : H →WOT[ℂ] H | (0 : H →L[ℂ] H) ≤ A.toCLM} from Set.ext fun f ↦ by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]; rw [← sub_nonneg, ← Subtype.coe_le_coe]
      have hcoe : ((∑ i : Fin N, toVN (f i) : M) : H →L[ℂ] H) = (∑ i : Fin N, (f i).1).toCLM :=
        Finset.induction_on Finset.univ rfl fun a s ha ih ↦ by
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ContinuousLinearMapWOT.toCLM_add, ← ih]
          rfl
      change (0 : H →L[ℂ] H) ≤ 1 - ((∑ i, toVN (f i) : M) : H →L[ℂ] H) ↔ _; rw [hcoe]; rfl]
    exact isClosed_wot_nonneg.preimage (continuous_const.sub hsum)
  exact (isCompact_univ_pi fun _ : Fin N ↦ isCompact_wot_unitInterval M).of_isClosed_subset
    (hc1.inter hc2) fun f ⟨h0, hsum⟩ i _ ↦
      ⟨h0 i, (Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ i)).trans hsum⟩

private lemma tendsto_spectralProjGt_apply (a : M) (ha : 0 ≤ a) (c : ℝ) (v : H) :
    Filter.Tendsto
      (fun k : ℕ ↦ ((spectralProjGt a ha (c + ((k : ℝ) + 1)⁻¹) : M) : H →L[ℂ] H) v)
      Filter.atTop (nhds (((spectralProjGt a ha c : M) : H →L[ℂ] H) v)) := by
  let a₀ : H →L[ℂ] H := a; have ha₀ : 0 ≤ a₀ := Subtype.coe_le_coe.mpr ha
  let _ : IsStarNormal a₀ := ha₀.isSelfAdjoint.isStarNormal
  have hnonneg : ∀ z : spectrum ℂ a₀, 0 ≤ (z : ℂ).re := fun z ↦ by
    rcases (ha₀.isSelfAdjoint.spectrumRestricts.algebraMap_image.symm ▸ z.2 :
      (z : ℂ) ∈ algebraMap ℝ ℂ '' spectrum ℝ a₀) with ⟨r, hr, hrz⟩
    exact (by rw [← hrz]; simp : (z : ℂ).re = r) ▸ spectrum_nonneg_of_nonneg ha₀ hr
  let P := a₀.spectralPVM; let B := (spectralSetLe a₀ c)ᶜ
  let Bk : ℕ → Set (spectrum ℂ a₀) := fun k ↦ (spectralSetLe a₀ (c + ((k : ℝ) + 1)⁻¹))ᶜ
  have hB : MeasurableSet B := (measurableSet_spectralSetLe a₀ c).compl
  have hBk : ∀ k, MeasurableSet (Bk k) := fun k ↦ (measurableSet_spectralSetLe a₀ _).compl
  have hmem : ∀ (r : ℝ) z, z ∈ (spectralSetLe a₀ r)ᶜ ↔ r < (z : ℂ).re := fun r z ↦ by
    simp only [Set.mem_compl_iff, spectralSetLe, Set.mem_ofPred_eq, Set.mem_Icc, hnonneg z,
      true_and, not_le]
  have hmono : Monotone Bk := fun i j hij z hz ↦ by
    rw [hmem] at hz ⊢
    have : ((j : ℝ) + 1)⁻¹ ≤ ((i : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) (by gcongr); linarith
  have hiUnion : ⋃ k : ℕ, Bk k = B := Set.ext fun z ↦ by
    simp only [Set.mem_iUnion, B, Bk, hmem]
    refine ⟨fun ⟨k, hk⟩ ↦ lt_trans (lt_add_of_pos_right c (by positivity)) hk, fun hz ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
    exact ⟨k, by rw [one_div] at hk; linarith⟩
  have hsub : ∀ k, Bk k ⊆ B := fun k ↦ hiUnion ▸ Set.subset_iUnion Bk k
  have hnorm_sq : ∀ k : ℕ, ‖((spectralProjGt a ha (c + ((k : ℝ) + 1)⁻¹) : M) : H →L[ℂ] H) v -
      ((spectralProjGt a ha c : M) : H →L[ℂ] H) v‖ ^ 2 =
      (P.diag v B).toReal - (P.diag v (Bk k)).toReal := fun k ↦ by
    rw [norm_sub_rev]
    have hpe : ∀ r : ℝ, ((spectralProjGt a ha r : M) : H →L[ℂ] H) =
        P.proj (spectralSetLe a₀ r)ᶜ (measurableSet_spectralSetLe a₀ r).compl := fun r ↦
      (P.proj_compl (spectralSetLe a₀ r) (measurableSet_spectralSetLe a₀ r)).symm
    rw [hpe c, hpe (c + ((k : ℝ) + 1)⁻¹)]
    have hadd := P.proj_union (hBk k) (hB.diff (hBk k)) disjoint_sdiff_self_right
    rw [P.proj_congr (Set.union_sdiff_cancel (hsub k)) ((hBk k).union (hB.diff (hBk k))) hB] at hadd
    rw [← sub_apply, (eq_sub_of_add_eq' hadd.symm).symm, P.norm_sq_proj_apply,
      MeasureTheory.measure_sdiff (hsub k) (hBk k).nullMeasurableSet
        (MeasureTheory.measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (MeasureTheory.measure_mono (hsub k))
        (MeasureTheory.measure_ne_top _ _)]
  have hmeas_lim := (ENNReal.tendsto_toReal (MeasureTheory.measure_ne_top _ _)).comp
    (hiUnion ▸ MeasureTheory.tendsto_measure_iUnion_atTop (μ := P.diag v) hmono)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Filter.Tendsto (fun k : ℕ ↦ ‖((spectralProjGt a ha (c + ((k : ℝ) + 1)⁻¹) : M) :
      H →L[ℂ] H) v - ((spectralProjGt a ha c : M) : H →L[ℂ] H) v‖ ^ 2) Filter.atTop (nhds 0) := by
    simp_rw [hnorm_sq]
    simpa [sub_self] using (tendsto_const_nhds (x := (P.diag v B).toReal)).sub hmeas_lim
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

private lemma trace_spectralProjGt_eq_zero_of_forall {τ : M →ₚ[ℂ] ℂ} (hnorm : IsNormal τ)
    (a : M) (ha : 0 ≤ a) (c : ℝ)
    (h0 : ∀ k : ℕ, τ (spectralProjGt a ha (c + ((k : ℝ) + 1)⁻¹)) = 0) :
    τ (spectralProjGt a ha c) = 0 := by
  have hlim := isNormal_tendsto_of_tendsto_wot hnorm
    (f := fun k : ℕ ↦ spectralProjGt a ha (c + ((k : ℝ) + 1)⁻¹)) (x := spectralProjGt a ha c)
    (C := 1) (Filter.Eventually.of_forall fun _ ↦
      let h := isStarProjection_spectralProjGt a ha _
      norm_le_one_of_nonneg_le_one h.nonneg (sub_nonneg.mp h.one_sub.nonneg))
    (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr fun u _ ↦
      tendsto_const_nhds.inner (tendsto_spectralProjGt_apply a ha c u))
  rw [show (fun k : ℕ ↦ τ (spectralProjGt a ha (c + ((k : ℝ) + 1)⁻¹))) = fun _ ↦ 0 from
    funext h0] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

private lemma spectralProjGt_mul_eq_zero_of_mul_eq_zero {a b : M} (ha : 0 ≤ a)
    (hb : IsSelfAdjoint b) (hba : b * a = 0) {r : ℝ} (hr : 0 < r) :
    spectralProjGt a ha r * b = 0 := by
  let q := spectralProjGt a ha r; have hq := isStarProjection_spectralProjGt a ha r
  have hab : a * b = 0 := by
    have := congrArg star hba
    rwa [star_mul, star_zero, ha.isSelfAdjoint.star_eq, hb.star_eq] at this
  have hcomm_q : Commute b q := by
    have hc := commute_spectralProjLe_of_commute ha (by rw [commute_iff_eq, hba, hab]) r
    rw [commute_iff_eq]; change b * (1 - spectralProjLe a ha r) = (1 - spectralProjLe a ha r) * b
    rw [mul_sub, sub_mul, mul_one, one_mul, hc.eq]
  have hle := hb.conjugate_le_conjugate (le_spectralProjGt_mul a ha r)
  have hrhs : b * (q * a * q) * b = 0 := by
    calc b * (q * a * q) * b = (b * q) * (a * (q * b)) := by simp only [mul_assoc]
      _ = q * (b * a) * (b * q) := by rw [hcomm_q.eq]; simp only [mul_assoc]
      _ = 0 := by rw [hba, mul_zero, zero_mul]
  rw [hrhs, mul_smul_comm, smul_mul_assoc] at hle
  have hle0 : b * q * b ≤ 0 := by
    have := smul_le_smul_of_nonneg_left hle (Complex.zero_le_real.mpr (inv_nonneg.mpr hr.le))
    rwa [smul_zero, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne',
      Complex.ofReal_one, one_smul] at this
  exact star_mul_self_eq_zero.mp (by
    rw [star_mul, hb.star_eq, hq.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc q q,
      hq.isIdempotentElem.eq, ← mul_assoc, le_antisymm hle0 (hb.conjugate_nonneg hq.nonneg)])

private lemma spectralProjGt_posPart_props {a : M} (ha : IsSelfAdjoint a) :
    let p := spectralProjGt a⁺ (CFC.posPart_nonneg a) 0
    p * a⁺ = a⁺ ∧ (∀ r : ℝ, 0 < r → spectralProjGt a⁺ (CFC.posPart_nonneg a) r * a⁻ = 0) ∧
      p * a = a⁺ ∧ (1 - p) * a * (1 - p) ≤ 0 := by
  dsimp only; have haPos : 0 ≤ a⁺ := CFC.posPart_nonneg a; let p := spectralProjGt a⁺ haPos 0
  have h1p_eq : 1 - p = spectralProjLe a⁺ haPos 0 := by
    dsimp only [p]; rw [spectralProjGt_def, sub_sub_cancel]
  have hp_aPos : p * a⁺ = a⁺ := by
    have hzero : (1 - p) * a⁺ * (1 - p) = 0 := le_antisymm
      (by rw [h1p_eq]; simpa using spectralProjLe_mul_le a⁺ haPos 0)
      ((isStarProjection_spectralProjGt a⁺ haPos 0).one_sub.isSelfAdjoint.conjugate_nonneg haPos)
    have hcomm : Commute a⁺ (1 - p) := h1p_eq ▸ commute_spectralProjLe a⁺ haPos 0
    have h1p_aPos : (1 - p) * a⁺ = 0 := by
      have hidem := (isStarProjection_spectralProjGt a⁺ haPos 0).one_sub.isIdempotentElem.eq
      calc (1 - p) * a⁺ = ((1 - p) * (1 - p)) * a⁺ := by rw [hidem]
        _ = (1 - p) * ((1 - p) * a⁺) := mul_assoc _ _ _
        _ = (1 - p) * (a⁺ * (1 - p)) := by rw [hcomm.eq]
        _ = 0 := by rw [← mul_assoc, hzero]
    rw [sub_mul, one_mul, sub_eq_zero] at h1p_aPos; exact h1p_aPos.symm
  have hqr_aNeg : ∀ r : ℝ, 0 < r → spectralProjGt a⁺ haPos r * a⁻ = 0 := fun r hr ↦
    spectralProjGt_mul_eq_zero_of_mul_eq_zero haPos (CFC.negPart_nonneg a).isSelfAdjoint
      (CFC.negPart_mul_posPart a) hr
  have hp_aNeg : p * a⁻ = 0 := Subtype.ext <| ContinuousLinearMap.ext fun v ↦ by
    have hlim := tendsto_spectralProjGt_apply a⁺ haPos 0 (((a⁻ : M) : H →L[ℂ] H) v)
    rw [show (fun k : ℕ ↦ ((spectralProjGt a⁺ haPos (0 + ((k : ℝ) + 1)⁻¹) : M) : H →L[ℂ] H)
        (((a⁻ : M) : H →L[ℂ] H) v)) = fun _ ↦ 0 from funext fun k ↦
      (mul_apply_eq_comp _ _ _).symm.trans
        (congrArg (fun z : M ↦ (z : H →L[ℂ] H) v) (hqr_aNeg _ (by positivity)))] at hlim
    exact (mul_apply_eq_comp _ _ _).trans (tendsto_nhds_unique hlim tendsto_const_nhds)
  refine ⟨hp_aPos, hqr_aNeg, ?_, ?_⟩
  · calc p * a = p * (a⁺ - a⁻) := by rw [CFC.posPart_sub_negPart a ha]
      _ = a⁺ := by rw [mul_sub, hp_aPos, hp_aNeg, sub_zero]
  · have h1p_aPos : (1 - p) * a⁺ = 0 := by rw [sub_mul, one_mul, hp_aPos, sub_self]
    have heq : (1 - p) * a * (1 - p) = -((1 - p) * a⁻ * (1 - p)) := by
      calc (1 - p) * a * (1 - p) = (1 - p) * (a⁺ - a⁻) * (1 - p) := by
            rw [CFC.posPart_sub_negPart a ha]
        _ = -((1 - p) * a⁻ * (1 - p)) := by rw [mul_sub (1 - p) a⁺ a⁻, h1p_aPos, zero_sub, neg_mul]
    rw [heq, neg_nonpos]
    exact (isStarProjection_spectralProjGt a⁺ haPos 0).one_sub.isSelfAdjoint.conjugate_nonneg
      (CFC.negPart_nonneg a)

private lemma projLe_of_mul_selfAdjoint_eq {e₀ a : M} (he₀ : IsStarProjection e₀)
    (ha : IsSelfAdjoint a) (hr : a * e₀ = a) {r : ℝ} (hpos : 0 < r) :
    StarProjection.ProjLe (spectralProjGt a⁺ (CFC.posPart_nonneg a) r) e₀ := by
  have haPos : 0 ≤ a⁺ := CFC.posPart_nonneg a
  have haPos_1e : a⁺ * (1 - e₀) = 0 := star_mul_self_eq_zero.mp (by
    have hsq : (a⁺ * a⁺) * (1 - e₀) = 0 := by
      calc (a⁺ * a⁺) * (1 - e₀) = a⁺ * (a⁺ - a⁻) * (1 - e₀) := by
            rw [mul_sub a⁺ a⁺ a⁻, CFC.posPart_mul_negPart, sub_zero]
        _ = a⁺ * (a * (1 - e₀)) := by rw [CFC.posPart_sub_negPart a ha, mul_assoc]
        _ = 0 := by rw [mul_sub, mul_one, hr, sub_self, mul_zero]
    rw [star_mul, haPos.isSelfAdjoint.star_eq, he₀.one_sub.isSelfAdjoint.star_eq, mul_assoc,
      ← mul_assoc a⁺ a⁺, hsq, mul_zero])
  have h1e_aPos : (1 - e₀) * a⁺ = 0 := by
    have := congrArg star haPos_1e
    rwa [star_mul, star_zero, haPos.isSelfAdjoint.star_eq,
      he₀.one_sub.isSelfAdjoint.star_eq] at this
  have hq1e := spectralProjGt_mul_eq_zero_of_mul_eq_zero haPos he₀.one_sub.isSelfAdjoint
    h1e_aPos hpos
  rw [StarProjection.projLe_iff]; rw [mul_sub, mul_one, sub_eq_zero] at hq1e; exact hq1e.symm

private lemma exists_gns_vector_of_le {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {τ : A →ₚ[ℂ] ℂ} (hτ1 : τ 1 = 1) (φ : A →ₚ[ℂ] ℂ)
    (hφ : ∀ b : A, 0 ≤ b → φ b ≤ τ b) : ∃ η : τ.GNS, ∀ b : A, ⟪η, τ.toGNS b⟫_ℂ = φ b := by
  have hφ_bound : ∀ a : A, ‖φ a‖ ≤ 1 * ‖τ.toGNS a‖ := fun a ↦ by
    have hcs := PositiveLinearMap.norm_map_star_mul_sq_le φ (1 : A) a
    simp only [star_one, one_mul] at hcs
    have hφ1 : ‖φ 1‖ ≤ 1 := by
      rw [← Complex.re_eq_norm.2 (map_nonneg φ zero_le_one)]
      exact (Complex.le_def.mp (hτ1 ▸ hφ 1 zero_le_one)).1
    have hφaa : ‖φ (star a * a)‖ ≤ ‖τ.toGNS a‖ ^ 2 := by
      rw [← Complex.re_eq_norm.2 (map_nonneg φ (star_mul_self_nonneg a))]
      have h2 := (Complex.le_def.mp (hφ _ (star_mul_self_nonneg a))).1
      rw [← τ.norm_toGNS_sq a] at h2; simpa [← Complex.ofReal_pow] using h2
    rw [one_mul]; nlinarith [norm_nonneg (φ a), norm_nonneg (τ.toGNS a),
      norm_nonneg (φ (star a * a)), sq_nonneg ‖τ.toGNS a‖]
  refine ⟨(InnerProductSpace.toDual ℂ τ.GNS).symm
    (φ.toLinearMap.extendOfNorm τ.toGNS.toLinearMap), fun b ↦ ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact LinearMap.extendOfNorm_eq τ.denseRange_toGNS ⟨1, hφ_bound⟩ b

private lemma isClosed_toGNS_unitInterval {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hnorm : IsNormal τ) : IsClosed (τ.toGNS '' {c : M | 0 ≤ c ∧ c ≤ 1}) := by
  rw [← isSeqClosed_iff_isClosed]; intro u y hu hlim; choose c hc hcu using hu
  let S1 : Set (WotSub M) := {a | 0 ≤ toVN a ∧ toVN a ≤ 1}
  let f : ℕ → WotSub M := fun n ↦ ofVN (c n)
  have hf : Filter.map f Filter.atTop ≤ Filter.principal S1 :=
    Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall hc))
  obtain ⟨a, ha, hcl⟩ := (isCompact_wot_unitInterval M).exists_clusterPt hf
  have hinner_eq : ∀ b : M, ⟪τ.toGNS b, τ.toGNS (toVN a)⟫_ℂ = ⟪τ.toGNS b, y⟫_ℂ := fun b ↦ by
    have h1 : Filter.Tendsto (fun n ↦ ⟪τ.toGNS b, τ.toGNS (c n)⟫_ℂ) Filter.atTop
        (nhds ⟪τ.toGNS b, y⟫_ℂ) := by simpa [hcu] using (tendsto_const_nhds.inner hlim)
    have hcont : Filter.Tendsto (fun p : WotSub M ↦ τ (toVN p * star b))
        (nhdsWithin a S1) (nhds (τ (toVN a * star b))) :=
      isNormal_tendsto_mul_right_of_tendsto_wot hnorm (f := toVN) (x := toVN a) (star b) (C := 1)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hp ↦
          norm_le_one_of_nonneg_le_one hp.1 hp.2)
        ((continuous_subtype_val.tendsto a).mono_left nhdsWithin_le_nhds)
    have hnb : Filter.NeBot (nhdsWithin a S1 ⊓ Filter.map f Filter.atTop) := by
      rwa [nhdsWithin, inf_assoc, inf_eq_right.mpr hf]
    have hcl_val : ClusterPt (τ (toVN a * star b))
        (Filter.map (fun n ↦ τ (c n * star b)) Filter.atTop) :=
      (hnb.map fun p : WotSub M ↦ τ (toVN p * star b)).mono (le_inf
        ((Filter.map_mono inf_le_left).trans hcont)
        ((Filter.map_mono inf_le_right).trans (by rw [Filter.map_map]; exact le_rfl)))
    have hgns : ∀ z : M, ⟪τ.toGNS b, τ.toGNS z⟫_ℂ = τ (z * star b) := fun z ↦ by
      rw [← hτ.map_mul_comm]; simp [PositiveLinearMap.toGNS_apply,
        UniformSpace.Completion.inner_coe, PositiveLinearMap.preGNS_inner_def]
    simp only [hgns] at h1 ⊢; exact eq_of_nhds_neBot (hcl_val.mono h1)
  exact ⟨toVN a, ha, ext_inner_left ℂ fun v ↦
    closure_minimal (by rintro _ ⟨b, rfl⟩; exact hinner_eq b)
      (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
      (τ.denseRange_toGNS v)⟩

private lemma not_sep_unitInterval_gns {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {φ : M →ₚ[ℂ] ℂ} (hφ : ∀ b : M, 0 ≤ b → φ b ≤ τ b) {η : τ.GNS}
    (hη : ∀ b : M, ⟪η, τ.toGNS b⟫_ℂ = φ b) (b : M)
    (hsep : ∀ c : M, 0 ≤ c → c ≤ 1 →
      (⟪τ.toGNS b, τ.toGNS c⟫_ℂ).re < (⟪τ.toGNS b, η⟫_ℂ).re) : False := by
  let a : M := (2⁻¹ : ℂ) • (b + star b)
  have ha : IsSelfAdjoint a := by
    rw [IsSelfAdjoint]; dsimp only [a]; rw [star_smul, star_add, star_star, add_comm]
    simp only [star_inv₀, star_ofNat]
  let p := spectralProjGt a⁺ (CFC.posPart_nonneg a) 0
  have hp : IsStarProjection p := isStarProjection_spectralProjGt a⁺ (CFC.posPart_nonneg a) 0
  have hlt := hsep p hp.nonneg (sub_nonneg.mp hp.one_sub.nonneg)
  have hre_lhs : (⟪τ.toGNS b, τ.toGNS p⟫_ℂ).re = (τ (a * p)).re := by
    rw [show ⟪τ.toGNS b, τ.toGNS p⟫_ℂ = τ (star b * p) by
      simp [PositiveLinearMap.toGNS_apply, UniformSpace.Completion.inner_coe,
        PositiveLinearMap.preGNS_inner_def],
      show τ (a * p) = (2⁻¹ : ℂ) * (τ (b * p) + τ (star b * p)) by
        simp only [a, smul_mul_assoc, add_mul, map_smul, map_add, smul_eq_mul],
      show τ (b * p) = star (τ (star b * p)) by
        rw [← map_star τ, star_mul, star_star, hp.isSelfAdjoint.star_eq, hτ.map_mul_comm]]
    simp; ring
  have hre_rhs : (⟪τ.toGNS b, η⟫_ℂ).re = (φ a).re := by
    rw [← inner_conj_symm, hη b, Complex.conj_re, show φ a = (2⁻¹ : ℂ) * (φ b + star (φ b)) by
      simp only [a, map_smul, map_add, smul_eq_mul, map_star φ]]; simp; ring
  have hge : (φ a).re ≤ (τ (a * p)).re := by
    rw [hτ.map_mul_comm a p, (spectralProjGt_posPart_props ha).2.2.1]
    exact ((Complex.le_def.mp (φ.monotone (CFC.le_posPart ha))).1).trans
      (Complex.le_def.mp (hφ a⁺ (CFC.posPart_nonneg a))).1
  rw [hre_lhs, hre_rhs] at hlt; linarith

private lemma exists_radon_nikodym_of_le_trace {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hnorm : IsNormal τ) (φ : M →ₚ[ℂ] ℂ) (hφ : ∀ b : M, 0 ≤ b → φ b ≤ τ b) :
    ∃ c : M, 0 ≤ c ∧ c ≤ 1 ∧ ∀ b : M, φ b = τ (c * b) := by
  obtain ⟨η, hη⟩ := exists_gns_vector_of_le hτ.map_one φ hφ
  let K1 : Set M := {c : M | 0 ≤ c ∧ c ≤ 1}
  have hK1_conv : Convex ℝ K1 := fun c₁ hc₁ c₂ hc₂ r₁ r₂ hr₁ hr₂ hrsum ↦
    ⟨add_nonneg (smul_nonneg hr₁ hc₁.1) (smul_nonneg hr₂ hc₂.1),
      (add_le_add (smul_le_smul_of_nonneg_left hc₁.2 hr₁)
        (smul_le_smul_of_nonneg_left hc₂.2 hr₂)).trans_eq (by rw [← add_smul, hrsum, one_smul])⟩
  have hη_mem : η ∈ τ.toGNS '' K1 := by
    by_contra hnot
    obtain ⟨f, u, hfu, huη⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
      (hK1_conv.linear_image (τ.toGNS.toLinearMap.restrictScalars ℝ))
      (isClosed_toGNS_unitInterval hτ hnorm) hnot
    let v : τ.GNS := (InnerProductSpace.toDual ℂ τ.GNS).symm f
    have hv : ∀ z : τ.GNS, ⟪v, z⟫_ℂ = f z := fun _ ↦ InnerProductSpace.toDual_symm_apply
    have hgap : 0 < (⟪v, η⟫_ℂ).re - u := sub_pos.mpr (by rwa [hv])
    let ε : ℝ := ((⟪v, η⟫_ℂ).re - u) / (2 * (‖η‖ + 2))
    have hε : 0 < ε := div_pos hgap (by positivity)
    obtain ⟨_, ⟨b, rfl⟩, hbv⟩ := Metric.mem_closure_iff.mp (τ.denseRange_toGNS v) ε hε
    rw [dist_eq_norm, norm_sub_rev] at hbv
    have hdiff : ∀ z : τ.GNS, |(⟪τ.toGNS b, z⟫_ℂ).re - (⟪v, z⟫_ℂ).re| ≤ ε * ‖z‖ := fun z ↦ by
      rw [← Complex.sub_re, ← inner_sub_left]
      exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hbv.le (norm_nonneg z)))
    refine not_sep_unitInterval_gns hτ hφ hη b fun c hc0 hc1 ↦ ?_
    have hc_norm : ‖τ.toGNS c‖ ≤ 1 := by
      have hsq' : CFC.sqrt c * CFC.sqrt c = c := CFC.sqrt_mul_sqrt_self c hc0
      have hcc : star c * c ≤ 1 := by
        rw [hc0.isSelfAdjoint.star_eq, show c * c = CFC.sqrt c * c * CFC.sqrt c from
          ((congrArg (· * CFC.sqrt c) (congrArg (CFC.sqrt c * ·) hsq'.symm)).trans
            (by rw [← mul_assoc (CFC.sqrt c) (CFC.sqrt c) (CFC.sqrt c), mul_assoc, hsq'])).symm]
        exact (((CFC.sqrt_nonneg c).isSelfAdjoint.conjugate_le_conjugate hc1).trans_eq
          (by rw [mul_one, hsq'])).trans hc1
      have hre : ‖τ.toGNS c‖ ^ 2 ≤ 1 := by
        have hle1 : ((‖τ.toGNS c‖ ^ 2 : ℝ) : ℂ) ≤ 1 := by
          rw [Complex.ofReal_pow, τ.norm_toGNS_sq c]; exact (τ.monotone hcc).trans_eq hτ.map_one
        have := (Complex.le_def.mp hle1).1; rwa [Complex.ofReal_re, Complex.one_re] at this
      have ht := (sq_le_one_iff_abs_le_one (‖τ.toGNS c‖)).mp hre
      rwa [abs_of_nonneg (norm_nonneg _)] at ht
    have h1 : |(⟪τ.toGNS b, τ.toGNS c⟫_ℂ).re - (⟪v, τ.toGNS c⟫_ℂ).re| ≤ ε :=
      (hdiff _).trans ((mul_le_mul_of_nonneg_left hc_norm hε.le).trans_eq (mul_one ε))
    have hvc : (⟪v, τ.toGNS c⟫_ℂ).re < u := by rw [hv]; exact hfu _ ⟨c, ⟨hc0, hc1⟩, rfl⟩
    have hε_sum : ε * (‖η‖ + 1) < ((⟪v, η⟫_ℂ).re - u) / 2 := by
      dsimp [ε]; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos, mul_assoc]
      exact mul_lt_mul_of_pos_left (by linarith) hgap
    linarith [abs_sub_le_iff.mp h1, abs_sub_le_iff.mp (hdiff η)]
  obtain ⟨c, hc, hcη⟩ := hη_mem; refine ⟨c, hc.1, hc.2, fun b ↦ ?_⟩
  rw [← hη b, ← hcη]; simp only [PositiveLinearMap.toGNS_apply, UniformSpace.Completion.inner_coe,
    PositiveLinearMap.preGNS_inner_def, PositiveLinearMap.ofPreGNS_toPreGNS,
    hc.1.isSelfAdjoint.star_eq]

private lemma exists_radon_nikodym_family {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hnorm : IsNormal τ) {m : ℕ} (φ : Fin m → M →ₚ[ℂ] ℂ)
    (hφ : ∀ b : M, 0 ≤ b → ∑ i, φ i b ≤ τ b) :
    ∃ d : Fin m → M, (∀ i, 0 ≤ d i) ∧ (∑ i, d i) ≤ 1 ∧ ∀ i (b : M), φ i b = τ (d i * b) := by
  choose c hc0 _ hc_eq using fun i : Fin m ↦
    exists_radon_nikodym_of_le_trace hτ hnorm (φ i) fun b hb ↦
      (Finset.single_le_sum (fun j _ ↦ map_nonneg (φ j) hb) (Finset.mem_univ i)).trans (hφ b hb)
  let D : M := ∑ i : Fin m, c i; have hD : 0 ≤ D := Finset.sum_nonneg fun i _ ↦ hc0 i
  let p : M := spectralProjLe D hD 1
  have hp : IsStarProjection p := isStarProjection_spectralProjLe D hD 1
  have hqk0 : ∀ k : ℕ, τ (spectralProjGt D hD (1 + ((k : ℝ) + 1)⁻¹)) = 0 := fun k ↦ by
    let q := spectralProjGt D hD (1 + ((k : ℝ) + 1)⁻¹)
    have hq := isStarProjection_spectralProjGt D hD (1 + ((k : ℝ) + 1)⁻¹)
    have htr_le : τ (q * D * q) ≤ τ q := by
      rw [hτ.map_mul_comm (q * D) q, ← mul_assoc, hq.isIdempotentElem.eq, hτ.map_mul_comm,
        Finset.sum_mul, map_sum, Finset.sum_congr rfl fun i _ ↦ (hc_eq i q).symm]
      exact hφ q hq.nonneg
    have htr_low : τ ((((1 + ((k : ℝ) + 1)⁻¹ : ℝ) : ℂ)) • q) ≤ τ q :=
      (τ.monotone (le_spectralProjGt_mul D hD (1 + ((k : ℝ) + 1)⁻¹))).trans htr_le
    rw [map_smul, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul] at htr_low
    have hre := (Complex.le_def.mp htr_low).1
    have hnn := Complex.nonneg_iff.mp (map_nonneg τ hq.nonneg)
    have hkpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at hre
    exact Complex.ext (by dsimp [q] at *; nlinarith [hnn.1]) hnn.2.symm
  have h1p0 : τ (1 - p) = 0 := trace_spectralProjGt_eq_zero_of_forall hnorm D hD 1 hqk0
  refine ⟨fun i ↦ p * c i * p, fun i ↦ hp.isSelfAdjoint.conjugate_nonneg (hc0 i), ?_, fun i b ↦ ?_⟩
  · calc ∑ i : Fin m, p * c i * p = p * D * p := by rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ p := by simpa using spectralProjLe_mul_le D hD 1
      _ ≤ 1 := sub_nonneg.mp hp.one_sub.nonneg
  · have h1 := (tracial_mul_eq_zero_of_proj_trace_zero hτ hp.one_sub h1p0 (c i * p * b)).1
    have h2 := (tracial_mul_eq_zero_of_proj_trace_zero hτ hp.one_sub h1p0 (b * c i)).2
    rw [show p * c i * p * b = c i * p * b - (1 - p) * (c i * p * b) by noncomm_ring, map_sub,
      h1, sub_zero, hτ.map_mul_comm (c i * p) b, ← mul_assoc,
      show b * c i * p = b * c i - (b * c i) * (1 - p) by noncomm_ring, map_sub, h2, sub_zero,
      hτ.map_mul_comm, hc_eq i b]

private lemma trace_posPart_eq_zero_of_max {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hnorm : IsNormal τ) {Z sm : M} (h1Z : 0 ≤ 1 - Z) (hsm : IsSelfAdjoint sm)
    (hpert : ∀ w : M, 0 ≤ w → w ≤ 1 - Z → (τ (w * sm)).re ≤ 0) :
    let e₀ := spectralProjGt (1 - Z) h1Z 0
    τ (spectralProjGt (e₀ * sm * e₀)⁺ (CFC.posPart_nonneg _) 0) = 0 := by
  dsimp only; let e₀ : M := spectralProjGt (1 - Z) h1Z 0
  have he₀ : IsStarProjection e₀ := isStarProjection_spectralProjGt (1 - Z) h1Z 0
  let am : M := e₀ * sm * e₀
  have ham : IsSelfAdjoint am := by
    rw [IsSelfAdjoint, star_mul, star_mul, he₀.isSelfAdjoint.star_eq, hsm.star_eq, ← mul_assoc]
  have hr : am * e₀ = am := by dsimp [am]; rw [mul_assoc, he₀.isIdempotentElem.eq]
  let ek : ℕ → M := fun k ↦ spectralProjGt (1 - Z) h1Z (0 + ((k : ℝ) + 1)⁻¹)
  have hek : ∀ k, IsStarProjection (ek k) := fun _ ↦ isStarProjection_spectralProjGt _ _ _
  refine trace_spectralProjGt_eq_zero_of_forall hnorm am⁺ (CFC.posPart_nonneg am) 0 fun j ↦ ?_
  let qj := spectralProjGt am⁺ (CFC.posPart_nonneg am) (0 + ((j : ℝ) + 1)⁻¹)
  have hqj := isStarProjection_spectralProjGt am⁺ (CFC.posPart_nonneg am) (0 + ((j : ℝ) + 1)⁻¹)
  have hqj_le_e₀ : StarProjection.ProjLe qj e₀ :=
    projLe_of_mul_selfAdjoint_eq he₀ ham hr (by positivity)
  have hqj_re_le : (τ (qj * sm)).re ≤ 0 := by
    have huk_le : ∀ k : ℕ, (τ ((ek k * qj * ek k) * sm)).re ≤ 0 := fun k ↦ by
      let c : ℝ := ((k : ℝ) + 1)⁻¹; have hc_pos : 0 < c := by positivity
      have hek_le_1Z : (c : ℂ) • ek k ≤ 1 - Z := by
        have hcomm : Commute (1 - Z) (ek k) := by
          dsimp only [ek]
          rw [commute_iff_eq, spectralProjGt_def, mul_sub (1 - Z) 1, sub_mul 1 _ (1 - Z), mul_one,
            one_mul, (commute_spectralProjLe (1 - Z) h1Z _).eq]
        calc (c : ℂ) • ek k ≤ ek k * (1 - Z) * ek k := by
              simpa [c, ek] using le_spectralProjGt_mul (1 - Z) h1Z (0 + ((k : ℝ) + 1)⁻¹)
          _ ≤ ek k * (1 - Z) * ek k + (1 - ek k) * (1 - Z) * (1 - ek k) :=
              le_add_of_nonneg_right ((hek k).one_sub.isSelfAdjoint.conjugate_nonneg h1Z)
          _ = 1 - Z := (split_by_proj_of_commute (hek k) hcomm).symm
      have hu_le : ek k * qj * ek k ≤ ek k := by
        have h := (hek k).isSelfAdjoint.conjugate_le_conjugate (sub_nonneg.mp hqj.one_sub.nonneg)
        rwa [mul_one, (hek k).isIdempotentElem.eq] at h
      have hw_re := hpert ((c : ℂ) • (ek k * qj * ek k))
        (smul_nonneg (Complex.zero_le_real.mpr hc_pos.le)
          ((hek k).isSelfAdjoint.conjugate_nonneg hqj.nonneg))
        ((smul_le_smul_of_nonneg_left hu_le (Complex.zero_le_real.mpr hc_pos.le)).trans hek_le_1Z)
      rw [smul_mul_assoc, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at hw_re
      exact nonpos_of_mul_nonpos_right hw_re hc_pos
    have hwot_u : Filter.Tendsto
        (fun k : ℕ ↦ ContinuousLinearMapWOT.ofCLM ((ek k * qj * ek k : M) : H →L[ℂ] H))
        Filter.atTop (nhds (ContinuousLinearMapWOT.ofCLM ((e₀ * qj * e₀ : M) : H →L[ℂ] H))) := by
      rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]; intro u v
      have hinner : Filter.Tendsto (fun k : ℕ ↦ ⟪(ek k : H →L[ℂ] H) v,
          (qj : H →L[ℂ] H) ((ek k : H →L[ℂ] H) u)⟫_ℂ) Filter.atTop
          (nhds ⟪(e₀ : H →L[ℂ] H) v, (qj : H →L[ℂ] H) ((e₀ : H →L[ℂ] H) u)⟫_ℂ) :=
        (tendsto_spectralProjGt_apply (1 - Z) h1Z 0 v).inner (𝕜 := ℂ)
          (((qj : H →L[ℂ] H).continuous.tendsto _).comp
            (tendsto_spectralProjGt_apply (1 - Z) h1Z 0 u))
      have h1 : ∀ p : M, IsSelfAdjoint p →
          ⟪(p : H →L[ℂ] H) v, (qj : H →L[ℂ] H) ((p : H →L[ℂ] H) u)⟫_ℂ =
            ⟪v, ((p * qj * p : M) : H →L[ℂ] H) u⟫_ℂ := fun p hp ↦ by
        have hpadj : (p : H →L[ℂ] H).adjoint = (p : H →L[ℂ] H) := by
          rw [← ContinuousLinearMap.star_eq_adjoint]; exact congrArg Subtype.val hp.star_eq
        rw [← ContinuousLinearMap.adjoint_inner_right (𝕜 := ℂ), hpadj]; simp [mul_apply_eq_comp]
      rw [h1 e₀ he₀.isSelfAdjoint] at hinner
      exact hinner.congr fun k ↦ h1 (ek k) (hek k).isSelfAdjoint
    have hlim_re := (Complex.continuous_re.tendsto _).comp
      (isNormal_tendsto_mul_right_of_tendsto_wot hnorm (f := fun k : ℕ ↦ ek k * qj * ek k)
        (x := e₀ * qj * e₀) sm (C := 1) (Filter.Eventually.of_forall fun k ↦
          norm_le_one_of_nonneg_le_one ((hek k).isSelfAdjoint.conjugate_nonneg hqj.nonneg)
            ((((hek k).isSelfAdjoint.conjugate_le_conjugate
              (sub_nonneg.mp hqj.one_sub.nonneg)).trans_eq
              (by rw [mul_one, (hek k).isIdempotentElem.eq])).trans
              (sub_nonneg.mp (hek k).one_sub.nonneg))) hwot_u)
    rw [hqj_le_e₀.mul_eq_right hqj he₀, hqj_le_e₀.mul_eq] at hlim_re
    exact le_of_tendsto hlim_re (Filter.Eventually.of_forall huk_le)
  have htr_low : τ ((((0 + ((j : ℝ) + 1)⁻¹ : ℝ) : ℂ)) • qj) ≤ τ (qj * sm * qj) := τ.monotone <| by
    have h1 := le_spectralProjGt_mul am⁺ (CFC.posPart_nonneg am) (0 + ((j : ℝ) + 1)⁻¹)
    rwa [show qj * am⁺ * qj = qj * am * qj by
      calc qj * am⁺ * qj = qj * (am⁺ - am⁻) * qj := by
            rw [mul_sub qj am⁺ am⁻, (spectralProjGt_posPart_props ham).2.1 _ (by positivity),
              sub_zero]
        _ = qj * am * qj := by rw [CFC.posPart_sub_negPart am ham],
      show qj * am * qj = qj * sm * qj by
        dsimp [am]; simp only [mul_assoc, ← mul_assoc qj e₀, hqj_le_e₀.mul_eq]
        rw [hqj_le_e₀.mul_eq_right hqj he₀]] at h1
  rw [map_smul, smul_eq_mul, hτ.map_mul_comm (qj * sm) qj, ← mul_assoc,
    hqj.isIdempotentElem.eq] at htr_low
  have hre := (Complex.le_def.mp htr_low).1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  have hnn := Complex.nonneg_iff.mp (map_nonneg τ hqj.nonneg)
  have hjpos : (0 : ℝ) < ((j : ℝ) + 1)⁻¹ := by positivity
  have h0le := hre.trans hqj_re_le
  exact Complex.ext (by dsimp [qj] at *; nlinarith [hnn.1]) hnn.2.symm

/-- **Yeadon's finite-horizon noncommutative maximal ergodic inequality:** for a normal tracial
state $\tau$ on $M$, a positive linear map $T : M \to M$ with $T(1_M) \le 1_M$ and
$\tau \circ T \le \tau$ on $M_+$, $x \in M_+$, $\lambda > 0$, and $N \ge 0$, there exists a
$*$-projection $e \in \mathcal{P}(M)$ such that $e A_n(x) e \le \lambda e$ for all $1 \le n \le N$
and $\tau(1_M - e) \le \lambda^{-1} \tau(x)$ (independent of $N$). -/
theorem yeadon_maximal_ergodic {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hnorm : IsNormal τ)
    (T : M →ₚ[ℂ] M) (hT1 : T 1 ≤ 1) (hTτ : ∀ y : M, 0 ≤ y → τ (T y) ≤ τ y)
    {x : M} (hx : 0 ≤ x) (N : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ e : M, IsStarProjection e ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ N → e * cesaroAvg T n x * e ≤ (lam : ℂ) • e) ∧
      τ (1 - e) ≤ ((lam⁻¹ : ℝ) : ℂ) * τ x := by
  rcases N with _ | M₀
  · exact ⟨1, .one M, fun _ _ _ ↦ by omega, by
      rw [sub_self, map_zero]
      exact mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr hlam.le)) (map_nonneg τ hx)⟩
  let s : Fin (M₀ + 1) → M := fun i ↦
    (∑ k ∈ Finset.range (i.1 + 1), (T.toLinearMap ^ k) x) -
      ((((i.1 + 1 : ℕ) : ℝ) * lam : ℝ) : ℂ) • (1 : M)
  have hs_sa : ∀ i : Fin (M₀ + 1), IsSelfAdjoint (s i) := fun i ↦
    (Finset.sum_nonneg fun k _ ↦ pow_positiveLinearMap_nonneg T k hx).isSelfAdjoint.sub
      (by rw [IsSelfAdjoint, star_smul, star_one]; simp)
  have hs_step : ∀ j : Fin M₀, s j.succ ≤ (x - (lam : ℂ) • (1 : M)) + T (s j.castSucc) := fun j ↦ by
    have hsum_succ : ∑ k ∈ Finset.range (j.1 + 2), (T.toLinearMap ^ k) x =
        x + T (∑ k ∈ Finset.range (j.1 + 1), (T.toLinearMap ^ k) x) := by
      rw [Finset.sum_range_succ', map_sum]
      simp only [pow_zero, one_apply_eq_self, pow_succ', mul_apply_eq_comp]; rw [add_comm]; rfl
    have hcoef : ((((j.1 + 2 : ℕ) : ℝ) * lam : ℝ) : ℂ) • (1 : M) =
        (lam : ℂ) • (1 : M) + ((((j.1 + 1 : ℕ) : ℝ) * lam : ℝ) : ℂ) • (1 : M) := by
      rw [← add_smul]; congr 1; push_cast; ring
    rw [← sub_nonneg, show ((x - (lam : ℂ) • (1 : M)) + T (s j.castSucc)) - s j.succ =
        ((((j.1 + 1 : ℕ) : ℝ) * lam : ℝ) : ℂ) • (1 : M) -
          ((((j.1 + 1 : ℕ) : ℝ) * lam : ℝ) : ℂ) • T 1 by
      dsimp only [s]
      rw [Fin.val_castSucc, Fin.val_succ, map_sub, map_smul, hsum_succ, hcoef]; abel]
    exact sub_nonneg.mpr
      (smul_le_smul_of_nonneg_left hT1 (Complex.zero_le_real.mpr (by positivity)))
  let SN : Set (Fin (M₀ + 1) → WotSub M) :=
    {f | (∀ i, 0 ≤ toVN (f i)) ∧ (∑ i : Fin (M₀ + 1), toVN (f i)) ≤ 1}
  let Φ : (Fin (M₀ + 1) → WotSub M) → ℝ := fun f ↦ ∑ i, (τ (toVN (f i) * s i)).re
  have hSN_ne : SN.Nonempty := ⟨fun _ ↦ ofVN 0, fun _ ↦ le_rfl, by
    change (∑ _ : Fin (M₀ + 1), (0 : M)) ≤ 1; simp⟩
  have hΦ_cont : ContinuousOn Φ SN := continuousOn_finsetSum Finset.univ fun i _ ↦
    Complex.continuous_re.comp_continuousOn fun f _ ↦
      isNormal_tendsto_mul_right_of_tendsto_wot hnorm
        (f := fun g : Fin (M₀ + 1) → WotSub M ↦ toVN (g i)) (x := toVN (f i)) (s i) (C := 1)
        (by filter_upwards [self_mem_nhdsWithin] with g hg
            exact norm_le_one_of_nonneg_le_one (hg.1 i)
              ((Finset.single_le_sum (fun j _ ↦ hg.1 j) (Finset.mem_univ i)).trans hg.2))
        (((continuous_subtype_val.comp (continuous_apply i)).tendsto f).mono_left
          nhdsWithin_le_nhds)
  obtain ⟨f₀, hf₀_mem, hf₀_max⟩ :=
    (isCompact_wot_simplex M (M₀ + 1)).exists_isMaxOn hSN_ne hΦ_cont
  let z : Fin (M₀ + 1) → M := fun i ↦ toVN (f₀ i); have hz0 : ∀ i, 0 ≤ z i := hf₀_mem.1
  let Z : M := ∑ i : Fin (M₀ + 1), z i
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun i _ ↦ hz0 i; have hZ1 : Z ≤ 1 := hf₀_mem.2
  have hmax : ∀ w : Fin (M₀ + 1) → M, (∀ i, 0 ≤ w i) → (∑ i, w i) ≤ 1 →
      ∑ i, (τ (w i * s i)).re ≤ ∑ i, (τ (z i * s i)).re := fun w hw0 hw1 ↦
    hf₀_max (⟨hw0, hw1⟩ : (fun i ↦ ofVN (w i)) ∈ SN)
  let φ : Fin (M₀ + 1) → M →ₚ[ℂ] ℂ := Fin.lastCases 0 fun j ↦ PositiveLinearMap.mk₀
    { toFun := fun b ↦ τ (z j.succ * T b)
      map_add' := fun _ _ ↦ by rw [map_add, mul_add, map_add]
      map_smul' := fun _ _ ↦ by rw [map_smul, mul_smul_comm, map_smul, smul_eq_mul]; rfl }
    fun _ hb ↦ tracial_mul_nonneg hτ (hz0 j.succ) (map_nonneg T hb)
  have hφ_sum : ∀ b : M, 0 ≤ b → ∑ j : Fin (M₀ + 1), φ j b ≤ τ b := fun b hb ↦ by
    rw [show ∑ j : Fin (M₀ + 1), φ j b = τ ((∑ j : Fin M₀, z j.succ) * T b) by
      rw [Fin.sum_univ_castSucc, Finset.sum_mul, map_sum]
      simp only [φ, Fin.lastCases_castSucc, Fin.lastCases_last, zero_apply, add_zero]; rfl]
    have htail_le : ∑ j : Fin M₀, z j.succ ≤ Z := by
      dsimp only [Z]; rw [Fin.sum_univ_succ]; exact le_add_of_nonneg_left (hz0 0)
    exact (tracial_mul_le_right hτ (htail_le.trans hZ1) (map_nonneg T hb)).trans (hTτ b hb)
  obtain ⟨d, hd0, hd1, hd_eq⟩ := exists_radon_nikodym_family hτ hnorm φ hφ_sum
  have htr_Z_le : τ Z ≤ ((lam⁻¹ : ℝ) : ℂ) * τ x := by
    have hstep_sum : ∑ i : Fin (M₀ + 1), (τ (z i * s i)).re ≤
        (τ (Z * (x - (lam : ℂ) • (1 : M)))).re + ∑ j : Fin (M₀ + 1), (τ (d j * s j)).re := by
      have hsucc : ∀ j : Fin M₀, (τ (z j.succ * s j.succ)).re ≤
          (τ (z j.succ * (x - (lam : ℂ) • (1 : M)))).re +
            (τ (d j.castSucc * s j.castSucc)).re := fun j ↦ by
        have hre : (τ (z j.succ * s j.succ)).re ≤
            (τ (z j.succ * ((x - (lam : ℂ) • (1 : M)) + T (s j.castSucc)))).re :=
          (Complex.le_def.mp (sub_nonneg.mp (by
            rw [← map_sub, ← mul_sub]
            exact tracial_mul_nonneg hτ (hz0 j.succ) (sub_nonneg.mpr (hs_step j))))).1
        rw [mul_add, map_add, Complex.add_re] at hre
        have hdj : τ (d j.castSucc * s j.castSucc) = τ (z j.succ * T (s j.castSucc)) := by
          rw [← hd_eq j.castSucc (s j.castSucc)]; simp only [φ, Fin.lastCases_castSucc]; rfl
        linarith [congrArg Complex.re hdj]
      calc ∑ i : Fin (M₀ + 1), (τ (z i * s i)).re
          = (τ (z 0 * (x - (lam : ℂ) • (1 : M)))).re +
              ∑ j : Fin M₀, (τ (z j.succ * s j.succ)).re := by rw [Fin.sum_univ_succ]; simp [s]
        _ ≤ (τ (z 0 * (x - (lam : ℂ) • (1 : M)))).re + ∑ j : Fin M₀,
              ((τ (z j.succ * (x - (lam : ℂ) • (1 : M)))).re +
                (τ (d j.castSucc * s j.castSucc)).re) :=
            add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ hsucc j)
        _ = (τ (Z * (x - (lam : ℂ) • (1 : M)))).re + ∑ j : Fin (M₀ + 1), (τ (d j * s j)).re := by
            rw [Finset.sum_add_distrib, ← add_assoc,
              Fin.sum_univ_castSucc (f := fun j ↦ (τ (d j * s j)).re),
              show (τ (d (Fin.last M₀) * s (Fin.last M₀))).re = 0 by
                rw [← hd_eq (Fin.last M₀) (s (Fin.last M₀))]; simp [φ], add_zero]
            dsimp only [Z]; rw [Finset.sum_mul, map_sum, Complex.re_sum, Fin.sum_univ_succ]
    have h0le : 0 ≤ (τ (Z * (x - (lam : ℂ) • (1 : M)))).re := by linarith [hmax d hd0 hd1]
    rw [mul_sub, map_sub, mul_smul_comm, mul_one, map_smul, smul_eq_mul, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h0le
    have hZx := (Complex.le_def.mp (tracial_mul_le_right hτ hZ1 hx)).1
    have hZ_nn := Complex.nonneg_iff.mp (map_nonneg τ hZ0)
    have hx_nn := Complex.nonneg_iff.mp (map_nonneg τ hx)
    rw [Complex.le_def]; refine ⟨?_, ?_⟩
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [inv_mul_eq_div, le_div_iff₀' hlam]; linarith
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        ← hZ_nn.2, ← hx_nn.2, mul_zero]
  have h1Z : 0 ≤ 1 - Z := sub_nonneg.mpr hZ1
  let p₀ : M := spectralProjLe (1 - Z) h1Z 0; let e₀ : M := spectralProjGt (1 - Z) h1Z 0
  have hp₀ : IsStarProjection p₀ := isStarProjection_spectralProjLe (1 - Z) h1Z 0
  have he₀ : IsStarProjection e₀ := isStarProjection_spectralProjGt (1 - Z) h1Z 0
  have hp₀_le_Z : p₀ ≤ Z := by
    have hzero : p₀ * (1 - Z) * p₀ = 0 := le_antisymm
      (by simpa using spectralProjLe_mul_le (1 - Z) h1Z 0) (hp₀.isSelfAdjoint.conjugate_nonneg h1Z)
    have hcommZ : Commute Z p₀ := by
      have h : (1 - Z) * p₀ = p₀ * (1 - Z) := (commute_spectralProjLe (1 - Z) h1Z 0).eq
      simpa [Commute, SemiconjBy, sub_mul, mul_sub] using h
    have hp₀Z : p₀ * Z * p₀ = p₀ := (sub_eq_zero.mp (by
      rw [← hzero, mul_sub, mul_one, sub_mul, hp₀.isIdempotentElem.eq])).symm
    rw [split_by_proj_of_commute hp₀ hcommZ, hp₀Z]
    exact le_add_of_nonneg_right (he₀.isSelfAdjoint.conjugate_nonneg hZ0)
  let r : Fin (M₀ + 1) → M := fun m ↦ spectralProjGt (e₀ * s m * e₀)⁺ (CFC.posPart_nonneg _) 0
  have hr_proj : ∀ m, IsStarProjection (r m) := fun _ ↦ isStarProjection_spectralProjGt _ _ _
  have hr_trace : ∀ m, τ (r m) = 0 := fun m ↦
    trace_posPart_eq_zero_of_max hτ hnorm h1Z (hs_sa m) fun w hw0 hw_le ↦ by
      let z' : Fin (M₀ + 1) → M := fun i ↦ if i = m then z i + w else z i
      have hz'0 : ∀ i, 0 ≤ z' i := fun i ↦ by
        dsimp [z']; split_ifs; exacts [add_nonneg (hz0 i) hw0, hz0 i]
      have hz'1 : ∑ i, z' i ≤ 1 := by
        rw [show ∑ i, z' i = Z + w by
          rw [show (fun i : Fin (M₀ + 1) ↦ z' i) = fun i ↦ z i + if i = m then w else 0 from
            funext fun i ↦ by dsimp [z']; split_ifs <;> simp,
            Finset.sum_add_distrib, Finset.sum_ite_eq']; simp [Z]]
        exact (add_le_add le_rfl hw_le).trans_eq (add_sub_cancel Z 1)
      have hdiff : ∑ i, (τ (z' i * s i)).re - ∑ i, (τ (z i * s i)).re = (τ (w * s m)).re := by
        rw [← Finset.sum_sub_distrib, show (fun i ↦ (τ (z' i * s i)).re - (τ (z i * s i)).re) =
            fun i ↦ if i = m then (τ (w * s m)).re else 0 from funext fun i ↦ by
          dsimp [z']; split_ifs with h <;> simp [h, add_mul]]; simp
      linarith [hmax z' hz'0 hz'1]
  let fam : Fin (M₀ + 2) → M := Fin.cases e₀ (fun m ↦ 1 - r m)
  have hfam : ∀ i, IsStarProjection (fam i) := Fin.cases he₀ fun m ↦ (hr_proj m).one_sub
  let e : M := projInfFamily fam; have he : IsStarProjection e := isStarProjection_projInfFamily fam
  refine ⟨e, he, fun n hn1 hnN ↦ ?_, ?_⟩
  · let m : Fin (M₀ + 1) := ⟨n - 1, by omega⟩
    have he_le_e₀ : StarProjection.ProjLe e e₀ := projLe_projInfFamily fam hfam 0
    have he_le_1rm : StarProjection.ProjLe e (1 - r m) := projLe_projInfFamily fam hfam m.succ
    have he_sm_le : e * s m * e ≤ 0 := by
      have hsa : IsSelfAdjoint (e₀ * s m * e₀) := by
        rw [IsSelfAdjoint, star_mul, star_mul, he₀.isSelfAdjoint.star_eq, (hs_sa m).star_eq,
          ← mul_assoc]
      have h1 := he.isSelfAdjoint.conjugate_le_conjugate (spectralProjGt_posPart_props hsa).2.2.2
      rwa [mul_zero, zero_mul, show e * ((1 - r m) * (e₀ * s m * e₀) * (1 - r m)) * e =
          e * s m * e by
        calc e * ((1 - r m) * (e₀ * s m * e₀) * (1 - r m)) * e =
              ((e * (1 - r m)) * e₀) * s m * (e₀ * ((1 - r m) * e)) := by simp only [mul_assoc]
          _ = e * s m * e := by
              rw [he_le_1rm.mul_eq, he_le_1rm.mul_eq_right he (hr_proj m).one_sub,
                he_le_e₀.mul_eq, he_le_e₀.mul_eq_right he he₀]] at h1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hces : cesaroAvg T n x - (lam : ℂ) • (1 : M) = (((n : ℝ)⁻¹ : ℝ) : ℂ) • s m := by
      rw [cesaroAvg_def]; dsimp only [s]
      rw [show m.1 + 1 = n by dsimp [m]; omega, smul_sub, smul_smul, ← Complex.ofReal_mul]
      congr 2; field_simp [hn_pos.ne']
    have h0 : e * ((((n : ℝ)⁻¹ : ℝ) : ℂ) • s m) * e ≤ 0 := by
      rw [mul_smul_comm, smul_mul_assoc]
      simpa using smul_le_smul_of_nonneg_left he_sm_le
        (Complex.zero_le_real.mpr (inv_nonneg.mpr hn_pos.le))
    rwa [← hces, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      he.isIdempotentElem.eq, sub_nonpos] at h0
  · calc τ (1 - e) ≤ ∑ i : Fin (M₀ + 2), τ (1 - fam i) :=
          trace_one_sub_projInfFamily_le_sum hτ fam hfam
      _ = τ p₀ + ∑ m : Fin (M₀ + 1), τ (r m) := by
          rw [Fin.sum_univ_succ]; simp [fam, e₀, p₀, spectralProjGt_def]
      _ = τ p₀ := by simp [hr_trace]
      _ ≤ τ Z := τ.monotone hp₀_le_Z
      _ ≤ ((lam⁻¹ : ℝ) : ℂ) * τ x := htr_Z_le
end Yeadon

section ConcreteWitnesses
/-- Coordinate vector state $x \mapsto \langle e_i, x e_i \rangle$ on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def twoDimVectorState (i : Fin 2)
    (M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) : M →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun x ↦ ⟪(PiLp.single 2 i (1 : ℂ) : EuclideanSpace ℂ (Fin 2)),
        (x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (PiLp.single 2 i 1)⟫_ℂ
      map_add' := fun x y ↦ by
        change ⟪_, ((x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
          (y : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) _⟫_ℂ = _
        rw [add_apply, inner_add_right]
      map_smul' := fun c x ↦ by
        change ⟪_, (c • (x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) _⟫_ℂ = c * _
        rw [smul_apply, inner_smul_right] }
    fun _ hx ↦ (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (Subtype.coe_le_coe.mpr hx)).inner_nonneg_right _

/-- Evaluation of `twoDimVectorState i M` on an operator `x`. -/
@[simp] lemma twoDimVectorState_apply (i : Fin 2) (M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))
    (x : M) : twoDimVectorState i M x = ⟪(PiLp.single 2 i (1 : ℂ) : EuclideanSpace ℂ (Fin 2)),
      (x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (PiLp.single 2 i 1)⟫_ℂ := rfl

/-- Every coordinate vector state `twoDimVectorState i M` is normal (ultraweakly continuous). -/
lemma isNormal_twoDimVectorState (i : Fin 2) (M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) :
    IsNormal (twoDimVectorState i M) :=
  ContinuousLinearMapWOT.continuous_inner_apply
    (ContinuousLinearMapUltraweak.continuous_toWOT.comp continuous_subtype_val)
    (PiLp.single 2 i 1) (PiLp.single 2 i 1)

/-- Identity $C^*$-conditional expectation along `inclusion le_rfl`. -/
noncomputable def idExpectation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) :
    CStarConditionalExpectation (inclusion (le_rfl : M ≤ M)) :=
  { toPositiveLinearMap := PositiveLinearMap.id ℂ M
    map_one' := rfl, map_mul_left' := fun _ _ ↦ rfl, map_mul_right' := fun _ _ ↦ rfl }

/-- Concrete `[Nontrivial]` positive and negative witnesses for `IsTracialFiltration` on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem exists_isTracialFiltration_and_not_isTracialFiltration_twoDim :
    IsTracialFiltration (twoDimVectorState 0 diagVonNeumannAlgebra)
      (fun _ ↦ diagVonNeumannAlgebra) (fun _ ↦ le_rfl)
      (fun _ ↦ idExpectation diagVonNeumannAlgebra) ∧
    ¬ IsTracialFiltration (twoDimVectorState 0 (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))))
      (fun _ ↦ ⊤) (fun _ ↦ le_rfl) (fun _ ↦ idExpectation ⊤) := by
  refine ⟨?_, ?_⟩
  · rw [isTracialFiltration_iff]
    refine ⟨?_, monotone_const, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
    rw [PositiveLinearMap.isTracialState_iff]; refine ⟨?_, fun x y ↦ ?_⟩
    · rw [twoDimVectorState_apply]; simp
    · rw [show x * y = y * x from Subtype.ext (mul_comm_of_mem_diagVonNeumannAlgebra x.2 y.2)]
  · intro hF
    let u : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 0 1
    let v : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 1 1
    have hcomm := hF.isTracialState.map_mul_comm
      (⟨InnerProductSpace.rankOne ℂ u v, mem_top⟩ : (⊤ : VonNeumannAlgebra _))
      ⟨InnerProductSpace.rankOne ℂ v u, mem_top⟩
    rw [twoDimVectorState_apply, twoDimVectorState_apply] at hcomm
    change ⟪u, (InnerProductSpace.rankOne ℂ u v * InnerProductSpace.rankOne ℂ v u) u⟫_ℂ =
      ⟪u, (InnerProductSpace.rankOne ℂ v u * InnerProductSpace.rankOne ℂ u v) u⟫_ℂ at hcomm
    simp [u, v, mul_apply_eq_comp, InnerProductSpace.rankOne_apply, PiLp.inner_apply] at hcomm
end ConcreteWitnesses

end VonNeumannAlgebra
