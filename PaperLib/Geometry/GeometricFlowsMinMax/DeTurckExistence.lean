module

public import PaperLib.Geometry.GeometricFlowsMinMax.DeTurckCovariance

import PaperLib.Geometry.GeometricFlowsMinMax.ParabolicBootstrap
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.VectorBundle.Hom
import TauCeti.Geometry.Manifold.Riemannian.Section

/-!
# Short-Time Smooth Existence for the Ricci–DeTurck Flow

Assembling the uniform linear right inverse (`DeTurckParametrix`), the small-time nonlinear
contraction bounds (`DeTurckContraction`), geometric covariance and residual vanishing
(`DeTurckCovariance`), and the local quasilinear parabolic bootstrap (`ParabolicBootstrap`), this
module constructs a smooth short-time solution of the Ricci–DeTurck flow from any smooth initial
Riemannian metric `g₀` on a compact boundaryless smooth manifold `M`:

1. `exists_fixedPoint_L0_eq_Nop`: Banach contraction on the closed unit ball of `A.TensorX hT`
   solving `A.L0 hT w = A.Nop hT hTd w hw`.
2. `contDiffOn_Gext_of_L0_eq_Nop`: joint `C^∞` space-time regularity of `A.Gext hT w s j k` on
   `interior (A.χ s ⁻¹' {1}) ×ˢ Icc 0 T` via `contDiffOn_of_quasilinear_parabolic`.
3. `exists_short_time_smooth_ricciDeTurck`: global smooth Riemannian metric family `g_D` on
   `Icc 0 T × M` with `g_D 0 = g₀` solving `∂_t g_D = -2 Ric(g_D) + ℒ_{W(g_D, g₀)} g_D`.
-/

public noncomputable section

open Bundle CovariantDerivative Set Filter Topology Module TauCeti ParabolicSpaceTime
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff Manifold Matrix

namespace TauCeti.Manifold

section PositiveDefiniteMatrices

/-! ### 1. Openness and Inverse Ellipticity of Positive-Definite Real Matrices -/

private def posDefMatrixSet (n : ℕ) : Set (Fin n × Fin n → ℝ) :=
  {G | (Matrix.of fun a c ↦ G (a, c)).det ≠ 0 ∧
    ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
      0 < (Matrix.of fun a c ↦ G (a, c)).toQuadraticForm' ξ}

private theorem isOpen_posDefMatrixSet (n : ℕ) : IsOpen (posDefMatrixSet n) := by
  have hdet_cont : Continuous (fun G : Fin n × Fin n → ℝ ↦
      (Matrix.of fun a c ↦ G (a, c)).det) :=
    continuous_iff_continuousAt.2 fun G ↦
      (contDiffWithinAt_matrix_det (s := Set.univ) (n := (1 : ℕ∞))
        (A := fun G' : Fin n × Fin n → ℝ ↦ Matrix.of fun a c ↦ G' (a, c))
        (fun a c ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin n ↦ ℝ)
          (a, c)).contDiff.contDiffWithinAt)).continuousWithinAt.continuousAt univ_mem
  have h1 : IsOpen {G : Fin n × Fin n → ℝ | (Matrix.of fun a c ↦ G (a, c)).det ≠ 0} :=
    isOpen_ne.preimage hdet_cont
  have h2 : IsOpen {G : Fin n × Fin n → ℝ | ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
      0 < (Matrix.of fun a c ↦ G (a, c)).toQuadraticForm' ξ} := by
    rw [isOpen_iff_mem_nhds]
    intro G hG
    by_cases hn0 : n = 0
    · refine Filter.Eventually.of_forall fun _ ξ hξ ↦ False.elim (hξ ?_)
      ext i
      exact Fin.elim0 (hn0 ▸ i)
    · have hS_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty := by
        refine ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn0⟩ 1, ?_⟩
        simp
      let pr (m : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj m
      have hq_cont : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          (Matrix.of fun a c ↦ G (a, c)).toQuadraticForm' ξ) := by
        have heq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
            (Matrix.of fun a c ↦ G (a, c)).toQuadraticForm' ξ) =
            fun ξ ↦ ∑ a : Fin n, ∑ c : Fin n, G (a, c) * (pr a ξ * pr c ξ) := by
          funext ξ
          simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Matrix.of_apply,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by
            change ξ a * (G (a, c) * ξ c) = G (a, c) * (ξ a * ξ c); ring
        rw [heq]
        exact (ContDiff.sum (n := (1 : ℕ∞)) fun a _ ↦ ContDiff.sum fun c _ ↦
          contDiff_const.mul ((pr a).contDiff.mul (pr c).contDiff)).continuous
      obtain ⟨ξm, hξm_S, hξm_min⟩ :=
        (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn hS_ne
          hq_cont.continuousOn
      have hξm_ne : ξm ≠ 0 := by
        intro h0
        rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hξm_S
        exact zero_ne_one hξm_S
      let c0 : ℝ := (Matrix.of fun a c ↦ G (a, c)).toQuadraticForm' ξm
      have hc0_pos : 0 < c0 := hG ξm hξm_ne
      have hG_lb (ξ : EuclideanSpace ℝ (Fin n)) :
          c0 * ‖ξ‖ ^ 2 ≤ (Matrix.of fun a c ↦ G (a, c)).toQuadraticForm' ξ := by
        by_cases hξ : ξ = 0
        · simp [hξ]
        · have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
          let u : EuclideanSpace ℝ (Fin n) := ‖ξ‖⁻¹ • ξ
          have hu_S : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
          have hu_le : c0 ≤ (Matrix.of fun a c ↦ G (a, c)).toQuadraticForm' u := hξm_min hu_S
          have hscale : (Matrix.of fun a c ↦ G (a, c)).toQuadraticForm' u =
              (‖ξ‖⁻¹) ^ 2 * (Matrix.of fun a c ↦ G (a, c)).toQuadraticForm' ξ := by
            simp only [Matrix.toQuadraticForm'_apply, u, dotProduct, Matrix.mulVec,
              PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
          rw [hscale] at hu_le
          have hmul := mul_le_mul_of_nonneg_right hu_le (sq_nonneg ‖ξ‖)
          have hcancel : (‖ξ‖⁻¹) ^ 2 *
              (Matrix.of fun a c ↦ G (a, c)).toQuadraticForm' ξ * ‖ξ‖ ^ 2 =
              (Matrix.of fun a c ↦ G (a, c)).toQuadraticForm' ξ := by
            field_simp [hnorm_pos.ne']
          linarith
      let δ : ℝ := c0 / (2 * ((n : ℝ) ^ 2 + 1))
      have hδ_pos : 0 < δ := by positivity
      have hev : ∀ᶠ G' in 𝓝 G, ∀ a c : Fin n, |G' (a, c) - G (a, c)| < δ := by
        rw [Filter.eventually_all]; intro a
        rw [Filter.eventually_all]; intro c
        have hcont : ContinuousAt (fun G' : Fin n × Fin n → ℝ ↦ |G' (a, c) - G (a, c)|) G :=
          (((continuous_apply (a, c)).sub continuous_const).abs).continuousAt
        exact hcont.eventually (Iio_mem_nhds (by simpa [sub_self] using hδ_pos))
      filter_upwards [hev] with G' hG' ξ hξ
      have hdiff := abs_quadraticForm'_sub_le (Matrix.of fun a c ↦ G' (a, c))
        (Matrix.of fun a c ↦ G (a, c)) hδ_pos.le (fun a c ↦ (hG' a c).le) ξ
      have hnorm_sq_pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
      have hD_le : (n : ℝ) ^ 2 * δ ≤ c0 / 2 := by
        have h1' : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 + 1 := le_add_of_nonneg_right zero_le_one
        have hpos : (0 : ℝ) < (n : ℝ) ^ 2 + 1 := by positivity
        calc (n : ℝ) ^ 2 * δ
            ≤ ((n : ℝ) ^ 2 + 1) * (c0 / (2 * ((n : ℝ) ^ 2 + 1))) :=
              mul_le_mul_of_nonneg_right h1' hδ_pos.le
          _ = c0 / 2 := by field_simp [hpos.ne']
      have hlb := hG_lb ξ
      have habs : (Matrix.of fun a c ↦ G (a, c)).toQuadraticForm' ξ -
          (Matrix.of fun a c ↦ G' (a, c)).toQuadraticForm' ξ ≤ (n : ℝ) ^ 2 * δ * ‖ξ‖ ^ 2 := by
        rw [abs_sub_comm] at hdiff
        exact (le_abs_self _).trans hdiff
      have hmul : (n : ℝ) ^ 2 * δ * ‖ξ‖ ^ 2 ≤ (c0 / 2) * ‖ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hD_le (sq_nonneg _)
      nlinarith
  exact h1.inter h2

private theorem pos_quadraticForm'_inv {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hdet : M.det ≠ 0)
    (hpd : ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 → 0 < M.toQuadraticForm' ξ)
    (ξ : EuclideanSpace ℝ (Fin n)) (hξ : ξ ≠ 0) :
    0 < M⁻¹.toQuadraticForm' ξ := by
  let η : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (M⁻¹.mulVec ξ.ofLp)
  have hMη : M.mulVec η.ofLp = ξ.ofLp := by
    rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have hη_ne : η ≠ 0 := by
    intro h0
    apply hξ
    ext i
    have h := congrFun hMη i
    simp [h0] at h
    exact h.symm
  have hq : M⁻¹.toQuadraticForm' ξ = M.toQuadraticForm' η := by
    simp only [Matrix.toQuadraticForm'_apply]
    change ξ.ofLp ⬝ᵥ M⁻¹.mulVec ξ.ofLp = η.ofLp ⬝ᵥ M.mulVec η.ofLp
    have hη_eq : M⁻¹.mulVec ξ.ofLp = η.ofLp := rfl
    rw [hη_eq, ← hMη, dotProduct_comm]
  rw [hq]
  exact hpd η hη_ne

private theorem exists_fixedPoint_of_rightInverse
    {X Y : Type*} (x0 : X) (nX : X → ℝ) (dX : X → X → ℝ) (nY : Y → ℝ) (dY : Y → Y → ℝ)
    (hx0_le : nX x0 ≤ 1)
    (hdX_symm : ∀ a b, dX a b = dX b a)
    (hdX_tri : ∀ a b c, dX a c ≤ dX a b + dX b c)
    (hdX_zero : ∀ a, dX a x0 = nX a)
    (hdX_self : ∀ a, dX a a = 0)
    (hdX_nonneg : ∀ a b, 0 ≤ dX a b)
    (hdX_eq : ∀ a b, dX a b = 0 → a = b)
    (hnY_tri : ∀ y₁ y₂, nY y₁ ≤ dY y₁ y₂ + nY y₂)
    (hcomplete : ∀ u : ℕ → X,
      (∀ δ > 0, ∃ M, ∀ m ≥ M, ∀ n ≥ M, dX (u m) (u n) < δ) →
      ∃ x : X, ∀ δ > 0, ∃ M, ∀ n ≥ M, dX (u n) x < δ)
    (L : X → Y) (S : Y → X) {C_S ε : ℝ} (hC_S : 0 < C_S) (hε : 0 < ε)
    (hCε : C_S * ε ≤ 1 / 2)
    (hS_norm : ∀ y : Y, nX (S y) ≤ C_S * nY y)
    (hS_lip : ∀ y₁ y₂ : Y, dX (S y₁) (S y₂) ≤ C_S * dY y₁ y₂)
    (hS_right : ∀ y : Y, L (S y) = y)
    (N : ∀ x : X, nX x ≤ 1 → Y)
    (hN0 : nY (N x0 hx0_le) ≤ ε)
    (hNlip : ∀ (x y : X) (hx : nX x ≤ 1) (hy : nX y ≤ 1), dY (N x hx) (N y hy) ≤ ε * dX x y) :
    ∃ x : X, ∃ hx : nX x ≤ 1, L x = N x hx := by
  have hstep : ∀ (x : X) (hx : nX x ≤ 1), nX (S (N x hx)) ≤ 1 := by
    intro x hx
    have hN_le : nY (N x hx) ≤ 2 * ε := by
      have hlip0 := hNlip x x0 hx hx0_le
      rw [hdX_zero] at hlip0
      have h1 : ε * nX x ≤ ε := (mul_le_mul_of_nonneg_left hx hε.le).trans_eq (mul_one ε)
      have htri := hnY_tri (N x hx) (N x0 hx0_le)
      linarith
    calc nX (S (N x hx))
        ≤ C_S * nY (N x hx) := hS_norm _
      _ ≤ C_S * (2 * ε) := mul_le_mul_of_nonneg_left hN_le hC_S.le
      _ = 2 * (C_S * ε) := by ring
      _ ≤ 2 * (1 / 2) := by linarith
      _ = 1 := by norm_num
  have hcontr : ∀ (x y : X) (hx : nX x ≤ 1) (hy : nX y ≤ 1),
      dX (S (N x hx)) (S (N y hy)) ≤ (1 / 2 : ℝ) * dX x y := by
    intro x y hx hy
    calc dX (S (N x hx)) (S (N y hy))
        ≤ C_S * dY (N x hx) (N y hy) := hS_lip _ _
      _ ≤ C_S * (ε * dX x y) := mul_le_mul_of_nonneg_left (hNlip x y hx hy) hC_S.le
      _ = (C_S * ε) * dX x y := by ring
      _ ≤ (1 / 2 : ℝ) * dX x y := mul_le_mul_of_nonneg_right hCε (hdX_nonneg x y)
  let u : ℕ → {x : X // nX x ≤ 1} :=
    Nat.rec ⟨x0, hx0_le⟩ fun _ p ↦ ⟨S (N p.1 p.2), hstep p.1 p.2⟩
  have hstep_dist : ∀ k : ℕ, dX (u (k + 1)).1 (u k).1 ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      change dX (S (N x0 hx0_le)) x0 ≤ (1 / 2 : ℝ) ^ 0
      rw [hdX_zero, pow_zero]
      exact hstep x0 hx0_le
    | succ k ih =>
      calc dX (u (k + 2)).1 (u (k + 1)).1
          ≤ (1 / 2 : ℝ) * dX (u (k + 1)).1 (u k).1 := hcontr (u (k + 1)).1 (u k).1 _ _
        _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ']
  have hdist_add : ∀ n k : ℕ, dX (u (n + k)).1 (u n).1 ≤ 2 * (1 / 2 : ℝ) ^ n := by
    intro n k
    have htel : dX (u (n + k)).1 (u n).1 ≤ 2 * ((1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ (n + k)) := by
      induction k with
      | zero => rw [add_zero, hdX_self, sub_self, mul_zero]
      | succ k ih =>
        have htri := hdX_tri (u (n + k + 1)).1 (u (n + k)).1 (u n).1
        have hs := hstep_dist (n + k)
        have hpow : (1 / 2 : ℝ) ^ (n + k + 1) = (1 / 2 : ℝ) ^ (n + k) * (1 / 2) := pow_succ _ _
        rw [← add_assoc]
        linarith
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + k) := by positivity
    linarith
  have hcauchy : ∀ δ > 0, ∃ M, ∀ m ≥ M, ∀ n ≥ M, dX (u m).1 (u n).1 < δ := by
    intro δ hδ
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < δ / 2 by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨M, fun m hm n hn ↦ ?_⟩
    have hpow_anti : ∀ {a b : ℕ}, a ≤ b → (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ a := fun hab ↦
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
    rcases le_total n m with hnm | hmn
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      have h1 := hdist_add n k
      have h2 := hpow_anti hn
      linarith
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      rw [hdX_symm]
      have h1 := hdist_add m k
      have h2 := hpow_anti hm
      linarith
  obtain ⟨xstar, hxstar_lim⟩ := hcomplete (fun k ↦ (u k).1) hcauchy
  have hxstar : nX xstar ≤ 1 := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨M, hM⟩ := hxstar_lim δ hδ
    have h1 := hdX_tri xstar (u M).1 x0
    rw [hdX_zero, hdX_zero, hdX_symm xstar (u M).1] at h1
    linarith [(u M).2, hM M le_rfl]
  have hSx : S (N xstar hxstar) = xstar := by
    refine hdX_eq _ _ (le_antisymm ?_ (hdX_nonneg _ _))
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨M, hM⟩ := hxstar_lim (δ / 2) (by positivity)
    have h1 := hdX_tri (S (N xstar hxstar)) (u (M + 1)).1 xstar
    have h2 : dX (S (N xstar hxstar)) (u (M + 1)).1 ≤ (1 / 2 : ℝ) * dX xstar (u M).1 :=
      hcontr xstar (u M).1 hxstar (u M).2
    rw [hdX_symm xstar (u M).1] at h2
    have hM0 := hM M le_rfl
    have hM1 := hM (M + 1) (Nat.le_succ M)
    linarith
  refine ⟨xstar, hxstar, ?_⟩
  calc L xstar = L (S (N xstar hxstar)) := congrArg L hSx.symm
    _ = N xstar hxstar := hS_right _

end PositiveDefiniteMatrices

section AtlasExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M]

namespace DeTurckAtlas

variable {g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  (A : DeTurckAtlas I M g₀)

omit [FiniteDimensional ℝ E] in
private theorem norm_tensorX_val {T : ℝ} {hT : 0 < T} (w : A.TensorX hT) :
    ‖w.1‖ = ‖w‖ := by
  rw [← dist_zero_right, ← dist_zero_right, Subtype.dist_eq]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem dist_ambX_zero {T : ℝ} {hT : 0 < T} (w : A.TensorX hT) :
    dist w.1 0 = ‖w‖ := by
  rw [← A.norm_tensorX_val w, dist_zero_right]

omit [FiniteDimensional ℝ E] in
private theorem dist_ambX_eq_norm_sub {T : ℝ} {hT : 0 < T} (u v : A.TensorX hT) :
    dist u.1 v.1 = ‖u - v‖ := by
  rw [← A.dist_ambX_zero (u - v), Submodule.coe_sub, ← sub_self v.1, dist_sub_right]

omit [FiniteDimensional ℝ E] in
private theorem opNorm_apply_tensorX {T : ℝ} {hT : 0 < T}
    (S : A.TensorY hT →L[ℝ] A.TensorX hT) {C : ℝ} (hS : ‖S‖ ≤ C) (y : A.TensorY hT) :
    ‖S y‖ ≤ C * ‖y‖ := by
  have h := S.le_of_opNorm_le hS y
  rw [← dist_zero_right (S y), Subtype.dist_eq] at h
  rw [← A.dist_ambX_zero (S y)]
  exact h

omit [FiniteDimensional ℝ E] in
private theorem tensorX_complete_eps {T : ℝ} {hT : 0 < T}
    (u : ℕ → A.TensorX hT)
    (hu : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ‖u m - u n‖ < ε) :
    ∃ x : A.TensorX hT, ∀ ε > 0, ∃ N, ∀ n ≥ N, ‖u n - x‖ < ε := by
  have hcauchy : CauchySeq (fun n ↦ (u n).1) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [A.dist_ambX_eq_norm_sub (u m) (u n)]
    exact hN m hm n hn
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hx_mem : x ∈ A.TensorXSub hT :=
    (A.isClosed_tensorXSub hT).mem_of_tendsto hx (Filter.Eventually.of_forall fun n ↦ (u n).2)
  refine ⟨⟨x, hx_mem⟩, fun ε hε ↦ ?_⟩
  rw [Metric.tendsto_atTop] at hx
  obtain ⟨N, hN⟩ := hx ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hx' : (⟨x, hx_mem⟩ : A.TensorX hT).1 = x := rfl
  rw [← A.dist_ambX_eq_norm_sub (u n) ⟨x, hx_mem⟩, hx']
  exact hN n hn

/-! ### 2. Banach Fixed Point for `L0 w = Nop w` -/

/-- Short-time existence of a Banach fixed point `w ∈ A.TensorX hT` (`‖w‖ ≤ 1`, `0 < T ≤ A.tDet`)
solving `A.L0 hT w = A.Nop hT hTd w hw`. -/
theorem exists_fixedPoint_L0_eq_Nop :
    ∃ T : ℝ, ∃ hT : 0 < T, ∃ hTd : T ≤ A.tDet,
      ∃ w : A.TensorX hT, ∃ hw : ‖w‖ ≤ 1,
        A.L0 hT w = A.Nop hT hTd w hw := by
  obtain ⟨T₀, hT₀_pos, C_S, hC_S_pos, hS_ex⟩ := A.exists_rightInverse_L0
  let ε : ℝ := 1 / (2 * (C_S + 1))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨T₁, hT₁_pos, hT₁_le, hN_bds⟩ := A.exists_small_time_Nop_bounds hε_pos
  let T : ℝ := min T₀ T₁
  have hT : 0 < T := lt_min hT₀_pos hT₁_pos
  have hT0 : T ≤ T₀ := min_le_left _ _
  have hT1 : T ≤ T₁ := min_le_right _ _
  have hTd : T ≤ A.tDet := hT1.trans hT₁_le
  obtain ⟨S, hS_norm, hS_right⟩ := hS_ex hT hT0
  obtain ⟨hN0, hNlip⟩ := hN_bds hT hT1 hTd
  have hCε : C_S * ε ≤ 1 / 2 := by
    have hle : C_S ≤ C_S + 1 := le_add_of_nonneg_right zero_le_one
    have hpos : 0 < C_S + 1 := by positivity
    calc C_S * ε ≤ (C_S + 1) * (1 / (2 * (C_S + 1))) :=
          mul_le_mul_of_nonneg_right hle hε_pos.le
      _ = 1 / 2 := by field_simp [hpos.ne']
  obtain ⟨w, hw, hfix⟩ := exists_fixedPoint_of_rightInverse
    (0 : A.TensorX hT)
    (fun x ↦ ‖x‖) (fun a b ↦ ‖a - b‖)
    (fun y ↦ ‖y‖) (fun y₁ y₂ ↦ ‖y₁ - y₂‖)
    (by simp)
    (fun a b ↦ by rw [← A.dist_ambX_eq_norm_sub, ← A.dist_ambX_eq_norm_sub, dist_comm])
    (fun a b c ↦ by
      rw [← A.dist_ambX_eq_norm_sub, ← A.dist_ambX_eq_norm_sub, ← A.dist_ambX_eq_norm_sub]
      exact dist_triangle _ _ _)
    (fun a ↦ by rw [← A.dist_ambX_eq_norm_sub, ← A.dist_ambX_zero]; rfl)
    (fun a ↦ by rw [← A.dist_ambX_eq_norm_sub, dist_self])
    (fun a b ↦ by rw [← A.dist_ambX_eq_norm_sub]; exact dist_nonneg)
    (fun a b h ↦ by rw [← A.dist_ambX_eq_norm_sub, dist_eq_zero] at h; exact Subtype.ext h)
    (fun y₁ y₂ ↦ by
      have heq : y₁ = (y₁ - y₂) + y₂ := by abel
      calc ‖y₁‖ = ‖(y₁ - y₂) + y₂‖ := by rw [← heq]
        _ ≤ _ := norm_add_le _ _)
    (fun u hu ↦ A.tensorX_complete_eps u hu)
    (fun x ↦ A.L0 hT x) (fun y ↦ S y) hC_S_pos hε_pos hCε
    (fun y ↦ A.opNorm_apply_tensorX S hS_norm y)
    (fun y₁ y₂ ↦ by
      have heq : ‖S y₁ - S y₂‖ = ‖S (y₁ - y₂)‖ := by
        rw [← A.dist_ambX_eq_norm_sub (S y₁) (S y₂), ← A.dist_ambX_zero (S (y₁ - y₂)),
          S.map_sub y₁ y₂, Submodule.coe_sub, ← sub_self (S y₂).1, dist_sub_right]
      rw [heq]
      exact A.opNorm_apply_tensorX S hS_norm (y₁ - y₂))
    (fun y ↦ by
      have h := congrArg (fun T : A.TensorY hT →L[ℝ] A.TensorY hT ↦ T y) hS_right
      simpa using h)
    (A.Nop hT hTd) hN0 hNlip
  exact ⟨T, hT, hTd, w, hw, hfix⟩

/-! ### 3. Joint Space-Time Smoothness via the Quasilinear Parabolic Bootstrap -/

/-- Every fixed-point solution `A.L0 hT w = A.Nop hT hTd w hw` produces jointly `C^∞` chartwise
metric components `A.Gext hT w s j k` on `interior (A.χ s ⁻¹' {1}) ×ˢ Icc 0 T`. -/
theorem contDiffOn_Gext_of_L0_eq_Nop {T : ℝ} (hT : 0 < T) (hTd : T ≤ A.tDet)
    (w : A.TensorX hT) (hw : ‖w‖ ≤ 1)
    (heq : A.L0 hT w = A.Nop hT hTd w hw) (s : Fin A.N) (j k : Fin A.n) :
    ContDiffOn ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin A.n) × ℝ ↦
        A.Gext hT w s j k (slabMk q.1 (projIcc 0 T hT.le q.2)))
      (interior (A.χ s ⁻¹' {1}) ×ˢ Icc 0 T) := by
  let U : Set (EuclideanSpace ℝ (Fin A.n)) := interior (A.χ s ⁻¹' {1})
  let Ω : Set (Fin A.n × Fin A.n → ℝ) := posDefMatrixSet A.n
  let Acoeff : EuclideanSpace ℝ (Fin A.n) × (Fin A.n × Fin A.n → ℝ) → Fin A.n → Fin A.n → ℝ :=
    fun q p r ↦ (Matrix.of fun a c ↦ q.2 (a, c))⁻¹ p r
  let F : Fin A.n × Fin A.n →
      EuclideanSpace ℝ (Fin A.n) × SpatialJet A.n (Fin A.n × Fin A.n) 1 → ℝ :=
    fun jk q ↦ deTurckLowerOrder g₀ A.b (A.pts s) (A.eE.symm q.1)
      (fun a c ↦ jetBaseL 1 q.2 (a, c)) (fun m a c ↦ jetGradL m 0 q.2 (a, c)) jk.1 jk.2
  let u : Fin A.n × Fin A.n → slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T → ℝ :=
    fun jk pt ↦ A.Gext hT w s jk.1 jk.2 pt
  have hU_sub_V : U ⊆ A.V s := fun x hx ↦ by
    have hχ1 : A.χ s x = 1 := interior_subset hx
    exact A.mem_V_of_mem_tsupport_χ (subset_tsupport (A.χ s) (by simp [Function.mem_support, hχ1]))
  have hU_sub_ζ : ∀ x ∈ U, A.ζ s x = 1 := fun x hx ↦ by
    have hχ1 : A.χ s x = 1 := interior_subset hx
    have hχ_ts : x ∈ tsupport (A.χ s) :=
      subset_tsupport (A.χ s) (by simp [Function.mem_support, hχ1])
    exact interior_subset (A.hζ_one s hχ_ts)
  have hA_smooth (p r : Fin A.n) : ContDiffOn ℝ ∞ (fun q ↦ Acoeff q p r) (U ×ˢ Ω) := by
    intro q hq
    refine contDiffWithinAt_matrix_inv_entry
      (A := fun q' : EuclideanSpace ℝ (Fin A.n) × (Fin A.n × Fin A.n → ℝ) ↦
        Matrix.of fun a c ↦ q'.2 (a, c)) ?_ hq.2.1 p r
    intro a c
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin A.n × Fin A.n ↦ ℝ)
      (a, c)).contDiff).comp contDiff_snd).contDiffWithinAt
  have hA_ell : ∀ x ∈ U, ∀ y ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin A.n), ξ ≠ 0 →
      0 < (Matrix.of fun p r ↦ Acoeff (x, y) p r).toQuadraticForm' ξ := by
    intro _ _ y hy ξ hξ
    change 0 < (Matrix.of fun p r ↦ (Matrix.of fun a c ↦ y (a, c))⁻¹ p r).toQuadraticForm' ξ
    have hof : (Matrix.of fun p r ↦ (Matrix.of fun a c ↦ y (a, c))⁻¹ p r) =
        (Matrix.of fun a c ↦ y (a, c))⁻¹ := by ext p r; rfl
    rw [hof]
    exact pos_quadraticForm'_inv (Matrix.of fun a c ↦ y (a, c)) hy.1 hy.2 ξ hξ
  have hF_smooth (jk : Fin A.n × Fin A.n) : ContDiffOn ℝ ∞ (F jk) (U ×ˢ jetDom A.n Ω 1) := by
    let Φmap : EuclideanSpace ℝ (Fin A.n) × SpatialJet A.n (Fin A.n × Fin A.n) 1 →
        E × (Fin A.n → Fin A.n → ℝ) × (Fin A.n → Fin A.n → Fin A.n → ℝ) :=
      fun q ↦ (A.eE.symm q.1, fun a c ↦ jetBaseL 1 q.2 (a, c), fun m a c ↦ jetGradL m 0 q.2 (a, c))
    have hΦ_cd : ContDiff ℝ ∞ Φmap := by
      refine (A.eE.symm.contDiff.comp contDiff_fst).prodMk ?_
      refine (contDiff_pi.2 fun a ↦ contDiff_pi.2 fun c ↦ ?_).prodMk ?_
      · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin A.n × Fin A.n ↦ ℝ)
          (a, c)).comp (jetBaseL 1)).contDiff.comp contDiff_snd
      · exact contDiff_pi.2 fun m ↦ contDiff_pi.2 fun a ↦ contDiff_pi.2 fun c ↦
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin A.n × Fin A.n ↦ ℝ)
            (a, c)).comp (jetGradL m 0)).contDiff.comp contDiff_snd
    have hmaps : MapsTo Φmap (U ×ˢ jetDom A.n Ω 1)
        ((extChartAt I (A.pts s)).target ×ˢ
          {G : Fin A.n → Fin A.n → ℝ | (Matrix.of G).det ≠ 0} ×ˢ Set.univ) := by
      intro q ⟨hqU, hqJ⟩
      refine ⟨A.mem_V_iff.mp (hU_sub_V hqU), ?_, trivial⟩
      have hmemΩ : (fun p : Fin A.n × Fin A.n ↦ jetBaseL 1 q.2 p) ∈ Ω := by
        simpa [mem_jetDom, jetBaseL_apply] using hqJ
      exact hmemΩ.1
    exact (contDiffOn_deTurckLowerOrder g₀ A.b (A.pts s) jk.1 jk.2).comp hΦ_cd.contDiffOn hmaps
  have hu_mem : ∀ x ∈ U, ∀ t : Icc (0 : ℝ) T, (fun p ↦ u p (slabMk x t)) ∈ Ω := by
    intro x _ t
    refine ⟨?_, fun ξ hξ ↦ lt_of_lt_of_le
      (mul_pos A.cPd_pos (sq_pos_of_pos (norm_pos_iff.mpr hξ)))
      (A.cPd_le_Gext_quadraticForm hT hTd hw s (slabMk x t) ξ)⟩
    have hdet_eq : (A.GextMat hT w s).det (slabMk x t) =
        (Matrix.of fun a c ↦ A.Gext hT w s a c (slabMk x t)).det := by
      have hm := (HolderSpace.evalA (slabMk x t)).toRingHom.map_det (A.GextMat hT w s)
      rw [← HolderSpace.evalA_apply (slabMk x t) (A.GextMat hT w s).det]
      have hcoe : HolderSpace.evalA (slabMk x t) (A.GextMat hT w s).det =
          (HolderSpace.evalA (slabMk x t)).toRingHom (A.GextMat hT w s).det := rfl
      rw [hcoe, hm]
      refine congrArg Matrix.det ?_
      ext a c
      exact (HolderSpace.evalA_apply (slabMk x t) (A.GextMat hT w s a c)).trans
        (A.GextMat_apply hT w s a c (slabMk x t))
    have hpos : 0 < (Matrix.of fun a c ↦ A.Gext hT w s a c (slabMk x t)).det := by
      rw [← hdet_eq]
      exact A.cDet_pos.trans_le (A.cDet_le_GextMat_det hT hTd hw s (slabMk x t))
    exact hpos.ne'
  have hu₀ : ∀ jk, ContDiffOn ℝ ∞
      (fun x ↦ u jk (slabMk x ⟨0, left_mem_Icc.2 hT.le⟩)) U := by
    intro jk
    have heq0 : (fun x ↦ u jk (slabMk x ⟨0, left_mem_Icc.2 hT.le⟩)) = A.G0Cut s jk.1 jk.2 := by
      funext x
      change A.Gext hT w s jk.1 jk.2 (slabMk x ⟨0, left_mem_Icc.2 hT.le⟩) = _
      rw [A.Gext_def, A.Gbase_def, ParabolicC2HolderSpace.add_apply,
        ParabolicC2HolderSpace.add_apply, A.G0CutC2_apply, A.linH1C2_apply, A.recX_apply]
      simp only [space_slabMk, time_slabMk, slabSpaceMap_slabMk, zero_mul, add_zero]
      have hrec0 : ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
          A.weight s r a c jk.1 jk.2 x *
            w.1 r a c (slabMk (A.ΦExt r s x) ⟨0, left_mem_Icc.2 hT.le⟩) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun c _ ↦ by
          rw [DeTurckAtlas.TensorX.val_zero A w r a c (A.ΦExt r s x), mul_zero]
      rw [hrec0, add_zero]
    rw [heq0]
    exact (A.contDiff_G0Cut s jk.1 jk.2).contDiffOn
  have hu_cut : ∀ (χ : EuclideanSpace ℝ (Fin A.n) → ℝ),
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
      ∀ jk, ∃ v : ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT,
        ∀ x t, v (slabMk x t) = χ x * u jk (slabMk x t) := fun χ hχ hsupp _ jk ↦
    ⟨mulSmoothC2L (hab := hT) dtAlpha_le_one hχ hsupp (A.Gext hT w s jk.1 jk.2),
      fun x t ↦ by rw [mulSmoothC2L_apply, space_slabMk]⟩
  have hpde : ∀ jk, ∀ x ∈ U, ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (fun τ ↦ u jk (slabMk x (projIcc 0 T hT.le τ)))
        ((∑ p, ∑ r, Acoeff (x, fun i ↦ u i (slabMk x t)) p r *
            spatialPartialDeriv A.n 2 ![p, r] (fun y ↦ u jk (slabMk y t)) x) +
          F jk (x, jetVal A.n 1 (fun i y ↦ u i (slabMk y t)) x))
        (Icc 0 T) t := by
    intro jk x hxU t
    have hR0 : A.Rgeom hT hTd w hw s jk.1 jk.2 (slabMk x t) = 0 :=
      A.Rgeom_eq_zero_of_L0_eq_Nop hT hTd w hw heq s hxU t jk.1 jk.2
    have hζ1 : A.ζ s x = 1 := hU_sub_ζ x hxU
    have hGinv_symm : ∀ a c, (Matrix.of fun p r ↦ A.Gext hT w s p r (slabMk x t))⁻¹ a c =
        (Matrix.of fun p r ↦ A.Gext hT w s p r (slabMk x t))⁻¹ c a := by
      have hs : (Matrix.of fun p r ↦ A.Gext hT w s p r (slabMk x t)).IsSymm := by
        ext a c; simp [A.Gext_symm hT w s]
      intro a c
      have hst : ((Matrix.of fun p r ↦ A.Gext hT w s p r (slabMk x t))⁻¹)ᵀ =
          (Matrix.of fun p r ↦ A.Gext hT w s p r (slabMk x t))⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, hs.eq]
      exact congrArg (fun M : Matrix (Fin A.n) (Fin A.n) ℝ ↦ M c a) hst
    have hdG_symm : ∀ m a c,
        pd1L hT m (A.Gext hT w s a c) (slabMk x t) =
          pd1L hT m (A.Gext hT w s c a) (slabMk x t) := fun m a c ↦ by
      rw [A.Gext_symm hT w s a c]
    have hlow_eq : A.deTurckLowH hT hTd hw s jk.1 jk.2 (slabMk x t) =
        deTurckLowerOrder g₀ A.b (A.pts s) (A.eE.symm x)
          (fun a c ↦ A.Gext hT w s a c (slabMk x t))
          (fun m a c ↦ pd1L hT m (A.Gext hT w s a c) (slabMk x t)) jk.1 jk.2 := by
      rw [A.deTurckLowH_apply, space_slabMk,
        deTurckLowAlg_eq_raw_of_symm _ _ _ _ _ hGinv_symm hdG_symm jk.1 jk.2]
      exact A.deTurckLowAlgRaw_eq_deTurckLowerOrder hζ1 _ _ jk.1 jk.2
    have hprinc : (∑ p : Fin A.n, (∑ r : Fin A.n,
          A.GextInv hT hTd hw s p r * pd2L hT p r (A.Gext hT w s jk.1 jk.2)) (slabMk x t)) =
        ∑ p : Fin A.n, ∑ r : Fin A.n,
          (Matrix.of fun a c ↦ A.Gext hT w s a c (slabMk x t))⁻¹ p r *
            pd2L hT p r (A.Gext hT w s jk.1 jk.2) (slabMk x t) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [HolderSpace.sum_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [HolderSpace.mul_apply, A.GextInv_apply]
    rw [A.Rgeom_def, HolderSpace.sub_apply, HolderSpace.sub_apply, HolderSpace.sum_apply,
      hprinc, hlow_eq] at hR0
    have htd_eq : ParabolicC2HolderSpace.timeDerivL (A.Gext hT w s jk.1 jk.2) (slabMk x t) =
        (∑ p : Fin A.n, ∑ r : Fin A.n,
            Acoeff (x, fun i ↦ u i (slabMk x t)) p r *
              spatialPartialDeriv A.n 2 ![p, r] (fun y ↦ u jk (slabMk y t)) x) +
          F jk (x, jetVal A.n 1 (fun i y ↦ u i (slabMk y t)) x) := by
      have hsub : ParabolicC2HolderSpace.timeDerivL (A.Gext hT w s jk.1 jk.2) (slabMk x t) =
          (∑ p : Fin A.n, ∑ r : Fin A.n,
              (Matrix.of fun a c ↦ A.Gext hT w s a c (slabMk x t))⁻¹ p r *
                pd2L hT p r (A.Gext hT w s jk.1 jk.2) (slabMk x t)) +
            deTurckLowerOrder g₀ A.b (A.pts s) (A.eE.symm x)
              (fun a c ↦ A.Gext hT w s a c (slabMk x t))
              (fun m a c ↦ pd1L hT m (A.Gext hT w s a c) (slabMk x t)) jk.1 jk.2 := by
        linarith
      rw [hsub]
      congr 1
      · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        rw [partialDeriv_two_parabolic, ← pd2L_apply]
      · dsimp only [F]
        congr 1
        · funext a c
          rw [jetBaseL_apply, jetVal_apply]
          change u (a, c) (slabMk x t) =
            spatialPartialDeriv A.n 0 Fin.elim0 (fun y ↦ u (a, c) (slabMk y t)) x
          rw [partialDeriv_zero]
        · funext m a c
          rw [jetGradL_apply, jetVal_apply, partialDeriv_one_parabolic, ← pd1L_apply]
    have hd := (A.Gext hT w s jk.1 jk.2).hasTimeDerivWithinAt x t
    simpa only [ParabolicC2HolderSpace.timeExtension_def, htd_eq] using hd
  exact contDiffOn_of_quasilinear_parabolic dtAlpha_pos dtAlpha_lt_one isOpen_interior
    (isOpen_posDefMatrixSet A.n) Acoeff hA_smooth hA_ell F hF_smooth u hu_mem hu₀ hu_cut hpde
    (j, k)

omit [FiniteDimensional ℝ E] in
private theorem eq_sum_frame (s : Fin A.N) {y : M} (hy : y ∈ A.U s) (v : TangentSpace I y) :
    let e := trivializationAt E (TangentSpace I) (A.pts s)
    let hbase : y ∈ e.baseSet := by simpa [e, A.mem_U_iff] using hy
    v = ∑ j : Fin A.n,
      (A.b.repr (e.continuousLinearEquivAt ℝ y hbase v) j) • A.frame s j y := by
  intro e hbase
  simp only [A.frame_def, e.coe_continuousLinearEquivAt_eq hbase]
  exact A.b.eq_sum_repr_continuousLinearMapAt_smul_localFrame hbase v

end DeTurckAtlas

/-! ### 4. Global Short-Time Smooth Solution of the Ricci–DeTurck Flow -/

/-- **Short-Time Smooth Existence for the Ricci–DeTurck Flow**: on any compact boundaryless smooth
manifold `M`, for every smooth initial Riemannian metric `g₀`, there exist `T > 0` and a jointly
smooth family `g_D : ℝ → ContMDiffRiemannianMetric` on `Icc 0 T × M` with `g_D 0 = g₀` solving
`∂_t g_D = -2 Ric(g_D) + ℒ_{W(g_D, g₀)} g_D`. -/
theorem exists_short_time_smooth_ricciDeTurck
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    ∃ T : ℝ, 0 < T ∧
      ∃ g_D : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
        ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
          (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
            (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
            q.2 ((g_D q.1).inner q.2)) (Icc 0 T ×ˢ Set.univ) ∧
        g_D 0 = g₀ ∧
        ∀ t ∈ Icc 0 T, ∀ (x : M) (v w : TangentSpace I x),
          HasDerivWithinAt (fun τ ↦ (g_D τ).inner x v w)
            (-2 * metricRicciCLM (g_D t) x v w +
              metricLieDeriv (g_D t) (deTurckField (g_D t) g₀) x v w) (Icc 0 T) t := by
  classical
  obtain ⟨A⟩ := exists_deTurckAtlas g₀
  obtain ⟨T, hT, hTd, w, hw, heq⟩ := A.exists_fixedPoint_L0_eq_Nop
  -- Step 1: Every point `x : M` is covered by some chart `s` in `interior (A.χ s ⁻¹' {1})`.
  have hcover (x : M) : ∃ s : Fin A.N, x ∈ A.U s ∧ A.φ s x ∈ interior (A.χ s ⁻¹' {1}) := by
    have hsum1 : ∑ r : Fin A.N, A.ρ r x = 1 := by
      simpa [finsum_eq_sum_of_fintype] using A.ρ.sum_eq_one (mem_univ x)
    have hne : ∃ s : Fin A.N, A.ρ s x ≠ 0 := by
      by_contra hall
      have h0 : ∑ r : Fin A.N, A.ρ r x = 0 :=
        Finset.sum_eq_zero fun r _ ↦ not_not.mp fun hr ↦ hall ⟨r, hr⟩
      linarith
    obtain ⟨s, hs_ne⟩ := hne
    have hx_ts : x ∈ tsupport (A.ρ s) :=
      subset_tsupport (A.ρ s) (by simp [Function.mem_support, hs_ne])
    have hxU : x ∈ A.U s := A.mem_U_of_mem_tsupport_ρ hx_ts
    have hK0 : A.φ s x ∈ A.K₀ s := A.φ_mem_K₀_of_mem_tsupport_ρ hx_ts
    have hψ1 : A.ψ s (A.φ s x) = 1 := A.ψ_eq_one_of_mem_K₀ hK0
    have hψ_ts : A.φ s x ∈ tsupport (A.ψ s) :=
      subset_tsupport (A.ψ s) (by simp [Function.mem_support, hψ1])
    exact ⟨s, hxU, A.hχ_one s hψ_ts⟩
  let pick (x : M) : Fin A.N := Classical.choose (hcover x)
  have hpick_U (x : M) : x ∈ A.U (pick x) := (Classical.choose_spec (hcover x)).1
  have hpick_χ (x : M) : A.φ (pick x) x ∈ interior (A.χ (pick x) ⁻¹' {1}) :=
    (Classical.choose_spec (hcover x)).2
  have hpick_ζ (x : M) : A.ζ (pick x) (A.φ (pick x) x) = 1 := by
    have hχ1 : A.χ (pick x) (A.φ (pick x) x) = 1 := interior_subset (hpick_χ x)
    have hχ_ts : A.φ (pick x) x ∈ tsupport (A.χ (pick x)) :=
      subset_tsupport (A.χ (pick x)) (by simp [Function.mem_support, hχ1])
    exact interior_subset (A.hζ_one (pick x) hχ_ts)
  -- Step 2: Global chart-independent bilinear section `innerD`.
  let innerD (t : ℝ) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    A.chartBilinAt (pick x) x (hpick_U x)
      (fun a c ↦ A.Gext hT w (pick x) a c (slabMk (A.φ (pick x) x) (projIcc 0 T hT.le t)))
  have hbilin_ext (s : Fin A.N) {x : M} (hx : x ∈ A.U s)
      {B₁ B₂ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
      (hfr : ∀ j k : Fin A.n, B₁ (A.frame s j x) (A.frame s k x) =
        B₂ (A.frame s j x) (A.frame s k x)) :
      B₁ = B₂ := by
    ext v u
    rw [A.eq_sum_frame s hx v, A.eq_sum_frame s hx u]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hfr k j]
  have hinnerD_eq_chart (s : Fin A.N) {x : M} (hx : x ∈ A.U s)
      (hζs : A.ζ s (A.φ s x) = 1) (t : ℝ) :
      innerD t x = A.chartBilinAt s x hx
        (fun a c ↦ A.Gext hT w s a c (slabMk (A.φ s x) (projIcc 0 T hT.le t))) := by
    refine hbilin_ext s hx fun j k ↦ ?_
    dsimp only [innerD]
    rw [A.chartBilinAt_frame s hx, A.frame_change hx (hpick_U x) j, map_sum]
    simp only [sum_apply]
    have hlhs : ∑ a : Fin A.n,
        A.chartBilinAt (pick x) x (hpick_U x)
          (fun a' c' ↦ A.Gext hT w (pick x) a' c'
            (slabMk (A.φ (pick x) x) (projIcc 0 T hT.le t)))
          (A.J (pick x) s (A.φ s x) a j • A.frame (pick x) a x) (A.frame s k x) =
        ∑ a : Fin A.n, ∑ c : Fin A.n,
          A.J (pick x) s (A.φ s x) a j * A.J (pick x) s (A.φ s x) c k *
            A.Gext hT w (pick x) a c (slabMk (A.φ (pick x) x) (projIcc 0 T hT.le t)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_smul, smul_apply, A.frame_change hx (hpick_U x) k, map_sum, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [map_smul, smul_eq_mul, A.chartBilinAt_frame (pick x) (hpick_U x)]
      ring
    rw [hlhs, ← A.Gext_transform hT w hx (hpick_U x) hζs (hpick_ζ x) (projIcc 0 T hT.le t) j k]
  -- Step 3: Joint smoothness on `Icc 0 T ×ˢ Set.univ`.
  have hinnerD_cm : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        q.2 (innerD q.1 q.2)) (Icc 0 T ×ˢ Set.univ) := by
    intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
    let s := pick x₀
    let e := trivializationAt E (TangentSpace I) (A.pts s)
    have hbase_eq : e.baseSet = A.U s := by ext y; simp [e, A.mem_U_iff]
    have hφ_cm : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin A.n)) ∞ (A.φ s) (A.U s) := by
      have h1 : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I (A.pts s)) (A.U s) := by
        rw [← hbase_eq]
        simpa [e, extChartAt_source] using contMDiffOn_extChartAt (I := I) (x := A.pts s)
      have hφeq : A.φ s = A.eE ∘ extChartAt I (A.pts s) := funext fun y ↦ A.φ_def s y
      rw [hφeq]
      exact A.eE.contDiff.contMDiff.comp_contMDiffOn h1
    let Os : Set M := A.U s ∩ A.φ s ⁻¹' interior (A.χ s ⁻¹' {1})
    have hOs_open : IsOpen Os :=
      hφ_cm.continuousOn.isOpen_inter_preimage (A.isOpen_U s) isOpen_interior
    have hx₀_Os : x₀ ∈ Os := ⟨hpick_U x₀, hpick_χ x₀⟩
    have hpair_cm : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.n) × ℝ) ∞
        (fun q : ℝ × M ↦ (A.φ s q.2, q.1)) (Icc 0 T ×ˢ Os) :=
      (hφ_cm.comp contMDiffOn_snd (fun q (hq : q ∈ Icc 0 T ×ˢ Os) ↦ hq.2.1)).prodMk_space
        contMDiffOn_fst
    have hcomp_sm (j k : Fin A.n) :
        ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
          (fun q : ℝ × M ↦ innerD q.1 q.2 (e.localFrame A.b j q.2) (e.localFrame A.b k q.2))
          (Icc 0 T ×ˢ Os) := by
      have hG_sm : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
          (fun q : ℝ × M ↦ A.Gext hT w s j k (slabMk (A.φ s q.2) (projIcc 0 T hT.le q.1)))
          (Icc 0 T ×ˢ Os) :=
        (A.contDiffOn_Gext_of_L0_eq_Nop hT hTd w hw heq s j k).contMDiffOn.comp hpair_cm
          (fun q hq ↦ ⟨hq.2.2, hq.1⟩)
      refine hG_sm.congr fun q hq ↦ ?_
      have hχ1 : A.χ s (A.φ s q.2) = 1 := interior_subset hq.2.2
      have hζ1 : A.ζ s (A.φ s q.2) = 1 :=
        interior_subset (A.hζ_one s (subset_tsupport (A.χ s) (by simp [Function.mem_support, hχ1])))
      rw [hinnerD_eq_chart s hq.2.1 hζ1 q.1, ← A.frame_def s j q.2, ← A.frame_def s k q.2,
        A.chartBilinAt_frame s hq.2.1]
    have hinner_sm (j : Fin A.n) :
        ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
          (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
            (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
            q.2 (innerD q.1 q.2 (e.localFrame A.b j q.2))) (Icc 0 T ×ˢ Os) := by
      let eTriv := trivializationAt ℝ (Bundle.Trivial M ℝ) (A.pts s)
      refine contMDiffOn_hom_of_localFrame (J := 𝓘(ℝ).prod I) (I := I) (n := ∞)
        (e := e) (e' := eTriv) (b := A.b) (f := Prod.snd) (u := Icc 0 T ×ˢ Os)
        contMDiffOn_snd (fun q hq ↦ ⟨hbase_eq.symm ▸ hq.2.1, by simp [eTriv]⟩) fun k ↦ ?_
      intro q hq
      rw [contMDiffWithinAt_totalSpace_iff (F := ℝ) (E := Bundle.Trivial M ℝ)]
      refine ⟨contMDiffWithinAt_snd, ?_⟩
      exact (hcomp_sm j k q hq).congr (fun _ _ ↦ by simp) (by simp)
    have hsm_Os : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          q.2 (innerD q.1 q.2)) (Icc 0 T ×ˢ Os) := by
      let eDual := e.continuousLinearMap (RingHom.id ℝ)
        (trivializationAt ℝ (Bundle.Trivial M ℝ) (A.pts s))
      refine contMDiffOn_hom_of_localFrame (J := 𝓘(ℝ).prod I) (I := I) (n := ∞)
        (e := e) (e' := eDual) (b := A.b) (f := Prod.snd) (u := Icc 0 T ×ˢ Os)
        contMDiffOn_snd (fun q hq ↦ ⟨hbase_eq.symm ▸ hq.2.1, by
          simp [eDual, hbase_eq.symm ▸ hq.2.1]⟩) hinner_sm
    have hnhds : Icc 0 T ×ˢ Os ∈ 𝓝[Icc 0 T ×ˢ Set.univ] (t₀, x₀) := by
      have hsub : (Set.univ ×ˢ Os) ∩ (Icc 0 T ×ˢ Set.univ) ⊆ Icc 0 T ×ˢ Os := by
        intro q ⟨⟨_, hqO⟩, ⟨hqt, _⟩⟩; exact ⟨hqt, hqO⟩
      exact mem_nhdsWithin.mpr ⟨Set.univ ×ˢ Os, isOpen_univ.prod hOs_open, ⟨trivial, hx₀_Os⟩, hsub⟩
    exact (hsm_Os (t₀, x₀) ⟨ht₀, hx₀_Os⟩).mono_of_mem_nhdsWithin hnhds
  -- Step 4: Package `g_D t` as a `ContMDiffRiemannianMetric` for every `t : ℝ`.
  have hsm_t (t : ℝ) : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        x (innerD t x)) := by
    let t' : ℝ := (projIcc 0 T hT.le t : ℝ)
    have ht'_mem : t' ∈ Icc 0 T := (projIcc 0 T hT.le t).2
    have hslice : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
          x (innerD t' x)) :=
      hinnerD_cm.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun x ↦ ⟨ht'_mem, trivial⟩
    refine hslice.congr fun x ↦ ?_
    have hproj : projIcc 0 T hT.le t' = projIcc 0 T hT.le t :=
      projIcc_of_mem hT.le ht'_mem
    simp only [innerD, hproj]
  have hsymm_t (t : ℝ) (x : M) (v u : TangentSpace I x) : innerD t x v u = innerD t x u v :=
    A.chartBilinAt_symm (pick x) (hpick_U x) (fun a c ↦ by rw [A.Gext_symm hT w (pick x) a c]) v u
  have hpos_t (t : ℝ) (x : M) (v : TangentSpace I x) (hv : v ≠ 0) : 0 < innerD t x v v :=
    A.chartBilinAt_pos (pick x) (hpick_U x)
      (fun ξ hξ ↦ lt_of_lt_of_le (mul_pos A.cPd_pos (sq_pos_of_pos (norm_pos_iff.mpr hξ)))
        (A.cPd_le_Gext_quadraticForm hT hTd hw (pick x)
          (slabMk (A.φ (pick x) x) (projIcc 0 T hT.le t)) ξ)) hv
  let g_D (t : ℝ) : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    ContMDiffRiemannianMetric.ofPositiveDefiniteSection ⟨innerD t, hsm_t t⟩
      ((mem_positiveDefiniteBilinearSections _).2
        ⟨(mem_symmetricBilinearSections _).2 (hsymm_t t), hpos_t t⟩)
  have hgD_inner (t : ℝ) (x : M) : (g_D t).inner x = innerD t x := by
    ext v u
    exact ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner _ _ x v u
  -- Step 5: Verify `g_D 0 = g₀` and the global Ricci–DeTurck PDE on `Icc 0 T`.
  have hgD0 : g_D 0 = g₀ := by
    ext x v u
    rw [hgD_inner]
    let s := pick x
    have h0_eq : innerD 0 x = g₀.inner x := by
      refine hbilin_ext s (hpick_U x) fun j k ↦ ?_
      rw [A.chartBilinAt_frame s (hpick_U x), ← A.G₀_eq_inner (hpick_U x) j k]
      have hproj0 : projIcc 0 T hT.le 0 = ⟨0, left_mem_Icc.2 hT.le⟩ := projIcc_left hT.le
      rw [hproj0, A.Gext_def, A.Gbase_def, ParabolicC2HolderSpace.add_apply,
        ParabolicC2HolderSpace.add_apply, A.G0CutC2_apply, A.linH1C2_apply, A.recX_apply]
      simp only [space_slabMk, time_slabMk, slabSpaceMap_slabMk, zero_mul, add_zero,
        A.G0Cut_eq_G₀_of_ζ_eq_one (hpick_ζ x)]
      have hrec0 : ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
          A.weight s r a c j k (A.φ s x) *
            w.1 r a c (slabMk (A.ΦExt r s (A.φ s x)) ⟨0, left_mem_Icc.2 hT.le⟩) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun c _ ↦ by
          rw [DeTurckAtlas.TensorX.val_zero A w r a c (A.ΦExt r s (A.φ s x)), mul_zero]
      rw [hrec0, add_zero]
    rw [h0_eq]
  refine ⟨T, hT, g_D, hinnerD_cm.congr fun q _ ↦ by simp [hgD_inner], hgD0, ?_⟩
  intro t ht x v u
  let s := pick x
  have hxU : x ∈ A.U s := hpick_U x
  have hxχ : A.φ s x ∈ interior (A.χ s ⁻¹' {1}) := hpick_χ x
  have hxζ : A.ζ s (A.φ s x) = 1 := hpick_ζ x
  -- Show the PDE on the local frame `(A.frame s j x, A.frame s k x)`.
  have hchart_ev (a c : Fin A.n) :
      (fun z ↦ (g_D t).toNondegenerateMetric.chartMetric (A.pts s) (A.eE.symm z) (A.b a) (A.b c))
        =ᶠ[𝓝 (A.φ s x)] fun z ↦ A.Gext hT w s a c (slabMk z ⟨t, ht⟩) := by
    filter_upwards [isOpen_interior.mem_nhds hxχ] with z hz
    have hχ1 : A.χ s z = 1 := interior_subset hz
    have hχ_ts : z ∈ tsupport (A.χ s) :=
      subset_tsupport (A.χ s) (by simp [Function.mem_support, hχ1])
    have hzV : z ∈ A.V s := A.mem_V_of_mem_tsupport_χ hχ_ts
    have hζz : A.ζ s z = 1 := interior_subset (A.hζ_one s hχ_ts)
    have hyU : A.φInv s z ∈ A.U s := A.φInv_mem_U hzV
    have hφy : A.φ s (A.φInv s z) = z := A.φ_φInv hzV
    have hcm : (g_D t).toNondegenerateMetric.chartMetric (A.pts s) (A.eE.symm z) (A.b a) (A.b c) =
        (g_D t).inner (A.φInv s z) (A.frame s a (A.φInv s z)) (A.frame s c (A.φInv s z)) := by
      have h1 := (g_D t).toNondegenerateMetric.chartMetric_extChartAt_apply_basis A.b
        (A.mem_U_iff.1 hyU) a c
      have h2 : extChartAt I (A.pts s) (A.φInv s z) = A.eE.symm z := by
        rw [A.φInv_def]; exact (extChartAt I (A.pts s)).right_inv (A.mem_V_iff.mp hzV)
      rw [h2] at h1
      simpa only [A.frame_def, ContMDiffRiemannianMetric.toNondegenerateMetric_apply] using h1
    have hζy : A.ζ s (A.φ s (A.φInv s z)) = 1 := by rw [hφy]; exact hζz
    rw [hcm, hgD_inner, hinnerD_eq_chart s hyU hζy t,
      A.chartBilinAt_frame s hyU, hφy]
    have hprojt : projIcc 0 T hT.le t = ⟨t, ht⟩ := projIcc_of_mem hT.le ht
    rw [hprojt]
  have h0m (a c : Fin A.n) :
      (g_D t).toNondegenerateMetric.chartMetric (A.pts s) (A.eE.symm (A.φ s x)) (A.b a) (A.b c) =
        A.Gext hT w s a c (slabMk (A.φ s x) ⟨t, ht⟩) :=
    (hchart_ev a c).self_of_nhds
  have h1m (p a c : Fin A.n) :
      fderiv ℝ (fun z ↦ (g_D t).toNondegenerateMetric.chartMetric (A.pts s) (A.eE.symm z)
        (A.b a) (A.b c)) (A.φ s x) (EuclideanSpace.single p 1) =
        pd1L hT p (A.Gext hT w s a c) (slabMk (A.φ s x) ⟨t, ht⟩) := by
    rw [(hchart_ev a c).fderiv_eq,
      ((A.Gext hT w s a c).hasSpatialFDerivAt ⟨t, ht⟩ (A.φ s x)).fderiv, pd1L_apply]
  have h2m (p q a c : Fin A.n) :
      fderiv ℝ (fderiv ℝ (fun z ↦ (g_D t).toNondegenerateMetric.chartMetric (A.pts s) (A.eE.symm z)
        (A.b a) (A.b c))) (A.φ s x) (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
        pd2L hT p q (A.Gext hT w s a c) (slabMk (A.φ s x) ⟨t, ht⟩) := by
    have hfd_ev : fderiv ℝ (fun z ↦ A.Gext hT w s a c (slabMk z ⟨t, ht⟩)) =
        fun z ↦ ParabolicC2HolderSpace.spatialFDerivL (A.Gext hT w s a c) (slabMk z ⟨t, ht⟩) :=
      funext fun z ↦ ((A.Gext hT w s a c).hasSpatialFDerivAt ⟨t, ht⟩ z).fderiv
    rw [((hchart_ev a c).fderiv).fderiv_eq, hfd_ev,
      ((A.Gext hT w s a c).hasSpatialSecondFDerivAt ⟨t, ht⟩ (A.φ s x)).fderiv, pd2L_apply]
  have hframe_pde (j k : Fin A.n) :
      HasDerivWithinAt (fun τ ↦ (g_D τ).inner x (A.frame s j x) (A.frame s k x))
        ((-2 : ℝ) * metricRicciCLM (g_D t) x (A.frame s j x) (A.frame s k x) +
          metricLieDeriv (g_D t) (deTurckField (g_D t) g₀) x (A.frame s j x) (A.frame s k x))
        (Icc 0 T) t := by
    have hfun : (fun τ ↦ (g_D τ).inner x (A.frame s j x) (A.frame s k x)) =
        fun τ ↦ A.Gext hT w s j k (slabMk (A.φ s x) (projIcc 0 T hT.le τ)) := by
      funext τ
      rw [hgD_inner, A.chartBilinAt_frame s hxU]
    have hR0 := A.Rgeom_eq_zero_of_L0_eq_Nop hT hTd w hw heq s hxχ ⟨t, ht⟩ j k
    have hRg := A.Rgeom_eq_geometric_of_matching_twoJet hT hTd w hw (g_D t) hxU hxζ ⟨t, ht⟩
      h0m h1m h2m j k
    have htd : ParabolicC2HolderSpace.timeDerivL (A.Gext hT w s j k) (slabMk (A.φ s x) ⟨t, ht⟩) =
        (-2 : ℝ) * metricRicciCLM (g_D t) x (A.frame s j x) (A.frame s k x) +
          metricLieDeriv (g_D t) (deTurckField (g_D t) g₀) x (A.frame s j x) (A.frame s k x) :=
      sub_eq_zero.mp (hRg.symm.trans hR0)
    rw [hfun, ← htd]
    have hd := (A.Gext hT w s j k).hasTimeDerivWithinAt (A.φ s x) ⟨t, ht⟩
    simpa only [ParabolicC2HolderSpace.timeExtension_def] using hd
  -- Expand arbitrary `v, u : TangentSpace I x` in the chart-`s` local frame.
  let e := trivializationAt E (TangentSpace I) (A.pts s)
  have hbase : x ∈ e.baseSet := by simpa [e, A.mem_U_iff] using hxU
  let cv : Fin A.n → ℝ := fun j ↦ A.b.repr (e.continuousLinearEquivAt ℝ x hbase v) j
  let cu : Fin A.n → ℝ := fun k ↦ A.b.repr (e.continuousLinearEquivAt ℝ x hbase u) k
  have hv_eq : v = ∑ j : Fin A.n, cv j • A.frame s j x := A.eq_sum_frame s hxU v
  have hu_eq : u = ∑ k : Fin A.n, cu k • A.frame s k x := A.eq_sum_frame s hxU u
  have hfun_bilin : (fun τ ↦ (g_D τ).inner x v u) =
      fun τ ↦ ∑ j : Fin A.n, ∑ k : Fin A.n,
        (cv j * cu k) * (g_D τ).inner x (A.frame s j x) (A.frame s k x) := by
    funext τ
    conv_lhs => rw [hv_eq, hu_eq]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hric_bilin : metricRicciCLM (g_D t) x v u =
      ∑ j : Fin A.n, ∑ k : Fin A.n,
        (cv j * cu k) * metricRicciCLM (g_D t) x (A.frame s j x) (A.frame s k x) := by
    conv_lhs => rw [hv_eq, hu_eq]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hlie_bilin : metricLieDeriv (g_D t) (deTurckField (g_D t) g₀) x v u =
      ∑ j : Fin A.n, ∑ k : Fin A.n,
        (cv j * cu k) *
          metricLieDeriv (g_D t) (deTurckField (g_D t) g₀) x (A.frame s j x) (A.frame s k x) := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g_D t).toRiemannianMetric⟩
    have hW_md : MDiffAt (T% (deTurckField (g_D t) g₀)) x :=
      (contMDiff_deTurckField (g_D t) g₀ x).mdifferentiableAt (by simp)
    rw [lieDerivMetric_eq_leviCivita (g_D t) (fun _ _ _ ↦ rfl) hW_md]
    simp_rw [lieDerivMetric_eq_leviCivita (g_D t) (fun _ _ _ ↦ rfl) hW_md]
    conv_lhs => rw [hv_eq, hu_eq]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hrhs_eq :
      (-2 : ℝ) * metricRicciCLM (g_D t) x v u +
        metricLieDeriv (g_D t) (deTurckField (g_D t) g₀) x v u =
      ∑ j : Fin A.n, ∑ k : Fin A.n,
        (cv j * cu k) * ((-2 : ℝ) * metricRicciCLM (g_D t) x (A.frame s j x) (A.frame s k x) +
          metricLieDeriv (g_D t) (deTurckField (g_D t) g₀) x (A.frame s j x) (A.frame s k x)) := by
    rw [hric_bilin, hlie_bilin]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun_bilin, hrhs_eq]
  exact HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ ↦
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ ↦
      (hframe_pde j k).const_mul (cv j * cu k)

end AtlasExistence

end TauCeti.Manifold
