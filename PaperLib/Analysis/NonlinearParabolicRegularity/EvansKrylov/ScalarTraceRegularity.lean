module

public import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.ScalarTraceHolder
public import PaperLib.Analysis.PDE.ParabolicContinuation.Defs

import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.InitialExtension
import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.ParabolicJet
import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.SchauderBootstrap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled

/-!
# Concavity-Free Tian–Wang Scalar-Trace Parabolic Interior Regularity

Under standard Lean axioms, interior parabolic `C^{2,β}` and all-order `iteratedFDeriv` regularity
for smooth
solutions of scalar-trace fully nonlinear uniformly parabolic equations
`∂_t u = Φ(x, t, u, ∇ u, ∑_{i, j} a_{ij}(x, ∇ u) D²_{ij} u)` (`HasScalarTraceStructureOn Ω_jet F`),
without any Hessian concavity or convexity hypothesis on `Φ`:

1. `scalarTrace_trace_holder`: one-dimensional mean-value inversion along connected space-time
   segments transferring interior `C^{0,β₁}` regularity from `∂_t u` to the scalar trace
   `S(x, t) = ∑_{i, j} a_{ij}(x, ∇ u) D²_{ij} u`, together with uniform ellipticity of
   `σ • a(x, ∇ u)` for a constant sign `σ ∈ {1, -1}` on each spatial ball cylinder.
2. `scalarTrace_positiveTime_holder` and `scalarTrace_positiveTime_regularity`: slicewise scaled
   elliptic Schauder estimates, spatial-scale Hessian interpolation in time, gradient temporal
   interpolation, and higher-order parabolic Schauder bootstrap.
3. `scalarTrace_nonlinear_interior_regularity_core`: combined positive-time interior and
   initial-interior parabolic `C^{2,β}` and all-order `iteratedFDeriv` regularity via Seeley's
   initial extension (`parabolic_initial_of_positiveTime`) and
   `HasScalarTraceStructureOn.add_spacetime`.

## Main declarations

* `TauCeti.PDE.scalarTrace_trace_holder`: 1D mean-value inversion for the scalar trace `S(x, t)`
  and uniform ellipticity of `σ • a(x, ∇ u)`.
* `TauCeti.PDE.scalarTrace_positiveTime_holder`: uniform positive-time interior `C^{2,β}` estimate.
* `TauCeti.PDE.scalarTrace_positiveTime_regularity`: uniform positive-time interior `C^{2,β}` and
  all-order `iteratedFDeriv` bounds.
* `TauCeti.PDE.scalarTrace_nonlinear_interior_regularity_core`: combined positive-time interior and
  initial-interior regularity in unfolded form.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology
open scoped ContDiff Matrix.Norms.Elementwise NNReal

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private abbrev Jet5 (n : ℕ) := Euc n × ℝ × ℝ × Euc n × Mat n

variable {n : ℕ}

private lemma natCast_le_infty_str (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ := by simp

/-! ### Section 1: Scalar-trace 1D mean-value inversion and uniform ellipticity -/
section TraceInversion

private lemma exists_phi_thickening
    {Ω_Φ K_Φ : Set (Euc n × ℝ × ℝ × Euc n × ℝ)} {Φ : Euc n → ℝ → ℝ → Euc n → ℝ → ℝ}
    (hΩ_Φ : IsOpen Ω_Φ) (hK_Φ : IsCompact K_Φ) (hK_sub : K_Φ ⊆ Ω_Φ)
    (hΦ_sm : ContDiffOn ℝ ∞ (fun w : Euc n × ℝ × ℝ × Euc n × ℝ ↦
      Φ w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2) Ω_Φ) :
    ∃ (ρ_Φ L_Φ L_dΦ : ℝ), 0 < ρ_Φ ∧ 0 ≤ L_Φ ∧ 0 ≤ L_dΦ ∧
      ∀ w ∈ K_Φ, ∀ w' : Euc n × ℝ × ℝ × Euc n × ℝ, dist w' w ≤ ρ_Φ →
        w' ∈ Ω_Φ ∧
        |Φ w'.1 w'.2.1 w'.2.2.1 w'.2.2.2.1 w'.2.2.2.2 -
          Φ w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2| ≤ L_Φ * dist w' w ∧
        |deriv (Φ w'.1 w'.2.1 w'.2.2.1 w'.2.2.2.1) w'.2.2.2.2 -
          deriv (Φ w.1 w.2.1 w.2.2.1 w.2.2.2.1) w.2.2.2.2| ≤ L_dΦ * dist w' w := by
  let Φ_flat : Euc n × ℝ × ℝ × Euc n × ℝ → ℝ := fun w ↦ Φ w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2
  let dΦ : Euc n × ℝ × ℝ × Euc n × ℝ → ℝ := fun w ↦ fderiv ℝ Φ_flat w (0, 0, 0, 0, 1)
  have hdΦ_eq : ∀ w ∈ Ω_Φ, deriv (Φ w.1 w.2.1 w.2.2.1 w.2.2.2.1) w.2.2.2.2 = dΦ w := fun w hw ↦ by
    have hfd := ((hΦ_sm w hw).contDiffAt (hΩ_Φ.mem_nhds hw)).differentiableAt (by simp)
    have hline : HasDerivAt (fun s : ℝ ↦ (w.1, w.2.1, w.2.2.1, w.2.2.2.1, s))
        ((0 : Euc n), (0 : ℝ), (0 : ℝ), (0 : Euc n), (1 : ℝ)) w.2.2.2.2 :=
      (hasDerivAt_const w.2.2.2.2 w.1).prodMk ((hasDerivAt_const w.2.2.2.2 w.2.1).prodMk
        ((hasDerivAt_const w.2.2.2.2 w.2.2.1).prodMk
          ((hasDerivAt_const w.2.2.2.2 w.2.2.2.1).prodMk (hasDerivAt_id w.2.2.2.2))))
    exact (hfd.hasFDerivAt.comp_hasDerivAt w.2.2.2.2 hline).deriv
  by_cases hne : K_Φ.Nonempty
  · choose r hr_pos hr_sub using fun w (hw : w ∈ K_Φ) ↦ Metric.isOpen_iff.mp hΩ_Φ w (hK_sub hw)
    obtain ⟨S, hS_cov⟩ := hK_Φ.elim_finite_subcover (fun w : K_Φ ↦ ball w.1 (r w.1 w.2 / 4))
      (fun _ ↦ isOpen_ball) fun w hw ↦
        mem_iUnion.mpr ⟨⟨w, hw⟩, mem_ball_self (by linarith [hr_pos w hw])⟩
    have hS_ne : S.Nonempty := by
      rcases hne with ⟨w₀, hw₀⟩; rcases mem_iUnion₂.mp (hS_cov hw₀) with ⟨w, hwS, -⟩; exact ⟨w, hwS⟩
    let ρ_Φ : ℝ := S.inf' hS_ne fun w ↦ r w.1 w.2 / 4
    have hρ_pos : 0 < ρ_Φ := (Finset.lt_inf'_iff hS_ne).mpr fun w _ ↦ by linarith [hr_pos w.1 w.2]
    let K_th : Set (Euc n × ℝ × ℝ × Euc n × ℝ) := {w' | ∃ w ∈ K_Φ, dist w' w ≤ ρ_Φ}
    have hKth_cpt : IsCompact K_th := by
      have heq : K_th = (fun p : (Euc n × ℝ × ℝ × Euc n × ℝ) × (Euc n × ℝ × ℝ × Euc n × ℝ) ↦
          p.1 + p.2) '' (K_Φ ×ˢ closedBall 0 ρ_Φ) := by
        ext x; constructor
        · rintro ⟨w, hw, hxw⟩; refine ⟨(w, x - w), ⟨hw, ?_⟩, add_sub_cancel w x⟩
          simpa [mem_closedBall, dist_zero_right, ← dist_eq_norm] using hxw
        · rintro ⟨⟨w, v⟩, ⟨hw, hv⟩, rfl⟩
          exact ⟨w, hw, by simpa [mem_closedBall, dist_eq_norm] using hv⟩
      rw [heq]
      exact (hK_Φ.prod (isCompact_closedBall 0 ρ_Φ)).image (continuous_fst.add continuous_snd)
    have hKth_sub : K_th ⊆ Ω_Φ := by
      rintro w' ⟨w, hw, hww'⟩
      rcases mem_iUnion₂.mp (hS_cov hw) with ⟨c, hcS, hwc⟩
      have hρ_le : ρ_Φ ≤ r c.1 c.2 / 4 := Finset.inf'_le (fun p : K_Φ ↦ r p.1 p.2 / 4) hcS
      refine hr_sub c.1 c.2 ?_
      rw [mem_ball] at hwc ⊢; linarith [dist_triangle w' w c.1]
    have hΦ_cd : ∀ w ∈ K_th, ContDiffAt ℝ (1 : ℕ) Φ_flat w := fun w hw ↦
      ((hΦ_sm w (hKth_sub hw)).contDiffAt (hΩ_Φ.mem_nhds (hKth_sub hw))).of_le
        (natCast_le_infty_str 1)
    have hdΦ_cd : ∀ w ∈ K_th, ContDiffAt ℝ (1 : ℕ) dΦ w := fun w hw ↦
      (((hΦ_sm w (hKth_sub hw)).contDiffAt (hΩ_Φ.mem_nhds (hKth_sub hw))).fderiv_right (m := 1)
        (by simp)).clm_apply contDiffAt_const
    obtain ⟨_, L_Φ, _, hLΦ_nn, _, hLΦ_lip⟩ := exists_bound_and_lipschitz_on_compact hKth_cpt hΦ_cd
    obtain ⟨_, L_dΦ, _, hLdΦ_nn, _, hLdΦ_lip⟩ :=
      exists_bound_and_lipschitz_on_compact hKth_cpt hdΦ_cd
    refine ⟨ρ_Φ, L_Φ, L_dΦ, hρ_pos, hLΦ_nn, hLdΦ_nn, fun w hw w' hdist ↦ ?_⟩
    have hw_th : w ∈ K_th := ⟨w, hw, by simpa using hρ_pos.le⟩
    have hw'_th : w' ∈ K_th := ⟨w, hw, hdist⟩
    refine ⟨hKth_sub hw'_th, ?_, ?_⟩
    · simpa only [← dist_eq_norm] using hLΦ_lip w' hw'_th w hw_th
    · rw [hdΦ_eq w' (hKth_sub hw'_th), hdΦ_eq w (hKth_sub hw_th)]
      simpa only [← dist_eq_norm] using hLdΦ_lip w' hw'_th w hw_th
  · rw [not_nonempty_iff_eq_empty] at hne; subst hne
    exact ⟨1, 0, 0, one_pos, le_rfl, le_rfl, fun _ hw ↦ hw.elim⟩

private lemma slice_contDiffAt_space {u : Euc n → ℝ → ℝ} {x : Euc n} {t : ℝ} {k : WithTop ℕ∞}
    (hu : ContDiffAt ℝ k (uncurry u) (x, t)) :
    ContDiffAt ℝ k (fun y ↦ u y t) x := by
  have h1 : ContDiffAt ℝ k (fun y : Euc n ↦ (y, t)) x := contDiffAt_id.prodMk contDiffAt_const
  exact hu.comp x h1

private lemma slice_contDiffAt_time {u : Euc n → ℝ → ℝ} {x : Euc n} {t : ℝ} {k : WithTop ℕ∞}
    (hu : ContDiffAt ℝ k (uncurry u) (x, t)) :
    ContDiffAt ℝ k (u x) t := by
  have h1 : ContDiffAt ℝ k (fun s : ℝ ↦ (x, s)) t := contDiffAt_const.prodMk contDiffAt_id
  exact hu.comp t h1

private lemma dist_jet4_along_segment_le
    {U : Set (Euc n)} {u : Euc n → ℝ → ℝ} {x_c : Euc n} {t₀ T d_x ε M₂ : ℝ}
    (hM₂ : 0 ≤ M₂) (hdx_sub : closedBall x_c (2 * d_x) ⊆ U)
    (hu_sm : ∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z)
    (hu_bd : ∀ x ∈ U, ∀ t ∈ Ioc t₀ T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ +
      |deriv (u x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂)
    {z₁ z₂ : Euc n × ℝ}
    (hz₁ : z₁ ∈ closedBall x_c (d_x / 2) ×ˢ Icc (t₀ + 3 * ε / 4) T)
    (hz₂ : z₂ ∈ closedBall x_c (d_x / 2) ×ˢ Icc (t₀ + 3 * ε / 4) T)
    (hε : 0 < ε) (hd1 : parabolicDist z₁ z₂ ≤ 1) (hddx : parabolicDist z₁ z₂ ≤ d_x)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    let z' := (1 - τ) • z₁ + τ • z₂
    dist (z₁.1, z₁.2, u z₁.1 z₁.2, gradient (fun y ↦ u y z₁.2) z₁.1)
         (z'.1, z'.2, u z'.1 z'.2, gradient (fun y ↦ u y z'.2) z'.1) ≤
      (1 + 5 * M₂) * parabolicDist z₁ z₂ := by
  let d := parabolicDist z₁ z₂
  have hdx_nn : 0 ≤ d_x := (parabolicDist_nonneg z₁ z₂).trans hddx
  let C := closedBall x_c (d_x / 2) ×ˢ Icc (t₀ + 3 * ε / 4) T
  have hC_sub_U : C ⊆ U ×ˢ Ioc t₀ T := fun z hz ↦
    ⟨hdx_sub (mem_closedBall.mpr ((mem_closedBall.mp hz.1).trans (by linarith))),
     by linarith [hz.2.1], hz.2.2⟩
  let z' : Euc n × ℝ := (1 - τ) • z₁ + τ • z₂
  have hz'_C : z' ∈ C := ((convex_closedBall x_c (d_x / 2)).prod (convex_Icc _ _)) hz₁ hz₂
    (sub_nonneg.mpr hτ.2) hτ.1 (sub_add_cancel 1 τ)
  have hsp_sub : z₁.1 - z'.1 = τ • (z₁.1 - z₂.1) := by
    change z₁.1 - ((1 - τ) • z₁.1 + τ • z₂.1) = _
    rw [sub_smul, one_smul, smul_sub]; abel
  have htm_sub : z₁.2 - z'.2 = τ * (z₁.2 - z₂.2) := by
    change z₁.2 - ((1 - τ) * z₁.2 + τ * z₂.2) = _; ring
  have hnx : ‖z₁.1 - z'.1‖ ≤ d := by
    rw [hsp_sub, norm_smul, Real.norm_of_nonneg hτ.1]
    have h1 : ‖z₁.1 - z₂.1‖ ≤ d := by
      dsimp only [d]; rw [parabolicDist_def]; linarith [Real.sqrt_nonneg |z₁.2 - z₂.2|]
    exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans h1
  have hsqt : √|z₁.2 - z'.2| ≤ d := by
    have h1 : |z₁.2 - z'.2| ≤ |z₁.2 - z₂.2| := by
      rw [htm_sub, abs_mul, abs_of_nonneg hτ.1]; exact mul_le_of_le_one_left (abs_nonneg _) hτ.2
    have h2 : √|z₁.2 - z₂.2| ≤ d := by
      dsimp only [d]; rw [parabolicDist_def]; linarith [norm_nonneg (z₁.1 - z₂.1)]
    exact (Real.sqrt_le_sqrt h1).trans h2
  have hat : |z₁.2 - z'.2| ≤ d := by
    have h1 : |z₁.2 - z'.2| ≤ d ^ 2 := calc
      |z₁.2 - z'.2| = (√|z₁.2 - z'.2|) ^ 2 := (Real.sq_sqrt (abs_nonneg _)).symm
      _ ≤ d ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg |z₁.2 - z'.2|]) hsqt
    have hd_nn : 0 ≤ d := parabolicDist_nonneg z₁ z₂
    nlinarith
  have hseg_U : ∀ s ∈ Icc (0 : ℝ) 1, (z₁.1 + s • (z'.1 - z₁.1), z₁.2) ∈ U ×ˢ Ioc t₀ T :=
    fun s hs ↦ by
      have hm : z₁.1 + s • (z'.1 - z₁.1) ∈ closedBall x_c (d_x / 2) := by
        have heq : z₁.1 + s • (z'.1 - z₁.1) = (1 - s) • z₁.1 + s • z'.1 := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [heq]; exact convex_closedBall x_c (d_x / 2) hz₁.1 hz'_C.1 (by linarith [hs.2])
          hs.1 (by ring)
      exact hC_sub_U ⟨hm, hz₁.2⟩
  have hball_U : ∀ w ∈ closedBall z'.1 (√|z₁.2 - z'.2|) ×ˢ uIcc z₁.2 z'.2,
      w ∈ U ×ˢ Ioc t₀ T := fun w hw ↦ by
    refine ⟨hdx_sub (mem_closedBall.mpr ?_), ?_⟩
    · have h1 := mem_closedBall.mp hw.1; have h2 := mem_closedBall.mp hz'_C.1
      have h3 : √|z₁.2 - z'.2| ≤ d_x := hsqt.trans hddx
      linarith [dist_triangle w.1 z'.1 x_c]
    · have ht_lo : t₀ + 3 * ε / 4 ≤ min z₁.2 z'.2 := le_min hz₁.2.1 hz'_C.2.1
      have ht_hi : max z₁.2 z'.2 ≤ T := max_le hz₁.2.2 hz'_C.2.2
      exact ⟨by linarith [hw.2.1], hw.2.2.trans ht_hi⟩
  have hu_inc : |u z₁.1 z₁.2 - u z'.1 z'.2| ≤ 2 * M₂ * d := by
    have hsp := abs_val_sub_space_le (f := fun y ↦ u y z₁.2) (x₁ := z₁.1) (x₂ := z'.1) (M₂ := M₂)
      (fun s hs ↦ (slice_contDiffAt_space (hu_sm _ (hseg_U s hs))).differentiableAt (by simp))
      (fun s hs ↦ by
        let x_s := z₁.1 + s • (z'.1 - z₁.1)
        have hb := hu_bd x_s (hseg_U s hs).1 z₁.2 (hseg_U s hs).2
        have h4 : 0 ≤ ∑ i, ∑ j, |hessianMatrix (fun y ↦ u y z₁.2) x_s i j| :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith [abs_nonneg (u x_s z₁.2), abs_nonneg (deriv (u x_s) z₁.2)])
    have htm := abs_val_sub_time_le (f := u z'.1) (t₁ := z₁.2) (t₂ := z'.2) (M₂ := M₂)
      (fun t ht ↦ (slice_contDiffAt_time (hu_sm (z'.1, t)
        (hball_U (z'.1, t) ⟨mem_closedBall_self (Real.sqrt_nonneg _), ht⟩))).differentiableAt
          (by simp))
      (fun t ht ↦ by
        have hm := hball_U (z'.1, t) ⟨mem_closedBall_self (Real.sqrt_nonneg _), ht⟩
        have hb := hu_bd z'.1 hm.1 t hm.2
        have h4 : 0 ≤ ∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) z'.1 i j| :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith [abs_nonneg (u z'.1 t), norm_nonneg (gradient (fun y ↦ u y t) z'.1)])
    rw [abs_sub_comm, norm_sub_rev] at hsp
    have htri := abs_sub_le (u z₁.1 z₁.2) (u z'.1 z₁.2) (u z'.1 z'.2)
    have h1 : M₂ * ‖z₁.1 - z'.1‖ ≤ M₂ * d := mul_le_mul_of_nonneg_left hnx hM₂
    have h2 : M₂ * |z₁.2 - z'.2| ≤ M₂ * d := mul_le_mul_of_nonneg_left hat hM₂
    linarith
  have hg_inc : ‖gradient (fun y ↦ u y z₁.2) z₁.1 - gradient (fun y ↦ u y z'.2) z'.1‖ ≤
      5 * M₂ * d := by
    have hsp := norm_gradient_sub_space_le (f := fun y ↦ u y z₁.2) (x₁ := z₁.1) (x₂ := z'.1) hM₂
      (fun s hs ↦ (slice_contDiffAt_space (hu_sm _ (hseg_U s hs))).of_le (natCast_le_infty_str 2))
      (fun s hs ↦ by
        let x_s := z₁.1 + s • (z'.1 - z₁.1)
        have hb := hu_bd x_s (hseg_U s hs).1 z₁.2 (hseg_U s hs).2
        linarith [abs_nonneg (u x_s z₁.2), norm_nonneg (gradient (fun y ↦ u y z₁.2) x_s),
          abs_nonneg (deriv (u x_s) z₁.2)])
    have htm := norm_gradient_sub_le_sqrt_time (u := u) (x := z'.1) (t₁ := z₁.2) (t₂ := z'.2) hM₂
      (fun w hw ↦ (hu_sm w (hball_U w hw)).of_le (natCast_le_infty_str 2))
      (fun w hw ↦ by
        have hb := hu_bd w.1 (hball_U w hw).1 w.2 (hball_U w hw).2
        have h4 : 0 ≤ ∑ i, ∑ j, |hessianMatrix (fun y ↦ u y w.2) w.1 i j| :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        exact ⟨by linarith [abs_nonneg (u w.1 w.2),
            norm_nonneg (gradient (fun y ↦ u y w.2) w.1)],
          by linarith [abs_nonneg (u w.1 w.2), norm_nonneg (gradient (fun y ↦ u y w.2) w.1),
            abs_nonneg (deriv (u w.1) w.2)]⟩)
    rw [norm_sub_rev, norm_sub_rev z'.1 z₁.1] at hsp
    have h1 := norm_sub_le_norm_sub_add_norm_sub (gradient (fun y ↦ u y z₁.2) z₁.1)
      (gradient (fun y ↦ u y z₁.2) z'.1) (gradient (fun y ↦ u y z'.2) z'.1)
    have h2 : M₂ * ‖z₁.1 - z'.1‖ ≤ M₂ * d := mul_le_mul_of_nonneg_left hnx hM₂
    have h3 : 4 * M₂ * √|z₁.2 - z'.2| ≤ 4 * M₂ * d :=
      mul_le_mul_of_nonneg_left hsqt (by linarith)
    linarith
  have hd_nn : 0 ≤ d := parabolicDist_nonneg z₁ z₂
  have hMd_nn : 0 ≤ M₂ * d := mul_nonneg hM₂ hd_nn
  change max (dist z₁.1 z'.1) (max (dist z₁.2 z'.2)
    (max (dist (u z₁.1 z₁.2) (u z'.1 z'.2))
      (dist (gradient (fun y ↦ u y z₁.2) z₁.1) (gradient (fun y ↦ u y z'.2) z'.1)))) ≤
    (1 + 5 * M₂) * d
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
  · rw [dist_eq_norm]; linarith
  · rw [Real.dist_eq]; linarith
  · rw [Real.dist_eq]; linarith
  · rw [dist_eq_norm]; linarith

/-- **Scalar-trace inversion and uniform ellipticity**: under `HasScalarTraceStructureOn Ω_jet F`
and the hypotheses of `scalarTrace_timeDeriv_holder`, there exist smooth symmetric `a(x, p)`,
spatial margin `d_x > 0`, exponent `β₁ ∈ (0, 1/2]`, ellipticity constants `0 < lam_a ≤ Lam_a`,
and uniform constants `H_t, H_S, M_a, L_a ≥ 0` such that for every smooth solution `u` on
`U × (t₀, T]` (`t₀ + ε ≤ T`) and every `x_c ∈ K`, there is a constant sign `σ ∈ {1, -1}` on
`C = closedBall x_c (d_x / 2) ×ˢ Icc (t₀ + 3 * ε / 4) T` such that:
1. `σ • a(x, ∇ u(x, t))` is `(lam_a, Lam_a)`-uniformly parabolic on `C`,
2. `|∂_t u(z₁) - ∂_t u(z₂)| ≤ H_t * parabolicDist z₁ z₂ ^ β₁` on the `(d_x / 2)`-thickening,
3. `|S(z₁) - S(z₂)| ≤ H_S * parabolicDist z₁ z₂ ^ β₁` on `C` for
   `S(z) = ∑ i, ∑ j, a z.1 (∇ u(z)) i j * D²_{ij} u(z)`,
4. `|a z.1 (∇ u(z)) i j| ≤ M_a` and `|a z₁.1 (∇ u(z₁)) i j - a z₂.1 (∇ u(z₂)) i j| ≤ L_a *
   ‖z₁.1 - z₂.1‖` on every fixed-time slice of `C`. -/
theorem scalarTrace_trace_holder
    {U K : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet K_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {lam₀ Lam₀ M₂ ε : ℝ}
    (hn : 0 < n) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hΩ : IsOpen Ω_jet) (hK_jet : IsCompact K_jet) (hK_sub : K_jet ⊆ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞
      (fun q : _ × _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω_jet)
    (hF_st : HasScalarTraceStructureOn Ω_jet F)
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₂ : 0 ≤ M₂) (hε : 0 < ε) :
    ∃ (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
      (d_x β₁ lam_a Lam_a H_t H_S M_a L_a : ℝ),
      ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2) ∧
      (∀ x p, (a x p).IsSymm) ∧
      0 < d_x ∧ (∀ x ∈ K, closedBall x (2 * d_x) ⊆ U) ∧
      0 < β₁ ∧ β₁ ≤ 1 / 2 ∧ 0 < lam_a ∧ lam_a ≤ Lam_a ∧
      0 ≤ H_t ∧ 0 ≤ H_S ∧ 0 ≤ M_a ∧ 0 ≤ L_a ∧
      ∀ t₀ T u, t₀ + ε ≤ T →
        (∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ U, ∀ t ∈ Ioc t₀ T,
          (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) →
        (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, deriv (u x) t =
          F x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) →
        (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, IsUniformlyParabolicMatrix lam₀ Lam₀
          (matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
            (hessianMatrix (fun y ↦ u y t) x))) →
        (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ +
          |deriv (u x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) →
        (∀ z₁ ∈ {x : EuclideanSpace ℝ (Fin n) | ∃ y ∈ K, dist x y ≤ d_x / 2} ×ˢ
            Icc (t₀ + 3 * ε / 4) T,
         ∀ z₂ ∈ {x : EuclideanSpace ℝ (Fin n) | ∃ y ∈ K, dist x y ≤ d_x / 2} ×ˢ
            Icc (t₀ + 3 * ε / 4) T,
          |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤ H_t * parabolicDist z₁ z₂ ^ β₁) ∧
        ∀ x_c ∈ K, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          let C := closedBall x_c (d_x / 2) ×ˢ Icc (t₀ + 3 * ε / 4) T
          (∀ z ∈ C, IsUniformlyParabolicMatrix lam_a Lam_a
            (σ • a z.1 (gradient (fun y ↦ u y z.2) z.1))) ∧
          (∀ z₁ ∈ C, ∀ z₂ ∈ C,
            |(∑ i, ∑ j, a z₁.1 (gradient (fun y ↦ u y z₁.2) z₁.1) i j *
                hessianMatrix (fun y ↦ u y z₁.2) z₁.1 i j) -
             (∑ i, ∑ j, a z₂.1 (gradient (fun y ↦ u y z₂.2) z₂.1) i j *
                hessianMatrix (fun y ↦ u y z₂.2) z₂.1 i j)| ≤
              H_S * parabolicDist z₁ z₂ ^ β₁) ∧
          (∀ z ∈ C, ∀ i j, |a z.1 (gradient (fun y ↦ u y z.2) z.1) i j| ≤ M_a) ∧
          (∀ t ∈ Icc (t₀ + 3 * ε / 4) T, ∀ x₁ ∈ closedBall x_c (d_x / 2),
            ∀ x₂ ∈ closedBall x_c (d_x / 2), ∀ i j,
            |a x₁ (gradient (fun y ↦ u y t) x₁) i j -
              a x₂ (gradient (fun y ↦ u y t) x₂) i j| ≤ L_a * ‖x₁ - x₂‖) := by
  obtain ⟨a, Φ, Ω_Φ, ha_sm, ha_symm, hΩ_Φ, hΦ_sm, hΦ_mem, hΦ_eq⟩ :=
    hasScalarTraceStructureOn_iff.mp hF_st
  obtain ⟨d_x, β₁, H_t, hdx_pos, hdx_sub, hβ₁_pos, hβ₁_half, hHt_nn, hdt_hold⟩ :=
    scalarTrace_timeDeriv_holder hn hU hK hKU hΩ hK_jet hK_sub hF_sm hlam hLam hM₂ hε
  let K_p := parabolicJetSubset K_jet F lam₀ Lam₀
  have hKp_cpt : IsCompact K_p := isCompact_parabolicJetSubset hΩ hK_jet hK_sub hF_sm
  have hKp_sub : K_p ⊆ Ω_jet := (parabolicJetSubset_subset K_jet F lam₀ Lam₀).trans hK_sub
  let traceMap : Jet5 n → Euc n × ℝ × ℝ × Euc n × ℝ := fun q ↦
    (q.1, q.2.1, q.2.2.1, q.2.2.2.1, ∑ i, ∑ j, a q.1 q.2.2.2.1 i j * q.2.2.2.2 i j)
  have htr_cont : Continuous traceMap := by
    let a_flat : Euc n × Euc n → Mat n := fun p ↦ a p.1 p.2
    have ha_cont : Continuous a_flat := ha_sm.continuous
    have hsum_c : Continuous (fun q : Jet5 n ↦
        ∑ i : Fin n, ∑ j : Fin n, a_flat (q.1, q.2.2.2.1) i j * q.2.2.2.2 i j) := by
      fun_prop
    exact continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk
      (continuous_snd.snd.snd.fst.prodMk hsum_c)))
  let K_Φ := traceMap '' K_p
  have hKΦ_cpt : IsCompact K_Φ := hKp_cpt.image htr_cont
  have hKΦ_sub : K_Φ ⊆ Ω_Φ := by rintro _ ⟨q, hq, rfl⟩; exact hΦ_mem q (hKp_sub hq)
  obtain ⟨ρ_Φ, L_Φ, L_dΦ, hρΦ_pos, hLΦ_nn, hLdΦ_nn, hΦ_thick⟩ :=
    exists_phi_thickening hΩ_Φ hKΦ_cpt hKΦ_sub hΦ_sm
  let K_xp : Set (Euc n × Euc n) := (fun q : Jet5 n ↦ (q.1, q.2.2.2.1)) '' K_p
  have hKxp_cpt : IsCompact K_xp :=
    hKp_cpt.image (continuous_fst.prodMk continuous_snd.snd.snd.fst)
  have ha_entry_bd : ∀ i j : Fin n, ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      (∀ p ∈ K_xp, |a p.1 p.2 i j| ≤ M) ∧
      ∀ p₁ ∈ K_xp, ∀ p₂ ∈ K_xp, |a p₁.1 p₁.2 i j - a p₂.1 p₂.2 i j| ≤ L * ‖p₁ - p₂‖ := by
    intro i j
    let ev : Mat n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact exists_bound_and_lipschitz_on_compact hKxp_cpt fun p _ ↦
      (ev.contDiff.comp ha_sm).contDiffAt.of_le (natCast_le_infty_str 1)
  choose M_ij L_ij hMij_nn hLij_nn hMij_bd hLij_lip using ha_entry_bd
  let M_a : ℝ := ∑ i : Fin n, ∑ j : Fin n, M_ij i j
  have hMa_nn : 0 ≤ M_a := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hMij_nn i j
  let L_a0 : ℝ := ∑ i : Fin n, ∑ j : Fin n, L_ij i j
  have hLa0_nn : 0 ≤ L_a0 := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hLij_nn i j
  let L_a : ℝ := L_a0 * (1 + M₂)
  have hLa_nn : 0 ≤ L_a := mul_nonneg hLa0_nn (by linarith)
  have hMa_entry : ∀ p ∈ K_xp, ∀ i j, |a p.1 p.2 i j| ≤ M_a := fun p hp i j ↦
    (hMij_bd i j p hp).trans
      ((Finset.single_le_sum (fun b _ ↦ hMij_nn i b) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun r ↦ ∑ b, M_ij r b)
          (fun r _ ↦ Finset.sum_nonneg fun b _ ↦ hMij_nn r b) (Finset.mem_univ i)))
  have hLa0_entry : ∀ p₁ ∈ K_xp, ∀ p₂ ∈ K_xp, ∀ i j,
      |a p₁.1 p₁.2 i j - a p₂.1 p₂.2 i j| ≤ L_a0 * ‖p₁ - p₂‖ := fun p₁ hp₁ p₂ hp₂ i j ↦
    (hLij_lip i j p₁ hp₁ p₂ hp₂).trans (mul_le_mul_of_nonneg_right
      ((Finset.single_le_sum (fun b _ ↦ hLij_nn i b) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun r ↦ ∑ b, L_ij r b)
          (fun r _ ↦ Finset.sum_nonneg fun b _ ↦ hLij_nn r b) (Finset.mem_univ i)))
      (norm_nonneg _))
  let dΦ_fn : Euc n × ℝ × ℝ × Euc n × ℝ → ℝ :=
    fun w ↦ deriv (Φ w.1 w.2.1 w.2.2.1 w.2.2.2.1) w.2.2.2.2
  have hdΦ_cont : ContinuousOn dΦ_fn K_Φ := by
    let Φ_flat : Euc n × ℝ × ℝ × Euc n × ℝ → ℝ := fun w ↦ Φ w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2
    have hcont : ContinuousOn (fun w ↦ fderiv ℝ Φ_flat w (0, 0, 0, 0, 1)) Ω_Φ := fun w hw ↦
      (((hΦ_sm w hw).contDiffAt (hΩ_Φ.mem_nhds hw)).fderiv_right (m := 0) (by simp)).clm_apply
        contDiffAt_const |>.continuousAt.continuousWithinAt
    refine (hcont.mono hKΦ_sub).congr fun w hw ↦ ?_
    have hfd := ((hΦ_sm w (hKΦ_sub hw)).contDiffAt (hΩ_Φ.mem_nhds (hKΦ_sub hw))).differentiableAt
      (by simp)
    have hline : HasDerivAt (fun s : ℝ ↦ (w.1, w.2.1, w.2.2.1, w.2.2.2.1, s))
        ((0 : Euc n), (0 : ℝ), (0 : ℝ), (0 : Euc n), (1 : ℝ)) w.2.2.2.2 :=
      (hasDerivAt_const w.2.2.2.2 w.1).prodMk ((hasDerivAt_const w.2.2.2.2 w.2.1).prodMk
        ((hasDerivAt_const w.2.2.2.2 w.2.2.1).prodMk
          ((hasDerivAt_const w.2.2.2.2 w.2.2.2.1).prodMk (hasDerivAt_id w.2.2.2.2))))
    exact (hfd.hasFDerivAt.comp_hasDerivAt w.2.2.2.2 hline).deriv
  obtain ⟨M_Φ0, hMΦ0⟩ := hKΦ_cpt.exists_bound_of_continuousOn hdΦ_cont
  let c_Φ : ℝ := lam₀ / (M_a + 1)
  have hcΦ_pos : 0 < c_Φ := div_pos hlam (by linarith)
  let M_Φ : ℝ := max c_Φ M_Φ0
  have hcΦ_le_M : c_Φ ≤ M_Φ := le_max_left _ _
  have hMΦ_pos : 0 < M_Φ := hcΦ_pos.trans_le hcΦ_le_M
  have hdΦ_bounds : ∀ q ∈ K_p, c_Φ ≤ |dΦ_fn (traceMap q)| ∧ |dΦ_fn (traceMap q)| ≤ M_Φ := by
    intro q hq
    have hhi : |dΦ_fn (traceMap q)| ≤ M_Φ :=
      ((Real.norm_eq_abs _).symm.trans_le (hMΦ0 _ ⟨q, hq, rfl⟩)).trans (le_max_right _ _)
    have hmp := matrixPartialDeriv_of_scalarTrace hΩ hΩ_Φ hΦ_sm hΦ_mem hΦ_eq (hKp_sub hq)
    have hpar := (mem_parabolicJetSubset.mp hq).2.2
    rw [hmp] at hpar
    have hquad0 := ((isUniformlyParabolicMatrix_iff.mp hpar).2.2.2
      (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ))).1
    have hnorm0 : ‖(EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) : Euc n)‖ = 1 := by simp
    rw [hnorm0, one_pow, mul_one] at hquad0
    have hsum0 : ∑ i : Fin n, ∑ j : Fin n,
        (dΦ_fn (traceMap q) • a q.1 q.2.2.2.1) i j *
          (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) : Euc n) i *
          (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) : Euc n) j =
        dΦ_fn (traceMap q) * a q.1 q.2.2.2.1 ⟨0, hn⟩ ⟨0, hn⟩ := by
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · rw [Finset.sum_eq_single ⟨0, hn⟩]
        · simp [Matrix.smul_apply, smul_eq_mul, EuclideanSpace.single]
        · intro j _ hj; simp [EuclideanSpace.single, hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [EuclideanSpace.single, hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum0] at hquad0
    have ha00 : |a q.1 q.2.2.2.1 ⟨0, hn⟩ ⟨0, hn⟩| ≤ M_a :=
      hMa_entry (q.1, q.2.2.2.1) ⟨q, hq, rfl⟩ ⟨0, hn⟩ ⟨0, hn⟩
    have hlo : c_Φ ≤ |dΦ_fn (traceMap q)| := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < M_a + 1)]
      calc lam₀ ≤ dΦ_fn (traceMap q) * a q.1 q.2.2.2.1 ⟨0, hn⟩ ⟨0, hn⟩ := hquad0
        _ ≤ |dΦ_fn (traceMap q) * a q.1 q.2.2.2.1 ⟨0, hn⟩ ⟨0, hn⟩| := le_abs_self _
        _ = |dΦ_fn (traceMap q)| * |a q.1 q.2.2.2.1 ⟨0, hn⟩ ⟨0, hn⟩| := abs_mul _ _
        _ ≤ |dΦ_fn (traceMap q)| * (M_a + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    exact ⟨hlo, hhi⟩
  let lam_a : ℝ := lam₀ / M_Φ
  let Lam_a : ℝ := Lam₀ / c_Φ
  have hlam_a_pos : 0 < lam_a := div_pos hlam hMΦ_pos
  have hLam_pos : 0 < Lam₀ := hlam.trans_le hLam
  have hlam_a_le : lam_a ≤ Lam_a := div_le_div₀ hLam_pos.le hLam hcΦ_pos hcΦ_le_M
  let C_w : ℝ := 1 + 5 * M₂
  have hCw_pos : 0 < C_w := by linarith
  let δ_inv : ℝ := min 1 (min d_x (min (ρ_Φ / C_w) (c_Φ / (2 * (L_dΦ + 1) * C_w))))
  have hδ_pos : 0 < δ_inv := lt_min one_pos (lt_min hdx_pos
    (lt_min (div_pos hρΦ_pos hCw_pos) (div_pos hcΦ_pos (by positivity))))
  have hδ_le1 : δ_inv ≤ 1 := min_le_left _ _
  let H_S : ℝ := max ((2 / c_Φ) * (H_t + L_Φ * C_w)) (2 * M_a * M₂ / δ_inv ^ β₁)
  have hHS_nn : 0 ≤ H_S := le_trans (by positivity) (le_max_left _ _)
  refine ⟨a, d_x, β₁, lam_a, Lam_a, H_t, H_S, M_a, L_a, ha_sm, ha_symm, hdx_pos, hdx_sub,
    hβ₁_pos, hβ₁_half, hlam_a_pos, hlam_a_le, hHt_nn, hHS_nn, hMa_nn, hLa_nn, ?_⟩
  intro t₀ T u hT hu_sm hu_jet hu_pde hu_par hu_bd
  have hdt := hdt_hold t₀ T u hT hu_sm hu_jet hu_pde hu_par hu_bd
  refine ⟨hdt, fun x_c hx_c ↦ ?_⟩
  let C : Set (Euc n × ℝ) := closedBall x_c (d_x / 2) ×ˢ Icc (t₀ + 3 * ε / 4) T
  have hC_sub_half : C ⊆ {x : Euc n | ∃ y ∈ K, dist x y ≤ d_x / 2} ×ˢ Icc (t₀ + 3 * ε / 4) T :=
    fun z hz ↦ ⟨⟨x_c, hx_c, mem_closedBall.mp hz.1⟩, hz.2⟩
  have hC_sub_U : C ⊆ U ×ˢ Ioc t₀ T := fun z hz ↦
    ⟨hdx_sub x_c hx_c (mem_closedBall.mpr ((mem_closedBall.mp hz.1).trans (by linarith))),
     by linarith [hz.2.1], hz.2.2⟩
  have hC_conv : Convex ℝ C := (convex_closedBall x_c (d_x / 2)).prod (convex_Icc _ _)
  have hC_ne : C.Nonempty := ⟨(x_c, T), mem_closedBall_self (by positivity), by linarith, le_rfl⟩
  let jetU : Euc n × ℝ → Jet5 n := fun z ↦
    (z.1, z.2, u z.1 z.2, gradient (fun y ↦ u y z.2) z.1, hessianMatrix (fun y ↦ u y z.2) z.1)
  have hjetU_Kp : ∀ z ∈ U ×ˢ Ioc t₀ T, jetU z ∈ K_p := fun z hz ↦
    mem_parabolicJetSubset.mpr ⟨hu_jet z.1 hz.1 z.2 hz.2,
      hessianMatrix_isSymm ((slice_contDiffAt_space (hu_sm z hz)).of_le (natCast_le_infty_str 2)),
      hu_par z.1 hz.1 z.2 hz.2⟩
  have hjetU_cont : ContinuousOn jetU C := fun z hz ↦
    (contDiffAt_jetTuple (hu_sm z (hC_sub_U hz))).continuousAt.continuousWithinAt
  have hφU_cont : ContinuousOn (fun z ↦ dΦ_fn (traceMap (jetU z))) C :=
    hdΦ_cont.comp (htr_cont.continuousOn.comp hjetU_cont (fun z hz ↦ hjetU_Kp z (hC_sub_U hz)))
      (fun z hz ↦ ⟨jetU z, hjetU_Kp z (hC_sub_U hz), rfl⟩)
  have hsign : (∀ z ∈ C, c_Φ ≤ dΦ_fn (traceMap (jetU z))) ∨
      (∀ z ∈ C, dΦ_fn (traceMap (jetU z)) ≤ -c_Φ) := by
    have hne0 : ∀ z ∈ C, dΦ_fn (traceMap (jetU z)) ≠ 0 := fun z hz h0 ↦ by
      have hlo := (hdΦ_bounds (jetU z) (hjetU_Kp z (hC_sub_U hz))).1
      rw [h0, abs_zero] at hlo; linarith
    rcases hC_ne with ⟨z₀, hz₀⟩
    rcases lt_or_gt_of_ne (hne0 z₀ hz₀) with hneg | hpos
    · right; intro z hz
      have hle := (hdΦ_bounds (jetU z) (hjetU_Kp z (hC_sub_U hz))).1
      rcases le_or_gt (dΦ_fn (traceMap (jetU z))) 0 with hle0 | hgt0
      · rw [abs_of_nonpos hle0] at hle; linarith
      · exfalso
        have hconn := hC_conv.isPreconnected.image (fun w ↦ dΦ_fn (traceMap (jetU w))) hφU_cont
        have himg := hconn.Icc_subset (mem_image_of_mem _ hz₀) (mem_image_of_mem _ hz)
          ⟨hneg.le, hgt0.le⟩
        rcases himg with ⟨w, hw, hw0⟩; exact hne0 w hw hw0
    · left; intro z hz
      have hle := (hdΦ_bounds (jetU z) (hjetU_Kp z (hC_sub_U hz))).1
      rcases le_or_gt 0 (dΦ_fn (traceMap (jetU z))) with hge0 | hlt0
      · rwa [abs_of_nonneg hge0] at hle
      · exfalso
        have hconn := hC_conv.isPreconnected.image (fun w ↦ dΦ_fn (traceMap (jetU w))) hφU_cont
        have himg := hconn.Icc_subset (mem_image_of_mem _ hz) (mem_image_of_mem _ hz₀)
          ⟨hlt0.le, hpos.le⟩
        rcases himg with ⟨w, hw, hw0⟩; exact hne0 w hw hw0
  have hσ_ex : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ z ∈ C, c_Φ ≤ σ * dΦ_fn (traceMap (jetU z)) ∧ σ * dΦ_fn (traceMap (jetU z)) ≤ M_Φ := by
    rcases hsign with hpos | hneg
    · refine ⟨1, Or.inl rfl, fun z hz ↦ ?_⟩
      have hhi := (hdΦ_bounds (jetU z) (hjetU_Kp z (hC_sub_U hz))).2
      rw [one_mul]; exact ⟨hpos z hz, (le_abs_self _).trans hhi⟩
    · refine ⟨-1, Or.inr rfl, fun z hz ↦ ?_⟩
      have hhi := (hdΦ_bounds (jetU z) (hjetU_Kp z (hC_sub_U hz))).2
      have hle0 : dΦ_fn (traceMap (jetU z)) ≤ 0 := by linarith [hneg z hz]
      rw [abs_of_nonpos hle0] at hhi
      exact ⟨by linarith [hneg z hz], by linarith⟩
  obtain ⟨σ, hσ_pm, hσ_bd⟩ := hσ_ex
  have hσ_sq : σ * σ = 1 := by rcases hσ_pm with rfl | rfl <;> ring
  refine ⟨σ, hσ_pm, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hpar := hu_par z.1 (hC_sub_U hz).1 z.2 (hC_sub_U hz).2
    have hmp := matrixPartialDeriv_of_scalarTrace hΩ hΩ_Φ hΦ_sm hΦ_mem hΦ_eq
      (hKp_sub (hjetU_Kp z (hC_sub_U hz)))
    rw [hmp] at hpar
    have hsm : (σ * dΦ_fn (traceMap (jetU z))) • (σ • a z.1 (gradient (fun y ↦ u y z.2) z.1)) =
        dΦ_fn (traceMap (jetU z)) • a z.1 (gradient (fun y ↦ u y z.2) z.1) := by
      rw [smul_smul, show σ * dΦ_fn (traceMap (jetU z)) * σ = (σ * σ) * dΦ_fn (traceMap (jetU z))
        by ring, hσ_sq, one_mul]
    rw [← hsm] at hpar
    exact isUniformlyParabolicMatrix_of_smul hlam hLam hcΦ_pos hcΦ_le_M
      (hσ_bd z hz).1 (hσ_bd z hz).2 hpar
  · intro z₁ hz₁ z₂ hz₂
    let S_fn : Euc n × ℝ → ℝ := fun z ↦
      ∑ i : Fin n, ∑ j : Fin n, a z.1 (gradient (fun y ↦ u y z.2) z.1) i j *
        hessianMatrix (fun y ↦ u y z.2) z.1 i j
    change |S_fn z₁ - S_fn z₂| ≤ H_S * parabolicDist z₁ z₂ ^ β₁
    have hS_bd : ∀ z ∈ C, |S_fn z| ≤ M_a * M₂ := fun z hz ↦ by
      have hbd := hu_bd z.1 (hC_sub_U hz).1 z.2 (hC_sub_U hz).2
      have hH_le : ∑ i : Fin n, ∑ j : Fin n, |hessianMatrix (fun y ↦ u y z.2) z.1 i j| ≤ M₂ := by
        linarith [abs_nonneg (u z.1 z.2), norm_nonneg (gradient (fun y ↦ u y z.2) z.1),
          abs_nonneg (deriv (u z.1) z.2)]
      calc |S_fn z|
          ≤ ∑ i : Fin n, ∑ j : Fin n,
              |a z.1 (gradient (fun y ↦ u y z.2) z.1) i j *
                hessianMatrix (fun y ↦ u y z.2) z.1 i j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, M_a * |hessianMatrix (fun y ↦ u y z.2) z.1 i j| :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right
                (hMa_entry (z.1, gradient (fun y ↦ u y z.2) z.1)
                  ⟨jetU z, hjetU_Kp z (hC_sub_U hz), rfl⟩ i j) (abs_nonneg _)
        _ = M_a * ∑ i : Fin n, ∑ j : Fin n, |hessianMatrix (fun y ↦ u y z.2) z.1 i j| := by
            simp_rw [← Finset.mul_sum]
        _ ≤ M_a * M₂ := mul_le_mul_of_nonneg_left hH_le hMa_nn
    by_cases hsmall : parabolicDist z₁ z₂ ≤ δ_inv
    · let d : ℝ := parabolicDist z₁ z₂
      have hd_nn : 0 ≤ d := parabolicDist_nonneg z₁ z₂
      have hd_le1 : d ≤ 1 := hsmall.trans hδ_le1
      have hd_le_dx : d ≤ d_x := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hd_rpow : d ≤ d ^ β₁ := by
        rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
        · rw [← hd0, Real.zero_rpow hβ₁_pos.ne']
        · calc d = d ^ (1 : ℝ) := (Real.rpow_one d).symm
            _ ≤ d ^ β₁ := Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le1 (by linarith)
      let γ : ℝ → Euc n × ℝ := fun τ ↦ (1 - τ) • z₁ + τ • z₂
      have hγ_mem : ∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ C := fun τ hτ ↦
        hC_conv hz₁ hz₂ (sub_nonneg.mpr hτ.2) hτ.1 (sub_add_cancel 1 τ)
      have hdist_w : ∀ τ ∈ Icc (0 : ℝ) 1,
          dist (z₁.1, z₁.2, u z₁.1 z₁.2, gradient (fun y ↦ u y z₁.2) z₁.1)
               ((γ τ).1, (γ τ).2, u (γ τ).1 (γ τ).2, gradient (fun y ↦ u y (γ τ).2) (γ τ).1) ≤
            C_w * d := fun τ hτ ↦
        dist_jet4_along_segment_le hM₂ (hdx_sub x_c hx_c) hu_sm hu_bd hz₁ hz₂ hε hd_le1 hd_le_dx hτ
      let w₁ : Euc n × ℝ × ℝ × Euc n :=
        (z₁.1, z₁.2, u z₁.1 z₁.2, gradient (fun y ↦ u y z₁.2) z₁.1)
      let w₂ : Euc n × ℝ × ℝ × Euc n :=
        (z₂.1, z₂.2, u z₂.1 z₂.2, gradient (fun y ↦ u y z₂.2) z₂.1)
      have hdist_w12 : dist w₁ w₂ ≤ C_w * d := by
        simpa [γ, w₁, w₂] using hdist_w 1 ⟨zero_le_one, le_rfl⟩
      have hCw_d_le_ρ : C_w * d ≤ ρ_Φ := by
        have h1 : d ≤ ρ_Φ / C_w :=
          hsmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        have h2 := (le_div_iff₀ hCw_pos).mp h1
        linarith
      have hLd_Cw_d : L_dΦ * (C_w * d) ≤ c_Φ / 2 := by
        have h1 : d ≤ c_Φ / (2 * (L_dΦ + 1) * C_w) :=
          hsmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (L_dΦ + 1) * C_w)).mp h1
        have h3 : L_dΦ * (C_w * d) ≤ (L_dΦ + 1) * (C_w * d) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hCw_pos.le hd_nn)
        linarith
      have hS_cont : ContinuousOn (fun τ : ℝ ↦ S_fn (γ τ)) (Icc 0 1) := by
        have hγ_cont : Continuous γ := by fun_prop
        have hS_C : ContinuousOn S_fn C :=
          (continuous_snd.snd.snd.snd.comp htr_cont).comp_continuousOn hjetU_cont
        exact hS_C.comp hγ_cont.continuousOn hγ_mem
      have hseg_prop : ∀ s ∈ uIcc (S_fn z₁) (S_fn z₂),
          (w₁.1, w₁.2.1, w₁.2.2.1, w₁.2.2.2, s) ∈ Ω_Φ ∧
          c_Φ / 2 ≤ σ * deriv (Φ w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2) s := by
        intro s hs
        have hIVT : s ∈ (fun τ ↦ S_fn (γ τ)) '' Icc (0 : ℝ) 1 := by
          have hconn := (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image _ hS_cont
          have h0 : S_fn z₁ ∈ (fun τ ↦ S_fn (γ τ)) '' Icc 0 1 :=
            ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ]⟩
          have h1 : S_fn z₂ ∈ (fun τ ↦ S_fn (γ τ)) '' Icc 0 1 :=
            ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [γ]⟩
          rcases le_total (S_fn z₁) (S_fn z₂) with hle | hle
          · rw [uIcc_of_le hle] at hs; exact hconn.Icc_subset h0 h1 hs
          · rw [uIcc_of_ge hle] at hs; exact hconn.Icc_subset h1 h0 hs
        rcases hIVT with ⟨τ, hτ, rfl⟩
        have hdist_pt : dist (w₁.1, w₁.2.1, w₁.2.2.1, w₁.2.2.2, S_fn (γ τ))
            (traceMap (jetU (γ τ))) ≤ C_w * d := by
          have h1 := hdist_w τ hτ
          change max (dist w₁.1 (γ τ).1) (max (dist w₁.2.1 (γ τ).2)
            (max (dist w₁.2.2.1 (u (γ τ).1 (γ τ).2))
              (max (dist w₁.2.2.2 (gradient (fun y ↦ u y (γ τ).2) (γ τ).1))
                (dist (S_fn (γ τ)) (S_fn (γ τ)))))) ≤ C_w * d
          rw [dist_self]; simp only [Prod.dist_eq] at h1
          exact max_le (le_trans (le_max_left _ _) h1)
            (max_le (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h1)
              (max_le (le_trans (le_trans (le_max_left _ _)
                (le_trans (le_max_right _ _) (le_max_right _ _))) h1)
                (max_le (le_trans (le_trans (le_max_right _ _)
                  (le_trans (le_max_right _ _) (le_max_right _ _))) h1)
                  (mul_nonneg hCw_pos.le hd_nn))))
        have hth := hΦ_thick (traceMap (jetU (γ τ)))
          ⟨jetU (γ τ), hjetU_Kp (γ τ) (hC_sub_U (hγ_mem τ hτ)), rfl⟩
          (w₁.1, w₁.2.1, w₁.2.2.1, w₁.2.2.2, S_fn (γ τ)) (hdist_pt.trans hCw_d_le_ρ)
        have hlo_γ := (hσ_bd (γ τ) (hγ_mem τ hτ)).1
        have habs_diff : |σ * deriv (Φ w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2) (S_fn (γ τ)) -
            σ * dΦ_fn (traceMap (jetU (γ τ)))| ≤ L_dΦ * (C_w * d) := by
          rw [← mul_sub, abs_mul]
          have hσ1 : |σ| = 1 := by rcases hσ_pm with rfl | rfl <;> norm_num
          rw [hσ1, one_mul]
          exact hth.2.2.trans (mul_le_mul_of_nonneg_left hdist_pt hLdΦ_nn)
        exact ⟨hth.1, by linarith [(abs_le.mp habs_diff).1]⟩
      have hmvt : (c_Φ / 2) * |S_fn z₁ - S_fn z₂| ≤
          |Φ w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2 (S_fn z₁) -
            Φ w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2 (S_fn z₂)| := by
        by_cases hS_eq : S_fn z₁ = S_fn z₂
        · simp [hS_eq]
        · have hlt : min (S_fn z₁) (S_fn z₂) < max (S_fn z₁) (S_fn z₂) := min_lt_max.mpr hS_eq
          have hdiff : ∀ s ∈ uIcc (S_fn z₁) (S_fn z₂),
              HasDerivAt (Φ w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2)
                (deriv (Φ w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2) s) s := fun s hs ↦ by
            let Φ_flat : Euc n × ℝ × ℝ × Euc n × ℝ → ℝ :=
              fun w ↦ Φ w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2
            have h1 : DifferentiableAt ℝ Φ_flat (w₁.1, w₁.2.1, w₁.2.2.1, w₁.2.2.2, s) :=
              ((hΦ_sm _ (hseg_prop s hs).1).contDiffAt
                (hΩ_Φ.mem_nhds (hseg_prop s hs).1)).differentiableAt (by simp)
            have hpath : HasDerivAt (fun r : ℝ ↦ (w₁.1, w₁.2.1, w₁.2.2.1, w₁.2.2.2, r))
                ((0 : Euc n), (0 : ℝ), (0 : ℝ), (0 : Euc n), (1 : ℝ)) s :=
              (hasDerivAt_const s w₁.1).prodMk ((hasDerivAt_const s w₁.2.1).prodMk
                ((hasDerivAt_const s w₁.2.2.1).prodMk
                  ((hasDerivAt_const s w₁.2.2.2).prodMk (hasDerivAt_id s))))
            have hhd : HasDerivAt (Φ w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2)
                (fderiv ℝ Φ_flat (w₁.1, w₁.2.1, w₁.2.2.1, w₁.2.2.2, s) (0, 0, 0, 0, 1)) s := by
              simpa only [Function.comp_def, Φ_flat] using h1.hasFDerivAt.comp_hasDerivAt s hpath
            rwa [hhd.deriv]
          obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (Φ w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2)
            (deriv (Φ w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2)) hlt
            (fun s hs ↦ (hdiff s hs).continuousAt.continuousWithinAt)
            (fun s hs ↦ hdiff s ⟨hs.1.le, hs.2.le⟩)
          have hpos : 0 < max (S_fn z₁) (S_fn z₂) - min (S_fn z₁) (S_fn z₂) := sub_pos.mpr hlt
          have hgap :
              max (S_fn z₁) (S_fn z₂) - min (S_fn z₁) (S_fn z₂) = |S_fn z₁ - S_fn z₂| := by
            rcases le_total (S_fn z₁) (S_fn z₂) with hle | hle
            · rw [max_eq_right hle, min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
            · rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
          have hval : |Φ w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2 (max (S_fn z₁) (S_fn z₂)) -
              Φ w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2 (min (S_fn z₁) (S_fn z₂))| =
              |Φ w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2 (S_fn z₁) -
                Φ w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2 (S_fn z₂)| := by
            rcases le_total (S_fn z₁) (S_fn z₂) with hle | hle
            · rw [max_eq_right hle, min_eq_left hle, abs_sub_comm]
            · rw [max_eq_left hle, min_eq_right hle]
          have hderiv_ge : c_Φ / 2 ≤ |deriv (Φ w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2) c| := by
            have h1 := (hseg_prop c ⟨hc.1.le, hc.2.le⟩).2
            have hσ1 : |σ| = 1 := by rcases hσ_pm with rfl | rfl <;> norm_num
            have h2 := le_abs_self (σ * deriv (Φ w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2) c)
            rw [abs_mul, hσ1, one_mul] at h2; linarith
          rw [← hval, ← hgap]
          have heq' : Φ w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2 (max (S_fn z₁) (S_fn z₂)) -
              Φ w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2 (min (S_fn z₁) (S_fn z₂)) =
              deriv (Φ w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2) c *
                (max (S_fn z₁) (S_fn z₂) - min (S_fn z₁) (S_fn z₂)) := by
            rw [hc_eq, div_mul_cancel₀ _ hpos.ne']
          rw [heq', abs_mul, abs_of_pos hpos]
          exact mul_le_mul_of_nonneg_right hderiv_ge hpos.le
      have hpde1 : deriv (u z₁.1) z₁.2 = Φ w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2 (S_fn z₁) :=
        (hu_pde z₁.1 (hC_sub_U hz₁).1 z₁.2 (hC_sub_U hz₁).2).trans
          (hΦ_eq (jetU z₁) (hKp_sub (hjetU_Kp z₁ (hC_sub_U hz₁))))
      have hpde2 : deriv (u z₂.1) z₂.2 = Φ w₂.1 w₂.2.1 w₂.2.2.1 w₂.2.2.2 (S_fn z₂) :=
        (hu_pde z₂.1 (hC_sub_U hz₂).1 z₂.2 (hC_sub_U hz₂).2).trans
          (hΦ_eq (jetU z₂) (hKp_sub (hjetU_Kp z₂ (hC_sub_U hz₂))))
      have hdist_12s : dist (w₁.1, w₁.2.1, w₁.2.2.1, w₁.2.2.2, S_fn z₂)
          (traceMap (jetU z₂)) ≤ C_w * d := by
        have h1 := hdist_w12
        change max (dist w₁.1 z₂.1) (max (dist w₁.2.1 z₂.2)
          (max (dist w₁.2.2.1 (u z₂.1 z₂.2))
            (max (dist w₁.2.2.2 (gradient (fun y ↦ u y z₂.2) z₂.1))
              (dist (S_fn z₂) (S_fn z₂))))) ≤ C_w * d
        rw [dist_self]; simp only [Prod.dist_eq, w₂] at h1
        exact max_le (le_trans (le_max_left _ _) h1)
          (max_le (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h1)
            (max_le (le_trans (le_trans (le_max_left _ _)
              (le_trans (le_max_right _ _) (le_max_right _ _))) h1)
              (max_le (le_trans (le_trans (le_max_right _ _)
                (le_trans (le_max_right _ _) (le_max_right _ _))) h1)
                (mul_nonneg hCw_pos.le hd_nn))))
      have hΦ_w : |Φ w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2 (S_fn z₂) -
          Φ w₂.1 w₂.2.1 w₂.2.2.1 w₂.2.2.2 (S_fn z₂)| ≤ L_Φ * (C_w * d) :=
        ((hΦ_thick (traceMap (jetU z₂)) ⟨jetU z₂, hjetU_Kp z₂ (hC_sub_U hz₂), rfl⟩ _
          (hdist_12s.trans hCw_d_le_ρ)).2.1).trans (mul_le_mul_of_nonneg_left hdist_12s hLΦ_nn)
      have hdt12 : |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤ H_t * d ^ β₁ :=
        hdt z₁ (hC_sub_half hz₁) z₂ (hC_sub_half hz₂)
      have htri : |Φ w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2 (S_fn z₁) -
          Φ w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2 (S_fn z₂)| ≤ (H_t + L_Φ * C_w) * d ^ β₁ := by
        have h1 : |Φ w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2 (S_fn z₁) -
            Φ w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2 (S_fn z₂)| ≤
            |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| +
            |Φ w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2 (S_fn z₂) -
              Φ w₂.1 w₂.2.1 w₂.2.2.1 w₂.2.2.2 (S_fn z₂)| := by
          rw [hpde1, hpde2]
          have h := abs_sub_le (Φ w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2 (S_fn z₁))
            (Φ w₂.1 w₂.2.1 w₂.2.2.1 w₂.2.2.2 (S_fn z₂))
            (Φ w₁.1 w₁.2.1 w₁.2.2.1 w₁.2.2.2 (S_fn z₂))
          rwa [abs_sub_comm (Φ w₂.1 w₂.2.1 w₂.2.2.1 w₂.2.2.2 (S_fn z₂))] at h
        have h2 : L_Φ * (C_w * d) ≤ (L_Φ * C_w) * d ^ β₁ := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hd_rpow (mul_nonneg hLΦ_nn hCw_pos.le)
        linarith
      have hc2_pos : 0 < c_Φ / 2 := half_pos hcΦ_pos
      calc |S_fn z₁ - S_fn z₂|
          ≤ ((H_t + L_Φ * C_w) * d ^ β₁) / (c_Φ / 2) := (le_div_iff₀ hc2_pos).mpr
            (by rw [mul_comm]; exact hmvt.trans htri)
        _ = ((2 / c_Φ) * (H_t + L_Φ * C_w)) * d ^ β₁ := by ring
        _ ≤ H_S * d ^ β₁ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd_nn β₁)
    · push Not at hsmall
      have hden_pos : 0 < δ_inv ^ β₁ := Real.rpow_pos_of_pos hδ_pos β₁
      calc |S_fn z₁ - S_fn z₂| ≤ 2 * M_a * M₂ :=
            (abs_sub _ _).trans (by linarith [hS_bd z₁ hz₁, hS_bd z₂ hz₂])
        _ = (2 * M_a * M₂ / δ_inv ^ β₁) * δ_inv ^ β₁ := by field_simp [hden_pos.ne']
        _ ≤ H_S * parabolicDist z₁ z₂ ^ β₁ := mul_le_mul (le_max_right _ _)
            (Real.rpow_le_rpow hδ_pos.le hsmall.le hβ₁_pos.le) hden_pos.le hHS_nn
  · intro z hz i j
    exact hMa_entry (z.1, gradient (fun y ↦ u y z.2) z.1)
      ⟨jetU z, hjetU_Kp z (hC_sub_U hz), rfl⟩ i j
  · intro t ht x₁ hx₁ x₂ hx₂ i j
    have hp1 : (x₁, gradient (fun y ↦ u y t) x₁) ∈ K_xp :=
      ⟨jetU (x₁, t), hjetU_Kp (x₁, t) (hC_sub_U ⟨hx₁, ht⟩), rfl⟩
    have hp2 : (x₂, gradient (fun y ↦ u y t) x₂) ∈ K_xp :=
      ⟨jetU (x₂, t), hjetU_Kp (x₂, t) (hC_sub_U ⟨hx₂, ht⟩), rfl⟩
    have hlip := hLa0_entry _ hp1 _ hp2 i j
    have hseg_U : ∀ s ∈ Icc (0 : ℝ) 1, (x₁ + s • (x₂ - x₁), t) ∈ U ×ˢ Ioc t₀ T := fun s hs ↦ by
      have hm : x₁ + s • (x₂ - x₁) ∈ closedBall x_c (d_x / 2) := by
        have heq : x₁ + s • (x₂ - x₁) = (1 - s) • x₁ + s • x₂ := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [heq]; exact convex_closedBall x_c (d_x / 2) hx₁ hx₂ (by linarith [hs.2]) hs.1 (by ring)
      exact hC_sub_U ⟨hm, ht⟩
    have hgrad_lip : ‖gradient (fun y ↦ u y t) x₁ - gradient (fun y ↦ u y t) x₂‖ ≤
        M₂ * ‖x₁ - x₂‖ := by
      have h := norm_gradient_sub_space_le (f := fun y ↦ u y t) (x₁ := x₁) (x₂ := x₂) hM₂
        (fun s hs ↦ (slice_contDiffAt_space (hu_sm _ (hseg_U s hs))).of_le
          (natCast_le_infty_str 2))
        (fun s hs ↦ by
          let x_s := x₁ + s • (x₂ - x₁)
          have hb := hu_bd x_s (hseg_U s hs).1 t (hseg_U s hs).2
          linarith [abs_nonneg (u x_s t), norm_nonneg (gradient (fun y ↦ u y t) x_s),
            abs_nonneg (deriv (u x_s) t)])
      rwa [norm_sub_rev, norm_sub_rev x₂ x₁] at h
    have hnorm_p : ‖(x₁, gradient (fun y ↦ u y t) x₁) - (x₂, gradient (fun y ↦ u y t) x₂)‖ ≤
        (1 + M₂) * ‖x₁ - x₂‖ := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
      exact max_le (by nlinarith [norm_nonneg (x₁ - x₂)])
        (hgrad_lip.trans (by nlinarith [norm_nonneg (x₁ - x₂)]))
    exact hlip.trans
      ((mul_le_mul_of_nonneg_left hnorm_p hLa0_nn).trans_eq (by dsimp only [L_a]; ring))

end TraceInversion

/-! ### Section 2: Slicewise elliptic Schauder, temporal interpolation, and bootstrap -/
section PositiveTimeRegularity

private lemma exists_open_between_compact_str {U K : Set (Euc n)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ V : Set (Euc n), IsOpen V ∧ K ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U := by
  have hrad : ∀ x : K, ∃ r : ℝ, 0 < r ∧ closedBall x.1 r ⊆ U := fun x ↦ by
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hU x.1 (hKU x.2)
    refine ⟨R / 2, half_pos hR_pos, fun w hw ↦ hR_sub ?_⟩
    rw [mem_ball]; exact lt_of_le_of_lt (mem_closedBall.mp hw) (by linarith)
  choose r hr_pos hr_sub using hrad
  obtain ⟨S, hS_cov⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.1 (r x))
    (fun _ ↦ isOpen_ball) fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr_pos ⟨x, hx⟩)⟩
  let V : Set (Euc n) := ⋃ x ∈ S, ball x.1 (r x)
  have hU_cpt : IsCompact (⋃ x ∈ S, closedBall x.1 (r x)) :=
    S.isCompact_biUnion fun _ _ ↦ isCompact_closedBall _ _
  have hcl_sub : closure V ⊆ ⋃ x ∈ S, closedBall x.1 (r x) :=
    closure_minimal (iUnion₂_mono fun _ _ ↦ ball_subset_closedBall) hU_cpt.isClosed
  exact ⟨V, isOpen_biUnion fun _ _ ↦ isOpen_ball, hS_cov,
    hU_cpt.of_isClosed_subset isClosed_closure hcl_sub,
    hcl_sub.trans (iUnion₂_subset fun x _ ↦ hr_sub x)⟩

private lemma exists_closedBall_margin_str {V K : Set (Euc n)}
    (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ r_KV : ℝ, 0 < r_KV ∧ ∀ x ∈ K, closedBall x r_KV ⊆ closure V := by
  by_cases hKne : K.Nonempty
  · choose ρ hρ0 hρV using fun x (hx : x ∈ K) ↦ Metric.isOpen_iff.mp hV x (hKV hx)
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.1 (ρ x.1 x.2 / 2))
      (fun _ ↦ isOpen_ball) fun x hx ↦
        mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hρ0 x hx))⟩
    have htne : t.Nonempty := by
      rcases hKne with ⟨x₀, hx₀⟩; rcases mem_iUnion₂.mp (ht hx₀) with ⟨x, hxt, -⟩; exact ⟨x, hxt⟩
    refine ⟨t.inf' htne fun x ↦ ρ x.1 x.2 / 2,
      (Finset.lt_inf'_iff htne).mpr fun x _ ↦ half_pos (hρ0 x.1 x.2),
      fun x hx y hy ↦ subset_closure ?_⟩
    rcases mem_iUnion₂.mp (ht hx) with ⟨c, hct, hxc⟩
    have hle : (t.inf' htne fun p : K ↦ ρ p.1 p.2 / 2) ≤ ρ c.1 c.2 / 2 := Finset.inf'_le _ hct
    refine hρV c.1 c.2 ?_
    rw [mem_ball] at hxc ⊢; rw [mem_closedBall] at hy; linarith [dist_triangle y x c.1]
  · rw [not_nonempty_iff_eq_empty] at hKne; subst hKne
    exact ⟨1, one_pos, fun _ hx ↦ hx.elim⟩

private lemma abs_hessian_sub_le_norm_iteratedFDeriv_two
    (f g : Euc n → ℝ) (x y : Euc n) (i j : Fin n) :
    |hessianMatrix f x i j - hessianMatrix g y i j| ≤
      ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 g y‖ := by
  have hval : ∀ h : Euc n → ℝ, ∀ z : Euc n, hessianMatrix h z i j =
      iteratedFDeriv ℝ 2 h z ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)] :=
    fun h z ↦ by rw [hessianMatrix_apply, iteratedFDeriv_two_apply]; simp
  rw [hval f x, hval g y, ← Real.norm_eq_abs, ← sub_apply]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have hprod : (∏ k : Fin 2, ‖(![EuclideanSpace.single i (1 : ℝ),
      EuclideanSpace.single j (1 : ℝ)] : Fin 2 → Euc n) k‖) = 1 := by
    simp [Fin.prod_univ_two]
  rw [hprod, mul_one]

private lemma abs_hessian_entry_le_of_sum {u : Euc n → ℝ → ℝ} {x : Euc n} {t M₂ : ℝ} {i j : Fin n}
    (hb : |u x t| + ‖gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| +
      (∑ a', ∑ b', |hessianMatrix (fun y ↦ u y t) x a' b'|) ≤ M₂) :
    |hessianMatrix (fun y ↦ u y t) x i j| ≤ M₂ := by
  have hs : |hessianMatrix (fun y ↦ u y t) x i j| ≤
      ∑ a', ∑ b', |hessianMatrix (fun y ↦ u y t) x a' b'| :=
    (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a' ↦ ∑ b', |hessianMatrix (fun y ↦ u y t) x a' b'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
  linarith [abs_nonneg (u x t), norm_nonneg (gradient (fun y ↦ u y t) x),
    abs_nonneg (deriv (u x) t)]

private lemma exists_qualitative_holder_iteratedFDeriv_two
    {f : Euc n → ℝ} {x₀ : Euc n} {ρ : ℝ} {α : ℝ≥0} (hα : α ≤ 1)
    (hf : ∀ x ∈ closedBall x₀ ρ, ContDiffAt ℝ ∞ f x) :
    ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 f) (closedBall x₀ ρ) := by
  by_cases hρ : 0 ≤ ρ
  · have hloc : LocallyLipschitzOn (closedBall x₀ ρ) (iteratedFDeriv ℝ 2 f) := fun x hx ↦ by
      have hcd : ContDiffAt ℝ 1 (iteratedFDeriv ℝ 2 f) x :=
        ((hf x hx).of_le (natCast_le_infty_str 3)).iteratedFDeriv_right (m := 1) (i := 2)
          (by norm_num)
      obtain ⟨L₀, t, ht, hlip⟩ := hcd.exists_lipschitzOnWith
      exact ⟨L₀, t, nhdsWithin_le_nhds ht, hlip⟩
    obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact (isCompact_closedBall x₀ ρ)
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x₀ ρ).exists_bound_of_continuousOn hL.continuousOn
    let D : ℝ≥0 := ⟨2 * max M₀ 0, by positivity⟩
    have hD : ∀ x ∈ closedBall x₀ ρ, ∀ y ∈ closedBall x₀ ρ,
        dist (iteratedFDeriv ℝ 2 f x) (iteratedFDeriv ℝ 2 f y) ≤ D := fun x hx y hy ↦ by
      refine (dist_le_norm_add_norm _ _).trans ?_
      have h1 := (hM₀ x hx).trans (le_max_left M₀ 0)
      have h2 := (hM₀ y hy).trans (le_max_left M₀ 0)
      change _ ≤ 2 * max M₀ 0; linarith
    refine ⟨L * (1 : ℝ≥0) ^ ((1 : ℝ) - α) + D * (1 : ℝ≥0) ^ (-(α : ℝ)),
      HolderOnWith.of_le_of_dist_le (β := 1) (δ := 1)
        (fun x hx y hy _ ↦ by simpa using hL.holderOnWith.dist_le hx hy) hD hα one_pos⟩
  · push Not at hρ
    rw [closedBall_eq_empty.mpr hρ]
    exact ⟨0, holderOnWith_empty 0 α _⟩

/-- **Uniform positive-time Tian–Wang `C^{2,β}` interior estimate**: for `0 < n`, compact `K ⊆ U`
with `U` open, open `Ω_jet`, compact `K_jet ⊆ Ω_jet`, smooth `F` on `Ω_jet` satisfying
`HasScalarTraceStructureOn Ω_jet F`, `0 < lam₀ ≤ Lam₀`, `0 ≤ M₂`, and `0 < ε`, there exist
`β ∈ (0, 1)` and `C₂ ≥ 0` (uniform in `(t₀, T, u)` with `t₀ + ε ≤ T`) such that every smooth
solution `u` on `U × (t₀, T]` of `∂_t u = F(x, t, u, ∇ u, D² u)` with 2-jets in `K_jet`,
`(lam₀, Lam₀)`-uniformly parabolic matrix partial derivative, and `C^{2;1}` bound `M₂` satisfies
`MemParabolicHolderC2Beta β C₂ (K ×ˢ Icc (t₀ + ε) T) u`. -/
theorem scalarTrace_positiveTime_holder
    {U K : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet K_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {lam₀ Lam₀ M₂ ε : ℝ}
    (hn : 0 < n) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hΩ : IsOpen Ω_jet) (hK_jet : IsCompact K_jet) (hK_sub : K_jet ⊆ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞
      (fun q : _ × _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω_jet)
    (hF_st : HasScalarTraceStructureOn Ω_jet F)
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₂ : 0 ≤ M₂) (hε : 0 < ε) :
    ∃ β C₂ : ℝ, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧ ∀ t₀ T u, t₀ + ε ≤ T →
      (∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T,
        (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, deriv (u x) t =
        F x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, IsUniformlyParabolicMatrix lam₀ Lam₀
        (matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
          (hessianMatrix (fun y ↦ u y t) x))) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ +
        |deriv (u x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) →
      MemParabolicHolderC2Beta β C₂ (K ×ˢ Icc (t₀ + ε) T) u := by
  obtain ⟨m_dim, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨V, hV_open, hKV, hV_cpt, hVU⟩ := exists_open_between_compact_str hU hK hKU
  obtain ⟨r_KV, hrKV_pos, hrKV_sub⟩ := exists_closedBall_margin_str hV_open hK hKV
  obtain ⟨a, d_x, β₁, lam_a, Lam_a, H_t, H_S, M_a, L_a, ha_sm, ha_symm, hdx_pos, hdx_sub,
      hβ₁_pos, hβ₁_half, hlam_a_pos, hlam_a_le, hHt_nn, hHS_nn, hMa_nn, hLa_nn, htr_est⟩ :=
    scalarTrace_trace_holder hn hU hV_cpt hVU hΩ hK_jet hK_sub hF_sm hF_st hlam hLam hM₂ hε
  have hβ₁_lt1 : β₁ < 1 := hβ₁_half.trans_lt (by norm_num)
  let α_nn : ℝ≥0 := ⟨β₁, hβ₁_pos.le⟩
  have hα_pos : (0 : ℝ≥0) < α_nn := by exact_mod_cast hβ₁_pos
  have hα_lt1 : α_nn < 1 := by exact_mod_cast hβ₁_lt1
  let r_s : ℝ := min 1 (d_x / 4)
  have hrs_pos : 0 < r_s := lt_min one_pos (by linarith)
  have hrs_dx : 2 * r_s ≤ d_x / 2 := by linarith [min_le_right 1 (d_x / 4)]
  let Ka_val : ℝ := L_a * (4 * r_s) ^ (1 - β₁)
  let Ka_nn : ℝ≥0 := ⟨Ka_val, by positivity⟩
  let M_scale : ℝ≥0 := ⟨Ka_val * r_s ^ β₁, by positivity⟩
  obtain ⟨C_sch, hCsch_nn, hsch⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_of_mul_rpow_le
      (n := m_dim) hα_pos hα_lt1 lam_a Lam_a M_scale
  let Mu_nn : ℝ≥0 := ⟨M₂, hM₂⟩
  let KS_nn : ℝ≥0 := ⟨H_S, hHS_nn⟩
  let C_sp : ℝ := C_sch * (r_s ^ (-(2 + β₁)) * M₂ + H_S)
  have hCsp_nn : 0 ≤ C_sp := by positivity
  let C_sp_glob : ℝ := max C_sp (2 * M₂ / r_s ^ β₁)
  have hCsp_glob_nn : 0 ≤ C_sp_glob := hCsp_nn.trans (le_max_left _ _)
  let β : ℝ := 2 * β₁ / (2 + β₁)
  have hβ_pos : 0 < β := div_pos (by linarith) (by linarith)
  have hβ_le_β₁ : β ≤ β₁ := by dsimp only [β]; rw [div_le_iff₀ (by linarith)]; nlinarith
  have hβ_lt1 : β < 1 := hβ_le_β₁.trans_lt hβ₁_lt1
  let τ₀ : ℝ := (r_s / 2) ^ (2 + β₁)
  have hτ₀_pos : 0 < τ₀ := Real.rpow_pos_of_pos (half_pos hrs_pos) _
  let C_tm : ℝ := max (4 * M₂ + 6 * C_sp) (2 * M₂ / τ₀ ^ (β / 2))
  have hCtm_nn : 0 ≤ C_tm := le_trans (by positivity) (le_max_left _ _)
  let δ_g : ℝ := min 1 (min (min (r_s ^ 2) (r_KV ^ 2)) (ε / 4))
  have hδg_pos : 0 < δ_g := lt_min one_pos
    (lt_min (lt_min (sq_pos_of_pos hrs_pos) (sq_pos_of_pos hrKV_pos)) (by linarith))
  have hδg_le1 : δ_g ≤ 1 := min_le_left _ _
  let H_comb : ℝ := max H_t (max (C_sp_glob + C_tm) (2 * (H_t + M₂) / (√δ_g) ^ β))
  have hHcomb_nn : 0 ≤ H_comb := hHt_nn.trans (le_max_left _ _)
  let C_grad_t : ℝ := max ((1 + ((m_dim + 1 : ℕ) : ℝ) ^ 2) * H_comb)
      (2 * M₂ / δ_g ^ ((1 + β) / 2))
  let C₂ : ℝ := max M₂ (max H_comb C_grad_t)
  have hC₂_nn : 0 ≤ C₂ := hM₂.trans (le_max_left _ _)
  refine ⟨β, C₂, hβ_pos, hβ_lt1, hC₂_nn, fun t₀ T u hT hu_sm hu_jet hu_pde hu_par hu_bd ↦ ?_⟩
  obtain ⟨hdt_hold, hball_est⟩ := htr_est t₀ T u hT hu_sm hu_jet hu_pde hu_par hu_bd
  have hslice_sch : ∀ x₀ ∈ closure V, ∀ t ∈ Icc (t₀ + 3 * ε / 4) T,
      HolderOnWith ⟨C_sp, hCsp_nn⟩ α_nn (iteratedFDeriv ℝ 2 (fun y ↦ u y t))
        (closedBall x₀ r_s) := by
    intro x₀ hx₀ t ht
    have ht_Ioc : t ∈ Ioc t₀ T := ⟨by linarith [ht.1], ht.2⟩
    obtain ⟨σ, hσ_pm, ha_par, hS_hold, _, ha_lip⟩ := hball_est x₀ hx₀
    have hσ_abs : |σ| = 1 := by rcases hσ_pm with rfl | rfl <;> norm_num
    let a_ell : Euc (m_dim + 1) → Mat (m_dim + 1) :=
      fun x ↦ σ • a x (gradient (fun y ↦ u y t) x)
    have hB_sub_C : ∀ x ∈ ball x₀ (2 * r_s),
        (x, t) ∈ closedBall x₀ (d_x / 2) ×ˢ Icc (t₀ + 3 * ε / 4) T := fun x hx ↦
      ⟨mem_closedBall.mpr ((mem_ball.mp hx).le.trans hrs_dx), ht⟩
    have hCB_sub_U : closedBall x₀ (2 * r_s) ⊆ U := fun x hx ↦
      hdx_sub x₀ hx₀ (mem_closedBall.mpr ((mem_closedBall.mp hx).trans (by linarith [hrs_dx])))
    have ha_ue : UniformlyEllipticOn (ball x₀ (2 * r_s)) a_ell lam_a Lam_a :=
      UniformlyEllipticOn.of_bounds hlam_a_pos hlam_a_le
        (fun x hx ξ ↦ ((ha_par (x, t) (hB_sub_C x hx)).uniformlyEllipticOn_const
          (univ : Set Unit)).lower_bound (mem_univ ()) ξ)
        (fun x hx η ξ ↦ ((ha_par (x, t) (hB_sub_C x hx)).uniformlyEllipticOn_const
          (univ : Set Unit)).upper_bound (mem_univ ()) η ξ)
    have ha_hold : ∀ i j, HolderOnWith Ka_nn α_nn (fun x ↦ a_ell x i j) (ball x₀ (2 * r_s)) := by
      intro i j
      refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      rw [Real.dist_eq]
      have heq_s : |a_ell x i j - a_ell y i j| =
          |a x (gradient (fun w ↦ u w t) x) i j - a y (gradient (fun w ↦ u w t) y) i j| := by
        dsimp only [a_ell]
        simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, hσ_abs, one_mul]
      rw [heq_s]
      have hl := ha_lip t ht x (hB_sub_C x hx).1 y (hB_sub_C y hy).1 i j
      rw [← dist_eq_norm] at hl
      change _ ≤ Ka_val * dist x y ^ β₁
      rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hd_pos
      · rw [← hd0, Real.zero_rpow hβ₁_pos.ne', mul_zero]
        rwa [← hd0, mul_zero] at hl
      · have hd4 : dist x y ≤ 4 * r_s := by
          linarith [(mem_ball.mp hx).le, (mem_ball.mp hy).le, dist_triangle_right x y x₀]
        calc |a x (gradient (fun w ↦ u w t) x) i j - a y (gradient (fun w ↦ u w t) y) i j|
            ≤ L_a * (dist x y ^ (1 - β₁) * dist x y ^ β₁) := by
              rw [← Real.rpow_add hd_pos, show 1 - β₁ + β₁ = 1 by ring, Real.rpow_one]; exact hl
          _ ≤ L_a * ((4 * r_s) ^ (1 - β₁) * dist x y ^ β₁) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hd_pos.le hd4 (by linarith))
                (Real.rpow_nonneg hd_pos.le β₁)) hLa_nn
          _ = Ka_val * dist x y ^ β₁ := by dsimp only [Ka_val]; ring
    have hKa_scale : (Ka_nn : ℝ) * r_s ^ (α_nn : ℝ) ≤ (M_scale : ℝ) := le_rfl
    have hu_cd : ContDiffOn ℝ 2 (fun y ↦ u y t) (ball x₀ (2 * r_s)) := fun x hx ↦
      ((slice_contDiffAt_space (hu_sm (x, t)
        ⟨hCB_sub_U (ball_subset_closedBall hx), ht_Ioc⟩)).of_le
          (natCast_le_infty_str 2)).contDiffWithinAt
    have hu_Mu : ∀ x ∈ ball x₀ (2 * r_s), |u x t| ≤ Mu_nn := fun x hx ↦ by
      have hb := hu_bd x (hCB_sub_U (ball_subset_closedBall hx)) t ht_Ioc
      have h4 : 0 ≤ ∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      change |u x t| ≤ M₂
      linarith [norm_nonneg (gradient (fun y ↦ u y t) x), abs_nonneg (deriv (u x) t)]
    have hqual : ∀ ρ < 2 * r_s, ∃ V_h : ℝ≥0,
        HolderOnWith V_h α_nn (iteratedFDeriv ℝ 2 (fun y ↦ u y t)) (closedBall x₀ ρ) :=
      fun ρ hρ ↦ exists_qualitative_holder_iteratedFDeriv_two hα_lt1.le fun x hx ↦
        slice_contDiffAt_space
          (hu_sm (x, t) ⟨hCB_sub_U (closedBall_subset_closedBall hρ.le hx), ht_Ioc⟩)
    have hLu_hold : HolderOnWith KS_nn α_nn
        (fun x ↦ ∑ i, ∑ j, a_ell x i j • fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (ball x₀ (2 * r_s)) := by
      refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      rw [Real.dist_eq]
      have hfn : ∀ z : Euc (m_dim + 1),
          (∑ i, ∑ j, a_ell z i j • fderiv ℝ (fderiv ℝ (fun w ↦ u w t)) z
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
          σ * ∑ i, ∑ j, a z (gradient (fun w ↦ u w t) z) i j *
            hessianMatrix (fun w ↦ u w t) z i j := fun z ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [a_ell, Matrix.smul_apply, smul_eq_mul, hessianMatrix_apply]; ring
      rw [hfn x, hfn y, ← mul_sub, abs_mul, hσ_abs, one_mul]
      have hs := hS_hold (x, t) (hB_sub_C x hx) (y, t) (hB_sub_C y hy)
      have hp : parabolicDist (x, t) (y, t) = dist x y := by
        rw [parabolicDist_def, sub_self, abs_zero, Real.sqrt_zero, add_zero, dist_eq_norm]
      rwa [hp] at hs
    have hres := hsch hrs_pos ha_ue ha_hold hKa_scale hu_cd hu_Mu hqual hLu_hold
    have heq_const : (C_sch * (r_s ^ (-(2 + (α_nn : ℝ))) * Mu_nn + KS_nn)).toNNReal =
        ⟨C_sp, hCsp_nn⟩ := by ext; rw [Real.coe_toNNReal _ (by positivity)]; rfl
    rwa [heq_const] at hres
  have hhess_sp : ∀ t ∈ Icc (t₀ + 3 * ε / 4) T, ∀ x₁ ∈ closure V, ∀ x₂ ∈ closure V,
      ∀ i j : Fin (m_dim + 1),
        |hessianMatrix (fun y ↦ u y t) x₁ i j - hessianMatrix (fun y ↦ u y t) x₂ i j| ≤
          C_sp_glob * dist x₁ x₂ ^ β₁ := by
    intro t ht x₁ hx₁ x₂ hx₂ i j
    have ht_Ioc : t ∈ Ioc t₀ T := ⟨by linarith [ht.1], ht.2⟩
    by_cases hnear : dist x₁ x₂ ≤ r_s
    · have hx₂_in : x₂ ∈ closedBall x₁ r_s := by rw [mem_closedBall, dist_comm]; exact hnear
      have hx₁_in : x₁ ∈ closedBall x₁ r_s := mem_closedBall_self hrs_pos.le
      have h1 := abs_hessian_sub_le_norm_iteratedFDeriv_two
        (fun y ↦ u y t) (fun y ↦ u y t) x₁ x₂ i j
      have h2 := (hslice_sch x₁ hx₁ t ht).dist_le hx₁_in hx₂_in
      rw [dist_eq_norm] at h2
      exact (h1.trans h2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg β₁))
    · push Not at hnear
      have hij1 := abs_hessian_entry_le_of_sum (hu_bd x₁ (hVU hx₁) t ht_Ioc) (i := i) (j := j)
      have hij2 := abs_hessian_entry_le_of_sum (hu_bd x₂ (hVU hx₂) t ht_Ioc) (i := i) (j := j)
      have hden_pos : 0 < r_s ^ β₁ := Real.rpow_pos_of_pos hrs_pos β₁
      calc |hessianMatrix (fun y ↦ u y t) x₁ i j - hessianMatrix (fun y ↦ u y t) x₂ i j|
          ≤ 2 * M₂ := (abs_sub _ _).trans (by linarith)
        _ = (2 * M₂ / r_s ^ β₁) * r_s ^ β₁ := by field_simp [hden_pos.ne']
        _ ≤ C_sp_glob * dist x₁ x₂ ^ β₁ := mul_le_mul (le_max_right _ _)
            (Real.rpow_le_rpow hrs_pos.le hnear.le hβ₁_pos.le) hden_pos.le hCsp_glob_nn
  have hhess_tm : ∀ x ∈ closure V, ∀ t₁ ∈ Icc (t₀ + 3 * ε / 4) T,
      ∀ t₂ ∈ Icc (t₀ + 3 * ε / 4) T, ∀ i j : Fin (m_dim + 1),
        |hessianMatrix (fun y ↦ u y t₁) x i j - hessianMatrix (fun y ↦ u y t₂) x i j| ≤
          C_tm * |t₁ - t₂| ^ (β / 2) := by
    intro x hx t₁ ht₁ t₂ ht₂ i j
    by_cases hteq : t₁ = t₂
    · subst hteq; simp only [sub_self, abs_zero]
      exact mul_nonneg hCtm_nn (Real.rpow_nonneg le_rfl _)
    have hdt_pos : 0 < |t₁ - t₂| := abs_pos.mpr (sub_ne_zero.mpr hteq)
    by_cases htsm : |t₁ - t₂| ≤ τ₀
    · let ρ : ℝ := |t₁ - t₂| ^ ((2 + β₁)⁻¹)
      have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hdt_pos _
      have h2ρ_le : 2 * ρ ≤ r_s := by
        have h1 : ρ ≤ r_s / 2 := calc
          ρ ≤ τ₀ ^ ((2 + β₁)⁻¹) :=
            Real.rpow_le_rpow hdt_pos.le htsm (inv_nonneg.mpr (by linarith))
          _ = r_s / 2 := Real.rpow_rpow_inv (half_pos hrs_pos).le (by linarith)
        linarith
      let f_diff : Euc (m_dim + 1) → ℝ := fun y ↦ u y t₁ - u y t₂
      have hCB_U : closedBall x r_s ⊆ U := fun y hy ↦
        hdx_sub x hx (mem_closedBall.mpr ((mem_closedBall.mp hy).trans (by linarith [hrs_dx])))
      have hf_cd : ContDiffOn ℝ 2 f_diff (ball x (r_s + r_s)) := by
        intro y hy
        have hyU : y ∈ U := hdx_sub x hx
          (mem_closedBall.mpr ((mem_ball.mp hy).le.trans (by linarith [hrs_dx])))
        have h1 := (slice_contDiffAt_space
          (hu_sm (y, t₁) ⟨hyU, by linarith [ht₁.1], ht₁.2⟩)).of_le (natCast_le_infty_str 2)
        have h2 := (slice_contDiffAt_space
          (hu_sm (y, t₂) ⟨hyU, by linarith [ht₂.1], ht₂.2⟩)).of_le (natCast_le_infty_str 2)
        exact (h1.sub h2).contDiffWithinAt
      have hCB_sub_ball : closedBall x r_s ⊆ ball x (r_s + r_s) :=
        closedBall_subset_ball (by linarith)
      have hit_sub : ∀ y ∈ closedBall x r_s,
          iteratedFDeriv ℝ 2 f_diff y =
            iteratedFDeriv ℝ 2 (fun w ↦ u w t₁) y - iteratedFDeriv ℝ 2 (fun w ↦ u w t₂) y := by
        intro y hy
        have h1 := (slice_contDiffAt_space
          (hu_sm (y, t₁) ⟨hCB_U hy, by linarith [ht₁.1], ht₁.2⟩)).of_le (natCast_le_infty_str 2)
        have h2 := (slice_contDiffAt_space
          (hu_sm (y, t₂) ⟨hCB_U hy, by linarith [ht₂.1], ht₂.2⟩)).of_le (natCast_le_infty_str 2)
        exact iteratedFDeriv_sub_apply h1 h2
      have hH_diff : HolderOnWith (⟨C_sp, hCsp_nn⟩ + ⟨C_sp, hCsp_nn⟩) α_nn
          (iteratedFDeriv ℝ 2 f_diff) (closedBall x r_s) := by
        have hsub := (hslice_sch x hx t₁ ht₁).sub (hslice_sch x hx t₂ ht₂)
        refine HolderOnWith.of_dist_le fun y₁ hy₁ y₂ hy₂ ↦ ?_
        rw [hit_sub y₁ hy₁, hit_sub y₂ hy₂]; exact hsub.dist_le hy₁ hy₂
      have hf_sup : ∀ y ∈ closedBall x r_s, ‖f_diff y‖ ≤ M₂ * |t₁ - t₂| := fun y hy ↦ by
        rw [Real.norm_eq_abs]
        exact abs_val_sub_time_le
          (fun s hs ↦ (slice_contDiffAt_time (hu_sm (y, s) ⟨hCB_U hy, by
            have hmin : t₀ + 3 * ε / 4 ≤ min t₁ t₂ := le_min ht₁.1 ht₂.1
            linarith [hs.1], hs.2.trans (max_le ht₁.2 ht₂.2)⟩)).differentiableAt (by simp))
          fun s hs ↦ by
            have hb := hu_bd y (hCB_U hy) s ⟨by
              have hmin : t₀ + 3 * ε / 4 ≤ min t₁ t₂ := le_min ht₁.1 ht₂.1
              linarith [hs.1], hs.2.trans (max_le ht₁.2 ht₂.2)⟩
            have h4 : 0 ≤ ∑ a', ∑ b', |hessianMatrix (fun w ↦ u w s) y a' b'| :=
              Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
            linarith [abs_nonneg (u y s), norm_nonneg (gradient (fun w ↦ u w s) y)]
      have hint := hH_diff.norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball hf_cd
        hCB_sub_ball hf_sup hρ_pos (closedBall_subset_closedBall h2ρ_le)
      rw [hit_sub x (mem_closedBall_self hrs_pos.le)] at hint
      have hval_x := abs_hessian_sub_le_norm_iteratedFDeriv_two
        (fun w ↦ u w t₁) (fun w ↦ u w t₂) x x i j
      have hρ_alg1 : |t₁ - t₂| / ρ ^ 2 = |t₁ - t₂| ^ (β / 2) := by
        dsimp only [ρ, β]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hdt_pos.le, ← Real.rpow_one_sub' hdt_pos.le]
        · congr 1; field_simp [show (2 + β₁ : ℝ) ≠ 0 by linarith]; ring
        · rw [Nat.cast_ofNat]
          have hlt1 : (2 + β₁)⁻¹ * 2 < 1 := by rw [inv_mul_lt_iff₀ (by linarith)]; linarith
          linarith
      have hρ_alg2 : ρ ^ (α_nn : ℝ) = |t₁ - t₂| ^ (β / 2) := by
        change (|t₁ - t₂| ^ ((2 + β₁)⁻¹)) ^ β₁ = |t₁ - t₂| ^ (β / 2)
        rw [← Real.rpow_mul hdt_pos.le]
        congr 1; dsimp only [β]; field_simp [show (2 + β₁ : ℝ) ≠ 0 by linarith]
      have hint' : 2 * (M₂ * |t₁ - t₂|) / ρ ^ 2 +
          3 * ((⟨C_sp, hCsp_nn⟩ + ⟨C_sp, hCsp_nn⟩ : ℝ≥0) : ℝ) * ρ ^ (α_nn : ℝ) ≤
          (4 * M₂ + 6 * C_sp) * |t₁ - t₂| ^ (β / 2) := by
        have hco : ((⟨C_sp, hCsp_nn⟩ + ⟨C_sp, hCsp_nn⟩ : ℝ≥0) : ℝ) = 2 * C_sp := by
          change C_sp + C_sp = 2 * C_sp; ring
        rw [hco, show 2 * (M₂ * |t₁ - t₂|) / ρ ^ 2 = 2 * M₂ * (|t₁ - t₂| / ρ ^ 2) by ring,
          hρ_alg1, hρ_alg2]
        nlinarith [Real.rpow_nonneg hdt_pos.le (β / 2)]
      exact (hval_x.trans (hint.trans hint')).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hdt_pos.le _))
    · push Not at htsm
      have hij1 := abs_hessian_entry_le_of_sum
        (hu_bd x (hVU hx) t₁ ⟨by linarith [ht₁.1], ht₁.2⟩) (i := i) (j := j)
      have hij2 := abs_hessian_entry_le_of_sum
        (hu_bd x (hVU hx) t₂ ⟨by linarith [ht₂.1], ht₂.2⟩) (i := i) (j := j)
      have hden_pos : 0 < τ₀ ^ (β / 2) := Real.rpow_pos_of_pos hτ₀_pos _
      calc |hessianMatrix (fun y ↦ u y t₁) x i j - hessianMatrix (fun y ↦ u y t₂) x i j|
          ≤ 2 * M₂ := (abs_sub _ _).trans (by linarith)
        _ = (2 * M₂ / τ₀ ^ (β / 2)) * τ₀ ^ (β / 2) := by field_simp [hden_pos.ne']
        _ ≤ C_tm * |t₁ - t₂| ^ (β / 2) := mul_le_mul (le_max_right _ _)
            (Real.rpow_le_rpow hτ₀_pos.le htsm.le (by positivity)) hden_pos.le hCtm_nn
  let S_V : Set (Euc (m_dim + 1) × ℝ) := closure V ×ˢ Icc (t₀ + 3 * ε / 4) T
  have hSV_half : S_V ⊆ {x : Euc (m_dim + 1) | ∃ y ∈ closure V, dist x y ≤ d_x / 2} ×ˢ
      Icc (t₀ + 3 * ε / 4) T := fun z hz ↦ ⟨⟨z.1, hz.1, by simp only [dist_self]; positivity⟩, hz.2⟩
  have hdt_β : ∀ z₁ ∈ S_V, ∀ z₂ ∈ S_V,
      |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤ H_comb * parabolicDist z₁ z₂ ^ β := by
    intro z₁ hz₁ z₂ hz₂
    by_cases hsm : parabolicDist z₁ z₂ ≤ √δ_g
    · have hle1 : parabolicDist z₁ z₂ ≤ 1 :=
        hsm.trans ((Real.sqrt_le_sqrt hδg_le1).trans_eq Real.sqrt_one)
      have hrp : parabolicDist z₁ z₂ ^ β₁ ≤ parabolicDist z₁ z₂ ^ β := by
        rcases eq_or_lt_of_le (parabolicDist_nonneg z₁ z₂) with hd0 | hd_pos
        · rw [← hd0, Real.zero_rpow hβ₁_pos.ne', Real.zero_rpow hβ_pos.ne']
        · exact Real.rpow_le_rpow_of_exponent_ge hd_pos hle1 hβ_le_β₁
      exact (hdt_hold z₁ (hSV_half hz₁) z₂ (hSV_half hz₂)).trans
        ((mul_le_mul_of_nonneg_left hrp hHt_nn).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg (parabolicDist_nonneg z₁ z₂) β)))
    · push Not at hsm
      have hb1 := hu_bd z₁.1 (hVU hz₁.1) z₁.2 ⟨by linarith [hz₁.2.1], hz₁.2.2⟩
      have hb2 := hu_bd z₂.1 (hVU hz₂.1) z₂.2 ⟨by linarith [hz₂.2.1], hz₂.2.2⟩
      have h4_1 : 0 ≤ ∑ i, ∑ j, |hessianMatrix (fun y ↦ u y z₁.2) z₁.1 i j| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have h4_2 : 0 ≤ ∑ i, ∑ j, |hessianMatrix (fun y ↦ u y z₂.2) z₂.1 i j| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hd_pos : 0 < (√δ_g) ^ β := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hδg_pos) β
      calc |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2|
          ≤ 2 * (H_t + M₂) := (abs_sub _ _).trans (by
            linarith [abs_nonneg (u z₁.1 z₁.2), norm_nonneg (gradient (fun y ↦ u y z₁.2) z₁.1),
              abs_nonneg (u z₂.1 z₂.2), norm_nonneg (gradient (fun y ↦ u y z₂.2) z₂.1)])
        _ = (2 * (H_t + M₂) / (√δ_g) ^ β) * (√δ_g) ^ β := by field_simp [hd_pos.ne']
        _ ≤ H_comb * parabolicDist z₁ z₂ ^ β := mul_le_mul
            ((le_max_right _ _).trans (le_max_right _ _))
            (Real.rpow_le_rpow (Real.sqrt_nonneg _) hsm.le hβ_pos.le) hd_pos.le hHcomb_nn
  have hhess_β : ∀ z₁ ∈ S_V, ∀ z₂ ∈ S_V, ∀ i j : Fin (m_dim + 1),
      |hessianMatrix (fun y ↦ u y z₁.2) z₁.1 i j - hessianMatrix (fun y ↦ u y z₂.2) z₂.1 i j| ≤
        H_comb * parabolicDist z₁ z₂ ^ β := by
    intro z₁ hz₁ z₂ hz₂ i j
    by_cases hsm : parabolicDist z₁ z₂ ≤ √δ_g
    · have hle1 : parabolicDist z₁ z₂ ≤ 1 :=
        hsm.trans ((Real.sqrt_le_sqrt hδg_le1).trans_eq Real.sqrt_one)
      have hdx_le : dist z₁.1 z₂.1 ≤ parabolicDist z₁ z₂ := by
        rw [dist_eq_norm, parabolicDist_def]; linarith [Real.sqrt_nonneg |z₁.2 - z₂.2|]
      have hsp_part : |hessianMatrix (fun y ↦ u y z₁.2) z₁.1 i j -
          hessianMatrix (fun y ↦ u y z₁.2) z₂.1 i j| ≤
          C_sp_glob * parabolicDist z₁ z₂ ^ β := by
        have h1 := hhess_sp z₁.2 hz₁.2 z₁.1 hz₁.1 z₂.1 hz₂.1 i j
        have h2 : dist z₁.1 z₂.1 ^ β₁ ≤ parabolicDist z₁ z₂ ^ β := by
          have ha : dist z₁.1 z₂.1 ^ β₁ ≤ parabolicDist z₁ z₂ ^ β₁ :=
            Real.rpow_le_rpow dist_nonneg hdx_le hβ₁_pos.le
          rcases eq_or_lt_of_le (parabolicDist_nonneg z₁ z₂) with hd0 | hd_pos
          · have hdx0 : dist z₁.1 z₂.1 = 0 :=
              le_antisymm (hdx_le.trans hd0.symm.le) dist_nonneg
            rw [← hd0, hdx0, Real.zero_rpow hβ₁_pos.ne', Real.zero_rpow hβ_pos.ne']
          · exact ha.trans (Real.rpow_le_rpow_of_exponent_ge hd_pos hle1 hβ_le_β₁)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hCsp_glob_nn)
      have htm_part : |hessianMatrix (fun y ↦ u y z₁.2) z₂.1 i j -
          hessianMatrix (fun y ↦ u y z₂.2) z₂.1 i j| ≤
          C_tm * parabolicDist z₁ z₂ ^ β := by
        have h1 := hhess_tm z₂.1 hz₂.1 z₁.2 hz₁.2 z₂.2 hz₂.2 i j
        have h2 : |z₁.2 - z₂.2| ^ (β / 2) ≤ parabolicDist z₁ z₂ ^ β := by
          have hsq : √|z₁.2 - z₂.2| ≤ parabolicDist z₁ z₂ := by
            rw [parabolicDist_def]; linarith [norm_nonneg (z₁.1 - z₂.1)]
          have hr : |z₁.2 - z₂.2| ^ (β / 2) = (√|z₁.2 - z₂.2|) ^ β := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _)]; ring_nf
          rw [hr]; exact Real.rpow_le_rpow (Real.sqrt_nonneg _) hsq hβ_pos.le
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hCtm_nn)
      have htri := abs_sub_le (hessianMatrix (fun y ↦ u y z₁.2) z₁.1 i j)
        (hessianMatrix (fun y ↦ u y z₁.2) z₂.1 i j) (hessianMatrix (fun y ↦ u y z₂.2) z₂.1 i j)
      have hsum : (C_sp_glob + C_tm) * parabolicDist z₁ z₂ ^ β ≤
          H_comb * parabolicDist z₁ z₂ ^ β :=
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
          (Real.rpow_nonneg (parabolicDist_nonneg z₁ z₂) β)
      linarith
    · push Not at hsm
      have hij1 := abs_hessian_entry_le_of_sum
        (hu_bd z₁.1 (hVU hz₁.1) z₁.2 ⟨by linarith [hz₁.2.1], hz₁.2.2⟩) (i := i) (j := j)
      have hij2 := abs_hessian_entry_le_of_sum
        (hu_bd z₂.1 (hVU hz₂.1) z₂.2 ⟨by linarith [hz₂.2.1], hz₂.2.2⟩) (i := i) (j := j)
      have hd_pos : 0 < (√δ_g) ^ β := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hδg_pos) β
      calc |hessianMatrix (fun y ↦ u y z₁.2) z₁.1 i j - hessianMatrix (fun y ↦ u y z₂.2) z₂.1 i j|
          ≤ 2 * (H_t + M₂) := (abs_sub _ _).trans (by linarith)
        _ = (2 * (H_t + M₂) / (√δ_g) ^ β) * (√δ_g) ^ β := by field_simp [hd_pos.ne']
        _ ≤ H_comb * parabolicDist z₁ z₂ ^ β := mul_le_mul
            ((le_max_right _ _).trans (le_max_right _ _))
            (Real.rpow_le_rpow (Real.sqrt_nonneg _) hsm.le hβ_pos.le) hd_pos.le hHcomb_nn
  refine memParabolicHolderC2Beta_iff.mpr ⟨hβ_pos, hβ_lt1, hC₂_nn, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hzU : z ∈ U ×ˢ Ioc t₀ T := ⟨hKU hz.1, by linarith [hz.2.1], hz.2.2⟩
    have hb := hu_bd z.1 hzU.1 z.2 hzU.2
    have hM2_le : M₂ ≤ C₂ := le_max_left _ _
    have h4 : 0 ≤ ∑ i, ∑ j, |hessianMatrix (fun y ↦ u y z.2) z.1 i j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ⟨by linarith [norm_nonneg (gradient (fun y ↦ u y z.2) z.1),
        abs_nonneg (deriv (u z.1) z.2)],
      by linarith [abs_nonneg (u z.1 z.2), abs_nonneg (deriv (u z.1) z.2)],
      by linarith [abs_nonneg (u z.1 z.2), norm_nonneg (gradient (fun y ↦ u y z.2) z.1)],
      fun i j ↦ (abs_hessian_entry_le_of_sum hb).trans hM2_le⟩
  · intro z₁ hz₁ z₂ hz₂
    have hz₁_SV : z₁ ∈ S_V := ⟨subset_closure (hKV hz₁.1), by linarith [hz₁.2.1], hz₁.2.2⟩
    have hz₂_SV : z₂ ∈ S_V := ⟨subset_closure (hKV hz₂.1), by linarith [hz₂.2.1], hz₂.2.2⟩
    exact (hdt_β z₁ hz₁_SV z₂ hz₂_SV).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _))
      (Real.rpow_nonneg (parabolicDist_nonneg z₁ z₂) β))
  · intro z₁ hz₁ z₂ hz₂ i j
    have hz₁_SV : z₁ ∈ S_V := ⟨subset_closure (hKV hz₁.1), by linarith [hz₁.2.1], hz₁.2.2⟩
    have hz₂_SV : z₂ ∈ S_V := ⟨subset_closure (hKV hz₂.1), by linarith [hz₂.2.1], hz₂.2.2⟩
    exact (hhess_β z₁ hz₁_SV z₂ hz₂_SV i j).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _))
      (Real.rpow_nonneg (parabolicDist_nonneg z₁ z₂) β))
  · intro x t₁ t₂ h₁ h₂
    by_cases hsm : |t₁ - t₂| ≤ δ_g
    · have hrad_KV : √|t₁ - t₂| ≤ r_KV := by
        have h1 : |t₁ - t₂| ≤ r_KV ^ 2 :=
          hsm.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
        exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hrKV_pos.le)
      have hcyl_SV : closedBall x (√|t₁ - t₂|) ×ˢ uIcc t₁ t₂ ⊆ S_V := fun w hw ↦
        ⟨hrKV_sub x h₁.1 (closedBall_subset_closedBall hrad_KV hw.1),
          ⟨by have hm : t₀ + ε ≤ min t₁ t₂ := le_min h₁.2.1 h₂.2.1; linarith [hw.2.1],
            hw.2.2.trans (max_le h₁.2.2 h₂.2.2)⟩⟩
      have hgrad := norm_gradient_sub_le_rpow_time hHcomb_nn hβ_pos
        (fun w hw ↦ (hu_sm w ⟨hVU (hcyl_SV hw).1, by linarith [(hcyl_SV hw).2.1],
          (hcyl_SV hw).2.2⟩).of_le (natCast_le_infty_str 2))
        (fun w₁ hw₁ w₂ hw₂ ↦ hdt_β w₁ (hcyl_SV hw₁) w₂ (hcyl_SV hw₂))
        (fun w₁ hw₁ w₂ hw₂ a' b' ↦ hhess_β w₁ (hcyl_SV hw₁) w₂ (hcyl_SV hw₂) a' b')
      exact hgrad.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        (Real.rpow_nonneg (abs_nonneg _) _))
    · push Not at hsm
      have hb1 := hu_bd x (hKU h₁.1) t₁ ⟨by linarith [h₁.2.1], h₁.2.2⟩
      have hb2 := hu_bd x (hKU h₂.1) t₂ ⟨by linarith [h₂.2.1], h₂.2.2⟩
      have h4_1 : 0 ≤ ∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t₁) x i j| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have h4_2 : 0 ≤ ∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t₂) x i j| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hden_pos : 0 < δ_g ^ ((1 + β) / 2) := Real.rpow_pos_of_pos hδg_pos _
      calc ‖gradient (fun y ↦ u y t₁) x - gradient (fun y ↦ u y t₂) x‖
          ≤ 2 * M₂ := (norm_sub_le _ _).trans (by
            linarith [abs_nonneg (u x t₁), abs_nonneg (deriv (u x) t₁),
              abs_nonneg (u x t₂), abs_nonneg (deriv (u x) t₂)])
        _ = (2 * M₂ / δ_g ^ ((1 + β) / 2)) * δ_g ^ ((1 + β) / 2) := by field_simp [hden_pos.ne']
        _ ≤ C₂ * |t₁ - t₂| ^ ((1 + β) / 2) := mul_le_mul
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
            (Real.rpow_le_rpow hδg_pos.le hsm.le (by positivity)) hden_pos.le hC₂_nn
  · intro z hz
    have hsm := hu_sm z ⟨hKU hz.1, by linarith [hz.2.1], hz.2.2⟩
    exact ⟨hsm.of_le (natCast_le_infty_str 1),
      (hsm.comp z.1 (contDiffAt_id.prodMk contDiffAt_const)).of_le (natCast_le_infty_str 2)⟩

/-- **Uniform positive-time Tian–Wang + Schauder interior regularity**: for `0 < n`, compact
`K ⊆ U` with `U` open, open `Ω_jet`, compact `K_jet ⊆ Ω_jet`, smooth `F` on `Ω_jet` satisfying
`HasScalarTraceStructureOn Ω_jet F`, `0 < lam₀ ≤ Lam₀`, `0 ≤ M₂`, and `0 < ε`, there exist
`β ∈ (0, 1)`, `C₂ ≥ 0`, and for every `m : ℕ` a bound `C_m ≥ 0` (all uniform in `(t₀, T, u)` with
`t₀ + ε ≤ T`) such that every smooth solution `u` on `U × (t₀, T]` of
`∂_t u = F(x, t, u, ∇ u, D² u)` with 2-jets in `K_jet`, `(lam₀, Lam₀)`-uniformly parabolic matrix
partial derivative, and `|u| + ‖∇ u‖ + |∂_t u| + ∑ i, ∑ j, |D²_{ij} u| ≤ M₂` satisfies
`MemParabolicHolderC2Beta β C₂ (K ×ˢ Icc (t₀ + ε) T) u` and
`‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m` for all `z ∈ K ×ˢ Icc (t₀ + ε) T`. -/
theorem scalarTrace_positiveTime_regularity
    {U K : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet K_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {lam₀ Lam₀ M₂ ε : ℝ}
    (hn : 0 < n) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hΩ : IsOpen Ω_jet) (hK_jet : IsCompact K_jet) (hK_sub : K_jet ⊆ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞
      (fun q : _ × _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω_jet)
    (hF_st : HasScalarTraceStructureOn Ω_jet F)
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₂ : 0 ≤ M₂) (hε : 0 < ε) :
    (∃ β C₂, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧ ∀ t₀ T u, t₀ + ε ≤ T →
      (∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T,
        (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, deriv (u x) t =
        F x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, IsUniformlyParabolicMatrix lam₀ Lam₀
        (matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
          (hessianMatrix (fun y ↦ u y t) x))) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ +
        |deriv (u x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) →
      MemParabolicHolderC2Beta β C₂ (K ×ˢ Icc (t₀ + ε) T) u) ∧
    ∀ m, ∃ C_m ≥ 0, ∀ t₀ T u, t₀ + ε ≤ T →
      (∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T,
        (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, deriv (u x) t =
        F x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, IsUniformlyParabolicMatrix lam₀ Lam₀
        (matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
          (hessianMatrix (fun y ↦ u y t) x))) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ +
        |deriv (u x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) →
      ∀ z ∈ K ×ˢ Icc (t₀ + ε) T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m := by
  obtain ⟨V, hV_open, hKV, hV_cpt, hVU⟩ := exists_open_between_compact_str hU hK hKU
  obtain ⟨β, C₂, hβ0, hβ1, hC₂, hhold_V⟩ :=
    scalarTrace_positiveTime_holder hn hU hV_cpt hVU hΩ hK_jet hK_sub hF_sm hF_st hlam hLam hM₂
      (half_pos hε)
  refine ⟨⟨β, C₂, hβ0, hβ1, hC₂, fun t₀ T u hT hu_sm hu_jet hu_pde hu_par hu_bd ↦ ?_⟩,
    fun m ↦ ?_⟩
  · refine (hhold_V t₀ T u (by linarith) hu_sm hu_jet hu_pde hu_par hu_bd).mono ?_
    exact prod_mono (hKV.trans subset_closure) (Icc_subset_Icc (by linarith) le_rfl)
  · let K_p := parabolicJetSubset K_jet F lam₀ Lam₀
    have hKp_cpt : IsCompact K_p := isCompact_parabolicJetSubset hΩ hK_jet hK_sub hF_sm
    have hKp_sub : K_p ⊆ Ω_jet := (parabolicJetSubset_subset K_jet F lam₀ Lam₀).trans hK_sub
    have hparab : ∀ q ∈ K_p, IsUniformlyParabolicMatrix lam₀ Lam₀
        (matrixPartialDeriv (F q.1 q.2.1 q.2.2.1 q.2.2.2.1) q.2.2.2.2) := fun q hq ↦
      (mem_parabolicJetSubset.mp hq).2.2
    obtain ⟨C_m, hCm_nn, hCm⟩ := schauder_iteratedFDeriv_bound_of_holderC2Beta hU hK hV_open hKV
      hV_cpt hVU hΩ hKp_cpt hKp_sub hF_sm hlam hparab hM₂ hβ0 hβ1 hC₂ hε m
    refine ⟨C_m, hCm_nn, fun t₀ T u hT hu_sm hu_jet hu_pde hu_par hu_bd z hz ↦ ?_⟩
    refine hCm t₀ T u hT hu_sm (fun x hx t ht ↦ ?_) hu_pde (fun w hw ↦ ?_)
      (hhold_V t₀ T u (by linarith) hu_sm hu_jet hu_pde hu_par hu_bd) z hz
    · exact mem_parabolicJetSubset.mpr ⟨hu_jet x hx t ht,
        hessianMatrix_isSymm ((slice_contDiffAt_space (hu_sm (x, t) ⟨hx, ht⟩)).of_le
          (natCast_le_infty_str 2)),
        hu_par x hx t ht⟩
    · have hb := hu_bd w.1 hw.1 w.2 hw.2
      have h4 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |hessianMatrix (fun y ↦ u y w.2) w.1 i j| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      refine ⟨by linarith [norm_nonneg (gradient (fun y ↦ u y w.2) w.1),
          abs_nonneg (deriv (u w.1) w.2)],
        by linarith [abs_nonneg (u w.1 w.2), abs_nonneg (deriv (u w.1) w.2)],
        (Matrix.norm_le_iff hM₂).mpr fun i j ↦ ?_,
        by linarith [abs_nonneg (u w.1 w.2), norm_nonneg (gradient (fun y ↦ u y w.2) w.1)]⟩
      rw [Real.norm_eq_abs]; exact abs_hessian_entry_le_of_sum hb

end PositiveTimeRegularity

/-! ### Section 3: Complete positive-time and initial-interior Tian–Wang regularity -/
section CompleteInteriorRegularity

/-- **Complete Tian–Wang scalar-trace interior parabolic regularity** in unfolded predicate form:
for `0 < n`, compact `K ⊆ U` with `U` open, open `Ω_jet`, compact `K_jet ⊆ Ω_jet`, smooth `F` on
`Ω_jet` satisfying `HasScalarTraceStructureOn Ω_jet F` (with zero Hessian concavity/convexity
hypothesis), `0 < lam₀ ≤ Lam₀`, and `0 ≤ M₂`, establishes both positive-time interior regularity
on `K ×ˢ Icc (t₀ + ε) T` and initial-interior regularity up to `t = 0` on `K ×ˢ Icc 0 T`. -/
theorem scalarTrace_nonlinear_interior_regularity_core
    {U K : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet K_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ} {lam₀ Lam₀ M₂ : ℝ}
    (hn : 0 < n) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hΩ : IsOpen Ω_jet) (hK_jet : IsCompact K_jet) (hK_sub : K_jet ⊆ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      Ω_jet)
    (hF_st : HasScalarTraceStructureOn Ω_jet F)
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₂ : 0 ≤ M₂) :
    (∀ t₀ T ε, t₀ < T → 0 < ε → t₀ + ε ≤ T →
      (∃ β C₂, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧ ∀ u,
        ((∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) ∧
          (∀ x ∈ U, ∀ t ∈ Ioc t₀ T,
            (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) ∧
          (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, deriv (u x) t =
            F x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) ∧
          (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, IsUniformlyParabolicMatrix lam₀ Lam₀
            (matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
              (hessianMatrix (fun y ↦ u y t) x))) ∧
          ∀ x ∈ U, ∀ t ∈ Ioc t₀ T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| +
            (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) →
        MemParabolicHolderC2Beta β C₂ (K ×ˢ Icc (t₀ + ε) T) u) ∧
      ∀ m, ∃ C_m ≥ 0, ∀ u,
        ((∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) ∧
          (∀ x ∈ U, ∀ t ∈ Ioc t₀ T,
            (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) ∧
          (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, deriv (u x) t =
            F x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) ∧
          (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, IsUniformlyParabolicMatrix lam₀ Lam₀
            (matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
              (hessianMatrix (fun y ↦ u y t) x))) ∧
          ∀ x ∈ U, ∀ t ∈ Ioc t₀ T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| +
            (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) →
        ∀ z ∈ K ×ˢ Icc (t₀ + ε) T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m) ∧
    (∀ u₀, (∀ x ∈ U, ContDiffAt ℝ ∞ u₀ x) → ∀ T_star > 0,
      (∃ β C₂, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧ ∀ T ∈ Ioc 0 T_star, ∀ u,
        ((∀ z ∈ U ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) ∧
          (∀ x ∈ U, u x 0 = u₀ x) ∧
          (∀ x ∈ U, ∀ t ∈ Icc 0 T,
            (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) ∧
          (∀ x ∈ U, ∀ t ∈ Ioc 0 T, deriv (u x) t =
            F x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) ∧
          (∀ x ∈ U, ∀ t ∈ Icc 0 T, IsUniformlyParabolicMatrix lam₀ Lam₀
            (matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
              (hessianMatrix (fun y ↦ u y t) x))) ∧
          ∀ x ∈ U, ∀ t ∈ Icc 0 T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| +
            (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) →
        MemParabolicHolderC2Beta β C₂ (K ×ˢ Icc 0 T) u) ∧
      ∀ m, ∃ C_m ≥ 0, ∀ T ∈ Ioc 0 T_star, ∀ u,
        ((∀ z ∈ U ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) ∧
          (∀ x ∈ U, u x 0 = u₀ x) ∧
          (∀ x ∈ U, ∀ t ∈ Icc 0 T,
            (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) ∧
          (∀ x ∈ U, ∀ t ∈ Ioc 0 T, deriv (u x) t =
            F x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) ∧
          (∀ x ∈ U, ∀ t ∈ Icc 0 T, IsUniformlyParabolicMatrix lam₀ Lam₀
            (matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
              (hessianMatrix (fun y ↦ u y t) x))) ∧
          ∀ x ∈ U, ∀ t ∈ Icc 0 T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| +
            (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) →
        ∀ z ∈ K ×ˢ Icc 0 T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m) := by
  constructor
  · intro t₀ T ε _ hε hT
    obtain ⟨⟨β, C₂, hβ0, hβ1, hC₂, hhold⟩, hder⟩ :=
      scalarTrace_positiveTime_regularity hn hU hK hKU hΩ hK_jet hK_sub hF_sm hF_st hlam hLam hM₂
        hε
    refine ⟨⟨β, C₂, hβ0, hβ1, hC₂, fun u ⟨h1, h2, h3, h4, h5⟩ ↦
      hhold t₀ T u hT h1 h2 h3 h4 h5⟩, fun m ↦ ?_⟩
    obtain ⟨C_m, hCm_nn, hCm⟩ := hder m
    exact ⟨C_m, hCm_nn, fun u ⟨h1, h2, h3, h4, h5⟩ z hz ↦ hCm t₀ T u hT h1 h2 h3 h4 h5 z hz⟩
  · intro u₀ hu₀ T_star hTstar
    obtain ⟨⟨β, C₂, hβ0, hβ1, hC₂, hhold⟩, hder⟩ :=
      parabolic_initial_of_positiveTime (P := HasScalarTraceStructureOn)
        hn hU hK hKU hΩ hK_jet hK_sub hF_sm hF_st
        (fun Ω' F' V' t_lo r hP hV' hr ↦ by
          simpa only [one_div] using hP.add_spacetime hV' hr)
        hlam hLam hM₂
        (fun U' K' Ω' K'jet F' lam' Lam' M₂' ε' hU' hK' hKU' hΩ' hK'jet hK'sub hF'_sm
            hF'_st hlam' hLam' hM₂' hε' ↦
          scalarTrace_positiveTime_regularity hn hU' hK' hKU' hΩ' hK'jet hK'sub hF'_sm
            hF'_st hlam' hLam' hM₂' hε')
        u₀ hu₀ T_star hTstar
    refine ⟨⟨β, C₂, hβ0, hβ1, hC₂, fun T hT u ⟨h1, h2, h3, h4, h5, h6⟩ ↦
      hhold T hT u h1 h2 h3 h4 h5 h6⟩, fun m ↦ ?_⟩
    obtain ⟨C_m, hCm_nn, hCm⟩ := hder m
    exact ⟨C_m, hCm_nn, fun T hT u ⟨h1, h2, h3, h4, h5, h6⟩ z hz ↦
      hCm T hT u h1 h2 h3 h4 h5 h6 z hz⟩

end CompleteInteriorRegularity

end TauCeti.PDE
end
